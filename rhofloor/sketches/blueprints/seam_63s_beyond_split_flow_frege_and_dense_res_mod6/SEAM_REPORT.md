# Seam 63S · Nonlinear flow lifts and the cost of aligned affine losses

Stage 1 proposal for hostile audit, base `1ced93a`. [Standalone finite checks](probe_seam63s.py).

* **Pure Frege, fixed \(h\ge3\).** A nonlinear edge split with triangle corrections passes a linear-size dense prefix family that defeats every affine split on the old routes with at least \(v^{1/2+\lambda}\) intact disjoint switches for any fixed \(0<\lambda<1/2\), \(v=|E(H)|\). Conversely a different linear-size family defeats even unbounded-length routings with locally readable labels and many visible independent switches. The latter test includes arbitrary common advice partitions before local representation. The exponent of the scan and segment argument stays unchanged.
* **Closed affine lines.** I get an inner-dimension criterion for arbitrary rows and **all tables**, without the uncolored-loss assumption of 60S. The price is a weaker power. A logarithmic list of path endpoints handles adaptive omissions. A separate estimate controls dense partners selected after the same sample. I give dense examples saturating the dimension and collision obstruction even for different, mutually inconsistent lists.
* Neither the switch test nor the aligned examples are refutations. I do not obtain either unrestricted lower bound asked about. In particular I cannot force small inner dimension in actual closed proofs.

## Common conventions

I use [60S, conventions and Loops 1–6](../seam_60s_third_dense_layer_frege_and_nonunit_res_mod6/SEAM_REPORT.md), [59S, Loops 1–3](../seam_59s_dense_pure_frege_lines_and_mean_dim_res_mod6/SEAM_REPORT.md) and [48S, §2](../seam_48s_superquadratic_res_mod6_and_joint_dense_ac0_6_frege/SEAM_REPORT.md). All games, expansion and replay inputs here are from those local arguments. Set \(L=\lceil\ln(2n)\rceil\). The 47S cubic expander \(H\) gives \(G=H\square K_3\), \(n=5|E(G)|\). Five indicators per oriented edge encode one label in \(\mathbb F_5\) by a positive clause and binary exclusions. Forbid each incident tuple violating out-minus-in demand \(\beta\), one unit in total, by its negative clause. Tree elimination realizes every boundary \(\beta-1_x\). Specialize fresh bits to zero retaining keys. Prune to the used DAG ending at false.

Use the precise 60S Frege calculus with NOT, set OR and multiset tests at \(2,3,6\), AND expanded by De Morgan, double negations and singleton OR identified consistently. Depth counts OR and tests. Include inputs, excluded middle, weakening, context-union cut, whole-line OR merges in both directions, correct signed empty tests and the expanded equivalence or four clauses in 60S (1) for appending a child \(E\) to a score \(U\). There is no internal reassociation. Such an \(E\) is an edit. Count \(D_F\), the smaller of used lines including axioms and distinct syntactic gates.

An affine line is an OR of tables on Boolean affine scores modulo six. Count used lines \(N\) including sources. Besides inputs, permit the 60S zero-, one- and two-premise rules with at most 256 marked occurrences including outputs. The AND of present marked premise disjunctions implies the marked output disjunction on the full Boolean cube. An absent premise imposes no condition. An empty marked disjunction on a present premise is false. Contexts persist up to contraction and weakening. In particular every name has a marked premise slot on first disappearance along some path to false. This last fact will apply even to a name absent from the current target's live list.

## Loop 1 · Change representatives before selecting a route

Fix \(h\ge3\). Orient horizontal copies as in \(H\). For every base edge choose **any** section \(f_e:\mathbb F_5\to\mathbb F_5^3\) of summation. Put \(\beta_H(v)=\sum_i\beta(v,i)\), choose \(\sum_i\alpha_i=1\), and write \(x\) for the base flow. Set the horizontal labels to \(y_{ei}=f_{ei}(x_e)\). Give the oriented triangle at \(v\) the following vertical boundary, with an arbitrary common circulation.
\[
 c_i(v)=\beta(v,i)-\partial_H y_i(v)+
           \alpha_i(\partial_H x(v)-\beta_H(v)),\qquad
 \partial_G y(v,i)-\beta(v,i)=\alpha_i(\partial_H x(v)-\beta_H(v)).
 \tag{1}
\]
The three \(c_i\) sum to zero **on every word**. Solve on two edges of the triangle and add the circulation. Vertical labels are now star tables, which is essential.

Here is my version of the [61C pretest](../../meta/round51_e_cross_track_composition_graph/ROUND61_INTEL_REPORT.md), adapting the preliminary tests of [60N, Loop 2](../seam_60n_lp_branch_cost_and_collision_closure_rcp/SEAM_REPORT.md). Work first on original one-hot words. Fix one description per literal modular gate, including repeated occurrences, both signs and every use as an endpoint. At each needed prime write the inner score as scalar plus a row of unary tables vanishing at label zero. Choose common preliminary rows, and for each gate a linear combination to subtract. Store that combination, including the scalar, as a function of the preliminary answers. The following options can be combined.

1. Fold the residuals by (1). Subtract common combinations once more in the space of sums of base star tables. Charge the dimension of **one joint span per prime** of all transported preliminary and further rows. Record the scalar changes. Mark the arguments of remaining nonconstant terms. A vertical term can be charged all three incident base edges. Outside these gates use the arguments of each literal. In a nonliteral edit take the union of marks stopping at the gates just described.
2. A pretested prime that already falsifies a required residue makes the entire test constant for that transcript. Its other prime needs no marks there. Keep the original full score for all increment checks. This option requires one admissible transcript giving the stated locality simultaneously. For an a priori pair count use an envelope over the transcripts to be used, with existence on every successful routing and restriction. One cannot select the routing by conditioning its law on a rare transcript. For example, if preliminary rows or further rows come from several edit families, choose one simultaneous basis after transport. Separate ranks per family with no bound on their joint span do not suffice.

More precisely one may prelist a graph of \(M\) unordered distinct base-edge pairs. Require that after the random choices below every pair of **active** arguments in an edit belongs to the graph, with the indicated joint rank at most \(r\). A literal edit itself is a single star table. This formulation allows redoing the star decomposition for the actual triangle circulations and disabled edges. Alternatively, after routing one can directly check that each retained edit has one hidden star as domain, with the same rank payment. For that version supply the routing size and the OR estimates separately. In the pair version put
\[
 m=h-2,\quad g_j=2^j-1,\quad s=1+\frac1{1+g_m+g_{m-1}},\qquad
 T=\frac{n^2}{(n+M)L^2},\qquad
 r\le c_h T/L\ \Longrightarrow\ D_F=\Omega_h((T/L^2)^s).
 \tag{2}
\]

**Verification of the transfer.** Use the random disabling, trimming and three-link routing of 60S Loop 1 with \(t\asymp c_1T\) cube clouds. Only the regime with RHS above linear matters by the distinct inputs and roots forced by defects at different vertices. The stationary estimate for nonincident links charges \(O(t^2 L^2(n+M)/n^2)\) expected losses. After removal and taking the giant, active marked edges in one edit pull back to pairwise incident hidden edges, hence one star by triangle-freeness. Independently of pair charges, each single base star pulls back to one hidden star or less by internal disjointness of the paths. Use a base offset of boundary \(\beta_H-\pi_*\beta'\) plus signed path transports of hidden variables, with hidden charge \(\beta'\) and vertex placement \(\pi\). Equation (1) then checks inputs by local balance. On disabled edges replace the triple by a uniform triple with the prescribed sum. Choose independent triangle circulations. For a large literal OR one can use a linear fraction of its distinct bits on distinct horizontal base edges or on distinct triangles. For the latter require all incident base edges disabled, first thinning to disjoint incident sets. Conditional on horizontal choices, each such triangle gives a fixed true literal with probability at least \(1/5\). The horizontal argument uses just its own disabling and uniform triple. Integrating the disabling pattern bounds success without a fixed witness by \(\exp(-\Omega(u))\) for \(u\) distinct original bits. A bounded number of prescribed disabled sites or exceptional values changes only constants.

Use the 59S Loop 2 signed support game, budget \(B_t=\lfloor c_2t/L\rfloor\). It gives restriction, extension, balanced local readings and linear identities of sums of star tables with scalars. Buy the joint bases in at most \(B_t/16\) readings. Every literal subtotal is still a sum of star tables. On joint readings its stored decomposition gives exactly the same prime values. In particular use the **full** sums of \(U,U+E\) to compare with a literal increment, even on a branch with a killed test. For a nonliteral increment its truth table on its star is now exact. Above the pretested leaves locality passes down to every child. Keep all literals, local and ever-edited coordinates at each modulus with multiplicities as in 60S. Endpoints declared local keep their full subtotals. This verifies each append identity with one reading per subtotal, including across different representatives. No simultaneous assignment to all subtotals was assumed.

Flatten positive roots as in 59S Loop 3. A local leaf can be coalesced by depth, kind, domain and table as a flat name only. Activate both signs at pivots, excluded middles, inspected templates and intermediates, edits, endpoints and empty tests. Passive nonlocal nonliteral flat names can be false as contexts copy them. There are \(O_h(D_F+t)\) keys by the separate line and gate counts. First-level OR activations can be prelisted, with new local keys read directly. Hence first costs have bounded second moments and simultaneous maximum \(O(L)\) on successful trials with high probability. All the remaining bills are given in Loop 3.

**Attack on the pretest.** A linear change of representatives alone cannot improve the post-fold rank optimum on a fixed route. The folded preliminary span is already an available post-fold space, and the scalar is mandatory. A genuine shortcut uses a predicate. For instance reserve a disabled edge and force its first horizontal indicator \(a\) to zero. In tests \([3a+2U=1\bmod6]\) a single binary pretest eliminates every ternary \(U\) from the edit marks, even if its prefixes have full rank. One can append all literal increments forming these tests. Only the indicated residues are used as outer children in this example. Asking for all residues as edits would invalidate this shortcut.

## Loop 2 · A gap lemma with no route length bound

Write \(v=|E(H)|\). Fix \(0<\lambda<1/2\). There are \(O_\lambda(1)\) permutations of a universe of size \(v\) such that **each** nonempty set of size at most \(v^{1/2-\lambda/2}\) has, in some order, an element at distance greater than \(g=\lfloor\sqrt v\rfloor\) from both sentinels \(0,v+1\) and every other member.

Indeed order the \(u\) positions of a fixed set and inspect the \(u+1\) positive gaps summing to \(v+1\). Failure requires at least \(j=\lceil u/2\rceil\) short gaps, since each covers at most two members. For specified gaps and positive sizes at most \(g\) there are at most \(\binom{v-j}{u-j}\) compositions, by deleting the specified parts. Thus
\[
 \Pr(\text{failure})\le 2^{u+1}g^j\binom{v-j}{u-j}/\binom vu
       \le 2^{u+1}(gu/v)^j\le v^{-\lambda u/5}
 \tag{3}
\]
eventually. More than \(10/\lambda\) independent orders and the union bound over \(v^u\) sets suffice. One may use exhaustive conditional expectation. It is unnecessary to enumerate short cycles.

Build the 60S Loop 2 chains for these orders, each layer and label \(j\). Start with the binary parity of the indicators of \(j+1\bmod5\) on **all** horizontal edges, then append layer indicators of \(j\) in order. Append the initial dense odd test and every later odd prefix into a ternary chain. Supply the inner and outer chains from empty with all residues and signed clauses. This takes \(O_\lambda(n)\) lines and gates and depth three. For a version monitoring verticals too, use orders on the whole edge set with the corresponding dense baseline.

Suppose on a cube of \(a\ge v^{1/2+\lambda}\) independently variable bits every monitored label is a function of at most one bit and every bit changes some monitored label. Assume each proposed local residual also sees at most one bit. No bound on path lengths, multiplicity of visits, or linearity of the lift is needed. Discard bits affecting more than \(v^{1/2-\lambda/2}\) labels, only \(o(a)\) by the total number of labels. Choose a distinguishing layer and label per remaining bit, and a good permutation for **its entire set of toggles** there. One chain gets \(A=\Omega_\lambda(a)\) bits. Freeze the others. Let \(s_i\in\mathbb F_2^A\) denote the nonconstant coefficients of prefix \(i\). Each step changes at most one coordinate. Each chosen coordinate takes both values for at least \(g\) stages by its isolated toggle.

Partition this cube by arbitrary common advice into at most \(2^c\) cells. On a cell of size at least \(2^{A-c}\) the span of differences has codimension at most \(c\). Suppose that there every prefix is a binary linear combination of \(r\) common **arbitrary functions**, a constant and a unary residual. On the cell each residual is affine in one bit. Restrict the space of affine forms to the cell modulo constants. Its kernel in the coefficient vectors has dimension at most \(c\). The preimage of the common span therefore has dimension at most \(r+c\). Write \(s_i=w_i+e_i\) in this preimage plus errors of weight at most one. The changes of \(w_i\) have weight at most three. A basis of changes touches at most \(3(r+c)\) coordinates. Off them the \(w_i\) are fixed, so
\[
                      (A-3(r+c))g\le v+1,\qquad r+c=\Omega_\lambda(a).
 \tag{4}
\]
On the full cube the distinct supports of size at least two also number \(\Omega_\lambda(a)\) by using their span in (4). Their ternary truth functions are independent modulo unary sums by Walsh orthogonality in characteristic three. This last assertion uses the full cube, not an advice cell. The visible-switch condition holds for the disjoint hidden squares of 60S whenever the variable base label is recovered by adding its three horizontal labels, even for nonlinear sections and long disjoint paths. Omit the defect cloud. The argument also covers more general local encodings satisfying the stated visibility condition. It does not cover erasing almost all switches or an adaptive game with no large common advice cell.

**Strict separation.** Use just the subfamily with initial label 3 and appended label 4 on each layer. In (1) choose \(f(x)=(\min(x,2),x-\min(x,2),0)\) on representatives \(0,\ldots,4\). Every non-disabled horizontal indicator used in the chains vanishes. Disabled ones are constants. Thus \(M=r=0\). For any affine split with sum-one slope, some layer has nonzero slope. On each disjoint hidden square vary the circulation through five values. At a chosen path edge that layer takes every value, so choose two settings distinguishing 4, independently per square. The preceding proof applies to this very subfamily whenever \(a\ge v^{1/2+\lambda}\). It also works for edge-dependent affine slopes by pigeonholing the active layer. For example take any \(\lambda<1/6\) in the depth-three superlinear regime. All these examples are satisfiable append collections. The all-label variant remains an obstruction to (1) itself.

## Loop 3 · Price the finite depths

Throughout \(h\ge3\), so \(m=h-2\ge1\) and \(m-1=h-3\ge0\). Put \(X=B_t/L\) and \(J_j=\lceil X^{g_j(s-1)}\rceil\) for \(0\le j\le m\). In the imported 59S scan buy each live lower name of cost \(a_i\) on a fresh coin with probability \(\min(1,a_i/J_j)\), taking free truths immediately. Store the witness or remaining expansion and its complement. While unwitnessed, survival times \((1-1/J_j)^{-\text{attempted live cost}}\) is a supermartingale. Hence second moments \(O_h(J_j^2)\), simultaneous maxima \(O_h(LJ_j)\) and stage bill in expectation \(O_h((D_F+t)J_{j-1}^2/J_j)\). Under \(D_F<\eta X^s\) stop on crossing \(B_t/8\) including that attempt, or failed maxima, killing aborted potentials. Markov gives a completed outcome since \(t=o(X^s)\) in the relevant regime.

For clarity, a small live-mass ancestry would allow descending from false with falsity certificates, reading the pivot and rebuilding a false side before forgetting. A false top negative OR needs one true witness. Merges preserve flat sets, hits contradict the joint readings and sources are excluded by (1), increments and complements. Scratch beyond the small mass is \(O_h(LJ_m)=o(B_t)\), including the singleton expanded equivalence. Thus some unhit line has mass \(\Omega_h(B_t)\). A positive pivot cannot drop a large expansion of top-depth names. Lower and direct names lose \(O_h(LJ_m)\) per step and cost \(O_h(LJ_{m-1})\) to hit, interchanged for top negatives. Follow the heavier part, skipping repeated flat sets at last occurrence. At least half survives in common for a small constant times \(B_t\) divided by the loss bound. Permanently hit one survivor. There are \(O_h(D_F)\) initially large sets by positive roots and lines. The disjoint segment bill is \(O_h(D_F L^2J_m J_{m-1}/B_t)\). For small \(\eta\) it fits with the other purchases and yields the contradiction of 59S Loop 3.

For arbitrary powers \(x,u_j\) of \(X\) for size and thresholds, \(u_0=0\), the bills require
\[
 x+2u_{j-1}-u_j\le1\ (1\le j\le m),\qquad x+u_m+u_{m-1}\le2.
 \tag{5}
\]
Price the last row by one and the stage rows by \(2^{m-j}+\mathbf1_{j<m}2^{m-1-j}\) (the second term is zero at \(m\)). All free columns cancel. Thus \(x\le s\), with equality at \(u_j=g_j(s-1)\), justifying both bills and (2). The first powers are \(3/2,6/5,12/11\). At \(h=3\) the segment uses \(J_0=1\). For comparison the [62L-A LaneS](../../lean_round62l/REPORT_62L_A_SHARED_DUALITY.md) weights \(5/14,1/14\) on \(3x-a\le4,-x+5a\le-1\) give \(19/14\) for the old quota account. They do not apply to (5). The new lift changes eligibility, not the optimum of (5). For bounded \(w\ge1\) marks per edit, \(M=O(w^2D_F)\) still gives power \(2s/(1+s)\) in \(n/(w^2L^4)\) under the rank hypothesis.

## Loop 4 · Two prices on one sample

Return to the 48S robust affine game. Let \(B=\lfloor cn/L\rfloor\) for sufficiently small constant \(c\), \(b=\lfloor B/256\rfloor\), \(q=\lfloor\sqrt b\rfloor\). Here is the claim, with the precise inner test in Loop 6. For absolute constants \(Z,K\) below and **any fixed** \(0<\epsilon\le1/(100K^2)\), set \(z=Z\epsilon\). For large instances there is a choice of preparation and \(q\) actual demands, in the small-order branch, such that
\[
 N>b^{2+\epsilon/40}\quad\text{or}\quad
                  \bar r_{\rm in}> b^{1-10z}.                         \tag{6}
\]
Thus an appropriate uniform power saving on the inner mean suffices for \(\omega(n^2)\). There is no dictionary, arity, unit, or projection hypothesis. The exponent in (6) is small. The construction of the demands matters.

**Two stopped ledgers.** A reading returns a whole score, possibly at just one prime. Normalize unary tables at label zero and absorb constants in the accepting table. Split each name on its essential primes into at most six points, discarding impossible constant tests and coalescing identical pieces. An inessential prime supplies no row. A piece is one equation or one equation per prime, readable together by CRT. Use consistent descriptions, also reading original marks at inference checks. Each step loses at most \(C_0=1536\) pieces. Use one slot per raw piece per original premise mark, at each of its primes. Thus there are at most \(2C_0N\) slots. All distance tests below count edges, with four normalized coordinates per edge per prime.

Write \(\gamma<1\) for the prism contraction of 48S. Choose an integer \(s_0\) with \(4\gamma^{s_0/18}<1/100\), put \(D=2s_0\), then choose \(s_1\ge s_0\) so \(24\gamma^{s_1/18}<5^{-D}/10\). Take
\[
 Z=(D+1)(D+2)+D+1,\qquad K=10^6(Z+2s_1+1),\qquad
 \tau=C N/b,\quad \pi=b^{-\epsilon}.                                 \tag{7}
\]
Use integers for support thresholds. Take a large absolute spread multiplier \(A\) after these constants and reduce \(c\) as necessary. A prism is the two triangles and three links above a base edge. Spread \(AL\) means every pair of subspaces touches at least \(AL\) times its summed dimension in prisms. A touched edge counts on every incident prism.

Apply the buy, prune and freeze construction of 60S Loop 6 to the raw pieces. Briefly, start with empty held list \(F_0\), maintaining an auxiliary free expander \(P\) by deleting violating prism supports and trimming after additions until held rows have spread \(AL\). Let \(V_p\) be the held span plus all coordinates off \(P\). For **each** radius \(R=D,K\) separately at each prime, remove slots within \(R\) of \(V_p\) in that ledger. Buy a basis of any increment covering more than \(\tau\) times its dimension in remaining slots in that ledger. Also hit any live raw piece on more than \(N/b\) lines containing no previous hit, by reading it true. Repeat to exhaustion. The two ledger budgets sum to at most \(4C_0 b/C\), and hits cost at most \(b\) by disjointness. Take \(C\) sufficiently large. Cumulative direct losses are \(O(|F_0|L)\) by rank drop and trimming costs the same by expansion. At the stop, **for all** enlargements \(V'_p\supseteq V_p\),
\[
 \#\{x:\operatorname{dist}(x,V_p)>R,\ \operatorname{dist}(x,V'_p)\le R\}
                \le \tau(\dim V'_p-\dim V_p),\qquad R=D,K .            \tag{8}
\]
Identical rows can carry many slots. Fix lost labels from one realization of \(F_0\) at a defect in the intersection of giants. On \(P\) keep \(F_0\) with adjusted boundary. These game answers restrict to original answers by moving the defect to the intersection of game giants. All hits, deaths and frequency caps persist. Discard dead pieces here **before** sampling. Denote the remaining sets on lines by \(A_y\). Work on lines without a hit.

Classify pieces as follows, in priority order.

* **Short** if all rows are within \(K\) of their \(V_p\). After the held values each uses at most \(2K\) free labels.
* **Guarded** if one row is within \(D\). Its guard is a function of at most \(D\) labels. The opposite partner is farther than \(K\).
* **Ordinary** otherwise. Every needed row is farther than \(D\).

Use one independent inclusion per edge of \(P\) at rate \(\pi\), reading five bits each. With high probability this costs \(O(b^{1-\epsilon}L)=o(b)\). As in 60S choose a defect in the sample list giant and the giant after deleting the sampled edges, then draw a uniform solution conditional on \(F_0\). Saturation ensures feasibility. In probability bounds involving labels count only affordable patterns, integrating the independent inclusions without conditioning on affordability.

**Prelisted experiments.** The transfer [60F, Loop 2](../seam_60f_past_two_threshold_06212_and_dense_parity_b2/SEAM_REPORT.md) is to bound two different families **on the original draw**. No independence between guard and partner success is required. For each line prelist lists of at most \(l=\lceil10L\rceil\) original endpoints \(y_i\), including the empty list. Keep
\[
            A_y\setminus E,\qquad E=\bigcup_i(A_y\setminus A_{y_i}),
             \qquad |E|\le b/32 .                                    \tag{9}
\]
There are \(\exp(O(L^2))\) descriptions. Make the following deterministic trees before sampling, separately by orientation for guarded pieces. A path word is the core assignment. Substitute read labels, discard false guards and residual patterns impossible by the balance test on the residual support alone. For that test require balance in each small component after deleting the support in \(P\), with the adjusted boundary. This is necessary on admissible extensions by defect movement, even though not every retained word need extend the path.

At batch \(i=0,\ldots,D\), set \(r_i=\lceil b^{1-(D+1-i)(D+2)\epsilon}\rceil\). If at least \(r_i\) guards have become true constants, use \(r_i\) as a deterministic experiment. Otherwise set those constants aside for individual partner readings. Greedily pack remaining possible nonconstant guards at pairwise endpoint separation greater than a fixed \(D_0>10(2K+1)(1+1/h_P)\), where \(h_P>0\) is a uniform expansion bound. Stop at \(r_i\). If the packing runs out, read whole bounded-radius neighborhoods of the packed supports. Each remaining support shrinks. At batch \(D\) only constants remain. The branch cost before batch \(i\) is \(O_K(\sum_{j<i} r_j)\). Total path cost including set-asides is \(o(b)\).

At a packing stop choose one possible accepting pattern per light support. Under the unconditioned uniform solution at a defect away from its small components that pattern has probability \(5^{-d}\) for an integer \(0\le d\le D\) by equal affine fibers. Keep a largest group with common support size \(u\) and \(d\), of size \(m'\ge r_i/(D+1)^2\). Winners have the whole support sampled with the prescribed values. For the constant experiment use \(u=d=0,m'=r_i\). With \(\mu=m'\pi^u5^{-d}\), simultaneously at all listed nodes, including **every core word**,
\[
 X\ge\mu/2,\qquad X_{\rm omitted}\le\mu/8,\qquad
                    \mu\ge b^{1-z}.                                  \tag{10}
\]
Here the second test is for each further prelisted endpoint omitting at most \(m'/64\) members of that group. The removals already in (9) occur before forming it. We do not claim an upper tail for arbitrary sample-dependent omissions. In fact the path proof below uses only the first test and (9).

Here are details for the dependence in (10). Conditional on the inclusion pattern let \(v'\) be the number of fully sampled supports. Their feasible words under **unconditioned** flows factor with equal fibers. Indeed their union has \(o(b)\) edges. Any small component meeting \(j\) supports has size at most \(2Kj/h_P\), whereas a doubled spanning tree visiting \(j\ge2\) separated supports needs at least \(jD_0\) steps. Thus the small components are isolated by individual supports. The defect in the giant after sample deletion lies in the giant for their union. For \(t=\log 2\) consider the weight \(e^{\pm t X'}\), with \(X'\) the count in any fixed tested subfamily, using \(v'\) for that subfamily. Its expectation without held conditioning is \(M=(1+5^{-d}(e^{\pm t}-1))^{v'}\). The absolute mixed moment with a held character on \(j\) prisms is at most \(M\), and also at most \(2^{v'}\gamma^{j-O_K(v')}\) by avoiding all tested sites in disjoint-prism contraction. Interpolate with a small fixed power \(\xi>0\) on the latter to bound it by
\[
             M\exp(5^{-D}v'/100)\gamma^{\xi j}.
 \tag{11}
\]
The 48S clock sum over distinct held image characters is at most \((1+2\gamma^{\xi AL})^{O(n)}<2\), with conditioning denominator at least \(1/2\) after kernel cancellation. This costs a factor four. Average the bound over independent inclusions. With \(a=5^{-d}\), the two one-support multipliers before inclusion averaging are at most \(1-.48a\) and \(1+1.03a\), respectively. Markov at \(-t,+t\) gives failures \(4e^{-\Omega(\mu)}\) for the full group and the omissions. For example \((\log 2)/8>1.03/64\). The node entropy \(O_K(L^2+\sum_{j<i}r_j)\) is \(o(r_i\pi^D)\) uniformly. This proves (10).

For short disjunctions use the same packing test without (9), as in 60S (14), with support bound \(2K\), thresholds \(C'(Q_i+L^2)\pi^{-2K}\) rounded up, path bounds \(Q_{i+1}=Q_i+O_K(\text{threshold})\), \(Q_0=0\). There are at most \(2K\) batches and \(Q_{2K}=O_K(L^2 b^{4K^2\epsilon})=o(b)\). Equation (11) with \(2K\) in place of \(D\) gives a sampled success at every packing stop for large \(C'\). Thus on any compatible blocker there is a short false path. A true residual pattern on the sampled labels and that path would contradict the blocker.

**Attack.** The guard \(x_0+x_i=0\) can force an entire packing to depend on one unsampled site. The neighborhood steps and the core-word union bound address this. Conditioning on a favorable path first would not prove (10). Also the partner might disappear because the very same sample erased it. A rank increment of order \(b^{1-\epsilon}L\) for all sample coordinates is too expensive against \(b^{1-z}\) winners.

## Loop 5 · Reprice the far partners after erasures

Let \(P_0\) be the union of remaining prisms after deleting every prism touching a sampled edge. This extra deletion is for analysis, with no extra readings. We need the following simultaneous statement at each prime. Put \(k_*=\lfloor b^{1-6z}\rfloor\). With probability \(1-o(1)\), for **every** space \(W\) of dimension at most \(k_*\) on \(P_0\), the number of slots with
\[
 \operatorname{dist}(x,V_p)>K,\qquad
 \operatorname{dist}(x|_{P_0},V_p|_{P_0}+W)\le 2s_1
                    \quad\text{is less than}\quad N b^{-4z}.          \tag{12}
\]
The power gap between \(D\) and \(K\) in this pricing is deliberate.

First \(F_0\) on \(P_0\) still has spread \(AL/2\) with high probability. For a fixed pair of rows touching \(j\) prisms, losing more than \(j/4\) touched prisms requires at least \(j/12\) independent sampled edges among at most \(9j\) possibilities, of probability at most \(2^{9j}\pi^{j/12}\). The clock sum on \(P\) makes the union bound \(o(1)\). On a retained prism a touched coordinate persists. For any subspace pair average over uniform elements. Each deleted touched prism is seen with probability at least half, so at most half the touched prisms were deleted. This proves the claim including injectivity on old images.

**Lifting a bad family.** For each successful slot in (12) choose an approximant and lift its error of weight at most \(a=2s_1\) by zero. A basis modulo the held rows of the corrected restrictions uses at most \(k_*\) such slots. Lift these **original rows minus their sparse errors** to form \(U\) on \(P\). There are only \(\exp(O_K((k_*+1)L))\) possibilities before sampling, since \(N\le b^{2+\epsilon/40}\). Every successful slot is within \(a\) of \((V_p+U)|_{P_0}\). This prelisting of lifts is essential for a data-dependent \(W\).

Fix \(U\). Expose only positive certificates of sampled edges. At any history with \(j'\) distinct exposed edges, delete their incident prisms, and restore spread \(AL/4\) for \(V_p+U\) on the remaining region. Recompute from \(P\) each time. By the 48S maximum rank-loss deletion the total number lost is \(O((k_*+j')L)\). Indeed force the \(O(j')\) deletions, then maximize \(AL/4\) times rank loss minus deletion count, comparing with just the forced deletions. Old loss is at most total deletions divided by \(AL\), extra rank at most \(k_*\). Keep all components. Adjoin all lost coordinates to \(V_p+U\), obtaining \(V'\). By (8) at most \(O(\tau(k_*+j')L)\) initially far slots are within \(K\) of \(V'\).

Consider any other initially far slot. On this restored union every difference from the projected span has edge weight \(w>K\). For success, all but \(a\) edges of some such difference must disappear on passing to the intersection with \(P_0\). For each disappeared edge designate one remaining prism containing it and one sampled edge of that prism. No such sampled edge has yet been exposed. At least \((w-a)/27\) different edges are needed since one edge belongs to at most three prisms of nine edges each. This description gives at most \(C_1^w\) choices per difference, including exceptions, for an absolute \(C_1\).

Give a certificate of \(j''\) new edges weight \(b^{\epsilon j''/2}\) times its probability \(\pi^{j''}\). The total weight over certificates for this slot is at most
\[
 \sum_{\text{differences}} C_1^w b^{-\epsilon(w-a)/54}
                   \le b^{-\epsilon K/300}\le b^{-20z}.              \tag{13}
\]
Indeed \(K>2a\), and for large \(b\) retain \(b^{-\epsilon w/250}\) and a factor \(e^{-w}\). The sum of the latter over a coset is bounded by two. Subtract a minimum-weight member. Each resulting span element has weight at most twice that of the member being summed, and prism weight at most three times edge weight. Apply the clock estimate at rate \(1/6\). This bound is conditional only on the listed positive edges. Never reveal the failures of alternative certificates.

For precision let \(H_*=Nb^{-4z}\) and \(J_*=\lceil b^{1-5z}\rceil\). Until \(j'\ge J_*\), the number within \(K\) of \(V'\) is \(o(H_*)\). Branch over all other initially far slots and their certificates with factor \(2/H_*\) per step, stopping at the first crossing of \(J_*\). Every step exposes a new edge. For any pattern with at least \(H_*\) successes the sum of branch factors over realized terminal paths is at least one by backward induction, since at least \(H_*/2\) eligible slots have a realized certificate at every internal node. In expectation the tilted branching sum per step is at most \(O(N/H_*) b^{-20z}<1\) by (13). Along each path the chosen positive edges are distinct, so their probabilities multiply. Removing the tilt bounds bad probability by \(b^{-\epsilon J_*/2}\), beating the entire list of lifts. This proves (12) jointly with the original experiments.

**Attack.** Counting all possible subspaces over the free graph would cost exponentially more. In (13) a singleton surviving witness cannot be charged as \(w\) independent deletions. The factor 27 allows both causes of overlap. Nor may one incrementally quarter the old spread at every history. The fresh restoration from \(P\) is used at each node.

## Loop 6 · Closed paths, colors and a sharp alignment attack

Choose a simultaneous successful outcome. At outer list \(F\) (preparation, sample and earlier outer hits) take the earliest available line \(t\) of false with a blocker using at most \(b\) extra readings over \(F\). Availability means backward reachability through lines individually blockable over \(F\) within total deadline \(3B/4\). A blocker leaves no piece live, where live means true on some admissible extension. The false line qualifies. Keep one such short blocker. At \(t\) some long piece (guarded or ordinary) must be live over \(F\). Otherwise, at a blocked head reading all marks blocks a premise by context retention and the Boolean implication on a joint realization. That premise has at most \(C_0\) live long pieces over \(F\) and compresses by reading them and one short false path on its own blocker, contradicting earliest choice. A blocked source is impossible. This argument also shows that over any inner list containing the short blocker, of length below \(B/4\), some available ancestor of \(t\) has more than \(b/4\) live long pieces. Otherwise recompress every blocker to those readings plus the short path before taking the next step. There is ample deadline slack. The lists realizing the marks and raw pieces can always be taken jointly for the step.

**Endpoint test.** At a current inner list \(H'\), call a line small if for **some** choice (9) it has at most \(b/4\) live long pieces of either kind combined outside \(E\), and every listed guard experiment for that remainder has at most \(\mu/4\) live winners. If all available lines were small, the preceding recompression would work with \(b/4+b/32\) scores and the short path. Thus a large line exists. The blocked target is small. No guess about simultaneous feasibility of all the experiments enters this test. Counting only the winners of a packing would be insufficient since other guards need not be false.

Take the last large line on a path into \(t\) in that available ancestry. Set \(d=\lfloor b/(64C_0l)\rfloor\). Some live long piece occurs on at least half the next \(d\) small lines. Indeed if no such piece exists, \(l\) independently chosen endpoints of this segment miss each particular live long piece at least once except with probability at most \(2^{-l}\). There are at most \(C_0N\) pieces. Some endpoint list therefore deletes all live long pieces of the large line. Its union of omissions costs at most \(l C_0d\le b/32\), even with reintroductions. This makes that line small. A path of length at most \(d\) to \(t\) is impossible by taking \(t\) itself as endpoint, since a live piece cannot occur there. Hit one such live piece permanently for the inner round, recording just the lines hit. Repeat \(b\) times, retaining all hits. The \(b\) retained hits, \(b\)-reading target blocker, \(q\) outer hits, sample and \(F_0\) together use at most \(10b<B/4\), with individual deadline extensions treated separately. Thus each demand gives
\[
        |\mathcal Y|\ge bd/2=\Omega(b^2/L),\qquad |J|\le 10b           \tag{14}
\]
for different small strict ancestors and the final inner list. Each has its own pre-hit deadline blocker over its selection list. After recording the demand, forget the inner work and hit a live long piece of \(t\) over \(F\). Repeat for \(q\) demands in this **one** proof. The primary use of (9) is that all experiments on the selected remainder were priced before the sample. A single endpoint would miss the case of alternating survivals.

**Color test.** On \(P_0\) add all outer hit rows to the original held image and restore spread \(AL/8\) by the maximal deletion of 48S without trimming. This loses \(O(qL)\) further edges by the old spread. Call the result \(P_*\), and write \(V^*_p\) for the span of all outer and originally held rows plus every coordinate outside \(P_*\). Each sampled edge lies outside \(P_*\) and contributes only a constant there. For demand \(i\) add its inner rows, including its target blocker, and restore spread \(AL/32\) on \(P_*\), giving \(P_i\) and projected spaces \(W_{i,p}\). Use all components. These refinements are for analysis. Future rows are used with values taken from a realization at the **time of a death**, never with compulsory future answers.

On any initial segment of \(J_i\), a dead ordinary piece has some projection within \(s_0\) of \(W_{i,p}\) on \(P_i\). A dead guarded piece whose guard can still be true has its **partner** within \(s_1\) there. To see this, realize the segment, with the guard true in the latter case, at a defect also in the game giant for the segment plus the piece. This uses the intersection of the corresponding giants. Keep all values outside \(P_i\) fixed, and condition the remaining uniform solution on all held and additional rows at this realization. For a character using a prime at distance \(>s\), its conditional modulus is at most \(4\gamma^{s/18}\). The minimum joint prism weight in the coset exceeds \(s/9\). Each translate has weight at least half this minimum plus one quarter of its difference weight from the minimizer by subadditivity. Apply contraction and the quarter-rate clock estimate after canceling the kernel, with denominator at least \(1/2\). Thus if all needed primes are far, Fourier inversion allows every point.

For the directional assertion, the guard has a feasible pattern on at most \(D\) free edges at this realization. Before row conditioning its probability is at least \(5^{-D}\), by uniform affine projection. After conditioning it is at least \(5^{-D}/2\) for large \(n\): the nonzero held characters in its numerator contribute \(o(1)\) in total by avoiding those \(D\) sites and applying the clock sum. Its equation therefore has at least this probability. Replacing a far partner by an independent uniform value changes acceptance by at most \(6\cdot4\gamma^{s_1/18}\) by inversion. A positive probability remains by (7), giving an admissible witness, a contradiction. A guard that was feasible only at selection need not survive to the end of the round.

On each recorded line choose (9) witnessing smallness. Extend **its own blocker** through the guarded trees of both orientations. At a true constant set-aside read the partner on this same extension. If either tree has an experiment stop, at least \(\mu/4\) different winners are dead at selection with a feasible guard there, by (10) and smallness. Charge those partners, farther than \(K\) originally. Otherwise the paths and set-asides certify all remaining guarded pieces false by retaining \(o(b)\) readings. Retain the short path, the \(E\) pieces, and live ordinary pieces at selection. If fewer than \(b/4\) additional ordinary pieces live over \(F\) have died by selection, retain their scores too. All readings are on extensions of this same blocker. The extras total at most \(b/32+b/4+b/4+o(b)<b\) and fit before restriction. Restrict to \(F\) and these extras. This gives a short blocker for a strict ancestor available through \(t\), impossible. Thus in the no-stop case charge at least \(b/4\) ordinary deaths, each on a close prime initially farther than \(D\).

At least half the lines give one type. Each piece used on these lines was live after freezing and has frequency at most \(N/b\) on lines without an initial hit. Choose one original premise slot per distinct charged piece by closure, consistently across demands, and use its chosen color. It need not disappear before \(t\). For instance the guarded incidence total is \(\Omega(b^{3-z}/L)\) by (10) and (14). Dividing by \(N/b\) pays even for repeated partners under many different guards because each raw piece has its own frequency cap and slot. This gives per demand one of the two lower bounds
\[
    |C_i^{\rm ord}|\gtrsim b^4/(NL),\qquad
    |C_i^{\rm guard}|\gtrsim b^{4-z}/(NL).                             \tag{15}
\]
This is why deaths before the current outer list create no uncolored exception. Discarding all the old hits or using the final inner list as a joint blocker of the recorded lines would break the count.

**Alignment.** For \(i\ne j\) let \(S_p(i,j)\) be spanned on \(P_*\) by stitches using \(u\in W_{i,p}\) on \(P_i\), \(v\in W_{j,p}\) on \(P_j\setminus P_i\), arbitrary coordinates on the common erasure, and requiring difference weight at most \(2s_1\) on the intersection. Extend by zero. Define
\[
 r(i,j)=\sum_p\big(\dim(V^*_p+S_p(i,j))-\dim V^*_p\big),\qquad
             \bar r_{\rm in}=q^{-2}\sum_{i\ne j}r(i,j).
 \tag{16}
\]
This is 60S's quotient with a larger tolerance. Without inner additions it is zero by spread. For a common colored slot use the two approximants to that very row. The stitch errs on at most \(2s_0=D\) ordinary or \(2s_1\) partner edges. The common ordinary slots cost \(O((N/b)(r(i,j)+b^{1-\epsilon}L+qL))\) by (8), counting all sample erasures. For the partner slots restrict to \(P_0\). The increment over the original held rows is at most \(r(i,j)+O(qL)\) since the sample erasures are now absent. Hence (12) costs at most \(2Nb^{-4z}\) when \(r(i,j)\le k_*/2\).

Suppose both alternatives of (6) fail. Keep a majority type across demands, assigning empty sets elsewhere. There are \(O(N)\) colored slots. With \(m_x\) their loads, the diagonal costs \(O(qN)\). In the guarded case the fraction of ordered pairs exceeding \(k_*/2\) is \(O(b^{-4z})\) by (16). Squaring (15) by Cauchy and dividing by \(q^2 N\) therefore gives, according to type,
\[
 \frac{b^8}{N^4L^2}\lesssim q^{-1}+b^{-\epsilon}L+b^{-10z},
 \qquad\text{or}\qquad
 \frac{b^{8-2z}}{N^4L^2}\lesssim q^{-1}+b^{-4z}.                        \tag{17}
\]
Both are impossible since \(N\le b^{2+\epsilon/40}\) and \(z\ge\epsilon\). This proves (6). Only the pair mean remains conditional here. The construction uses no a priori sparsity of affine descriptions.

### Dense alignment with sharp orders

Here is a limit on improving (17) using only the stopped ledger, distance and diversity of the inner lists. Work at scale \(N=b^2\) in an algebraic model of slots. Fix any constant \(k\ge2\). Take \(r=\lfloor b/(8k)\rfloor\), \(M=b^2\). At each prime choose \(r\) independent dense unary rows whose entire nonzero span has weight at least \(|E(G)|/4\), also adjoining \(\lceil\log_2 q\rceil\) binary tag rows. Independent random tables suffice by a binomial tail and a union bound over \(\exp(O(b))\) combinations. Choose \(M\) coefficient columns in \(\mathbb F_p^r\), independently for the two primes, supporting the following simultaneous conditions.

1. Every set of \(j\le j_0=\lfloor c' r/L\rfloor\) columns is independent, for small constant \(c'\). For a fixed subset expose the columns sequentially, with failure bounded by the number of nonzero linear combinations times the probability of zero. The union bound costs \(\sum_{j\le j_0} M^jp^{j-r}=o(1)\).
2. Every dimension-\(d\) subspace contains at most \(8Md/r\) columns for \(d\ge1\). For \(d<r/8\) bound the union by \(\sum_d p^{rd}2^M p^{-(r-d)\lceil8Md/r\rceil}=o(1)\). Larger dimensions are automatic.
3. Even after removing half the columns these rows admit no 60S arity-\(k\) dictionary description at that prime.

To prove condition 3 use \(k(r+1)\le B\). Take a basis of the represented subfamily from its columns, of size at most \(r\). All representation vectors must be in their formal span, since a relation involving the basis and one more row uses at most \(k(r+1)\) dictionary positions and dictionary distance precludes any nonzero formal cancellation. Only \(kr\) token positions can be used. For any fixed half of the columns the number of possible coefficient matrices in the original \(r\)-space is at most
\[
             p^{kr^2}\big((kr+1)p\big)^{kM/2}                         \tag{18}
\]
for even \(M\) (round up the half otherwise). Project the dictionary rows linearly onto that space and count the images and all sparse descriptions. This bound times \(2^M\) is \(o(p^{rM/2})\), for fixed \(k\). Thus no half is so represented. This argument also works for a prescribed growing \(k\le L\) with this choice of \(r\), at the expense of a factor \(k\) in the ledger density.

At zero purchases the ledgers at either constant radius can stop with \(\tau=C N/b\) for fixed \(k\). Indeed for an enlargement of dimension \(d<r\), more than \(d\) independent original rows approximated within \(K\) would give a nonzero combination of weight at most \(K(d+1)=o(n)\) by canceling the approximants. Apply condition 2 to their actual span. Take \(q\) lists reading the common basis at both primes with zero answers, and force different words on \(\lceil\log_2 q\rceil\) additional private binary directions, chosen in the same distance space by the same union bound. These lists are incompatible in pairs, individually admissible by spread and saturation. On each of the \(M\) paired rows choose a table with full projections excluding \((0,0)\), e.g. the complement of that point. Each is live initially, then dead everywhere. All can use the binary color. Including the shared tag as inner rows gives exactly \(r(i,j)=2r+\lceil\log_2 q\rceil\) on the full free region by distance. The pair intersections have size \(M=\Theta(\tau r)\) and the Cauchy step is exact for those \(M\) slots. Varying all tag answers does not reduce the shared spans. This is an obstruction to extrapolating from those data alone. It supplies neither a closed proof nor paths satisfying the selection algorithm.

### Finite verification and mutation audit

[The probe](probe_seam63s.py) uses only Python integers, rational numbers and standard-library combinatorics. The finite checks do not certify the asymptotic probability estimates, the imported games, or existence of the proposed geometry in actual proofs.

* The lift checks all 25 slope triples, all 125 local words and five triangle circulations with a specified charge and mixed orientations. The pretest checks every residue and both literal increments. There are 8,166 finite gap cases and 255 nonempty advice cells. The price checks include the 62L-A free columns and all five slacks, depths 3 through 42 and exact guard and entropy margins.
* Both prime supports with coefficients are checked separately on 1,554 tuples. Ternary-length tuples also get all 46,656 coefficient and input combinations. All 64 tables are reconstructed after stripping inessential projections. A single original sample is tested on both orientations at every core value, including a nonempty omission, boundary equality and an adversarial omission of all winners. The segment fixture covers 4,096 words.
* The dense fixtures have incompatible tag answers, a common rank-two span, ordered collisions with equality, shared erasure, 275 oriented stitch tests and 256 post-sample lift cases. A small overlapping certificate tree has exact expected weight \(51/32768\) and tilted weight \(15/128\).

Run from the repository root on Core 5.

~~~sh
p=rhofloor/sketches/blueprints/seam_63s_beyond_split_flow_frege_and_dense_res_mod6/probe_seam63s.py
taskset -c 5 python3 "$p"
taskset -c 5 python3 -O "$p"
taskset -c 5 ./tools/mutate "$p" --seed 63 --limit 10 --check-opt --data-checks
taskset -c 5 ./tools/mutate "$p" --seed 63 --limit 10 --check-opt
~~~

Both baselines exited zero with empty stderr and identical 230-byte stdout, SHA-256 `035f4bd4fea9d36794e6e9c60194569ec6f1b1f0fcdcd9c621dc147224bc16b8`. The data mode runs the complete witness hook in place of sampling source edits. All 13 corruptions failed first at their intended obligations in both modes. The separate source run killed 10/10 by exception in each mode. During development surviving changes exposed slack-only tests of the tree price and entropy, a shortened omission range, a changed damaged coordinate and a weakened tail price. I separated the LaneS checks, pinned exact margins, domains and the number of damaged coordinates, and removed the redundant symmetric-difference alternative on disjoint sets. This is a sampled audit.
