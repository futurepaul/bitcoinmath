# Seam 60S · Splitting a flow across three layers and sampling unequal prime supports

Stage 1 mathematical proposal for audit, base `3c654bfbd`. [Finite checks](probe_seam60s.py). Let \(L=\lceil\ln(2n)\rceil\). I get three results on the 47S family.

* **Frege.** Dense edits on every horizontal layer and all verticals can give the pure depth-three bound \(\Omega((n/L^4)^{3/2})\). The sufficient test counts residual pairs **after** splitting and allows a common low-dimensional space of inner scores. The original rows can have linear rank on **each** layer. The argument works at every fixed depth. I also give a linear-line, linear-gate obstruction for all the short routings of this form, even with all the inner recurrences supplied.
* **Closed affine proofs.** For arbitrary coefficients over six I get order \(\Omega(b^{2+1/(1024k^4)})\) with \(b=\lfloor B/(256k)\rfloor,\ B=\lfloor cn/L\rfloor\), under the sparse-distance hypothesis below. This covers **all fixed arities**, and growing \(k\) with \(b^{1/(1024k^4)}\ge L^{16}\). It allows nearly quadratic many distinct exceptional names. The two prime dictionaries can be different.
* **Arbitrary affine rows.** I give a version of the witness-dimension bound in which the common preparation, including frequency pruning, contributes at most \(O(b_0^{1-\epsilon}L)\) to pair cost, \(b_0=\lfloor B/256\rfloor\). There is no hypothesis on the rank or number of rows erased during the initial purchases. The test still needs control of inner overlap and, for general mixed tables, of uncolored losses.

These results do not prove an unrestricted pure superlinear Frege bound, an unrestricted superquadratic affine bound, a superpolynomial bound or a class separation.

## Conventions and imported facts

I use [47S §§2–3,5](../seam_47s_unstructured_dense_parity_res_mod6_ac0_6_frege/SEAM_REPORT.md), [48S §2](../seam_48s_superquadratic_res_mod6_and_joint_dense_ac0_6_frege/SEAM_REPORT.md), [56S §§3–6](../seam_56s_retractable_frege_lines_and_multidemand_res_mod6/SEAM_REPORT.md), [58S §§3–6](../seam_58s_unrestricted_pure_frege_lines_and_companion_multiplicity_res_mod6/SEAM_REPORT.md) and [59S Loops 1–6](../seam_59s_dense_pure_frege_lines_and_mean_dim_res_mod6/SEAM_REPORT.md). All expansion, routing and game inputs below concern those local results.

Use the explicit simple cubic expanders \(H\) of 47S, with constant expansion and bounded successive size ratios. Orient \(G=H\square K_3\). Each edge label has five indicators with the positive clause and binary exclusions, \(n=5|E(G)|\). Forbid each incident word with incorrect out-minus-in boundary by the clause of its five negated indicators. Over \(\mathbb F_5\) the required boundary \(\beta\) is one unit. The total is impossible, but \(\beta-1_x\) is feasible for every vertex \(x\) by tree elimination. Set fresh bits to zero keeping syntax. Prune unused nodes, direct edges toward conclusions and finish at false.

Frege uses NOT, set OR and multiset residue tests for \(q=2,3,6\). Expand AND by De Morgan and count OR and test depth. Identify double negatives and singleton OR consistently. Empty OR is false. Use inputs, excluded middle, weakening by adding a disjunct or enlarging the top disjunction, cut on complementary formulas retaining the union of the contexts, the two whole-line merges \(\bigvee(\{\bigvee\Gamma\}\cup\Delta)\leftrightarrow\bigvee(\Gamma\cup\Delta)\), correct signed empty tests and the append axioms. For \(X=[U=j],Z=[U=j-1],Y=[U+E=j]\) these are the expanded equivalence \(Y\leftrightarrow((X\land\neg E)\lor(Z\land E))\) as the AND of implications, or
\[
 E\vee X\vee\neg Y,\quad E\vee\neg X\vee Y,\quad
 \neg E\vee\neg Y\vee Z,\quad \neg E\vee Y\vee\neg Z .                 \tag{1}
\]
There is no internal reassociation. An edit is a used append child \(E\). Put \(D=\min(P,G_{\rm gate})\) for lines including axioms and distinct syntactic gates.

In the affine system a line is an OR of arbitrary tables of affine scores over six on Boolean bits. Count used nodes, including sources. Allow inputs, Boolean alternatives, true constants, permutation, contraction, weakening, deletion of false constants, unary and binary affine images with table containment, enlargement, splitting, collecting and cuts on disjoint tables. In general use zero to two premises and at most 256 marked occurrences **including outputs**. The conjunction of marked premise disjunctions must imply the marked output disjunction on the whole Boolean cube. An absent premise gives no condition. An empty marked disjunction on a present premise is false. Preserve the union of unmarked contexts up to contraction and weakening. Inputs are separate. Every name anywhere in a closed refutation has a premise mark, by first disappearance on a path to false. This remains true when some copies travel as context.

## Loop 1 · Three simultaneous copies of one flow

Orient horizontal edges consistently with \(H\), translating tables by reversal when necessary. Choose \(\alpha\in\mathbb F_5^3\) with sum one, and arbitrary shifts \(d_{ei}\) summing to zero over the layers of each base edge. These choices may depend on the proof. For a base flow \(x\) put
\[
 y_{ei}=\alpha_i x_e+d_{ei},\qquad
 \partial_G y(v,i)-\beta(v,i)
    =\alpha_i\big(\partial_H x(v)-\beta_H(v)\big),\qquad
 \beta_H(v)=\sum_i\beta(v,i).                                        \tag{2}
\]
Indeed choose the vertical boundary \(\beta(v,i)-\alpha_i\beta_H(v)-\partial_H d_i(v)\) on the triangle. Its sum is zero. Thus all verticals can be fixed, even with nonzero shifts. The three copies of the defect are harmless because every checked vertex needs only its own base equation.

Here is the syntactic test. For a literal modular gate (a residue test with only literals or constants as children), fold its **inner score** by (2). At each prime dividing the modulus this is a sum of unary tables on base edges plus a scalar. Normalize tables by subtracting their value at zero. Choose common spaces \(V_p\) of such rows with summed dimension \(r\). Subtract from each folded row any member of its space and mark the base edges of the residual, using the union at the needed primes. Choices are consistent for the same gate. In a nonliteral edit stop at these gates, using only these marks. Elsewhere mark the base edge of each horizontal literal with nonzero layer multiplier. Verticals have no marks. Count \(M\) distinct unordered pairs of different marks in the same edit, over all edits together. This convention works for all depths. Literal appends have no pair. Define
\[
 m=h-2,\quad g_j=2^j-1,\quad s=1+\frac{1}{1+g_m+g_{m-1}},\quad
 T=\frac{n^2}{(n+M)L^2}.
 \quad r\le c_h T/L\ \Longrightarrow\
 D=\Omega_h\big((T/L^2)^s\big).                                      \tag{3}
\]
In particular if each edit leaves at most \(w\ge1\) marks then \(M=O(w^2D)\) by the separate line and gate counts on append children. Under the same rank condition this gives \(\Omega_h((n/(w^2 L^4))^{2s/(1+s)})\). If there is at most one mark per edit the stronger \(M=0\) conclusion applies.

For an example take \(\alpha=(2,2,2)\), zero shifts. One may put an arbitrary unary function over six on each horizontal triple with multipliers \((1,1,4)\) respectively. The sum vanishes modulo six, even for full support on all three layers. More generally the binary tables must sum to a constant and the ternary tables must sum to a constant, apart from the allowed space and marks. In particular arbitrary repeated ternary tables disappear. A family of ternary rows with coefficient matrix \(I+\mathbf1\mathbf1^\top\) on one indicator per base edge, repeated on the three layers, is everywhere dense and has rank at least \(|E(H)|-1\) on each. Offsets allow independently translated copies. Other gate arguments, contexts and sharing have no size charge.

Equivalently, a family with \(D=O(n)\) would have to defeat **every** split and space choice. For each choice either \(M=\Omega_h(n^{2-1/s}/L^4)\) or \(r=\Omega_h(n^{1/s}L)\), with constants also depending on the linear size bound. Indeed below a sufficiently small constant times the first threshold, (3) would exceed that bound unless its rank premise fails. At depth three these two thresholds have powers \(4/3\) and \(2/3\) respectively.

**Routing and payments.** Use the 59S Loops 1–2 construction with \(t\asymp c_1 T\) clouds. Only the regime \((T/L^2)^s> n\) matters, since the near-solution at each vertex forces a different input there and its distinct positive OR root. Independently disable base edges at a small constant rate and trim as in 48S. Use the subdivided cube clouds with four strands per neighboring cloud. Subdivide each hidden edge into three links with independent uniform placements and independent conditional lazy walk bridges of length \(O(L)\) in the trimmed base. Forbid common sites and contacts with the endpoint sets of a counted pair **between nonincident links**. The bridge density bound of two against stationarity gives \(O(t^2L^2(n+M)/n^2)\) expected cloud losses. As in 59S, discard implicated clouds and keep the giant. Median arms in endpoint bunches and trimmed middle paths give internally disjoint paths. All links used for two disjoint hidden edges are nonincident even after the arms change links. Thus the active marks of an edit see only mutually incident hidden edges, hence one star by triangle-freeness.

Take \(x\) equal to a fixed base flow of boundary \(\beta_H-\pi_*\beta'\) plus the signed path transport of hidden labels of charge \(\beta'\), where \(\pi\) maps hidden vertices to medians. Then the discrepancy on the right in (2) is the corresponding copy of \(\pi_*(\partial' z-\beta')\). On disabled edges only, add independent uniform triples of sum zero to \(d_e\) and adjust the triangle solutions accordingly. Give the triangles independent uniform circulations. On a disabled edge \(x_e\) is constant after routing. Hence the additional shifts change only scalar terms and the transported basis remains valid. A literal OR on \(u\) different original bits includes either \(\Omega(u)\) different horizontal base edges or \(\Omega(u)\) different triangles. In the first case choose one literal per edge and use the disabled edges, in the second condition on all horizontal choices and use one per triangle. Each trial has conditional probability at least \(1/5\) of a true literal when fixed by this experiment. Integrating the disabling pattern without conditioning on routing success gives probability \(\exp(-\Omega(u))\) of success without a fixed witness. Merely copying a base near-solution without this randomization would not give that argument.

Use the 59S signed-weight support game on the surviving graph. Its exact inputs here are extension and restriction for at most \(B_t=\lfloor c_2t/L\rfloor\) readings, local balanced values on a bounded number of stars, and linear identities for sums of star tables including scalars at either prime. No global simultaneous realization of all these sums is used. Read the transported bases of \(V_p\) permanently using at most \(B_t/16\) readings by choice of \(c_h\). A folded test now agrees on joint readings with a local table whenever its marks are on one star. In particular appending a literal to such a score still gives the exact increment, by the **full** literal sum identity with that test. Keep its full sum even if one of its neighboring tests uses a different representative. Above literal tests, locality passes to all children. Appended nonliterals thus contribute single-star tables with all multiplicities. Every modular subtotal costs one reading.

For clarity the replay of 59S Loop 3 applies as follows. Flatten positive root ORs up to the first false. Keep local tables exactly, coalescing local flat names by depth, kind, domain and table, preserving syntax in sums. After the payments this costs \(O_h(t)\) classes, boundedly many within one star. Literal score gates declared local by the new test are leaves for this accounting, with literal children still retained. Activate both signs of pivots, excluded-middle arguments, the inspected bounded templates and intermediates, endpoints, empty tests and edits. Keep all literal, local and ever-edited coordinates at their modulus. Other nonliteral flat names can be false when passive, since contexts copy them and all complement tests are active or local. Local endpoints keep their whole subtotal. Only \(O_h(D+t)\) keys matter by activations per line or distinct gates. First-layer nonlocal ORs of interest are prelisted by syntactic activation, and newly local ORs are read directly. Thus under a contrary polynomial bound the initial costs have bounded second moment and simultaneous maximum \(O(L)\) on successful trials with high probability.

Set \(X=B_t/L,\ J_j=\lceil X^{g_j(s-1)}\rceil\). At stage \(j=1,\ldots,m\) scan each distinct lower flat candidate for depth-\((j+1)\) ORs once. For stored cost \(a\) buy a live truth on a fresh coin of probability \(\min(1,a/J_j)\). A free truth witnesses immediately. Store the witness or the remaining live expansion and complement. Dead omissions remain impossible on extensions. Survival times \((1-1/J_j)^{-\text{live exposure}}\) is a supermartingale by the coin inequality, exposure counting attempted cost before a witness. This gives second moments \(O_h(J_j^2)\) and simultaneous maxima \(O_h(LJ_j)\). The mean bill at a stage is \(O_h((D+t)J_{j-1}^2/J_j)\). Stop on failed maxima or crossing \(B_t/8\), counting that attempt and killing aborted potentials. For \(D<\eta X^s\), Markov gives a completed outcome since \(t=o(X^s)\) and
\[
 s+(2g_{j-1}-g_j)(s-1)=1,\qquad s+(g_m+g_{m-1})(s-1)=2.            \tag{4}
\]

With permanent list at most \(B_t/2\), remove lines containing a forced true name. Some line in the unhit ancestry has live mass \(>\lambda B_t\) for small fixed \(\lambda\). Charge lower and direct modular names their lists and top negative ORs their largest single witness cost. Otherwise walk back from false keeping falsity certificates, reading the pivot and rebuilding the chosen side before forgetting. A false negative keeps one true witness. A hit side contradicts that hit on a joint test. Merges preserve the flat set. Deep nonpositive names cannot first arise structurally or in a nonsingleton disjunction, with the whole expanded equivalence handled by its two children as in 59S. Its scratch is \(O_h(LJ_m)\). At sources use (1), the increment identities, or (2) and local balance, so the walk cannot finish.

There are \(O_h(D)\) different initially large flat sets by their positive roots and lines. Follow a path to false skipping repetitions by last occurrence. For the larger of the two mass parts the per-step loss and single-name hit cost are \(O_h(LJ_m),O_h(LJ_{m-1})\) respectively for lower and direct names, interchanged for top negatives. A positive pivot cannot remove a large expansion of top names. On a segment of small constant times \(B_t\) divided by the loss bound, at least half the chosen mass survives in common by counting first losses. Hit one such name permanently. This eliminates disjoint sets at total cost \(O_h(DL^2J_mJ_{m-1}/B_t)=O_h(\eta B_t)\), contradicting finiteness. This proves (3).

**Attack.** A repeated binary table on three copies survives. Even with nonlinear splitting, making every repeated six-valued indicator count constant modulo six on three labels would fix the exact histogram and hence their sum in \(\mathbb F_5\). Also, buying the rank of the outer truth functions and buying the rank of inner score corrections are different operations. The latter payment occurs before the truth table is taken.

## Loop 2 · A linear-size prefix obstruction

Fix any constant route length bound \(C L\) per hidden edge. The following depth-three collection of append axioms has \(O_C(n)\) lines and gates. It defeats **every** split (2), shift choice and Loop 1 routing with \(t/\sqrt n\to\infty\) and a constant fraction of intact clouds. This tests the representation alone. The collection is satisfiable on every input by true gate values.

Write \(v=|E(H)|\). Choose a constant number of permutations of these edges so that for every simple cycle of length at most \(8CL\), in at least one permutation all cycle positions have pairwise gaps and distances from \(0,v+1\) greater than \(\lfloor\sqrt v\rfloor\). For a fixed cycle failure in one random permutation costs \(O_C(L^2/\sqrt v)\) by counting position pairs. There are \(v^{O_C(1)}\) cycles by degree. Use a constant number of independent trials and the union bound. One deterministic specification is to fill permutation positions by minimizing the conditional expected number of failed cycles, using exhaustive averages if necessary.

For each permutation, layer \(i\) and label \(j\), first build the binary parity of the indicators for \(j+1\bmod5\) on **every** horizontal edge of the product. Then append the indicators for \(j\) on layer \(i\) in permutation order. Append the initial dense odd test and every subsequent odd prefix as children of a ternary chain. Supply all residues and all four clauses at every inner and outer step, starting each chain at empty. Every edited parity has nonconstant unary support everywhere horizontally, since two different indicators still give a nonconstant parity. Only gates and lines are counted.

Take a subdivided square in each intact cloud except the defect cloud, and vary its circulation independently by zero or one from a baseline near-solution. Its base image is a simple cycle, vertex-disjoint from all the other chosen cycles. Each star sees at most one switch. On a layer with \(\alpha_i\ne0\) each such cycle has at least one edge whose two labels differ. Choose a distinguishing \(j\) and a good permutation per cycle. By pigeonhole one chain accounts for \(a=\Omega_C(t)\) switches. Freeze all others. On the resulting binary cube let \(s_u\in\mathbb F_2^a\) be the nonconstant coefficient vector of the inner score at stage \(0\le u\le v\). Each transition changes at most one coordinate. Each selected coordinate toggles at least once. For **either** fixed bit \(c\) it spends at least \(\lfloor\sqrt v\rfloor\) stages different from \(c\), by the gaps before and after its first toggle.

If \(s_u=w_u+e_u\) with \(w_u\in W\) and \(\operatorname{wt}(e_u)\le1\), then all changes \(w_{u+1}-w_u\) have weight at most three. A basis of those changes uses at most \(3\dim W\) coordinates. Off them \(w_u\) is fixed. Summing the gap inequality gives
\[
     (a-3\dim W)\lfloor\sqrt v\rfloor\le v+1 .                         \tag{5}
\]
Thus even a space chosen **after** routing that makes every inner score local must cost \(\Omega_C(t)\). This applies directly to star residuals from (3) restricted to this cube.

This also bounds the outer rank, even if the initial support is large. Let \(R\) be the number of distinct visited supports of size at least two. Take \(W\) in (5) spanned by their binary vectors. A large vector represents itself, and every other vector is an allowed error about zero. Thus \(R=\Omega_C(t)\). On the switch cube the ternary truth functions of these odd tests are signed Walsh characters up to a nonzero factor and a constant. Distinct characters are independent over \(\mathbb F_3\) by orthogonality since \(2^a\) is a unit. Star scores lie in the span of the constant and singleton characters. This proves the same obstruction for the actual outer functional rank modulo local scores. All local balance reductions hold on this cube away from the fixed defect cloud, which contributes constants.

**Attack.** A prefix argument counting changes alone fails for successive excursions \(0,e_i,0\). The guard against this is spacing in a constant family of orders, including both ends. The proof covers neither very small hidden graphs nor arbitrary dynamic reinterpretations of partial chains.

## Loop 3 · Separate prime coordinates and two degrees

Return to the original 47S affine game. A reading returns a full CRT score with either prime optionally set to zero. Write \(B=\lfloor cn/L\rfloor\) with sufficiently small fixed \(c\). At prime \(p\) use a dictionary of normalized unary rows such that each nonzero combination of at most \(B\) positions has edge weight at least \(|E(G)|/4\). The two dictionaries can be unrelated. Require, except for \(R_{\rm exc}\) distinct premise-marked names, that each essential prime row is a linear combination of at most \(k\) of its dictionary rows with arbitrary coefficients. This includes all arity-\(k\) scores over six on a common CRT dictionary. Throughout use
\[
 \begin{aligned}
 k&\ge2,\qquad b=\lfloor B/(256k)\rfloor,\qquad
 R=b^{1/(1024k^4)}\ge L^{16},\qquad R_{\rm exc}\le b^2/R^2,\\
 &\hspace{30mm} N=\text{order of a closed refutation}\quad
                  \Longrightarrow\quad N=\Omega(b^2 R).
 \end{aligned}                                                        \tag{6}
\]
In particular this is \(\omega(n^2)\) since \(n=O(bkL)\) and \(k\le L\) eventually. This is an arity extension. For pairs the 59S exponent is better. Such dictionaries of any fixed polynomial size exist with \(c\) sufficiently small by the random-row argument of 56S.

Fix one description per name. Absorb scalars in the table. Split a dictionary event into at most six CRT points on the essential primes. Remove inconsistent constant equations and vacuous tests, decide constants, normalize equations (first nonzero coefficient one), and coalesce duplicates as sets throughout. In particular remove inessential projections **before** asking for rows. Each remaining piece, called a raw name, is one prime equation or the conjunction of two on opposite primes. Each exceptional predicate remains one raw name. Such a piece takes one CRT reading. The equivalence with the original OR is used only on joint one-hot readings. At most \(C_0=1536\) raw names disappear per step, and at most \(C_0 N\) occur anywhere by closure. A token is a prime and a dictionary index. A token used on one side does not sample any value on the opposite side. We count \(O(kN)\) active tokens regardless of the size of an unused pool. Live means true on some admissible extension, dead means no such extension exists. The list for a piece may read a single affine combination even if its dictionary description is long.

I recall the proximity details needed in the proof. For a list \(H_0\), normalize unary rows at label zero, omitting the scalar. A prism comprises the triangles over a base edge and its three horizontal links. Remove the largest set maximizing \(AL\) times the summed dimensions supported on the set minus its size, a row touching **every** prism containing a nonzero edge. Write \(K_{H_0}\) for the union of remaining prisms. This deletes \(O(|H_0|L)\) edges. The sets removed are nested for increasing lists, by supermodularity of supported dimension and monotonicity of its increment under enlarging the ambient space (pass to the quotient). The projected row spaces have spread \(AL\), meaning any pair of subspaces touches at least \(AL\) times the sum of dimensions in prisms. Otherwise adjoin their supports. Use \(A\) large even at spread \(AL/16\).

Use 47S §3 saturation on this union. A nonzero character touching \(j\) prisms contracts by \(\gamma^j\), \(\gamma<1\), from disjoint prisms and the two cycles meeting only on one edge. The clock estimate sums these errors to at most \((1+2\gamma^{AL/16})^{2B+4}-1<1/2\). Thus any tuple satisfying all projected linear relations with nonfree labels held is possible at each feasible boundary, including on a disconnected union. Admissibility means realization with defect in the free giant. Defect movement and saturation give realizations anywhere in that giant. Intersecting giants gives restriction and extension. In particular any ideal words on an affordable token sample are admissible, by distance and spread already on the full graph. We sample before any other reading.

Call a row close at \(H_0\) if its restriction to \(K_{H_0}\) is within \(C_1 L\) edges of the held span at its prime, for a sufficiently large constant. Only lists of length at most \(10b\) are used for this test.
* If a nonempty piece is dead (cannot be true on an extension), some needed row is close. If its guard equation on one prime can still be true, then the opposite partner row must be close. For the first fact, adjoining only the needed rows if all far preserves spread \(AL/4\). A violating pair of subspaces of total dimension \(d\) intersects the old spaces in at least \(d-2\), so \(4(d-2)<d\), hence \(d\le2\). A new direction at one prime would give closeness by scaling. Saturate at a defect common to the old and enlarged giants. For the second fact realize the guard with defect also in the giant for the extra queries. On the old free union restore spread \(AL/4\) for the held rows plus this **single-prime** guard by maximizing \(AL/4\) times further rank loss minus deletions. Old rank loss is at most deletions divided by \(AL\), so only \(O(L)\) further prisms go. Keep their lost labels at that realization. The opposite prime gained no held row. A far partner would remain far enough to add at spread \(AL/16\) and saturate at the same boundary, a contradiction.
* At the end \(J\) of a nested run all earlier close rows are still close. Per prime the coefficient vectors of all close dictionary equations of arity \(\le k\) have rank at most \(|J|\). Cancel approximants for \(|J|+1\) independent vectors to get a nonzero combination on at most \(k(|J|+1)\le B\) positions with weight \(O((|J|+1)L)\) including the common erasures, contradicting distance for small \(c\). Thus all their tokens together number at most \(k|J|\) per prime.
* More precisely if \(F_1\) consists of a token sample of size \(\le b\) followed by \(\le f\) other readings, **off the sample** the close equations at \(F_1\) use at most \(kf\) tokens per prime. Cancel just the additional readings for \(f+1\) independent projected vectors. Subtract the sampled coordinates too. The relation remains nonzero off sample, using at most \(b+k(f+1)\) tokens, with weight \(O((b+f+1)L)\). This argument bounds a union of supports by taking a basis, even when the equations have no private coordinates.

Suppose \(N<b^2R\), so \(N\le n^3\). Degree counts different dictionary raw names using a token. Use independent uniform values and independent inclusion for each token, with
\[
 \begin{array}{c|c|c}
 \text{set}&\text{degree strictly above}&\text{inclusion probability}\\ \hline
 I& b/R^2 & p=R^{-4}\\
 I'\setminus I& b/R^{100k^2}&p'=R^{-128k^2}
 \end{array}
 \qquad f=\lfloor b/R^{64k^2}\rfloor .                               \tag{7}
\]
Here \(I'\) includes \(I\). All other tokens stay unsampled. Expected cost is \(O(kb(R^{-1}+R^{1-28k^2}))=o(b)\) by summing degrees. Require at most \(b\) tokens.

The partition of dictionary pieces is as follows in priority order.

1. If every token belongs to \(I'\), use the short trees below.
2. If one equation uses only \(I\), call it the guard \(A\). Its opposite partner \(Q\) contains a token outside \(I'\). Use the orientation of the guard prime.
3. Every equation of the remaining piece has some token outside \(I\).

**Attack.** In \(z_1+2z_2+4z_3=0\) only the first token occurs at two. A false binary condition may kill many such pieces, without a single rare ternary token being close. A star of distinct guards attached to one repeated partner also defeats a claim of independent partner rows. The next loop samples guards and explicitly accounts for all partners already close after a first pruning.

## Loop 4 · A sample uniform over later blockers and path differences

**Short trees.** On each original line make a decision tree for the first class, before sampling. At depth \(i\) batches, at most \(q_i\) tokens have been read on a path, \(q_0=0\). Substitute those values and decide constants. Take a maximal disjoint packing of the remaining token supports, stopping at
\[
 r_i=\left\lceil 1000(q_i+L)(p')^{-2k}\right\rceil,\qquad
 q_{i+1}=q_i+2k r_i .                                                 \tag{8}
\]
At the threshold use a provisional true leaf. Each packed residual succeeds fully sampled with probability at least \((p')^{2k}/6\), independently, since each surviving equation has a nonzero coefficient at its own prime. This is for a prescribed branch, without conditioning on the branch being followed. Union bound over at most \(3^{q_i}\) nodes at a level and all lines succeeds with probability \(1-o(1)\). Otherwise read the whole packing. Every residual loses at least one token, so \(2k\) batches suffice. In fact \(q_{2k}\le L(Ck)^{2k} R^{512k^4}=o(b)\). On any blocker a compatible path must give a false certificate, since a provisional true leaf has a sampled witness. Here and below a blocker of a line is an admissible list over which none of its names is live.

**Guard experiment.** Work with one orientation at a time. Condition in the ideal experiment only on the sample and words at the partner prime. For any set \(C\) of at most \(kf\) additional unsampled partner tokens and any assignment to them, call a partner decided if its support is contained in this set and the partner sample. On a line remove pieces with decided false partner. If the remaining guards together use at least \(b/64\) distinct tokens, form the following deterministic subfamily.

Choose one incident piece per guard token and deduplicate. There are \(m_0\ge b/(64k)\) different pieces left, each owning a different guard token in its support. Compute guard degrees just in these \(m_0\) pieces. Consider the \(2k\) bands
\[
          (D_j,D_{j+1}],\qquad D_j=R^{8kj},\quad 0\le j<2k.            \tag{9}
\]
Some band meets at most \(m_0/2\) pieces, by counting at most \(k m_0\) incidences. Use the first such band, \(D'=D_j\). Remove these pieces and those whose owned token has degree \(>D_{j+1}\). There are at most \(k m_0/D_{j+1}\) of the latter. Treat **all** tokens above the band as a core, size at most \(k m_0/(D'R^{8k})\). At least \(m_0/3\) pieces remain, each with a nonempty light part of degree per token at most \(D'\). Group by light arity and retain a largest group \(\mathcal P\) of size \(m'\ge m_0/(3k)\), light arity \(1\le l\le k\).

For each core assignment call a piece a winner if its light part is entirely sampled and makes the guard true with that assignment. Use \(p_g=2\) or 3 for the guard prime. Each indicator has mean \(\rho=p^l/p_g\). Put \(\mu=m'\rho\). The following two properties hold simultaneously for **all** these choices.
* There are at least \(\mu/2\) winners.
* For every other original line whose raw set omits at most \(C_0 d\) pieces of the first line, at most \(\mu/8\) winners are omitted, where \(d=\lfloor b/(10^6 C_0 k^2)\rfloor\).

Indeed color the overlap graph of the light parts greedily with \(a\le1+kD'\) colors. For a subfamily count \(X\) of mean \(\nu\), independence inside each color and Hölder give
\[
 \mathbb E\exp(\theta X/a)\le
             \exp((e^\theta-1)\nu/a),\qquad
 \frac{\mu}{a}\ \ge\ \frac{c_3 m_0}{k^2D' R^{4k}}.                  \tag{10}
\]
Apply Markov at \(-1\) to all winners and \(+1\) to omissions, whose mean is at most \(\mu/64\) since \(C_0 d\le m'/64\). Both failure probabilities are \(\exp(-\Omega(\mu/a))\). There are only \(O(kN)\) tokens in use. The log of the number of set and word choices for \(C\) is \(O(kfL)\). For each of these and line pair, the log of the number of core assignments is at most \(k m_0\log 3/(D'R^{8k})\). Both are \(o(\mu/a)\), uniformly, since \(D'\le R^{16k^2}\), \(f\le b/R^{64k^2}\), \(R\ge L^{16}\). For the varying core sizes first sum over words of that core using its own bound, then over the remaining choices using the uniform minimum. Polynomially many line pairs are harmless. Removing the conditioning and taking both orientations, (8), and the affordability check together gives a single successful sample. Realize it by the token distance hypothesis.

**Attack.** A family \(A_i=[x_0+x_i=0]\) has many owners but the full guards might all miss because \(x_0\) was unsampled. The core in (9) handles that case. A union bound over words on an arbitrary linear-size core would fail. The empty band after thinning pays for the words by the factor \(R^{8k}\). Nor would a tail bound for one predetermined path suffice. Only endpoints and set differences were prelisted, with no restriction on how a path is chosen.

## Loop 5 · Two prunings and one compressed blocker

For a permanent list use the available ancestry of a blocked target, traversing backwards through lines individually blockable over that list with total length at most \(3B/4\) (the deadline). Availability shrinks with added readings. At a blocked head read the bounded marks, using original predicates as well. At least one premise is blocked on those answers by context retention and the Boolean implication on a joint realization. There is no blocked input or zero-premise source. When every available line has at most \(b\) live raw names, recompress each blocker to the permanent list and these readings by extending it and restricting. This leaves slack to read the marks at each next step. Thus for permanent lists below \(B/4\) a wide available line exists. A hit keeps one live raw name true and eliminates every line containing it. This uses the closure of the proof, even for hits far from the final line.

Starting over the sample, while any live raw name occurs on more than \(N/f\) available lines of false, hit it. This uses at most \(f\) readings, giving \(F_1\). Repeat with cutoff \(N/b\), at most \(b\) further readings, giving \(F\). Both frequency caps apply to names live at their respective stopping lists on their respective remaining ancestries. Take the earliest line \(t_0\) there at \(F\) admitting **any** blocker with at most \(b\) extra readings over \(F\). False qualifies. Keep such a blocker. Every strict ancestor subsequently used through this line fails this compression test.

At a current inner list \(H_0\), call a line large if it has more than \(b/4\) live raw names or if **some** experiment of Loop 4 on it has more than \(\mu/4\) live winning pieces. The latter test only concerns the corresponding raw names. It does not require simultaneous realizability of the core guess. A large line exists in the available ancestry of \(t_0\), which itself is blocked. Walk toward \(t_0\) from the last large line on such a path. For each of the next \(d\) steps the difference from that large line omits at most \(C_0d\) raw names, regardless of reintroductions. In the ordinary case fewer than half the live witnesses disappear. In the other case the second winner property gives the same conclusion. Thus \(t_0\) cannot be reached that quickly. By averaging some live name occurs on at least half these \(d\) small lines. Hit it and record just those lines. Repeat \(b\) times **retaining all hits**. This gives
\[
 |\mathcal Y|\ge bd/2=\Omega(b^2/k^2),\qquad |J|\le 10b              \tag{11}
\]
for different recorded lines and the final list. Each recorded line has its own deadline blocker extending its selection list before the hit. It need not have a blocker at \(J\).

On such a line extend its own blocker in the following way. At both primes take \(C\) equal to the union of off-sample supports of equations close at \(F_1\), as in Loop 3. Read these \(O(kf)\) tokens. For each orientation decide partners and form the experiment of Loop 4 when the guard union is large enough. Read its core on this same extension. There are at least \(\mu/2\) winners for that word. Each winner's guard is now true. A decided partner cannot be true on a blocker, and false ones were removed. Thus every winning partner has a token outside the sample and \(C\), so is far at \(F_1\). The guard reading is feasible over \(F_1\). Directional proximity shows the piece was live at \(F_1\). At most \(\mu/4\) winners are live at selection, since the recorded line is small. Every other winner is dead there with a feasible guard, hence has a close partner there and at \(J\).

This gives at least \(c_4 b/(k^2 R^{4k})\) different losses per such line. Over both primes there are only \(O(kb)\) tokens on close rows at \(J\). Each partner in question has a token outside \(I'\), so the first frequency cap bounds all these incidences by
\[
 O\left(k b^2 R^{-100k^2}N/f\right)
 =O(k b^3 R^{1-36k^2})
 =o\left(|\mathcal Y|\, b/(k^2R^{4k})\right).                          \tag{12}
\]
This counts **raw** names, including all repetitions of a partner across different guards. Thus on all but \(o(|\mathcal Y|)\) lines the remaining guards use fewer than \(b/64\) tokens in each orientation. Choose and retain one such blocker extension per good line. No conditioning of the sampling law on these choices is necessary.

There is a second count. For a name live at \(F\) but dead at selection with a close row seeing a token outside \(I\), or for any exceptional loss, total incidences are
\[
 O\left((k b^2/R^2+R_{\rm exc})N/b\right)
       = O(k b^3/R)=o(|\mathcal Y| b).                                \tag{13}
\]
Use the second cap. Fix a good line with \(o(b)\) of these losses. Continue its blocker to read the remaining guard tokens, the false path of (8), one score per live raw name at selection and one per loss counted in (13) on that line. All new readings including \(C\) cost at most \(b/4+2b/64+o(b)<b\). They fit over the deadline blocker before restriction.

Keep only these extra readings and \(F\). Decided false partners and false guards remain certified. If a remaining guard is true for a piece dead at selection, its partner is close by directional proximity, so the piece was covered by (13) or was already dead at \(F\). Class 3 losses have a close row with a token outside \(I\) automatically. Short pieces were certified by the path. All formerly live pieces read on the blocker are false. This proves a short blocker over \(F\) for a strict ancestor of \(t_0\), a contradiction proving (6).

**Attack.** Applying the first cap to all partners without the off-sample closure would count names that might already be dead before pruning stops. Computing \(C\) at the second cap instead could require \(\Theta(b)\) tokens, too many for (10). Finally, there need be no common surviving winner all along the segment. The averaging argument chooses one hit on a fraction of the segment, and it never splices together different blockers.

## Loop 6 · Remove the compulsory preparation contribution

Here there is **no dictionary**. Use a single closed refutation of order \(N\) with \(b_0=\lfloor B/256\rfloor\) and \(q=\lfloor\sqrt{b_0}\rfloor\) successive demands inside it. Every demand will be charged along paths in the original refutation. In particular there is no multiplication of order by making copies of a target.

The problem with the 59S cost is quantitative. If a common preparation reads \(s'\) different edge labels by all their indicators, every actual list containing it must erase those edges to have spread \(AL>3\). Already a single indicator of one free edge violates spread. The arbitrary common-erasure summand of the stitched space therefore has dimension \(4s'\) at **each** prime. Modulo purchased spaces of total dimension \(r\), every ordered off-diagonal pair costs at least \(8s'-r\). With the 58S sampling probability \(b_{\rm prep}/(100|E(G)|)\) on a linear fraction of free edges, \(s'=\Omega(b_{\rm prep})\) except with exponentially small probability by the independent lower tail. Thus even typical successful preparations (success probability bounded below) pay this amount if \(r=o(b_{\rm prep})\). No assertion about independent samples in two different preparations is needed.

### Buy and prune before freezing the graph

Take \(N<b_0^3\) for the construction. Use original marked premise slots (head, premise position, occurrence), entered at essential primes only. Work initially in the 48S robust game, with a permanent list \(F_0\) starting empty. Maintain an auxiliary free graph \(K\), initially full. After each addition to \(F_0\), restore spread \(A_1 L\) there for the held row spaces at both primes by deleting violating prism supports and trimming as in 48S §2, keeping all past losses. Use \(A_1\) sufficiently large for the rates below. Each direct removal decreases projected rank by the violating dimension or more. All added rank is at most \(2|F_0|\), so \(O(|F_0|L)\) edges are lost including trimming, by the original expansion bound on the cumulative trimmed union. For small \(c\) this gives a connected constant expander with over nine tenths of the vertices. No edge values are fixed during this process.

Write \(V_p\) for the original held span plus **all** coordinate directions on edges outside \(K\). It grows monotonically. Set \(\tau=C_5 N/b_0\), with \(C_5\) a large fixed constant. Alternate the following operations to exhaustion.

* Remove covered slots at distance \(\le2s_0\) edges from \(V_p\), for the constant \(s_0\) below. If any enlargement \(V'\supseteq V_p\) covers more than \(\tau(\dim V'-\dim V_p)\) remaining slots, buy representatives for a basis of the increment by single-prime readings and remove those slots. Identical predicate names are treated together. This costs at most \(512b_0/C_5\) readings in all. Free directions from trimming can only help.
* Whenever a live original name occurs on more than \(N/b_0\) lines containing no previously hit name, read it true. This costs at most \(b_0\) readings because these line sets are disjoint. Use the original game's answers for all purchases and hits. This step can be applied even to short names.

The graph operations are independent of the actual values given the row lists. The process terminates by the strict progress in removed slots or hit lines. In particular the **final** ledger has the increment property even for spaces using arbitrary combinations of all past purchases and every lost coordinate. Every fully covered predicate now depends, given the held rows and lost labels, on at most \(K_0=4s_0\) free edges.

Fix the lost labels once, from a realization of \(F_0\) at a defect common to the original list giant and the final \(K\). Pass to the 48S game on \(K\) with adjusted boundary, keeping \(F_0\). Its answers are admissible in the original game by moving the defect to the intersection of the two list giants. Choose game constants small enough for this intersection throughout. Thus hits, deaths and the frequency cap persist. This restriction avoids paying separate readings for frozen labels.

### A smaller independent edge sample

Set \(\epsilon=1/(8(K_0+1)^2)\). Sample each edge of \(K\) independently at rate \(\pi=b_0^{1-\epsilon}/(100|E(G)|)\) and read five indicators each. With probability bounded below one needs at most \(b_0^{1-\epsilon}\) readings and every fully covered disjunction on every line has a decision tree of depth \(o(b_0)\) in edge readings. Here are the details of the change to 58S §4.

Use uniform solutions on \(K\) conditioned on \(F_0\) at a defect chosen from the final sample list giant and the giant after deleting sampled edges, before reading values. These giants intersect on affordable patterns, and saturation gives the conditioning at that defect. Build trees before the draw. At a node substitute path labels and discard residual patterns infeasible by the small-component balance test in \(K\) on the residual support alone. This is safe by moving the defect off those components. A pattern deemed possible may still be inconsistent with the branch, which causes no problem for a compatible sampled success. Pack the nonconstant possible tests at endpoint separation \(D_0>10(K_0+1)(1+1/h_K)\), with \(h_K\) an expansion lower bound. Stop at
\[
 r_i=\lceil C_6(q_i+L)\pi^{-K_0}\rceil,\qquad
 q_{i+1}=q_i+C_7 r_i,\qquad q_0=0.                                   \tag{14}
\]
Otherwise read the constant-radius neighborhoods of a maximal packing, priced by \(C_7\). Every remaining support shrinks. Thus \(q_{K_0}=O(L(CL b_0^\epsilon)^{K_0^2})=o(b_0)\).

At the threshold consider just the fully sampled supports, say \(u\) of them. Their total size is \(o(|K|)\). Under the unconditioned solutions the possible patterns factor with equal fibers. A small component touching \(j\) supports has size at most \(jK_0/h_K\), whereas for \(j\ge2\) doubling a spanning tree would need at least \(jD_0\) steps between supports. Thus all small components are isolated by individual supports. This uses the defect in the joint giant. The miss event has probability at most \(\exp(-5^{-K_0}u)\). Against a held character on \(j'\) prisms its absolute moment is also at most \(\gamma^{j'-C_8K_0u}\) by avoiding tested edges in disjoint-prism contraction. Interpolating with sufficiently small fixed power \(\xi>0\) on this latter estimate gives \(e^{-c_8u}\gamma^{\xi j'}\). Take \(A_1\) large for this clock rate. Fourier conditioning as in 58S bounds the conditional miss by \(4e^{-c_8u}\). Averaging the independent inclusions bounds affordable failure by \(4\exp(-c_9 r_i\pi^{K_0})\) without conditioning the sample pattern on its cost. Union bound over \(5^{q_i}\) nodes per level per line works for large \(C_6\). The neighborhood constants and the lower bound for \(h_K\) are uniform in the purchases. At the terminal depth all residuals have become constants. A provisional true leaf has a true original predicate on every compatible path. False leaves give falsity certificates. The choices of \(s_0\) and \(\gamma\) below precede \(A_1\).

### Actual charges and inner dimensions

Call all other names long. Over preparation and previous outer hits, take the earliest available line of live long width at most \(b_0\), starting from false. Recompress by its live long readings and one short path. The blocked parent argument gives width greater than \(b_0-256\) there, since a parent can be blocked and must be earlier. Keep the compressed blocker and make \(b_0\) inner hits as in Loop 5 using only live long width, threshold \(b_0/4\) and segment length \(\lfloor b_0/4096\rfloor\). Small width descent works with one short path per recompression. A live long name survives the whole segment by the 256 step bound. The recorded \(\Omega(b_0^2)\) distinct strict ancestors were wide at the outer list. Each loses \(\Omega(b_0)\) long names by the final inner list \(J_d\). Exclude losses on names live on the narrow target at the outer list, at most \(N\) incidences by pruning. For \(N\) above a sufficiently small constant times \(b_0^3\) the final bound below is automatic, so assume it smaller. The other losses disappear on a first marked step of a path into that target. Pruning at \(N/b_0\) thus gives \(\Omega(b_0^4/N)\) distinct slots, at most one per distinct lost name. Forget the inner work and hit one live target name permanently. Repeat for \(q\) demands. All lists used for hits are below \(B/4\), with the separate deadline for individual blockers. Repeated targets require no distinctness premise in this count.

On \(K\) take **all** sample and outer hit rows together with the original held rows. Restore spread \(A_1L/4\) by the 48S maximizing deletion without trimming to get a common graph \(K_*\). The number of newly lost edges is \(O((b_0^{1-\epsilon}+q)L)\), since old rank loss is at most prism deletions divided by \(A_1L\). Let \(V^*_p\) be the original span of all these rows plus all coordinates off \(K_*\), including the original losses. Thus
\[
       \sum_p(\dim V^*_p-\dim V_p)=O(b_0^{1-\epsilon}L).               \tag{15}
\]
For demand \(d\), add its inner rows (including the compressed blocker) on \(K_*\) and restore spread \(A_1L/16\) by the same maximizing rule. Retain all components. Write \(K_d\subseteq K_*\) for this graph and \(W_{d,p}\) for the resulting projected spaces. These operations use future outer **rows only**. At each death test realize \(J_d\) with defect also in the game giant for the event being added. Hold all nonfree values at that realization, and use its own values on any additional outer rows. No future outer answers need agree with \(J_d\).

An essential prime farther than \(s_0\) edges from \(W_{d,p}\) makes every conditional event character using it have modulus at most \(4\gamma^{s_0/18}<1/100\). Indeed minimize joint prism weight over the coset of the held spaces. Each translate has weight at least half this minimum plus one quarter of its difference weight from the minimizer, by subadditivity and minimality. The minimum exceeds \(s_0/9\). Apply the clock bound at quarter rate to the conditional numerator, with denominator at least \(1/2\) after kernel cancellation. Choose \(s_0\) first using the absolute 47S contraction. Thus two far needed primes allow every word. With just one far prime, replacing it by an independent uniform value changes acceptance by at most \(5/100\) by Fourier inversion, which cannot kill a table projecting fully onto the other coordinate. A positive probability gives an admissible witness at that defect.

Color a charged slot by an uncovered essential prime close on \(K_d\) if possible. This always works for one essential prime or tables with both projections full, since wholly covered predicates were short. Otherwise assume a constant fraction of demands still give \(\Omega(b_0^4/N)\) **colored** slots. Use empty sets on unsuccessful demands. The obstruction is a proper covered projection that can kill the event alone.

For \(d\ne e\), on \(K_*\) span the rows obtained by taking \(u\in W_{d,p}\) on \(K_d\), \(v\in W_{e,p}\) on \(K_e\setminus K_d\), arbitrary coordinates on \(K_*\setminus(K_d\cup K_e)\), requiring difference weight at most \(2s_0\) on the intersection. Extend by zero off \(K_*\), obtaining \(S_p(d,e)\). Put
\[
 r_{\rm in}(d,e)=\sum_p[\dim(V^*_p+S_p(d,e))-\dim V^*_p],\qquad
 \bar r_{\rm in}=q^{-2}\sum_{d\ne e} r_{\rm in}(d,e).                 \tag{16}
\]
Without inner additions this cost is zero, since every compatible stitch of two common rows agrees on the full common region by spread. A common colored slot is within \(2s_0\) edges of \(V^*_p+S_p(d,e)\), by stitching the approximants and using free coordinates outside \(K_*\). By the stopped ledger its pair intersection costs at most \(\tau(r_{\rm in}(d,e)+O(b_0^{1-\epsilon}L))\). The extra term covers the small sample and outer rows even when their directions carry no charged information.

For loads \(m_x\) on at most \(512N\) colored slots, the diagonal costs at most \(256qN\). Cauchy and the ordered off-diagonal count give
\[
 \frac{(\sum_xm_x)^2}{512N}
 \le \sum_xm_x^2
 \le 256qN+O\left((N/b_0)q^2(\bar r_{\rm in}+b_0^{1-\epsilon}L)\right),
 \qquad \sum_xm_x=\Omega(q b_0^4/N).                                  \tag{17}
\]
Consequently
\[
 N=\Omega\left(b_0^2\left(q^{-1}+b_0^{-\epsilon}L+
                           \bar r_{\rm in}/b_0\right)^{-1/4}\right).   \tag{18}
\]
In the large-order branch (18) holds with any nonnegative mean by \(q\le\sqrt{b_0}\) alone. Any fixed power saving on this inner mean implies \(\omega(n^2)\).

**Attack.** Simply quotienting all the sample erasures after stopping the original ledger is unjustified. Their rank increment still carries the old price in (17). The iteration before freezing, the smaller sample and the separate restore on \(K_*\) are all used here. Common erasures **created by the inner rows** still count. For example repeated inner lists can all contain the same additional independent block of edge indicators. No estimate here excludes such alignment from actual closed paths. Nor does (18) remove the proper-projection exception.

## Verification and limits

The [standalone probe](probe_seam60s.py) uses integer and rational arithmetic. Its checks are finite. They do not certify asymptotic probabilities, the imported star game, arbitrary proof replay or any lower bound. Discovery used the Lane S briefing, recall, bridge and audit records, plus small LP, rank, spectrum and coset tests with the repository tools.

* For (2) the fixture checks all 25 split vectors on six base columns and five values each, with mixed orientations, nonzero shifts, a specified unit charge, and pointwise triangle and edge witnesses. It checks 216 coefficient triples. For (5) it checks every prefix value on four switches, the ternary quotient, every one of the 67 binary subspaces, individual radius-one approximants and the tight three-coordinate change bound.
* The CRT checks distinguish the exact ordered supports and class of each of 1,554 coefficient tuples at arities one through four. For triples they check each shifted value over all 216 input words, including the exact word domain. All 64 tables are checked for essential coordinates and ordered fibers. The guard example has an overlapping six-cycle of light pairs. It checks every winner and omitted winner at every partial word and core value, and both colored exponential moments at rational bases. Partner projections, decided-false tests, all compatible short paths, retention, reintroductions and the prices in (7)–(13) are checked separately.
* The ledger example tests all subsets of remaining slots, actual stitches at both primes, the common and additional erasure prices and ordered intersections with an empty demand.

I ran the required default mutation commands on Core 5 with seeds 60, 160 and 260, and verified the same samples as part of eight trials per seed with optimized replay. The final default runs killed 4/4 each. The extended samples killed **24/24 trials by exception in each mode**, counting repeated trials across seeds. A separate in-memory campaign killed **91/91 targeted edits by exception in each mode**. This included zeroing each oriented transport coordinate, moving the charge, exchanging CRT classes, omitting an arity, duplicating a shifted input, changing partner containment, guard winners and omissions, dropping old hits, altering exponent factors, and permuting witnesses with unchanged stitched sets. During development I corrected a stale elimination row and strengthened checks for the charge location, domain coverage, exact moment prices, support changes, gap endpoints and nonterminal tree progress. I removed redundant unions on disjoint sets where symmetric difference was equivalent. No exhaustive mutation coverage is claimed.

Both commands exited zero with empty stderr and byte-identical 640-byte stdout, SHA-256 `fdf6f1236735cd335617b616b9fa94e1c36d69e94bd67bf4321569fb8c2b9cf2`.

~~~sh
taskset -c 5 python3 probe_seam60s.py
taskset -c 5 python3 -O probe_seam60s.py
~~~
