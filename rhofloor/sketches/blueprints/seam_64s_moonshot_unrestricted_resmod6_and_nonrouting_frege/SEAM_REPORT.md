# Seam 64S · Common losses in a closed DAG and saturation inside private prisms

Stage 1 manuscript for hostile audit at `9c8cef8`. [Standalone probe](probe_seam64s.py).

* **Unrestricted affine lines.** If \(N\le b^2 L^3\), there is a family of at least \(b^{1/3}\) actual demands such that **every** \(a=\lfloor L^{1/4}\rfloor\) of them lose the same pieces on the same \(b^{2-o(1)}\) strict ancestors, with \(b^{1-o(1)}\) common lost pieces per such line. There are \(b^{1-o(1)}\) independent columns even when an adversary changes the ordered stitching pair separately for each column. The assertion includes a small deletion allowance. This strengthens the necessary pair-mean test. I cannot exclude the resulting families in unrestricted refutations.
* **A sound construction.** A quadratic derivation from the actual inputs sustains the aligned losses, even with sparse dictionaries excluded. It derives a new boundary clause, uses an inclusion-minimal set of input clauses and discharges all its dense auxiliary tests. The derivation fails a specific availability test. It is neither a refutation nor an example of the demand family in the first result.
* **Pure Frege lines, fixed \(h\ge3\).** I give a game on the original graph for sums of nested modular tests with private additions. It gives the pure \(3/2\) power at depth three and a superlinear power at every fixed depth under the test in Loop 4. Linear-size systems of edited prefixes pass this test while defeating even the unbounded-length visible-switch representation. The game never places or follows a hidden edge. The test is a restriction on the edited children. I do not get the unrestricted pure-line bound.

## Conventions and local inputs

Use [47S §§2–3](../seam_47s_unstructured_dense_parity_res_mod6_ac0_6_frege/SEAM_REPORT.md), [48S §2](../seam_48s_superquadratic_res_mod6_and_joint_dense_ac0_6_frege/SEAM_REPORT.md), [59S Loop 3](../seam_59s_dense_pure_frege_lines_and_mean_dim_res_mod6/SEAM_REPORT.md), [60S conventions](../seam_60s_third_dense_layer_frege_and_nonunit_res_mod6/SEAM_REPORT.md) and [63S Loops 2–6](../seam_63s_beyond_split_flow_frege_and_dense_res_mod6/SEAM_REPORT.md). Below, equation numbers with a seam prefix belong to that manuscript. The quantitative changes to the two-radius argument are given explicitly.

Orient \(G=H\square K_3\) over the simple cubic expander \(H\) of 47S. A prism is the pair of endpoint triangles and three links above a base edge. Use five indicators per oriented edge for a label in \(\mathbb F_5\), its positive clause and binary exclusions. Forbid each incorrect incident tuple by the five negative indicators. The boundary is out minus in, with demand \(\beta\) equal to one unit at a single vertex. Tree elimination gives flows of boundary \(\beta-1_x\) at every defect \(x\). Write \(n=5|E(G)|,\ L=\lceil\ln(2n)\rceil\). Set fresh bits to zero retaining keys. Count used vertices including axioms. Direct edges from premises to conclusions. Stop at false for refutations.

An affine line is an OR of tables on Boolean affine scores modulo six. Apart from inputs allow at most two premises, at most 256 marked occurrences including outputs, the conjunction of the marked premise disjunctions implying the marked output disjunction on the entire Boolean cube. Absent premises impose no condition. Preserve unmarked contexts up to contraction and weakening. A reading gives a whole score, optionally at just one prime. On one-hot words a prime row comprises unary edge tables normalized to vanish at label zero, with separate scalar. Weight counts edges. Use 48S's robust game of budget \(B=\lfloor cn/L\rfloor,\ b=\lfloor B/256\rfloor\) for small \(c\). A list with answers is admissible if realized with defect in its free giant. It has realizations everywhere in that giant, extends and restricts within budget and validates read inputs. A live piece can be made true on an admissible extension. A blocker leaves no live piece. A hit stores a true piece.

## Loop 1 · Synchronize actual line and loss incidences

Here are the parameters for Loops 1–2. Work below \(N\le b^2L^3\), a ceiling of order \(n^2 L\). Take the fixed \(s_0,D=2s_0,s_1,Z=(D+1)(D+2)+D+1\) of 63S (7), with contraction \(\gamma\). Thus \(4\gamma^{s_0/18}<1/100\) and \(24\gamma^{s_1/18}<5^{-D}/10\). Use

\[
 a=\lfloor L^{1/4}\rfloor,\quad S=L^{1000a},\quad
 \sigma=S^Z,\quad \Phi=\sigma^a,\quad \pi=S^{-1},\quad
 K=10^6 a(Z+2s_1+1),\quad q=\lfloor\sqrt b\rfloor .
 \tag{1}
\]

All of \(S,\sigma,\Phi,S^{O(K^2)}\) are \(b^{o(1)}\). The last estimate uses \(a^3\log L=o(L)\). Constants independent of \(K\) matter here.

**The demanded records.** Remove inessential primes before splitting each predicate into at most six CRT points, normalizing equations and coalescing identical pieces as in 63S. At most \(C_0=1536\) pieces disappear on a step. Give each raw piece a fixed premise occurrence at which it is marked, with a slot at each essential prime. Such a mark exists by first absence on a path to false, including for a piece lost before the current demand. The full ledger counts every marked occurrence. It has at most \(2C_0N\) slots.

Use the stopped purchases, frequency pruning, freezing, sample and actual inner rounds of 63S, with the uniform estimates of Loop 2. Write \(F_0\) for the initial preparation, \(P\) for the frozen free expander and \(V_p\) for held rows plus coordinates off \(P\). Each piece live at freezing occurs on at most \(N/b\) lines without an initial hit. Within distance \(K\) at all needed primes is short. Otherwise a row within \(D\) is a guard and the opposite row is its far partner. All other pieces are ordinary. Discard dead pieces at freezing.

At each outer list \(F\) choose the earliest line \(t\) available from false that has a blocker with at most \(b\) extra readings. Availability traverses backwards through lines **individually** blockable over the list by total deadline \(3B/4\). Start the inner round at that blocker. At each selection retain the current list and the live piece used to hit a segment of small strict ancestors. Keep these hits until the demand ends. Then forget the inner additions and hit a live long piece of \(t\) over \(F\). The \(q\) demands are in this same DAG. More precisely, for each of them there are \(\Omega(b^2/L)\) distinct recorded lines \(y\), each carrying at selection either

\[
 \begin{array}{ll}
 \text{ordinary}&\Omega(b)\text{ dead ordinary pieces with a close prime},\\
 \text{guarded}&\Omega(b/\sigma)\text{ dead guarded pieces with a close partner}.
 \end{array}
 \tag{2}
\]

Here closeness is on the final inner region of that demand, at radius \(s_0\) or \(s_1\). Each recorded line has its **own** deadline blocker over its pre-hit list, and a common live piece with the segment hit then. It cannot have a \(b\)-extra blocker over \(F\). The final list does not block all the recorded lines.

Keep a majority type per demand and then a majority type across demands. For ordinary pieces fix one close prime per incidence, for guarded ones use the partner. By one more majority per demand and across demands fix **one prime** \(p\). This retains \(\Omega(q)\) demands, each with at least \(c_0 b^3/(Lw)\) distinct incidence pairs \((y,x)\) of a line and a colored slot, \(w=1\) or \(\sigma\), respectively. No pair is counted twice at one demand. The frequency cap puts this bipartite graph on a right universe of size at most \(U=\lceil 2 C_0 N^2/b\rceil\), padded if necessary. Its left minimum degree is at least \(\rho U\), where

\[
 \rho=L^{-8}/w,\qquad
 \eta=\rho^{16a},\qquad d=\left\lfloor{\ln b\over10\ln(1/\rho)}\right\rfloor .
 \tag{3}
\]

Independently sample \(d\) right vertices with replacement and keep their common left neighbors. Their expected count is at least \(\Omega(q)\rho^d=\Omega(b^{2/5})\). A bad \(a\)-set of demands with fewer than \(\eta U\) common incidences survives with probability at most \(\eta^d\). The expected number of surviving bad sets is at most \(q^a\eta^d=o(1)\), since \(d\ln(1/\rho)\ge .09\ln b\) eventually. Maximize the difference of the two counts, then remove one demand per surviving bad set. At least \(b^{1/3}\) remain. Every subset of size 1 through \(a\) has at least \(\eta U\) common incidences by enlargement. This argument samples **after** all the demands, without changing any answer.

**Actual line multiplicities.** Even deleting half the common incidences leaves \(\Omega(\eta N)\) distinct slots by the frequency cap. Also \(N\gtrsim b^2/\sqrt{Lw}\) by the single-demand incidence count. A line has at most \(b^{1+o(1)}\) initially live pieces on average, but a high tail could invalidate a claim about the number of common lines. To avoid it, **before (3)** discard lines with more than \(b L^{10}w\) initially live pieces. At most \(O(N^2/(b^2L^{10}w))=O(b^2/(L^4w))\) lines are discarded. In forming (2) keep exactly a fixed lower quota of \(\lfloor c_1 b/w\rfloor\) charges per qualifying line before taking prime majorities. Thus this deletion leaves the same order of incidences, even if discarded lines carried many more pieces. After (3), pairs on lines with fewer than \(\eta U/(4N)\) common pieces cost at most \(\eta U/4\). Even with the deletion allowance there remain \(b^{2-o(1)}\) common lines with at least \(b^{1-o(1)}\) common losses each.

**Adversarial check.** If a common piece occurred on different lines for different demands, sampling slots alone would see it. Sampling the pair rules this out. Sampling from the full square of lines and slots would lose a factor of order \(b\). The pruned occurrence cap and the quota before truncation are both necessary in this argument. The assertion concerns the same named strict ancestors at possibly different times. It does not put all their blockers on one transcript.

## Loop 2 · Price the growing tuple and let each column change its stitching pair

I detail the modifications to 63S (8)–(16) needed for (2) and the rank claim. Use \(\tau=C N/b\) for a sufficiently large absolute \(C\). Stop purchases at both radii \(R=D,K\) separately at each prime. For any enlargement \(V'\) of \(V_p\) the number of slots initially farther than \(R\) and now within \(R\) is at most \(\tau\dim(V'/V_p)\). A violating increment buys its basis, deleting covered slots from that ledger. Total cost is at most \(4C_0 b/C\) by disjointness. Interleaved hits on live pieces on more than \(N/b\) unhit lines cost at most \(b\). Restore spread \(AL\) and trim as in 63S Loop 4, losing \(O(|F_0|L)\) edges. Spread means every pair of subspaces touches at least the stated multiplier times its summed dimension in prisms. Choose \(A\) large independently of \(K\). Freeze lost labels from one realization, adjusting the boundary. Use one independent rate-\(\pi\) inclusion per free edge and read sampled labels at a uniform flow conditional on the held answers, defect in the two required giants. The cost is \(O(bL/S)=o(b)\) with high probability. Probability estimates use unconditioned inclusion patterns, counting failures on affordable patterns.

**Experiments.** Prelist (63S (9)) the deletion \(E\) from a line of the union of its differences with at most \(\ell=\lceil10L\rceil\) endpoint sets, \(|E|\le b/32\), including the empty choice. There are \(\exp(O(L^2))\) descriptions. For each orientation of the guards of the remainder use greedy separated packings of possible nonconstant guards after substitution of the core word, discarding patterns failing balance on a small component. Count true constants separately. At batch \(i=0,\ldots,D\) the stop count and winner mean satisfy

\[
 r_i=\lceil b S^{-(D+1-i)(D+2)}\rceil,\qquad
 \mu=m'\pi^u5^{-e}\ge b/\sigma,\quad
 m'\ge r_i/(D+1)^2,\quad 0\le u,e\le D .
 \tag{4}
\]

Indeed at a packing stop group feasible patterns by support size \(u\) and unconditioned fiber probability \(5^{-e}\), or take \(u=e=0\) for constants. Otherwise set aside the few constants for direct partner readings and reveal neighborhoods of a maximal packing, shrinking every remaining support. For guards the separation and neighborhoods can use \(D\) in place of \(2K\) in 63S, since only guard arguments are packed. Thus core entropy through batch \(i\) is \(O_D(L^2+\sum_{j<i}r_j)=o(r_i/S^D)\).

For clarity, the uniformity issue for **short** pieces is different. For support bound \(k=2K\) use separation \(O(k)\) greater than \(10(k+1)(1+1/h_P)\) for expansion \(h_P\). A small component meeting \(j\ge2\) separated supports would have size at most \(kj/h_P\) by expansion, incompatible with the doubled tree visiting its separated contacts. Hence feasible patterns factor before row conditioning by affine projection. The neighborhoods have size \(\exp(O(k))\) by bounded degree. In 63S (11), for \(v'\) selected supports and \(M\) the unconditioned exponential moment at either sign of \(\log 2\), the mixed moment with a character touching \(j\) prisms is bounded by both \(M\) and \(2^{v'}\gamma^{j-O(kv')}\). The latter avoids the \(O(kv')\) affected prisms in the disjoint-prism contraction. Interpolating at \(\xi\asymp 5^{-k}/(k+1)\) gives the factor \(\exp(5^{-k}v'/100)\gamma^{\xi j}\) above \(M\), with a sufficiently small constant.

**The fixed-spread clock sum at this rate need not be bounded.** Instead, for the short trees only, split frequencies at \(j=C_2(k+1)v'\). For smaller \(j\) the trivial \(M\) bound alone gives no useful uniform factor if \(v'\) is small. The following direct remedy avoids that interpolation altogether.

**Thin before the sample.** From any packed family keep each support independently with auxiliary probability \(\exp(-C_3 k)\). A fixed nonzero pair of held characters touching \(j\) prisms loses more than \(j/4\) to prisms meeting the retained supports only if at least \(j/(12k)\) of at most \(9j\) supports were retained. This costs at most \(2^{9j}\exp(-C_3j/12)\). Summing by the clock bound at fixed rate gives \(o(1)\). Thus for a packing of size \(m\gg\exp(C_3 k)\) fix in advance a subpacking of size at least \(m\exp(-C_3 k)/2\) with every character retaining at least \(3j/4\) touched prisms. This is a deterministic existence choice at **each** prelisted node. Given any feasible word on its entire union, the conditional unheld flow is uniform on a fiber invariant under all remaining prism circulations. Its held-character errors sum to \(o(1)\) by the clock at \(3/4\) rate, with the same kernel. By Fourier inversion conditioning on the held values therefore costs at most a factor four on **any** event of these labels. Their underlying law factors across the subpacking as above. For any affordable inclusion pattern the defect is in the giant after deleting the sampled edges. Apply the comparison just to the fully sampled subfamily, so its feasible words are the prelisted ones. Average over the independent inclusions.

Use short packing thresholds \(\lceil\exp(C_4 k) S^k(Q_i+L^2)\rceil\), where \(Q_0=0\) and \(Q_{i+1}\) adds at most \(\exp(C_5 k)\) times this threshold to \(Q_i\) for neighborhood readings. The probability of missing all winners is at most four times \(\exp(-m e^{-C_3 k} S^{-k}5^{-k}/2)\) at a stop of size \(m\). Take \(C_4\) large compared with \(C_3\). This beats \(\exp(O(Q_i+L^2))\) descriptions and core words. After at most \(k\) shrinkages the reading cost is \(L^2\exp(O(k^2)) S^{O(k^2)}=b^{o(1)}\). A compatible blocker follows a short false path, since a witnessed residual success contradicts it. For the fixed \(D\) guards either use 63S (11) unchanged or thin at a constant rate, absorbing that constant in (4) via its spare factor \(S\). Use the retained group for \(m'\) in the thinning version with the corresponding constant in its lower bound. The lower tail at \(\mu/2\) then costs \(4\exp(-\Omega(\mu))\). Only this tail is used.

**Post-sample ledger.** Write \(P_0\) for the union of prisms not meeting the sample. The held image still has spread \(AL/2\) with high probability by the same character count with single edges and probability \(1/S\), averaging over a uniform subspace pair since each touched prism is seen with probability at least half. Put

\[
 k_*=\lfloor b\Phi^{-60}\rfloor,\qquad H_*=N\Phi^{-40},\qquad
 J_*=\lceil b\Phi^{-50}\rceil .
 \tag{5}
\]

At either prime, for every extra space of dimension at most \(k_*\) on \(P_0\), fewer than \(H_*\) slots initially farther than \(K\) approach within \(2s_1\) of that space plus the held image. Here are the uniform estimates for 63S Loop 5. A basis modulo the held rows of the corrected restrictions lifts to original rows minus errors of weight at most \(2s_1\) extended by zero. Prelist all \(\exp(O((k_*+1)L))\) such lists, with a constant independent of \(K\). For a fixed lift and \(j'<J_*\) distinct positive sample certificates, force deletion of their prisms and maximize \(AL/4\) times rank loss minus deletion count afresh from \(P\). The original spread bounds losses by \(O((k_*+j')L)\). With lost coordinates adjoined, initially far slots now within \(K\) number \(O(\tau(k_*+j')L)=o(H_*)\).

Every remaining successful difference of weight \(u>K\) must lose all but \(2s_1\) sites, requiring at least \((u-2s_1)/27\) new sampled edges. Each missing site designates a surviving prism containing it and a sampled edge of that prism. There are at most \(C_6^u\) choices including exceptions. With tilt \(S^{1/2}\) per new edge the total per slot is bounded by

\[
 \sum_{\rm differences} C_6^u S^{-(u-2s_1)/54}
       \le S^{-K/300}\le \Phi^{-200}.
 \tag{6}
\]

Indeed retain \(S^{-u/250}e^{-u}\) as an upper bound per summand. Subtract a minimum-weight coset member and use the clock at fixed rate \(1/6\) on the resulting span, since prism weight is at most three times edge weight and subtraction at most doubles the latter. Sum over distinct projected differences only. Until \(J_*\) positive edges appear, branch over eligible slots and certificates with factor \(2/H_*\) per step. At least \(H_*/2\) slots have a realized branch on a bad sample at every internal history, so realized terminal factors sum to at least one. Independence is used only for distinct positives down one path. By (6) the tilted branching sum per step is \(O(\Phi^{40-200})<1\). Removing the tilt costs \(S^{-J_*/2}\), beating the prelist. This proves (5)'s assertion. Counting \(u\) independent erasures, or quartering spread again at each node, would not justify it.

**Why the records exist.** With a successful sample, use smallness at the current inner list as in 63S Loop 6. A line is small if for some allowed \(E\) there are at most \(b/4\) remaining live long pieces and every corresponding guard experiment has at most \(\mu/4\) live winners. At an inner list blocking \(t\), some available ancestor is not small. Otherwise walk backwards through blocked steps. Jointly read marks, obtaining a blocked premise by the Boolean implication and carried contexts. Recompress each chosen premise over the inner list by retaining the live long pieces, \(E\), and a short false path from its own blocker. The new expense is below \(b\). A blocked source is impossible. The same compression at a blocked \(t\) with no live long piece over \(F\) would give a strict predecessor with a \(b\)-extra blocker over \(F\) by reading the bounded new marks and short path. This justifies the outer hit.

After the last nonsmall line on a path to \(t\), take \(\lfloor b/(64C_0\ell)\rfloor\) small successors. A shorter path would allow \(t\) itself as the endpoint deleting all live long pieces of the nonsmall line. If none of its live long pieces occurs on at least half the segment, \(\ell\) independent uniform endpoints omit every such piece at least once with positive probability, by \(C_0N2^{-\ell}<1\). The union of omissions costs at most \(b/32\) by first disappearances. This contradicts nonsmallness even with reintroductions. Hit a survivor and record the lines hit. Repeat \(b\) times, getting \(\Omega(b^2/L)\) different lines. The total retained list is at most \(10b<B/4\).

For each record extend its own blocker through both guard trees for its chosen remainder. At an experiment stop there are at least \(\mu/4\) dead winners at selection, with guard feasible there since the support was sampled or the constant fixed on that extension. Otherwise the paths including set-aside partners certify guarded falsity in \(o(b)\) readings. Retain also \(E\), the short path and live ordinary pieces at selection. If fewer than \(b/4\) ordinary pieces live over \(F\) had died, retaining these too would give a \(b\)-extra blocker over \(F\) for a strict ancestor, impossible. The deadlines permit extending the separate blockers before restriction. This proves the counts in (2).

On \(P_0\) add all outer hit rows and restore spread \(AL/8\) by maximum rank-loss deletion, losing \(O(qL)\) edges. Denote the region by \(P_*\), the resulting spans extended by all coordinates outside it by \(V_p^*\). For demand \(i\) add its inner rows and similarly obtain \(P_i,W_{i,p}\) at spread \(AL/32\), retaining all components. At death some ordinary prime is within \(s_0\) of the corresponding \(W_{i,p}\), or the feasible guard's partner within \(s_1\). This is the color test of 63S Loop 6. Realize the list **at death**, with the guard true when needed, in the intersection of giants and use that realization for later rows and frozen edges. A prime farther than \(s\) contributes conditional character errors at most \(4\gamma^{s/18}\) by the minimum-coset and quarter-rate clock estimate. Thus if every needed prime is far, all ordinary points occur. For a feasible guard its particular word on at most \(D\) remaining edges still has probability at least \(5^{-D}/2\) after conditioning, by avoiding those sites in the clock estimate. Replacing a far partner by an independent uniform value costs at most \(24\gamma^{s_1/18}<5^{-D}/10\). Both cases contradict death. This uses fixed \(D,s_0,s_1\) throughout.

**A simultaneous independent family.** Fix any 2 through \(a\) demands from Loop 1. After losing at most half their common incidences, let \(X\) be the surviving distinct colored slots. For each \(x\in X\), at each of those demands the close approximant \(u_i(x)\) is unique on \(P_i\) by spread, since a difference of weight at most \(2s_1\) touches at most \(6s_1\) prisms. For each ordered pair use the following particular stitch on \(P_*\), zero elsewhere.

\[
 z_{ij}(x)=
 \begin{cases}
 u_i(x)&\text{on }P_i,\\
 u_j(x)&\text{on }P_j\setminus P_i,\\
 x&\text{on }P_*\setminus(P_i\cup P_j).
 \end{cases}
 \qquad
 \operatorname{wt}_{P_i\cap P_j}(u_i-u_j)\le 2s,\qquad
 \operatorname{wt}_{P_*}(x-z_{ij})\le 2s .
 \tag{7}
\]

Here \(s=s_0\) or \(s_1\). Private coordinates are taken from their own approximant, the common erasure from the original row. The order matters on the intersection. Include the original restricted row as a further choice. Greedily select a slot whose **every** choice is outside \(V_p^*\) plus the span of all choices for previously selected slots. Add all its choices to the span. This gives at least

\[
 r_0=\left\lfloor{b\over 4(a^2+1)}
     \begin{cases}
       L^{-200a}&\text{ordinary},\\
       \Phi^{-60}&\text{guarded}
     \end{cases}\right\rfloor=b^{1-o(1)}
 \tag{8}
\]

slots. Indeed an earlier stop puts every slot within \(2s\) of that span. In the ordinary case the radius-\(D\) ledger charges at most \(O(\tau(bL/S+qL+bL^{-200a}))=o(\eta N)\), since \(\eta=L^{-128a}\). In the guarded case project onto \(P_0\) first. The extra cost over the old image is at most \(O(qL)+k_*/3\le k_*\), and \(H_*=o(\eta N)\). Both contradict Loop 1. Consequently **every columnwise choice** in (7) or of the originals gives independence modulo \(V_p^*\). In particular all pair dimensions of 63S (16) on this subfamily are high.

**Attack on the conclusion.** Choosing the same pair on every column would prove only separate ranks. The greedy step pays for every possible earlier choice. It does not charge a direction twice across different tuples. A proof that excluded this simultaneous configuration would yield \(\Omega(n^2 L)\) along the family, but the necessary condition itself gives no such exclusion.

## Loop 3 · A quadratic input derivation with no open sides

Here is a limit on attacking the rank by the soundness or syntactic cost of constructing the slots. All dense names below are introduced by marked steps and subsequently discharged. There are no open assumptions, and the final clause needs every source of this derivation. Its local validity will also identify exactly why a closure argument needs more.

**Replace a resolution.** Suppose the premises are \(C\vee[x=1]\), \(D'\vee[x=0]\) for a Boolean pivot. Choose arbitrary dense scores \(Y_1,\ldots,Y_m\), set \(R_i=x+\sum_{j\le i}Y_j\bmod6\), \(R_0=x\), and write \(E_i=\bigvee_{j\le i}[Y_j\ne0]\). Put \(C'_1=C,\ C'_0=D'\). At stage \(i\) expand both sides by the following unary marked steps for **each** \(t=0,\ldots,5\), \(d=0,1\).

\[
 C'_d\vee E_{i-1}\vee[R_{i-1}=d]\quad\Longrightarrow\quad
 C'_d\vee E_{i-1}\vee[Y_i\ne t]\vee[R_i=d+t].
 \tag{9}
\]

Only the last premise test and the two new tests are marked. This is valid for every pair of residues. Keep the \(t=0\) outputs for the next stage. For \(t\ne0\), and also \(t=0\) at \(i=m\), cut the two disjoint last tests, producing \(C\vee D'\vee E_{i-1}\vee[Y_i\ne t]\). Work back down from \(m\). Intersect the six last tables in five binary marked steps including the last disjoint cut, retaining the common context. The result at \(i\) supplies the \(t=0\) case at \(i-1\) when \(i>1\). This derives \(C\vee D'\) in exactly \(12m+5m+1+5m=22m+1\) new lines. At no step is a whole large OR a marked predicate. Neither \(x\) nor a fixed auxiliary disjunct has to be carried unchanged along the two expansions.

**Instantiate from the graph.** Fix \(k\ge2\), now a dictionary arity, \(r=\lfloor b/(8k)\rfloor,\ m=\lfloor r/2\rfloor\). Take a simple path \(v_0,\ldots,v_r\) starting at the charged vertex. Depth-first search from it has a stack of linear length at some time. When a third of the vertices have finished, no finished vertex abuts an undiscovered one, and expansion and bounded degree force a linear stack. Truncate the root path. Include in the eventual clause the negations of the label-zero indicators of all nonpath edges incident with these vertices, including chords, counted once. Call the local such context at \(v_i\) \(A_i\).

With these other labels zero the necessary outgoing path value in traversal orientation is one throughout. Use the appropriate signed label for each orientation. At \(v_0\) take the four wrong-tuple clauses excluding every other value on the first edge. Resolve them against its positive clause to obtain \(A_0\vee x_0\), where \(x_i\) is the indicator of the required traversal value on \(v_iv_{i+1}\). Similarly at each internal vertex use the four wrong tuples with the previous value correct and the positive clause on its next edge to obtain \(A_i\vee\neg x_{i-1}\vee x_i\). At \(v_r\) use \(A_r\vee\neg x_{r-1}\). Perform the \(r\) forward resolutions on the \(x_i\) by (9), with separate rows at each pivot. This yields \(\bigvee_i A_i\) in \(\Theta(b^2)\) lines. This is a new boundary clause. Its all-zero external prescription is consistent as a Boolean partial assignment.

Every used input is necessary for this particular implication from the selected sources. Set every external zero indicator true. Omitting a path positive clause allows all indicators on that edge to be false. Omitting one of the four exclusions allows precisely that wrong value there. Propagate the good value up to this break and choose wrong values thereafter, so no later incoming good indicator triggers a ban. Omitting the last vertex clause allows all good values. These are Boolean witnesses against the reduced source set. No binary exclusions were used.

**Many independent dense columns.** At each prime take \(r\) independent normalized unary rows and \(\lceil\log_2 q\rceil\) further binary tag rows in the binary space, with every nonzero combination of weight at least \(|E(G)|/4\). Uniform independent unary tables work by the binomial tail over \(\exp(O(b))\) words. Use \(M=rm\) random coefficient columns in \(\mathbb F_p^r\) at each prime for the \(Y\)'s, paired by CRT. At each prime insist that each block of \(m\) is independent, all columns are projectively distinct across blocks and their total span has rank \(r\). Failure costs \(O(r p^{m-r}+M^2p^{1-r}+p^{r-M})\). Even every set of \(\lfloor c' r/L\rfloor\) columns is independent with high probability by summing \(M^jp^{j-r}\) for small \(c'\).

One can ensure at each prime that no half of these columns admits an arity-\(k\) dictionary with distance \(|E(G)|/4\) through \(B\) token positions. Indeed, choose a basis among a represented half. The formal token vectors lie in its formal span since any basis relation plus one column uses at most \(k(r+1)\le B\) tokens. Thus at most \(kr\) indices suffice. Project dictionary rows linearly to the \(r\)-space, and count images and descriptions. The failure probability is bounded by

\[
 2^M p^{kr^2}\big((kr+1)p\big)^{k\lceil M/2\rceil}
                         p^{-r\lceil M/2\rceil}=o(1).
 \tag{10}
\]

Choose such columns at both primes. The \(Y\)-slots have only boundedly many marks per column and \(O(r)\) line frequency. Within each block both the columns and, separately, the nonempty prefix sums are independent. For any fixed or Loop 1 radius \(R\le K\), a dimension-\(d\) increment approximates at most \(O(rd)\) of these slots including the shifted residuals, apart from purely local tests. For \(d<r\), cancel the approximants of \(d+1\) independent columns within a block and type. Removing the pivot shifts as well costs at most \((R+1)(d+1)=o(n)\), contradicting distance. For \(d\ge r\) count all slots. Thus even the order of the unprepared density ledger on these rows is compatible with the construction.

Read the common bases at zero, and assign \(q\) different binary words to the common tag rows. Each list is admissible by spread and 48S saturation and any two are incompatible. Every \(Y\ne0\) with its two full projections is initially live and dies on every list. On the last half of the \(t=0\) expansions there are \(\Omega(b^2)\) lines each carrying \(\Omega(b)\) such common losses across all lists. A fixed point, for instance \((1,0)\) in binary-ternary order, gives the same binary charge on every list. With no other purchases or erasures the two-prime stitch dimension is \(2r+\lceil\log_2 q\rceil\) by distance. A basis of the untagged span can be chosen from the columns at either prime. Equal dense approximants make changing the ordered pair harmless there.

**Where the attempted counterexample fails.** All inputs and all occurrences of (9) in this construction are consequences of the same small set of local inputs. Read the \(O(r)\) local bits for those inputs on an extension of a putative deadline blocker. For instance at most \(5(r+1)\) incident edges cost at most \(25(r+1)< B/8\) bits. Joint realization satisfies the inputs and hence the entire derivation as a Boolean implication. One cannot yet choose a true disjunct after choosing a defect and silently assume its giant contains that defect. For (9) and its cuts proceed as follows. Read **all** \(m\) scores in that pivot block together with the local bits before choosing the realization. All residuals there are then determined, and the final local clauses need no dense readings. Extension to the determined true test preserves its value, contradicting blockage. The cost including this last reading fits in the slack above the deadline. Thus no such line is available, even though each expansion has many live-to-dead pieces. This rules out inferring small alignment just from bounded marks, essential input use and sound generation. It leaves the availability condition in Loop 1 essential. The quadratic cost is an upper bound for sustaining alignment, with no assertion that padding a proof this way is efficient for deriving the boundary clause itself.

## Loop 4 · A non-routing game for nested modular scores

Fix \(h\ge3\). The proof system is exactly 60S's NOT, set OR and multiset tests modulo \(2,3,6\), with double negations and singleton OR identified consistently. Expand AND by De Morgan and count OR and tests for depth. Use inputs, excluded middle, weakening, context-union cut, both whole-line OR merges, correct signed empty tests and the expanded equivalence or four clauses for an append \(U\mapsto U+E\). For \(X=[U=j], Z=[U=j-1],Y=[U+E=j]\) these clauses are \(E\vee X\vee\neg Y,\ E\vee\neg X\vee Y,\ \neg E\vee\neg Y\vee Z,\ \neg E\vee Y\vee\neg Z\). There is no internal reassociation. Count \(D_F=\min(P_{\rm lines},G_{\rm gates})\), including axioms and counting distinct syntactic gates.

**Test on used edits.** A layer-zero score is an arbitrary Boolean affine score. Use \(0\le d\le h-2\) successive layers of distinguished tests. Across **all** layers reserve a matching of base edges. For a test of input modulus \(p_i\) give it \(b_i=p_i+1\) different edges, three for binary and four for ternary. Their prisms have disjoint vertex sets. Take one indicator \(a_{i\ell}\) on a horizontal link of each such prism. At layer \(j\), \(1\le j\le d,\ h\ge3\), a test is

\[
 T_i=\big[U_i+\sum_{\ell=1}^{b_i}a_{i\ell}=e_i\bmod p_i\big],
 \qquad p_i\in\{2,3\}.
 \tag{11}
\]

The payload \(U_i\) is a sum of literals, constants and earlier distinguished tests or their complements, with multiplicities. Its full expansion avoids **every** edge of every prism reserved at this or a later layer. Earlier payloads and tags are therefore constant under those prism circulations. A layer-\(j\) score can use arbitrary affine terms on **all** bits together with arbitrary linear combinations of the tests through layer \(j\) at either prime. Coefficients at the primes need not agree. The test on the proof requires every used nonliteral nonconstant append child, up to sign, to be a distinguished test. Arbitrary OR and modular arguments elsewhere are permitted. Use the actual syntax of each distinguished test, with all its payload children retained. This condition is sufficient even if only part of its defining chain is used.

I claim the following pure bound under this test, for fixed \(h\ge3\).

\[
 m=h-2,\quad g_j=2^j-1,\quad s=1+\frac1{1+g_m+g_{m-1}},\qquad
 D_F=\Omega_h\left(\left({n\over L^{d+2}}\right)^s\right).
 \tag{12}
\]

The game behind it uses actual near-solutions. Start with any retained union of prisms as in 47S §3, losing only a sufficiently small fraction of edges and fixing all nonfree values from a defect in the giant. Require at most one lost reserved prism per test. For fixed \(h\ge3\) the layer budgets are

\[
 B_0=\lfloor c n/L\rfloor,\qquad
 B_j=\lfloor B_{j-1}/(C_h L)\rfloor
             \quad(1\le j\le d\le h-2).
 \tag{13}
\]

For every list of at most \(B_j\) layer-\(j\) scores there is a set of more than three quarters of the original vertices in which the attainable answer tuples are identical at every defect. The list may include arbitrary lower scores as well. Thus restriction and extension follow by intersecting the sets. For \(j=0\) this is the initial-fixing version of 47S.

**One induction step, \(h\ge3\).** In the binary component replace any \(p_i=2\) indicator of (11) by its affine formula modulo two, \(1+U_i+\sum a_{i\ell}-e_i\). The constant matters. For each prime use coordinates on each layer-\(j\) group consisting of its retained prisms' normalized unary tables and, when not linearized, one coefficient of \(T_i\). The deleted link indicator, if any, is fixed. Earlier tests and payloads contribute no variable coefficient on these groups. The vector spaces used here are on **formal coefficients** of the given list, with scalars ignored. On any fixed baseline in the graph, variations are the direct sum of the internal circulation spaces of the retained prisms in these groups.

A nonzero coordinate group at one prime yields a nonconstant function of these variations on **every** baseline. For a nonzero test coefficient, vary the two retained link indicators independently between zero and one. Each link lies on a rectangle in its prism. Other summands separate between the two prisms, so the mixed difference isolates the coefficient times

\[
 [u=e_i]-2[u+1=e_i]+[u+2=e_i]\pmod p ,
 \tag{14}
\]

where the tests inside use \(p_i\), and \(p\) is the output prime. For \(p_i=3\) the possibilities before reduction are \(1,-2,1\). At \(p=2\) the middle possibility **vanishes**. For \(p_i=2,p=3\) the possibilities are \(2,-2\). With zero test coefficient, a nonzero unary is detected by two cycles meeting only at that edge as in 47S. Their mixed differences cannot vanish identically, as that would give a nonzero additive map from five into the output prime.

**Ternary tests read at two.** This is why (11) reserves four prisms for \(p_i=3\). At least three survive. Use the third indicator to choose one of two successive baselines before taking (14), avoiding the unique zero. All variations used to reach a baseline or realize the four corners are internal circulations. The argument would fail if only two ternary-test indicators survived.

By coprimality any nonzero group gives a nonconstant complex sixth-root phase. Groups vary independently and no summand links two groups of this layer once everything outside them is held. A circulation space per prism has \(5^4\) elements. Thus a character touching \(u\) groups has conditional modulus at most \(\delta^u\) for a fixed \(\delta<1\), for instance \(\delta=(1-5^{-32})^{1/2}\) by the squared pair-distance identity. No independence of the **payload answers** is assumed.

Delete a set of groups maximizing \(AL\) times summed rank loss minus its cardinality for the two formal coordinate spaces. At most \(2AL B_j\) groups are deleted. This is a choice of which groups to vary, with no new graph restriction. Remaining images have spread \(AL\) by adjoining any violating support. For the independent rate-one clocks of 47S on these groups the sum of nontrivial projected character bounds is at most \((1+2\delta^{AL})^{2B_j}-1<1/2\) for large enough \(A\). In detail the surviving dimension \(r\) drops by at least one at rate at least \(ALr\), so \(f(t,x)=\mathbb E x^r\) satisfies \(\partial_t f\le-AL(x-1)\partial_x f\) for \(x\ge1\). Integrate along the characteristic ending at \(3\) at time \(-\ln\delta\), and subtract the zero word. This proves saturation for the list under those variations at a given baseline, subject to the kernel constraints.

**Transport the kernel values.** For each prime choose a basis of combinations of the list with zero remaining coordinates. Its dimension is at most \(B_j\) per prime. For each such combination record the lower-layer score left after stripping the deleted groups' unary contributions and test terms. Include all scalars exactly once. Add the deleted groups' required indicator bits and \(U_i\)'s to this lower list. It has length \(O(B_j+AL B_j)\le B_{j-1}\) by (13) with \(h\ge3\). All kernel values are determined from it. Use one deterministic choice of bases per list. On any realization downstairs, the same kernel values upstairs attain every compatible answer by Fourier inversion. Indeed kernel characters give one after subtracting the desired tuple and all other projected fibers have the kernel cardinality. Variations may change some individual lower-list answers if one has included unnecessary readings, but the kernel values are invariant by their zero coordinates. Lower answers are used to find a baseline only. Moving the defect by the induction statement for the lower list thus preserves the entire attainable set upstairs. This proves (13).

**Allow a dense common contribution across the reserved prisms.** The following enlargement of the test will be useful in Loop 6. In the actual syntax of (11) allow an additional score \(B_i\) inside the test, a sum of literals and earlier tests, without the avoidance condition. In the formal coordinates of these summands after collecting constants and signs, at each layer and input prime take the rank of the added rows for that layer and prime. Require their sum to be at most \(B_d/16\) for \(h\ge3\). Only the remaining \(U_i\) must avoid current and later prisms. In testing this avoidance, recursively replace the earlier added scores by scalars. Count these common contributions **inside** the original tests, without adding gates or append axioms to the proof.

Choose offsets from the bottom up after the initial fixing. Suppose the lower tests have been replaced by their shifted clean versions, retaining all previous basis answers. Read a basis of the new added rows in the lower game, with earlier tests interpreted by those versions. Store the resulting values of all \(B_i\) as constants by the linear relations, adjusting \(e_i\) in (11). The new layer game applies for every fixed set of these constants. The accumulated basis answers remain admissible in the new game. Indeed this list uses only lower scores, evaluated by the same functions in both games. A defect in the intersection of its two large sets realizes those answers. The budgets (13) suffice at every layer. On every later joint reading with those permanent answers, the interpretation agrees with the actual tests by induction, since a common realization evaluates every linear relation exactly. Thus even an append changing the common contribution uses the right full sum. This costs at most \(B_d/16\) permanent readings in addition to the replay below. Selecting offsets independently of their basis answers would invalidate this step.

**Attack.** Ignoring arbitrary literal scores on the reserved links would leave an unjustified independence assumption. They enter the formal rank and the single-prism test. If just one retained tag remains, a unary score can directly cancel a fixed-payload function of that tag. Two Boolean tags at ternary input and binary output really do fail on the middle baseline. The extra tag above is necessary for this uniform mixed-difference proof.

## Loop 5 · From the game to pure DAG lines

Fix \(h\ge3,\ 0\le d\le h-2,\ m=h-2\ge1\). Choose the initial fixing as follows. For each reserved group independently delete one uniform prism with a small constant probability, otherwise none. For each unreserved base edge independently delete its prism at the same rate. Fix all edges outside the retained union by a uniform near-solution at a defect in its giant. Abort on excessive loss, of probability at most \(1/8\) by Markov for small rate. This preserves the required tags.

An OR of literals on \(u\) distinct original bits fails to get a fixed true witness on successful trials with probability at most \(\exp(-\Omega(u))\). Keep one literal per edge, then a constant fraction with disjoint covering trials and edge-disjoint cycles through the chosen edges. Each horizontal edge needs one deletion, each vertical edge at most three, at most one of which belongs to the matching. A trial involves only boundedly many edges even when the reserved group has far-apart prisms, since each group has at most four members of bounded degree. Thus greedy selection works. Conditional on deletions, the chosen fixed labels are independent uniform by adding their cycle circulations to the original random solution. Average their failure probabilities over the deletion trials without conditioning the trials on success. This supplies bounded second moments and a simultaneous \(O(L)\) maximum for first-level OR costs in any polynomial list. Fresh constants are handled directly.

**The interpretation.** Flatten positive ORs at line roots. Activate both signs of pivots, arguments of excluded middle, inspected templates with their intermediate connectives, edits, endpoints and signed empty tests. Keep the literal coordinates and distinguished tests at every modulus, with their actual multiplicities. Other nonliteral coordinates of modular sums may be sent to zero. Every projected endpoint is a layer-\(d\) score. A distinguished test itself keeps its full argument by (11), so on joint readings every used increment is exact, including at modular wrap and when the edited child is negated. This projection also works when endpoint chains meet. A passive nonliteral flat signed name may be false since it is only copied as context. A passive positive OR is still flattened. At each pivot or other inspected complement the key is active. By boundedly many activations per line and separately by distinct syntactic gates there are \(O_h(D_F+n)\) relevant keys, including the linear number of distinguished tests and literals. In particular the initial OR tail does not union bound over all hidden argument incidences. A near-solution with defect at each vertex forces use of a different incident input clause, with distinct OR root, so \(D_F=\Omega(n)\).

Here are the replay bills to specify precisely how 59S Loop 3 is used. Throughout **\(h\ge3\)** set

\[
 X=B_d/L,\quad g_0=0,\quad g_j=2g_{j-1}+1,\quad
 J_j=\lceil X^{g_j(s-1)}\rceil\quad(0\le j\le m=h-2),\qquad
 m-1=h-3\ge0 .
 \tag{15}
\]

For each \(1\le j\le m,\ h\ge3\), scan the distinct lower flat candidates for active depth-\((j+1)\) ORs once. A live truth has a compatible reading on the stored list of the name. Store both signs of an active OR and compare them to its flat expansion on joint readings. With current stored cost \(c_i\), buy a live truth on a fresh coin of probability \(\min(1,c_i/J_j)\). Take free truths immediately. Keep one permanent witness if hit, otherwise store the entire remaining live expansion and its complement. A dead omission stays impossible by restriction. For any expansion up to its first witness, its indicator of survival times \((1-1/J_j)^{-\text{attempted live cost}}\) is a supermartingale by the coin inequality, counting only live attempts for that expansion. The surviving cost is bounded by that exposure when unhit, and is zero when witnessed. This gives second moments \(O_h(J_j^2)\) and simultaneous maxima \(O_h(LJ_j)\). Direct modular names cost only one. At stage \(j\) the expected permanent bill is bounded by \(O_h((D_F+n)J_{j-1}^2/J_j)\) using the previous second moments. Stop on failed maxima or on crossing \(B_d/8\) in scan payments alone, counting the crossing and assigning zero subsequent survival to aborted runs.

For \(D_F<\epsilon_h X^s\) a completed choice exists by Markov, because \(n=o(X^s)\) and the following budgets hold at fixed \(h\ge3\).

\[
 s+(2g_{j-1}-g_j)(s-1)=1\quad(1\le j\le m=h-2),\qquad
 s+(g_m+g_{m-1})(s-1)=2 .
 \tag{16}
\]

For clarity, keep the permanent list below \(B_d/2\), including any initial row purchases, removing hit lines. Some line in the unhit ancestry has live mass above \(\lambda B_d\) for small \(\lambda>0\). Otherwise walk backward from false retaining certificates of falsity, reading a pivot and rebuilding one false side before forgetting the old certificates. Charge direct tests and lower names their list cost and a top negative OR the maximum cost of one lower witness, since its falsity needs one true flat member. Charge literals at least one when variable. A false positive expansion precludes compatible true witnesses. A hit parent contradicts its retained true name on a joint test. Weakening and whole-line merges retain the requisite contexts. At a source, joint readings validate the input, the complement or the exact increment. As in 59S, a nonpositive depth-\(h\) name cannot first arise structurally or in a nonsingleton disjunction. The whole expanded equivalence is the bounded exception handled by its two immediate children of depth at most \(h-1\). Scratch is \(O_h(LJ_m)=o(B_d)\) in addition to a constant times \(\lambda B_d\), so the descent cannot terminate.

A positive OR pivot cannot drop a large expansion of top-depth names in one step, since its negative would have to occur. Thus lower and direct names lose \(O_h(LJ_m)\) mass per step and cost \(O_h(LJ_{m-1})\) per hit. Top negative ORs interchange these bounds. Follow the heavier part toward false for a small constant times \(B_d\) divided by its loss bound. At least half its initial mass survives in common by summing first losses. Skip repeats by continuing at the last copy of a flat set. Hit a survivor permanently. Distinct initially large flat sets require distinct positive roots and distinct lines, so these disjoint segments cost in total

\[
 O_h(D_F L^2 J_mJ_{m-1}/B_d)=O_h(\epsilon_h B_d)
                  \qquad(h\ge3,\ m=h-2).
 \tag{17}
\]

With small \(\epsilon_h\) the procedure cannot exhaust the budget, contradicting finiteness. This proves (12). At \(h=3\) the last hit uses \(J_0=1\). The first powers at \(h=3,4,5\) are \(3/2,6/5,12/11\).

**Attack.** Paying the written size of \(U_i\), or a separate query for every occurrence of a tagged edit inside an endpoint, would invalidate (17). Only a low-rank kernel was unfolded in Loop 4. Conversely a free interpretation of a distinguished gate as a new independent bit would fail the signed append clauses of its own definition. The common near-solution for any joint list is what validates both uses.

## Loop 6 · A family that passes (11) and defeats visible-switch localization

Fix \(h\ge3\) and \(0<\lambda<1/2\). Use \(d=1\) and **binary** payloads with ternary outer chains. Reserve a matching of \(\lfloor c_0 |E(H)|\rfloor\) edges, \(c_0>0\) sufficiently small, available greedily. Let \(v\) count the remaining base edges. Monitor the three horizontal layers there. The missing set is a matching. If the sum of the horizontal labels recovers a variable balanced base flow, no nonzero circulation difference can be confined to the missing set, by the single incident edge at its endpoints. Thus the switches in the usual disjoint-square test away from the defect still change monitored labels. More generally assume directly that on a cube of \(A_0\ge v^{1/2+\lambda}\) independent bits each bit changes some monitored label and each horizontal label sees at most one bit.

By 63S (3) there are a constant number of orders on the \(v\) positions such that every nonempty set of size at most \(v^{1/2-\lambda/2}\) has in some order a member at distance greater than \(g=\lfloor\sqrt v\rfloor\) from every other member and both sentinels. Indeed failure for \(u\) members requires at least \(\lceil u/2\rceil\) short positive gaps. Counting compositions costs at most \(2^{u+1}(gu/v)^{\lceil u/2\rceil}\le v^{-\lambda u/5}\) eventually. Union bound after more than \(10/\lambda\) trials.

For each order, layer and \(j\in\mathbb F_5\), form a baseline parity of the indicators of \(j+1\) on **all horizontal links**, including the matching. Append the indicators of \(j\) on that layer in order. Thus for \(j=3\) the initial label is **4** and the appended label is **3**. At every \(C\)-th prefix including zero, branch off by appending three unused private indicators, one from each of three reserved prisms. Use the odd test (11) of this branch as a child in a ternary chain. Choose \(C\) a sufficiently large constant after the number of orders and the matching fraction. The total demand for private prisms is then smaller than the matching. Use the indicator of \(j\) itself on each private link. No later untagged prefix inherits a tag. Supply all these computations from empty, with all signed clauses and residues at each step. This costs \(O_\lambda(n)\) lines and gates, has depth three and passes the enlarged test in Loop 4. The contribution of the baseline on the matching costs at most **five binary rows** in total. After subtracting it the rest of the untagged prefix avoids every private prism. Before subtraction every edited parity is dense on every horizontal link, including those used privately by other gates. Indicators of two different labels do not cancel to a constant.

Discard bits touching more than \(v^{1/2-\lambda/2}\) monitored labels, only \(o(A_0)\). For each remaining bit choose a layer and label that distinguish it and a good order for **all** its toggles in that chain. One chain gets \(A=\Omega_\lambda(A_0)\) bits. Freeze the rest. The baseline may involve every surviving bit, but contributes the same vector to every stage of that chain. Write \(s_i\in\mathbb F_2^A\) for the linear part of each **untagged** selected prefix. Successive vectors differ in at most \(C\) coordinates. Every chosen coordinate spends at least \(\lfloor g/C\rfloor-1\) stages at each value by the isolated toggle. Adding the private indicators perturbs each vector in at most three coordinates, independently of any variation on the reserved matching.

Partition by arbitrary common advice into at most \(2^c\) cells. Suppose on a largest cell every **tagged** odd test has a representation by a binary linear combination of \(r\) arbitrary common functions, a constant and a unary residual in one bit. Modulo constants the restriction map on linear forms has kernel dimension at most \(c\), by the size of the difference span of the cell. Pull back the common span to obtain a space of dimension at most \(r+c\). Then

\[
 s_i=w_i+e_i,\quad \operatorname{wt}(e_i)\le4,\quad
 \dim\langle w_i\rangle\le r+c,\qquad
 \big(A-(C+8)(r+c)\big)(\lfloor g/C\rfloor-1)
              \le4(\lfloor v/C\rfloor+1).
 \tag{18}
\]

Indeed each change of \(w_i\) touches at most \(C+8\) coordinates. A basis of the changes covers every coordinate on which the \(w_i\) vary. Elsewhere the time spent differing from the fixed value is paid by the errors. Hence \(r+c=\Omega_\lambda(A_0)\). On the full cube the distinct tagged supports of size at least two also number \(\Omega_\lambda(A_0)\) by using their span in (18). Their ternary truth functions are independent modulo unary sums by Walsh orthogonality in characteristic three. This last assertion does not assume orthogonality on an advice cell.

**Boundary.** The private tags are allowed to vary with visible switches. Treating them as fixed was unnecessary. If an encoding makes the tags nonlocal on that cube, the stated visibility hypothesis may fail. The system of chains is satisfiable by actual gate values. Its role is to separate two sufficient methods for the pure-line replay. Removing the tags altogether leaves the original unprotected prefix challenge. In particular I have no reduction of arbitrary edited children to (11) and no permission to insert tags into a given proof.

## Finite verification and scope of the audit

Run from the repository root on Core 5.

~~~sh
p=rhofloor/sketches/blueprints/seam_64s_moonshot_unrestricted_resmod6_and_nonrouting_frege/probe_seam64s.py
taskset -c 5 python3 "$p"
taskset -c 5 python3 -O "$p"
taskset -c 5 ./tools/mutate "$p" --seed 64 --limit 10 --check-opt --data-checks
taskset -c 5 ./tools/mutate "$p" --seed 64 --limit 10 --check-opt
~~~

The standalone probe uses integer and rational arithmetic and explicit exceptions. The two baselines had empty stderr and identical 193-byte stdout, SHA-256 `c97ee8ec3370a5fa2bddc80b84668d24bc120f0666ca703a8abb565fdb7ff25d`.

* The incidence fixture counts seven bad triples and checks exact first moments and simultaneous deletion. There are 9,260 oriented stitching cases over both primes and four tolerances, and 686 independent choices of ordered pairs or original columns. Private sites and common erasures are checked coordinate by coordinate. Duplicate ternary fibers fail even when the total intersection is empty.
* All 768 sample, prime and radius cases enumerate every corrected lift and independently reconstruct the set by sparse-error enumeration. There are 3,563 corrected candidates and 14,909 checks of compatible differences over all possible lifted bases. The marked rules use all 432 local residue and branch cases, all 216 three-stage words and a two-edge path with 11 separately essential inputs.
* The private-group checks enumerate all 625 prism circulations, the failed two-tag baseline, the signed mixed differences, 630 weighted character tests and a small saturation fiber. The price and append checks cover depths 3 through 42, rejection of a valid schedule at the wrong depth and 98 residue transitions. There are 22,500 common-contribution cases, 3,036 gap cases, 2,008 subsampled toggles and 255 advice cells.
* The data mode runs the complete witness hook instead of source sampling. All 18 corruptions failed at the intended first obligation in both modes. The separate source run killed 10 of 10 edits by exception in each mode from 1,523 candidates. During development the advice cells caught a stale pivot entry in elimination. Surviving mutations exposed equivalent binary signs, checks insensitive to a reversed derivative, a missing exact gap boundary, weak cell membership checks, an untested depth mismatch and cases in which verifying two always-true implications jointly masked a damaged check. The final probe checks these separately and compares small ranks with explicit spans.

These are finite and sampled checks. They do not certify the asymptotic statements, the imported game lemmas or either unrestricted lower bound.
