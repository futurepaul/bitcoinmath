# Seam 60X · Treewidth, private modular directions and hidden word selection

Stage 1, Lane X. Base `3c654bfbd74498bbd97be7f33ff94acb04a3b695`. [Finite replay](probe_seam60x.py). Logs are binary unless written $\ln$. The constructions allow nonuniformity. No priority claim.

* **A.** Polynomial decay at $n^{3-\epsilon}$ De Morgan and $n^{2-\epsilon}$ full-basis $B_2$ leaves extends from forests to graphs of **any polynomial treewidth** with polynomially many induced components. Even width three separates this from every polynomial forest bound, simultaneously with exponentially many different counts. At the other end, **planar graphs and three components** already admit the entire $\Theta(1/\log n)$ table countermodel. This last statement concerns an inference from small intersections.
* **B.** With no restriction on the output set, one can have a different space of dense modular directions at every candidate, even with unboundedly many different sparse perturbations. For private dimension $t^{\alpha+o(1)}$ and perturbation width $t^{\beta+o(1)}$ the isolation exponent is $1/(2+2\alpha+\beta)$ when $2\alpha+\beta<1$. After normalizing negations, OR and MOD roots are unrestricted. For AND roots the restriction applies only to modular children. The construction defeats literal conjunctions even on average over the levels. For $p=2$ a matching power obstruction for the dimension on the bulk distribution explains the remaining gap.
* **C.** A selector construction gives constant-fraction adaptive clause privacy given a full witness, simultaneously with the uncapped shallow-circuit and formula bounds on long words. Cost is linear in **total raw word size plus verifier work** using the external multiplicative codes of 59X. There is a self-contained near-linear alternative. With **$\Theta(t)$ total cost for $t$ actual tags**, a separate puncture argument allows arbitrarily many local polynomial equations AND a global list of nonzero tests per reader. No common wiring or count condition is used.

I have not obtained polynomial decay for completely unrestricted superquadratic De Morgan or superlinear $B_2$ readers, nor an exponent above $1/3$ for unrestricted depth-two $\mathsf{AC}^0[p]$ or general subpower-degree zero systems. The linear-cost code input has not been proved here. There is no general circuit separation.

## Experiment and inputs used below

Use the [59X experiment](../seam_59x_uncapped_poly_formula_and_depth2_ac0p_isolation/SEAM_REPORT.md). Write $C$ for the 3-CNF, $n$ for **all** variables and $R_x(C)$ for the reader at full candidate $x$ on a fixed tape independent of $C$. The verifier $C(x)$ is free. Value means supremum over randomized readers of minimum probability of exactly one retained witness. All bounds are per candidate and tape. For ordered levels the first $j$ of $t$ binary tags are free, the others independently forced to fair labels. Each legal tag string has one trace. An upgrade replaces the inactive word of the next tag by a fresh active word. All old witnesses stay fixed and, given the new data and the index, either child was equally likely to be old.

Write $s_j,q_j$ for singleton and nonempty probabilities and $q'_j$ for nonemptiness on the old child using the new description. A singleton leaves one child empty, so $s_{j+1}\le2(q_{j+1}-q'_j)$. Since $s_0=q_0$,
\[
  2s_0+\sum_{j=1}^h s_j\le 2+2\sum_{j<h}(q_j-q'_j).                    \tag{1}
\]
For $h=t$ and losses $o(1/t)$ this gives $(2+o(1))/t$. Requiring a uniform pattern on the first $k$ tags with mass $1/(t+2)$ per $0\le k<t$ and double mass at $t$ attains $2/(t+2)$ on each input by summing $[k\ge j]2^{j-k}$. For this strategy an old retained subset is an interval in the order reading tag one first. In particular the graph promises below allow a path.

In Loops 1–4 each position has two words, independent given the labels, uniform on the prescribed fibers of a balanced bit $f$, active at zero. For each selected input bit impose the two implications copying its printed value to scratch, guarded by the label. Evaluate $f$ there with one variable per binary gate and at most four forbidden-tuple clauses per gate. Pin zero and pad shorter clauses by repetition. Every varying description bit is constant or a signed projection, and word bits are readable from signs. Each local legal set has one or two points, hence the full product is affine. For a comparison fix the tape, labels and all words except the changing word. Each of the $K=2^j$ old full candidates is now constant. A Boolean test $T$ of that word has absolute fiber gap $|\mathbb E(-1)^{T+f}|$ on the uniform cube.

**Size convention.** Power bounds hold along the stated families. For fixed power and polylog parameters one may cover intermediate sizes by taking the largest fitting dyadic scale of a deterministic upper budget and adding pinned zeros. In (5) the budget before its fixed constant is $tmr^2$, with successive ratios at most $16$ since each floor grows by at most a factor of two. The padded leaf budgets change by a constant absorbed by the strict slack. The same bounded-ratio argument applies to the explicit power choices in (11). For arbitrary subpower envelopes use the displayed sequence of sizes. Padding by a bounded factor preserves the constant privacy fraction.

## Loop 1 · From forests to elimination orders

**Test before generalizing.** A triangle has vertex count minus edge count zero. Orienting it cyclically leaves no sink. In an ordered star with center first even a connected triple has two sinks. We need both an order and a bound on the number of local maxima.

For each fixing as above one can choose an ordered graph before seeing the changing word. Direct every edge forward. On **every old-side word** assume the induced retained graph has at most $B$ sinks. Set $w$ to the maximum forward degree and put
\[
          Z=\sum_v R_v\prod_{u\in N^+(v)}(1-R_u).                    \tag{2}
\]
On both sides this is a nonnegative integer, positive exactly on nonemptiness by the last retained vertex. No new-side bound is needed. One can instead assume a graph of treewidth at most $w$ with at most $B$ induced **components** on the old side. Indeed take a tree decomposition with bags of size $\le w+1$, make every bag a clique, root the bag tree, and order vertices by decreasing depth of their highest bag, breaking ties arbitrarily. Every later neighbor lies in that highest bag. The two vertex subtrees intersect and their highest nodes lie on the path to an intersection, so the shallower subtree passes through the deeper highest node. Thus forward neighborhoods are cliques of size $\le w$. In any induced subgraph, deleting vertices in this order cannot disconnect their remaining neighbors. Equivalently, inserting in reverse order creates a component precisely at a sink and otherwise attaches to one component. The completion can only merge original components.

Use a positive integer upper bound $B$ and $h=4\lceil\sqrt B\rceil\lceil\log(t+2)\rceil$. For $B\ge2$ use the real polynomial
\[
 P=1-\left(\frac{T_h((B+1-2Z)/(B-1))}{T_h((B+1)/(B-1))}\right)^2,     \tag{3}
\]
with $T_h$ the Chebyshev polynomial of the first kind. For $B=1$ use $1-(1-Z)^2$. This minorizes nonemptiness everywhere. For $1\le Z\le B$ its error is at most $4v^{-2h}$ for $v=(\sqrt B+1)/(\sqrt B-1)$, since the denominator is $(v^h+v^{-h})/2$ and the numerator is bounded by one there. This is $o(1/t)$ by $\ln v\ge2/\sqrt B$. At $B=1$ the old error is zero.

In reader variables $Z$ has degree $\le w+1$ and absolute coefficient sum $\le K2^w$. The recurrence $T_{i+1}=2XT_i-T_{i-1}$ bounds the norm of the numerator by $(7+4K2^w)^h$, since the substituted argument has norm at most $3+2K2^w$. Thus if products through degree $2h(w+1)$ have gap $\eta$,
\[
       q_j-q'_j\ \le\ o(1/t)+(1+2^{2h(t+w+4)})\eta .                 \tag{4}
\]
Apply this inequality under the fixing and then average. Alternatively use the $K$ Boolean summands of (2) as variables, so that degree $2h$ and $w=0$ in the norm estimate suffice if **products of the summands** have the required gap.

**Formula parameters.** Let $0<\epsilon<1$, $\gamma=2$ for De Morgan and $1$ for $B_2$, $\delta=\epsilon/100$, and $a,c\ge0$ fixed. Use the [58X Loop 3 table lemma](../seam_58x_depth2_ac0p_past_third_and_superquad_formula_isolation/SEAM_REPORT.md) with its [Tal shrinkage input, Theorem 1.2](https://eccc.weizmann.ac.il/report/2014/048/download/#page=3). On powers of two $m$, $r=\lfloor m^\delta\rfloor$, the balanced table $f(z,e)=e+\pi(P(Az))$ modulo two uses $O(mr^2)$ gates on $m+1$ bits. Every formula of $\le m^{\gamma+1-\epsilon/2}$ leaves has fiber gap $\le2^{-r/6}$. Put
\[
 t=\lfloor m^{\delta/(4(a+c+1))}\rfloor,\quad
 n=\Theta(tmr^2),\quad w\le t^a,\quad B\le t^c .                     \tag{5}
\]
Then $h(t+w+4)=o(r)$ and $2h(w+1)n^{\gamma+1-\epsilon}\le m^{\gamma+1-\epsilon/2}$ eventually. Indeed $h(t+w+4)=O(m^{\delta/4}\log m)$ and $n=O(m^{1+9\delta/4})$. A product is just an AND tree. Equations (1) and (4) give $(2+o(1))/t=n^{-\Omega_{\epsilon,a,c}(1)}$ at the stated budgets.

**Depth two.** For polynomial $w$, each summand of (2) is one polynomial-size depth-three $\mathsf{AC}^0[p]$ reader over depth-two readers with free negations. Use the [58X Loop 2 product lemma](../seam_58x_depth2_ac0p_past_third_and_superquad_formula_isolation/SEAM_REPORT.md) with $H=h$, $T=(t+1)H$. It supplies gap $\le2^{-6T}$ through $2H$ factors at word cost $T^{1+o(1)}$. Therefore $B=t^{b+o(1)}$ gives $n=t^{2+b/2+o(1)}$ and the same sharp ordered value, for **any fixed polynomial width**. For unrestricted-length zero systems of degree $t^{o(1)}$ use (4) in the original variables with $H=h(w+1)$, increasing $T$ to $(t+1)H$. The same lemma gives $n=t^{2+b/2+a+o(1)}$ for $w+1=t^{a+o(1)}$. Negating an entire zero system is not being treated as another zero system.

**Strict separation from forests.** At the last comparison take $L=2^{t-3}$ successive layers of two options. Join consecutive layers completely and put optional duplicate leaves on each option. Consecutive four-vertex bags plus pendant edge bags suffice. Select one option at each layer, together with all of its duplicates, so the result is connected. For the first $d=\lfloor t/2\rfloor$ layers give option one $2^i$ leaves at layer $i=0,\ldots,d-1$. This uses $\le 2^{t-1}$ vertices eventually. Ignore extras. The totals are all $L,\ldots,L+2^d-1$.

Use $d$ independent word bits for these choices and pairwise independent fair choices elsewhere from distinct nonzero binary forms on a separate $t$ bits. Every assignment to these source bits occurs on the old fiber by the table pad, or by a spare majority group for the modular example. Average over the source bits **uniformly as a counting argument**. All $M$ used vertices have probability $1/2$, edges between different options have joint probability at most $1/4$, and any forest has at most $M-2L$ edges inside options. Discard unused vertices. Its expected number of induced components is at least
\[
              M/2-(M-2L)/4-(M-1)/4>L/2 .                            \tag{6}
\]
No forest chosen before the word works at polynomial cost. Index vertices by the first $t-1$ tags and ignore the last tag. Read one fixed label's word at position $t$. At earlier comparisons the output is fixed in the varying word, so even a path suffices there. At the last comparison with the opposite label forced the separation applies. These tests fit both formula budgets (a balanced De Morgan parity costs $O(t^2)$) and depth two at $p=2$. The probe also exhausts the $6^4$ labeled trees for three layers without duplicates.

## Loop 2 · Planarizing the all-level table obstruction

Here the readers are the **relaxation** of [59X, (4)](../seam_59x_uncapped_poly_formula_and_depth2_ac0p_isolation/SEAM_REPORT.md), with its parameters $t=\lfloor m^{\delta/8}\rfloor$, $d=\lfloor m^{\delta/4}\rfloor$. On each comparison any Boolean function of $\le d$ readers and a single auxiliary formula of at most half the table lemma budget has gap $\le2^{-r/8}$. Retain this constraint for every tape. Add the promise that each old face admits a planar graph with at most **three** induced components per old word. The value is still $\Theta(1/\log n)$. The upper bound is (1) through $\lfloor\log d\rfloor$ by testing all old readers. Here is the construction for the other direction.

**Crossing test.** Simply filling in every edge incident to a selected vertex can turn one hit into many. Instead place $P$ terminals in strictly convex position with no triple interior chord crossing, draw the complete graph, and replace each crossing by a vertex subdividing both chords. Generic perturbation avoids concurrence since there are only finitely many forbidden incidences. There are $M=P+\binom P4$ vertices. At a crossing of $ab$ and $cd$ put
\[
                      (R_aR_b)\lor(R_cR_d).                        \tag{7}
\]
For any terminal pattern the enabled vertices are exactly the selected terminals and the interiors along all paths joining selected pairs. Thus a nonempty induced set is connected, zero and one are preserved, and each output examines at most four terminal bits. Four vertices selected together test the OR versus XOR at the diagonal crossing.

**Slot layout.** Use [59X Loops 1–2](../seam_59x_uncapped_poly_formula_and_depth2_ac0p_isolation/SEAM_REPORT.md) at moment order $4d$ with scale $b=100(t+2)^2$, vector length $U=b(4d)^2$. In brief the signed law from evaluating the Lagrange interpolant on $bi^2$, $0\le i\le4d$, at one and subtracting $\delta_1$ kills degrees through $4d$. Normalize the positive and negative parts to off and on. By 59X (3) their probabilities at zero and one respectively are at least $1-6/b$ and $1-4/b$. Uniform subsets at these sizes agree on every $4d$ specified coordinates by the falling-factorial formula. For every position, label and word string independently supply two vectors, on at its status and off at the other, independent given status.

Take $P=U^3$ terminals per guess and the least $H$ with $2^H\ge (t+1)M$. Thus $H=O(\log m)<t$. The first $H$ tags encode a guess $H+1\le g\le t$ and one of the $M$ slots, rejecting unused codes. Require zero tags from $H+1$ through $g$. A terminal $(a,b',c)$ checks vector zero of **both** words at $g$ at entries $a,b'$ respectively. At $g<t$ it checks vector one of the label opposite its tag at $g+1$ at entry $c$. At $g=t$ require $c=0$. Crossing slots use (7) on terminals with this same suffix. On the event of exact on and off sizes at all words, of probability at least $1-24t/b$ for any fixed input, only $g=j$ can fire at levels $j>H$. Its suffix is forced and exactly one terminal fires. Mix equally with the prefix strategy through $H$ for all smaller levels.

**All fixings, including bad vector sizes.** At level $j$ only guesses $g=j,j+1$ can depend on the changing word. Below $H$ neither exists. When such a guess exists, $j\ge H$ and $g\ge j$, so the forced suffix together with the zero rule either excludes the guess or leaves precisely one complete block of $M$ slots. Use its planar graph. All other vertices have fixed outputs in this comparison. Connect the fixed hits in a path, leaving fixed misses isolated. This is a disjoint union of planar graphs with at most three occupied components, chosen before seeing the changing word. This argument would fail for an incomplete block that omitted an interior crossing.

Finally each of $d$ outputs reads at most four entries apiece of the changing word. The good-tape argument of 59X still works. For each fiber, pattern of $\le4d$ entries and auxiliary formula, the empirical intersection mean over $2^m$ strings deviates from the common pattern probability times the formula's fiber mean by more than $2^{-m/4}$ with probability $\le2\exp(-2\cdot 2^{m/2})$ by independent sampling. Union bound over $\exp(\mathrm{poly}(m))$ specifications and discard bad tapes. Summing errors costs at most $2^{4d+1}(2^{1-m/4}+2^{-r/6})\le2^{-r/8}$. The discard costs $o(1/t)$ in payoff. The price is potentially exponential reader size. Even genus zero does not extend Loop 1 by small-intersection information alone.

## Loop 3 · Keep one accepting guard, with an unrelated polynomial at each leaf

An OR of exponentially many candidate outputs is the difficulty in (1). Consider the more general test on a cube
\[
              T(z)=\bigvee_i \left(G_i(z)\land[P_i(z)\ne0]\right),   \tag{8}
\]
where the $G_i$ are conjunctions of at most $W_0$ distinct literals and the $P_i$ have degree $\le d_0$ over a fixed $\mathbb F_p$. After discarding contradictions there need be no bound on list length (a finite cube permits finite lists). Each guard and polynomial may be completely different.

**Failed stronger inference.** For three disjoint two-literal guards and density $1/2$, the probability some guard retains both bits is $37/64$, while that for a specified guard is $1/4$. With many disjoint guards the first probability tends to one. A bound on the largest surviving guard cannot be substituted for a bound on the error.

Take a uniform complete input and then, independently, a set of stars with density $\rho$. Fix all other bits as in the input. Delete every term with more than $L$ live guard literals and simplify the others. For each positive complete input fix its first accepting term **before choosing stars**. No negative can be made positive, and an error requires deletion of that particular term. Hence the joint error is bounded by
\[
        \Pr[\operatorname{Bin}(W_0,\rho)>L]\le
                     (e_{\rm nat}W_0\rho/(L+1))^{L+1}.             \tag{9}
\]
This holds conditional on earlier restriction histories if the next star locations are independent of the completion and the earlier representation is fixed. It does not condition the completion on any acceptance event for subsequent correlation estimates.

On every resulting cube absorb each surviving guard into its polynomial. The following identity uses **one list over all candidates**, for independent uniform field coefficients:
\[
 [\exists i:\ Q_i\ne0]=\frac p{p-1}\mathbb E_\lambda
                   [\textstyle\sum_i\lambda_iQ_i\ne0] .            \tag{10}
\]
At a nonzero vector the dot product is uniform. Taking the $(p-1)$st power gives Boolean values at degree $\le(p-1)(d_0+L)$. For a balanced target, the sign correlation of the list is bounded by $p/(p-1)$ times the maximum sign correlation of these powers, as the constant term has mean zero against the target. Equations (9)–(10) do not require common polynomials or low dimension of the union of their coefficient spaces.

For the next loop use XOR of $k$ disjoint odd-$\ell$ majorities with each vote the parity of its own bundle of $b$ inputs. This balanced status has $O(k\ell b)$ gates by XOR chains and tree addition, with $O(i\ell/2^i)$ gates at height $i$ per majority. When every bundle retains a star, keep one by locations alone and freeze the rest fairly. Each parity then becomes a signed literal of a different fair bit. Use [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, Theorem 1, revision 1](https://eccc.weizmann.ac.il/report/2026/208/revision/1/download/#page=2), giving absolute sign correlation at most $(4D/\sqrt\ell)^k$ with Boolean-valued degree-$D$ polynomials over any field. A fixed complement of selected inputs preserves degree. Charge twice any joint simulation error and at most one per failed restriction, averaging over the full uniform completion experiment. No conditioning on a rare polynomial value is needed.

## Loop 4 · Arbitrarily many private spaces at depth two

For fixed prime $p$, use integer envelopes $r\ge1$, $w\ge1$, $D_0\ge1$, of sizes $t^{\alpha+o(1)},t^{\beta+o(1)},t^{o(1)}$ with $\alpha,\beta\ge0$ and $2\alpha+\beta<1$. The following hypotheses are on the changing word after fixing all other data. Every candidate can have its **own** type.

1. Allow polynomial-size depth-two $\mathsf{AC}^0[p]$, with arbitrary literal negations, repeated wires and skipped levels. Normalize the output complement and absorb negated MOD gates into residue sets. OR and MOD roots are unrestricted. At an AND root, for each bottom modular test its linear part must be a combination of $r$ common linear forms **within this candidate** plus a vector of support at most $w$. The perturbations need not share support. The outer AND can also include ordinary AND, OR and literal inputs.
2. More generally allow a conjunction of arbitrarily many predicates, each depending on the values of the same $r$ private degree-$D_0$ polynomials and on $\le w$ other bits per predicate. This includes zero systems whose polynomials become local under the specified substitutions. One can include a further arbitrary OR of nonzero degree-$D_0$ tests as an AND factor. Neither the list length nor the number of possible retained counts is bounded.

**Parameters and conclusion.** Put
\[
\begin{split}
 L&=\lceil\log^2(t+2)\rceil,\quad W=\max(w,L),\\
 d_0&=\max\big((p-1)\max(L,p-1),\ ((p-1)r+1)D_0\big),\\
 D&=(p-1)(d_0+L),\quad k=\lceil 8\log(t+2)\rceil,\\
 \ell&=64D^2+1,\qquad b=\lceil tW\log^4(t+2)\rceil .                 \tag{11}
\end{split}
\]
Then on the preceding family
\[
        n=\Theta(tk\ell b)=t^{2+2\alpha+\beta+o(1)},\qquad
        \mathrm{value}=(2+o(1))/t .                               \tag{12}
\]
For instance $\alpha=1/8,\ \beta=1/4$ gives exponent $2/5$. With subpower parameters the exponent is $1/2$ even for any mixture of all plain depth-two circuits and unrestricted MOD roots with arbitrary bottom gates. In particular literal conjunctions cannot attain inverse-polylogarithmic success averaged with the level weights of (1). The longer bundles are essential in this construction.

**Preparation.** Use the following two elementary restriction estimates from [56X Loop 3](../seam_56x_zero_conjunctions_subquad_witness_secrecy_and_formulas/SEAM_REPORT.md). The restriction locations are common across candidates. Each simplification may differ.

* At density $1/8$ make bottom literal conjunctions and disjunctions constant or of width $\le L$ after branching on $O(t)$ exceptional bits **per circuit**. Indeed greedily remove $L$ remaining stars from each encountered nonfalsified wide term (complement ORs first). For $u=\lceil 10t/L\rceil$ batches, failure is at most $(S(2/9)^L)^u$ for size $S$. In scanning a specified gate, the first fresh symbol other than a satisfying fixed bit is a star with probability $2/9$. Previously exposed fixed bits can be skipped or kill the term and previous stars have been removed. Union over gate sequences gives the estimate. It is $o(2^{-t}t^{-5})$ for each fixed polynomial size bound by (11). Skip this operation for type 2.
* At independent density $1/(1000W)$, a width-$W$ CNF restricts to a tree of depth $<A$ except with probability at most $\sum_{i\ge A}(8W\rho/(1-\rho))^i$ for $\rho=1/(1000W)$. This is the ordinary single-DNF switching estimate after complementation. For a long canonical path use a prefix through entire first-nonfalsified-term batches reaching $A$. Change the queried stars to satisfying fixed bits and record within-term positions, batch endings and path answers in at most $(4W)^i$ ways. Recover each term as the first nonfalsified term, restore path answers before finding the next one, then return the queried positions to stars. The weight ratio is $(2\rho/(1-\rho))^i$. There is no term-count factor.

On each exceptional assignment, a MOD root is already a Boolean polynomial of degree $\le (p-1)\max(L,p-1)$ by interpolating the bottom affine residues and then the top residue predicate. An OR root becomes a list of nonzero tests of degree at most $\max(L,p-1)$ by flattening or keeping its individual inputs. These cases need only the exceptional literals as guards. At an AND root, enumerate the $p^r$ values of the private forms. Each pin has an exact factor $1-(P-a)^{p-1}$, with all pin factors together of degree at most $(p-1)rD_0$. On treating these values as constants the remaining modular predicates depend on at most $w$ bits each. Their conjunction and the ordinary gates form a CNF of width $\le W$ by forbidding failing local assignments. The same argument works for type 2, multiplying any extra list entry by the pins. This substitution defines a CNF on the unconditioned cube, correct on the pins. It never assumes independent bits conditional on those pins.

The total number of CNFs across candidates, assignments and private values is $2^{O_p(t)}$ since $r=o(t)$. Thus $A=C_p t$ rounded up for a sufficiently large constant makes the second failure probability $o(t^{-5})$ after union. Treat earlier exceptional bits as constants on their respective branches and keep the assignment indicators. Listing accepting tree paths yields exactly (8) on good restrictions with $W_0=O_p(t)$ (exceptional literals plus the path) and degree $\le d_0$. Constants and surviving partial assignments are allowed. Gates of smaller depth are included.

**One last restriction.** Use density $1/t$ for (9). Its error is $o(t^{-5})$ since $L$ grows quadratically in $\log t$. Sample all three sets of stars independently even on bits mentioned in decision trees. The final density is $1/(8000Wt)$ and the probability of an empty bundle is at most $k\ell\exp(-b/(8000Wt))=o(t^{-5})$. This is an unconditional union bound. On good final cubes (10) and (11) cost at most $p\,2^{-k}/(p-1)$ by Loop 3. Thus each comparison has loss $o(1/t)$ as required. Polynomial budgets in the usual description length are covered since $\log n=O(\log t)$.

**Difference from a shared bank.** [55X Loop 6](../seam_55x_witness_hidden_3cnf_deg4_phase_and_ac0p_isolation/SEAM_REPORT.md) allowed $2^r$ families of common spaces. For example take $p=2$, $j=\lfloor t/2\rfloor$ and assign the $2^j$ possible linear parts on $j$ raw coordinates to distinct old candidates, one row per candidate. Covering even their restrictions to $j$ independent raw coordinates by $2^R$ spaces of dimension $R$ plus radius $w'$ requires
\[
                  2^{2R}\sum_{i\le w'}\binom ji\ge 2^j .           \tag{13}
\]
This fails for $R,w'=o(j)$. A single row is easy by (10) alone. To see why the private-space proof is useful, one may include many different local tests with each such row. For example impose that the private form equals each of a disjoint set of pairs' ORs, a conjunction of local predicates under that pin. The counting separation is one of representations. It does not rule out other representations of their resulting functions.

**What the restriction cannot remove.** Even an affine system with $r$ independent rows can retain all its rank. Repeat each of $r$ basis columns $s$ times. Under density $\rho$ the probability of full rank is $(1-(1-\rho)^s)^r$. In the finite example with three repetitions the rank-$i$ histogram is $\binom ri7^i$. The deleting step (9) controls only literal guards.

There is a stronger attack on (11) itself for $p=2$. For any fixed $\alpha<1/2$ as in (11), allow dimension $\sqrt\ell\,\mathrm{polylog}(t)=t^{\alpha+o(1)}$ with a possibly larger polylog factor than the specified $r$. Apply [59X Loop 4](../seam_59x_uncapped_poly_formula_and_depth2_ac0p_isolation/SEAM_REPORT.md) **to the votes** as bundle length one. Indeed conditional on either fiber the vote vector has exactly the conditioned independent-bit law, since every vote vector has $2^{(b-1)k\ell}$ preimages. In a trial require the proposed vote directly by a single parity test on the actual bundle. Guessing a whole bundle assignment would incorrectly cost $2^{1-b}$ per occurrence. The probe verifies the repeated-sample probabilities. The earlier result applies since $k$ is polylogarithmic and $\ell\le t^{2-\xi}$ for some fixed $\xi>0$. In its notation $s=2k$, $u=\lceil32s^2\sqrt\ell\rceil$ samples per group and $B=\lceil s^6\log^4(t+2)\rceil$ window half-length. Each candidate uses at most $2Bsu$ affine equations. The header length $O(\log t+Bs(u+1)+B)$ is $o(t)$. The same trials shared on suffixes give $\Omega(B^{-2})$ singleton probability at each bulk level averaged over the words and tape. Thus the exponent of the dimension dependence on this distribution is tight up to subpowers. This obstruction concerns the bulk distribution. It gives no lower bound on worst-input success. The full AND of dense modular tests remains open on other families.

## Loop 5 · A private selector for arbitrary pairs of words

The flag check in 59X has output zero on legal tags. To use a nonlinear status circuit we need an **output word**, and its selected bits can be nonzero. Merely adding a private check to a public long-word verifier would leave the original signs exposed.

Write $M$ for the number of bit positions across **one** word per tag (so $M=tm$ for common length $m$). At position $i$ print an encoding of the pair of bits $d_{i0},d_{i1}$, with selector $x_{\tau(i)}$ the tag for its word. Put $D_i=d_{i0}+d_{i1}$ in characteristic two. The output is $y_i=d_{i,x_{\tau(i)}}$. Run a deterministic verifier of cost $G$ on the selected words. For the isolation applications this is a separate status computation per tag.

**Separating fixture.** Use binary rows packed least significant coordinate first. Take $A=\langle93,98\rangle$, $B=\langle21,122\rangle$ on seven coordinates with the first two systematic. The spans of coordinatewise products are
\[
\begin{split}
 A*B&=\{0,21,47,58,77,88,98,119\},\\
 A*A&=\{0,29,34,63,64,93,98,127\}.                                \tag{14}
\end{split}
\]
The distances are three and one. Mask 9 annihilates the square but fails on the mixed product, while 25 does the reverse. The probe also duplicates a dual generator, which doubles the number of certificates. These tests distinguish both choices in the following construction.

**Linear version.** Take linear codes $A,B,C$ over $F=\mathbb F_{2^r}$, $r$ constant, of common length $N=O(M)$, with $A*B\subseteq C$, $d_{\min}(C)\ge\Delta N$, common independent positions $I$ of size $M$ and bounded-weight row bases $H_A,H_B$ for the respective duals. Write $J$ for the zero extension from $I$. Extend $I$ to an information set of $A$ and complete the extra entries by zeros. Enforce $H_AX=0$ and $X_i=x_{\tau(i)}$ at $i\in I$. Repeated copies of a selector simply use equality gates. This defines $X$ uniquely. Use $\beta_0=1,\ldots,\beta_{r-1}$ as a binary basis, $X_{i\ell}$ as basis bits, and zero data outside $I$.

Independently draw $b$ uniform in $C^\perp$ and $a$ uniform among arrays whose site sums are in $B^\perp$. Use logical records and a selected sum
\[
 \begin{split}
 z_{i\ell c}&=a_{i\ell}+\beta_\ell c(b_i+D_i)+[\ell=0]d_{i0},\\
 v_{i\ell}&=z_{i\ell,X_{i\ell}},\qquad V_i=\sum_\ell v_{i\ell},\\
                    H_B^\top u&=V-J(y).                            \tag{15}
 \end{split}
\]
In the last equation the $y$ bits are unknown witness wires. The sum $V$ is the aggregate offset plus $b*X$ plus $J((d_{i,x_{\tau(i)}})_i)$. The coordinatewise term $b*X$ pairs to zero with $B$ by the mixed containment. There is no nonzero vector of $B^\perp$ supported on $I$, by independence there. Hence $y$ must be exactly the selected bits, and then $u$ exists uniquely by independence of the dual rows. This works also on tags later rejected by the status check. A changing data bit in (15) enters each printed digit as a signed projection or constant after fixing the other label and masks. For $\ell=0$ the $d_{i0}$ terms cancel when $c=1$. For $\ell>0$ the only varying digit of the $D_i$ term is the $\ell$th.

Implement a printed bit with a separate product wire, forced to equal the bit when its selector literal is true and to be zero otherwise. Two guarded implications using a pinned true variable and one zero implication suffice. Vary only the signs of the pinned variable. Sum **after** these products. All field operations in the verifier are fixed binary linear maps with a constant number of XOR gates per incidence, using chains even at dense columns of $H_B$. Thus the selector has linear size. The whole trace is determined by the tag and selected records. It is affine in the tags for a fixed description up through the selector. Separate status computations, even nonlinear ones, each give fixed traces on a one- or two-point local set, so affineness on the legal face persists.

**Privacy and exact upgrades.** Fix any tag independently of the masks. For any two data arrays agreeing on its selected bits $y$, the full trace has the same law. In fact $v$ is uniform on the coset of arrays with site sums in $B^\perp+J(y)$ independently of $b$, by translation in (15). Given the trace the opposite records satisfy
\[
          z_{i\ell,1-X_{i\ell}}=v_{i\ell}+\beta_\ell(b_i+D_i).       \tag{16}
\]
Any fewer than $d_{\min}(C)$ coordinates of $b$ are jointly uniform, since a deficient projection of the dual would extend by zero to a shorter word of $C$. This proves equality of the joint laws with the trace for all such sets of sites. In the long-word application, on a fixed common legal tag the selected words themselves have the same independent active laws for all compatible faces. Integrate the preceding conditional identity over these words. A uniform witness under independent fair forced labels also has uniform tags at every level. These statements hide the face, with no promise to hide selected data actually delivered to the verifier.

For a changed bit at $i$ of label $c$, keep all masks. Exactly the logical record $(i,0,c)$ toggles its digit zero and every $(i,\ell,1)$ for $\ell>0$ toggles digit $\ell$. On old tags the former label is unselected and the latter selectors are zero, even when $c=0$. No selected digit, product, partial sum, certificate or status wire changes. Each newly legal sibling now decodes the replacement word and passes. Given the upgraded data and masks the two active words have independent identical laws, so the fair-child calculation survives. In the one-bit fixture the sibling goes from a nonzero syndrome precisely at that site to zero. Checking only an old witness could miss an upgrade that did nothing.

If $G>M$, split each logical bit into $R=\max(1,\lceil G/M\rceil)$ bits with prescribed XOR, choosing uniform independent splits conditional on the sums. Couple using independent zero-sum masks plus injection in copy one. Gate each copy separately before summing. The trace reveals the selected splits, uniform conditional on selected sums. Partial observations of a hidden split are uniform and independent of its sum. A site can matter only after completing a hidden split at cost $R$ queries. Consequently $\Theta(M+G)$ variables and clauses suffice with privacy for any fewer than $R d_{\min}(C)=\Omega(M+G)$ clause records. Public records give no information and each varying record uses at most one bit. For adaptive queries fix the coins and each transcript. Its probability is exactly the fixed-set probability of the prescribed answers at those indices, also for repeats. The result concerns a single independently supplied legal tag and one description. Comparing two descriptions or choosing the tag after inspecting the masks is outside the guarantee.

**External code dependence.** Use [Li, Theorem 1.3, v1](https://arxiv.org/pdf/2612.16305v1#page=3) as in [59X Loop 6](../seam_59x_uncapped_poly_formula_and_depth2_ac0p_isolation/SEAM_REPORT.md). For fixed sufficiently large power of two $s$, $q=s^{64}$, the codes over $\mathbb F_s$ have the stated product containment and constant relative distance, rate at least $\alpha=3/(4q^{15})$ and a common transitive action. Translating one information set gives expected intersection at least $\alpha^2N$. [Definitions 4.1–4.3](https://arxiv.org/pdf/2612.16305v1#page=19) impose local linear checks on at most $q^3$ incident triangles, so take independent subsets of the extended local dual rows. [Definition 3.3, Lemma 3.4 and Section 3.4](https://arxiv.org/pdf/2612.16305v1#page=18) give lengths $|G_m|\to\infty$. Truncation maps $G_{m+1}$ onto $G_m$ on generators and adds at most four basis words of length $m$ per matrix entry (the four phases of the periodic word $zxzy$). Nine entries give ratio at most $q^{36}$. The first adequate length with $\alpha^2N\ge M$ therefore suffices. I use the preprint’s main theorem as an external assumption.

### Elementary near-linear implementation

Here is a self-contained alternative at $O(M\log^3(M+2)+G)$ cost, adapting the [58X joint matrix lift](../seam_58x_depth2_ac0p_past_third_and_superquad_formula_isolation/SEAM_REPORT.md) to **output** arbitrary words. The reason to lift the matrix jointly is that all basis bits use one slope. Protecting them separately could let a sampler buy that slope through just one of the basis directions.

Take $u$ the least power of two $\ge\max(2,M)$, $N=4u$, $r=\log N$. A field $F$ with $N$ elements can be obtained as the roots of $Z^N-Z$ in a splitting field over the binary field (adjoin irreducible factors successively). The derivative is one and the roots are closed under addition, multiplication and nonzero inversion. Take a binary basis starting with one. Use the full evaluation code of polynomials of degree $<u$ for both $A,B$, with systematic values on the subspace spanned by the first $r-2$ basis vectors. Let $E$ be the $N$ by $u$ interpolation-and-evaluation matrix. Use $C$ of degree $\le2u-2$, so the distance is at least $N-2u+2$ by the root bound. Repeat tags on the first $M$ systematic positions and set the others to zero. Replace the last line of (15) by **computing** $E^\top V$, which reads precisely the systematic output vector padded by zeros.

To see the cost, let $S_i$ be the monic vanishing product on the span of the first $i$ basis elements. Then $S_0=Z$ and $S_{i+1}=S_i^2+S_i(\beta_i)S_i$ by splitting the two cosets. Thus $S_i$ is additive, constant on each coset of its kernel and distinct on distinct cosets. Products of the $S_i$ indexed by the binary digits of $j$ give monic polynomials of every degree $j<u$. In this basis at a node of length $2^{i+1}$ split $f=f_0+S_i f_1$ into its two coefficient halves. Send $f_0+c f_1$ to the two children with distinct known coset constants $c$. The pair is invertible by subtraction and division by a fixed nonzero difference. Recurse to evaluate or interpolate on a coset. Interpolate once and evaluate on four cosets for $E$. Reverse the linear circuit over the field, summing contributions at fan-out, for $E^\top$. Both directions take $O(Nr)$ field additions and fixed multiplications, each at most $O(r^2)$ binary XOR gates.

Write $M_b$ for the binary matrix of multiplication by $b$. Choose $L=64r^2$ pairs of $r$-bit columns $u_k,v_k$ so that
\[
              \mathcal L(h)=\sum_k h_k u_k v_k^\top                 \tag{17}
\]
is onto and every nonzero matrix functional pulls back to a word of weight at least $L/8$. For independent uniform columns a nonzero bilinear form is one with probability at least $1/4$, by exposing one column first. For any nonzero functional the probability of weight below $L/8$ is at most $2^{L/8}(7/8)^L$ by averaging $2^{-\mathrm{weight}}$. Union over $<2^{r^2}$ functionals gives existence, including surjectivity. The first passing array in a finite enumeration suffices. No polynomial-time search is claimed. Fix $\kappa$ with $\mathcal L(\kappa)=I_r$.

With $b$ as before draw independent uniform $h_i$ in the preimages of $M_{b_i}$. Use uniform binary offsets $a$ subject to $E^\top(\sum_k u_k a_{ik})_i=0$. For $\sigma_{ik}=v_k^\top X_i$, $\lambda_k=v_k^\top 1$ in binary columns, print
\[
 z_{ikc}=a_{ik}+c h_{ik}+\kappa_k(cD_i+\lambda_k d_{i0}),
 \qquad V_i=\sum_k u_k z_{ik,\sigma_{ik}} .                         \tag{18}
\]
The data contribution is $D_iX_i+d_{i0}$ since $\mathcal L(\kappa)=I_r$. On systematic sites $\sigma_{ik}=\lambda_k x_{\tau(i)}$, so each selected data contribution at the bit level is $\kappa_k\lambda_k y_i$. In particular replacing the unchosen bit leaves these actual products fixed. The selected array is again uniform in the output coset independently of $b,h$. Conditional on it, the opposite differences are $h_i+\kappa D_i$, uniform preimages of $M_{b_i+D_i}$. Fewer than $L/8$ of their entries at any site are uniform independently of this matrix by the same annihilator argument as in (16). Shifting a single column of the identity can fail even over $\mathbb F_4$, where the four multiplication matrices in column packing are $0,9,14,7$ and adding 1 gives a disjoint set.

Computing the selectors and combining the outputs costs $O(NLr)$ binary gates. Split each logical bit into $R=r+\lceil G/(NL)\rceil$ copies as above. A fixed query set charges a site only if at least $L/8$ of its opposite bits have all copies sampled. Thus any fewer than $R(L/8)(N-2u+2)$ queries give the same joint law with the trace. This is a constant fraction of the entire cost. The field, search and all masks are used by the instance maker. They do not contribute extra witness choices.

**Simultaneous isolation.** In both implementations, condition on masks including the zero-sum split coins. Old candidates are fixed for **every** value of the unchosen changing word. Each varying printed digit is a constant or signed projection of a single changing source bit. Hence the comparison proofs apply verbatim to the compiled descriptions, including mixed wiring across all candidates. For example the [56X Loops 2–3](../seam_56x_zero_conjunctions_subquad_witness_secrecy_and_formulas/SEAM_REPORT.md) unrestricted polynomial-size depth-$d$ $\mathsf{AC}^0[p]$ bound gives
\[
 \mathrm{value}=(2+o(1))/t=n^{-1/(1+2\max(1,d-2))+o(1)}
                       \quad(d\ge2),                               \tag{19}
\]
with constant-fraction full-witness privacy, in either implementation. The unrestricted degree-$t^{o(1)}$ zero systems give $n^{-1/3+o(1)}$ likewise. The [56X Loop 5](../seam_56x_zero_conjunctions_subquad_witness_secrecy_and_formulas/SEAM_REPORT.md) parity-word proof gives polynomial decay for $n^{2-\epsilon}$ De Morgan readers. In the elementary option start with $\epsilon/2$ to absorb the polylogarithmic overhead. Loops 1 and 4 also transfer with their stated restrictions. Formula comparisons in Loop 1 may similarly take a smaller slack parameter. The projection assertion only fixes **one changing label per site** in this application. For the many-word comparison below, on a forced site only one label varies as well.

## Loop 6 · Linear in the actual tag count, with local equations and global nonzero tests

This loop has $t$ tags, $M=bt$ for **constant** $b$, and a uniform random upgrade order. Use the linear version of Loop 5, or its elementary version at $O(t\log^3(t+2))$ cost. Active labels carry the zero $b$-bit word and inactive labels independent uniform nonzero words. Check that every selected bit is zero. This gives full-witness privacy as above. All $t$ positions are symmetric in the law of the raw words and in the upgrade order.

Fix a prime $p$, constant $D\ge1$, $b=D+1$ initially. On fixed masks, labels, tape and free set, write $s=t-j$ for the number of remaining inactive words. Old candidates are constant. Suppose every reader on these words has the form
\[
          \left(\bigwedge_a [F_a=0]\right)
                \land \left(\bigvee_c [P_c\ne0]\right),              \tag{20}
\]
with arbitrary lengths, all degrees at most $D$ over $\mathbb F_p$, and each $F_a$ involving at most $w$ **sites**. The $P_c$ have unrestricted support. Different readers need not share any polynomials. One can impose this directly on description bits by restricting each local equation to records at $\le w$ tags, as every varying bit is a signed single-bit projection under these fixings. The identity is needed also upon replacing any one inactive word by zero. A constant nonzero payload is permitted.

For $1\le w\le t^{1-\xi}$ with fixed $\xi>0$, the worst-input success satisfies
\[
 \begin{array}{ll}
     O_{p,D}((w/t)^{1/3}) & \text{for (20)},\\
     O_D((w/t)^{1/2}) & \text{with only the conjunction}.
 \end{array}                                                       \tag{21}
\]
For the mixed case, if each candidate's local equations together inspect at most $a$ bits per site, with $a$ fixed, a constant larger alphabet gives $O_{p,D,a,k}((w/t)^{(k+1)/(2k+3)})$ for any fixed integer $k\ge0$. Thus for constant $w$, the mixed class reaches every exponent strictly below $1/2$ with that per-site condition. No bound on the number of bits used by the **payload** is required. For example, a conjunction of arbitrary many literal conditions with one tested bit per site, followed by a private list of global quadratic nonzero tests, is included.

**Why two kinds of tests matter.** On the punctured alphabet $\mathcal A=\{0,1\}^b\setminus\{0\}$ the polynomial $\prod_i(1-z_i)$ vanishes everywhere but accepts the missing point as nonzero. Allowing degree $b$ in a local zero constraint could test absence of the missing point with certainty at every site. Even for degree one, taking an OR over all $|\mathcal A|^s$ exact tuples of nonzero words gives one before and zero after any replacement. This rules out applying the global nonzero-list lemma directly to an arbitrary OR of conjunctions. We will stop (1) early and simplify only the local part.

**Step 1. Short accepting paths under the old law.** Multilinearize. Evaluation on $\mathcal A$ is injective on multilinear polynomials of degree $<b$. A polynomial vanishing off zero is on the cube a multiple of the missing-point indicator above, whose nonzero multiples have degree $b$ by unique multilinear expansion. This injectivity also holds on products for individual site degrees $<b$, by applying it successively. Any nonzero polynomial of total degree $\le D$ fails the zero test with probability at least
\[
                       \delta=(2^b-1)^{-D}.                       \tag{22}
\]
Take a monomial of maximal degree, retain the at most $D$ sites it touches and freeze all other sites arbitrarily. Its coefficient survives, since a contributing strict superset would have larger degree. By injectivity at least one assignment works. For a nonzero constant the assertion is immediate.

To check the conjunction take the first remaining polynomial not identically zero after the exposed values, reveal all its sites and reject if it is nonzero. Repeat, removing tautologies. On the old law the unexposed sites are still independent uniform punctured words. Each trial passes with conditional probability at most $1-\delta$. The rule uses identities on the full cube, so the accepting paths remain sound even on inputs containing zeros. Reject after $A=\lceil C_{b,D}h\rceil$ trials if unfinished. For $j<h$, failure of this truncation on the old side costs at most $2^h(1-\delta)^A\le 2^{-2h}$ by choosing $C_{b,D}$ large enough. Each accepting path now has a guard naming values on at most $W=Aw$ sites, plus the original payload. The number of paths need not be small. On the new side we only undercount. In the pure case, on an accepted input pick one such path before choosing the upgraded site. With probability at least $1-W/s$ it survives the change. Use (1) through $h=\lfloor\sqrt{t/w}\rfloor$ to get the second line of (21).

**Step 2. Freeze away all live guard sites.** For mixed tests take a uniform $L$-subset $S$ of the $s$ sites, then a uniform $i\in S$ to upgrade. Its marginal is uniform as required. Drop every path touching $S$. The first accepting path **including a successful payload** on an old input is lost with probability at most $WL/s$, since that path is fixed before $S$. This is a union bound over the sites of one path. The resulting OR on the new side is a subset of the true OR, irrespective of which new candidates pass. Conditional on $S$ and all outside words, surviving guards are constants, hence the whole remaining OR is one global list on $S$.

We use the paired puncture inequality from [56X Loop 1, (2)–(4)](../seam_56x_zero_conjunctions_subquad_witness_secrecy_and_formulas/SEAM_REPORT.md). For a degree-$D$ polynomial $P$ over $\mathbb F_p$ on independent punctured $(D+1)$-bit sites, the sum over all sites of absolute differences of the means of $\exp(2\pi i P/p)$ before and after setting that site to zero is $O_{p,D}(1)$. Apply (10), using the **same** linear combination for all choices of $i$ at this fixing, and expand a zero indicator as the mean of the $p$ scalar characters. Averaging $i$ therefore costs $O_{p,D}(1/L)$. Combining the two one-sided errors gives
\[
         q_j-q'_j\le 2^{-2h}+\frac{AwL}{t-j}+\frac{C_{p,D}}{L}.       \tag{23}
\]
Take $L=h=\lfloor(t/w)^{1/3}\rfloor$. Then $j<h$ implies $s\ge t/2$ eventually and (1) gives the first line of (21).

**Step 3. Allow some guard sites to remain.** Suppose the per-site bit bound is $a\ge1$. For $k\ge1$ use $D'=D+ka$, $b=D'+1$, so $a<b$. For $k=0$ use Step 2 with the original alphabet. Reveal only the guard bits actually used in a trial. At every site the entire set of bits ever used by this guard has size $\le a<b$. Every assignment to these bits extends to a punctured word. Conditional on the path the residual site laws still factor and each possible assignment to the remaining used bits has probability at least $1/(2^b-1)$. The same maximal-monomial argument gives (22) with this $b$ and the original local degree $D$. The guard literals of each path thus use at most $a$ bits per site.

Keep the paths touching at most $k$ sites of $S$. Their surviving literals multiply the individual nonzero tests, giving degree $\le D'$ after the outside bits are fixed. For any $k+1$ distinct specified sites the probability all are sampled is $(L)_{k+1}/(s)_{k+1}\le(L/s)^{k+1}$ in falling factorials, with zero probability if $L<k+1$. Union bound on the first old accepting path. The new bound is
\[
 q_j-q'_j\le 2^{-2h}+\binom{Aw}{k+1}(L/s)^{k+1}
                      +C_{p,D'}/L .                              \tag{24}
\]
Choosing $L=h=\lfloor(t/w)^{(k+1)/(2k+3)}\rfloor$ proves the claim. The per-site qualification prevents spending all $b$ degrees just to check one retained site. It is unnecessary in (23).

The mixed results are upper bounds. The usual random affine binary hash on tags gives $\Omega(1/t)$ also for arbitrary free sets. Choose a uniform length in $1,\ldots,t+1$. At length $j+1$ the expected count is $1/2$ and the expected ordered distinct pairs at most $1/4$ by pairwise independence, so singleton probability is at least $1/4$ there. This does not close the mixed interval. Dense local equations with $w$ of order $t$ and arbitrary ANDs of global equations escape (21).

## Reproduction and audit

I used the three X briefings, the [agent card](../../../../tools/AGENT_CARD.md), the [59X manuscript](../seam_59x_uncapped_poly_formula_and_depth2_ac0p_isolation/SEAM_REPORT.md) and [probe](../seam_59x_uncapped_poly_formula_and_depth2_ac0p_isolation/probe_seam59x.py), and the exact Chebyshev, linear-algebra and small linear-program tools in discovery. The [standalone replay](probe_seam60x.py) uses only the Python standard library. Numbers in this section describe finite checks. They do not certify external lemmas or asymptotic claims.

```sh
p=rhofloor/sketches/blueprints/seam_60x_syntax_past_table_log_and_uncapped_depth2_ac0p/probe_seam60x.py
taskset -c 4 python3 "$p"
taskset -c 4 python3 -O "$p"
for seed in 60 160 260
do
  taskset -c 4 ./tools/mutate "$p" --seed "$seed"
  taskset -c 4 ./tools/mutate "$p" --seed "$seed" --core 4 --limit 10 --check-opt
done
```

Both modes exited zero with identical 165 bytes of stdout and empty stderr. **167,413 checks in 94 groups.** The stdout SHA-256 is `8e39e8512bd7fbcbdb4b94e7f8d8451b087d70dc86ce38acdd6bfe52d6a22231` and the probe SHA-256 is `de5270e837da2d007f96d25961ca130dc0b3fa9b5a00b3f7ac60751017524646`. No check uses Python assertions.

* Loop 1 checks all ordered graphs on four vertices, the entire joint component/sink histogram, every six-vertex labeled tree and the exact Chebyshev interval. Formula size comparisons use $\epsilon=1/2,\ a=c=1$ in (5), $m=2^{2400j}$ at $j=10,12,14$, and test the bracket at the budget, one below it, and just before and at its successor. Here the dyadic model budget is $tmr^2$ with the exact integer floors in (5). The replay checks both bounding powers for each root, including off-center values. These tests concern scale inequalities. They do not count gates in a specific hard table.
* Loop 2 checks all eight-terminal subsets by independent chord enumeration and all 2,048 header/tag strings in the small model. Loops 3–4 test the complete first-witness width and deletion laws, private ternary residual tests, dense rank occupancy, and repeated parity trials. The finite decoder uses $H=8,t=11,U=2$ with room for its three guesses, independent of the sufficient asymptotic header bound.
* Loop 5 checks all 16 ordered data pairs of two-bit vectors for all four tags. For each of 64 full laws, 512 slope/offset pairs give 128 distinct selected-vector and adaptive index/answer tuples of multiplicity four. The oracle constructs the expected histogram independently from the dual coset and two uniform answers. The tag and selected vector determine every trace bit. All 8,192 legal-bit upgrades check the exact record difference, identical old trace, formerly rejected sibling, new acceptance and its certificate. Inner matrix tests cover all 512 binary coefficient vectors, each output fiber and every triple projection. Loop 6 checks the entire old/kept/new/reduced joint histogram and all fixed-size sampling exposure laws in a five-site example.
* Final default samples killed 4/4 at each seed. Expanded samples including the defaults killed 10/10 at each seed in **both** modes, all by exceptions, from 1,734 mutation candidates. Counts are draws across seeds. In addition 50 targeted source edits were compiled and run in memory and failed by exception in both modes. These included skipping every upgrade, suppressing every record change, editing the wrong side, reusing the original sibling, interchanging square and mixed products, substituting the wrong dual, halving the slopes, collapsing the transcript, shifting only part of the identity, changing rank and guard calculations, and moving the exact dyadic or exponent boundaries. Early runs exposed two mutations of a loose norm inequality, a skipped header level, an oversized suffix range that timed out, and a basis exponent outside the intended interval. Replacing coordinatewise AND by OR on the square generators preserves their span in (14), since $u\lor v=u+v+uv$ over the binary field and the diagonal already supplies $u,v$. The replay now checks the generators separately, the exact norm cost, both basis exponents, first-guard deletion, face sizes and the number of singleton trials. This is a sampled mutation audit.
