# Seam 47Q · Empty holes, repeated choices and quotients of local evaluations

Stage 1, 17 December 2026. All vector spaces used for evaluation are finite-dimensional, including the ambient space. The bounds below are necessary conditions on constructions. No proof lower bound or priority claim is implicit in a nonexistence result.

## 1. Results

* **Theorem A (§3), arbitrary operators.** For \(n+1\) into \(n\), one step on the span after \(j\) choices costs a dimension factor at least \((n+1+r)/n\) whenever there is budget left to certify \(r\) missing holes or repeated choices in aggregate. In particular growth through \(a\) choices with \(3a+O(1)\) choices and the stated row slack available is \(\exp(\Omega(a^2/n))\) for \(a\le n\). This applies to bit PHP (one choice costs \(\log_2 n\) bits), functional PHP, ordinary PHP, and the version with positive hole clauses. The last two need no row functionality. The exact row budgets, including a width-three implementation, are below. It improves the factor \((n+1)/(n+1-a)\) of 46Q Theorem E in the small-excess case. Bounded growth now forces \(a=O(\sqrt n)\) in this regime.
* **Theorem B (§4), permutation models.** A single basis start with a local scalar monomial action of commuting odd-order shifts and arbitrary Boolean decoders of their labels cannot implement PHP. In particular this excludes the coordinate-start Fourier construction even on nontrivial permutation orbits, with no bound on the number of label coordinates. A second test applies to consistent cosets of possibly nonabelian finite groups when a pigeon has bounded subgroup-chain length. The models and the budget for reading a pigeon matter.
* **Theorems C and D (§§5–6), random 3-CNF.** For each fixed block dimension \(d\) and sufficiently large constant density depending on \(d\), with high probability every projectively consistent affine model over **any odd prime**, with up to \(d\) coordinates per bit and arbitrary Boolean decoders, admits forbidden labels on a constant fraction of the clauses. Constant consistency radius suffices. This goes beyond the one-coordinate argument of 46Q Theorem D. For scalar monomial shifts with commuting underlying permutations we obtain an exponential **density** loss even for **arbitrary mixed starts** and a growing radius. The loss holds relative to the number of coordinates reached locally. It rules out half density in these models at all growing radii, uniformly in the odd prime, and bounded growth when the reachable coordinates have bounded ratio to the reachable dimension. It does not bound that ratio for general mixtures.
* **Theorem E (§7), arbitrary widths and quotients.** A rank bound quantifies the cost of realizing local moments by projection from ordinary simultaneous Boolean evaluations, even with cancellations, multiplicities and a common error space. For width \(k\) the product of growth through \(a\) and the dimension overhead of such a realization is at least \(2^{\lfloor a/k\rfloor}\) with zero error. This applies to all inconsistent fixed-width CNFs. There is also an obstruction using the distance to satisfiability of random \(k\)-CNFs. In particular, sparse local decodings from the usual punctured graph systems fail, even with no growing-degree rank assumption.
* **Open here.** The results leave polynomial radii below the square-root bound for PHP and general small-growth quotients for random \(k\)-CNFs open. The half-density question for general operators remains open there for the bounded-width and bit encodings. Raw unary clauses already exceed sublinear radii. No unconditional fixed-depth syntactic \(\mathrm{AC}^0[2]\)-Frege size lower bound for either target follows here.

For orientation, [Xiao v1, §§2–3](https://arxiv.org/pdf/2612.22450v1) supplies the calculus and local-evaluation question. The local starting point was 46Q §§2–4,6, including the width correction at `a0b0919`. Related work includes [Pang v2](https://arxiv.org/pdf/2610.00837v2), [Braun v2](https://arxiv.org/pdf/2609.23015v2) and [Alekseev et al., TR26-316](https://eccc.weizmann.ac.il/report/2026/316/download/). No lower bound, spectral limit or other non-elementary theorem from those works is used in the proofs.

## 2. Conventions and why the direction of an inequality matters

Over a field \(K\) of characteristic two, take \(0\ne U\le V\) and \(T_i\in\mathrm{End}(V)\). A local Boolean evaluation through \(D_0\) requires every word through that length on \(U\) to depend only on its set of letters. Every input clause of width at most \(w\le D_0\) has the product of its literal complements zero on \(U\). We charge lengths before simplifying. On \(U\) we may use Boolean polynomial identities within budget by multilinear reduction (a multilinear polynomial zero on the cube has all coefficients zero by triangular evaluation on subsets). A known zero can be multiplied on the left. Commuting a word of length \(b\) past an input requires \(b+w\le D_0\), unless we first prove an equivalent shorter identity on \(U\) and then use that identity. Write \(\mathcal M_b U\) for the span of images of words of length at most \(b\), including the identity. Its growth is its dimension divided by \(\dim U\). If the letters are binary polynomials of degree \(\le p_0\) in underlying Boolean operators through \(\lambda B\), charge \(p_0\) per letter, with input charge \(p_0w\). No argument assumes that \(p_0w\le\lambda B/8\) without a separate check.

For clarity, the fixed-depth system in question has tree lines with variables, NOT, OR of a set and parity tests of multiset sums at residues 0 and 1. Identify singleton ORs, allow line reuse and fresh variables, write AND by De Morgan, end with the empty OR. Besides inputs, axioms are excluded middle, the true empty even test, the negation of the empty odd test, and the recurrence for appending \(B\). If \(X,Z\) test the old list at \(j,j-1\) and \(Y\) tests the enlarged list at \(j\), use \(Y\leftrightarrow((X\land\neg B)\lor(Z\land B))\) as two implications conjoined, or any of
\[
 B\lor X\lor\neg Y,\quad B\lor\neg X\lor Y,\quad
 \neg B\lor\neg Y\lor Z,\quad\neg B\lor Y\lor\neg Z.
\]
Rules weaken a line \(A\) to \(A\lor B\), enlarge a disjunct set, cut \(\Gamma,A\) with \(\Delta,\neg A\) to \(\Gamma\cup\Delta\), or replace \(\{\bigvee\Gamma\}\cup\Delta\) by \(\Gamma\cup\Delta\) in either direction as a whole line. Contexts denote disjunctions. OR depth counts only ORs on paths. We prove operator bounds directly. There is no inference from *failure* of an evaluation construction to existence of a short proof, and no appeal here to a converse to Xiao's transfer.

## 3. Theorem A · A rank charge for every unit of excess

Let \(P_{ih}\), \(1\le i\le n+1,\ 1\le h\le n\), be bit polynomials of degree at most \(e\ge1\), and write \(W_j\) for the span from \(U\) through \(j\) such choices, \(H_j=\dim W_j\). Assume \(P_{ih}P_{i'h}U=0\) for different pigeons. For integers \(j\ge0,\ r\ge1\), require
\[
 (j+2r+2)e\le D_0,\qquad
 W_{j+2r}\cap\bigcap_h\ker P_{ih}=0\quad\text{for every }i.       \tag{1}
\]
Then
\[
                n H_{j+1}\ \ge\ (n+1+r) H_j .                 \tag{2}
\]
Here \(H_{j+1}\) uses **one** additional choice regardless of \(r\).

### Finding witnesses

Work on \(W=W_j\). Put \(E_h=1+\sum_i P_{ih}\), the empty-hole indicator. Write \(F_{i,t}\) for the coefficient of \(z^t\) in
\[
 F_i(z)=\frac{\prod_h(1+zP_{ih})}{1+z}.
\]
Only coefficients through \(r\) are evaluated. Thus \(F_{i,t}\) is the sum of all squarefree row products of sizes 0 through \(t\). Formal coefficient multiplication gives on \(W\)
\[
 \prod_h(1+z E_h)\prod_i F_i(z)
   = (1+z)^{n-(n+1)}=\sum_{t=0}^r z^t\pmod{z^{r+1}} .         \tag{3}
\]
In each column the \(P_{ih}\) and \(E_h\) are orthogonal idempotents summing to one by the collision identities. This proves (3) by grouping the factors, including repetitions inside the expanded \(E_h\). Only terms in the indicated degrees are needed.

Take a set of empty holes, and for each of some distinct rows \(i\) take a set \(J_i\) of \(t_i+1\) distinct cells in that row, \(t_i\ge1\). Give the pattern weight
\[
                  \#\text{empty holes}+\sum_i t_i .
\]
Its operator is the product of the indicated \(E_h\)'s and cell bits. All patterns of weight \(r\) together are injective as a stack on \(W\).

Indeed, suppose all kill \(v\in W\). For each coefficient term on the left of (3), replace each positive-degree \(F_{i,t}\) temporarily by an arbitrary product of \(t+1\) distinct row cells. Every resulting product kills \(v\). Restore the \(F_{i,t}\)'s one at a time. With \(u\) the product of all other factors on \(v\), one has for every \(h\)
\[
 P_{ih} F_{i,t}u
 =\sum_{\substack{J\subseteq[n]\setminus\{h\}\\ |J|=t}}
           P_{ih}\prod_{b\in J}P_{ib}\,u=0.
\]
Terms of smaller size cancel in pairs using \(P_{ih}^2=P_{ih}\). The right side vanishes by the previous stage, also when the sum is empty. The vector \(F_{i,t}u\) lies in \(W_{j+2r}\), so (1) kills it. This proves the restoration step even if the original choices of cells were impossible. Taking the coefficient of \(z^r\) now gives \(v=0\). In functional PHP the only nonzero witnesses are sets of \(r\) empty holes. In onto PHP with every \(E_h=0\), all the weight must come from repeated choices.

### Charging the witnesses without growing by \(r\) steps

For a map \(L:W\to V\), write \([L]\le W^*\) for the image of its dual. Choose a basis of \(W^*\) from the union of the dual images of the weight-\(r\) patterns, possible by joint injectivity. Tag each basis element with one such pattern. It belongs to \([P_{ih}|_W]\) for every selected cell and to \([E_h|_W]\) for every selected empty hole, by moving that factor next to \(W\).

For row \(i\), let \(b_i\) basis elements have it selected. In the span of these \(b_i\) elements, the intersections with the row's dual images have dimensions summing to at least the sum of the corresponding \(t_i+1\)'s. Modulo that span the images still span the quotient by (1), contributing at least \(H_j-b_i\) more. Thus
\[
 \sum_h\operatorname{rank}(P_{ih}|_W)
     \ \ge\ H_j+\sum_{\text{tags selecting }i}t_i .
\]
Each empty-hole rank likewise pays for every tag selecting that hole. Add over rows and holes. For a fixed hole all the **primal** images are in direct sum in \(W_{j+1}\), since each projector fixes its own image and kills the others. This proves (2). The proof does not count the dimensions of the higher-degree images as if they lay in \(W_{j+1}\).

If (1) holds for \(j=0,\ldots,a-1\) with \(r=a\), then
\[
 \frac{\dim\mathcal M_{ae}U}{\dim U}
    \ge\left(1+\frac{a+1}{n}\right)^a
    \ge \exp(a^2/(3n))\qquad(1\le a\le n),                    \tag{4}
\]
using \(\ln(1+x)\ge x/(1+x)\). One may instead multiply (2) with varying \(r\). For example, at radius proportional to \(n\) in choices with comparable row slack this gives exponential growth even for a single extra pigeon. For \(a=o(\sqrt n)\), the displayed bound (4) tends to one.

When row exclusions and the linear row identity are already known on \(U\), one can instead use \((j+\max(2,r))e\le D_0\). Each row numerator then equals \(1+z\) on \(U\) through the available degrees, since products of different cells vanish. These identities can be multiplied on the left by the other factors and the prefix within the coefficient degree. Thus the degree-\(r\) elementary symmetric polynomial of the empty holes alone acts as identity on \(W_j\). The dual charge now uses only empty holes and the baseline row ranks. In particular, for \(D_0\ge Le\), \(L\ge2\), taking \(r=L-j\) gives
\[
 \frac{H_a}{H_0}\ge\prod_{j=0}^{a-1}\left(1+\frac{1+L-j}{n}\right),
       \qquad 1\le a<L .
\]
There can be no such functional evaluation for \(L>n\) since the order-\(L\) elementary symmetric polynomial would vanish.

### Exact encoding costs

* For \(n=2^\ell,\ \ell\ge1\), use \(\ell\) input bits per pigeon and the \(2\ell\)-literal clause forbidding each colliding pair of names. The name products \(P_{ih}\) have \(e=\ell\), sum to one per row and give the collision identities. \(D_0\ge(3a+2)\ell\) suffices. If also invoking a rule requiring \(w\le D_0/8\), take \(D_0\ge16\ell\) as well.
* For unary PHP use the cell variables and negative binary collision clauses. A width-\(n\) positive row clause gives the kernel condition on \(W_{j+2r}\) when \(D_0\ge j+2r+n\). A vector killed by all cells is fixed by the falsity product, which kills the vector by commuting with the prefix. Thus \(D_0\ge3a+n+2\) suffices with \(e=1\). Positive columns of width \(n+1\) may be added, and then column exclusion reduces their falsity products on \(U\) to \(E_h\). With row exclusions and the positive row clauses one can first derive \(\sum_h P_{ih}=1\) on \(U\) at cost \(n\) by the same expansion. Subsequently this linear identity propagates by left multiplication and commutation. In that case \(D_0\ge\max(w,3a+2)\) suffices. With both kinds of exclusions and both kinds of positive clauses, summing the two linear identities gives \((n+1)I=nI\) on \(U\), impossible. This last argument concerns **bijective** PHP. The positive columns alone do not give row functionality.
* For the width-three variant put the cells under a binary OR tree per row, require the root by a unit, and for parent \(y\) and children \(u,v\) include \(\neg y\lor u\lor v,\ y\lor\neg u,\ y\lor\neg v\). On \(W_{j+2r}\) all these constraints hold given \(D_0\ge j+2r+3\). If both children kill a vector, the first constraint forces the parent to kill it. Induct upward on the **same** vector. No tree path of multipliers is needed. Hence \(D_0\ge3a+3\) suffices, including binary collisions. Optional positive columns may use their own trees. This test needs only the row trees. For a separate eighth-budget hypothesis require \(D_0\ge24\).
* The raw width-\(n\) input is not paid for by calling it an OR in a proof. A separate row kernel hypothesis on the indicated spans is enough for (2) even without that input, but would still need justification in a proof transfer. The unary eighth-budget condition would require \(p_0 n\le\lambda B/8\), or \(p_0(n+1)\le\lambda B/8\) with positive columns. None of the bounds uses it at a sublinear unary radius.

## 4. Theorem B · Which permutation constructions fail

### A local lift for a basis start

Give \(V\) a basis \((e_s)_{s\in\Omega}\). Each label coordinate has a scalar monomial shift, meaning a permutation of this basis with nonzero scalar multipliers, and odd cyclic order \(q_i\) locally. For each queried set \(I\) of coordinates write \(G_I=\prod_{i\in I}\mathbb Z/q_i\). On the start \(e_s\) require the words \(X_z,\ z\in G_I\), in the shifts to obey \(X_zX_y e_s=X_{z+y} e_s\), \(X_0=I_V\), with compatible choices for subsets. This is a local action on the span of that orbit. No restriction on the permutation group away from those tests is needed.

Extend \(K\) to contain the roots of unity of order dividing the common odd multiple \(Q=\operatorname{lcm}_i q_i\). They form a cyclic group of size \(Q\) since \(x^Q-1\) has simple roots and a finite multiplicative subgroup of a field is cyclic (combine elements of maximal prime-power orders, then bound the group size by the degree of the resulting exponent polynomial). Use the joint Fourier projectors
\[
                  L_\chi=|G_I|^{-1}\sum_{z\in G_I}\chi(z)^{-1}X_z .
\]
An input bit is any Boolean function of the labels in a block, implemented by summing the projectors for accepted characters. Characters on a product are products of cyclic characters. Geometric summation gives orthogonality, idempotence and sum one on the local orbit, including the consistency of a subset event with the sum over all extensions.

A character survives at \(s\) exactly when it agrees on the stabilizer \(H_s\) of the underlying orbit point with the scalar character there. Indeed group the sum by cosets of \(H_s\). The stabilizer sum is either zero or \(|H_s|\ne0\), by translating by a group element on which the character ratio is nontrivial. The surviving characters are nonempty by the sum identity. They form a coset of the characters trivial on \(H_s\). In particular, for equal prime order \(q\), using exponent coordinates gives an affine space over \(\mathbb F_q\) of size \(|G_I|/|H_s|\) by basis extension. The surviving sets project exactly onto those of subsets by orthogonality and the sum identity. An input violation zero at \(e_s\) excludes **each** violating character by applying its projector.

Identify the \(Q\)-th roots in \(K\) with the complex \(Q\)-th roots by a fixed group isomorphism. In the complex space with orthonormal basis the same orbit indices, replace every scalar in a shift by its phase under a multiplicative map into the unit circle extending that isomorphism. Here is an elementary existence argument. Starting with the roots, adjoin the finitely many scalar generators successively. If the new element has a least positive power in the old group, choose a corresponding complex root of that power's assigned phase. Otherwise choose phase one. Reduction of powers proves the extension is well defined. Local group equalities on individual basis vectors persist because each word has a single nonzero entry there. The lifted actions are unitary on the local orbits, and the stabilizer test gives **exactly** the same surviving labels. Complex Fourier projectors are self-adjoint by inversion. This lifts the support calculation without lifting general field additions.

For a local event \(A\), let \(v_A\) be its lifted projector on \(e_s\) and \(p_A=\|v_A\|^2=\langle e_s,v_A\rangle\). On each queried set these are probabilities, since the character vectors are orthogonal and sum to \(e_s\). Vectors for a common event agree across larger sets by expansion of the subset projector. For a fixed hole the vectors \(v_{ih}\) of all pigeons claiming it are pairwise orthogonal by the corresponding collision queries. Hence
\[
              0\le\|e_s-\sum_i v_{ih}\|^2=1-\sum_i p_{ih}.
\]
Only pair queries enter this inequality. Each row satisfies \(\sum_h p_{ih}\ge1\), either by reading the full positive row, by partitioning the possible bit names, or by summing \(p_y\le p_u+p_v\) up the OR tree from §3 and using \(p_{\rm root}=1\). Summation gives \(n+1\le n\). This proves the first assertion.

For specificity, charge one letter for any nonzero power of one shift if those powers are supplied as letters. With single forward steps charge \(q_i-1\) instead. For disjoint or overlapping decoder blocks of charged size at most \(b\), a word budget \(2bL\) suffices for the local action identities above on queries of up to \(L\) bits, provided words of that length act by their net group element on the start. Take \(L=\max(n,2)\) for raw unary rows, \(L=2\ell\) for bit PHP or \(L=3\) for trees, and require the decoded input products to vanish. For one label block per pigeon decoded directly as a hole, two blocks suffice. This deals in particular with arbitrary choices of scalar phases from a proposed stable potential. The permutation of basis indices may come from a symmetric group. The proof requires the indicated local abelian actions and a basis start, and does not extend by linearity to cancellations on a mixed start.

### A different test for group-valued pigeon labels

Suppose the labels on each set of at most \(h+2\) pigeons have supports that are nonempty cosets of subgroups of products of finite groups, projecting **onto** the prescribed supports of subsets. Suppose each singleton group has at most \(h\) strict inclusions in any descending subgroup chain. Each label chooses a hole and the pair supports avoid all collisions. These hypotheses are impossible for \(n+1\) pigeons, even allowing nonabelian and even-order groups.

Use uniform distributions on the cosets. Projections have equal-size fibers, and conditioning on one label and projecting gives consistent uniform cosets at radius smaller by one (intersect with the specified coordinate fiber and then project). Fix a hole and call a pigeon active if it can choose that hole. Any two active pigeons have a proper pair support inside the product of their singleton supports. Given any value of one, the other's support therefore shrinks to a coset of a **proper** subgroup of its previous subgroup. To see this, translate the pair coset to a subgroup. Its fibers over the first factor are translates of the kernel in the second. A full kernel together with surjectivity would give the product.

As long as at least two are active, expose a label of an active pigeon according to its marginal and remove that pigeon. If it hits, every remaining pigeon misses. Otherwise every remaining active subgroup has descended strictly. After at most \(h\) such descents the remaining active labels are deterministic. At the last step before reaching deterministic labels one needs to know that two remaining certain hits are impossible. More precisely, for chain height one, a proper surjective pair subgroup is the graph of a bijection. With only pair consistency this need not synchronize three such bijections. This is why the hypothesis uses **radius \(h+2\)**, retaining pair consistency after all \(h\) descents. Under that budget, the sum of probabilities of hits is at most one by induction, since conditioning preserves expected marginals. Summing over holes contradicts total mass \(n+1\). For products of \(d\) prime-field coordinates of a common prime, \(h=d\) works. For a full \(S_m\) label this test alone has no small chain-height guarantee. A coset of a subgroup in the product of label groups is a substantive hypothesis, stronger than transitivity of a set of partial matchings.

## 5. Theorem C · Affine blocks and random triples

Fix \(d\ge1\). For all sufficiently large fixed \(\Delta=\Delta(d)\), let \(m=\lceil\Delta n\rceil\) independent uniform clauses each use three distinct uniformly chosen variables with independent uniform signs. There is a constant \(t=t(d,\Delta)\) such that with probability \(1-o(1)\) the following holds simultaneously for all odd primes \(q\).

Give each variable a block of at most \(d\) coordinates over \(\mathbb F_q\), with an arbitrary Boolean decoder. On each set of at most \(t\) variables prescribe a nonempty affine coset of label tuples projecting onto every prescribed subset coset. Call a clause **bad** if some tuple in its coset violates it. Then at least \(m/32\) clauses are bad. Stronger still, the average over clauses of their violation probabilities on their respective uniform cosets is at least \(\eta/32\) for a constant \(\eta=\eta(d)>0\) independent of \(q\). The density threshold proved below is large and depends on \(d\).

### Randomness and conditioning

We use two deterministic properties.

1. Every Boolean assignment violates at least \(m/16\) clauses.
2. For every set of \(1\le s\le\gamma n\) variables, fewer than \(2s\) clause indices contain at least two variables of the set.

For the first property, if \(Y\) counts violations at a fixed assignment then \(\mathbb E2^{-Y}=(15/16)^m\). The union bound \(2^n[2^{1/16}(15/16)]^m\) tends to zero for sufficiently large \(\Delta\), since \((16/15)^{16}>2\) by binomial expansion. For the second, the probability of two hits is at most \(3(s/n)^2\). The union bound for fixed \(s\) is
\[
 \binom ns\binom m{2s}[3(s/n)^2]^{2s}
 \le [C_\Delta s/n]^s
\]
using \(\binom ab\le(ea/b)^b\) from the binomial theorem. Sum to \(\sqrt n\) and above it with \(C_\Delta\gamma\le1/2\). These two properties suffice deterministically for every model.

Translate each singleton coset to a vector space \(V_i\) and put \(L_i=V_i^*\). Call two linear forms at different vertices equivalent when their values differ by a constant on the pair coset. This is an equivalence relation by triple projections, with at most one form at a vertex per class. Equivalently their pullbacks agree on the translation space of the pair. Every map from a singleton dual into a larger queried dual by pullback is injective. Comparisons of subspaces will always use these embeddings.

If a nonzero form class occurs at \(\ge\gamma n\) vertices, fix the full label of one such vertex to a possible value and project the conditioned cosets, reducing the radius by one. Choose a value not increasing the sum of the clause violation probabilities. Such a value exists by uniform averaging on each clause enlarged by the vertex, since projections of uniform cosets have equal-size fibers. Surjectivity ensures consistency, including sets containing the fixed vertex. At all those vertices a nonzero linear form becomes fixed, dropping the sum of singleton dimensions by at least \(\gamma n\). Recompute the classes each time. Starting with \(t=3+\lceil d/\gamma\rceil\), finish with at least triple consistency and every nonzero form class small. A bad clause after conditioning was bad before.

Use the majority decoded bit on each uniform singleton. It is strict since the coset has odd size. Write \(f_i:V_i\to\{0,1\}\) for the indicator that the decoder takes that majority bit. Among clauses violated by this assignment, consider those with violation probability less than \(\eta\) on the conditioned coset. On their uniform triple the three \(f\)'s are simultaneously one with probability less than \(\eta\). We bound their number by a constant times \(n\), independently of \(q,\Delta\).

### Large covariance pairs

Fix a small \(\eta>0\), specified below. At most \(8n/\eta^2\) clauses have a pair with absolute covariance of its \(f\)'s at least \(\eta\). To see this, expand each \(f_i\) in complex characters \(\exp(2\pi\mathrm i\,u(x)/q)\), \(u\in L_i\), using normalized uniform expectation for coefficients. The characters are orthonormal by the geometric sum and are a basis by their number. For each nonzero form class \(c\) assign weight \(p_i(c)\) equal to the squared coefficient modulus of its representative, zero if absent. Total weight is at most one by orthonormality. In the covariance use conjugation on the second real function. Only equivalent nonzero forms contribute by averaging on the pair, with phases of modulus one for the offsets. Hence
\[
 |\operatorname{Cov}(f_i,f_j)|\le\sum_c\sqrt{p_i(c)p_j(c)}
       \le \sqrt{2\sum_c\min(p_i(c),p_j(c))}.
\]
Pick one class at each vertex with positive total weight by giving each class an independent mean-one exponential clock \(Z_c\), shared across vertices, and minimizing \(Z_c/p_i(c)\) over positive weights. For common \(c\) the probability that both vertices pick it is
\[
 \frac{1}{1+\sum_{b\ne c}\max\{p_i(b)/p_i(c),p_j(b)/p_j(c)\}}
      \ge \tfrac12\min(p_i(c),p_j(c)),
\]
by integrating the exponential survival functions given \(Z_c\). Thus a prescribed large-covariance pair agrees with probability at least \(\eta^2/4\). Each chosen class has a small vertex set. Property 2 summed over the disjoint sets counts at most \(2n\) clauses with any agreeing pair. Expectation proves the bound.

### Small covariances give approximate parity

Let \(\mathcal H\) be the remaining majority-violated triples of violation probability below \(\eta\), so all three covariances have absolute value less than \(\eta\). With \(T=f_i+f_j+f_k\) as an integer, \(\Pr(T=3)<\eta\). Since each mean is at least \(1/2\), writing it as \(1/2+b_i\) gives
\[
 \tfrac12\mathbb ET+\tfrac32\eta\ \ge\ \mathbb E\binom T2
       \ge\ \mathbb ET-3/4-3\eta .
\]
Consequently each incident vertex has mean in \([1/2,1/2+9\eta]\), and
\[
 \Pr(f_i+f_j+f_k\ne0\ \text{in }\mathbb F_2)
       =\mathbb ET-2\mathbb E\binom T2+4\Pr(T=3)\le10\eta .       \tag{5}
\]
The next argument uses the odd order of the translation group and the binary range. It does not round a nearly balanced coordinate to an exactly fair bit.

### Propagating subspaces

On a vector space or affine coset use binary addition for functions and write \(\partial_h f(x)=f(x+h)+f(x)\). Write \(\|f\|\) for the fraction of nonzero values. Translations preserve the norm, sums are subadditive and each difference costs at most a factor two. For a nonempty list \(\mathcal A\) of linear subspaces of \(L_i\), say it has error at most \(\epsilon\) for \(f_i\) if
\[
       \left\|\prod_{A\in\mathcal A}\partial_{h_A} f_i\right\|
              \le\epsilon
       \quad\text{for every }h_A\in A^\perp\le V_i .           \tag{6}
\]
Products denote composition of commuting differences. In particular \(\{L_i\}\) has zero error. The singleton list containing the zero space requires every first difference to have norm at most \(\epsilon\).

We need the following elementary fact about (6). Suppose each of a finite number of nonempty lists has length at most \(b\) and error \(\le u\). Intersect one member from each list, in all ways, and keep the inclusion-maximal resulting subspaces, removing duplicates. In dimension at most \(d\) the result has length at most
\[
       B=1+b+\cdots+b^d
\]
and error at most \(A u\) where \(A=(2B+2)^{b^B}\). For no lists take the whole dual with error zero.

To bound the number, start at the whole dual. At a node \(S\), stop if every list has a member containing \(S\). Otherwise choose a failing list and branch to all its intersections with \(S\). Each child has strictly smaller dimension. Every full intersection is contained in some leaf by following its choices. Each leaf is contained in a full intersection by the stopping condition. Thus the maximal leaves give exactly the required result. It suffices to use the at most \(B\) lists chosen at internal nodes, since that same tree still works for this subfamily and its leaves satisfy the original stopping conditions.

For these \(m'\le B\) lists there are \(P\le b^B\) choice tuples. Assign each tuple to a maximal space containing its intersection, assigning at least one to each maximal space by taking a tuple attaining it. For a maximal space with \(p\) assigned tuples, split its prescribed difference into exactly \(p\) factors by repeatedly replacing a step by two half-steps. Indeed \(\partial_z^2=\partial_{2z}\) in characteristic two and doubling is invertible in the label space. Give one factor to each assigned tuple. Its step annihilates that intersection, so is a sum of steps from the annihilators of the chosen members (by duality, the orthogonal of a sum is the intersection). Telescope this difference into at most \(m'\) translated individual differences. Among the factors in each expanded term, **some list has every one of its indexed members represented**. Otherwise picking a missing member of every list gives a tuple whose own factor supplies one of these missing members. Apply (6) to the factors from this complete list and pay at most two for each remaining factor. The cost is at most
\[
                        (2m')^P u\le(2B+2)^{b^B}u .           \tag{7}
\]
This proves the fact with (7). The proof keeps actual intersections and avoids any inference that a subspace covered by finitely many subspaces must be contained in one of them.

Set \(\mathcal C_i^0=\{L_i\}\). For each round \(s=1,\ldots,d\) form a list for each triple \(ijk\in\mathcal H\) at \(i\) as follows.
\[
    \{L_i\cap S:S\in\mathcal C_j^{s-1}\}
        \ \mathbin{\Vert}\ \{L_i\cap S:S\in\mathcal C_k^{s-1}\}.          \tag{8}
\]
Here \(\Vert\) concatenates indexed lists, retaining repetitions. Use the triple dual for these intersections and pull back to \(L_i\). Apply the preceding fact to all these incident lists to define \(\mathcal C_i^s\). Every member is contained, on **each** incident triple, in a previous-round member at one of the two other vertices.

Suppose all previous lengths are \(\le B_{s-1}\) and errors \(\le\epsilon_{s-1}\), with \(B_0=1,\epsilon_0=0\). Use \(b=2B_{s-1}\). Each difference specified in (6) for (8) lifts to a step on the triple killing the corresponding \(S\). Indeed its prescribed functional on the embedded \(L_i\) agrees with zero on \(L_i\cap S\), so extend to \(L_i+S\) and then the triple dual. Apply these differences to (5). On the two other functions their respective sublists cost \(\epsilon_{s-1}\) each by the induction hypothesis and uniform projection. On the remaining parity error and all extra differences use the factor two. This gives error at most \(2^b(2\epsilon_{s-1}+10\eta)\) on (8), with indexed repetitions allowed. Thus we may use
\[
      B_s=1+b+\cdots+b^d,\qquad
      \epsilon_s=(2B_s+2)^{b^{B_s}}2^b(2\epsilon_{s-1}+10\eta).
\]
Choose a positive \(\eta\le1/100\) so that every \(\epsilon_s<1/4\), possible by the finite linear recursion. At an incident vertex the list \(\mathcal C_i^s\) cannot consist of the zero space alone. Averaging \(\|\partial_h f_i\|\) over uniform \(h\) gives \(2p(1-p)>1/4\) for the stated range of its mean \(p\). This includes the initial round as a nonconstant function has positive-dimensional domain.

### Counting the triples

Mark each nonzero subspace occurring at each vertex in any round, at most \(\sum_{s=0}^d B_s\) marks per vertex. Identify equal embedded subspaces on pairs, equivalently those with exactly the same set of form classes. Each class of marks is supported on a small set of vertices, since any one of its nonzero forms supplies a small class containing those vertices. Every triple of \(\mathcal H\) contains two vertices with a common mark. Start at any vertex with a nonzero member in round \(d\) and use (8) repeatedly **on this same triple** to pass to a containing marked space on another vertex in the previous round. Among \(d\) inclusions between positive dimensions at most \(d\), one must be equality. Property 2 summed over all marked sets now yields
\[
                   |\mathcal H|\le 2n\sum_{s=0}^d B_s .
\]
Together with the covariance count and property 1 this leaves at least \(m/32\) clauses of violation probability at least \(\eta\) after conditioning once \(\Delta/32\ge8/\eta^2+2\sum B_s\). Summing their probabilities and using the nonincrease at each conditioning step proves the claim for the original cosets, including the count of bad clauses by projection. All constants precede the choice of \(\gamma,t\). This proves Theorem C. It makes no improvement to the numerical density 15 in the one-coordinate theorem of 46Q.

## 6. Theorem D · Mixed starts in scalar shift quotients

Work on an instance satisfying Theorem C. On the coordinate space \(V=K^\Omega\) give each variable a block of at most \(d\) shifts of prime order \(q\) as in §4, \(q\) odd, over a splitting field of characteristic two. Blocks may use copies of the same shifts. The **underlying permutations** commute and have orders dividing \(q\) on the full coordinate set. The scalar multipliers may depend on the basis index, so the operators need not commute globally. Count a simultaneous power word on a single block as one step, allowing all exponent choices including zero. Fix an order within a block. Require that on \(U\ne0\) through \(D\) steps, words with equal net exponent vectors agree. These vectors are indexed by all block slots, with entries modulo \(q\). Decode each bit by any function of its block as in §4 and require each width-three violation product to kill \(U\).

Let \(Z_b\) span all block words through \(b\) from \(U\), and \(\operatorname{supp}Z_b\) be the union of their coordinate supports. This is growth for the **full label operators**, which can be larger than growth for the decoded bits alone. Equivalently one can use all single-block Fourier labels by Fourier inversion. For any integer \(r\ge1\) with \(9r+2t\le D\),
\[
 \boxed{\displaystyle
       \dim U\le |\operatorname{supp} Z_{3r}|
                         (1-\eta/32)^r .}                 \tag{9}
\]
In particular if the full-label growth through \(3r\) is at most \(R\), the number of reached coordinates per independent direction there must be at least \((1-\eta/32)^{-r}/R\). Half ambient density is impossible as \(r\to\infty\) for fixed \(d\), uniformly in \(q\) in the block metric. The same argument for separate power letters uses \(d(9r+2t)\) letters, or \(d(q-1)(9r+2t)\) forward steps, including the costs of all products. These statements require the shift laws themselves. The decoded-bit laws alone need not imply them.

**Proof.** Write \(S=\operatorname{supp} Z_{3r}\). Equality of two scalar monomial words with the same underlying permutation on \(U\) gives equality on each supported coordinate of \(U\), since coordinates land at distinct points. Every point of \(S\) is reached from such a coordinate by a word of length \(\le3r\). Prepend that word and cancel its nonzero scalar. The local laws hold there through \(D-3r\), enough for the action on every set of up to \(3r+t\) blocks. Consequently at each \(s\in S\) the character supports from §4 are projectively consistent affine cosets on those sets. We do **not** infer that clauses hold separately at \(s\).

Draw a list of \(r\) independent uniform clause indices with replacement. For a fixed list let \(J\) be its union of variables, \(|J|\le3r\). The joint character projectors on \(J\) sum to the identity. Those falsifying a listed clause kill \(U\), by multiplying that clause's known zero by the projector and using the local identities. This costs at most \(3r+3\) steps for that multiplication and \(2|J|\) for the joint action. Hence \(\dim U\) is bounded by the sum of ranks on \(U\) of the projectors for characters passing the list.

For this \(J\), any underlying \(G_J\)-orbit meeting the support of \(U\) is entirely in \(S\), by taking all single words on \(J\). On that orbit there is a genuine scalar monomial action, by the identities at a supported start and the fact that its translates span the orbit. Each surviving projector has rank exactly one on the orbit. Indeed its images on translates of a single basis vector are scalar multiples of its image there. The set of surviving labels is the same everywhere on the orbit by commutation, and its size is the orbit size by §4. The orbit contribution to the rank sum is thus at most the number of passing labels. Distributing this over the orbit and adding nonnegative contributions at unused points gives
\[
        \dim U\le\sum_{s\in S}
            \Pr_{\text{uniform labels on }J\text{ at }s}
                        (\text{pass the list}) .             \tag{10}
\]
This counts ranks in the ambient orbit spaces and does not require the projections of \(U\) to be coordinate subspaces.

Average (10). At each fixed \(s\), labels can be exposed in query order, since projections of uniform affine distributions are uniform with equal fibers. After any positive-probability past of \(b<r\) sampled clauses and their exposed labels, keep these labels fixed and project the corresponding conditional cosets onto any \(t\) variables. The union fits \(3r+t\). The result is a model of Theorem C, with already read variables fixed. The average probability of failure on a fresh uniform clause with the next uniform labels is at least \(\eta/32\) by the probability conclusion of that theorem. The next index is independent of the past, since the marginal for earlier queries does not depend on the future set. Multiplication of conditional survival bounds proves (9).

The support factor is essential to this proof. Fourier cancellation can annihilate a forbidden projector on a delocalized vector even when every coordinate of that vector admits the forbidden label. A stable potential, random or deterministic, that only changes scalar multipliers does not escape (9). A quotient mixing the coordinates in which the shifts were monomial need not retain these hypotheses.

## 7. Theorem E · The dimension cost of projection

For any local evaluation of an unsatisfiable width-\(k\) CNF, \(1\le k\le a\le D_0\), set \(Z=\mathcal M_a U\). Suppose there are maps \(A_x:U\to Z\) for ordinary Boolean assignments \(x\) and a common subspace \(E\le Z\) of dimension \(\le\epsilon\dim U,\ 0\le\epsilon<1\), such that for all multilinear \(f\) of degree at most \(a\)
\[
            (f(T)|_U-\sum_x f(x)A_x)U\subseteq E .             \tag{11}
\]
Here the first expression inside parentheses is a map, and the trailing \(U\) denotes its image. Then
\[
 \frac{\sum_x\operatorname{rank} A_x}{\dim Z}\,
 \frac{\dim Z}{\dim U}
          \ \ge\ (1-\epsilon)2^{\lfloor a/k\rfloor}.           \tag{12}
\]
In particular, suppose a quotient is implemented by lifting starts into a simultaneous Boolean model of dimension \(L\), evaluating words there and projecting back to \(Z\), with a common error as in (11). The commuting idempotents in that model split the identity into assignment projectors by multiplying the pairs \(T_i,1+T_i\). Their images are independent by orthogonality. Each \(A_x\) factors through the corresponding image, so the rank sum is at most \(L\). Conversely, any exact representation (11) with zero error factors through a diagonal model of dimension the rank sum, using a direct sum of the images, lifting by the stack of the maps and projecting by addition. Thus a projection with \(L\le C\dim Z\) has exponential growth for fixed \(k,C\) and \(\epsilon\) bounded away from one. Offsetting this cost requires an exponentially larger hidden space at bounded growth.

To prove (12), independently draw \(\lfloor a/k\rfloor\) uniform binary linear combinations \(Q_j\) of **all input violation products**. Put \(f=\prod_j(1+Q_j)\). Each factor fixes \(U\), hence the whole product acts as identity there, before or after multilinear reduction. At each \(x\) the list of violations is nonzero, so \(f(x)=1\) with probability \(2^{-\lfloor a/k\rfloor}\). Project (11) modulo \(E\), bound the rank of a sum by the sum of ranks and take expectations. This proves (12) and permits arbitrary cancellation between different lifts. The same proof works for any bounded-degree list of Boolean zeros on \(U\) with no common ordinary zero. A separate eighth-budget condition for fixed width is automatic at growing radius. With substituted bits of degree \(\le p_0\) use \(p_0a\le\lambda B\) for this argument and \(p_0 k\le\lambda B/8\) if applying such a transfer.

**Limits of (12).** An arbitrary linear quotient of the matching normal form need not have a low-overhead simultaneous lift. The trivial lift by interpolation always exists, since a linear map on the degree-\(a\) polynomials extends to the full cube algebra by basis extension. Its rank sum can be huge. Repeatedly projecting between multiplications does not in general give (11) with the intermediate dimension. The condition concerns the whole family of truncated moments with the **same** maps.

### A support test for random fixed width

For \(k\ge3\) fixed and \(\Delta\ge2^k\), use the same random model with \(k\) distinct variables per clause. With probability \(1-o(1)\) every assignment violates more than \(m/(16\cdot2^k)\) clauses. Indeed for fixed \(x\), \(\mathbb E16^{-Y}=(1-15/(16\cdot2^k))^m\). The union bound costs at most
\[
 \exp\big(n\ln2-(15/16-\ln16/16)m/2^k\big)\le \exp(-c n),
\]
since \(\ln2<7/10\) by the exponential series.

Suppose local tuples on a source have the following property. There are \(b\) possible punctures with a genuine global labeling for each, and for any queried source set of size \(\le s\) all but at most \(u\) of these labelings restrict to allowed tuples. Decode each target bit using at most \(p\) source positions, with \(kp\le s\). Require that every allowed tuple on the union of a clause's queries satisfy it. A uniform puncture now gives a Boolean assignment with expected violations at most \(mu/b\). Thus \(u/b\le1/(16\cdot2^k)\) is impossible on the stated event. This argument also works with a distribution of punctures and the corresponding exceptional probability.

For instance, take a connected graph with \(b\) vertices and at least \(c|A|\) edges leaving each set \(A\) of size at most \(b/2\). Use additive edge labels over an odd prime, prescribed divergences, and local supports containing the restrictions of all labelings correct except at a vertex of the largest component after removing the queries. Such a global labeling for each puncture exists by solving on a tree toward that vertex. After deleting \(s<cb/2\) edges some component has more than half the vertices, since otherwise summing boundaries gives \(cb\le2s\). Its complement has size \(\le s/c\) by expansion. Therefore this source fails for \(kp=o(b)\) within its support radius. For the ordinary Fourier quotient by gradients the support hypothesis follows when star charges extend to cuts of all small components with queried boundaries. Indeed the kernel of the query shifts consists of gradients of potentials constant on the remaining components, spanned by the gradients of their small-component indicators modulo constants. The stabilizer calculation of §4 imposes exactly their boundary equations. A puncture in the large component respects every such equation. This test concerns local **support-preserving** decodings. Arbitrary bit polynomials over all source coordinates and further quotients that remove these supports are outside it.


## 8. What remains

A radius of \(n^\delta\) for sufficiently small positive \(\delta\) would already be interesting. Theorem A does not rule it out. Its method uses a certificate of \(r\) units of excess to gain \(r/n\) in a single dimension ratio, paying order \(r\) in available degree. Even for functional PHP there is no construction here at \(a=n^{1/4}\) with bounded growth. The simple parity argument disposes of simultaneous exact row and column partitions, so a literal permutation bookkeeping space with one extra pigeon cannot solve that case. A reader interested in arbitrary permutation-based operators should distinguish the orbit hypotheses of §4 from mere equivariance under changing the names of pigeons and holes. Equivariance alone can always be obtained by summing copies over all such renamings, preserving the ratio.

For random 3-CNF, Theorem D allows arbitrary mixtures but relies on scalar monomial shift laws. A general quotient of the matching space may have neither those laws nor the simultaneous low-overhead lift of Theorem E. For general fixed \(k\) we have not shown the affine block theorem. The near-parity step used three majority events specifically. No result here excludes small growth for all local evaluations of random fixed-width CNFs.

Finally, on \(N\) bits a local evaluation of an inconsistent CNF cannot reach \(N+w\). At that radius split the identity on a nonzero starting vector using every full assignment projector. Multiply each projector by one violated input product. The result is zero since the input kills the vector, and equals the projector on the cube within the stated budget. Summing gives a contradiction. Hence any transfer consuming at least \(c^h\) degrees for OR depth \(h\), \(c>1\) fixed, can force at most a logarithmic depth threshold by increasing the radius. The method would need a different way to handle growing depth to exclude all polynomial-size logarithmic-depth proofs. None of the obstructions above establishes a separation for unrestricted Frege, \(\mathrm{NC}^1\)-Frege or complexity classes.

## 9. Exact finite checks

The adjacent `probe_seam47q.py` uses integers, bit matrices and rational arithmetic. These are tests of identities and boundary cases, independent of the asymptotic constants.

* The matching core uses eight pigeons, five holes and degree three, with row parity and conflicts. Elimination checks the absence of new lower-degree relations and explicitly multiplies every discarded word through degree two by every cell. The empty matching survives. Two additional holes are vacant or allocated to existing pigeons in four different ways, now with eight pigeons and seven holes. The core coefficient of order two is zero (\(\binom{-3}2=6\)), while the full second coefficient is identity. The probe expands the latter independently of constructing the weight-two witness maps. It obtains all four types of tags on a dual basis, checks the row charges and verifies primal direct sums. The first two filtered dimensions are 33 and 341. This special test uses only three **core** multiplications because at most one distinct core cell per row survives and each extra cell is constant. It does not claim a width-seven evaluation through degree three or the full sufficient budget (1).
* On the core's first filtered space, interpolation at assignments of weight at most two realizes all quadratic moments, summing matrix ranks to 7313. A translated three-dimensional binary cube adds rank cost 264 while changing no such moment, and includes row-complete collisions. These checks use linear row zeros and quadratic conflicts in the general-list version of (12).
* A subgroup of \(S_3\times C_6\times C_6\) has a genuine noncommutative first coordinate. Its three disjoint hit probabilities are \(1/2,1/6,1/3\), with remaining support sizes \(6,3,1\) on the two-miss branch. A pair-only example has no consistent triple.
* On the ternary plane the probe tests the doubling identity, enumerates all 512 binary functions and compares all pairs of mixed-difference kernels. Three transverse pairs leave only constants and twelve overlapping pairs leave a full one-direction space. A triangle uses both difference factors. All 3978 histograms of eleven points with three strict-majority events check the numerical parity estimate, including 65 with nonzero parity error and upper bound below one. The clock calculation uses exact squared Fourier moduli.
* The mixed example over \(\mathbb F_4\) uses two dependent ternary forms in addition to four independent ones and includes a nontrivial scalar phase. Every coordinate start has a nonzero violation image for each of six clauses. Every clause has a private violating character, yet a mixed subspace of dimension 16 kills all the violations. One-step dimension is 32 with support 81. All ordered two-clause queries compare actual projected ranks with orbit counts. This deliberately satisfiable model tests (10), without assuming a random-instance gap.
* Three chained OR definitions are tested on all six free inputs **and** three independently proposed outputs. All eight fibers occur. Each of the nine clauses has a private violation at each setting of the other two outputs. Flipping a source bit propagates through each tested link. A separate four-leaf tree tests necessity of every downward implication and the root when all leaves vanish.

Run both commands from the repository root.

```sh
p=rhofloor/sketches/blueprints/seam_47q_nplus1_php_and_quotient_random_cnf_ac0_2_frege/probe_seam47q.py
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B "$p")
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -O -W error -B "$p")
```
