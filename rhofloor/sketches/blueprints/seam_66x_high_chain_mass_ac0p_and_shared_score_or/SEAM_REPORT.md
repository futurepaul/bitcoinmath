# Seam 66X · Observing kernels and separating shared-score certificates

Stage 1, Lane X, base `ceacfb55006d9aa50348ae2f4cbbe7b03a7d4c25`. [Exact finite replay](probe_seam66x.py). Logs are binary unless marked otherwise. These are nonuniform paper bounds using the local results named below.

* **A.** One can read the **entire kernel** of an affine matrix, choose the next matrix by the answer and repeat. Short subspace containment probabilities suffice. No bound on the mass of the reader intersection chains is needed. This gives isolation $n^{-1/2+o(1)}$ for every fixed prime at depth two with subpower total dimension excess in this model, or $n^{-2/5+o(1)}$ with the extra binary Toeplitz leaf class. It includes arbitrary subsets of projective directions, arbitrary tests on the kernel, and a nonconstant example with a divergent frontier in **every** order. A separate conditional second moment argument handles the high-mass family of 65X Loop 3 itself.
* **B.** There are ORs of at most $2^{t-1}$ small residual formulas at distance **$1/2-o(1)$ from every certified OR** of 65X, even with much larger score formulas. These examples lift to the original leaf budgets. A span test characterizes the obstruction for any specified class of banks.
* **65S.virtres → 65X.virteq is STOP for extraction.** The separation works on an invertible nonlinear change of variables using triangular mixed residue equations with spread and binary column distance. Even simultaneous short transcript saturation on the hard table survives. A separate label gives a constant OR gap with short transcript agreement.

Neither unrestricted exponent improvement follows. The first proof needs a representation and a kernel tail estimate. The separated OR in the second need not predict the hard table.

## Loop 1 · Charge missing points before expanding

Use [65X Loop 1](../seam_65x_residual_or_isolation_and_unrestricted_toeplitz/SEAM_REPORT.md). On a fixed instance-independent tape each full candidate $x$ has its own reader $R_x$ of the description, with the test $C(x)$ free. Count all $n$ variables including traces and padding, with $O(n)$ clauses of width at most three. Value is the supremum over tape laws of minimum singleton probability on the stated satisfiable family. A polynomial bound means at most $n^c$ for **one fixed** $c$ independent of tape, candidate, input and scale. The prime is fixed throughout a circuit. The extra tests below concern the old OR after fixing the other words, tape, forced labels and compilation coins, for each such comparison.

Of $t$ tags let the first $j$ be free and the others independently forced fair. Each label has an independent word uniform on its prescribed fiber of a balanced bit $f$, legal at zero. Every legal string has a unique trace. Change the next inactive word to a fresh legal one. All old witnesses stay fixed and either child is equally likely to be old given the upgraded data. Write $s_j,q_j$ for singleton and nonempty probabilities and $q'_j$ for nonemptiness on old witnesses with the new description. A singleton misses one child, so $s_{j+1}\le 2(q_{j+1}-q'_j)$ and $s_0=q_0$ imply
\[
 2s_0+\sum_{j=1}^t s_j\le 2+2\sum_{j<t}(q_j-q'_j).                      \tag{1}
\]
Put $\chi=(-1)^f$. On the **uniform** changing word the OR $T$ of at most $2^j$ fixed old readers has absolute fiber gap $2|\mathbb E\chi T|$. A joint $L^1$ error $\eta$ in its indicator costs $2\eta$ in gap and at most $4t\eta/(t+2)$ in averaged value. Little-oh bounds below are uniform over the stated fixings, or can be replaced by corresponding averaged errors in (1). Gap $o(1/t)$ gives $(2+o(1))/t$. For the reverse bound pick $i<t$ with mass $1/(t+2)$ each and $i=t$ with double mass. Require a uniform pattern on the first $i$ tags. The payoff given $i$ is $[i\ge j]2^{j-i}$. Constants per candidate suffice.

**Dense groups.** Leaving any other events unchanged, enlarge groups of events $E_{vi}\subseteq B_v$ to their envelopes $B_v$. At each positive point of $\bigvee_v B_v$ designate one true envelope by a fixed rule. On its designated region $D_v$ let $Y_v$ be a nonnegative weighted sum of the $[E_{vi}]$. For any $c_v>0$ the error is bounded by
\[
     \sum_v \Pr(D_v)\mathbb E[(1-Y_v/c_v)^2\mid D_v].                  \tag{2}
\]
An uncovered point pays one. With $c_v=\mathbb E[Y_v\mid D_v]>0$ this is the relative variance. One can instead bound the unnormalized sum on the whole $B_v$ with the same $c_v$. In a tree of such replacements descend by a prescribed first true child until failure or a true original leaf. Use the reached regions at each depth. Their masses sum to at most one per depth. Relative variance $\nu_i$ on all reached regions at step $i$ costs at most $\sum_i\nu_i$, regardless of branching. It suffices to check this conditional on an exposed history determining the selection. Require total cost $o(1/t)$ and control the resulting outer OR separately.

In the bad prefix of [65X Loop 3](../seam_65x_residual_or_isolation_and_unrestricted_toeplitz/SEAM_REPORT.md), conditional on $c=0$ the $2^{2u}$ trials have probability $2^{-u}$ with pairwise independence. Thus (2) replaces their entire OR by $[c=0]$ at cost $\le2^{-u-1}$, with $u=\lfloor t/4\rfloor$. This handles every such family, any order, and arbitrary other readers for which the enlarged OR passes a later test. Likewise $p^{2u}$ trials of probability $(1\pm\delta)p^{-u}$ and joint pair probabilities $(1\pm\delta)p^{-2u}$ cost $O(p^{-u}+\delta)$ for $\delta\le1/4$, taking $u=\lfloor t/(4\log p)\rfloor$. The random row argument in Loop 3 realizes these pair estimates over bits. Pair control helps because the mean is large. Three tests of zero on $a,b,a+b$ for fair binary $a,b$ have the same pairs as independent tests and avoidance zero instead of $1/8$.

## Loop 2 · A signed simulation of a whole kernel answer

Let $L=\lceil\log(t+2)\rceil$, $h=\lceil100\sqrt L\rceil$. One query specifies an $a\times d$ matrix $M$ over $\mathbb F_p$ of affine forms of the word bits, $1\le a,d\le t$. It returns the subspace $K=\ker M$ itself. Write $g=(d-a)_+$, so $\dim K\ge g$. Later matrices may depend arbitrarily on declared kernels. A tree may stop early and use a different residual test at every leaf. Specify continuations even off the true histories for simulated answers. Use at most $L$ queries and $\sum g\le G$ on all branches.

Start at $F$ the whole space. At each step use every pair
\[
 U\le V\le\mathbb F_p^d,\qquad g\le\dim U\le\dim V<g+h.
\]
Proceed to the child declared by $U$ with event $F\cap[V\le K]$, ignoring zero probability. At each reached query, for $0\le e\le h$ and $l=g+e\le d$, require
\[
 A_l(F)=\sum_{\dim V=l}\Pr[V\le K\mid F]\ \le\ 8p^{-le}.                \tag{3}
\]
This concerns an average over a Grassmannian. It does not condition on failed tests or on $K=U$. In particular it follows from individual upper bounds $2p^{-al}$ on these probabilities. At two the summands are zero or reciprocal powers of two given by new rank on $F$. For $l>d$ use zero mass. Unlike the old frontier, (3) allows the expected number of projective lines present to be exponential in $g$.

Write $N(b,i)$ for the number of $i$-spaces in dimension $b$. Counting ordered bases gives $\prod_{j<i}(p^b-p^j)/(p^i-p^j)$, between $p^{i(b-i)}$ and $4p^{i(b-i)}$ for $0\le i\le b$. The normalized denominator product is at least $1/4$ by separating $1-1/2$ and summing the remaining geometric tail. The interval Möbius coefficient at codimension $j$ is $\mu_j=(-1)^jp^{\binom j2}$. Indeed
\[
 \prod_{i=0}^{b-1}(1-p^i X)=\sum_{j=0}^b N(b,j)\mu_j X^j
\]
by induction from the product formula, and at $X=1$ this gives $[b=0]$.

Replace the one-hot answer vector at $K$ by the signed vector
\[
  W_U=\sum_{V\supseteq U,\ \dim V<g+h}\mu_{\dim V-\dim U}[V\le K],
              \qquad g\le\dim U<g+h,                                  \tag{4}
\]
with all other coordinates zero. Below the cutoff it is exact by the interval identity. For $l=g+e$ the absolute weight over declarations per $V$ is at most
\[
 C_e=\sum_{j=0}^e N(g+e,j)p^{\binom j2}
       \le 4(e+1)p^{ge+e(e-1)/2}.
\]
The exponent $j(g+e)-j(j+1)/2$ is maximized at $e$ or tied there. Consequently the expected sum of the **absolute expanded coefficients times indicators**, conditional on $F$, is
\[
 \sum_{e<h} A_{g+e}(F)C_e
 \le 32\sum_{e\ge0}(e+1)2^{-e(e+1)/2}\le128.                           \tag{5}
\]
For the last inequality bound the power by $2^{-e}$.

If $\dim K\ge g+h$, every $V$ counted in (4) lies in some $(g+h)$-space in $K$. The pointwise $\ell_1$ error is at most the number of those spaces times
\[
  1+\sum_{e<h}N(g+h,g+e) C_e
     \le 32(h+1)^2p^{gh+h(h-1)/2}.
\]
Indeed the combined exponent is $gh+eh-e(e+1)/2$. Applying (3) at $h$ gives mean error at most $\xi=256(h+1)^2p^{-h(h+1)/2}$. If $g+h>d$ the error vanishes.

**Adaptive accounting.** Simulate one query with (4), initially leaving its subtrees exact. Their Boolean values bound the local error by the vector error, even on an incorrect declaration. Recurse on each summand using its own $F\cap[V\le K]$. From (5) the mean absolute error for a depth-$L$ tree is at most $\xi\sum_{i<L}128^i=o(t^{-100})$. The total leaf mass with absolute expanded coefficients is at most $128^L$. This explains testing (3) along the signed expansion. Testing only true transcripts would miss continuations of negative summands.

**Attack.** Take $a=d$ and the identically zero matrix. For $d\ge h$ the truncated vector has support only on wrong declarations and $A_h=N(d,h)$ violates (3). A fixed kernel could be hardwired. More generally, a diagonal encoding with a coordinate for each private event would require both an exponential column budget and a tail hypothesis. No such reduction of unrestricted readers is known here.

## Loop 3 · Isolation and large frontiers in every order

**All primes.** Require the old OR, possibly after (2) or other joint error $o(1/t)$, to be given by the tree in Loop 2 with a polynomial-size depth-at-most-three $\mathsf{AC}^0[p]$ Boolean function per leaf. It can depend on the declared transcript. Only **one** function is charged at a time. A tree may have exponentially many leaves. In particular an arbitrary predicate of the transcript is allowed. This is a semantic test on the OR of the actual polynomial-size depth-two readers. There is no assertion that the entire tree can be computed by one reader.

Take $G$ a nonnegative integer, at most $tL$, and set
\[
 H_*=\lceil100(1+\log p)(G+L(h+1)+1)\rceil,\qquad T_*=(t+1)H_* .
\]
Import [58X Loop 2](../seam_58x_depth2_ac0p_past_third_and_superquad_formula_isolation/SEAM_REPORT.md) with depth three and its external XOR-of-majorities input. Its balanced word and verifier cost $T_*^{1+o(1)}$ per label. A product of at most $2H_*$ polynomial-size depth-three readers has absolute fiber gap at most $2^{-6T_*}$. The size exponent stays fixed because $n$ is polynomial in $T_*$. Each $[V\le K]$ is one AND of at most $t^2$ modular equations by a basis. Constants, multiplicities and signed projections have polynomial cost. There are at most $L+1$ factors including the leaf.

Here the gap is **absolute**, so (5) alone is insufficient. For $q=g+h$ the sum of absolute coefficients before probabilities in one step is at most $p^{5(t+1)(q+1)}$. Indeed encode $V$ and $U$ by ordered bases of length $\le\min(q,t)$, at most $(t+1)^2p^{2tq}$ choices, and use $|\mu_j|\le p^{tq}$. Multiplying step bounds along a worst branch bounds total absolute norm by induction, or normalize each node's outgoing weights to sum one. The result is $\le2^{T_*}$. Apply the product gap term by term, then charge the signed simulation error **once** as in (1). Thus, for $1+G=t^{\beta+o(1)}$, $0\le\beta<1$,
\[
   n=t^{2+\beta+o(1)},\qquad
   \mathrm{value}=(2+o(1))/t=n^{-1/(2+\beta)+o(1)}.                    \tag{6}
\]
This holds for each fixed prime, including two, with no output-count restriction. For a tree with only one query in this all-prime proof, one can omit the conditions (3) at $e<h$. Only the overflow estimate uses probability in the absolute-norm proof at that query.

**Self-contained variant for pure systems, including odd primes.** When leaves are constants or conjunctions of affine equalities, reset the word to two independent $8T_*$-bit strings $u,z$ and a fair pad $e$, with $f=e+u\cdot z\bmod2$. This uses $O(T_*)$ work and gives the same (6). A whole conjunction of equations, including all the path requirements, is the uniform average of characters of the equation residuals, by summing the dual coefficient vector over the field. Each character factors as a product of single-bit phases. On one pair the sign $(-1)^{u_jz_j}$ has inner product at most $1/\sqrt2$ in modulus with arbitrary such phases. Indeed the unnormalized two-by-two sign matrix has orthogonal rows of squared length two, so Cauchy–Schwarz on two vectors of norm $\sqrt2$ and division by four gives the claim. Multiplying and averaging bounds the absolute indicator correlation by $2^{-4T_*}$ regardless of the number of equations. This pays the $2^{T_*}$ coefficient norm. This version does not allow arbitrary modular roots over ordinary bottom gates. In particular the inner product itself would then be readable at two.

A useful orientation choice applies to the question whether $Mx=b$ has a solution for fixed $b$. When $d\ge a$ observe $\ker M^\top$ and test whether every answer vector is orthogonal to $b$. The orthogonal complement of that kernel is the image by rank-nullity. This uses $g=0$ in (3) even with a linear surplus of columns in $M$, provided the transposed containment estimate holds. Arbitrary fixed sets of right-hand sides can be handled from the same answer. With $d<a$, observe the kernel of $[M\mid-b]$ and test whether it meets the chart with last coordinate one, again with zero excess, subject to (3) for that augmented matrix. The latter query even allows a prescribed subset of solutions. The orientation using only the image cannot enforce an arbitrary subset of preimages.

**Extra leaves at two.** Use instead [64X Loops 1–2](../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md) with $G\le L^{3/2}$, the binary Toeplitz votes and the pad there. A leaf may have a depth-$10t$ raw parity tree followed per branch by an OR of $\le2^{10t}$ depth-two readers of size $\le n^c$ **each**. OR and MOD roots are arbitrary. For an AND root the rank of its bottom parity tests is at most $\lfloor\sqrt t/L^2\rfloor$, with ordinary bottoms allowed. The condition on the actual readers supplying the comparison remains polynomial per candidate.

A simulated intersection has codimension $\le t(G+Lh)=O(tL^{3/2})$. Splitting by the leaf tree and pad adds $\le10t+1$. The relative estimate of [65X (5)](../seam_65x_residual_or_isolation_and_unrestricted_toeplitz/SEAM_REPORT.md) applies with this total codimension directly by its proof. For precision, the ordinary switching failure $2^{-\Omega(tL^2)}$ is multiplied by at most $2^{O(tL^{3/2})}$ upon conditioning on one cell. Locations are still independent. After exposure the surviving flat has codimension $\le tL^3$, as required for the 64X pivot and vote argument. Its deletion loss and final correlation are $o(t^{-100})$ uniformly, using the first accepting guard before the pivot and retention draws. Sum disjoint leaf cells with their probabilities. Thus each term contributes $o(t^{-100})\Pr(F)$ in indicator correlation before its coefficient. Equation (5) pays for the sum since $128^L=O(t^7)$. This yields $(2+o(1))/t=n^{-2/5+o(1)}$ at $n=t^{5/2+o(1)}$. The two word constructions are alternatives.

**Composition with the old deletion expansion.** This rule can also be applied inside [65X (2)–(3)](../seam_65x_residual_or_isolation_and_unrestricted_toeplitz/SEAM_REPORT.md). Start with at most $2^t$ events. At a node with positive intersection $D$, absorb any sublist for which the union $U$ of all inherited and new absorptions is given on $D$ by a tree above. Start (3) with $F=D$. For the remaining events use
\[
 [D]\,(1-U)\prod_i(1-E_i)
  =[D]\,(1-U)-\sum_i[D\cap E_i]\,(1-U)\prod_{j<i}(1-E_j).
\]
A hit has a unique first index. Each child takes only that earlier prefix, retaining the absorptions. Stop at depth $H=1000L$ with total positive intersection mass $o(1/t)$ counting multiplicities. Require mass $\le t^{80}$ summed over expanded nodes using a kernel simulation. In the binary relative estimate require this bound over all expanded nodes, with each original child an affine system of rank $\le10t$. Its new initial codimension is at most $10tH$, still within the switching calculation. The two per-node relative costs $o(t^{-100})$ and $128^L o(t^{-100})$ then sum to $o(1/t)$. In the absolute product proof each child can instead be an arbitrary original depth-two reader. There are at most $(1+2^t)^H$ expanded nodes by decreasing labels, and at most $H$ extra factors per term, so eventually the total product cost is at most $(1+2^t)^H2^{-5T_*}=o(1/t)$. At nodes with no kernel queries and exact polynomial-size leaves there is no simulation error or early mass restriction in this last proof. Any additional approximation errors must be charged by summing their conditional $L^1$ errors times node masses. In particular when all hard systems are absorbed at the root, the original frontier is irrelevant.

**Realizability on fair bits.** For instance use independent random linear coefficient rows in each of two matrices, both with $a,d\le t$, on a common word of length $m_0$ with $t(G+2h+\log t)=o(m_0)$ or $m_0$ larger by a sufficiently large constant. For a tuple of column spaces of dimensions $l_i$ tested up to the cutoffs, every nonzero frequency is a tuple of coefficient matrices of ranks $\le l_i$, since the specified basis vectors are independent. Factor each through $l_i$ coordinates. There are at most $(t+1)^2p^{2t(G+2h)}$ possibilities for the tuples of frequencies including the dimension choices. Each nonzero one induces an iid uniform coefficient vector on the bits. With positive probability all have weight at least $m_0/4$ by a binomial tail. Fourier inversion gives relative error at most
\[
 p^{t(G+2h)}\theta^{m_0/4},\qquad
 \theta=\max_{b\ne0}|(1+\exp(2\pi i b/p))/2|<1 .
\]
This proves (3) also conditional on a previous positive intersection by taking ratios. At two the law is exact. Likewise for (2) the union over individual pairs from $p^{2u}$ trials with $u$ rows each costs only $p^{O(u)}$. Use bits other than the common pin. The same argument for a single queried matrix only needs rank up to its own cutoff. The overlapping binary input positions do not need to supply $ad$ independent outputs.

**Adversarial list.** Here is an asymptotically balanced construction to separate the frontier test in the literal presentation. Put $H=1000L$, $g=2H$, $a=\lfloor t/(8\log p)\rfloor$, $d=a+g$, and take a matrix $M$ as above. In a second, independent-coefficient matrix $Z$ take $b=\lfloor t/(8\log p)\rfloor$ rows and $b+1$ columns. Use the preceding frequency estimate with $G=g+1$, additionally allowing dimensions through $H+1$ for $M$. Split the bits into disjoint pools for these two matrices. Choose a subset $\mathcal S$ of the lines in the domain of $Z$. For each $S\in\mathcal S$ and each column vector $v$ of length $d$ with first coordinate one, use
\[
                  [S\le\ker Z]\,[Mv=0].                               \tag{7}
\]
There are at most $2^{t-1}$ such depth-two readers eventually. The tree just observes both kernels. One can choose $\mathcal S$ to make the first factor's union have probability $1/2+o(1)$ by adding lines one at a time. It starts at zero, ends at one by the dimension floor and each increment is $\le2p^{-b}$. For the other factor any two distinct chart points are independent directions. Its mean hit count is $(1+o(1))p^{g-1}$ with exponentially small relative errors in both first and pair probabilities. By (2) its avoidance is $o(1)$. Thus the OR is nontrivial. One should not infer the realization of every exact kernel from the short projection estimates. The query theorem also permits **arbitrary joint sublists** of (7), where this factorization need not hold.

Fix one $S$ and its induced order. In any $H$-space $D$ meeting the chart choose its earliest chart point $v$. There are $p^{H-1}-1$ hyperplanes in $D$ avoiding $v$ and meeting the chart. Indeed $p^{H-1}$ avoid $v$ and just one lies at infinity. Recurse there, appending $v$ last. This produces decreasing paths of length $H$ where each last choice is earliest in its prefix span. Different flags give distinct paths by recovering the spans. No earlier remaining chart point in this group is forced along a prefix. Other lines of $Z$ are not forced either. These statements follow by extending the prescribed images by one independent direction, which has full support by the frequency bound. At two the new rank per step is at least $a$ and exceeds the absorption cutoff. Even if an equivalence rule keeps the earliest representative, a later chosen direction has no earlier equivalent at that step, since equivalent chart directions modulo the current span belong to the extended span. Thus for the direct deletion expansion with the original labels and only forced, impossible and low-rank deletions,
\[
 b_H\ \ge\ |\mathcal S|\,(N(d,H)-N(d-1,H))
    \prod_{i=1}^{H-1}(p^i-1)\,\tfrac12 p^{-b-aH}
 \ \ge\ \Omega(p^{Hg-H(H+1)/2}).
\]
Here $|\mathcal S|p^{-b}=\Omega(1)$ by the union bound, and the spaces at infinity cost a vanishing fraction. This diverges in every order. Rewriting can help and no lower bound against all representations is claimed. A last comparison realizes the list by assigning the readers to distinct old tag prefixes at $j=t-1$, reading one fixed last label, other readers false. Earlier comparisons see constants. Fixed private sign masks translate or complement the bits and preserve their fair law.

**Remaining wall.** An arbitrary set of private rank-$t$ equations need not come with a short list of matrices generating the tests or the conditional bounds (3). Even within the query model a linear excess $G$ can bring (6) back to one third. This does not replace the [56X unrestricted bound](../seam_56x_zero_conjunctions_subquad_witness_secrecy_and_formulas/SEAM_REPORT.md).

## Loop 4 · Which small-cube ORs escape every bank?

Reset parameters as in [64X (10)–(11)](../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md) and [65X (11)–(16)](../seam_65x_residual_or_isolation_and_unrestricted_toeplitz/SEAM_REPORT.md). Take $0<\epsilon<1$, $\delta=\epsilon/100$, $m$ a growing power of two, $r=\lfloor m^\delta\rfloor$, $t=\lfloor m^{\delta/4}\rfloor$, $s=\lceil m^{1-\epsilon/3}\rceil$. Use a uniform address $a$ of $r$ bits. For a bank $B$ of $R$ Boolean scores let
\[
 k=64\log m,\quad k\le R\le r+k/2,\quad
 g=\lfloor k/2048\rfloor,\qquad w=\lfloor 2^{-32}R\rfloor .
\]
Pad shorter banks with constants. A certificate pins at most $w$ scores and requires a binary polynomial of degree at most $g$ on all scores to be nonzero. There is no bound on the number of certificates. A certified OR is exactly a union of such tests.

**Exact criterion.** For a proposed positive set $P$, let $u(a)$ list all squarefree monomials through degree $g$ on $B(a)$, including one. A positive $a$ has a certificate if and only if for some choice $J$ of at most $w$ indices,
\[
 u(a)\notin\operatorname{span}_{\mathbb F_2}
       \{u(b): b\notin P,\ B_J(b)=B_J(a)\}.                           \tag{8}
\]
Separation by a linear functional gives the polynomial in one direction, and its evaluation excludes span membership in the other. Thus precisely the evading sets have, for **each** allowed bank, some positive blocked by the negative span for **every** pin choice. The blocked points are exactly those lost by the largest sound subset for that bank. This includes repeated and correlated scores.

**Robust separation.** Let $\Phi$ be any fixed bijection on the $r$ bits. Write $(x,y)=\Phi(a)$ with $b=t-2$ bits in $y$. Put $q=2^{-b}$, $K=\lfloor(\ln 2)/q\rfloor$. There exist $K$ affine maps $H_i$ from the $x$ bits to the $y$ bits such that
\[
 V(a)=\bigvee_{i\le K}[y=H_i(x)],\qquad
 \sup_{B,U} |\mathbb E_a(-1)^{V(a)+U(a)}|=O(m^{-1/4}),               \tag{9}
\]
where $U$ is any certified OR in $B$. The banks can come from **any fixed collection** of cardinality $\le 2^{\,2^{t/2}}$. This includes all banks of formulas of at most $2^{t/3}$ leaves **per score**, over either basis, by encoding tree shapes, gates and literal indices in $O(R(2^{t/3}+1)\log(2r))$ bits. In particular it includes the $s$-leaf banks. The bank and the certificates can be chosen after seeing the realized list. Equation (9) gives distance $1/2-O(m^{-1/4})$ or more, including to the two constants. Any sound certified subset has mass $O(m^{-1/4})$ by subtracting its error from the error of the zero predictor. In particular even an exact union of separately certified ORs would need $\Omega(m^{1/4})$ banks. With total symmetric difference $\eta$, each bank contributes at most $\eta+O(m^{-1/4})$ true positive mass, since its own false positive mass is at most $\eta$ and its advantage over zero is at most $O(m^{-1/4})$. With $\Phi$ the identity each term uses $O(tr^2)$ De Morgan leaves, also sufficient for the full basis.

**Why two averages are needed.** Draw all maps independently and uniformly affine. Each graph has mass exactly $q$. A specified point is hit with probability $q$, and any distinct pair with probability at most $q^2$, since different $x$ give independent evaluations and a common $x$ with different $y$ is impossible. A small fixed cell might be swallowed by a single graph. Concentrating a normalized statistic on every such cell by a global bounded difference of $q$ would be invalid.

First fix one bank, a live $k$-subset of it and the answers to all other scores, giving a cell $D$. Write $d=|D|$ and suppose $d\ge m^4$. For one graph let $X$ be the fraction of this cell hit. Then $\mathbb EX=q$ and $\mathbb EX^2\le q^2+q/d$. In this cell alone replace each graph with $X>\tau=m^{-2}$ by the empty set. The mean fraction lost by the whole OR is at most
\[
       K\mathbb E X^2/\tau\le Kq(q+1/d)/\tau=O(m^{-2}).              \tag{10}
\]
Consider the normalized correlation of the truncated sign against a fixed $\pm1$ test on $D$. Its mean has absolute value $O(m^{-2})$, by (10) and the untruncated mean sign $2(1-q)^K-1=O(q)$. Reveal the graphs in order, forming the conditional expectation martingale. Given the past, the next conditional mean differs from that with this graph empty by at most $2X[X\le\tau]$, by coupling future draws identically. Thus each centered difference has magnitude $\le4\tau$ and conditional variance $\le4\tau q$ (variance is minimized by centering at the mean). For $|\lambda|\le1/(4\tau)$ its conditional exponential moment is at most $\exp(4\lambda^2\tau q)$ by $e^v\le1+v+v^2$ for $|v|\le1$. Iterate with $\lambda=\pm m^{-1/4}/(8\tau)$ and use $Kq\le1$. The two-sided tail at $m^{-1/4}$ is $\le2\exp(-m^{3/2}/16)$.

The signs of binary polynomials of degree at most $2g$ on the $k$ live scores take at most $\sum_{i\le 2g}\binom ki\le(1024e_{\rm nat})^{k/1024}<m^{0.72}$ description bits by the binomial bound. The union bound and (10), adding back deleted mass with factor two **outside** the maximum, show
\[
 \mathbb E_{\rm maps}\max_Q
 \left|\mathbb E_{a\in D}(-1)^{V(a)+Q(B_{\rm live}(a))}\right|
                   =O(m^{-1/4}).                                    \tag{11}
\]
For each fixed bank take the mass-weighted average of these maxima over cells and random live sets. Cells smaller than $m^4$ cost at most $m^4 2^{R-k-r}\le m^{-28}$. No union bound over cells was needed.

For clarity, this controls even a map-dependent choice of $U$. At each positive choose a valid certificate before sampling the live set. Delete certificates having more than $g$ live pins. The chosen one is lost with probability at most
$\binom{k}{g+1}(w/R)^{g+1}\le(2048e_{\rm nat}2^{-32})^{g+1}\le m^{-1/2}$.
No new positive is created. Inside each cell the retained certificates are polynomials $P_i$ of degree at most $2g$ after multiplying the live pins. For iid fair $\lambda_i$ the avoidance indicator is $\mathbb E_\lambda(-1)^{\sum_i\lambda_i P_i}$ by a fair dot product on every nonzero vector. The sign of the retained OR equals twice this indicator minus one. Thus for each realization the maximum correlation over $U$ is at most three times the averaged cell maximum plus $2m^{-1/2}$. Taking expectations gives $O(m^{-1/4})$ for that bank, including the maximum.

**Second average.** The full-cube maximum for a fixed bank changes by at most $4q$ when one graph is changed, since two graphs have union mass at most $2q$. Its martingale differences therefore have magnitude at most $4q$. The chord bound for a mean-zero variable in $[-c,c]$ gives exponential moment at most $\cosh(\lambda c)\le e^{\lambda^2 c^2/2}$. The upper tail at $m^{-1/4}$ is at most $\exp(-m^{-1/2}/(32Kq^2))$. This pays for all $2^{\,2^{t/2}}$ banks, proving (9). The graph width $b$ grows as a positive power of $m$, which matters in both averages.

**Scope of lifting.** Keep $n=\Theta(tmr^2)$ and the fixed full-rank $r\times m$ address matrix $A$ from 64X. A parity of address bits becomes one raw parity of size $O(m^\gamma)$ on $z$ when $a=Az$, with $\gamma=2$ for De Morgan and $1$ for $B_2$. Each lifted graph uses $O(tm^\gamma)$ leaves per candidate for the identity map. The nonlinear version in Loop 5 costs only an additional polylogarithmic factor. Both are below $n^{\gamma+1-\epsilon}$ since
\[
  (\gamma+1-\epsilon)(1+9\epsilon/400)-\gamma-\epsilon/400
       =1-\epsilon+(9(\gamma+1-\epsilon)-1)\epsilon/400>0 .
\]
Use the last comparison, ignoring the pad, and assign terms to distinct candidates. On *every* full-rank final cube expressed in address coordinates this OR remains $V$. A joint replay error $\eta$ on a cube reduces its distance bound by at most $\eta$. The successful replay of 64X has vanishing mean omission error, so small error holds on almost all such draws. This argument uses direct lifting and does not need the smaller sufficient leaf budget on the left of 64X (11). It rules out a universal single-bank extraction even with small error. It leaves open other invariants, including the multiregion expansion of 65X (17).

## Loop 5 · 65S.virtres → 65X.virteq — STOP

[65S Loops 1–2, equations (1), (4) and (7)](../seam_65s_unmonitored_saturation_frege_and_refutation_avail_resmod6/SEAM_REPORT.md) says verbatim

> Use virtual residue variables and keep *all* their defining equations in the game.

and

> The first estimate concerns linear combinations of rows, the second linear combinations of columns. Neither implies the other by transposition.

Here is the transfer test on uniform address bits. I impose all the equations of the distinguished score bank and check both distances separately. The graph flow, proof rules and expander game are outside this test. The question is whether the corresponding algebraic and saturation conditions on a cube force extraction for small formulas.

**A nonlinear bank.** Take $\ell=\lfloor\alpha r\rfloor$ for a sufficiently small fixed $\alpha>0$. Choose an $\ell$ by $r$ binary matrix $P$, an index set $I$ of $\ell$ pivot columns, and a disjoint set $J$ of $\lceil\log^2 r\rceil$ raw bits. Introduce one ternary site $z$ and $\ell$ binary sites $y_i$, with all defining equations
\[
 z=\sum_{j\in J}a_j\bmod 3,\qquad
 y_i=P_i a+[z=0]\bmod 2 \quad(1\le i\le\ell).                         \tag{12}
\]
The inverse of $\Phi(a)=(y,a_{\bar I})$ reads $z$ from $J$ and solves with $P_I$. Thus $\Phi$ is bijective. On two bits of $J$ with the others zero the indicator has values $1,0,0,0$, so every $y_i$ is genuinely nonlinear. The outputs of (12) are the distinguished scores. Remaining raw bits are ordinary literals.

One can arrange the following simultaneously, also reserving a specified set $E$ of $o(r)$ further raw coordinates disjoint from $J$ and avoiding the pivots.

1. Every nonzero binary row combination of $P$ has weight $\ge r/4$ outside $J\cup E$.
2. Every nonzero binary $v$ of weight $\le\xi r$ has $|Pv|\ge\ell/8$, for some fixed $\xi>0$. This is exactly the column-distance form of 65S (7) on raw coordinates.

For iid fair entries each failure for a fixed row combination costs $\exp(-\Omega(r))$ and each for a fixed $v$ costs $\exp(-\Omega(\ell))$. Union bound over $2^\ell$ and $\sum_{j\le\xi r}\binom rj$ respectively, choosing $\alpha$ small and then $\xi$ small. The first property gives pivots off $J\cup E$. Any subspace pair with a nonzero binary part touches at least $r/4$ sites. A purely ternary nonzero part has dimension one and touches $|J|$ raw sites. This gives the capped support bound $\min(Cu\log r,r/8)$ for every fixed $C$ eventually at summed dimension $u$, with total rank $\ell+1$. The triangular equations determine all virtual values uniquely. No virtual residue is sampled freely after imposing its equation.

**Failure on the actual small cube.** Apply (9) with this $\Phi$, reordering its coordinates as desired. Each graph equation in these coordinates simplifies to one raw parity plus at most one copy of $[z=0]$ and a constant. On address bits a balanced parity has $O(r^2)$ De Morgan leaves. Ternary addition by splitting into halves and OR-ing the three pairs of residues for each target gives at most six recursive calls per level and costs $\mathrm{polylog}(r)$ leaves on $J$. Thus each graph fits $s$, and the lift in Loop 4 uses $O(tm^\gamma\mathrm{polylog}(r))$ leaves. Formula size includes repeated occurrences even when the bank was shared in the description. The failure of extraction is against **all** the banks of (9), including any re-encoding of (12) within those budgets.

There is even joint saturation for the true polynomial table of [65X Loop 4](../seam_65x_residual_or_isolation_and_unrestricted_toeplitz/SEAM_REPORT.md) with its simultaneous event (13). Ask for all residues of (12), up to $d_0=\lfloor r^{1/4}\rfloor$ graph answers, and up to $d_0$ further binary affine readings on the raw and binary sites, allowing unary contributions from the ternary site. For any fixed transcript, fix $J$ and **all** the individual parity values entering those graph answers. Each realized refinement is an affine cell of dimension at least
\[
 r-|J|-\ell-d_0(b+1)=\Omega(r).
\]
Indeed the nonlinearity in (12) is now a known constant. Each cell can be described by one conjunction of $O(r)$ binary parity tests on the address, using $O(r^3)<s$ leaves. Take that formula as a single hit in 65X (13), with the $k$ remaining scores all constants, none frozen, and polynomial zero. Its target-sign bias is at most $m^{-1}$. Uniting disjoint refinements preserves the bound. Both labels realize every attainable transcript, with probability between $(1-m^{-1})/(1+m^{-1})$ and $(1+m^{-1})/(1-m^{-1})$ times its unconditioned mass, by also testing the constant. This applies to adaptive transcripts by fixing their queries. It concerns actual attainable answers. An arbitrary extra query can make some putative targets impossible. The proof does not need an independence assumption after conditioning on (12).

So even this saturation, all defining equations and column distance are consistent with (9). If only the $\ell$ binary answers and one ternary residue were available with **no other literals**, an arbitrary function of those few answers would already have small correlation by summing the large-cell estimates. Private access to the rest of the cube matters.

**A separate constant-gap attack on saturation alone.** To distinguish the above extraction failure from failure of a bias argument, change the label in the following example. Use the uniform-bit construction of [65X Loop 5](../seam_65x_residual_or_isolation_and_unrestricted_toeplitz/SEAM_REPORT.md) with $d_0$ in place of $d$. It supplies $O(d_0^2\log(2d_0))$ independent logical bits including a label bit, $16d_0^2$ event formulas with $O(r^{40})$ leaves each, identical joint laws at both labels on any $d_0$ event answers and OR gap at least $(1-6/16)(1-1/(32d_0^2))/2$. This is the exact dyadic-slot construction with common fallback both on rejection and priority ties. Its equalities come from interpolation at $16i^2$ and the degree-$d_0$ falling-factorial pattern probabilities.

Put those bits on the reserved $E$ by replacing each with parity on its own $d_0+1$ bits. This uses $O(d_0^3\log(2d_0))=o(r)$ bits. Even given the entire bank (12) and any $d_0$ raw bit answers, the logical bits are independent fair. Indeed, after fixing $J$ and those raw bits the remaining columns outside $E\cup J$ still have full row rank by property 1. Every unfixed word on $E$ therefore has the same number of completions to the indicated $y$. Every logical block retains at least one free bit. Sum over possible $J$ values. Hence exact short-list agreement, including adaptive lists of $d_0$ event answers plus those raw probes and **all** distinguished scores, coexists with the stated gap. Costs are $O(r^{42})<s$. These are coordinate probes, since a single arbitrary parity could read that label.

For a variant with $d_0$ arbitrary binary affine readings as above and **relative** agreement, replace each logical bit by the binary inner product on two fresh $4d_0$-bit blocks in $E$. The space and formula bounds still hold. Fix the virtual answers, the other nonpivot raw coordinates outside $E$, and solve for the pivots. Now the readings impose at most $d_0$ affine equations on $E$. On the unrestricted $E$ a nonempty combination of $j$ logical bits has every Walsh coefficient at most $2^{-4d_0j}$ in absolute value, by summing over one argument of each inner product first. Conditioning on a feasible flat multiplies this bound by at most $2^{d_0}$ by expanding its normalized indicator. With $B$ logical bits, inversion gives relative error at most
\[
             2^{d_0}\big((1+2^{-4d_0})^B-1\big)=o(1)
\]
on **every** logical pattern. This remains true in mixtures over the fixed coordinates. Thus all positive short transcript masses agree up to $1+o(1)$ relative factors after conditioning on the two labels, and the OR gap loses only $o(1)$. The label here is slightly biased, with both masses $1/2+o(1)$. The exact parity version has a balanced label. Neither constant-gap example uses the hard table, and neither claims to realize the [60X planar relaxation](../seam_60x_syntax_past_table_log_and_uncapped_depth2_ac0p/SEAM_REPORT.md) on that table. The unrestricted formula isolation problem past $O_\epsilon(1/\log n)$ remains open.

## Loop 6 · Private compilation, exact replay and limits

Use the self-contained binary codes of [64X Loops 5–6](../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md) with the interface in [65X Loop 6](../seam_65x_residual_or_isolation_and_unrestricted_toeplitz/SEAM_REPORT.md). For $M$ pairs of data bits there are length $N=\Theta(M)$ codes $A_0,B_0,C_0$ with $A_0*B_0\subseteq C_0$ under coordinate products, distance at least $\Delta N$ for $C_0$, a common independent information set of size $M$ for the first two, and independent bounded-weight check bases for those two codes. Write $J$ here for injection into these positions. Force the unique linear extension $X\in A_0$ of the repeated selector tags $x$ with additional information bits zero. For independent fair $a_0\in B_0^\perp,h_0\in C_0^\perp$, print splits of
\[
         z_c=a_0+c h_0+Jd_c,\quad c=0,1.
\]
Select $v_i=z_{X_i,i}$ and solve $H_B^\top w=v+Jy$. Since $X*h_0\in B_0^\perp$, the selected $y=d_0+x*(d_0+d_1)$ works. A dual word supported on the information set is zero, giving uniqueness of $y$, then check independence gives uniqueness of $w$. All intermediate wires are forced. Check the selected words only. Each local legal tag has one trace, and its verifier is affine on the one- or two-point legal set. For fixed description the remaining selector and decoder wires are affine in the tags.

With $Q$ verifier gates use $R_0=1+\lceil Q/N\rceil$ shares per printed bit by adding a uniform zero-sum split to the bit in the first share. Gate each share by the selector **before** summing. Two guarded implications copy a signed pinned true variable when selected and another implication forces zero otherwise. Binary gates use at most four forbidden-tuple clauses. Bounded row weights pay for all check incidences including column sums. Count every auxiliary variable. Total cost is $\Theta(M+Q)$ variables with $O(M+Q)$ clauses, permitting pinned padding. This is $\Theta(t)$ only for constant data and work per tag. The growing word costs in Loop 3 already multiply by $t$. Use powers of two and pad with forced zeros for intermediate sizes with bounded scale ratios, or use the stated exponents along the given size sequence for irregular subpower envelopes.

For one tag independent of the masks, $v$ is uniform in $B_0^\perp+Jy$ independently of $h_0$, and its splits are uniform given $v$. The whole trace is determined by the selected splits and tag. The other logical vector is $v+h_0+J(d_0+d_1)$. Projection of $C_0^\perp$ onto fewer than $\Delta N$ sites is onto by the distance of $C_0$. Fewer than $R_0\Delta N$ queried records complete opposite splits on fewer than $\Delta N$ sites. Partial splits are uniform independently of their sums. Thus the joint law given the trace is unchanged when hidden data vary at fixed selected data. For an adaptive reader fix its coins and its exact transcript, including repeats. The required locations and sign copies are then fixed, so the fixed-set law gives that transcript probability. The claim is for one compatible tag and witness. It excludes adaptive choice of the tag after reading masks and does not promise privacy given multiple witnesses.

Keep masks and split coins on an upgrade. Only first shares at changed unselected systematic sites toggle, with both printed copies changing. Their gated wires stay zero, preserving every old trace simultaneously. The newly accepted sibling selects the fresh legal word. The two legal words are iid given the other data, as required for (1). At fixed masks, description bits are signed projections or constants, so the budgets pass through, with the representation conditions verified on the **induced** readers. In realizations one can use a first-share sign at each systematic site. Unknown fixed flips are absorbed into affine constants on the changing word. For a lift through $A$ they translate the address. Translations preserve the certificate bounds by changing input literal signs and preserve uniform measure.

### Finite verification

Run from the repository root.

~~~sh
p=rhofloor/sketches/blueprints/seam_66x_high_chain_mass_ac0p_and_shared_score_or/probe_seam66x.py
taskset -c 4 python3 "$p"
taskset -c 4 python3 -O -W error -B "$p"
taskset -c 4 ./tools/mutate "$p" --seed 66 --limit 16 --check-opt
taskset -c 4 ./tools/mutate "$p" --seed 66 --limit 16 --check-opt --data-checks
~~~

Probe SHA-256 `3146d2ef4ee56f02b347563b3fa9dbbcc34a330c241ebc4376c54663dc72f7b1`. Both baselines exited zero with empty stderr, byte-identical 447-byte stdout SHA-256 `5badfefb6eb870fa344dcae05a9dcbce5efbe90420586fbcd4c4c472cac2c308`. The final sample killed **16/16** of 1,358 available source edits by exception in each mode. The separate hook rejected **31/31** targeted data corruptions at the intended first obligation in each mode. Development samples exposed missing boundary coverage, an unchecked upgrade legality condition and malformed input shapes. Those checks were strengthened before the final sample.

* For $p=2,3,5$ the probe enumerates all $p^6$ two-by-three matrices via ordered row pairs and groups by exact kernel. It verifies incidence counts, truncated signed vector errors and the overflow bound. At cutoff three the respective mean vector errors are $11/32,53/729,187/15625$. The adaptive second matrix is sheared by the declared first answer. Exact and signed totals and absolute discrepancies are checked over all $p^{12}$ weighted matrix pairs. Three chart orderings give live path counts $(1,4,6,3)$, $(1,9,24,16)$ and $(1,25,120,96)$ respectively by prime, and all one-row chart words test the pair calculation.
* On 16 inputs the mixed equations have unique simultaneous residues and a nonlinear permutation. All 64 affine graphs are distinct. The probe tests point and pair incidence, the discarded cell mass, and the conditional mean and variance calculations over 4,096 ordered graph pairs for 192 cell-phase choices. On a separate three-bit nonlinear permutation, span and direct search agree for all 256 target sets with 12 failures of coverage. The 1,024 dot products include every nonzero input vector. In the 256-word short-law example the two labels have identical 704-key laws for the full virtual answers, one raw probe and one event answer, with OR gap $1/2$.
* The small selector uses the length-three repetition code for selectors, the even code for the other two codes and two shares. All 8,192 data, side and mask cases check both printed copies against the generating coins, the gated wires, unique decoder and every adaptive query and response against the actual print. There are 4,096 repeat cases, 480 support keys summed over eight fixed selected-word and side laws, and 4,096 upgrades to legal siblings. These are finite identities, not a test of the asymptotic code construction.

The analytic product, Toeplitz and simultaneous table inputs are imported results. The finite probes do not verify them. The obstacles left here are the representation and containment bounds for arbitrary private high-rank events, and control of residual OR correlation without single-bank extraction. No unrestricted isolation exponent, separation of general circuit classes or formalization follows from the finite tests.

