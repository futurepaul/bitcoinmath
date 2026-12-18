# Seam 32A · Counting a difference on affine pieces

Stage 1 mathematical report. [Standalone finite checks](probe_seam32a.py). Page numbers below count PDF pages from one. Seam 31A §§3–4 and Seam 27A §3 refer to the separate worktree reports. The local counting references are [21A](../seam_21a_highdeg_3n_influence_and_pcp_door/SEAM_REPORT.md) and [26A](../seam_26a_wide_bypass_mc_propagation_paired_and_global_signed_pcp/SEAM_REPORT.md).

**Result.** There is a sharp leading exponent of $N$ for explicit adaptive affine partitions ending in exact quadratic differences, even if only a fixed positive mass must be covered. The obstruction below is for the *one output difference*. Even permitting pointwise errors of total mass $1/6$ and a different quadratic predictor on every piece requires $2^{N-O(\sqrt N)}$ pieces. The same construction obstructs the degree-based whole-decoder tests in §2, including the higher exact degree option. Neither assertion lower-bounds unrestricted computation of a mean.

At exactly $s=101N/100$ the construction has two injective raw banks, no padding input, one mandatory separation between the banks and a dense cone for a single designated shift. There are two versions.

| Version | Further property | Limit of the conclusion |
|---|---|---|
| A | Even keeping $2^{n-\Omega(n)}$ individual difference traces loses almost all mass, where $n=N-1$. | A different exact algebraic count costs less than $.96N$ in the exponent. |
| B | On every flat of dimension $h\ge .92n$ the two traces together span more than $20h/17$ dimensions modulo affine functions. | This defeats the stated single-program dual price on trace-preserving compilations there. Deeper restrictions followed by that dual are open. |

On **both**, every large affine piece needs at least its dimension in auxiliary bits to express even the first core trace affinely. Individual Walsh-square deletion also fails. The proofs use a dense-subset argument adapted from 27A, a sparse correction for high exact degree, and a mixed fourth moment for restriction of a spectrum. The family is specified by finite deterministic search with a high-probability sampler. No efficient deterministic construction or MC minimality is claimed.

**No new unrestricted Williams coefficient is proved.** At the specified ratio, raw enumeration already costs $(100/101)s+O(1)<.999s$ but has no fixed saving against $N$. The relevant comparison here is $.99s=.9999N$ or better, with a fixed saving still present just above the stated ratio. A bound of $.999s$ uniform in *all* input widths would be a different result.

## 1. Exact semantic branching

All gates multiply two affine forms in the input and strictly earlier gates over the Boolean ring. Affine operations are free. Costs are exponents in $O^*(2^w)$, with polynomial factors in the description and dimensions suppressed. Signs, weights and errors use ordinary arithmetic. Write $\chi(b)=(-1)^b$. Complete a nonzero shift to a basis by deleting one standard column on which it is one. In the new coordinates $(t,x)$ the shift toggles $t$. Put
\[
 D(x)=C(0,x)+C(1,x),\qquad S=\mathbb E_x\chi(D(x)).
\]
The full-cube disagreement probability is $(1-S)/2$. The zero shift is immediate. A common affine seed map with two arbitrary offsets can instead be evaluated at the two values of an extra toggle. No factor of two in the number of independent seeds is needed.

### 1.1. Kill only differences that matter

Carry the side-zero value and the change of each wire. For a product $UV$ the change is
\[
             d=\alpha V+\beta U+\alpha\beta,\qquad
             \alpha=\Delta U,\quad \beta=\Delta V.                  \tag{1}
\]
If both changes vanish, this coordinate of the difference is zero. Its value can still be used as a multiplier in a later active gate. For example $C=t\,abcd$ has three invariant product gates in a chain and an affine input to the only active product. Its difference has degree four. Even making a multiplier constant one can pass an arbitrary nonlinear change. Thus the proposed one-affine-operand stopping rule is unsound. Section 1 uses the forward cone for certified simplification, with an exact Fourier fallback when too much survives.

Here is an implementable adaptive procedure.

1. Work in independent coordinates on the current flat. Simplify constants, squares and complements. Store exact squarefree polynomials while they fit a specified cap. XOR equal monomials away, including in (1). Track zero differences exactly in this calculation. On overflow return **unknown**. Circuit equality on general unexpanded functions is never called for free.
2. Alternatively intern nonlinear products in the two evaluations. For independent homogeneous parts $u,v$ use a canonical basis of their two-plane. The three unordered generating pairs have products $uv,uv+u,uv+v$. Correct constants affinely. This merges equal products even with offsets or operand substitutions. Delete all nodes unreachable from the final XOR. Try the dual below on this single program.
3. If the output difference has certified degree at most two, sum it by §1.2. Otherwise scan until the first gate whose value would cease to be affine or whose change would cease to be constant. Earlier changes are constants. At a changing pair, split on the affine $d$ in (1) when nonconstant. If $\alpha=1$ then $UV=dU$, and otherwise for $\beta=1$ use $UV=dV$. This follows by multiplying (1) by the indicated operand. A fixed $d$ makes both values affine. At an unchanged pair split on a nonconstant operand if needed. Forced steps cost no split. Restart the tests on each child. Branches can also be chosen earlier by trying raw affine controls, including a multiplier whose zero value kills a cone.
4. In addition to this tree, test a polynomial list of control spaces. In particular take the span of all second slots with no trace term, after removing the toggle and constants. Try both global orientations. Pin a **basis** of the space. Other candidates can use any listed raw controls. Pay for unsuccessful trials, for example by time-sharing algorithms with the direct and general counters. Restriction to a raw word of dimension $b$ produces $2^b$ cells. Remove the $b$ solved coordinates, retaining the exact fiber multiplicity.

A fixed cap is polynomial to try per node. At cap $d$ a simple product of two sparse coefficient arrays costs at most a polynomial times $(\sum_{i\le d}\binom hi)^2$ on $h$ axes, checking overflow **after** cancellation at that gate. A high-degree invariant gate can be retained as an opaque shared name in step 2. The basic tree has at most $2^{\min(n,s)}$ leaves since each split eliminates a dimension and settles a gate. It need not exploit all semantic identities. The lower bound later even grants an oracle for arbitrary exact output degree on any proposed flat.

**Detecting the earlier example.** In the displayed orientation of 31A (6), all trace-free second slots after taking $t=0$ are in the span of $y,b,k$. They include all $y_i$ and the $k$ of $bk$. The right-slot choice leaves $b$ free. With $y,k$ fixed, the first products are affine in $x$, $G=bk\sum z_i$ has degree at most two, and the second bank multiplies by constants. The modular test is fixed. All values have degree at most two on each side. Thus this automatic trial costs at most $m+2$ on $2m+3$ inputs, without knowing a formula for the modular test. On the canonical section (1) simplifies further to
\[
 D=bk\sum y_i+(1+b)[\,|Ty|\equiv0\bmod3\,].
\]
The two disjoint contributions have probabilities $1/8$ and $p_\ell/2$, where $p_\ell=2^{-\ell}\sum_{j\equiv0\bmod3}\binom\ell j$ for a surjective $T$. This recovers $S=3/4-p_\ell$. It also explains why a lower bound for raw frontier width alone misses this count.

### 1.2. Three algebraic exits

**Quadratic leaves.** For $q=xL+Q$ with $L$ affine and both $L,Q$ independent of $x$, summation over $x$ gives $2[L=0]\chi(Q)$. Solve the equation, substitute, and continue. A contradictory constant gives zero. This is quadratic Gaussian elimination (the Dickson count), including singular forms and remaining free variables.

**Nonlinear coordinates.** On an $h$-flat, suppose the required wires are affine in the free variables and $k$ supplied additional bits $y$, whose graph is specified uniquely by $k$ quadratic equations $Q_i=0$. Check such descriptions by forward substitution of the gate definitions, for example naming every nonlinear output and imposing its defining equation. If the final phase $P$ is quadratic in the enlarged variables, use
\[
         2^{-k}\sum_{a\in\mathbb F_2^k}\sum_{x,y}
                         \chi(P+a\cdot Q).
\]
The inner sum is polynomial time. The dense price is $k$. This handles arbitrary cancellation inside each sum. The rank obstruction below concerns this price when all core wires must be affine in the lifted coordinates. Naming only a selected subcomputation can be cheaper.

**Fourier elimination on a compiled program.** For completeness, the following is the simpler 31A §2.1 single-sign algorithm. On $g$ products expand active signs by
$\chi(UV)=\frac12\sum_{a,b}\chi(ab+aU+bV)$.
In reverse order the activity $\lambda_i$ is the readout mask plus the contributions of later operand frequencies. Sum the raw variables first. If the raw character cannot be matched the answer is zero. Otherwise raw operand rank $r$ leaves $k=2g-r$ free frequencies. Keep the quadratic sign from every $ab$ and all constants, with local factors
\[
        f(\lambda,a,b)=
        \begin{cases}1&\lambda=1,\\2[a=b=0]&\lambda=0.\end{cases}
\]
Multiply the result by $2^{h-g}$ for an unnormalized sum on $h$ bits. The one raw equation belongs to the compiled single program. Imposing two separate raw averages would lose the correlation.

With $M$ factors use potential $3k/5+4M/25$. Constant $\lambda$ simplifies directly. If the zero triple is impossible, force $\lambda=1$. At rank at least two branch into the zero triple or $\lambda=1$, dropping at least two or one dimensions. Indeed $2^{-3/5}<.66$ and $(.66+.66^2)^{25}<16$. Rank one with a variable first entry and possible zero triple gives the unary $w(0)=2,w(1)=1$. For five unaries put $y_6=\sum_{i=1}^5 y_i$, $Q=\sum_{i<j\le6}y_i y_j$. At the six possible input weights one checks
\[
 \prod_{i=1}^5 w(y_i)
   =w(1+y_6)(5-3\chi(Q))
            +15[y_1=\cdots=y_5]\chi(y_1)w(y_1).
\]
Three calls consume four factors net. Enumerate the final bounded remainder. For this unary endgame use the cheaper of enumeration and the recurrence, costing at most $\min(k,M\log_2(3)/4)+O(1)$, inside the potential by $3^5<2^8$ and interpolation. The phase is always quadratic after solving affine tests. All weights and counts have polynomial bit length. Including direct evaluation on the raw image gives
\[
           \min(r,34g/25-3r/5)\ \le\ 17g/20.                         \tag{2}
\]

### 1.3. An exact shortcut beyond low degree

Suppose $m$ gates multiply raw forms and another $l$ each have a raw operand. Pin just the $l$ controls, of rank $b\le l$. Substitute their values on both sides, even if they differ between copies. The $m$ raw products are shared up to affine corrections. Further gates can mix both kinds arbitrarily. The resulting XOR has a program of size at most $m+2(s-m-l)$, so (2) gives
\[
                  b+\frac{17}{20}\big(m+2(s-m-l)\big).             \tag{3}
\]
The control collection does not need to be an initial segment. Its first-order saving can persist even when **no** large affine cell has low output degree. Version A below illustrates this. Version B removes this supply of raw controls.


## 2. Count the whole decoder

### 2.1. Which random variable?

[Ben-Sasson and Viola, Theorem 1.1, PDF p. 3](https://eccc.weizmann.ac.il/report/2014/017/download/#page=3) gives projected addresses, polynomially many queries, perfect completeness, small soundness and a 3-CNF on the answers. [Theorem 1.4, PDF p. 4](https://eccc.weizmann.ac.il/report/2014/017/download/#page=4) uses the promise of acceptance one versus at most $1/n^{10}$, with the whole AND of ORs tested. It does not require a general additive approximation algorithm. The unary hierarchy and simulation ingredients are [Williams, Theorems 2.1–2.2, PDF p. 8](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=8).

There are two useful bounded **rejection** bits.

* Directly evaluate the projected queries on one guessed word, and OR all violated clauses.
* For the tagged routed word of 26A §3.3, OR all consistency failures and all original violated clauses at their local tags. Check each actual edge at its seed, retaining the true maps. There is no need to introduce the quadratic penalty auxiliary here. If all these tests pass, the proof at the terminal tag passes the projected decoder on this seed, by induction along each path. Thus on NO the OR has mean at least $1/2$ eventually. On honest YES it has mean zero. Equivalently one can check valid auxiliaries with Boolean local tests.

An absolute error of $1/6$ on either rejection mean suffices at threshold $1/4$. This changes the routed **statistic** while preserving the decision gap. For the earlier additive score itself, $uv-2uz-2vz+3z+zw\ge uvw$, with equality at $z=uv$. A score approximation within $1/6$ works as well, but it need not be a bounded bit. Summing separate errors of magnitude $\epsilon$ can lose $B\epsilon$ for absolute coefficient weight $B$. Nothing here gives free constant error per pair.

On both routes the canonical YES proof can be found one bit at a time by NP feasibility of exponential-size expanded instances, using deterministic exponential time with an NP oracle. On NO take zero. The tagged copies are computed from this word. Recognizable widths and padding of $O(\log m)$ at unary length $m$ suffice as in 26A. Under the eventual circuit upper bound on that canonical word, a uniform deterministic test with fixed savings on all guesses of width $N=m+O(\log m)$ would contradict the unary hierarchy by guessing the description and checking the gap. A test that returns unknown on some guesses would also need a completeness argument guaranteeing a successful YES description. A counterexample on arbitrary words need not occur on such a description.

### 2.2. A deterministic all-clause calculation without the coefficient loss

Let $V(x)$ be the entire $b$-bit violation vector and $R=[V\ne0]$. Write $U$ for the uniform seed. Choose a small-bias multiset $A$ in $b$ coordinates. One concrete construction, also used below, takes $a,c$ uniform in the binary field of size $2^j$ and outputs
\[
       (\langle c,1\rangle,\langle c,a\rangle,\ldots,
                                \langle c,a^{b-1}\rangle)
\]
in a polynomial basis. Each nonzero character has expectation between zero and $(b-1)2^{-j}$ by averaging $c$ and bounding the roots of a nonzero polynomial. Construct the field by enumerating monic polynomials and testing irreducibility by trial division up to half degree, within $O^*(2^{2j})$ time. Take $2^j\ge16\max(1,b)$. The empty vector is immediate. Then
\[
 \left|\mathbb E R-\mathbb E_{a\in A}
              \big(1-\mathbb E_U\chi(a\cdot V(U))\big)\right|\le1/16. \tag{4}
\]
The reason is pointwise equality at zero and an error at most $1/16$ at every nonzero vector. A uniform sign error of $1/16$ in the inner calls gives whole error at most $1/8$. This applies to simultaneous violations with arbitrary dependence. The list size is polynomial. Each call generally involves **many** addresses.

Three implementations follow.

1. If every tested parity is quadratic on a cell, use Dickson directly. An OR of $b$ disjoint quadratic products already has degree $2b$ while these tests remain quadratic. A common $k$-coordinate quadratic lift also works at price $k$ if every tested phase is quadratic in the enlarged coordinates.
2. For degree at most $d\ge1$, use [Viola, Theorem 2, PDF p. 3](https://www.cs.columbia.edu/~viola/papers/d.pdf#page=3). Take the XOR of $d$ independent copies of the construction on $h$ seed coordinates with
\[
        j'=\lceil\log_2\max(2,h)\rceil+2^{d+2}.
\]
The linear bias is at most $\epsilon=2^{-2^{d+2}}$. The resulting sign error is at most $16\epsilon^{1/2^{d-1}}=1/16$. Enumerate the $2dj'$ seed bits deterministically. For intuition, a derivative has degree one lower. Squaring the mean after fixing the earlier summands and averaging two independent last summands reduces to derivatives. On a uniform base the resulting second moment is at most the squared uniform bias plus $\epsilon^2$ by Walsh expansion. For large uniform bias $\mu$, comparison of the mixed product of the generator mean with $\mu$ to $\mu^2$ uses a uniform shift and the same lower-degree estimate, now on the entire generator because adding independent shifts preserves a uniform error bound. If the previous error is $e\ge\epsilon$, splitting at $|\mu|=\sqrt e$ gives error at most $3\sqrt e$. This also proves the stated loose induction constant.
3. Compile a program for each tested parity and try (2). For the original additive score, an exact lift or a certified degree bound on each summand also allows computing the **sum** directly. For example, approximate the individual sign means by the generator with error $1/(8\max(1,B))$, enlarging $j'$ by $O(2^d\log(2+B))$. This last option pays the precision cost. It is distinct from (4).

The degree certificate can be obtained by capped propagation after simplifying the whole test. It is enough to bound every component degree, or to compute cancellations directly. Counting on disjoint affine cells weights their errors by their actual masses. With $u$ independent pins and $d\le(1-\xi)\log_2 N$ for fixed $\xi>0$, the second method costs $u+o(N)$ including capped propagation when it succeeds. This would work at $s=1.05N$ even with polynomially many projected copies if, for example, $u\le .98N$ uniformly. The product count alone gives no such guarantee. Compiling $b$ queries independently can already cost $bs$ before decoding. There is no basis for charging a single evaluation of $C$ in such a call.

### 2.3. A converse test for the bounded formulation

The class of whole projected decoders includes a single equality, implemented by the two clauses forbidding the two disagreements. Their violation bits are disjoint and sum over the binary field to $D$. Thus a common component degree bound implies the same bound on $D$. The masks in (4) that select both violations have positive weight bounded below by $(1-3/16)/4$, by two-bit inversion. They cannot all be skipped under the stated uniform guarantee.

Even the promise version contains a sparse-error detection problem for general projected equality lists. Suppose the disagreement set has density $p\ge1/\mathrm{poly}(n)$ or is empty. For a multiset of shifts of bias $\rho$ let $W(x)$ be the fraction hitting the disagreement set from $x$. Parseval gives
\[
     \mathbb E W=p,\qquad \operatorname{Var} W\le\rho^2p(1-p).
\]
Drawing a uniform seed and requiring **all** shifted equalities to hold has acceptance $\Pr[W=0]\le\rho^2(1-p)/p$ for $p>0$. With a known inverse-polynomial lower bound on $p$, choose inverse-polynomial $\rho$ to make this at most $n^{-10}$. On the empty set acceptance is one. Each constant shift just complements projected wires. This applies directly to a designated toggle and the remaining seed bits. It establishes a zero-versus-rare gap reduction, without claiming arbitrary numerical inverse-polynomial approximation from a decision oracle.

The example in §3 fails the degree tests on a valid projected equality instance. Its mean need not satisfy the extreme promise of Theorem 1.4. The distinction matters for a lower bound on what that theorem might achieve.


## 3. A hostile family at the exact ratio

### 3.1. Statement and construction

Take all sufficiently large multiples $N$ of 100. Put $n=N-1$, $s=101N/100$, $m=N/2$. There is a constant $c>0$ and $r=\lfloor c\sqrt n\rfloor$ such that for either version below, simultaneously on **every** affine $h$-flat in the section, $h\ge r$,

* $\deg D>2\lceil\log_2 N\rceil$,
* for **every** binary quadratic $Q$, including constants,
\[
               7/32-o(1)\ \le\ \Pr[D\ne Q]\ \le\ 25/32+o(1),         \tag{5}
\]
* the side-zero core trace has rank at least $h$ modulo affine functions on the flat.

The estimates are uniform. The unconditioned disagreement tends to $7/32$. The second conclusion also applies to affine pieces in the full domain of dimension $\ge r+1$, by projection along the toggle and a section when needed. In particular the threshold in the question, codimension at most $.99N$, is covered. For degree, restriction to an injective section of the projection gives the same conclusion. These are single-direction results. Simultaneous hardness for all shifts would have quite different quantifiers.

**Core.** All raw forms below are independent uniform affine forms of $x$ unless specified. Set
\[
 \begin{split}
 K&=4\lceil\log_2 N\rceil,\quad J=\lfloor N/(5000K)\rfloor,\quad
 M=\lfloor N/50000\rfloor,\quad L=s-6M-4-JK,\\
 z_i&=(U_i+t)V_i\quad(1\le i\le m),\\
 G&=(R+t)(T+\textstyle\sum_i z_i).
 \end{split}
\]
Make $\ell=L-m-1$ more products $w_i$. Each second slot contains $G$ with coefficient one, independent fair coefficients on **all** earlier $z,w$, and a fresh raw form plus a fair multiple of $t$. For the first $q$ products the first slot has a fresh raw form, a fair $t$ coefficient and independent fair coefficients on all earlier products including $G$. For the rest use just $A_i+t$ with a fresh raw form. Take
\[
 q_A=\lfloor .022N\rfloor,\qquad
 q_B=\ell-\lceil .001N\rceil .
\]
Call the last $\lceil .001N\rceil$ raw-first rows the tail. All random choices of coefficients are independent unless stipulated. The list $H$ consists of one and the $L$ core products $z,G,w$. Only this list, without raw coordinates, is used for random masks in the readout.

**Readout.** Form three bits $F_i$, each an XOR of $M$ independent products of three independent uniform masks of $H$. Let $P$ be the XOR of $J$ independent products, each of $K+1$ independent uniform masks of $H$. Output
\[
         C=\sum_i z_i+t\sum_i V_i + F_1 F_2 F_3+tP .                \tag{6}
\]
All masks are independent across the indicated uses. The first two summands together equal $\sum U_i V_i$ on both sides. The price after the core is $1+6M+2+JK+1$, giving exactly $s$. The offset on the derivative due to the sparse term is $P(1,x)$.

Require the $2m$ first-bank raw rows on $(t,x)$ to have rank $N$, the $V$ rows rank $m$, and the raw rows of the $w$ bank rank $N$. These tests cost at most a constant factor in failure probabilities. For the first, the $t$ column is nonzero and the remaining random columns must complete it to a basis, an event of probability bounded below by $\prod_{i\ge1}(1-2^{-i})>0$. The $V$ rows are then independent. The second bank has a nonzero $t$ column and linearly many extra rows. Its remaining columns have full complementary rank with probability tending to one. Both injections are through the **actual operand rows**, before any addition of gate values. No bit was added just to a readout.

We may also require every core product to occur directly in a mask of the three main readouts. The failure probability is at most $L2^{-9M}$. The trace DAG has a mandatory gap just before $G$ in any topological order. Every $z$ has occurred and every $w$ is pending. Each side of this gap separately has injective raw projection on every affine cell, in every basis. The raw parity-check syndrome distinguishes all points there. Equal syndromes would splice the past of one point and future of another to a valid raw word, contradicting the two injections. This gives $2^h$ nonnegative states in an $h$-cell, and the same obstruction to the explicit pinned prefix table through the gap or the raw suffix table before it, exactly as in 31A §3.3. At every cut one whole bank lies on one side. This argument only uses the old representation as a test of the new construction.

The cone is also semantic. The $z$ changes are the independent $V_i$. For a two-mask $w$ choose $m+1$ affinely independent points on which the $V$ values are affinely independent. Its first operand differences there are uniform bits by the fresh $z$ mask and toggle coefficient. Holding both differences fixed, the fresh raw second operand supplies independent fair values at these points. Wherever the first difference is one the output change is fair. Thus the probability the difference is constant is at most $2(3/4)^{m+1}$. For the remaining $w$ the first change is one everywhere, giving the stronger bound $2^{-m}$. Union over the rows. The obligatory $G$ also has nonconstant change with high probability, since its change contains the independent raw $T$ additively. These facts concern nonconstant functions, not changes on every input. The random old coefficients give quadratically many edges with high probability by elementary variance bounds.

### 3.2. A rank estimate and three applications

On an $h$-flat use raw slopes in $h$ variables. Project functions modulo a fixed space $W$ containing affine functions. For independent uniform slopes $a,b$, if $\dim W\le D$, then
\[
              \Pr[ab\in W]\le 2^{-h+O(\sqrt D+1)}.                  \tag{7}
\]
Indeed use degree-two parts, in which multiplication gives $a\wedge b$. If $j$ independent $a$ each admitted a $j$-space of $b$ hitting the target space, change basis to make these $a$ the first $j$ vectors. Their images together span at least $j(j-1)-\binom j2$ dimensions, losing a square per row and at most one overlap per earlier row. Choose $j$ just large enough to contradict $D$. The exceptional $a$ therefore lie in dimension $<j$, and each remaining $a$ admits fewer than $2^j$ choices. The same proof with the second slope in a prescribed $k$-space gives $2^{-k+O(\sqrt D+1)}$, by applying the argument to the exceptional second slopes and then counting first slopes.

We use two extensions. On a list of points instead of the whole flat, add the nullity of degree-at-most-two evaluation to $D$. Also, for a bilinear map of two independent uniform masks, arbitrary affine terms in both masks cannot increase its probability of hitting zero above the unperturbed probability. Expand the zero indicator in characters. For each scalar bilinear form of rank $j$ the mean sign is $2^{-j}$, and the absolute mean after affine perturbation is at most $2^{-j}$ by averaging the second variable. In particular raw slopes plus fixed old-wire contributions obey (7), even if the latter functions have high degree.

**One trace.** On an $h$-flat while the side-zero trace rank modulo affine is below $h$, the previous span with affine functions has dimension at most $2h$. Each failure to increase it costs $2^{-h+O(\sqrt h)}$ by (7), conditioning on old masks. There are at most $2^{(h+1)(n-h)+O(1)}$ affine flats by counting ordered bases and dividing by the number per flat. Failure needs at least $L-h$ missed increments. Union over locations and flats has log bound
\[
       (h+1)(n-h)+O(1)+L-(h-O(\sqrt h))(L-h)<-\Omega(nh)
\]
for $h\ge r$, since $L/N\to1.00968$. This proves the rank property. If $k$ auxiliary bits suffice to express these wires affinely, their restricted functions span at most $k$ dimensions modulo affine, irrespective of how the auxiliary bits are found. In particular $k\ge h$.

**Both traces in B.** Count the first $m$ products on side zero and the first $q_B$ products of the second bank on both sides. A failed first-bank increment costs $2^{-h+O(\sqrt n)}$. At a second-bank pair take $W$ to include both earlier traces and all affine functions. Each individual failure has this bound as well. To test a failure of the sum of the two new products, hold everything fixed except the raw slope of the first operand and the second operand's $z$ coefficients. In (1) the mixed bilinear part in these two random vectors is the product of that raw slope with a uniform combination of $V_i$, modulo affine. The latter slopes have rank $k\ge h-(n-m)$. All other terms are affine in the two random vectors jointly. Hence a loss of at least one of the two increments costs at most $2^{-(h-n/2)+O(\sqrt n)}$ by (7) and a three-way union. Losing two requires an individual failure, costing at most $2^{-h+O(\sqrt n)}$. These are conditional bounds given the past.

For $x=h/n\ge .92$, dropping to $20h/17$ or less requires losses at least $(1.5-20x/17)n-O(1)$ since $m+2q_B>1.5n$ eventually. The cost per lost rank is at least $(x-.5)n-O(\sqrt n)$ in negative log. This beats the flat count since
\[
       (1.5-20x/17)(x-.5)>x(1-x)\qquad(.92\le x\le1).
\]
The difference is concave and positive at both ends. The $2^{O(n)}$ choices of loss locations are harmless. This also shows why a large formal duplication bill is not the only issue. Any $g$-gate program recovering those traces as affine readouts requires $g>20h/17$. With raw rank at most $h$, the decreasing line of (2) then exceeds $h$. A program computing just $D$ is free to discard wire information.

**Escape on dense sets.** We next need a property of the columns $H_\nu(x)=H(\nu,x)$ for each side of an $r$-flat. Say columns escape at $(B,a)$ if every linear subspace of dimension at most $B$ has probability at most $2^{-a}$. We prove this for $H_0,H_1,H_0+H_1$ simultaneously with $B=\Omega(n)$ and $a=\Omega(r)$. The use of $r=c\sqrt n$ avoids a multiscale construction.

On a set of mass $>2^{-\delta r}$ in the flat the nullity of quadratic evaluation is $O(\delta r^2+r)$. Order squarefree monomials by degree then lexicographically. The leading sets of vanishing polynomials form an up-set, since multiplication by a missing variable preserves the enlarged leading set. The complementary down-set has size equal to the number of points, by elimination and surjectivity of evaluation. A matching of $j$ forbidden quadratic sets leaves at most $2^r(3/4)^j$ allowed sets. Thus $j\le\delta r/\log_2(4/3)$. Endpoints of a maximal matching cover all forbidden quadratic sets. Add the possible $r+1$ lower pivots. Select at most $1+r+\binom r2$ points preserving this evaluation rank.

Before the tail there are at least $1.008n$ core gates for large $N$. Apply (7) on the selected list with raw affine coordinates adjoined until the span dimension exceeds $B_0=\lfloor\kappa r^2\rfloor$. A failure costs at most $2^{-(1-\theta)r}$ for large $n$, choosing $\theta$ with $(1-\theta)1.008>1$, then $\delta,\kappa$ sufficiently small. This uses uniform independent fresh raw slopes separately on each fixed side. Union over the two sides, flats, selected lists and locations has log bound
\[
         (r+1)n+O(r^3)+O(n)-(1-\theta)r(1.008n-B_0).
\]
Choose $c$ sufficiently small **after** $\theta,\delta,\kappa$ so this is $-\Omega(nr)$. Removing affine coordinates loses at most $r+1$. Thus every such dense subset has pre-tail column rank at least $B_0/2$ on each side.

For the difference columns, suppose some such subset ends with rank at most $u=\lfloor B_0/32\rfloor$. Choose $T_0=\lfloor B_0/3\rfloor$ points of it with independent side-zero pre-tail columns. Their pre-tail differences already have rank at most $u$. In each tail row the first operand changes by one. The random second-operand coefficients on pre-tail products, except $G$, give a side-zero evaluation vector of rank at least $T_0-2$ before conditioning. Conditioning on the second-operand differences loses at most $u$. By (1) the varying vector enters the new difference with coefficient one. Given all previous rows, staying in the current span of dimension at most $u$ costs at most $2^{2+2u-T_0}$. The whole tail costs $2^{-\Omega(n^2)}$, beating $2^{O(nr)}$ choices of flats and lists. This proves the asserted escape, reducing $B$ to $u$ and $a$ to $\delta r$ up to rounding.


### 3.3. From the columns to a biased difference far from every quadratic

Here are the moment details, specialized to two points per sample from 27A §3.5. Large rank of a list on its own does not imply a small correlation.

**A sampling fact.** If a distribution escapes at $(B,a)$, all but a $2^{-\Omega(B)}$ fraction of uniform masks have absolute sign bias at most a fixed $\tau>0$ as soon as $2^{-a}<\tau/8$. Draw $B$ samples successively outside the preceding span. For a biased mask orient its sign to positive bias. Each conditional mean then exceeds $\tau/2$, since the excluded mass changes a mean by at most twice its mass. The probability of an empirical mean above $\tau/4$ is at least $1/2$ for large $B$ by subtracting conditional means and using variance at most $B$ for the sum of the martingale differences. For a uniform mask given the independent columns the signs are independent fair signs, with either tail exponentially small by the elementary exponential moment bound $(\cosh u)^B\le\exp(Bu^2/2)$. Comparing the probabilities proves the assertion. Conditioning on a set of mass $p$ changes the escape mass bound to $2^{-a}/p$.

**A return estimate.** Let $b_0=\lfloor B/4\rfloor$ and let $Y_i$ be $b_0$ independent draws of one of the escaping columns. For fixed symmetric $P_0$,
\[
 \Pr\left[\operatorname{rank}\left(P_0+\sum_iY_iY_i^T\right)<b_0/2\right]
                  \le 2^{b_0-a b_0/4}.                              \tag{8}
\]
Initial rank greater than $2b_0$ makes this impossible. Otherwise a column outside the initial column space plus previous draws increases rank by one, by symmetry and a basis change. Each remaining draw can lower rank by at most one. The exposed space has dimension at most $3b_0$. At least $b_0/4$ exceptional draws are needed. Union over positions gives (8).

**Two evaluations of the same mask products.** Fix a flat and a nonempty subset of sides, of size $p=1$ or 2. Write $Y_j(x)$ for the corresponding $H$ columns. Every nonempty sum over the $p$ positions escapes. Let $f$ be one random $F_i$ from (6). For any fixed sign $g(x)$ independent of its masks, set
\[
     Z=\mathbb E_x g(x)\chi\left(\sum_{j=1}^p f(Y_j(x))\right),
\]
where $f$ acts on the vector of wire values. For even $T_1$ independent samples of $x$ with columns $Y_{ij}$, expanding the moment gives
\[
 \mathbb E Z^{T_1}\le \mathbb E_{\rm samples}\beta^M,\quad
 W(u)=\sum_{i,j}(u\cdot Y_{ij})Y_{ij}Y_{ij}^T,\quad
 \beta=\mathbb E_u 2^{-\operatorname{rank}W(u)}.
\]
Indeed after fixing one mask of a triple, averaging the other two gives a bilinear character mean. The factors from $g$ can be dropped since this conditional mean is nonnegative.

Choose a constant $K_0$ so that $K_0 M>12n$ eventually. When $\beta>2^{-K_0r}$ at least a fraction $2^{-K_0r-1}$ of masks have rank at most $K_0r+1$. Call these masks good. Choose a fixed integer $l_0$ so large that $l_0 a b_0/4>14nr$. Take
$\zeta=(2^{-p-1})^{l_0}$, $\xi=\zeta 2^{-2p-8}$,
and $T_1$ the next even integer above $K_1 n$, with $K_1$ sufficiently large.

Except with probability at most $2^{-10nr}$ no subspace of dimension $\le B$ captures at least $\xi T_1$ of the sample sums for any nonempty pattern. Such a collection would be generated by at most $B$ of those sums. Union over generators and captured indices costs at most
$2^{p+2T_1-a(\xi T_1-B)}$.
Choose $K_1$ also with $\zeta T_1\ge b_0$. On the remaining samples every cell of at least $\zeta T_1$ indices escapes for each pattern under its empirical law, with mass bound $\xi/\zeta$. The sampling fact with $\tau=2^{-p-1}$ applies to **each** such cell.

Choose $l_0$ good masks in succession. At each step use the cells cut out by all preceding mask values on all positions. Only constantly many cells and patterns occur. Their exceptional mask fractions are $2^{-\Omega(n)}$, smaller than the good fraction. By binary Fourier inversion every $p$-bit pattern of the new mask then takes at least a fraction $2^{-p-1}$ in every current cell. Thus all final cells have size at least $\zeta T_1$.

For each mask select a group of $b_0$ sample indices on which the entire mask-by-position table has only a single one, at this mask and the first position. These groups are disjoint. Union over masks and choices of groups costs $2^{O(n)}$. For each fixed choice expose the samples **outside** the groups only. On the specified event each good matrix equals a fixed exterior matrix plus the sum of first-column outer products in its own group. Drop the pattern constraints after this implication. The resulting necessary rank tests are on independent unconditioned groups. Apply (8) to each, since $K_0r+1<b_0/2$. The bound is $2^{l_0(b_0-a b_0/4)}$ before the union. Thus the large-$\beta$ event has probability at most $2^{-9nr}$ eventually. The other contribution is at most $2^{-K_0rM}$. Markov at $|Z|=2^{-nr/T_1}$ now beats a union over $2^{(r+1)n+O(r^2)}$ flat and quadratic choices.

**Apply the estimate.** In each nonempty character of the six values $(F_i(H_\nu))_{i,\nu}$, select one involved $i$ and condition on all other independent readouts and the sparse term. Absorb the remaining phase, $P(1,x)$ and any quadratic on the flat into $g$. All these characters with that correction have means $2^{-\Omega(r)}$ in absolute value, uniformly. The sign of the XOR of the two three-bit conjunctions has constant Walsh coefficient $(1-2/8)^2=9/16$. Expanding its other 63 coefficients gives, for every quadratic $Q$,
\[
     \mathbb E\chi(D+Q)
             =\frac9{16}\mathbb E\chi(P(1,x)+Q)+2^{-\Omega(r)}O(1).
\]
This proves (5). On the whole cube $\Pr[P(1,x)=1]=o(1)$ with high probability, since its expected weight is at most $J2^{-K-1}$, by the constant coordinate of $H$. Partitioning into $r$-flats gives the asserted full mean. The argument does not require $P$ to be rare on **each** flat.

### 3.4. A sparse change that also kills exact logarithmic degree

The last step concerns degree of the difference itself, without any test of individual wires. Fix the three main readouts first. On a given $r$-flat, in one sparse product expose only its first $K$ masks on $H_1$. At each step ask that between $2/5$ and $3/5$ of the surviving points remain. As long as all previous steps passed, the surviving mass is at least $(2/5)^K=2^{-O(\log N)}$. The sampling fact, with escape from §3.2, shows failure probability at most $K2^{-\Omega(n)}$ per product. A successful support has mass at most
\[
                  (3/5)^K<2^{-2\lceil\log_2 N\rceil}
\]
and its columns span more than $B$ dimensions. The last mask therefore gives a uniform linear space of functions of dimension greater than $B$, supported there.

Every nonzero polynomial of degree $\le d$ has weight fraction at least $2^{-d}$, by taking a nonzero derivative of maximal order or restricting to the variables of a highest monomial. Thus this space embeds injectively modulo degree $\le2\lceil\log_2 N\rceil$. If at least one product passed, fix all other last masks and use it to bound the probability of hitting any prescribed low-degree coset by $2^{-B}$.

For the simultaneous assertion one needs more than this last bound. In fact, expose the supports in succession and require **disjoint private parts**. At each step take the complement of the preceding **accepted** supports in the flat. Its mass is at least $1-J(3/5)^K=1-o(1)$. Require the balance test both there and on the full flat. The same failure bound applies conditionally. For each accepted support, the columns on its part outside the earlier accepted supports have rank greater than $B$. Hence the sum of the spaces of final-mask choices has dimension at least $B$ per accepted support, by restriction outside the preceding union. To pass this rank to the quotient we need a bound on the **union** weight. Use the sharper balance interval $[.49,.51]$ in these tests. It is valid by the same sampling fact with $\tau=.02$. Now
\[
                    J(.51)^K<2^{-2\lceil\log_2 N\rceil}
\]
eventually, since $.51^4<1/8$ and $J\le N$. Their entire sum space embeds. With probability $1-2^{-\Omega(nJ)}$ at least $J/2$ supports pass, by a union over failed positions. Condition on all support masks and the other final masks. The probability of low degree is then at most $2^{-BJ/2}$. Since $nJ=\Omega(n^2/\log n)$ this pays for all flats. The two orders of conditioning in §§3.3 and 3.4 are for separate failure bounds, combined by a union bound.

For any larger flat restrict to an $r$-subflat for the degree bound, or partition into such flats for (5). This explains why the simple one-gate embedding $C=tG(x)$ of the exact-degree obstruction of 21A and Track 105 is only a starting point. It has $D=G$, whereas choosing the shift outside the support of $G$ in an unmodified program gives zero. The one-gate embedding by itself leaves the single-output counter available and gives no approximation obstruction. The argument above uses the same shift throughout and does not assume an all-directions theorem.


### 3.5. Literal difference traces and a deeper shortcut

In A fix distinct $x,x'$ in the section and test equality of all core difference words. The first bank costs $2^{-m}$ in probability before conditioning on full raw rank, since the changes are $V_i$. Ignore the possible further loss at $G$. Given colliding difference pasts the two operand changes are identical at the two points. At a two-mask row the two fresh toggle coefficients make the changes independent fair bits. With probability $1/4$ both vanish, otherwise (1) and the fresh raw values make equality cost $1/2$. This gives $5/8$. Every raw-first row costs $1/2$ since its first change is one. Thus collision probability is at most
\[
             2^{-(L-1)}(5/4)^{q_A}=2^{-n-\Omega(n)}.
\]
Indeed $(5/4)^3<2$ and $(L-1-n)/N$ tends to $.00968>.022/3$. The expected fraction of points having another input with the same word is exponentially small by union over the other input. Conditioning on the raw tests is harmless. Outside an exponentially small fraction every word has just one preimage. The full difference trace only refines this partition. It is invariant under choice of shift representative. A literal list of $2^{n-\Omega(n)}$ words has vanishing mass. Even the disagreement probability itself exceeds $1/6$, and the sign mean exceeds $1/3$.

Nevertheless take $l=\ell-q_A$ in (3). With $m/N=1/2$ and $l/N\to .48768$, the upper exponent divided by $N$ tends to
\[
           .48768+\frac{17}{20}(.5+2(.02232))=.950624<.96 .
\]
This uses a common nonlinear first bank **after** pinning the later raw controls. It need not produce a single large quadratic piece. For B the corresponding $l/N$ tends to $.001$, so this particular certificate fails. The dense rows in B can be required to have no raw operand even after a swap or summing the operand pair, with high probability by union over their independent earlier masks. This last syntactic observation is supplementary to the semantic two-trace bound. We do not assert the literal difference-word bound for B.

### 3.6. Individual Fourier coefficients on either version

For the normalized spectrum of the sign $f$ of $C$,
\[
            S=\sum_\omega \chi(\omega\cdot e_1)\widehat f(\omega)^2.
\]
Both versions can be chosen so that any $2^{n-\Omega(n)}$ coefficients carry $o(1)$ squared mass. Here are details since an ordinary fourth moment of the **entire** sign can be dominated by a tiny exceptional part.

First use independent slots in place of the $2L$ raw operand offsets of the core, retaining the old-product wiring. A character on the trace has a unique path for each slot frequency in the expansion of §1.2. At an inactive gate only zero is allowed. At an active gate the four options have equal squared weight $1/4$. The magnitude is $2^{-j}$ for $j$ active gates. For a uniform trace readout, under this squared-weight law the number $j$ has the binomial distribution with parameters $L,1/2$. In reverse order each fresh readout bit randomizes that activity after the later choices. This argument holds for every fixed old wiring.

Ignore the sparse term temporarily. On each fixed side factor off the raw affine sign from $t\sum V_i$, which just shifts frequencies. The rest is the first-bank character times a Boolean sign on $p=9M$ masks of the core. Expand this latter sign in its $p$ formal input characters. Its coefficients have squared sum one and absolute sum at most $2^{p/2}$. The constant term times the first-bank character, after raw substitution, has tiny mass on each short list. Indeed its quadratic $\sum U_iV_i$ up to affine corrections has polar rank $n-1$, the restriction of a nonsingular alternating form on $2m$ axes to a hyperplane. Squaring a normalized Walsh coefficient and averaging the derivative over the shift bounds its square by $2^{-(n-1)}$.

For every nonempty mask term the resulting readout is uniform on core coordinates, including the fixed first-bank translation. In each such term call paths with $j<(n+p)/2$ exceptional. Their expected squared mass is exponentially small since $L-(n+p)=\Omega(n)$, by the elementary binomial tail bound. Independent fair mask constants make cross terms between different formal characters vanish in expectation, including in the sum of exceptional parts. Consequently the combined exceptional part has exponentially small expected squared norm. The remaining slot function $g$ has
\[
                   \max_\xi|\widehat g(\xi)|\le 2^{-n/2}.
\]
Here the factor $2^{p/2}$ was paid before projection. Let $f_*$ be the **whole** independent-slot sign including the constant term, with the raw affine shift still removed. Its pointwise square is one.

**Mixed moment.** For independent uniform affine substitution $y=Ax+c$ from $n$ variables into the slot cube write primes for pullbacks. Conditional on the wiring and readout masks, this is the actual raw law on either fixed side before the full-rank requirements. The exceptional norm is preserved in expectation. For the good part,
\[
  \mathbb E_{A,c}\sum_\xi \widehat {g'}(\xi)^2\widehat {f_*'}(\xi)^2
               \le 2^{-n}+(3\cdot 2^{-n}+2^{-2n})\|g\|_2^2 .       \tag{9}
\]
To see this expand four slot frequencies. Averaging $c$ forces zero sum. The four equal terms contribute at most $2^{-n}$ by the good coefficient bound. The two-pair terms need one projected equality and have total unprojected weight at most $3\|g\|_2^2$ by Cauchy–Schwarz. Four distinct frequencies with zero sum require two independent projected equalities. Group terms before bounding the signed four-distinct contribution. Write $u_i,v_i$ for the two lists of coefficients.

Let $D_0=\sum u_i^2v_i^2$, $B_0=\|g\|_2^2+2\langle g,f_*\rangle^2-3D_0$ be the diagonal and exact two-pair totals. With $\lambda=2^{-n}$ the exact expectation is
\[
 (1-\lambda^2)D_0+(\lambda-\lambda^2)B_0+\lambda^2\|g\|_2^2.
\]
Both coefficients here are nonnegative, and the **upper** bound $B_0\le3\|g\|_2^2$ proves (9) without a lower bound on $B_0$. The mixed choice is important since no fourth norm estimate on the truncated primal function was assumed.

The expected $\|g\|_2^2$ is bounded by a constant by decomposition and the exceptional norm estimate. Markov lets the mixed sum be $\le 2^{-n+o(n)}$ with high probability on both sides, for instance with slack $\sqrt n$ in the exponent. On any list $I$ of size $2^{n-\Omega(n)}$,
\[
 \sum_{i\in I}|\widehat {g'}(i)\widehat {f_*'}(i)|
    \le\left(|I|\sum_i\widehat {g'}(i)^2\widehat {f_*'}(i)^2\right)^{1/2}=o(1).
\]
The first-bank and exceptional parts contribute $o(1)$ by Cauchy–Schwarz. Adding back the sparse correction costs $o(1)$ in $L^2$ on the whole section. These conclusions survive conditioning on raw ranks. Two section spectra combine by a two-point Walsh transform, and invertible changes of basis permute coefficients. Even restricting to an affine transversal uses only the two section signs times two affine indicators, which translates any short list into constantly many such lists. This proves the mass assertion and defeats individual-square truncation at the two error scales above. It leaves open symbolic summation of groups and arbitrary fitted real dictionaries on earlier wires.


### 3.7. A stronger approximation obstruction and the exponent

The proof of (5) gives more than a binary prediction bound. On each tested $r$-flat put
\[
             p=7/32,\qquad \rho(x)=p+(1-2p)P(1,x).
\]
For every quadratic phase the correlation with $D-\rho$ is at most $2^{-\Omega(r)}$. In particular if $0\le A\le1$ is a real linear combination of quadratic signs with coefficient absolute sum at most $2^{o(r)}$, then
\[
 \mathbb E |D-A|
   =\mathbb E[D+(1-2D)A]
   =\mathbb E[\rho+(1-2\rho)A]+o(1)\ge p-o(1).
\]
For bounded pointwise sandwiches $0\le A_-\le D\le A_+\le1$ in this class, $A_-(1-D)$ and $(1-A_+)D$ vanish. Replacing $D$ by $\rho$ in these two averages forces $\mathbb E A_-=o(1)$ and $\mathbb E A_+=1-o(1)$ since both $\rho$ and $1-\rho$ are at least $p$. Such sandwiches cannot certify the **mean** within $1/6$ by taking their midpoint.

The argument applies on larger flats by averaging subflats. It allows arbitrary bounded lookups on $o(r)$ quadratic bits, by Walsh expansion of the lookup and Cauchy–Schwarz. It also covers bounded real polynomials of degree $o(r)$ in any chosen independent affine coordinates on the cell. Freeze all but $r$ of those coordinates. The restricted Walsh support has size $\sum_{i\le o(r)}\binom ri=2^{o(r)}$, and its squared coefficients sum to at most one. A pointwise probabilistic mixture of the permitted bounded predictors has the same lower bound on average error by linearity for a Boolean target.

Consequently an adaptive partition with prediction error at most $1/6$ can leave at most a fraction $(1/6)/(7/32-o(1))=16/21+o(1)$ of the inputs in cells of dimension $\ge r$. All others have size at most $2^{r-1}$. This proves the $2^{n-O(\sqrt n)}$ lower bound even with free predictor choice. For exact degree leaves even one such large cell is impossible. For a mix of exact low-degree leaves and all-wire quadratic lifts, charge $2^k$ for a lift. On a large cell this is at least $2^h$, and on a small one its cost is at least one. Summing over cells gives the same leading lower bound. Enumeration supplies the reverse upper bound. This is the sharp leading minimax for these prices, including arbitrary adaptive parity branching and arbitrary changes of section, with the trace-rank prices stated on the canonical section. In an arbitrary affine section restrict further to the larger nonempty fixed-$t$ slice, losing at most one dimension. The one-trace proof holds for either side by union, and both sides occur in the two-trace version. For the lift price this costs at most a factor two, with cells at the threshold counted as small if needed.

There is also a degree obstruction on a **promise** instance. Apply §2.3 to the equality on (6), using sufficiently small inverse-polynomial bias. Acceptance is at most $n^{-10}$. On every large flat at least one violation component still has degree above the cap, since each translated pair of violations sums to a translate of $D$. The map from parity masks to functions modulo the degree cap has positive rank. Its kernel is contained in a proper hyperplane, so at least $(1-1/16)/2$ of the outer masks in (4) miss that kernel. Thus a common partition feeding all tests, even allowing that many potential failures to be detected, cannot uniformly justify the low-degree calculation on large cells. This concerns the certificate. A verifier on this particular instance could simply find a violating seed and reject. There is no promise-problem time lower bound here.

**Deterministic specification.** For example take the test threshold $\lceil\sqrt n\rceil$, enlarging the proved $r$. Enumerate descriptions of the indicated form lexicographically, checking the raw ranks, mask coverage of the core, nonconstant core differences, at least $N^2/100$ old edges, the flat rank inequalities for both individual traces, the degree inequality and (5) with tolerance $1/\lfloor\log_2 N\rfloor$. Require full disagreement within the same tolerance of $7/32$. In A bound the fraction of points sharing their difference word by this tolerance. In B include the two-trace rank test and exclude raw combinations at the two-mask rows. Bound the largest $2^{n-\lceil n^{3/4}\rceil}$ squared coefficients in sum by the tolerance on each section. These finite tests suffice for the stated fixed-fraction truncation consequences. The exponential moment slack, the sparse expected weight bound and (9) with slack $\sqrt n$ show success for all sufficiently large indicated widths. Use a zero output on finite failures. To retain the full $2^{o(\sqrt n)}$ range, minimize the maximum absolute correlation of $D-\rho$ with a quadratic sign over the tested threshold flats subject to the other tests, breaking ties lexicographically. The proof gives $2^{-\Omega(\sqrt n)}$ for this minimum by restriction to the smaller flats. Finite searches here may take $2^{O(N^2)}$ time. They are for specifying the adversary only.

## 4. What remains of paired counting

The exact tree and the whole-decoder calculator are complementary. In the first, high degree can be harmless when the derivative has a short compiled description after pinning controls. In the second, constant global error is sufficient, but the test functions can be sums of many violations. The two versions separate these costs.

* The new partition obstruction applies at $1.01N$ and hence inside the larger class with budget $1.05N$. It includes approximate pointwise prediction and the specified bounded sandwiches. The explicit control-and-dual algorithm solves A anyway. In B, any compilation preserving both core traces followed by the **price** (2) still costs at least $h$ on cells of dimension at least $.92n$. When restricting an arbitrary transversal to a fixed-toggle slice one can use the corresponding one-bit slack in this threshold.
* No lower bound here covers all combinations of deep restrictions and dual summation, contraction without listing every lift frequency, or recompiling only the final scalar. In particular (6) itself has a known asymptotic mean, and identity as a member of an efficiently recognized good family was never required. The examples cannot disprove fast deterministic CAPP.
* A concrete unresolved case is to contract the two evaluations **after discarding most of both traces**, on dense two-mask rows, or to certify only the final Boolean OR on all relevant YES descriptions. The all-wire rank cost and the scalar leaf cost are different restrictions. The history dispatch in 26A §3.3 also lies outside the partition lower bound.

With direct enumeration and that inherited general algorithm, the available unconditional upper exponent here for a nonzero translation is
$\min(N-1,999699348429\,s/10^{12})$ up to polynomial factors, further reduced on instances passing the new tests. At $s=1.01N$ the displayed minimum is $N-1$ for large $N$. This is an upper guarantee for unrestricted paired counting. Its optimality for unrestricted algorithms is unknown. No new non-natural-proofs exclusion past $1.01N$ follows.


## 5. Reproduction and scope of the finite audit

Run from this worktree's root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_32a_algebraic_linearization_paired_counting_past_1p01n/probe_seam32a.py)
~~~

The deterministic standard-library script uses integers and fractions. It requires assertions, the stated warning and bytecode settings, affinity, niceness and address-space cap. The final command exited zero with empty standard error.

* **Exact algorithms.** On 240 programs, 229 differences vary and 139 have degree above two. Exhaustive section sums agree with hash-consed pair compilation and the adaptive algorithm both with and without early dual dispatch. The combined runs have 1,190 active splits, 319 invariant splits and 79 early dual calls. Forced dual runs include both single and compiled programs, 18 further control-and-sharing tests, 13,057 rank splits in total and a constructed five-unary recursion. Separate tests cover 352 quadratic sums through ten variables and 30 quadratic graph lifts. The four-variable monomial at the active gate refutes the one-operand rule. On 31A the actual modular circuit and the formula agree at $(m,\ell)=(4,4),(6,5),(6,6)$. The automatic right-slot rank at $(198,4)$ is 199.
* **Whole decoder.** A cubic example has rejection $29/64$. An intentionally small generator gives $233849/524288$. The test also checks the guaranteed parameters, including a field of size $2^{35}$ by counting roots via the degree of $\gcd(f,X^{2^{35}}-X)$ with repeated squaring and inverting the character distribution. The much smaller field calculations are compared with direct multiset enumeration. On disjoint quadratic products the exact rejection is $37/64$ and the small outer test gives $35/64$ although the OR has degree six. On another actual pair the shift list hits every seed, and the mass of masks above degree two for the original two violations is $47/64$.
* **Adversaries.** Twenty-four eight-input analogues include both dense and raw-first second-bank rows, nonempty sparse terms and nonconstant output differences. Both banks separately distinguish all 256 inputs, with no appended identity bits. In one example per version all 10,668 affine five-flats of the seven-dimensional section were examined. Across the two examples 85 of 21,336 restrictions **do** have degree at most two. All pass the side-zero rank test. These small analogues do not have the asymptotic degree property. Additional checks include 64 trilinear moment identities, overlapping sparse supports, the mixed fourth moment over all 4,096 affine maps from two to four bits, and the active-count binomial law through five independent-slot products.
* **Larger finite wiring.** At $(N,s)=(1600,1616)$ the two banks are checked by exact full row-span ranks on both the original domain and the section. Here $L=1603,M=J=1,K=3$, with 35 or 800 two-mask rows. These are scaled tests of the wiring, not the asymptotic parameter choices. The first version has 767 independent raw controls, 256 distinct differences in 256 draws, both values of the sparse correction and both output changes. The second gives rank 2,400 modulo the full affine span on 4,000 sampled section points. This certifies a lower bound on the whole section, without testing all subflats. At $N=10^6$ only the exact size formulas and inequalities are tested.

The finite checks test identities, algorithms and possible degeneracies. The all-flat and spectral estimates are probabilistic existence proofs. No claim about all deterministic ways to compute the scalar depends on extrapolating the finite data.
