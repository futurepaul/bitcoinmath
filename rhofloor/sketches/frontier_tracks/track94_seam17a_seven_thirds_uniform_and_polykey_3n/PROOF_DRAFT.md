# Track 94 · Proof draft

This is a companion to the frozen [Seam 17A report](../../blueprints/seam_17a_blind_perm_3n/SEAM_REPORT.md)
at `7ee040929b07abe4031213a3c082638d8aff7aba`. The finite Lean statements are
printed verbatim at the end. Reasoning about asymptotic growth, algorithmic
complexity and the choice of random ensembles is given here on paper.
[BRIEF.md](BRIEF.md) summarizes the scope. The suffix of each module name below
refers to a file in [the frontier library](../../../RhoFloor/Frontier).

## 1. Signal geometry and the chain

Use $\mathbb F_2$ for signals and parity sums. All probability calculations
use nonnegative rational weights summing to one. Circuit inputs are $N$ bits.
Free affine gates may reuse wires. A clean circuit must restore every zero ancilla.
An AND program can choose both operands from the affine closure of all currently
available signals. Write $\mathcal A_k$ for the scalar readouts at cost at most $k$.

**Geometry.** At a prescribed point $x$, maintain a subspace $K$ on whose
translate $x+K$ every current signal has an affine representative. At a multiplication
gate restrict the first representative to its value at $x$. Intersecting with
the kernel of its linear part loses at most one dimension. On that kernel the
new product is a constant times the other representative. Finally restrict the
readout itself. Thus a $k$-gate signal is constant through $x$ on a flat of
codimension at most $k+1$. Its degree is at most $k+1$ by Track 67's product
induction, using idempotence of repeated copies of the last helper.

**Chain.** Let $X,H$ be disjoint. Choose $|H|-1$ distinct centers $S'\subseteq S
\subseteq X$, with $|H|\ge2$ and $X\setminus S$ nonempty. Enumerate the
unassigned words $B=X\setminus S'$ first. Append $y_0$ and then the pairs
$x_i,y_i$ with $y_i$ the remaining members of $H$ and $x_i$ the assigned centers.
Form the cyclic permutation of this list and fix all other words. If its sign is
negative, swap the outgoing edges of the last two return points in $H$.
The last pair becomes its own cycle. Precomposition with this transposition
reverses the sign and leaves every edge out of $X$ intact. This works even for
a four-element list. Use $S'$ as the assigned set in `chain_clean`. The rank of
an element in $B$ can be taken as its distance to $y_0$ in the original list.

For every $x\in X$, suppose a test $a_x$ of degree at most $r$ is one at $x$,
zero on $H$, and zero at every other member of $X$ of no greater grade.
If $h\in\mathcal A_k$ and $h\circ P$ is also a forward readout with $N-r-2$
ANDs, then the products with $a_x$ on both sides have degree below $N$.
For the identity side this uses $r+k+1<N$. Each such product has zero cube sum.
Subtracting leaves the test paired with $h(Pz)-h(z)$ on $X$. If any edge
changed, one with maximum changed grade would contribute alone, a contradiction.
This proves `edge_test` directly and avoids solving a triangular system.

Now all of $B$ has the value at $y_0$. The constant flat through each assigned
center meets $X\setminus S$, so that center and its outgoing return point share
the value. Since $H$ meets every required flat, every point has this value.
The pullback in `chain_clean` changes a cheap output readout into $h$ using
$P^{-1}$. Track 67's `two_end` applies to the separated classes. Its common
wire space contains two AND prefixes whose intersection consists of constants.
The resulting price is
$$
 T_{\rm clean}\ge N+(N-r-2)+k=2N+k-r-2.
$$
Restoration and the reverse prefix are part of the imported clean-circuit theorem.

## 2. Constructing small tables

Use $L=\lfloor \log_2\log_2 N/2\rfloor$, $t=\lceil\sqrt L\rceil$,
$a=\lceil L^{3/4}\rceil$, $\eta=L^{-6}$ and
$D_0=\lceil4\log_2(L+1)\rceil$. The local cube has $2^L$ elements.

**Moments.** Take even $m=2L^2$. For $m$-wise independent Bernoulli variables
of means $q_i$, put $\mu=\sum q_i$. The centered product for a tuple of indices
factors over the distinct indices, each with moment
$q_i(1-q_i)^d+(1-q_i)(-q_i)^d$ at multiplicity $d$. This mixed-moment
factorization is the independence input to `centered_moment`. Multiplicity one
kills a term. Absolute moments for $d\ge2$ are at most $q_i$.
Encode a tuple by a function on its $m$ positions selecting a representative of
each fiber. For a fixed code, restriction to the selected representatives is
injective. Dropping the distinctness condition costs at most $\mu^v$ for $v$
representatives. A nonzero tuple has $v\le m/2$. Hence
$$
 \mathbb E(Z-\mu)^m\le m^m\max(1,\mu^{m/2}).
$$
At reference mean $\mu_0\ge2^{\Omega(\sqrt L)}$ with $\mu\le 2\mu_0$,
Markov at $L^{-C}\mu_0$ gives $2^{-\Omega(L^{5/2})}$ for fixed $C$.
This pays for $2^{O(L^2)}$ tests even when individual means differ.

To obtain $m$ independent evaluations, isolate a selected point by multiplying
affine functions that equal one there. Among the remaining competitors a random
such function preserves half in expectation. Repeating reduces the competitor
count to zero in $\lceil\log_2 m\rceil$ factors. Surjective evaluation then
makes uniform low-degree polynomials $m$-wise independent.
Take $L$ such polynomials and charge $c=L-z$ for $z$ leading zeros. Expected
population at $c\le j$ is $2^j$, so Markov controls all populations by
$2^{j+t}$. On a flat of codimension $j$ the expected number at $c\le j+t$
is $2^t$ when this condition is nontrivial. The moment estimate handles
hitting and the sparse set $U=\{z>t\}$.

**Dual.** Write $d_*=\lceil L/2\rceil+a$. For each high support $J$ with
$|J|>d_*$ the indicator of $\operatorname{supp}(x)\subseteq J$ is a product
of $L-|J|$ complemented coordinates. These are the parity checks `column`.
They vanish against all degree-$d_*$ signals by Track 67. Conversely,
the coefficient at support $J$ is precisely the sum over that face. Indeed
the coefficient expansion at support $K$ counts each input support $I$ with
multiplicity $|[I,K]|$, equal to one modulo two just when $I=K$.
This gives `dual_criterion`. The check rows are independent by the same
inversion and number $b=\sum_{i< L-d_*}\binom Li$. They form a basis of
the dual Reed–Muller code. Full column span on $T$ permits cancellation of
any prescribed syndrome by changing only coordinates in $T$.

For a fixed basis of columns, its translates are bases because translation
preserves the dual polynomial space and is invertible. Given a rank deficit
$I$, at least $I$ elements of each translated basis lie outside the span.
Averaging translations gives probability at least $I/b$ of increasing rank.
Thus $\mathbb E[I_{t+1}\mid I_t]\le(1-1/b)I_t$. After $L^2b$ draws the
expected deficit is at most $b e^{-L^2}$. The fair binomial tail gives
$b/2^L\le e^{-2a^2/L}$ by the exponential moment bound
$\cosh u\le e^{u^2/2}$. Apply the centered estimate on every flat of dimension
at least $a$ to the draws, then discard repeats. The resulting $T$ and $U$
can both have density at most $L^{-16}$ on those flats. The rank argument is
needed only for positive $b$. For $b=0$ use $T=\varnothing$.
Choose $R$ independently with density parameter $\eta/2$ and enforce densities
between $\eta/4$ and $3\eta/4$ by the same estimate.

**Charts and normalization.** Use $q$ labels, the smallest power of two at least
$(L+1)L^4$. Independent low-degree bits for the label balance every tested flat
and event subset to additive $\varepsilon |F|/q$ where $\varepsilon=L^{-16}$.
Here the events are the whole cube and all affine preimages of $T,U,R$.
For codimension $j\le L-3a$ each chart chooses a shift on $d=j+a$ prefix bits
and one independent uniform suffix per prefix. The projection rank on $F$
is at least $a$. Even a full suffix fiber causes no independence problem.
Reject prefixes above shifted weight $\lfloor(d+a)/2\rfloor$. The expected
weight loss is at most $e^{-a^2/(2d)}$, so Markov supplies a good shift.
Reject $T$ as well. In units of $\mu_0=2^a/q$ the respective errors from
label balance, weight loss and $T$ cost at most
$\varepsilon+(1+\varepsilon)\varepsilon+2\varepsilon<5\varepsilon$.
Conditional on the shift the selected counts are sums of independent
Bernoulli indicators indexed by prefixes. The moment estimate adds $\varepsilon$.

Explicitly, $|C_Z-\mu_0p_Z|,|C_V-\mu_0|\le6\varepsilon\mu_0$ and $0\le p_Z\le1$.
Since $C_V\ge(1-6\varepsilon)\mu_0>0$,
$$
 |C_Z/C_V-p_Z|
 \le\frac{|C_Z-\mu_0p_Z|+p_Z|C_V-\mu_0|}{C_V}
 \le\frac{12\varepsilon}{1-6\varepsilon}<L^{-4}.
$$
Each chart succeeds for its flat with probability at least $1/2$ eventually.
There are $L^4$ independent charts per index. The designated chart must also
pass the whole-cube count test with mean $2^{j_c+a}/q$, giving at least
$\eta 2^{j_c+a}/(8q)$ members of $R\setminus U$.

At early grades, multiply the label indicator by a shifted weight-ball delta.
Different labels vanish. Within one label the graph suffix is unique and the
prefix delta follows by summing monomials on the interval $[I,K]$. Charge
$\lfloor(d+a)/2\rfloor+(\log_2 q)D_0$ capped by $d_*$. At grade $d_*$ use
`rm_surjective`. At grade $L$ take the full weight ball.

## 3. The global word and the suffix argument

Set $\delta=a/L$, $p=2/3-12\delta$, $\tau=p+\delta$, $k=\lfloor pN\rfloor$,
$r=\lfloor N/3\rfloor$, $j_c=\lceil(p+2\delta)L\rceil$.
Write $N=nL+e$ with $e<L$. Use total cost $C$ and grade $G=e+\sum_i g_i$.
Take $H=\{C\le\tau N\}$, $X=\{G\le(p/2+5\delta)N\}\setminus H$, and
centers given by the designated product with tail zero. Projecting a flat to
a block and choosing a fiber spends exactly the projected codimension.
Consequently $k+1+nt<\tau N$ suffices for hitting. Coordinate fibers and
the cost-vector count give
$$
 2^{k+1}\le |H|\le(L+1)^n 2^{\tau N+nt+e}
 < (\eta 2^{j_c+a}/(8q))^n\le |S|
$$
eventually, since $\delta N$ dominates $nt+n\log L+L$.
Center blocks have cost at least $L-t$ and grade at most $pL/2+3a+1$.

A different word of no greater total grade has a differing block of no greater
local grade, counting the tail as another block. Thus the tensor delta vanishes
there. Multiply also by the first polynomial equal to one on each positive-cost
target block, using one on zero-cost blocks. Wherever this product survives the
total cost is at least the target cost. It therefore vanishes on $H$.
The extra degree $nD_0$ fits inside the $\delta N$ gap to $r$.

For escape through a center, fix its tail, then repeatedly freeze a block
whose current marginal dimension is below $a$. After $f$ such restrictions
there are $m=n-f$ residual blocks and dimension $D\ge nL-k-1-fa=\Omega(N)$.
Conditional ranks may subsequently vanish. Successive linear sections give
independent free coordinates under the flat's uniform law. Each target block
is $w^0+\sum A_i v_i$. The $i$th hybrid changes only the law at step $i$,
conditional on the common past. The future is still uniform. Its linear image
is uniform on $W_i=\sum_{i<h\le b}\operatorname{im} A_h$ by equal fiber sizes.

* If $\operatorname{im} A_i\subseteq W_i$, translation by $A_i v_i$ permutes
  $W_i$. The signed difference of current laws has total mass zero for each
  past. The hybrid difference is exactly zero, including for nonlinear dependence.
* Otherwise fix the future contribution. On the feasible translate the current
  projection is injective in its free coordinates. A linear left inverse on the
  direction extends by a basis, so the test is an affine preimage on that block.
  Chart approximation costs $\varepsilon_{\rm chart}$. For large conditional
  codimension both laws are uniform and the cost is zero.

The subspace recursion $W_{i-1}=W_i+\operatorname{im}A_i$ gives a strict
dimension increase in the second case. `suffix_hybrid` telescopes the charged
differences with a dimension potential. The total error is at most
$L\varepsilon_{\rm chart}=L^{-3}$, independently of $m$.

Each event count on the remaining blocks has mean at most $m(\eta+L^{-3})$.
The sum of all three means is below $m/L$. Choose an outcome where even the
sum of counts is at most $m/L$. This escapes $R$ somewhere and has cost at
least $(n-m/L)(L-t)>\tau N$. For low conditional codimension use $j_i/2+2a$.
For $j_i>L-3a$ use $d_*\le j_i/2+3a$ outside $T$. Exceptional blocks cost
at most another $m$ in total. Frozen blocks cost at most $L/2$ each. Therefore
$$
 G\le e+(nL-D)/2+3am+m\le e+(k+1+fa)/2+3am+m<(p/2+5\delta)N.
$$
The strict step uses $an\le\delta N$ and $e+m+1/2<2\delta N$. This gives
escape into $X\setminus S$. Applying the chain and rounding,
$$
 T_{\rm clean}\ge2N+\lfloor pN\rfloor-\lfloor N/3\rfloor-2
 \ge (7/3-12\delta)N-3.
$$

**Uniform implementation on paper.** The first valid local table can be found
by exhaustive search through descriptions of $2^L\operatorname{poly}(L)$ bits
with $2^{O(L^2)}$ local tests per candidate. The time is $N^{o(1)}$.
Use completion counts indexed by block number, cost, grade and center membership.
Enumerate at most $2^L$ partial-block completions. For the unassigned list remove
the intersection of each center prefix interval with the initial assigned interval.
The remaining counts are nonnegative integers of at most $N+1$ bits.
Bit-by-bit ranking and unranking implement the forward and reverse cyclic steps
in polynomial time. At widths failing the finite tests use the identity. The table
existence estimates remove this fallback eventually and $\delta\to0$.

## 4. Ceilings and the paired-sample envelope

For $D_r=\sum_{i\le r}\binom Ni$, degree splitting bounds the dimension of the
degree-$r$ space by $D_r$. On a triangular interpolation family, adjoin the constant
one to the test rows. Evaluation at a return word kills its coefficient in any
dependence. Evaluation at a least-grade row with nonzero coefficient kills that
coefficient as well. The inequalities $2^{k+1}\le |H|\le |X|+1\le D_r$
and $2^{-r}D_r\le(3/2)^N$ give the ceiling
$(2+\log_2(3/2))N-3$ on the price certified by this contract. The binomial
relaxation peaks at relative degree $1/3$ by the entropy derivative.

Write $h_2(x)=\operatorname{binEntropy}(x)/\ln 2$. On the increasing half,
identity cancellation also requires $p\le1-\rho$. At the crossing
$h_2(\rho_0)=1-\rho_0$, the tangent slope is at least one since
$2\rho_0\le 1-\rho_0$. The tangent bounds $p-\rho$ from above for
$\rho\le\rho_0$, and the complement constraint suffices to its right.
This gives $3-2\rho_0=2.54581560956\ldots$.
`checked_log` shifts a rational argument by a power of two and applies the
finite odd-power series for $z=(v-1)/(v+1)$ with error at most
$2|z|^{2k+1}/(1-z^2)$. Rational inequalities are reduced in the kernel.
The two sign tests isolate the root between 0.2270921952 and 0.2270921953.
Continuity gives existence and strict monotonicity gives uniqueness on this half.

**Fixed grading.** Fix the center and the local grading tables independently
of the random flat. Only the ordering may react to the flat. The small grade
allowance must hold uniformly over flats and orders. Fix the tail and let
$D=N-k-1$, $h=\lfloor D/L\rfloor$, $u=\lceil N^{3/4}\rceil$.
Choose a binary matrix with $D$ independent uniform columns in $nL$ coordinates.
Full-rank failure has probability at most $(2^D-1)2^{-nL}$ by union over
nonzero coefficient vectors. Conditioned on success the image subspace is uniform.

Given a prefix set of $h$ blocks, deficiency at least $u$ requires a left
kernel of dimension $u$. An ordered list of $u$ vectors in $hL$ coordinates
has at most $2^{uhL}$ possibilities. Every $u$-space has at least
$2^{u(u-1)}$ ordered bases by counting choices outside each previous span.
A fixed kernel costs $2^{-Du}$, so a union over at most $2^n$ prefix sets costs
at most $2^{n-u^2+u}=o(1)$. If $u>hL$ the bad event is empty.
Conditional codimensions telescope to the projection deficiency in any order.

For each possible prefix set, the permitted first parts with grade $o(N)$
number at most $2^{o(N)}$ by triangular dimension and the binomial estimate.
With total grade $(p/2-\epsilon)N$ the suffix permits at most
$2^{p h_2(1/2-\epsilon/p)N+o(N)}$ words. Any fixed word different from
the center belongs to the flat with probability $(2^D-1)/(2^{nL}-1)$
by transitivity and counting nonzero vectors. The union over words and prefix
sets therefore tends to zero. The fixed tables ensure the candidate words can
be enumerated before sampling. This forces $\rho\ge p/2$ under the low-prefix
hypothesis. Combining with $p+\rho\le1$ gives $2+p-\rho\le7/3$.
In the uniform construction use frozen blocks first. Large conditional
codimensions already cost $\ge L-3a$ each, so a prefix with $o(N)$
codimension receives only $o(N)$ grade.

For the referee's quantitative variant set $x=\alpha/(1-p)$ and
$y=(\rho-\alpha)/p$. Suppose $0<x\le y\le1/2$. A word of weights $i,j$
in the two parts has probability $x^i(1-x)^{n-i}y^j(1-y)^{m-j}$
under the product distribution on parts of sizes $n,m$. Its log probability
is affine in both weights. Since the prefix slope is at most the suffix slope,
both nonpositive, the joint constraints $i\le nx$ and $i+j\le nx+my$
give a lower bound of $-nH(x)-mH(y)$ on that log probability, with $H$ in nats.
`split_volume` sums this inequality. In the graded count, use the triangular
bounds on both cumulative distributions. Equivalently, assign each local word
a distinct monomial of degree at most its grade, greedily in increasing grade.
These assignments extend to products. This charges the joint cutoff even when
the actual prefix spends less than its allowance. Rounding and prefix choices
contribute $o(N)$, which gives
$$
 (1-p)h_2(\alpha/(1-p))+p h_2((\rho-\alpha)/p)\ge p.
$$
The zero-prefix case follows by continuity. At $(p,\rho)=(.7,.3)$, tangent
bounds at $\alpha=.0011415$ yield a strictly smaller volume exponent throughout
the interval below that point. Hence $\alpha>.0011415$.
The verifier brackets the crossing between .0011415797227 and .0011415797229.

**Paired samples.** The difference-cost argument is restricted to retained
subsets with $|T|=n\le M$. At affine rank $e$, a repeated nonzero difference
forms a matching of size at most $n-e$, since retaining one endpoint per edge
loses at most one further direction. With the original difference budget $e$
this gives unordered cost at most $e(n-e)\le n^2/4$. For maximum atom $\alpha$
and collision mass $\sigma$, thinning at rates $q_i/\alpha$ gives
$2E\le1+\alpha-\sigma$. Four draws charge at most three for independent
quadruples and at most four otherwise. Six collisions and one four-term sum
have union mass at most $7\sigma$, giving $6E\le3+7\sigma$.
The weighted combination gives $E\le 1/2+7\alpha/20$.

At a simplex maximum every positive coordinate has the same incident expectation
$E$ by perturbation inside the support face. Removing the largest atom leaves
ordered cost $(1-2\alpha)E$. For $E>0$ this implies $\alpha\le1/2$.
The triangle inequality on the conditional support gives
$E(3-4\alpha)\le2(1-\alpha)^2$. The envelopes meet at
$\alpha_*=(61-\sqrt{1001})/136$ and `simplex_optimum` gives $E_*<.575563$.

For the paired-rate crossing use $s_p=h_2^{-1}(p)$,
$b_p=h_2^{-1}((p-s_p)/(1-2s_p))$ and
$A(p)=s_p+2(1-2s_p)b_p(1-b_p)$. The upper certificate `paired_rate`
avoids evaluating inverse functions. If $1+2p\ge2.266437$, the first entropy
forces $s\ge.1595442194$. Since the second must exceed a half, increasing $s$
at fixed $b$ can only hurt. It forces $b\ge.1872327929$.
These two lower bounds already contradict the degree complement.
For the sharper paper optimum the perspective of
$G(z)=2h_2^{-1}(z)(1-h_2^{-1}(z))$ is convex since
$G'(h_2(b))=(1-2b)\ln2/\operatorname{atanh}(1-2b)$ increases with $b$.
The derivative in $s$ at fixed $p$ is nonnegative by
$h_2(b)\ge2b$ and $h_2'(b)\ge 2(1-2b)/\ln2$. Thus $A$ is minimized
at $s_p$ and is increasing and convex up to .64. The rational replay bounds
$A(.64)<.373$ and the secant from the crossing to .64 below one.
The maximum of $1+p-A(p)$ under the complement constraint occurs at
$p_*+A(p_*)=1$, with $.6332180669628<p_*<.6332180669630$.
The remaining asymptotic clique constraint has slack since $1.576p_*<1$.

## 5. Global charts with a polynomial key

Choose $q=2^b$ with $b=\lceil\log_2(64N^2)\rceil$, $M=N-b$, $m=2N^2$ and
$d_0=\lceil\log_2 m\rceil$. Evaluate a uniform degree-below-$m$ univariate
polynomial at the embedded prefixes and project to $b$ bits. Distinct inputs
give $m$-wise independence by interpolation. Each exponent has binary weight at
most $d_0$ and Frobenius powers are binary linear. Hence the label
$\ell(u,y)=y+f(u)$ costs at most $bd_0$ to test. Its inverse formula
$y=\ell+f(u)$ makes each label a graph.

On any flat, one prefix contributes a Bernoulli variable of mean its suffix
fiber size divided by $q$. Thus $\mu=|F|/q$. The moment bound with $m=2N^2$
and exponential $\mu$ gives the simultaneous lower count $|F|/(2q)$ for
every label and every required flat, with failure $2^{-\Omega(N^3)}$.

Choose the least $w$ with $B_M(w)=\sum_{j\le w}\binom Mj\ge 2^{N-w}$.
Put $r=w+bd_0$ and $k=N-r-2$. For each label use an independent random
affine map on the prefix. Before replacing singular maps by the identity, two
distinct points have independent uniform images. Indeed their difference is a
uniform matrix image of a nonzero vector and the independent translation makes
the first image uniform even conditional on the matrix. In Lean, `affine_pairs`
counts the fibers of the additive map sending an affine chart to the pair
of outputs. Choose a coordinate on which the inputs differ. Its projection
times the desired difference, followed by a translation, realizes every pair.
Translating the chart space balances the fibers. The theorem `affine_hit`
then sums all centered covariances for the actual indicator of any nonempty
ball, with the uniform law over the linear part and translation.
On the labeled part of a
flat the expected number hitting the ball is at least
$2^{r+1}2^{N-w}/(2q2^M)=2^{bd_0}$. The centered second moment is at most
the mean, so total miss probability is at most its reciprocal.
An invertible linear part has probability
$\prod_{i=1}^M(1-2^{-i})>1/4$, using the first factor and the union bound
on the rest. The intersection of invertibility with a hit has probability
at least $1/5$ eventually. The singular fallback preserves that guarantee.

Use $q/4$ labels for $H$, $q/2$ for centers and $q/4$ for escape.
Each has exactly $B_M(w)$ retained points, so $|S|=2|H|$.
Each hitting group misses with probability at most $(4/5)^{16N^2}<2^{-5N^2}$.
Union over all affine systems succeeds. `chart_test` applied to the label
mask and transformed prefix gives degree $w+bd_0$ for each test and zero
on other labels, including $H$. Rank by label and transformed Hamming-ball
index, invert the matrix and use graph recovery for unranking.
There are $O(N^4)$ matrix bits. Standard binomial upper and lower bounds
within a factor $M+1$ of the type exponent give $w=\rho_0 N+O(\log N)$
because the entropy crossing has positive slope after adding $\rho$.
Consequently $3N-2r-4=(3-2\rho_0)N-O(\log^2 N)$.
This is a randomized global construction. Its interpolation grades are
not required to be sublinear on the first almost-free blocks.

## 6. Randomized involutions

**Field and permutation.** Start with seed one in $\mathbb F_2$.
Frobenius invariance of the absolute trace implies that $z^2+z=a$ has no
root when the trace of $a$ is one. The quadratic is irreducible and its root
has relative trace one by its next-to-leading coefficient. Thus the relative
trace of $az$ is $a$. Trace transitivity gives the invariant at the next stage.
Track 67's doubling construction supplies binary coordinates at every
power-of-two extension degree. Quadratic multiplication reduces to a constant
number of half-width products.

Let $U_0=2^N$ and $u\le l$. Each of three alternating shears uses an independent
function table, sampled by polynomial evaluation and projection as above with
degree below $l$. Split the word into halves of sizes differing by at most one.
For distinct input words, equal right halves force different first left values.
Otherwise a pair collides with probability at most $2^{-\lfloor N/2\rfloor}$.
Thus the first left tuple is injective except with probability at most
$\xi=\binom l2 2^{-\lfloor N/2\rfloor}$. Conditional on that tuple, the next
right tuple is uniform. For a target with distinct right halves the final left
tuple is then uniform too. `shear_success` takes the two tuple laws and integrates
these events with the first law. This yields $K(x,z)\ge(1-\xi)U_0^{-u}$
on the good intermediate tuples.

Compose with an independent inverse triple. Summing through the good
intermediates gives $(KK^\top)(x,y)\ge(1-\xi)^3U_0^{-u}$ for any two
distinct-word tuples. The collision bound for uniform draws shows that the
distinct-tuple count times $U_0^{-u}$ is at least $1-\xi$.
For polynomial $l$ the lower bound therefore dominates half the uniform
distinct-tuple mass eventually. A distribution on permutations is doubly
stochastic. Subtract the uniform half, and renormalize to obtain a doubly
stochastic remainder $R$. Writing $J$ for averaging and $M=(J+R)/2$ gives
$$
 M^B=(1-2^{-B})J+2^{-B}R^B.
$$
The induction in `repeated_mixing` works on arbitrary functions, using both
row and column sums.

Match the images of the adjacent index pairs. A query for a new partner
reveals the inverse index and the image at the paired index. An adaptive
algorithm inspecting at most $l/2$ partners thus has disjoint transcript leaves,
each prescribing at most $l$ distinct input-output pairs. Every leaf receives
at least $1-2^{-B}$ times its uniform probability. Apply this to the complement
of any bad event, or the complement of a $[0,1]$-valued test. This gives
$\Pr_{\rm key}[\mathrm{bad}]\le\Pr_{\rm unif}[\mathrm{bad}]+2^{-B}$.
The cast from an adaptive inspection to its finite set of leaves is a paper step.

**Even orientation.** In $m=2^{N-1}$ slots use
$b_i=\lambda(vz^i)$ on the first $m-1$ and their sum on the last. Draw $v,z$
uniformly in a tower field of binary dimension at least $N+B+1$ with
$\lambda$ a fixed nonzero binary linear functional. The sum bit admits
binary powering via $(a,b)\star(c,d)=(ac,b+ad)$, including at zero and one.
Every orientation has even parity. Conjugating the slot action by the pairing
bijection preserves sign and involutivity, as checked by `even_matching`.

For a nonempty proper mask, eliminating the final slot leaves a nonempty
subset of indices below $m-1$. The sum of its monomials is nonzero and of
degree at most $m-2$. Outside its roots, translating $v$ flips the sign,
so the absolute bias is at most $(m-2)/2^{N+B+1}<2^{-B}$.
The theorem `field_masks` proves this law on actual field pairs and the
space of bit vectors indexed by the slots including the parity slot.
The pairing and orientation coins are independent. Evaluation uses the inverse
index, the controlled toggle, and the index permutation. It stores no matching.
The key length is $O(BlN+N+B)$ with field widths rounded to powers of two.

**Cubic readouts.** Put $b_N(k)=k(2N+k+1)+N+k+1$ and
$k_0=N-2\lceil\log_2N\rceil-6$. Track 87's pool has at most $2^{b_N(k_0)}$
members. Each side of a nonconstant member $h$ has at least $32N^2$ points
by the constant-flat bound. Each side of a nonzero cubic combination $f$
has size at least $U_0/8$ by the degree weight estimate (also Track 87).
Flipping a pair $(a,b)$ changes the parity by
$(f(a)+f(b))(h(a)+h(b))$. Call the pair active exactly when this is one.

To show there are both active and inactive slots, inspect marked points under
a uniform matching. At every stage the partner is uniform among the unmatched
possibilities. Deleting polynomially many words changes the fractions below by
$o(1)$. For the smaller $h$ side of size at most $U_0/100$, mark $32N^2$
points. A partner changing both values has probability at least
$1/8-1/100-o(1)>.11$. Consuming another marked point costs at most $.001$.
For a larger side, the table of $(h,f)$ values has opposite cells of size at
least $U_0/200$ by the row and column bounds. Mark $2048N^2$ from one.
The probability of hitting the opposite cell is at least $.004$, with double
removal at most $.0001$. To find an inactive slot mark $32N^2$ from the
larger $h$ side and seek a partner on that side.

With $i$ marks left, failure is bounded by a recurrence
$U_{i+2}\le x U_{i+1}+y U_i$. Double removal is impossible at one mark.
The ratios $x/r+y/r^2$ for rates $.9,.998$ are $401/405,248527/249001$.
Each inspection therefore fails with probability at most $2^{-4N^2}$.
Use $l\ge4096N^2$ and $B\ge10N^2$ to transfer each separately. Adding the
orientation error gives the bias bound $2\cdot2^{-4N^2}+3\cdot2^{-B}$.

Averaging the characters of all cubic combinations bounds the probability of
a zero moment vector by $2^{-\binom N3}$ plus this bias. The zero character
contributes once. At other moment vectors the character sum is nonnegative
by translation, which suffices for the bound. `cubic_failure` unions only over
cheap $h$, using the actual output pullback and `Layout.Detects`.
For $N\ge10$ and $\binom N3\ge4N^2$ the resulting bound is at most
$6\cdot2^{-\lfloor N^2/2\rfloor}$. The clean conclusion is
$2N+k_0-5=3N-2\lceil\log_2N\rceil-11$.

**Superlinear readouts.** Fix polynomially bounded $s\ge N$. Set
$A=b_N(s)+b_N(N)+1$, $B=10A$, $l=\max(128A,4096N^2)$ and
$k=N-1-\lceil\log_2(32A)\rceil$. Mark $32A$ from the smaller side of $h$.
An equality $h\circ P=g$ fixes a bit on each inspected crossing pair.
For $J$ crossings, Fourier expansion of the prescription indicator gives
a conditional probability at most $2^{-J}+2^{-B}$. All masks used are proper
because the number of inspected slots is polynomial. The conditional crossing
probability is at least $.49$. Its factor of one half and the double-removal
allowance $.001$ give $x=1-.49/2$, $y=.001$, $r=.8$ and ratio $121/128$.
Hence $\mathbb E 2^{-J}\le(4/5)^{32A}$. Transfer the expectation, include
the orientation error, and union over the two program pools. The failure is at
most $3\cdot2^{-9A}$ by `long_failure` and `key_rates`.

The theorem `involution_prices` forms the product of the two laws and uses
the permutation on the entire cube obtained by conjugating the Boolean swaps.
The identity `switched_moment` sums the single-pair formula using the pairing
bijection. Thus, conditional on the pairing, every cubic character has absolute
expectation at most the orientation bias unless its active vector is zero or one.
For a direct comparison, `crossing_law` extends any nonzero test of the
inspected bits by zero on the other slots. A proper inspected set makes this
a proper mask. The prescription estimate then bounds the chance of agreement
with any proposed program. Averaging both inequalities over the pairing
gives the hypotheses of `key_rates` and the same-key conclusion.

The superlinear result alone has failure $2^{-\Omega(A)}$. The simultaneous
guarantee has failure $2^{-\Omega(N^2)}$ after adding the cubic failure.
No independence of the two conclusions is needed. `key_conclusion` and
`combined_clean` apply the two-end theorem on the same key and give both
prices, including
$$
 T_{\rm clean}\ge s+2N-1-\lceil\log_2(32A)\rceil=s+2N-O(\log s),
 \qquad \mathrm{MC}>s.
$$
This rules out a universal $3N$ ceiling on the two-end method. It supplies
polynomial advice. It leaves deterministic polynomial-time selection open.

## 7. Verification boundary

The capstone is a conjunction of finite lemmas. The proofs of table search
termination at large widths, asymptotic small-error estimates, uniform evaluation
complexity, and the instantiation of the probabilistic hypotheses from the full
random-key algorithm are on paper. In particular, `tupleLaw` is the limited
independence interface. The remaining inputs to `involution_prices` are
the small-bias law for the orientation coins, the upper bounds on extreme
mask probabilities and the crossing moment estimate for the chosen pairing
distribution. The finite lemmas for the field law, the matching recurrences
and transcript transfer are separate from the choice of this distribution. The entropy conversion in `prefix_tradeoff` receives the
normalized count estimates. The list layout and the hypotheses on flat hitting
and escape are supplied to `chain_clean`. These are explicit premises.

The five-bit certificate packs the truth table of a monomial into a natural
number, XORs the selected monomials, and checks the result on each initial
grade segment. The tensor sizes follow by multiplication and addition of the
grade populations. The verifier independently eliminates both full evaluation
matrices. The adaptive example checks the exact transition into every state,
the suffix subgroups and the changed cuts, using integer counts.
The field example uses the polynomial root bound in Lean and an independent
Walsh transform over all 256 field parameter pairs in Python.

## Exact component signatures

The SHA-256 digest of the following Lean stdout, including the last newline, is
`9156779664071c69899885313fd09742c7f9ad599141c47a0ebc8662386f1aa1`.

```lean
@RhoFloor.Track94.interpolation_ceiling : ∀ {n r : ℕ},
  r ≤ n → (1 / 2) ^ r * ∑ i ∈ Finset.range (r + 1), ↑(n.choose i) ≤ (3 / 2) ^ n
@RhoFloor.Track94.log_ceiling : ∀ {n r k : ℕ},
  r ≤ n →
    2 ^ (k + 1) ≤ ∑ i ∈ Finset.range (r + 1), ↑(n.choose i) →
      2 * ↑n + ↑k - ↑r - 2 ≤ (2 + Real.log (3 / 2) / Real.log 2) * ↑n - 3 ∧
        2 + Real.log (3 / 2) / Real.log 2 < 2.584962501
@RhoFloor.Track94.fixed_grading : ∀ {p r : ℝ},
  0 < p →
    0 ≤ r →
      p + r ≤ 1 → (r < p / 2 → p * Real.log 2 ≤ RhoFloor.Track94.splitEntropy p r 0) → p / 2 ≤ r ∧ 2 + p - r ≤ 7 / 3
@RhoFloor.Track94.prefix_tradeoff : ∀ {p r a : ℝ},
  (∀ (ε : ℝ),
      0 < ε →
        ∃ u v w,
          p * Real.log 2 ≤ u + v + w ∧
            u ≤ (1 - p) * Real.binEntropy (a / (1 - p)) + ε ∧ v ≤ p * Real.binEntropy ((r - a) / p) + ε ∧ w ≤ ε) →
    p * Real.log 2 ≤ RhoFloor.Track94.splitEntropy p r a
@RhoFloor.Track94.kernel_count : ∀ {u h D t : ℕ},
  u ≤ h → h ≤ D → t * 2 ^ (u * (u - 1)) ≤ 2 ^ (u * h) → t * 2 ^ (u * (u - 1)) ≤ 2 ^ (D * u) ∧ t ≤ 2 ^ (u * (h - u) + u)
@RhoFloor.Track94.flat_union : ∀ {Ω I K W : Type} [inst : Fintype Ω] [inst_1 : Fintype I] [inst_2 : Fintype K]
  (deficient : Finset Ω) (rankLoss : I → K → Finset Ω) (words : I → Finset W) (member : W → Finset Ω) {a b c : ℕ},
  (∀ (i : I) (j : K), (rankLoss i j).card ≤ a) →
    (∀ (i : I), (words i).card ≤ b) →
      (∀ (i : I), ∀ x ∈ words i, (member x).card ≤ c) →
        deficient.card + Fintype.card I * (Fintype.card K * a + b * c) < Fintype.card Ω →
          ∃ z ∉ deficient, ∀ (i : I), (∀ (j : K), z ∉ rankLoss i j) ∧ ∀ x ∈ words i, z ∉ member x
@RhoFloor.Track94.parity_split : ∀ {α : Type} [inst : Fintype α] [inst_1 : DecidableEq α] (xs : List α) (a b : α),
  a ≠ b →
    ∃ F,
      Equiv.Perm.sign F = 1 ∧
        (∀ (x : α), x ≠ a → x ≠ b → F x = xs.formPerm x) ∧ (F = xs.formPerm ∨ F a = xs.formPerm b ∧ F b = xs.formPerm a)
@RhoFloor.Track94.edge_test : ∀ {n r k : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)}
  {X H : Finset (RhoFloor.Track67.Cube n)} (g : RhoFloor.Track67.Cube n → ℕ),
  (∀ x ∉ X, x ∉ H → F x = x) →
    (∀ x ∈ X,
        ∃ a ∈ RhoFloor.Track67.inputs n ^ r, a x = 1 ∧ (∀ y ∈ H, a y = 0) ∧ ∀ y ∈ X, y ≠ x → g y ≤ g x → a y = 0) →
      r + k + 1 < n →
        ∀ f ∈ RhoFloor.Track67.inputs n ^ (k + 1),
          (∀ a ∈ RhoFloor.Track67.inputs n ^ r, (RhoFloor.Track67.moment a) (f ∘ ⇑F) = 0) → ∀ x ∈ X, f (F x) = f x
@RhoFloor.Track94.chain_clean : ∀ {n r k : ℕ} (rows : List (RhoFloor.Track67.Cube n))
  (H X S : Finset (RhoFloor.Track67.Cube n)) (a b y₀ : RhoFloor.Track67.Cube n),
  a ≠ b →
    a ∈ H →
      b ∈ H →
        Disjoint X H →
          (∀ x ∈ rows, x ∈ X ∨ x ∈ H) →
            ∀ (rank g : RhoFloor.Track67.Cube n → ℕ),
              (∀ x ∈ X \ S, rows.formPerm x = y₀ ∨ rows.formPerm x ∈ X \ S ∧ rank (rows.formPerm x) < rank x) →
                (∀ y ∈ H, y ≠ y₀ → ∃ x ∈ S, x ∈ X ∧ rows.formPerm x = y) →
                  (∀ (x : RhoFloor.Track67.Cube n), RhoFloor.Track94.Hits H k x) →
                    (∀ x ∈ S, RhoFloor.Track94.Hits (X \ S) k x) →
                      (∀ x ∈ X,
                          ∃ t ∈ RhoFloor.Track67.inputs n ^ r,
                            t x = 1 ∧ (∀ y ∈ H, t y = 0) ∧ ∀ y ∈ X, y ≠ x → g y ≤ g x → t y = 0) →
                        r + k + 1 < n →
                          ∃ F,
                            Equiv.Perm.sign F = 1 ∧
                              2 * n + k - r - 2 ≤ RhoFloor.Track67.Tclean F ∧ ∀ x ∈ X, F x = rows.formPerm x
@RhoFloor.Track94.product_grade : ∀ {n : ℕ} {I : Type} (s : Finset I)
  (a : I → RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)) (g : I → ℕ),
  (∀ (i : I), a i ∈ RhoFloor.Track67.inputs n ^ g i) → ∏ i ∈ s, a i ∈ RhoFloor.Track67.inputs n ^ ∑ i ∈ s, g i
@RhoFloor.Track94.affine_substitution : ∀ {n m d : ℕ} (u : RhoFloor.Track67.Cube n → RhoFloor.Track67.Cube m),
  (∀ (i : Fin m), (fun x => u x i) ∈ RhoFloor.Track67.inputs n) →
    ∀ {a : RhoFloor.Track67.Word (RhoFloor.Track67.Cube m)},
      a ∈ RhoFloor.Track67.inputs m ^ d → a ∘ u ∈ RhoFloor.Track67.inputs n ^ d
@RhoFloor.Track94.chart_test : ∀ {n m w d : ℕ} {I : Type} (label : RhoFloor.Track67.Cube n → I)
  (u : RhoFloor.Track67.Cube n → RhoFloor.Track67.Cube m),
  (∀ (i : Fin m), (fun x => u x i) ∈ RhoFloor.Track67.inputs n) →
    ∀ (x : RhoFloor.Track67.Cube n) (S : Set (RhoFloor.Track67.Cube n)),
      (∀ y ∈ S, label y = label x → (RhoFloor.Track94.onesAt (u y)).card ≤ w ∧ (u x = u y → x = y)) →
        ∀ mask ∈ RhoFloor.Track67.inputs n ^ d,
          (∀ (y : RhoFloor.Track67.Cube n), mask y = if label y = label x then 1 else 0) →
            ∃ f ∈ RhoFloor.Track67.inputs n ^ (w + d), ∀ y ∈ S, f y = if x = y then 1 else 0
@RhoFloor.Track94.local_grades : ∀ {n d : ℕ} (T : Finset (RhoFloor.Track67.Cube n)) (g : RhoFloor.Track67.Cube n → ℕ),
  Submodule.span RhoFloor.Track67.B (Set.range fun i => RhoFloor.Track94.column d ↑i) = ⊤ →
    (∀ x ∈ T, g x = n) →
      (∀ (x : RhoFloor.Track67.Cube n),
          g x < d →
            ∃ a ∈ RhoFloor.Track67.inputs n ^ g x,
              ∀ (y : RhoFloor.Track67.Cube n), g y ≤ g x → a y = if x = y then 1 else 0) →
        ∀ (x : RhoFloor.Track67.Cube n),
          ∃ a ∈ RhoFloor.Track67.inputs n ^ g x,
            ∀ (y : RhoFloor.Track67.Cube n), g y ≤ g x → a y = if x = y then 1 else 0
@RhoFloor.Track94.tensor_delta : ∀ {n : ℕ} {I : Type} [inst : Fintype I] {V : Type}
  (blocks : RhoFloor.Track67.Cube n → I → V),
  Function.Injective blocks →
    ∀ (x : RhoFloor.Track67.Cube n) (g : I → V → ℕ) (a : I → RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
      (∀ (i : I), a i ∈ RhoFloor.Track67.inputs n ^ g i (blocks x i)) →
        (∀ (i : I), a i x = 1) →
          (∀ (i : I) (y : RhoFloor.Track67.Cube n),
              blocks x i ≠ blocks y i → g i (blocks y i) ≤ g i (blocks x i) → a i y = 0) →
            have G := fun z => ∑ i, g i (blocks z i);
            ∏ i, a i ∈ RhoFloor.Track67.inputs n ^ G x ∧
              (∏ i, a i) x = 1 ∧ ∀ (y : RhoFloor.Track67.Cube n), y ≠ x → G y ≤ G x → (∏ i, a i) y = 0
@RhoFloor.Track94.first_one : ∀ {n d : ℕ} {I : Type} [inst : Fintype I] (c : I → RhoFloor.Track67.Cube n → ℕ)
  (x : RhoFloor.Track67.Cube n) (a : I → RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
  (∀ (i : I), a i ∈ RhoFloor.Track67.inputs n ^ d) →
    (∀ (i : I), a i x = 1) →
      (∀ (i : I) (y : RhoFloor.Track67.Cube n), c i y < c i x → a i y = 0) →
        ∏ i, a i ∈ RhoFloor.Track67.inputs n ^ (Fintype.card I * d) ∧
          (∏ i, a i) x = 1 ∧ ∀ (y : RhoFloor.Track67.Cube n), ∑ i, c i y < ∑ i, c i x → (∏ i, a i) y = 0
RhoFloor.Track94.rm_dimension : ∀ (n d : ℕ),
  RhoFloor.Track67.dim (RhoFloor.Track67.inputs n ^ d) ≤ ∑ i ∈ Finset.range (d + 1), n.choose i
@RhoFloor.Track94.triangular_dimension : ∀ {n d : ℕ} (S : Finset (RhoFloor.Track67.Cube n))
  (y : RhoFloor.Track67.Cube n) (g : RhoFloor.Track67.Cube n → ℕ),
  (∀ x ∈ S, ∃ t ∈ RhoFloor.Track67.inputs n ^ d, t x = 1 ∧ t y = 0 ∧ ∀ z ∈ S, z ≠ x → g z ≤ g x → t z = 0) →
    S.card + 1 ≤ ∑ i ∈ Finset.range (d + 1), n.choose i
@RhoFloor.Track94.chain_volume : ∀ {n d : ℕ} (X H : Finset (RhoFloor.Track67.Cube n)) (g : RhoFloor.Track67.Cube n → ℕ)
  {k : ℕ},
  2 ^ (k + 1) ≤ H.card →
    H.card ≤ X.card + 1 →
      (∀ x ∈ X,
          ∃ t ∈ RhoFloor.Track67.inputs n ^ d, t x = 1 ∧ (∀ y ∈ H, t y = 0) ∧ ∀ z ∈ X, z ≠ x → g z ≤ g x → t z = 0) →
        2 ^ (k + 1) ≤ ∑ i ∈ Finset.range (d + 1), n.choose i
@RhoFloor.Track94.support_eq : ∀ {n : ℕ} (x y : RhoFloor.Track67.Cube n),
  RhoFloor.Track94.onesAt x = RhoFloor.Track94.onesAt y ↔ x = y
@RhoFloor.Track94.interval_delta : ∀ {n : ℕ} (I K : Finset (Fin n)), ∑ x ∈ Finset.Icc I K, 1 = if I = K then 1 else 0
@RhoFloor.Track94.mon_eval : ∀ {n : ℕ} (J : Finset (Fin n)) (x : RhoFloor.Track67.Cube n),
  RhoFloor.Track67.mon (RhoFloor.Track67.coords id) J x = if J ⊆ RhoFloor.Track94.onesAt x then 1 else 0
@RhoFloor.Track94.ball_delta : ∀ {n : ℕ} (x : RhoFloor.Track67.Cube n) (w : ℕ),
  ∃ a ∈ RhoFloor.Track67.inputs n ^ w,
    ∀ (y : RhoFloor.Track67.Cube n), (RhoFloor.Track94.onesAt y).card ≤ w → a y = if x = y then 1 else 0
@RhoFloor.Track94.face_check : ∀ {n d : ℕ} (J : RhoFloor.Track94.High n d),
  (fun x => RhoFloor.Track94.column d x J) ∈ RhoFloor.Track67.inputs n ^ (n - (↑J).card)
@RhoFloor.Track94.dual_criterion : ∀ {n d : ℕ} (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
  f ∈ RhoFloor.Track67.inputs n ^ d ↔ ∑ x, f x • RhoFloor.Track94.column d x = 0
@RhoFloor.Track94.rm_surjective : ∀ {n d : ℕ} (T : Finset (RhoFloor.Track67.Cube n)),
  Submodule.span RhoFloor.Track67.B (Set.range fun i => RhoFloor.Track94.column d ↑i) = ⊤ →
    ∀ (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)), ∃ g ∈ RhoFloor.Track67.inputs n ^ d, ∀ x ∉ T, g x = f x
RhoFloor.Track94.entropy_crossing : Real.binEntropy 0.2270921952 < (1 - 0.2270921952) * Real.log 2 ∧
  (1 - 0.2270921953) * Real.log 2 < Real.binEntropy 0.2270921953
RhoFloor.Track94.crossing_exists : ∃ r ∈ Set.Icc 0.2270921952 0.2270921953, Real.binEntropy r = (1 - r) * Real.log 2
@RhoFloor.Track94.entropy_tangent : ∀ {x a : ℝ},
  0 ≤ x → x ≤ 1 → 0 < a → a < 1 → Real.binEntropy x ≤ -x * Real.log a - (1 - x) * Real.log (1 - a)
@RhoFloor.Track94.identity_ceiling : ∀ {x p r : ℝ},
  0 ≤ x →
    x ≤ 1 →
      0 < r →
        r ≤ 1 / 3 →
          Real.binEntropy r = (1 - r) * Real.log 2 →
            p * Real.log 2 ≤ Real.binEntropy x → p + x ≤ 1 → 2 + p - x ≤ 3 - 2 * r
@RhoFloor.Track94.prefix_witness : ∀ {a : ℝ},
  0 ≤ a → 0.7 * Real.log 2 ≤ RhoFloor.Track94.splitEntropy 0.7 0.3 a → 11415e-7 < a
RhoFloor.Track94.toy_steps : (List.range 15).all RhoFloor.Track94.toyStep = true
RhoFloor.Track94.toy_charges : List.filter RhoFloor.Track94.changed (List.range 15) = [10, 12, 14] ∧
  List.filter (fun i => decide (RhoFloor.Track94.steps[i + 1]!.2 < RhoFloor.Track94.steps[i]!.2)) (List.range 15) =
    [10, 12, 14]
@RhoFloor.Track94.three_shears : ∀ {L R : Type} [inst : AddCommGroup L] [inst_1 : AddCommGroup R] (f h : R → L)
  (g : L → R) (x y a b : L × R),
  a = (x.1 + f x.2, x.2) →
    b = (a.1, a.2 + g a.1) → ((RhoFloor.Track94.triple f h g) x = y ↔ g a.1 = y.2 - x.2 ∧ h y.2 = y.1 - a.1)
@RhoFloor.Track94.shear_kernel : ∀ {Ω : Type} [inst : Fintype Ω] (law right left : Ω → ℚ) (good : Finset Ω) {ξ l r : ℚ},
  (∀ (i : Ω), 0 ≤ law i ∧ 0 ≤ right i ∧ 0 ≤ left i) →
    1 - ξ ≤ ∑ i ∈ good, law i →
      (∀ i ∈ good, right i = r) →
        (∀ i ∈ good, left i = l) → 0 ≤ r → 0 ≤ l → (1 - ξ) * (r * l) ≤ ∑ i, law i * (right i * left i)
@RhoFloor.Track94.inverse_kernel : ∀ {Ω : Type} [inst : Fintype Ω] (K : Ω → Ω → ℚ) (x y : Ω) (good : Finset Ω)
  {ξ u : ℚ},
  0 ≤ u →
    ξ ≤ 1 →
      (∀ (i j : Ω), 0 ≤ K i j) →
        (∀ (i z : Ω), z ∈ good → (1 - ξ) * u ≤ K i z) → 1 - ξ ≤ ↑good.card * u → (1 - ξ) ^ 3 * u ≤ ∑ z, K x z * K y z
@RhoFloor.Track94.half_remainder : ∀ {Ω : Type} [inst : Fintype Ω] (M : Ω → Ω → ℚ) (u : ℚ),
  ∑ _i, u = 1 →
    (∀ (i : Ω), ∑ j, M i j = 1) →
      (∀ (j : Ω), ∑ i, M i j = 1) →
        (∀ (i j : Ω), u / 2 ≤ M i j) →
          ∃ D,
            (∀ (i j : Ω), 0 ≤ D i j ∧ M i j = (u + D i j) / 2) ∧ (∀ (i : Ω), ∑ j, D i j = 1) ∧ ∀ (j : Ω), ∑ i, D i j = 1
@RhoFloor.Track94.repeated_mixing : ∀ {Ω : Type} [inst : Fintype Ω] (M D : Ω → Ω → ℚ) (v : Ω → ℚ) (u : ℚ),
  (∀ (i : Ω), ∑ j, M i j = 1) →
    (∀ (j : Ω), ∑ i, D i j = 1) →
      (∀ (i j : Ω), M i j = (u + D i j) / 2) →
        ∀ (t : ℕ) (x : Ω),
          RhoFloor.Track94.evolve M v t x =
            (1 - (1 / 2) ^ t) * (u * ∑ i, v i) + (1 / 2) ^ t * RhoFloor.Track94.evolve D v t x
@RhoFloor.Track94.adaptive_transfer : ∀ {Ω : Type} [inst : Fintype Ω] (key ref bad : Ω → ℚ) (δ : ℚ),
  ∑ i, key i = 1 →
    ∑ i, ref i = 1 →
      (∀ (i : Ω), 0 ≤ ref i) →
        0 ≤ δ →
          (∀ (i : Ω), 0 ≤ bad i ∧ bad i ≤ 1) →
            (∀ (i : Ω), (1 - δ) * ref i ≤ key i) → ∑ i, key i * bad i ≤ ∑ i, ref i * bad i + δ
@RhoFloor.Track94.chance_union : ∀ {Ω I : Type} [inst : Fintype Ω] (law : Ω → ℚ),
  (∀ (x : Ω), 0 ≤ law x) →
    ∀ (s : Finset I) (E : I → Ω → Prop) (bad : Ω → Prop),
      (∀ (x : Ω), bad x → ∃ i ∈ s, E i x) →
        ∀ {δ : ℚ}, (∀ i ∈ s, RhoFloor.Track94.chance law (E i) ≤ δ) → RhoFloor.Track94.chance law bad ≤ ↑s.card * δ
@RhoFloor.Track94.fourier_average : ∀ {Ω C : Type} [inst : Fintype Ω] [inst_1 : Fintype C] [inst_2 : AddCommGroup C]
  (law : Ω → ℚ),
  (∀ (x : Ω), 0 ≤ law x) →
    ∑ x, law x = 1 →
      ∀ (test : Ω → C → RhoFloor.Track67.B) (bad : Ω → Prop),
        (∀ (x : Ω) (a b : C), test x (a + b) = test x a + test x b) →
          (∀ (x : Ω), bad x → ∀ (a : C), test x a = 0) →
            ∀ {δ : ℚ},
              0 ≤ δ →
                (∀ (a : C), a ≠ 0 → ∑ x, law x * RhoFloor.Track94.paritySign (test x a) ≤ δ) →
                  RhoFloor.Track94.chance law bad ≤ 1 / ↑(Fintype.card C) + δ
@RhoFloor.Track94.conditional_bias : ∀ {Ω : Type} [inst : Fintype Ω] (law err : Ω → ℚ),
  (∀ (x : Ω), 0 ≤ law x) →
    ∑ x, law x = 1 →
      ∀ (empty full : Ω → Prop) {δ a b : ℚ},
        RhoFloor.Track94.chance law empty ≤ a →
          RhoFloor.Track94.chance law full ≤ b →
            (∀ (x : Ω), |err x| ≤ 1) →
              (∀ (x : Ω), ¬empty x → ¬full x → |err x| ≤ δ) → 0 ≤ δ → |∑ x, law x * err x| ≤ a + b + δ
@RhoFloor.Track94.cheap_flat : ∀ {n k : ℕ} (x : RhoFloor.Track67.Cube n)
  {f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)},
  RhoFloor.Track67.Cheap (RhoFloor.Track67.inputs n) k f →
    f ∈ RhoFloor.Track67.inputs n ^ (k + 1) ∧
      ∃ K, n ≤ Module.finrank RhoFloor.Track67.B ↥K + k + 1 ∧ ∀ v ∈ K, f (x + v) = f x
@RhoFloor.Track94.graph_recovery : ∀ {m b : ℕ} (f : RhoFloor.Track67.Cube m → RhoFloor.Track67.Cube b)
  (x : RhoFloor.Track67.Cube m × RhoFloor.Track67.Cube b), x.2 = ((RhoFloor.Track94.labelGraph f) x).2 + f x.1
@RhoFloor.Track94.graph_rank : ∀ {m b : ℕ} {J : Type} [inst : Fintype J]
  (f : RhoFloor.Track67.Cube m → RhoFloor.Track67.Cube b)
  (A : RhoFloor.Track67.Cube b → Equiv.Perm (RhoFloor.Track67.Cube m)) (labels : J ↪ RhoFloor.Track67.Cube b)
  (ball : Finset (RhoFloor.Track67.Cube m)),
  (Finset.image (fun t => (Equiv.symm (RhoFloor.Track94.labelGraph f)) ((Equiv.symm (A (labels t.1))) ↑t.2, labels t.1))
        Finset.univ).card =
    Fintype.card J * ball.card
@RhoFloor.Track94.chart_population : ∀ {b q t H S M w N r d : ℕ},
  S = 2 * q * t →
    H = q * t → N = M + b → r = w + b * d → S = 2 * H ∧ 2 ^ (r + 1) * 2 ^ (N - w) ≥ 2 * 2 ^ b * 2 ^ M * 2 ^ (b * d)
@RhoFloor.Track94.chart_miss : ∀ {I Ω : Type} [inst : Fintype I] [inst_1 : Fintype Ω] (law : Ω → ℚ),
  (∀ (x : Ω), 0 ≤ law x) →
    ∀ (X : Ω → I → ℚ) (p : I → ℚ) (miss : Finset Ω),
      (∀ x ∈ miss, ∀ (i : I), X x i = 0) →
        (∀ (i j : I), ∑ x, law x * ((X x i - p i) * (X x j - p j)) ≤ if i = j then p i else 0) →
          0 < ∑ i, p i → ∑ x ∈ miss, law x ≤ 1 / ∑ i, p i
@RhoFloor.Track94.independent_charts : ∀ {q N : ℕ} {miss good bad : ℚ},
  1 / 4 ≤ good →
    miss ≤ 1 / 20 → 16 * N ^ 2 ≤ q → bad ≤ (1 - (good - miss)) ^ q → good - miss ≤ 1 → bad ≤ (1 / 2) ^ (5 * N ^ 2)
@RhoFloor.Track94.global_rate : ∀ {N r w b d k T e c ρ : ℚ},
  r = w + b * d →
    k = N - r - 2 →
      2 * N + k - r - 2 ≤ T → w ≤ ρ * N + e → b * d ≤ c → 3 * N - 2 * r - 4 ≤ T ∧ (3 - 2 * ρ) * N - 2 * (e + c) - 4 ≤ T
@RhoFloor.Track94.affine_pairs : ∀ {m : ℕ}
  [inst : Fintype (RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube m)]
  (x y : RhoFloor.Track67.Cube m),
  x ≠ y →
    ∀ (f g : RhoFloor.Track67.Cube m → ℚ),
      (∑ z, f (z.1 x + z.2) * g (z.1 y + z.2)) /
          ↑(Fintype.card
              ((RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube m) × RhoFloor.Track67.Cube m)) =
        (∑ v, f v) / ↑(Fintype.card (RhoFloor.Track67.Cube m)) *
          ((∑ v, g v) / ↑(Fintype.card (RhoFloor.Track67.Cube m)))
@RhoFloor.Track94.affine_hit : ∀ {m : ℕ} {I : Type} [inst : Fintype I]
  [inst_1 : Fintype (RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube m)]
  (u : I → RhoFloor.Track67.Cube m),
  Function.Injective u →
    ∀ (ball : Finset (RhoFloor.Track67.Cube m)),
      0 < Fintype.card I →
        ball.Nonempty →
          let D := (RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube m) × RhoFloor.Track67.Cube m;
          have miss := {z | ∀ (i : I), z.1 (u i) + z.2 ∉ ball};
          ↑miss.card / ↑(Fintype.card D) ≤
            1 / (↑(Fintype.card I) * (↑ball.card / ↑(Fintype.card (RhoFloor.Track67.Cube m))))
@RhoFloor.Track94.weighted_error : ∀ {P : Type} [inst : Fintype P] (p f : P → ℚ),
  (∀ (i : P), 0 ≤ p i) → ∑ i, p i = 1 → ∀ {ε : ℚ}, (∀ (i : P), |f i| ≤ ε) → |∑ i, p i * f i| ≤ ε
@RhoFloor.Track94.invisible : ∀ {P V : Type} [inst : Fintype P] [inst_1 : Fintype V] {L : ℕ} [inst_2 : AddCommGroup V]
  [inst_3 : Module RhoFloor.Track67.B V] (W : Submodule RhoFloor.Track67.B (RhoFloor.Track67.Cube L))
  (A : V →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube L) (c : P → RhoFloor.Track67.Cube L) (p : P → ℚ) (δ : P → V → ℚ)
  (test : RhoFloor.Track67.Cube L → ℚ),
  (∀ (x : P), ∑ v, δ x v = 0) → A.range ≤ W → RhoFloor.Track94.shiftError W A c p δ test = 0
@RhoFloor.Track94.adaptive_step : ∀ {P V : Type} [inst : Fintype P] [inst_1 : Fintype V] {L : ℕ}
  [inst_2 : AddCommGroup V] [inst_3 : Module RhoFloor.Track67.B V]
  (W : Submodule RhoFloor.Track67.B (RhoFloor.Track67.Cube L)) (A : V →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube L)
  (c : P → RhoFloor.Track67.Cube L) (p : P → ℚ) (δ : P → V → ℚ) (test : RhoFloor.Track67.Cube L → ℚ),
  (∀ (i : P), 0 ≤ p i) →
    ∑ i, p i = 1 →
      (∀ (x : P), ∑ v, δ x v = 0) →
        ∀ {ε : ℚ},
          0 ≤ ε →
            (∀ (x : P) (w : ↥W), |∑ v, δ x v * test (c x + A v + ↑w)| ≤ ε) →
              |RhoFloor.Track94.shiftError W A c p δ test| + ↑(Module.finrank RhoFloor.Track67.B ↥W) * ε ≤
                ↑(Module.finrank RhoFloor.Track67.B ↥(W ⊔ A.range)) * ε
@RhoFloor.Track94.suffix_hybrid : ∀ {P V : Type} [inst : Fintype P] [inst_1 : Fintype V] {L : ℕ}
  [inst_2 : AddCommGroup V] [inst_3 : Module RhoFloor.Track67.B V] (m : ℕ)
  (W : ℕ → Submodule RhoFloor.Track67.B (RhoFloor.Track67.Cube L))
  (A : ℕ → V →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube L) (c : ℕ → P → RhoFloor.Track67.Cube L) (p : ℕ → P → ℚ)
  (δ : ℕ → P → V → ℚ) (test : RhoFloor.Track67.Cube L → ℚ) (H : ℕ → ℚ),
  (∀ i < m, W i = W (i + 1) ⊔ (A i).range) →
    (∀ i < m, H (i + 1) - H i = RhoFloor.Track94.shiftError (W (i + 1)) (A i) (c i) (p i) (δ i) test) →
      (∀ (i : ℕ) (x : P), 0 ≤ p i x) →
        (∀ (i : ℕ), ∑ x, p i x = 1) →
          (∀ (i : ℕ) (x : P), ∑ v, δ i x v = 0) →
            ∀ {ε : ℚ},
              0 ≤ ε →
                (∀ i < m, ∀ (x : P) (w : ↥(W (i + 1))), |∑ v, δ i x v * test (c i x + (A i) v + ↑w)| ≤ ε) →
                  |H m - H 0| ≤ ↑L * ε
@RhoFloor.Track94.switched_moment : ∀ {I : Type} [inst : Fintype I] {n : ℕ}
  (Q : Option I × Bool ≃ RhoFloor.Track67.Cube n) (b : RhoFloor.Track67.Word I)
  (f h : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
  (RhoFloor.Track67.moment f) (h ∘ ⇑(RhoFloor.Track94.switched Q b)) =
    (RhoFloor.Track67.moment f) h + ∑ i, RhoFloor.Track94.active Q f h i * RhoFloor.Track94.completed b i
@RhoFloor.Track94.field_masks : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K]
  [inst_2 : Algebra RhoFloor.Track67.B K] {t : ℕ} (lin : K →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
  (∃ x, lin x = 1) →
    RhoFloor.Track94.MaskLaw (fun x => 1 / ↑(Fintype.card K) ^ 2) (fun z i => lin (z.2 * z.1 ^ ↑i))
      (↑(t + 1 - 2) / ↑(Fintype.card K))
@RhoFloor.Track94.matching_bias : ∀ {I Ω Y : Type} [inst : Fintype I] [inst_1 : Fintype Ω] [inst_2 : Fintype Y] {n : ℕ}
  (p : Ω → ℚ) (q : Y → ℚ) (Q : Ω → Option I × Bool ≃ RhoFloor.Track67.Cube n) (b : Y → RhoFloor.Track67.Word I)
  (f h : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
  (∀ (x : Ω), 0 ≤ p x) →
    ∑ x, p x = 1 →
      (∀ (y : Y), 0 ≤ q y) →
        ∑ y, q y = 1 →
          ∀ {δ ε : ℚ},
            0 ≤ δ →
              RhoFloor.Track94.MaskLaw q b δ →
                (RhoFloor.Track94.chance p fun x => RhoFloor.Track94.active (Q x) f h = 0) ≤ ε →
                  (RhoFloor.Track94.chance p fun x => RhoFloor.Track94.active (Q x) f h = 1) ≤ ε →
                    |∑ z,
                          p z.1 * q z.2 *
                            RhoFloor.Track94.paritySign
                              ((RhoFloor.Track67.moment f) (h ∘ ⇑(RhoFloor.Track94.switched (Q z.1) (b z.2))))| ≤
                      ε + ε + δ
@RhoFloor.Track94.crossing_law : ∀ {I Y : Type} [inst : Fintype I] [inst_1 : Fintype Y] {n : ℕ} (q : Y → ℚ)
  (Q : Option I × Bool ≃ RhoFloor.Track67.Cube n) (b : Y → RhoFloor.Track67.Word I)
  (h g : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
  (∀ (y : Y), 0 ≤ q y) →
    ∑ y, q y = 1 →
      ∀ {δ : ℚ},
        0 ≤ δ →
          RhoFloor.Track94.MaskLaw q b δ →
            ∀ (S : Finset (Option I)),
              S ≠ Finset.univ →
                (∀ i ∈ S, h (Q (i, false)) ≠ h (Q (i, true))) →
                  (RhoFloor.Track94.chance q fun y => h ∘ ⇑(RhoFloor.Track94.switched Q (b y)) = g) ≤ 1 / 2 ^ S.card + δ
@RhoFloor.Track94.matching_agreement : ∀ {I Ω Y : Type} [inst : Fintype I] [inst_1 : Fintype Ω] [inst_2 : Fintype Y]
  {n : ℕ} (p : Ω → ℚ) (q : Y → ℚ) (Q : Ω → Option I × Bool ≃ RhoFloor.Track67.Cube n) (b : Y → RhoFloor.Track67.Word I)
  (h g : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
  (∀ (x : Ω), 0 ≤ p x) →
    ∑ x, p x = 1 →
      (∀ (y : Y), 0 ≤ q y) →
        ∑ y, q y = 1 →
          ∀ {δ ε : ℚ},
            0 ≤ δ →
              RhoFloor.Track94.MaskLaw q b δ →
                ∀ (S : Ω → Finset (Option I)),
                  (∀ (x : Ω), S x ≠ Finset.univ) →
                    (∀ (x : Ω), ∀ i ∈ S x, h ((Q x) (i, false)) ≠ h ((Q x) (i, true))) →
                      ∑ x, p x * (1 / 2 ^ (S x).card) ≤ ε →
                        (RhoFloor.Track94.chance (fun z => p z.1 * q z.2) fun z =>
                            h ∘ ⇑(RhoFloor.Track94.switched (Q z.1) (b z.2)) = g) ≤
                          ε + δ
@RhoFloor.Track94.involution_prices : ∀ {I Ω Y : Type} [inst : Fintype I] [inst_1 : Fintype Ω] [inst_2 : Fintype Y]
  {n : ℕ} [DecidableEq I] {A s : ℕ} (p : Ω → ℚ) (q : Y → ℚ) (Q : Ω → Option I × Bool ≃ RhoFloor.Track67.Cube n)
  (b : Y → RhoFloor.Track67.Word I),
  (∀ (x : Ω), 0 ≤ p x) →
    ∑ x, p x = 1 →
      (∀ (y : Y), 0 ≤ q y) →
        ∑ y, q y = 1 →
          10 ≤ n →
            4 * n ^ 2 ≤ n.choose 3 →
              0 < A →
                4 * n ^ 2 ≤ 10 * A →
                  2 * Nat.clog 2 n + 6 ≤ n →
                    1 + Nat.clog 2 (32 * A) ≤ n →
                      RhoFloor.Track72.bits n 1 (n - 1 - Nat.clog 2 (32 * A)) + RhoFloor.Track72.bits n 1 s ≤ A →
                        RhoFloor.Track94.MaskLaw q b ((1 / 2) ^ (10 * A)) →
                          (∀ h ∈ RhoFloor.Track87.pool n (n - (2 * Nat.clog 2 n + 6)),
                              ∀ (a : RhoFloor.Track87.Coeffs n),
                                a ≠ 0 →
                                  ∀ (t : RhoFloor.Track67.B),
                                    (RhoFloor.Track94.chance p fun x =>
                                        RhoFloor.Track94.active (Q x) (RhoFloor.Track87.cubicWord a) h = fun x => t) ≤
                                      (1 / 2) ^ (4 * n ^ 2) + (1 / 2) ^ (10 * A)) →
                            (∀ h ∈ RhoFloor.Track87.pool n (n - 1 - Nat.clog 2 (32 * A)),
                                ∃ S,
                                  (∀ (x : Ω), S x ≠ Finset.univ) ∧
                                    (∀ (x : Ω), ∀ i ∈ S x, h ((Q x) (i, false)) ≠ h ((Q x) (i, true))) ∧
                                      ∑ x, p x * (1 / 2 ^ (S x).card) ≤ (4 / 5) ^ (32 * A) + (1 / 2) ^ (10 * A)) →
                              ∃ x y,
                                have P := RhoFloor.Track94.switched (Q x) (b y);
                                Equiv.Perm.sign P = 1 ∧
                                  Function.Involutive ⇑P ∧
                                    3 * n - 2 * Nat.clog 2 n - 11 ≤ RhoFloor.Track67.Tclean P ∧
                                      s + 2 * n - 1 - Nat.clog 2 (32 * A) ≤ RhoFloor.Track67.Tclean P ∧
                                        s < RhoFloor.Track67.MC ⇑P
@RhoFloor.Track94.cubic_expansion : ∀ {n : ℕ} (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n))
  (a : RhoFloor.Track87.Coeffs n),
  RhoFloor.Track94.cubics f a = (RhoFloor.Track67.moment (RhoFloor.Track87.cubicWord a)) f
@RhoFloor.Track94.cubic_failure : ∀ {n k : ℕ} {Ω : Type} [inst : Fintype Ω] (law : Ω → ℚ)
  (P : Ω → Equiv.Perm (RhoFloor.Track67.Cube n)),
  (∀ (i : Ω), 0 ≤ law i) →
    ∑ i, law i = 1 →
      ∀ {δ : ℚ},
        0 ≤ δ →
          (∀ h ∈ RhoFloor.Track87.pool n k,
              ∀ (a : RhoFloor.Track87.Coeffs n),
                a ≠ 0 →
                  ∑ i,
                      law i *
                        RhoFloor.Track94.paritySign
                          ((RhoFloor.Track67.moment (RhoFloor.Track87.cubicWord a)) (h ∘ ⇑(P i))) ≤
                    δ) →
            (RhoFloor.Track94.chance law fun i => ¬RhoFloor.Track67.Layout.Detects (P i) 3 k) ≤
              2 ^ RhoFloor.Track72.bits n 1 k * (1 / 2 ^ n.choose 3 + δ)
@RhoFloor.Track94.program_failure : ∀ {n s k : ℕ} {Ω : Type} [inst : Fintype Ω] (law : Ω → ℚ)
  (P : Ω → Equiv.Perm (RhoFloor.Track67.Cube n)),
  (∀ (i : Ω), 0 ≤ law i) →
    ∀ {δ : ℚ},
      0 ≤ δ →
        (∀ h ∈ RhoFloor.Track87.pool n k,
            ∀ g ∈ RhoFloor.Track87.pool n s, (RhoFloor.Track94.chance law fun i => h ∘ ⇑(P i) = g) ≤ δ) →
          (RhoFloor.Track94.chance law fun i => ¬RhoFloor.Track67.Separated (P i) s k) ≤
            2 ^ (RhoFloor.Track72.bits n 1 k + RhoFloor.Track72.bits n 1 s) * δ
@RhoFloor.Track94.combined_clean : ∀ {n s : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)) (A : ℕ),
  2 * Nat.clog 2 n + 6 ≤ n →
    1 + Nat.clog 2 (32 * A) ≤ n →
      RhoFloor.Track67.Layout.Detects F 3 (n - (2 * Nat.clog 2 n + 6)) →
        RhoFloor.Track67.Separated F s (n - 1 - Nat.clog 2 (32 * A)) →
          3 * n - 2 * Nat.clog 2 n - 11 ≤ RhoFloor.Track67.Tclean F ∧
            s + 2 * n - 1 - Nat.clog 2 (32 * A) ≤ RhoFloor.Track67.Tclean F ∧ s < RhoFloor.Track67.MC ⇑F
@RhoFloor.Track94.same_key : ∀ {n s k : ℕ} {Ω : Type} [inst : Fintype Ω] {j : ℕ} (law : Ω → ℚ)
  (P : Ω → Equiv.Perm (RhoFloor.Track67.Cube n)),
  (∀ (i : Ω), 0 ≤ law i) →
    ∑ i, law i = 1 →
      ∀ {δ ε : ℚ},
        (RhoFloor.Track94.chance law fun i => ¬RhoFloor.Track67.Layout.Detects (P i) 3 k) ≤ δ →
          (RhoFloor.Track94.chance law fun i => ¬RhoFloor.Track67.Separated (P i) s j) ≤ ε →
            δ + ε < 1 → ∃ i, RhoFloor.Track67.Layout.Detects (P i) 3 k ∧ RhoFloor.Track67.Separated (P i) s j
RhoFloor.Track94.checked_log : ∀ (x : ℚ) (e k : ℕ) (lo hi : ℚ),
  RhoFloor.Track94.checkLog x e k lo hi → ↑lo ≤ Real.log ↑x + ↑e * Real.log 2 ∧ Real.log ↑x + ↑e * Real.log 2 ≤ ↑hi
RhoFloor.Track94.log_two_bounds : 0.69314718055 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.69314718057
RhoFloor.Track94.eliminate_last : ∀ (m : ℕ) (s : Finset ℕ) (last : Bool),
  s ⊆ Finset.range (m - 1) →
    (last = false → s.Nonempty) →
      (last = true → s ≠ Finset.range (m - 1)) →
        ∃ t,
          t.Nonempty ∧
            t ⊆ Finset.range (m - 1) ∧
              ∀ (b : ℕ → RhoFloor.Track67.B), RhoFloor.Track94.selectedParity m s last b = ∑ i ∈ t, b i
@RhoFloor.Track94.all_proper_masks : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K]
  [inst_2 : Algebra RhoFloor.Track67.B K] (lin : K →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
  (∃ x, lin x = 1) →
    ∀ (m : ℕ) (s : Finset ℕ) (last : Bool),
      s ⊆ Finset.range (m - 1) →
        (last = false → s.Nonempty) →
          (last = true → s ≠ Finset.range (m - 1)) →
            |(∑ z,
                    ∑ v,
                      RhoFloor.Track94.paritySign (RhoFloor.Track94.selectedParity m s last fun i => lin (v * z ^ i))) /
                  ↑(Fintype.card K) ^ 2| ≤
              ↑(m - 2) / ↑(Fintype.card K)
RhoFloor.Track94.crossing_forces : ∀ (u v c t : RhoFloor.Track67.B), u ≠ v → u + t * (u + v) = c → t = c + u
@RhoFloor.Track94.prescriptions : ∀ {I Ω : Type} [inst : Fintype I] [inst_1 : Fintype Ω] (p : Ω → ℚ),
  (∀ (x : Ω), 0 ≤ p x) →
    ∑ x, p x = 1 →
      ∀ (b : Ω → RhoFloor.Track67.Word I) (desired : RhoFloor.Track67.Word I) {δ : ℚ},
        0 ≤ δ →
          (∀ (a : RhoFloor.Track67.Word I), a ≠ 0 → |∑ x, p x * RhoFloor.Track94.paritySign (∑ i, a i * b x i)| ≤ δ) →
            (RhoFloor.Track94.chance p fun x => b x = desired) ≤ 1 / 2 ^ Fintype.card I + δ
RhoFloor.Track94.recurrence_constants : 0.89 / 0.9 + 1e-3 / 0.9 ^ 2 = 401 / 405 ∧
  0.996 / 0.998 + 1e-4 / 0.998 ^ 2 = 248527 / 249001 ∧ (1 - 0.49 / 2) / 0.8 + 1e-3 / 0.8 ^ 2 = 121 / 128
RhoFloor.Track94.matching_induction : ∀ (U : ℕ → ℚ) {x y r : ℚ},
  U 0 ≤ 1 →
    U 1 ≤ r →
      (∀ (n : ℕ), U (n + 2) ≤ x * U (n + 1) + y * U n) →
        0 ≤ x → 0 ≤ y → 0 ≤ r → x * r + y ≤ r ^ 2 → ∀ (n : ℕ), U n ≤ r ^ n
RhoFloor.Track94.crossing_pairs : ∀ (U : ℕ → ℚ) (A : ℕ),
  U 0 ≤ 1 →
    U 1 ≤ 1 - 0.49 / 2 →
      (∀ (n : ℕ), U (n + 2) ≤ (1 - 0.49 / 2) * U (n + 1) + 1e-3 * U n) →
        U (32 * A) ≤ (4 / 5) ^ (32 * A) ∧ U (32 * A) ≤ (1 / 2) ^ (10 * A)
RhoFloor.Track94.cubic_match : ∀ (U V : ℕ → ℚ) (n : ℕ),
  U 0 ≤ 1 →
    U 1 ≤ 0.89 →
      (∀ (i : ℕ), U (i + 2) ≤ 0.89 * U (i + 1) + 1e-3 * U i) →
        V 0 ≤ 1 →
          V 1 ≤ 0.996 →
            (∀ (i : ℕ), V (i + 2) ≤ 0.996 * V (i + 1) + 1e-4 * V i) →
              U (32 * n ^ 2) ≤ (1 / 2) ^ (4 * n ^ 2) ∧ V (2048 * n ^ 2) ≤ (1 / 2) ^ (4 * n ^ 2)
@RhoFloor.Track94.opposite_cells : ∀ {a b c d t : ℚ},
  2 * t ≤ a + b → 2 * t ≤ c + d → 2 * t ≤ a + c → 2 * t ≤ b + d → t ≤ a ∧ t ≤ d ∨ t ≤ b ∧ t ≤ c
@RhoFloor.Track94.long_failure : ∀ {A : ℕ},
  2 ^ A * ((4 / 5) ^ (32 * A) + 2 * (1 / 2) ^ (10 * A)) ≤ 3 * (1 / 2) ^ (9 * A)
@RhoFloor.Track94.bernoulli_power : ∀ {p : ℚ}, 0 ≤ p → p ≤ 1 → ∀ {d : ℕ}, 2 ≤ d → |RhoFloor.Track94.bm p d| ≤ p
@RhoFloor.Track94.centered_moment : ∀ {I Ω : Type} [inst : Fintype I] [inst_1 : Fintype Ω] {m : ℕ} (p : I → ℚ),
  (∀ (i : I), 0 ≤ p i) →
    (∀ (i : I), p i ≤ 1) →
      0 < m →
        ∀ (law : Ω → ℚ) (X : Ω → I → ℚ),
          (∀ (f : Fin m → I),
              ∑ x, law x * ∏ j, (X x (f j) - p (f j)) =
                ∏ i ∈ Finset.image f Finset.univ, RhoFloor.Track94.bm (p i) {j | f j = i}.card) →
            ∑ x, law x * (∑ i, X x i - ∑ i, p i) ^ m ≤ ↑m ^ m * max 1 ((∑ i, p i) ^ (m / 2))
@RhoFloor.Track94.even_matching : ∀ {I X : Type} [inst : Fintype I] [inst_1 : Fintype X] [inst_2 : DecidableEq X]
  [DecidableEq I] (Q : Option I × Bool ≃ X) (p : I → RhoFloor.Track67.B),
  have b := fun i => i.elim (∑ j, p j) p;
  have P := Q.permCongr (Equiv.prodCongrRight fun i => RhoFloor.Track94.slot (b i));
  Equiv.Perm.sign P = 1 ∧ Function.Involutive ⇑P
RhoFloor.Track94.active_pair : ∀ (a b u v t : RhoFloor.Track67.B),
  a * (u + t * (u + v)) + b * (v + t * (u + v)) = a * u + b * v + t * ((a + b) * (u + v))
RhoFloor.Track94.parity_add : ∀ (a b : RhoFloor.Track67.B),
  RhoFloor.Track94.paritySign (a + b) = RhoFloor.Track94.paritySign a * RhoFloor.Track94.paritySign b
@RhoFloor.Track94.cancel_seed : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K]
  [inst_2 : Algebra RhoFloor.Track67.B K] (lin : K →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
  (∃ x, lin x = 1) → ∀ {a : K}, a ≠ 0 → ∑ v, RhoFloor.Track94.paritySign (lin (v * a)) = 0
@RhoFloor.Track94.orientation_bias : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K]
  [inst_2 : Algebra RhoFloor.Track67.B K] (lin : K →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
  (∃ x, lin x = 1) →
    ∀ (s : Finset ℕ),
      s.Nonempty →
        ∀ {m : ℕ},
          (∀ i ∈ s, i ≤ m - 2) →
            have p := ∑ i ∈ s, Polynomial.X ^ i;
            |(∑ z, ∑ v, RhoFloor.Track94.paritySign (lin (v * Polynomial.eval z p))) / ↑(Fintype.card K) ^ 2| ≤
              ↑(m - 2) / ↑(Fintype.card K)
@RhoFloor.Track94.bias_width : ∀ {m n b : ℕ}, m ≤ 2 ^ n → ↑(m - 2) / 2 ^ (n + b + 1) < 1 / 2 ^ b
@RhoFloor.Track94.cubic_loss : ∀ {n k : ℕ},
  10 ≤ n →
    k ≤ n →
      4 * n ^ 2 ≤ n.choose 3 →
        ∀ {b : ℕ},
          4 * n ^ 2 ≤ b →
            2 ^ RhoFloor.Track72.bits n 1 k * (1 / 2 ^ n.choose 3 + (2 * (1 / 2) ^ (4 * n ^ 2) + 3 * (1 / 2) ^ b)) ≤
              6 * (1 / 2) ^ (n ^ 2 / 2)
@RhoFloor.Track94.key_rates : ∀ {Ω : Type} [inst : Fintype Ω] {n s k j A : ℕ} (law : Ω → ℚ)
  (P : Ω → Equiv.Perm (RhoFloor.Track67.Cube n)),
  (∀ (i : Ω), 0 ≤ law i) →
    ∑ i, law i = 1 →
      10 ≤ n →
        k ≤ n →
          4 * n ^ 2 ≤ n.choose 3 →
            RhoFloor.Track72.bits n 1 j + RhoFloor.Track72.bits n 1 s ≤ A →
              4 * n ^ 2 ≤ 10 * A →
                (∀ h ∈ RhoFloor.Track87.pool n k,
                    ∀ (a : RhoFloor.Track87.Coeffs n),
                      a ≠ 0 →
                        ∑ i,
                            law i *
                              RhoFloor.Track94.paritySign
                                ((RhoFloor.Track67.moment (RhoFloor.Track87.cubicWord a)) (h ∘ ⇑(P i))) ≤
                          2 * (1 / 2) ^ (4 * n ^ 2) + 3 * (1 / 2) ^ (10 * A)) →
                  (∀ h ∈ RhoFloor.Track87.pool n j,
                      ∀ g ∈ RhoFloor.Track87.pool n s,
                        (RhoFloor.Track94.chance law fun i => h ∘ ⇑(P i) = g) ≤
                          (4 / 5) ^ (32 * A) + 2 * (1 / 2) ^ (10 * A)) →
                    (RhoFloor.Track94.chance law fun i => ¬RhoFloor.Track67.Layout.Detects (P i) 3 k) ≤
                        6 * (1 / 2) ^ (n ^ 2 / 2) ∧
                      (RhoFloor.Track94.chance law fun i => ¬RhoFloor.Track67.Separated (P i) s j) ≤
                        3 * (1 / 2) ^ (9 * A)
@RhoFloor.Track94.key_conclusion : ∀ {Ω : Type} [inst : Fintype Ω] {n s A : ℕ} (law : Ω → ℚ)
  (P : Ω → Equiv.Perm (RhoFloor.Track67.Cube n)),
  (∀ (i : Ω), 0 ≤ law i) →
    ∑ i, law i = 1 →
      2 * Nat.clog 2 n + 6 ≤ n →
        1 + Nat.clog 2 (32 * A) ≤ n →
          0 < A →
            (RhoFloor.Track94.chance law fun i =>
                  ¬RhoFloor.Track67.Layout.Detects (P i) 3 (n - (2 * Nat.clog 2 n + 6))) ≤
                6 * (1 / 2) ^ (n ^ 2 / 2) →
              (RhoFloor.Track94.chance law fun i => ¬RhoFloor.Track67.Separated (P i) s (n - 1 - Nat.clog 2 (32 * A))) ≤
                  3 * (1 / 2) ^ (9 * A) →
                ∃ i,
                  3 * n - 2 * Nat.clog 2 n - 11 ≤ RhoFloor.Track67.Tclean (P i) ∧
                    s + 2 * n - 1 - Nat.clog 2 (32 * A) ≤ RhoFloor.Track67.Tclean (P i) ∧ s < RhoFloor.Track67.MC ⇑(P i)
@RhoFloor.Track94.rank_deficit : ∀ {n b : ℕ} (col : RhoFloor.Track67.Cube n → RhoFloor.Track67.Cube b)
  (basis : Fin b → RhoFloor.Track67.Cube n),
  (∀ (z : RhoFloor.Track67.Cube n), LinearIndependent RhoFloor.Track67.B fun i => col (z + basis i)) →
    ∀ (P : Submodule RhoFloor.Track67.B (RhoFloor.Track67.Cube b)),
      0 < b →
        have I := ↑b - ↑(Module.finrank RhoFloor.Track67.B ↥P);
        (∑ z, (I - if col z ∉ P then 1 else 0)) / ↑(Fintype.card (RhoFloor.Track67.Cube n)) ≤ (1 - 1 / ↑b) * I
@RhoFloor.Track94.coupon_iteration : ∀ {b : ℕ} (E : ℕ → ℚ),
  0 < b → E 0 = ↑b → (∀ (t : ℕ), E (t + 1) ≤ (1 - 1 / ↑b) * E t) → ∀ (t : ℕ), E t ≤ (1 - 1 / ↑b) ^ t * ↑b
@RhoFloor.Track94.normalization : ∀ {ε μ p Z V : ℚ},
  6 * ε < 1 → 0 < μ → 0 ≤ p → p ≤ 1 → |Z - μ * p| ≤ 6 * ε * μ → |V - μ| ≤ 6 * ε * μ → |Z / V - p| ≤ 12 * ε / (1 - 6 * ε)
@RhoFloor.Track94.thin_marginals : ∀ {D : ℕ → ℕ} (f a : ℕ), (∀ i < f, D i ≤ D (i + 1) + a) → D 0 ≤ D f + f * a
@RhoFloor.Track94.grade_budget : ∀ {G e n L D a m f k p δ N : ℚ},
  n = f + m →
    G ≤ e + f * L / 2 + (m * L - D) / 2 + 3 * a * m + m →
      n * L - k - 1 - f * a ≤ D →
        k ≤ p * N →
          a * n ≤ δ * N →
            0 ≤ f * a → e + m + 1 / 2 < 2 * δ * N → G ≤ e + (n * L - D) / 2 + 3 * a * m + m ∧ G < (p / 2 + 5 * δ) * N
@RhoFloor.Track94.uniform_rate : ∀ {p δ N k r T : ℚ},
  p = 2 / 3 - 12 * δ →
    p * N - 1 ≤ k → r ≤ N / 3 → 2 * N + k - r - 2 ≤ T → p / 2 + 5 * δ = 1 / 3 - δ ∧ (7 / 3 - 12 * δ) * N - 3 ≤ T
@RhoFloor.Track94.sample_cost : ∀ {M n r m : ℕ} (cost : ℕ → ℚ),
  n ≤ M → (∀ j ≤ M, cost j ≤ ↑r * ↑m) → m + r ≤ n → 4 * cost n ≤ ↑n ^ 2
RhoFloor.Track94.crossing_value : 0 < RhoFloor.Track94.optimum ∧
  RhoFloor.Track94.optimum < 1 / 2 ∧
    (1 / 2 + 7 * RhoFloor.Track94.optimum / 20) * (3 - 4 * RhoFloor.Track94.optimum) =
        2 * (1 - RhoFloor.Track94.optimum) ^ 2 ∧
      1 / 2 + 7 * RhoFloor.Track94.optimum / 20 < 0.575563
@RhoFloor.Track94.simplex_optimum : ∀ {a σ E : ℝ},
  a ≤ 1 / 2 →
    2 * E ≤ 1 + a - σ →
      6 * E ≤ 3 + 7 * σ →
        E * (3 - 4 * a) ≤ 2 * (1 - a) ^ 2 → E ≤ 1 / 2 + 7 * RhoFloor.Track94.optimum / 20 ∧ E < 0.575563
@RhoFloor.Track94.paired_rate : ∀ {s b p : ℝ},
  s ∈ Set.Icc 0 2⁻¹ →
    b ∈ Set.Icc 0 2⁻¹ →
      p * Real.log 2 ≤ Real.binEntropy s →
        p * Real.log 2 ≤ s * Real.log 2 + (1 - 2 * s) * Real.binEntropy b →
          p + s + 2 * (1 - 2 * s) * b * (1 - b) ≤ 1 → 1 + 2 * p < 2.266437
@RhoFloor.Track94.tower_irreducible : ∀ {K : Type} [inst : Field K] [CharP K 2] [Finite K]
  [inst_3 : Algebra RhoFloor.Track67.B K] (a : K),
  (Algebra.trace RhoFloor.Track67.B K) a = 1 → Irreducible (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C a)
@RhoFloor.Track94.relative_seed : ∀ {K : Type} [inst : Field K] [CharP K 2] (a : K),
  let f := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C a;
  (Algebra.trace K (AdjoinRoot f)) (a • AdjoinRoot.root f) = a
RhoFloor.Track94.tower_width : ∀ (l : ℕ),
  ∃ a,
    (∀ (x : GaloisField 2 (2 ^ l)), x ^ 2 + x ≠ a) ∧
      Nonempty (GaloisField 2 (2 ^ l) ≃ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube (2 ^ l))
@RhoFloor.Track94.combine_assoc : ∀ {R : Type} [inst : CommSemiring R] (p q r : R × R),
  RhoFloor.Track94.combine (RhoFloor.Track94.combine p q) r = RhoFloor.Track94.combine p (RhoFloor.Track94.combine q r)
@RhoFloor.Track94.power_and_sum : ∀ {R : Type} [inst : CommSemiring R] (z : R) (m n : ℕ),
  RhoFloor.Track94.combine (z ^ m, ∑ i ∈ Finset.range m, z ^ i) (z ^ n, ∑ i ∈ Finset.range n, z ^ i) =
    (z ^ (m + n), ∑ i ∈ Finset.range (m + n), z ^ i)
@RhoFloor.Track94.shear_success : ∀ {I L R A G H : Type} [inst : Fintype A] [inst_1 : Fintype G] [inst_2 : Fintype H]
  [inst_3 : AddCommGroup L] [inst_4 : AddCommGroup R] (x z : I → L × R),
  (Function.Injective fun i => (z i).2) →
    ∀ (f : A → R → L) (g : G → L → R) (h : H → R → L) (p : A → ℚ) (q : G → ℚ) (r : H → ℚ),
      (∀ (a : A), 0 ≤ p a) →
        (∀ (b : G), 0 ≤ q b) →
          (∀ (c : H), 0 ≤ r c) →
            ∀ {ξ l t : ℚ},
              0 ≤ l →
                0 ≤ t →
                  RhoFloor.Track94.tupleLaw g q I t →
                    RhoFloor.Track94.tupleLaw h r I l →
                      (1 - ξ ≤ RhoFloor.Track94.chance p fun a => Function.Injective fun i => (x i).1 + f a (x i).2) →
                        (1 - ξ) * (t * l) ≤
                          ∑ a,
                            p a *
                              ∑ b,
                                q b *
                                  RhoFloor.Track94.chance r fun c =>
                                    ∀ (i : I), (RhoFloor.Track94.triple (f a) (h c) (g b)) (x i) = z i
@RhoFloor.Track94.first_round : ∀ {I L R A : Type} [inst : Fintype A] [inst_1 : AddCommGroup L] (x : I → L × R)
  (pairs : Finset (I × I)),
  (∀ (i j : I), i ≠ j → (i, j) ∈ pairs ∨ (j, i) ∈ pairs) →
    ∀ (f : A → R → L) (p : A → ℚ),
      (∀ (a : A), 0 ≤ p a) →
        ∑ a, p a = 1 →
          ∀ {d : ℚ},
            (∀ ij ∈ pairs,
                (RhoFloor.Track94.chance p fun a => (x ij.1).1 + f a (x ij.1).2 = (x ij.2).1 + f a (x ij.2).2) ≤ d) →
              1 - ↑pairs.card * d ≤ RhoFloor.Track94.chance p fun a => Function.Injective fun i => (x i).1 + f a (x i).2
@RhoFloor.Track94.simultaneous_escape : ∀ {Ω I : Type} [inst : Fintype Ω] [inst_1 : Fintype I] (p : Ω → ℚ)
  (bad : Fin 3 → I → Ω → ℚ),
  (∀ (x : Ω), 0 ≤ p x) →
    ∑ x, p x = 1 →
      (∀ (j : Fin 3) (i : I) (x : Ω), 0 ≤ bad j i x) →
        ∀ {η ε L : ℚ},
          0 < L →
            0 < Fintype.card I →
              (∀ (j : Fin 3) (i : I), ∑ x, p x * bad j i x ≤ η + L * ε) →
                3 * (η + L * ε) < 1 / L → ∃ x, 0 < p x ∧ ∀ (j : Fin 3), ∑ i, bad j i x ≤ ↑(Fintype.card I) / L
@RhoFloor.Track94.grade_sum : ∀ {I : Type} [inst : Fintype I] (grade cod flag : I → ℚ) {D a L : ℚ},
  (∀ (i : I), grade i ≤ cod i / 2 + 3 * a + L * flag i) →
    ∑ i, cod i = ↑(Fintype.card I) * L - D →
      L * ∑ i, flag i ≤ ↑(Fintype.card I) →
        ∑ i, grade i ≤ (↑(Fintype.card I) * L - D) / 2 + 3 * a * ↑(Fintype.card I) + ↑(Fintype.card I)
@RhoFloor.Track94.actual_uniform_bound : ∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)) (δ : ℚ),
  2 * n + ⌊(2 / 3 - 12 * δ) * ↑n⌋₊ - n / 3 - 2 ≤ RhoFloor.Track67.Tclean F →
    (7 / 3 - 12 * δ) * ↑n - 3 ≤ ↑(RhoFloor.Track67.Tclean F)
@RhoFloor.Track94.center_escape : ∀ {C G τ N p δ a m n L t D k e f : ℚ},
  n = f + m →
    G ≤ e + f * L / 2 + (m * L - D) / 2 + 3 * a * m + m →
      n * L - k - 1 - f * a ≤ D →
        k ≤ p * N →
          a * n ≤ δ * N →
            0 ≤ f * a →
              e + m + 1 / 2 < 2 * δ * N →
                (n - m / L) * (L - t) ≤ C →
                  τ * N < (n - m / L) * (L - t) → p = 2 / 3 - 12 * δ → τ * N < C ∧ G < (1 / 3 - δ) * N
@RhoFloor.Track94.split_volume : ∀ {x y : ℝ} {n m : ℕ},
  0 < x →
    x ≤ y →
      y ≤ 1 / 2 →
        ∀ S ⊆ Finset.range (n + 1) ×ˢ Finset.range (m + 1),
          (∀ z ∈ S, ↑z.1 ≤ ↑n * x ∧ ↑z.1 + ↑z.2 ≤ ↑n * x + ↑m * y) →
            ∑ z ∈ S, ↑(n.choose z.1) * ↑(m.choose z.2) ≤ Real.exp (↑n * Real.binEntropy x + ↑m * Real.binEntropy y)
RhoFloor.Track94.grade2_certificate : RhoFloor.Track94.checkRows 2 704807936 RhoFloor.Track94.rows2 = true
RhoFloor.Track94.grade3_certificate : RhoFloor.Track94.checkRows 3 4294901480 RhoFloor.Track94.rows3 = true
RhoFloor.Track94.grade5_certificate : RhoFloor.Track94.checkRows 5 4294967295 RhoFloor.Track94.rows5 = true
RhoFloor.Track94.grade_counts : RhoFloor.Track94.rows2.length = 6 ∧
  RhoFloor.Track94.rows2.length + RhoFloor.Track94.rows3.length = 26 ∧
    RhoFloor.Track94.rows2.length + RhoFloor.Track94.rows3.length + RhoFloor.Track94.rows5.length = 32 ∧
      RhoFloor.Track94.rows2.length ^ 2 = 36 ∧
        RhoFloor.Track94.rows2.length ^ 2 + 2 * RhoFloor.Track94.rows2.length * RhoFloor.Track94.rows3.length = 276 ∧
          (RhoFloor.Track94.rows2.length + RhoFloor.Track94.rows3.length) ^ 2 = 676
@RhoFloor.Track94.sixteen_bias : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K]
  [inst_2 : Algebra RhoFloor.Track67.B K],
  Fintype.card K = 16 →
    ∀ (lin : K →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
      (∃ x, lin x = 1) →
        ∀ (s : Finset ℕ),
          s.Nonempty →
            (∀ i ∈ s, i ≤ 6) →
              have p := ∑ i ∈ s, Polynomial.X ^ i;
              |(∑ z, ∑ v, RhoFloor.Track94.paritySign (lin (v * Polynomial.eval z p))) / 16 ^ 2| ≤ 3 / 8
```
