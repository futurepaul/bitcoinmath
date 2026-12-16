# Proof draft for Track 103

This document follows [Seam 21B](../../blueprints/seam_21b_breaking_sqrtlog_and_ports_clock_wall/SEAM_REPORT.md).
The [brief](BRIEF.md) gives the exact Lean statements in capstone order.
The [verification record](TRACK103_LEAN_STATUS.md) identifies the frozen
inputs and the commands. The upstream articles and their line references
are those in §§0 and 5.2 of the frozen report. No online reference,
numerical oracle or probe is needed to elaborate the proofs.

The mathematical interfaces matter. A hypothesis about a spectral class
or network construction has to hold in the intended model to apply the
corresponding implication. All finite combinatorics and real inequalities
below use Mathlib. We also use the existing Track 101 library in this
checkout for its precise deterministic language, parity and certificate
lemmas, energy estimates and batch substitution.

## 1. Exterior prices and routing

[Exterior](../../../RhoFloor/Frontier/Track103Exterior.lean) and
[Bridge](../../../RhoFloor/Frontier/Track103Bridge.lean) treat a table as an
element of an arbitrary type $T$. For a fixed table, put every leg at $z$,
where its price is at most zero. Induct over a finite subset of moved legs.
Immediately before moving a fresh leg its location is still $z$. One
application of the transport inequality for the actual old and new
locations adds $d(x_i,z)$. Unmoved legs represent pins at the center.

For each input $i$ the translation parameter indexes a permutation
$\sigma_i$ of output sites. Swapping the sums over $a$ and $i$ and using
that permutation gives
\[
 \sum_a\sum_i d(x_i,y_{\sigma_i(a)})
 =\sum_j\sum_i d(x_i,y_j).
\]
If each left-hand bill is at most $C$, some column costs at most $C$.
Nonnegativity allows an arbitrary subset of input sites. The same column
works for every table and every eligible price functional for this
placement. The fixed graph in `universal_proxy` precedes the placement
quantifier. Its volume and the translation bills are the Fourier upper
bound and wire-price inputs. Here $C$ in the volume estimate is the
constant for a fixed positive slack $\tau$.

Consequently changing the exterior table to a non-permutation relation,
a conjunction on several lists or a convolution on a noncommutative group
does not change this test. The group operation of the target never enters
the proof. `aggregate` allows nonnegative combinations with per-edge
budgets. The graph need only pass price tests. No arbitrary table is
installed inside it. The witness `cut_tensor` uses equality on two bits,
a genuine unit price across the cut and both Boolean shifts.

For routing, `ball_bill` derives the row distance lower bound from the
small-ball count. `fractional_bill` sums path lengths with nonnegative
weights of row sum one for each demand, applies the same permutation
identity, and cancels the number of shifts. With radius $r$ and $N$
terminals this forces congestion times edge count at least $rN/2$.
The metric ball estimate and congestion-to-total-load comparison are
explicit inputs. A price comparison alone does not supply labeled paths.

## 2. Compact separation and all finite moments

[Game](../../../RhoFloor/Frontier/Track103Game.lean) proves compactness
and convexity of finite laws and applies Mathlib's real Sion saddle point
theorem to continuous, separately linear payoffs. The saddle point
argument uses the actual compact sets, so strict positivity is preserved
without an exchange of pointwise and uniform quantifiers.

[Entropy](../../../RhoFloor/Frontier/Track103Entropy.lean) uses natural-log
entropy internally. The atom cap $\eta_{ij}\le 2/(rq)$ implies
$H(\eta)\ge\ln(rq/2)$. The first marginal has entropy at most $\ln r$,
proved by the tangent bound $\ln u\le u-1$ on its positive entries with
the zero entries handled separately. Subtract and divide by $\ln 2$.
This gives conditional entropy at least $\log_2(q/2)$, including the
case of a reweighted demand law. The original atom bound is $1/(rq)$.

The minimizing player chooses an arbitrary edge law $\alpha$ and an
arbitrary law $\eta\le2\mu$. The latter set is a closed convex slice
containing $\mu$. The maximizing player chooses a squared table $t$
from a nonempty compact convex set $K$. The payoff is
$\eta t_D-b\alpha t_E$. The paper input is the conditional entropy
upper bound $C(1+b)$ when all these payoffs for fixed laws are
nonpositive. The degree dependence is absorbed into $C$. If
$C(1+b)<\log_2(q/2)$, each choice of laws permits a positive payoff.
At the saddle point a single table beats every choice, including every
point mass on an edge.

[Ports](../../../RhoFloor/Frontier/Track103Ports.lean) takes a maximum
edge square $m$. Connectedness rules out $m=0$, which would force all
demand squares to vanish. If less than half the mass has square at
least $bm$, restricting and normalizing on the strict lower tail gives
an allowed capped law. Its expectation contradicts the saddle point.
Thus after scaling, every edge is at most one, and simultaneously
\[
    \sum_j\mu_j d_j^p\ \ge\ (\sqrt b)^p/2
    \qquad (p\in\mathbb R,\ p\ge1).
\]
Taking $b=\log_2 q/(2C)$ works above $2C+2$ in log scale. This proves
the lower power including $p=1$. The separation input concerns squares
even when the final norm is the first moment of the normalized spectral distance.
The four-site example has distance one off the diagonal and a capped diagonal mass
at most $1/2$. Its uniform $p$-moment is $3/4$ at every positive order
in the stated range.

### Expanding permutations

[Expansion](../../../RhoFloor/Frontier/Track103Expansion.lean) constructs
16 simultaneous permutations by counting. Fix a set $S$ of size $s$.
For a specified set of requests requiring hits in $S$, the cost of one
more request is a factor at most $s/N$. For the injection, take a
successful array and an arbitrary vertex $y$. Exchange the new image
$x$ with $y$ in its row and retain $x$. If $y$ was a previous required
image it is replaced by $x\in S$. Injectivity of the row protects all
other required images. The new image and retained image undo the swap.

A bad set has fewer than $s$ escaping requests. Enlarge their set to
exactly $s$ among the $16s$ requests. The other $15s$ must hit. The
union bound at size $s$ is
\[
  {N\choose s}{16s\choose s}(s/N)^{15s}
    \le (144(s/N)^{14})^s \le (1/4)^s.
\]
The proof obtains the binomial estimate from $s^s/s!\le e^s<3^s$.
Summing over $1\le s\le N/2$ leaves a good array on every nonempty
finite vertex type. This is an existence proof independent of the
random witnesses in the probe.

### Coarea, median and normalization

[Coarea](../../../RhoFloor/Frontier/Track103Coarea.lean) works with
directed escaping arcs. For a nonnegative function supported on at
most half the sites, subtract its minimum on the specified support
and erase a minimizing vertex. The residual function is nonnegative.
Every directed positive difference splits into a residual difference
and the minimum times the outgoing cut indicator. Strong induction
proves the finite coarea bound, including ties.

Apply coarea to $g^p$. For $x,y\ge0$ the proof uses
\[
 (x^p-y^p)_+\le x^p/32+(32p)^p |x-y|^p.
\]
If $32p|x-y|\ge x$ this is immediate. Otherwise apply the real
Bernoulli inequality at $y/x-1$. Summing the first term over the 16
rows absorbs half the left side. This argument covers the endpoint
$p=1$ without any conjugate exponent. Only the positive part
$g=(a-b)_+$ of a radius is needed for an upper bound. The reverse
triangle estimate bounds its differences by the edge lengths.
`median_estimate` bounds a median by twice the mean. Alternatively
`upper_half` uses twice a mean bound directly as $b$.

[Moments](../../../RhoFloor/Frontier/Track103Moments.lean) includes
the group-path charge `path_radius`. Each terminal radius occurs at
most $L$ times. For a radius with mean at most $CLE$, and total
$p$-energy at most $NCE^p$ on the 16 rows, `matching_power` gives
\[
 \frac1{N^2}\sum_{v,w}d(v,w)^p
 \le ((8C)^p+4\cdot4^p(32p)^p C)(LE)^p,
 \quad L=(1+\log_2 N)^{1/2+\tau}.
\]
Use $d(v,w)\le 2b+g(v)+g(w)$ and bound by four times the largest
of $b,g(v),g(w)$. The permutations precede the choice of $p$.
Taking a $p$-th root preserves the power of $L$. The mean and edge
inputs encode the padded Fourier bank, group paths and bounded total
degree. The comparison of scalar means, spectral realization, and the
actual padding and trivalent rewiring of §2.2 are model inputs. There
is no constant uniform over unbounded $p$.

## 3. Quadratic layouts

### Referee qualification of equation (8)

Put $A_{\ell e}=q_e/r_{\ell e}$ for retained positive mass and zero
for a killed edge. Lean's total division assigns zero at denominator
zero. `weighted_pullback` explicitly requires zero difference in that
case. `layout_minimax` proves both implications
\[
 (\forall u\in\Delta_E\ \exists\ell,\ \sum_e u_e A_{\ell e}\le b)
 \ \longleftrightarrow\
 (\exists p\in\Delta_L\ \forall e,\ \sum_\ell p_\ell A_{\ell e}\le b).
\]
The forward implication uses the saddle point against pure strategies.
The reverse averages and selects a layout. With $u_e=c_e^2/q_e$ the
left side quantifies over the entire normalized supply ball. The
weighted square inequality follows from Cauchy applied to
$\sqrt p/\sqrt r$ and $\sqrt p\sqrt r\,x$. Summing, charging disjoint
child slots, and using the comparison factor $H$ gives $Hb$ in
`layout_energy`. Coordinate sums give the Euclidean version.

For disjoint groups, uniform probabilities give $1/(m(1-\delta))$
when every kept edge has $r\ge(1-\delta)q$. Proportional retention
with a common factor is a special case. Disjointness by itself gives
no such optimality. In `two_group_masses` the two supply masses are
one and the retained masses on their respective layouts are one and
one half. Unused child mass can go to padding. The payoff matrix is
diagonal with entries 1 and 2. The best response to $u$ costs
$\min(u,2(1-u))$. The mixed price is $\max(p,2(1-p))$.
At $p=2/3$ it is $2/3$, the minimum by `two_groups`. At $p=1/2$
it is exactly one.

### High girth and the backward assignment

[Girth](../../../RhoFloor/Frontier/Track103Girth.lean) uses the
equivalent reduced-word construction on involutions with two parity
sheets. There are $2d$ colors $(i,b)$. On the finite ball of lists
of length at most $K$, push a different head color if there is room.
Cancel the head on the corresponding image, fixing leftover points.
Each operation is an involution. Right from the empty word every
reduced word of length at most $K$ acts by successive pushes, so a
short reduced relation cannot close. The extra nonreduced lists make
the carrier easy to enumerate and do not affect that orbit.

On a permutation and a parity bit, left-multiply by the generator
$(i,b)$ and toggle the bit. The inverse uses the opposite color.
Each $i$ is a permutation, giving $d$ incoming and $d$ outgoing arcs.
For any nonempty set of at most $K$ vertices, pull the empty word
back through one member as a common argument. Length zero occurs,
and some length in $0,\dots,K$ is absent. Immediately below that gap
choose a member of maximal smaller length. Every incident color except
possibly its head must increase length and leave the set. This proves
`Thin`, a leaf property excluding short undirected cycles including
loops and doubled incidences. Erasing that vertex costs at most one
oriented internal edge. Induction gives `forest_count`.

[Backward](../../../RhoFloor/Frontier/Track103Backward.lean) sums the
forest counts over fibers and then over histories. At most $|V|$ of
the $d|V|$ original arcs are internal on average. The final vectors are
unnormalized fiber indicators. Their squared gaps are at most $2K$.
In the mean pullback the two coordinates of an arc's endpoints have
absolute difference equal to its separation probability $s$. Their
squares alone give $2s^2$. Cauchy on the arc list proves Jensen's
step, hence $(1-1/d)^2\le K\Theta$.

`from_quadratic` specializes the full energy comparison with arbitrary
child arc laws to the common edge bound used by `Back`.
`compose_energy` multiplies factors when conditioning on prefixes.
`repeat_barrier` requires one nonempty finite regular input at each
depth $\ell$, thin up to $K=\kappa^\ell$, with a history law, final
fibers of size at most $K$ and comparison factor $\theta^\ell$.
The input and histories may depend on $\ell$. In particular one may
take $V=V_0\times\mathrm{Fin}\,L$ for a thin base from `regular_inputs`
and any positive lane count required at that depth. The permutations
fix the lane coordinate. Restricting a nonempty small set to any
occupied lane gives a leaf there, and no arc joins different lanes.
Thus the product is thin. Identity histories witness the boundary
case $\kappa=\theta=1$. Applying `obstruction` to the chosen input
gives $(1-1/d)^2\le(\theta\kappa)^\ell$.
If $\theta\kappa<1$, its powers tend to zero, contradicting the
uniform $1/4$ lower bound for any fixed $d\ge2$. Thus
$\theta\ge1/\kappa$. Substitution of $\theta=2^{-2\nu}$ and
$\kappa=2^k$ gives $k/(2\nu)\ge1$. This does not cover arbitrary
splitting of old positions or nonlinear proof methods.

### Corrected two-group floor

[Floor](../../../RhoFloor/Frontier/Track103Floor.lean) sets
$\beta_*=\tfrac12\log_2(2/(1+\sqrt{13}/4))$.
The logarithm interval proof uses the finite odd-power expansion for
$\tfrac12\ln((1+x)/(1-x))$ with an explicit remainder. It uses 14
terms at $x=1/3$ and four terms at rational bounds on
$(4-\sqrt{13})/(12+\sqrt{13})$. Lean proves
\[
     82.251298130 < 3/\beta_* < 82.251298131.
\]
This is **82.251298…**, or **82.25130** rounded to five decimals.
With $k\ge6s$ and $0<\nu\le s\beta_*$ the forest exponent is at
least this floor. The older $\beta_* /(6+\beta_*)$ is a different
ratio. The six-party optimum and slot data used in that application
come from the earlier calculation. The general bound one is independent
of the six-party geometry.

## 4. One weak bounded-degree family

In `Stats` the coordinates are mean pair distance, pair RMS, edge RMS
and maximum edge length. The two comparisons of a mean with an RMS and
an RMS with a maximum are assumptions on this representation of tests.
`valid d` includes the model's graph conditions with a common degree
bound. `fullPorts` asks for a regular family of orders tending to
infinity with a uniform pair RMS to edge RMS bound. `weakPorts`
requires only one valid family of diverging orders. It asks for an
eventual bound $\epsilon\sqrt{\log_2 n}$ on the mean for every
$\epsilon>0$, uniformly over tests of maximum edge length at most one.
**There is no regularity condition on this family.**

Full ports gives the latter estimate since any fixed constant is
eventually smaller than the growing bound. Conversely, assume failure
of full ports and fix the degree bound of a weak family. The paper
hypothesis in `weak_from_entropy` supplies `pairInput` at this bound
with one $C>0$ for all graphs of order greater than one. This includes
the compact squared-table model, the pair inequality of §2 and the
realizability of normalized tests. The law on $n^2$ pairs has atom cap
$1/n^2$. Apply §2 with $q=n$, $b=\log_2 n/(2C)$ and $p=1$. Each
sufficiently large graph then has a normalized test of mean at least
\[
          c\sqrt{\log_2 n},\qquad c=1/(2\sqrt{2C}).
\]
This contradicts the weak estimate at $\epsilon=c/2$ on the very same
family. The proof therefore needs no operation turning a weak graph
into a regular graph. `atom_example` computes the conditional entropy
of the independent uniform Boolean pair as $\ln 2$. The equivalence
does not decide existence of ports.

## 5. Coarse widths and the deterministic joined predicate

### Exact summation and energy

[Residues](../../../RhoFloor/Frontier/Track103Residues.lean) uses a
positive integer unit $B$. Each fine label vector has the canonical
description $v=Bz+r$, with $r_e<B$. Division and remainder give two
inverse maps. Every residue fits a $B$-bit field since $B\le2^B$.
Equality checks along incidences propagate a unique common vector by
induction on paths from a root. In the intended encoding the spare bits
are fixed at zero. The formal index for the field is `Fin B`, so there
is exactly one index for each valid value.

The public cell set only needs to cover the quotient image.
`coarse_identity` restricts the cell-residue product to the preimage of
the fine set and changes variables by the bijection. All other entries
are zero. This holds at each open assignment for an arbitrary
$\mathbb Z/2$-valued summand. One may choose layouts after this step.
No consistency of hidden residues across later expansions is inferred.
In `coarse_model` the labels $(2,2)$ and $(3,2)$ share the unit-two
cell $(1,1)$. A second cell $(2,2)$ is empty. The resulting parity is one.

For selector width $s$ and $a$ fields, the width
$B(\lfloor v/B\rfloor+1+\lceil s/B\rceil+a)$ lies between
$v+s+aB$ and $v+s+(a+2)B$. Compare a cell with its admitted base
label in the application of (10). With $w_e\le c_e+AB$ and positive
masses $q_e$, the inequality from $(\epsilon c_e-AB)^2\ge0$ gives
\[
 \sum_e w_e^2/q_e\le H_2D+(1+1/\epsilon)A^2 B^2\sum_e1/q_e
\]
whenever the fine charge is at most $H_1D$, $\epsilon>0$ and
$(1+\epsilon)H_1\le H_2$. This uses actual conversion slack. Splitting
$ha+r$ units over $h$ pieces with $r$ extra units costs at most the
equal-share energy plus $B^2h/4$, by $(h-2r)^2\ge0$. At most $CP_i$
errors each bounded by $CP_iB^2$ cost at most $C^2B^2P_i^2$.
`unit_decay` solves the resulting recurrence with $P_i=P_0/\kappa^i$
and decay $r$ for $r\kappa^2>1$, via `Track101.decay`.

### Clocks, metadata and the heavy tail

[Clock](../../../RhoFloor/Frontier/Track103Clock.lean) separates the
**rounding parameter** $\delta_0=1/100$ from the two **hardness
constants** below (referee P3-1). It verifies $135/71<193/100$ and
$(193/100)/(2(1-\delta_0))=193/198<1$.

For $w\ge1$, $0<2\nu<k$, set $\kappa=2^k$, $r=2^{-2\nu}$,
$\ell=\lfloor\log_2 w/k\rfloor$, $q=2^{\nu\ell}$ and $B=\lceil q\rceil$.
Then $\kappa^\ell\le w$, $r^\ell=q^{-2}$, $\kappa r>1$,
$q\le w^{\nu/k}\le2^\nu q$ and $q\le B\le2q$. When
$2P_{i+1}\le P_i$, the potential $(2i+4)P_i$ pays for $(i+1)P_i$
at each step. Thus public lengths described in unit counts with
$O(i+1)$ bits each have total cost $O(P_0)$.

Given the per-level local load bound
$\sum_v f_{iv}^2\le CP_0B^2(\kappa r)^i$, charge $w f_{iv}$ to the
square whenever $f_{iv}>w$. Summing the geometric progression and using
$B^2\kappa^\ell r^\ell\le4w$ gives
\[
  \sum_{i=0}^{\ell}\sum_{v:f_{iv}>w} f_{iv}
       \le 4C\frac{\kappa r}{\kappa r-1}P_0 .
\]
This is where the larger public clock works without dividing $w$ by
$\log w$. The load bound and the availability of local conversion
templates remain hypotheses.

The intended implementation uses one rigid skeleton per host with
replicas in a fixed order. If its cost is at most $CP_0/R$, and there
are at most $P_0/R$ links padded by at most $w$ bits each, $R\ge C+w$
pays for both within $P_0$. No per-node address repeated across replicas
is charged here.

`clock_example` checks the arithmetic of the abstract block recurrence
for $M=n=2^{64}$, $w=64$, $k=3$, $\nu=1$, $\ell=2$ and $B=q=4$.
These parameters lie outside the six-party regime $k\ge6s$,
$\nu\le s\beta_*$. The $L=64$ free lanes supply both factors of eight
without drawing on the base size $n$ or the $R=64^4$ replicas.
Thus $P_0=nLR$, $d=BLR=256R$ and $P_2=nR$. At level zero each marked
trivalent position has three incident widths of four bits, totaling
12 bits. For an independent tail calculation, assign the two marked
positions loads of 68 and 12 bits at each later level. Only the two
68-bit loads exceed $w$, giving 136 bits. This calculation makes no
claim that a particular compression layout realizes those later loads.

### Conditional parity, packing and substitution

In `checked_cells` split a full assignment by a supplied equivalence
$X\simeq H\times\prod_i P_i$. Given exposed values $h$, residual
trees have separate private assignments. Their conditional sums
multiply, and the sum over $h$ is taken once. For instance, postorder
evaluation must condition a child on the supplied argument before
multiplying the child sums. The formal factorization uses
[Track 101's certificate theorem](../../../RhoFloor/Frontier/Track101Certificate.lean).
The next-fit packing, stream with prescribed lengths and concatenation,
and sorted permutation have a unique valid record. An injective decoding
whose range covers every valid record gives one code. Summing over these
codes preserves parity even over characteristic two. The theorem uses
numeric row keys. Building the matched, padded streams for an actual
network and charging for the sort are implementation obligations.

With stack identity $P_0B=dM$, we have $P_0\le dM/q$. `transport_cost`
combines public records, exposure, rigid data, root bits, exterior bits
$de$ and short sorting for a total at most $8Cd(M/q+e)$. In
[Descent](../../../RhoFloor/Frontier/Track103Descent.lean), `one_round`
bounds the pre-grouping wire and interpreter bill $W+H$ by these
categories. It requires the substitution inequality $de\,y\le W+jV$
whenever $H\le jN$. The hypothesis includes calls joined by internal
wires. With $M=ex$ this gives precisely `Track101.Raw`.

### Batch contradiction and scope

Write $\rho=\nu/k$ and $Q=(\log_2 n)^\rho$. Fixed comparison factors
between $q$ and $Q$ go into the simulation constant. `CoarseInputs`
requires the raw bounds at $Q$ before grouping, a polynomial seed in
$\log_2 n$, sufficient normalization for the last batch and a terminal
copy-count bound. It separately requires
\[
 \delta_{\rm hard},\xi_{\rm hard}>0,\qquad
 b\xi_{\rm hard}>1,\qquad b\delta_{\rm hard}>\rho .
\]
For $a\ge(\log_2 n)^b$ the supplied source bound is $X_i>a^{\delta_{\rm hard}}$
whenever $j_i\le2^{a^{\xi_{\rm hard}}}$. The polynomial terminal count
lies in this range eventually, and $3Q<a^{\delta_{\rm hard}}$.
`replica_window` proves that a factor $1\le d\le(\log_2 n)^D$ per round
multiplies the initial count by at most $n^2$ eventually for fixed
nonnegative $D,U$. Its proof uses $(\log\log n)^2=o(\log n)$.

Take $N=tn$ and $V=B'(S(n,t)+N)$ with fixed simulation factor $B'>0$.
`Track101.last_batch` uses $\lceil H/N\rceil$ groups. The resulting
recurrence for $V\le(1+Q/(8C))N$ contracts to $X_{i+1}\le X_i/2+Q$.
After $\lceil\log_2((\log_2 n)^U)\rceil$ rounds the terminal value is
at most $3Q$ by `Track101.exact_descent`, a contradiction. Absorbing
the additive term yields the lower constant $1/(16CB')$.
`descent_model` realizes the numerical hypotheses, including a growing
count $j_i=n^{\lceil A\rceil+2}a^i$ with $a=\lceil(\log_2 n)^2\rceil$,
$E_i=j_{i+1}a$, $X_i=2a$ and $S(n,t)=2atn$ for $\rho=1/3$.

`joined_lower` pairs `Track101.joined_budget` for the explicit deterministic
predicate `Track101.joined` with
\[
 \forall A\ge0\ \exists c_A>0\ \forall^\infty n\
 \forall\,1\le t\le n^A,\quad S(n,t)\ge c_A tn(\log_2 n)^{\nu/k}.
\]
Its alternative input is the uniform Fourier bound `Track101.Uniform`,
which suffices since $\rho<1/2$. Apply this implication separately to
each charged or trivalent cost satisfying the interface. The work bound
uses the specified checker accounting. The proof does not construct the
network compiler, prove the source hardness or validate the Fourier
interface for a concrete network model. In particular it gives a
conditional lower bound for this deterministic language.

## 6. Rectangular multiplication and transfer

### Exact threshold for polynomial windows

[Threshold](../../../RhoFloor/Frontier/Track103Threshold.lean) works
with a supplied cost $v$ on actual Boolean square matrices. For $q\ge16$
and $T\ge1$, `worst` is
\[
 H(q,T)=\max_{B}\min_{1\le t\le T} v(q,B,t)/(tq).
\]
The maximizing matrix witnesses the lower bound at **every** permitted
batch. Under the stated repetition and pinning inequality, each matrix
at the common batch $T$ costs at most twice $H$ per bit. The convention
with pins absorbed in incident tables is relevant to this factor.

In [Transfer](../../../RhoFloor/Frontier/Track103Transfer.lean),
$mc$ stands for MC divided by length. $u(n,x,i)$ represents the minimum
volume per bit through $n^i$. `all_windows` asks for an eventual lower
bound $c_i f(n)$ at each positive integer $i$, allowing both constants
and starting indices to depend on $i$. For eventually $f\ge1$,
`obstructionSet` is (17) written as an eventual positive minorant on
**one common unbounded set** $I$. This avoids forming ratios at zero.

The network hypotheses are closure for bounded normalized MC, tiling,
a single bounded-cost packed sequence with pinning to each dyadic
block, and a counting completion meeting every window. The last input
isolates the consequence of the polynomial growth and counting argument
in the report. The arithmetic of the sides
$\lfloor n/2^{i+2}\rfloor$ proves they fit, with bounded tiling ratio
for each fixed $i$ eventually. `triangular_feedback` builds a Boolean
trace by extending a solved prefix and proves uniqueness by induction
on gate index, given dependence only on earlier entries.

If normalized MC fails to diverge, take a subsequence on which it is
bounded. Closure turns each window bound into a positive minorant of
$H(n,n^i)$ relative to $f$ there. Conversely, use the packed sequence
on $I$ and the counting completion off $I$. Tiling and pinning incur
factors $D_i,L_i$. The minimum of $a_i/(D_iL_i)$ and the off-set
constant works everywhere eventually, while MC remains bounded on
$I$. This proves the equivalence under the four interfaces. It makes
no efficient selection claim. `constant_matrix_model` tests the finite
max-min with the numerical cost $2tq$, giving exactly two.

### Fixed shapes, dense charges and the growth obstruction

[Rectangles](../../../RhoFloor/Frontier/Track103Rectangles.lean) uses
the fixed-shape input of [Amanov, van den Berg and Zuiddam,
Theorem 1.2 and Corollary 4.17](https://arxiv.org/pdf/2610.30054v1)
as specified in frozen §5.2. For $K\ge1$, $K+1\le K$ is impossible.
The remaining exponent is exactly
\[
       s(K)=(2K+1)^2/(4K)=K+1+1/(4K).
\]
The rank approximation at each fixed $K$ and positive slack is an
input. The formalization makes no uniform convergence assumption in $K$.

Put $b\ge2$, $D=b^{K+1}$ and $j=\lceil\log_b q\rceil$. For $a\le r$,
each term $ar a^{j-i-1}r^i$ with $i<j$ is at most $ar^j$.
Three dense transformations and the product and comparison charges
give `denseBill`
\[
       F=(3jD+2)r^j/q^{K+1}.
\]
`copies_absolute` counts input uses, copies, sources, pins, unused
legs, vertices and wires with an absolute bound $100g$ for $g$ gates
under the displayed incidence bounds. There is no growing aspect
factor for copy trees. Since $q\le b^j<bq$, a fixed rank bound
$r\le b^{s(K)+\epsilon}$ implies
$F\le(3jD+2)b^{s(K)+\epsilon}q^{1/(4K)+\epsilon}$.
For $q=16$, $b=2$, $K=1$, the schoolbook rank charge $8$ gives
$j=4$ and $F=800$.

**Domain of §5.3 (referee P3-2).** Use $q\ge16$ and $\alpha>0$.
With $W=\log_2 q$ and $K>0$, taking logs proves
\[
  2^{W/(4K)}<W^\alpha
      \quad\Longleftrightarrow\quad K>W/(4\alpha\log_2 W).
\]
The right-hand threshold eventually exceeds any fixed aspect. The
finite search for $\Psi$ has at least one parameter pair. The value
assigned by `Psi` below 16 is a totalization outside the claim.

For a supplied base rank function $R$ define
$r_*=\max(R(b,K),\lceil b^{s(K)}\rceil)$ and
$L=\max(1,\lfloor\sqrt W\rfloor)$. The explicit sufficient threshold is
\[
 \Psi(q)=100\min_{1\le K\le L,\ 2\le b\le q}F(q;b,K,r_*).
\]
Under the network upper estimate, select a minimizing pair and take
$t=q^K$ inside the window to get $H(q,q^L)\le\Psi(q)$.
For every pair the book charge and the lower padding inequality give
$\log_2 F\ge(K+1)\log_2 b+W/(4K)\ge1+\sqrt W$. The last step is
the square inequality at $K=\sqrt W/2$. Hence $\Psi$ eventually
exceeds each fixed positive power of $W$. Conversely, for any
$\epsilon>0$, fix $K>1/\epsilon$ and choose a base with slack
$\epsilon/4$ including the rank ceiling. These parameters eventually
belong to the search. The exponent in (19) is at most $\epsilon/2$,
and the remaining fixed factors times $1+W$ fit in $q^{\epsilon/2}$
eventually. Thus `subpower` proves the conditional $q^{o(1)}$ upper
rate.

The superpolylogarithmic floor is a property of this specified dense
budget. It leaves the actual value of $H$ open and supplies neither
a lower bound on the true rank nor a superlinear MC lower bound.
