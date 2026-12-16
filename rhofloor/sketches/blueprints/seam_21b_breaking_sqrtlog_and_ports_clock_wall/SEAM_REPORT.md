# Seam 21B · Spectral tests, layout compression and free affine gates

## Verdict

| Attack | Verdict | Result |
|---|---|---|
| 1a. Change the explicit predicate | **KILL** for tests using only exterior spectral prices | One graph of volume $O_\tau(n\log^{1/2+\tau}n)$ passes *every* such test on $n$ bits, including tests of non-permutation tensors. There is no claim it realizes every tensor. |
| 1b. Change the metric or overlap the demands | **ESCALATE** the obstruction | In the no-ports case the optimal universal separation exponent is exactly $1/2$ for **each fixed** $1\le p<\infty$. One can simultaneously bound every edge length in the lower bound. Flow would charge more and fails for actual translation tensors. |
| 2a. More layouts or recursive blocks | **KILL** crossing $k/(2\nu)=1$ in the quadratic method of §3 | A backward inequality and a high-girth input force $2^{2\nu}\le\kappa$ under precise hypotheses. Sharp local $m$-layout saving $\tfrac12\log m$ has a sharp site price $2^{m-1}$ at saturation in §3.1. A different, repeatable family gets worse with $m$. |
| 2b. Weaker ports | **MUTATE** | Even a little-oh improvement over $\sqrt{\log N}$ for the mean distance of unit-edge placements on one unbounded bounded-degree family implies full ports. A treewidth obstruction is independent of this dichotomy. |
| Polynomial clock | **ESCALATE** for review | Coarse public widths and private residuals remove the explicit log-log loss of 20B §5.6 **at the same certified block rate**. The joined deterministic predicate has $\Omega_A(tn(\log n)^{\nu/k})$ charged and trivalent cost for $1\le t\le n^A$. |
| 3. Rectangular transfer | **KILL** a polylogarithmic inference from the stated exponent bound | §5 gives a worst-case threshold up to constant factors, an exact subsequence criterion for all polynomial batches, and a computable dense-power budget. The threshold is implicit. Even granting ideal ranks, the *specified dense accounting* cannot certify a polylogarithmic loss. |

Two corrections matter. In [20B lines 362–400](../seam_20b_compressor_wall_and_qp_clock/SEAM_REPORT.md#L362),
$\beta_*=\frac12\log(2/(1+\sqrt{13}/4))=0.036473588\ldots$.
The number $0.006042201\ldots$ is $\beta_* /(6+\beta_*)$.
Thus $3/\beta_*=82.25130\ldots$. Also $k/(2\nu)$ is the
clock exponent for a **square-root logarithmic** gain. Even a hypothetical
improvement to one would require a separate argument for a polynomial
gain. See §4.4.

There is no proof here of a charged gain above $(\log n)^{1/2}$ in
the no-ports branch, a polynomial gap in P, a superlinear MC bound for
either joined predicate, a superpolynomial circuit lower bound, or
$\mathbf P\ne\mathbf{NP}$.

## 0. Inputs and conventions

All logarithms are binary. A bit tensor is a table with one binary
index per leg. Contract paired indices by summing products in
$\mathbb F_2$. Volume counts vertices and wires including exterior
legs, with at most three legs per vertex. A batch means the product
of the answers on disjoint exterior strings. Arbitrary cross-copy
contractions, cycles and cancellation are allowed. A Boolean circuit
of $S$ binary gates gives volume $O(S+tn)$ by truth tables, pins and
a copy tree with one leaf per use. A deterministic trace has a unique
extension before pinning acceptance. MC counts ANDs with affine gates
free. MC needs its own argument.

I use the following paper results as inputs. The November references
are to OpenAI/math commit `d8a83e95f2784780115951f4e26343f0de305676`.
Line links refer to the TeX sources. No formal verification is asserted.

* **Papers on circuits and prices.** [Model, lines 1–88][model],
  [exact batch proof, 9–90][batch], [spectral points, wire units and
  transport, 15–75][prices], [closure and ports, 115–170][closure],
  [smoothing and iteration, 27–64 and 102–158][entropy],
  [graph entropy, 436–465][pair], [product theorem, 1–35][product].
  The circuit batch theorem is used **only with ports**.
* **Geometry.** [Ports and dyadic orders, 20–54][ports],
  [line from rank, 40–47][line], [fixed conversion including selectors,
  16–144][conversion], [layouts and kernel, 146–340][kernel],
  [slot construction, 9–106][slots], [one shrink, 344–446][shrink],
  [refresh and iteration, 447–550][refresh], [short sorts, 32–84][sort].
* **Lists and transforms.** [Tag reduction, 11–43][tags],
  [uniform destinations, 45–126][uniform], [processor interface,
  128–145][listport], [Fourier upper bound, 19–42][fft].
  Only the indicated lemmas and the **upper** half of the Fourier theorem
  enter. There is no lower bound on the matrix multiplication exponent
  among the dependencies. The separate October paper is used only in §5.
* The baseline is [18A §§1–2](../seam_18a_ports_clockgap_and_matrices/SEAM_REPORT.md#L16)
  and [20B §§3–7](../seam_20b_compressor_wall_and_qp_clock/SEAM_REPORT.md#L267)
  at `ec1b6a866818d8d7b605206a9f75f163899f26c8`. In particular
  [20B lines 719–997](../seam_20b_compressor_wall_and_qp_clock/SEAM_REPORT.md#L719)
  supply the original descent implementation. §4 changes its records
  and its exact identities.

## 1. Attack 1a · A universal obstruction for spectral prices

### 1.1 One topology for every price comparison

Normalize prices so a binary wire has price its distance. For a graph
$G$ with named exterior sites $x_i$ write $C_G(f)=\sum_{uv\in E}d(fu,fv)$
for a placement into any spectral space. Include an equality leaf for
each terminal. An exact realization of a tensor $T$ implies
$H(T;f(x))\le C_G(f)$ by restriction. A move of one binary leg costs
at most the distance moved, and a nonzero tensor at one site costs zero
[by transport][prices]. Hence for **any** tensor on these legs,
\[
           H(T;f(x))\le \inf_z\sum_i d(fx_i,z).                 \tag{1}
\]

**Proposition.** For each $\tau>0$ and each $n$ there is one fixed
trivalent graph $G_n$ with $n$ input leaves and
$O_\tau(n(1+\log n)^{1/2+\tau})$ volume such that (1) is at most
$C_{G_n}(f)$ for every spectral placement, simultaneously for all $T$.
The same conclusion holds for the costs of any true subnetwork used
only via this exterior price comparison.

Take the next $r=9^h\ge\max(2,n)$. On $\mathbb F_3^{2h}$, use the
forward and inverse Fourier transforms over $\mathbb F_4$ with a
diagonal multiplier between them. Multiplication by
$\zeta^{\langle f,a\rangle}$ in frequency implements $x(u)\mapsto x(u-a)$
by changing variables in the character sum. The inverse exists since
$r$ is odd. With a fixed binary basis, set the second plane to zero
at input and output. The remaining $r$ bits are permuted. The
[Fourier theorem][fft] applies since the group exponent is three.
Each gate on a fixed field costs constantly many binary gates, including
the variable choice of the diagonal tables on a **fixed** graph.
Attach dummy unary vertices at the outputs and unused inputs for the
proposed graph. For the price proof, expose those legs again, at the
same sites. The edges to them still count.

Write $x_i,y_j$ for the two banks of sites. The $r$ true translation
identities, averaged over $a$, give
\[
    \frac1r\sum_{j=1}^r\sum_{i=1}^r d(fx_i,fy_j)\le C_{G_n}(f).
\]
Some $y_j$ therefore pays for the star in (1), even after dropping
$r-n$ inputs. Connectivity for metric purposes can be ensured by
discarding components with no terminals. All banks lie in one component
since each input can be paired with each output and a wire cannot
factor across components.

**Scope.** The graph is a feasible point of the relaxation which asks
only for all the price inequalities. A table at its center with $n$
free legs is *not* implemented. This is why counting tensors does not
contradict the proposition. It survives arbitrary nonnegative linear
combinations of the inequalities, arbitrary different placements, and
edge-by-edge constraints on their total charge. In a larger test built
from exposed copies, the tensor of the test is a restriction of the
product of the actual exterior tensors and joining wires. Bound each
copy's price by its graph as above and pay for those joining wires.
This works even for non-permutation tests, nonuniform pinning, and
arbitrarily many copies. For batches one can use $t$ disjoint such
graphs for $T^{\otimes t}$. A proof exploiting which **internal**
tables realize a demand, or proving an additional necessary condition
for valid graphs with those tables, need not respect this relaxation.

### 1.2 Concrete non-Fourier probes

* On $G=SL_2(\mathbb F_p)$ take the graph of binary group-algebra
  convolution $z(v)=\bigoplus_{ab=v}x(a)y(b)$. The group can be
  enumerated in polynomial time in $|G|=p(p^2-1)$ by the nonzero
  first column and the $p$ solutions for the second. Pin $x$ to a point
  mass. Left translation acts regularly, giving
  $\Omega(t|G|\sqrt{\log |G|})$ under no ports by [uniform destinations][uniform].
  One may use powers of the fixed nonabelian group $SL_2(\mathbb F_3)$
  for bounded-ratio padding. This reduction does not factor an arbitrary
  nonabelian convolution into abelian transforms. No matching circuit
  upper bound for general such groups is assumed.
* For any polynomial-time invertible bit permutation of the **address**
  set, conjugate uniform XOR translations by it. For example, the inverse
  of a Feistel round $(L,R)\mapsto(R,L\oplus g(R))$ recovers both halves
  immediately. The graph predicate takes the shift and both arrays.
  Every input still has exactly the uniform law. A *single hardwired*
  address permutation has a linear graph test by wiring.
* Distinctness on $s$ lists flattened into one list includes the ordinary
  test. For a conjunction on disjoint lists, use the two tests of
  [the tag construction][tags] across the product, with independent
  selector sums. The payload count is $s2^h h$ and destination count
  $2^h$. Allowing all tags still gives only the square root in this
  price test. A static Reed–Solomon evaluation graph over a binary
  extension, with points fixed, checks affine equalities and has linear
  MC. Variable points remove that argument. Neither case, nor a
  higher-order tensor contraction with polynomially many input bits,
  escapes (1) just by changing the exterior tensor.

These are failures of a proof strategy. The actual gate counts for
the broader P predicates are separate questions.

### 1.3 Routing, permutations and separators

A fixed topology with $v$ trivalent vertices over $\mathbb F_2$ has at
most $2^{8v}$ table settings. Realizing *all* $r!$ bit permutations
therefore costs $\Omega(r\log r)$ vertices. This is sharp. For powers
of two, pair the inputs and the outputs, color the resulting 2-regular
bipartite demand multigraph alternately on each cycle, switch the two
colors to two half-size subnetworks and switch back at the other end.
The recurrence is $S(r)=2S(r/2)+O(r)$. Each switch is two straight
or crossed bit equalities with a fixed constant-size trivalent
implementation. Pad to the next power of two. For $r=Nh$ and permutations
of $N$ whole records, counting gives only $\Omega(N\log N)$, linear
in payload for $h=\log N$. It gives even less for a regular action.
A superconcentrator allows the pairing to depend on the two endpoint
sets. Its specification does not require a prescribed bijection.

The distinction extends to *fractional* paths. In a bounded-degree
graph a radius $c\log r$ ball has at most $r/2$ vertices for small
fixed $c>0$. Uniform translations force total average shortest-path
length $\Omega(r\log r)$. If each translation routed its simultaneous
demands with edge congestion $b$, averaging would give
$b|E|\gtrsim r\log r$. On the actual Fourier graph some translation
thus requires congestion $\Omega_\tau((\log r)^{1/2-\tau})$.
Multiplication and summation need no system of labeled unit paths.
An $\ell_1$ combination of cut inequalities is valid by flattening
rank, but cannot impose that routing condition. A general metric
embedding argument must pay its distortion. A demand-independent
constant-distortion argument producing the path bill here would
contradict the exact graphs. This separates arbitrary permutations,
regular actions and actual routing, without any claim that the tag
predicate has a tight $n\log n$ bound.

There is a useful restricted-class statement. For an $r$-by-$r$
uniform action put unit weight on the $2r$ terminal leaves. A
tree decomposition of width $w$ has a bag of at most $w+1$ vertices
whose removal leaves at most $r$ terminals per component. Assign
each leaf's weight to a bag containing it and take a weighted centroid
of the decomposition tree. The connectedness of the bags containing
any surviving vertex proves the assertion. If the bag has $<r/2$
vertices, choose a union of components with $s\in[r/2,r]$ terminals
by taking a large one or accumulating small ones. With $a$ inputs
and $b$ outputs there, the expected number crossing is
$s-2ab/r\ge r/4$. Some permutation has this many crossing wires,
giving flattening rank at least $2^{r/4}$. At most $3(w+1)$ edges
leave the union. Thus $w+1\ge r/12$. This applies to pinned tags
for one payload plane and to pinned shifts. It is a restriction on
topologies. Ports is a property of the field's *entire* spectral class.

## 2. Attacks 1b and 2b · Optimal metric power and a ports criterion

For a connected bounded-degree graph write $E_p$ for the $L^p$ norm
of the edge lengths under a uniform edge and $D_p$ for the analogous
norm under two independent uniform vertices. For a terminal demand law
$\mu$ write $D_p(\mu)$ instead. Supremums of ratios below range over
spectral placements with nonzero denominator. No claim that $d^p$
itself is an additive wire price is needed.

### 2.1 Strengthen the minimax before trying to change its power

**Claim.** In the absence of ports, whenever a uniform input among $r$
has a uniform destination among $q$ possibilities, there is a single
spectral placement with
\[
        E_\infty\le 1,\qquad
        \Pr_\mu[d\ge c\sqrt{\log q}]\ge 1/2                       \tag{2}
\]
for all large $q$, with $c$ depending only on the degree bound.
In particular it works for *all* $p\ge1$ simultaneously.

Use the [product subclass][product] as in [the list proof][uniform].
Let $\mathcal K$ be its squared tables with uniform mean edge
square $\le1$. It is compact and convex by connectivity, rescaling,
products and closure. For **any** edge probability $\alpha$ and
**any** probability $\eta\le2\mu$, the [pair-law corollary][pair]
would give $\log(q/2)\le C(1+b)\log\Delta$ if
$\eta D\le b\alpha D$ held for all tables $D$, where $\Delta$ is
at least two and bounds degree. The entropy lower bound uses the
atom cap $2/(rq)$ and at most $r$ starting points. Choose
$b=c^2\log q$ small enough that this is impossible. For every
$(\alpha,\eta)$ the maximum over $\mathcal K$ of
$\eta D-b\alpha D$ is **strictly** positive. Its minimum on the
compact product of the two probability sets is positive by continuity.
Bilinear minimax now gives a single table with
$\min_\eta\eta D>b\max_e D_e$. Rescale by its positive maximum edge
square. Conditioning on the cheap half proves (2). Allowing arbitrary
edge laws is the extra step. The proof in [the source][entropy]
uses variance of barycenters and smoothing a walk over $t$ steps,
gaining a factor $t$ on **squared** energy. Changing the name of
the norm does not double that gain.

### 2.2 A matching family, including higher moments

**Claim.** For every $\tau>0$ and every sufficiently large $N$ there
is a bounded-degree regular symmetric multigraph on $N$ vertices for
which every spectral placement satisfies, for each fixed $1\le p<\infty$,
\[
             D_p\le C_{p,\tau}(1+\log N)^{1/2+\tau} E_p.          \tag{3}
\]
The graph works for all $p$ at once. It can also be arranged with
uniform terminal demands among $\Theta(N/(1+\log N)^{1/2+\tau})$
sites, at the same exponent.

Take the first bank of $r=9^h$ terminals in §1 with
$r=\Theta_\tau(N/(1+\log N)^{1/2+\tau})$, rounding down with a small
enough prefactor that the starting graph fits. Allocate the $N$
vertices, including padding, to the $r$ terminals in groups of size
$\le L=\lceil N/r\rceil$, containing their own terminal. Add a path
through each group beginning at its terminal. For the output center
$z$ given by §1 and $a_v=d(fv,z)$, each group path edge is used
at most $L$ times, so
\[
       \sum_v a_v\le L\big(C_{G_r}(f)+\text{total path length}\big).
\]
The mean radius over all vertices, and separately that over the
terminal bank, are $O(L E_1)$ in the augmented graph.

Add 16 permutation edge sets on the $N$ vertices, chosen so each
set of $s\le N/2$ vertices has at least $s$ edges leaving in total.
For independent uniform permutations the probability of a bad set
of size $s$ is at most
\[
 {N\choose s}{16s\choose s}(s/N)^{15s}
 \le (16 e^2 (s/N)^{14})^s .
\]
Indeed fix $15s$ images required to stay inside. Sampling without
replacement in each permutation costs at most $(s/N)$ per required
image conditionally on the previous required hits. Summing the bound
over $s$ gives less than one. Include reverse arcs and pad to common
degree by holds. This gives the graph format in [the definition of
ports][ports]. The factor in (3) still depends on the order.

For a median $b$ of $a_v$, either part $g=(\pm(a-b))_+$ has support
at most $N/2$. Integrate the cut inequality over levels of $g^p$.
For $p>1$ the mean value inequality and Hölder give
\[
 \sum_v g_v^p\le\sum_{uv}|g_u^p-g_v^p|
 \le p\Big(\sum_{uv}|g_u-g_v|^p\Big)^{1/p}
          \Big(32\sum_v g_v^p\Big)^{1-1/p},
\]
on the 16 sets, using the bound on incidences. The $p=1$ case is
direct. Hence $\|a-b\|_p=O(p E_p)$ for uniform vertices, since
$|a_u-a_v|\le d(fu,fv)$. Now $b\le2\mathbb E a$ and
$D_p\le2\|a\|_p$. On the terminal bank the deviation bound costs
a factor $(N/r)^{1/p}\le L$, proving also the terminal assertion.
Two banks can be treated by including their terminals as group
members and applying the same deviation estimate to each.

For maximum degree three, replace each vertex of degree $d$ (a
common constant after padding) by a cycle with one socket per
incidence and attach the old edges there. Holding arcs can instead
be paired after doubling arc multiplicities to avoid a parity issue.
Choose a representative socket per cycle. Routing each old edge via
the representatives takes bounded length and bounded congestion.
Hölder gives the old $E_p$ at representatives at most a constant
times the new one. The within-cycle distances to representatives
satisfy the same estimate. Uniform cycles preserve the pair measure.
This gives the same exponent along unbounded trivalent orders.
For the graph-entropy application the graph only measures distances.
Extra comparison edges need not implement any gate.

Together (2) and (3) give a sharp logarithmic **power**, with slack
in the upper bound. In particular $H(Y\mid X)=\log N$ on uniform
pairs. No bound by $C(1+\sup D_p/E_p)^\alpha$ with fixed
$\alpha<2$ holds universally there, even for $p=1$. Choose $\tau$
so $\alpha(1/2+\tau)<1$. For $p>2$, bounding entropy by the
$p$-th power alone would give an even smaller guaranteed exponent
$1/p$. Unbounded $p$ requires its own constants and a way to charge
the $p$-norm to a sum of wire prices. The proof of (3) gives
$O_\tau((1+\log N)^{1/2+\tau}+p)$ on all vertices, not a bound
uniform in $p$. For example $D_\infty/E_\infty$ can see a long
distance even when very few pairs realize it.

### 2.3 How weak can the ports assumption be?

**Equivalence.** There are ports iff for some unbounded sequence of
connected graphs of uniformly bounded degree
\[
    \sup_{E_\infty\le1}\mathbb E_{\rm uniform\ pair}d
                   =o(\sqrt{\log N}).                              \tag{4}
\]
Necessity follows from $D_1\le D_2\le\sqrt{\gamma}E_2$ on the
port graphs. Sufficiency follows from (2) with $q=r=N$. Even
the existence of a bounded-degree sequence and one fixed
$p\in[1,\infty)$ with $\sup D_p/E_p=o(\sqrt{\log N})$ is equivalent,
since $p=2$ suffices in the forward direction and (2) rules out
all such $p$ in the reverse direction. No regularity is needed on
the proposed weak sequence. For the squared comparison the direct
quantitative obstruction is [entropy.tex lines 54–64][entropy].

Thus a proposed *subcritical power* weakening in this family already
gives the full ports consequences, including [18A's conditional power
bound](../seam_18a_ports_clockgap_and_matrices/SEAM_REPORT.md#L5)
at its longer clock. Bounds of every power $1/2+\tau$ are automatic
by (3). These results leave open the constant at the endpoint.
There is no unrestricted ordering of all possible weaker hypotheses.
Restricting primal circuits to planar, monotone or shallow ones does
not change the quantification over spectral placements in (4).
For example a family of bounded-degree graphs of uniformly bounded
treewidth cannot itself witness ports. A balanced vertex separator
as in §1.3 with vertex weights one gives a two-site cut with
$D_2^2=\Omega(1)$ and $E_2^2=O(1/N)$ on a regular family.
The cut is spectral by flattening. This does not decide the
characteristic-two question.

## 3. Attack 2a · How much can more layouts buy?

There is no canonical $m$-party extension in the question. The number
of layouts, the number of parties and the number of lost positions
are different parameters. Here are two specified families and an
obstruction that is independent of their local geometry.

### 3.1 The optimal local $m$-layout comparison and its site cost

Use $m\ge2$ layouts. Normalize total demand mass to one and each
supply group to one. Each supply edge survives in just its own
layout, all demands survive in all layouts, and an edge killed in a
layout has coincident endpoints there. Take "survives" here to mean
**distinct** images. Optimize over finite motifs of this form,
initially ignoring how neighboring motifs can share old factors.
Let $H$ be the sharp constant for
\[
         \sum_D p_e d_e^2\le H\sum_S q_e d_e^2.
\]
For every layout, label its sites by independent fair signs, pulling
them back to the parties. Taking expectations in the scalar inequality
gives $H\ge1$. The line is available [from a rank segment][line].
Choosing the cheapest group from the complete energy ball gives
leading factor $H/m$. Equal group energies show optimality **for
that ball**. Thus the best local log saving satisfies
$\beta_*(m)\le\tfrac12\log m$ in this model. The special two-group
six-party problem of 20B fixes more data and has a smaller optimum.

**Attainment.** Use $2^m$ parties, the binary cube. Demands are the
antipodes and supply group $j$ is the matching in direction $j$.
Each edge in a matching has mass $2^{1-m}$. Layout $j$ keeps only
coordinate $j$. In every $\mathrm{CAT}(0)$ space the sum of squared
antipodes is at most the sum of squared cube edges. For the induction
split into two opposite faces. For every antipodal pair in the first
face take the quadrilateral formed with its copies in the other face.
The two cross diagonals are the new antipodes. Their squared sum is
at most the four squared sides by the midpoint inequality. Sum and
apply induction on both faces, counting each joining edge exactly once.
Start with the interval. A coordinate function on the line is tight.
This proves $H=1$ and
\[
 \beta_*(m)=\tfrac12\log m,\quad K=2^{m-1},\quad
          \frac{\log K}{2\beta_*(m)}=\frac{m-1}{\log m}.          \tag{5}
\]
The last expression increases strictly for $m>1$ since
$\ln m>1-1/m$. It equals one at two and grows as $m/\log m$.

**Sharp cost at equality.** In any such motif with $H=1$,
each site of a layout has to hold at least $2^{m-1}$ incident
parties, assuming all incident parties are indivisible old positions
and unused isolated parties have been removed. Indeed the scalar
quadratic form $L_S-L_D$ of the two weighted Laplacians is positive
semidefinite. For the indicator of any one site of layout $j$ the
form is zero. This follows either by summing all the indicators'
nonnegative energies, whose sum is zero by the two mass totals, or
by averaging signs. A zero of a positive semidefinite form lies in
its kernel. Look at an individual party $v$ and the indicator of
its own site. All demands at $v$ cross that site and precisely the
$j$-supply incidences do. Their weighted degrees must coincide.
Thus every party incident to either graph has a neighbor changing
just coordinate $j$, for **each** $j$. In particular an auxiliary
party without demand cannot carry any positive supply at equality.
Starting at $v$ and fixing coordinate $j$, successively branch on
each other coordinate, staying put or taking such a neighbor.
Distinct prefixes remain distinct, giving at least $2^{m-1}$ parties
in that site. This proves the capacity claim even for nonbinary
layout labels. If several parties are roles of one old factor, the
distinct layout tuples in this proof still require different factors
when each role always follows its factor.

The cube is a valid local comparison for the conversion theorem.
Its old demand graph is a matching. One cannot charge (5) as a
repeatable shrink on arbitrary graphs without a simultaneous packing
of **all** incidences of every old vertex. Further, strict conversion
slack weakens any attained rate. The site result concerns $H=1$
and gives no stability theorem for $H=1+o(1)$.

### 3.2 A repeatable family with $m=2^s$ possible layout histories

With ports take $s$ consecutive two-group shrinks and one refresh.
Each new choice can depend on all earlier choices. This family has
$m$ nominal paths and uses only the six-party metric calculation.
The sharp local comparison rate summed along a path before rounding
is $s\beta_*$ for that fixed geometry. Here is a specific schedule
giving explicit scaling after rounding. Use
[20B's rational masses, lines 313–325](../seam_20b_compressor_wall_and_qp_clock/SEAM_REPORT.md#L313)
with $H=135/71$, $H'=193/100$, $\delta_0=1/100$ and
$\rho=H'/(2(1-\delta_0))=193/198<1$.
Use [pairwise marking, lines 327–349](../seam_20b_compressor_wall_and_qp_clock/SEAM_REPORT.md#L327),
$K_d=4d^2$, and set $d_{i+1}=2^{12} d_i^3$ except for the
last output degree, which can be any sufficiently large port order
at least that big. Indeed $p q_e/p'=q_e d_{i+1}/(K_{d_i}d_i)
\ge (20/135)2^{10}>100$ at equality of the degree target,
so the [floor loss][shrink] is at most $\delta_0$. Here $p$ and
$p'$ are the old and new uniform arc masses.
All within-block parameters are constants for a fixed $s$.

With $x_0=\log d_0$, $x_i=(x_0+6)3^i-6$ for $i<s$,
[refresh cost][refresh] $C_*=d_0+2(2\gamma_Hd_0/d_H+1)$, one gets
\[
 \begin{split}
 k(s)&=\sum_{i<s}(2+2x_i)=(x_0+6)(3^s-1)-10s,\\
 \nu_{\rm lim}(s)&=(s\log(198/193)-\log C_*)/2,\\
 \frac{k(s)}{2\nu_{\rm lim}(s)}
     &\sim\frac{x_0+6}{\log(198/193)}
                    \frac{m^{\log 3}}{\log m}.
 \end{split}                                                     \tag{6}
\]
Use a positive rational below the limit when $s$ is large enough.
The ratio eventually increases, by a factor tending to three per
doubling. The final degree affects template sizes and lane bits,
but is never an input degree in that block. This is a repeatable
schedule. Its asymptotic in $m$ compares **different fixed blocks**.
No constants involving finite templates are asserted uniform in $m$.

### 3.3 Backward inequality for general quadratic schemes

Here is an obstruction even when the design trades off $H$ against
site capacity or uses further regroupings. Let $\mathcal D_G(f)$
denote the sum of squared edge distances weighted by the arc masses
of $G$, of total one at block boundaries. Consider a block supporting
a probability law on unweighted layouts $\pi$ of the old positions,
with a child graph $G_\pi$ per layout. The following condition is
on the **proof of the energy bound**. For arbitrary assignments
$f_\pi$ of Euclidean vectors on the child graphs, require
\[
  \mathcal D_G\big(v\mapsto\mathbb E_\pi f_\pi(\pi v)\big)
        \le \theta\,\mathbb E_\pi\mathcal D_{G_\pi}(f_\pi).
                                                                    \tag{7}
\]
It suffices to check scalars and sum over coordinates. All layouts
in the law must be available as unweighted next states. They need
not all arise as successful selector terms.

**Why this covers the quadratic argument.** Suppose first that a
pre-layout metric comparison has factor $H$ and the old demand
parties follow their old positions, with fresh parties placed by
each layout. For a supply edge $e$, let $r_{\pi,e}$ be the total
new mass allocated to its parallel slots if kept. Zero its
difference when killed. Suppose the layout probabilities satisfy
\[
              q_e\,\mathbb E_\pi
                \frac{\mathbf1_{\rm kept}}{r_{\pi,e}}\le b
                 \qquad\text{for every }e.                         \tag{8}
\]
Use zero for a killed summand. Apply the metric comparison to the
average of the lifted child assignments. The edge term is
$q_e\|\mathbb E_\pi\Delta_{\pi,e}\|^2\le
 b\,\mathbb E_\pi r_{\pi,e}\|\Delta_{\pi,e}\|^2$ by weighted Cauchy.
This proves (7) with $Hb$ if the slot budgets do not overlap.
A party representing several old positions has the same averaged
vector on them. Concatenation and division into pieces at the same
two roles conserve the sum of their masses. Unused padding slots
only increase the right side.

This includes a layout chosen *after* seeing the term. If on the
entire normalized supply ball one always has a layout of retained
energy at most $b$, put $u_e=c_e^2/q_e$ and maximize over
$\sum u_e=1$, $u_e\ge0$. The payoff is
$\sum_e u_e q_e\mathbf1_{\rm kept}/r_{\pi,e}$. Finite minimax
gives exactly a mixed layout satisfying (8). This uses the full
real ball or its dense leading-order relaxation. For $m$ disjoint
groups uniform layout probabilities already work. For [the actual
shrink][shrink] the averaged scalar demand energy is the old one,
since both endpoints of each thick bundle move together and each
thin factor has its unique common image. Use
$b=1/(2(1-\delta_0))$ and the metric $H$ before conversion slack.

**Refresh** also satisfies (7) with its printed cost. For each old
edge follow the source tie, external edge and destination tie. With
the old masses, the two tie sums of squares **together** are at
most $H_{\rm int}$ times the internal new energy, where
$H_{\rm int}=2\gamma_H d_0/d_H$ by [the port inequality][refresh].
The external sum is $d_0$ times the external energy. Apply the
triangle inequality in weighted $L^2$, combine the two tie norms by
Cauchy, and apply Cauchy once more. The factor is at most
$d_0+2H_{\rm int}\le C_*$. The layout is deterministic.
Conditioning on prefixes and applying (7) backwards multiplies
the factors. In particular the entire published block and changes
of its metric constants obey (7). This is a dual calculation on
mass and topology. It does not assume that every ball width is the
payload of a nonzero term.

### 3.4 Iteration cannot beat the square root of the position loss

**Theorem.** Suppose (7) with the same $\theta$ iterates arbitrarily
many times on all regular inputs of the compressor, including
zero-displacement disjoint copies, and every final site after $l$
blocks receives at most $K=\kappa^l$ original positions. Then
\[
                      \theta\ge 1/\kappa.                         \tag{9}
\]
More generally a product of possibly distinct factors on the
inputs below is at least $(1-1/d)^2/K$, where $d\ge2$ is the
initial outdegree and $K$ bounds the final preimages.

Use an orientation with $d$ arcs in and out, underlying simple
girth $>K$, and uniform arc masses. Such inputs exist without
an expander theorem. On the finite set of reduced words of length
at most $\max(K,2)$ in $d$ free generators and inverses, extend
each partial right multiplication within the ball to a permutation
by matching the remaining domain and range. Inverses agree with
partial inverse multiplication. Every short nonempty reduced word
moves the empty word. In the finite group generated by these
permutations, take the directed Cayley graph for the positive
generators. A short simple cycle would give a short reduced relation.
Use any needed number of disjoint lanes. For each final partition,
every part induces a forest, so at most a $1/d$ fraction of arcs
are internal, counting one orientation per edge.

For a whole history $h$ give site $z$ the vector
$\mathbf1_{\pi_h^{-1}(z)}/\sqrt K$ on the original positions.
Its squared distance to any other such vector in this history is
at most two. The backward assignment $F(v)$ at the root is the
average of the vectors of the parts containing $v$. Write $s_{uv}$
for the probability of separating $u,v$. Looking just at coordinates
$u,v$ gives
\[
       \|F(u)-F(v)\|^2\ge 2s_{uv}^2/K .
\]
Averaging over initial arcs and using Jensen gives initial energy
at least $2(1-1/d)^2/K$. Repeated (7) bounds it by
$2\theta^l$. Taking $l$-th roots gives (9). The input size is
allowed to depend on $l$. Different layouts can merge completely
different sets. There is no assumed common cut and no multiplication
of ranks from incompatible histories.

For a certified $\theta=2^{-2\nu}$, (9) gives $k/(2\nu)\ge1$.
Any fixed strict loss relative to an already valid (7) gives
strict inequality. It includes arbitrary alphabets and many
auxiliary parties as long as (7) and the preimage bound hold.
The published [slot counts][slots] give exactly $K$ preimages by
iteration, including thin positions in either layout.
If only the **average** preimage count is known, it cannot simply
replace the maximum in this proof. Nor does (9) exclude a
nonquadratic exact identity, a proof exploiting correlated feasible
widths outside (8) without (7), splitting the old factors, or a
white-box algorithm for closed scalar networks.

## 4. Attack 2a continued · Remove the public log-log loss

### 4.1 The statement and the new exact identity

**Theorem relative to the November inputs.** Use any fixed ports
block of the preceding six-party construction with certified
$2^{-2\nu}<1$, $\kappa=2^k>2^{2\nu}$, with the strict conversion
room of [the shrink][shrink] and [refresh][refresh]. Use the
deterministic checker with constant-one mode of
[20B lines 1092–1109](../seam_20b_compressor_wall_and_qp_clock/SEAM_REPORT.md#L1092).
For every fixed $A$, the volume for the product of any $1\le t\le n^A$
copies is $\Omega_A(tn(\log n)^{\nu/k})$ with ports. The same bound
holds in both cases for the joined language with the Fourier mode,
using the weaker of the two exponents. In the no-ports case one may
use any exponent up to $1/2$. The single joined algorithm needs no
block parameters. They appear only in pinned instances in the proof.
The theorem removes a loss at a **chosen** rate. A slightly stronger
available rate already absorbed this loss for smaller exponents in
[20B lines 1109–1113](../seam_20b_compressor_wall_and_qp_clock/SEAM_REPORT.md#L1109).

The problem was the $O(\log(2w))$ bits of public metadata at
*every* initial position, $w=\lceil\log n\rceil$. Set
\[
  \ell=\left\lfloor\frac{\log w}{k}\right\rfloor,\quad
  q=2^{\nu\ell}=\Theta(w^{\nu/k}),\quad B=\lceil q\rceil .
\]
Use units of **$B$ bits** for all publicly described widths. It
would be incorrect simply to round and to erase the old summand
labels. Instead put the fine parts of their names inside the local
contractions.

Consider any fixed connected supply motif of
[the conversion proof, lines 65–144][conversion]. For integer
demands $B b_e$ use the actual binary conversion, initially with
a bound $H_1$ strictly between its metric bound $H$ and the desired
conversion budget $H_2$. Write $s'$ for the common length of the
selector field (the quantity $us$ there), $v_e$ for payloads and
$c_e=v_e+s'$. All demand widths are known to the parties through
a bounded list of public *unit counts*. The grid cell, copy count,
selector length and admission test are deterministic functions of
these counts, $B$ and the fine index as appropriate.

1. Use only $z_e=\lfloor v_e/B\rfloor$ as the outer label. With
   nonzero demand admit $z$ whenever the old payload ball contains
   $Bz$. This includes every original label and may add empty cells.
   The all-zero demand can use the single empty identity.
2. For $a=|S|$ supply edges, give edge $e$ exactly
   \[
            C_e=B(z_e+1+\lceil s'/B\rceil+a)
   \]
   bits. On **every** edge put the entire vector of residues
   $v-Bz$ in $a$ fields of $B$ bits each, using canonical binary
   values $<B$. This deliberately wasteful code makes the cost
   and divisibility transparent. Have each party verify equality
   of the vectors on its incident edges, reconstruct $v$, and
   test the original admission. Use the old $c_e$ bits in the
   remaining space and force all spare bits to zero.
3. Connectedness ensures one global residue vector in each surviving
   assignment. For each original fine label there is one extension,
   and the induced maps evaluate exactly the old entries. The converse
   holds by the checks. This is an identity **before** any layout is
   chosen. A layout may now depend just on the coarse labels. If a
   later wire conversion breaks a former equality, both halves
   remain separate as in [the kernel identity][kernel]. No equality
   on hidden tags is imposed across later expansions except by
   that exact identity.

For *every* admitted coarse tuple, $v=Bz$ is an admitted fine tuple.
Comparing with that tuple,
$C_e\le c_e+(a+2)B$. Using
$(x+y)^2\le(1+\epsilon)x^2+(1+1/\epsilon)y^2$ with
$(1+\epsilon)H_1<H_2$ gives
\[
        \sum C_e^2/q_e
             \le H_2\sum (B b_e)^2/p_e+O_{\rm motif}(B^2).        \tag{10}
\]
These masses are the fixed relative ones. The selector fraction
and slack are taken inside the existing conversion budget. There is
no change to $H_2$ and no assertion at the zero-slack infimum.
The new local tests use polynomial time in the actual widths plus
$B$, by the [entry algorithm][conversion]. As before, the finitely
many solved templates can be fixed over $\mathbb F_2$.

### 4.2 Counts and conditional sums

Use the stack of [20B lines 719–736](../seam_20b_compressor_wall_and_qp_clock/SEAM_REPORT.md#L719).
For a normalized network of size $n\le M\le n^J$, with $e$ open
bits, take $L=2^{b_0\ell}$ lanes and a power-of-two replication
$R=w^{O(1)}$ specified below. Set $d=BLR$ and
$P_0=\Theta(MLR)$. Each used original arc starts with **one**
unit. Perform the equal divisions of bundles and the parallel-slot
splits in units, recording a fixed order for the remainders.
The increase in sum of squares for $h$ pieces is at most $h/4$ in
units. Concatenation and external ties use unit boundaries. With
$\mathcal L_i$ measured in actual bits, (10) gives exactly the
previous leading estimate
\[
 P_i=P_0\kappa^{-i},\qquad
 \mathcal L_{i+1}\le 2^{-2\nu}\mathcal L_i+O(B^2P_i^2),\qquad
 \mathcal L_i=O(P_0^2 B^2\,2^{-2\nu i}).                          \tag{11}
\]
There are $O(P_i)$ fixed submotifs in a block, each reciprocal
common mass is $O(P_i)$ and the number of substeps is fixed.
The geometric ratio in the last bound is $2^{2\nu}/\kappa^2<1$.
This covers coarse labels of zero contribution as well.

In **units** the largest width at block $i$ is at most $C^{i+1}$
for a fixed $C$. This follows from (10) with fixed relative masses
and bounded fan-in of concatenations. Hence the coarse indices,
slot counts, lengths and offsets take $O(i+1)$ bits per position,
including fixed substeps. Actual bit offsets *inside* a motif,
residual labels and $s'$ need never be transported as metadata.
Recompute them in the local relation. The global $B$ is pinned once
per bin. Fixed-width fields with an $i$-dependent bound work, so
the cost across every level is
\[
        O\left(P_0\sum_{i=0}^\ell (i+1)\kappa^{-i}\right)
          =O(P_0)=O(d M/q).                                      \tag{12}
\]
The winning layout is decided by the total coarse supply energies
with the deterministic tie rule. Clearing fixed denominators and
canceling $B^2$ permits exact integer comparisons. No fine label
enters these decisions.

Form the same forest, one node per position after each block, with
the positions it absorbed as children. Let $f_v$ count incident and
locally summed bits, including root arguments in the estimate.
An added tag costs $O(B)$ per occurrence. Each old argument or width
is used boundedly many times in nearby lists. Squaring a bounded
sum and using (11) gives
\[
 \sum_{\mathrm{height}\ i}f_v^2
     =O\big(P_0B^2(\kappa 2^{-2\nu})^i\big).
\]
In detail the next sum is at most a constant times
$P_i B^2+\mathcal L_i/P_i$, and the leaves cost $O(P_0 B^2)$.
Expose every incident and local variable of a node with $f_v>w$
in the outside contraction. Pin exposed child arguments where
needed, and check agreement of repeated exposures. The bit cost is
\[
 \sum_{f_v>w} f_v
       \le w^{-1}\sum f_v^2
       =O(P_0 B^2\kappa^\ell/(w q^2))=O(P_0).                    \tag{13}
\]
For each residual tree tabulate the parity of the subtree
conditioned on its parent argument by postorder, using at most
$2^w\le 2n$ assignments per node. A root argument is supplied from
the final wire stream. Child tensors are multiplied only after
conditioning on their arguments. The heavy checks, including
zero tests on private tags, are deterministic on the exposed bits.
The full sum is obtained by multiplying the residual tree parities
and heavy checks and summing the exposed variables exactly once.

### 4.3 The transport budget and the contradiction

The target cost is $S_0=d(M/q+e)$. The final shared widths cost
$O(P_0B/q)$ by (11) and Cauchy. The $de$ exterior bits cost
$O(de)$. One must still realize data-dependent lengths in a fixed
graph. The following details specify where (12) replaces
[20B lines 833–984](../seam_20b_compressor_wall_and_qp_clock/SEAM_REPORT.md#L833).

* For each of $2^{O(\ell)}$ layout patterns hardwire one unweighted
  replica, including the ordering of the forest in each final host,
  original table labels, every local operand reference, all remote
  links and the ordering of the coarse records. Packing commutes
  with translation of the untouched $R$ coordinates. The unweighted
  skeleton is identical across replicas even though their labels,
  exposures and bits can differ. Include the selected skeleton
  **once per host**, with $R$ copies of its numerical data in known
  order. The deterministic checker computes the forest directly
  from that skeleton. It never receives a second indexed description
  of the forest per replica. Even local addresses of $\log w$ bits
  per low-level node repeated across replicas would spoil (12).
* All patterns, identifiers and multiplexing of the rigid data cost
  at most $(P_0/R)w^{C_0}$ times a $J$-dependent constant, with
  $C_0$ fixed before $R$. Indeed the single-replica tree size,
  pattern count and largest widths are powers of $w$ with fixed
  exponents. A global name needs $O_J(w)$ bits. Choose $R$ a power
  of two at least $w^{C_0+3}$ within a factor two. Logarithms of
  $R$ cost $O(\log w)$ in headers. Every host still has size
  $w^{O(1)}=o(n)$. Each remote numerical check receives its tuple
  from the producer by one link, including any full demand tuple
  needed by an endpoint of (10). Multiplicity is bounded per substep.
* Concatenate data of each link across replicas. Do this also for
  the final wires with their per-replica width checks, the rigid
  skeletons, and exterior streams. Use $w$-bit words with
  $O_J(w)$-bit headers giving stream, ordinal, side and last length.
  Force unique padding. Stream rounding costs $O_J(w)$ per link
  before replication and is covered by the choice of $R$. Include
  emitted words in the record size. Guessed host records in increasing
  host order use next-fit bins of a small fixed fraction of $n$,
  with consecutive numbering and overflow validated between neighbors.
  Use forced empty trailing bins. Each nonlast occupied bin exceeds
  half capacity. The $O_J(w\ell)$ running totals and pattern bits per
  bin fit. Equations (12)–(13) bound the number of bins by
  $O_J(1+S_0/n)$.
* The deterministic checker verifies these records, evaluates the
  forest and validates emitted rows. The order inside one replica
  and all lengths of exposed strings are obtained from the validated
  coarse data, requiring no per-node pointer. Template computations
  take $\mathrm{poly}(w)$ per local tuple eventually. There are at most
  $O(n)$ explicitly recorded nodes per bin using at least one bit
  each. Even scanning tables of $O(n^2)$ bits for every tuple,
  rescanning records and simulating fixed code fit the $n^{100}$
  step cap for all sufficiently large $n$. On malformed data a
  timeout rejects. Stable sort all padded word rows and check matched
  pairs with no repeat key and opposite sides, including the rigid
  rows. Sorting $l'$ records costs $O_J(n+l'w)$ by [short sorts][sort]
  at base $\Theta_J(n/w)$ rounded to a power of two. Its logarithmic
  ratio is bounded for $M\le n^J$. Each base sort is a deterministic
  checker on a proposed input/output pair with unique output.

For each coarse term and actual exterior assignment the only further
summations outside the bins are those on shared or exposed bits and
the forced certificates. Every valid certificate has the prescribed
layout, order, widths and unique padding. Conversely their local
checks and the matched rows enforce them. This proves the exact
$d$-copy descent at cost $O_J(S_0)$ charging $n$ per deterministic
call. The $O(n)$ additive bin cost fits since $M\ge n$ and $d\ge q$.

For completeness, start with $j=n^{\lceil A\rceil+2}$ copies of the
[hard processor][listport] of length $a=w^b$ with integer
$b\xi_0>1$ and $b\delta_0>\nu/k$. Its verifier gives
$x=M/(ja)\le w^{O(1)}$. If some $t\le n^A$ deterministic batches
cost at most $\epsilon tnq$ for the product, group the calls in
$t$'s and pad only the final group with pinned constant-one
instances. Agreement as tensors allows wires internal to a group.
With $J=\lceil A\rceil+6$, after renormalization one gets
\[
 x'\le C_J\left((1/q+\epsilon)x+1+\epsilon q+
                          (1+\epsilon q)tn/(dja)\right).
\]
This is [20B (12)](../seam_20b_compressor_wall_and_qp_clock/SEAM_REPORT.md#L1018)
with the new $q$. Fix $\epsilon$ making the coefficient at most
$1/2$ eventually. After $O(\log w)$ rounds $x=O_J(q)$,
$j=n^{\lceil A\rceil+2}2^{O((\log w)^2)}$, and $M$ stayed in
range throughout. Thus $j\le2^{a^{\xi_0}}$ and $q=o(a^{\delta_0})$,
contradicting [batch hardness][batch]. In the other case the two
Fourier graph copies with phase pins of
[20B lines 1117–1134](../seam_20b_compressor_wall_and_qp_clock/SEAM_REPORT.md#L1117)
give $\Omega(tn\sqrt{\log n})$. One extra selector bit and
bounded-ratio padding preserve the claimed joined bound.

### 4.4 What a faster block would actually imply

With $B\asymp q=2^{\nu\ell}$, the sufficient cap from the same
second-moment tail proof is, up to fixed factors,
\[
  G=q^2\sum_{i=0}^{\ell}(\kappa 2^{-2\nu})^i
     \asymp
       \begin{cases}
          q^{k/\nu} & k>2\nu,\\
          q^2(1+\log q)& k=2\nu,\\
          q^2 & k<2\nu .
       \end{cases}                                                \tag{14}
\]
The last two lines are a diagnostic of this estimate, assuming the
same layer bounds (in particular (11) needs $2^\nu<\kappa$ for
the stated geometric solution). They do not assert existence.
At equality this buys order $\sqrt{w/\log(2w)}$ in the ledger.
Even past equality the $q^2$ term remains. At a fixed polynomial
gain $q=n^\lambda$, **none** of these budgets is $O(\log n)$.
The polylogarithmic host and replication estimates would also have
to be reopened. These are sufficient-budget limitations, not time
lower bounds for deciding the predicate.

## 5. Attack 3 · What exactly transfers to MC?

A charged **Boolean** lower bound alone does not justify closing a
feedback loop in a circuit. The resource needed here is the
**trivalent volume** bound that accompanies both results in 20B.
The following audit keeps that distinction throughout. In this
section $q$ is a matrix side, $K$ is a rectangular aspect exponent,
and $T$ is a batch limit.

### 5.1 An exact threshold, and its quantifiers

Let $v_t(B)$ be the minimum volume for the full graph of $t$ copies
of $x\mapsto Bx$. Define the finite, computable, worst-case number
\[
        H(q,T)=\max_{B\in\mathbb F_2^{q\times q}}
                      \min_{1\le t\le T}\frac{v_t(B)}{tq}.          \tag{15}
\]
Computability follows by exhaustive table and topology enumeration
with a schoolbook circuit as a stopping bound. No feasible running
time is claimed.

* For each $B$, its minimum in (15) and $v_T(B)/(Tq)$ are within
  factor two. Repeat an optimal batch and pin unused columns to
  zero on **both** sides. Unary pins cost $O(tq)$ if represented as
  separate vertices, so in that convention use an absolute constant
  instead of two. Equivalently absorb the pins into incident tables,
  removing the legs without increasing volume. In particular
  different blocks can use the *same* batch. Zero-pad smaller sides
  and project. Tiling a $Q\times Q$ matrix by
  $\lceil Q/q\rceil^2$ smaller blocks, copying the inputs and XORing
  partial outputs, gives for $Q\ge q$
  \[
             H(Q,T)\le C\lceil Q/q\rceil H(q,T).                 \tag{16}
  \]
  Each block has a uniquely specified output on every input even
  if its internal realization cancels. Copying and additions are
  linear in the total block incidence, covered by the exterior
  contribution $H\ge2$.
* A circuit with $s$ products on $un$ inputs has one affine map
  $(x,p)\mapsto(L_1,R_1,\ldots,L_s,R_s,f)$. For multiple outputs
  include all $u$ answers. Pad to side
  $Q=\lceil4(un+s)\rceil$. The constant offset is free up to linear
  cost for pins or flips. Attach $[p_i=L_iR_i]$ and pin success.
  The arguments at $i$ depend only on $x,p_{<i}$, hence the joint
  trace is unique. Apply this closure to $t$ copies of the **whole**
  proposed history. This is [18A lines 63–80](../seam_18a_ports_clockgap_and_matrices/SEAM_REPORT.md#L63).
  If $s\le C_0 un$, (15)–(16) give a realization for some
  $1\le t\le T$ of volume $O_{C_0}(tu n H(un,T))$.
* Conversely the graph predicate of a maximizing matrix with
  $q=\lfloor n/2\rfloor$ has MC at most $q-1$, since it conjoins
  $q$ affine equalities. It costs $\Omega(tnH(n,T))$ for **every**
  $t\le T$ by (16), pinning any spare input bits. This is a
  nonuniform statement. Under no ports the Fourier mode is an
  **explicit P** example giving $\Omega(tn\sqrt{\log n})$ for
  every $t$, still with linear MC, by
  [18A lines 170–174](../seam_18a_ports_clockgap_and_matrices/SEAM_REPORT.md#L170).

Hence for a common bound $\Omega(tn f(n))$ through $T=T(n)$,
$f(n)/H(n,T)\to\infty$ forces $\mathrm{MC}/n\to\infty$.
If this ratio fails to diverge there is an infinite subsequence
with a linear-MC witness at the claimed lower scale. In particular
there is no universal polylogarithmic transfer at either proposed
scale from the supplied trivalent inequalities in the no-ports case.
It would already fail on the stand-alone Fourier mode. This says
nothing about a lower bound using the **other** mode's structure.

There is also an exact quantifier version for the weaker input
"for every fixed $A$, $\Omega_A(tn f(n))$ through $n^A$".
For $1\le f(n)\le n^{O(1)}$, over arbitrary nonuniform families
this information alone forces superlinear single-copy MC **iff**
there is no infinite set $I$ such that
\[
       \forall A\in\mathbb N_{\ge1},\qquad
       \liminf_{\substack{n\to\infty\\n\in I}}
                       H(n,n^A)/f(n)>0.                            \tag{17}
\]
Indeed a linear-MC subsequence implies (17) by the closure argument.
Conversely on $I$ use disjoint graphs of maximizing matrices of
sides $q_i=\lfloor n/2^{i+2}\rfloor$ for $T=n^i$, $i\ge1$ with
$q_i>0$, and conjoin. This fits the length and has linear MC.
For each fixed $i$ restrict to block $i$ by pinning the other
graphs to zero inputs and zero outputs. Equation (16) with a
constant depending on $i$ gives the required bound for $A=i$.
Off $I$ choose a function by counting. There are $2^{2^n}$
functions, and only $2^{O(V\log(2V))}$ named binary networks of
volume $\le V$. For each $t$ the product table identifies the
function by the diagonal restriction. Even taking the union over
$t\le 2^{n/4}$ and $V\le tn f(n)$ leaves a function unrepresented
for all those sizes eventually. This last completion also works for
the preceding common-bound statement for $T\le2^{n/4}$. No
efficient selection of maximizing matrices or of this completion
is inferred. Equations (15)–(17) give an exact **generic** threshold,
not an explicit asymptotic evaluation of $H$.

### 5.2 What the October exponent theorem actually prices

The source is Amanov, van den Berg and Zuiddam,
[Multiplying matrices via polynomials: exposition and barriers,
arXiv:2610.30054v1, pp. 2, 21–22, 30–31, 34](https://arxiv.org/pdf/2610.30054v1).
For reproducible line numbers I used Poppler 26.11.0,
`pdftotext -layout - - | cat -n` on the v1 PDF (SHA-256
`00f5ed823228ea84c99806b4b16f5ea1afa5510920250ce96e94079d67dd236a`).
The rank infimum and Theorem 1.2 are lines 81–96, Lemma 4.4 is
1258–1264, the optimization and Corollary 4.17 are 1755–1799,
and the formal operational barrier Theorem 5.4 is 1970–1984.

For $(K,1,1)$, $K\ge1$, the test $K+1\le K$ fails, leaving
\[
     \omega(1,1,K)\le (2K+1)^2/(4K)=K+1+1/(4K).
\]
This is an infimum for each **fixed** shape. The proof maximizes
spectral values and then bounds that maximum. It contains no
rank convergence modulus in $K$ and no evaluated charge for
growing base changes. Theorem 5.4 is about their formal rules.
It is not a finite-rank lower bound on every algorithm or a
lower bound on specialized fixed matrices.

Here is a way to avoid *all* unspecified $O_K$ in the cost after
a base is given. For integers $b\ge2$, $K\ge1$ let $r$ be an
available exact binary rank for $\langle b,b,b^K\rangle$,
$D=b^{K+1}$, $j=\lceil\log_b q\rceil$. Flattening yields $r\ge D$.
On the padded power pay dense cost on every fiber. For a base
dimension $a\in\{b^2,D,D\}$, applying the linear map or its
decoder in reverse order costs at most
\[
             ar\sum_{i=0}^{j-1}a^{j-i-1}r^i\le ja r^j.
\]
Count $r^j$ products even before fixing the matrix. Pad to $b^j$
and $b^{Kj}$, specialize, discard unused outputs, and compare
the named bits. Thus a legitimate arithmetic budget per required
bit at $t=q^K$ is
\[
   F(q;b,K,r)=\frac{(3jD+2)r^j}{q^{K+1}}.                       \tag{18}
\]
The extra $r^j$ covers binary output comparisons, with pins on
their outputs. For the tensor volume one can take an absolute
factor 100 on (18). For example there are at most two input
uses per binary gate, plus at most one acceptance pin per comparison.
Use at most one extra copy vertex per use, one source per constant
use, one pin per selected output and one unary per unused named
leg. Wires are at most three times the resulting vertices. Unused
padded outputs can be removed by pruning the deterministic DAG.
Matrix entries may be hardwired at their uses. No factor depending
on $K$ arises in this step or in the subsequent $O(tq)$ feedback.
In particular **copy trees do not cause the exponent loss**.

For fixed $K,\epsilon>0$ the theorem supplies a fixed $b$ with
$r\le b^{K+1+1/(4K)+\epsilon}$ by spending part of $\epsilon$
on the unknown multiplicative constant. For that $b$, (18) is
bounded by
\[
 (3j b^{K+1}+2)b^{K+1+1/(4K)+\epsilon}\,
                          q^{1/(4K)+\epsilon}.                    \tag{19}
\]
This explicitly includes padding and linear work. With
$u\le n^A$, a hypothesized $s\le un^{1+\lambda}$ and a lower
bound $tu n^{1+\delta}$ at all fixed polynomial batch scales,
choose $K$ and $\epsilon$ with
$(A+1+\lambda)(1/(4K)+\epsilon)<\delta-\lambda$.
Then $q=\lceil4(un+un^{1+\lambda})\rceil$ works and gives the
18A contradiction for $\lambda<\delta$. For a fixed permitted
aspect $K$ the ideal threshold exponent for $u=1$ in this
ledger is $1/(4K)$, requiring strict slack for (19).
The infimum over constant $K$ is zero, with no rate at the
infimum.

### 5.3 A growing aspect, including the most optimistic dense budget

Set $W=\log q$. Even the ideal charged factor $2^{W/(4K)}$ is
$2^{\sqrt W/4}$ at $K=\sqrt W$. To beat $W^\alpha$ it is necessary
in that estimate that
\[
                K> W/(4\alpha\log W).                            \tag{20}
\]
The corresponding batch already exceeds every fixed polynomial.
The $\Omega_A$ in §4 and in 20B is insufficient here. The
all-batch no-ports Fourier example above remains a counterexample
even if this first problem is removed.

There is a second, independent issue. To measure what the
*specified certificate* can establish, take in (18) the book value
\[
 r_{\rm bill}=\max\{R_{\mathbb F_2}(\langle b,b,b^K\rangle),
                         \lceil b^{K+1+1/(4K)}\rceil\}.
\]
The first entry is finite and can be found by enumerating
decompositions up to the schoolbook rank. The second deliberately
charges at least the published exponent even if some better
rank were found. This is an upper-budget convention. It is
also the optimistic exponent charge within the formal barrier's
specific comparison rules. For any $b,K$ it gives
\[
 \log F(q;b,K,r_{\rm bill})
  \ \ge\ (K+1)\log b + W/(4K)\ \ge\ 1+\sqrt W.                  \tag{21}
\]
The latter elementary expression has its continuous minimum at
$b=2,K=\sqrt W/2$ and equality there for suitable square $W$.
The padding in (18) and the actual base rank may make the full
bill much larger. The $D$ in (21) comes from **paying** the
dense fiber bound. It is neither a mandatory cost of applying
a structured linear map nor an assertion about the true rank.

For an entirely specified, computable sufficient threshold with
a larger batch window, take
\[
 \Psi(q)=100\!\!\min_{\substack{1\le K\le\max(1,\lfloor\sqrt W\rfloor)\\
                                  2\le b\le q}}
                       F(q;b,K,r_{\rm bill}).
\]
Integer roots and comparison of integer powers suffice in the
ceiling of the book value. Then
$H(q,q^{\max(1,\lfloor\sqrt W\rfloor)})\le\Psi(q)=q^{o(1)}$.
The upper rate follows by fixing an arbitrarily large constant
$K$ and a small fixed slack in (19), with room for the ceiling,
then letting $q$ tend to infinity. Every such base is eventually
in the search. Equation (21) makes this particular threshold
superpolylogarithmic. It need not be close to $H$. A larger
permitted batch allows a larger search but does not remove (21)
for this ledger.

Thus at either $\sqrt{\log n}$ or $(\log n/\log(2\log n))^{\nu/k}$,
and also at the new $(\log n)^{\nu/k}$, the rectangular theorem
does not deliver a superlinear MC lower bound. No selection of
a growing $K$ from the exponent statement closes this gap.
For actual $H$, counting gives the additional elementary necessary
condition $H(q,T)\gtrsim q/(T\log(2Tq))$ by the same topology count
at batch $T$ and the schoolbook upper bound. The no-ports Fourier
example gives $H(q,T)\gtrsim\sqrt{\log q}$ for every $T$ by
bounded-ratio padding. A matching effective upper rate for all
fixed matrices, or an improvement exploiting the specific triangular
histories of a joined predicate, is not established.

## 6. Reproduction and limits

Run [the probe](probe_seam21b.py) from this directory.

```bash
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B probe_seam21b.py)
```

| Check | Finite coverage |
|---|---|
| Star and Fourier | 1,638 binary basis tests on ternary groups and 6,561 medoid inequalities |
| Other predicates | All 576 left-translation pairs on $SL_2(\mathbb F_3)$, 16 Feistel orbits, 1,792 selector cases, all 16 degree-below-two codewords over $\mathbb F_4$ |
| Entropy and norms | 51,480 pairs of extreme reweightings and edge choices on a star, 52,488 scalar coarea tests, seven cube sizes with cheapest-half reweighting, three bounded-degree path bills, random Euclidean radius checks |
| Motifs | 216 tripod configurations through $m=10$, tight scalar coordinates, binary supports through $m=4$, the six-party ratios and 300 degree recurrences |
| Backward obstruction | 290 exact weighted inequalities, 150 refreshes, 40 changing partitions on two lanes of a girth-six graph, 256 composed assignments |
| Coarse conversion | 40 open tensor entries before and after grouping, 10,320 padded-width estimates |
| Clock | 90 layer budgets in all three regimes of (14), 1,980 heavy-node occurrences, 38 recurrence tests |
| Rectangles and feedback | 127 optimized schoolbook budgets, 896 exponent tests, 228 dense fiber costs, 32,768 feedback checks, 1,048,576 block matrix/vector cases |

The finite instances test algebra and accounting, including some deliberately
simplified kernels. The cube used to test entropy has growing degree.
The plane incidence graph tests the partition estimate, not an actual
iteration of the published compressor. The small contraction uses
arbitrary maps to test exact regrouping. The dense example uses
schoolbook rank. Neither those tests nor enumeration of finite
instances proves any asymptotic theorem, spectral realizability, or
a time lower bound for solving the forest. In particular the
threshold (15) is a mathematical characterization, not a numerical
answer about the open fixed-matrix problem.

[model]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/model.tex#L1-L88
[batch]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/batch.tex#L9-L90
[prices]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/prices.tex#L15-L75
[closure]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/prices.tex#L115-L170
[entropy]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/entropy.tex#L27-L158
[pair]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/entropy.tex#L436-L465
[product]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/product.tex#L1-L35
[ports]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/port-graphs.tex#L20-L54
[line]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/ports.tex#L40-L47
[conversion]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L16-L144
[kernel]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L146-L340
[slots]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor-appendix.tex#L9-L106
[shrink]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L344-L446
[refresh]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L447-L550
[sort]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/exact.tex#L32-L84
[tags]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/list.tex#L11-L43
[uniform]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/list.tex#L45-L126
[listport]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/list.tex#L128-L145
[fft]: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/build/intro.tex#L19-L42
