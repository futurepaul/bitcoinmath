# Seam 30B · A cubic layout, sparse graph tests and an exact factor of two

## Results for review

* **Unconditional.** I obtain cutwidth at most $(347/2500+o(1))b$ on
  cubic multigraphs of order $b$. Applied to a **monotone total predicate
  in P** this gives
  $v_+\ge(7291/347-o(1))n$ and $B_2\ge(1597/347-o(1))n$.
  The coefficients exceed **21.01** and **4.602**, respectively.
  The graph argument uses a probability distribution on nonbacktracking
  walks, an exchange of crossing edges suggested by Gaspers, and a bound
  on the error in using the tree calculation on arbitrary graphs. It
  does not reach the coefficient in his Conjecture 15.1.
* **Conditional.** In sparse edge-list encoding I get
  $\Omega(n(\log n)^\sigma)$ for directed Hamiltonian cycle, exact
  cover, and a Boolean zero test of a signed permanent, for some
  $\sigma>0$. For complex and nonnegative volume I assume the
  **proposed** distinctness result of 29B §2, including its extra
  varying-field argument on top of M, G and C. For unit networks and
  gates M's fixed-field result suffices. The reductions themselves
  are unconditional. None gives a power improvement in $n$.
* **Unconditional.** The total five-bit table **0xDFF29A8E** has
  $v_{\mathbb C}=15$ and $v_+=v_Q=v_U=30$. For $t$ copies the signed
  minimum is $15t$ and even joint positive networks cost at least
  $15t+5\lceil5t/3\rceil$, a ratio of at least **14/9**.
  This improves both 29B comparisons. It attains two on one copy.
  A strict excess over two and a growing total gap remain open here.

These are Stage 1 proofs, including a computer-assisted finite part.
I have no superpolynomial lower bound for a language in NP, or
separation of P from NP. The new graph bound merits independent
review, especially the switch, the Gaussian comparison, and the
rational integration. No priority claim is intended.

### Conventions and dependencies

Use arbitrary topology with bit wires and tables of arity at most three.
Sum products over internal assignments. Volume counts every vertex and
wire, including each exterior wire once. The trivalent minima use
complex, nonnegative real, nonnegative rational or zero-one entries
in the order $\mathbb C,+,Q,U$. Equality is exact on the full Boolean
cube unless a promise is expressly mentioned. A joint power is the
product on disjoint exterior bits with arbitrary internal connections.
$B_2$ counts full-basis binary Boolean gates. Logs are binary.

Only §3's imported lower bounds use the November 24, 2026 manuscripts.
For the unconditional asymptotic result the non-elementary explicitness
input is [Li, Theorem 7.13, PDF p. 38][Li]. I give the layout argument
below, using standard Gaussian facts and the elementary ordering
principle of [Gaspers, Lemma 8.3, PDF pp. 48–49][Ga48].
The motivating sweep and suggested exchange are on
[PDF pp. 3–4][Ga3] and [p. 88][Ga88]. PDF page numbers count from one.
The [probe](probe_seam30b.py) is standalone. Its catalog searches
adapt the methods and parts of the code of 26B §3 and 29B §3.

## 1. Unconditional positive volume

### 1.1 First pass — which information reaches the cut?

A positive realization gives the exact existential join of all the
local supports. Every product of two compatible partial traces survives.
This works with arbitrarily many traces, even when individual nonzero
weights are arbitrarily small. Support alone need not yield the desired normalized evaluation. Two accepting unit traces
contribute two.

Let $n$ be the full input length, $d=\lceil n^{2/3}\rceil$, $m=n-d$,
and $r=\lfloor n/2\rfloor$. Use Li's one-bit extractor $E$ at length
$m$, error $1/4$, entropy $k=\lceil C\log m\rceil$ for a sufficiently
large constant. Define
$$
 F_n(x,z)=[\,|x|+|z|>r\,]\ \vee\
          ([\,|x|+|z|=r\,]\wedge E(x)),\qquad |x|_{\rm length}=m .
$$
Here plain bars on strings inside the test denote Hamming weight.
Use any fixed convention at small lengths. This is monotone and in P.
Call accepted words of weight $r$ tight. There are at least
$2^{m-3}$ tight words for large $n$. Uniform $x$ is an XOR of two
independent uniform strings, so the density of $E$ is at least $1/4$.
By variance $m/4$, all but $o(1)$ of the $x$'s have weights in
$[r-d,r]$ and therefore admit padding to the layer.

On any split, two tight words in an accepted rectangle have the
same left weight. Otherwise one cross has weight below $r$.
At fixed left and right weights summing to $r$, a rectangle of
tight words has one shore of size less than $K=2^{k+d}$.
Indeed remove padding and then extend by zero to the other main
coordinates on each side. At least $2^k$ distinct main projections
on each side would give two independent sources whose XOR is always
accepted by $E$. In particular this argument does not assert that the
whole monotone function excludes large rectangles.

Take an arbitrary vertex order of internal cutwidth $w$, counting
crossing wires. At a gap along a trace of a tight word, restrict
the possible partial traces with the same crossing string on each
shore to the corresponding exterior weight. Their exterior sets
have tight Cartesian product. At the first gap where the left set
reaches $K$, the preceding left set and new right set both have size
below $K$. The endpoints guarantee such a step. Store the step,
the preceding crossing bits, the at most three incident bits at
the step, the preceding left weight, and indices into the two small
sets. The new crossing and new right weight follow. Lexicographic
enumeration of possible partial words recovers the word. Thus for
$v$ vertices
$$
  2^{m-3}\le (n+1)v\,2^{w+3}K^2,\qquad w\ge n-o(n)                \tag{1}
$$
when $v=O(n)$. This is a different split for each trace if needed.
One fixed balanced cut could not give this information estimate.

For a component of a disconnected network, all tight words give
the same exterior weight there, by the cross argument. The tight
words thus factor as the product of the admissible component words
at their fixed weights. Some component has at least $K$ words.
Otherwise accumulate factors to first reach $K$, obtaining fewer
than $K^2$ words and leaving more than $K$ on the other side.
Off the large component there are fewer than $K$ words. The large
component has $p=n-o(n)$ exterior bits and at least $2^{m-3}/K$
tight settings. Apply the same encoding there, losing at most
another $\log K=o(n)$ bits in (1). In particular the same
conclusion applies when some inputs are ignored. Equivalently, on
ignored inputs there is only one tight pattern since changing a
one there to zero would still be accepted.

Remove scalar components, trace loops, contract parallel edges
together and absorb bivalent or unary vertices with a neighbor.
No operation increases volume or arity beyond three. In the large
component all vertices are now trivalent. With $e$ internal edges,
put $b=2(e-v)=v-p$. Its volume equals
$$
                     3p+\tfrac52 b.                             \tag{2}
$$
Strip pendant trees and suppress degree-two paths, keeping loops and
multiplicities. Both operations preserve $e-v$. A nonempty cubic
core has order $b$. Expand paths in a layout just after the earlier
endpoint, processing a loop locally. Order an attached tree by recursively
listing the branches of a centroid and then the centroid. This adds at
most three pending edges per level. The extra width is $O(\log v)$,
also sufficient for a tree or a single cycle with trees, which (1)
excludes. We may assume linear volume since larger than $22n$ suffices.
Using the lemma of §2, (1) gives $b\ge(2500/347-o(1))n$.
This proves the stated positive bound, even for arbitrary support
realizations measured by the same volume.

With $s\ge2$ gates, $u$ used inputs and no dead gates, the $2s$
gate input incidences need $s+1-u$ trivalent copy vertices. Encode each
gate by its graph and pin the output by using a binary table for
the last gate. Absorbing that table saves at least two volume units.
Uniqueness of the accepting trace permits thresholding back to unit
tables. Including unary ones on unused bits gives
$v_U\le 5s-2n+4(n-u)$. The tight count gives $u=n-o(n)$.
This proves the gate coefficient. The same layout applies directly
to the original Li predicate from 28B §1, using all accepted words,
no weight field and $K=2^k$. Any NP-complete selector with one
branch $F_{n-1}$ also inherits the volume and gate bounds by pinning
the selector. This last example adds no hardness to the underlying
NP-complete problem.

### 1.2 Second pass — simultaneous cuts, ambiguity and monotonicity

**Multiple cuts.** A fixed topology with many necessary simultaneous
independences need not pay their sum. Disjoint equalities have rank
$2^a$ across each split separating $a$ pairs, at volume $3a$.
There is a stronger obstruction for low-ambiguity, multiway tests.
Here is the reasoning of 25B §1.1 in the present application.

Use a linear binary code of length $2n$, dimension at least $n$,
distance at least $\delta 2n$ and $O(n)$ check incidences. For
existence, put six independent uniform incidences of each column
among $n$ checks, taking parity. A kernel word of weight $u$ must hit
at most $3u$ checks. For $3u\le n$ the union bound is
$\binom{2n}u\binom n{3u}(3u/n)^{6u}\le(54e^4(u/n)^2)^u$,
summable to less than one for sufficiently small fixed $\delta$
through $2\delta n$. Fix a basis of information coordinates and set
all but $n$ to zero. XOR and copy trees give unique linear traces.
Append $O(n)$ pairwise XORs of code symbols so every two supports
of size at least $2\delta n$ are hit by an ordered pair. Uniform
choices work since $4^{2n}(1-\delta^2)^{Cn}<1$ for large $C$.
Keep symbol and XOR wires, terminating extra outputs by unary ones.

Every two nonzero traces now intersect on a one-wire. If the code
supports are disjoint, one of the new XORs is one in both.
Consequently a nonzero trace changes from zero in just one component
after any exposure of its zero wires. Otherwise each separate change
would itself be legal by locality and give disjoint nonzero traces.
Include terminal leaves for this statement. Apply this argument to
differences of traces in a fiber. Relative to any base trace all
variation occurs in the same component, or two disjoint differences
would result. Thus **every** law on any subset of these unique traces
has joint conditional independence across all such component splits.
Even the support in each fiber factors. The actual network admits
every input. Deleting the zero input from the law preserves every
local projection for $n>3$, since a three-bit linear map has a
nontrivial kernel. The missing requirement is exclusion by the
global join. This also blocks adding these independence tests to a
single-cut argument to force superlinear cost. The probe uses all
pairs on small messages, without claiming an asymptotic linear
cost for that finite choice of checks.

**Two witnesses and negations.** With $c=0,1,2$ witnesses,
$(3c-c^2)/2$ is the existence bit. A direct positive sum would
overcount. If the witnesses are two computed bits, a deterministic
OR table already gives a unit implementation. The planar separator
argument of 24B §2 and Track 113 needs the graph restriction.
A linear-size unrestricted circuit with arbitrary negations has a
linear unit implementation by the compilation above, even on a
monotone target. For example $z=x\oplus y$ followed by $x\oplus z$
computes $y$ monotonically as an external predicate. Adding the
possibility $z=1$ at the first gate accepts $00$. More generally,
a unit local support is a relation, encodable by up to eight clauses
for forbidden tuples. There is no justification for erasing internal
negative literals, applying a monotone sunflower approximation to
each constraint in isolation, or requiring correct output for
inconsistent copies of one bit. One can close an entire monotone
function upwards on its inputs, but the inconsistent local choices
in this example already change that function.

**Signed control and class scope.** The signed isolation identity
$1-\prod_i(1-c_i)$ is exact if a nonempty witness set has some
isolating count $c_i=1$ and an empty one has all counts zero.
A support argument cannot be applied to its negative terms.
An invariant that gives the same lower bound for both signs
cannot prove superpolynomial positive cost on such a family.
The multiway law above is already available in the unit model. The actual
signed estimate in 22C §2.4 is
$O((n+1)(m+1)(S+n+m+1))$ for $m$ witness bits and $S$ verifying
gates. This is cubic for **linear** $m,S$. General NP gives a
polynomial depending on the verifier. There is no common cubic
exponent for all of NP in that argument. Polynomial signed cost
already precludes using superpolynomial signed volume in this way.

Track106Advice's `positive_few` is a transfer given a compiler.
Track109Thinning's `linear_ambiguity` bounds the number of selected
tickets by $8192(n+1)/\eta^2$ under its moment and normalization
hypotheses. With constant tolerance and the polynomial advice
construction the resulting FewP statement concerns a *new verifier*.
The original real network need not have few traces. Even a constant
one can have $2^s$ paths by appending $s$ independent bits with
weights summing to one per bit. The positive-to-unit collapse in
26B §5 has a polynomial-ambiguity hypothesis. The failures of
complement, OR and XOR in 23B §1 and the corresponding hypotheses
of `oracle_classes` in Track109Games concern oracle examples.
Applying them as ordinary separations would assume missing evidence.

A superpolynomial $v_+$ bound on an NP language would indeed imply
$\mathrm{NP}\not\subseteq\mathrm{P/poly}$. A property of truth
tables that is large, constructive and useful against all polynomial
positive networks is also useful against P/poly. The conditional
Razborov–Rudich obstruction then applies with their hardness
hypothesis [PDF pp. 2–3 and 7][RR]. For example a test of
polynomial truth-table size accepting a $2^{-O(n)}$ fraction and
eventually excluding every small circuit family distinguishes
random tables from sufficiently strong small pseudorandom function
families, by querying all entries. Monotonicity alone is already
rare on the full cube, at most $(3/4)^{2^{n-1}}$ by a fixed
direction of disjoint edges. No unconditional barrier to every
proof, or large constructive property useful against P/poly, follows
from the linear coefficient proved here.

### 1.3 Third pass — change the layout itself

A trace of an $n$-bit word can never force more than $n$ bits by
its log cardinality. At Gaspers' old coefficient
$c_3=3\arccos(5/6)/(4\pi)$ this calculation caps (2) at
$3+5/(2c_3)$. The change below improves the bound on the graph
side of (1). A further fixed positive improvement of the width
constant alone would still yield only a linear bound.

## 2. The cubic layout lemma

**Lemma.** Every cubic multigraph on $b$ vertices, loops counting twice,
has an edge cutwidth ordering of width at most $0.13880b+o(b)$.

Here a cut consists of all internal edges with endpoints on opposite
sides of an ordering gap. The proof is existential. I use a
threshold sweep, a local move on **both** shores, and separate
accounting for the change of orientation at zero.

### 2.1 Deterministic moves

For a threshold let $L$ be the vertices below it, $W$ the rest.
Write $k_i$ for the crossing degree of $i$. A private neighbor of
$i$ is an opposite neighbor with crossing degree one. Put $a_i$
equal to the number of private neighbors and
$$
 H=\{i:a_i\ge2\},\quad D=\{i:k_i=3\},\quad
 B(L)=\#\{i\in L:k_i=1,2\}-\sum_{i\in W}\binom{a_i}{2}.
$$
In $B(W)$ interchange the shores. The actual processed set for the
lower sweep is
$$
 K_-=\{i\in L:k_i\le1\}\cup(H\cap W).
$$
First delay all low vertices with crossing degree at least two.
This saves at least $2k_i-3=\binom{k_i}{2}$ each, since moving
adjacent vertices together can only improve the saving. A vertex
of $H\cap W$ now has at least $a_i$ processed neighbors. Moving
all such vertices saves at least $\binom{a_i}{2}$ each. The cut
therefore costs at most $B(L)$. For the upper sweep use
$K_+=V\setminus K_-(W)$ of cost at most $B(W)$.

These rules are increasing as $L$ grows. A processed lower vertex
stays processed. For an upper helper its two private neighbors stay
private until it enters, when it has at least two neighbors already
lower. Complementation proves the other rule. A one-vertex change
affects only a radius-two ball, so interpolating by individual
vertices adds $O(1)$ edges. Also $K_-\subseteq K_+$.
Use the first rule up to threshold zero and the second thereafter.

**Switch.** At zero write $U=\{i\in L:k_i>0\}$ and
$V'=\{i\in W:k_i>0\}$. Write $P(S)$ for the private neighbors
of helpers in $S$. Construct a sequence of covers of the bipartite
crossing edges. Hold $J=H\cup D$ throughout the main transition.
Start with $C_0=J\cup(U\setminus P(W))$ and end with
$C_1=J\cup(V'\setminus P(L))$. Their sizes are at most
$B(L)+|D|,B(W)+|D|$ respectively. Indeed a helper of degree two
replaces two private vertices by one. A helper of degree three
was already included in $D$, and removes $a_i\ge\binom{a_i}{2}$
private vertices. Private sets do not overlap.

Outside $J$, retire an old vertex once all its new endpoints have
entered, including immediate retirement for empty lists. These lists
contain at most two vertices. Ignored private vertices have their
only opposite neighbor in $J$. To see the size guarantee, connect
the two endpoints of each length-two list on the new side. Process
connected components in increasing order of excess (vertices minus
nonempty lists), in connected order inside a component. Each vertex
after the first completes at least one list. Thus after each
retirement step the increase within a component is at most one
above its starting value. Completed component sums never exceed
the larger of zero and total excess. The largest cover has size
at most $\max(|C_0|,|C_1|)+2$, allowing the insertion before
retirements. This is the ordering principle of [Ga48]. Finally
drop $(D\cap L)\setminus H$ from $C_1$, one vertex at a time.
Every remaining neighbor across the cut is covered, since omitted
right vertices with crossing incidences are private to $H\cap L$.

For clarity here is the conversion of these covers to nested
**edge** cuts. Lock the vertices of crossing degree at most one
on their original shores. For each cover $C$ put
$$
 A=L\setminus\{i\in C:k_i\ge2\},\qquad
 K=A\cup\{i\in C:k_i\ge2,\ \deg_A(i)\ge2\}.
$$
$A$ only increases. Adding right cover vertices or dropping left
ones preserves nesting, and each single change affects boundedly
many memberships. Initially $K=K_-$. On the left no vertex of
crossing degree at least two has two neighbors in $A$, and on the
right precisely the helpers qualify. At the end $A=L\setminus H$,
and any remaining missing right vertex of $K_+$ has crossing degree
at least two. Add these last vertices individually.

At a cover, call its vertices of crossing degree at least two active.
A crossing between fixed vertices is an original crossing with a
degree-one endpoint in the cover. Charge that endpoint. An active
vertex placed left pays at most one edge to the right. An active
vertex placed right pays at most one edge to fixed left vertices.
This charges everything once, within $|C|$. During the last additions
keep charging edges touching $H\cap L$ to these helpers, each of
which has two fixed right neighbors. A right active vertex moved
left can have at most one same-shore neighbor in the original $W$.
Those still right have at most one neighbor in $A$. This proves
the switch bound
$$
              \max(B(L),B(W))+|D|+O(1).                         \tag{3}
$$
All degree tests count incidences. Repeated crossing edges cannot
contribute private neighbors at their repeated end. Loop incidences
never count as crossing. In the rounding rule the neighbors counted
in $A$ for an active vertex are other vertices since a loop would
force its crossing degree to be at most one.

### 2.2 Gaussian labels from the covering tree

We need more than a lower bound on edge correlations. For a fixed
integer $R$ and vertex $v$, take a uniform length in $1,\ldots,R$
and a uniform nonbacktracking walk of that length from $v$.
Use distinguishable oriented half-edges, excluding only the reverse
of the last step. Let $\mu_v$ be the endpoint law. Label $v$ by
$$
             Y_v=\sum_w\sqrt{\mu_v(w)} Z_w
$$
with independent standard normal $Z_w$. A vanishing independent
Gaussian perturbation at each vertex followed by unit normalization
breaks ties. For fixed $R$ these labels are local.

Work first in any subsequential limit of radius-two covariance
matrices as $R\to\infty$, allowing the graph and root to vary.
View the neighborhood as the projection of a labeled cubic tree,
retaining repeated positions. On the tree the inner product of the
square-root laws at distance $d$ tends to
$$
                      g_d=2^{-d/2}(1+d/3).                      \tag{4}
$$
Indeed from the first root the walk shares $J$ initial steps with
the geodesic to the second. Away from the two length boundaries
the square-root likelihood ratio is $2^{J-d/2}$. For $1\le j\le d$,
$\Pr(J\ge j)=1/(3\cdot 2^{j-1})$ in the limit, giving the formula
by summing increments. The bounded-length end intervals discarded
have vanishing contribution by Cauchy–Schwarz. Project both walks
by the same tree covering map. The distribution starting from
any chosen lift projects to the required law. Cauchy–Schwarz in
each endpoint fiber shows that **every pair correlation is at least
(4)** for its distance on the lifted tree.

Here are additional identities furnishing a quantitative comparison.
At a root, write $r_i$ for the three neighbor correlations with the
root, $b_{ij}$ for the three correlations between neighbors, and
$$
 r_*=\sqrt8/3,\quad b_*=5/6,\quad
 d_1=\sum_i(r_i-r_*),\quad d_2=\sum_{i<j}(b_{ij}-b_*).
$$
Under the endpoint law of the root let $p_i$ be the conditional
probability of taking incidence $i$ first. The limiting square-root
laws of the neighbors relative to the root can be represented by
$$
 h_i=\sqrt{(1+3p_i)/2},\qquad \sum p_i=1.
$$
More precisely the limiting Gram matrix is that of $1,h_1,h_2,h_3$
in a probability space. On the tree the likelihood ratio is 2
in branch $i$ and $1/2$ on the other two branches, apart from the
end shells. Thus the projected neighbor measure differs in total
variation by $O(1/R)$ from $h_i^2\mu_v$. This gives $o(1)$ error
on square roots in Euclidean norm, also at points missing from
one support. Take a weak limit of the laws of the $p_i$ on the
compact simplex. The representation follows.

Let $H_0=\sum h_i-\sqrt8$. By concavity with minimum at the
corners, and by $\sum h_i^2=3$, it lies in $[0,3-\sqrt8]$. Therefore
$$
 d_1=\mathbb E H_0,\quad
 d_2=\sqrt8\,d_1+\tfrac12\mathbb E H_0^2,\quad
 \sqrt8\,d_1\le d_2\le2.92d_1,\quad \mathbb E H_0^2\le .061d_2 . \tag{5}
$$
For $Z=Y_v$, $A_i=Y_{u_i}$ let $E_0=\sum A_i-\sqrt8 Z$.
Its variance is $\mathbb E H_0^2$ and its covariance with $Z$ is
$d_1$. These estimates include configurations far from a tree.

### 2.3 Frontier charge and isolated vertices

Use the upper rule at $t\ge0$. Its positive charge before helper
savings is the probability of a high root with mixed neighbor
signs relative to $t$. For three binary signs, a mixed triple
has exactly two disagreeing pairs. For any neighbor pair $A,B$,
$$
 \Pr(Z>t,\ A,B\text{ straddle }t)
          \le \tfrac12\Pr(A,B\text{ straddle }t).                 \tag{6}
$$
To prove this, realize $Z,A,B$ by unit vectors in three dimensions.
Their points lie on a common circle in a plane. In the nondegenerate
case condition on the Gaussian coordinate normal to the plane
and on the radius of the planar projection. The random direction
is uniform. The three events of exceeding $t$ are arcs of equal
length $\ell$ with centers fixed by the three vectors. For
$\ell\le\pi$, if the two neighbor arc centers have shorter
separation $\theta$, their symmetric difference consists of two
arcs of length $m=\min(\ell,\theta)$ and center separation
$\max(\ell,\theta)$. Any arc of length $\ell$ covers at most $m$
of their union. Indeed to meet both it must span a gap at least
$\max(\ell,\theta)-m$. For the complementary length the deviation
from half changes sign by taking complements and a half-turn.
Writing the common offset as $s=t$ minus the normal contribution,
the Gaussian density at $s\ge0$ is at least the density at $-s$.
The shorter arcs thus have at least the weight of their partners.
A deterministic normal contribution zero gives just the short case.
This proves (6), including degenerate cases by continuity.

For correlation $b$, the straddle probability equals
$\pi^{-1}\int_b^1 e^{-t^2/(1+u)}(1-u^2)^{-1/2}\,du$ by differentiating
the bivariate normal probability. See [Gaspers, Lemmas 4.7–4.9,
PDF pp. 28–29][Ga28]. Thus the positive charge is at most
$$
 e^{-t^2/2}(c_3-S_v),\qquad
 S_v=\sum_{i<j}\frac{\arccos b_*-\arccos b_{ij}}{4\pi}
        \ \ge\ \frac{1.8}{4\pi}d_2.                             \tag{7}
$$
By negating all labels the same estimate applies below zero.

At zero let $q_v=\Pr(Z<0,\ A_i>0\ \forall i)$. I use
$q_v\le .017d_2$. If $d_2\ge .30$, the event implies
$\sqrt8 Z+E_0>0$, so the angle formula for two Gaussians gives
$$
 q_v\le \frac{\sqrt{.061d_2-(d_2/2.92)^2}}{2\pi\sqrt8}
            \le .017d_2 .
$$
Here the component of $E_0$ along $Z$ is $d_1 Z$ and
$\arctan x\le x$ for $x\ge0$.

Otherwise choose the least correlated pair $A,B$, with correlation
$b\le5/6+d_2/3$ and $\sqrt{1-b^2}>.359$. Regress
$E_0=\lambda A+\mu B+U$ with $U$ independent of $A,B$.
Each coefficient has absolute value below $.38$ by projecting
perpendicular to the other variable. Projection onto $A+B$ gives
$|\lambda+\mu|<.15$. Hence $(1-\lambda)(1-\mu)>.70$.
The event requires $A,B>0$ and
$(1-\lambda)A+(1-\mu)B<U$. Bound the joint density by
$1/(2\pi\sqrt{1-b^2})$ and integrate the area of this triangle.
Since $\mathbb E U_+^2=\operatorname{Var}(U)/2$ this gives
$q_v\le .061d_2/(8\pi\cdot .359\cdot .70)<.017d_2$.
In particular the mean charge for $D$ in (3) is at most
$.034d_2\le .238 S_v$ per root.

### 2.4 Lower bounding the two-private-neighbor saving

For the upper rule a specified pair contributes when the root is
low, both children high and all four of their other neighbors high.
Call its probability $P(t)$. It is a seven-position event even if
the projection identifies some positions. Let $P_*(t)$ denote its
value on the Gaussian tree (4). For $0\le t\le .13$ I obtain
$$
 p(t)=.002400(1-3t^2/4)-.0031t\ \le P_*(t).                    \tag{8}
$$

**Integral certificate.** At threshold zero write the root as
$-\sqrt2 u$ and the two children as $v,w$. On $u,v,w>0$ their joint
density in these variables is $\sqrt{216/(2\pi)^3}\exp(-Q)$,
$$
 Q=33u^2+24u(v+w)+6(v^2+vw+w^2).
$$
This follows by conditioning on the root, with residual variances
$1/9$ and covariance $-1/18$. The two grandchildren at $v$ are
$\sqrt2 v+u/\sqrt2\pm Z'/\sqrt{12}$ with an independent standard
normal $Z'$. The other pair has its own independent residual.
The covariance (4) verifies these statements, including the fixed
sum within each pair. Multiply the density by
$J(2v+u)J(2w+u)$ where
$J(x)=\sqrt{12/\pi}\int_0^x e^{-3s^2}\,ds$.

Shift the root up by $t$ and the two children by
$3t/(2\sqrt2)$, which increases each grandchild by exactly $t$.
This subset of the new event gives the density multiplier
$\exp(-t\,3\sqrt2(2u+v+w)/2-3t^2/4)$.
Use its tangent lower bound, truncated at zero when necessary.

The probe partitions the positive box of $64,120,120$ cells per
axis at step $1/144$. On a cell use the two lower-end values of
$J$, bounded by right sums with step $1/(16\cdot144)$.
Jensen gives a lower bound for the integrated exponential with
$Q$ evaluated at the midpoint plus $45/(12\cdot144^2)$.
Use the upper corner for the linear shift and $2.122$ for
$3\sqrt2/2$. Summed lower mass exceeds $.002400$, and those
same lower weights times the upper linear coefficients sum to
less than $.0031$. A negative affine multiplier gives a valid
negative bound on that cell. This proves (8) without estimating
the tails. All fixed-point steps round down. The exponential
minorant starts at $1-x/2^{30}$ followed by 30 squarings.

**Comparison on arbitrary graphs.** Interpolate the seven-position
covariance linearly from tree to actual. Every off-diagonal change
is nonnegative by (4). By Plackett's formula for an orthant, pairs
among the six high entries have favorable sign. For a root-to-high
pair at correlation $r$, the unfavorable derivative in absolute
value is at most
$$
 \frac{1}{2\pi\sqrt{1-r^2}}
 \Pr(\text{remaining five high}\mid \text{both equal }t).
$$
This follows also by changing the sign of the root and differentiating
the joint tail. One of the grandchildren in the **other** branch
has conditional mean at most $2t/(1+r)$ and variance at least
$(1-\lambda)/12$ at interpolation parameter $\lambda$. The variance
bound follows by taking the infimum of the variance over linear
predictors, keeping just the tree part with its independent noise.
Thus the conditional factor is bounded by
$$
 \tfrac12+\frac{.4t\sqrt{12}}{11\sqrt{1-\lambda}},
$$
since $r\ge5/6$. For integration against $dr/\sqrt{1-r^2}$,
the mean of $(1-\lambda)^{-1/2}$ need not be at most two near a
singular endpoint. The following clipping step is essential.

For a child covariance increment $x$ charge $3.31x$, and for a
grandchild increment $y$ charge
$\arccos b_*-\arccos(b_*+y)$. Let $T$ be the sum of the two
child and four grandchild charges for this event. Then
$$
 P(t)\ge p(t)-\frac{\alpha T}{2\pi},
 \qquad \alpha=.54\quad(\alpha=1/2\text{ at }0).                 \tag{9}
$$
If any $x\ge .01$ or $y\ge .02$ the right side is already
nonpositive by the respective charges $.0331$ and $.036$.
Otherwise the child angular derivative is bounded everywhere by
$3.31$, so one integrates the conditional estimate with ordinary
uniform measure, giving mean at most $.54$. The grandchild angular
derivative varies by a factor below $1.1$ on the indicated interval,
so its weighted average of $(1-\lambda)^{-1/2}$ is at most $2.2$,
again sufficient. At zero only the constant $1/2$ is used.
For singular matrices first mix both endpoints with $\epsilon I$.
All pair increments keep their signs, the variance argument retains
at least $(1-\lambda)/12$, and the conditional, angular and density
bounds pass to the limit, with $o(1)$ perturbations to the constants.
There are no atoms at the thresholds. This justifies the comparison
even with identifications and the singular tree law.

### 2.5 Aggregation and concentration

Write $S$ for the vertex mean of $S_v$. Sum the three pair events
per root, including every pair when all three neighbors are private.
Each child angle charge occurs twice. Each length-two walk from
root to grandchild occurs twice, and summing over roots counts both
orientations of the neighbor pairs at the intermediate vertex.
Thus the mean saving per vertex is at least
$$
 \max(0,3p(t)-K S),\qquad
 K=\alpha\left(8+\frac{4\cdot3.31}{1.8\sqrt8}\right).
$$
Here (5) and (7) bound the sum of child costs. Take $K=5.74$ away
from zero, $K=5.31$ at zero, rounding up. These statements about
limiting estimates hold with uniform $o_R(1)$ error before passing
to the limit. Otherwise a sequence violating a local inequality
by fixed slack would have a subsequence of the bounded-size Gram
matrices and thresholds converging to a counterexample. The
length-two double count is exact for finite $R$. For unbounded
thresholds the positive charge is at most the one-dimensional tail.

At zero (3) therefore has expected per-side budget per vertex
at most
$$
 c_3-.762 S-\max(0,3p(0)-5.31 S)
 \ \le\ c_3-.762\cdot 3p(0)/5.31 < .13880 .
$$
Bound the two random sides separately before taking the maximum
in (3). For $0<t\le .13$ the per-vertex bound from (7) and (9) is
at most
$$
 c_3(1-t^2/2+t^4/8)-(1-t^2/2)\,3p(t)/5.74 < .13880 .
$$
Both optimizations split at $S=3p/K$. The probe checks the last
polynomial on 130 intervals of length $.001$, using the left
endpoint for the first term and right for the subtracted product.
For larger $t$, $c_3 e^{-.13^2/2}<.13880$ suffices.
The exact checks bound $c_3$ between $.139822$ and $.139823$
by alternating series for cosine and Machin's identity for $\pi$.

Finally fix large $R$. Each budget is a sum of bounded local
variables depending on independent Gaussians within radius $R+2$.
Its variance is $O_R(b)$, by summing covariances only over intersecting
balls. Use a fixed finite grid of thresholds including zero and
the tails, with arbitrarily small standard normal mass between
successive thresholds. Chebyshev and a union bound control all
grid budgets and counts of labels in the intervals to $o(b)$.
Between thresholds each changed label affects at most ten summands
by a bounded amount. Consequently there is a realization giving
all the required bounds at once up to arbitrarily small linear
error, then bounded interpolation overhead. Let the tolerance tend to
zero, choosing $R$ before the graph size at each tolerance.
This proves the lemma.

For finite stress tests the probe constructs the connector explicitly
and checks all 11,896 shores of 124 distinct labeled graphs, including
all simple labeled cubic graphs of orders four and six and every
nonsimple labeled cubic multigraph of orders two and four. The probe also tests projected endpoint laws on four graphs
and the short-arc inequality on three regular polygons.
These checks do not replace the Gaussian or the asymptotic arguments.

## 3. Conditional descent and Boolean graph problems

### 3.1 First pass — what C actually prices

Here M denotes *The matrix multiplication exponent is nine fourths*,
G denotes *Euclidean geometry in the asymptotic spectrum of tensors*
and C denotes *Circuit lower bounds for Hamiltonian cycle and the
permanent*. All three references below use the same repository
revision.

[C, Theorem 1.1 and definitions, PDF pp. 1–2][C1] claim a
degree-component border lower bound
$\exp(c(\log N)^2/(\log\log N)^2)$ at matrix order $N$.
It concerns unrestricted arithmetic circuits for the formal directed
Hamiltonian cycle polynomial over each characteristic, and the
permanent outside characteristic two. [C, pp. 14–16][C14] treat
sparse completeness projections. [C, pp. 54–55][C54] define the
clocked universal **signed integer count** $U_l^*$ and the exact
batch theorem over a fixed finite field of a characteristic admitting
ports. That theorem gives $>k l^{1+\delta}$ in its stated batch
range. The stretched-exponential port conclusion in Theorem 12.2
again concerns border circuits for polynomials.

Three distinctions rule out a direct substitution.

1. A determinant or permanent entry, its zero test, its value modulo
   two and the formal polynomial are different objects. A coefficient
   table for the complete permanent on an edge mask merely tests for
   exactly one selected edge per row and column. It has linear unit
   volume in $N^2$ via constant-state scans. Feeding each mask bit a
   unary $(1,X_e)$ produces the formal permanent by a **cyclic**
   contraction. There is no polynomial-size arithmetic circuit
   evaluation rule for arbitrary such contractions in C. The analogous
   tour coefficient test is in P by following the unique successors.
2. Even a Boolean decision procedure for existence on subgraphs does
   not output a sum over tours. In characteristic two, two valid
   matchings already cancel. A nonnegative existential join by itself
   is easy for any NP verifier, by retaining the witness and gate
   consistency tables. A lower bound using only that join would have
   to count the size of the verifier, with no benefit from excluding
   overcount.
3. $U_l^*$ allows signed outputs and $l^{100}$ steps per path.
   Applying a Boolean threshold or asking whether it vanishes loses
   the ring identity used in [C, Theorem 14.1, p. 59][C59] and
   [§15, pp. 63–64][C63]. In particular a program counting one
   plus its own count has no parallel contradiction for the mere
   presence of an accepting path. A clock diagonalization for
   signed counts cannot simply be read as an NP diagonalization.

### 3.2 Second pass — the precise import and its limits

Let $N=2^h$, $n_h=2hN$, and $D_h$ test distinctness of $N$
records $(a_i,b_i)$ with $h$ bits in each coordinate.
[M, Theorem 2.2, PDF p. 7][M7] claims a lower bound
$>t n_h h^\sigma$ for the product of $t$ tests for every
$1\le t\le N$ over a **fixed finite field**, for sufficiently
large $h$. Taking the field of two elements handles exact
zero-one networks since every accepting assignment has multiplicity
one in total. This does not justify reducing arbitrary positive
real weights modulo two.

For the stronger conclusion assume specifically the following
statement from 29B §§2.2–2.7.
$$
  v_{\mathbb C}(D_h^{\otimes t})\ge c\,t n_h h^\sigma
  \quad(1\le t\le N,\ h\text{ sufficiently large}).               \tag{10}
$$
Here and below constants for the two imports can differ. I have
not independently certified the varying-field proof. Besides M's
two tests and uniform-destination lemma [pp. 12–13][M12], it uses
the compressors and layouts in [G, pp. 59, 63 and 68–74][G59],
the clock in C and extra specialization, multiplicity and
description-size arguments. In particular [G, Proposition 14.1,
p. 71][G71] assumes a fixed finite field. The factor
$d=BLR=h^{O(1)}$ in its proof [p. 72][G72] is material to the
proposed iteration. Treating the manuscript theorems alone as
(10) would drop a dependency.

The no-ports estimate in M gives a $\sqrt h$ factor on tagged
permutations. In the other branch 29B uses
$0<\sigma<\min(a/4,1/4)$ with a fixed template-dependent saving
$a>0$ and normalized recurrence
$x'\le h^{-a/2}x+h^{2\sigma}$.
The small-test assumption spends $h^\sigma$ per bit of the
sorting calls. Replacing that cost by $N^\epsilon$ overwhelms
$h^{-a}$, and even a factor $h^2$ exceeds the parameter range
of this proof. Increasing the processor length pays for field
arithmetic, without changing the test's address length. There is
no effective numerical exponent available from this import.
Moreover $D_h$ itself admits $O(n_h h^2)$ gates by bitonic sorting.
To get beyond that upper bound one would need hardness of the
new target beyond a reduction *from* $D_h$.

### 3.3 Third pass — sparse edge-list transfer

Here is an unconditional reduction preserving the logarithmic
gain and the full batch range in (10). Use a fixed list of sets
of size at most four on a universe of $O(N)$ elements. Give each
label a binary field. For a graph use a list of directed edges
with both endpoints named in binary, allowing sign bits for the
signed matrix. Vertex and edge counts can be fixed for each $h$.
On ill-formed encodings reject. All constructions below use
ordinary valid encodings, including when input records coincide.
They have $\Theta(N)$ edges or memberships and $\Theta(Nh)$ bits.
They do not give the same lower bound as a function of a **dense**
$N^2$-bit input.

**Collision as exact cover.** Include two selector elements
$s_0,s_1$, one private element $p_i$ per record, and four
disjoint banks $A_0,A_1,B_0,B_1$ of $N$ elements each.
For each record and each $j=0,1$ allow
$$
             \{s_j,p_i,A_j[a_i],B_j[b_i]\}.
$$
Allow singletons $\{p_i\}$ and the pairs $\{A_0[u],A_1[u]\}$
and $\{B_0[u],B_1[u]\}$ at each address $u$.
A cover must choose different records for the two selectors.
The slack pairs work precisely when the chosen records agree
in both fields, and all remaining choices are forced. Thus the
cover count is $Z=\sum_u m_u(m_u-1)$ with $m_u$ the multiplicity
of the full record $u$. Exact cover exists iff $D_h=0$.

**Directed Hamiltonian cycle.** Give every element one vertex.
Use a cyclic sequence of set blocks with one junction preceding
each. For a set of size $s$ make $s+1$ disjoint three-vertex
units $l_i,c_i,r_i$ with both directions on the two path edges.
A junction points to both outer ends of its following block, and
both ends point to the next junction. Across gap $i$ for element
$x_i$ add just
$$
       l_{i+1}\to r_i,\qquad r_i\to x_i,\qquad x_i\to l_{i+1}.
$$
Each middle vertex forces its entire unit to be traversed in one
direction, since a two-cycle cannot be part of a spanning tour
on more than two vertices. A reverse unit on the right forces
the direct backward arc and hence a reverse unit on the left.
A reverse unit on the left must receive that same arc from the
right. Thus the block is wholly forward or wholly reverse.
In the forward case both arcs through each designated element
are forced at the two ends of that gap. Shared element vertices
cannot switch the detours. Exactly the forward sets cover the
universe, and every cover yields one tour in the junction order.
This proves the decision reduction, in fact with tour count $Z$.

**Signed permanent.** The following separate reduction gives a
total Boolean zero test, and also identifies the exact count.
Give each element one vertex. Make a directed ring of $s$
private vertices per nonempty set, with a unit loop at each.
For each occurrence impose exclusive use of its ring arc and
a loop on its element. The ring arc and element loop are
virtual edges. Replace the pair $u_i\to v_i$, $i=0,1$, by four
fresh vertices with internal adjacency
$$
  X=\begin{pmatrix}
       0&0&-1&1\\0&0&1&1\\1&0&1&1\\0&1&1&-1
     \end{pmatrix}
$$
and unit arcs $u_i\to i,\ i\to v_i$ at the first two fresh
ports. For singleton sets retain the ordinary unit loop in
addition to the replaced ring arc. This is an ordinary matrix
with entries in $\{0,1,-1\}$.

Fix all external arc choices of a cover. The summed internal
weight is the permanent with occupied rows and columns deleted,
or zero for unequal numbers of remaining rows and columns.
The full and doubly deleted values vanish. Single deletions
give $2I_2$ indexed by deleted row and column. Thus after summing,
exactly one virtual edge of each pair is used with coefficient
two. A ring uses all its ring edges or none. The sets using
none must cover every element exactly once. With $d$ occurrences
the matrix permanent is $2^d Z$. In particular vanishing decides
distinctness. This statement is about signed **input entries**
to a permanent zero test, unrelated to the sign constraint on
a network implementing its Boolean answer. I do not infer the
same bound for the decision version of ordinary bipartite perfect
matching, for the permanent modulo two, or for an NP classification
of general signed permanent zero testing.

**Volume accounting.** Assign bank labels in aligned blocks or
compute fixed offsets with ripple carries. Every output address
is fixed or derived from one field with $O(h)$ gates. The occurrence
pattern and list lengths are predetermined. No sorting or lookup
of an input-dependent inverse list is required. A deterministic
trivalent front end costs $O(tNh)$ for $t$ copies. For exact
cover and tours we need the product of complements. For each
copy sum over a selector that either feeds a fixed accepting
instance of the same length with weight one, or the constructed
instance with weight minus one. A fixed list of repeated
records supplies the accepting instance for both existence tests. The one joint call
then gives $\prod_i(1-f_i)$ by expansion. No assumption on
independence of traces inside the joint call is needed.
For the signed permanent zero test use direct composition.
In each case
$$
 v_{\mathbb C}(D_h^{\otimes t})\le
 v_{\mathbb C}(f_h^{\otimes t})+O(tNh).
$$
Consequently (10) gives $\Omega(t n(\log n)^\sigma)$ in the
actual test bit length $n=\Theta(Nh)$ for complex and hence
positive networks. Over $\mathbb F_2$ the same reductions and
M give the unit and circuit conclusions. One may pad the fixed
formats to intermediate lengths by ignoring added bits, since
successive lengths have bounded ratio. The signs used in the
reduction do not separate $v_+$ from $v_{\mathbb C}$.

The probe tests 336 collision systems with alphabet size two
per coordinate, counts tours on all two-record cases, and uses
441 other set systems, including infeasible ones and repeated
sets. It evaluates the whole signed matrix on the 192 of these
with at most four occurrences, besides checking all port minors.
These are checks of the reductions, independent of the imports.

## 4. Total separation

### 4.1 First pass — global cancellations and their controls

The 27B §1 phase construction used the promise that one of two
distinct symbols equals the stored value. With root $\zeta$, its
quotient $(1-\zeta^{A-u})/(1-\zeta^{v-u})$ at $A\ne u,v$
is neither zero nor one. At $u=v$ the denominator itself vanishes.
The promise cannot be dropped. On the other hand
$\sum_{j=0}^2\zeta^{j|x|}/3$ for a primitive cube root is a total
residue test. It has a three-state deterministic update and linear
unit volume. The probe works in the integral basis $1,\zeta$.

A high-connectivity version uses any binary matrix $A$ of order $m$.
The Walsh contraction
$$
            2^{-m}\sum_t (-1)^{t\cdot(Ax+y)}=[Ax=y]
$$
uses copy trees for $t_i,x_j$, one binary sign per matrix one, and
linear additional volume. It works on arbitrary incidence graphs.
A positive network with XOR and copy trees costs the same order
$O(m+\|A\|_0)$. Bounded-degree expanders can give high graph width
without giving a growing ratio by this construction. This is an
upper comparison for the proposed realization, not a lower bound
on minimum signed cost for dense $A$.

**Bare planar matchgates.** An exact Boolean planar matchgate signature
with all external nodes on the outer face has a special restriction.
After a fixed input flip making the all-ones entry one, its values
are the principal Pfaffians of a skew matrix with upper entries
in $\{0,1\}$, on the sets of zero bits. This is [Cai and Gorenstein,
PDF pp. 16–17, equation (5.1)][MG], with the zero signature
handled separately. In particular the Pfaffians must already
be Boolean over the original field. For four ordered nodes the
full value is
$a_{12}a_{34}-a_{13}a_{24}+a_{14}a_{23}$.
Among 64 graphs the counts for $-1,0,1,2$ are $9,33,19,3$.
Deleting edge 12 from the complete graph gives genuine cancellation.
The complete graph in every order gives even parity of the chosen
subset, by the alternating Pfaffian expansion. Parity has a unit
trivalent tree of optimal volume $3n-5$ for $n\ge3$ by
connectedness. A raw crossing alone can give $-1$.

For a Boolean signature over the complex numbers one may now reduce
its normalized integer formula modulo two. Squaring a Pfaffian
gives the determinant, so over $\mathbb F_2$ use a nonsingularity
test on the selected principal submatrix, padding omitted positions
by identity. This costs polynomial deterministic size by elimination,
independent of the original constants. This restriction does not
give a linear simulation for arbitrary matrices or apply after
arbitrary basis changes to an unrelated external signature.
Likewise the determinant over $\mathbb C$ itself does not implement
the determinant modulo two. These tests motivate searching for a
small cycle with an exact signed output and certifying *all*
cheaper positive topologies.

### 4.2 Second pass — two exact realizations

Take $f$ indexed by $\sum_{i=0}^4 2^i x_i$ with bit mask
`0xDFF29A8E`. It has 20 ones. I searched cycles choosing the identity or a small integer matrix
at each site, with two closing slices constrained by Boolean output. Only the following certificate is needed.
Using row-major order, take
$$
\begin{array}{c|rrrr}
 A_0&0&0&-1&0\\
 A_1&0&-1&0&1\\
 A_2&1&1&-1&0\\
 A_3&1&0&-1&0\\
 E_0&-1&0&-1&1\\
 E_1&0&0&-1&0
\end{array}
$$
and take the entrywise dot product of
$\prod_{i=0}^3 A_i^{x_i}$ in that order with $E_{x_4}$.
This is a cycle of five trivalent sites, hence volume 15.
The probe checks both matrix products and literal sums over all
32 internal assignments per input. Absolute values admit a false
positive. Replacing $A_0$ by a block of $h$ copies gives a total
family since $A_0^2=0$. Two or more selected copies reject,
and otherwise one uses the original bit set to the block weight.
The probe checks lengths six through ten. Counting up to two and
using a fixed lookup costs linear unit volume. This extension
does not establish growth.

Here is the unit upper certificate for $f$. A pair of masks
$P=(P_0,P_1)$ codes the table
$$
 P(a,b;i,j)=\sum_{t=0}^1 [P_t]_{4(2a+i)+2b+j},
$$
where brackets read a bit. Each mask is a Cartesian rectangle
between $(a,i)$ and $(b,j)$, implementing one value of the
middle wire of a two-site path. Use
$$
 H=(4097,34944),\quad K=(512,36873),\quad
 L=(64,36873),\quad R=(9,24576).
$$
For index $x$ take $a,b,c,d,e$ from bit positions $1,2,4,3,0$.
Define a 32-entry table $Q$ by
$$
 Q[x]=\sum_{i,j,s,t,u,v} L(a,b;i,j) R(c,d;s,t)
       [(4,9)_u]_{2i+s}[(7,14)_v]_{2j+t}[(2,4)_e]_{2u+v}.
$$
Its mask is `0xA8285662`. Twice replace the table by
$$
             Q'[x]=\sum_{i,j}P(a,b;i,j)Q[16i+8j+4c+2d+e].
$$
First use $P=K$ with positions $0,3,1,2,4$, then $P=H$ with
positions $0,1,2,3,4$. The intermediate mask is `0xA92F54E8`,
the final one is $f$. Ordinary integer contraction gives only
zero or one throughout. There are eleven trivalent vertices,
fourteen internal edges and five exterior wires, costing 30.

### 4.3 Third pass — excluding every smaller positive graph

Each bit of $f$ can be forced privately to either value by fixing
the others. Every pair versus its complement has rank four over
$\mathbb Q$, hence also over $\mathbb C$, and has a fooling four.
The latter consists of four ones with a zero cross corner for
every pair. The probe checks all ten splits. This excludes any
product split, and no two inputs can share a site with at most one
wire to the rest. After reduction as in §1.1 there are five sites
and an even number $b$ of centers, meaning vertices with no
exterior bit. The volume $15+5b/2$ proves the signed minimum.
It remains to exclude $b\le4$ over the positive reals.

The rest of the proof is finite. I describe the search so the
small shape exclusions and the test specific to real weights
can be reproduced independently.

**Path catalog.** A binary matrix support has mask with bit
$2i+j$ at position $(i,j)$. In Boolean multiplication two consecutive
sites give $h_{2x+y}=U_x V_y$ with each slice any of 16 masks.
There are 8,776 maps, or 2,344 modulo independent end swaps.
They are also exactly the unions of two rectangles in
$(x,i)\mid(y,j)$, including empty rectangles. Both generations
are checked up to the bit-order convention. The action on an
outside mask $m$ is the column
$$
          [D_h(m)]_{2x+y}=[h_{2x+y}\mathbin{\&}m\ne0].
$$
For a third site at the first end the two columns must be
$D_h(U m),D_h(V m)$, with two arbitrary masks $U,V$ and
one shared $m$ per outside input. A transpose is absorbed in
the free choice of the two slices. No ordered triple of $f$
passes the resulting unrestricted outside test. Thus there
is no site-only cycle and each arm between centers contains
at most two sites. A returning arm would need exactly two
sites by simplicity and put that pair behind one wire,
contradicting rank.

**Case A, some double arm.** Fix its two positions in increasing
order, reading the path in that direction. For each compatible
$h$ and for each outside setting $y$ of the other three bits
try every preimage $m_y$ of its required column, independently.
These masks specify a residual five-bit table $q$, indexed by
the two end bits and the remaining three inputs. There are 334
cases over the ten pairs, with the fixed order of the probe.

At this step merely using support leaves extra cases. Give
every supported entry of $h$ and $q$ an independent strictly
positive variable, relaxing their internal constructions.
Every accepted cell must have
$$
       \sum_{s:\ h_x[s]q[s,y]=1} H_{x,s}Q_{s,y}=1 .               \tag{11}
$$
Here $h_x[s]$ and $q[s,y]$ in the index condition are bits.
A singleton term forces the dot product of its exponent vector
with the log variables to vanish. Reduce all exponent vectors by
the rational row span of these singleton equations. A zero vector
among multiple terms forces one term already equal to one, rejecting
254 cases. For each remaining multi-term row with reduced exponents
$r_j$, write $X^a=\exp(a\cdot\log X)$. For every difference $d$
of two reduced exponents (also allowing zero in the set) form
$$
                     \sum_j X^{r_j+d}-X^d=0 .
$$
Keep equations whose shifted summands have exponents in the same
set. Terms with exponent $d$ need no such restriction. Use exact
elimination in these formal columns. A nonzero row with all
coefficients of one sign is impossible since every column has
a strictly positive value. This rejects 12 more. No completeness
of this consistency test is assumed. There remain 68 cases with
49 distinct residual supports.

Each $q$ must be realized with at most seven vertices, by deleting
the two sites of the arm. No pair split of any of the 49 has
Boolean rank at most two. The check is that its nonzero column
masks cannot fit inside $\{u,v,u\vee v\}$. This also rules out
disconnectedness, since a singleton factor permits such a split
involving that bit and one other. Thus there are five distinct
sites, and either zero or two centers after reduction.

* A triple chain on $q$ would leave a four-leg outside with at
  most four vertices. For each ordering, try all preimage masks
  from the chain test and all four-cycle orders on this outside.
  Two two-site catalogs, allowing their respective end matches,
  test these cycles. No solution occurs. For completeness a
  connected reduced four-leg network of at most four vertices
  is a tree or unicyclic. In the unicyclic simple case a triangle
  with one pendant vertex is also possible. Its pendant pair has
  a one-wire split, so the whole support has a two-table tree
  by contracting the opposite three-leg side. Any such tree embeds
  in a cycle by passing one input from each pair through an extra
  site and pinning the closing wire. For a singleton component,
  the other three bits form an arbitrary ternary table, implemented
  by passing its two neighboring bits to it while pinning the two
  edges at the singleton. Two disjoint pairs fit on opposite edges.
* Without a triple the only two-center graph is a theta with
  arm lengths $2,2,1$. Choose the singleton, the partner of
  the least remaining label, and the relative orientation
  of the two pairs, giving 30 layouts. For both double arms
  try every compatible catalog map. With ends $(i,j),(k,l)$
  the central support on $(i,k)\mid(j,l)$ must give the target
  after contraction. Enumerate all subsets of its 16 cells that
  yield exactly the desired union, including cells contributing
  nothing. For the two singleton values these two central masks
  must be unions of the same four rectangles $A_u\times B_v$
  for bit indices $u,v$. Indeed these come from the two centers
  and are selected by the singleton. Precompute every such
  pair of unions, allowing empty subsets. Duplicate generators
  can be replaced by an unused alternative. No layout works.

**Case B, no double arm.** Five occupied arms now require four
centers and exactly one bare edge. A connected loopless cubic
multigraph on four vertices is $K_4$ or two double edges joined
by a matching, as follows by examining the two remaining
incidences of any parallel pair. Choose a center disjoint from
the bare edge. Its three neighbor sites form a star with it.
Deleting this star leaves an outside on three boundary indices
and the two untouched inputs. In $K_4$ this is a five-cycle
with the bare edge joining two boundary sites. In the double-edge
case two boundary bits share a vertex, hence have Boolean rank
at most two versus the other three. Both possibilities are tested
inclusively. In the double-edge case choose a center with both
parallel arms occupied, possible even if the bare edge is one
of a parallel pair.

Each site has two incomparable support slices, by its private
settings. Independent swaps of inner and outer labels can pass
into the center and outside. The 256 ordered pairs of masks
give 29 incomparable representatives after swaps. Take multisets
of three and assign the exterior bits in all orders, sorting
the two untouched bits. This gives 60 target column lists.
Loop over all 256 center masks. Contract by Boolean operations
to get an eight-bit column $h_j$ on the three inputs for each
of eight boundary settings $j$. For each target column $y$ take
**all** subsets of boundary settings whose $h_j$ have union $y$.
Fast rejection uses the union of all $h_j\subseteq y$. The
probe packs tests in independent 64-bit fields with a bit-32
sentinel, preventing cross-field borrow. The four independent
preimages form the outside table.

For the cycle, order the three boundary indices as $a,b,c$.
Take the arms $(a,3),(b,4)$ for untouched bits $3,4$, in the
first catalog convention. Match their first ends across the
bare wire with either relative swap. For either value at $c$
each of the four positions of its slice contributes a column
by summing over the matched wire in the Boolean semiring.
Require the two target slices to be unions of those columns.
All six boundary orders are tried. Among **1,150,757** outside
cases and **46,899** distinct outside tables, none passes either
the cycle or sharing test.

This exhausts reduced graphs of volume below 30. In particular
the exact result is sensitive to positivity and normalization.
It does not assert impossibility for every unweighted existential
representation of smaller volume.

### 4.4 Joint powers — local tests that survive mixing

For a joint network of $t$ copies, each copy is within one
component by fixing all others to accepting settings and using the
nontrivial ranks. A pair from different copies has a private
identity of size four. Thus all $5t$ positions have distinct sites,
and the disjoint signed cycles give the exact minimum $15t$.
For positive networks a mixed triple chain needs eight rectangles
on a two-bit boundary by multiplying a fooling four by a private pair,
or using three private pairs. Two different product entries differ
in some component of the product, where one cross corner is zero.
A pure triple chain was excluded with free outside support.
Hence the same bounds on arm lengths and returning arms apply.

For each center count the total lengths of its three incident
arms. Load at least four contains prefixes of lengths 211 or
220. A $2+2$, $2+1+1$ or all-distinct color split has a fooling
16 across three boundary bits, impossible. Here a color is a copy.
For four of the same color or three plus one, the following local
test suffices. It is the relaxation of 29B §3.3, applied afresh.

In this test index the first selected input by the **low** bit.
The two-site catalog is correspondingly indexed $x+2y$.
Take a column $u$ of the four selected bits in order $p,q,r,s$,
where $p,q$ run from the center outwards along a double arm.
For $j=r+2s$ its nibble $u_j$ must be $D_h(m_j)$ for some
two-end mask, with a common catalog map $h$. Remove that arm.
For either fixed far end $e$, each entry at $(z,r,s)$ of the
remaining chain can be relaxed to an independent choice from
$$
             \{[m]_{2z+e}:D_h(m)=u_{r+2s}\}.
$$
Here $z$ is the freed near wire. Apply the chain test to the
resulting sets of columns in order (middle, second tip, first tip),
namely $(z,r,s)$ for 211 or $(r,z,s)$ for 220. In this order
the image is $D_g(U m)+16D_g(V m)$ as $m$ varies. Require a
common $g,U,V$ hitting every allowed set, even as the fixed
far end varies. The outside mask can change freely. This is
necessary since actual joint choices are among these relaxations.
Unused portions of the arms remain in the outside. A wire directly
between two outside ends can also be included there as equality.

The probe excludes both shapes in all 120 pure orders and
$5\cdot4\cdot3\cdot4=240$ orders inserting a foreign bit.
For the latter insert both possible forced settings of the foreign
bit into every three-bit column. Each is compulsory by fixing its
other copy coordinates appropriately. There are 32 distinct
generated positive column sets for each shape, another 32 for
chains and 24 distinct outside-cycle controls. Thus every load is at most
three. Every site is counted twice. With $b$ centers,
$$
       10t\le3b,\qquad b\text{ even},\qquad
       15t+5\lceil5t/3\rceil\le v_+(f^{\otimes t})\le30t.
$$
This gives $14/9$ uniformly. The one-copy proof uses normalization
after removing an arm and a cap on the **whole remaining graph**.
It cannot simply be repeated inside a joint graph. Conversely
tensoring the unit upper certificate rules out a ratio strictly
above two by taking these powers.

### 4.5 Beyond fixed width — small remaining cores

Here is a further obstruction that allows unbounded width.
For a total function given by a connected trivalent signed
network of volume $V$, suppose the cubic core after stripping
trees and suppressing paths has order $b>0$. Then
$$
                    v_U=O(V+2^{6b}).                              \tag{12}
$$
The bound uses no arithmetic with the signed constants.

For any subset with $s$ boundary wires the matrix of its inputs
versus all other inputs has complex rank at most $2^s$ by direct
summation on those wires. Its rows are Boolean, hence have at most
$2^{2^s}$ distinct values. Indeed coordinates on a column basis
identify each row. Call these rows residuals. For two disjoint
subsets, replacing the input of one by any representative with
the same residual preserves every evaluation, including with the
other subset held fixed. Consequently the residual of their union
is a function of the two residuals. This remains true for any
fixed number of disjoint subsets.

Evaluate residuals from the tips of each stripped tree to its
attachment. Each subtree has one boundary bit and at most four
states. On each suppressed core path sweep the internal vertices
with their attached trees, leaving two boundary bits at each stage
and at most sixteen states. A loop path works the same way. Local
tables for updating these constant state sets are allowed to
depend on the entire target and on position. Unused state codes
can be handled arbitrarily. The $b$ cubic branch vertices have
no exterior bits since all three incidences remain in the core.
The $3b/2$ paths therefore summarize all inputs in at most $6b$
bits. A binary decision tree over the state strings costs
$O(2^{6b})$ gates, proving (12) by compilation. Empty paths cause
no difficulty. Trees and cycles alone have the analogous linear
bound directly. If a network has many components, restrict each
nonzero component by fixing an accepting setting elsewhere,
which normalizes it by a scalar. Combine their Boolean answers by AND.

In particular even a core with unrestricted wiring and growing
width cannot yield divergence by this route if
$b\le(\log V)/6+O(1)$ for a minimum signed realization.
This extends the fixed-width obstruction in one direction.
On the other hand a graph with $\Theta(n)$ core vertices may
make (12) exponential. For those graphs the simultaneous trace
counterexample of §1.2, the Walsh control, and the polynomial
circuit for bare matchgates explain distinct limitations. None
is a constant-overhead conversion theorem for general signed
volume. Any growing ratio still requires $B_2(f)/v_{\mathbb C}(f)$
to grow, since $v_U=O(B_2+n)$ and $v_{\mathbb C}\ge n$.
This is why a cheap signed formula alone would leave a substantial
lower-bound problem.

## 5. Reproduction

From the worktree root run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_30b_superpoly_nonneg_volume_np_and_total_ratio/probe_seam30b.py)
~~~

The script uses only the standard library, integer arithmetic and
exact fractions. It refuses optimized mode. The finite searches
do not import other probes, archives or manuscripts. See `constants`
for the directed bounds in the Gaussian calculation, `connector`
for the switch, `transfers` for exact cover and the two graph
reductions, and `total_test` for the finite minimum. The graph and
reduction instances test the proofs. Only the rational inequalities
and the finite table exclusions play a certificate role in them.
The program does not check the asymptotic external theorems.

[Li]: https://arxiv.org/pdf/2303.06802#page=38
[M7]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf#page=7
[M12]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf#page=12
[G59]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=59
[G71]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=71
[G72]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=72
[C54]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf#page=54
[C59]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf#page=59
[C63]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf#page=63
[C1]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf#page=1
[C14]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf#page=14
[Ga3]: https://serggasp.github.io/pathwidth-site/papers/sparse-pathwidth/sparse-pathwidth.pdf#page=3
[Ga28]: https://serggasp.github.io/pathwidth-site/papers/sparse-pathwidth/sparse-pathwidth.pdf#page=28
[Ga48]: https://serggasp.github.io/pathwidth-site/papers/sparse-pathwidth/sparse-pathwidth.pdf#page=48
[Ga88]: https://serggasp.github.io/pathwidth-site/papers/sparse-pathwidth/sparse-pathwidth.pdf#page=88
[RR]: https://mit6875.github.io/PAPERS/natural_proofs.pdf#page=7
[MG]: https://theoryofcomputing.org/articles/v010a007/v010a007.pdf#page=16
