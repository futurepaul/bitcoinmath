# Seam 29B · Exact volume, repeated scalars and a total seven-bit separation

## Results and status

* **Superlinear volume in P, proposed proof for review.** Write $D_w$ for distinctness
  of $2^w$ words of $2w$ bits each, $n_w=2w2^w$. For some fixed $\sigma>0$ I get
  $v_{\mathbb C}(D_w^{\otimes t})=\Omega(t n_w w^\sigma)$ for all sufficiently
  large $w$ and **every** $1\le t\le 2^w$. This implies the same lower bound for
  arbitrary nonnegative real weights, and for unrestricted full-basis circuits.
  Padding gives a single-output family with $\Omega(n(\log n)^\sigma)$ at every
  sufficiently large length. This changes the predicate from Seam 28B.
* The **circuit** consequence already follows over $\mathbb F_2$ from
  [Theorem 2.2, PDF p. 7][M7]. The extra argument here concerns **unrestricted
  exact complex** entries. It needs the external compressor and clock results
  specified in §2. The fixed-finite-field conclusion of that theorem alone
  does not justify it. I know no effective value of the log exponent.
* **Total ratio.** With the least significant bit first, let $f$ be the
  128-entry table `0xB2BB00B20000B20941440041F3FF41F6`.
  I obtain $v_{\mathbb C}(f)=21$, $v_+(f)\ge36$, hence at least **$12/7$**.
  Even a joint positive network on $t$ copies costs at least
  $21t+5\lceil13t/6\rceil$, against exactly $21t$ signed. This gives
  **$191/126$** uniformly. The positive minimum is undetermined.
  I do not reach two or prove a growing total ratio.

These are Stage 1 arguments. The [probe](probe_seam29b.py) checks finite
certificates and examples. It cannot verify a spectral theorem, an asymptotic
simulation or an infinite lower bound. The proof in §2 uses research
manuscripts and should be independently reviewed, especially §§2.4–2.6.
No priority, superpolynomial bound or separation of P and NP is claimed.

A network has binary indices, arbitrary topology, and tables of arity at most
three. Multiply the entries and sum over all internal bits. Volume charges all
vertices and wires, including the named exterior legs. Output is exactly the
given Boolean table. Products of tables have disjoint exterior variables.
A positive network induces an existential join of its local supports, regardless
of ambiguity. The signed network need not have that property. Logs are binary.

## 1. First attack, restrictions and the limits of counting one cut

### 1.1 Pinning or substituting before a layout

Start with the sumset extractor of [Li, Theorem 7.13, PDF p. 38][Li] at
error $1/4$, $k=\lceil C\log n\rceil$, $K=2^k$. On any injective affine
restriction to $m\ge k$ bits the density of ones is at least $1/4$.
Indeed the uniform source on the restricted flat is the XOR of independent
uniform sources on the parallel linear space and the flat. More generally
two independent sources of min-entropy at least $k$ survive the linear injection,
putting the translation in one summand. So no two sets of size at least
$K$ have their entire XOR sum in the restricted support. This includes
all variable partitions and all bit fixings with enough free bits.

In a trivalent connected component with $v$ vertices, $m$ exterior legs,
$e$ internal wires, write $b=2(e-v)=v-m$. For a nonempty cubic core
this is its order, by deleting pendant trees and suppressing bivalent
paths. The volume is $3m+5b/2$. If a connected component is a tree, $b=-2$,
and if unicyclic, $b=0$. Keep these distinctions when adding costs.

Recall the transition proof of 28B §§1.3–1.5. In a vertex order of
internal cutwidth $w$, fix a supported trace per accepted word. At a gap
with the crossing values fixed, possible words on the two shores join
freely. At the first gap where the prefix set reaches $K$, the preceding
prefix and the new suffix each have size below $K$. Specifying the step,
the preceding crossing, the at most three incident values and the two small
indices recovers the word. Thus $w\ge m-O(k+\log v)$ for a dense
$m$-bit target. This proof may use the entire network in any order.
In a disconnected network the width need only be the maximum component
width. For the ordinary port model a component supporting $K$ words
must carry $m-O(k)$ bits, since the product off it has size below $K$.
Such a component exists by accumulating factors until first reaching $K$,
since otherwise this partial product is below $K^2$ and the remaining
product still exceeds $K$. The other components can then be fixed.

For the layout use [Gaspers, Theorem 1.1(a), PDF p. 3][Ga] with
$c=3\arccos(5/6)/(4\pi)$. On the simple core use a prefix vertex separation
order of width at most $cb+o(b)$, for example by first bag of a path
decomposition. At each prefix delay the vertices with at least two
incidences to the suffix. The kept sets increase. A crossing to the old
suffix charges a kept prefix boundary vertex, a crossing to the delayed
part charges a delayed boundary vertex. Each is charged at most once,
including multiplicities. At most four vertices enter at a step, so
interpolation costs $O(1)$. Expand each path immediately at its earlier
endpoint, including loops locally. Process pendant trees recursively at
centroids, paying at most three edges per level. This gives
$w\le cb+o(b)+O(\log v)$ in the connected case with a cubic core.
Trees and unicyclic components cost $O(\log v)$ by a centroid or cyclic
sweep. It suffices here to consider linear-size networks.

For gates put $L=1+1/(2c)$. A pruned circuit with $s$ binary gates and
$r$ used inputs needs $s+1-r$ copy vertices, since the $2s$ incoming
uses start at $s-1+r$ distinct signals. Absorb the final accepting test,
for $s\ge2$, and attach a unary one for each unused input. This gives
volume at most $5s-2n+4(n-r)$. Degenerate gates can first be removed,
retaining inversions in the tables. The extractor has fewer than $k$
unused coordinates by the product property. The same holds after the
restrictions above with $m>2k+2$.

Thus if $t$ dimensions are lost and $D$ gates disappear, the fused
bound reads
$$
 s\ge Ln+D-Lt-o(n).
$$
The local potential in the supplied full-basis proof uses $s+2q+4I$
for a residual with extra constraints. Only a gate saving in a genuine
residual circuit, or an independent layout bound charging those
constraints, can be put in $D$. A gate with one constant input becomes
unary or constant. Hence fan-out to $d$ distinct gates guarantees $d$
direct removals. The example $\bigvee_{i=1}^d(x_0\oplus x_i)$ leaves
exactly $d-1$ necessary gates after either pin of $x_0$ by connectivity.
It attains the direct-use guarantee. Five such removals per step on a
linear number of steps improve $L$, while four do not certify an
improvement. Even five throughout this accounting gives at most five
as its certified leading coefficient. This example tests the rule only.
It has no extractor property.

On the support side, pinning a lone site leaves a binary slice between
its two neighbors. A permutation keeps the edge after relabeling.
A rectangle can be split into unaries, severing the edge. On connected
reduction this lowers $b$ by two, since a removed edge changes $e-v$
by one. If severing disconnects, count tree components separately.
There are ten rectangular masks including zero. For disjoint nonempty
slices, if neither is rectangular, they are the two permutations.
The disjointness used for codes in 27B §2.3 does not automatically
hold on the dense target. At $t$ pinned bits and a connected core
loss $\Delta b$, the resulting coefficient gain on volume is
$(5/2)(\Delta b-t/c)$ up to lower order. Even the two-unit saving
per site falls short.

### 1.2 Release XOR sites without spending entropy

Here is a useful special case beyond pinning. Allow local choices to
emit vectors in $\mathbb F_2^n$, combining them by XOR. Require the
set of all resulting vectors to be exactly the ones of the extractor.
At a gap take **sets of partial sums**, including all compatible local
choices. Their unrestricted sum is accepted, so one set has size below
$K$. In the transition record store the local choice in place of its
ordinary exterior bits. With bounded local choices the same proof gives
$w\ge n-O(k+\log v)$ even if the two shores emit into overlapping
coordinates. Distinct traces with identical partial sums cost one
index. This uses the sumset form of Li's theorem.

Suppose a connected reduced realization has $r$ distinct sites
$x_i=a_i\oplus b_i\oplus c_i$ whose two internal neighbors are
outside the chosen sites. Delete all these sites and their incident
edges. Let each neighbor choose its former endpoint bit and emit it
in coordinate $i$, with $c_i$ included at just one end. Each such
site is reconstructed uniquely. Every remaining vertex still has at
most eight choices. If the deletion leaves a connected graph,
$2(e-v)$ has dropped by $2r$. Thus
$$
             V\ \ge\ (3+5/(2c))n+5r-o(n)
$$
for the volume $V$ of a realization with this property. A linear number of releasable sites gives a strict gain
and $r/n>4-1/(2c)$ with fixed slack would exceed 23.
A copy site $a=b=x$ fails the rule. The independent choices $(0,1)$
and $(1,0)$ introduce forbidden pairs. All primary inputs of a
circuit may start at copies, including fan-out two. Acyclicity alone
does not supply the required release count. I obtain no smaller
universal layout constant for the bounded-fan-out case.

### 1.3 Move from cuts of a single word to a programmable family

Counting the same trace in several layouts does not imply independent
message costs. For $m$ disjoint equality pairs the two-bank split has
rank and rectangle number $2^m$, but the whole network has volume
$3m$. There are many such splits by independently reversing each pair.
A single parity chain has cutwidth at most one in its natural
order. The probe also measures the complete cubic graph on four
vertices, $K_{3,3}$, the cube and Petersen, with three different width
statistics. It tests contractions on subdivisions and severing multiple
edges. None of these finite measurements estimates an asymptotic
constant.

Instead, force one topology to implement *every* permutation of a bank
of payloads. In one branch of §2 a simultaneous metric inequality
prices all destinations. In the other branch cheap permutation checks
would allow a counting machine to evaluate its own computation within
a smaller clock. Neither argument needs to transmit more than $n$ bits
of a single accepted word through one cut.


## 2. Superlinear exact volume over the complex numbers

### 2.1 Inputs from the manuscripts and the new step

The following references are the November 24, 2026 preprints in the
OpenAI math repository. Page numbers here count the PDF from one.
I use these results as mathematical inputs.

* **M**, *The matrix multiplication exponent is nine fourths*.
  [PDF pp. 7 and 12–15][M7] give the fixed-finite-field theorem,
  the reduction from tagged permutations to two distinctness calls,
  the uniform destinations lemma and a proof by repeated descent.
  I use [Lemma 4.1, p. 13][M13] and the [two-call identity, p. 12][M12].
* **G**, *Euclidean geometry in the asymptotic spectrum of tensors*.
  [Definition 11.1, p. 54][G54] defines ports and gives invariance
  under extension of the field. [Theorems 12.1 and 13.1, pp. 59 and
  63][G59] and [Lemma 13.3, pp. 68–70][G68] supply the fixed
  identities, iterated compressor, and its descriptors. They apply
  to arbitrary fields with the stated hypotheses. [Proposition 14.1
  and its construction, pp. 71–74][G71] give descent over a fixed
  finite field. Below I modify the alphabet and the final lookup in
  that construction. I use [the stable sort verification, p. 48][G48]
  and [Lemma 14.2, p. 71][G71] for sorting.
* **C**, *Circuit lower bounds for Hamiltonian cycle and the permanent*.
  [PDF pp. 6–8][C6] describe prices and port admission by characteristic.
  [§12.1, p. 54][C54] defines the signed count $U_l^*$ of a clocked
  universal processor, with $l$ exterior bits. [§13.1, pp. 56–57][C56]
  describes the identities over the prime field. [Theorem 14.1,
  pp. 59–63][C59] is the two-clock theorem used below. [§15,
  pp. 63–65][C63] is the fixed-field diagonal argument.
  [Lemma 16.2, p. 66][C66] gives the related technique of counting
  paths with prescribed parameter multiplicities in a formal circuit.
  [§17.1, pp. 67–68][C67] motivates the rank-preserving specialization
  and gives the degree estimates used for slicing.

In this section a field has ports if some family of fixed-degree regular
multigraphs of unbounded orders has a common upper bound for the ratio
of mean squared all-pairs distance to mean squared edge distance for
**every** placement in the field's spectral spaces. I use only the
dichotomy and its cited consequences.

The obstacle in characteristic zero is quantitative. Specializing a
different small network at each length may produce different primes and
fields of growing degrees. The exponent in the finite-field theorem is
field-dependent. Also, storing an arbitrary field element at each
location defeats the cost of a fixed-alphabet descriptor. The workaround
uses four choices together.

1. Specialize only the hypothesized **small** test and the fixed rational
   identities. Take a much larger processor length $l$.
2. During descent use Boolean and sign entries, exposing the bits of
   scalar multiplicities as extra exterior data. Carry the scalar
   factors outside the compressor.
3. Iterate for a growing number of rounds. The replication cost **in the
   proof** of G, Proposition 14.1, is polynomial in the address length.
4. In the clock argument count uses of local entries inside the large
   computation. Perform field arithmetic after its compressed simulation,
   once per entry type on a successful path.

This differs from specializing the entire final processor batch, whose
description can be much larger than a test. It also avoids computing
any high-degree coefficient table by a short arithmetic circuit.

### 2.2 The family and the no-ports case

Set $N=2^h$, $h\ge1$. Let $T_h$ be the total Boolean tensor on
$3Nh$ bits consisting of $N$ tags $j_i$, $N$ payloads $x_i$ and
$N$ records $y_j$, each of width $h$. It accepts just when the tags
form a permutation and $x_i=y_{j_i}$ for all $i$. I claim that for
some $\sigma>0$ and all large $h$,
$$
    v_{\mathbb C}(T_h^{\otimes t})>tNh^{1+\sigma}
                       \qquad(1\le t\le 2N).                       \tag{1}
$$

If characteristic zero lacks ports, pin independent uniform permutations
in the $t$ copies. Each of $r=tNh$ inputs has a uniform destination
among $N$ positions on the same topology. [M, Lemma 4.1][M13] gives
$\Omega(r\sqrt h)$, which suffices for any $\sigma<1/2$.

For clarity, the uniform-destination proof works over $\mathbb C$.
Its field inputs are the prices of binary wires and the complete
Hadamard spectral class, available in this characteristic by [C, pp.
6–8][C6]. The [graph entropy and product results of C, pp. 22–23][Cent] concern
the metric class. In brief, add terminal leaves and connect components
in a path, with $m$ edges and bounded degree. For the uniform edge law
$\alpha$ and uniform source with random destination law $\mu$, additive
wire prices give $r\,\mathbb E_\mu d\le m\,\mathbb E_\alpha d$.
In a product-closed no-ports subclass, squared distance arrays with
$\mathbb E_\alpha d^2\le1$ form a compact convex set. For every law
$\nu\le2\mu$, destination entropy conditional on source is at least
$h-1$, so the supremum of $\mathbb E_\nu d^2$ is $\Omega(h)$ by
the graph entropy result. Minimax gives one array attaining this
lower bound against all the laws, forcing at least half the mass to
have $d=\Omega(\sqrt h)$. Cauchy–Schwarz on edges finishes the proof.
There is no finite-field table lookup in this branch.

### 2.3 Specialize the small test, keeping enough room for arithmetic

Assume characteristic zero admits ports. Choose the fixed templates of
G, Theorem 13.1 over $\mathbb Q$ and those of C, Theorem 14.1 for this
characteristic. By [C, pp. 56–58][C56] these use finitely many rational
scalars and integer polynomial equations. Fix a common denominator $D$.
After reduction at any prime avoiding $D$, the identities remain valid
over any extension of its prime field. The combinatorial layouts and
simulator are unchanged. No claim that the new prime admits ports is
needed.

Suppose (1) fails along unbounded $h$, using some $t\le2N$ at each
failure, for a small $\sigma<1/2$ chosen below. Give each entry in
the realizing network its own indeterminate. Requiring the tensor to
equal the desired Boolean table gives integer polynomials $f_i$ on
$u\le N^3$ variables of degree at most $N^3$, coefficient bit length
at most $N^3+2$ for large $h$. For instance there are at most
$2^{N^3}$ terms per entry. There are at least three vertices and each
polynomial has full vertex degree, including after reduction, since
each assignment gives a separate monomial. Unconstrained binary
internal wires are incident to tables with distinct slots. The following
argument allows exponentially many equations.

**Specialization lemma.** These equations have a solution in a finite
field $K$ with $\log |K|\le 2^{N^{10}}$ for large $N$, of characteristic
$p$ avoiding $D$.

For the proof use [Kollár, Corollary 1.9 and Theorem 1.5, PDF p. 4][K].
In any characteristic, if the reductions have no common geometric
zero, there is a representation of 1 by multiples of the equations
of degree at most $B=(N^3)^u$. The degree-two exception does not
arise. Use columns for all monomial multiples of the permitted degree
and the monomial basis through degree $B$ for rows. Over $\mathbb Q$
the unit column increases rank, since there is a complex solution.
Take a nonzero maximal minor of the augmented matrix. A prime divisor
of $1+|D\det|$ preserves the augmented rank, cannot increase the
unaugmented rank and avoids $D$. Thus the representation is impossible
at that prime. The number of rows is at most $(B+1)^u$, and determinant
expansion bounds the bit length of this prime by
$2^{O(N^6\log N)}$.

The affine solution variety has sum of component degrees at most $B$
by the degree estimate on [C, p. 68][C68]. More explicitly, at each
new equation keep a component on which it vanishes identically,
and otherwise charge its proper intersection by Bézout to that
component, weighting a dimension-$j$ component by $(N^3)^j$
times degree. This budget never increases. For dimension $d>0$
take a projective closure of the affine variety and $d$ hyperplane
sections. Avoid containing any component of the current section or
its intersection with infinity, including zero-dimensional components
there. There are at most $2B$ such exclusions per step, each a proper
linear condition. Choose the forms over a common extension of
$\mathbb F_p$ of size greater than $2B$, of degree at most
$1+\lceil\log(2B+1)\rceil$. The union bound on coefficient vectors
also works for conditions defined only over the algebraic closure.
A top-dimensional component meets the sections by projectivity and
the dimension theorem. At the end no points at infinity remain.
For $d=0$ omit the cuts. Frobenius over this extension permutes at
most $B$ geometric points, so a further extension of degree at most
$B$ suffices. This proves the bound. All choices are nonuniform.
We will supply field data in a description, without claiming a fast
procedure to find the prime or the solution.

### 2.4 Descent with a small alphabet and scalar outputs

Use the specialization just obtained. Set a large fixed $J$ and work
in $N\le m\le N^J$. A network in the iteration consists of a trivalent
part $A$ over $0,1,-1$ with $e$ open bits and size $m$ (vertices
plus open bits, up to fixed constants). Some open bits are auxiliary.
Closing auxiliary bit $b$ with a unary $[1,\lambda]$ has weight
$\lambda^b$. The $\lambda$ may be arbitrary in $K$. They are stored
separately. Size bounds include the open bits. Subdivide loops and
normalize exterior leaves at constant cost as in [G, p. 70][G70].

**Descent claim.** There exist $a>0,C_0$ independent of $J,h,K$
and a replication factor $2\le d\le h^{C_0}$ giving a representation
of the $d$-fold product of the closed result (retaining true external
bits). Its parameters satisfy
$$
 \begin{aligned}
   m'&\le C_J h^\sigma d\big(mh^{-a}+e(\log h)^{C_0}\big)+C_J N^3,\\
   e'&\le de+C_J N^3 .
 \end{aligned}                                                      \tag{2}
$$
Here and below $C_J$ can increase by fixed factors. The claim needs a
small realization of **one batch of $t$** permutation tests, without
any assumption on sharing inside that realization.

Here is the construction, detailing the field-sensitive parts.
Apply the proof of [G, pp. 72–74][G72] to the trivalent part only.
Its initial labels now come from the same constant-size alphabet at
all lengths. For $s=\lceil 2a\log h\rceil$ blocks with fixed lane
cost $b_0$, it uses
$$
  B_0=\lceil\sqrt h\rceil,\quad L=2^{b_0s},\quad R_0=2^{\lceil4\log h\rceil},
               \qquad d=B_0LR_0 .
$$
In particular $\log d=O(\log h)$ here. The weaker bound
$O((\log h)^2)$ in the statement of Proposition 14.1 would not
by itself give the polynomial range below. The initial energy has
square root $O(dm)$. [G, Theorem 13.1, p. 63][G63] gives total final
arc width $O(dm/h^{2a})$. Each old tensor moves as a whole, with
its exterior indices. The $O(s)$ common layout bits fix all positions
and exterior locations, and the $R_0$ replicas retain the same
topology. A constant to the power $s$ bounds both the number of
records reaching one position and the factor by which local fields
grow. Widths and motif term indices use $O(\log h)$ bits.
Take $a$ small enough that the key work and length per position
(including all hardwired layouts and polylogarithmic factors) are
$O(h^{1/10})$. The operands there have length $O(h^{3/5})$.
This choice is made using the fixed templates. Lengths of long
addresses may cost $O_J(h)$ separately.

For precision about the size accounting, there are $O(mLR_0)$
positions. Term guesses, checks and keys are Boolean computations,
including the common energy comparisons by addition trees.
Layout choices use the specified tie rule, with unused guesses forced
to zero. The $O_J(h)$-bit endpoint names are shared over the $R_0$
replicas. Streams concatenate their bits across replicas before
rounding up to $h$-bit rows. Control and rounding costs are
$O_J(mLR_0 h^{1/10}+mL h^{11/10})$, within
$S_*=d(m/h^{2a}+e)$. Group in bins of $h^8$ rows as on [G, pp.
73–74][G73], since one host needs $O_J(R_0h^{3/5}+h^{11/10})$
bits. Compute offsets locally by prefix sums. A scan assigning bins
uses $O_J(h)$ work per host. Sorting and scanning the named rows
checks paired streams and exterior fields with canonical padding.
Packing the self-delimiting short records within each bin into
$\lfloor h/2\rfloor$-bit rows costs $O_J(S_*\,\mathrm{polylog}(h))$
by the deterministic local memory trace in G. These steps process
only bits. Sorting $q\le N^{O_J(1)}$ records of $O_J(h)$ bits uses
$O_J((q+N)h)$ trivalent size plus charged test incidences by length
lifting and stable verification. In a short sort guess original
positions, check with $T_h$ and enforce stable order. Each output
has a unique valid witness. The $Nh$ rounding cost is within $S_*$
by the replication factor. The polylogarithmic exponents come from
bin sizes and short-key arithmetic, independent of $J$.

Each packed row now names a scalar in $K$, the product of its
prescribed local contractions. This is a fixed list with at most
$\sqrt N$ keys. Assign invalid encodings a default value and enforce
validity in the separate checks. One may tabulate the scalars
nonuniformly, since the final descriptor specifies every local
contraction and all its arguments. Their bit lengths may be very
large. **Do not return those field elements to the individual
requests.** Sort the keys with one marked record per possible key.
A scan, with a counter of $O_J(h)$ bits, reports the multiplicity
$m_z$ at the marked record for key $z$. Another sort by marker
and key gives those counts in fixed positions. Fixed-order scans
cost linear work per bit of a record. Attach the scalar
$[1,\lambda_z^{2^i}]$ at bit $i$ of $m_z$, where $\lambda_z$ is
the scalar for key $z$. This contributes exactly
$\prod_z\lambda_z^{m_z}$, also for zero scalars with $0^0=1$.
The extra open bits are $O_J(\sqrt N h)$. In particular the
dictionary of scalar **values** never travels through the sort.

It remains to implement all $T_h$ calls. Use batches of $t$, padding
the last one with fixed accepting settings. Full-tensor equality
allows arbitrary connections across the calls. At size
$S=O_J(d(m/h^a+e(\log h)^{C_0}))$ including test incidences,
the total inserted volume is $O_J(h^\sigma S+tNh^{1+\sigma})$.
For every table occurrence in the hypothesized batch, use its at
most eight entry positions as scalar names, common across repeated
instances of that batch. Compute their indicator bits from the
incident wires by constant-size truth tables. Sum the indicators
for each name across all instances. This takes linear size in the
number of occurrences, by adding three equal-weight bits into a
sum and a carry until at most two numbers remain, then adding
those two. Attach powers as above. At most
$O_J(tNh^{1+\sigma} h)=O_J(N^3)$ bits are exposed. These operations
are trivalent after standard copying and have unique traces for the
deterministic checks. Include **all** $d$ replicas of the old auxiliary
bits and their previous closing weights. This proves (2). It is
essential that equal entry names are global across the calls, and
that old scalar wires stay outside the next program key. Its length
is then independent of the scalar values.


### 2.5 Separate the test length from the processor length

Take the small rational constants $b,\rho$ of [C, Theorem 14.1][C59]
in characteristic zero, with $\rho$ sufficiently small for the
polynomial word costs below. Fix $\delta=b/4$. Choose an integer
$A$ with $A\rho>12$ and take
$$
              l=N^A,\qquad j_0=N^4 .
$$
Thus even fixed polynomial work in $\log|K|$ and $N$ is
$2^{o(l^\rho)}$. The large value of $A$ is fixed before choosing
$J$. Choose $0<\sigma<\min(a/4,1/4)$.

Start with $j_0$ ordinary copies of $U_l^*$ over $K$. They take
size $j_0 l^{O(1)}$ over $0,1,-1$ by a Boolean verifier, padding
each path's unused guesses uniquely and putting the final sign
on the output. Iterate (2), writing $j'=dj$ for the number of
copies. Since each true input of each copy persists, $m\ge jl$.
In $O(h/\log h)$ steps,
$$
 \frac{e}{jl}\le1+\sum_{\text{previous steps}}\frac{C_J N^3}{j'l}
                 \le 1+o(1).
$$
With $x=m/(jl)$, the bounds give for large $h$
$$
               x'\le h^{-a/2}x+h^{2\sigma}.                        \tag{3}
$$
The factor $C_J$ is fixed, $h^{\sigma-a}\ll h^{-a/2}$,
and $\mathrm{polylog}(h)=o(h^\sigma)$. Choose a fixed $P$ such
that initially $x\le N^P$. Take
$L_*=\lceil 2(P+1)h/(a\log h)\rceil$ rounds. The first term of
the unfolded recurrence is at most $N^{-1}$ and the geometric
tail is at most $2h^{2\sigma}$. Throughout,
$$
  j\le N^4 h^{C_0L_*}\le N^{4+2C_0(P+1)/a+1},
             \qquad x\le N^P+2h^{2\sigma}.
$$
Choose $J$ exceeding the sum of the displayed exponent for $j$,
$A$, $P$ and 4. This closes induction on the polynomial range.
One can increase $J$ to allow normalization. The constants in the
power of $h$ and $C_0$ are independent of $J$, so this choice
does not require a fixed point for a growing exponent.

Close the auxiliary bits. We have an exact trivalent $K$-network
$B_*$ for $k=j$ processors with
$$
 k=N^{O(1)},\qquad \operatorname{vol}(B_*)=O(klh^{2\sigma})
                      \le k l^{1+\delta}.                         \tag{4}
$$
The big-O constants here do not depend on the changing field.
The actual strings representing field elements can still be long.
Invoking a fixed-field lower bound directly at (4) would leave a gap.

### 2.6 A clock comparison for the varying field

I give the adaptation of [C, §15][C63]. Put
$$
 R=k\,2^{\lceil l^\rho\rceil},\quad
 w_0=\lceil20\log(lR)\rceil,\quad
 T_-=\lfloor Rl^{1-b}\rfloor,\qquad T_+=\lceil Rl^{1+b}\rceil.
$$
Then $l^\rho\le\log R\le3l^\rho$ for large $l$.
The [clock theorem][C59] gives the following two procedures.

1. $R$ processors, by a fixed pairing and literal pins generated in
   $O(Rl\,\mathrm{poly}(w_0))$ ticks, count the completed successes
   of a public program at the smaller cap with the allowed private
   jobs. For fixed private machine the pairing is independent of
   the program data. This identity is over the integers.
2. A larger-cap counting RAM **without** private jobs can be simulated
   with private jobs in $o(T_-)$ public ticks. On each completed
   success the simulator supplies a monomial in the fixed compressor
   scalars, with exponents recorded publicly in $O(w_0)$ bits each.
   The sum equals the simulated count in any ring satisfying those
   fixed identities. In particular it holds modulo our $p$.
   The description supplied to the simulator can already be in
   public memory.

Only the second procedure needs the fixed compressor scalars.
Choose the private machine of the first to be the one in the second.
Group the processors into $R/k$ batches and substitute copies of
$B_*$. The scalar in $K$ is the image of the integer program count,
say $Z(D')$, for every description $D'$ of the public program and
data. Use the same $B_*$ for every batch.

Store the graph, numbered local entries $\lambda_1,\ldots,\lambda_q$
of $B_*$, their field encodings, and a presentation
$K=\mathbb F_p[z]/(g)$ with $g$ irreducible. A field of the required
order has such a presentation. Use the constant coefficient projection
$\pi:K\to\mathbb F_p$, linear over $\mathbb F_p$ and fixing $1$.
Here $q\le8\operatorname{vol}(B_*)=N^{O(1)}$. The topology and
entry numbers require only $N^{O(1)}$ bits in total. The complete
data including field strings have length
$2^{o(l^\rho)}=o(R)$. They therefore fit even with generous padding
in the active description area. The literal description, including
its own code, is an input to the wiring generator.

Here the analogue of the [coefficient count in C, p. 66][C66]
uses a parameter for each local entry of the repeated network.
A path specifies its monomial directly by choosing all the wire bits.
For each valid $q$-tuple $\mu$ of counts let $a(D',\mu)$ count
complete wire assignments satisfying pins and links in the substituted
network with aggregate entry counts $\mu$. Count occurrences by
**location and local tuple in one batch**, reusing those numbers for
each copy of the batch. Zero entries are allowed. The ranges
$0\le\mu_i\le R/k$ suffice. Then
$$
      Z(D')\bmod p
         =\sum_\mu \big(a(D',\mu)\bmod p\big)
                    \pi\!\left(\prod_{i=1}^q\lambda_i^{\mu_i}\right).
                                                                    \tag{5}
$$
The order of multiplication and projection matters.

Use a larger-clock evaluator on $D',\mu$ which generates the genuine
pins and wiring for $D'$ only, loops over copies of the graph,
guesses each summed bit once, and verifies the assignments and
counts. Counters and identifiers take $O(w_0)$ bits each.
The evaluator need never read the entries as field elements.
All topology data have known offsets, and all $q$ counters can
be initialized and checked within $O(q\,\mathrm{poly}(w_0))$ ticks.
The work per path, including generation, is
$O(Rl^{1+\delta}\mathrm{poly}(w_0))$. Choosing $\rho$ sufficiently
small makes it fit $T_+$. The polynomial word overhead is absolute
as in C, §15, since counters use increment, indexed access and
comparison. This choice precedes $A$. The range of $q$ also satisfies
$q\le 8kl^{1+\delta}$ and does not require any repeated scan of the
field strings. This evaluator counts exactly $a(D',\mu)$.

Install the following public program in $D'$. One branch succeeds
once. The other guesses $\mu$ in unique fixed-width encodings,
rejecting out-of-range guesses. Prepare the evaluator description
with a copy of the active data of $D'$ and the guessed tuple.
All remaining words of the simulated input are known zero.
The evaluator can recover $D'$ including its own original code
field, with zero padding. This is the same use of self-description
as in [C, pp. 63–64][C63]. Run the small-clock simulation of the
evaluator. On a successful public path let $c$ be its compressor
monomial evaluated modulo $p$. Multiply by
$\pi(\prod_i\lambda_i^{\mu_i})$ modulo $p$. Use a final guess of
$\lceil\log p\rceil$ bits, succeeding just for integers below the
least nonnegative representative of this product. This gives that
multiplicity modulo $p$ on every completed success, including the
multiplicities of the private jobs.

Computing **one** such field product, by repeated squaring and
polynomial arithmetic modulo $g$, takes
$\mathrm{poly}(q,w_0,\log |K|)=2^{o(l^\rho)}=o(R)$ bit steps.
The same bound covers the fixed rational monomial and the last
guess. No such bill is paid for each of the $R/k$ batches.
The simulation, preparing the padded input in $O(R)$ ticks and
the final arithmetic therefore fit $T_-$. There is no
self-simulation inside the evaluator. Its only use of the code in
$D'$ is to supply literal pins.

Summing over $\mu$ and using (5), the program count is
$1+Z(D')$ modulo $p$, while the genuine wiring gives $Z(D')$
modulo $p$. Contradiction. This proves (1) in the remaining branch.

### 2.7 Transfer and scope

For $w=h+1$ the [two tests in M, pp. 12–13][M12] have a useful
exact form. One distinctness call compares $(0,j_i,0^{h+1})$
and the fixed fillers $(1,j,0^{h+1})$ for every $j$. The second
uses records $(j_i,0,x_i,0)$ and at each address $j$ sums the reserve
$(j,1,0^h,0)$ of weight one and the comparison $(j,0,y_j,0)$ of
weight minus one. For valid tags this multiplies the indicators
$1-[x_{\pi^{-1}(j)}\ne y_j]$. For invalid tags the first factor
vanishes. Thus over $\mathbb C$
$$
 v_{\mathbb C}(T_h^{\otimes t})
       \le 2v_{\mathbb C}(D_w^{\otimes t})+O(tNh).
$$
Use (1) and $n_w=4N(h+1)$. The transfer uses signs and is valid for
the positive lower bound since $v_+\ge v_{\mathbb C}$. It says
nothing comparable for an arbitrary relation with only correct
support. In particular it does not convert general positive weights
to unit weights.

At each length use the largest $n_w\le n$ and ignore padding,
with any fixed convention at small lengths. The ratio of successive
lengths is at most four. Pinning the padding costs at most $O(n)$,
and testing distinctness by pairwise comparisons is polynomial time.
Every deterministic circuit of size $S$ has an exact unique-trace
network of volume $O(S+n)$, so the lower bound transfers to $B_2$.
Unambiguous unit networks are included. An independent shorter proof
of the **gate** conclusion uses the same translation modulo two and
[M, Theorem 2.2][M7]. This distinction is important when assessing
the new argument. One may also prefix a selector for the Li function
and for distinctness. Pinning to the hard branch retains the gate
and volume conclusions, but improves no bound on the original Li
function alone.

For an elementary upper bound the usual recursive bitonic sort has
$O(2^w w^2)$ comparisons of $O(w)$ gates each. One way to see the
count is to recursively sort halves in opposite orders and merge a
bitonic list by comparing opposite positions, then recursing on
both halves. At any threshold the ones are a cyclic interval, so
the two new halves are bitonic with the first half below the second.
The merge has $w$ layers. Comparing adjacent sorted words finishes
the test, yielding $O(n(\log n)^2)$ volume. A gap between this and
(1) remains. Both signs now have superlinear lower bounds on this
family, so pairing a positive lower bound here with a supposed
linear signed formula for the same table would contradict (1).


## 3. Second attack, a total separation

### 3.1 From a prescribed rank gap to local incompatibility

For a fixed split, $w$ crossing bits give a decomposition into at
most $2^w$ rank-one products. With positive weights each product
covers a rectangle inside the support. A fooling set consists of
ones with at least one zero cross entry for every two distinct
members. Thus its size lower bounds the number of products. For
example the four row masks $3,6,12,9$ have rank three over
$\mathbb Q$ and a fooling four. But the prescribed split does
not constrain where the input legs must land. The equality example
in §1.3 defeats the inference even with exponentially many required
rectangles at the designated split. A rank-$r$ factorization with
an index of $\lceil\log r\rceil$ bits also still needs to **evaluate**
the two indexed tables. Even rank one permits an arbitrary hard
Boolean function of just one side.

For inner product modulo three, summing the three characters and
dividing by three is exact for the zero indicator. There is also
a positive three-state computation reading paired bits and updating
the residue. Encoding a constant state space by bits, implementing
each update by a fixed-size lookup circuit and accepting the final
residue gives linear unit volume. The raw determinant can be $-1$
on a Boolean matrix, and taking a nonzero test is a new operation.
For $2$ by $2$ the test is merely the XOR of two products. Even a
sum of signed monomials that is **already Boolean** needs to be
checked for every input. In the next family one negative closing
entry suffices, with a finite multiplication table certifying totality.

### 3.2 The signed example and the rejected variants

For $q\ge 2$ use $n=2q+1$, exterior index $\sum_{i=0}^{2q}2^ix_i$.
Let $I$ be the two by two identity and put
$$
 X=\begin{pmatrix}0&1\\0&1\end{pmatrix},\qquad
 Y=\begin{pmatrix}0&0\\1&0\end{pmatrix},\qquad
 E_0=\begin{pmatrix}-1&0\\1&1\end{pmatrix},\qquad
 E_1=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$
Take the entrywise dot product of
$\prod_{j=0}^{q-1} X^{x_{2j}}Y^{x_{2j+1}}$ in increasing order
with $E_{x_{2q}}$. This is a trivalent signed cycle, with the two
indices at closure ordered first and last. The matrix products
stay in $\{0,I,X,Y,XY,YX\}$ by right multiplication, and the two
dot products on that set belong to $\{0,1\}$. In particular this
is a total polynomial-time family. On the all-zero word the two
diagonal contributions to $E_0$ cancel. Retaining their supports
would give a wrong answer.

At $q=2$ this is the five-bit example of 28B §2.4. I first tried
inserting one $X$, then a whole pair, then another $X$. The probe
contracts each cycle by summing all internal assignments and also
by matrix multiplication. A chain below means three consecutive
exterior sites with a completely free outside tensor on both
boundary bits and all other inputs. Its order records a middle
and two ordered tips.

| Bits | Ones | Ordered triples admitting the support test |
|---:|---:|---:|
| 5 | 14 | 0 |
| 6 | 28 | 16 |
| 7 | 48 | 0 |
| 8 | 96 | 24 |

The even variants permit chains. I use the seven-bit table $f$
and its odd extensions. The next exclusions test support alone.
Values at unreached intermediate entries are unconstrained.

### 3.3 Finite path and center tests

Use bit $2i+j$ for a binary matrix entry. Matrix multiplication in
this subsection is Boolean. For two consecutive sites and exterior
bits $p,q$, write $h_{p+2q}=U_p V_q$. Generate the catalog by all
$16^4$ choices of slices. As a cross-check, the path relation is a
union of two rectangles in (first input, first end) versus (second
input, second end), one per value of the internal bit. The probe
generates the same 8,776 maps both ways, and 2,344 representatives
after independently swapping endpoint labels. Define
$$
 d_h(m)=\sum_{i=0}^3 2^i[h_i\mathbin{\&}m\ne0].
$$
A column on the pair from any setting of the other bits must lie
in this image. For every pair of $f$ there is a fooling four and
ordinary rank at least three. Each single coordinate can be forced
to either value by fixing the others. Every split of $f$ into two
nonempty parts has ordinary rank above one. These checks use all
pair columns, rational elimination and all smaller shores of
sizes one through three.

**Chain check.** In bit order middle, second tip, first tip, a
three-site column must be
$d_h(U m)+16d_h(V m)$, where $U,V$ are the two first-tip slices
with suitable orientation. Indeed moving the first tip across
the end of the path transforms the outside mask by multiplication
on the first index. Enumerating all slices includes transposition.
Allow $m$ to depend freely on the outside word. More generally the
probe accepts a *set* of possible columns for each outside word.
For fixed $h,U,V$, the image as $m$ varies must hit every allowed
set. Before enumeration one may discard any $h$ whose image misses
all allowed projections to either two-site half of some column.
This is the entire chain test. The seven-bit table fails it in
every order.

**Four-site check.** A center is a vertex without an exterior bit.
Suppose one arm carries two sites $p,q$ in order from the center
out. The other two arms give one site each $r,s$ (type 211), or
one gives two sites $r,s$ in order outwards and the last gives
none (type 220). Take the ordered column $u$ on $p,q,r,s$ at
a fixed outside input. For $j=r+2s$, write $u_j$ for nibble $j$.
For any candidate double arm $h$, the residual support table
$m_j$ on its near bit $z$ and far bit $e$ must have $d_h(m_j)=u_j$.
Remove this arm, and regard its near bit as an input at the center.
For each $e$ the three remaining sites then form a chain.
Allow the entry at $(z,r,s)$ to be **any** bit
$$
           \{[m]_{2z+e}:d_h(m)=u_{r+2s}\}.
$$
Take the full Cartesian product of these choices within the column.
This relaxes even the need to choose the same $m$ for its four
positions. Apply the chain check in order $(z,r,s)$ for type 211
and $(r,z,s)$ for type 220. The outside can depend on $e$.
The double arm's end swaps are absorbed into the center and the
outside. Requiring one common chain across the columns, with
independent outside masks, is necessary. Sixty generated positive
controls verify the two orientations and the handling of ambiguity.

The complete results for $f$ are as follows.

* Among 840 ordered choices of four positions, only
  $(0,1,6,5)$ and $(6,5,0,1)$ survive, both of type 220 and
  both with $h=(6,1,8,2)$ up to end flips. In particular the
  closing bit is **next to the center**.
* For three positions and one independent bit that can be forced
  to either value, there are $210\cdot4=840$ orders. Insert the
  forced coordinate into each three-input column and include both
  settings. No order survives either shape. All these columns
  are compulsory on an actual product, by fixing the other
  coordinates of the foreign copy appropriately.
* The exceptional pure shape is locally possible. Use both
  surviving double arms. Enumerate the two center slices on
  their near ends, indexed by the third port. After relabeling
  that port they are masks $1,8$. There are 16 choices of the
  complete outside support on three port bits and the remaining
  three inputs. This last calculation uses exact unions of the
  eight boundary masks, without the independent-entry relaxation.
  The enumeration includes equal center slices and finds no such
  realization.

There is one further check for longer words. On the nine-bit cycle
choose one position from each of the four $X,Y$ pairs and test
all $2^4\cdot4!=384$ orders. None passes either shape.
Every set of up to three positions in a longer odd word lies in
three complete pairs together with the closing coordinate, adding
arbitrary pairs if necessary. Fixing all other pairs to zero gives
the seven-bit word, since their product is $I$. For four positions
the only extra case is the nine-bit check. These restrictions
retain all column obstructions. In particular any possible
load-four center must still have the closing site adjacent.

### 3.4 Arbitrary joint networks

Take $t$ copies, possibly of different odd lengths $n_i\ge7$, and
let $m=\sum_i n_i$. Color each site by copy. In any nonzero
realization absorb scalar components, trace loops, contract parallel
edges together, and absorb vertices of arity at most two with a
neighbor. These operations cannot increase volume. Over the reals
with nonnegative entries one can perform the entire lower-bound
argument with existential supports.

In each copy no nontrivial product split is possible. For seven
bits this is the rank check. In a longer copy retain any two bits
on opposite sides in a seven-bit restriction, as above. Fix other
copies to accepting values. Thus each copy lies entirely within
one component. No two exterior bits can share a vertex since the
pair would meet the rest across at most one wire. Within a copy
use rank at least three from the seven-bit restriction. Across two
copies use the product of two private identities. These arguments
hold even over $\mathbb C$. Every reduced component therefore has
at least seven exterior sites and is trivalent. With $b$ centers,
$$
           \operatorname{vol}=3m+\frac52 b,\qquad b\text{ even}.
$$
Consequently the disjoint signed cycles attain the minimum $3m$.

For positive support a pure triple chain is excluded by §3.3.
A mixed triple needs at least eight rectangles across two bits of
boundary, by the product of a fooling four and a private pair, or
three private pairs. Thus each arm between centers has at most
two sites. There cannot be a component with no centers, since
it would be a cycle with a triple. A returning arm in the reduced
simple graph would have exactly two sites connected to the rest
by one wire at its center. The pair rank excludes it.

Count the load of a center as the sum of its three incident arm
lengths. Any three lengths at most two with sum at least four
have prefixes 211 or 220. A prefix of type 211 cannot occur.
Indeed if all four have the same color or the split is $3+1$,
apply §3.3. For $2+2$, $2+1+1$ or four singletons the product
fooling set has size 16, too large for the three boundary bits.
Products of fooling sets work because two different entries differ
in some copy, which kills at least one cross corner. The same
mixed-color exclusions hold for 220. A load of five or more
would have a 211 prefix. Therefore loads are at most three except
for pure 220 centers adjacent to a closing site. In the surviving
order that site is first on a double arm, so it cannot also be
first from the opposite end. There are at most $t$ exceptions.

Every site is counted twice. We have proved
$$
       2m\le3b+t,\qquad
       v_+\ge3m+5\left\lceil\frac{2m-t}{6}\right\rceil.              \tag{6}
$$
For seven bits and one copy this is 36 against 21. For $t$ such
copies it gives $21t+5\lceil13t/6\rceil$, at least $191/126$ times
signed volume. Along a single odd cycle of increasing length the
liminf ratio is at least $14/9$. The power estimate holds even if
the positive network connects all the copies. It is weaker than
the one-copy estimate because of the integer rounding in (6).

### 3.5 Why this cancellation mechanism stops

For any ordering of the inputs of a total Boolean tensor, let $r_i$
be the ordinary complex rank across the first $i$ bits. There are
at most $2^{r_i}$ distinct residual functions after that prefix.
Indeed choose $r_i$ columns projecting the row space injectively.
Each row has a binary string on those columns. Equality of residuals
is preserved on reading the next bit, so these are deterministic
states. The estimate as a function of rank alone is sharp. The
indexing table on $r$ data bits and an address selecting one bit
has $2^r$ rows and rank $r$ for power-of-two $r$.

If a signed realization has internal cutwidth at most $w$, order
the inputs by their sites. A cut through a single site can move
its at most three bits to one side at a loss of at most a factor
eight in rank. Hence $r_i\le2^{w+3}$. Bounded $w$ gives linear unit
volume by a fixed finite-state transition circuit per step, with
position-dependent tables. More directly a signed cycle of one
site per bit has $r_i\le4$, hence at most 16 states. The examples
here need at most six by the monoid check. As signed volume
already includes the exterior bits, no such bounded-width class
can yield a growing total ratio.

The obstruction also covers bounded **tree** decompositions of
the exterior variables in the following precise sense. If a
binary leaf tree has rank at most $r$ across each tree edge, use
as the state of a subtree its residual function on the complement.
There are at most $2^r$ possibilities. Replacing either child's
assignment by one with the same residual preserves every value,
including with the other child held fixed. Thus the parent
state is well-defined on the child states. This again gives
$O_r(n)$ unit volume. Neither proof offers a constant simulation
when the rank parameter grows. In particular I have no proof
that every linear-size signed network admits a linear-size
positive realization.


## 4. Reproduction and review points

At the repository root run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_29b_positive_volume_past_21n_b2_record_and_total_ratio/probe_seam29b.py)
~~~

The probe uses the Python standard library, integers and exact fractions.
It needs no downloads or data files. The following checks have different
logical roles.

| Probe | Scope |
|---|---|
| Layouts | The series bounds put $0.139822<c<0.139823$ by Machin's identity and alternating cosine bounds. Exact subset dynamic programming gives (cutwidth, pathwidth, minimum bisection) of $(4,3,4),(5,3,5),(5,4,4),(6,5,5)$ in the graph order of §1.3. The probe checks 999 subdivisions with the expected two-unit drop per deleted edge and tests disconnected exceptions separately. |
| Elimination | All 16 binary slices with every pair of binary contexts, 8,192 settings of a three-gate collision, direct uses two through seven, an affine identification, parity paths through nine inputs, and 64 cyclic support examples with two released XOR sites. |
| Permutation tests | Both widths one and two, all tags, every valid permutation with all payloads and targets (1,572,896 tests), a separate literal selector sum on a subset, all stable ties at those widths, binary bitonic sorting through length 16. |
| Field arithmetic | A small coefficient-rank obstruction, reduction of $z^2=2,2y=1$ at 5 and failure at 2, 19,531 grouped products over $\mathbb Q(\sqrt 2)$ and $\mathbb F_{25}$, and all 16 cyclic field/input cases. The constant-coordinate projection kills $z$ but preserves $z^2=2$. Eighteen exact recurrence tests compare logarithmic budgets and geometric accumulation. |
| Total certificate | Integer trace sums on 5–9 sites, 226 rectangles, two methods of generating the 8,776 paths, all smaller shores on seven sites, all ordered triple tests on 5–8 sites, both four-site shapes in every pure and mixed order of §3.3, the distinct-pair extension and 60 positive controls. |

Only the finite support exclusions in §3 depend on exhaustive search.
In §2 the critical uniformity checks are the polynomial replication
factor on [G, p. 72][G72], charging all previously exposed scalar bits
in $e$, and postponing the large-field computation until after the
clock simulation. A specialization losing even one Boolean entry,
a merely correct support on the test, or a multiplicity for a padded
test would invalidate substitution. The proof makes no efficient
uniformity claim for the hard test's putative realizations. Uniformity
of the *target* follows from ordinary list comparison.

The new ratio certificates leave open whether these finite minima
are tight, whether two is attainable, and whether an unbounded
total ratio exists. The bounded-rank argument excludes the last
possibility for signed cycles and fixed rank along a decomposition.
The superlinear result in §2 concerns exact equality and supplies
no positive-versus-signed separation by itself.

[Li]: https://arxiv.org/pdf/2303.06802#page=38
[Ga]: https://serggasp.github.io/pathwidth-site/papers/sparse-pathwidth/sparse-pathwidth.pdf#page=3
[K]: https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Kollar/kollarnullstellen.pdf#page=4
[M7]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf#page=7
[M12]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf#page=12
[M13]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf#page=13
[G48]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=48
[G54]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=54
[G59]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=59
[G63]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=63
[G68]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=68
[G70]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=70
[G71]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=71
[G72]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=72
[G73]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=73
[C6]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf#page=6
[Cent]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf#page=22
[C54]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf#page=54
[C56]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf#page=56
[C59]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf#page=59
[C63]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf#page=63
[C66]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf#page=66
[C67]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf#page=67
[C68]: https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf#page=68
