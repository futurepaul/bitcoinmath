# Seam 33B · Erasing two hits and changing all partners

Stage 1. All results concern the specified presentations or restrictions.
The [probe](probe_seam33b.py) is standalone. No priority claim is intended.

## Outcome

* **SAT, unrestricted necessary condition.** At a single common law on
  inputs with exactly one intersection, exact normalization forces
  $\Omega(N\log N)$ total mutual information summed over address bits
  and concentric wire cuts (§3). This holds even for cyclic joins with
  arbitrary nonnegative real weights. It requires no matching between
  old and new traces. The same wire can participate in many *joint*
  decodings. The sum is not by itself a volume bound.
* **SAT, arbitrary reuse within pieces.** A global mixture of products
  needs $\Omega(N)$ bits of conditional information in its mixing label
  if the average incidence condition in §2 holds. The partition may
  depend on the label, even on an exponentially long sequence of
  switches. This is a typical-input statement. There is also an
  $\Omega(N\log N)$ volume theorem with a local information hypothesis
  in §3, and an independent
  $\Omega(N^2/(\log^2 N\,2^{O(w)}))$ theorem at residual treewidth $w$
  in §4. The latter allows unlimited raw input copying and arbitrary
  computation independent of each tested block under the stated
  attachment rule.
* **Routing.** At exact data width a single layer of independent
  programmable pieces cannot implement cyclic shifts, even between
  arbitrary fixed encoders and decoders (§5). But a recoding by orbits
  permits a linear programmable center with just $\log n$ moving
  coordinates (§6). The two fixed recodings are unpriced in this
  countermodel. They have only been implemented at small size here.
* **Routing through arbitrary nonlinear recodings.** Add a programmable
  XOR mask after rotation. This linear-input predicate in P is equivalent
  to rotation up to linear additive cost. For **any** fixed bijections
  at both data banks, a linear central join must pay for dense changes
  even on sparse resampling with common advice (§7). The resulting
  $\Omega(n\log n)$ volume theorem needs the stated upper bound on
  changes. For ordinary shifts it also works under a list condition on
  the first recoding, including all invertible affine recodings.
* **Original shifts and SAT.** A separate bound for each problem
  is $\Omega(n\log n/2^l)$ at input scale $n$ under a conditional
  independence test at distance $l$ on induced cut distributions
  (§3.3 and §8). It permits dense changes and arbitrary gate types.
  Every linear candidate must violate this test quantitatively when
  $2^l=o(\log n)$.

Neither unrestricted superlinear volume nor a separation of complexity
classes follows. The issue with a shared trunk is the rest of the
boundary. The issue with partner diversity is the coordinate system
in which the program acts.

## 0. Conventions

Every table has at most three binary ports. Wires pair ports internally
or meet one port and one external leaf. Volume counts tables and wires,
including exterior wires. A trace specifies all internal bits. Its
weight is the product of the local entries. All entries are nonnegative.
The sum over traces is exactly the prescribed Boolean value, so a YES
input gives a probability law and a NO input has no positive trace.
The minimum volume is $v_+$. No orientation or uniqueness of internal
solutions is assumed. A graph predicate includes the proposed outputs
as exterior bits. Logs and entropies are binary.

Two traces agreeing on **all** wires between a region and its complement
can exchange their assignments in that region, including its exterior
data. Each table still sees an entire original row. Products of weights
of the two traces are preserved jointly. The same argument uses any
number of mutually disjoint regions with compatible boundaries. A common
prefix on other wires gives no such guarantee.

For SAT use fixed-width signed indices, three slots per clause with
repetitions allowed, and common variable and clause counts at a given
length. Explicit bounds are along the indicated lengths. A formula
family below is a restriction of the decision vector, so a network for
all inputs must work on it. Networks used as hostile examples on that
restriction need only work there. Constant exterior header bits can be
given unary pins. This costs at most linear extra volume.

## 1. SAT round 1 · A regime change with no new hardware

### 1.1 The restriction and the program

Use the packed test of Seam 32B §3.1. For clarity its entire needed
construction is given here. Take $b$ blocks, a power of two, and
$w=\lfloor(\log b)/2\rfloor$, with $b$ large. There are $k=bw$ pairs.
Make one-hot registers $g$ of length $b$ and $t$ of length $w$ using
prefix OR equivalences, a constraint forbidding each bit together with
the preceding prefix, and a final true pin. Place $D_z$ at variable
index $2^w+z$ for $0\le z<2^w$. For each $l,z$ require
$t_l\Rightarrow(D_z=\operatorname{bit}_l z)$. Other indices can be
allocated above this range. Unused lower indices do not matter.

For two banks of words include the clauses
$$
 (\neg g_i\vee\neg g_i\vee D_{X_i}),\qquad
 (\neg g_{\pi(j)}\vee\neg g_{\pi(j)}\vee D_{Y_j}).
$$
All orderings of slots are fixed. The program $\pi$ changes just the
guard indices. The number of clauses is $O(b+w2^w)=O(b)$ and the
binary length $N=\Theta(b\log b)$. The choice of $g,t$ selects a
common one. Conversely any common one gives a legal choice. Reindexing
the right bits by their partners gives exactly
$$
                       f(x,y)=[x\mathbin{\&} y\ne0].
$$
We can take just the $b$ cyclic block shifts for the programs. At
each fixed offset every left terminal then sees $b$ distinct physical
mates, independently of the graph. We will average over **all** these
settings without moving terminals. Changing a dictionary address to
the all-ones address is a single-slot relaxation.

### 1.2 Hostile implementation

The first proposed bound counted a new switch for each mutually
incompatible accepting record. Even fixing the program to identity
already breaks this reasoning. For any one fixed permutation wire the
following $O(k)$ circuit according to it.

Choose a fair hidden bit $K$ by a unary table. Send each $x_j$ as
$C_j=x_j\oplus K$ with a separate key connection to the decoder.
Recover $x$, then compute $p=\bigoplus_j x_j$. Start a register at
$p$ and update it at every position by
$$
             h\ \longleftarrow\ p\oplus((h\oplus p)\vee(x_j y_j)).
$$
Require $h\oplus p=1$ at the end. Binary equations and equality trees
for every repeated read give physical trivalent tables. Each key has
one completion of weight $1/2$ on YES. There are none on NO.

At a fixed key the ciphertext distinguishes every left word, so
exponentially many records occur across YES inputs. With a first hit
fixed, alter an unused bit whose mate is zero. Flipping parity
complements every stored scan state in **every** repair, including
those changing the key. Such an edit can be a relaxation of a word
with exactly one zero. Even the same key and phase on two different
one-hot hits allow an UNSAT cross of the banks. The full cut at the
ciphertexts and key connections distinguishes those traces.

There is no claim of minimality here. This is an actual failure of a
trace-count or prefix argument on the packed SAT matrix, including
on its entire negative part. The implementation depends on the
permutation. A single small circuit handling its variable program
would be a different result.

## 2. SAT round 2 · A two-hit test for adaptive products

### 2.1 One distribution for all labels

Try allowing the switching machinery to choose a different partition
on each accepting branch. Instead of asking for a small number of
branches, ask how much they learn about the unused coordinates.

Fix any program. Plant a hit at a uniform $i$ by setting $x_i=y_i=1$.
For each $j\ne i$ choose an independent fair owner $D_j$ (left or
right), put a fair independent bit $U_j$ on its side, and zero the
other side. Thus each such pair has probabilities $1/2,1/4,1/4$ on
$00,10,01$. Call this the **one-hit law**. All trace samples use the
actual normalized weights.

Allow any finite exact decomposition
$$
           f(x,y)=\sum_t W_t(x,y),\qquad
           W_t=\prod_{B\in\mathcal P_t} w_{t,B}((x,y)_B),
           \qquad w_{t,B}\ge0.                                    \tag{1}
$$
$\mathcal P_t$ partitions the individual terminals. A scalar can be
absorbed in one factor. Sample $T$ with probabilities $W_t$.
A branch that fixes wires and leaves independent pieces has this
form, as does a sequence of local nonnegative table splittings
followed by contracting each component. Adaptive branch choices must
give actual products in (1) after including all branch tests.

Choose a uniform $j\ne i$. Call $t$ bad for the ordered test $(i,j)$
if the part containing $x_j$ also contains **any** of $y_j,x_i,y_i$.
Let $\eta$ be the probability of badness under the one-hit law
including the draw of $T$. In particular this allows a branch to
keep both ends of its own planted hit together.

**Adaptive product theorem.** With $c=1-1/\sqrt 2$,
$$
 H(T\mid i,D)\ \ge\ I(U;T\mid i,D)
 \ge\ \frac{k-1}{8}\,(c-\eta)_+^2 .                               \tag{2}
$$
For example, if each label keeps at most $m$ matched pairs together
and has at most $l$ terminals in any part, then
$\eta\le(m+2l)/(k-1)$. Average sizes of the two parts at the planted
hit suffice in place of $2l$. No counting of possible partitions or
bound on weight ratios occurs. In particular, a binary transcript
whose terminal strings are prefix-free has expected length at least
the right hand side, by the entropy bound for prefix codes (or sum
at most one bit of entropy per visited binary question).

### 2.2 Payment for allowing an erasure

Fix $i,j$ and the owners on the remaining positions. Average over
their independent free bits. For the four choices $00,10,01,11$ at
$j$, with the hit at $i$ retained, denote the four label laws by
$a,b',c',d$. All four sum to one. Write
$$
       \Delta=\tfrac12(\operatorname{TV}(a,b')+
                         \operatorname{TV}(a,c')),
       \qquad m=(2a+b'+c')/4 .
$$
For each good label $t$,
$$
                            a_t d_t=b'_t c'_t .                    \tag{3}
$$
Indeed the other random inputs have product measure on terminals
once owners are fixed. Average within each part. The two tested
terminals lie in different parts. Averaging over owners first would
spoil this argument.

Charge the $d$-mass $q_{ij}$ of good labels with $a_t d_t>0$.
There is a positive background for that label at $00$ and also at
the double hit. Exchange just the part of $x_j$ from the former
into the latter. This removes the hit at $j$ without creating a
new hit, since every other unplanted pair has one side pinned zero.
For the reversed test the double-hit label law is the **same**.
If charged both ways, the two erased parts are disjoint by goodness.
Use both replacements simultaneously. This gives positive weight
on a NO input, impossible. Hence
$$
                          q_{ij}+q_{ji}\le1 .                      \tag{4}
$$
The backgrounds supplying the two replacement parts need not be
the same. The owners must be the same.

The sum of $\min(a_t,b'_t,c'_t)$ over good labels is at least
$1-2\Delta-m(\mathrm{bad})$. Indeed subtract the two positive
shortfalls from $a$, then remove bad minima, each at most $m_t$.
A positive good minimum is charged by (3). It is bounded above by
$\sqrt{a_t d_t}$. Cauchy–Schwarz gives
$$
                 1-2\Delta-m(\mathrm{bad})\le\sqrt{q_{ij}} .      \tag{5}
$$
Averaging, (4) and concavity give $2\mathbb E\Delta\ge c-\eta$.
This is where exact normalization has force. Guessing *any* hit with
unit weight has twice the budget on the double hit.

### 2.3 From distinguishability to entropy

For a fair bit with observation laws $P,Q$ its information in the
observation is at least $\operatorname{TV}(P,Q)^2/2$ bits.
Indeed for posterior $p$ the entropy deficit $1-h_2(p)$ is at least
$2(p-1/2)^2$ by the second derivative and continuity at the endpoints.
The mean absolute value of $2p-1$ is total variation. Apply Jensen.
Taking the random owner of $j$ supplies exactly the two comparisons
in $\Delta$. Average and square after averaging. Finally the $U_j$
are independent conditional on $i,D$, so their separate informations
sum to at most their joint information. This proves (2).

This argument also blocks an attempted escape that spends a large
label only on unusually hard points. If $\eta\le c-\epsilon$, the
information lower bound is linear at this one law. In particular,
if a fixed list of $M$ labels covers probability $1-p$ there,
$$
               I(U;T\mid i,D)\le 1+\log M+p(k-1).
$$
Reveal list membership first and bound residual information on a
miss by the number of data bits. The list may depend on $i,D$.

### 2.4 A reusable test with real branching

The probe scans hits with independent fair coins. Take the first hit
whose coin is one, falling back to the last hit if all hit coins are
zero. A suffix OR and a prefix flag implement this with linear volume.
All coin strings have exactly one extension of weight $2^{-k}$ on
YES. A nonlast hit of zero-based success rank $r$ has mass
$2^{-r-1}$ and the last has mass $2^{-r}$.

Group by coins and chosen position $h$. Require a hit there. Earlier
positions with coin one must be unhit. If the chosen coin is zero,
all later positions must be unhit too. Reveal the left bit of each
required unhit pair, except that when the chosen coin is one the
first such earlier pair, if present, stays coupled. This gives (1)
with variable partitions and genuine bad tests. The probe reconstructs
each entire product against the sums of its wired extensions. The
extra reads explain how this linear machine can afford (2). We next
ask whether **the same read can pay at every distance**.


## 3. SAT round 3 · Many different boundaries in one join

### 3.1 An unconditional sum over distances

Choose the block shift $s$ uniformly and use the one-hit law at that
program. Write $Z=(s,i,D)$. Let $R=\lfloor(\log b)/5\rfloor$. At
each left leaf $x_j$ let $A_{jr}$ consist of the tables within graph
distance $r$ of the leaf, $1\le r\le R$. Include the external data
incident to those tables in an exchange. Let $T_{jr}$ be the string
of **internal** wires between this set and its complement, drawn
from the actual trace. Conditional mutual information with $Z=z$
below is evaluated at that fixed setting, then averaged.

**Radial information theorem.** Every exact join satisfies
$$
 \mathbb E_z\sum_{j\ne i}\sum_{r=1}^R
          I(U_j;T_{jr}\mid Z=z)
 \ \ge\ \big(c^2/8-o(1)\big)(k-1)R .                               \tag{6}
$$
There is no bound on the number of vertices, the cyclic core,
ambiguity or loss under an edit in this statement.

Fix $r$. Call an unordered pair $i,j$ far if the two table balls
are disjoint and neither contains either right mate. The fraction
failing this test averaged over $s$ and the unordered pair is
$O(2^{2r}/k+2^r/b)=o(1)$ uniformly. A degree-three ball about a leaf
has $O(2^l)$ vertices through distance $l$. An intersection puts
the other left leaf within $2r$. Each right mate is individually
uniform on $b$ leaves at its offset for the fixed left indices.
No independence of the two mates is needed.

Apply (3) to the actual cut at $j$ on far tests. Fixing that string
splits the sum into **two** factors. The independent free bits on
each shore can be integrated there. There are no bad labels.
For the reversed test the string now comes from a different cut.
Nevertheless both charges are events on a common random double-hit
**trace with background**. If a cut string there also has positive
$a$-mass, some inside filling with $x_j=0$ can replace the inside
of this very trace. It preserves all other fixed zeros required
by the owners. Two such events are disjoint by simultaneous
replacement in the two balls. Thus (4) still holds with these
different observations. Equations (5) and §2.3 on the far tests
give (6) after summing over radii. The previous upper bound by
one *common* label entropy is unavailable here.

A second consequence concerns actual changes. For a random $s,i,j$,
fix even the other free bits before making the two comparisons
$00$ versus $10$ and $00$ versus $01$. Choose a comparison fairly.
Under **any coupling of the two normalized trace laws** the expected
number of changed internal wires, averaging these experiments, is
at least $(c/2-o(1))R$. In fact total variation of each cut is a
lower bound on its disagreement probability. Mixing the fixed
backgrounds can only decrease total variation. For a fixed $j$
the successive cut edge sets are disjoint, since distances at
adjacent tables differ by at most one. This tests neutral edits
that leave the planted hit intact. It needs neither a map into a
common relaxed formula nor a bound on multiplicity at that formula.

### 3.2 What suffices to turn (6) into volume

Here is one precise sufficient condition that allows joint
observations and arbitrary common side information. For each $z$
fix an order of the $k-1$ free bits. Take a list of observations
$B_l$ of the trace and data. Give each its own auxiliary variable
$A_l$ on the same experiment. These can depend on $z$ and the whole
solution. Once chosen for that $z,l$, the auxiliary variable and
order must be the same through the charges to that observation.
Assign lists $L_{jr}$ of indices to tests. Suppose

1. Each $l$ occurs for at most $g$ radii at any **one** $j$.
   There is no limit on the number of different $j$.
2. $\mathbb E_z\sum_l H(B_l\mid A_l,z)\le K V$.
3. For some $\alpha>0$, in total at least an $\alpha$ fraction
   of the left side of (6) is covered by (7).
$$
 \mathbb E_z\sum_{j\ne i,r}\sum_{l\in L_{jr}}
            I(U_j;B_l\mid A_l,U_{<j},z).                          \tag{7}
$$

Then
$$
                  V=\Omega\big(\alpha N\log N/(gK)\big).          \tag{8}
$$
Indeed for each fixed observation the chain rule sums its charges
over all $j$ to at most its conditional entropy, before allowing
the factor $g$. This works with arbitrary real weights, dense
internal encodings, and arbitrarily nonlocal changes to a trace.
One simple list takes each cut wire once, so $g=K=1$.
Another uses fixed groups of wires and charges a group when the cut
touches it. Groups of graph diameter $d$ touch at most $d+2$ radii
per source, and a partition has total entropy cost at most $V$.

There is a structural specialization with no estimate of (7)
required. Take single wires. If **at each tested cut the boundary
bits are conditionally independent given $U_j,z$**, subadditivity
without the bit and additivity with it give
$I(U_j;T_{jr}\mid z)\le\sum_{e\in T_{jr}} I(U_j;e\mid z)$,
where membership denotes a port in the string. Adding $U_{<j}$
as conditioning only increases the individual terms by independence
of the free bits. This proves (8) with $\alpha=g=K=1$ and constant
auxiliaries. It is enough that the summed conditional total
correlation
$$
 \mathbb E_z\sum_{j\ne i,r}
 \left(\sum_{e\in T_{jr}} H(e\mid U_j,z)-H(T_{jr}\mid U_j,z)\right)
$$
is $o(kR)$, by the same subtraction. Alternatively, if all the
cut bits at fixed $z$ are constants or functions of single free
bits, every informative boundary contains an individual informative
wire, even if it contains many duplicate copies. This last case
includes a standard program of barrel shifts on one bank followed
by pairwise ANDs and an OR tree on the promise. Controls are fixed,
the data follow selected copies and all hit values are fixed under
the one-hit law. Conditional independence is not necessary.

The assumptions have real content. For the masked join of §1,
at a cut showing $(K,C_j)$ at a free left bit, the joint
information is one and both individual informations are zero.
The probe checks this failure on six different radii using
physical equality chains on the two arms. Conditioning the
ciphertext wire on the key restores all of the bit. In long
arms one could use the key at every wire in (7) at no auxiliary
charge. This defeats the single-pad example as an obstruction
to (7), without treating arbitrary changes as local. A different
pad for each *demand* on a common observation is not allowed.
The missing assertion for a general linear join is that such
lists with $gK/\alpha=o(\log N)$, or a different simultaneous
capacity bound, always exist.

### 3.3 A simultaneous obstruction to local decoding

The information is forced even if one tries to find a single weak
surface for each source. Fix $s,i,j,D_{-j}$, where $D_{-j}$ omits
the tested owner. Minimize the **mean of the two owner-specific
informations** over all table sets containing the table at $x_j$
and contained in $A_{jR}$. The same set must serve both choices
of owner. On far pairs at radius $R$, use this minimizer and its
reverse in the double-hit argument. Disjointness holds for every
such choice, and the choices were made before drawing free bits.
Consequently the expectation of this minimum is at least
$c^2/8-o(1)$. In particular a constant fraction of ordered tests
have constant information on **every** such surface in this
two-owner sense. Minimizing separately for different owners would
not follow from the proof.

There is a more geometric consequence for a hypothetical linear
network. Measure distance between wires by steps through a common
table. For each internal wire $e$ take the patch $B_e$ of internal
bits within $l$ steps. There are $O(2^l)$ bits per patch, by
exploring a subcubic graph from the two endpoints. Charge the
patch only at cuts containing its **center**. Then for any one
choice of auxiliaries and orders as in (7),
$$
 \mathbb E_z\sum_{j\ne i,r}\sum_{e\in T_{jr}}
       I(U_j;B_e\mid A_e,U_{<j},z)\le O(2^l V).                   \tag{8a}
$$
For each $j$, a wire crosses at most one radial cut. This removes
any multiplier for the number of sources or the patch radius.

Take $l=\lfloor(1-\delta)\log\log b\rfloor$ for any fixed
$0<\delta<1$. If $V=O(N)$, the mean patch sum per test goes to
zero. Yet for a positive fraction of the tuples
$(s,i,j,D_{-j})$ the preceding minimum is bounded below by a
fixed positive constant and the patch sum averaged over both owners
is $o(1)$ at all but $o(R)$ radii. Indeed apply Markov twice,
first to the radius average over tuples, then to radii within
each surviving tuple, with thresholds tending to zero sufficiently
slowly. The exceptional tuple sets may depend on the auxiliary
scheme. This is a required form of collective decoding, even
allowing every nearby pad and every wire of a local decoder in
the same observation.

**A sufficient conditional independence test.** At fixed $z,j,r$,
order the cut wires in any way. For a wire $e$ let $P_e$ be its
earlier cut wires within $l$ steps and $Q_e$ the other earlier
cut wires. These sets may depend on this test. If $e$ is
independent of $Q_e$ given $U_j,z,P_e$ at every step, then
$$
                V=\Omega(N\log N/2^l).                           \tag{8b}
$$
In particular this gives a superlinear bound through the radii
just specified. Indeed the chain contribution satisfies
$$
 I(U_j;e\mid P_e,Q_e,z)\le I(U_j;e\mid P_e,z)
                          +I(e;Q_e\mid U_j,P_e,z).
$$
Subtract conditional entropies and use that conditioning cannot
increase entropy. The first term is at most $I(U_j;B_e\mid z)$,
hence at most its version conditioned on earlier free bits in (8a)
with trivial auxiliary, by independence. The second is zero by
hypothesis, and a total of $o(kR)$ in expectation also suffices.
This allows arbitrary private wiring and highly correlated cut
strings generated by short-range conditional dependencies. The
Markov condition concerns the **induced boundary law**, and
marginalizing a trivalent interior need not preserve it.

## 4. SAT round 4 · How many steering bits fit in reused subgraphs?

A stronger proposed shortcut was to charge each reusable connected
subgraph only once. The following address test measures the
difficulty with that rule and gives a different restriction under
which a polynomial volume gain is unconditional.

### 4.1 A cut that can express every truth table

Use $b=2^a$ blocks $X_i$ of $a$ bits. Use $b$ unit clauses to
set variables $D_z$ at indices $b+z$ to a freely chosen data
word $d$. Pin $b$ guards by unit clauses to a chosen one-hot
selection $i$. Include the $b$ guarded dictionary clauses for
the first bank of §1. No second bank or offset register is used.
On these inputs SAT is $d_{X_i}$. The length is
$N=\Theta(b\log b)$. For each fixed block, freeze the other
addresses and select that block. Outside data give **all $2^b$
Boolean functions** on its $a$ terminals.

For any one block, if all dependence on $d$ is through disjoint
pieces with respectively $p_l$ binary interface ports, the rest
of the graph fixed except for the tested address, then
$$
                              \sum_l 2^{p_l}\ge b .               \tag{9}
$$
Each piece has at most $2^{2^{p_l}}$ different support tables.
Their tuple determines the answer function by positivity. This
also allows any bound $M_l$ on its possible supports in place of
the full count, charging $\log M_l$. The pieces and interfaces
must work for all $d$ at that block. One interface with $a$
ports suffices. Select the address by $a$ binary multiplexer
trees, then select the data bit by that address. This costs
$O(ab)$ volume with all copies. The probe extracts every profile
from a common physical graph. The same lookup tree is reused for
all blocks, so the paid amount in (9) cannot be summed for free.

### 4.2 A residual treewidth theorem

Here is a concrete graph hypothesis that permits summation.
Detach equality distribution trees for raw exterior inputs,
replacing each read by its own occurrence carrying that input.
Count occurrences by their physical incidences, including the
cost of copying in the original volume. In particular $O(V)$
occurrences are available. Suppose the remaining table graph has
treewidth at most $w$. Arbitrary cycles within this condition are
allowed. More generally, for **each** tested block separately,
after detaching copies one can first replace subgraphs independent
of that block with one-port or bounded-arity support tables
(arity at most three here). Their parameters may depend on all
other exterior data. It suffices that the new graph has width
$w$ and all occurrences of the tested coordinates are accounted
for by the original reads. The graph and replacement locations
for this block must be independent of $d$ and $X_i$.

**Bound.** If $l_i$ is the number of these address occurrences,
$$
            b\le O(l_i)2^{O(w+1)},\qquad
            V\ge \Omega\left(\frac{N^2}{\log^2 N\,2^{O(w+1)}}\right). \tag{10}
$$
In particular $w=o(\log N)$ gives $V\ge N^{2-o(1)}$.
This includes arbitrary formulas with repeated reads and no
bound on their depth. A circuit DAG with shared intermediate
values need not have this width after raw copies are detached.

To prove it, take a tree decomposition (bags of at most $w+1$
table vertices, covering each graph edge, with connected bags per
vertex). Make the bag tree subcubic by duplicating bags. Assign
each table to one bag containing it. Each tree edge now separates
assigned tables with at most $3(w+1)$ graph wires crossing.
Indeed a graph edge with assignments on opposite sides must have
one endpoint in the intersection of the two adjacent bags, by
edge coverage and connectedness. Count incident ports there.
Multiple wires cause no difficulty.

Mark assigned bags of tables reading the address. At least one
is required. Keep the marked nodes and degree-three branching
nodes of their minimal connecting subtree. There are $O(l_i)$
such nodes. Make each kept node and its hanging unmarked branches
one region. Make each nonempty open connecting path with its
hanging branches another. There are $O(l_i)$ regions, each
exposing at most three tree cuts. A region containing address
occurrences has at most $3(w+1)$ of them, all at its kept node.
Its support table on the exposed wires and its address occurrences
therefore takes at most $2^{2^{O(w+1)}}$ values as $d$ varies.
Even if occurrences are tied one may tabulate them separately.
All tables together determine the answer by gluing. Comparing
with $2^b$ and summing over disjoint address blocks proves (10).

This is a subfunction-counting argument. Its proof shows more
generally which region interfaces suffice, irrespective of the
treewidth of the insides. It does not give the unrestricted
decomposition needed for a volume bound from (6).


## 5. Routing round 1 · Simultaneous action at an exact-width interface

Let $n=2^d$, $n\ge2$, and $P_s$ send input position $i$ to
$i+s\bmod n$. The problem is the predicate $[y=P_s x]$ on both
data banks and the $d$ program bits. A fixed program need only
have the graph of the specified map as its support. All routing
lower bounds here hold already at that level.

One candidate way to buy many changes cheaply is to use an
arbitrary fixed encoder, a parallel bank of local programs, then
an arbitrary fixed decoder. A parity controller can switch half
the pairs at every selector comparison. With pairs indexed by
$j$ and selector $s$ of the same binary length, swap in pair
$j$ if $j\cdot s=1$ over the binary field. All controls cost
linear volume by extending a list of parities one bit at a time,
including copies. The selector changes many partners at once but
no position has more than two possible partners.

**Exact-width obstruction.** Suppose the only data interfaces of
the middle are $n$ bits at entry and $n$ bits at exit. The
two exterior regions have fixed arbitrary supports, respectively
on the input and entry, and the exit and output. Program values
can choose arbitrary middle supports. Suppose for each program the
middle support is a Cartesian product over the same disjoint
groups of entry and exit coordinates. The program computation may
be shared, as long as after fixing the selector this product is
indeed the support. Then for all shifts one group must contain
**all $n$ entry and all $n$ exit bits**, ignoring empty groups.

Proof. At a fixed setting choose a working path for each of the
$2^n$ input words, meaning a compatible pair of intermediate
strings. No two inputs can share the entry string, by splicing
a suffix. No two can share the exit string either. Hence both
alphabets are exhausted. Any extra encoder row would splice into
one of these paths and force the wrong output, and likewise for
the decoder and middle. The three relations are bijections.
In particular the outer bijections are fixed across settings.
This argument even permits unbounded ambiguity within a region.

Write $M_s$ for the middle permutation in these coordinates.
Each nonempty group implements a bijection, by projecting the
product and using totality, uniqueness and surjectivity. It has
equal positive numbers of bits on both sides. The relative map
$M_0^{-1}M_1$ on entries is conjugate to $P_1$. It factors over
the entry groups. Its $n$th power is identity, and it has exactly
two fixed words. In each group every orbit has length dividing
$n$, hence a power of two. The number of fixed words in a group
is even because its alphabet is even and every nontrivial orbit
is even. The product of the fixed counts is two, so there is
just one group. For the controlled pairs the count at each
nontrivial setting is instead $2^{3n/4}$ when $n\ge4$.

The obstruction already uses identity and a generator. It neither
charges the size of the one large group nor handles several
interacting layers. Could the full power table of the generator
force many moving positions even with arbitrary fixed recodings?

## 6. Routing round 2 · An exact countermodel via necklaces

The answer to that last question is no. Here is a simultaneous
solution for **all** shifts in the model with free fixed recodings.
No redundant bit at either interface is needed.

The words whose period divides $2^h$ under rotation number
$2^{2^h}$. Give the two fixed words integer codes 0 and 1.
For $1\le h\le d$ give all words of exact period $2^h$ the codes
$$
                 [2^{2^{h-1}},\ 2^{2^h}).
$$
Both endpoints are multiples of $2^h$ since $2^{h-1}\ge h$.
Assign each orbit a consecutive aligned block of $2^h$ codes
and enumerate in the direction of the generator. This defines
a bijection $E$ of the $n$-bit cube. The program
$E P_s E^{-1}$ adds $s$ modulo $2^h$ to the low $h$ bits,
leaving every other bit intact. At $h=0$ nothing moves.

Use little-endian bit indices. To enable increment output bit
$j<d$, test whether some old code bit of index at least $2^j$
is one. This is exactly $h>j$. A suffix OR scan gives all
these tests in linear size. Compute the low $d$ bits of the
sum by carry propagation and select the sum or the old bit at
each position. Copy the higher bits. This has $O(n)$ physical
volume including all data, regardless of $s$. Only $d$ output
positions can move. The highest changed position depends on
the old code, so this is not a product as in §5.

The probe wires both fixed lookup permutations at $n=4$ and
the counter separately at $n=4,8$. The lookup construction
enumerates a truth table. Assigning or decoding the orbit labels
in linear volume has **not** been shown. This countermodel rules
out inferring a large programmable center just from cyclic group
order, partner diversity and invertibility, when arbitrary static
bijections are free. We next change the experiments so that even
these bijections cannot hide the action in a few local changes.

## 7. Routing round 3 · Random translations against arbitrary recodings

### 7.1 The strengthened test

Consider the linear-input predicate in P
$$
                      [y=P_s x\oplus t],\qquad t\in\{0,1\}^n .    \tag{11}
$$
Its unrestricted positive volume and that of shift differ by at
most $O(n)$ in either direction. Pin $t=0$ for one direction. In
the other, check a guessed shifted word and impose the $n$ XOR
equations. Exactly one such word works on YES, so normalization
is preserved even with ambiguous original traces. An upper
hypothesis on the **central join** need not transfer through
this construction.

Give the program arbitrary fixed bijective coordinate systems at
both banks, even for free. For independent uniform $u,s,t$ write
$$
                v=F_{s,t}(u)=B(P_s A(u)\oplus t)                 \tag{12}
$$
with $A,B$ arbitrary permutations of the $n$-bit cube. The central
network has terminals for $u,s,t,v$ and arbitrary internal tables.
It need only realize this graph in support. The width argument
in §5 also obtains this form from static relations with exactly
$n$ interface bits on each side. There is no product requirement.

For a coded input position $i$ define
$$
        a_i(u)=A(u)+A(u+e_i),\qquad
        L=\{a:P_{n/2}a=a\}.
$$
Here and below addition of bit vectors is XOR. Call the derivative
high when $a_i(u)\notin L$. For **any fixed** near sets $J_i$
of output positions, $|J_i|\le p$, we have
$$
\begin{aligned}
  \sum_i\Pr_u[a_i(u)\notin L]&\ge n/2,\\
  \Pr_{s,t}\big[\operatorname{supp}(F_{s,t}(u)+F_{s,t}(u+e_i))
                       \subseteq J_i\big]&\le 2p/n
                       \quad\text{for each high }(u,i).           \tag{13}
\end{aligned}
$$
Thus even a completely recoded input flip must frequently have
a remote effect. This counts actual partners under a common
action, without assuming that an encoded output is itself any
particular input bit.

### 7.2 Proof of the all-shifts estimate

For a deterministic label $G$ of uniform independent bits $U$,
$$
 H(G)=\sum_i I(U_i;G\mid U_{<i})
 \le \sum_i I(U_i;G\mid U_{\ne i})
 =\sum_i\Pr[G(U)\ne G(U+e_i)] .                                   \tag{14}
$$
The inequality adds independent conditioning coordinates. The last
equality follows by inspecting each remaining binary fiber.
Use $G(u)=A(u)+L$, a uniform coset with $n/2$ bits of entropy.
This proves the first line of (13).

For the second, represent $\mathbb F_2^n$ by
$\mathbb F_2[z]/((1+z)^n)$ using consecutive coefficients.
Indeed $z^n-1=(1+z)^n$ for powers of two, and rotation multiplies
by $z$. A high $a$ is not divisible by $(1+z)^{n/2}$, because
multiplying by that power tests the half-turn difference.
Consequently
$$
                         a,za,\ldots,z^{n/2-1}a
$$
are independent. Otherwise multiplying $a$ by a nonzero polynomial
of degree below $n/2$ would give divisibility by $(1+z)^n$.
The next half of the orbit is independent too, by rotation.

For either half, extend its directions to a basis and take a uniform
word $Y$ in those coordinates. Apply (14) to $G(Y)=B(Y)_{\bar J_i}$.
This label has entropy $n-|J_i|$. Over the whole basis at most
$|J_i|$ is available for the sum of probabilities of *no* label
change. In particular this is true on the selected half. Sum over
both halves. Conditional on any fixed $u,i,s$, the mask makes
$P_s A(u)+t$ uniform. The other endpoint has exactly the orbit
direction $P_s a_i(u)$. Division by $n$ proves (13). Independence
between different shifts' output events was never needed.

**Plain cyclic variant.** Drop $t$. Suppose for each $i$ the
high derivative takes values in a list of at most $D$ vectors
outside exceptional inputs of average probability $\epsilon$
over $i$. For each listed vector upper bound the bad event by
dropping the test that the derivative equals that vector.
For fixed $s$, $P_s A(u)$ is uniform before that test. The
same basis calculation and a union bound now show
$$
 \frac{1}{n}\sum_i\Pr_{u,s}
 [\,a_i(u)\notin L,\ \text{change confined to }J_i\,]
                      \le \epsilon+2pD/n .                        \tag{15}
$$
A fixed affine $A$ has $D=1,\epsilon=0$. There is no restriction
on $B$. Applying (13) literally conditional on $u$ with the
mask absent would be incorrect. In the finite necklace test
at eight bits the close fraction among high edges for
$J_i=\{i\}$ is $233/280$ without masks and $1551/71680$
with masks.

### 7.3 From remote effects to a sparse resampling bound

Let $1\le m\le n/4096$. Select a uniform $m$-subset $I$ of
coded input positions independently of $(u,s,t)$. Allow arbitrary
common advice $Z$ with
$H(Z\mid I,s,t,u_{\bar I})\le m/16$. This even allows the advice
to know the subset. Sample $u'$ independently from the same
conditional law as $u$ given $I,s,t,u_{\bar I},Z$. Compare **any**
two accepting traces for these two words at this program, with
legal exterior values included. Let $M$ be the expected number
of differing wires. Set
$$
                  r=\left\lfloor\tfrac12\log(n/(128m))\right\rfloor .
$$
Then
$$
                              M\ge mr/64 .                        \tag{16}
$$
The same bound holds for plain shifts if
$\epsilon+2^{r+2}D/n\le1/16$. One can also lower $r$ to any
positive integer satisfying this inequality and $4^r\le n/(128m)$.

Proof. Use the output leaves within distance less than $r$
of each input as $J_i$, so $p\le2^{r+1}$. By (13) at least
$(1/2-1/16)m$ in expectation among the selected inputs have
a high derivative and an output of the single flip outside
that ball. Here $2^{r+2}/n\le1/16$ by the range of $m,n$.
Equation (15) gives the variant. Discard positions having another
selected input within distance $2r$ of them. The expected cost
is at most
$$
                 m\,2^{2r+1}(m-1)/(n-1)\le m/64 .
$$
These estimates concern the original sample, irrespective of
correlations with the advice.

The conditional entropy of the selected bits is at least $15m/16$
on average. Marginals with probability outside $[1/16,15/16]$
have entropy below $1/2$, since $16^{16}<2^8 15^{15}$.
Subadditivity therefore discards at most $m/8$ more positions
in expectation. At least $m/4$ remain in expectation. For each,
even given the original word, a fresh conditional draw changes
that bit with probability at least $1/16$.

Consider the connected component of changed wires at such a changed
input. If it contains another changed input then it already reaches
distance $r$. Otherwise exchange just that component. All table
rows remain legal, all controls remain fixed, and the new input is
exactly the single flip of the **original** word. Functionality
forces an output change outside the ball. Hence in either case
there is a simple changed path of length at least $r$ from this
leaf. Different surviving leaves have disjoint first $r$ edges,
by their distance. This proves (16) without linearity or even a
consistent choice of traces across experiments.

### 7.4 A volume consequence and its limit

If some selection of traces, advice and coupled extensions in this
experiment has $M\le KmV/n$, then $V\ge nr/(64K)$. In particular
$m\le n^{1-\delta}$ and bounded $K$ give $\Omega_\delta(n\log n)$
with the mask, or without it at $D=1,\epsilon=0$. One may use
a smaller logarithmic $r$ also for $D\le n^{1-\gamma}$ with
fixed $\gamma>0$ and $\epsilon<1/16$ bounded away from $1/16$.

For example, in a deterministic trace map suppose each wire value
has a certificate of data coordinates at each word given the
selector, mask and common advice, with total expected certificate
size $KV$. Use certificates chosen independently of $I$ (and
advice without $I$ in this example). If none of a wire's
certificate positions is selected, its value agrees. A union
bound gives the required upper price. This permits arbitrary
nonlinear tables. At $m=1$ without advice the upper condition
also follows from average total data influence at most $K$
per wire, or the analogous expected change cost under paired
trace couplings.

The proof uses the sparse experiment of Seam 31B §1 with a new
remote-effect argument. In particular, the two-bank matchings
with parity controls cannot reproduce (13) at full diversity
by reusing two partners. Nor can the cheap orbit counter realize
the whole masked action between arbitrary fixed bijections with
a low change price. The conclusion for arbitrary central joins
is (16). Dense coding can make a small graph change many wires,
and an upper bound on this price has not been proved in general.


## 8. Routing round 4 · Whole neighborhoods at all shifts

Can one avoid the upper price on trace changes altogether on the
original shift graph? The following obstruction uses a different
statistic. Use **uncoded** exterior data $X$ uniform and independent
of uniform $s$. Choose any distribution on legal extensions given
the data and selector. Give all observers a common variable $A$
with $H(A\mid s)\le(1-\epsilon)n$, for fixed $\epsilon>0$.
It may include internal coins and depend on all the data. Fix
an order of the data coordinates at each $s$ independent of $X,A$.
Put $C_i=(s,A,X_{<i})$.

Use the same internal cut $T_{ir}$ around each input, now through
$R=\lfloor(\log n)/2\rfloor$. Whenever the mate is outside, its
value $X_i$ is determined by $T_{ir}$ at that setting. Otherwise
splice two compatible traces disagreeing at $i$ to violate the
permutation. At each radius at most $2^{r+1}$ mates are inside
on average over settings, by the full partner set. Hence
$$
     \sum_{i,r} I(X_i;T_{ir}\mid C_i)
                  \ge R\epsilon n-\sum_{r=1}^R 2^{r+1}.           \tag{17}
$$
Indeed the sum of the starting conditional entropies is
$H(X\mid s,A)\ge\epsilon n$. In this equation and the following
sum, membership of a wire in a cut is determined geometrically.
If an order depends on $s$ evaluate its chain at fixed $s$ first.

For the full radius-$l$ patches of §3.3 we have
$$
       \sum_{i,r}\sum_{e\in T_{ir}} I(X_i;B_e\mid C_i)
                           \le O(2^l V) .                        \tag{18}
$$
Again a single center occurs at most once at a given source, and
the chain charges each patch at most its entropy. Equations
(17)–(18) give a lower bound of $\Omega_\epsilon(n\log n/2^l)$
if conditional on $C_i,X_i$ the boundary bits admit an ordering
with the local conditional independence of §3.3. The same proof
works with a total error $o(n\log n)$ measured by
$\sum I(e;Q_e\mid C_i,X_i,P_e)$ over all these steps. In fact, for
every such choice of orders and advice, that error must be at least
the right side of (17) minus the patch budget in (18). Take
$2^l=o(\log n)$ for a superlinear result. No individual table
support or number of changes is restricted. The hypotheses concern
dependencies **in marginals**, including after information has
traveled through arbitrary cycles.

An analogous shared variable can be used in (8b). Condition
on $Z,A,U_{<j}$ instead of $z$ in the cut expansion. The sum
of cut informations decreases from (6) by at most $R H(A\mid Z)$,
since $I(U_j;A,U_{<j}\mid Z)=I(U_j;A\mid Z,U_{<j})$ and these
terms sum to at most $H(A\mid Z)$. Thus $o(k)$ bits of common
advice are harmless there even if they destroy product structure
after conditioning. The two-hit proof itself is performed first
without this advice.

**Hostile test.** Encode each source temporarily as $X_i\oplus K$
on an arm, with a common fair hidden $K$ also entering the arm.
Undo it, then apply an ordinary cyclic barrel shifter by separately
gating the two alternatives at each switch. At a cut through the
two arms the joint signal is perfect. When the wires are far
apart each small patch on the arms is independent of $X_i$.
Conditional on $X_i$ the two shares are perfectly dependent.
The probe tests this across every four-bit shift. Revealing the
single $K$ makes the signal available from one arm at each tested
cut. The key costs one bit of advice. There is no proof of good
advice for arbitrary codes. The parity-controlled pairs of §5 also lack the
geometric premise of (17), since almost every mate can be placed
nearby for every program.

## 9. Reproduction and audit boundary

Run at the worktree root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_33b_manifold_starvation_sat_and_allshifts_routing/probe_seam33b.py)
~~~

The solver checks incidences and arities, filters rows against
assigned ports, propagates forced bits and branches on every
remaining free bit. The samples below use integer and rational
arithmetic. A graph output is left free in the solve, so a wrong
output would be detected as well as an incorrect total weight.
The size-only counter tests above eight bits just wire and
count the graph. All finite claims are separate from the
asymptotic proofs.

* **S1.** With two blocks and two offsets (larger than the
  asymptotic offset prescription at this tiny size), exhaustive
  clause solving gives 162 NO and 350 YES instances over both
  programs. The fixed-program join receives the appropriately
  reindexed right bank. The three-pair matrix has 60 zero and
  724 one rectangles with both dimensions at least two.
* **S2.** Four pairs give 215 live adaptive labels. Across 48
  ordered owner experiments the total paid mass is 24, bad mass
  $17/4$ and sum of the two variation distances $79/4$. The
  probe checks exact products, disjoint charged sets and the
  squared Cauchy inequality.
* **S3.** At two radii the priority join pays exactly once per
  double test. Direct exchange constructs a third legal assignment
  from two parents. The masked join pays zero on six radii and
  has zero individual variation there despite perfect joint
  variation for the free left bit. Radius-one wire neighborhoods
  and larger neighborhoods are compared on a two-share cut.
* **S4.** The 193-volume multiplexer and the signed formulas agree
  on all four blocks, four addresses and sixteen tables. Each
  block attains the full sixteen profiles.
* **R1–R2.** The eight-input controlled pairs have 256, 64, 64,
  64 fixed words. All relative permutations of widths one through
  three with fourth power identity are enumerated. The four-bit
  lookup-counter-lookup graph costs 2,650. The counters alone
  cost 126 and 230 at four and eight bits.
* **R3.** Both half-orbit ranks and singleton near-set counts are
  checked for every high vector at four and eight bits. Two wired
  four-bit graphs test all 1,024 input/program/mask combinations
  apiece. In the nonlinear recoding implementation all 6,144
  ordered starting-word and two-bit flip comparisons connect both
  changed inputs. In the separately gated ordinary implementation
  all 6,144 split. Exchanging the component in the latter produces
  exactly the separately solved single-flip trace. These small
  parity-fiber checks exercise the two path cases, outside the
  asymptotic range for the constants of (16).
* **R4.** The common-pad shift graph has volume 413, two extensions
  of weight $1/2$ on each legal exterior input, and 48 checked
  boundary experiments covering all four shifts.

The unsolved steps are simultaneous capacity bounds for joint
information under arbitrary mixing, or control of the resampling
price without a sparsity hypothesis. An exponential count of
traces, or a large count of changed selector settings, solves
neither of these problems on its own.
