# Seam 54F · Pricing projected rows and detecting conflicts on a mask fiber

Stage 1 on `927fa83`. [Standalone replay](probe_seam54f.py) ·
[53F](../seam_53f_cross_cut_mask_charging_and_universal_comp_past_half_k/SEAM_REPORT.md) ·
[52F](../seam_52f_true_lf_multiplier_and_non_subadditive_b2_formulas/SEAM_REPORT.md).

## Conclusions and scope

Write $N=2^k$, use binary logs, and count variable occurrences in trees.
The same table $g$ is applied to every row. In the explicit formula
bounds $B$ counts removed payload leaves per distinct fixed mask,
including all its disjoint copies. Here are the gains and their
hypotheses.

* **Universal composition.** For a uniform random Boolean table, with
  probability $1-o(1)$ simultaneously in all $m\ge1$, one can make
  every observation of at most $(1/2-\epsilon)k$ bits of one row
  **exactly independent of its label**, for any fixed $\epsilon>0$.
  This changes the hard distribution. In particular at the size-$N$
  cut, protocols with only such local reads satisfy
  $\log T\ge m+k-\log 48$ for raw leaves $T$. Repeated shapes can
  allow even $k-O(\log k)$ observed bits. Loop 3 gives a mixed bound.
  For instance at its specified cut, allow $2^{k/3}$ completely
  observed rows per piece, any number read in at most $k/10$ bits,
  and $2^{k/3}$ more read in at most $k/2$ bits, rounding down.
  The gain is $2k/3-O(\sqrt k)$ for every $m$. The hypotheses are
  local to the cut in the protocol tree. They are **not automatic**.
* **Explicit $B_2$ selector of 53F.** A random test using $O(kd^2)$
  payloads lists a conflict position for each fixed opposite pair
  of short certificates with probability at least $8^{-d}/(16d)$. It needs certificates only at points on the chosen
  fiber. There is no covering array or exponential query tree.
  For $1\le d\le k/8$ the new product bound, below the size cap $L\le N^{2+1/32}$
  and with the cuts of Loops 5–6, is
  $T_0T_P=\Omega(N^3B/(k^2 d^3))$. This recovers at least the rate of
  53F (3) through $d\le\sqrt k$ on the new cuts. With certificates on
  the whole cube it is $\Omega(N^3B/(k^2 d))$, moving the sufficient
  threshold from $B=\omega(Nkd)$ to $B=\omega(Nd)$.
* **Few-copy dense masks.** Count the remaining maximal payload-only
  subtrees after freezing, say $I$ of them, irrespective of their
  internal sizes. With $B=\Theta(N)$ the weighted cut beats
  $n^2/\log n$ by an unbounded factor for $d\log k=o(k)$ and
  $I=o(Nk/d)$ under whole-cube certificates. For fiber-only
  certificates replace the second condition by $I=o(Nk/d^3)$.
  This includes $I=O(N)$ and constant $d$ in either case, with
  unrestricted overlap. There is also a joint freezing rule for
  masks depending on the live address.

The unrestricted all-$m$ surplus above $k/2$ and the unrestricted
explicit formula record both remain open here. Loop 1 rules out
two ways of extending the old argument. It supplies no cheap
protocol. The new formula results concern the residual computation
on the indicated partitions. Changing the partition can change its
certificate complexity. No priority claim.

## Loop 1 · A one-bit counterexample and a full-row barrier

Use independent rows uniform on the $N$ words as reference.
For balanced $g$ in sign notation and $w$ specified positions $S$,
the density on their observed values under label $c$ is
$1+c\bar g_S$, where $\bar g_S=\mathbb E[g\mid X_S]$. Two distinct
entries of a uniformly balanced table have covariance $-1/(N-1)$
by the zero sum. Thus at any observed value
$$
                 \mathbb E_g\bar g_S^2=(2^w-1)/(N-1).             \tag{1}
$$
For a fixed table, the two-replica overlap with another table $f$
is $\mathbb E[\bar g_S\bar f_S]$. Neither formula justifies multiplying
the **deficiency** term of 53F (9) by $2^{w-k}$.

Indeed split the domain in two by one bit. Impose mean $a$ on one
half and $-a$ on the other. Take $0<a\le1/2$ on the attainable grid.
The log inverse density in the unconstrained cube is
$R=\Theta(Na^2)+O(\log N)$. For the two binomial coefficients use
$2^{nH_2(u)}/(n+1)\le\binom n{nu}\le2^{nH_2(u)}$ (the mode mass
under bias $u$), then Taylor's theorem at $1/2$. The projected law
is the same for every family member. At constant labels the second
moment of the projected mixture on $r$ rows is **exactly**
$(1+a^2)^r$. Even for $a$ of order $N^{-1/4}$ one pays order
$rR/N$ in the log. A small average variance for random tables does
not control an adversarial subfamily.

For full rows, prescribe $b$ entries, equally split, and balance the
rest uniformly. Deficiency lies in $[b,b+\log(N+1)]$. The expected
normalized inner product of two family members is $b/N$. The
second moment at all positive labels is at least $(1+b/N)^r$ by
convexity. Put $s=\lfloor N^v\rfloor$, $1/2<v<1$, $b$ the nearest
even integer to $s$ and $r=\lfloor s/k\rfloor$. The log moment is
$\Omega(N^{2v-1}/k)$. This already fails at a deficiency smaller
than the $O(ks)$ template budget. Larger moments cannot shrink the
$L_2$ norm. In the old LP for surplus, piece and deficiency
exponents $(z,v,u)$, prices $(1,1/2,1/2)$ on
$z-v\le0,\ v-u\le0,\ u+v\le1$ give $z\le1/2$, tight at all halves.

**Can a sharper analysis just discard the exceptional families?**
For an arbitrary partition into $\ell$ cells let
$K=\sum_j\max_z\Pr_z(E_j)$ as in 53F. A single, table-independent
partition of $r$ full rows can have $K=(1-o(1))\ell$ for **every**
balanced table, with $\ell=2^{\lfloor\log s\rfloor}$. To send one
bit of the cell name, use two blocks of $t=\lfloor r/(2k)\rfloor$
rows. Use all positive labels in the first, all positive or all
negative in the second. Decode positive by a cross-block equality.
Opposite fibers never collide. For equal fibers the $t^2$ indicators
are pairwise independent, including pairs sharing one endpoint,
with mean $2/N$. The chance of no match is at most $N/(2t^2)$ by
the variance bound. Use disjoint blocks for all name bits. The
total error is at most $kN/(2t^2)=o(1)$. Maximizing separately on
each cell proves the claim.

Thus an argument using only row count, cell count and the number
of possible partitions, with no use of the computational cost of
a partition, has a sharp exponent wall. This decoder has unrestricted
postprocessing of the $kr$ bits. Evaluating all its comparisons as
a formula could cost much more than $s$. A bound using the internal
formula structure is still possible.


## Loop 2 · Make an entire family of row projections invisible

Work on the full cube with a uniform **unrestricted** random sign
table. For a family of allowed position sets let $\mathcal D$ be
the union of their power sets, including the empty character.
Let $\Pi$ project onto the corresponding Walsh characters
$\chi_U(x)=(-1)^{\sum_{j\in U}x_j}$, orthonormal for uniform measure.
Put $D=|\mathcal D|$, $h=\Pi g$, $\delta=\mathbb E h^2$.
Each row of the projection matrix has squared Euclidean norm $D/N$
by idempotence and its constant diagonal. For a fixed family
$$
           \Pr[|h(x)|\ge a]\le 2\exp(-Na^2/(2D)).               \tag{2}
$$
This follows by multiplying the moment generating functions of
independent signs and using $\cosh y\le e^{y^2/2}$.

Whenever $\|h\|_\infty<1$, use these densities relative to uniform
on a single row, with $c\in\{-1,+1\}$,
$$
       \nu=\frac{1-gh}{1-\delta},\qquad
       \nu_c=(1+cg)\nu=\nu+c\,\frac{g-h}{1-\delta}.              \tag{3}
$$
They are nonnegative, $\nu_c$ lives on the correct fiber and all
have mean one by orthogonality including the constant. The marginal
of $\nu_c$ on every allowed set is **exactly** that of $\nu$ because
every function of those bits belongs to the projection space.
This addresses the one-bit attack by changing the sampling law.
Merely replacing $g$ by $g-h$ in $1+cg$ can give negative weights.
Already with $h$ the positive mean of a nonconstant table, at
$g=-1$ and $c=+1$ this gives $-h$.

For all sets of size at most $t=\lfloor(1/2-\epsilon)k\rfloor$,
$D=\sum_{i\le t}\binom ki\le2^{kH_2(t/k)}$ by the binomial theorem.
Equation (2) and a union over words suffice. Alternatively allow
each row its **own** dictionary of at most $a$ sets of size at most
$w$, even selected after seeing $g$. There are at most $2^{ka}$
padded dictionaries for nonempty families, $D\le a2^w$. For example
$2a2^w(ka+k+3)\le N/2$ suffices for simultaneous success with
probability $1-o(1)$ by (2) at threshold one. A row uses one
dictionary across the entire cut. No independence between its
different projections is asserted. A full read makes $h=g$ and the
construction fails, as it must for disjoint fibers.

**Conversion to leaves.** Recall the universal game of 53F. Either
give a differing raw input bit, or reject if the two $m$-bit label
vectors agree. Convert each nonempty raw rectangle to its literal
true on Alice's side, each reject rectangle to the positive payload
variable for its common name, Alice splits to OR and Bob splits to
AND. The formula on that rectangle is at least the named variable
on Alice's side and at most the named variable on Bob's, by induction
for every payload. At the root it equals $P_{g^m(X)}$. Its address
cost is the number of surviving raw leaves. Prune empty branches
first. The protocol depth is at least the log of this count.

Use the connected cut of 53F Loop 3 at address budget $s$, with
the whole tree as the cut when $T\le s$. Otherwise there are at
most $12T/s$ pieces with at most two downward holes each. The read
set in a row is the union of bit positions at leaves **within**
that piece. At fixed $X$ tie the requested bit and split other
payload copies by piece. Monotonicity sandwiches the output between
the two genuine assignments setting all other bits to zero and one.
Thus it still equals the requested bit. At a deepest piece with
disjoint possible output sets for the two bit values, each child
admits a common value. Fill its holes with these values, feasible
together by disjoint subtrees. The clipped function is a signed
projection onto the requested coordinate, for all other local bits.

Draw a uniform name, then independent rows according to (3) for
its labels. Under the dictionary hypothesis each fixed clipping
sees a common distribution across names. At most one coordinate
can be a signed projection for any fixed observation. Its hit
probability is therefore at most $2^{-m}$. The whole tree cannot
qualify at $T\le s$. Summing over at most four fillings gives
$$
                           T\ge 2^m s/48.                       \tag{4}
$$
Take $s=N$ for the first conclusion. This conditional statement
excludes small trees whose *whole* read set qualifies. For small
$m$, the old small-$m$ result also applies without any read condition.

## Loop 3 · Mixed full and partial reads on the same input distribution

**Attack.** Use (3) separately for each piece, including its own
choice of full rows. Then the hits need not cover a single
distribution. Instead use the same $h$ for the degree cutoff $t$
on **every row**, and change measure only when pricing a hit.

Set $p=\lfloor\sqrt k\rfloor$, $J=2^p-p-1$. Fix a full-row
allowance $H\ge1$ and take
$$
 A=JH,\qquad R=\lfloor N/A\rfloor,\qquad
 s=\lfloor R/(256k)\rfloor,\quad q=\lceil\log(4s+1)\rceil,\quad
 \ell=2^q.
$$
Require $A^2\le N$ and $576p^2H^2 k\le N$. Each piece at this
cut may designate up to $H$ rows as full. Outside these, read any
number with $w_i\le t$. Write $M$ for the remaining rows outside
the designated full set with $w_i>t$, and require
$$
          1024p^2 k\left(HD+\sum_{i\in M}2^{w_i}\right)\le N .          \tag{5}
$$
Here $w_i$ counts distinct positions. One can designate a partial
row as full as well. For sufficiently large $k$ and $m\ge k$,
simultaneously with high probability,
$$
               T\ge\frac{2^m s}{48(256\ell^2)^{1/p}}.           \tag{6}
$$

**First price only the full rows.** For a piece with at most $s$
address leaves, the $2T'-1$ nodes of its contracted address tree
for actual cost $T'>0$ each have a unary map above them with two
endpoint functions of $P$. Hence every payload output factors
through at most $4T'-2$ bits. If $a$ different literal indices
are realized as functions of $P$, their joint range has size $2^a$
by independent payload bits. Thus $a\le4T'-2$, with at most one for
$T'=0$. Use the all-zero test and $q$ tests encoding distinct indices
by columns, XORing the zero answer into each. Each literal event
lies in a separate cell. Spurious hits are harmless. After fixing
all non-full rows to any words, the tests still give disjoint cells
on the full rows, possibly empty. Constants can be simplified.
Rename observed rows by first appearance. Prefix coding fewer than
$2s$ nodes with $\lceil\log(2sk+16)\rceil$ bits per gate or signed
leaf and $2(q+1)$ endpoint bits per node, plus the constant case,
costs at most $64ks$ bits as in 53F. This already counts all such
restrictions, even when tests or fixed words are chosen using $g$.

For clarity, we need the moment on the full cube without exact
balance. Put $\mu=\mathbb E_xg(x)$ and keep only tables with
$|\mu|\le4\sqrt{k/N}$, losing $o(1)$ by (2). For the reference
experiment on the full rows use the normalized uniform fiber law
$\lambda_c=(1+cg)/(1+c\mu)$. In a family of at least $2^{N-R}$
kept tables mix the products of these laws with arbitrary labels
depending on the table. Its density $Z$ on at most $H$ rows obeys
$$
      \mathbb E Z^p\le
      2\exp(12pH\sqrt{k/N}+A^2/(2N)+2RA/N)<64.                 \tag{7}
$$
Indeed normalizing the replicas costs at most
$\exp(8pH\sqrt{k/N})$ using $-\ln(1-x)\le2x$ for $x\le1/2$.
Expand the remaining nonnegative row factors. Singleton terms
cost at most $\exp(4pH\sqrt{k/N})$. For the other subsets of
replicas use $V_I=N^{-1}\sum_x\prod_{j\in I}g_j(x)$ and bound the
remaining exponential by the average of $e^{A|V_I|}$ over the $J$
sets by convexity. Conditional on all but two replicas, apply
$e^{|u|}\le e^u+e^{-u}$ and the two-table inequality proved in
52F (4) for fixed sign flips $v_x$ and arbitrary such families,
$$
  \mathbb E_{g,f}\exp\left(\frac{A}{N}\sum_x v_xg(x)f(x)\right)
    \le \exp(A^2/(2N)+2RA/N).
$$
Here $g,f$ are independent members and the flips include the
product of the other replicas in the subset. This yields
(7) with no conditioning on labels. The exponent is at most three.

For each cell separately maximize its conditional probability for
each table. Hölder with (7) on the cell and then on the disjoint
cell masses bounds the family average of $K$ by $(64\ell)^{1/p}$.
There are consequently fewer than $2^{N-R}$ kept tables violating
this for each partition. Union over templates costs at most
$2^{64ks-R}$ in probability. This estimate is uniform even over
placements of the full rows because unused labels integrate out.

**Now price the rest.** Simultaneously by (2), $\|h\|_\infty\le
4\sqrt{kD/N}$ and $\|\mathbb E[g-h\mid X_S]\|_\infty\le
4\sqrt{k2^{|S|}/N}$ for every $S$. The latter projection keeps
only characters supported on $S$ and absent from $h$. There are
at most $3^k$ pairs of a set and its observed value. Use as
reference the above $\lambda_c$ on full rows and $\nu$ on all
others, observing only the relevant bits. For full rows the density
ratio on the fiber is $(1-gh)(1+c\mu)/(1-\delta)$, differing from
one by at most $16\sqrt{kD/N}$ since $|\mu|\le\|h\|_\infty\le1/4$.
For partial rows the ratio differs from one by at most
$8\sqrt{k2^{w_i}/N}$ by (3), and by zero at $w_i\le t$.
Each deviation is centered under its reference law. If bounded by
$u$ in absolute value then $\mathbb E(1+Y)^p\le\mathbb E e^{pY}
\le e^{p^2u^2/2}$ by convexity between $\pm u$. Multiplying over
rows gives a ratio moment below two by (5).

Under the reference, fix all non-full observations first. Their
law is common across labels, so the sum of the cell maxima is still
at most $(64\ell)^{1/p}$ after averaging. Hölder for the change of
measure and then across cells gives a bound
$2^{1/p}\ell^{1/p}(64\ell)^{(1-1/p)/p}\le(256\ell^2)^{1/p}$
on that sum for the actual law. Divide by $2^m$ and repeat (4).
The cell bound is $2^{O(\sqrt k)}<2^m$ here, so
the whole-tree case is excluded as well.

With $H=2^{\beta k+o(k)}$ for fixed $0\le\beta<1/2$, this gives
$(1-\beta)k-O(\sqrt k)$ surplus when $H\le2^{\beta k+O(\sqrt k)}$
and (5) holds. If $D=N^{\rho+o(1)}$, use slack in $\beta+\rho<1$.
The LP rows $z\le v\le u\le1-\beta$ have unit prices, with feasibility
also requiring $2\beta\le1$ and $\rho+\beta\le1$ in exponents.
The example in the introduction has $H_2(1/10)<1/2$ and medium sum
at most $N^{5/6}$. The replay checks **509** and **888** surplus
bits from (6) at $(k,t,\log H)=(900,90,300),(1600,160,600)$ with
that medium budget, and rejects the next integers. For $m<k$
intersect with the unrestricted small-$m$ event of 53F. All tail
bounds allow a union over the at most $k+1$ degree cutoffs and
$H\le\sqrt N$, with no union over $m$.

At $s\simeq N^{0.6}$, one bit on each of $s$ rows disappears by
Loop 2. Reading $0.6k$ bits on $s/(0.6k)$ rows would cost order
$N^{1.2}/k$ inside the sum in (5) if all priced as medium.
For a uniform width $\alpha k$ there the simple exponent LP is
$z\le v\le1-\alpha$ with both prices one. Full reads on $s/k$
rows also exceed the allowable $H$. Neither extrapolation gives
the suggested unrestricted $1-\alpha/2$ rate.


## Loop 4 · Detect conflicts using randomized payload tests

Return to the explicit selector. There are $N$ payload bits. A
certificate at $P$ fixes positions to their actual bits and forces
the value under **all** completions. We only require such certificates
at points of a given fiber $F$. Consider one clipped Boolean function
$f$ of the payload, for fixed address and hole filling.

**Attack.** Retain only bits sensitive at some point of $F$.
Three-bit majority on $\{000,111\}$ has no such bits but is not
constant there. Conversely searching all edges of the cube may
charge arbitrary behavior away from the fiber. We instead need a
set meeting the conflicting positions of every pair of opposite
certificates. At a point of $F$, retaining only the positions in
this set from its certificate still forces its answer **on $F$**.
An opposite point would have its own conflicting certificate.

Use $1\le h\le d$ as a conflict parameter, unrelated to the projection
in Loop 2. Suppose certificates of size at most $d$ are available
on $F$. For every opposite pair used there, require that its conflict
set contain the conflict set of some opposite pair of size-$\le d$
certificates with at most $h$ conflicting positions. The latter
certificates may be anywhere. Two useful cases are automatic.

* Take $h=d$ for fiber-only certificates, using the pair itself.
* Take $h=1$ for whole-cube certificates. Complete the two assignments
  to points differing only on the conflicting positions. Along the
  single-bit walk between them some edge changes the answer. Its
  endpoint certificates conflict just on that edge coordinate.

**Detector.** A random seed specifies $q=8192 h^2(4k+1)$ test
payloads and a decoder of the $q$ output bits returning at most
$1024h^2$ positions. The same seed can be used for any $f$. For
each position let $p_j(f)$ be its probability of being returned.
Define
$$
        S_f=\{j:p_j(f)\ge 8^{-d}/(16h^2)\}.
$$
Then $|S_f|\le16384h^4 8^d$, and $S_f$ meets every required conflict
set. This exponential factor is only in an auxiliary list for
packing. It does not divide the cut budget or multiply the final
certificate length.

Independently for each coordinate, freeze to each bit with
probability $3/8$ each, or make live in either orientation with
probability $1/8$ each. Consider two opposite certificates ordered
by output zero then one, conflicting on $J$, $1\le j_0=|J|\le h$.
With probability at least
$$
             (3/8)^{2d-2j_0}(1/8)^{j_0}\ge 8^{-d}              \tag{8}
$$
all nonconflicting prescribed bits are frozen as required and
all conflicts are live with orientations from the first to the
second. Fix this event, leaving outsiders random.

For each test independently draw $t$ on $(0,1)$ with density
$1/(\pi\sqrt{t(1-t)})$, and draw independent Bernoulli-$t$ bits
$B_j$ for the live coordinates. Apply their orientations to get
the test payload. With the initial freezing and orientations fixed,
let
$$
       Y_j=\frac{B_j-t}{\sqrt{t(1-t)}},\qquad
       u_j=\mathbb E_{\rm test} f(P)Y_j
$$
on live positions. These $Y_j$ are orthonormal by conditioning on
$t$, so $\sum_j u_j^2\le1$ and each observation $f(P)Y_j$ has
variance at most one.

The point of the orientations is that on averaging the remaining
seed choices outside the two certificates, the outsider bits in a
single test are independent fair bits for every $t$. Let $G(t)$ be
the resulting mean of $f$, varying only the Bernoulli parameters
on $J$. It is a polynomial with $G(0)=0,\ G(1)=1$. Differentiating
its finite product law gives
$$
       \mathbb E_{\rm outside}\sum_{j\in J}u_j
       =\frac1\pi\int_0^1G'(t)\,dt=1/\pi .                    \tag{9}
$$
In detail, the derivative in one parameter is the difference of
the means with that bit one and zero. Multiplying by
$\sqrt{t(1-t)}$ gives the expected score, cancelling the test
density's singular factor. No monotonicity of $f$ is needed.
Without averaging orientations first, varying all the other live
bits as well could introduce unrelated derivatives.

The sum is at most $h$ and is at most $1/8$ if no conflict score
reaches $1/(8h)$. Thus with conditional probability at least
$1/(8h)$ some conflict has that score. Estimate each score by the
median of $4k+1$ block means of $8192h^2$ independent tests. The
probability of error above $1/(32h)$ per block is at most $1/8$
by Chebyshev. A union over majority subsets and positions gives
failure at most $N 2^{-(4k+1)/2}<1/2$. Return scores estimated
at least $1/(16h)$, truncating in index order to $1024h^2$.
When accurate, every returned true score is at least $1/(32h)$
and Bessel's inequality prevents truncation. By (8) some conflict
is returned with probability at least $8^{-d}/(16h)$, so at least
one of its at most $h$ positions belongs to $S_f$. The size bound
follows from summing return probabilities. This finishes the
detector proof. It uses neither an adaptive query tree nor an
assumption about values at uncertified points.

The replay integrates the derivative exactly on every Boolean
cube of dimension at most three with the specified endpoints.
A difference with $i$ ones among the other $j_0-1$ bits has
integral $1/(j_0\binom{j_0-1}i)$ by integrating its Bernstein
monomial. It also checks all 10,118 ordered zero-to-one pairs of
monochromatic partial assignments in three dimensions.

## Loop 5 · Buy larger pieces with the allowed leakage

Use the same explicit function as in 53F. Its inputs are $g,P$
of length $N$ each and $k^2$ separate width-$w$ parity blocks,
$w=\lfloor N/k^2\rfloor$. Arrange their parities into $k$ words
$X$. Output $P_c$ for $c=g^k(X)$, so $n=2N+k^2w=\Theta(N)$.
Write $L,T_0,T_P$ for total, address-block and payload leaves.
Use a good balanced table on input as proved below. In each
parity leave one bit live and set others to zero, minimizing
live address count $T\le T_0/w$ by averaging.

Choose disjoint payload-only subtrees and condition on their
joint outputs on a largest fiber $F$, with $|F|=2^{N-R}$. Replace
the chosen subtrees by constants there. Loop 6 gives a variant
with address-dependent masks. Write $I$ for the number of remaining
maximal address-free subtrees depending on $P$ after constant
simplification. Replace every semantically constant address-free
subtree by its bit as well. Count occurrences separately. Use $R$ for
**payload** deficiency. For the table experiment use
$$
 p=32,\quad J=2^{32}-33,\quad R_0=\lfloor N/(64J)\rfloor,\quad
 s=\lfloor R_0/128\rfloor,\quad
 l=\lceil\log(2k^2+16)\rceil .                                  \tag{10}
$$
Keep $q=8192 h^2(4k+1)$ as in Loop 4. Use the cheaper of two cuts,
breaking ties arbitrarily, and put
$$
              C=lT+q\min(I,T).
$$
Here $T$ may be the pre-simplification upper bound. For $I\le T$
contract each remaining maximal address-free subtree to a leaf.
Charge $q$ per such leaf and $l$ per live address occurrence.
Otherwise leave the tree intact and charge $l+q$ per address
occurrence only. Partition with budget $s$ in this cost, so
$$
                        Q\le \max(1,12 C/s).                   \tag{11}
$$
If simplification decreased the cost use the same upper bound. In
the first cut the clipped piece includes all the contracted payload
computations at its own leaves. The certificate hypothesis concerns
original payload bits after expanding them back out, for every
fixed $X$ and constant hole filling.

For (11), each leaf weight is at most $s$ for large $k$. Nodes
of subtree weight above $s$ form a tree with fewer than $C/s$
terminals and fewer forks. Isolate terminals and forks, detaching
each light child of a terminal as a piece. Group the unary chains
with their light side trees greedily. There are at most twice as
many chains as terminals and a chain of weight $v$ gives at most
$1+2v/s$ groups by consecutive-pair sums. This yields (11) with
at most two holes, even with zero-weight fringes. If total weight
is at most $s$ take just one piece.

**Attack.** Keep the bounded-moment requirement $R_0Jk\le N$
from 53F. This loses a factor $k$ even though disjoint repairs
can tolerate $K$ as large as $N^{1/16}$. Instead (10) gives
$2R_0Jk/N\le k/32$. For a fixed seed and a fixed slot of the
sorted decoder list, padded by a null, the partition according
to that slot has at most $N+1$ cells. For $k$ sufficiently large
the balanced version of (7), with no singleton loss, gives
$$
  \mathbb E Z^{32}\le 2e^{1/2+k/32}\le4N^{1/16},
   \qquad (4N^{1/16}(N+1))^{1/32}\le N^{1/16}.                 \tag{12}
$$
Here $(Jk)^2\le N$. As in Loop 3 there are fewer than
$2^{N-R_0}$ bad balanced tables for each fixed template and slot
at the latter threshold. This uses one maximizing label per cell
and table. It does not charge for the decoder's number of possible
input columns.

For each seed, encode *all* $q$ output tests together. In the
first cut, prefix syntax has fewer than twice as many nodes as
leaves after constant simplification. Nodes can use $l+1$ bits
each, including a token for a payload subtree. Such a leaf also
gets its $q$ output bits. In the second cut use the contracted
address tree of Loop 3 with $l$ bits per node and $2q$ endpoint
bits per node. A piece without address leaves just needs its
output column. Including both choices, length, constants and
hole fillings, at most $2^{64s}$ descriptions suffice for large
$k$. In particular the first cost pays $q$ once per payload
subtree, even if it has many leaves. The full unrestricted
$B_2$ basis fits the syntax. No computation time bound is placed
on the decoder.

**Seed order matters.** A good-table assertion for a single seed
would not justify picking the seed after seeing the table.
Instead at each fixed seed union over descriptions and slots.
A uniform balanced table fails with probability at most
$(N+1)1024h^2 2^{-R_0/2}$, using $64s\le R_0/2$ and the central
binomial bound. Integrate over seeds and apply Markov. With high
probability over the table, the bad seed mass is at most $1/N$,
simultaneously for all $h\le k/8$ by a further union bound. All
choices of tree, restrictions, masks and cuts may then use this
table. Seed-specific templates may even vary with the seed.

For fixed $X$ take the union $S(X)$ of $S_f$ over all pieces and
fillings and put $p_j=\max_c\Pr_c[j\in S(X)]$, with independent
uniform rows on the prescribed fibers of $g$. Then
$$
 |S(X)|\le U=4Q\cdot16384h^4 8^d,\qquad
                 W=\sum_jp_j\le 2 U N^{1/16}.                 \tag{13}
$$
Indeed for each piece and filling bound the indicator for $S_f$
by $16h^2 8^d$ times the seed probability of return. Move maxima
inside the seed average for an upper bound. Sum (12) over slots
on good seeds. On the exceptional mass use the trivial $N$ per
slot. This proves (13) and handles detection probabilities that
differ from one index to another.


## Loop 6 · Disjoint repairs, dense masks and the remaining threshold

Assume $1\le d\le k/8$ and the certificates and conflict condition
of Loop 4 at every clipping of Loop 5. Work below the cap
$L\le N^{2+1/32}$. Then $Q=O(k^5 N^{1/32})$ even using the
address-only budget, so $U\le N^{13/32} k^{O(1)}$ and
$W\le N^{15/32} k^{O(1)}$. Reveal first the indices with
$p_j\ge N^{-1/2}$. There are at most $\sqrt N W=o(N)$.
For every other $c$, choose $b=\lfloor N^{1/16}\rfloor$ matrices
with label $c$ whose remaining supports $S(X)$ avoid $c$ and are
pairwise disjoint after those first indices are deleted. At any
step the forbidden set contains at most $1+bU$ light indices,
and $(1+bU)/\sqrt N=o(1)$ bounds the chance of hitting any.
Empty sets can repeat.

Now fix $P\in F$. In each chosen matrix take a short certificate
at each actual piece evaluation, keeping only positions in its
$S_f$. By Loop 4 these still force each value against alternatives
in $F$. Bottom-up induction fixes the root, hence $P_c$ on $F$.
After the first reveals this gives $b$ disjoint local repairs of
size at most $a=Qd$, allowed to depend on $P$.

Use independent uniform priorities on the remaining coordinates.
Conditional on the exact priority of $c$ being at least $1-\eta$,
where $\eta=\min(1/2,k/(64a))$, at each such priority the
probability of revealing a particular repair before $c$ is at
least $(1-\eta)^a\ge 2^{-2\eta a}\ge N^{-1/32}$. Independence
holds **given the exact priority**, so at least one works with
probability at least $1-(1-N^{-1/32})^b\ge1/2$ for large $k$.
For uniform $P\in F$ the expected number forced by the preceding
bits is at most $R$ by the entropy chain rule at each fixed
ordering. A successful repair forces the bit regardless of how
its witness was found. Therefore
$$
       R\ge(N-o(N))\eta/2
        =\Omega\left(N\min\left\{1,\frac{kN}{dC}\right\}\right). \tag{14}
$$
Interpret the minimum as one at $C=0$. Here $s=\Theta(N)$,
$k/d\ge8$, and (11) absorbs the case of a single piece. One
cannot use unconditional independence. For the seven nonzero
linear forms on three binary message bits, each coordinate has
three disjoint pair repairs. The exact probability that some pair
precedes it is $19/35$, whereas independent events of probability
$1/3$ would give $19/27$.

**Charging.** If the disjoint removed subtrees use on average at
least $B$ payload leaves per distinct function, $T_P\ge BR$
because $R$ is at most their number of distinct outputs. With
no removals (14) already contradicts $R=0$ below the cap. Before
freezing, $T\ge N/4$ by the endpoint argument of Loop 3 since the
whole selector realizes $N$ independent payload bits. Thus
$T_0\ge wN/4$. For the saturated case $R=\Omega(N)$ this alone
gives $T_0T_P=\Omega(BN^3/k^2)$. Otherwise use
$C\le(l+q)T=O(kh^2 T_0/w)$ in (14) to get
$$
                T_0T_P=\Omega\left(\frac{BN^3}{k^2 d h^2}\right).
                                                                    \tag{15}
$$
This proves the two general certificate rates in the introduction.
For $h=d>\sqrt k$, (15) has a weaker denominator than $k^3d$.
The result avoids exponential dependence on $d$ in the final
rate, while not giving the full whole-cube rate for arbitrary
fiber certificates.

Use instead $C\le l T_0/w+qI$ and split by the larger term.
Including the size cap gives
$$
 L=\Omega\left(\min\left\{
 N^{2+1/32},\ NB,\
 \sqrt{\frac{B N^3}{k d\log k}},\
 \frac{B N^2}{d h^2 I}
 \right\}\right).                                                \tag{16}
$$
Omit the last entry for $I=0$. For instance if $B=\Theta(N)$,
$d=O(1)$ and $I=O(N)$ this is
$\Omega(N^2/\sqrt{k\log k})$. At $h=d$, $I=O(N)$,
$d=o(k^{1/3})$ still gives $\omega(N^2/k)$. The extra restriction
is on occurrences of residual payload subtrees, not on the number
of variables inside a mask or the overlap of its supports.

**Few-copy tests and limitations.** In the wrapped mux of 53F,
replace $P_j$ by $(P_j\oplus H_j)\oplus H_j$ for distinct dense
masks with $\Theta(N)$ leaves per copy. Its copies already cost
$\Theta(N^2)$. Taking just $o(N/k)$ wrapped leaves removes this
trivial charge. In either example freezing both copies in each
selected wrapper leaves at most $N$ payload leaves, so $I\le N$.
For a guarded mux with separate complementary guard computations,
an enabled fork reaching payloads in both branches needs a cut
in a guard. Distinct such forks have disjoint guard computations.
Thus at most three payloads are reachable in a clipping with two
holes, also if wrappers become fixed unary maps. The first cut
keeps contracted payload subtrees intact, and intact muxes at
fixed address select one leaf. These examples illustrate the
hypothesis, without yielding a cheap selector. Conversely adding
many live-address terms $X_i\land P_j$ in canceling XOR pairs
can increase the number of syntactically separate payload subtrees.
Certificate bounds alone do not justify silently replacing $I$ by
the number of distinct payload variables. The min with the second
cut in (11) protects the general rate in this case.

**Query-dependent masks.** More generally pick disjoint subtrees
$H_i(X,P)$. Freeze on a largest fiber of the *simultaneous*
statistic $(H_i(X,P))_{i,X}$ over all live matrices, and in each
selected subtree replace only its payloads by those of one common
representative $P^*$ there. The address computation stays in the
tree and is counted once. The new tree agrees on $F$ for every
$X$. Compute $I$ and apply the cut and certificate hypotheses
to this new tree. All proofs apply with $T_P\ge BR$ whenever the
selected payload cost is at least $B$ times a bound on this statistic's log
range. For example if all copies of one
$A(X)\cdot P\oplus(B(X)\cdot P)(C(X)\cdot P)$ use coefficient
vectors lying in a common binary span of dimension $r$, their joint
statistic factors through $r$ inner products. Sum dimensions over
distinct groups or take the dimension of their common span,
charging each selected occurrence once. With $O(1)$ dimension per
group and a dense copy per group this supports $B=\Omega(N)$
even for varying queries. Arbitrary independent $A,B,C$ cost up
to $N$ bits of simultaneous advice for a single mask, since setting
$B=0$ and varying $A$ recovers all coordinates. The common-flat
obstruction of 53F (4) is intact. Freezing only a marginal fiber at
one query is invalid. The replay uses two addresses whose joint
statistic has four values, twice the range at either one alone.

**Rate audit.** Set $B=Nk^\lambda$, $d=k^\beta$,
$h^2=k^{j\beta}$ for $j=0,2$ and $I=Nk^u$. Ignore constants
and powers of $\log k$ in the following LP only. For the product
branch maximize $z$ under $z\le x$, $z+x\le\lambda-2-(1+j)\beta$
for the exponent of $k$ after factoring out $N^2$. Both prices are
$1/2$, with equal charges attaining the bound. For the address
branch of (16) replace the second right side by $\lambda-1-\beta$.
The payload-subtree branch gives $z\le\lambda-u-(1+j)\beta$
directly. Take the weaker branch and include the cap and $NB$.
At $\lambda=\beta=0$ the general product gives exactly $-1$.
Recovering the explicit $\log k$ in (16) gives the conditions
in the introduction. With unrestricted $I$ this only reaches
equality for few-copy dense masks at constant $d$.

## Round 55 and reproduction

For the all-$m$ question, try to prove that a small formula cannot
perform the block-collision decoding of Loop 1 even approximately.
The required estimate concerns a sum of label maxima for one
partition. It must use more than the number of different partitions.
For dense masks, try compressing the payload test columns on
address chains with many separate residual subtrees, or strengthen
(14) for such chains. A second goal is to remove the $h^2$ cost
when all short opposite certificates conflict in large sets.

Discovery used the three requested `gauge` hunts, `recall`, the
50F `join` card and exact `peak` optimizations with dual replay.
The finite probe verifies the identities and hostile examples,
including the actual floors, cut constants, worst-case packing
margins at $k=8192$ and both next-integer game checks. The proofs
above carry the asymptotic claims. Each run collects **all**
predicate values before testing the outcome. The baseline must
cover the fixed ordered IDs exactly once. Every mutant has to
repeat that entire trace of IDs and its first false predicate must
match the independent oracle. Negative controls try an omission,
a duplicate, a reversal, an empty failure list and a wrong earlier
failure followed by the expected one. An exception fails the replay.

```text
taskset -c 6 python3 probe_seam54f.py
taskset -c 6 python3 -O probe_seam54f.py

walls (70, '15/4', [172, 0])
tilt ('13/64', [0, 1, 2, 4, 8], 5)
mixture ('7106/3969', '14795/14739', '2861/2805', [509, 888])
detector (69, 10118, '1/8')
repair (4, [0, 0, 1008, 4032], '19/35', 78)
cut_checks (128, (8148, 379, 4020), 216)
45 predicates 45 mutants 46 complete traces
```

Both modes exited zero with empty stderr and byte-identical
283-byte stdout. SHA-256
`a09ab334b9e8a736c0e324814d3fdd944bf1bba2dfb640d43adcdf3dfba8b928`.
