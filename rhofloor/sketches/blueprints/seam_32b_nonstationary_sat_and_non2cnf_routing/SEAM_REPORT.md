# Seam 32B · Exact trace weights, clause changes and nonlinear routing

## Results and limits

All bounds below have explicit hypotheses. The two SAT arguments use
different tests on the same positive-sum model. Neither needs a declared
satisfying assignment or stationarity of a distribution on solutions.

* On punctured finite planes of SAT inputs, a translation property of
  trace contributions forces a positive sum of **exactly** $1/p$ for
  every prime $p<2^m$. Two evaluations can isolate such a sum under a
  support condition. Small components after this test give an
  arbitrary-real size bound $2^{\Omega(N/\log N)}$. There is a separate
  divisibility criterion allowing unrelated trace supports.
* A packed set-intersection restriction of SAT gives a different
  obstruction. In a trivalent join of linear volume, relaxing one
  clause cannot always be repaired by changing $o(\log N)$ internal
  bits with weight loss $2^{o(\log N)}$. Bounded changes and bounded
  loss give **polynomially superlinear** volume. This uses neither
  arithmetic height nor a small-component assumption. An exponential
  bound holds for a class of Eq. (7) with few possible predecessors
  per repaired trace, even if the changes have large Hamming weight.
* Ordinary constant depth and even a read-three formula for the enable,
  with literal weight selectors, still allow the full model by adding
  guesses. A fixed list of few guesses is very different from few
  successful guesses per input.
* Cyclic shift costs $\Omega(n\log n)$ in supports admitting sufficiently
  many local operations that reset wires. This includes large restrictions
  with a coherent choice of Horn polarities, and examples outside the
  two previous sufficient tests. Every ternary relation has a constant
  size, unique-extension implementation with **only non-affine tables,
  each Horn or dual-Horn**. Mixing the two types freely already gives
  the whole support model.
* For $y_i=a_i b_{i+s}$ a three-trace argument gives a cost at all
  selector levels using a full-support distribution on the two banks.
  It allows dense linear codes. The resulting volume bound needs a
  bound on repeated changes of the local spaces. An explicit linear
  network violates that premise on a different family of permutations.

No unrestricted superlinear circuit bound, separation of polynomial
classes or linear-size all-shifts code follows. Proofs and hostile
examples are below. The [standalone probe](probe_seam32b.py) checks
finite instances. No priority claim is intended.

## 0. Accounting

All logarithms are base two. A table has at most three binary ports.
Internal wires pair ports and each exterior bit has one port. Charge one
per table and one per wire, including exterior wires. A trace assigns
all internal wires and contributes the product of entries. The sum is
the prescribed Boolean bit. For nonnegative weights, support is exactly
existence of a positive trace. With zero-one entries, exactness requires
one trace on YES. Write $v_+,v_U$ for the respective minimum volumes.

In the notation of Seam 31B §3.6, write
$$
 W_z(x)=e(x,z)\prod_{i:b_i(x,z)=1}\lambda_i,\qquad
 \sum_{z\in\{0,1\}^h}W_z(x)=[\mathrm{SAT}(x)].                    \tag{7}
$$
All $\lambda_i>0$ after moving zero tests to the enable. Measure $L$
by $N+h+t+S$, with $t$ selectors, $N$ input bits and $S$ binary circuit
size for the joint map. A join of volume $V$ gives $L=O(V)$ by testing
local rows. Compiling the circuits by gate graphs, copy trees, an
enable pin and unary weights $(1,\lambda_i)$ gives a join of volume
$O(L)$. Unused guesses remain free. We distinguish original guesses
from extra variables introduced by compilation. A condition on one
presentation need not survive this change. Full-basis binary circuits
give unit joins at linear overhead including the inputs.

Use fixed-width signed variable indices, common counts at each size,
and repeated literals in 3-CNF. Clause edits below change a single
slot of a single clause unless otherwise specified. Claims along
constructed lengths do not assert a bound at every padded length.

## 1. SAT, first escalation · Extract mass from different inputs

### 1.1 A punctured plane

For each $m$ and each prime $p<2^m$, take a grid of inputs
$X_p(u,v)$ with $(u,v)\in\mathbb F_p^2$. Force three $m$-bit registers
to $p,u,v$ by unit clauses. Use a binary OR tree with gate equivalences
and force its output to require $(u,v)\ne(0,0)$. Include one free
variable by a tautology. The bit on the plane is
$$
                         f(u,v)=1-[(u,v)=(0,0)].
$$
The prime register separates families. The construction uses $O(m)$
variables and clauses, hence one length $N_m=\Theta(m\log m)$.
The extra conjunctions in §2.1 can be included throughout, fixed to
a YES instance when taking a plane. In particular the number of
SAT solutions can be the same at **every** nonzero point and for
every prime. It plays no role in the next proof.

Allow a partition of the guesses into groups $G$ fixed across the
plane. Singletons suffice. Put $w_G(u,v)=\sum_{z\in G}W_z(X_p(u,v))$.
Assume every nonzero $w_G$ is invariant under translation by **some**
nonzero vector, possibly depending on $G,p$. This is a test on
contributions across different inputs. It permits arbitrary dependence
on the parallel line and arbitrary changes inside a group. For a
prime field this translation generates a direction $d$, a
one-dimensional subspace. Two different directions would give a
constant, necessarily zero by positivity at the puncture. Thus the
direction is intrinsic. No direction need be printed by a trace.

**Line identity.** At every point off $d$, the mass of the groups
of direction $d$ is exactly $1/p$. On $d$ it is zero.

Indeed sum (7) along $d$ and along a parallel line $a+d$ distinct
from $d$. The totals are $p-1$ and $p$. Every group of any other
direction contributes the same to both sums, because each line
meets each of its cosets exactly once. Groups of direction $d$
vanish on $d$ and are constant on $a+d$. Subtraction gives the
identity. In particular each YES point needs at least $p$ live
groups. A single unit branch per input or polynomial ambiguity is
already impossible on these planes under this hypothesis.

This calculation uses only one comparison of lines if only one
mass is needed. For example take $d$ vertical. It suffices that some
groups vanish at $u=0$ and are constant at $u=1$ as $v$ varies,
while **every remaining group has equal sums over the two columns**.
A permutation of the $p$ values between columns is enough for the
latter. Values at all other $u$ are unrestricted. One may also pair
contributions after reindexing guesses within each group. This version
does not require any global period.

### 1.2 Identifying the sum without a direction output

For singleton groups suppose each nonzero profile has zeros precisely
on its direction through the origin. At $A=(1,0)$ the tests
$$
               e(X_p(A),z)=1,\qquad e(X_p(0,1),z)=0               \tag{8}
$$
select exactly the live vertical contributions. Hence the weighted
sum using the first input's weights with these tests equals $1/p$.
Extra zeros are allowed whenever (8) still distinguishes the two
classes on the live guesses at $A$. The same is true for grouped
profiles if (8) accepts all their live vertical guesses and no others.
For the two-column version this recognition condition is separate
from equal column sums. In its absence one cannot identify the
correct class by testing just one disabled enable.

The filter is one circuit for **all primes** at this length. It runs
the enable twice, sharing $z$, on two supplied inputs and charges the
weights only at the first input. Compile it into a fixed graph of
volume $O(L)$. The input pair changes with $p$. This avoids treating
a nonconstructively selected set of guesses as one pinning of a
small circuit.

Here is a nonuniform-in-mass example. Use one label for each
$d\in\{0,\ldots,p\}$, with $\ell_d=v-du$ for $d<p$ and $\ell_p=u$.
When $\ell_d\ne0$, split $1/p$ between two traces with proportions
$r/4$ and $(4-r)/4$, where $r=1+(([\ell_d]+p-d)\bmod 3)$ and
brackets take the least residue. Otherwise disable both. The result
is exact by counting live directions. The split can instead depend
on both coordinates, making individual profiles aperiodic. The group
identity and the two tests survive. There are no witness flips in
the construction. A lookup for the factors $1/p$ over all primes
is expensive, as the following result predicts.

### 1.3 Multiplicative dimension for the filtered circuit

Partition the positive filtered traces for each $p$ by disjoint
pinnings. Each cell contains **all** the positive extensions of its
pins. Fix also any constant wires on that cell and delete fixed wires
as connections while retaining their values as parameters. Allow
different pinnings for different cells. Assume each component has at
most $r$ tables. In the single-cell version there is no other
condition. In the multiple-cell version suppose the cell masses
conditional on (8) are reduced rationals $a/b$ with $a,b\le 2^B$.
Only the aggregate cell probabilities need be rational.

Let $P_m$ be the primes below $2^m$. Then
$$
 |P_m|\le O(L)\,2^{O(r)}(2B+m+1).                                 \tag{9}
$$
For one cell the last factor can be omitted. Thus $r=o(m)$ and
polynomial $B$ give size $2^{\Omega(N_m/\log N_m)}$.

Here are the details, adapting the component count of 31B §3.3.
A cell factors as a product of sums over its free components by
distributivity. In a graph of volume $V'$ there are at most
$$
 K=V'\sum_{j=1}^r 3^{2(j-1)}3^{3j}
$$
possible positive component values. Name a root, traverse a spanning
tree by port choices, and specify free or fixed to either bit at
each port. The graph supplies the pairings. This works also for
isolated tables. The logarithms of all these cell masses lie in a
rational vector space of dimension at most $K$. With one cell the
masses are $1/p$, multiplicatively independent by unique factorization.

With more cells, some conditional numerator for each prime is prime
to $p$. Otherwise clearing denominators in the conditional sum one
gives a contradiction modulo $p$. That absolute cell mass $a/(bp)$
has $p$ in its reduced denominator. The signed prime-exponent vectors
of the selected masses have rational rank at most $K$, by clearing
any rational relation on logarithms to an integer product identity.
A basis covers the union of their supports and each vector has at
most $2B+m+1$ primes. This proves (9). For $u=2^m-2$ the middle
binomial coefficient is at least $2^u/(u+1)$ and at most
$u^{|P_m|}$, since each prime contributes at most one exponent
per power up to $u$ by the factorial floor formula. This gives
$|P_m|=\Omega(2^m/m)$.

### 1.4 A separate arithmetic test with no recognition circuit

Partition the original guesses in any fixed way on each plane.
Suppose every **distinct positive value** of each group profile
occurs a multiple of $p$ times on that plane. The locations can be
arbitrary. If the positive group masses are rationals of numerator
and denominator at most $2^B$, one has a denominator divisible by $p$.
Otherwise sum over the entire plane modulo $p$. The left side gives
zero and the right side gives $p^2-1$. If each such mass is a
single pinned cell with components of at most $r$ tables, the same
basis proof gives $|P_m|\le 2BK$. For singleton guesses their
monomials give $K\le t$ directly, with no restriction on component
size. Rational atom values may come from irrational parameters.

An alternative local test is to reduce each profile modulo $p$
when all its denominators are units there. If all such reductions
have polynomial representatives of total degree below $2(p-1)$,
the same contradiction follows. Each monomial has a variable of
degree below $p-1$, whose power sum vanishes over the field. For
degree zero the sum is $p$. For positive degree $j<p-1$, multiplication
by an element with $j$th power different from one proves the claim,
and such an element exists by the root bound. This criterion says
nothing about general real contributions. A rationality or
recognition hypothesis cannot just be dropped from these proofs.


## 2. SAT, second escalation · Hard inputs and the guessed-wire issue

### 2.1 Removing the fixed-branch explanation

Take a conjunction on disjoint variables of the punctured plane,
an arbitrary 3-CNF of $O(m)$ clauses on at most $O(m)$ variables,
and a test that an independent $m$-bit word has weight $0\bmod q$.
Use a fixed number of slots for the arbitrary formula and pad it by
tautologies. Pin word bits by unit signs. Start a one-hot residue
register at zero. At each step each new bit copies the old bit at
the same residue if the input bit is zero, and at the preceding
residue if it is one. Two guarded implications per case suffice.
Pin final residue zero. For fixed $q$ this still costs $O(m)$
variables and clauses. All auxiliary states are unique. The free
tautological variable gives multiple witnesses on every YES.

The family with the arbitrary conjunct left in place is NP-hard by
substitution of an arbitrary 3-CNF with the other tests fixed true.
This is a worst-case reduction. The individual punctured planes remain
easy. With that conjunct fixed true and the point nonzero, varying
only the word signs gives a literal projection of the modular test.
In particular the easy decision rule on a promise of only YES inputs
is no longer a fixed-branch solution for the whole family.

For fixed prime $\ell$, choose $q=2$ for odd $\ell$ and $q=3$ for
$\ell=2$. At constant depth $D$, a deterministic
$\mathrm{AC}^0[\ell]$ circuit on this restriction needs size
$2^{\Omega_{\ell,D}(m^{1/(2D)})}$ with depth measured after
allowing input literals. This is the classical Razborov–Smolensky
bound. See Hansen and Andersen, Lecture 14 (2010),
[PDF p. 2, Theorem 3 and probabilistic polynomials](https://users.cs.duke.edu/~reif/courses/complectures/Miltersen/Razborov-Smolensky%20Circuit%20Lower%20Bound.pdf#page=2),
[PDF p. 3, two-point interpolation](https://users.cs.duke.edu/~reif/courses/complectures/Miltersen/Razborov-Smolensky%20Circuit%20Lower%20Bound.pdf#page=3),
[PDF p. 4, dimension count](https://users.cs.duke.edu/~reif/courses/complectures/Miltersen/Razborov-Smolensky%20Circuit%20Lower%20Bound.pdf#page=4)
and [PDF p. 5, other moduli](https://users.cs.duke.edu/~reif/courses/complectures/Miltersen/Razborov-Smolensky%20Circuit%20Lower%20Bound.pdf#page=5).
The relevant field and depth cases are also in the existing
[repository treatment](../../../RhoFloor/RazborovSmolenskyAC0pFloor.lean).

To specify the argument, approximate each OR by testing $t$ random
linear forms for nonzero values over $\mathbb F_\ell$, using the
$(\ell-1)$st power. For nonzero input all forms vanish with probability
$\ell^{-t}$. Complement for AND and implement modular gates exactly.
Composing gives degree $\Delta\le(\ell t)^D$ and error at most
$S\ell^{-t}$ by a union bound on the true gate inputs. For modular
residues other than zero, one can pad the input by constantly many
ones, using $m-q$ free bits and the other positions as constants.
Simultaneously approximate the $q$ residue indicators and combine
them linearly in a field with a primitive $q$th root $\omega$
($-1$ or an element of order three in $\mathbb F_4$). On an agreement
set of fraction at least $1-qS\ell^{-t}$ this gives the product
of the coordinates on $\{1,\omega\}^{m-q}$ by an affine substitution.
Writing $k=m-q$, every monomial of degree above $(k+\Delta)/2$
can there be replaced by this product polynomial times the inverses
of the missing coordinates, each inverse affine on two points.
Multilinear interpolation bounds the agreement set by
$\sum_{j\le(k+\Delta)/2}\binom kj$. This is at most
$2^k(1/2+O((\Delta+1)/\sqrt k))$ by the central binomial estimate.
Choose $t$ a sufficiently small constant times $k^{1/(2D)}$,
rounded down. This gives the claimed bound, retaining the size
factor in the error estimate.

If $K$ **fixed** guesses cover all YES inputs, OR their specialized
enables. No NO input enables any of them. For depth $D$ enables
of size $S$ this forces
$$
       K(S+1)\ \ge\ 2^{\Omega_{\ell,D}(m^{1/(2(D+1))})}.           \tag{10}
$$
The bound is independent of the weight circuits. If the enable
is monotone in the guesses, the all-ones guess suffices. More
generally a small list of maximal candidates gives (10).
An enable monotone in all raw input signs is itself incompatible
with the nonmonotone modular restriction. Monotonicity on a
different encoding would require a separate reduction.

### 2.2 Why this still permits one successful guess per input

Given any (7), introduce guessed output variables for binary gates.
Forbid every wrong row with one clause of width at most three and
require the enable true. Give each occurrence of a signal a separate
variable, including weight-selector reads. Tie the copies by a
directed cycle of implications, including the original input or
guess when appropriate. Skip singleton cycles. Every occurrence
copy is read twice in the cycle and once at its destination. The
enable is a CNF formula, the selectors are literals, and total
reads per variable are at most three. There is exactly one live
lift of each formerly enabled guess with the same weight and none
of any other guess. The increase is linear in $L$. This also
works for deterministic deciders. In particular a unit decider
whose one successful guess **depends on the input** can easily
verify the modular computation using these guessed wires.

Thus even read-three, bounded formula depth with unbounded top AND,
local weight selectors and bounded selector Hamming change on a raw
input flip are simultaneously available. The guesses may have to
change completely. A bound on the rank of the group of weight
ratios alone includes unit computations of rank zero. The
[26B §5 simulation](../seam_26b_growing_nonneg_ratio_general_rational_and_infinite_ph_oracle/SEAM_REPORT.md)
for polynomial ambiguity has polynomial overhead and changes the
graph. It supplies neither a fixed list as in (10) nor small repairs
as used below. A bounded fan-in constant-depth enable, in contrast,
can see only a bounded number of exterior coordinates even after
existential projection, by counting its input cone.

A direct hostile example on the punctured promise uses one branch
testing the OR. Another has $k=p^2-1$ guesses indexed by $0\le j<k$
on each YES and none at zero. Put $b=\lceil\log_2 k\rceil$ and
assign $2^{-b}$ times two if $j+k<2^b$, and $2^{-b}$ otherwise.
There are $2^b-k$ doubled weights, so the total is one. All atom
logarithms have rational rank at most one. The singleton hole
prevents any period. These tests use polynomial-size integer
circuits and still work on adding an easily computed modular
conjunct. They make no decision claim on the arbitrary 3-CNF.
Excluding a fixed shallow branch does not by itself generate
multiplicative independence.

## 3. SAT, third escalation · Repairing a clause under exact normalization

### 3.1 Packing a whole word into a literal index

Use $b$ blocks and $w=\lfloor(\log b)/2\rfloor$ bits per block for
large $b$. Build one-hot choices $g_0,\ldots,g_{b-1}$ and
$t_0,\ldots,t_{w-1}$. A prefix OR with each next bit forbidden
when the preceding prefix is true, and final OR required, implements
each choice with linearly many clauses. Introduce dictionary
variables $D_j$ for $0\le j<2^w$ at indices $2^w+j$, padding earlier
indices by fixed variables. Clauses guarded by $t_l$ force $D_j$
to bit $l$ of $j$. This costs $O(w2^w)=O(b)$.

Let $\pi$ be any permutation of the blocks. For words $X_i,Y_j$
of $w$ bits include the following two lists of clauses, repeating
the negative literal to fill the third slot.
$$
           \neg g_i\vee D_{X_i},\qquad
           \neg g_{\pi(j)}\vee D_{Y_j}.                           \tag{11}
$$
Fix the order of the clause positions independently of $\pi$.
Every matching pair of ones at a block and offset gives exactly
one solution of this module and conversely. As a Boolean matrix
of the two word banks, SAT is nonempty intersection after the
indicated permutation. The low $w$ bits of the dictionary literal
are the only varying bits per clause. Replacing its index by the
all-ones word's index relaxes it for every legal dictionary.
After at most $2b$ edits we reach the same YES input $H$ for
every matrix entry at fixed $\pi$. The construction has length
$N=\Theta(b\log b)$, so $bw=\Theta(N)$. The arbitrary formula,
free variable and modular test of §2 can be conjoined at scale
$b$, fixed to YES for this restriction.

**Removing cross-table contacts.** In any trivalent realization
with the original internal wires as guesses, two exterior bits
can occur at one table. Choose $\pi$ uniformly. Each of the $bw$
left bits has at most two other bits at its table and its mate is
uniform over $b$ right positions at the same offset. Thus some
$\pi$ has at most $2w$ matching pairs on a common table. Discard
these pairs. Greedily select a pair, removing it and every pair
touching either of its two tables. This removes at most five
pairs per step. Pin all unselected word bits to zero. There remain
$$
                  k\ge (bw-2w)/5=\Omega(N)
$$
independent matched pairs, with all their $2k$ exterior sites on
different tables. The selector literals containing $\pi$ have
fixed positions and values on this matrix. The path to $H$ may
leave the submatrix, which is why repairs are required on
intermediate formulas as well.

### 3.2 An exponential sum of maximum contributions

Write $M(x,y)=[x\mathbin{\&} y\ne0]$ on the $k$ pairs, identifying
the right coordinates by their mates. Let $A_z$ be the matrix
of contributions for fixed $z$, $m_z=\max A_z$ and $r_z$ its real
rank. Zero matrices can be ignored. Exactness gives
$$
       \sum_z \sqrt{r_z}\,m_z
        \ \ge\ T_k:=\frac{5^k-4^k}{2^k\,5^{k/2}}
        =(\sqrt5/2)^k(1-(4/5)^k).                                 \tag{12}
$$

Indeed $M=J^{\otimes k}-D^{\otimes k}$ where $J$ is the two-by-two
all-ones matrix and $D$ is $J$ with lower right entry zero. Use
$$
         U=\begin{pmatrix}1&2\\2&-1\end{pmatrix},\qquad
         Q=U^{\otimes k}.
$$
The Frobenius pairing with $M$ is $4^k-5^k$ and
$QQ^\top=5^k I$. Project $Q$ onto the column space of $A_z$ on
the left. This retains the pairing with $A_z$ and gives projected
Frobenius norm $\sqrt{r_z5^k}$. Cauchy–Schwarz and
$\|A_z\|_F\le 2^k m_z$ prove (12).

For the physical traces in §3.1, $r_z\le1$ because fixing internal
bits leaves a product of separate exterior factors. This holds for
cycles, arbitrary nonnegative entries and unbounded ambiguity.
More generally with $r_z\le R$, the sum of maxima is at least
$T_k/\sqrt R$. For example a deterministic two-party protocol
computing a fixed guess's contribution with $c$ communicated bits
and a separated product on each leaf gives $R\le2^c$ by summing
leaf rectangles. A small support cover alone does not give this
bound on the **weighted** contributions.

There is also a useful cardinality check. $D$ is invertible so
$M$ has rank at least $2^k-1$ and its zero row gives equality.
Thus $R$ times the number of distinct guesses occurring anywhere
is at least $2^k-1$. This alone allows $O(k)$ guessed bits and
exponentially many simultaneous traces.

### 3.3 Charging repairs to the common relaxed input

For each live guess, choose an entry attaining $m_z$. Suppose it
has an enabled repair $u(z)$ at $H$ with
$$
          W_{u(z)}(H)\ge 2^{-\delta}m_z,\qquad
          \max_u|\{z:u(z)=u\}|\le C .
$$
It suffices to verify this at the maxima. Equation (7) at $H$
and (12) force
$$
             \log C+\delta+\tfrac12\log R\ge\log T_k.             \tag{13}
$$
This uses the entire probability budget at the common input, so
introducing arbitrarily many tiny guesses there is no escape.
Fractional repairs also work if each original guess distributes
a unit of demand over qualifying destinations with incoming
demand at most $C$.

Suppose each single relaxation of (11) permits a repair changing
at most $a$ guessed bits and losing a factor at most $2^\rho$
in weight. This is a one-way extension condition, with a choice
of repair for each positive trace. Compose repairs in fixed
clause order. Then $\delta\le 2b\rho$ and
$$
        C\le\sum_{i=0}^{\min(h,2ba)}\binom hi .                   \tag{14}
$$
For $r=2ba$ in $[1,h]$ the sum is at most $(eh/r)^r$ by multiplying
by $(r/h)^r$ and using the binomial theorem. For $r>h$ use $2^h$.

* For any trivalent joins with $V=O(N)$, $h\le V$ and $R=1$
  after the site selection above. If $a,\rho=o(\log b)$ then
  $r=o(N)$, $\log C=o(N)$ and (13) contradicts $k=\Omega(N)$.
  Thus such a family requires $\omega(N)$ along these lengths.
* If $a$ is bounded and $\rho=o(\log b)$, (13) gives
  $\log C=\Omega(b\log b)$, hence $h\ge b^{1+\Omega(1)}$
  when $a\ge1$, which also gives $V\ge N^{1+\Omega(1)}$.
  With $a=0$ the assumptions are impossible. All these statements
  extend to (7) under $\log R=o(N)$ on the selected matrix.
* In particular ambiguity bounded by a polynomial **at the hub**
  lets the ordinary rank bound replace (12) without any weight
  comparison. The number of original live guesses is at most
  $C$ times that ambiguity. This gives the same size conclusions
  for the bounded-change regimes with unrestricted weight drift.
* For arbitrary ambiguity another sufficient condition for
  (13) is a per-step list of at most $L^\gamma$ possible
  predecessors per destination **over all old word values**.
  On its own this gives $C\le L^{2b\gamma}$ and only a
  polynomial lower bound. If the **whole sequence** has at
  most $L^\gamma 2^{o(N)}$ predecessors per destination, for
  fixed $\gamma>0$, with $\delta+\tfrac12\log R=o(N)$, then
  $L=2^{\Omega(N)}$. For example allow one designated edit
  with polynomial inverse multiplicity and at most
  $2^{o(\log b)}$ possible predecessors per step elsewhere,
  independent of how many guessed bits move. Identical guesses
  throughout give $C=1$ and impossibility at low rank and loss.

In applying the per-step list statement, perform all $2b$ steps,
including unchanged words, with the appropriate identity option.
A list bound for each *fixed old input* would lose the number
of old inputs when merged. Formula (14) avoids that mistake.
If at most $d$ selector bits change on a repaired edge and
$|\log\lambda_i|\le K$ for every changing selector, one can use
$\rho=dK$. Sparsity of changed selectors with unbounded heights
does not supply that estimate. No smoothness of the Boolean enable
on disabled guesses was used.


### 3.4 Countermodels and the remaining algebra

The ordinary support cover guesses a matched coordinate with two
ones. Each guess survives all relaxations unchanged. The total
is the number of intersections, so this defeats any proof from
that cover which omits exact normalization. At the other extreme
guess the entire pair $(x,y)$, verify equality with the supplied
banks and require an intersection. This is unit, has rank-one
summands and has $4^k-3^k$ distinct live records somewhere. All
can be repaired to the same record when both banks become all
ones. A block edit can change $w$ stored bits. With one-hot
records it could change just two bits per block at increased
length. This explains the dependence on $h$ in (14).

A different exact rule has only $k$ potential guesses. Take the
first intersecting position. Its last-guess matrix restricted to
last bits one is $D^{\otimes(k-1)}$, already of rank $2^{k-1}$.
Even keeping **all** successful guesses works. Give position $i$
weight $2^{-j-1}$ when there are $j$ earlier successes and at
least one later success, and $2^{-j}$ when it is last. The sum
is one by a geometric series. Its last-position matrix on the
same restriction is the tensor power of
$\left(\begin{smallmatrix}1&1\\1&1/2\end{smallmatrix}\right)$,
again full rank. Earlier successful bits can individually select
a factor $1/2$ and one OR tests the suffix. These are small depth
circuits. Even a cyclic group of weight ratios and monotone
enabling on the intersection bits permit large weighted rank.

For a raw join the rank obstacle disappears by site selection,
but a single edit may require rewriting a large part of the
trace. In a coarser representation, summing out the rewritten
variables can increase rank. A precise sufficient missing step is
to find, in every putative linear-size join on (11), a common
decomposition into nonnegative contributions over the matrix
and the hub, summing to the required bits, with repairs at the
maxima satisfying
$$
        \log C+\delta+\tfrac12\log R=o(k).
$$
One can use different internal completions for the same label.
The inequality must hold with all costs measured **after the
same grouping**. This contradicts (13). Splitting into full traces
and grouping into one deterministic output demonstrate opposite
failures. For the prime approach the separate missing step is
forcing an extractable family of the line identities, or the
divisibility property with cheap rational cells, without imposing
a law on contributions. The read-three lift explains why the
unrestricted polynomial question has not become a shallow-circuit
lower bound.

## 4. Routing, first escalation · Reset operations on local supports

Write $n=2^d$, with selector $s$ ranging over cyclic shifts and
outputs $y_{i+s}=x_i$ (indices modulo $n$). Fix a setting, and
allow local support restrictions preserving some legal traces.
Selector pins are part of the restrictions. Give each exterior
wire a leaf at its free end for distances.

### 4.1 A packing theorem with no common polarity requirement

A **reset** assigns to every physical wire one unary operation,
identity, constant zero or constant one. At every table it must
map every retained row to a retained row when applied to all
ports simultaneously. It therefore maps solutions to solutions.
No solution need be fixed by every reset. Test row preservation
locally, with the same operation on both ends of a wire.

Suppose there are $q_s$ distinct nonconstant input positions $I$
and a reset $\sigma_i$ for each $i\in I$ that sets $x_i$ to a
constant while leaving every $x_j$, $j\in I\setminus\{i\}$,
unchanged. The other wires may be reset arbitrarily, even to
conflicting constants by different operations.

**Packing.** There are $q_s$ edge-disjoint paths for these pairs.

For $i$, start with a solution in which $x_i$ disagrees with
its reset value. Compare this solution with its image under
$\sigma_i$. Apply every other reset to **both** solutions, in the
same order. Now $x_i$ still differs. Every differing wire belongs
to the reset set of $\sigma_i$ and to none of the other reset
sets, since the last reset of a wire erases the difference.
These private sets are disjoint. The component of differing wires
at $x_i$ must contain its mate. Otherwise swapping the two
assignments on just this component preserves all rows but violates
the prescribed matching. Indeed each table incident with a changed
wire sees all its changed ports in the same component. Take a
simple path inside each such component. This argument needs
neither time order nor uniqueness.

For any integer $l\ge1$, a ball of distance strictly less than
$l$ about a leaf has at most $2^l$ vertices in a subcubic graph.
The expected number of short prescribed pairs over uniform $s$
is at most $2^l$, since each fixed input has a uniform mate.
Thus
$$
                    V\ge l(\mathbb E_s q_s-2^l).                 \tag{15}
$$
In particular $\mathbb E_s q_s=\Omega(n)$ gives
$\Omega(n\log n)$ volume. This also works for unary maps including
permutations on other wires if each required reset is obtained
after squaring, since the square of a binary permutation is the
identity.

A useful variant uses several restrictions for disjoint sets of
demands. Charge the paths to the corresponding private sets.
If a wire belongs to at most $g$ charged sets across restrictions,
the left side of (15) becomes $gV$. Thus $g=o(\log n)$ suffices
for superlinear volume with linear average demand. In measuring
$g$ there is no charge to a wire reset in common by several
operations of one restriction.

### 4.2 From a coherent Horn restriction to many resets

A relation closed under bitwise minimum is called meet-closed.
Horn clauses have this property because if every antecedent
holds in the minimum it holds in both rows, forcing the consequent
in both when present. Complementing all bits gives the dual case.
One can choose a different bit polarity at **each wire**, consistent
between endpoints, and require closure under minimum in the new
coordinates. The choice can depend on the selector.

Suppose such a restriction realizes $M_s$ different data words.
A set of positions is shattered if every binary pattern on it
occurs. If the largest shattered set has size $q$, then
$M_s\le\sum_{i=0}^q\binom ni$. For completeness, split a family
by its last bit into two projected families. The union shatters
only sets already shattered before projection. Any set shattered
by the intersection extends to one with the last bit added.
Induction on $n$ bounds the family size by the number of
shattered sets, since union and intersection sizes sum to the
two original sizes. This proves the stated inequality, including
the empty family. For $\log M_s\ge c n$ with fixed $c>0$ it
forces $q=\Omega_c(n)$ by the binomial estimate in §3.3.

On a shattered set, for each $i$ choose a legal trace having
oriented value zero there and one at all the other selected
positions. Taking the oriented minimum with this trace on each
wire is a valid reset. This proves (15) with the shattering
dimension as $q_s$. It suffices that
$\mathbb E_s\log M_s=\Omega(n)$, since a constant fraction of
settings then have linear log support. One may first branch on
arbitrary values, including basis bits of a linear subsystem.
If at most $2^{b_s}$ coherent restrictions cover the data at
setting $s$, the largest has $\log M_s\ge n-b_s$. An entropy
bound $b_s$ on the covering label also works by conditional
entropy. In particular arbitrary exceptions whose required pins
have average cost at most $(1-\epsilon)n$ are allowed. Rank of
internal equations alone need not control this cost. The pins
must determine the needed values on the selected traces.

There is a convenient mixed case. Choose a legal anchor. At each
non-bijunctive table require closure under minimum in coordinates
where its anchor row is zero. Every bijunctive table needs no
further test. Indeed coordinatewise majority of the anchor and
two rows is that minimum, and a majority cannot violate a
width-two clause obeyed by all three. The resulting polarities
are consistent. This includes the all-bijunctive case and
permits arbitrary numbers of nonlinear gates, including all
AND graphs with an all-zero anchor. General reset operations
need no such choice of anchor.

### 4.3 Separation from two raw sufficient conditions

Here is a family for which (15) works while neither a large
bijunctive restriction nor the sparse-resampling upper price
of 31B §1.2 works. These distinctions concern the **given**
network. Redundant tests are intentional.

Use a barrel shifter with an implication of equality for each
control value, for each position and level. Pin all control
copies after fixing $s$. The remaining active equalities and
data copies implement the permutation. Split the sources into
two halves. In each half divide into blocks of size
$\lceil\log n\rceil$ with possibly one shorter block. Compute
every pairwise AND in each block and discard the outputs by
unary all-ones tables. On just the second half add the linear
encoder described below. On the first half a single input can
be reset to zero along its path, its copies and all incident
AND outputs. Leave the second half entirely alone. The local
test succeeds, giving $q_s\ge n/2$ for every setting.

No bijunctive restriction can shatter two inputs of one block.
The AND rows for $01,10,11$ have invalid majority. Thus each
block of size $l$ contributes at most $l+1$ patterns by the
preceding shattering argument. The total log support of any
such restriction is $O(n\log\log n/\log n)=o(n)$.

For the sparse test, encode the second half of $q=n/2$ bits by
a binary linear code of length $2q$ and distance $\Omega(q)$
with $O(q)$ tables, repeating each symbol on $\lceil\log n\rceil$
wires. The following existence argument recalls 31B §2.4.
Take $q$ parity checks. Each of the $2q$ coordinates chooses
six checks independently with replacement, counting multiplicity.
A nonzero kernel word of weight $u$ touches at most $3u$ checks.
For $3u\le q$ the union bound for that weight is
$$
 \binom{2q}{u}\binom q{3u}(3u/q)^{6u}
 \le \big(54 e^4(u/q)^2\big)^u.
$$
For small fixed $\delta>0$ the sum to $\delta q$ tends to
zero by splitting at $\sqrt q$ and using geometric series.
The kernel has dimension at least $q$. Choose a coordinate
information set by Gaussian elimination and pin all but $q$
of the information coordinates to zero. The other $q$ serve
as the data. XOR and copy trees give unique intermediate values
and a unique extension. The total network volume is
$\Theta(n\log n)$.

To see the price failure explicitly, choose $m$ uniform source
positions $I$, reveal the others and a common observation of
average entropy at most $m/4$ at fixed selector, and resample
independently in that fiber. The selected bits of the second
half retain conditional entropy at least $m/4$ on average,
since their expected initial number is $m/2$. Subadditivity
implies expected Hamming disagreement $\Omega(m)$. For example
choose a fixed $\eta>0$ with binary entropy below $1/8$ at
$\eta$. Marginals in $[\eta,1-\eta]$ account for at least
$m/8$ bits of expected entropy and have disagreement bounded
below by a constant. Thus with constant probability some second
half bit changes. The expected changed-wire count is
$\Omega(n\log n)$ by the repeated code. At $m=o(n)$ the old
upper price $2E+(m/n)(C+L)$ would be $o(n\log n)$ with
$E=O(m\log n)$ and $C+L=O(V)$, where $E$ is total prediction
error, $C$ total certificate size and $L$ Fourier energy as in
31B §1.2. Hence that sufficient test cannot hold here. This
does not exclude simplifying the graph first.

### 4.4 All 256 tables and the mixed-class obstruction

The probe enumerates supports as subsets of the eight rows,
including the empty relation and counting it as closed under
the tested operations. It finds 122 meet-closed, 122 join-closed,
166 majority-closed and 52 closed under ternary XOR. The union
of the first three contains 200 supports. A nonempty ternary
support closed under ternary XOR is an affine coset by translating
one row to zero. Majority closure is checked independently
against equality with the join of binary projections. There are
242 supports with some row-preserving reset acting on a nonempty
proper subset of ports. Even many local options need not agree
across endpoints.

**Universal replacement.** For a ternary support write one
clause for each missing row, false exactly there. Each such
clause has at most one positive or at most one negative literal.
Thus it is Horn or dual-Horn. Its seven rows make it non-affine.
For each variable, including its original exterior connection,
tie its occurrences $x_j$ by a cycle of fresh bits with a table
$$
                        h_{j-1}\le x_j\le h_j
$$
at each occurrence. Around the cycle all bits must be equal,
with exactly one completion when the occurrences agree. The
chain table is both Horn and dual-Horn and non-affine. Its
rows $000,001,011$ have XOR $010$, which is missing. For a
short cycle add three occurrences in a fresh clause
$x\vee\neg x\vee x$ using distinct ports. This is a seven-row
table before the cycle equates its ports. Padding also handles
the universal relation. A lower-arity support can be treated by
repeating literals in its forbidden-row clauses, with separate
ports on the cycles. Empty support has no successful extension.

This is constant size per original table and parsimonious on
each boundary assignment. It preserves unit counts, support,
and any external functionality. For arbitrary real weights a
support conversion alone does not preserve the weighted sum.
One can even preserve weights by adding a private Boolean flag
for each supported row, constrained to indicate equality with
that row by a constant number of clauses of width at most
three with unique gate values. To avoid affine unary factors,
give one of the flag's chain tables weight $\lambda$ on its
all-one row and one on the other allowed rows, where $\lambda$
is the positive entry to be charged. The forced cycle pays
exactly that entry. All supports stay as above.

Thus proving a general bound just by excluding affine local
tables or by allowing arbitrary mixtures of Horn and dual-Horn
would solve the unrestricted problem at constant overhead.
In particular counting literal XOR tables, even allowing zero
such tables, does not measure the amount of linear computation
available in a graph.


## 5. Routing, second escalation · Gluing across nonlinear matchings

### 5.1 Translation with a nonuniform input law

Consider the Boolean graph of the vector function
$$
                        y_i=a_i b_{i+s}.                         \tag{16}
$$
The two banks are independent as **variables**. We will choose
a correlated test law with positive probability on every pair.
A setting $s$ specifies the matching from $a$ to $b$. Control
bits are part of the exterior input.

Group tables into fixed disjoint regions if desired, eliminating
the wires internal to each region by existential projection.
For every $s$ choose a legal anchor $c_s$ and local binary linear
spaces $U_{s,v}$ on the ports of each region such that
$c_{s,v}+U_{s,v}$ lies in its support. Use one accepting trace
$T_s(a,b)$ for each input, with output included. Define
$$
 Q_t(z)=(z_v+U_{t,v})_v,\quad
 B_s=H_s(Q_s(T_s)),\quad
 D_v(s,t)=\dim U_{s,v}-\dim(U_{s,v}\cap U_{t,v}).
$$
The subscript on entropy specifies the data law of the **source**
setting. Given an $s$-coset, each local $t$-coset has at most
$2^{D_v(s,t)}$ possible values. Consequently
$$
             H_s(Q_t(T_s))\le B_s+\sum_v D_v(s,t).                \tag{17}
$$
If two $s$-traces have the same $t$-cosets, adding both to $c_t$
over $\mathbb F_2$ gives legal local rows and consistent wires at
setting $t$. Each region can be filled independently. Hence the
result satisfies (16) at $t$.

Write $K$ for a fiber of $Q_t(T_s)$ and project its members to
the triples $(a_i,b_{i+t},y_i)$, with the output still from the
source computation at $s$. For any two such triples $u,v$,
their XOR with the local **exterior** triple of $c_t$ must be
a row of the AND graph. Relative to one fixed member of $K$,
the set of differences therefore lies inside the AND graph
translated by the anchor, and contains zero. It is pairwise
closed into that translated graph under addition of two of
its members. Two different nonzero members would force the
whole plane they span into the translated graph. This is
impossible since the four AND rows have nonzero total XOR.
It follows that
$$
             |\{(a_i,b_{i+t}):(a,b)\in K\}|\le 2.                \tag{18}
$$
This conclusion holds even when the physical network has no
AND table. It uses nonlinearity of the exterior graph. For
a linear XOR output the translated graph itself is a plane.

### 5.2 Making the change of matching expensive

Let $A$ consist of independent fair bits. Independently take
$E_i$ Bernoulli with parameter $\theta=1/32$ and set
$B_{i+s}=A_i\oplus E_i$. Here $B$ without a selector subscript
denotes the second data bank. The input entropy is
$n(1+h_2(\theta))$, where $h_2$ is binary entropy.

Condition on a coset fiber and the full noise vector. By (18)
each $(A_i,A_{i+t-s})$ has at most two possibilities. When
$s\ne t$, each position occurs twice among these pairs,
including the repeated undirected edges at a half-turn.
The entropy of $A$ under this conditioning is at most $n/2$.
Indeed expand the entropy of each pair in a common order.
Conditioning each bit further on all preceding positions can
only decrease its entropy. Summing counts the chain rule twice.
Thus
$$
 \begin{aligned}
 H_s(A,B\mid Q_t(T_s)) &\le n h_2(\theta)+n/2,\\
 H_s(Q_t(T_s)) &\ge n/2\qquad(s\ne t).                            \tag{19}
 \end{aligned}
$$
The same proof for arbitrary permutations gives $m(s,t)/2$
on the right if they differ at $m(s,t)$ positions. On fixed
points use the trivial one-bit entropy bound, and apply the
pair argument on the nontrivial cycles.

For $s^{(j)}$ obtained by flipping selector bit $j$, put
$\bar B=\mathbb E_s B_s$. Equations (17)–(19) give
$$
  \mathbb E_s\sum_{j<d}\sum_v D_v(s,s^{(j)})
                  \ \ge\ d(n/2-\bar B).                         \tag{20}
$$
All $d$ levels are charged without a loss for short cycles.
If $\bar B\le(1/2-\epsilon)n$ and total change is at most $kV$,
then $V\ge\epsilon n\log n/k$. This allows arbitrarily dense
mixing within an affine part. It is superlinear for
$k=o(\log n)$. As a concrete sufficient test on singleton
regions, the direction at each table may depend on a fixed
subset of selector bits with average size $O(1)$, since each
dimension loss is at most three. Expected numbers of actual
changes may replace those subset sizes.

**Feasibility of the entropy premise.** Shift the second bank
by a linear data network at each fixed control, and use final
AND graphs. With zero data as anchor take the local spans
attained when $b_{i+s}=a_i$ for every $i$. Every wire on this
diagonal is linear in $a$ or a fixed control, and the AND
rows are $000,111$, so these are legal affine flats. Off the
diagonal, compared with the diagonal trace at the same $a$,
the changed linear data depend only on $E$. The extra output
change at $i$ is $a_i E_i$. Thus $Q_s$ is determined by
$(E,A\mathbin{\&}E)$ and
$$
                    B_s\le n(h_2(\theta)+\theta)< n/4.
$$
The strict inequality is equivalent to $2\cdot32^{32}<
2^8\,31^{31}$. The actual barrel construction in §6 attains
the displayed entropy upper bound with singleton tables,
since a final AND coset distinguishes the two off-diagonal
rows and merges the two diagonal rows. An arbitrary shift
realization need not admit these particular flats.

The proof charges correlations of **two** banks while keeping
every input pair possible. Fixing $a$ to all ones would also
give a linear shift restriction, so (16) alone cannot make a
general linear-size shift algorithm impossible by composition.
There is a separate reduction issue for decision networks. A
support checker for (16) yields ordinary shift by that pinning.
Conversely a shift checker can guess the uniquely shifted
intermediate bank, check it, then impose the $n$ AND graphs.
There is no multiplicative ambiguity overhead on accepting
inputs. The two problems have the same unrestricted order
up to linear additive cost for both positive and unit volume.

## 6. Routing, third escalation · Stress tests for coding

### 6.1 An actual coded network

For two bits $u,v$ compute
$$
            h=u\oplus v,\quad z=h\land\neg c,\quad
                  (v\oplus z,u\oplus z).
$$
This gives identity at zero and swap at one, with one shared
parity transmission. For a stride $r$ use
$u'_i=u_i\oplus(c\land(u_i\oplus u_{i+r}))$.
Successive powers of two, using the shared swap at the last
half-turn, give $b_{i+s}$. Append the ANDs of (16).
Every equation is deterministic. Equality trees for repeated
reads preserve the unique extension. Each stage costs $O(n)$,
so all shifts cost $O(n\log n)$. A single stage with the
nonlinear output costs $O(n)$.

On the diagonal of §5.2 the shifted bank at the input of any
stage still ranges over every word. Local directions of
internal mixing gates thus depend only on that stage's
control. The copies of the bank have the equality direction,
control copies have zero direction, and the final AND diagonal
is fixed. This justifies bounded change for the ordinary
barrel construction.

### 6.2 A linear-size nonlinear family with large repeated charges

Use $n=2^{d+1}$ positions, grouped in $2^d$ disjoint pairs
indexed by $j\in\mathbb F_2^d$. Swap the two second-bank bits
in pair $j$ by the gadget above with $c_j=j\cdot s$. Multiply
each resulting bit by its own first-bank bit. All parities
are generated by starting with zero and appending the old
list XOR the next selector bit at each step. The sum of list
lengths is geometric. Counting gates and all copy incidences
gives volume $O(n)$ and unit entries.

Every distinct pair of settings changes the matching on $n/2$
positions, since a nonzero linear functional is one on half
the indices. With the diagonal spaces of §5.2, (19) for
permutations and (17) require at least
$$
              n(1/4-h_2(1/32)-1/32)>0
$$
units of change for every distinct pair. Summing over bits
gives $\Omega(n\log n)$ change in a **linear** network. Thus
even a nonlinear output, small residual entropy and large
changes at every level do not bound repeated charges.
Each position here has only two possible partners. This is
not a linear-size solution for cyclic rotations, where each
position sees every partner.

A scalar permuted inner product can likewise be obtained from
a shifted bank by the ANDs and a parity tree at linear extra
cost. The scalar output cannot be used as $n$ separate
exterior triples in (18). One must justify any access to
individual products when starting from a scalar checker.

### 6.3 What remains for unrestricted routing

For a linear candidate, finding reset operations with a linear
set of distinct demands and $o(\log n)$ overlap after a
linear-cost simplification would contradict (15). Alternatively,
for (16) it suffices to obtain local spaces of residual entropy
below $(1/2-\epsilon)n$ and total change $o(V\log n)$ **in
the same representation**, or a direct substitute for this
pair of estimates. The linear controller defeats a proof from
the change counts alone. The unrestricted question has to
account for bringing many different partners to each endpoint
through the common part of the computation. The clause-cycle
simulation shows why an argument invariant only under removing
individual XOR tables cannot isolate this cost.

These tests depend on implementation details missing from the
truth table. No large constructive property of
Boolean functions useful against all polynomial circuits has
been established.


## 7. Reproduction and scope

Run from the worktree root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_32b_nonstationary_sat_and_non2cnf_routing/probe_seam32b.py)
~~~

The probe uses integers and exact fractions. It refuses optimized
mode. Its join solver propagates forced port values and branches
on remaining bits. For the physical networks it verifies incidences.
A logical CNF variable, before wiring, can occur more than twice.

* There are 208 signed-index punctured-plane CNF checks with the
  modular core and a free variable. The read-three test compiles
  a shared weighted circuit to 77 constraints and solves for all
  lifts. The probe checks the power-sum cutoff through prime 23.
* On 15 primes through 47 it infers line directions by translation
  and computes prime-exponent ranks of the extracted sums, the
  example atoms and the dyadic countermodel. These are 15, 15
  and 1. A separate split tests aperiodic profiles. Five explicit
  two-enable circuits through prime 13 are wired and solved before
  the common hidden bits are pinned for component factorization.
* The packed module is solved on 512 combinations of word banks
  and permutations with two blocks of two bits. The small test
  uses a larger dictionary than the asymptotic choice at that
  block count. A second test enumerates 720 block permutations,
  chooses six separated bit pairs and checks the projected matrix.
  The signed tensor, Gram identities and rational ranks are tested
  through six pairs. At six pairs the target has rank 63 and
  both last-position priority matrices have rank 32. The record
  example has 3,367 live records somewhere on this matrix. A
  four-pair test counts antecedents at all 16 partial relaxations.
* All 256 supports are compiled to the clause cycles and solved
  with free boundary. The weighted flag construction is separately
  checked on all eight boundary points of 14 supports including
  AND, XOR, complements and full support. The reset checks verify
  every retained local row before extracting 16 paths for the
  four-position Horn network and eight in the mixed test.
  The finite code has seven symbols and distance four.
* The four-position cyclic network gives 1,024 unique extensions
  with product outputs left free. Its cosets give 2,432 unordered
  pairs translated and checked against actual wired solutions,
  counting all ordered selector comparisons including equal ones.
  The controlled-pair family at four positions gives 512 extensions
  and 1,504 translations. The larger tests through 256 positions
  check controller values, changes and physical volume. A separate
  circuit test appends the parity tree and checks every input
  through four positions.

Finite tests certify these examples and arithmetic identities at
the indicated sizes. The asymptotic arguments are the proofs
above, with the stated restrictions on traces and local operations.
