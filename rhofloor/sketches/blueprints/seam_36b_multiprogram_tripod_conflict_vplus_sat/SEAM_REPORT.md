# Seam 36B · How much of a tripod can a SAT program change?

Stage 1. [Exact finite probe](probe_seam36b.py). The starting point is
Seam 35B, *Forcing large disagreements after conditioning on a common
record*, §§2–7. I give the arguments used here, including the changes
to its rank and normalization proofs.

## Outcome

**Unconditional superlinear volume for the full SAT vector remains
open.** Here are the new bounds and the extent to which programming
can defeat this approach.

* A single program bit can force **one connected tree** through all
  changed data and that bit. Its pruned branches must have tripod
  probability **exactly one**, even with real weights. A linear SAT
  restriction attains this requirement for every mask (§1).
* On a new packed threshold restriction, a linear join must meet the
  35B near-unit bound **between different programs**, with different
  matchings, different quadratic forms and **every mask on all $D=2k$
  data positions**. The first data word is uniform on the whole cube
  independently of the program and mask. One can use one trace per
  program in a simultaneous experiment with $2^{\Omega(R)}$ programs
  and all their pairwise comparisons (§§2–4). Here $R$ is a power of
  the block count up to logarithms. The shared sketch obstruction
  now applies at rank $(1-\sigma)2k$.
* There is a quantitative **cost of switching** (§5). Count each
  site on a single trace when it visits either row of its nearly
  forced antipodal pair. If the mean count is $D+o(D)$, almost every
  data bit must have a **distinct physical site**, fixed across
  programs, reading that bit up to a fixed sign with vanishing average
  error. The bound charges both intermittent use and departure from
  shared degree-one Fourier coefficients. A constant fractional
  deficit in the resulting budget gives $\Omega(N\log\log N)$ volume.
  Weighting all positive excesses gives a second $\Omega(N\log N)$
  criterion.
* At high rate this kind of sharing is possible. A packed parity
  restriction with growing girth attains $D+o(D)$ capacity even
  with disjoint program slices. A switched restriction has
  $2^{\Theta(N)}$ programs of a common graph, pairwise distinct data
  spaces and exponentially many choices of physical forks. Every pair
  of accepted words forces large components **in every positive
  realization**. Within each program the constructed joins pay exactly
  one unit tripod per changed data bit on **every** pair. They can reuse
  the identical pool or move a linear fraction of it (§§6–7).
* Any full-vector join can be compiled at constant cost factor, for
  any fixed $t$, so that all tripod-capable tables are equalities and
  the joint law at **any $t$ of them** is identical on all YES inputs,
  even given the old trace. Their collective signals still carry the
  computation (§8).

The upper examples in §§1, 4, 6–7 are on specified SAT restrictions.
The compiler in §8 applies to the full vector conditionally on having
a join to compile. None gives a linear implementation of the robust
threshold test.

## 1. First attempt · Can a single switch force incompatible trees?

Each binary wire has one exterior and one table end or two table
ends. A table has at most three ports. Charge every wire and table
once in $V$. A trace is an assignment of internal wires. Its weight
is the product of nonnegative table entries and the sum is the SAT
bit, so a YES instance supplies a probability law. Arbitrary topology
and ambiguity are allowed. Use three signed fixed-width indices per
clause with repetitions allowed, fixed counts at each length and
binary logs. Fixed fields may end in unary sinks. Growth bounds
concern the packed lengths specified below.

### Two local operations

Keep the unordered values of two traces on each wire. A differing
wire has an orientation given by the first value. With two changed
ports, fix their observed XOR. With one, the orientation is free.
With three, write the four antipodal products as
$u_i=T(r_i)T(\bar r_i)$, choosing representatives with first
coordinate zero. At an observed class $i$ of positive weight put
$$
 d_v=\frac{(2u_i-\sum_j u_j)_+}{u_i},
$$
and set $d_v=0$ otherwise. At most one class has positive excess.
A pair term fixing one relative XOR covers two classes, and every
two classes give such a term. For a **weighted identity**, subtract
the excess from the largest entry, place the remaining lengths
consecutively on a circle and pair diametrically opposite points.
No length exceeds half the perimeter. The lengths paired between
distinct classes give a decomposition into pair terms (omit a zero
remainder). The excess fixes both relative XORs, a tripod. No smaller
tripod mass can cover the largest entry. Conditional on the traces
choose compatible terms by weight independently at the tables. The
tripod probability is $d_v$.

For a **support argument** a stronger operation is available. Whenever
another class has positive product one may use *any* pair containing
the observed class and that class. Both orientations on either class
are supported. Thus one may eliminate every tripod with $d_v<1$
simultaneously, without a probability assertion. At a two-flip table
both orientations of the fixed XOR work. In both versions, constraints
on differing wires give components with one common reversal per
component. A consistent relative XOR system on a cycle has the same
freedom. Reversing a component preserves support of both traces.
After taking a spanning tree of a component and pruning nonterminal
leaves, $j\ge2$ remaining terminal leaves require exactly $j-2$
degree-three vertices, all genuine tripods. Treat unused ports as
separate leaves throughout.

### A rigid setting and a permissive setting

Pin $T$ true and pin the dictionary at indices $M+x$ to $[x=0]$,
$M=2^w$. Use $b=M$ clauses $(D_{X_i},B,\neg T)$, each with only
one variable address. Pin $B$ by $(\pm B,\neg T,\neg T)$, changing
just its first sign. This gives length $\Theta(bw)$. At $B=0$ only
the all-zero data are allowed, and at $B=1$ all data are allowed.
Compare any positive trace at zero in the rigid setting to any trace
of the permissive setting. A changed data end outside the component
of the sign would reverse into a forbidden rigid input. So **all**
changed ends belong to the sign component even after every support
simplification above. For $m>0$ changed data, $m-1$ pruned unit
tripods are forced. This uses no volume bound.

A binary OR tree on the data followed by the binary relation
$[\neg\mathrm{OR}\vee B]$ realizes the whole restriction. Its changed
subtree has exactly $m-1$ tripods for $m>0$. Every nonempty subset
of leaves can occur in that same tree. The probe uses the equivalent
one-word version with the changed sign directly in the data clause.
This defeats charging by the number of required leaf sets.

## 2. Second attempt · Different matchings on a common uniform cube

Use $w$ growing, a fixed integer $d\ge5$, and
$$
 M=2^w,\quad b=2^{dw},\quad n=2^{4w},\quad L=b/n,\quad
 a=\lfloor L/w\rfloor,\quad k=bw,\quad D=2k.
$$
The two data banks $X,Y$ each have $L$ labels of $n$ words of width
$w$. Write $x=(X,Y)$. Within each label choose a common uniform base
XOR shift $\tau$ of the binary block numbers. Program $P$ can follow
this shift by arbitrary swaps within disjoint consecutive pairs on
the right. Write $\pi_P$ for the resulting matching. The two possible
mates of a left word are the same unordered pair throughout. Choose
a common independent uniform $\gamma_i\in[M]$ for each left block
$i$. Program $P$ also chooses a tag $c_i^P$ from an alphabet of
size $w$ (indexed from zero). There is one further **free input bit**
$u_i$ at each block. Set
$$
 q_i^P(x,u)=Q_{\gamma_i,c_i^P}(X_i+Y_{\pi_P(i)})+u_i,\qquad
 Q_{\gamma,c}(z)=\sum_{j<l} A^{\gamma,c}_{jl}z_jz_l
$$
over the binary field. The answer $F_P$ tests whether at least $a$
labels have a one. A minimal profile has exactly one hit in each of
exactly $a$ labels. At a single program sample uniform $x$, an
independent uniform minimal profile, then the **unique** $u$ giving
that profile, and a positive trace with its actual weight.

### Exact packing

In each label use one-hot registers for the two word dictionaries,
the color/tag/bit index $(\gamma,c,u)$, and the list of legal triples
of indices $(z_L,z_R,(\gamma,c,u))$ satisfying
$Q_{\gamma,c}(z_L+z_R)+u=1$. A selected triple implies its three
dictionary entries. Use at most one guard $g_i$ per label and record
the OR of these guards. Registers use a false initial prefix, each
next prefix equivalent to the preceding prefix OR the current bit,
and a clause excluding the preceding prefix together with that bit.
Pin the final prefix for one-hot. Pad short clauses by repeating a
literal. With $T$ pinned true, add
$$
 (\neg g_i,C_{\gamma_i,c_i^P,u_i},\neg T),\quad
 (\neg g_i,D^X_{X_i},\neg T),\quad
 (\neg g_{\pi_P^{-1}(j)},D^Y_{Y_j},\neg T).
$$
Use disjoint ranges with aligned low fields, the bit $u$ least
significant in the color index and the tag immediately above it.
Consecutive guards differing in the low bit have aligned indices.
Inverting the base XOR shift after a swap still changes only that
low bit. One may reserve a power-of-two range for each dictionary
and allocate fresh auxiliaries afterwards. Sum the final guard flags
with binary adders and compare to $a$ by gate equivalences. A selected
guard supplies a real hit and conversely any hit permits the matching
triple. An inactive label can use any legal triple. This proves exact
SAT equivalence. The cost is $O(b+LwM^3+L\log(2L))=O(b)$ clauses
and $N=\Theta(k)$ bits. Each data bit occurs in just one slot.

For any two programs $P,Q$ and **any fixed physical mask**
$h\in\{0,1\}^D$, use data $x,x+h$ and independently sampled profiles,
lift bits and traces conditional on the respective data. The identity
to expand is on the **entire** $(x,u,v)$ cube,
$$
                  F_P(x,u)F_Q(x+h,v).                         \tag{1}
$$
At uniform $(x,u,v)$ the two full profiles are independent uniform
strings, even given $x$. Conditioning on minimality gives exactly the
stated sample. The bits $u,v$ are separate variables on the two
copies. Pin both in each expansion term, summing over their values.
One cannot first fix their sampled values globally and assume the
profiles stay uniform.

### A large menu with few shared tests

Put $\eta=w^{-1/16}$ and $R=\lfloor\eta a/16\rfloor$. Choose a menu
of size $2^{\Theta(b w^{-1/8}\log w)}$ whose tag strings agree
pairwise in at most $\lceil b w^{-1/8}\rceil$ places. For two
uniform tag strings the probability of at least $s=\lceil b w^{-1/8}
\rceil$ agreements is at most $\binom bs w^{-s}$, enough by a
union bound with a small constant in the exponent. Swap choices
may be arbitrary. They can differ on a constant fraction of pairs
for every two programs since the menu has size $2^{o(b)}$ and a
Hamming ball of radius $b/8$ in $b/2$ bits has exponent strictly
below $b/2$. Thus the comparisons can move $\Omega(b)$ words.
The menu and forms below precede the hardware. The common base
shifts and colors can be chosen after seeing it.

## 3. Proving the cross-program estimate

For a typical choice of common shifts and colors on **any fixed
graph**, every two distinct menu entries and every fixed $h$ satisfy
$$
 \Pr[B_t+tV/\ell<|h|-6\eta k]\le 2^{-R},
 \qquad \ell=\lfloor w/2\rfloor .                                \tag{2}
$$
Here $B_t$ counts changed **data** ends in sampled components with
more than $t$ data ends, for $2\le t\le\lfloor\log w/
(500\log\log w)\rfloor$. Differing program and lift ends may be
present. This is a bound per experiment. Simultaneity on particular
traces will be specified separately.

### Removing long or anchored groups

Apply the weighted expansion of §1 to (1). For each choice of
unordered wire pairs and local terms, pin orientations at all
differing control ends, including the lift bits. This consumes at
most $O(b\log w)$ differing ends since the common color fields agree.
Unchanged data are pinned by their pairs. The first orientation of
every changed datum is its bit of $x$. Conditional on a consistent
term before profile conditioning, remaining components have independent
fair orientation bits. This follows by summing internal orientations,
including components with no exterior ends. The product of local
coefficients is constant on all reversals. Sampling terms at a YES
pair by contribution gives precisely independent weighted traces
followed by the splitting coins.

There are two layers of $b$ tests, each on a pair of words. Each
word belongs to two tests. Call words near when two of their leaves
have distance less than $\ell$. A word has at most
$D_0=O(w2^\ell)$ near neighbors. Mark a left index if either possible
mate is near or if its possible word set (the left word and both
possible mates) intersects or comes near that of another index
having the same base color. Each physical word belongs to at most
two possible sets. The expected marked fraction is
$O(D_0/n+(D_0+1)/M)$ by uniform shifts and independent colors.
Thus except with probability $o(1)$ there are at most $b2^{-w/4}$
marks. Spoil both layers at every tag agreement of the pair being
tested and at every mark. In total $|J|=O(bw^{-1/8})$ tests are
spoiled. No union bound over the menu is needed.

Expose all components with more than $t$ data ends. Also expose
any remaining group meeting a differing control, using at least
$\ell$ wires or touching a spoiled test. Witnesses are wire-disjoint.
The number of pinned changed data ends is at most
$$
 B_t+tV/\ell+O(tb\log w)+2wt|J|.
$$
A free group has at most $t$ data slots. In any incident test its
coefficient in the XOR word is nonzero, since it can meet only one
of the two words. All tests it touches have different color/tag
pairs. This includes the two tests with the same left index. Each
group reaches at most $2t$ tests. At any one test, each offset is
used at most twice across groups.

Repeatedly delete a test with fewer than $H=\lceil w^{9/10}\rceil$
remaining slots, pinning all its groups everywhere. Use fixed tie
breaking and denote the remaining tests by $G$. Each deletion costs
at most $tH$ changed data ends. With $G_P$ the survivors in the
**first** layer, its words alone cover the still free slots, so
$$
 |h|\le B_t+tV/\ell+o(\eta k)+2w|G_P|.                            \tag{3}
$$
The error includes $2btH$. The order of all these refinements may
be chosen independently of the still free orientations.

### Simultaneous polar rank

Here are details of the rank step to account for overlaps between
the layers. Write $s_*=2\lfloor\log w/(500\log\log w)\rfloor$,
$p=\lfloor w^{3/4}\rfloor$. Choose the alternating polar forms so
that for any one through $s_*$ distinct colors (including tags), the
following holds. In each color take two lists of $3p$ vectors each
of weights $1$ through $s_*$, with disjoint supports within each
list. Sum the corresponding cross pairing matrices over the binary
field. The result has rank at least $p/2$.

Indeed choose independent uniform alternating matrices. In the first
color take $p$ independent rows and extend by $p$ columns from the
column list to $2p$ independent vectors. On those indices a change
of basis gives a uniform binary $p$ by $p$ matrix, still uniform
after adding the other colors. Rank below $p/2$ implies a left kernel
containing a subspace of dimension $r=\lfloor p/2\rfloor$. At most
$2^{r(p-r)+r}$ such subspaces exist by counting ordered bases and
each costs probability $2^{-rp}$. The log number of choices of lists
and colors is $O(s_*w+p s_*^2\log w)=o(p^2)$. This proves existence
simultaneously.

For every nonempty $S\subseteq G$ the polar matrix of the sum of
its tests in the remaining free variables has rank at least
$$
                             \sqrt w\,|S|.                         \tag{4}
$$
To see this, put $s=2t$. At each $i\in S$ start with all its variables
and core $\{i\}$. While another test outside the core occurs in at
least a fraction $1/(8s)$ of that list, adjoin it to the core and
keep just the variables reaching it. Every retained variable touches
the core. At most $s-1$ additions occur and the final length satisfies
$L_i\ge(H/s)(8s)^{-s}\ge w^{0.87}$ for large $w$. By the stopping
rule each retained variable meets fewer than $L_i/8$ competitors
off the core. At least $L_i^2/2$ ordered distinct pairs meet
exactly there.

Color tests independently green, red or blue with equal probability,
and variables independently red or blue with equal probability.
Use a core if entirely green. For its rows take retained red variables
with all outside tests red, and for columns the analogous blue ones.
The product of list lengths divided by $L_i^2$, set to zero on
ineligible cores, has expectation at least $\lambda_0=3^{-2s}/8$ by
the preceding pairs. With probability at least $\lambda_0/2$ both
lists have length at least $\lambda_0 L_i/2$. Choose a coloring
successful at $\lambda_0|S|/2$ or more centers.

Greedily retain disjoint successful cores. A test belongs to at most
$2ws/w^{0.87}$ such candidate cores, since each needs $w^{0.87}$
variables there, each variable counts at at most $s$ centers, and
there are at most $2w$ variables there. One selection eliminates at
most $2s^2w^{0.13}$ candidates. At least $w^{-0.17}|S|$ centers
remain for large $w$. Thin each list to disjoint offset supports
at all core tests simultaneously. One selection deletes at most
$s+1$ candidates since there are at most $s$ slot incidences and
one competitor per offset. As $\lambda_0=w^{-o(1)}$, at least
$3p$ entries survive on each side.

Rows and columns at one center meet exactly on the core. Across
retained centers they cannot meet, by disjoint green cores and
opposite outside colors. No chosen variable can be reused across
cores. Thus the minor **after summation** is block diagonal, each
diagonal block contributed by the core intersected with $S$. It
contains its center, and its colors are distinct by the short
witness property. The list guarantee gives $p/2$ rank there, proving
(4). Translations, pins and lift values affect only affine terms.

### Fixing the entire second profile

Write $\mu_S$ for the mean sign of the parity of the tests in $S$
on the free orientations of one term. Squaring a quadratic bias by
averaging translations kills every direction outside the polar
kernel. Hence $|\mu_S|\le\lambda^{|S|}$ for $\lambda=2^{-\sqrt w/2}$.
Moments factor between components of the graph joining tests
sharing variables. Its maximum degree is at most $\Delta=4wt$.

For any prescribed values $z$ and subset $S$ of survivors set
$$
 Z(S)=2^{|S|}\Pr(q_S=z_S)=
 \sum_{T\subseteq S}(-1)^{\sum_{i\in T}z_i}\mu_T .
$$
Induct on size to get $Z(S)>0$ and
$|Z(S)/Z(S\setminus i)-1|\le4\lambda$. Start at $Z(\varnothing)=1$.
Group the difference by the connected component $C$ containing $i$
in $T$. Each summand is the signed moment on $C$ times
$Z(S\setminus N[C])$. Dividing the latter by $Z(S\setminus i)$
costs at most $(1-4\lambda)^{-(\Delta+1)|C|}\le2^{|C|}$ by induction.
There are at most $\Delta^{2(j-1)}$ possibilities for a connected
$j$-set through $i$, by traversing a spanning tree and returning.
The sum of errors is at most $2\lambda/(1-2\Delta^2\lambda)\le4\lambda$.
Thus changing one survivor while keeping **every other bit in both
profiles** fixed retains at least a fraction
$\rho=(1-4\lambda)/(1+4\lambda)$ of term mass.

Let $c_j,I_j$ be the coefficient and indicator of a refined term,
including all exposed choices. Its weight at a profile pair $(p,q)$
is $2^{2b}c_j\Pr(I_j=1,\text{profiles}=(p,q))$ on the uniform cube
of (1). The weights sum to the product of the answers. On a minimal
pair every hit lies at a deleted test. Otherwise removing it would
yield positive mass at a NO pair. A deleted test is constant in the
term because all its variables were pinned.

Fix the minimal second profile. In any term with at least $\eta b$
first survivors in inactive labels, add one first hit in each of
$R$ distinct such labels. There are at least $(\eta b/2)^R/R!$
choices since $Rn\le\eta b/2$. The resulting mass is at least
$\rho^R$ times the initial mass per choice. At the result the
deleted first hits recover the starting profile, so each term at
each result is charged at most once. With $P_j=\binom Lj n^j$
the fraction of initial mass in such terms is at most
$$
 \frac{P_{a+R}}{P_a}\frac{R!}{(\rho\eta b/2)^R}
 \le\left(\frac{2R}{\rho\eta(a+1)}\right)^R\le2^{-R}.              \tag{5}
$$
Active labels contribute at most $an\le b/w$ survivors. Equation
(3) proves (2), also after averaging the second profile. This step
uses Boolean normalization. A support-only cover could pay for one
result with many units of weight.

## 4. Near-unit sites before the coins are drawn

Fix $0<\epsilon<1$ and $0<\delta\le1/2$. Let $U$ count sites with
$d_v>1-\delta$ on the actual pair of traces. There is a sufficiently
small constant $c_{\epsilon,\delta}>0$ such that
$$
 V\le c_{\epsilon,\delta} k\log w
 \quad\Longrightarrow\quad
       \Pr[U<|h|-\epsilon k]\le2^{1-R}.                            \tag{6}
$$
For the number of sampled tripods the same conclusion with $2^{-R}$
holds for $V\le c_\epsilon kw$. Indeed use $t=\lceil16/\epsilon\rceil$
and the lower bound $(1-2/t)B_t$ from pruning in (2).

Here is the transfer for (6). Prescribe the tripod at a site counted
by $U$ and a most likely nontripod elsewhere. Every prescribed choice
has probability at least $p=\delta/3$ conditional on the traces,
since the residual pair part at an observed class uses at most three
pairs. At zero or one differing ports use the free term. If the
event in (6) holds, at least $\epsilon k/2$ changed data ends in
the prescription must be in components of at most $t$ data ends,
by the same pruning inequality and $|h|\le2k$.

These give at least $\epsilon k/(2t)$ components. With
$r=\lceil12tV/(\epsilon k)\rceil$, at most $3V/r$ components touch
more than $r$ tables. Greedily take a family of short components with
disjoint table sets. Each choice removes at most $3r+1$ candidates,
so there are at least $\epsilon k/[4t(3r+1)]$ choices retained.
Each component persists if its own tables realize the prescription.
These events are independent given the traces and have probability
at least $p^r$. Choose $c_{\epsilon,\delta}$ so
$r\log(1/p)\le(\log w)/32$ for large $w$. The mean number of
successes is $\Omega_{\epsilon,\delta}(kw^{-1/32}/\log w)$, much
larger than $\eta k$, and variance is at most the mean. With
probability at least $1/2$ more than $7\eta k$ successes occur.
Since $tV/\ell=o(\eta k)$ this contradicts the good event in (2).
Integrating gives (6).

The same proof bounds the probability of a shortfall in the **minimum**
of $\sum_C(j_C-2)_+$ over all compatible prescriptions with each
local probability at least $p$, where $j_C$ counts data ends. Use
a minimizing prescription conditional on the traces. The minimum
is at most $U$ by the displayed rule. Other allowed prescriptions
may use tripods of smaller excess. This distinction matters when
identifying particular physical sites. At $V=O(k)$ the proof still
works for $\delta=w^{-o(1)}$ tending to zero, since $r$ is bounded
for each fixed $\epsilon$.

### Simultaneous comparisons and rank

Choose up to $2^{R/4}$ distinct programs, one fixed translation
$h_P$ per program, and a single uniform $x$. Draw one profile and
trace independently per program given its data $x+h_P$. With failure
probability at most $2^{1-R/2}$ **all pairs of those very traces**
meet (6)'s lower bound with $h=h_P+h_Q$. Use the union bound and
the uniformity of $x+h_P$. No resampling of a trace for its next
comparison is needed. The statement permits arbitrary translations
fixed before $x$. It gives no all-masks guarantee for a trace selected
after seeing the samples.

Now let the one-trace law choose a uniform menu entry and the
sample from §2. A record of at most $s\le b^{1-\xi}$ bits, $\xi>0$,
can be any function of the program, input and trace. For each record
$j$ fix a binary matrix $A_j$ on **all $D$ coordinates** of rank at
most $(1-\sigma)D$, $0<\sigma\le1$. Choose $4/d<\xi$.
Suppose between every two positive traces at **distinct** menu
entries with the same record and the same $A_jx$ there are at most
$\alpha D$ near-unit sites, where $0<\alpha<1/2$ and
$H_2(\alpha)<\sigma/2$. Then
$$
                         V=\Omega(N\log\log N).                    \tag{7}
$$
If the count instead bounds every site of positive excess, the
conclusion is $\Omega(N\log N)$. One sufficient hypothesis fixes
one port at each capable site from the common information, outside
the allowed exceptions.

Indeed take a most frequent record $j$ and an independent uniform
mask in $\ker A_j$. Choose the two menu entries independently.
Conditional on the common sketch, the data are independent uniform
coset members. Thus the probability both records are $j$ is at least
$2^{-2s}$ by the second moment. Subtract the reciprocal menu size
for equal programs and at most $2^{(H_2(\alpha)-\sigma)D}$ for
$|h|<\alpha D$ (use the binomial ball bound). For a strict gap,
use a slightly larger radius $\alpha'>\alpha$ still satisfying
the entropy inequality. The remaining probability dominates
$2^{1-R}$ because $R=\Theta(b^{1-4/d}/w^{17/16})$. Apply (6)
or its sampled version with a fixed smaller shortfall. This costs
the sketch rank once. A different sketch for each program would
require the corresponding information to be shared in the record.

### Testing the need for robust forms

Drop the high-rank condition. Take $Q_0(z)=z_0z_1$,
$Q_1(z)=z_0z_1+z_1$ and choose the two tags independently per block.
Use a fixed base matching and disjoint programmed swaps, private
lift bits and the packed threshold as above. For growing words use
these same two low coordinates. A selected swap uses two ANDs and
an OR per output coordinate, with equality trees for all reads.
XOR, a controlled quadratic and a lift XOR finish a block. Summing
label hits by ordinary gates costs $O(b+L\log(2L))$. The compiled
unit join has volume $O(N)$ and exact normalization by forced
extensions. Every tag can change the predicate and swaps move
actual partners. Ignored high bits have no reason to branch.
The probe tests the two-bit instance against its formula, including
changes of both programs in one comparison. Thus the number of
programs and freedom of the lift bits alone cannot prove (6).

## 5. Third attempt · Can the same sites change their meaning for free?

Here the one-trace law is uniform over the menu as in §4. The same
analysis works on a subcollection of size at least $2^{R/4}$.
For each table having a class with $d>1-\delta$, choose signs on
the two rows of that class, once for the hardware. Give a trace
the label $s_v\in\{1,-1,0\}$ at that site, zero off the two rows.
Other tables have label zero. Put
$$
 a_v=\mathbb E|s_v|,\quad g_v(x)=\mathbb E[s_v\mid x],\quad
 W_v=\sum_{i=1}^D\left(\mathbb E[s_v(-1)^{x_i}]\right)^2,\quad
 A=\sum_v a_v.                                                      \tag{8}
$$
The label expectation includes the program, profile and trace
randomness. In particular a program-dependent sign cannot be
factored out of $W_v$. At a site the event counted by $U$ is exactly
that the labels are nonzero and opposite.

Use independent programs, profiles and trace draws conditional on
$x,x+h$ with the coordinates of $h$ independently one with probability
$3/4$. At linear volume (6) implies $\mathbb E U\ge3D/4-o(D)$.
The loss for equal programs is bounded by $D$ times the reciprocal
menu size. On the uniform cube a character indexed by $S$ has
correlation $(-1/2)^{|S|}$ between these data, and distinct characters
have zero cross moment by uniform translation. For
$f_v(x)=\mathbb E[|s_v|\mid x]$ the opposite probability $p_v$ obeys
$$
\begin{aligned}
 2p_v &= \mathbb E[f_v(x)f_v(x+h)-g_v(x)g_v(x+h)]\\
 &\le a_v^2+\tfrac14(a_v-a_v^2)+
        \tfrac12 W_v+\tfrac18(a_v-W_v).
\end{aligned}                                                       \tag{9}
$$
Indeed $\|f_v\|_2^2,\|g_v\|_2^2\le a_v$ by conditional averaging.
For the first term every nonconstant multiplier is at most $1/4$.
For the negative of the second the maximum is $1/2$ on singletons
and at most $1/8$ elsewhere. Summing gives
$$
 \boxed{\displaystyle
 A\ \ge\ D+\tfrac12\sum_v a_v(1-a_v)
              +\tfrac14\sum_v(a_v-W_v)-o(D).}                     \tag{10}
$$
For fixed $\delta$ a deficit of $\epsilon D$ in (10) before the
$o(D)$ implies $\Omega_{\epsilon,\delta}(N\log\log N)$ by the
constant-shortfall form of (6). This holds for a typical family of
common shifts and colors where (2) holds. If a structural premise is
given on a constant fraction of base choices, there is such a family
among them. A site active with probability one but with fresh fair
sign independent of data pays at least $1/4$ in the last sum per
unit of activity. Both penalties also apply to the same graph when
the individual programs use different encodings.

### A weighted form with a larger volume range

For each site with positive excess let $\beta_v$ be its conditional
tripod probability on its exceptional antipodal class and now define
$s_v$ on that class even if $\beta_v$ is small. Take $\beta_v=0$
elsewhere. The **sampled** tripod expectation is exactly
$\sum_v\beta_v p_v$. Applying (9) with those labels gives
$$
 \sum_v\beta_v
 \left[a_v-\tfrac12a_v(1-a_v)-\tfrac14(a_v-W_v)\right]
                      \ \ge\ D-o(D)
$$
when $V=o(kw)$. Indeed (2) and pruning give the sampled expectation
bound with any fixed fractional loss for all sufficiently large
widths. A fixed fractional deficit forces $V=\Omega(N\log N)$.
The endpoint result below uses the unweighted near-unit criterion.

### Stability at the lower endpoint

Suppose $V=O(N)$ and $A\le D+o(D)$. Both penalties are $o(D)$.
Sites with $a_v\le1/2$ have total activity $o(D)$. The others
number $D+o(D)$ and have total $\sum(1-W_v)=o(D)$. Except for
$o(D)$ of them, $W_v=1-o(1)$ uniformly, by a vanishing threshold
chosen sufficiently slowly.

For completeness, let $L(x)=\sum_i c_i(-1)^{x_i}$ be the degree-one
projection of $s_v$ with $c_i$ from (8). Then
$\mathbb E(s_v-L)^2=a_v-W_v=o(1)$ and
$\mathbb E L^2=W_v=1-o(1)$. Since $|s_v|\le1$, Cauchy gives
$\mathbb E|L^2-1|=o(1)$. Expanding the sixth moment and bounding
even-index terms by the sum over pairings gives
$\mathbb E L^6\le15(\sum c_i^2)^3$. Thus
$\mathbb E(L^2-1)^2=o(1)$ by Cauchy between the first and third
absolute moments. But
$$
 \mathbb E L^4=3(\sum c_i^2)^2-2\sum c_i^4.
$$
Consequently $\sum c_i^4=1-o(1)$, forcing some $|c_i|=1-o(1)$.
Its signed bit equals $s_v$ with probability $1-o(1)$, counting
zero as an error.

Take the **fixed mask** of all coordinates missing from this list
of readouts. The selected sites can be opposite only on a readout
error at one of the two endpoints. Its expected total is $o(D)$
by the uniform marginal laws. The discarded sites contribute at
most their total activity $o(D)$. The independent-program version
of (6) forces this mask to have size $o(D)$. Dropping duplicates
therefore matches $D-o(D)$ different bits to distinct sites with
$o(D)$ total error. The signs and sites are fixed across the menu.

This proves a common coordinate system at tight capacity. It leaves
room for many additional signals at $A=CD$ with larger constant $C$.
Even exact sharing does not force a common *connection* between
those sites, as the next two constructions demonstrate.

## 6. A sharp test of common coordinates

Here and in §7 use the following SAT packing. Given a predicate on
$W$ address bits, pin $T$ true and pin $D_z$ at index $2^W+z$ to
the predicate by fixed triples. Use $B=2^W$ clauses
$(D_{Z_i},\neg T,\neg T)$ with disjoint variable address positions.
The answer is the product of the memberships. The length is
$\Theta(BW)$ and a linear cost per word suffices for a linear join.
There is no free external advice in a varying dictionary. For each
width it is fixed once and for all programs.

We need connected simple bipartite graphs of even degrees, girth
$g$ tending to infinity and $v=o(m)$ for $m$ edges and $v$ vertices.
Here is an elementary existence proof. On two equal parts with $l$
vertices each greedily add edges subject to maximum degree $d_0$
and girth at least $g$. Take $l$ much larger than $d_0^{g+1}$
for growing $d_0,g$. If one vertex on the left is unsaturated,
all unsaturated right vertices are within distance $g$, or an edge
could be added. Thus there are at least $(l-O(d_0^{g+1}))d_0$
edges, also true if the left side is saturated. In each component
delete a subset of a spanning tree having exactly the old odd-degree
vertices as odd boundary. Solve from the leaves inward, using even
total boundary at the root. This deletes fewer than $2l$ edges.
A component of at least the resulting average degree has the required
properties. Its maximum degree is at most $d_0$ and $m/v=\Omega(d_0)$.
Use such a graph $G$ below.

Consider the binary cycle space, even incident parity at every
vertex. Its dimension is $m-v+1$ since the nontree bits are arbitrary
and there is a unique assignment on a spanning tree completing them.
Every nonzero word contains a cycle and has weight at least $g$.
All ones belongs to the space.

For any code of minimum distance $g$ used in the packing, in **any**
positive realization compare any two accepted words on all exterior
coordinates. After the support split of §1, a component meeting
between one and $g-1$ changed exterior positions could be reversed
alone to produce an illegal word in at least one address. Therefore
for $m'$ changed positions there must be at least
$$
                          (1-2/g)m'                               \tag{11}
$$
**pruned unit tripods**. This also applies to any positive expansion
into independent reversal groups on this cube. Every nonempty group
must meet distance. This is a statement about the external predicate,
so summing away a redundant factor cannot eliminate it.

A useful rank consequence holds even with ambiguity. At each site
having exactly one positive antipodal class, record its sign on
the two rows and a wildcard otherwise. The subcubes obtained by
completing all wildcards for two traces of **distinct** accepted
inputs are disjoint by (11) for $g>2$. At least one opposite sign
is required. Fix one trace per input with $a(x)$ nonwildcards.
Then $\sum_x2^{-a(x)}\le1$, so the mean $a(x)$ for uniform accepted
inputs is at least the log of their number. This holds also after
averaging arbitrary conditional choices of traces. In particular
a record determining a port of every possible unit tripod separates
the inputs. This argument has no linearity hypothesis.

### Disjoint programs and arbitrary masks

Take $W=m$ and use $G$'s cycle space. Use the tree positions as
program bits and the chords as data. All $D_0=B(m-v+1)$ data bits
are free when the program is filled in by tree completion. Any
mask on those bits is possible, changing at most $B(v-1)=o(D_0)$
further positions. Distinct feasible programs have disjoint data
slices. In fact there are $2^{\Omega(Bv)}$ programs. The tree
completion map has the same rank as the incidence matrix of the
chords since the tree realizes each even boundary uniquely.
The chord graph has at least $2(m-v+1)/d_0$ nonisolated vertices.
On each nontrivial connected component the incidence rank is the
number of vertices minus one by tree completion. Hence the rank
is at least $(m-v+1)/d_0=\Omega(v)$ per word.

Use just one ternary equality for each address position, feeding
the two vertex parity checks. Implement a check with partial XORs
and a final parity constraint (binary equality at degree two). All
intermediate values are forced, the join is exact and its volume
is linear. Only the $Bm$ equalities admit tripods. On **every**
pair, the actual tripod count is exactly the exterior Hamming
distance. All branches are at common coordinates. The single-trace
count is $Bm=D_0+o(D_0)$, each chord is read perfectly and (11)
is within relative $2/g$ of the raw count. This attains the leading
capacity and pruning constants of the preceding tests on a different
SAT restriction. It does not show tightness of the two penalty
coefficients in (10).

## 7. Fourth attempt · Force genuinely different computation on the forks

Disjoint slices might just change a syndrome. We now change which
checks the data reach. Use the same graph and tree, fix a chord $f$,
and take **three** address bits per edge, $p_e,x_e^0,x_e^1$. Thus
$W=3m$. Require $p$ to be a cycle word with $p_f=0$. The other
$m-v$ chords freely program the word. Set
$$
 \theta_e=0\text{ on the tree},\qquad \theta_f=1,\qquad
 \theta_e=p_e\text{ on the other chords}.
$$
Make two copies (sheets) of each vertex. For edge $e=(l,r)$ from
left to right, $x_e^j$ joins $(l,j)$ to $(r,j+\theta_e)$.
Require even parity at all vertices of this two-sheet graph.
Call its data kernel $K_p$.

Tree edges connect each sheet and the fixed twist joins the sheets.
The graph is connected and has girth at least $g$ since a simple
cycle projects to a closed walk without immediate backtracking,
which contains a cycle. Each $K_p$ has dimension $2m-2v+1$ and
contains all ones. If two accepted addresses differ in program,
their program distance alone is at least $g$. At fixed program
the data distance has the same lower bound. Hence (11) applies
**also across programs** and even at parameter settings where the
kernels intersect. Over the $B$ blocks there are $2^{B(m-v)}$
programs and $2^{B(3m-3v+1)}$ accepted inputs. Both data and total
rate tend to one in their respective widths.

### How incompatible are the kernels?

Write $s_e=x_e^0+x_e^1$. Summing sheet constraints makes $s$ a
base cycle word. Given $s$, write $y_e=x_e^0$. At left vertices
the parity of $y$ must be zero, and at a right vertex it must be
$\sum_{e\ni r}\theta_e s_e$. These demands have a solution precisely
when $\theta\cdot s=0$, by the tree completion argument for prescribed
boundary. They then have equally many solutions for every feasible
$s$. In particular on the projection of $K_p$, all chord bits of
$s$ except $s_f$ are free and $s_f$ is determined.

For $p'$ different, at each right vertex incident with a changed
switch, an additional independent equation is required,
$$
               \sum_{e\ni r}(\theta_e+\theta'_e)s_e=0 .
$$
These equations are on disjoint nonempty sets of the free chords.
Conversely they suffice. If $J(p,p')$ counts those right vertices,
$$
 \frac{|K_p\cap K_{p'}|}{|K_p|}=2^{-J(p,p')}.                       \tag{12}
$$
Thus every program has a distinct kernel. The difference can be
large even though the kernels share the zero and complement pair.
For example choose a subfamily of size $2^{\Omega(Bm)}$ with
pairwise chord distance $\Omega(Bm)$, by greedy deletion of binary
balls of relative radius $1/4$. Then the total $J$ over words is
$\Omega(Bm/d_0)$ for every two programs. This diverges. A linear
codimension in $Bm$ would be incompatible with rate tending to one.

### Three exact implementations

Check $p$ by equality trees and parity gates with a pin at $f$.
An elementary controlled path uses the ternary relation
$$
                   R_i(a,b,c)=[a=b]\,[c=i\ \text{or}\ a=0].
$$
Split a bit $x$ by $x=u_0+u_1$ and put $R_i(u_i,v_i,c)$ on each
path using separate reads of $c$. The disabled path is forced to
zero on both ends and the enabled one transmits $x$. Thus all
internal bits are unique. Two such splits and crosswise XOR of
the outputs implement a controlled swap. At fixed control the
differing edges follow just the selected path, with no three-flip
at any $R_i$. This avoids dead data copies.

In the first implementation give each $x_e^j$ one equality fork.
Send one leg to the left check, the other through the switch on
the right (wire fixed connections directly). Ternary parity graphs have
no complementary rows. At fixed program **only those original
forks** have three flips and they do so exactly on the changed
coordinates. The complementary data pair uses the identical $2Bm$
physical sites for every program. Every one of the $2^{B(m-v)}$
choices of connections actually changes the accepted data space
by (12). Even a sketch restricted to a fixed $K_p$ and determining
the fork values needs rank at least $B(2m-2v+1)$, using product
notation for the packed kernels.

In the second implementation, first split each $x_e^j$ under
$p_e$ by the controlled path above. Give each path its own equality
fork and XOR the two left legs together and the two right legs
together. Feed those two results to the same checks and switches
as before. At fixed program exactly the selected fork fires on
each changed bit. For complementary pairs the symmetric difference
of the two physical fork sets at programs $p,p'$ has size
$4|p+p'|$ over the physical program words. The separated family
above moves a linear fraction. On mixed-program pairs the control
forks and path gates can themselves branch. The one-per-bit equality
is asserted within programs. Equation (11) holds without that
qualification. All realizations described here have linear volume,
unique extensions on YES and no extension on NO.

The second implementation has a removable selector. In the **third**
one use the selected forks themselves to perform the actual switch.
Leave tree and fixed-twist edges as in the first join. On a switchable
chord split each $x^j$ by $p_e$ and fork each path $i$. Send its
left leg to sheet $j$ and its right leg to sheet $j+i$, XORing the
two arrivals at each destination. This directly realizes the required
matching. There is no further swap. Each alternative fork now has
a different right destination. At fixed program there is still just
one tripod per changed bit. For complementary pairs the fork sets
move by four times the Hamming distance on the **free chords**.

In particular choose the separated family above. Every pruning to
trees connecting all changed ends discards at most $2(2Bm)/g$ of
the actual tripods in each complementary comparison by (11).
The third implementation thus has $2^{\Omega(N)}$ different **pruned**
sets separated by $\Omega(N)$ sites, even with adversarial pruning.
In the first implementation the same bound on deletions keeps all
such prunings within $o(N)$ of a single set. Both compute exactly
the same predicate on all programs. No particular physical site's
necessity in a minimum-volume realization follows.

## 8. Fifth attempt · Learn the program from several sites together

One might try to detect the selected computation by more local
observations, allowing a bounded number of sites at arbitrary
distances and arbitrarily many programs. There is a general limit
on such tests.

**Compilation theorem.** Fix $t\ge1$. For any nonnegative trivalent
join of volume $V$ there is an equivalent one of volume $O((t+1)V)$
with the same exterior wires. All possible tripod sites are ternary
equalities. Given any positive original trace, the joint law of the
rows on any $t$ of those sites is independent of that trace and of
the original input. The set queried can be chosen adaptively using
prior answers and independent randomness. The construction preserves
the weight of each old trace after summing its extensions.

**Proof.** Work separately at each table, and independently at each
of its incident ports. For the incident bit $x$ generate $t$ fair
independent pads $r_1,\ldots,r_t$ by unary weights $1/2$. Form
$r_0=x+\sum_{i=1}^t r_i$ by a chain of XOR gates. Give each pad
an equality fork for its chain read and its subsequent reads.
All reads of the $t+1$ shares use separate leaves of equality trees.
Every $t$ distinct shares are uniform independent bits conditional
on $x$ since the full list is uniform subject to its XOR. Repeated
reads give identical rows, a relation independent of $x$.

For a table $T$ of arity $a\le3$ and maximum $M_T>0$, use one check
per row $z\in\{0,1\}^a$. Reconstruct the incident bits anew for
each check by private XOR chains on the shares. The check has entry
one on every row except $z$, where it has $T(z)/M_T$. Pay the
constant $M_T$ once, for instance in one pad's unary factor. Such
a ternary check has antipodal products $(1,1,1,\lambda)$ in some
order with $0\le\lambda\le1$, so it has zero excess. XOR has none
either. Arity zero constants and identically zero tables may be
treated directly. This gives precisely the required product for
each old row. All new internal wires are forced given the pads
and old wires, and summing the uniform pads proves the claim.

Every possible tripod is now in a share copy tree. Its observed
row is simply the share repeated three times. At most $t$ distinct
shares per port are seen, and different port sharings are independent
given all old values, even on opposite sides of a common wire. This
proves the joint law statement. For adaptive tests condition on a
random seed and use the fixed-list law along each possible transcript.
For independent lifts of multiple traces it also gives the joint
law of comparisons at up to $t$ sites per trace. Each individual
site has comparison probability $1/2$ for an actual tripod,
regardless of the programs being compared.

The bound on observation order is material. On a ternary table all
$t+1$ shares of a port have copy sites and their XOR gives the old
port exactly. The rows at larger sets of sites can carry high rank.
The argument does not hide nontripod rows, the choice of a pruned
tree, or the result of following a changed path. It also does not
claim independence when observations are chosen using hidden trace
values. These are possible sources of additional lower bounds.

### The remaining question

For any fixed $t$, superlinear volume on the full vector is
equivalent to superlinear volume even when testing only the compiled
class above. One direction uses inclusion and the other the constant
factor compilation. Thus a fixed-order statistical distinction of
tripod rows between programs cannot be necessary for a linear join.
The example with switching proves that even essentially maximal
pruned branching, near-full data rank, and exponentially many
different kernels can coexist at linear cost. Equation (10) forces
shared coordinates when close to capacity. It does not cap the
number of additional copies, and the two-sheet example actually
switches connections between fixed coordinates.

What is missing is a bound on **how the joint signals can be
connected to realize the whole collection of SAT predicates**,
even after the permitted local changes in §4. On the robust
threshold family, the graph must work for typical base shifts and
colors, for all members of the menu with the two-layer rank property,
and for the actual zero and unit weights off the sampled profiles.
The cycle examples supply different predicates. The compiler supplies
no new way to compute the original predicate. No argument above
excludes the remaining linear joins, or proves their existence.

## 9. Exact finite checks

From the worktree root run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_36b_multiprogram_tripod_conflict_vplus_sat/probe_seam36b.py)
~~~

The probe requires assertions, uses integer and rational arithmetic
and checks the physical port incidences. Fixed exterior sinks are
counted in bulk and fixed headers omitted. A deterministic gate
has just one extension. The controlled split has a separate
four-internal-bit exhaustive uniqueness check. Division of a
positive trace into orientations is tested separately from computing
the Boolean contraction.

* Of 256 ternary supports, 108 have a single supported complementary
  class. Of $5^4$ product lists, 140 have positive excess. All
  residual pair decompositions are checked. The six-data-bit
  switch has 65 ones, 63 zeros and volume 3,172. All comparisons
  against the rigid input attain the tree bound.
* On the two-block, one-label test the probe builds the prefix
  clauses, checks their truth tables and projects legal triples by
  enumerating the selected guard. It verifies 6,144 ones and 2,048
  zeros at volume 16,105 and checks 1,024 comparisons across tag
  and matching changes. The raw fork counts range from 7 to 17,
  including control changes. The finite forms do not satisfy the
  growing rank guarantee.
* A separate overlapping two-layer example enumerates the 4,096
  assignments to four three-bit words. It checks the polar ranks
  of all 15 nonempty sums and the squared biases. Ranks are 2, 4
  and 6 and the minimum adjacent profile ratio is $1/7$. For two
  independent priority partitions on five two-block labels at
  threshold two, the one-, two- and three-hit extensions charge
  3,200, 3,200 and 1,280 results with no duplicate parent for a
  fixed term. The spectral inequality checks all 6,561 pairs of
  partial sign functions on two bits with independent fair programs.
  Exactly four nonzero cases attain the unpenalized bound, the
  common signed coordinates.
* The unswitched §6 cycle test on $K_{2,4}$ has eight ones, 248
  zeros, eight tree programs and volume 15,506. All 28 pairs use
  exactly the forks of the changed positions.
* Use $K_{2,4}$ in §7, numbered first by the left endpoint, tree
  edges 0 through 4, fixed twist 5 and switches 6 and 7. There
  are four legal programs of eight bits and 16 data bits. On each
  of the 256 physical program patterns the probe contracts all
  65,536 data lanes by bitwise intersection of the actual unit
  tables. Invalid programs are all zero by their own parity or pin
  checks. For valid programs it independently generates the addressed
  dictionary pin from the lifted incidence equations. This keeps
  the $2^{24}$ fixed unit clauses implicit. Each graph has 128 ones
  and 16,777,088 zeros. The variable parts have volumes 190,
  510 and 210. The full volumes with bulk sinks are 2,617,246,150,
  2,617,246,470 and 2,617,246,170. The asymptotic packing uses
  many words to amortize the dictionary, while this finite test uses one.
* Every accepted trace is checked individually as well. Each
  implementation has 1,984 within-program pairs and 6,144 mixed
  pairs. The smallest component meeting the exterior has four ends.
  Pairwise kernel intersections have size 8 or 16 out of 32.
  Complementary fork sets at different programs have symmetric
  difference 0 in the first implementation, 16 in the second and
  4 or 8 in the third. Equation (12) and all three movement formulas
  are checked separately on every program pair.
* A weighted three-port implementation of OR uses a hidden bit
  with first probabilities $1/5,2/7,3/8$ on the three YES rows,
  and zero weights on both extensions of the NO row. OR is the SAT
  bit of one clause with two independently signed copies of a true
  variable and a false filler, using a positive sign for bit one.
  The order-two compiler has 69 possible tripod sites and volume
  339 including the closing unary. The probe contracts 512 padded
  assignments as fractions, obtains exactly 0 or 1, checks all
  2,346 two-site laws conditional on each positive old trace and
  recovers each old port from three sites.

The finite checks exercise the constructions and the counting
identities. The asymptotic claims rely on the proofs above.
