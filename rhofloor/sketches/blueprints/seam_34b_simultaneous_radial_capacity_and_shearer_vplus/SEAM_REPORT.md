# Seam 34B · What a shell can remember and what a pair of traces must join

Stage 1. [Exact finite checks](probe_seam34b.py). All inequalities below
are proved here except for the prior lower bound identified as 33B (6).
We use its experiment, not its proof.

## Result

* **A linear cost counterexample to pure simultaneous capacity.**
  A trivalent, normalized parity construction gives perfect recovery of a
  source on *every* small surrounding surface. Even its individual code
  wires can all be made independent of the entire data vector. On the
  33B experiment the code alone contributes $(k-1)R/2$ bits in total.
  It works on the exact fixed-matching SAT matrix, including all its zeros,
  and on a different SAT restriction with the same common input law for
  all shifts and the same far designated pairs. The latter has extra YES
  inputs. We do **not** implement the original variable-matching matrix in
  linear volume.
* **A new SAT volume versus branching theorem.** Use a different packed
  restriction of the same decision vector. In two complementary inputs
  draw independent traces with the actual weights. Consider the connected
  components of wires on which they differ. Let $B$ count data ends in
  components with at least three data ends. For a single specified test law,
  $k=\Theta(N)$ and $l=\lfloor(\log b)/6\rfloor$,
$$
           \boxed{\qquad \mathbb E B+2V/l\ \ge\ (1-o(1))k .\qquad}       \tag{1}
$$
  The leading constant one is sharp for the positive expansions below.
  A stronger version allows local probabilistic splitting of the
  components, or any positive expansion in §4. In particular
  $\mathbb E B\le(1-\epsilon)k$ implies $\Omega_\epsilon(N\log N)$
  volume with **arbitrary topology, real nonnegative weights and ambiguity**.
  Neither separator width nor a bound on the number of changed wires nor
  independence of marginal cut bits is required. There is a purely local
  sufficient condition in §8. The theorem allows an arbitrary cyclic
  computation on data invariant under the complementary change.
* The proof uses independent orientations *after* a common conditioning,
  a block quadratic test, and a uniform comparison of all adjacent
  profiles. Small **unconditional** bias of each test bit would not justify
  that comparison. The last step uses the budget of exactly one at a double
  hit. An entire sequence of higher-hit inequalities is sharp for priority
  on the abstract profiles.
* A putative linear join must therefore have macroscopic branching even
  after any allowed positive simplification. This is a necessary condition.
  We have no general upper bound on that branching. **Unrestricted
  superlinear positive volume remains open here.**

Volume counts tables of arity at most three and binary wires, including
exterior wires. A trace specifies internal bits. Its weight is the product
of entries and its sum over traces equals the Boolean answer. In particular
a zero forbids every positive trace. Logs are binary. Constants and fixed
encoding fields can terminate at unary tables. A restriction tests the
original physical positions in a single graph. All asymptotic SAT lengths
below are the indicated packed lengths.

## 1. First attack · Independent innovations and their limit

Recall the test. There are $b$ blocks per bank, $b$ a large power of two,
$w=\lfloor(\log b)/2\rfloor$ offsets per block, $k=bw$, and
$R=\lfloor(\log b)/5\rfloor$. Program a uniform cyclic block shift,
reindex right bits by their mates and ask for some $x_j y_j=1$.
Plant one such pair at uniform $i$. For each other pair choose an
independent fair owner and put an independent fair $U_j$ on that side
and zero on the other. Write $Z$ for shift, hit and owners. Let $T_{jr}$
be the internal edge boundary of the tables within distance $r$ of the
exterior leaf $x_j$, including the first table at distance one. In this
notation 33B (6) lower bounds
$$
                   \sum_{j\ne i,r\le R} I(U_j;T_{jr}\mid Z)             \tag{2}
$$
by $\Omega(kR)$, with sums over eligible positions taken inside the
average over $Z$. The correct exact predicate at **all** data and
programs is part of that theorem.

At fixed $Z$ the different sources are already independent. For any
ordered targets $S_h$ and observations of a common record $W$, and
even common side information $A$, one has
$$
 \sum_h I(S_h;T_h\mid Z,A,S_{<h})\le H(W\mid Z,A)
$$
if each observation is obtained from the record and the conditioning
information. This is data processing and the chain rule. If the $S_h$
are conditionally independent one may also drop the prefix on the left.
Thus $kR$ constant-size genuinely independent innovations with this
much total signal would work. For targets formed from the **input**,
their joint entropy is only $O(k)$ even after changing the input law.
For the actual list $S_{jr}=U_j$, subsequent true innovations of the
same source are zero. Conditioning the observation on earlier frames
can destroy precisely the information the lower bound counted.
Changing the target to private trace randomness cannot be assumed to
supply missing entropy, since deterministic exact circuits are allowed.

The same obstruction applies to fractional covers. A coordinate can be
charged to multiple frames if its *total* fractional charge is at most
one. Allocating $1/R$ per copy already loses the desired factor.
The next construction rules out even a sublogarithmic loss from the
independence of the sources, local nonnegativity and geometry alone.

## 2. Second attack · A linear secret-sharing extension

### 2.1 Sparse checks with a systematic interface

Use the sparse-kernel construction recalled in 32B §4.3, **without**
repeating symbols on logarithmically many wires. For clarity, take $2k$
coordinates, each sending six incidences independently to $k$ binary
parity checks. Multiple incidences count with multiplicity. A kernel
word of weight $u$ touches at most $3u$ checks since occupied checks
must have even positive load. For $3u\le k$ the probability of any such
word is at most
$$
 {2k\choose u}{k\choose 3u}(3u/k)^{6u}
             \le [54 e^4(u/k)^2]^u .
$$
Here $e$ is the base of natural logs. Sum up to $\delta k$ for small
fixed $\delta>0$, splitting at $\sqrt k$. The first part is bounded
by a geometric sum with ratio $O(1/k)$ and the second by a vanishing
tail of a geometric series of ratio less than one. Some kernel has
distance at least $\delta k$ and dimension at least $k$. Select an
information set by elimination and pin all its coordinates beyond the
first $k$ to zero.

Use distinct physical copy trees for coordinates and XOR trees for
checks. Zero, unary and repeated incidences can be handled by omitting
empty checks, pins and separate leaves respectively. Every symbol has
a representative copy table belonging only to it. All intermediate
bits are forced by a word. Conversely the constraints enforce precisely
the selected subcode. This gives a unique extension of any $k$ exterior
bits and costs $O(k)$ even at checks of unbounded original degree.
It is an implicit join. No cheap sequential algorithm to compute a
generator matrix is being assumed.

### 2.2 Every surface decodes, even with zero individual signal

Fork each $x_j$ by equality to the original computation and to a
separate attachment. In the attachment draw $k$ independent fair bits
$K$ with unary weights $1/2$. Encode $K$ and $K\oplus x$ in two
copies of the preceding join, using one XOR per input and the required
copy tables. For every $x$ the total multiplier is exactly
$2^k 2^{-k}=1$. Every internal edge confined to either code, including
the systematic shares, is independent of the **whole** input. This
holds jointly within either one share system. The short raw input
connection to the XOR is of course unmasked.

Take **any** table region containing the fork at $x_j$ and fewer than
$\delta k$ tables. The code portion of its boundary, including any
crossing raw attachment edges, determines $x_j$. To see this, ignore
the original computation, treating the fork outputs to that computation
as free. Two fillings agreeing on these boundary wires can exchange
their interiors in the attachment. The exchanged and host codewords
agree on every representative outside the region, in each code.
Distance forces equality of both words. Their two systematic shares
at $j$ determine the bit. The exchanged fork received the donor's
external bit, proving the assertion. This also covers regions cutting
straight through an input gadget. For ordinary radii beyond the forks
and first XORs, the attaching raw edges at **other** positions may
still cross. If a cut sees such an edge it sees that other raw source,
not $x_j$. All individual attachment signals for $x_j$ vanish once
its own raw edge is internal, under the independent source law.

Subcubic balls through $R$ contain $O(2^R)=o(k)$ tables regardless of
other hardware. Hence at every eligible radius the attachment alone
reveals $U_j$ when the owner is left and is independent of $U_j$ when
the owner is right. Its total in (2) is **exactly** $(k-1)R/2$.
The full cut can have additional information. Even adding common advice
$A$ and any common source prefix to the conditioning leaves a lower
bound
$$
                     R\big((k-1)/2-H(A\mid Z)\big)
$$
for the full sum. On the left-owned positions use the remaining
conditional bit entropies. Their losses sum to at most $H(A\mid Z)$
by the chain rule and initial independence. The same surface argument
works if neighborhoods are selected in advance for each setting.

### 2.3 What is and is not implemented

For the original restriction, one-hot $g$ chooses a block and one-hot
$t$ an offset. Dictionary variable $D_a$ at index $2^w+a$ is fixed to
the selected bit of $a$ by the $t$ implications. Use clauses
$(\neg g_i,\neg g_i,D_{X_i})$ and
$(\neg g_{\pi^{-1}(j)},\neg g_{\pi^{-1}(j)},D_{Y_j})$,
writing triples for disjunctions. A permutation sends left $i$ to
right $\pi(i)$. For any **fixed** matching, implement paired ANDs and
an OR, and attach the two codes. This is an exact linear-volume
countermodel for that whole matrix. The mates may be near.

For a simultaneous toy on actual SAT formulas give the right bank its
**own** one-hot guard register, retaining the same programmed indices
relative to its base. Keep the shared offset. The answer becomes
$$
          \bigvee_h\big((\bigvee_i X_{ih})\wedge
                         (\bigvee_j Y_{jh})\big).
$$
Compute these ORs and ANDs in linear volume and attach the codes.
Changing the shift permutes the guards of a quantified choice.
Every original planted input and double hit is YES, we may use exactly
the original law, and the designated shift mates are far with the
original probabilities. There are also new YES inputs. In particular
the simultaneous erasure used in 33B can now leave cross-block hits.
The probe counts this discrepancy explicitly.

Consequently even the full law, far-pair geometry and exact Boolean
normalization for a different predicate do not suffice for a capacity
upper bound. Appending this extension to *any* exact candidate for
the original problem preserves every one and zero. But applying an
upper bound specific to such candidates would already require
information about what they enforce. The examples do not logically
refute that more specific bound.

## 3. Third attack · A block test that survives copying

The new experiment tests **joint use** of two ends. All data slots will
differ between two copies, but the answer will agree. The hard part
will be to keep a whole block useful even if small paths anonymously
pair its bits with one another or with other blocks.

### 3.1 Packing a nonlinear test at linear length

Now choose $w=\lfloor(\log b)/3\rfloor$, $M=2^w$, $k=bw$.
Use a list of $M$ balanced tests, indexed by a color $c$,
$$
 Q_c(z)=z_{w-1}+\sum_{0\le i<j<w-1} A^c_{ij}z_i z_j\pmod 2 .
$$
Each $A^c$ is symmetric with zero diagonal and last row and column
zero. A simultaneous choice is proved below. The last bit makes
each $Q_c$ balanced. For a block permutation $\pi$ and color list
$\gamma$ put
$$
 q_i=Q_{\gamma_i}(X_i\oplus Y_{\pi(i)}),\qquad f=\bigvee_i q_i .
$$

Use one-hot guards $g_i$, separate one-hot dictionaries $L,R$ at
indices $M+a,2M+a$, one-hot colors $C_c$ at $8M+c$, and a one-hot
choice among triples $(c,a,d)$ with $Q_c(a\oplus d)=1$. The chosen
triple implies $C_c,L_a,R_d$. Add the three lists of clauses
$$
 (\neg g_i,C_{\gamma_i},C_{\gamma_i}),\quad
 (\neg g_i,\neg g_i,L_{X_i}),\quad
 (\neg g_{\pi^{-1}(j)},\neg g_{\pi^{-1}(j)},R_{Y_j}).
$$
Allocate guards at $9M+i$ in the asymptotic construction and the
remaining variables above all these ranges. Use prefix OR equivalences
with a preceding-prefix exclusion and a final true pin for each one-hot
register. Pad short clauses by repeating a literal. Each data address
occurs **once**. Both physical occurrences of a programmed guard or
color index move together. The truth lists for the tests are fixed.
The size is $O(b+M^3)=O(b)$ clauses. The signed fixed-width index
length is $N=\Theta(b\log b)$. Existence of the chosen triple at the
selected guard is exactly $f=1$ in both directions. Unused indices do
not affect the decision.

Choose a uniform cyclic shift for $\pi$ and independently choose all
$\gamma_i$ uniformly. At a fixed program $(\pi,\gamma)$ condition
uniform independent data $u=(X,Y)$ on a uniform singleton profile
$q=e_i$. Every profile has unconditioned mass $2^{-b}$. Use inputs
$u$ and $\bar u$, complementing just the $2k$ data bits. Since the
two complemented words have the same XOR, the profile is unchanged.
Draw two traces independently given those inputs. This single
distribution defines $\mathbb E B$ in (1). We will also compare with
any prescribed nonempty profile at the same program. No alignment
between traces is required.

### 3.2 Defeating cancellation between neighboring blocks

A single repeated test would let a bundle carrying the same variables
to two blocks cancel both polar forms in their sum. This motivates
paying for the color field. Set $h=\lfloor w^{3/4}\rfloor$ and
$m=\lfloor h/4096\rfloor$. The following properties hold
simultaneously for suitable $A^c$ at sufficiently large $w$.

* For two lists of at least $3m$ binary vectors each consisting of
  weight-one or weight-two vectors with **disjoint supports within
  each list**, the matrix of cross pairings $u^T A^c v$ has rank at
  least $m/2$ over the binary field. The two lists can overlap.
* One may add to this matrix a same-shaped matrix of pairings for
  any **different** color, on its own two lists satisfying the same
  support conditions. The same rank lower bound holds for the sum.

Choose all forms independently and uniformly alternating on the first
$w-1$ axes. Drop vectors meeting the last axis from the first color's
two lists, losing at most one row and one column. Each list then spans
dimension at least $3m-1$. Take $m$ members of the first and extend by
$m$ of the second to $2m$ independent vectors. Their cross matrix is
uniform, by extending the vectors to a basis and using invariance of
a uniform alternating form under basis change. Conditional on the
second color's form, any added submatrix is fixed. Thus the sum on
these selected rows and columns is still uniform.

Rank below $m/2$ requires a left kernel of dimension at least
$d=\lfloor m/2\rfloor$. There are at most $2^{d(m-d)+d}$ such
$d$-spaces by counting ordered bases, each with annihilation
probability $2^{-dm}$. Union bound over the chosen sublists only.
The probability of any failure is at most
$2M^2 w^{8m}2^{-d^2+d}=o(1)$ since $m^2$ grows faster than
$w+m\log w$. This proves existence. A decision vector must work on
these formulas regardless of the cost of finding the list.

## 4. Fourth attack · From two traces to fair orientation bits

Fix a program. Regard the product of the two contractions at $u,\bar u$
as a function of the first data word $u$. It equals $f(u)^2=f(u)$.
Keep on every edge the **unordered** pair of bits. On equal edges
this records the entire assignment. Every unequal edge now has one
orientation bit, its value in the first trace. At a table with $d$
unequal ports its two-row weight is a nonnegative function of the
$d$ orientations invariant under simultaneous complementation.
All program and fixed exterior wires are equal. Changing data
orientations always gives another allowed pair of exterior inputs.

Fix the orientations within each connected component of unequal wires
up to reversing the whole component. There are exactly two choices
per nonempty component, of equal weight by the local symmetry.
Components have independent reversals under the resulting term with
uniform $u$, **before** conditioning on its profile. This argument
includes cycles and components without any data end. Equivalently,
one can integrate out all components having at most two data ends,
retaining the relative parity for each pair. A two-end component
contains a simple path between its ends. These paths are edge-disjoint.
For components with three or more ends, expose all their orientations.
This fixes $B$ exterior bits. A one-end component supplies an independent
fair bit. A two-end component supplies a fair bit used twice, possibly
with an inversion.

More generally the rest of the proof works for **any** finite positive
sum equal to $f$ consisting of constants times indicators of cylinders
of the following kind, at the given program.

1. $B$ data positions are fixed to prescribed values.
2. The others are independent free positions and disjoint pairs with
   prescribed XOR. Each pair is backed by a path between the two leaves,
   with all these paths edge-disjoint in this term.

Constants may include multiplicities and any interior weights.
The choice of term on an accepted $u$ is proportional to its
contribution, hence already normalized. Our trace construction
has exactly the asserted sampling law. Such an expansion must be an
identity **on the full cube**, not a fit to singleton profiles. In
particular each positive term avoids the all-zero profile. All
refinements below keep the same coefficient on the pieces of an
indicator that they partition. We charge the **initial** $B$ before
refinements. If desired one can take the infimum of its expectation
over all these expansions. The raw disagreement statistic gives a
direct test without finding a good expansion.

This is where nonnegativity is used. Signed cancellations among
orientation patterns do not supply these probability laws.

### 4.1 Short paths cannot use repeated colors at will

Put $l=\lfloor(\log b)/6\rfloor$. Call two distinct physical words
near when any of their data leaves have distance less than $l$.
This graph of $2b$ words has maximum degree $D=O(w2^l)$ by trivalence.
Spoil block $i=(X_i,Y_{\pi(i)})$ if its two words are near or if any
other matched block with a word near either of them has the same
color. Write $J$ for the spoiled set.

For fixed $X_i$ its random mate is near with probability at most $D/b$.
Once the shift is fixed there are at most $2D$ neighboring blocks,
and each has probability $1/M$ of matching its color. The graph is
the original physical one, independent of all these choices. Thus
$\mathbb E|J|\le b(D/b+2D/M)=o(b)$.

In a term expose each fair bit with path length at least $l$, costing
at most $2V/l$ data positions. Also expose all variables touching
spoiled blocks, costing at most $4w|J|$ positions including second
occurrences. Write $F$ for the total number of fixed positions now.
Then
$$
                     F\le B+2V/l+4w|J|.                            \tag{3}
$$
A remaining variable that occurs twice in one block has its two
positions within a single word and at different offsets. Variables
linking different blocks reach two **different** colors. These
conclusions are uniform over the term even if its paths depend on
the entire program.

## 5. Fifth attack · Keep the parity tests after conditioning

Even with different colors, the tests are not independent given
the term. We need control of a change at any one available block
when all the other profile bits have been specified.

### 5.1 Removal rule

While a block has fewer than $h$ free slots, remove it and expose
all its remaining variables, also fixing their occurrences elsewhere.
Break ties by prescribed indices. Count slots including repeated uses
of one variable. Each removal newly fixes at most $2h$ slots overall.
If $d_0$ blocks have been removed then
$$
              (2w-2h)d_0\le F .                                    \tag{4}
$$
All their profile bits are fixed. At each surviving block group the
free slots by the other block reached, with a separate private group
for each variable not reaching another block. An internal pair gives
a private group of size two.

Call a survivor heavy if some group has at least $h/4$ slots.
That group goes to another block for large $w$. Call all other survivors light. At a light survivor,
divide groups into two collections with at least $h/4$ slots each by
accumulating groups until reaching $h/4$ for the first time. These
two collections reach disjoint sets of neighbors, counting private
groups as distinct dummy neighbors.

### 5.2 Rank for every subset, simultaneously

Let $\mathcal G$ be the surviving blocks. Their variables remain
independent fair bits before conditioning on profiles. In the word
$X_i\oplus Y_{\pi(i)}$, the linear coefficient vector of a variable
present at $i$ has weight one or two, since cancellation at the same
offset has been excluded. Each offset occurs in at most two vectors.
From $s$ slots that are unions of groups one can take at least $s/6$
vectors with pairwise disjoint supports. There are at least $s/2$
distinct variables and each chosen vector eliminates at most two
other vectors. The conclusion also holds for any subset of the
variables of a shared bundle, counted once each.

For nonempty $T\subseteq\mathcal G$ consider the quadratic polynomial
$\sum_{i\in T}q_i$ in the remaining variables. Its polar matrix
$P_T$ is the sum of the pulled-back alternating forms $A^{\gamma_i}$.
Inversions and pins change at most the affine part. We claim
$$
                       \operatorname{rank} P_T\ge c_0 \sqrt w\, |T|          \tag{5}
$$
for an absolute $c_0>0$. Here and below constants need only hold at
sufficiently large $w$.

First suppose $s$ light blocks belong to $T$. Independently color
all blocks and all private dummy neighbors center, red or blue,
each with probability $1/3$. For each light block in $T$ ask that it
be a center, at least a sixth of its first collection by slot count
reach red, and at least a sixth of its second reach blue. The latter
events are independent of one another and of its color. Each has
probability at least $1/5$ since the fraction is at most one with
mean $1/3$. Some coloring succeeds at $\ge s/75$ centers.

At each successful center take the variables of the selected red
groups as rows and those of the selected blue groups as columns.
Both sides have at least $h/24$ slots. Each supplies at least $3m$
disjoint-support vectors since $h/144\ge3m$. Row and column variables
can meet only at their center. In particular other terms of $P_T$
give no interference even if both other neighbors belong to $T$.
The resulting submatrix is block diagonal across successful centers.
By §3.2 its rank is at least $ms/150$.

For the $t$ heavy members of $T$, select one large group for
each and draw the corresponding edge to its other block. At most
$8w/h$ large groups can meet a block. A greedy matching retains
at least $t/[2(1+8w/h)]$ edges, counting opposite selections as
two candidates. Indeed each endpoint is the start of at most one
candidate and receives at most $8w/h$. Endpoints need not both lie
in $T$.

Split a retained bundle into two almost equal parts for rows and
columns. Each part has at least $\lfloor h/8\rfloor$ variables.
Within either endpoint the vectors are single offsets and no offset
occurs more than twice. Greedily select disjoint supports within
each part at **both** endpoints simultaneously. Each choice removes
at most two competitors, one at each end, leaving lists of at least
$3m$ chosen vectors. If only one endpoint belongs to $T$, the first
property of §3.2 gives rank at least $m/2$ on this minor. If both
belong, the second property gives the same rank because their colors
differ. These minors again combine block diagonally since retained
edges share no endpoint. This proves rank at least
$mt/[4(1+8w/h)]$. Taking the larger of this and $ms/150$ proves
(5), since $s+t=|T|$ and $mh/w=\Omega(\sqrt w)$.
The argument takes submatrices of the **sum**, avoiding any
assumption that ranks from different equations add.

### 5.3 A relative estimate, including exponentially rare backgrounds

Write $\mu_T=\mathbb E(-1)^{\sum_{i\in T} q_i}$ under a refined
cylinder. For a quadratic polynomial of polar rank $r$ the squared
bias is at most $2^{-r}$. Square by comparing a uniform word with
its translate by an independent uniform word. The inner character
average vanishes unless the translate direction lies in the kernel
of the polar form. Thus with $\lambda=2^{-c_0 \sqrt w/2}$,
$$
               |\mu_T|\le\lambda^{|T|}.
$$
Moments multiply over the connected components of $T$ in the graph
of shared variables, of degree at most $\Delta=2w$. Here separate
components depend on disjoint sets of independent variables.

An absolute Fourier error summed over $2^b$ patterns would be
inadequate. Fix prescribed bits $p_i$ and write
$$
 Z(S)=2^{|S|}\Pr[q_S=p_S]
      =\sum_{T\subseteq S}(-1)^{\sum_{i\in T}p_i}\mu_T .
$$
Uniformly over all $S\subseteq\mathcal G$, all prescriptions and
$i\in S$ we have positivity and
$$
                 |Z(S)/Z(S\setminus\{i\})-1|\le4\lambda .           \tag{6}
$$
Start at $Z(\varnothing)=1$. Group terms containing $i$ by their
connected component $C$ through $i$ in the induced graph on $T$.
Their sum for each $C$ equals its signed moment times
$Z(S\setminus N[C])$, where $N[C]$ includes $C$ and its neighbors.
By induction the ratio of this last partition sum to
$Z(S\setminus\{i\})$ is at most
$(1-4\lambda)^{-(\Delta+1)|C|}\le 2^{|C|}$ for large $w$.
There are at most $\Delta^{2(a-1)}$ connected sets of size $a$
containing $i$, by a traversal of a spanning tree from $i$ and back.
Thus the total relative error is at most
$2\lambda/(1-2\Delta^2\lambda)\le4\lambda$, closing the induction.
This proves that changing any one surviving bit of a full profile
retains at least a fraction
$$
                        \rho=(1-4\lambda)/(1+4\lambda)
$$
of its mass, with **every other bit fixed**. If there are no
survivors, the empty profile on that set has probability one and
no changes are asserted.

## 6. Sixth attack · Normalization charges the exceptional ends

At a fixed program, use $h$ temporarily to index a fully refined term
with coefficient $a_h$ and cylinder $C_h$. Define
$$
           L_h(p)=2^b a_h\Pr_{\rm uniform}[u\in C_h,\ q=p].
$$
Its sum over $h$ equals one on every nonzero $p$ and zero at zero.
It is the term law at profile $p$ because the underlying uniform data
give it probability $2^{-b}$. Inside each cylinder the free orientations
are uniform, as needed in §5. The estimates apply to $L_h$ including
the factor from exposed positions.

If $L_h(e_i)>0$, the bit at $i$ must be removed and fixed to one.
Otherwise (6) also gives mass at the zero profile, an impossibility.
All other removed profile bits are zero. For each survivor $j$,
$$
                   L_h(e_i+e_j)\ge\rho\,L_h(e_i).
$$
The reverse charge cannot use this term since $i$ is fixed to one.
Summing at all unordered double hits gives
$$
          \rho \sum_i\sum_h L_h(e_i)|\mathcal G_h|\le {b\choose2}.
$$
Consequently under the singleton law the expected number removed is
at least $b-(b-1)/(2\rho)=(1/2-o(1))b$. Apply (4), (3) and average
over the program. Since the removal threshold is $o(w)$ the lower
bound on $\mathbb E F$ is $(1-o(1))bw$. This proves (1). The estimate
on spoiled blocks averages over exactly the program marginal used
here. No independence between the term and the program is assumed.

In fact for every $1\le a<b$ charge all $a$-subsets of the surviving
positions at once, comparing successively by (6). At the resulting
profile the term identifies its original singleton by its unique
removed hit. The same summation yields
$$
       \mathbb E\frac{\binom{|\mathcal G|}{a}}{\binom{b-1}a}
                      \le \frac{\rho^{-a}}{a+1}.                    \tag{7}
$$
On the abstract profile cube, a first-hit partition in any fixed
order fixes the preceding zeros and the first one, leaving all later
bits independent. Its singleton position in that order is uniform,
so every bound with $\rho=1$ is attained. Moreover fix the whole data
of each block through the first hit and leave every later block free. The resulting
pointwise partition is an allowed positive expansion with no paths
at all, on **any** graph. It has $\mathbb E B=2w(b+1)/2=k+w$.
Thus whenever $V=o(k\log b)$ the minimum cost in this expansion
model is exactly $(1+o(1))k$. This also proves sharpness of the
leading constant in (1) for that model without having to exhibit a
small join for the full predicate. This minimum is averaged over
the programs and measures fixed positions, not the number of terms.

If one merely guessed an arbitrary hit with unit weight, the
double-hit budget would be two, allowing essentially all remaining
positions to survive. The complementary-copy test retains exactly
the budget that such a guess loses.


## 7. Testing whether branching can be discarded

The positive expansion in §4 is useful in two opposite directions.

* For each setting let $\beta$ be the infimum of expected initial
  fixed positions among all exact expansions there using the physical
  paths. There are finitely many possible cylinder and path types,
  each with a bounded nonnegative coefficient once empty cylinders
  are dropped. The constraints are linear equalities on the full
  data cube. The objective at singleton profiles is linear, so the
  infimum is attained. The raw construction supplies feasibility.
  In (1) one can use the program average of these minima. In
  particular redundant code attachments that sum to one can be
  integrated away before building an expansion. Paths in the original
  computation lift through its input forks.
* Raw branching is **not** automatically small even on an exact
  normalized deterministic implementation. Read successive data
  bits along a list of all $2k$ positions into separate two-input
  ANDs whose outputs go to unary all-ones tables. Use equality
  fanouts for the reads. Every data bit changes in the experiment.
  The two changed inputs of each AND meet at its table even when
  its output is unchanged. All data ends now belong to one component,
  so $B=2k$. This costs $O(k)$, has unit multiplier, and works on any
  predicate. After the ANDs and their sinks are summed out the product
  of the discarded computations is one. Deleting the reads or leaving
  their branches free removes this particular obstruction.

For a nonvacuous example of the small-$B$ side, route the programmed
word permutation with ordinary binary multiplexers. At a fixed
setting exactly one of their gated alternatives is selected. On a
permutation switch the two active paths are disjoint and the
unselected reads merely attach leaves to the input copies. XOR the
paired words bitwise after routing. All those XOR outputs are equal
across the two copies. Any deterministic circuit on these words
can then use the fixed color controls to compute the tests and OR. Thus every data
component reaches just its two prescribed terminals, even if the
downstream computation has unbounded width, degree of reuse and
cycles in the undirected graph. One can equally use any exact
computation downstream if distinct internal traces for the *same*
XOR words occur, since the equal XOR outputs still separate it.
A fully explicit routing choice on this restriction uses a fixed
list of adjacent compare-exchanges sorting right words by their
guard indices. Compute comparison controls from the indices alone,
using each control for every offset. Repeated bubble-sort passes
suffice. The two outputs of a swap use disjoint gates on the two
selected reads and separate gates on the unselected reads. All
comparisons and control copies are identical across the two traces.
This example asserts feasibility, not an optimal upper bound.

A nonnegative computation on an arbitrarily complicated graph can
also take place within a two-terminal component. Integrating its
internal orientations at fixed unordered pairs gives an antipodally
symmetric function of its two ends. It splits into its equal and
unequal cases with no loss. Neither a large number of internal cycles
nor a large entropy of hidden variables alone is a reason to charge
all their terminals.

## 8. A local test and the exact remaining obstacle

Here is a finer alternative to using raw components. Work first at
one table after fixing unordered edge pairs as in §4. With zero or
one differing port the orientation product is constant. With two,
split by the XOR of the orientations. With three label the four
complement classes by $000,001,010,011$ and let
$$
            h_j=w(j)w(\bar j),\quad H=\sum_j h_j,\quad
            D=(2\max_j h_j-H)_+ .
$$
The letter $w$ in this display denotes the local table. A term
constraining only one pair XOR has equal weight on precisely two
classes. Conversely any two distinct classes share exactly one of
the three pair XORs. A free term can also be split into such terms.

**Exact local criterion.** The least total class weight that must be
left in singleton classes when splitting into nonnegative pair terms
and singleton classes is $D$. Any excess of the largest class over
the rest has to remain. Remove that excess. Arrange intervals of the
remaining four lengths consecutively around a circle of their total
circumference. None exceeds half the circumference. Match points a
half-turn apart. The lengths matched between different classes give
the required pair coefficients, with no equal-class matches of
positive length. The zero circumference case is empty. This argument
allows arbitrary real entries.

Choose the splitting at each table from its unordered incident data
only. Given sampled traces draw the compatible local terms independently
with probabilities proportional to their weights at the observed
orientations. This is precisely the expansion of the product of sums.
A pair term connects only the two designated ports with that XOR.
The remaining port is free. A singleton class connects all three
ports with prescribed relative orientations. Call this last choice
a tripod. A consistent connected component again has one free reversal
before conditioning on profiles, since all its constraints are pair
XORs, including two within each tripod. It still gives the required
physical paths when it has two ends. The same proof of (1) therefore
applies to $B$ after these splittings.

In a connected component with $a\ge3$ data ends and $t$ tripods one
has $a\le t+2\le3t$. Indeed the number of leaves is at most the
number of degree-three vertices plus two by the sum of degrees, and
extra internal leaves can only reduce the available data count.
Thus a linear candidate needs at least $(1/3-o(1))k$ tripods in
such components **in expectation**. Also it has a positive
probability of $B=\Omega(k)$, since $B\le2k$.

For a directly measurable sufficient condition define $d_v$ to be
zero unless all ports differ at a ternary table and the observed
class is the unique largest with $D>0$. In that case put
$d_v=D/\max_j h_j$. Under the optimal local splitting this is the
conditional probability of a tripod. Hence
$$
             3\mathbb E\sum_v d_v+2V/l\ge(1-o(1))k .            \tag{8}
$$
This uses the actual singleton-profile law on traces, not an
independent sampling of table rows. For example if
$\mathbb E\sum_v d_v\le(1/3-\epsilon)k$, volume is
$\Omega_\epsilon(N\log N)$ regardless of the graph. If the left
expectation is at most $\tau V$, volume is
$\Omega(N/(\tau+1/\log N))$. A vanishing $\tau$ suffices for a
superlinear result. Arbitrarily many active balanced tables are
allowed. A parity check forbids complementary ternary rows and
never pays. Equality on three ports has just one complementary
class and can pay the full unit. The hard case includes genuine
binary-linear networks mixing parity and fanout.

This separates the two proposed bottlenecks. The code extension
satisfies large radial information at small cost, but supplies no
way to change the budget at a double hit. For the quadratic SAT
test a linear candidate must defeat all the positive reductions
above by retaining a linear number of fixed ends on average,
including after removal of irrelevant coding. We have **not**
proved that one of these reductions always leaves few fixed ends,
or that many essential tripods imply further volume. In particular
(8) is a lower bound on their required use, not a prohibition on it.
A theorem forbidding linear-volume SAT joins from sustaining this
cost would close a gap that the single-record capacity estimate
does not address.

## 9. Reproduction and limits of finite checking

From the worktree root run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_34b_simultaneous_radial_capacity_and_shearer_vplus/probe_seam34b.py)
~~~

The script uses integer and rational arithmetic. For the physical joins
it allocates a fresh port for each read, expands fanouts into equality
tables, checks every incidence, enumerates all unary source assignments
including failed parity guesses, evaluates forced gates, and checks all
rows of accepted traces. A separate clause solver branches after unit
propagation. The physical exterior arrays include every sign and index
bit of all three slots. Constant headers are omitted. On two blocks
the two copies of each programmed guard both change. Only the first
low bit is needed by the switch circuit, which terminates unused
inputs individually. No data literal has been duplicated.

* The small layouts use two blocks and two offsets for both original
  and quadratic tests, outside the asymptotic size prescription. The
  quadratic there is the product of the two bits, unbalanced, used
  solely for checking layout, contraction and paths. The probe also
  tests the balanced three-bit version on one block. On both programs
  the original gives 162 NO and 350 YES, the quadratic 288 NO and
  224 YES. Raw disagreement has four two-end components in all 224
  quadratic successes, even with four differing copy triples. The
  discarded ANDs instead give one component in all 224.
* The colored layout uses two tests (AND and XOR) on two offsets,
  again testing the physical mechanism only. All four color lists
  and both shifts give 800 NO and 1,248 YES. Both copies of each
  programmed color occur, and the circuit reads the first. It
  accepts with exactly the prescribed two-end components. The
  uncolored layouts use guards starting at $4M$, the colored one
  uses $9M$ as in §3.
* Independent guards give 98 NO and 414 YES, including all 216
  original singleton-hit inputs and 64 extra YES inputs. The coded
  physical graph costs 1,355. It exhausts the 4,096 unary assignments
  against the two share checks once per left word, since those checks
  see neither the other bank nor the shift. Every remaining assignment
  is evaluated at each input. In all 16 cuts at radii two through
  five, the subtuple of code wires separates its source over all
  accepted inputs and masks, with unchanged individual marginals.
* The coded join takes the two four-bit banks directly with a fixed
  matching. Each share uses the length-eight code with check
  $d_i=\bigoplus_{j\ne i}p_j$ on four systematic bits and four
  guessed bits. The off-diagonal all-ones matrix squares to identity
  over the binary field. Minimum distance is four. All 81 NO and
  175 YES totals are checked, the latter with sixteen equal terms
  each. Volume is 183. On 23 selected actual cuts the code subtuple
  has disjoint supports for the two possible source values, with
  constant single-edge marginals across inputs. A wire is used at
  four distinct sources. The 552 owner and hit comparisons give
  exactly $69/8$ bits after averaging the sum over the 32 settings.
  These are the subtuple observations, not an equality claim for
  the full cuts. Only the selected finite radii are asserted.
* The local test checks all 256 ternary supports and 2,401 small
  integral antipodal weight lists. Exactly 108 supports and 504
  lists require positive residual mass. Geometry checks 24,576
  shift and color settings on an auxiliary near-word graph.
* Quadratic moments from elimination are compared with exhaustive
  sums on 108 small forms. A separate 65-offset example removes a
  deficient block and retains six blocks including two sharing
  every free variable. Their two different forms avoid exact
  cancellation. The 63 nonempty subset ranks range from 62
  through 316. Exact expansion checks all 12,288 nonempty-subset,
  distinguished-position and full prescription
  cases of the relative recurrence, with maximum ratio error
  $2^{-32}$. Priority checks all orders used in the test (forward
  and reverse), profiles and moment indices through eight positions.

The small examples exercise the mechanisms. They do not search for
universal robust matrices at asymptotic lengths or enumerate
arbitrary candidate joins. The probabilistic existence, rank,
conditioning, volume and distance arguments are mathematical
estimates, not extrapolations of those samples.
