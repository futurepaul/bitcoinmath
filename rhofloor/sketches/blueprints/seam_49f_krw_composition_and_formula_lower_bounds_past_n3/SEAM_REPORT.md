# Seam 49F · What a formula must reveal between composed functions

## Result and scope

Consider an input consisting of one truth table on $r$ bits and the data leaves
of a complete $r$-ary tree. Every internal node uses the **same** table.
For each subtree, record the outputs of the maximal pieces of a proposed
formula that read only data in that subtree. Count these pieces with
multiplicity. The main result concerns how much those outputs can vary
while the subtree's answer stays fixed.

* For almost every Boolean inner table and **every** outer function, a
  restriction on this variation gives a formula multiplier
  $\Omega(2^r/(\log r\log(K_0+K_1)))$ for either basis (Loop 3).
  The same bound applies to weak KW protocol leaves under the corresponding
  restriction. The two lists of size $K_0,K_1$ are defined below.
* This bound iterates on the original formula. With $n$ total input bits,
  the shared-table function in P requires
  $2^{\Omega(\log^2 n/\log\log n)}$ leaves in **both** bases if even a
  constant fraction of the internal nodes visited on a uniform random
  path satisfy a relaxed test on average (Loop 5). The hypothesis permits
  a different split of the outputs at every node. No bound on gate
  alternations or protocol switches is used.
* A related argument gives a restricted **four-copy vector XOR** multiplier
  $2^{k/4-O(\log k)}$ (Loop 6). Independently, the affine restriction test
  has a sharp minimax value and a quantitative stability statement (Loop 4).

These are research claims with proofs below. I have not established priority.
The supercubic and superquadratic conclusions are **class bounds**. There is
no unrestricted KRW theorem, lower-bound record, or separation of P from
$\mathrm{NC}^1$ here. The obstruction is explicit. Even a strong protocol
can have too many distinguishable row outputs, and raw literal outputs
destroy the unrestricted distance argument.

### Baseline used for the comparison

The universal inner relation allows arbitrary distinct strings and admits
agreement-based restrictions. [Gavinsky, Meir, Weinstein and Wigderson](https://www.math.ias.edu/~avi/PUBLICATIONS/GavinskyMeWeWi_sicomp2017.pdf)
treat $f\diamond U$. For a Boolean gadget, restrictions have to realize
specified output fibers. Moreover a weak protocol may finish on an equal-output
row. Requiring different outputs removes the latter freedom but still permits
choosing a row after looking inside several of them.

Arbitrary $f$ with **inner parity** already has the shrinkage and communication
results of Håstad, Tal and [Dinur–Meir, CCC 2016](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2016.3).
[Filmus–Meir–Tal, ``7–8](https://arxiv.org/pdf/2012.02210) go further using
hiding projections and a soft adversary bound.
[De Rezende et al.](https://arxiv.org/abs/2007.02740) treat monotone and
semi-monotone lifting. [Meir](https://eccc.weizmann.ac.il/report/2023/078/)
and [Chukhin–Kulikov–Mihajlin](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2025.26)
obtain strong-composition results, the latter for outer parity and a random
inner function. The [2026 selection preprint](https://eccc.weizmann.ac.il/report/2026/348/)
addresses choosing one of many instances and gives core results for
$U\diamond\mathrm{KW}_g$. None of the proofs below infer an arbitrary
weak composition from these selection or strong games.
[Existing restricted bounds above $3\log n$](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2022.13)
include restrictions on the top gates. I claim no inclusion between that
model and the one here.

Write $L$ for minimum variable leaves in the chosen basis, De Morgan with
signed literals or full binary $B_2$. Constants are free. Simplifying a
formula with constants can only decrease this cost. All logarithms have
base two. Hamming distances count occurrences, including repeated copies.
For De Morgan formulas the KW conversion uses an OR for an Alice split,
an AND for a Bob split and an oriented literal for a leaf. Induction gives
a separator on each transcript rectangle. Conversely a formula yields
a protocol. Thus a leaf lower bound $S$ implies depth at least $\log S$.
We never replace $\log L(f)$ by the optimal depth $D(f)$.

## Loop 1 · Signed spectral and submodular tests

**Attempt.** Keep negative weights and vary the matrix norm to exceed the
quadratic ceiling. Let $M$ have rows and columns indexed by opposite
fibers of a Boolean function on $r$ bits. Put $\Delta_j(x,y)=[x_j\ne y_j]$.
For **every** norm invariant under sign changes of whole rows and columns,

$$
 \|M\|\ \le\ \sum_{j=1}^r\|M\circ\Delta_j\|
 \ \le\ r\max_j\|M\circ\Delta_j\|.
$$

Indeed, masking to equality on coordinate $i$ averages a matrix and its
left and right multiplication by the respective bit-sign diagonals.
This is contractive. Apply all earlier equality masks to $M\circ\Delta_j$
and sum by first difference. The squared ratio is at most $r^2$ even
for dense signed matrices. This argument alone does not make every such
ratio a formula lower bound. See [Laplante–Lee–Szegedy](https://arxiv.org/abs/quant-ph/0501057)
and [Høyer–Lee–Špalek](https://arxiv.org/abs/quant-ph/0611054) for the
adversary context.

For the operator norm, the parity sensitivity matrix attains equality
by regularity and the matching masks. The squared sensitivity norm for a
threshold at $k$ is $k(r-k+1)$ by biregularity of the two boundary layers.
For a read-once AND/OR tree it is $r$. At an AND the sensitivity matrix
with rows on the 1-side is a horizontal concatenation of the two child
matrices tensored with identities, up to permutations and zero columns.
The Gram matrix is a Kronecker sum, so the squared norms add. OR reverses
the roles. This includes the two-variable submodularity failure
$2+2>1+1$ at the literals. In contrast,
[Razborov's Theorem 2](https://people.cs.uchicago.edu/~razborov/files/sub.pdf)
requires the **sum** of the meet and join measures to be bounded by the
sum of the input measures. Separate subadditivity is insufficient.
Minimum formula size itself obeys separate subadditivity and has
exponentially large values by counting.

**Check.** Exact positive-semidefinite elimination on integer Gram
slacks tests parity, strict majority, alternating trees, AND, weight
zero modulo 3 and inner product (an unused last bit for odd arity).
It checks the stated exact radii by singularity and rejection one unit
lower. Signed sensitivity edges and a dense signed entry-norm test
exercise both signs.

## Loop 2 · Interleaving, and the exact cost of unrestricted separation

In a formula for $f\diamond g$, isolate all maximal subformulas whose
nonempty syntactic variable support is contained in a single row.
They partition the variable leaves. For row $i$ let $H_i(x)$ be the
list of outputs of its pieces on input $x$, let $T_i$ be their total
leaf cost, and put

$$
 d_i=\min_{g(x)\ne g(y)} |H_i(x)\oplus H_i(y)|.
$$

Choose a minimizing pair for **each** row independently, in order of
output 0 and 1. On these representatives each piece becomes a constant
or a literal of the new outer bit. Therefore

$$
 L(f)\le\sum_i d_i,\qquad \sum_i T_i=S. \tag{1}
$$

This works even if the formula interleaves rows at every other gate.
It works for the KW formula of any deterministic protocol. A cut there
occurs when all the leaves below a transcript use one row. Early
messages can be arbitrary. A weak leaf only has to separate raw bits.

**Hostile messages.** For $f=\mathrm{AND}_2$, Alice can send a raw bit
of row 0, Bob replies with his bit, and they finish there on disagreement.
Otherwise they run the usual protocol. On outer inputs $(1,1),(1,0)$,
a disagreement here is weak-only. For inner parity the four combinations
of the row output and the message $g(x)\oplus x_0$ have equal counts.
This message by itself is independent of the output and independent of
$x_0$, yet given either bit it reveals the other. Charging only the two
marginal information gains misses this step.

**Countermodel.** For a nonconstant $g$ with $e$ essential bits, the
infimum of $T/d$ over all lists of formulas of positive cross-distance
is **exactly $e$**, in either basis. For each essential bit choose a
sensitive edge. At least $d$ pieces change on it and each must read
that bit. Sum these occurrence charges. The $e$ raw literals attain
the bound. Essential arity multiplies under disjoint composition of
nonconstant functions, since one can realize every outer sensitive
edge. It stays linear. It also fails the same two-literal submodularity
test as in Loop 1. This is why a distance recurrence alone cannot work.
The probe checks the edge dual against every feature and target through
arity 3 and named families through 6.

## Loop 3 · Compression with two lists of representatives

The extra condition controls the variation of the outputs of the pieces.
The same truth table can have representations that pass and others that fail.

### A finite counting lemma

Let $M=2^r$, $r\ge8$, $K_0,K_1\ge1$ integers with
$r(K_0+K_1)+K_0K_1\le M/8$. Write
$a=\lceil\log(256(K_0+K_1))\rceil$ and
$b=\lceil\log(2r+20)\rceil$. Outside at most $2^{M/2}$ nonconstant
truth tables $g$, the following implication holds **simultaneously**
for every formula list $H$ of total cost $T$ over $B_2$ and every
positive integer $d$.

1. All opposite-label pairs have distance at least $d$ in $H$.
2. Partition the **output positions** into $J_0,J_1$, either possibly
   empty. For $s=0,1$, among $g^{-1}(s)$ there are at most $K_s$ points
   pairwise at distance **strictly greater** than $d/64$ in $H|_{J_s}$.
   Here the bound applies to the maximum size of such a set.

Then

$$
                 T > \frac{M d}{4096\,a b}. \tag{2}
$$

In particular, each piece may be constant on **either** fiber, with
the choice different for each piece, and otherwise completely arbitrary.
This gives $K_0=K_1=1$. More generally, on each side the corresponding
outputs can be determined by a short message of the row holder, with
up to $d/128$ erroneous coordinates per input. Equal-message inputs
then have distance at most $d/64$. No description of the message
function is charged. The split and packing condition persist on
**subsets** at the same threshold. This last detail matters for iteration.

**Proof.** Delete constant outputs. Maximal separated sets yield centers
from the respective fibers covering each side within $d/64$. Repeat centers
to fill the two lists. Record their input words. For each pair of centers
record one bit. It is the label of points at distance $<d/4$ from both
centers in their respective projections, arbitrary if none. Two such
points have full distance $<d$ by the triangle inequality on each part.

Independently retain each output with probability
$p=\min(1,32a/d)$. Accept a center if its sampled projected distance
is at most $pd/16$. With $p=1$, near centers always pass and far ones
(distance at least $d/4$) always fail. Otherwise, for sampled distance
$Z$ from original distance $m$,

$$
 \mathbb E\,2^Z=(1+p)^m\le 2^{2pm},\qquad
 \mathbb E\,2^{-Z}=(1-p/2)^m\le 2^{-pm/2}.
$$

Markov's inequality gives failure probabilities at most $2^{-pd/32}$
when $m\le d/64$ and $2^{-pd/16}$ when $m\ge d/4$. For a fixed point
the union bound is at most $1/256$. Take the first passing center
on each side. A single hit gives that side's label, two hits use the
recorded bit, no hits use an arbitrary default. On success the true
side has a hit and any hits are within the required strict radius.

Expected errors are at most $M/256$ and expected retained cost is $pT$.
There is a sample with at most $M/32$ errors and retained cost
$T'\le4pT$ by Markov and a union bound. If (2) fails then
$T'\le M/(32b)$. Encode the retained formulas in prefix order with
signed input and binary gate tokens, one marker per formula indicating
its part, and a stop token. One can use $b$ bits per token and at most
$2T'+1$ tokens (a tree of $l$ leaves has $2l-1$ nodes). Encode the
integer acceptance threshold clamped to the number of retained
positions in unary, costing at most $T'+1$ bits. No unsampled
positions, real probabilities or original distances are needed.
Together this uses at most $3bT'+b+1$ bits. The centers and pair bits
cost at most $M/8$.

Each prediction has a Hamming ball of possible targets of size at most
$16^{M/32}(17/16)^M<2^{M/4}$ by the binomial expansion. The total
log count including variable code lengths is at most
$3M/32+b+2+M/8+M/4\le M/2$ for $r\ge8$ (at $r=8$, $b=6$).
This proves (2). The same argument over $B_2$ includes De Morgan.
The good set includes balanced tables for large $r$ by
$\binom{M}{M/2}\ge 2^M/(M+1)$.

### One composition

Apply (2) row by row with $d=d_i$ in (1), skipping zero distances.
If each positive-distance row passes, then
$S\ge M L(f)/(4096ab)$. The good inner tables are independent of $f$,
its arity, and the basis. This is within a factor $O(ab)$ of the
full product using the elementary decision-tree bound $L(g)\le2M$.
Taking logs gives a restricted depth bound against $\log L(f)$.
If only a fraction $\eta$ of $\sum d_i$ passes, multiply the conclusion
by $\eta$. One may also **discard** some output positions before testing
a row, provided the remaining cross-distance is at least $d_i/c$.
Use $d=\lceil d_i/c\rceil$ in (2) and lose a factor $c$.

For example, with outer AND and inner $g$, distributing the accepting
minterms of one row across copies of the other row gives many separate
proper indicators, each constant on the negative fiber. Hence the
test goes beyond requiring each row piece to compute $g$ or its negation.
For a protocol a sufficient special case is that at each first commitment
to a row, one player's projection onto that row contains a whole fiber.
The KW separator is constant on this fiber. This permits information
from both players before commitment. The proof uses neither a random
input distribution on transcripts nor an assumption that the answer
is strong.

**Check.** Private minterms and an extra raw bit exercise the two lists.
Repeated indicators give distance 512 with a nonzero noise allowance.
The probe checks thinning, rejection of empty samples, rational binomial
tails and exact small Hamming volumes. Testing the asymptotic multiplier
itself at $r\le6$ would have no force.

## Loop 4 · Full basis and affine restrictions

For a block of $j$ bits the log of its subfunction count is at most
$\min(2^j,n-j)$. Dividing by the block size gives $O(n/\log n)$
uniformly (split at $(\log n)/2$). Disjoint blocks thus supply at most
$O(n^2/\log n)$ in the ordinary logarithmic sum. Even fractional
blocks with load at most one per variable obey this bound. For the
more general method see [Beame et al.](https://arxiv.org/abs/1608.01932).

**Exact affine minimax.** Choose an arbitrary distribution of injections
$x=Az+c$ over $\mathbb F_2$, with $A$ of size $n\times k$, rank $k$.
Choose it independently of the tested function. In fixed output
coordinates put $w_i=\mathbb E|A_{i,*}|$. Then

$$
 \sup_{F\ {\rm nonconstant}}
 \frac{\mathbb E L_{B_2}(F(Az+c))}{L_{B_2}(F)}
 =\max_i w_i\ \ge\ k/n. \tag{3}
$$

Substitute the row parities at all leaves of an optimal formula. For the
reverse inequality use a maximizing literal, since parity costs its exact
weight by essential arity and the XOR tree. The same argument restricted
to parities already gives equality. Uniform live coordinates attain
$k/n$. Equality requires exactly $k$ ones almost surely, hence distinct
unit columns, with uniform inclusion marginals. These conditions suffice.
If the ratio is at most $(1+\epsilon)k/n$, the expected number of ones
in excess of $k$ is at most $\epsilon k$. This is also the expected
minimum number of entries to clear to get a coordinate injection, since
a nonsingular minor supplies a matching. Mixing uniform coordinate maps
with row permutations of a full-rank map having one extra entry attains
the bound and makes the probability of a noncoordinate map $\epsilon k$
for $0\le\epsilon k\le1$ whenever such a map exists.

**Advice for choosing the restriction.** An additive error could hide
literals. For a uniform nonzero parity vector $u$, each fixed map has
exactly

$$
 2^{n-k}\sum_{j=0}^t {k\choose j}-1
$$

nonzero inputs for which $|A^\top u|\le t$. Union bound over a menu
of $B$ maps, even when the chooser sees $u$. For instance a menu of
$2^{o(k)}$ maps cannot reduce every parity to weight $\le k/32$ as
$k$ grows, by the same ball bound as above. At $t=0$ and $n\ge2k$
the exact minimum menu is $2^k+1$. Counting gives the lower bound.
Map the first $2k$ coordinates of $u$ to $(x,y)$ over
$\mathbb F_{2^k}$. Take the kernels $y=ax$ for all field elements $a$,
and $x=0$. Their preimages cover and are codimension $k$, so each
is a kernel of a valid transpose. This is the usual
[finite-subspace covering construction](https://arxiv.org/pdf/0803.2746).
The application here quantifies how much choice avoids the obstruction.
Neither (3) nor the menu bound excludes unrestricted adaptive
subspaces, formula measures with a different charge for affine forms,
or arguments tailored to a particular nonparity function.

**Check.** Exhaust full-rank column sets for $2\le n\le6$,
$1\le k\le\min(3,n)$ up to column order. Test all parity vectors,
the image spectrum, row permutation averages and extremizers.
The finite-field menus are checked as actual additive kernels.

## Loop 5 · Iteration without a closure assumption on restricted formulas

Take $r$ large, $N=2^r$, $h=\max\{j:r^j\le N\}$, and $n=N+r^h$.
On input $(T,X)$ read the $N$-bit truth table $T$ at every internal
node of the complete $r$-ary tree of height $h$ on $X$. This is a
uniform polynomial-time family by direct bottom-up evaluation. One
can output zero at other lengths. The lower bounds concern these lengths.

Fix the table inputs of a formula to $g$ and leave the syntax intact,
including constants. For a tree node $v$, write $g_v$ for its intended
subtree function and $H_v$ for the list of maximal formula subtrees
with nonempty data support contained in the leaves below $v$.
Use the full distance $d_v$ of this list across the two $g_v$ fibers.
For a table depending on all its bits, all subtree functions are onto.
The root has $d=1$. At a data leaf $d_v$ is at most the number of
occurrences of that variable, since constant branches may merge copies.

**Test at an internal node.** Keep any sublist of $H_v$ with cross-distance
at least $D_v=\lceil d_v/r\rceil$. Require a partition as in Loop 3
with packing threshold $D_v/64$ and $K_0=K_1=r^2$ on the two $g_v$
fibers. Call the node good if such choices exist. This permits dropping
outputs, a factor $r$ of distance loss, and different choices at all
nodes. A simple syntactic sufficient case after table fixing is that
the pieces compute functions only of the intended subtree bit. The
more general test also permits $2\log r$ bits of side information per
side, and the specified perturbations. The test is semantic and can
be expensive to certify.

Let $G$ count good internal nodes on a path to a uniform random data leaf.
For all but an $o(1)$ fraction of truth tables, **simultaneously for all
formulas** computing the fixed-table function, the following holds:

$$
 \log S \ \ge\ h\log r + (r/2-O(\log r))\,\mathbb E G. \tag{4}
$$

Here $S$ counts data leaves. The original cost before table fixing is
at least $S$.

**Proof.** Set $q=2\lceil\sqrt r\rceil$. Choose a table depending on
all bits for which (2) holds on **every** coordinate subcube of
dimension $t\ge q$, using $K_0=K_1=r^2$. The list budget fits because
$2t r^2+r^4\le2^t/8$ for large $r$. A uniform table fails essentiality
with probability at most $r2^{-N/2}$. The union bound over subcubes
costs at most $3^r 2^{1-2^{q-1}}$, including constant restrictions.
No independence between levels is needed.

For each child $w$ of $v$, fix a pair of inputs realizing $d_w$.
Substituting these representatives in the whole list $H_v$ gives
formulas on $r$ bits with total cost at most $\sum_w d_w$.
Indeed, each child piece lies in exactly one parent piece, possibly
the same piece, and is used once. Outside the child pieces there are
only constants and gates. Each differing output costs a single literal.
If only the children in a set $I$ are left free, the cost is at most
$\sum_{w\in I}d_w$. All opposite-label pairs in this restricted cube
still have distance at least $d_v$ in the full list. A sensitive edge
in child coordinate $w$ therefore shows $d_w\ge d_v$, since changing
$d_w$ child bits affects at most that many parent outputs. This also
proves positivity by induction.

At a good node take its selected sublist. On a $t$-cube the projected
packing numbers cannot increase, because the inputs are a subset of
the original ones. Keep the threshold $D_v/64$ unchanged even if the
minimum distance increased. With $a=\lceil\log(512r^2)\rceil$,
$b=\lceil\log(2r+20)\rceil$, (2) yields

$$
 \sum_{w\in I} d_w \ \ge\ \frac{2^t d_v}{4096\,r a b}
 \qquad (|I|=t\ge q). \tag{5}
$$

Order the child distances increasingly as $u_1,\ldots,u_r$ and take
the $t$ smallest. Then $u_t/d_v\ge2^t/(4096 r^2ab)$ for $t\ge q$,
and every ratio is at least one. Thus the mean of their logarithms is
at least
$\frac1r\sum_{t=q}^r\max(0,t-\log(4096r^2ab))=r/2-O(\log r)$.
At other nodes the mean is nonnegative. Sum along the random path.
The log ratios telescope to the log of the terminal distance. Its mean
is at most $\log(S/r^h)$ by concavity, proving (4).

**Consequences.** One precise class for the explicit input-table problem
requires $\mathbb E G\ge\delta h$ for at least a fixed positive fraction
of all table assignments (count inessential tables as failing), for fixed $\delta>0$. This intersects the good
tables for large $r$. Equation (4) gives the stated superpolynomial
bound, allowing the locations of the good nodes to depend on the table.
Conversely, a formula of size $n^C$ can average only $O(C)$ good nodes
on almost every table. If all nodes pass, summing (5) at $t=r$ gives
the stronger $S\ge(2^r/(4096rab))^h$.
With fixed tree height four instead, this last bound is
$n^{4-o(1)}$ in both bases. Expanding the usual formula for a table lookup
at every node is a finite upper construction in the class, of size
$2^{O(rh)}$. After table fixing, a maximal piece can contain branches
of the parent with only the one varying child. Its value is still a
unary function of that child's answer. The lower bound does not rely
on emptiness of the class.

**Check.** The probe builds signed formula trees, computes their truth
tables, extracts actual maximal pieces and uses their minimizing input
pairs. A distributivity rewrite splits row computations. In a three-level
NAND example, the distance sums are $1,3,18,108$ with **216** variable
occurrences. Equating the last distance sum to the leaf count would be
wrong. The large-parameter checks separately test the list budget,
subcube union and a positive geometric gain using integer powers.

## Loop 6 · Vector XOR, strong protocols, and failed extensions

### Four-copy XOR with a density condition

Use [Mihajlin–Smal, Definition 10](https://eccc.weizmann.ac.il/report/2020/116/revision/2/download/).
For each block of $k$ outer bits, XOR the outputs of four disjoint
copies of one $k$-bit to $k$-bit map $G$ and feed the resulting blocks
to $f$. For all sufficiently large $k=4v$ there exists one $G$ working
for every $f$ whose arity is a multiple of $k$ in the following claim.

Take $r=k-2$, $M=2^r$, $R=2^v$. Use two input bits as a tag
$j\in\{0,1,2,3\}$. For a vector table $h$ from $r$ bits to $v$ bits,
$G(j,x)$ writes $h(x)$ in all four lanes except lane $j$, where it
writes zero. Fix the tags to $0,1,2,3$ in order in every block.
The resulting mixing matrix over $\mathbb F_2$ is $A=I+\mathbf 1\mathbf 1^\top$,
with $A^2=I$.

For each copy take the maximal pieces on its $r$ data bits as in
Loop 2, producing list $H$, cost $T$, and radius

$$
 Q=\min_x\max_{y\in\{0,1\}^v}\min_{z:h(z)=y}|H(x)\oplus H(z)|.
$$

Require that if $Q>0$, **some** ball centered at $H(x)$ of radius
$Q/64$ contains at least $M/(4R)$ input words, counting preimages.
One large collapsed fiber suffices. Other inputs can give distinct
outputs. For $b=\lceil\log(2r+20)\rceil$ and $c=r+5$, this class satisfies

$$
 S\ \ge\ \frac{M}{10\cdot16384\,c b v R^3}\ L(f)
     =2^{k/4-O(\log k)} L(f) \quad\text{as a multiplier bound}. \tag{6}
$$

**Proof.** A uniform random $h$ can be taken onto with all fibers of
size at least $M/(2R)$, by a binomial tail and union bound. Also every
subset of size at least $M/(4R)$ described by at most $M/(8R^2)$ bits
in the fixed decoder below hits every output label. Indeed, a fixed
such set misses a fixed label with probability at most
$\exp(-M/(4R^2))$. Multiplying by $R\,2^{1+M/(8R^2)}$ gives $o(1)$.
This union bound permits the proposed formula and ball to depend on $h$.

Suppose a positive-radius copy has
$T\le MQ/(16384cbR^2)$. Sample outputs as in Loop 3 with
$p=\min(1,32c/Q)$ and threshold $pQ/16$. Use a single center from the
hypothesis. The same tails, now union bounded over **all** $M$ inputs,
give a sample that includes the entire small ball in the accepted set
and excludes every point at distance $\ge Q/4$, with retained cost
$\le4pT$. The decoder stores the $r$-bit center input, sampled formulas
and unary threshold. It accepts by comparing the sampled outputs on a
word and the center. Its length is at most
$r+3b(4pT)+b+1\le M/(8R^2)$ for large $k$. Yet by definition of $Q$,
some label has all its preimages at distance at least $Q$ from this
center. This contradicts the hitting property.

For projection, choose a minimizing center and one nearest word for
each label. Compared with the center, at most $RQ$ entries change
in the entire matrix of representatives. Reconstruct every output
from the label by listing the exceptional labels as minterms, using
a complement if needed. Total cost is at most $vRQ$ leaves, also
valid when $Q=0$. To recover arbitrary outer bits, apply $A^{-1}=A$
to them to obtain the four labels in each block. Each label bit is
a parity of three bits costing at most ten De Morgan leaves. Summing
$10vRQ$ over the copies and using the lower bound on $T$ proves (6).
It is a size result for this restricted class. It does not give the
unrestricted $D(f)+\epsilon k$ conjecture.

### Hostile tests

**Strong answers can expose almost everything.** Take outer AND of
two rows and inner $r$-bit parity. Alice has both rows positive.
Bob announces which rows are negative. For one negative row, solve
ordinary KW there. With two, Alice sends her entire first row $u$,
Bob sends the first differing index $j$ in that row and then uses
the low bit of his second row to choose between answering $(0,j)$
and solving ordinary KW on row 1. Both continuations are possible
at every $(u,j)$ for $r\ge2$. All answers are strong.

In the KW formula the first-row cut contains parity once from the
single-negative case and $p=2^{r-1}$ copies of each signed raw
coordinate, counting both signs together, from the double-negative
case. Every $j$ can occur by flipping bit $j$ in $u$. The full distance
is $p+1$. Even after retaining a sublist with distance
$D\ge\lceil(p+1)/r\rceil$, every raw bit has at least $D-1$ copies
by its sensitive edge. Assign each bit to whichever $J_s$ contains
at least half its copies. For $D\ge2$, two points differing on an
assigned bit are separated there by $>D/64$. The two parity fibers
project onto all patterns on any proper coordinate subset. Thus
$K_0K_1\ge 2^{r-1}$, also when all bits are assigned to one side.
The polynomial lists in Loop 5 fail for large $r$. This is an
obstruction to automatic inheritance from strong correctness, with
no claim that this protocol is optimal.

**Padding and the sublist relaxation.** Start with parity of $r$ bits
AND a separate bit $y$. Conjoin one tautology
$(x_j\lor y)\lor(\neg x_j\lor\neg y)$ per parity bit.
The row list now has parity and two copies per literal index.
Its distance is three. The same projection argument forces
$K_0K_1\ge2^{r-1}$ on the full list. For $r\ge3$ the one surviving
parity piece suffices for the relaxed test. In the preceding strong
example its relative distance is too small for this repair.

The same issue appears in the vector proof. With $H(x)=x$ one has
$Q\le r$. A ball of radius $r/64$ has at most $2^{r/4}$ points by
the ball estimate, far fewer than $M/(4R)$ for large $r$. No argument
that quantifies over arbitrary lists can simply remove density.

**Parity towers.** Nested disjoint scalar parity layers of widths
$b_1,\dots,b_j$ collapse pointwise to parity on $B=\prod b_i$ bits.
A balanced XOR formula padded to the next power of two costs at most
$4B^2$ leaves. A table of length $2^r$ indexed by $r$ such parities
therefore has a De Morgan formula of size $O(2^r(1+B^2))$ by a
lookup tree. This is $O(n^3)$ on $n=2^r+rB$ inputs. It rules out
a supercubic lower bound for this particular multilayer candidate.
The vector operation in (6) uses nonlinear tables before mixing.

**Check.** The probe certifies every strong branch by factoring the
independent row pairs, enumerates all heavy-coordinate partitions,
and checks padded formulas and uneven parity groups. It also tests a vector encoding
that collapses exactly one fiber while revealing the raw word on
the others, verifies the missing-label balls, charges the exceptions
and inverts the four-lane mixer. Large powers separately check a
positive multiplier in (6).

## Audit record and remaining question

Only integer, rational and binary field operations are used in the
probe. All checks raise explicitly on failure. The formulas, protocols,
matrix slacks, tails and kernels are finite tests of the arguments.
The probabilistic existence results use the counting proofs above.

Both requested commands ran on CPU 6 with niceness increment 10,
virtual memory limit 1048576 KiB, warnings as errors, and bytecode
disabled. Normal Python and `-O` exited zero. Byte comparison agreed
on 594 bytes with SHA-256
`2a61bc9d5072aabd7cfe2d01b15830e1c7521fe98757f972f5fb964ed69ef6c5`.

```text
1 spectral: 60 PSD caps, 20 exact radii; submodularity 4 > 2
2 unrestricted distance: 286 tables, 65356 feature dual tests; 5 masked bits, 682 weak-only answers
3 compression: 286 exact decodes, 5 noisy thinnings, 5 rejected empty samples, 2 rational tails, 3 Hamming balls
4 affine: 46514 full-rank column sets, 90 coordinate, 546 one extra entry, 9 optimal menus
5 iteration: 84 formulas, 28 split cuts; three-level masses [1, 3, 18, 108], 3 large regimes
6 hostile: 3355440 strong input pairs by products, 124 mask splits, 392 tower identities, 4640 XOR tuples, 124 balls, 5 padded formulas
```

The sharp unresolved step for (4) is to force a growing mean number
of good nodes in **some small representation** of the shared-table
function, or to charge the formula above the pieces for processing the
many raw patterns when packing fails. Even $\mathbb E G=\omega(1)$
would suffice here if the representation had polynomial overhead.
Loop 2 shows exactly what is lost when the rest of the formula is
ignored. The strong protocol shows why correctness alone cannot
supply the missing structural theorem.
