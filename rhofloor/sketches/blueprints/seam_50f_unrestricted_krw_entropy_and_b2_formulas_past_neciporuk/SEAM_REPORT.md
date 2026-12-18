# Seam 50F · Translation information in unrestricted XOR composition

Stage 1 on `eb09d003f27f`. [Exact probe](probe_seam50f.py). The predecessor is
49F, `bd4ce2fab757`, [report at that commit](../seam_49f_krw_composition_and_formula_lower_bounds_past_n3/SEAM_REPORT.md).
The relative path is in the predecessor tree. That tree and this one are on different branches.

## Findings

A Boolean predicate on a vector may ignore a subspace of shifts. Let its
**dimension** $d$ here mean the codimension of that period subspace, equivalently
the log of the number of different translates of its truth table. Put $M=2^k$.
For a uniform random map $G:\mathbb F_2^k\to\mathbb F_2^k$, with probability
$1-o(1)$ the following hold simultaneously.

* Every nonconstant Boolean $p$, even chosen after seeing $G$, satisfies
  $L(p(A G(x)+B G(y)))=\Omega(d M/\log k)$ for **all** invertible $A,B$.
  Both copies use the **same** table. This holds for unrestricted full-basis
  formulas, hence for De Morgan formulas and ordinary deterministic KW leaves.
  A rare predicate such as $[z=0]$ gets the full $k$ factor.
* For any number of outer blocks and $t\ge2$ copies per block, each block
  contributes $\Omega(t M d/\log k)$ for its best single Boolean slice.
  There is a joint bound for $q$ slices with common period codimension $d_q$,
  replacing $d/\log k$ by $d_q/(\log k+q)$. This tradeoff is tight up to
  constants on coordinate selectors when charging just the block.
* Reuse $G$ at every node of a complete $t$-ary vector tree of height $h\ge2$.
  For **any** outer function with $b$ essential root blocks the lower bound is
  $\Omega(b t^h k M/\log k)$. The gain $M/\log k$ over the essential input
  scale occurs once. There is no product of $h$ such gains.

For the **different**, tagged table distribution of 49F, with high
probability the minimum over nonconstant one-block outer predicates
has exponent $3k/4+O(\log k)$ at four copies and $k+O(\log k)$ at five.
This removes the density test in a bound measured per essential block.
The four-copy upper witness also explains why counting the copies matters.

These statements concern **all formula trees**. They use neither packing
numbers nor promises at protocol leaves. The proofs give a composed,
single-output, **nonuniform** family with simultaneous tight bounds
$\Theta(n^2\log^2 n/\log\log n)$ over $B_2$ and
$\Theta(n^3\log n/\log\log n)$ over De Morgan, with $O(n\log^3 n)$ bits of
hardwired table. Putting that table on the input changes the comparison.
The explicit records remain open. The last loop proves a separate sharp
order barrier for a specified class of measures. I make no priority claim
and no complexity-class separation claim.

### Baselines checked in December 2026

* [Nečiporuk 1966 as surveyed by Boppana–Sipser, §5](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/boppana_sipser.pdf#page=44)
  and [Rossman, Lecture 3](https://www.math.toronto.edu/rossman/2429-L3.pdf)
  give $\Omega(n^2/\log n)$ for explicit full binary basis formulas.
  I found no stronger general explicit bound in the literature checked.
  [Beame et al.](https://arxiv.org/abs/1608.01932) study abstract limits of
  subfunction counting. [Razborov, Theorem 2](https://people.cs.uchicago.edu/~razborov/files/sub.pdf#page=5)
  gives $O(n)$ for nonnegative, literal-normalized, meet/join submodular
  formal measures on **all Boolean functions**. This already applies before
  adding XOR. The [printed volume dates to 1992](https://www.cambridge.org/core/books/abs/boolean-function-complexity/on-submodular-complexity-measures/199D89860A50ED698127E4C8ACF26DF9).
* For De Morgan, divide $n^3$ by $(\log n)^{7/2}(\log\log n)^3$ in
  [Håstad 1998, Theorem 8.1](https://www.csc.kth.se/~johanh/shrinkgeneral.pdf#page=16),
  by $\log^2 n(\log\log n)^3$ in [Tal's FOCS 2014 version](https://ieee-focs.org/FOCS-2014-Papers/6517a551.pdf)
  and by $\log^2 n\log\log n$ in the [revision](https://eccc.weizmann.ac.il/report/2014/048/).
  For a different construction [Tal 2017, §4.1](https://www.ias.edu/sites/default/files/math/csdm/16-17/TalSTOC2017.pdf)
  gives denominator $\log n(\log\log n)^2$. [Wang, TR26-127, §1.5](https://eccc.weizmann.ac.il/report/2026/127/download/#page=6)
  reports $\log n\log\log n$ via improved coefficient weight. These are
  near-cubic lower bounds. An $\Omega(n^3)$ bound with no loss would be stronger.
* [GMWW 2017](https://www.math.ias.edu/~avi/PUBLICATIONS/GavinskyMeWeWi_sicomp2017.pdf)
  use the universal **inner** relation. [Dinur–Meir, CCC 2016 / journal 2018](https://eccc.weizmann.ac.il/report/2016/035/)
  treat inner parity by communication, and [Filmus–Meir–Tal](https://eccc.weizmann.ac.il/report/2020/180/)
  give projection results including tight unweighted adversary inner functions.
  [Meir's multiplexor work](https://eccc.weizmann.ac.il/report/2019/120/)
  discusses completeness of that approach. [Meir 2023, formal Theorem 3.1](https://arxiv.org/pdf/2306.00615#page=24)
  has $\log L(f)+k-(1-\gamma)m-O(\log(mk))$, $\gamma>0.04$, for strong
  composition with some $k$-bit inner given nonconstant $m$-bit outer.
  The formal first term matters. [Chukhin–Kulikov–Mihajlin, STACS 2025](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2025.26)
  obtain $n^{3-o(1)}$ leaves for **strong**, scalar outer XOR with random inner.
* [Mihajlin–Smal, CCC 2021, revised text](https://eccc.weizmann.ac.il/report/2020/116/revision/2/download/)
  define vector XOR in Definition 10. The exponential formula multiplier is
  **Conjecture 15**, and Theorem 17 is conditional. Theorem 21 gives
  $1.5k-O(\log k)$ for the two-copy **universal** XOR game with some $G$.
  I could not verify the attributed unrestricted four-copy semi-balanced
  theorem in that paper. [TR26-348](https://eccc.weizmann.ac.il/report/2026/348/)
  proves selection and core results, including $m+k-O(\log k)$ for
  $U_m\diamond\mathrm{KW}_g$ for almost every $k$-bit $g$ when $m\le k^2$.
  None of these substitutes a strong or universal game for ordinary KW here.

Logs are binary, $\exp$ uses base $e$, and vector addition is XOR. Size $L$
counts variable occurrences with signed literals, constants free and arbitrary
binary tree shape. The full basis allows all 16 binary tables. Only ten
depend on both inputs. Signs can be absorbed or pushed to leaves. All
asymptotic gadget assertions use sufficiently large integer $k$. Finite
chart assertions use positive dimensions. Variable blocks are disjoint.

## Loop 1 · Can tree geometry rule out 49F's strong example?

**Attack.** Treat an early long message as incompatible with a real formula.
It can be sent with a binary decision tree, splitting only nonempty sets of
messages. For ordinary KW with Alice on the positive fiber, at each node
its rectangle has an Alice set and a Bob set. A leaf reporting disagreement
on a coordinate has a fixed orientation on that rectangle. Use the literal
that is one on Alice's side. OR at Alice nodes and AND at Bob nodes
preserve separation by induction. Binarizing a multiway node needs no
extra leaves. A strong protocol gives an ordinary one by forgetting the
extra output guarantee. Thus the 49F example itself yields a real formula
with the same leaves, also allowed over $B_2$. No property of **all** such
formula trees can exclude that tree. A converse preserving the original
message rules is unnecessary. Ordinary KW also follows from De Morgan
formulas by descending to a separating child. A full-basis formula with
XOR need not admit this latter cost-preserving descent.

The probe reconstructs 49F's two odd-parity rows against the complement
at width three, including the low-bit choice after Bob's first difference.
Its 768 ordered pairs give a binary separator with 13 maximal first-row
pieces and minimum cross-distance five. Repeated literals really occur.

**Replacement invariant.** Fix $2k$ distinguished data variables. Suppose
a formula has $T>0$ occurrences of those variables. Specialize all others
in $q\ge1$ ways. On the original tree retain the distinguished leaves
and all branching nodes with distinguished descendants in both children.
This is one ordered tree of $2T-1$ nodes. The path above each retained
node up to, but excluding, the next retained node (or through the root)
implements one unary map for each context, including possible constant
maps. Keep even paths whose outputs are constant. Record at every node
its gate or signed variable in $u=\lceil\log(4k+16)\rceil$ bits, then
$q$ two-bit unary tables. Prefix order is decodable by arity. The number
of ordered $q$-tuples with $1\le T\le s$ is at most

$$
                   2^{\,2s(u+2q)+1}.                         \tag{1}
$$

This includes arbitrary computation on the external inputs and arbitrary
interleaving. Contexts need no names, only the induced maps. One cannot
charge just two bits per path for the entire tuple. A side variable
controlling XOR can flip the orientation independently across its
assignments. Compare 39H, `fd42e5d`, §2, which cuts a shared tree for
matching functions. Here the shared tree is used for joint encoding.

## Loop 2 · What can two copies identify when most labels are hidden?

Let $V=\mathbb F_2^k$. For $p:V\to\{0,1\}^q$ define

$$
 P(p)=\{z:\forall x,\ p(x+z)=p(x)\},\qquad
 d(p)=k-\dim P(p).
$$

The periods form a subspace, and two full translated tables agree exactly
on the same period coset. For $C\subseteq V$ define
$R_C(y)=(p(y+c))_{c\in C}$. For uniform $Y\in V$,

$$
 H(R_C(Y))\ \ge\ (|C|/M)d(p),\qquad
 0\le -\log\Pr[R_C(Y)=R_C(y)]\le d(p).                         \tag{2}
$$

For the entropy bound, take all $M$ shifts of the coordinate set $C$ in
the full translated table. Each projection has the same entropy by uniformity.
In a fixed order, the chain rule on each projection conditions on a subset
of earlier coordinates, so the sum is at least $|C|$ times the full
entropy $d(p)$. The pointwise bound holds because each atom contains an
entire coset. For nonconstant $p$ and $|C|>M/2$, no atom has more than
$M/2$ words. If an atom $X$ were larger, the translates $X+c$ would
intersect pairwise, forcing one common value, and their union would be $V$.

**Attack.** Entropy alone does not give a worst-case charge of $d$ per
row. For $p=[z=0]$, a fraction $1-|C|/M$ of rows have the all-zero
profile despite $d=k$. Also $G$ a permutation and this predicate with
identity mixers gives ordinary equality, computable with $O(k)$ leaves.
Randomness of the repeated map, including collisions, matters. A single
copy fails even more directly for any nonsurjective $G$ by choosing a
missing target. For a bijection choose a literal after its inverse.

**Anchor experiment.** Expose $G$ on a fixed set $I$ of $3M/4$ input words
and write $S=G(I)$. Values on the remaining $m=M/4$ words are independent
and uniform. With high probability $|S|>M/2$ since its mean is at least
$M(1-\exp(-3/4))$ and changing one draw changes its size by at most one.
For any invertible $A,B$, $AS+BS=V$ by intersection of two strict
majorities. Hence any proposed table

$$
              F(x,y)=p(A G(x)+B G(y))
$$

determines $p$ uniquely from $I\times I$ given the exposed values and
mixers. Reject inconsistent entries. Exactly half does not suffice,
as witnessed by a hyperplane with identity mixers. For each fresh $x$,
the values on $\{x\}\times I$ prescribe one profile $R_{BS}(A G(x))$,
again rejecting inconsistent duplicates. Affine offsets can be absorbed
into $p$. Loop 3 ensures that the total information in these prescribed
profiles is large even for adversarial $p$. Repeated labels in $I$ do
not change the profile probabilities since all their entries must agree.

## Loop 3 · Uniform information despite adaptive outer tables

**Attack.** For one fixed $p$ a concentration estimate gives failure
$\exp(-\Omega(M))$. Paying for all $2^{qM}$ tables with that tail fails.
Using a typical predicate would lose the quantifier needed for iteration.

**Small exceptional family.** With probability $1-o(1)$ over the anchors,

$$
             |V\setminus(X+S)|\le M/k^2
              \quad\text{for every } |X|=k^2.                 \tag{3}
$$

For fixed $X$ the expected uncovered count is at most
$M\exp(-3k^2/4)\le M/(2k^2)$. A replacement changes the count by at
most $k^2$. The bounded differences inequality gives failure at most
$\exp(-2M/(3k^8))$, sufficient for all $\le 2^{k^3}$ choices. Here the
inequality used for independent draws with replacement sensitivities $c_i$
is $\Pr[Z-\mathbb E Z\ge a]\le\exp(-2a^2/\sum c_i^2)$, also valid for
$-Z$. It follows by exposing draws one at a time, applying the bounded
interval exponential moment bound to martingale differences of conditional
range length $c_i$, then optimizing the exponential Markov bound.
Equation (3) applies to $BS$ by replacing $X$ by $B^{-1}X$.

Fix these anchors and $C=BS$. If any profile has at least $k^2$ preimages,
choose $X$ of that size in the atom. For each $c\in C$ the predicate is
constant on $X+c$. Join all members of each such set. Every covered
component has size at least $k^2$ and at most $M/k^2$ vertices are
uncovered. Given $X,C$, the values on at most $2M/k^2$ components specify
the entire vector predicate. Consequently at most

$$
                   2^{\,k^3+2qM/k^2}                         \tag{4}
$$

predicates can have a large atom. This is a count of possible **outer
truth tables**, with no constraint on the number or geometry of formula
outputs.

For $1\le q\le k$ and $d=d(p)>0$, let $Z_x$ be the surprise in (2) at
$y=A G(x)$ for each fresh $x$. If all atoms are smaller than $k^2$ then
each $Z_x>k-2\log k\ge d/2$ for large $k$. For each remaining fixed
predicate, conditional on the anchors the $Z_x/d$ are independent in
$[0,1]$ with means at least $1/2$. The probability their sum is below
$m/4$ is at most $\exp(-m/8)$. Union over (4), at most $2^{2k^2}$
ordered mixer pairs and $k$ choices of $q$ costs $o(1)$. Thus with high
probability **every** such predicate and mixer pair has

$$
                     \sum_{x\notin I} Z_x \ge Md/16.          \tag{5}
$$

**From information to size.** Still condition only on the anchors. Fix
a proposed encoding (1), $q,d,A,B$. Decode the tuple of tables and recover
the unique candidate $p$ using the anchor square. Reject wrong dimension
or incompatible profiles. On a match, the sum in (5) is already determined
by the proposed entries and anchors. If it is too small the encoding cannot
match on the event (5). Otherwise independence on fresh rows bounds the
probability of matching those entries by the product of the prescribed
atom masses, at most $2^{-Md/16}$. This calculation does **not** assume
independence after conditioning on (5). The tail failure was paid separately.

With $s=Md/(64(u+2q))$, (1) costs at most $2^{Md/32+1}$. Sum over
$d,q\le k$ and both mixers. The total failure is $o(1)$. A zero-data tree
cannot realize a nonconstant $p$ because the anchor square covers $V$.
We have proved the following simultaneous statement.

> If $q$ specializations of any full-basis formula give the output bits
> of $p(A G(x)+B G(y))$, then its number $T$ of occurrences from the
> two words satisfies
> $$ T>\frac{M d(p)}{64(u+2q)}\qquad(1\le q\le k,\ d(p)>0). \tag{6} $$

The cost counts raw data occurrences wherever they occur in the tree.
Their projections onto a single row may all be distinct. The anchor proof
bypasses the raw-literal obstruction in 49F Loop 2 by testing what the
**whole formula** outputs on an overlapping system of input pairs.

## Loop 4 · Many copies, many contexts and repeated composition

For an outer Boolean function $f$ on words, define $F$ by replacing
each input word $i$ by
$z_i=c_i+\sum_{j=1}^{t_i} A_{ij}G(x_{ij})$, $t_i\ge2$, with all matrices
invertible. Take any $q$ settings
of all words except $i$. Write the resulting $q$ Boolean functions of word
$i$ as one vector $p$. Set

$$
 \rho_i=\max_{1\le q\le k,\ \mathrm{settings}}\frac{d(p)}{u+2q}.
$$

Inessential blocks have $\rho_i=0$. Beyond $k$ contexts the intersection
of periods can always be witnessed by at most $k$ of them, by keeping only
strict dimension drops. With the same high probability as above, for every
such $f$, including arbitrarily many blocks,

$$
                  L(F)\ \ge\ \frac M{128}\sum_i t_i\rho_i.    \tag{7}
$$

Indeed, leave any two copies of block $i$ free, fixing the others in that
block identically across contexts. Their offset only translates $p$.
All other word settings can be realized because any two copies cover
$V$. Apply (6) on that pair. Sum over unordered pairs and divide by
$t_i-1$, the multiplicity of each occurrence. Sum over blocks. There is
no union over arities, trees, settings or copy counts beyond (6).
For a single Boolean slice of dimension $d$ this gives the announced
$\Omega(t_i M d/\log k)$. For De Morgan it is also a leaf bound on
weak KW, hence gives a depth bound by taking logs. No optimal depth is
identified with log minimum size.

**Sharp context test.** Suppose $q\le k$ outside settings select the
first $q$ coordinates of one mixed word, and these are the only outputs
requested. With $t$ copies the charged data cost is exactly of order
$t M q/(\log k+q)$ over $B_2$. The $q$ projections jointly have dimension
$q$. For an upper bound, compute all $q$ output predicates of each copy
separately, gating them by external selection and taking XOR across copies.
Each predicate costs $O(M/\log k)$ by the construction below. Alternatively
use a decision tree on each copy, with its terminals functions only of the
external selection. This costs at most $2(M-1)$ data leaves per copy.
The offset is free in this accounting. A constant number of copies also
works over De Morgan with constant overhead. This shows why charging
$kM/\log k$ per block whenever the **intersection** of periods is trivial
would fail for general contexts.

**Elementary formula upper bound used here.** Split $k$ variables roughly
in half. In the first half reserve $a$ tag bits and $2^\ell$ code bits,
$\ell=2^a=\Theta(\log k)$, choosing the largest such $\ell$ that fits.
Group assignments to this half by the unused bits and the offsets
$w_j=x_j+\mathrm{bit}_z(j)$ of the code bits, where $z$ is the tag and
$0\le j<2^\ell$. Each group has $\ell$ assignments. Any prescribed
$\ell$-bit pattern on that group is the signed literal at its pattern
index, with sign chosen by $w_j$. For a group, mux on the second half,
putting the appropriate signed literal at each terminal. Gate by membership
in the group, testable by $O(k\ell)$ leaves via minterms. OR over groups.
With first half length $a'=\lfloor k/2\rfloor$ this takes
$O((2^{a'}/\ell)(2^{k-a'}+k\ell))=O(M/\log k)$ De Morgan leaves.

### Why repeated use of the same random table is possible

**Attack.** An arbitrary nonconstant postprocessing can reduce dimension.
For permutation $G$ choose $p$ to undo it and project one bit. Also, if
siblings can realize only a small alphabet, even essentiality may disappear.

**Connectivity lemma.** For a uniform map $G$, with probability $1-o(1)$,
every nonconstant function $p\circ G$ has dimension $>k-a$, where now
$a=\lceil\log(32k^2)\rceil$. For each $a$-dimensional subspace $W$, join
two cosets whenever their sets of $G$ values intersect. A $W$-periodic
postprocessing is constant on each connected component. If disconnected,
some nonempty $j\le M/(2s)$ cosets, $s=2^a$, have disjoint image from
the rest. Fix such a cut and expose the rest first. Its image has size
less than $M/8$ with probability at most
$2^M(1/8)^{M/2}=2^{-M/2}$. Otherwise the $js$ fresh draws avoid it with
probability at most $(7/8)^{js}$. The union bound is at most

$$
 2^{k^2}\left(2^{M/s-M/2}+
       \sum_{j\ge1}(2^k\exp(-s/8))^j\right)=o(1).
$$

The subspace count uses ordered generators. If a nonconstant postprocessing
had period dimension at least $a$, one such $W$ would contradict connectivity.
This proof also applies to arbitrary relabeling of the outputs.

**Iteration.** Use a complete tree of height $h$ for each essential root
block. A node on $t\ge2$ children computes $c+\sum_j A_jG(z_j)$.
All internal outputs are onto, by induction. For any nonconstant Boolean
test of a parent's output, **every** child is essential. Indeed, after
fixing all but that child and a sibling, the possible translates of
$A_jG(V)$ by the sibling intersect pairwise and cover $V$. Independence
of the child would force the test constant. Thus some sibling settings
induce a nonconstant Boolean test on that child, of the form $p\circ G$.
It has dimension $>k-a$ by the lemma.

Start with any witnessing context for each essential root. Propagate
separately down each path, realizing the chosen sibling words by disjoint
subtrees. For $h\ge2$ every bottom internal node now has a single
outside context with dimension $>k-a$. Charge those disjoint bottom
blocks by (7), or its pair proof. With $b$ essential roots,

$$
 L(F)\ \ge\ \frac{b t^h M(k-a)}{128(u+2)}
       =\Omega\left(\frac{b t^h k M}{\log k}\right).           \tag{8}
$$

These simultaneous properties of $G$ are intersected once, irrespective
of height. Putting a separate charge on each ancestor would reuse the
same occurrences. For one root with a $k$-literal conjunction at the top,
direct $B_2$ substitution costs at most $k(CtM/\log k)^h$ for an absolute
$C$, absorbing the mixers into the coordinate predicates. Equation (8)
has only one factor $M/\log k$. Even at $h=2$ that gap is exponential
in $k$. The lower bound depends on block activity and translation
dimension, whereas Conjecture 15 asks for a multiplier of $L(f)$ itself.

## Loop 5 · Four tags, a fifth copy and the cost of explicitness

### Retesting the actual tagged map in 49F

Set $k=4v$, $r=k-2$, $N=2^r$, $R=2^v$. Choose $h:\mathbb F_2^r\to
\mathbb F_2^v$ uniformly. On tag $j\in\{0,1,2,3\}$ and word $x$, the
gadget writes $h(x)$ in all lanes except $j$, which receives zero.
Equivalently its value is $D e_j h(x)$ with the lane matrix
$D=I+\mathbf1\mathbf1^\top$, $D^2=I$. Absorb $D$ into the outer
function separately on each block. The effective lanes are now the
four XORs grouped by tag. This is a different distribution from Loop 3.

With high probability all fibers have between $N/(2R)$ and $2N/R$ words
by the binomial tails and a union over $R$ labels. We use the following
two facts simultaneously for **every** nonconstant Boolean test $p$
of a lane, in either basis.

1. $L(p(h(x)))=\Omega(Nv/(R\log k))$. For a fixed $p$, the predictions
   from a proposed formula are tested against independent bits with
   bias $\alpha=|p^{-1}(1)|/R$. On the fiber-size event a matching
   prediction has at least $\alpha N/2$ ones and $(1-\alpha)N/2$ zeros.
   Its unconditional probability of matching with those counts is at
   most $2^{-NH_2(\alpha)/2}\le2^{-Nv/(2R)}$, using binary entropy
   minimized at an endpoint of $[1/R,1-1/R]$. Pay $2^R$ for all tests
   and at most $2^{2s\lceil\log(2r+16)\rceil+1}$ for formulas up to $s$
   leaves by direct prefix encoding. This is sufficient since $R^2=o(N)$.
2. $L(p(h(x)+h(y)))=\Omega(Nd(p)/\log k)$. Expose $h$ on half the
   inputs. With failure at most $R\exp(-N/(2R))$ these anchors hit
   every label. Given any proposed formula table, the anchor square
   specifies $p$. A fresh row must now hit a prescribed coset of
   $P(p)$ or fail, costing exactly $d(p)$ bits per compatible row.
   Union over formulas and $1\le d(p)\le v$ as in (6). No union over
   predicates is needed.

**Four copies.** Every outer block is onto by fixing the four distinct
tags. In a witnessing context for an essential block at least one lane
is essential. Fix the other lanes and apply fact 1 to that copy.
Sum over disjoint essential blocks to obtain
$\Omega(bNv/(R\log k))$. For a one-block upper witness choose the test
that the effective word equals a specified tuple of four **nonzero**
lane values. Every lane must occur, so the tags must be a permutation.
OR over 24 assignments, testing each required fiber by a disjunction
of at most $2N/R$ minterms. Cost $O(kN/R)$ in either basis. This
pins down the minimum to within $O(\log k)$ as a factor.

**Five or more.** Use two equal tags in the sensitive lane and three
other tags to fix the remaining lanes. Extra copies can contribute zero.
Fact 2 yields $\Omega(N/\log k)$ per selected five. Averaging over
five-subsets gives $\Omega(btN/\log k)$ for $t\ge5$. For five copies
choose the outer test to be a single effective output bit. A constant-size
XOR of tagged scalar functions costs $O(N/\log k)$ in either basis by
the elementary upper bound. Thus the minimum for five is tight in order.

This explains both the gain and its limit. With four copies one can force
a single sparse test of each lane. Five let us observe all translations
of the sensitive test on a pair. Unlike 49F (6), neither conclusion
charges an arbitrary number of occurrences in a minimum outer formula.
For outer size $L(f)$ the four-copy guarantee as a multiplier loses
$L(f)/b$ relative to its per-block scale. For example, on the subclass
$L(f)\le b\,2^{k/2}$ it still gives
$2^{k/4-O(\log k)}L(f)$ with unrestricted leaves, and on
$L(f)\le b\,2^{(1/2-\epsilon)k}$ the exponent gains $\epsilon k$.
This is a restriction on the target, with no representation hypothesis.

### Single-output families on the two sides of the advice boundary

Return to the square random $G$ of (6). Take four independent input words,
XOR their four images, and test for zero. The zero predicate has trivial
period group. Equations (6)–(7) and the elementary coordinate upper
bound give $\Theta(kM/\log k)$ in both bases. A fixed four-bit parity
costs only a constant even over De Morgan. This test is sensitive to
collisions of $G$ and does not require distinct input values.

Replace each data bit by a disjoint parity of width $w\ge1$. Over $B_2$
the size multiplier for **any** outer function is exactly $w$.
Substitution gives the upper bound. Keep one uniform position per parity
and fix the rest to zero. Each restriction computes the outer function,
and the expected number of surviving occurrences before simplification
is the original count divided by $w$. Over De Morgan the multiplier
is $\Theta(w^2)$ by [Tal, Theorem 2.6](https://www.ias.edu/sites/default/files/math/csdm/16-17/TalSTOC2017.pdf#page=4).
Composing several such disjoint scalar layers simply replaces $w$ by the
product of their widths.

**Hardwired table.** Take $k$ a sufficiently large power of two and
$w=M/(4k^3)$, giving $n=4kw=M/k^2$ data bits. Since $k=\Theta(\log n)$,

$$
 L_{B_2}=\Theta(w k M/\log k)=\Theta(n^2 k^2/\log k),\qquad
 L_{\rm DM}=\Theta(w^2 k M/\log k)=\Theta(n^3 k/\log k).        \tag{9}
$$

These are simultaneous unrestricted lower and upper bounds for almost
every table on those lengths. This family is evaluable in polynomial
time with $kM=nk^3$ advice bits. A fan-out circuit of $O(n+kM)$ gates
also suffices by four ordinary lookups. This is a separation from the
numerical scales on a nonexplicit composed family, with no new general
counting record asserted.

**Input table.** Use the same four-copy collision function with all
$kM$ table bits as inputs and $w=M$, so total length $n=5kM$. This
is uniform in P on these lengths, with zero elsewhere if desired.
Fix a good table for a De Morgan lower bound
$\Omega(M^2 k M/\log k)=\Omega(n^3/(\log^2 n\log\log n))$.
For $B_2$ one can remove the $\log k$ loss from separate table fixing.
With one bit per address position, fix the last two words equal to cancel.
Varying the table gives **every** equality partition on the $M$ input
words, since $M$ labels suffice. Already, label the first $M/2$ words
distinctly and assign the rest freely among those labels. The resulting
$(M/2)^{M/2}$ matrices differ on comparisons to the first half.
For a fixed formula tree with $T$ first-pair occurrences only the unary
tables of Loop 1 need vary, giving at most $4^{2T-1}$ matrices for
$T>0$ (zero occurrences cannot do this). Hence $T=\Omega(kM)$.
Keeping one uniform live bit per parity in the first pair gives an
original data charge $\Omega(w k M)$. The matching $O(w k M)$ upper
bound uses lookup trees for the $k$ output bits, with each address
occurrence replaced by its width-$w$ XOR. Thus this explicit target
has $B_2$ size $\Theta(n^2/\log n)$. Counting the hardwired table as
input is precisely where (9) loses its advantage.

## Loop 6 · A ceiling for combined affine and spectral tests

**Attack.** Squared sensitivity norm escapes meet/join submodularity,
but on two-bit XOR it gives four at a gate of literal cost two. It is
not itself a full-basis formal complexity measure. A fixed affine
injection $x=Az+c$ sends a parity $u$ to a signed parity of weight
$|A^\top u|$. As in 49F (3), for a distribution independent of the
formula, the worst expected size ratio on nonconstant functions is
$\max_i\mathbb E|A_{i,*}|\ge k/n$, $1\le k\le n$. Substitute at each
leaf for the upper bound and use a maximizing literal for equality.
A menu of $B$ rank-$k$ maps can kill at most $B(2^{n-k}-1)$ nonzero
parities. For $n\ge2k$ the integer lower bound $2^k+1$ is attained
by pulling back the lines of $\mathbb F_{2^k}^2$ under projection of
the parity vector onto $2k$ coordinates. Each pullback is a
codimension-$k$ kernel. This last result concerns *choosing a map
per parity*. Below we keep all charts at once.

### A joint barrier

Use any finite collection of the following nonnegative coordinates on
functions $F$ of $n\ge1$ variables.

* For any nonempty **fixed** set $X$ of input words consider the strings
  $(F(c+x))_{x\in X}$ as $c$ varies. Delete constant strings, identify
  a string with its complement, and let $R_X$ count remaining types.
  Use $C_X=\log(1+4R_X)$. Arbitrary shapes include affine subspaces,
  unions of charts translated together and ordinary coordinate blocks.
* On any affine chart $z\mapsto Az+c$ of rank $j\ge1$ with $j$ columns,
  use the square of any score at most $j$ on all $j$-bit functions and
  equal to weight on signed parities, zero on constants. Examples
  include the sensitivity operator norm and the optimal signed
  spectral adversary ratio. For the former the sensitivity graph has
  degree at most $j$ and is regular of the claimed degree for parities.
  For the latter, earlier-coordinate equality masks are averages of
  isometries by row and column signs. Summing the first-difference
  pieces gives the upper bound $j$ on norm divided by maximum masked
  norm. Apply this on essential coordinates for parities with dummy
  inputs by using that the relevant coordinates already separate
  opposite fibers. The sensitivity matrix attains the weight ratio
  because its nonzero coordinate masks are matchings.

Write $v(F)$ for the entire vector. Let $\Phi$ on the nonnegative
orthant be coordinatewise nondecreasing, subadditive **on vectors**
and positively homogeneous. Assume only that $\Phi(v(\chi_u))\le|u|$
for every parity, including literals and zero, as required of a
sound $B_2$ lower bound. The charts and aggregator may themselves be
chosen for a target if this parity calibration still holds. Define

$$
 B_n=\max_{1\le s\le n}
 \frac{\log(1+4\min(2^n,2^{2^s-1}-1))}{s\log 5}.
$$

Then, simultaneously over all such choices,

$$
            \Phi(v(F))\le n B_n + \frac{2n^2}{n+1}
                   = O(n^2/\log(2n)).                         \tag{10}
$$

With only spectral coordinates the first term disappears. This applies
also to suprema over nonnegative linear weightings satisfying the
calibration. It is a barrier for a specified aggregation rule. Separate
gate subadditivity of $F\mapsto\Phi(v(F))$ does **not** imply these
vector hypotheses.

**Proof.** If $s$ input positions vary on $X$, then $|X|\le 2^s$.
At most $2^n$ shifts occur and there are at most $2^{|X|-1}-1$
nonconstant strings up to sign. Each varying literal gives exactly
$\log5$ in this coordinate, every other literal gives zero. For $s=0$
the target score is zero. Thus $B_n\sum_i v(x_i)$ dominates every count
coordinate. Splitting at $(\log n)/2$ gives $B_n=O(n/\log(2n))$.

For uniform $u$, $A^\top u$ is uniform on $j$ bits, so
$\mathbb E |A^\top u|^2=j(j+1)/4$. Consequently
$(4n/(n+1))\mathbb E v(\chi_u)$ dominates every spectral coordinate
simultaneously, since $j\le n$. Add these two dominating vectors and
apply the hypotheses with $\mathbb E |u|=n/2$. This proves (10),
including its stated spectral-only version. It handles even charts
on which different individual parities cancel.

**Order sharpness.** For any binary table $g$,

$$
 R_X(g(F,H))\le R_X(F)+R_X(H)+4 R_X(F) R_X(H).
$$

If one input string is constant, a nonconstant result has the other's
type. Otherwise each type pair has at most four orientations. Hence
$C_X$ is gate subadditive. For disjoint sets of varying coordinates,
$\sum_X C_X/\log 5$ is a sound full-basis measure by literal calibration.
Take $m=\lfloor2^r/r\rfloor$ disjoint $r$-bit banks, an external
selector of a bank and a shared $2^r$-bit table addressed by that bank.
For $X$ the coordinate cube of one bank, fixing the selector and
varying the table supplies all $2^{2^r}$ strings. Hence each count
score is $\Omega(2^r)$ and their normalized sum is
$\Omega(n^2/\log n)$ for total length $n=\Theta(2^r)$.
For spectra alone, summing the squared sensitivity norms on the $n$
individual coordinate lines through zero is sound by essential arity
and reaches $n$ on parity. Thus both orders are attained.

### What remains open

The arbitrary-target lower bound (7) remembers how many translations
matter **locally**. An outer table on one $k$-bit word may have size
$\Omega(M/\log k)$ by counting while its dimension is at most $k$.
For that case (7) at fixed $t$ can supply at most an order-$k$ ratio
to outer size. Even connectivity across all levels does not recover
repeated uses of a hard outer predicate. A superpolynomial iteration
would need to charge those uses inside overlapping ancestor computations.
Equation (10) also leaves open measures that use the actual arrangement
of the strings, or nonlinear operations outside its hypotheses. No
bound here rules out all non-submodular formal measures. Minimum
formula size itself is one.

## Audit record

The [probe](probe_seam50f.py) uses integers and exact fractions. Each
fault is run separately and must trigger an explicit checked mismatch.
An unrelated exception aborts the run. Both direct runs on CPU 6 under
`ulimit -v 1048576`, `nice -n 10` and `taskset -c 6` used
`python3 -W error -B`, with `-O` added for the second. Both exited
zero with empty stderr. Byte comparison agreed on **300 bytes**,
SHA-256 `a645509ae68cd70e969d79f8ce0100a7110a2e760f52724d347453ee5afff0b1`.

```text
tree (768, 13, 4096) mutants rejected 5
entropy (14280, 256) mutants rejected 3
counting (112, 1296, 81) mutants rejected 4
iteration (288, 216, 10, 8) mutants rejected 4
tags (1944, 64) mutants rejected 3
barriers (16384, 56) mutants rejected 3
examples ([2, 5, 15, 52], 208, 27) mutants rejected 3
```

The rows count protocol pairs, pieces and context evaluations, then
entropy inequalities and rejected inconsistent tables, overlap graphs
and exact row multiplicities with a low-information tail, connected and
disconnected coset tests with copy pairs and depth-three witnesses,
accepted tagged tuples and predicted strings, gate inequalities and
full-rank column sets, then partition counts, signed literal decodes
and live-position choices. The 25 injected faults include replacing
min by max, dropping signs or affine offsets, ignoring conflicting
entries, treating incomplete profiles as uniform cosets, changing
product probabilities to sums and omitting context costs. The finite
examples check proof mechanisms. The asymptotic claims use the proofs above.
