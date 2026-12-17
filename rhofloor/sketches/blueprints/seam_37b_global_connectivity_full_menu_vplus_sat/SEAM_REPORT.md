# Seam 37B · Global connectivity of a normalized SAT menu

Stage 1. [Exact probe](probe_seam37b.py). The starting point is Seam 36B,
*How much of a tripod can a SAT program change?*, §§1–4 and 6–8.
I include the necessary constructions and arguments here.

## Outcome

**Unrestricted $\omega(N)$ positive SAT volume remains open.** I get a
sharp obstruction to concentrating the remote interactions on a few
inputs, even with exponentially many different ways of connecting them.
I also get two barriers. The second passes a substantially stronger
rank test than the one used to prove the obstruction.

* At constant cost factor one can give **every two different old traces**
  one component containing **all** their changed old wires, including
  controls. Even two such comparisons at arbitrary programs share a
  linear number of changed wires and a common graph minor of linear
  treewidth, both measured in the original wire count. This survives local
  support splitting, arbitrary independent private shares and exact
  summation. The assertion concerns original trace differences.
* Use $k=\Theta(N)$ bits per bank. Give each input position any list
  of at most $2^\ell$ output positions, fixed before programming. At
  suitable typical settings the SAT predicate cannot be a sum of
  $2^{N^{1-\xi}}$ products of independent pieces with only a small
  fraction of inputs reaching outside their lists in each product.
  **At least one product must have $(1-\epsilon)k$ or more such inputs.**
  Here $\epsilon,\xi>0$ are arbitrary fixed constants, and
  $\ell=\Omega_{\epsilon,\xi}(\log N)$. The leading 1 is maximal.
  Partitions can change with the program and summand. Factors can be
  signed, high arity, nonlinear and computed by cyclic graphs.
* On physical data coordinates this works in the original 36B menu
  **after fixing the lifts**, simultaneously for all their values,
  tags, pair swaps and data translations. Even arbitrary fixed
  bijections of **each entire bank** are allowed in the spectral
  version, with the lifts available as inputs. For the latter
  near-unit bound I allow a common shift of the label numbers as well
  as the shifts inside labels. This uses the same SAT layout. I give
  the bound without that change too.
* Consequently $V=\Omega_{\epsilon,\xi}(N\log N/h)$ if after the
  allowed branching each connected piece has at most $h$ inputs
  from the first bank. A weaker hypothesis on path congestion
  suffices. For $h=o(\log N)$ this is superlinear. The obstruction
  also applies after contracting away redundant factors. No bound
  on the total number of original tripods is needed.
* A linear normalized coded join has nearly full rank on the same
  sparse tests under **every** fixed pair of bijections. It even
  handles arbitrary irregular pin fibers and linearly many pins in
  the other bank. Its code is used in the actual Boolean answer.
  This last graph computes a different predicate. The theorem
  forces extensive reuse on SAT, and this graph demonstrates why
  one cannot just bound that reuse from binary edge capacities.

The estimates are for the packed lengths below. All logarithms are
binary. A graph has binary wires and tables with at most three
ports. A wire has two table ends or one table end and one exterior
end. $V$ counts wires and tables. Contraction sums the products of
nonnegative table entries over the internal bits. A positive trace
is one positive summand including the exterior assignment. The sum
must be exactly the Boolean value on **all** inputs. No uniqueness,
time order or rationality assumption is made in the lower bounds.

## 1. Can all the programs force too many incompatible components?

Compare two positive traces. On changed wires one can exchange the
values of the two traces on a whole connected component. More
generally split connections locally so every resulting component
can still reverse independently in support. For example on three
changed ports one can keep just the relative XOR of a pair if the
observed complementary rows and another complementary pair are
supported. On two changed ports one can keep their relative XOR.
The following construction resists even arbitrary choices of such
local splits. The only property used is independent reversibility.

### A sparse code with unique internal extension

For $q$ independent bits take $n_0=2q$ coordinates, each sending
six incidences independently to $q$ parity checks, allowing
multiplicities. Dimension is at least $q$. A word of weight $u$
in the kernel touches at most $3u$ checks. For $3u\le q$ the
probability of any such word is bounded by
$$
 {2q\choose u}{q\choose 3u}(3u/q)^{6u}
 \ \le\ [54 e^4(u/q)^2]^u ,
$$
where $e$ is the base of natural logs. Summing to $\delta n_0$ for
a sufficiently small fixed $\delta>0$ gives $o(1)$, by splitting
at $\sqrt q$ and using geometric series. Fix a successful graph.
Choose information coordinates by elimination and pin any surplus
information coordinates to zero. Every message has exactly one
codeword $C(x)$, and the code is linear. Copies for the incidences
use equality trees, checks use XOR trees and final pins. The number
of ports, wires and tables is linear even at checks of large degree.
All internal values are determined. A dense generator matrix need
never be evaluated gate by gate.

### A common set of changed wires for every two comparisons

Use the $q$ old wires of **any** join as the message, tapping each
with a ternary equality, including the exterior wires. In addition
to the code form $p=C_0 n_0$ binary markers. Each is the XOR of two
independent draws, a draw returning a pinned zero with probability
$1/2$ and a uniform code symbol otherwise. Make these choices
once when constructing the graph.

Any two nonzero code differences have supports $S,T$ of size at
least $\delta n_0$. If the intersection has size at least
$\delta n_0/2$, one draw there and one pinned zero suffice. Otherwise
one draw from each exclusive part suffices. In both cases the
marker changes in **both** comparisons with probability at least
$c=\delta^2/8$. This includes two identical differences.
If $Z$ counts common changes then
$\mathbb E 2^{-Z}\le(1-c/2)^p$. Thus $\Pr(Z<cp/2)$ is exponentially
small in $p$. A union bound over at most $2^{2q}$ pairs of
differences gives a choice with at least $\eta p$ common markers
for every pair, $\eta=c/2$, taking $C_0$ sufficiently large.

On the markers put a fixed graph with $O(p)$ edges in which any
two disjoint sets of size at least $\eta p/8$ have an edge between
them. Indeed sample $C_1p$ independent uniform ordered pairs.
The failure probability is at most
$3^p(1-2(\eta/8)^2)^{C_1p}$, which tends to zero for a suitable
constant. Ignore loops. For each edge feed its two markers to
an XOR and close the result with an all-ones unary. Use separate
copy leaves for every read. Keep a wire for each marker even if
it is unused. The attachment has exactly one extension of weight
one per old trace. It cannot repair a NO input.

**Why all changed old wires are joined.** Reverse any one
component meeting a changed old wire. The resulting message differs
from the first message. Every marker changed by this new difference
lies in that component since its value is forced given the new
message. Two such components would give two nonzero differences
with disjoint changed marker sets. This contradicts the simultaneous
intersection guarantee. In fact reversing the one component already
changes the entire message, so all markers that change are in it.

In either comparison, the subgraph induced by its changed markers
is a minor of the changed connections. A changed equality tree
connects all its reads. At a graph edge with both markers changed,
the XOR output is unchanged and the two changed inputs must join.
Contract the trees and the individual connectors. In particular
on the common markers the **same abstract graph** occurs as a minor
in both comparisons. It has treewidth $\Omega(p)$. To see this,
a decomposition of width $a$ gives a separator of at most $a+1$
vertices leaving parts of size at most half the total. Assign each
vertex to a bag containing it, walk to a weighted centroid bag and
use connectedness of the bags for each vertex. On $s\ge\eta p$
markers a separator smaller than $s/8$ would allow grouping whole
remaining parts into two sides each of size at least $s/8$ with
no crossing edge. Accumulate to $s/4$ on one side, obtaining at
most $3s/4$. This violates the choice of graph. Deletion and
contraction cannot increase treewidth, as one sees by restricting
bags or identifying the contracted endpoints.

### What happens inside private gadgets?

For clarity, the 36B compiler independently shares each incident
bit as $t$ fair pads and a final share equal to their XOR with the
bit. Copy shares by equality trees. For each possible row of the
old table reconstruct its ports privately by XORs. A row check
pays one except at that row, where it pays the old entry divided
by the table maximum. Pay the maximum once and weight the pads
uniformly. Zero tables can be retained directly. Summing private
values recovers each old entry. A ternary check has complementary
products $1,1,1,\lambda$ in some order, $0\le\lambda\le1$.
XOR has no complementary rows. Only share equalities can force
tripods. Any $t$ such row observations have a law independent of
the original trace, by uniformity of every $t$ shares per port.

Every old wire survives. Local reversal through a compiled equality
must still connect its changed boundary ports, since reversing only
some of them would give a forbidden exterior row of that gadget.
The same holds at an XOR with two changed ports. The minor proof
therefore lifts through disjoint table gadgets. The two realizations
of a minor need not use identical pad wires. Reversal still projects
to a legal original filling, which proves the message argument for
**every** lift and every legal split. Pairs differing solely on fresh
pads have no claimed connectivity. Isolated constants can be
discarded or retained. All costs are $O_t(V)$ for fixed $t$.

This defeats charging for simultaneous giant components, their
pairwise separation or the absence of a common large minor. The
probe uses the moving destinations of 36B §7 on three parallel
base edges, an information set and all fifteen nonzero parity
markers on it. Even the 64 mixed comparisons survive. Summing
the extra checks away motivates a test on the exterior tensor.

## 2. A rank test with the actual lifts fixed

### One SAT layout

Use even growing $w$, $M=2^w$, $n=M^4$, $L=M$, $b=nL$,
$k=bw$ and $a=\lfloor L/w\rfloor$. Index words by a label and a
position in the label. There are two physical banks $X,Y$ of $k$
bits each. Each left word has a color $\gamma_i\in[M]$, a tag
$c_i\in[w]$ and a lift bit $u_i$. Indices start at zero. Write
$$
 q_i=Q_{\gamma_i,c_i}(X_i+Y_{\pi(i)}),\qquad
 F(X,Y,u)=
 [\,\#\{\text{labels containing a one of }q+u\}\ge a\,].
$$
All bit additions are XOR. The quadratic forms have only
square-free degree-two monomials. Their alternating polar matrices
$A$ are invertible, so
$Q(x+y)=Q(x)+Q(y)+x^\top A y$.
The choice of forms will be justified below.

In the original menu use a uniform XOR shift within each label,
then any swaps within consecutive pairs on the right. In the
extended menu also shift the label by a common uniform independent
XOR. Before the swaps each mate is uniform among $n$ or $b$
positions respectively. The shifts can be shared by all tag and
swap programs. The tests below also permit arbitrary physical
translations of the two banks.

Here is the packing in signed three-slot SAT with fixed-width
variable indices, repetitions allowed. Pin $T$ true. Per label
make one-hot dictionaries for a left word, a right word, a
color/tag/lift index and a legal triple of such entries. A triple
is legal precisely when the selected test plus lift is one, and
implies its three entries. A register needs a false initial prefix,
equivalence of the next prefix to the preceding prefix OR the entry,
and exclusion of the preceding prefix together with that entry.
Pin the final prefix for one-hot. Add at most one selected guard
$g_i$ in the label using the same construction without the final
pin. Count the final guard flags by binary adders and require at
least $a$, imposing gate equations. Use the clauses
$$
 (\neg g_i,C_{\gamma_i,c_i,u_i},\neg T),\quad
 (\neg g_i,D^X_{X_i},\neg T),\quad
 (\neg g_{\pi^{-1}(j)},D^Y_{Y_j},\neg T).
$$
All dictionaries here are those of the left guard's label. In the
last clause the **high** bits of the dictionary index may be set
to that label while programming its guard. This is the whole cost
of allowing the label shift. The low $w$ data bits remain in their
original physical slots. Allocate separate aligned ranges, putting
the lift in the lowest bit of its index. Short clauses are padded
by repetition. Selected guards witness actual hits. Conversely
choose a hit per selected label and its legal triple, and arbitrary
legal triples for inactive labels. There are
$O(b+Lw M^3+L\log(2L))=O(b)$ clauses with $O(\log b)$ bits per
slot, hence $N=\Theta(k)$. Only one occurrence of each data bit
is used. All programs specialize a single graph for this length.

### Sparse rows and remote columns

Fix lists $J_i$ of output **bits** for each of the $k$ input bits.
In this discussion $i$ at a list denotes a bit index. Let
$S$ be a uniform $m$-subset of the input bits, $T_S=\bigcup_{i\in S}J_i$.
Test the matrix with row bits $S$, column bits outside $T_S$, all
other data pinned. The pins may be chosen to maximize rank. Use
$$
 \ell=\lfloor\lambda w/2\rfloor,\qquad |J_i|\le2^\ell,\qquad
 m=\lfloor k M^{-\lambda}\rfloor,\qquad 0<\lambda<5.                 \tag{1}
$$
Lists precede the programs and $S$. With probability $1-o(1)$ over
the original shifts and $S$, the matrix has log real rank at least
$(1-o(1))m$ **simultaneously** for every color, tag, swap setting,
translation and lift string. Pins may depend on these settings.

Discard from $S$ every bit whose possible mate words touch $T_S$.
The expected fraction lost is at most
$$
             2\cdot 2^\ell/n + 2(m-1)2^\ell w/(k-1).
$$
For its own list use the uniform shift. For any other selected
bit, average the first bit over all remaining positions at fixed
matching. Each output bit can spoil at most two whole left words.
Both terms are $o(1)$ throughout (1). Drop one bit from each fully
selected word, losing at most $m/w$ more bits. Keep all the matched output words of the
survivors free. One can restrict a submatrix further by fixing
the remaining columns and rows.

For every word the sign matrix $H(x,y)=(-1)^{Q(x+y)}$ has
orthogonal rows of squared norm $M$, by invertibility of $A$.
Every row has a nonzero sum. Indeed all sums agree by translation,
and the squared norm of $H\mathbf 1$ is $M^2$. The constant vector
therefore lies outside the span of **any proper subset** of the
rows. Subtracting a reference column from the other columns of the
Boolean hit matrix thus leaves full row rank on each retained
word, since this operation kills constants and acts on $H$ up
to a nonzero scalar. Pins and translations merely select or
permute the rows and columns.

If the retained words meet $l$ labels, set all other tests to zero
hits except for one hit in each of $\max(0,a-l)$ unused labels.
This is possible by choosing the remaining data, including the
pins in $T_S$, since every test takes both values. The residual
threshold is $a'=\min(a,l)$ on $l$ labels. The multilinear
polynomial in the retained hit bits has nonzero coefficient on
their full product. For the $l$ flags this coefficient is
$(-1)^{l-a'}{l-1\choose a'-1}$ by alternating binomial summation,
and each OR has a nonzero full coefficient on disjoint variables.
Take column differences in **every** retained word. Only that
full monomial remains, a nonzero multiple of a tensor product
of full row rank matrices. Their ranks multiply by taking
independent columns. This proves the assertion for every lift
setting including the highly saturated ones. It uses the entries
one as well as the zero pattern.

### Stress test at the first cut

Full bank-to-bank rank alone is cheap. At a fixed matching or with
programmable disjoint pair swaps, use
$Q(z)=\sum_j z_{2j}z_{2j+1}$ and optionally an added linear bit
selected by a tag. The polar matrix is invertible. A switch per
word pair, the products, XORs and label tests take linear
volume including copies. Threshold addition costs $O(L\log(2L))$
more. The extension is unique. This realizes the whole corresponding
weaker SAT restriction, including all lifts and zeros, and has full
rank on the sign transform below. The probe adds rational ambiguity
and compiles the **whole** network. The programmable shifts in
(1) are important because local alternatives can all fit on a
single list.

Moreover a fixed nonlinear coordinate system was not covered by
the preceding wordwise differences. There is already a failure
with linear recoding. For two two-bit words use the same polar
matrix and the tags $Q_0(z)=z_0z_1,\ Q_1(z)=z_0z_1+z_0$.
Change both low input bits with one coded bit. Pin the XOR of
the two high output bits with one coded output pin. The sign
ratio of the two coded rows is constant, with either matching
and every translation. In half of the 2,048 probe comparisons
the corresponding physical rank two becomes one. A repeated
polar matrix admits this direction for arbitrary word permutations
by using the XOR over all words. We next vary the matrices and
test the entire normalized lift tensor.

## 3. A spectral obstruction after arbitrary fixed recodings

For every program take the following signed contraction of the
**exterior** tensor. The signed weights are used only for analysis
of a graph whose contraction already equals the SAT predicate.
$$
 \sum_{u\in\{0,1\}^b}(-1)^{|u|} F(X,Y,u)
     =(-1)^a{L-1\choose a-1}\,
       H_P(X,Y),\qquad H_P=(-1)^{\sum_i q_i}.                     \tag{2}
$$
Translate $u$ by $q$. The all-zero profile of one label contributes
one, the nonzero profiles together contribute minus one. Sum
over the active labels. The coefficient is nonzero. Counting
individual satisfiability witnesses instead of summing to one
would not give this identity. Each lift is a single physical
port, so this contraction uses only separate unary weights. It
can also be applied to any product expansion of the tensor with
the lifts free. Rank after contraction lower bounds rank before
contraction with **any placement** of the lift bits on the two
sides of a cut.

### Choosing a robust menu once

One extra property suffices. For every nonzero $z$, tag $c$ and
vector $v$, at most $w$ base colors obey $A^{\gamma,c}z=v$.
Choose the matrices independently and uniformly among invertible
alternating matrices. For even $w$ a uniform alternating matrix is
invertible with probability at least $1/3$. Its first pairing
row must be nonzero, probability $1-2^{1-w}$. Given that row,
choose a partner and a basis for the rest of its kernel modulo
the first vector. Clearing the partner's pairings using the
first vector leaves a uniform alternating matrix of dimension
$w-2$. The product of the successive probabilities is at least
$1-\sum_{j\ge1}2^{1-2j}=1/3$. Before conditioning, $Az$ is
uniform in $z^\perp$ by a basis change. Thus the probability of
a specified image after conditioning is at most $6/M$.
The probability of $w$ or more occurrences is at most
$(6e/w)^w$, enough for a union bound over $wM^2$ choices.

This choice is compatible with the simultaneous polar list
condition of 36B. Here are details to specify the robustness
being retained. Take
$s_*=2\lfloor\log w/(500\log\log w)\rfloor$ and
$p=\lfloor w^{3/4}\rfloor$. For up to $s_*$ distinct color/tag
indices, each with two lists of $3p$ nonzero vectors of weights
at most $s_*$ and disjoint supports within each list, require
the sum of their cross pairing matrices to have binary rank
at least $p/2$. Before invertibility conditioning take $p$
independent vectors of the first row list and extend by $p$
columns from its column list, possible by its dimension $3p$.
The corresponding minor for this index is uniform by a basis
change, even after adding the other independent matrices. Rank
below $p/2$ gives a left kernel containing an $r=\lfloor p/2\rfloor$
subspace. There are at most $2^{r(p-r)+r}$ such subspaces by
counting bases, and the probability for each is $2^{-rp}$.
Conditioning on invertibility costs at most $3^{s_*}$ per test.
The log number of choices is $O(s_*w+p s_*^2\log w)=o(p^2)$.
Thus both properties can hold simultaneously. The menu may include
all tag strings, in particular any separated subfamily. Its
matrices are chosen before the hardware.

### Statement with joint quantifiers

Let $A_0,B_0$ be arbitrary fixed bijections from $k$ bits to the
two banks. Apply (1) to the **coded** coordinates in
$H_P(A_0(x),B_0(y))$. Any fixed pins outside $S$ on the input
and on $T_S$ on the output may be chosen given $S$, before the
program. Let $D$ be the number of possible mates of a word before
pair swaps, $b$ in the extended menu and $n$ in the original one.
Suppose
$$
               m 2^\ell=o(wD).                                   \tag{3}
$$
With probability $1-o(1)$ over the base shifts and independent
uniform base colors the log rank of this matrix is at least
$$
                   (\frac{1}{1+\lambda}-o(1))\,m .                \tag{4}
$$
This holds for **every** fixed $S$ with the same error bound,
and simultaneously over every choice of tags, pair swaps and
translations of the physical banks. The event need not hold for
every $S$ at once. It holds for a $1-o(1)$ fraction of the
uniform subsets at typical common base settings, by averaging
and Markov's inequality. The coded coordinates and lists can
depend on the hardware. They precede the random base settings.
The same holds in reverse because a uniform inverse shift is
uniform, and the changes in the two possible mates can also be
handled as detailed below.

Condition (3) holds for every fixed $\lambda$ in (1) in the
extended menu. In the original menu one may use, for example,
$\lambda=3$ with (4), or take any $\lambda>1$ and shorten the
list radius to $\lfloor(\lambda-1)w/2\rfloor$. The physical
theorem of §2 has no such loss. In the extended menu one can
also take $\lambda\to0$ with $\lambda w\to\infty$ in (1) to get
log rank $(1-o(1))m$. This is sharp since there are $2^m$ rows.

### Remove the part of the column set with high concentration

The coded pins give arbitrary sets of physical rows $\mathcal A$
of size $2^m$ and columns $\mathcal B$ of size $2^{k-t}$,
$t=|T_S|\le m2^\ell$. Pick $\zeta=o(1)$ with
$t/(\zeta wD)=o(1)$, using the deterministic upper bound on $t$.
Work with consecutive pairs of column words. While possible, fix
any nonempty collection of $j$ remaining **whole pairs** to a
value of conditional probability greater than
$2^{-(2-\zeta)wj}$. Uniformity on the surviving set is understood
throughout. Each step decreases the deficiency (remaining width
minus log cardinality) by more than $\zeta wj$. The removed
words $P$ thus number at most $2t/(\zeta w)=o(D)$. On the
surviving column set $\mathcal B'$ every atom on any $d$
remaining **individual words** has probability at most
$2^{-(1-\zeta)wd}$. Indeed complete to $j\le d$ pairs and sum
over at most $2^{w(2j-d)}$ completions.

Call a row word good when its base mate avoids $P$. The base
XORs take pairs to pairs and the removal of whole pairs makes
the set of good positions independent of all swaps, also in
the reverse direction. Every word fails with probability at
most $|P|/D$.
For $X$ uniform on $\mathcal A$, the entropy of its projection
onto the good positions is at least the sum over those positions
of $H(X_i\mid X_{<i})$ in any fixed word ordering. This follows
from the chain rule because the restricted prefix has less
conditioning. Thus at typical shifts the projection has log
cardinality at least $(1-o(1))m$, by Markov on the entropy loss.
Take one representative per projection. The resulting row set
$\mathcal A'$ of size $R$ is chosen before colors, swaps and
tags. Every pair differs on at least one good word. Bad words
on the left need not have constant values across representatives.

### Bound all row correlations after restoring the column distribution

For two representatives differing on $d\ge1$ good positions, the
product of their signs is a fixed sign times a character on exactly
$d$ remaining words. Differences on bad positions contribute only a
constant on $\mathcal B'$. At each changed good position the
frequency at its mate is $A^{\gamma,c}z$ for the fixed nonzero row
difference $z$. Invertibility rules out zero. At fixed swaps and
tags these frequencies are independent and each atom has probability
at most $w/M$. For $\mu$ the marginal of the uniform surviving
columns on these $d$ words, character orthogonality gives
$$
 \sum_v |\mathbb E_\mu (-1)^{v\cdot Y}|^2
       = M^d\sum_y\mu(y)^2\le M^{\zeta d}.
$$
There are at most $2^d w^d$ choices of relevant swaps and tags.
Bounding a maximum by a sum, the expected **worst** squared
normalized row inner product is at most
$$
               [\,2w^2 M^{-1+\zeta}\,]^d = 2^{-(1-o(1))wd}.       \tag{5}
$$
There is no union bound over an entire menu of size exponential
in $b$. In reverse, fix the swaps touching the $d$ changed good
row words on the right. The corresponding left indices are
distinct, with independent colors there, giving the same estimate.
A physical mask changes only row and column signs of $H_P$ by
the quadratic identity. Ranks and squared inner products are
therefore exactly invariant.

### Count nearby rows before averaging

Let $G$ be the Gram matrix of the $R$ restricted rows, each
normalized to norm one. Rank is at least
$R^2/\sum_{x,x'}|G_{xx'}|^2$ by Cauchy–Schwarz on its nonnegative
eigenvalues. Put $j=\lfloor m/((1+\lambda)w)\rfloor$. Each row
has at most $\binom bd M^d$ neighbors at distance $d$ on the good
positions by distinctness of the projections. Sum (5) over
$d\le j$, including one for the diagonal. The result per row is
at most
$$
 \sum_{d=0}^j\binom bd 2^{o(w)d}
 \le 2^{(\lambda+o(1))w j},
$$
since $\log(eb/j)=\lambda w+O(1)$ and $j$ grows exponentially
in $w$ for fixed $\lambda<5$. Use the increasing bound
$(eb/d)^d$ up to $j$ with a nonnegative $o(w)$ error. At $d>j$
use just $R$ neighbors in total. Consequently
$$
 \mathbb E_\gamma \max_{\text{tags, swaps, masks}}
       R^{-2}\sum_{x,x'}|G_{xx'}|^2
 \le R^{-1} 2^{(\lambda+o(1))wj}+2^{-(1-o(1))wj}
 \le 2^{-(1/(1+\lambda)-o(1))m}.                                 \tag{6}
$$
This holds conditional on the typical shifts already specified.
Markov with a factor $2^{\sqrt m}$ proves (4) on the submatrix,
hence also on the original sparse test. The proof uses only
the sizes of the two arbitrary pin fibers. For $\lambda\to0$
the same estimates hold with $\log(eb/j)=\lambda w+O(1)$ and
(3). No static bijection was assumed to respect word positions.

The probe also checks a different finite average. With a full
random permutation of $b$ words and independent uniform nonzero
frequencies on $d$ of them, the mean squared bias equals the
average over two independent columns of
$$
 \binom bd^{-1}\sum_i\binom ji\binom{b-j}{d-i}
                          (-1/(M-1))^i,
$$
where $j$ is their word distance. This follows by averaging the
characters on the changed words. Uniform supports of size $d$
need not follow from XOR shifts. The conditioning argument above
avoids needing that uniformity.

## 4. Can different summands move all the costly paths?

A large rank across the two whole banks gives no length charge.
Even a separate sparse test might pick out a different summand
for each choice of $S$. The next step makes changing the choice
expensive.

### A global condition on arbitrary product expansions

For a fixed program use any identity on both data banks
$$
                 K(x,y)=\sum_{\nu=1}^{B}
                    \prod_{C\in\mathcal P_\nu} f_{\nu,C}((x,y)_C).
                                                                    \tag{7}
$$
Partitions need not be shared. Take $K=F$ on physical coordinates
at any fixed lifts for §2. For §3 take $K=H_P$ in the chosen bank
coordinates. By (2) every expansion of the normalized tensor
with the lifts free gives one for this $K$ of the same or smaller
length. Sum the signed lifts in each factor separately. The
coefficients and factors in (7) may be arbitrary real numbers.

Call an input bit **remote in a summand** when its part contains
an output bit outside its fixed list. Let $E_\nu$ be the set of
such inputs. At any of the sparse tests,
$$
             \operatorname{rank} K_{\rm test}
                         \ \le\ \sum_{\nu=1}^{B} 2^{|S\cap E_\nu|}.
                                                                    \tag{8}
$$
Indeed a surviving factor meeting a free column cannot contain
a free row bit outside $E_\nu$. The other factors give row or
column scalings. Pinning the exceptional row bits leaves rank
at most one for that summand. This bound allows any cancellations
and is independent of which pins are used.

Suppose $\log B=o(m)$ and every summand has $|E_\nu|\le\alpha k$.
For any fixed $\beta>\alpha$ the probability of
$|S\cap E_\nu|\ge\beta m$ is exponentially small in $m$. For
completeness, for $z>1$ expand the product of
$1+(z-1)[\text{draw belongs to }E_\nu]$ over the $m$ draws.
A specified $h$ draws all belong with probability at most
$\alpha^h$ under sampling without replacement. The tail is at
most $((1+\alpha(z-1))/z^\beta)^m$, strictly exponentially small
for $z$ just above one. Union bound over the summands.

At typical common base settings a $1-o(1)$ fraction of the
subsets have the rank lower bound **for all settings of the
remaining controls**. Fix any one of those programs and any
proposed expansion, and only now intersect the two high probability
sets of subsets. For the physical bound choose $\alpha<\beta<1$.
For the coded bound use $\alpha<\beta<1/(1+\lambda)$. Equation
(8) contradicts the lower bound. This proves
$$
              \max_\nu |E_\nu| \ \ge\
       \begin{cases}
         (1-o(1)) k &\text{physical, every lift setting},\\
         (1/(1+\lambda)-o(1)) k &\text{coded, with (3)} .
       \end{cases}                                                 \tag{9}
$$
The high probability statement is uniform in the expansion
because its tail bound uses only $B$ and $\alpha$. We do not
select expansions by looking at the eventual witnessing subset.
Equivalently for any fixed gap below these fractions the required
log number of summands is $\Omega(m)$, with a possibly smaller
constant from each of the two gaps. This includes expansions
obtained by guessing a transcript of $o(m)$ bits, even when it
selects an entirely different partition.

For $\epsilon,\xi>0$ small choose a fixed $\lambda>0$ with
$1/(1+\lambda)>1-\epsilon$ and $\lambda<5\xi$. Then
$N^{1-\xi}=o(m)$, verifying the advertised bounds. This uses
the extended shift for the near-unit coded result and only
the original shifts for the physical result. For just the
original shifts the coded result at $\lambda=3$ already forces
a quarter of the inputs up to lower order errors for
$\log B=o(w M^2)$. These are guarantees on one common graph
serving all the programs. The shift distribution is applied
after the hardware has been fixed.

### Passing through actual graph cuts

Take $J_i$ to be output leaves at distance strictly less than
$\ell$ in the full graph, attaching a degree-one vertex at each
exterior end. Its size is at most $2^\ell$ by the degree bound.
For a subgraph contributing one product in (7), with its
components as the parts, a remote input has a path of length at
least $\ell$ to a far output **in that component**. Fixed wires
separating components may be deleted after their values and
scalar contributions have been included. Contracted pieces
may instead be represented by their original connected witnesses.
In applying this to a recoded middle graph the leaves are its
coded bank ports. This does not assert that an arbitrary positive
interface is a bijection.

Select a path for each remote input of the single summand given
by (9), retaining the first $\ell$ wires. Let $h$ upper bound
the maximum wire load for some such choices in every summand.
It suffices that all components have at most $h$ input terminals,
or that at every wire at most $h$ inputs in its component are
within $\ell$ steps of that wire. Fractional unit choices over
paths also suffice. Then
$$
                h V\ \ge\ \ell\,\max_\nu |E_\nu|.                \tag{10}
$$
This gives $\Omega_{\epsilon,\xi}(N\log N/h)$ under the stated
hypotheses. An unconditional way to read it is that at linear
volume a summand must require $\Omega(\log N)$ load even for
these freely chosen remote destinations. In the component version,
for $V\le Ck$ at most $h V/\ell$ remote inputs of that summand
can be in components with at most $h$ inputs. Taking $h$ a
sufficiently small multiple of $\ell/C$ forces linearly many
inputs in larger components. The statement also holds after
any $o(m)$ wires are removed by conditioning and summing over
their possible bits. If the removed wires are chosen adaptively,
each leaf must include its actual branch constraints.

In fact, in the near-unit regime one may excuse **any**
$(1-\sigma)k$ inputs separately per summand, for any fixed
$0<\sigma\le1$, and demand the load bound only on paths from
the remaining remote inputs. Choose $\epsilon<\sigma/2$ in (9).
At least $\sigma k/2$ charged paths remain in one summand,
so $hV\ge\ell\sigma k/2$. For example, it suffices that in
every summand at least $\sigma k$ inputs are in components each
having at most $h$ inputs, even with arbitrary global connectivity
on all the others. This is where the near-unit coefficient matters.

The rank test has a second, unconditional graph interpretation.
For any good $S$, every edge cut separating the free rows from
the free columns has at least the log rank many wires. Cut
assignments give rank-one terms, also with the signed unaries
of (2). Thus there are that many edge-disjoint paths between
the two sets, up to rounding down. To recall the elementary
flow proof, add a source and sink joined to the respective sets
with large capacities, augment unit flows along residual paths
until none remain and use the reachable set as a cut. Cancel
opposite flows and remove cycles. All the paths have length at
least $\ell$. This statement is per $S$. Adding it over multiple
sets without a bound on reuse is invalid. Equation (9) instead
finds extensive obligations in a single summand.

All tests of the exterior tensor survive the 36B compiler
literally. The original wires also give interfaces at which
each gadget can be summed back to its original table. Thus
witness decompositions using old wires remain available, and
new decompositions are subject to (8) too. A redundant overlay
from §1 may be suppressed before testing a decomposition.
One must use the distances of the graph in which the paths are
actually witnessed. In particular (10) does not grant unit cost
to a jump across a large contracted region.

## 5. Stress test of the global bounds themselves

### Even maximal simultaneous cut feasibility is cheap

On any graph with $k$ inputs and $k$ outputs attach the §1 code
of length $2k$ to the inputs. Send two code positions to each
output. For each arrival close an XOR with a copy of that output
and an all-ones unary on the result. There is exactly one
extension. For **all** $s$-subsets of inputs and **all** sets
of $t$ excluded outputs with $s+t<\delta k$, the mincut to the
remaining outputs is exactly $s$, even if the original predicate
is constant.

Indeed a cut of $r<s$ wires spoils at most $r$ additional
output trees, counting the two arrival connections as part
of the tree. Every code position going to an unspoiled allowed
tree must be on the output side at its interface, or be cut.
Equivalently, take the cut induced on the isolated encoder,
including cut encoder output wires, and ignore the positions
assigned to excluded or spoiled trees. Fix the other message
bits. Equal cut values on two encodings allow splicing the
message side into the output side, preserving those remaining
code symbols. Since at most $2(t+r)<2\delta k$ symbols are
ignored and encoding is unique, the $s$ message bits must agree.
If an input edge was cut its value is included in the cut values.
This requires $r\ge s$. The reverse cut uses the input leaves.
One may do this directly on the attachment with the original
computation removed, keeping the terminal taps. A compiled
copy contains paths lifting the old subcubic wiring through
disjoint connected gadgets, so the flow guarantee persists.
This deals with all sparse sets at once but says nothing about
the rank of the predicate.

### Even the recoded sparse rank test is cheap

Use the same linear code $C$ of length $2k$ on $k$ bits. Label
the code coordinates $(j,h)$, with $1\le j\le k$, $h=0,1$.
Take $2k$ independent program bits $z$, and put
$$
       g_z(x,y)=\sum_{j,h} z_{jh} C(x)_{jh} y_j \pmod 2 ,
       \qquad f_z(x,y,u)=[g_z(x,y)+u=1].
$$
Copies, ANDs and parity trees cost $O(k)$ along with the implicit
encoder, including programs and the two data banks. Every YES
has one unit trace and every NO has none. For a symmetric
version add an independent copy with $x,y$ exchanged to $g_z$.
This graph may also be share compiled. The finite example
uses a different small code with up to three coordinates per
output bit.

For any distinct rows $x,x'$ the sign product on $y$ has a
frequency uniform on a coordinate space of dimension at least
$\delta k$. At least $2\delta k$ symbols change and each
occupied pair supplies one independent fair XOR. In the
symmetric version condition on the additional program bits.
Their contribution to this product is another character,
by linearity, so the frequency is uniform on a translate.
For any fixed column set of size $2^{k-t}$, Parseval bounds
the expected squared bias by $2^{t-\delta k}$. On **any**
fixed set of $2^m$ rows the normalized Gram sum of (6)
therefore has expectation at most
$$
                    2^{-m}+2^{t-\delta k}.                       \tag{11}
$$
If $t+m\le\delta k/2$, subtract the diagonal $2^{-m}$ first.
By Markov, except with probability at most $2^{-\delta k/4}$
the rank is at least $2^m/(1+2^{-\delta k/4})$. Every fixed
choice of recodings, pins and lists in (1) qualifies for large
$w$. The quantifiers match the SAT test. The event is per
fixed pair of sets and hence holds for most sparse tests at
typical settings. A physical translation contributes only
row and column signs by bilinearity. The sign is the difference
of the two lift slices, and at either fixed lift the Boolean
matrix itself loses at most one in rank, by subtracting the
constant matrix and rescaling. The symmetric construction gives
both directions.

Thus even the conclusion (9) with leading one, arbitrary fixed
recodings and both directions can be forced on **linear**
hardware by the very same proof. The dense dependence is used
by the predicate. Summing out the code without computing its
effect would give an incorrect answer. This example is a
normalized Boolean join on its stated ports. I make no claim of
a length-preserving SAT packing of the code, or that it realizes
the quadratic menu. It refutes a general upper bound on this
rank or connectivity statistic for linear positive graphs.

### Remaining issue

For the robust SAT restriction the graph must get the prescribed
weights for each lift separately, as well as keeping the specific
wordwise quadratic interactions under each programmed matching.
The bound (9) forces sustained long connections after a large
class of global summations. It gives no general decomposition
with $o(\log N)$ load. The code in (11) can reuse a single
encoded bit in the analysis of many distinct sparse tests.
A further lower bound must price the **particular family of
operators** or control that reuse using more of the SAT
identities. Neither the coincidence of giant disagreement
components nor the absence of small separators supplies this
missing estimate.

## 6. Exact finite checks and scope

Run from the worktree root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_37b_global_connectivity_full_menu_vplus_sat/probe_seam37b.py)
~~~

The probe checks the physical incidence counts and uses integer
and rational arithmetic. All reported finite graph volumes
count the varying ports and their graph, omitting fixed SAT
layout fields. The program builds the one-pad compiler over
each **whole** graph. To contract it, enumerate the pads at
every distinct table type and every boundary word and sum the
actual new table products. This verifies the original marginal
including every zero. The private sums factor given the old
wires, so one may then substitute the forced old gate outputs
and sum any remaining old ambiguity. The code also checks every
local share equality's balanced marginal and two-share recovery.
In the switch experiment it constructs one actual padded
extension per YES, checks its weight and follows physical wires
with a supported split at each three-flip check. This finite
sampling of splits is separate from §1's all-splits proof.

* The two-sheet switch has three parallel base edges, a fixed
  twist and one free switch. The program bits satisfy $p_1=0$
  and $p_0=p_2$. The two eight-word data kernels intersect in
  four words. Four information bits index the 15 nonzero parity
  markers with a complete graph of connectors. The 512 inputs
  give 16 ones and 496 zeros. Among all 120 distinct accepted
  pairs, 64 mixed, all changed exterior ends and all eight
  changed markers join. Any two comparisons share at least
  four changed markers. Volumes are 1,124 and 80,135 before
  and after sharing. This is the small moving-destination test,
  with controlled AND paths and an information set specific to
  the example. It has no growing girth hypothesis.
* The two-block switch with two tags and two lifts has accepting
  weights $2/5,3/5$ at a hidden bit. It gives 6,144 ones and
  2,048 zeros at volumes 95 and 7,050. The eight sign matrices
  all have rank 16. Across both four-bit translation masks
  the physical and recoded one-bit ranks are $(1,1)$ in 1,024
  cases and $(2,1)$ in 1,024. The alternating lift coefficient
  for threshold two on three two-block labels is $2$ at all
  64 profiles after removing the profile sign.
* Column differences on one four-bit word check every nonempty
  free-bit mask, including the loss of one rank for a full word.
  On two words they retain rank eight at all four lift settings.
  Of 64 alternating four-bit forms, 28 are nonsingular. Every
  nonzero difference has seven image possibilities occurring
  four times each. For two independently chosen forms and both
  matchings, all 1,568 sign submatrices on the chosen irregular
  eight-row and 32-column sets have rank eight. The probe also
  verifies their normalized Gram sums from frequency counts.
  The nonzero-frequency level means are $7/960$ and $217/7200$.
  These small forms test the calculation. The simultaneous
  list condition is an asymptotic assertion.
* Fixing a heavy pair in a separate four-word column set leaves
  205 columns and two good words. The product of projection
  sizes over the four shifts is 12,544, at least $16^2$. All
  swaps preserve the surviving pairs. In the signed three-term
  example 99 of 495 subsets hit at least three exceptions in
  some term. The probe checks (8) separately at all 495 subsets.
* Eight evaluations of an affine function on three bits form
  a four-input code of distance four. The graph is constant one
  on all 256 inputs. All 26 terminal tests with $s=1,2$ and
  $s+t\le2$ attain cut size $s$ both before and after compilation,
  at volumes 116 and 8,340. The endpoint also follows from
  $2(t+s-1)<4$ in the proof.
* Seven independently gated nonzero parities on three bits give
  a small instance of (11). Volumes are 104 and 7,849. There
  are 8,192 ones and 8,192 zeros. On one four-by-four restriction
  the ranks 1 through 4 occur at 1, 21, 73 and 33 programs.
  For all seven differences the frequency is uniform on at
  least four vectors, and the mean squared biases obey the
  claimed Parseval estimate.

No asymptotic claim is inferred by extrapolating a finite run.
