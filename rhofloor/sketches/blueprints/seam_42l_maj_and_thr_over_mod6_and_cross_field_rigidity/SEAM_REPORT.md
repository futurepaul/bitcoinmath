# Seam 42L · Majority and real thresholds above modular gates

Stage 1, 17 December 2026. All logs are binary. [Exact finite checks](probe_seam42l.py).

## Results

* **Unrestricted majority model.** An explicit family in P, indeed in
  nonuniform $\mathrm{AC}^0[2]$, has minimum size
  \[
     \log S=\tfrac14\log^2 n-\tfrac32\log n\log\log n
         -\tfrac12\log n\log\log\log n+O(\log n)                 \tag{1}
  \]
  for exact $\mathrm{MAJ}\circ\mathrm{MOD}_6\circ\mathrm{AND}$
  on $n$ bits. All fan-ins are unrestricted. The **same formula** holds for
  $\mathrm{MAJ}\circ\mathrm{SYM}\circ\mathrm{AND}$ and for a single
  $\mathrm{SYM}\circ\mathrm{AND}$ at any fixed uniform error below $1/2$.
  The upper bound uses a single parity voter. The lower bound counts
  distinct bottom gates once, even with sharing. Equation (1) gives a
  polynomial-factor match, with the constant in $O(\log n)$ unspecified.
  The proof is elementary. Loop 3 also recovers a superpolynomial
  bound for parity-block inner product modulo five at $L=m$.
  The general $n^{\Omega(\log n)}$ scale for
  majority of symmetric gates over conjunctions is classical. The point
  here is the quantitative match for an explicit path-count function all
  the way down to a single MOD6 voter. No first-result claim is intended.
* **Real top over AND over MOD6.** For binary inner product modulo 2 or 5,
  on $2m$ bits, an arbitrary real top needs $\Omega(m^2)$ wires into
  the ANDs when the bottom tests are single modular equalities, including
  different moduli 2, 3 and 6. With arbitrary accepting subsets the bound
  is $\Omega(m^2/\log m)$. For singletons a subexponential circuit must
  have linearly many systems of intermediate projected ranks in each
  fixed proportional range specified in (11). In particular a gap in
  those ranks forces $2^{\Omega(m)}$ size, allowing arbitrarily large
  systems on the high side. The proof combines a rational representation
  with the robust sign-rank inequality.
* **Real top over MOD6 over AND.** On parity-block inner product modulo 5
  with $m$ pairs of length-$L$ blocks, $L\ge64$, either the number
  of modular gates is $2^{\Omega(m)}$ or one modular gate has
  $\Omega(mL^2)$ distinct conjunctions. Conjunction width is unrestricted.
  This gives almost quadratic total gate bounds and exponential tradeoffs,
  including at fan-in $n^{2-\eta}$ for any fixed $0<\eta<1$ with suitable
  block lengths. Loop 3 gives another tradeoff on the path-count family
  for arbitrary weights with bounded simultaneous activity.
* **Rigidity test.** Loop 6 uses Cao–Qi–Wang as an external input in
  both characteristics, and gives an average-error tradeoff for real tops
  on a common input law. It explains why the threshold simulation runs
  out of rank on dense votes. Equations (1)–(13) are independent of that
  preprint.

The unrestricted superpolynomial result here is for **majority**.
The arbitrary-real-weight superpolynomial results retain restrictions.
Neither arbitrary-real architecture is settled in full by these arguments.

## Models

Composition is written with the output first. Inputs, internal bits and
constants have values in $\{0,1\}$. Literal signs are free. A modular gate
reads an affine integer form modulo six and returns membership in a fixed
subset, allowed to vary by gate. This includes ordinary zero tests, their
complements and tests modulo two and three by scaling. In a *singleton
system* an AND requires simultaneous equalities, with no complemented
equality among its requirements unless it is itself an equality for the
specified modulus. A whole middle bit can always be complemented by
changing its top coefficient and bias. Empty AND is one. ANDs on raw bits
have unrestricted width, with contradictions and duplicate literals
removed. SYM is a table on the number of ones. Sharing and nonuniformity
are allowed.

A real THR accepts a nonnegative affine score. Add a sufficiently small
positive bias to remove ties on the finite domain. MAJ uses unit votes,
with multiplicity charged, arbitrary polarities and either tie rule.
A signed integer score with nonconstant weight sum $W=\sum |w_j|$ and
any cutoff can be made strict with margin one by rounding the cutoff
up, doubling and adding one. A nonconstant such test has an equivalent
bias of magnitude at most $2W+1$. Negating votes and adding constants
implements it by $O(W+1)$ unit votes. Allowing each integer weight to be
polynomial in the input length changes logs by $O(\log n)$ if the number
of gates is charged.

For (1) it suffices that $S$ bound the number of distinct bottom gates,
the top fan-in and, for SYM, the maximum voter fan-in counting copies.
This covers simple DAG gate count, formula size and wire count by the
upper and lower bounds below. For MOD6 uncharged middle multiplicities
are harmless. For real tops we count the $s$ distinct middle outputs
after merging repeated inputs and absorbing constants, with **no charge
for precision**. Wire counts into middle gates count each distinct input
to each gate separately. Raw wires can use identity gates at missing
layers. We use the sign $+1$ for acceptance unless a displayed phase
chooses the opposite polarity, which costs a sign change.

## Loop 1 · Try the small circuits first

Write $z=\sum_{i=1}^m x_i y_i$ and $\mathrm{IP}_q=[z=0\bmod q]$.
For block versions replace each bit by the parity of its own $L$ bits.

1. The proposed linear-size $\mathrm{MAJ}\circ\mathrm{AND}_2$ control
   for binary $\mathrm{IP}_5$ is false for this residue target. Even a
   real threshold of arbitrary conjunctions needs exponentially many
   terms by Loop 4. Already at width two, fix all $y_i=1$. Symmetrize
   the strict score over permutations of $x$. Each monomial of degree
   $d$ has mean $\binom jd/\binom md$ on weight $j$, by counting subsets.
   Negations expand without increasing degree. The sign at the integers
   changes $2m/5+O(1)$ times, requiring at least that many distinct
   intervening real roots. Width two fails from $m=6$ on. A single
   **comparison** of $z$ to a cutoff does have the proposed cheap circuit.
   A layer of comparisons $[z\ge j]$ followed by a signed sum with
   coefficients $a_j-a_{j-1}$ and bias $a_0$ telescopes to $a_z$
   for any bit table $a$. That adds a layer.
2. Binary and parity-block $\mathrm{IP}_2$ are both easy for
   $\mathrm{MOD}_6\circ\mathrm{AND}_2$. Use coefficient three on
   every cross-product inside each paired block. The expansion modulo
   two is exactly the product of parities. Thus a high sign-rank target
   by itself does not defeat modular voters. The fifth-residue version
   is easy for a single SYM on binary products. Symmetric $\mathrm{MOD}_5$
   is easy for a single SYM on literals. Neither is a useful witness
   against the full symmetric voter model at these lengths.
3. For $\mathrm{AND}\circ\mathrm{MOD}_6$, the test $[x=y]$ on $m$ bits
   equals the conjunction of $m$ pairwise equalities. Its real matrix
   is the identity of order $2^m$. It has *sign* complexity at most three
   by the score $1/2-(\operatorname{code}(x)-\operatorname{code}(y))^2$
   with distinct integer codes. Substituting that score as the value of
   the bit inside a new linear combination is invalid. For example,
   thresholding the bit plus $1/4$ always accepts, whereas the surrogate
   plus $1/4$ rejects at difference one.

There is also a top-weight control independent of the modular layer.
On bits $u_1,\ldots,u_h$ give the highest one alternating sign, starting
with positive at position 1, and reject zero. Weights
$(-1)^{i-1}2^{i-1}$ with bias $-1/2$ work. For integer weights and an
integer cutoff $t\ge1$, switch on bit $i$ and every lower bit of opposite
parity. Inductively all odd weights are positive and even ones negative,
since these tests require
$w_i\ge t+\sum_{j<i,\ j\ {\rm even}}|w_j|$ at odd $i$ and
$-w_i\ge1-t+\sum_{j<i,\ j\ {\rm odd}}w_j$ at even $i$.
In particular $w_1\ge t$ cancels the negative contribution of $-t$.
Taking equality in both recurrences gives coordinatewise minimum
magnitudes starting with $t,1$ and then the sum of the preceding two,
by subtracting consecutive same-parity equalities. Thus the total
integer weight grows exponentially for these fixed features. This
does not preclude adding new gates.

### An actual upper bound with the modular voter in the middle

For $\mathrm{MOD}_5$, binary $\mathrm{IP}_5$ and padded
$\mathrm{IP}_5$, there is a different control. Split the $m$ summands
into $g=\lceil m/a\rceil$ groups of at most $a$ and encode each group
sum modulo five in three bits. Each code bit is a Boolean function of
at most $2a$ parity bits, using $L=1$ on unpadded inputs. It is a
polynomial over $\mathbb F_2$ in those bits, by expanding the disjoint
accepting minterms using $1+x$ for negation and reducing powers.
After substituting the raw parities it has at most $(1+L)^{2a}$ terms
by summing over subsets of the $2a$ variables. For a one-string
target use singleton summands.

On all $3g$ code bits extend the desired sign to any sign table $G$.
The sum over masks $v$ of the characters $(-1)^{v\cdot z}$ with
integer weights $\sum_u G(u)(-1)^{v\cdot u}$ equals $2^{3g}G(z)$
by pairwise cancellation. Each character is the sign form of **one**
MOD6 voter on the concatenated lists of conjunctions for selected
code bits. Use tripled wires and the appropriate polarity. The top
total weight is at most $2^{6g}$, including the constant character.
This gives size $2^{O(g+a\log(1+L)+\log(m+1))}$ even with vote
duplication. In particular the unpadded cases admit $2^{O(\sqrt m)}$
size with $a=\lceil\sqrt m\rceil$. This does not imply a polynomial
construction for the residue target. Nor does the sign-degree
obstruction for a threshold directly over ANDs survive this extra
modular layer.

## Loop 2 · Raise the player count without expanding the path list too far

A single binary product of $k$ players' bits has a small alternating
difference. With two independent copies of the first $k-1$ bits, their
differences must all be nonzero. The probability is $2^{1-k}$.
After taking a $2^{k-1}$-th root the exponent per row has order $4^{-k}$.
Using a large field repairs survival, but expanding a field product in
$t$ binary coordinates can cost $t^k$ monomials, too many for the
polynomial-factor match when $t$ grows. We use a sparse layered graph.

### An explicit graph

Let $k\ge2$, $D=40$, $r=32\lceil\log(2k)\rceil$. Choose a bipartite
multigraph on two sets of $r$ vertices with $D$ labeled outgoing edges per
left vertex in which every set of at least $r/4$ left vertices reaches
at least $3r/4$ right vertices. Choose endpoints independently uniformly.
Failure would give sets of $r/4$ vertices on each side with no edge
between them. Its probability is at most
\[
     4^r(3/4)^{Dr/4}<1                                             \tag{2}
\]
by the union bound. Use the lexicographically first good list, allowing
parallel edges with independent bits. Even exhaustive search with all
subset checks costs $r^{Dr}2^{O(r)}$, polynomial for the parameters in
Loop 3 since $r=O(\log\log n)$. No table of advice is needed.

For an edge vector $z\in\mathbb F_2^{rD}$ let $M(z)_{uv}$ be the sum
modulo two over its edges from $u$ to $v$. With $\mathbf1$ the all-ones
column, set
\[
   P(z_1,\ldots,z_k)=\mathbf1^\top M(z_1)\cdots M(z_k)\mathbf1
                    \quad\text{over }\mathbb F_2.
\]
In each of $m$ independent rows and each of its $k$ layers, give every
edge its own block of $L$ raw bits and take its parity for that edge.
Our bit is the XOR of the $m$ values of $P$. The input count is
$n_0=mk rD L$. The bit counts open paths modulo two, with parallel edge
choices distinguished. Matrix multiplication evaluates it in P.
There are $rD^k$ paths per row. Expanding each parity product over
$\mathbb F_2$ yields at most
\[
                         mr(DL)^k                                 \tag{3}
\]
width-$k$ ANDs under one parity, implemented by a MOD6 zero test with
coefficient three and an offset of three. Counting literal wires costs
another factor $O(k)$. Keeping the block parities as gates instead gives
a polynomial-size constant-depth circuit with parity at the parameters
below, as $D^k$ is polynomial. These are two different implementations.

### The cylinder estimate

Give player $i$ all variables except layer $i$ in every row. A cylinder
function for $i$ is any complex function of what that player sees with
absolute value at most one. For independent uniform edge vectors in
all layers let $f=(-1)^{\sum P}$. For any cylinder functions $h_i$,
\[
    \left|\mathbb E f\prod_i h_i\right|
       \le (1/2)^{m/2^{k-1}}.                                    \tag{4}
\]
The same bound holds with any fixed XOR offsets on the edge bits and
any overall sign. Here are the details of the number-on-forehead
Cauchy–Schwarz argument. Average in layer 1 first, take the absolute
value to remove $h_1$ and square using Cauchy–Schwarz over the other
layers. Expand the squared inner average with two independent copies
of layer 1, conjugating the second copy. The new factor made from
$h_i$ for $i>1$ still omits layer $i$ and is bounded by one. Repeat for
layers $2,\ldots,k-1$, retaining all previous copies in the outer
average. Remove the last cylinder by absolute value. The original
absolute value to power $2^{k-1}$ is bounded by the expectation over
the copies of the absolute average in layer $k$ of the product of all
$2^{k-1}$ corner signs.

By multilinearity this last sign uses the differences (XORs) in the
first $k-1$ layers, independent uniform vectors. Fixed offsets there
cancel, and an offset in the last layer just permutes its inputs. For
one row, start with $\mathbf1^\top$ and multiply by the first $k-1$
random matrices. At any step with at least $r/4$ ones, at least $3r/4$
output coordinates are fresh independent fair bits. Each is the parity
of a nonempty disjoint collection of edge bits. For their weight $X$,
\[
 \Pr[X<r/4]\le 2^{r/4}\mathbb E 2^{-X}
       \le (27/32)^{r/4}\le 1/(2k),
\]
since $(27/32)^8<1/2$. By a union bound with conditional probabilities
the resulting vector is nonzero with probability at least $1/2$.
Then its product with $M(z_k)\mathbf1$ is a fair bit by any outgoing
edge of a nonzero coordinate. The absolute last average is zero then
and one for the zero vector. The rows factor, giving (4). This proof
also explains the role of fresh labels on parallel edges.

## Loop 3 · Remove wide ANDs and separate the two top gates

Choose one live bit uniformly in every edge block, independently, and
fix the others by independent fair bits. Each edge is its live bit up
to an offset. A surviving term is bad when it contains live literals
from all $k$ layers. For a term having $w_i$ distinct literals in layer
$i$, the probability of surviving there and having a live literal is
bounded by
\[
   \frac{w_i}{L}\left(\frac{1+1/L}{2}\right)^{w_i-1}
      \le \frac{1+1/L}{L} \qquad(L\ge4).                          \tag{5}
\]
For $w_i=0$ use zero. Otherwise mark one required live literal and
union-bound its choices. Given that mark, the probability that any
specified $a$ other positions are all live is at most $L^{-a}$,
including collisions within a block. Conditional on positions, every
other literal avoids being fixed false with probability
$(1+\mathbf1_{\rm live})/2$, independently for the fixed bits.
Expand their product. For the last inequality the maximum of $w u^{w-1}$
at $1/2\le u\le5/8$ is at $w=2$, by successive ratios.
Different layers use independent coins. Thus for $B$ distinct ANDs the
expected bad count is at most $B\lambda^k$, $\lambda=(1+1/L)/L$.

**Repair of the union bound.** It is enough to start with fewer than
$m/2$ bad gates. As long as one remains, select a live literal of such
a gate, fix its entire row and make the literal false. This removes
at least one bad gate and creates none. Some restriction therefore
keeps at least $m/2$ whole rows with no bad gates whenever
$B\lambda^k<m/2$. On uniform-error problems use fair values on the
chosen row instead. The conditional expected decrease in bad count
is at least $1/2$ while running. Summing these decreases up to $m$
steps bounds the expected rows used by $2B\lambda^k$. The probability
of using more than half is at most $4B\lambda^k/m$. The remaining bits
are independent fair bits since choices are based only on already
revealed information. In particular this randomized version preserves
the original law upon completion.

On the good restriction assign each remaining AND to one layer it
misses. For a voter that reads a sum of these bits modulo six, the
Fourier expansion of its table on $\mathbb Z_6$ is a sum of products of
cylinders, with sum of absolute coefficients at most $\sqrt6$ for a bit
or a sign table. Indeed, the normalized coefficients have squared sum
at most one by summing the geometric progressions for distinct characters
and applying orthogonality. Use Cauchy–Schwarz for the absolute sum.
The character of the count factors over the assigned layers, including
all integer multiplicities and an arbitrary bias. A symmetric voter on
at most $F$ inputs works with the group of order $F+1$ by extending its
table. Write $K=\sqrt6$ or $\sqrt{F+1}$ respectively. By (4) each
voter and the constant correlate in absolute value with the target
sign by at most $K\,2^{-m/2^k}$. A product of $j$ voters costs $K^j$
since cylinder functions in the same direction multiply.

For an exact top with strict margin $\gamma>0$ and sum of absolute
weights **including bias** $V$, multiply the score by the appropriate
target sign and average. This proves
\[
   B\ge (m/2)\lambda^{-k}\quad\text{or}\quad
              VK/\gamma\ge 2^{m/2^k}.                            \tag{6}
\]
For majority $V/\gamma=O(S+1)$. For a single sign voter at uniform
error $\epsilon$ the fair procedure gives
$1-2\epsilon\le 4B\lambda^k/m+K2^{-m/2^k}$.
It covers randomized single voters by averaging. There is no
constant-error majority inference from the exact margin argument.

### Parameters and tightness

Set $m=64k^2 2^k$, $L=2^k$, and take the largest $k\ge2$ with
$n_0(k)\le n$, ignoring leftover bits. Use an arbitrary constant at
smaller lengths. Consecutive $n_0$ have bounded ratio. In lower bounds
unused bits can be fixed arbitrarily for exact computation and by
averaging for uniform error. A circuit smaller than the upper bound
(3) times $O(k)$ has $\log S\le k^2+O(k)$. Then $m/2^k=64k^2$
dominates $\log(VK/\gamma)$ for majority, majority with individual
polynomial integer weights of any fixed exponent, or a single voter.
The second alternative of (6) fails. The uniform single-voter bound
also gives $B=\Omega_\epsilon(mL^k)$, since $(1+1/L)^k=O(1)$.
Thus $\log S=k^2+O(k)$ by (3). With $u=\log n$,
\[
 u=2k+3\log k+\log\log k+O(1),\qquad
 k=(u-3\log u-\log\log u)/2+O(1).
\]
Squaring gives (1). The $\log\log k$ overhead comes from the width
$r$, while the constant out-degree keeps the path expansion within
$2^{O(k)}$ of the lower bound. This is why the size analysis retained
the graph's edge labels.

### Return to the parity-block target

The majority lower bound also has a direct version for
padded $\mathrm{IP}_5$ at $L=m$. Pin each $Y_i=1$ using fixed raw bits.
It remains to test whether the integer sum $W$ of the $m$ row parities
is zero modulo five. Take $k=\lfloor(\log m)/2-3\log\log m\rfloor$
and split each row into $k$ groups of length $l=\lfloor m/k\rfloor$,
fixing leftover bits to zero. Leave one bit live in each group as
before. The target on the remaining rows is the same residue test
up to fixed row XOR offsets and an additive constant. Equation (5)
and the exact cleanup apply with $l$ in place of $L$.

For any nontrivial complex fifth root $\omega$ the cylinder argument for
$\omega^W$ has an alternating **integer** sum in each row. It is
zero if any two copies of a bit agree. Otherwise the two possible
last bits give opposite values $\pm 2^{k-2}$, by pairing the
$2^{k-1}$ parity values with the alternating signs. The character
average then has magnitude at most $\cos(\pi/5)<7/8$ because five
does not divide $2^{k-2}$. With at least $m/2$ rows the bound in
place of (4) is
\[
   (1-2^{1-k}/8)^{m/2^k}\le 2^{-m/(4\cdot 4^k)}.
\]
Summing four nontrivial phases gives $5[W=0\bmod5]-1$, whose
absolute value is at least one and whose sign is correct. Thus an
exact majority requires either $B\ge(m/2)(l/(1+1/l))^k$ or
$4VK/\gamma\ge2^{m/(4\cdot4^k)}$. Since $m/4^k\ge(\log m)^6$,
even with symmetric voters this gives
$\log S\ge(1/2-o(1))\log^2 m=(1/8-o(1))\log^2(2m^2)$.
This is the row-parity calculation of 40L, §3 applied by pinning,
and is weaker than (1) on its different path-count family. The matching
upper bound (3) is specific to the path-count construction.

### A real-weight variant and its limit

Suppose that, in addition to integer votes of total absolute weight
$W$, there are $h$ arbitrary real-weight votes of which at most $b$
are one on every input, $0\le b\le h$. Complements may be chosen once
before stating the promise. For a pattern $A$ of active exceptional
votes the integer part $Z$ is compared to an integer cutoff $t_A$
clipped to $[-W,W+1]$. This is possible even with a real offset, by
rounding up. The score $2Z+1-2t_A$ has the correct sign and margin
one. Extend the table $1-2t_A$ on $|A|\le b$ by the multilinear sum
of monomials on sets $J$ of size at most $b$, giving $J$ coefficient
$\sum_{A\subseteq J}(-1)^{|J|-|A|}(1-2t_A)$. Summing at a pattern
cancels all contributions except its own by the binomial theorem.
The good-restriction argument therefore forces
\[
   2^{m/2^k}\le 2WK+(2W+1)\sum_{j=0}^b\binom hj(2K)^j            \tag{7}
\]
whenever the first alternative of (6) fails. This includes arbitrary
precision on every vote at $W=0$. For MOD6 and no activity bound,
$h+\log(2+W)=\Omega(m/2^k)$ follows. With a small simultaneous
activity cap the sum gives a superpolynomial tradeoff, for example
at $W=0$, fixed $b$ and the parameters of (1). With all votes allowed
active the bound on $h$ is only polynomial. Treating a weight with a
short description as if its magnitude were small would invalidate (6).

## Loop 4 · Arbitrary real weights above simultaneous equations

Here the two sides are binary strings of length $m$, with $N=2^m$.
For $\mathrm{IP}_2$ let $H_{xy}=(-1)^{x\cdot y}$, and for
$\mathrm{IP}_5$ let $H_{xy}=5[x\cdot y=0\bmod5]-1$.
Set $(A,C,\rho)=(1,1,2^{-1/2})$ or
$(4,4,\sqrt{2+2\cos(\pi/5)}/2)$ respectively. Then
$1\le |H_{xy}|\le A$ and $\|H\|_{\rm op}/N\le C\rho^m$, with $\rho<1$.
For parity use orthogonality of distinct rows by flipping a differing
coordinate. For five sum the four nontrivial phases of $x\cdot y$ using
the geometric series. Each is the $m$-fold tensor power of
$\left(\begin{smallmatrix}1&1\\1&\omega^a\end{smallmatrix}\right)$
for a primitive complex fifth root $\omega$, $1\le a\le4$.
The larger eigenvalue of the factor times its adjoint is
$2+|1+\omega^a|\le 2+2\cos(\pi/5)$. Tensoring the orthonormal
eigenbases proves the norm estimate. The same upper bound applies to
any nontrivial fifth phase separately with constant one.

### A robust form of Forster's bound

If a strictly nonzero real score matrix of rank $R$ has the desired
sign off a fraction $\delta$ of entries, then
\[
                     1/R\le C\rho^m+(A+1)\delta .                \tag{8}
\]
We include the proof to track the rare entries. This is the scaling
method of [Forster and Razborov–Sherstov, §5](https://web.cs.ucla.edu/~sherstov/pdf/sign.pdf#page=14).
Factor the score as inner products of $N$ row and $N$ column vectors in
$\mathbb R^R$. Perturb the rows into general position preserving every
strict sign, possible since a finite union of proper subspaces has
empty interior when choosing one new row at a time. Apply an invertible
linear change to the rows and its inverse transpose to the columns,
and normalize vectors to unit length. We can make the rows $u_i$
satisfy $\sum_i u_i u_i^\top=(N/R)I$.

Indeed at $R=N$ send the basis to an orthonormal basis. Otherwise
minimize $\prod_i\|T a_i\|$ on determinant-one transforms of the
perturbed rows $a_i$. By polar decomposition it suffices to consider
positive definite transforms. In descending singular values
$\sigma_1,\ldots,\sigma_R$, at most $R-j$ rows have projection of
length less than a uniform $c>0$ onto the leading $j$ right singular
directions. Otherwise a limiting subspace, by compactness and the
finite list of subsets, would contain $R-j+1$ rows in its
$(R-j)$-dimensional orthogonal complement. Thus the smallest transformed
length is at least $c\sigma_R$, the second smallest at least
$c\sigma_{R-1}$ and so on, with the remaining $N-R$ lengths at least
$c\sigma_1$. The product is at least $c^N\sigma_1^{N-R}$. Bounded
sublevels are compact by determinant one, so there is a minimum.
Differentiate the log product there under left multiplication by
$\exp(tB)$ for every symmetric traceless $B$. This gives
$\sum_i u_i^\top B u_i=0$, proving the identity by taking the trace
and testing all traceless directions.

Write $v_j$ for the normalized columns and $M_{ij}=u_i^\top v_j$.
Then $\sum M_{ij}^2=N^2/R$. On correct signs $H_{ij}M_{ij}\ge M_{ij}^2$,
and on errors the loss from this inequality is at most $A+1$.
The total inner product is at most $N\|H\|_{\rm op}$ by applying the
operator inequality to each coordinate column of the two vector lists
and Cauchy–Schwarz to their Frobenius norms. This proves (8).
In particular a conjunction on raw literals is a rectangle of rank at
most one, proving the exponential claim in Loop 1 for a real threshold
directly over conjunctions.

### Clearing selected denominators

Write $E_j$ for a middle conjunction of $f_j$ modular tests.
Let $d_j$ be the larger of the two ranks of the coefficient matrix of
its affine forms on **all** $2m$ inputs, reduced modulo two and three
respectively, ignoring biases. The rank of $E_j$ over the reals is at
most $6^{d_j}$ by grouping rows according to the two lists of Alice's
partial residues. There are at most $2^{d_j}3^{d_j}$ pairs of lists
since each projected image lies in a subspace of the indicated dimension
or smaller. This works for any accepting tables. Rank bounds add under
sums and multiply under entrywise products by expanding outer products.

For another option let $F_j$ count failed tests. Its real rank is at
most $6 f_j$, since each individual reading has at most six row types.
The rational expression
\[
                \frac{1}{D_j},\qquad D_j=1+K F_j
\]
approaches $E_j$ uniformly as $K\to\infty$, with
$\operatorname{rank}D_j\le 1+6 f_j$. For a singleton system group the
required equalities into one equality of label vectors, taking the
negative of Bob's side and adjusting for biases. Give the distinct labels
distinct integer codes $a(x),b(y)$ using the same dictionary. Now use
$D_j=1+K(a(x)-b(y))^2$, of rank at most **three** by expansion in
$1,a,a^2$. Both constructions have strictly positive denominators.
Use $q_j=3$ for singleton systems and $q_j=1+6 f_j$ otherwise.

Partition gates any way into lists $I,J,U$. Keep $I$ exactly, use
denominators on $J$, and set $U$ to zero. With the original positive
strict margin, choose $K$ so large that $\sum_{j\in J}|w_j|/(1+K)$
is smaller than half that margin. Outside the union of supports of $U$
the sign is preserved. Perturb the remaining bias infinitesimally to
remove any new zeros without altering those signs. Multiply by
$\prod_{j\in J}D_j$. Each $J$ summand is then missing its own denominator.
The resulting rank is at most
\[
   R_*=\left(1+\sum_{i\in I}6^{d_i}+|J|\right)\prod_{j\in J}q_j .
\]
In particular every exact circuit satisfies
\[
      1\le R_*\left(C\rho^m+(A+1)\sum_{j\in U}\Pr[E_j=1]\right) .  \tag{9}
\]
The probabilities use uniform independent bits. There is no lower
bound required on the original margin. With $J=U=\varnothing$ this
also gives exponential gate lower bounds at small $d_j$, regardless of
the number of dependent equations.

### Wire and rank consequences

Take $U=\varnothing$ and $J=\{j:f_j>a\}$ for $a=\lfloor c m\rfloor$,
with $c>0$ small. Since $d_i\le f_i$, (9) gives
\[
         \log(1+s)+a\log 6+\sum_{j\in J}\log q_j
                         \ge m\log(1/\rho)-\log C .              \tag{10}
\]
If $s\ge m^2$, nonconstant gates already use at least $m^2$ wires.
Otherwise the sum must be $\Omega(m)$. For singletons $|J|=\Omega(m)$.
For general tables either some $f_j\ge m^2$ or each logarithm is
$O(\log m)$, forcing $|J|=\Omega(m/\log m)$. Multiplying by $a$
gives the stated unconditional wire bounds, with unrestricted fan-in
and real weights.

For singleton systems the denser projected bank of equations has
$d_j$ independent pivot columns. For every setting of the other bits
there is at most one assignment on those columns solving it, even
over the ternary field since the binary cube injects there. Thus
$\Pr[E_j=1]\le2^{-d_j}$. For integers $0\le a<b$ put $I=\{d_j\le a\}$,
$U=\{d_j\ge b\}$ and $h=|J|=\#\{j:a<d_j<b\}$. Using (9),
\[
 h\log3\ \ge\
   \min(b,m\log(1/\rho))-a\log6-2\log(s+1)-\log(C+A+1).         \tag{11}
\]
Indeed $R_*\le(s+1)6^a3^h$ and the error term inside parentheses is
at most $(C+A+1)(s+1)2^{-\min(b,m\log(1/\rho))}$.
For any fixed $0<\beta<\log(1/\rho)$ and
$0<\alpha<\beta/\log6$, take $a=\lfloor\alpha m\rfloor$,
$b=\lceil\beta m\rceil$. Subexponential $s$ forces $\Omega(m)$
gates in this band. For parity equations alone, using forms scaled by three, replace $6^a$ by
$2^a$, so every fixed $0<\alpha<\beta<\log(1/\rho)$ works.

A complement of an equality cannot simply be charged the same small
support. For example the conditions $2(x_i+y_i)\ne 4\bmod6$ express
disjointness. Even easier, $2x_i\ne4\bmod6$ is always true on bits and
the ternary coefficient rank of the list is $m$. This explains why
(11) specifies singletons. Conversely, one equality system of each
rank $1,\ldots,m$, using $[x_i=y_i]$ on prefixes, pays only quadratic
wires and populates every interval in the parity version of (11).
The example illustrates why rank-band necessities alone leave room
for polynomial size. It does not compute the target.

For majority over singleton systems a direct stronger gate estimate
is useful. Each equality of labels is a sum of disjoint rectangles
$X_a\times Y_a$ with both families separately disjoint. Therefore
\[
  |\langle H,E\rangle|\le\|H\|_{\rm op}\sum_a\sqrt{|X_a||Y_a|}
         \le N\|H\|_{\rm op}.
\]
Include the constant as one such rectangle.
A correct strict integer score with margin one then requires total
absolute weight at least $1/(C\rho^m)$, since $|H_{ij}|\ge1$.
This final argument has a weight charge absent from (9).

## Loop 5 · Move the modular gate into the middle

A real threshold of modular voters on conjunctions can contain even the
entire Walsh matrix in one sign voter by Loop 1. The following restriction
instead preserves a hard target with control of the individual exact
ranks of the *votes*. Let
\[
 X_i=\bigoplus_{\ell=1}^L x_{i\ell},\quad
 Y_i=\bigoplus_{\ell=1}^L y_{i\ell},\qquad
 T=[\sum_i X_iY_i=0\bmod5].
\]
This function is in P, even in $\mathrm{ACC}^0$. Fix one uniformly
chosen live bit per block and fix every other bit independently fairly.
After relabeling each live bit by XOR with a fixed bit, $T$ is
$\mathrm{IP}_5$ for every restriction.

Suppose voter $j$ has $f_j$ distinct AND inputs, and $f=\max_j f_j$.
We give the counting argument from 41L with a real-rank budget.
Let $L\ge64$ and $t\ge1$. For any fixed collection of terms with
union of $w$ raw positions the probability all survive and have at
least $2t$ distinct live positions together is at most
\[
   \binom w{2t} L^{-2t}
      \left(\frac{1+1/L}{2}\right)^{w-2t}
          \le 4(4/L)^{2t} .                                     \tag{12}
\]
Interpret the left expression as zero for $w<2t$. Mark $2t$ positions
and repeat the conditional argument of (5). For each remaining position
keep only one required literal, dropping any conflicting requirement
to upper-bound survival. The last inequality follows by summing
$\binom{2t+u}{2t}(3/4)^u$ over $u\ge0$, giving $4^{2t+1}$ by the
geometric series and its derivatives.

If no set of at most $2t$ live bits meets all but at most one live
position of every surviving term in the voter, greedily select a term
with at least two new live positions and add all its live positions
to the set. Stop when there are at least $2t$. At most $t$ selections
are needed. The resulting unordered witness can be padded by dummies
in at most $\binom{f_j+t}{t}\le[3(1+f_j/t)]^t$ ways, using
$t!\ge(t/e)^t$ by integrating $\ln x$. Hence for $f\le L^2t/4096$
failure probability per voter is at most
$4[48(L^{-2}+1/4096)]^t\le4\cdot32^{-t}$.
When $4s32^{-t}<1$ some restriction works simultaneously, with a
potentially different set for each voter.

For each such voter partition rows and columns by the values of its
at most $2t$ selected positions. On each of at most $2^{2t}$
rectangles all remaining terms are constant or local to one side.
The modular gate therefore has at most six row types there. Extend
the pieces by zero and add. The real rank of the score is at most
$1+6s2^{2t}$ by linearity, independently of the top weights.
Equation (8) at $\delta=0$ yields
\[
  f>L^2t/4096\quad\text{or}\quad 4s32^{-t}\ge1
           \quad\text{or}\quad 1+6s2^{2t}\ge \rho^{-m}/4 .       \tag{13}
\]
With $\rho$ for five, take $t=\lfloor m\log(1/\rho)/8\rfloor$
for sufficiently large $m$. This proves the stated dichotomy.
For $n$ available bits take $m=\lceil C_0\log n\rceil$ with a
sufficiently large constant and $L=\lfloor n/(2m)\rfloor$.
The bound on total gates is $\Omega(n^2/\log n)$, since the large
fan-in alternative already requires that many distinct input gates.
For $m=\lfloor c_0 n^\eta\rfloor$, $0<\eta<1$, $L$ as above and
$c_0>0$ sufficiently small, $L^2t/4096>n^{2-\eta}$ for large $n$.
Even at that fan-in cap we get $s=2^{\Omega(n^\eta)}$.
Ignoring unused bits is harmless.

This improves the power of $m$ in the cover budget compared with a
square-root rigidity transfer for the different gate order of 41L.
It has a concrete limit. Put every raw cross-product of the two
sides under one voter, with coefficients three on paired blocks and
zero elsewhere, or simply use the paired blocks alone. Even the latter
$mL^2$ terms retain a matching of size $m$ on **every** such restriction.
The parity sign of their sum has full real rank after relabeling.
The zero-test bit itself has rank at least $2^m-1$ by subtracting a
constant and scaling. This breaks a universal small-rank estimate
at that fan-in. It does not give a circuit for $T$.

## Loop 6 · What survives the two-characteristic transfer?

The obstruction for the top real sign is different from the one for a
top modular test. A top sign can depend on both prime projections
jointly, and may have arbitrarily small normalized margin. Even on one
middle test $[\ell=0\bmod6]$, use two laws on
$(\ell\bmod2,\ell\bmod3)$, uniform on $(0,0),(1,1)$ or on
$(0,1),(1,0)$. Both marginals agree and the test probabilities are
$1/2$ and zero. Four tests of residues $0,1,3,4$ with respective
weights $1,1,-1,-1$ separate the two laws perfectly. Thus marginal
indistinguishability does not supply the exponentially small correlation
needed for the majority argument either.

Here is a positive transfer with a sparse-activity promise and an
explicit rank cost. It uses the *whole output* in each field.

### Common coded law

The external input is [Cao–Qi–Wang v1, Theorem 3.1 (5), p. 10](https://arxiv.org/pdf/2612.21418v1#page=10)
at $a=1$. For $N=5^r$, $\log N\ge100$, over
$\overline{\mathbb F}_p$ for $p=2$ or $3$, the matrix
$H(u,v)=\theta^{u\cdot v}$ for $u,v\in\mathbb F_5^r$ and a primitive
fifth root $\theta$ disagrees with every matrix of rank at most
$2^{\sqrt{\log N}}$ on more than a $1/512$ fraction of entries.
The group order is invertible, a primitive fifth root exists since
$X^5-1$ splits without repeated roots, and the characters listed are
distinct by testing coordinate vectors. Passing to the algebraic closure
preserves rank by minors. We use the cited theorem, including its
external spectral-geometry input, without an independent proof of
that input. No geometric theorem is needed for the preceding five loops.

Use binary $\mathrm{IP}_5$ on $m=20r+4$ pairs. Draw independent
uniform $u,v\in\mathbb F_5^r$, $j\in\{0,1,2,3,4\}$. For each coordinate
use five groups of four pairs. Alice places four ones only in the
group indexed by $u_i$ and zeros elsewhere. Bob places a prefix of
$(a v_i\bmod5)$ ones in group $a$ and zeros elsewhere. In the last
four pairs put $j$ common ones followed by zeros. The target is
$T_j=[u\cdot v+j=0\bmod5]$. The law is common to both fields, with
row and column substitutions separate at fixed $j$. It is a specified
distribution on binary inputs. Exact circuits always have zero
classification error under this law. The identity
\[
                  \sum_{j=0}^4\theta^{-j}T_j=\theta^{u\cdot v}   \tag{14}
\]
permits a particularly short decoder.

Consider $s\ge1$ votes into an arbitrary real threshold. Some can be
local to either side on each slice. Among the other votes at most $b$
are one except on a set of measure $\epsilon_0$ under the coded law.
One may first complement any fixed list of votes, adjusting the score.
Assume classification error $\epsilon_1$ and
$\epsilon_0+\epsilon_1\le2^{-14}$. Let each nonlocal vote in field
$p$ have a Boolean matrix approximation of sample rank at most $R_p$
and pointwise error $\tau=2^{-15}/s$ on each slice. Deterministic exact
matrices qualify. Then for **each** $p=2,3$,
\[
    \sqrt{b+2}\,\log(s+2)\,\log((s+2)(R_p+2))=\Omega(\sqrt r).      \tag{15}
\]
The estimate allows unbounded real precision, local contributions from
both sides, and errors concentrated on particular inputs.

To see the available ranks:

* For a singleton system the two label lists must be equal. Hash labels
  by a common random function into $\lceil1/\tau\rceil$ buckets and
  compare. Unequal labels collide with probability at most $\tau$.
  Equality of buckets is a sum of that many disjoint rectangles,
  giving $R_p=O(s)$ with no constraint on the number of tests.
* For a conjunction of $F$ arbitrary MOD6 tables, each failed bit has
  rank at most six. Test whether their vector is zero using
  $a=\lceil\log_p(1/\tau)\rceil$ independent uniform linear forms on
  it over $\mathbb F_p$. A fixed nonzero vector passes with probability
  $p^{-a}$. Multiply $1-L^{p-1}$ over the forms, giving
  $R_p\le (1+6F)^{(p-1)a}$ by expanding sums and products. This option
  has a fan-in cost for generalized tables.
* For a MOD6 voter whose ANDs become local after fixing $d$ raw
  coordinates on each slice, use $R_p\le6\cdot 2^d$ exactly, by
  the piece argument of Loop 5. More generally on a partition into
  $P$ rectangles with at most $e$ crossing ANDs per piece,
  $R_p\le6P\,2^e$ by further partitioning Alice by her sides of
  the crossing ANDs. Neither option limits AND width.

For example the singleton case with $b=O(1)$ requires
$s=2^{\Omega(r^{1/4})}$, and polynomial $s$ requires
$b=\Omega(r/\log^4 r)$. With polynomial $s,F$ the general table
version gives $b=\Omega(r/\log^6 r)$. These are distributional
statements. The additional $\log$ costs are retained explicitly.

### Proof of (15)

We give details of the threshold hashing from 41L for clarity about
the dependence on the top fan-in. First replace the threshold by one
with integer coefficients of $O((s+1)\log(s+2))$ bits, including bias.
Impose signed margin-one constraints on every augmented Boolean
vector $(1,z)$. They are feasible by perturbation and rescaling.
If the tight vectors do not span, move orthogonally to them until
one more independent constraint becomes tight, choosing the direction
to decrease a slack constraint. This is possible since the rows span
and the list is finite. At full rank solve by determinants and clear
the positive common denominator. The determinant expansion gives an
absolute coefficient bound $(s+1)!$.

Treat the bias as a permanently active input and put $d=s+1$,
$S_i=\sum_\ell\lfloor w_\ell/2^i\rfloor z_\ell$.
At $J=O(d\log(2d))$ large enough $S_J\le0$. For negative weights
as well as positive ones $S_{i-1}=2S_i+c_i$ with $0\le c_i\le d$.
Thus $S_0\ge0$ is a disjoint sum of cases
\[
     S_0=a,\ 0\le a\le d,\qquad\text{or}\qquad
     S_i=a,\ S_{i-1}=c,\ 1\le i\le J,\ 0\le a\le d,\ d<c\le3d .
\]
Indeed once $>d$ is reached on descent it persists and the first
transition has the displayed predecessor. There are polynomially many
equalities and pairs. Disjointness avoids an extra approximate OR
on correctly decoded cases.

After replacing nonlocal votes by sampled matrices, test a single
equality with difference
$D=A(u)+B(v)+\sum a_\ell z_\ell$, including constants in the local
scores. Fix the matrices for now. On an input where the replacements
are correct and the activity promise holds, at most $b$ nonlocal terms
are active. Choose an integer $P_0>128\max(1,\max|D|)$ and draw
$\xi$ uniformly on the grid $0,1/P_0,\ldots,(P_0-1)/P_0$.
Let $K=\lceil4\sqrt{b+2}\rceil$ and $Q=p^a$ the least power at least
$128K$. Round $Q\xi A$, $Q\xi B$ and each $Q\xi a_\ell$ independently
to adjacent integers with the correct means, using local tables for
the first two. For this input the resulting integer sum $C$ differs
from $Q\xi D$ by more than $K$ with probability at most
$(b+2)/(4K^2)\le1/64$ by variance. Accept if $C\bmod Q$ has circular
distance at most $K$ to zero. For $D=0$ good rounding suffices.
Otherwise $\xi D\bmod1$ is uniform on a grid of size
$P_0/\gcd(P_0,|D|)>128$, by equal fiber sizes. Acceptance with good
rounding costs at most $4K/Q+1/128$. Total error is below $1/16$.

Implement this test over $\mathbb F_p$ by reducing rounded coefficients
modulo $Q$ and repeating bits. For local terms use $Q$ indicators on
each side of the possible residues, of rank at most one. In the integer
sum $c$ of the repeated bits, digit $i$ in base $p$ equals
$\binom c{p^i}\bmod p$ by comparing coefficients in
$(1+X)^c=\prod_i(1+X^{p^i})^{c_i}$ over the field. It is an elementary
symmetric polynomial of degree $p^i$ in these bits. Multiplying the
digit tests $1-(c_i-e_i)^{p-1}$ for $i<a$ and summing over desired
residues gives degree at most $Q-1$. Thus a trial has rank at most
$(1+2Q+s R_p)^Q$, by choosing in each polynomial slot a constant or
one of the rank-one summands. Repetitions add no new variables.

For each equality take an odd $l=O(\log(s+2))$ independent trials and
their majority. The error is at most $2^l(1/16)^{l/2}\le2^{-l}$ by
the subset union bound. Choose the constant so the sum of such errors
over all equalities is at most $2^{-15}$. A Boolean table on $l$ bits
is the sum of its accepting minterms, each a product of literals,
so the log rank costs at most $O(l Q\log(1+2Q+sR_p))$.
Combine the pairs by products and add the cases in the field. Behavior
on errors is immaterial. The polynomial number of cases adds only
$O(\log(s+2))$ to log rank. We can take $b\le s$ throughout.
All randomness for this step can be sampled after the vote coins.
On good input entries the union bound for incorrect vote matrices
is at most $s\tau=2^{-15}$.

The mean error across slices is at most $2^{-14}+2\cdot2^{-15}$.
By (14) the phase approximation has expected error at most five
times this, strictly below $1/512$, with rank at most five times
the per-slice bound. Fix the coins by averaging and apply the stated
rigidity theorem. This proves (15).

**Failure at unrestricted density.** Substituting $b=s$ makes (15)
compatible with a polynomial number of votes. Hashing equalities into
real matrices of rank $O(s/\epsilon)$ and taking a weighted sum
gives an erroneous-sign fraction at most $\epsilon$ at rank $O(s^2/\epsilon)$.
The term $(A+1)\epsilon$ in (8) already exhausts this estimate.
Rigidity of the *values* of a phase does not imply the corresponding
rigidity of a sign pattern. This is the distinction in
[Alman–Williams, Appendix on sign-rank rigidity](https://arxiv.org/pdf/1611.05558).

## Literature and scope

* [Chattopadhyay–Wigderson, §1.2, Theorems 1 and 6](https://www.ias.edu/sites/default/files/math/Chatt_Linear.pdf)
  prove exponential majority fan-in against $\mathrm{MOD}_q$ for
  AND or OR of arbitrary residue tests at square-free moduli with at
  most two prime factors, coprime to $q$. This includes six versus five.
  Their discussion of the reverse order uses small bottom fan-in.
  Theorem 6 places an extra AND above singleton tests of polynomials
  with bottom width $o(\log n)$. The printed $2^{\Omega(n)}$ there
  should be read carefully for growing degree. The cited exponential
  sum estimate has a degree-dependent constant in the exponent.
  [Chattopadhyay–Lovett, Theorems 1–2 and Lemma 4](https://www.ias.edu/sites/default/files/math/Lovett_Linear.pdf)
  cover arbitrary fixed finite abelian groups of order coprime to $q$,
  hence also bounded-arity functions of modular tests under the AND.
  The full generalized **majority over systems** bound is already theirs.
  Fixing the second string to ones also transfers the MOD5 bound to
  binary $\mathrm{IP}_5$, and pinning block fillers covers the padded
  version. Their discriminators charge majority fan-in. Applying their
  linear-system theorem to a modular test of unrestricted conjunctions
  would incorrectly replace the raw linear forms by nonlinear ones.
* [Beame–Huynh, introduction and Theorem 6.1](https://homes.cs.washington.edu/~beame/papers/multiac0j.pdf)
  explain the Razborov–Wigderson bound and give $n^{\Omega(\log n)}$
  even for an $\mathrm{AC}^0$ function in the unrestricted
  majority-of-symmetric-over-AND model. This already answers existence
  of a superpolynomial bound in the majority question. Our function
  is different and uses parity. The leading coefficient in (1) is for
  this family. We make no optimality claim over all of P. The square-array
  construction in 40L, §3 has leading coefficient $1/8$ for a different
  function under symmetric voters. Its upper bound used a growing
  power-of-two residue table. Here (3) is itself a parity of conjunctions.
  [Chattopadhyay et al., v2, Theorem 1 and Corollary 3.4](https://arxiv.org/pdf/2609.28839v2)
  bound correlations with low-degree polynomials over a field, including
  Boolean-valued polynomials in any characteristic. Two projections
  separately do not bound their joint CRT test, as Loop 6 illustrates.
* [Goldmann–Håstad–Razborov, Lemmas 1 and 5, Theorems 24 and 26](https://johanhastad.se/majorityvsthreshold.pdf)
  distinguish total weight from count, give integerization and a
  communication advantage depending on total weight, and simulate
  an unrestricted threshold by two small-weight layers. Theorem 26
  starts with a small-weight top. The extra layer in the general
  simulation cannot be silently collapsed into a modular gate.
* [Tomar v5, Theorems M, D, 3.40 and 4.2](https://arxiv.org/pdf/2612.00720v5)
  gives unconditional exponential bounds for a singleton or
  co-singleton coprime **modular top** on bounded integer linear-form
  gates for IP (including a one-side extension), and for
  $\mathrm{MOD}_m\circ\mathrm{MOD}_{m'}$ computing a nontrivial
  residue test modulo $q$ with $\gcd(q,mm')=1$. Under Hypothesis F,
  Theorem D includes prime modular tops on real thresholds and exact
  real sums, and Theorem 4.2 gives maximal rectangle price for products
  of full-support invertible two-by-two factors. An arbitrary positive
  rescaling at every entry preserves a sign pattern and need not
  preserve this tensor product. No lower bound for a real sign of
  modular systems is inferred from that price theorem here.
* [Williams, Theorems 4, 7, 8 and §§9–10](https://people.csail.mit.edu/rrw/ai-findings/fourier-matrix-rigidity.pdf)
  treats prime-field circuits above strong gates, a witness across
  primes, odd composite modular outputs on parity IP, and exact sums.
  Section 10 explicitly addresses one further real threshold with a
  fan-in cost and gives an elementary Forster bound for real thresholds
  on symmetric gates. Its Lemma 10.1 has a Hamming weight promise.
  Loop 6 uses the disjoint equality and circle hash argument of 41L,
  with arbitrary local scores, while (9)–(13) use exact real ranks
  and a different budget. The composite output tests in 40L, 41I and
  41L were above the gates being simulated. Swapping the sign to the top
  invalidates their final marginal step.

Thus neither a constant-error rigidity theorem nor the elementary
majority discriminator here proves a superpolynomial lower bound for
unrestricted real tops in the two requested depth-three orders.
There is no lower bound here for general $\mathrm{TC}^0\circ\mathrm{ACC}^0$.

## Reproduction

From this directory run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B probe_seam42l.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -O -W error -B probe_seam42l.py)
~~~

The probe uses explicit failures, integer, rational and finite-field
arithmetic. It checks finite examples and identities. It cannot certify
the asymptotic theorems or the external geometric input. Normal and
optimized runs gave identical output, including 69,632 path assignments,
65,536 alternating differences, 5,184 projected systems and 117,128
signed threshold cases. The small graphs used to check algebraic
identities need not meet the large-parameter survival bound in (4).
