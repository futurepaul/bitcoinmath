# Seam 88X · Dense quadratic gates

All logs are base two. Error and sign correlation use uniform independent
bits. Signs are $(-1)^{\rm bit}$, so advantage over half the time is half
the signed correlation. We allow either output orientation.

**Scope.** Sections 4–6 give unconditional bounds with zero matrix promises,
including tight quadratic size for a deterministically specified four-linear
target and superpolynomial size at growing degree. The constructions use
expensive search or a counting oracle. The counting proof alone would give
no efficient coefficient rule. Sections 1–3 address the obstacle for simple
fixed targets. In particular we do **not** obtain a superlinear bound for
the diagonal cubic with an unrestricted periodic top.

## 1. Adaptive compression and joint spans — PROVED obstruction

Over the binary field there is a list of just $h$ mixed matrices $A_i$ of
order $h$ with the following simultaneous property. Take any full column
rank $h$ by $d$ matrices $U,V$, any $k\le d^2/16$, and **any** space
$L$ of $d$ by $d$ matrices of dimension at most $k$. Fewer than
$$
                    t=\lceil8h/d\rceil+4k
$$
indices have $U^T A_i V$ within rank $d/8$ of $L$. All choices, including
the best correction in $L$ for each index, can follow inspection of the
whole list. No identity minor is needed.

Indeed take independent uniform matrices. A fixed compression is uniform
by completing the two bases. At most $2^{2d\lfloor d/8\rfloor}$ matrices
have rank at most $d/8$ by two rectangular factors padded with zeros.
There are at most $2^{kd^2}$ choices of generators and $2^k$ translations
per matrix. For fixed $d,k$, including choices of directions and index set,
failure thus costs at most
$$
             2^{2hd+h+kd^2-(11/16)td^2}\le 2^{-2hd}.
$$
Skip $t>h$. Summing over $d,k$ costs $o(1)$. Here and below existence
claims concern sufficiently large $h$. The proof also works for polar
matrices of independent uniform squarefree binary quadratics on $h$ bits
when the two direction spaces are disjoint. Indeed specifying all upper
triangular off-diagonal entries specifies an alternating form uniquely,
and changing basis permutes those forms. The cross block on disjoint
basis lists is free.

**Order of the loss.** For any list, fix $U$. Put the columns of $V$ in
the joint kernels of the first $\lfloor(h-d)/d\rfloor$ compressed row
maps $U^TA_i$. At least $d$ dimensions remain. Include the next $k$
blocks in $L$, stopping at list length. Thus order $\min(h,h/d+k)$ exceptions
is necessary for unrestricted pairs when $d\le h/2$.

**A span version.** Simultaneously, for $d^2\ge 4h$ the coefficient
vectors $c\in\mathbb F_2^h$ with
$\operatorname{rank}(U^T(\sum c_i A_i)V)\le d/8$ span dimension less than
$r=\lceil 8h/d\rceil$. Indeed $r$ independent such vectors would give
$r$ independent uniform compressed matrices by extending the coefficient
basis. Failure costs at most
$2^{2hd+hr-3rd^2/4}\le 2^{-2hd}$ per $d$. Both union bounds fit together.
Consequently changing the gate basis after choosing the restriction still
leaves all but fewer than $r$ basis elements expensive. This last assertion
uses zero background.

**Nonlinear rectangles.** For any nonempty row and column sets take
differences from a base point on each side. The four-corner binary
difference of $x^TA_i y+f_i(x)+g_i(y)$ is exactly the pairing of those
differences. Its matrix on the rectangle has the rank of the pairing
on their linear spans, since bases can be selected among the differences.
Consequently, for $t\le h$ at $k=0$, even arbitrary sets of size
at least $2^d$ must leave some binary difference rank above $d/8$. This does not lower-bound the ternary rank
of their signs exponentially on arbitrary sets.

## 2. Optimizing after sampling and differencing — PROVED

For a list of $h$ binary forms on two spaces define the basis-independent
quantity on any pair of subspaces $X,Y$
$$
 F_k(X,Y)=h^{-1}\min_{\dim L\le k}\sum_i
 \min_{D_i\in L}\operatorname{rank}(A_i|_{X,Y}-D_i).
$$
Here $L$ lives on the restricted spaces. This permits reoptimization at
every sample. In nested spaces it is monotone by restricting the winning
corrections. Adding one vector per side increases it by at most two
because extending all corrections by zeros in adapted bases costs at
most one new row and one new column. The span dimension stays within budget.

Choose any two ordered lists of vectors and use the same random set $S$
of indices to span both spaces. For $f(S)=F_k(X_S,Y_S)$,
$$
                 \mathbb E_{p/4}2^f\le 2^{\mathbb E_p f}.
$$
Indeed tilt the independent rate-$p/4$ law by $a^f$, $1\le a\le2$.
Given the other bits, the inclusion odds multiply by at most four, so
inclusion probability is at most $p/(1+3p/4)\le p$. Averaging gives the
same bound for each prefix. Threshold fresh uniform variables at these
conditional probabilities and at $p$ to couple the tilted set inside
a rate-$p$ set. Hence $a\,d\ln\mathbb E_{p/4}a^f/da\le\mathbb E_p f$
by differentiating the finite sum. Integrate with measure $da/a$.
No bound on the sum of deletion losses is required.

**Exact obstruction to using this improvement.** For Section 1's list,
whenever both sampled dimensions are at least $d$,
$$
              F_k\ge (1-(t-1)/h)d/8
$$
for its stated $k$, by restricting further. For two bases of length $m$
and $pm\to\infty$, take $d=\lfloor pm/2\rfloor$,
$k=o(h)$ and $k\le d^2/16$. The sampled size falls below $d$ with
probability at most $4/(pm)$ by variance $\le pm$. Hence the optimized
mean is $\Omega(pm)$. Even if corrections change with the sample, at
least a constant fraction of gates have mean residual rank $\Omega(pm)$
since on good samples all but $o(h)$ gates exceed $d/8$, so by averaging all
but $o(h)$ do so with probability at least half. The deterministic bound
applies pathwise even to adaptive choices retaining the dimensions.
On genuine affine products a sign of mixed rank $b$ has ternary rank
exactly $2^b$ after stripping pure signs. Reduce the pairing to $b$
coordinates and use the square Walsh matrix there, whose row Gram matrix is $2^b I$
by pairing unequal rows. Repetitions add no rank. Thus summing individual
rank costs is exponentially expensive here.

**An explicit derivative test obstruction.** On $h$ bits identified with
a field of size $2^h$, use the $h$ binary coordinate quadratics of $x^3$.
Squaring is linear, so these are degree at most two. Their joint second
additive difference in directions $u,v$ is
$$
                u^2v+uv^2=uv(u+v).
$$
It vanishes exactly on dependent pairs. In particular for every nonzero
first direction the vector of linear parts has rank $h-1$. To recall
existence of the field, split $X^{2^h}-X$ by repeatedly adjoining a root
of an irreducible factor via polynomial remainders. The quotient is a field
by Euclidean division and Bezout, and each step extracts another linear
factor. The derivative is one, so there are $2^h$ distinct roots. They
are closed under addition, multiplication and nonzero inversion by repeated
squaring, giving the field and hence binary dimension $h$.

Even a constant fraction of mixed differences can be forced nonzero.
Compose the vector output with $8h$ binary linear functionals. For a
fixed nonzero output, independent random functionals give fair bits
of weight $W$, with $\Pr(W\le h)\le2^h(3/4)^{8h}$ by averaging $2^{-W}$.
Multiplying by $2^h$ gives less than one. One may take the first working
list in binary order. This defeats simultaneous annihilation by **any**
independent pair. A second difference of the individual exponents being
constant says nothing comparable about a nonlinear top applied before
differencing. None of these obstruction lists is claimed to compute
the target.

## 3. A direct cubic test with no rank hypotheses — PROVED

Let $T=(-1)^{\sum_{i=1}^h x_i y_i z_i}$ on three $h$-bit blocks.
For **any** real polynomial $Q$ of degree at most two on bits,
$$
             |\mathbb E T e^{2\pi i Q}|\le B=(3/4)^{h/4}.
$$
Square by Cauchy holding $y,z$ outside and duplicating $x$. Square
again holding $x,x',z$ outside and duplicating $y$. The surviving phase
uses the alternating four-corner sum of $Q$, independent of $z$.
Averaging the sign over $z$ gives zero unless $(x+x')_i(y+y')_i=0$
over the binary field at every coordinate. This costs $(3/4)^h$,
proving the estimate. It also holds for products of arbitrary such phases
since their exponents add.

Allow $s$ bits testing arbitrary residue sets modulo six of arbitrary
integer quadratic scores $Q_1,\ldots,Q_s$, including offsets. This includes both prime
moduli. For **any** Boolean function of $(Q_1\bmod 6,\ldots,Q_s\bmod 6)$,
including any Boolean function of the $s$ residue-test bits, the absolute
correlation is at most $6^{s/2}B$. Indeed expand the top sign on the residue group in products of
sixth roots of unity. The geometric sum gives an orthonormal basis, so
squared coefficient mass is one and absolute mass is at most $6^{s/2}$.
More precisely if the nonconstant coefficient rows of the scores generate
a subgroup of size $M$ in the module of coefficient vectors modulo six,
the bound is $\sqrt M B$. Absorb the offsets into the top table, then
restrict that table to the image of the linear map from all formal
nonconstant monomial values to the offset-free scores.
Two characters induce identical characters on this image precisely when
the corresponding row combinations agree. There are $M$ distinct ones,
orthogonal by translation by a point on which their quotient is nontrivial.
They span by restricting the original basis. This proves the refinement.
For binary quadratics alone one gets $2^{r/2}B$ at binary coefficient
rank $r$. Thus constant advantage forces linear rank there.

**Exact symmetric tops.** Order the attained Hamming weights of the $s$
middle bits. If there are $a$ changes of output on this list, exact
computation implies for $a\ge1$
$$
           1\le B\,\big(4e(1+\sqrt6)s/a\big)^a .
$$
Indeed for each change put a half-integer root $b$ immediately after
the earlier attained weight. Multiply the $a$ factors $W-b$, where $W$
is the count, and choose the overall sign to agree with $T$. At any
integer the $j$th nearest root is at distance at least $j/4$ (at most
two at each successive half-integer distance). Hence correlation with
this polynomial is at least $a!/4^a$. Each bit has a phase expansion
of absolute mass at most $\sqrt6$, so each factor costs at most
$(1+\sqrt6)s$. Expand, apply the cubic estimate termwise, and use
$a!\ge(a/e)^a$ by integrating $\ln x$ from one to $a$.
A constant sign fails since $B<1$.

Thus fixed positive alternation count requires exponential size, and
polynomial size requires $\Omega(h/\log h)$ changes. For unrestricted
periodic tops the count can be $s$, so this test alone gives only a
linear bound. The proof of the alternation bound uses exactness.

## 4. Unrestricted middle gates via tensor prediction — PROVED

Here is a different test. It treats the **entire circuit** as one
predictor, without individually approximating its matrices. Write
$T$ for a binary array of side $m$ and order $d\ge2$, also for the
multilinear bit
$$
      T(x_1,\ldots,x_d)=\bigoplus_{i_1,\ldots,i_d}
                      T_{i_1\ldots i_d}\prod_j x_{j,i_j}.
$$
Let $f$ be any fixed sign function. Put $\ell=d-1$, $\epsilon=2^{-b}$
for an integer $b\ge1$, $r=2b+2+\lceil\log\ell\rceil<m$ and
$t=(m-r)^\ell$. For a uniform array,
$$
 \Pr_T\{|\mathbb E f(-1)^T|\ge\epsilon\}
 \le 4\epsilon^{-2} 2^{-(m-2b-2)t}.                         \tag{1}
$$
In particular the exponent is asymptotically the full number of
coefficients when $d(b+\log d)=o(m)$. A dimension count for exact
computation alone would not imply this at tiny advantage.

**Thick sets of simple tensors.** A set of $j$-tuples of $m$-bit
vectors of density greater than $j2^{-r}$ has outer products spanning
dimension at least $(m-r)^j$. For $j=1$, a space of dimension below
$m-r$ has too few points. For the induction, first coordinates with
remaining fiber density greater than $(j-1)2^{-r}$ have density greater
than $2^{-r}$ by averaging. Choose $m-r$ independent ones. Each fiber
supplies $(m-r)^{j-1}$ independent products. Their contributions are
independent together by applying the dual first-coordinate functionals
obtained by basis extension.

**Tail and transfer.** The bias $\mathbb E(-1)^T$ equals the fraction
of first $\ell$ inputs whose contraction gives the zero vector on the
last side, by cancellation. If this is at least $\epsilon^2/2$, then
$t$ successive independent random tuples each give zero and enlarge
the preceding product span with joint probability at least
$(\epsilon^2/4)^t$. Indeed at each step at most $\ell 2^{-r}$ of all
tuples lie in that span by the lemma. In the other order of exposure,
for any independent products their contractions under a uniform $T$
are independent uniform vectors (extend the products to a basis).
Thus the probability of this much bias is at most
$2^{-mt}(4/\epsilon^2)^t$.

For absolute prediction success of probability $p>0$, take a class of
mass $q\ge p/2$ with common orientation. For two independent arrays
drawn there, the mean bias of their sum is the mean square of the class
average sign at each input. It is at least $\epsilon^2$ by Cauchy against
$f$. Hence at least an $\epsilon^2/2$ fraction of these pairs have bias
at least $\epsilon^2/2$. Keep the first draw conditioned and make the
second uniform. The sum is now uniform and the event still has probability
at least $q\epsilon^2/2$. This proves (1).

**Circuit accounting.** On $n=dm$ bits let $N=\sum_{j=0}^w\binom nj$
with $w\ge1$. Use $s$ arbitrary bits, each testing any residue subset
modulo six of a weighted sum of width-at-most-$w$ ANDs of literals.
Expansion and $x^2=x$ reduce each score to $N$ coefficients mod six.
This includes all binary and ternary tests by lifting their accepted
residues. Even allow the output to be any table of the pair
$$
    (\text{number of true middle bits},\quad
      \text{weighted sum of those bits plus a free width-}w
      \text{ polynomial, modulo six}).
$$
Thus a parity branch, arbitrary MOD weights, ordinary SYM, either prime
ordering and direct bottom connections to a modular top are covered.
Pad by zero bits. An upper bound on description bits is
$$
            D=(3N+15)s+3N+6 .                                \tag{2}
$$
Indeed use $3N+6$ per bit for its score and set, three per top weight,
$3N$ for the extra score and $6(s+1)$ for the table. Excess encodings
can be reduced modulo six.

For the original modular-six top over binary quadratics, only the
active gates (weights nonzero modulo three) need counting. All other
contributions together are three times a binary sum of quadratics.
Lift its reduced binary coefficients to integers and multiply by three
for the free score, since three times an even difference vanishes mod six.
Middle count for SYM counts occurrences.
Allowing free unlimited repetitions with an uncharged arbitrary SYM
table would let $n$ distinct input bits encode the whole input by
multiplicities $1,2,4,\ldots,2^{n-1}$.

Consequently if $D+2b+2<(m-2b-2)t$, some array defeats **every** such
circuit at correlation $\epsilon$. More precisely the failure fraction
is bounded by (1) times $2^D$. This is a bound on middle gates alone,
with no cost or sparsity assumption on incoming wires.

**Quartic, even after adaptive restrictions.** On four blocks of $h$
bits take $m=\lfloor h/2\rfloor$, $b=\lfloor m/100\rfloor$, $w=2$,
$s=\lfloor m^2/100\rfloor$. There is one four-linear array such that on
**every** separate affine embedding of $m$ bits into each block, every
circuit above on the new variables has absolute correlation below
$2^{-b}$. The full-domain conclusion at the same size follows by fixing
the last $h-m$ bits per block and averaging. Such fixings preserve the model.

To prove it, fix the four embeddings. Whenever an offset belongs to
its direction space, translate that input to remove it, permuting the
fixed predictor along with the target. Otherwise append the offset
as an independent basis vector. Extend each list to a basis. In those
bases a uniform array is still uniform since the tensor change has an
inverse. The top four-linear block is uniform independent of all lower
terms, which use at least one appended index. Condition on these terms
and absorb their signs into $f$. Equation (1) applies. There are at most
$2^{4h(m+1)}$ embedding choices. Here $D\le m^4/3$ and
$(m-2b-2)t> 9m^4/10$ for sufficiently large $m$, by division by $m^4$
(the limiting constants are $24/100$ and $(98/100)^4$).
So all but a $2^{-\Omega(h^4)}$ fraction work. A deterministic definition
is the first good binary array in lexicographic order, with the all-zero
fallback at exceptional small lengths. All tests are finite integer sums.

**Growing degree.** Take $m=L^2$, $d=L$, $b=\lfloor L/100\rfloor$,
$n=L^3$, any fixed width $w$, and
$s=\lfloor m^d/(100(n+1)^w)\rfloor$. Then $r\le L/10$ eventually,
so $(m-2b-2)t\ge m^d(1-r/m)^d\ge 9m^d/10$ by multiplying out or
induction. Since $N\le(n+1)^w$ by padding sorted lists with zeros,
$D<m^d/4$ eventually. Thus the same first-good rule on the full cube
forces $2^{\Omega(n^{1/3}\log n)}$ middle gates even at exponentially
small correlation in $n^{1/3}$. For other input lengths use
$L=\lfloor n^{1/3}\rfloor$ and ignore surplus inputs, fixing them by
averaging. This is a family for each fixed $w$.

## 5. Recovering a four-linear tensor from one predictor — PROVED

We now replace searching all quartic arrays by a short list decoder.
It takes oracle access to a sign $f$ on four blocks of $h$ bits and
an advice string. **Every** array with absolute correlation at least
$\epsilon=2^{-b}$, $1\le b\le h$, occurs among its outputs with at most
$$
                       4096(b+1)h^3                           \tag{3}
$$
advice bits for all sufficiently large $h$. Decoding takes
$\operatorname{poly}(h,2^b)$ operations and oracle calls. Constants are
deliberately loose. The important cost here is $O(h^3)$ at fixed
advantage, with no $\log h$ multiplier.

Write $y$ for the first three inputs, $x$ for the last and $v(y)$ for
the $h$-bit contraction of the unknown array. Call $y$ good if
$$
   |\mathbb E_x f(y,x)(-1)^{v(y)\cdot x}|\ge\epsilon/2.
$$
Good tuples have density $\delta\ge\epsilon/2$ by the triangle inequality.

**A shared list routine.** First suppose for each queried $y$ we can
obtain a deterministic ordered list of at most $16/\epsilon^2$ vectors,
including $v(y)$ whenever good. Only $h^3$ queries need this guarantee,
one chosen in advance for each successfully encoded cell. The choices
below depend on the true good set, independently of the list routine.
We justify this routine at the end.

**Triangular perturbations.** Use bases $B_{j,0},\ldots,B_{j,h-1}$ for
$j=1,2,3$ and offsets $a_j$. For each triple $I=(i_1,i_2,i_3)$ in
lexicographic order put $u=\min i_j$. Try the $2^u$ masks $z$ in
increasing binary order, with the low bits used first, at tuples
$$
        y_j=a_j+B_{j,i_j}+\sum_{q<u} z_q B_{j,q}.               \tag{4}
$$
On success store the first successful mask and the index of $v(y)$
in its list. On failure store the entire $h$-bit value
$v(B_{1,i_1},B_{2,i_2},B_{3,i_3})$. Include one flag per cell.
Prestore the three contractions fixing any one of the first three
inputs to its offset and leaving the others free, in standard coordinates,
at cost $3h^3$. On success expand (4) by multilinearity. Every term
involving an offset is known from these contractions. Every other term
besides the desired cell has strictly earlier indices in lexicographic
order. XOR them away. Finally invert the three basis changes. This proves
exact decoding, without testing goodness during decoding.

**Why the advice is short.** Initially take all basis vectors and offsets
independent uniform without conditioning. For a given cell any two distinct
masks give independent uniform tuples. A differing mask bit gives a
uniform difference, independent of the first tuple thanks to the offsets.
Among the first $2^j$ masks ($0\le j\le u$), the count
of good tuples has mean $2^j\delta$ and variance at most the mean.
Thus no hit costs probability at most $\min(1,2^{b+1-j})$ by the second
moment of the deviation. Let $J$ be the first successful doubling exponent,
or $u$ on failure. Then
$\mathbb E J\le\sum_{j\ge0}\min(1,2^{b+1-j})=b+3$.
On success use $J$ ones followed by zero, then $J$ mask bits and $2b+4$
list bits. There are at most $3h^2$ triples with minimum $u$ for each
$u$. Hence the expected full-vector fallback cost is at most
$3h^3(b+3)$ by the same sum. Including flags, the variable part has
expectation at most $(7b+21)h^3$.

A random binary square matrix is invertible with probability
$\prod_{i=1}^h(1-2^{-i})\ge1/4$ by exposing columns and bounding the
product after its first factor below by one minus the sum of the omitted
probabilities. Conditioning all three bases to be invertible increases
the expectation by at most 64. Choose a realization no worse than that
bound and fix its successful queries. The bases and offsets cost
$3h^2+3h$ more bits.

**Implementing the shared lists from first principles.** Use a common
affine sampler $X_z=c+Az$ on $q$ bits, with uniform independent entries
in $c,A$. It yields pairwise independent uniform $h$-bit points by the
same difference argument. Take $q$ least with
$2^q\ge 2^{10} h^5 2^{2b}$. For each queried $y$ enumerate all signs
$\sigma=\pm1$ and all binary affine functions $p$ of $z$. Form a candidate
whose $j$th sign bit is the sign (tie positive) of
$$
           \sigma\,\mathbb E_z f(y,X_z+e_j)(-1)^{p(z)} .
$$
For the true linear label $v=v(y)$ use $p(z)=v\cdot X_z$ and $\sigma$
the orientation of its correlation. Before multiplying by $\sigma$,
each sample mean has expectation $(-1)^{v_j}$ times that correlation,
and variance at most $2^{-q}$. The chance of any incorrect required
bit is at most $4h^4 2^{-q}/\epsilon^2<1/4$ by summing over queries
and bits. Fix a successful sampler.

Deduplicate, then estimate each candidate's true correlation by an
independent second common affine sampler of dimension $q'$ least with
$2^{q'}\ge 2^{12} h^3 2^{q+2} 2^{2b}$. There are at most $h^3 2^{q+2}$
estimates. Each errs by at least $\epsilon/8$ with probability at most
$64\,2^{-q'}/\epsilon^2$, so simultaneous success is possible. Keep
absolute estimates at least $3\epsilon/8$ and sort lexicographically.
The true good labels survive. Every retained label has absolute true
correlation at least $\epsilon/4$, so there are at most $16/\epsilon^2$
by orthogonality of binary characters. Distinct signs have products
that cancel in pairs. Subtracting the orthogonal projection leaves
nonnegative squared norm. The two samplers cost $h(q+q'+2)=O(h(b+\log h))$ bits, fitting
(3) with the preceding costs. Enumeration and sampling are polynomial
in $h,2^b$. Malformed descriptions, overlong lists or missing indices
return the zero array. Ignore unused suffix bits. Reject singular bases
and $J>u$. To fix conventions, order fields as in the accounting of
(2), then the bases, offsets, three offset contractions, sampler seeds
and cell records. Use increasing indices and lexicographic tuples,
monomials by degree then index tuple, least significant bit first for
integers, zero-based list indices and flag one for success. On multiple
offsets use the contraction with least applicable index. The encoding
search for a successful mask is needed only to prove existence of advice.
The decoder reads that mask directly.

## 6. Deterministic construction, matching obstruction and open gap

**PROVED.** Use (2) at $n=4h,w=2$. Set
$$
                   K=D+4096(b+1)h^3.
$$
For $K<h^4$ here is a deterministic four-linear target requiring
**more than $s$ unrestricted middle gates** at correlation $2^{-b}$.
The coefficient construction uses $2^K\operatorname{poly}(h,2^b)$ time
and polynomial space for $b=O(\log h)$. With a counting oracle it uses
polynomial time in that range. As in Section 5 take sufficiently large
$h$.

Choose **any** ordered $K+1$ distinct positions of the array, for instance
the first in lexicographic order. Concatenate a padded circuit description
and decoder advice into a $K$-bit seed. Evaluate the decoder on the circuit
and project the resulting array to those positions. Choose one bit at a
time, taking the less frequent continuation among seeds still matching
the chosen prefix, breaking ties toward zero. Each step at least halves
the count, so after $K+1$ steps no seed matches. Fill every other position
arbitrarily, for instance by zero. If any circuit succeeded, its description
and the Section 5 advice for that array would give a matching seed, an
impossibility. This proves the lower bound even for the sparsely filled
target. The same construction works with any previously prescribed
complement, without examining that complement.

To obtain the time bound enumerate seeds afresh for each bit, accumulating
two integer counters. A seed needs just one decoder run and a prefix
comparison. The number of bits to construct is at most $h^4$. For
$b=O(\log h)$ the two counts are counts of accepting paths of polynomial
time machines which guess the seed once and test the specified
continuation deterministically. This explains precisely the oracle used.
One can compute a target bit after generating the coefficients by the displayed
multilinear formula of Section 4. No random advice is required by the
target algorithm.

**Two parameter choices give different construction costs.**

* $s=\lfloor h^2/100\rfloor$, $b=\lceil\log h\rceil$ give $K<h^4$
  eventually by (2) and $\log h=o(h)$. This yields quadratic size against
  inverse polynomial correlation. One can even take
  $b=\lfloor h/65536\rfloor$ in the enumeration version since
  $24/100+4096/65536<1$.
* $s=h\lceil\log h\rceil$, $b=\lceil\log h\rceil$ give a superlinear
  bound with $O(h^3\log h)$ potentially nonzero coefficients and
  $2^{O(h^3\log h)}$ construction time. At fixed $b$ any computable
  integer factor $g(h)\to\infty$, $g(h)=o(h)$, of comparable evaluation cost
  in $s=h g(h)$ works with $O(h^3 g(h))$ such positions.
  All bounds are in block length, a constant fraction of input length
  in these examples.

**Matching size hierarchy.** For the zero-filled lexicographic
construction, the least number of middle gates for an ordinary
$\mathrm{SYM}\circ\mathrm{MOD}_6\circ\mathrm{AND}_2$ circuit, even
allowing correlation as low as $2^{-b}$, is between $s+1$ and
$\lceil(K+1)/h^2\rceil$. In particular it is $\Theta(s)$ whenever
$s=\Omega((b+1)h)$ and $K<h^4$. The same holds with the top fixed to parity.
Indeed split the array into consecutive length-$h^2$ slices indexed by
the first two coordinates. Each occupied slice contributes
$x_i y_j Q_{ij}(z,w)$ where $Q_{ij}$ is a binary bilinear form. Lift
its coefficients to zero or one, writing $P_{ij}$ for the integer sum.
One gate testing
$$
                4 x_i y_j+3P_{ij}\equiv1\pmod6
$$
computes that bit exactly. Modulo three it requires the product and
modulo two it requires the quadratic. Take parity of those gates. In
particular **every** four-linear target has an $h^2$ upper bound in
this model, so the adaptive-restriction result of Section 4 on the full
cube is also tight in order. If the middle convention tests residue
zero, subtract one inside each gate. This upper bound uses both prime
components in the middle and makes no matching claim for prime-only
middle layers.

**EXACT OBSTRUCTION for recovery.** Even the constant positive predictor
has at least $2^{b h^3}$ distinct four-linear arrays at correlation
$\ge2^{-b}$. Allow arbitrary entries on the first $b$ slices of the first
index and zeros elsewhere. If the corresponding $b$ input bits vanish,
the contraction on the last side is zero. Otherwise averaging that last
side still gives a nonnegative sign mean. Distinct arrays differ on a
tuple of unit vectors. Thus any fixed-length advice decoder outputting
one array per string needs at least $b h^3$ bits in the worst case.
This matches (3) in order, including for constant advantage. It places
no lower bound on the time needed to find one hard array by other means.

**OPEN.** Neither finite search nor prefix counting gives a polynomial
time coefficient rule without an oracle. In particular none of the
counting arguments certifies the diagonal cubic, a named MOD function,
or even a specific efficiently generated pseudorandom tensor against
unrestricted periodic tops. Sections 1–2 obstruct strategies which need
simultaneously small individual costs. They do not rule out cancellation
between large-rank gates. Section 3 bounds that cancellation only up to
the stated linear or alternation-dependent conclusion. No novelty claim
relative to external literature is used.

**Finite checks.** The accompanying probe tests the algebra and probability
steps on small complete spaces or specified witnesses, including exact
decoder recovery, counterexamples and prefix avoidance. These checks do
not certify an asymptotic statement by extrapolation.
