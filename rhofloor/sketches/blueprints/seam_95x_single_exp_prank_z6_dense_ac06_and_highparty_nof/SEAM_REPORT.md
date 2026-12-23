# 95X · Six loops on rank, communication and composite gates

Logs are binary unless marked. Random bits and field vectors are independent
and uniform unless conditioned. Write $e(t)=\exp(2\pi i t)$ and
$\omega=e(1/3)$. A heading's status covers its statement, proof and
corollaries. No priority claim. Related field-rank results include
[Chen–Ye](https://arxiv.org/abs/2611.30721) and
[Moshkovitz–Zhu](https://arxiv.org/abs/2411.03412).

## 1 · PROVED · High-party NOF with arbitrary joint sketch decoding

Player $j$ sees all legs except $j$. Use the same target as 94X.
For $k\ge2$ legs of $n$ bits put $b=\lceil\log(4k)\rceil$,
$m=\lfloor n/b\rfloor$. In $K=\mathbb F_{3^b}$ write the first $mb$
bits of each leg as $m$ words $X_{ji}$ of $b$ binary coordinates
in a fixed basis. For any nonzero ternary linear functional $\lambda$ set
$$Y=\sum_{i=1}^m\lambda(\prod_j X_{ji}).$$
Finite extensions used throughout exist by successively adjoining roots
by irreducible quotients to split $z^{q^a}-z$ over a field of size $q$.
Its $q^a$ distinct roots (derivative $-1$) form a field by Frobenius,
containing the base since every nonzero base element permutes the
nonzero elements by multiplication and hence has $(q-1)$st power one.

Fix input-independent coins and a path of a binary protocol. Choose an anchor outside
a set $H$ of at most $h<k$ distinguished legs. The node functions on
that path, as functions on the **whole** cube, may each be an XOR of

* arbitrary functions each missing some member of $H$,
* a binary polynomial of degree $\le d$ in the anchor,
* an arbitrary Boolean decoder of a shared list of $s$ further such
  polynomials in the anchor.

Coefficients and decoders may depend arbitrarily on all other legs.
Only the resulting node function must respect sender visibility.
Choices may change with the path. After removing the first two parts, any subset parity of sent bits uses one
decoder. More generally, for each subset of sent bits require its residual-XOR
sign to be a complex sum of signs of degree-$\le d$ anchor polynomials
with moduli sum $\le 2^{s/2}$ per other-leg setting.
Indeed expand a decoder in parity signs, orthonormal by cancellation
on the sketch cube. The squared coefficients sum to one, hence their
absolute sum is at most $2^{s/2}$.

For $D>d$ a power of two, $D\ge2$, let
$$a=\cos(\pi/(3D)),\quad B=1-\tfrac34(1-((1+a)/2)^b),
\qquad \epsilon=2^{s/2} B^{m/2^h}.$$
A transcript-output protocol of worst cost $c$ bits, including any
input-dependent final message, has success at most
$1/3+2^c\epsilon$ for $Y$, and $1/2+O(2^c\epsilon)$ for its Boolean
restriction to $Y\in\{0,1\}$ under uniform conditioning when $\epsilon$
is small. For $h=0$ no squaring is needed, giving $c+s/2=\Omega(n/\log^2n)$
for constant advantage at the $k,d$ below.

### PROVED · Binary wave bound used here and in loop 6

For degree $<D$ binary $P$ and arbitrary real $\theta_i$,
$$|\mathbb E(-1)^P e(\sum\theta_i x_i)|
 \le\prod_i\cos(\pi\,{\rm dist}(\theta_i,D^{-1}\mathbb Z)). \tag{1}$$
We include the argument behind 94X's wave estimate. On the $j$-subsets
$T$ of $[v]$ use the binary basis $[S\subseteq T]$ for
$S=\{s_1<\dots<s_i\}$ with $s_l\ge2l$, $i\le\min(j,v-j)$.
Induct from $v=0$. For $j\le v/2$, indices containing $v$ give the
basis on the containing half at $j-1$, zero on the other half.
Indices avoiding $v$ project to the basis on the avoiding half at $j$
(size $j$ impossible there for $2j=v$). Empty halves are omitted.
For $j>v/2$ complement and expand disjointness by inclusion-exclusion,
triangular since eligibility is hereditary. Hence the number of size
$i\le v/2$ indices is $\binom vi-\binom v{i-1}$ by subtraction.

Let $\sigma_D$ sum squarefree degree-$D$ monomials. Multiplication
by $\sigma_D+P$ has rank its number of ones by point evaluation.
In squarefree monomials (a basis by subset triangularity) the blocks
raising degree by $D$ are inclusion matrices $j\to j+D$. Their ranks
add as a lower bound by adjoining maximal minors in block triangular
order. Up to $u=\lfloor(v-D)/2\rfloor$ the displayed basis maps to
the same indices times $\binom{D+j-i}D$ by counting. This is odd
exactly for $t=j-i$ with $t\bmod 2D<D$, by factoring $(1+z)^w$
over set bits of $w$ in characteristic two. For fixed eligible $t$
the dimensions telescope over $j$ to $\binom v{u-t}$. The other half
by complement-transpose contributes $\binom v{u+D+1+t}$ for each
such $t$ (out-of-range counts zero). These count alternating stripes
of width $D$ outside $u+1,\ldots,u+D$. Apply also to $P+1$. Thus
the absolute bias is at most the mean of the weight wave equal to
one on that central stripe and changing sign every $D$. By the geometric
sum Fourier formula modulo $2D$ this is $\le D\cos^v(\pi/(2D))$,
since only odd frequencies occur with coefficients of modulus at most one.

For odd $c_i$ taken modulo $2D$, the digit at place $E$ of $\sum c_ix_i$,
$E$ a power of two up to $D$, is $\sigma_E$ plus lower degree by taking
$[z^E]\prod_i(1+x_i((1+z)^{c_i}-1))$. Thus its exponential at denominator
$2D$ is the digit-$D$ sign times a function of lower digits. Expanding
that function in parity signs costs at most $D$ in absolute sum.
This gives $D^2\cos^v\tau$ for odd frequencies, $\tau=\pi/(2D)$.
Write $\theta=j/D+\delta$ with $|\delta|\le1/(2D)$. On $x-1/2=\pm1/2$
combine the frequencies $\pm1/(2D)$ with weights
$(\cos(\pi\delta)/\cos\tau\pm\sin(\pi\delta)/\sin\tau)/2$.
These are nonnegative by the angle bound and give the desired residual
wave by direct substitution. Restoring the center and $j/D$ costs
only unit phases. Multiply the costs and remove $D^2$ by applying
the bound to arbitrarily many independent copies and taking roots.

### PROVED · Accounting for every bit of a word

Expand a path indicator as an average of signed parities of node
functions by multiplying the bit equality filters. Against
$\omega^{jY}$, $j=1,2$, eliminate only $H$. For each leg in it put
the average over that leg inside, discard modulus-one factors missing
it and bound the squared outer mean by the mean square. Expansion
duplicates that leg with an independent copy and subtracts phases.
Other missing-leg factors retain their omissions. After $l=|H|$
steps the target uses differences for those legs. Condition on
everything except the anchor. The residual sign expansion costs
at most $2^{2^l s/2}$ and keeps degree $\le d$.

In each word reserve one nonanchor factor, ordinary or differenced.
All other nonanchor factors are nonzero with probability at least
$1-(k-2)2^{-b}\ge3/4$. Given this event and their values, the
anchor coefficient vector is an invertible ternary linear image of
the reserved word, translated if its copy is fixed. Indeed a nonzero
field multiplier pairs nontrivially with some basis element under
$\lambda$. Any $t$ specified zero coordinates cost probability at
most $2^{-t}$ by solving for pivot bits conditional on the rest.
Nonzero coefficients have grid distance $1/(3D)$ by coprimality.
Thus (1) charges expected factor at most $((1+a)/2)^b$ on that
event, expanding $\prod_i(a+(1-a)[{\rm zero}_i])$. Independence
across words and taking roots prove the $\epsilon$ bound per path.
Expand output equality in the three characters, counting the constant
once. On the promise each path's masses at zero and one differ by
at most $2\epsilon$, and total promise mass is $2/3+O(\epsilon)$
by the constant test. Average over coins.

For $k=\lceil\log n\rceil$ or $\lceil\log^2 n\rceil$,
$d=\lceil\log n\rceil$, $d<D\le2d$,
$h=\lfloor\log n-6\log\log n\rfloor$, constant advantage needs
$c+s/2=\Omega(\log^4 n)$ for large $n$. Indeed $b=o(D^2)$,
$1-a=\Theta(D^{-2})$ by Taylor expansion, so $1-B=\Theta(b/D^2)$.
For these parameters and large $n$ ($d\ge1$, $n\ge d+1$, $h\le k-2$), $s=1$
adds no degree, while $s=2$ strictly extends the old path rule. Have every player send the product of the
first $d+1$ bits on every visible leg, splitting any visible anchor
into two monomials. For every old choice some sender is outside
$H$ and the anchor. Its unique squarefree monomial involves all of
$H$ and exceeds anchor degree $d$. This separates transcript rules,
without claiming a function separation.

## 2 · EXACT OBSTRUCTION · A two-message transcript has large rank

Work over $\mathbb F_2$ with $k\ge3$ legs of $n$ bits. Take the
component of a Boolean function's unique squarefree polynomial of
degree exactly one in each leg. Neither partition rank nor analytic
rank of this component can in general be bounded by a function of
communication alone. A simultaneous protocol suffices.

Use legs $x,w,z_1,\ldots,z_{k-2}$. Send $x\cdot w$ and
$\sum_i w_i g_i(z)$, missing respectively $z_1$ and $x$. The
both-one leaf has component $\sum_i x_iw_i g_i(z)$ for multilinear
$g_i$, since $w_i^2=w_i$ and distinct-index products are discarded.
Taking $g_i=\prod_j z_{ji}$ gives the diagonal of **maximal** partition
rank $n$ (definition in loop 4). On one-hot inputs the leaf itself
is this diagonal, so projection to the component is unnecessary there.

Indeed a nonzero-weight diagonal on $n$ indices needs $n$ products.
Induct from ordinary matrix rank. Of $r$ products let $a$ split off
the last leg alone. If $a<n$, contract against a vector annihilating
these $a$ linear forms with at least $n-a$ nonzeros, by setting free
coordinates to one. Remaining products still split and the surviving
diagonal needs at least $n-a$ by induction upon restriction. Thus
$r\ge n$, attained by slices. This also rules out smaller slice bounds.

Alternatively identify legs with $\mathbb F_{2^n}$ and set
$g_i=\lambda(e_i\prod_j z_j)$ for basis $e_i$ and a nonzero binary
functional. After currying the last leg the zero probability is exactly
$$1-(1-(3/4)^n)(1-2^{-n})^{k-3},$$
since the coordinatewise product of $x,w$ must vanish or some
uncontracted $z$ must vanish for the functional to be zero. This
gives analytic rank $\Omega(n)$ even for $k=\lceil\log^2 n\rceil$.
This obstructs individual leaf rank bounds.

**OPEN.** Superlogarithmic randomized cost for the loop 1 explicit
target with unrestricted paths at $k=\lceil\log n\rceil$.

## 3 · PROVED · Dense ternary pencils and unrelated sparse errors

Use two $n$-bit arrays and an address encoding an arbitrary permutation
$\pi$ of $[n]$ by its list of images. Output equality $x_i=y_{\pi(i)}$
for all $i$ (reject invalid lists). This has polynomial-size constant
depth by direct comparisons. Consider an XOR of $W$ products, each
of at most $p\ge1$ arbitrary Boolean tests of single integer quadratic
residues modulo six on **all** input bits. No restriction on the
binary part, pure row/column parts or linear coefficients. For each
test require only its ternary $x,y$ mixed matrix to be a sum of

* an element of a fixed $t$-dimensional space of arbitrary matrices,
* a gate-specific rank-$\le r$ matrix,
* a gate-specific matrix with at most $\delta n^2$ nonzeros.

No common graph, rank bound on the space generators or bound on
distinct linear tests is needed. For positive integers $L,j$ put
$B=\sum_{a=1}^L(2ta+1)$ and assume $B\le n/2$. If
$$Wp(4\exp(1) B^2\delta/j)^j<1,\qquad
 W\big(3(L+2)3^{r+2j}\big)^p<2^L, \tag{2}$$
the circuit fails. This applies to unbounded parity directly, and
to any top binary polynomial by its number of monomials and degree.

Choose independent uniform ordered lists of $B$ distinct rows and
columns, matching them in order by the address. Fix other array
bits to zero. For a residual sparse matrix the chance of $j$ disjoint
nonzero edges in this minor is at most
$(\delta n^2)^j (2B/n)^{2j}/j!$ by union over unordered matchings
and sampling without replacement (zero if $j>B$). Use
$j!\ge(j/\exp(1))^j$ by integrating $\log$ and the first inequality.
Fix lists so no test has such a matching. Endpoints of a maximal
matching cover all remaining edges of each sparse part, giving
rank $\le 2j$ separately for each test.

In these paired positions make $L$ disjoint blocks of lengths $2ta+1$
in order. In block $a$ choose a nonzero ternary vector $v_a$ orthogonal
on both sides to all previous vectors under every generator and
satisfying $v_a^t C v_a=0$ for every generator $C$. This uses
$2t(a-1)$ linear and $t$ quadratic equations. The sum of degrees is
less than the number of variables. The count of common zeros modulo
three is the sum of $\prod_f(1-f^2)$ over the block. Each expanded
monomial has some exponent below two and sums to zero. Thus the
origin is not alone. Represent $v_a$ as the difference of two binary
strings coordinatewise ($0,1,-1$). Use the same two choices on
rows and columns, controlled by separate free bits. Now equality
is the $2^L$-order identity and the whole shared space has zero
mixed part. Affine substitutions on each side cannot increase
the remaining ternary mixed rank.

Work over $\mathbb F_4$ with a nontrivial cube root of unity (a root
of $z^2+z+1$). A ternary character of the resulting quadratic
has matrix rank $\le3^{r+2j}$ since pure terms scale rows and columns
and there are that many possible mixed row frequencies. Any residue
test is a sum of the three characters with coefficients arbitrary
functions of the binary residue by the geometric sum filter.
Such coefficients are affine in the binary bit and have matrix rank
$\le L+2$ by separating pure parts and grouping mixed terms by row
variable. Entrywise products multiply rank bounds by multiplying
outer products. Rank subadditivity contradicts the second inequality.

For fixed $p$, $r=0$, $t\le n^{1/8}$,
$\delta=n^{-1}$, take $L=\lfloor c_p n^{1/4}\rfloor$ and
$j=\lceil L/(16p)\rceil$. Then $B=O(c_p^2 n^{5/8})$ for large
$n$ and $B^2\delta/j=O(p c_p^3)$. With $c_p$ small this gives
$W=2^{\Omega_p(n^{1/4})}$. The construction allows dense full-rank
generators and even unrelated permutations as errors in every gate.
The choice of address precedes the block restriction, and quadratic
degree makes all mixed coefficients independent of the address.

**OPEN.** Unrestricted independent dense ternary matrices and arbitrary
mixed top circuits. The two-array restriction is an exact-computation
argument, without an average-case conclusion.

## 4 · PROVED · The optimal growth class of the field constant

For a $(d+1)$-linear form over $\mathbb F_q$, $d\ge2$, curry its last
argument to obtain a $d$-linear map $F$ into a vector space. Put
$r=-\log_q\Pr[F=0]$. Partition rank $P$ is the least number of
products summing to $F$, each a scalar multilinear form on a nonempty
set of inputs times a vector multilinear map on the complementary
inputs (possibly a constant vector). Put
$$N=2^d,\quad W=1+16d^2N,\quad E=\lceil\log(2W^{d-1})\rceil.$$
Write $R(s,m)$ for the tensor rank over the base field of multiplying
$s$ elements of its degree-$m$ extension, i.e. the least number of
products of one base linear functional per input times a fixed
output vector. Then
$$ r\le P\le 4d(N-1)R(d,E)\,r,\qquad
R(d,E)\le\min(E^d,2^{13d}). \tag{3}$$
For five legs a uniform constant is **3,324,240** in place of
533,794,816. The supremum of $P/r$ over nonzero forms and finite
fields is $2^{\Theta(d)}$. Indeed the product of $d+1$ binary scalars
has $P=1$, $r=-\log(1-2^{-d})\le 2^{1-d}/\ln 2$ by integration.
Polynomial dependence is impossible.

### PROVED · Balanced interpolation for descent

A degree-$m$ extension has a power basis. For $m>1$ the elements
of smaller degree belong to subfields of degrees dividing $m$
by multiplication of dimensions. Each degree $i$ subfield lies among
roots of $z^{q^i}-z$. The sum of $q^i$ from $1$ to $\lfloor m/2\rfloor$
is below $q^m$, so choose an element of full degree. Its minimal
polynomial gives the power basis by division.

For $s\ge2$ write $M=s(m-1)+1$, $b=\max(1,\lceil\log M\rceil)$.
Represent the inputs by polynomials of degree $<m$. Their product
is recovered linearly by evaluation at $M$ distinct points in a
degree-$b$ auxiliary field (the root bound gives injectivity and
one can extend a basis to obtain a linear left inverse). Reduce
modulo the original minimal polynomial. At **each** point split the
$s$ factors into two balanced groups and multiply within each by
tensor expansions. Multiply their output vectors pairwise in the
auxiliary field and apply the reconstruction linearly to those
constants. Thus no extra rank for multiplying the two vector outputs
is needed beyond the Cartesian product of the lists.
$$R(s,m)\le M R(\lfloor s/2\rfloor,b)R(\lceil s/2\rceil,b).$$
For $m\le8s^2$ we claim
$$\log R(s,m)\le 13s-10-3\log s.$$
This holds at one since $R(1,m)=m$ by matrix rank. The condition
holds initially since $\log W\le5+2\log d+d$ and propagates since
$b\le\lceil3+3\log s\rceil\le8\lfloor s/2\rfloor^2$ (check $2,3$
directly, then use $\log s\le s-1$ and $\lfloor s/2\rfloor\ge s/3$). For child sizes $a,c$ the
recurrence and $\log M\le3+3\log s$ reduce induction to
$3\log(s^2/(ac))\le7$, true since $s^2/(ac)\le9/2$.
Basis expansion also gives $E^d$ at the root.

**EXACT OBSTRUCTION.** Even descent by multiplication itself must
pay $R(s,m)\ge m((q^m-1)/(q^m-q^{m-1}))^{s-1}$. Fix $s-1$ uniform
nonzero inputs. The remaining map is invertible, needing $m$ surviving
terms. Each term survives with probability at most the reciprocal
power by counting nonzeros of a linear functional.

**PROVED.** At $d=4$, $E=38$, $M=149$. Instead of individual points take 19
distinct degree-eight irreducibles. In the degree-eight field at least
$q^8-q^4$ elements have full degree since proper subfield degrees
divide four. Each irreducible accounts for at most eight elements,
giving at least 30 choices. The 19 remainders determine a polynomial
of degree $<149$ by divisibility by the product of degree 152.
Each remainder field admits a tower of three quadratic extensions
(the roots of $z^{q^i}-z$ for $i=1,2,4$ are nested there by iteration
and the root count). A quadratic extension multiplies in rank three
using the two coordinate products and the product of coordinate sums
to obtain the cross term. Thus a pair costs $\le27$ by composition,
four factors cost $\le27^2$ per remainder by pairing and combining
constant outputs. Hence $4\cdot4\cdot15\cdot19\cdot27^2=3324240$.

To see why this rank suffices, the zero probability of a multiaffine
map is at most that of its full multilinear part. Drop terms independent
of each input successively, since each fiber is empty or a kernel
translate. In particular, for multilinear $U,V$ on common inputs
$$\Pr[U=V=0]\ge\Pr[U=0]\Pr[V=0].$$
Apply the bound to $(U(x),V(x+y))$ for fixed $y$, then average over
$y$. Also restricting one leg linearly cannot decrease zero probability
by counting kernels conditional on all other legs. The same is true
of output projection. Extending $F$ by degree $E$ amounts over the
base to a sum of $R(d,E)$ copies with separate linear substitutions
on each leg and fixed output embeddings, by expanding multiplication
in each coefficient monomial with the **same** tensor formula.
Force each copy to vanish and use the joint inequality repeatedly.
Thus the extended analytic rank is at most $R(d,E)r/E$. Restrict
a partition decomposition back to base inputs and project outputs
linearly fixing base values. Expanding each scalar factor in a basis
costs $\le E$ terms, canceling the denominator.

### PROVED · Large-field step, with the entropy and lifting details

We give the triangular argument from 94X for completeness. The lower
bound $r\le P$ works over every finite field by forcing scalar factors to
vanish at their last participating input, at most one unit of log
cost per linear equation. Work now over size $Q\ge2W^{d-1}$ in log
base $Q$. Put $\eta=1/(4dN)$, $\theta=1/(W-1)$. Use $d$ polynomial
parameters and the algebra $K[e_1,\ldots,e_d]/(e_i^2)$ over this
field $K$, of dimension $N$, with positive-degree ideal $I$.

For a polynomial matrix $L$ of width $b$ with individual degrees
$\le\theta B$, even integer $2\le B\le Q$, let $U$ be its polynomial kernel with
individual degrees $<B$. For uniform parameter $\alpha$ let
$\rho=\mathbb E\,{\rm rank}\, L(\alpha)$. Over $K$,
$$\mathbb E\dim U(\alpha)\ge b-(1+\eta)\rho,\qquad
\mathbb E\dim U(\alpha+e)\ge N(b-(1+\eta)\rho).$$
Indeed generic rank $g$ satisfies $\rho\ge(1-\theta)^d g$.
Specialize one parameter at a time. A current maximal nonzero minor
has root multiplicity at least the rank drop, by making that
many columns vanish at the point by invertible constant operations
over the remaining rational functions. Its degree is at most current
rank times $\theta B$. Summing multiplicities proves the expectation
bound. Imposing generically spanning rows costs $\le g((1+\theta)B)^d$
conditions on $bB^d$ coefficients. Here
$((1+\theta)/(1-\theta))^d\le\exp(3d\theta)\le1+\eta$
by integrating and using $\exp(x)\le1/(1-x)$ for $0\le x<1$.
Evaluation on translated grids of side $B$ is injective, and evaluation
with $+e$ needs only side $B/2$ by univariate double roots and tensoring
left inverses. Sum image dimensions and average translations.

Take $u$ uniformly from the zeros of $F$, with input dimensions $n_i$
totaling $n$. For $i=d,\ldots,1$ take $f_i$ uniformly from this kernel
for $L_i(v)=F(u_{<i},v,f_{>i})$, $B_i=2W^{d-i}$ (the later bounds
sum to $\le\theta B_i$). Take independent $\alpha$ and put
$p=f(\alpha),\hat p=f(\alpha+e)$,
$\rho_i=\mathbb E\,{\rm rank}\,L_i(\alpha)$, $\rho=\sum_i\rho_i$.
Both points solve the stacked system $G(x)=(F(u_{<i},x_{\ge i}))_i=0$.

Use entropy in base $Q$. The chain rule follows by factoring joint
probabilities, and concavity of $-x\log x$ gives maximal entropy at
uniformity and that conditioning reduces entropy. Given $u_{<i},p_{>i}$,
both $u_i,p_i$ are in the kernel by successive equations or
$F(u)=0$. Each conditional entropy is at most $n_i-\rho_i$.
Given $u,\alpha,f_{>i}$ the entropies of $p_i,\hat p_i$ are at least
$n_i-(1+\eta)\rho_i$ and $N$ times that respectively, by uniform
images averaged over conditioning data. Starting at deficit $r$ from
$n$ for $u$, replacement of $u_i$ by $p_i$ increases deficit by at most
$\eta\rho_i$, and the preceding deficit is at least $\rho_i$.
Thus $\rho\le d(1+\eta)^{d-1}r\le2dr$. Chaining backwards and
subtracting $H(p\mid u)\le n-\rho$ since $p$ is the constant term gives
$$H(\hat p\mid u,p)\ge N(n-(1+\eta)\rho)-(n-\rho).$$

Put $s={\rm rank}\,G'(p)$, so $\mathbb E s\ge\rho$ by triangularity.
Use $s$ components $g_i$ of $G(p+z)$ with independent linear parts
completed by linear coordinates $w$ as new coordinates. Invert through
degree $d$ by inverting the linear part and canceling each successive
homogeneous error with that same inverse. This gives a bijection on
$I^n$ since $I^{d+1}=0$. Group terms divisible by the new components
to write $G(p+z)=\sum_i g_i M_i+\kappa(w)$ through degree $d$.
Define $Q^{-t}$ as the probability $\kappa(w)=0$ for uniform ideal
vectors. Thus $t\ge0$ and the solution count is $Q^{(N-1)(n-s)-t}$.

Extract $e_1\cdots e_d$ at $z=\sum e_i y_i$. Each product contributes
at most $N-1$ partition products by assigning a nonempty subset to
$g_i$. For $\kappa$ on uniform ideal inputs fix coefficients of orders
above one. The extracted coefficient is multiaffine in singleton
vectors since repeated indices vanish. Its full multilinear part is
the extraction on singleton inputs alone. Thus this part has analytic
rank $\le t$ by the multiaffine bound, averaging the fixed values
since vanishing of the whole implies vanishing of the extraction.
Compose with $w$, restrict $y_i$ to leg $i$ and project to the first
equation to recover $F$, preserving this upper bound on residual rank.

The count bounds conditional entropy above by
$(N-1)(n-\mathbb E s)-\mathbb E t$, so
$(N-1)(\mathbb E s-\rho)+\mathbb E t\le N\eta\rho\le r/2$.
Maximize $P/r=C$ over nonzero maps of these dimensions, a finite
set (zero spaces are trivial). Since $C\ge1$, averaging the
decomposition gives $Cr\le (N-1)2dr+Cr/2$. This proves (3).

**OPEN.** The optimal exponential base.

## 5 · PROVED · Exact cut accounting over the six-element ring

For a multilinear form on finite free $\mathbb Z/6$ modules count
partition products over the ring, and use $r_6=-\log_6\Pr[F=0]$
after currying. This equals minus log base six of the mean faithful
character by averaging the last variable. Write $r_p,P_p$ for its
two field reductions. Let a profile record the number of products
per unordered bipartition in a decomposition. Then
$$r_6=(r_2\ln2+r_3\ln3)/\ln6,\qquad
P_6=\min_{a,b}\sum_C\max(a_C,b_C),$$
over binary and ternary profiles respectively. Indeed $3,4$ are
orthogonal idempotents summing to one modulo six. Thus uniform inputs
split independently, products reduce on the same cut, and after
padding on each cut one may lift the paired factors separately by
these idempotents. Consequently
$$r_6\le\max(P_2,P_3)\le P_6\le P_2+P_3
\le (\log_2 6)\,4d(N-1)\min(E^d,2^{13d})r_6.$$
For five legs replace the field factor by 3324240.

### EXACT OBSTRUCTION · Different cuts can cost the full sum

For $m\ge1$, $L=2m$, use three legs of length $L$. Over two use
$\lambda(x_{[m]}yz)$ identifying the last two legs with the extension
of degree $L$ and the first $m$ coordinates with the span of its
first $m$ basis elements. Use any nonzero base functional. Over three
swap the first two legs in the same construction over that field.
Each field partition rank is $m$. In the binary component fewer than $m$ slices
on the first leg allow contraction by a vector supported on its first
$m$ coordinates killing those slices but leaving a nonsingular
bilinear form by field multiplication. Thus at least $L$ other
slices are required. Coordinate expansion gives the matching upper
bound $m$. The ternary argument forces the second leg instead.
Length $<2m$ would require $m$ slots on each cut. Hence $P_6=2m$. Each
$r_p=m-\log_p(1+(p^m-1)p^{-L})$ by conditioning on the short input
and counting zero products. Thus $P_6/r_6\to2$ even for components
individually asymptotically tight. A nonfaithful character can miss
a whole component, giving rank zero on a nonzero idempotent product.

**OPEN.** Best uniform ring constant relative to the field optimum.

## 6 · PROVED · Sparse interpolation with charged collisions

On $G=(\mathbb F_5^*)^h$ take a polynomial matrix
$$A(z)=M+\sum_{0\ne a\in\{0,1,2,3\}^h}A_a z^a.$$
Let $R(M,E)$ be minimum rank over five after changing at most $E$
entries. At **each** $z\in G$ suppose $A(z)=S_z+T_z$ with
$\#\operatorname{supp}S_z\le E$ and $\operatorname{rank}T_z\le r$.
Edits may vary. Split $A_a=U_a+V_a$
arbitrarily. For $i=2,4$ sum supports of $U_a$ and ranks of $V_a$
as $B_i,C_i$ respectively over exponents of additive order $i$
modulo four. For integers $j,u\ge0$ put
$L=4^j2^u$, $b=B_2/2^j+B_4/L$, $c=C_2/2^j+C_4/L$. Then
$$R(M,LE+\lfloor2b\rfloor)\le Lr+\lfloor2c\rfloor. \tag{4}$$
If $b+c<1$ both residual charges may be removed.

Choose $j$ independent uniform generators in $G$ and $u$ independent
uniform sign vectors. Average over all products with powers respectively
$0,\ldots,3$ and $0,1$ (multiplicity allowed, $L$ invertible).
By geometric summation only characters trivial on every generator
survive. An odd coordinate in $a$ gives survival probability $1/L$,
since its power permutes the four units and both signs. Even nonzero
$a$ gives $2^{-j}$ by uniform squaring onto signs. Thus expected
surviving support and rank costs are $b,c$. Some choice has both at
most twice their means by summing normalized costs (omit zero means).
Alternatively integer total cost below one gives zero. Subtract these
survivors from the averaged evaluations and use subadditivity.
In particular if every entry uses at most $s$ nonconstant powers,
all with some odd coordinate, an $n$ by $n$ matrix needs at most
$LE+\lfloor2n^2s/L\rfloor$ edits at rank $Lr$ by taking $V=0$.

### PROVED · Composite circuit input to (4)

Fix $S_z$ ($\#\operatorname{supp}S_z\le E$) per $z$ and $0<\gamma\le4/5$.
On uniform binary $x,y$ it suffices to predict
$x^t A(z)y\bmod5$ with probability $\ge1/5+\gamma$ by $x^t S_z y$
plus a $c_0$-bit two-party transcript correction (one side per array),
allowing each leaf a depth-$s$ adaptive quadratic MOD-six residue
tree. At each terminal use any fixed decoder of $l$ binary
polynomials of degree $<D$ in $y$ with arbitrary $x$ dependence,
$D\ge4$ a power of two. Use
$$ r=O(D^2(1+c_0+s+l+\log(1/\gamma))). $$
Indeed expand equality by the five characters. A transcript is a
rectangle by separate message checks. Each residue path expands
at absolute cost one by the geometric filter and $1/6=1/2-1/3$.
A leaf character expands in parity signs at cost $\le2^{l/2}$.
For each nonzero frequency square the correlation of a summand by
averaging inside over $x$ and discarding the $y$ indicator by
mean square. This duplicates $x$ and leaves in $y$ a binary sign
of degree $<D$ and a linear phase up to constants. Each nonzero
coordinate of $(x-x')^tT_z$ gives grid distance at least $1/(15D)$
even with a ternary shift by coprimality. Apply (1), then discard
both $x$ indicators. Among $R$ independent columns, $R$ the rank
of $T_z$, any specified $t$ zeros cost at most $2^{-t}$ by solving
for pivot bits. As in loop 1 the squared bound is
$((1+\cos(\pi/(15D)))/2)^R$. Take roots and sum at most
$2^{c_0}6^s$ paths with the indicated expansion costs to obtain $r$.

**EXACT OBSTRUCTION.** Any fixed scalar-weight rule recovering the constant
term for **every** polynomial on a size-$m$ subgroup (with zero) needs
$\ge m$ points. Group points by equal evaluations on the
subgroup. Orthogonality gives exactly $m$ classes and forces weight
$1/m$ per class. Indeed averaging the subgroup characters divided by
their values at a point gives its class indicator by translation
cancellation. Its uniform mean is $1/m$, so the classes have this
fractional size by the same argument with complex fourth roots.
This recovers full overlap for the full grid and is tight by taking
one representative per class.

**OPEN.** Removing the spectral charges for unrestricted matrix families.
