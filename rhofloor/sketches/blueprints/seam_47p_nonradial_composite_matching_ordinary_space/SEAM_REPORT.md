# Seam 47P · Short additive histories, dense masks and distance-sensitive circuit evaluation

Stage 1, base `eb09d003f27f4c4ce7af54f71755b7420e56284f`. [Exact checks](probe_seam47p.py). All logs are binary. These are arguments for review, with no priority claim. We charge every work bit, including all dirty banks, on a deterministic fixed-alphabet multitape machine with scanned read-only inputs. There is **zero catalytic tape**.

## Findings

Write $B_N=\sqrt{N\log N}$, $u=\log\log s$, $v=\log\log\log s$ for large arguments.

* **Non-radial obstruction.** Even with arbitrary asymmetric encoders, at modulus 6 an additive register with zero tests needs $\Omega(b^2/\log b)$ bits for $2^b$ labels. With only $O(\log^2 b)$ updates from a common start, including the distinguishing suffixes, we still force $\Omega(b\log b)$. The quantitative bound interpolates. It includes every nonzero off-diagonal residue. For modulus $2p$ with **variable** odd prime $p$, even allowing arbitrary off-diagonal residues, a small linear-shift offset decoder forces large packed banks. This gives a space-times-control obstruction uniform in $p$.
* **Dense updates.** A new direction-selection bound handles fully dense Boolean differences with limited nonlinear image dimension, also allowing sparse high-rank parts. A separate sharp bound handles two arbitrary group actions, even noncommuting with each other, driven by additive binary inputs. The full product requires $2^b-1$ mask bits in this latter model.
* **Growing degree.** Even granting free construction of every dictionary, variable-degree full dictionaries with single-exponential storage and nested triangular slice calls still need $\Omega(\log j)$ phase bits for a height-$j$ full product. The sharper unequal-slice bound recovers the entire 46P phase lower curve in this enlarged model.
* **Positive result.** We separate the calls to nearby groups from those to distant ones. This gives $o(B_s)$ space through **$D=o(B_s u)$** when the degree in nearby inputs is bounded, allowing unrestricted dependence on distant inputs, even in every group. With a polynomial degree cap in $j$ the near phase cost is $O(\log\log(j+2))$. There is also a linear-bank option. Theorem 5 gives simultaneous advice-robust prediction bounds, including a depth of order $n\log\log n$ at $n^2/(\log n)^\delta$ gates for the bounded-near-degree row, for each fixed $\delta>0$.

For **all** fan-in-two circuits the guaranteed window remains $D=o(B_s u/v)$. No unrestricted $o(B_T)$ or $o(B_s)$ result follows. In particular a dense map with linearly many independent quadratic coordinates can escape our direction bound. The positive theorem makes a restriction on functions of circuit cuts. It does not restrict the input distribution.

The prior anchors are Seam 46P, *Linear banks for binary formulas and limits on compressed matching vectors*, and Seam 45P, *Single-exponential storage for grouped Boolean levels*. We rederive the ingredients used below. The key external input to the obstruction is the method of [Peng and Wu, §§1–3](https://hexagonmath.org/pdf/2612.00564v1), including their unrestricted mod-6 dimension theorem. The new steps here concern finite reachable histories, their sufficiency to bound the auxiliary rank, packing and the joint decoder tradeoff. The narrower [Saraogi bound](https://arxiv.org/pdf/2608.27859#page=1) counts the diagonal among three residues. Canonical mod 6 already uses four. [Henzinger, Pyne and Ragavan, §§3–5](https://arxiv.org/pdf/2602.14320v3#page=21) motivate the additive interface and offset normalization. We do not assume a matching-vector dimension conjecture.

## 1. Packed matching scores with finite histories

**Theorem 1.** Let $K=2^b$, $b\ge2$. A row $w_i$ is the whole vector of scores against all $K$ candidates, in an additive group. In particular $w_i(j)=\langle u_i,v_j\rangle\bmod m$ is allowed, without restrictions on the dimension or symmetry. For now take $m=2p^e$ for an odd prime $p$. Assume zero precisely on the diagonal. From a common initial state a representation accepts additions of rows and answers whether a specified coordinate of their sum is zero. It suffices that all lists of length at most $L$ are allowed, followed by the negative of any list of the same length as the prefix, and a test. Here the two lists need not be equal. Arbitrary deterministic internal representations are allowed. Count all persistent information used to distinguish histories at a given cut in $W$ bits. A public list length may be supplied separately. In a positive-only interface $mL$ updates suffice by repetition.

For $2\le L\le b^2$, at fixed $m$,
\[
 W=\Omega_m\left(\min\{b\sqrt L,\ b^2/\log b\}\right).                       \tag{1}
\]
With unlimited histories one obtains $\Omega_m(b^2/\log b)$. A direct $d$-residue bank in particular obeys $d\log m\ge\Omega_m(b^2/\log b)$, up to rounding. For $e=1$ let $r$ be the number of distinct nonzero residues modulo $p$ on **even** off-diagonal scores. With unlimited histories, uniformly in $p$,
\[
 W\ge b,\qquad b^2=O\big(W(1+r\log(W+2))\big).                              \tag{2}
\]
If linear-shift offset cancellation in (5) below holds, $r<k$. In particular no such implementation with a fixed stage index at each descent has $W(1+\log k)=o(b\log b)$.

### 1.1. Counting short sums

Different row sums of a fixed length must give distinguishable states. Append the negative of the first list and test a coordinate of disagreement. Thus every projection has at most $2^W$ sums of each length up to $L$. The distinct single rows give $W\ge b$.

In the projection modulo $p^e$, greedily take rows outside the subgroup generated so far, stopping at $d_0$ generators. All their subset sums are distinct, by looking at the last differing index. Thus
\[
 d_0\le L\,2^{W/L},\qquad d_0=O(W+1)\quad\text{for unrestricted histories}.
\]
The first follows from $\binom{d_0}{L}\ge(d_0/L)^L$ when $d_0\ge L$, by multiplying the factor ratios. For the second, even with a free length clock, subsets of the same size give $2^{d_0}/(d_0+1)\le 2^W$ at a maximizing size, implying $d_0=O(W+1)$.

Write the projected matrix as a product through $d_0$ coordinates using these generators. Let $U$ be the indicator of zero modulo $p^e$, viewed over $\mathbb F_p$. Its rank $h$ satisfies
\[
                 \log(h+1)=O_m(\log(d_0+2)).
\]
Indeed, for a dot product lift each factor to $[0,p^e-1]$, let $a$ be the resulting nonnegative integer sum, and use $[X^{p^e-1}](1+X)^{a+p^e-1}$. In characteristic $p$, $(1+X)^{p^e}=1+X^{p^e}$ by the binomial theorem, so this coefficient is exactly the desired indicator. Expand the product over coordinates and the extra fixed factor. At most $p^e-1$ coordinates receive a positive degree. For each, the coefficient as a matrix in the two entries has rank at most $p^e$, by grouping equal left entries. Ranks add under addition and multiply as an upper bound under entrywise products by expanding outer products. This gives the estimate. For $e=1$ we may instead use
\[
              U_{ij}=\prod_{\alpha\in S}(1-w_i(j)/\alpha)
                      \quad\text{over }\mathbb F_p,
\]
where $S$ consists of the $r$ residues above. This matrix has rank at most $(1+d_0)^r$ and retains a nonzero diagonal. In both cases $Z_{ij}=1-(w_i(j)\bmod 2)$ over $\mathbb F_2$ has diagonal one and vanishes wherever $U$ is nonzero off the diagonal.

### 1.2. Collision argument, including the asymmetric case

Here is a self-contained version of the dyadic argument of Peng and Wu. It works whenever $U$ has nonzero diagonal and rank $h$ over one field, and the rows $z_i$ of $Z$ over another field have a nonzero diagonal and disjoint off-diagonal support from $U$. Suppose $z_i$ is an affine additive image of $w_i$. For a power of two $t\le L$, let $E_t$ count ordered equal-sum pairs of $t$-tuples of $z$ rows. We claim
\[
       K^{2t}/2^W\le E_t\le h^{\binom{2t}2}(2t)^{2t}K^t .                  \tag{3}
\]
The first inequality is Cauchy–Schwarz on the multiplicities. For the other, a square matrix on $N$ indices with nonzero diagonal and rank $R$ has at least $N^2/R$ nonzero entries. In a random ordering retain each index coming first in its row support. On retained indices the matrix is upper triangular with nonzero diagonal. Expected size is the sum of reciprocal row weights, at most $R$, and at least $N^2$ divided by total weight.

Start with $2t$ singleton blocks with alternating signs given by repeated splitting of a sign list into a copy and its negative, starting at $(+)$. The order of signs does not matter for the initial count. Maintain an outer list with these recursively defined signs, of blocks of length $a$ with their own signs. Each block has all forward $U$ entries nonzero, and the signed sum of signed block values is zero. Split the outer list into equal halves. This is a pair of half-lists with equal signed sums, since the signs on the second half are reversed. On each equal-sum fibre of half-lists impose the following tests on a pair. Interleave corresponding blocks, alternating the two in order with the first block first. Test every cross pair for a nonzero **forward** $U$ entry. On the diagonal of the fibre the tests all pass by the old order and the loops. Each test matrix has rank at most $h$, also for a transpose. The product of the tests has rank at most $h^{(t/a)a^2}$. The rank inequality therefore keeps at least the reciprocal of that factor of the pairs, summed over fibres.

Give the new blocks the interleaved old signs with those of the second block negated. Their signed values are differences. The outer list is halved, and splitting odd and even positions recovers the pair. This is injective, and the forward condition is preserved. At the end the exponents sum to $\sum_{a=1,2,4,\ldots,t}ta=\binom{2t}2$. In the last block, if any label has nonzero signed multiplicity in the field of $Z$, choose the last occurrence of any such label $i$. All other labels with nonzero multiplicity occur earlier, so their rows vanish at $i$. The zero sum contradicts the nonzero diagonal there. Thus no singleton label occurs, and at most $t$ distinct labels occur. Listing $t$ labels with padding and an index for each position gives the last factor of (3).

In particular for every such $t$,
\[
                 b\le W/t+2t\log h+2\log(2t).                             \tag{4}
\]
This also handles a restricted collection of $t$-tuples of density $\rho$ whose distinct sums are distinguishable, with an extra $2\log(1/\rho)/t$ on the right, by counting just their collisions on the left of (3). A rank bound is still needed, for example from the full set of length-$L$ prefixes or an explicit dot-product dimension. No arbitrary tree is presumed to support all these continuations.

For (1) we may assume $W<b^2$. Then $\log h=O_m(1+W/L+\log b)$. Take $t$ the largest power of two at most $\min\{\sqrt L,c_m b/\log b\}$, with $c_m$ sufficiently small and $b$ large. Terms independent of $W$ on the right of (4) total at most $b/2$, and $t/L\le1/t$. This proves (1). For (2) take $t$ the largest power of two at most $c b/(1+r\log(W+2))$, with small absolute $c$. If this is below one the result already follows from $W\ge b$. Otherwise apply (4), using the unrestricted generator bound. Finite exceptional sizes are absorbed in the constants.

**Two varying factors.** The proof also covers canonical CRT scores for $p^e q^f$ with distinct primes and CRT projections in $\{0,1\}$, using $1-w\bmod q$ for $Z$ and $1-w\bmod p$ for $U$. More generally the other projection need only furnish an affine additive row image with the indicated support promise. Canonical projection on that side and arbitrary scores on the $p^e$ side suffice. In the fully canonical case the rank bound is $1+d_0$ even for varying $p^e,q^f$, so both constants in (1) are absolute. More generally take $m=p n_0$ with $\gcd(p,n_0)=1$, $n_0>1$, and every score modulo $n_0$ either zero or one. Use any prime divisor of $n_0$ for $Z$. Count in $r$ just the distinct nonzero residues modulo $p$ on scores divisible by $n_0$. Equations (2) and (5)'s term conclusion hold unchanged with this replacement, since those scores preserve the entire $n_0$ offset. This includes unrestricted scores when $n_0=2$. No symmetry or radial restriction of a Grolmusz or Efremenko family is used.

There is a uniform finite-history version in the latter setting. Write $r'=1+r$. For $2\le L\le b^2$,
\[
             W=\Omega\left(b\min\left\{\sqrt{L/r'},\, b/(r'\log b)\right\}\right).
\]
Indeed $\log h\le r\log(1+L\,2^{W/L})$. In (4) round down to a dyadic $t$ from the minimum in this display multiplied by a sufficiently small absolute constant. If the result before rounding is below one, use $W\ge b$. Otherwise $r't^2\le L$ absorbs the terms involving $W$ into $O(W/t)$, and the other terms are at most $b/2$ eventually. In particular for $L=b$ and (5), either $k\ge\sqrt b$ or $W=\Omega(b^{5/4})$ for large $b$. This requires signed continuations or their equivalent. Repetition to implement inverses costs a modulus-dependent factor in positive-only histories.

### 1.3. Decoder cost under a changing modulus

Allow an arbitrary finite vector of offsets over $\mathbb Z_{2p}$, one multiplier **vector** $c_i$ per term and arbitrary joint readouts with
\[
    \sum_{i=1}^k f_i(z+c_i a)=0\bmod p\quad\text{for every off-diagonal score }a
    \text{ and all }z,\qquad \sum_i f_i(0)\ne0\bmod p .                     \tag{5}
\]
This includes fixing all other scores at zero in a decoder with arbitrary matrix mixing of score coordinates. Even scores preserve the binary offset, which we set to zero. In the remaining $p$-part we have a sum of translates of functions over $\mathbb F_p$ annihilated at $r$ nonzero scalars, with output normalized at the origin.

Here is a proof of $k>r$ that needs no common direction. Let $T_i$ be translation by the projected $c_i$ on functions of the remaining offsets. The operators commute, and $(T_i-1)^p=0$. In the commutative operator algebra they generate, the ideal $I$ generated by the $T_i-1$ has $I^{k(p-1)+1}=0$ by counting factors. Suppose there are $k$ distinct annihilated exponents $a_1,\ldots,a_k$ in $[1,p-1]$. In a formal variable $X$, reduce their powers $X^{a_j}$ modulo the monic polynomial $\prod_i(X-T_i)$ and write the remainders in the basis $1,X-1,\ldots,(X-1)^{k-1}$. Modulo $I$ the matrix of coefficients is $\binom{a_j}{l}$ for $0\le l<k$. It is invertible since the polynomials $\binom Xl$ have successive degrees $l$ with nonzero leading coefficient and a polynomial of degree below $k$ cannot vanish at $k$ distinct points unless zero. Its determinant lifts to a unit, since a nonzero scalar plus a nilpotent has an inverse by a finite geometric series. By the adjugate formula the remainders span, so $1=\sum_j D_j X^{a_j}$ modulo the monic polynomial for common operator coefficients $D_j$. Evaluate at every $T_i$, apply to $f_i$ on this fibre and sum. This gives $\sum_i f_i=\sum_j D_j\sum_i T_i^{a_j} f_i=0$, contradicting normalization. This strengthens the scalar calculation of 45P. The same proof works in any finite abelian $p$-group of offsets with additive scalar shifts and output modulo $p$, for any exponents distinct modulo $p$, replacing the nilpotence exponent $p$ by the group exponent. At modulus $2p^e$ one may apply it separately to even scores of a fixed $p$-valuation $v<e$ by taking translations by $p^v c_i$ and exponents after division by $p^v$. This bounds the number of distinct initial nonzero digits at that valuation by $k-1$. We do not substitute this digit count for $r$ in (2) when $e>1$.

If $k\ge\sqrt b$, the index and $W\ge b$ suffice. Otherwise (2) forces $W=\Omega(b^{3/2}/\log b)$, first disposing of $W\ge b^2$. Thus even the weaker explicit cost $W+(N/b)(1+\log k)$ is $\Omega(B_N)$, by splitting at $b=N^{1/4}$ and using the geometric mean above it. For fixed mod 6, (1) already gives this conclusion for $L=\lceil\log^2 b\rceil$ up to integer rounding, even charging a single bit per descent. An unrestricted additive bank at that modulus forces $\Omega((N^2/\log N)^{1/3})$ for $W+N/b$ when $b\le N$, by balancing the terms. This statement concerns that implementation, not the minimum over simulations. Large explicit dimensions such as $2^{\Theta(\sqrt{b\log b})}$ already fail by direct charging. No claim that all encoders have this exponential dimension is needed.

## 2. Dense differences and noncommuting updates

**Theorem 2(a).** Work over $\mathbb F_2$. Suppose on all inputs and masks
\[
             F(x)=\sum_{i=1}^k H_i(y+Q_i(x)).                            \tag{6}
\]
On a $b$-dimensional input cube let $F$ be a point indicator, possibly complemented. Allow an arbitrary shared shift, which disappears by reparameterizing $y$. Suppose each pair difference has degree at most $d\ge2$ and its nonlinear coefficient vectors span dimension at most $r$. This counts the **output** span of all coefficients of degree at least two for that pair, in square-free representation. Then
\[
 b\le k-1 + dr\sum_{a=1}^{d-1} a\binom{k-1}a .                            \tag{7}
\]
For $d=2$ the sharper $b\le (k-1)(1+r)$ holds for any $F$ of degree $b$. In this quadratic assertion $r$ can even bound just the rank of the contracted polar map $v\mapsto B_{il}(u,v)$ for each fixed $u$ and pair, where $B_{il}$ is the bilinear part of the second difference of $Q_i+Q_l$. With an affine part only one gets $k>b$.

Here and below a square-free representation is unique because for a function $f$ on a binary cube the coefficient at $S$ is $\sum_{U\subseteq S}f(1_U)$. Summing those coefficients over $S\subseteq V$ counts each $U\ne V$ evenly and recovers $f(1_V)$.

**Proof.** Start the cube at the distinguished point $x_0$. Try to choose independent directions $v_i$, one per term. For any set $S$ of at least two chosen indices require the coefficient of $\prod_{i\in S}z_i$ in $Q_i(x_0+\sum z_l v_l)$ to be identical for all $i\in S$. Only sets of size at most $d$ need checking for differences. If $k-1$ or fewer directions are chosen, take a complement of their span and seek the next direction $v$ there. For a new set with $a$ old directions, compare the new index to each of the $a$ old ones. Each vector condition is at most $r$ scalar polynomials of degree at most $d$ in the coordinates of $v$, by the subset formula, since affine terms cancel. All vanish at zero. If (7) fails, the number of variables exceeds the sum of degrees. The number of simultaneous zeros is even, by summing the product of one plus each equation over the cube. Its degree is below the number of variables, so every monomial misses a variable. Therefore a nonzero solution exists. Old coefficients are unaffected. For quadratics only pairs arise, with linear conditions of rank at most $r$, independent of the base point. We can then use a coset of the completed span on which $F$ has odd parity, because parity on the full cube is its degree-$b$ coefficient.

On the resulting cube, for each nonempty $S$ let the mask $y(z)$ use the coefficient of any $Q_i$ with $i\in S$. The agreements make this consistent. Each term in (6) misses its own axis and has zero parity. The left side has odd parity, a contradiction.

For fixed $d$ and $r=O(b^{1-\eta})$, $0<\eta\le1$, the bound gives $k=\Omega_d(b^{\eta/(d-1)})$ up to the constant in the rank hypothesis. A full stage index costs $\Omega(\log b)$ bits even if **every** pair of input bits interacts in the supplied basis. One can also first restrict to a coordinate set avoiding exceptional sparse interactions and apply (7) there through the point. For instance, if the union of exceptional edge sets has $E$ edges, keep at least $b^2/(b+2E)$ vertices by putting vertices in random order and retaining each earliest in its closed neighbourhood, then applying Cauchy–Schwarz. This applies when each difference is a sum of a bounded-span part and monomials whose pairs are exceptional. A large output rank is a real exception. A bank of $O(b)$ coordinates alone does not imply sublinear $r$.

**Theorem 2(b).** Let $X=\mathbb F_2^b$ and let $A_x,B_x$ be two actions of its additive group by permutations of an arbitrary finite nonempty state set $\Omega$. There is no cross-commutation requirement. Allow singular projections and arbitrary local processing within the readouts. If for every state
\[
                   F(x)=H(A_x\omega)+G(B_x\omega),
\]
then the exact minimum $\log|\Omega|$ is
\[
                    \dim\operatorname{span}\{F(\cdot+h)+F:h\in X\}.         \tag{8}
\]
In particular it is $2^b-1$ for a full product. The result applies to a product of two actions with an endpoint difference as well, by substituting for the state using the first action, an involution.

Indeed write $f_\omega(x)=H(A_x\omega)$ and $T_h f(x)=f(x+h)$. The set of these words is invariant under $T_h$ via $A_h$, and under $f\mapsto T_h(f+F)+F$ via $B_h$. Composing gives addition of each derivative. Every orbit under these additions has size two to the indicated dimension. For equality use the derivative span itself as state set, the two displayed maps as actions and $H(f)=f(0)$, $G(f)=f(0)+F(0)$. The span is translation invariant since translating a derivative gives a sum of two derivatives. The maps are actions by conjugating translations, and substitution verifies the identity. For a point indicator the derivatives pair the distinguished point with every other point, giving an independent family of size $2^b-1$ apart from the zero derivative. If $l$ extra binary linear bits of $x$ are exposed to both readers, restrict to the fibre through the distinguished point, absorbing the base point in each readout. The same argument gives at least $2^{b-l}-1$ bits for $l\le b$.

An XOR oracle for $x$ suffices to implement an action on a separate state with two calls. Apply $A_V$, toggle a dirty argument $V$ by $x$, apply $A_{V+x}$ using its current value and toggle back. Apply this routine again after reading to undo it. This describes the action cost, conditional on local access to the action, and gives no small-space implementation of the exponential state. Conversely (8) allows any state set, even a proper invariant orbit. Multiple interleaved actions and updates with non-additive dependence on $x$ need not satisfy (8).

**Sketch qualification.** An independent check for any fixed list of binary linear sketches of $M$ disjoint $q$-bit lanes, followed by arbitrary processing to output their full products, is that their total binary width is at least $Mq$. A common nonzero kernel vector changes one all-one lane when added to a suitably chosen input. The analogous rank claim for integer-linear maps on Boolean inputs is false. A single integer with weights $1,2,4,\ldots$ can encode a whole lane. Even the one integer sum of its bits decides the full product in $\lceil\log(q+1)\rceil$ bits. Only if all inputs to be distinguished are separated by the required answers or continuations may one count that many states. The short-sum proof uses additive continuations in the **score group**, without a Boolean kernel assumption.

## 3. What growing the lookup degree buys

**Theorem 3.** Consider a partition of $j$ binary levels into positive heights $a_i$, taken bottom first, with $z_i$ levels already covered below slice $i$. A slice translates a full product of $q_i=2^{a_i}$ independent binary inputs by triangular readouts. More precisely, its output increment is
\[
 H_0(Y)+\sum_{l=1}^{k_i} H_l(Y_{<l},Y_l+Q_l(x,Y_{<l})).
\]
Masks are independent and arbitrary. For each fixed prefix, shifts have degree at most $d_i$, the maximum actual degree used in the slice, at most $q_i$. Charge at least one complete table through that degree per row, hence
\[
  C\ge 2^{j-z_i-a_i}\sum_{h=0}^{d_i}\binom{q_i}h.
\]
This includes injective binary encodings of arbitrary dirty tables. Assume the nested pin schedule has at least $\max(2,k_i)$ calls per slice, multiplied across slices to give at most $K$ available call positions, with a full index. This grants a unit cost per shifted readout, ignoring the extra translations actually needed to make a high-degree shift. It also covers the usual separate shift and inverse. For $1\le A\le j$ and fixed $c$,
\[
 C\le 2^{j+cA}\quad\Longrightarrow\quad
       \log K=\Omega_c\big(\log(j+2)(1+\log(j/A))\big).                    \tag{9}
\]
In particular $C=2^{O(j)}$ forces $\Omega(\log j)$ phase bits, and $C=O(2^j)$ forces $\Omega(\log^2 j)$. The bound leaves arbitrary compressed dictionaries open.

**Degree lemma.** Suppose $P(x)+H(y+Q(x))$ has degree at most $T$ in $x$ for each $y$, and $\deg Q\le d$. For $T=0$, $\deg P\le d$. Indeed the differences of $H$ along $Q(x)+Q(0)$ are constant in the base point, namely $P(x)+P(0)$. Telescoping makes these values a linear functional on the span, extendible by basis completion. For $T\ge1$ we have $\deg P\le 2^dT$. Otherwise restrict to a maximum monomial of degree $m>2^dT$ by zeroing outside variables. Split its support into $d+1$ nonempty blocks. For $J$ among subsets of blocks write $x^J$ for the corresponding restriction. The XOR of all $Q(x^J)$ is zero by a missing block. Divide these restrictions into two lists of length $2^d$. On each list first use independent inputs $u_l$ in
\[
            H(y+\textstyle\sum_l Q(u_l))+\sum_l P(u_l).
\]
This has block degree at most $T$ separately in every $u_l$, since fixing the other inputs only changes the offset and a constant. Uniqueness of square-free representation gives total degree at most $2^d T$. Substitute the listed restrictions for $u_l$ without increasing degree. Adding both lists cancels the common $H$ endpoint but leaves the degree-$m$ monomial exactly once. This contradiction proves the lemma. Removing terms in reverse order with every earlier prefix fixed, first with $T=0$ and then allowing the previous error bound, gives $q_i\le d_i 2^{d_i(k_i-1)}$. This is the 45P triangular argument. In particular $a_i\le d_i k_i$.

**Proof of (9).** Put $x=z_i+c' A$ with $c'\ge\max(4,c)$ fixed, $a=a_i$, $d=d_i$. The table bound gives $\log\sum_{h\le d}\binom{2^a}h\le x+a$. If $a\le x^{3/4}$ the increase of $\log^2 x$ on replacing $x$ by $x+a$ is $O(x^{-1/4}\log x)=O(1)$. Otherwise $x<a^{4/3}$. Except for bounded $a$, one must have $d<2^{a/2}$, since just the term at $\lfloor2^{a/2}\rfloor$ would violate the bound by $\binom nh\ge(n/h)^h$. Hence $da/2\le x+a$, and $k_i\ge a^2/(2(x+a))=\Omega(\sqrt a)$. Now the increase is $O(\log a)$ when $a\le x$, but may be $O(\log^2 a)$ if $a$ is much larger than $x$. In that last case the compulsory table of **singles** alone does not force $a=O(x)$. For $d\ge2$ the pair table does force $a\le x+2$, and the increase is again $O(\log a)$.

For $d=1$ the following argument covers even adaptive prefix-dependent shifts. At one removal with affine $Q$, write $H(Q(x))$ as a function of $x$. At zero offset it agrees with $P$ up to degree $T$. Taking any directional difference in $x$ of this restriction is the difference of two offset readouts and hence has degree at most $T$. Thus the restriction has degree at most $T+1$ by differentiating a largest monomial in a coordinate it contains. So does $P$. Iterating gives $q_i\le k_i$ for adaptive shifts too. This pays even $O(\log^2(a+2))$ with $\log k_i\ge a$. This sharper affine removal also works at each individual affine stage interleaved among higher degrees.

In all cases the potential increase is $O(\log\max(2,k_i))$. Summing gives $\log(1+j/(c'A))\log((j+c'A)c'A)$, proving (9). In the proposed equal-height example $a\asymp j/d$ the table really can fit, since $\sum_{h\le d}\binom{2^a}h\le(1+2^a)^d$. But there are $\Theta(d)$ slices. At $d\asymp\log j$ even two calls per slice cost $\Omega(\log j)$ bits, and at $d\asymp j^\alpha$ for fixed $0<\alpha<1$ they cost $\Omega(j^\alpha)$. A single slice of height $j$ cannot use unbounded full degree at this budget. None of this assumes a positive degree-$d$ reduction of a particular strength.

## 4. Spending the expensive phases only on long jumps

**Theorem 4.** Consider a circuit of at most $s$ binary gates, arbitrary Boolean truth tables and fan-out, primary sources at depth zero, gate depth one plus maximum input depth. Include dummy inputs at constants. Group consecutive ranks into $R=\lceil D/j\rceil$ groups of $j$ levels, $1\le j=O(\log(s+2))$. Fix integer $1\le g\le s+1$. At each gate unfold within its group to obtain at most $q=2^j$ pins. Fix primary inputs to their actual values and identify equal earlier gates in this row. Call pins from strictly earlier groups at distance **less** than $g$ near and the other earlier pins far. Regard earlier outputs as formal independent bits. Require that the row function has degree at most $t$ in the near variables for every fixing of the far ones, $0\le t\le q$. This is a semantic cut condition, with no requirement that the degree bound be attained. For a worst-case space claim impose it on every input.

Use either line below, with $\lambda(t)=\lceil\log(t+2)\rceil$. $C$ bounds ordinary bank and local space per output up to constants, $a$ and $f$ bound the bits for a near descent and the **extra** bits for a far descent, respectively.
\[
\begin{array}{c|ccc}
 & C & a & f\\ \hline
 \text{quadratic tables}&(j+1)4^j&\lceil\log(1+\lambda(t))\rceil&\lambda(j)\\
 \text{packed interpolation}&2^j&\lambda(t)&j+1
\end{array}
\]
With read-only indexed access in $P$ bits, $1\le M\le s$, the deterministic work bound is
\[
 O\left(P+\operatorname{polylog}(s+2)+MC+
 R\left[a+f/g+\log\left(2+\frac{s}{MR}\right)\right]\right).              \tag{10}
\]
Omit the path charge at $R=0$. More precisely, before bounding by $R(a+f/g)$ one can use the maximum path sum of the near charges at visited batches plus $f$ per far edge, with a separate $t$ for each batch. The path sum uses all visited batches, including those exiting on a far edge.

### 4.1. Binary row service by quadratic shifts

We give the details since the cost per phase and the direction of masking matter. A pin service XORs the entire batch of true inputs into one requested argument array, restoring all else. A row has up to $q$ inputs padded with zeros. For any degree cap $T\le q$ we implement the simultaneous translation of the row values into separate target bits, with $O(\log(T+2))$ pin services and $O(\log(T+2))$ local output additions, allowing local black-box access to the row functions. This is the one-sided method of [Ragavan, §7.3](https://hexagonmath.org/pdf/2612.01006v2#page=73) with the 45P implementation.

Write $\mu(x)$ for all monomials through degree two, including one. For a function $p$ of positive cap $m$ we construct a readout $H_p$ such that for every $Y$,
\[
          \deg(p(x)+H_p(Y+\mu(x)))\le m-\max(1,\lfloor m/8\rfloor).         \tag{11}
\]
By linearity handle a product of $m$ variables $\lambda$. Shorter monomials use their variables followed by ones, and pull back entries of the actual table to the corresponding monomials, including constants. Duplicated masks are legal since the identity holds for every mask. Below eight multiply the shifted singles. Only the choice of all true terms contributes degree $m$ before substitution.

Otherwise put $h=\lfloor m/8\rfloor$. For every centre $A\ni1$ of size at most $h$ write $O=[m]\setminus A$, $w=|O|\ge7h$. Use binary $w$ by $|A|$ matrices $B(v)$ affine in $v\in\mathbb F_2^h$, with odd rows, all rows at zero selecting slot one, and $|B(v)z|\ge h$ for $v,z\ne0$ (Hamming weight). For a singleton centre use ones. Otherwise encode $v$ and $z'=(z_l+z_1)_{l\in A\setminus\{1\}}$ as coefficient lists of polynomials in increasing order. With a seed $\sigma$ of $w+2h$ bits take row $i$ numbered from zero to give
\[
        (B(v)z)_i=z_1+\sum_{l=0}^{2h-2}\sigma_{i+l}[X^l](v(X)z'(X)).
\]
On the all-one word this gives ones. For $v\ne0$ and nonconstant $z$ the product has nonzero leading coefficient. The row forms in a random seed are independent by increasing last position, so the output is uniform. Weight below $h$ has probability at most $4^{h-1}(5/8)^w$ by weighting each word by $4^{-\mathrm{weight}}$. At most $4^h$ pairs are tested and $16(5/8)^7<1$. Exhaustive search and row recovery by unit vectors take $O(m)$ scratch.

For a table $T'$ use
\[
     H_A(T')=\sum_{v\ne0}\prod_{i\in O}
                    \left(\sum_{l\in A} B(v)_{il} T'_{\{i,l\}}\right).
\]
After shifting choose mask terms in rows $U\subseteq O$. For $|U|\ge h$ the product misses $U$ in the true variables. Otherwise the true factors multiply to $\lambda_{[m]\setminus U}$, writing subscripts for products. They require every used outside bit equal to one and $B(v)(\lambda_A+\mathbf 1)$ supported on $U$, forcing all centre bits to one. The converse uses odd rows. The mask factors have degree below $h$ in $v$, so summing over nonzero $v$ gives the evaluation at zero by parity on the full cube. This yields $\prod_{i\in U}Y_{\{i,1\}}$. Sum the centre readouts for all $A=\{1\}\cup V$ with $V\subseteq W\subseteq[m]\setminus\{1\}$ and $|W|<h$. For fixed small $U$ avoiding 1, the admissible $V$ for each $W$ number $2^{|W\setminus U|}$. Surviving $W\subseteq U$ contribute $2^{|U|}$ copies. This leaves only the empty $U$ at high degree and proves (11).

Allocate a fresh dirty table per step of this degree descent to zero. Define $p_0=p$ and $p_l=p_{l-1}+H_{p_{l-1}}(Y_l+\mu(x))$ using the original table each time. Shift it, XOR that readout into the output, and undo the shift. At the end XOR $p_{\rm last}(0)$. These additions telescope. A shift uses two dirty arguments $V,W$ and four successive pin services on $V,W,V,W$. Before each toggle add $V_iW_l$ to every pair $i<l$, singles from $V$ on the first two corners only and the constant on the first only. The mixed difference is $x_ix_l$, both arguments return unchanged, and all rows are processed together. The degree shrinks by a constant fraction above 15 and strictly otherwise, so there are $O(\log(T+2))$ steps, with no shifts for cap zero.

Each local output function can be evaluated by recursively recovering a coefficient from its subset formula, enumerating the previous monomials up to their cap at each trial point, fetching one coefficient at a time, then evaluating its two contributions by (11). At level zero run the supplied row evaluator. A frame needs $O(q)$ local bits for sets, indices and parities, with seed search reused after return, for $O(q(j+1))$ transient bits plus access. There is no external pin service in this local coefficient computation. The simultaneous tables and arguments use $O((j+1)4^j)$ bits per row.

### 4.2. Alternative linear banks

Here is the interpolation service, also used for general labels below. Binary fields of dimension a power of two can be built starting from $\mathbb F_2$ by adjoining a root of $X^2+X+c$. A missing value $c$ of $z^2+z$ exists since this additive map has kernel of size two. The quadratic is irreducible, so division and the Euclidean algorithm give a field. Find $c$ and inverses by scans. Store the tower constants in less than the final dimension $e$ bits. Sequential subproducts and quadratic reduction take $O(e)$ scratch by summing the geometrically decreasing sizes.

For $1\le T\le q$ chunk the $q$ binary positions into digits of $w=\lceil\log(T+2)\rceil$ bits with zero padding. Use the first power-of-two field dimension $e\ge w$ with $2^e>E+1$, $E=T(2^w-1)$, so $e=O(w)$. Embed digits by zero extension. Each bit within a digit is a polynomial of degree at most $2^w-1$ on the digit alphabet by the Lagrange basis $\prod_{v\ne u}(X-v)/(u-v)$ at each alphabet point $u$. Substitute these polynomials in the square-free expansion using only monomials through degree $T$. This field polynomial has total degree at most $E$. Coefficients on demand by subset enumeration and evaluation use $O(q)$ scratch beyond row access. A digit bank has $O(q)$ bits. Pin translations into this bank use the underlying single bit positions of the embedding.

For $E+1$ distinct nonzero field points $z$, scale the dirty digit bank by $z$, translate by the true argument $x$, evaluate at $x+z\eta$ where $\eta$ was its initial mask, multiply by $\prod_{y\ne z}(-y)/(z-y)$ over the chosen points and project to the bit of the embedded output. XOR this into the target. Repeat the argument toggle and undo scaling. The line polynomial has degree at most $E$, so interpolation at zero and additivity of projection prove the result. This uses $O((T+2)^2)$ calls and local output additions. With cap zero just evaluate at zero. The same argument for constant arity $a_0$ and arbitrary $b$-bit labels uses $w=\lceil\log(b+2)\rceil$ and $E=a_0\lceil b/w\rceil(2^w-1)$, interpolating each output digit over the product of input digit alphabets directly by products of the basis functions. Use total defaults on invalid or padded codes and project and embed after each weighted evaluation, clearing padding from the increment. Enumerate digit tuples with $O_{a_0}(b)$ bits plus local access. Interchanging $a_0+1$ arbitrary banks between parent and children works inductively since every toggle preserves all nontargets. The parent bank receives no other changes when the call finishes. Each suspension holds a point index of $O_{a_0}(\log(b+2))$ bits and constant child, direction and role flags. Regenerate points and weights on return. Thus a path-recoverable tree of height $H$ costs
\[
                     O_{a_0}(P'+b+H\log(b+2))                              \tag{12}
\]
including navigation and local evaluation scratch $P'$. An argument may be an XOR of separately supplied earlier contributions if requests decrease in a common order of length $H$, by accumulating them before reading and again to undo. Unary index gaps then take $O(H)$ total.

### 4.3. Two calls to the row construction at different distances

Obtain ranks by testing path lengths from sources up to $s$. Recursively split a prescribed length in half and enumerate all middle gates, using equality at zero and adjacency at one. The logarithmic depth and logarithmic indices use $O(\log^2(s+2))$ bits plus access. Within each group order by index, batch all gates into groups of at most $M$, and pad missing outputs by zero. Every gate is a site even when also used within an unfolding. Following paths of length at most $j$ and rescanning earlier occurrences suffices to give one slot per distinct earlier input in each row. Provide two padded vectors of $q$ positions per row for near and far, denoted $N,F$. Write $p(N,F)$ for the local function. Determine the least batch near cap if desired by coefficient tests enumerating near subsets and far assignments. Duplication across rows causes no problem.

First use the row service in $N$, with $F$ formal. The important observation is that **each local output addition**, including the final constant in the near variables, is a function of $F$ alone once the currently visible near masks are fixed. Instead of making that addition directly, invoke a second row service in $F$ with cap $q$, **once for that vector addition**. Its local function on a trial far vector evaluates the indicated near readout by the local routine, with the trial vector substituted and the current near tables readable. It never invokes the near pin service in this computation. In particular no coefficient or elementary operation within a readout causes a descent. Earlier near tables have their original values and the current one is shifted as required. The two services have disjoint arrays inside the batch. The far service restores every near array, including any partially updated view, before the next step. For interpolation the current scaled and translated near bank serves the same role. Thus for any true $F$ these are precisely the output additions proved above. This separates a product of call counts on far edges from a single factor on near edges.

A pin service in either class adds the contributions of earlier batches in canonical order. Two raw $M$-bit banks are shared globally. For an earlier batch with vector $X$, let $U$ be the raw bank other than the current raw destination. For the binary routing map $L$ add $L(U)$ into the requested argument array, recursively toggle $U$ by $X$, add $L(U)$ again and repeat the recursive toggle. This adds exactly $L(X)$, including in the embedded interpolation layout. Primary bits are already in the local function. The pin service itself always returns with both raw banks restored. By induction on group number the earlier call preserves every bit outside its raw target, so it may reuse **both** entire arrays of row-service banks, regardless of the caller's current masks. At the top take a zero raw destination and read the indicated output. Primary outputs are immediate.

For quadratic tables there are $O(\log(t+2))$ near pin service calls and $O(\log(t+2)\log(q+2))$ far calls per contributing source, including the constant factors for raw toggles. For interpolation replace the factors by $O((t+2)^2)$ and $O((q+2)^2)$. Store the near phase on both types of descents, adding the far phase only for a far call. A phase specifies a step, direction and corner or interpolation point, plus constant flags and the raw toggle. The far child identifier and phase determine the interrupted near addition. All phases can be regenerated by loops, with no saved row indices, temporary coefficients or physical addresses. A root scan of the suspended descriptors recovers roles and lengths. On return keep the completed child's identifier until the next contributing batch is found. Recompute any input-dependent caps by local tests. Use unary decreasing group gaps from $R+1$ and a batch index at each visited group $i$ of $s_i$ sites costing at most $O(\log(2+s_i/M))$. The sum is bounded by concavity by $O(R\log(2+s/(MR)))$. Each far edge spends at least $g$ of the total gap budget. The local routines at two nested services add their scratch, including trial vectors, absorbed by $O(MC)$ plus access and polylogarithmic indices. This proves (10).

### 4.4. Scope of the improvement

Take $M=\lceil\sqrt{s/C}\rceil$ for $C\le s$. Using $\log(2+x)\le1+x$ leaves $O(\sqrt{sC}+R(a+f/g))$ plus access and polylogs. In the first line take $j=\max(1,\lfloor u/4\rfloor)$ and $g=\lceil\log(j+2)\rceil$. Here $\sqrt{sC}=O(\sqrt{s}(\log s)^{1/4}\sqrt u)=o(B_s)$. The remaining charge is $O((1+D/u)\log(2+\log(t+2)))$. Thus bounded $t$ suffices through $D=o(B_s u)$. So does the linear-bank line with bounded $t$, $g=j+1$, $j=\max(1,\lfloor3u/4\rfloor)$. At $t\le j^{O(1)}$ the first line gives the window $D=o(B_s u/\log(v+2))$. At $t=q$ we recover the general $o(B_s u/v)$ window. With low near degree the same computation works when a few high-degree batches occur, provided the maximum path sum in Theorem 4 stays within budget.

For a concrete separation of the **parameters**, at arbitrarily many successive groups after a warm-up, form a height-$j$ tree with the same previous-group value at one pin of each of its $2^{j-1}$ bottom gates, and a distinct far value at each other pin, using AND throughout. The shared previous value has rank exactly the preceding boundary, so every bottom gate has rank one above it. At every internal site the near degree is at most one, while the entire root product has degree $1+2^{j-1}$ after identifying duplicates. Far values may be primary-fed gates of rank one reused across groups, starting these trees only after group $g$ with a projection chain for warm-up. Independent chains and terminal collection can be varied in the size budget. This witnesses compatibility of large local degrees and short-jump paths. It gives no lower bound against other evaluators. For $g\ge2$, replacing all the far leaves by distinct outputs of the previous group can violate the bounded-degree promise. The unrestricted ceiling of the numerical charge persists. At $D_*=\lceil B_s u/v\rceil$, $j\le2u$ and $t=q$, $\log(j+2)/j$ decreasing gives $\Omega(B_s)$ phase charge. For $j>2u$ and $MC<B_s$, $C\ge2^j$ gives $s/(MR)\ge s2^j j/(2B_sD_*)=\Omega(2^{j/2})$, hence $\Omega(D_*)$ from addressing alone. This is a limit on the estimate (10).

## 5. One linear-space language

**Theorem 5.** Fix rational $c\ge1$, rational $0<\epsilon<1/2$ and integer $p_0\ge1$. Put $l=\lceil\log(n+2)\rceil$ and $h=\lfloor n/l\rfloor$. One deterministic ordinary $O(n)$-space language $F$ has, for every fixed valid predictor below, at all sufficiently large $n$, simultaneously for the indicated public parameters and all advice of length at most $\lfloor cn\rfloor$,
\[
         \left|\Pr[G(x)=F(x)]-\tfrac12\right|\le 2^{-(1/2-\epsilon)n}.        \tag{13}
\]
The input is uniform. Allow an OR over $n$ read-only guesses and averaging over $n$ independent fair coins, with promises on every branch. Descriptions and certificates of structure are polynomial in length, given by fixed deterministic polylog-space indexed generators on length, public parameters, advice, guesses and coins. Primary pins can also use any of these data and the input. Fixed exponents and machine constants are part of the description.

* For either line of Theorem 4 take integers $n\le S\le n^e$ for any fixed integer $e\ge1$, $C\le n$, $1\le g\le S+1$, $0\le t\le2^j$. Put
\[
 J=a+\lceil f/g\rceil,\qquad J'=J+\lceil\log(2+SCJ/n^2)\rceil,\qquad
 D_0=\min(S,\lfloor nj/J'\rfloor).
\]
Allow $S$ binary gates of depth $D_0$ under the near promise. This includes unrestricted binary gates by $t=2^j$. More generally one can replace the depth and degree caps by $R\le n$, maximum phase sum in Theorem 4 at most $n$, and $R\lceil\log(2+SC/(nR))\rceil\le n$ for nonzero $R$. These are separate sufficient rows.
* The same language can also use all binary caps in 46P. For clarity, let $1\le A\le j_0$, $C_0=(A+1)2^{j_0+A}\le n$, $J_0=\lambda(j_0)(1+\lceil\log\lceil j_0/A\rceil\rceil)$. At size $n\le S\le n^e$ allow depth $\min(S,\lfloor nj_0/(J_0+\lceil\log(2+SC_0J_0/n^2)\rceil)\rfloor)$. Also allow $S=\lfloor n^2/2^{j_0+A}\rfloor$, depth $\lfloor nj_0/J_0\rfloor$ when $j_0+A+2\lceil\log(l+1)\rceil\le l$.
* Allow up to $p_0$ nested partitions into at most $h$ consecutive topological children at each level. Each child uses at most $n$ distinct outputs from its earlier siblings within the same parent. Terminal pieces obey the binary row internally, with incoming pins as sources, for every assignment. A topological list and partitions are supplied.
* Allow $\lfloor n^2/l\rfloor$ gates of unrestricted depth with unbounded AND, OR, XOR, unary NOT and binary Boolean gates.
* Allow deterministic fixed multitape machine $M$ with clock $\lfloor n^2/(A^2 l)\rfloor$ and output zero on timeout for each fixed integer $A\ge A_M$.
* Allow any polynomial size with supplied topological order and at most $n$ live gate values, also with unweighted threshold gates. Alternatively allow up to $n^e$ gates and pins per gate at depth $\lfloor n/(el)\rfloor$ for a fixed $e$, or polynomial-size binary formulas at arbitrary depth. Another row allows binary circuits with at most $n^e$ gates and a supplied path decomposition of at most $n^e$ bags of width at most $\lfloor n/(el)\rfloor$ for the graph making each gate and its gate parents a clique.

**Budgets.** Use $M=\lceil n/C\rceil$. Then $MC\le2n$. In the first row pad the analysis up to $\lceil\lfloor nj/J'\rfloor/j\rceil=\Theta(n/J')$ groups, since $J'=O_e(\log n)$ and $j\le\log n$. The address ratio at this count is $O((SCJ/n^2)J'/J)$, with logarithmic charge $O(J')$ with absolute constant. The function $R\log(2+x/R)$ increases with $R$ by differentiation. Equation (10) thus costs $O(n)$ with absolute leading constant beyond the fixed access overhead, which is eventually $o(n)$. Ceiling logs use integer comparisons after shifting. For $S=\lfloor n^2/\lceil l^\delta\rceil\rfloor$ with fixed positive rational $\delta$, $j=\max(1,\lfloor(\delta/3)\log l\rfloor)$, the quadratic line has $C=O_\delta((1+\log l)l^{2\delta/3})$ and $SCJ/n^2=o(1)$. For bounded $t$ and $g=\lambda(j)$ this gives depth of order $n\log\log n$, compared with order $n\log\log n/\log\log\log n$ at full $t$. At any fixed $t\ge1$ a binary tree of the prescribed size and depth filled with affine XOR gates has near degree at most one everywhere. Here $D_0\gg\log S$ eventually in the example. Such a tree exists when $D_0\le S\le2^{D_0}-1$ by reserving a deepest spine and filling open positions in increasing depth. Counts can be saturated at $S+1$, so indices are recoverable with polylogarithmic scratch.

For the inherited caps use the quadratic line at $j=\max(1,\lfloor j_0/3\rfloor)$, $g=1$, $t=2^j$. Then $C=O(2^{j_0})$ by exponential domination of $j_0+1$, $j=\Theta(j_0)$ and $J=O(J_0)$. In the first inherited case $C=O(n)$ and $J'$ is at most a constant times the indicated denominator, so the same budget with a constant factor in group count applies. In the second, $2^{j_0+A}\le 2(n+2)/(l+1)^2$ and $SCJ/n^2=O(J_0)$ give $C=O(n)$ and $J'=O(J_0)$. These estimates are uniform in the public parameters. The selection includes the two extra row codes.

For a nested piece supply the at most $n$ requested earlier outputs in canonical order. Each earlier sibling contributes just its requested positions with zeros elsewhere, so use the XOR version of (12) at height at most $h+1$ and width $n$. A dummy final request extracts one desired output. Recover requests from the next caller and sibling list. With the argument supplied a local function computes the requested outputs one by one inside that sibling, by the binary routine or another partition. Ancestor external inputs remain readable. No outer calls occur within the local computation. Each level adds $O(n+h\log(n+2))$ with boundedly many levels.

For unbounded gates topologically block into lists of at most $n$ gates, using ranks and indices. A partial label for block $i$ combines primary inputs and completed blocks through $r<i$, starting with neutral elements and incorporating one block at a time from its completed values and the preceding partial. Use two separate pin positions for binary gates and pass through the argument of a NOT. At the end resolve internal wires in topological order. Completed blocks have height at most $2i$ and partials through $r$ at most $2r+1$ by induction. Labels and local work are $O(n)$, navigation uses path replay and scans. Equation (12) gives $O(n)$.

For the clock row, write $T=\lfloor n^2/(A^2l)\rfloor$, $b_0=\lfloor n/A\rfloor$. Divide time into $\lceil T/b_0\rceil$ intervals of at most $b_0$ steps and every tape into blocks of $b_0$ cells, including read-only tapes. Pad halts by stationary steps. Enumerate proposed changes of starting block in $\{-1,0,1\}$ at every interval boundary for each head from known starts. A proposal costs $O_M(\lceil T/b_0\rceil)$ bits. For each interval use the triple of blocks about each proposed start. A correctly placed head stays in this triple during the interval. Return the final triples, positions, state and a failure flag. Request control from the preceding interval and each block from the most recent earlier triple on that tape containing it, or the initial data. Scan the proposal to find requests. Propagate control failure, check starting blocks, simulate locally and return untouched cells unchanged, with defaults for invalid encodings. A consistent prefix gives the true records by induction. The first discrepancy reaches the final output by the control chain. Some proposal succeeds and all successful ones give the true result. Arity is fixed per machine and height at most $\lceil T/b_0\rceil$ up to initial leaves. Width and local work are $O_M(b_0+\log(T+2))$. Equation (12) costs $O_M(n/A)+O_M(\operatorname{polylog}n)$ with leading constant independent of fixed $A$ using scanned codes and packed simulation. A sufficiently large $A_M$ fits a common linear cap. This yields an eventual worst-case $\Omega_M(n^2/\log n)$ time exclusion for correct advised deciders, without excluding all constant multiples.

For liveness, regenerate the outputs needed after each prefix by wire scans, including final output use. Two $n$-bit vectors for successive cuts plus counters suffice, also for thresholds by counting. For bounded depth retain gate and pin indices, a counter and phase in $O(e l)$ bits per level. For formulas compute subtree sizes by tracing unique parents by scans, evaluate the larger subtree first and keep a parent and result when descending into the smaller. Only logarithmically many such records coexist by halving. The next operation can be recovered at any return from the completed gate and its parent, identifying primary occurrences by the parent and pin. For a path decomposition every constraint fits in a bag since pairwise intersecting intervals share the largest left endpoint. Assign it to the first such bag, including an output-one test. Find satisfying bag assignments agreeing on successive intersections by bisecting the list, enumerating the two assignments adjacent to the split and checking both halves with prescribed endpoints. Enumerate the outer endpoints too, and require identical endpoints and the assigned constraints at a singleton. Contiguous occurrences glue the assignments to exactly a consistent evaluation by acyclicity. Each of $O(e l)$ frames holds a constant number of bag assignments and $O(e l)$ counter bits. This is $O(n)$ with absolute leading constant for every fixed $e$ eventually.

**Selection.** At length $n$ enumerate descriptions including row codes of length at most $n$, advice of length at most $\lfloor cn\rfloor$, fixed coin strings and the bounded list of public parameters with $O(l^2)$ bits each. This gives at most $2^{(c+4)n}$ predictors eventually. Inside each, enumerate guesses and OR results. Cap indexed accesses at $n$ configuration bits, including heads and counters, and $2^{n+1}$ steps, with indexed lengths bounded by $2^{l^2}$. This suffices eventually for every fixed valid generator by nonrepetition on halting runs. Use a fixed universal interpreter with $K_0n$ work bits and $2^{K_1 n}$ steps for sufficiently large absolute constants depending on the fixed language parameters. Default to zero on failure or overflow. The step cap follows by counting configurations before including the timer, with read-only positions included and the timer itself taking linear space. Valid runs eventually fit by the budgets above. No restoration is required after abort.

Fix an integer $k$ with $2k\epsilon>c+4$. Pad inputs to distinct elements of the binary field of first power-of-two dimension at least $n$ from §4.2. Use one binary coordinate of the evaluation of a polynomial with $2k$ independent uniform field coefficients and degree below $2k$. Any at most $2k$ evaluations are jointly uniform by interpolation and equal fibres of a surjective linear map. For fixed predictor $G$, let $Z=\sum_x(-1)^{F(x)+G(x)}$ for a random candidate. In the $2k$-th moment tuples containing a singleton vanish, and the rest use at most $k$ inputs. Thus
\[
 \mathbb E Z^{2k}\le (2k)^{2k}2^{kn},\qquad
 \Pr(|Z|>2^{\lceil(1/2+\epsilon)n\rceil})\le (2k)^{2k}2^{-2k\epsilon n}.
\]
The union bound is below one eventually. Enumerate coefficient lists and take the first passing all tests, using fresh enumerated inputs and signed counters, with default zero if none. This choice depends only on the length. Coefficients, arithmetic, counters and simulations fit $O(n)$ space. Divide by $2^{n+1}$ to obtain (13), including rounding. Averaging over coins preserves the bound. The constant $c$ is fixed in advance, since the selected coefficient list itself has linear length with a different constant.

## 6. Boundary and reproduction

A whole-label translator using $O(bA(b))$ ordinary storage **including scratch** and $O(H(b))$ bits per suspended block would need choices with
\[
             bA(b)+(N/b)H(b)=o(\sqrt{N\log N}).
\]
Multiplying the charges requires $A(b)H(b)=o(\log N)$. This product condition alone need not balance the two terms. For example linear storage with $O(\log\log(b+4))$ control suffices at $b=\Theta(\sqrt{N\log\log(N+4)})$. The fixed-modulus histories of Theorem 1 already charge too much with constant control, and (5) obstructs trading a growing odd prime for fewer phases. A bivariate sparse decoder cannot circumvent a packing bound that precedes decoding. Restricted continuations outside the short-sum hypothesis, additional independent CRT factors, high-rank dense nonlinear differences, and products of more general state permutations remain possible routes. In (10) an unrestricted nearby cut still needs the full degree cap in the worst case. An arbitrary block label in (12) has no such near-degree promise. A general improvement for the clocks of Theorem 5 would require another argument.

Run from the checkout root.

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -W error -B rhofloor/sketches/blueprints/seam_47p_nonradial_composite_matching_ordinary_space/probe_seam47p.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -O -W error -B rhofloor/sketches/blueprints/seam_47p_nonradial_composite_matching_ordinary_space/probe_seam47p.py)
```

Both runs exited zero with empty standard error and byte-identical 502-byte standard output. SHA-256 was `0b6a3777a32c6f485234e6bc711a8e7514151b6a9fb42db001af6819f016e7b7`.

```text
large centre coefficients 1584
quadratic sensitive inputs, walks, calls 4096 1072 8579
packed sensitive inputs, walks, calls 3584 0 13219
ordered collision counts and short suffix pairs [8, 6, 152, 40, 10, 121472, 2200, 116, 18] 7115
scalar systems, joint systems, strict storage contradictions 675 245 4
two-action evaluations and noncommuting cases 138804 101504
dense pair range and cubic cube size 297 334 16
dictionary cases, rounded budgets and passing seeds 5049 108 240
47P exact checks passed
```

The two-lane fixture uses the ordered batch interface with two near and two far slots per row and their actual cap two, omitting unused padding. Both types of service use the same physical banks recursively. Bit planes run all 64 assignments of the six lower leaf bits. The middle vector on $a,b,c,d$ is $(p,\neg p\lor a)$ with $p=ab+cd$ over the binary field. The root reads the OR of the pair XOR the product of the two bypass bits and has a second output distinguishing members of the pair. On **every recursive middle call** the pair is nonzero, and replacing it by zero flips the first root output on every assignment. Both root outcomes occur. The recursive fixture covers every lower slot tuple and all twelve possible upper tuples given the nonzero condition. A separate upper service run supplies independent leaf bits in place of the middle, testing all sixteen upper tuples including the four excluded by that condition. The all-zero near pair is never counted as a recursive middle success.

Snapshots check all banks after each call, each pin service, each far addition and each complete four-corner shift, including the pair entry. The two-bit input dimension in these small services uses the simple below-eight step. Separate full cubes on 8 and 16 variables exercise the larger centre construction. The probe also checks ordered collisions at each merge for an asymmetric mod-6 example, short-sum tests over 6 and 18, simultaneous-offset linear systems including nonparallel directions and prime powers, two actions for every Boolean function through three variables, dense quadratic and cubic restrictions, integer schedule arithmetic and a strict finite moment bound. Counters, snapshots, cached truth vectors and direct expected-value calculations are test instrumentation. Only the proofs supply the asymptotic guarantees.
