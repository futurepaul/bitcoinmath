# Seam 48I · Short relations under average error and projected cross-characteristic rank

Stage 1, 17 December 2026. [Exact finite checks](probe_seam48i.py). Logs are binary. The predecessor reports are 47I at `74e6cb8` and 46I at `50579d6`. All six investigations below give their own hypotheses and failure tests.

## Main results

Let $F_m(x,y)=[\sum_{i=1}^m x_i y_i=0\bmod5]$ on two independent uniform bit strings, $N=2m$. The Boolean shares $A,B$ have ordinary ranks $R_2=\operatorname{rank}_2 A$, $R_3=\operatorname{rank}_3 B$. Write $\epsilon=\Pr[A\oplus B\ne F_m]$. In either order $(p,q)=(2,3),(3,2)$, there are absolute constants such that
\[
 R_p+m=\Omega\left(m\min\left\{\frac1\epsilon,
                       \frac{m}{\log^2(2+R_q)}\right\}\right).       \tag{1}
\]
Take $1/0=\infty$. In particular, if both ranks are polynomial, **each** is $\Omega(m^2/\log^2 m)$ at error $O(\log^2 m/m)$, including $N^{-1}$. At $N^{-D}$ for $0<D<1$ the bound is $\Omega_D(N^{1+D})$. Errors can be adversarial, with no rank assumption on their support. These estimates use [Cao–Qi–Wang v1, Theorem 3.1 (5)](https://arxiv.org/pdf/2612.21418v1#page=10), abbreviated CQW. The key steps are to select address tuples that are accurate conditional on **every** projected word, recover a common seed from a large fibre of equal row sums, and evaluate a foreign congruence approximately at square-root degree. Sections 3–4 give the proof. The argument transfers to fixed three-block CP ranks. At zero error the stronger 47I bound with just one logarithm holds.

At **constant uniform error** up to $2/25$, §4.4 proves $R_p=\Omega(m\log m)$ whenever $\log(2+R_q)\le m^{1/16}$. This uses a squared complex correlation on two lists conditioned to have the same row sum. It applies in both field orders and uses CQW as well. In particular, each polynomial rank is $\Omega(N\log N)$ at error $1/100$.

Two exact results clarify the obstruction.

* On equality, a new inequality on **each principal submatrix** forces near-full dimension of low-degree products of one share when the other has small rank. It rejects the three-sector example of 47I §5. Bounding product dimension just by monomial count still gives the quadratic-over-log scale.
* There is a single explicit P target where a binary rank of order $N^2/\log N$ is necessary against polynomial ternary rank and attainable with polynomial ternary rank. In an attaining split the shortest local relations have length $\Theta(N/\log N)$. Even if selected differently on every data row, these relations force a parity of ternary slots with rank $2^{\Omega(N)}$ on one common column restriction. This combines the two previously separate phenomena of 47I §5.3. The two tests are sections of one function. The conclusion concerns this target, not all decompositions of IP5.

For circuits, §5 proves $2^{\Omega(\sqrt N)}$ inner ANDs for the **46** top tables without opposite switching columns, including a singleton MOD6 test or its complement, at uniform error $1/100$. Bottom affine MOD6 tables and AND fan-in are unrestricted. The **18** other tables can implement XOR. For these and an OR of two CRT successes, (1) gives a near-quadratic bound on polynomial native ranks at error $O(1/N)$. Section 6 proves an obstruction to turning this into a size bound by summing individual replacement ranks. No exact bound beyond $N^2/\log N$ for the worst explicit target, near-quadratic constant-error XOR rank bound, or superlinear gate bound covering **all** 64 tables is established here.

## 1. Project both axes, then take products

Consider an exact split of equality. For a set $J$ of $s$ labels, restrict both shares to $J\times J$. Call the characteristic-$p$ share $P$ and the characteristic-$q$ share $Q$. Let $h=\operatorname{rank}_p P$, $g=\operatorname{rank}_q Q$ on this square. Let $H_d$ be the dimension over $q$ of the span of all entrywise products of at most $d$ rows of $Q$, including the all-ones vector. For every integer $d\ge1$,
\[
 \boxed{\displaystyle \sum_{i=0}^{d}\binom{s-H_d}{i}\le p^h},
 \qquad H_d\le\sum_{i=0}^d\binom gi .                              \tag{2}
\]
Binomial coefficients past the top vanish. This applies in the two orders and also after transposition. Arbitrary row and column injections giving an identity restriction work as well.

Choose $H_d$ information coordinates $C$ of the product space, so evaluation there is injective. It stays injective over extensions by minors. If two different subsets $S,T$ of $J\setminus C$ of size at most $d$ have equal sums of $P$ rows modulo $p$, take a primitive $p$-th root $\xi$ over $\overline{\mathbb F}_q$. Consider
\[
 \prod_{i\in S}(1+(\xi-1)Q_i)-\prod_{i\in T}(1+(\xi-1)Q_i).
\]
This belongs to the extended product space. Its support is **exactly** $S\triangle T$. Indeed outside the diagonal the bits of the two shares agree. At a coordinate of the symmetric difference exactly one signed summand changes by $\pm1$ from the zero difference of the two $P$ sums. Diagonal orientation may vary. Thus the vector vanishes on $C$ but is nonzero, impossible. This proves the first inequality by counting distinct sums. For the second, expand in a basis of $g$ actual Boolean rows, whose powers reduce to first powers. Splitting the two products avoids doubling the degree.

For $s=2^n$, if $s-H_d\ge d$ then $s-H_d\le d p^{h/d}$. Thus if $h$ is small relative to $nd$, degree $d$ must already span almost the whole square's coordinate space. In an unrefined bucket of 47I, $P,Q$ in XOR form are all ones and all zeros in some order. Here $H_1=1$ and $h\le1$, so even four labels fail (2). Equivalently both marking matrices before complementation have rank one. Merely restricting the label lists while retaining the full coordinates would miss this example.

**Stress test.** With $g=n^{O(1)}$, taking $d$ a sufficiently small constant times $n/\log n$ gives $H_d\le 2^{n/2}$ and $h=\Omega(n^2/\log n)$. The numerical relaxation replacing $H_d$ by its upper bound capped at $s$ cannot on one large square force more. Set $h=g=\lceil 16 n^2/\log n\rceil$, $d_0=\lceil 2n/\log n\rceil$. For $d\ge d_0$, $\binom g{d_0}\ge(g/d_0)^{d_0}\ge s$ eventually. Below it even $(1+s)^{d_0}\le 2^h$. This is a limitation of the substitution only. No pair realizing those dimensions on every square is asserted.

[Peng–Wu v1, Theorem 1.1](https://hexagonmath.org/pdf/2612.00564v1#page=2) uses disjoint off-diagonal supports and nonzero diagonals. Here the actual one-bit change at each diagonal and equality everywhere else drive the product argument. In the matching-vector formulation the two failure bits after orienting the diagonal must be opposite off it. Packing them by CRT gives $3$ or $4$ modulo six. The additional value $1$ allowed in the canonical set discussed in [Peng–Wu §1](https://hexagonmath.org/pdf/2612.00564v1#page=1) permits simultaneous failures. An upper construction allowing that value need not provide an XOR split. The bounds here are also below the subexponential scales for that larger class.

## 2. Both conversion costs on the same explicit target

Here is an exact example with two column choices. The first forces a long relation at the relevant rank scale. The second makes **all** relations in that length range expensive to evaluate over three. The target itself has an efficient split at that scale, so this argument cannot be a universal obstruction to stronger lower bounds on other functions.

Let $n$ be a large power of two and $t$ the largest power of two at most $n/(64\log n)$. Put $b=\log t$, $H=64t$. Thus $Hb\le n$ and $tb=\Theta(n)$. The row is $(a,u)$ in $K^2$, $K=\mathbb F_{2^n}$ in binary coordinates. Write $\langle\ ,\ \rangle$ for the binary dot product of coordinate vectors. The two column formats, selected by a bit with unused bits ignored, are as follows.

1. For $0\le i<t$ and $v,w\in K$ return
   \[
      \langle a^i,v\rangle\oplus\langle u a^i,w\rangle,\quad a^0=1.
   \]
2. For a short seed $z$ and $n$ bits $y$ return
   \[
      \langle u_{h_z(a)},y_{h_z(a)}\rangle .
   \]
   Here the first $Hb$ bits are split into $H$ blocks of $b$ bits and the remaining bits are ignored.

For the hash, take a binary field $L$ of dimension the smallest power of two at least $\log(nH)$, with $|L|$ polynomial in $n$. Use independent uniform $s,r\in L$ as $z$. Evaluate the degree-below-$n$ polynomial with bit coefficients $a$ at $s$, multiply by $r$, and keep the first $\log H$ coordinates. Distinct inputs collide with probability at most $n/|L|+1/H\le2/H$ by the root bound and uniform multiplication of a nonzero difference by $r$.

These fields have uniform polynomial-time coordinates. Start with $\mathbb F_2$ and a trace-one element $c=1$. Adjoin $x$ with $x^2+x=c$. The equation has no solution in the old field since a square plus itself has absolute trace zero. The two conjugates are $x,x+1$, so $cx$ has relative trace $c$ and absolute trace one. Repeat, using the tower basis. Multiplication by recursive expansion uses a constant number of half-size multiplications per level. This proves the P assertion at input length $N=\Theta(n)$, also with padding between successive sizes.

Take $A$ equal to the first section and zero elsewhere, $B$ equal to the second and zero elsewhere. Then $R_2\le2nt$. For fixed $z$ all rows of the second section come from at most $H2^b$ block and bit-pattern choices, so $R_3\le |L|^2 H2^b=n^{O(1)}$ by concatenation. At fixed $u$, any at most $t$ distinct $A$ rows are independent over two by the first $t$ Vandermonde powers, read through $v$ with $w=0$. A binary subspace of addresses of size $2t$ gives a zero sum. Indeed in its $b+1$ basis bits, $a^i$ is a product of at most $b$ binary-linear field functions by the Frobenius powers, including the empty product for $i=0$. Each monomial omits a bit and sums to zero. Multiplication by fixed $u$ preserves the cancellation.

**Necessity against arbitrary alternative splits.** If $R_2<\log\binom{2^n}{t/2}$, at each $u$ two sums of $A$ rows on different $t/2$-sets of addresses coincide by counting. Their symmetric difference $S_u$ is nonempty of length at most $t$. Some $i<t$ has $c_u=\sum_{a\in S_u}a^i\ne0$ by Vandermonde. One common $i$ works for at least $2^n/t$ rows $u$. The sign of the parity of the selected $B$ rows there equals the character with index $(c_u,uc_u)$ by the common target and binary cancellation. These characters are distinct since division by $c_u$ recovers $u$. They are independent over three by orthogonality on $K^2$ as a binary vector space, of order invertible modulo three. But this sign is a product of at most $t$ matrices $1-2B_{\mathrm{slot}}$, each of rank at most $1+R_3$ after row selection and padding absent slots with zeros. Thus
\[
             2^n/t\le(1+R_3)^t.                                   \tag{3}
\]
For an arbitrary polynomial ceiling $R_3\le n^C$, repeat the argument with $\lfloor\alpha t\rfloor$ in place of $t/2$ for sufficiently small fixed $0<\alpha\le1/2$ and exponent $2\lfloor\alpha t\rfloor$ in (3). The $t$ choices of $i$ stay available. This gives $R_2\ge\log\binom{2^n}{\lfloor\alpha t\rfloor}=\Omega_C(nt)$.

**The cost of the actual relation.** Restrict $u$ to nonzero blocks and zero padding, a set of size $(2^b-1)^H$. For each such $u$ choose *any* binary row relation on the full matrix at fixed $u$, with distinct addresses and length between $t$ and $2t$. Such a choice exists for the displayed split. The following conclusion holds for every split admitting these choices. For a uniformly chosen seed the expected number of addresses having a bucket mate within one list of length $l$ is at most $2l(l-1)/H\le l/16$. With probability at least $7/8$, at least $l/2$ addresses are isolated. Fix one seed good on at least $7/8$ of the rows.

The sign of the selected foreign parity on those rows, by cancellation, is a Walsh character on $y$ indexed by $u$ masked to the buckets of odd occupancy. Each index reveals at least $\lceil t/2\rceil$ nonzero blocks, since singleton buckets survive. Its multiplicity is at most $(2^b-1)^{H-\lceil t/2\rceil}$ even when the relation depends on $u$. Orthogonality gives rank at least $(7/8)(2^b-1)^{\lceil t/2\rceil}=2^{\Omega(n)}$ over three. The parity bit loses at most one rank from its sign. For the displayed split the product upper bound is $2^{O(t\log n)}$. Thus a universal $2^{o(t\log t)}$ exact conversion estimate fails **even for a forced relation on one P target**. The hash section alone would allow the zero binary share, and the Vandermonde section alone would allow the zero ternary share. The common relation must hold across both. This construction does not force the same behavior on a specified target such as plain IP5.

## 3. Select the relation without amplifying a rare error event exponentially

For this section all free vectors are uniform independent in $\mathbb F_5^n$ unless specified. Use rows $(a,u)$ and columns $(z,v,e)$ with scalar $e\in\mathbb F_5$ and target
\[
                   [a\cdot z+u\cdot v+e=0].                        \tag{4}
\]
Let $P,Q$ be the two Boolean shares in order $p,q$. Suppose $1\le d\le n/20$, $R_p\le nd/100$, and error at most $\delta$. We prove a selection lemma. For a common $z$ and a set $U$ of at least $5^{n-d}/4$ values of $u$, there are two ordered lists of $d$ addresses $X,X'$ per $u$ with the following properties.

1. The two sums of $P$ rows are equal over $p$ across **all** columns.
2. $X'z=0$, and $Xz$ has a single 1 with all other symbols in $\{0,2,3\}$. Here a list is the matrix of its address rows.
3. Averaged over uniform $v,e$ with that $u,z$, the **sum** of the $2d$ slot error probabilities is at most
   \[
                  8d\kappa,\qquad \kappa=40\delta+5^{-n/10}.        \tag{5}
   \]

Lists can intersect. The pivot cannot be in the intersection. The small marginal probability of the chosen $z$ is not used as a divisor in (5).

### 3.1. Certify every projected word before taking equal sums

Keep the values of $u$ with error at most $2\delta$, at least half of them. Fix one. Let $f_a(z)$ be the conditional error averaged over $v,e$. At least half of the addresses satisfy $\mathbb E_z f_a(z)\le4\delta$. Exclude zero, leaving a fraction at least $1/3$. We require full row rank of $X$ over five, all rows in that set, and
\[
     \mathbb E[f_{X_i}(z)\mid Xz=\beta]\le\kappa
       \quad(i\le d,\ \beta\in\mathbb F_5^d).                      \tag{6}
\]
There are at least $5^{nd}3^{-d}/2$ such lists for large $n$.

To check this, sample all rows independently without restrictions. Fix one nonzero good row $X_i=a$ and one word $\beta$. Over $z\ne0$ with $a\cdot z=\beta_i$ sum $f_a(z)$ times the indicator of the other $d-1$ equations, calling the result $T$. Its mean is at most $20\delta\,5^{n-d}$. Two indicators are independent for linearly independent $z,z'$ by uniform linear evaluation on the other rows. Each $z$ has at most four nonzero multiples including itself, with joint probability bounded by $5^{-(d-1)}$. Thus $\operatorname{Var}T\le4\cdot5^{n-d}$. On full rank the denominator is $5^{n-d}$ and omitted zero costs at most one in the numerator. Chebyshev gives failure probability at most $16\cdot5^{-n+d+n/5}$ for (6) together with full rank and the good row condition. The total loss for $d5^d$ tests and at most $d5^{d-n}$ probability of dependence is $o(3^{-d})$. This proves the count without conditioning the variance estimate on all the other rows being good.

### 3.2. Restore randomness outside a small space of fixed combinations

Group the surviving lists by their sum of $P$ rows. Since there are at most $p^{R_p}$ sums, one fibre $\mathcal X$ has log-base-five size at least $nd-d\log_5 3-\log_5 2-R_p\log_5 p\ge0.98nd$ for large $n$. The law on the fibre is uniform. Maintain a space $D\subset\mathbb F_5^d$ of coefficient vectors whose combinations $c^\top X$ have been fixed. Initially use the zero space. Whenever some $c\notin D$ has a value of probability greater than $5^{-n/2}$, restrict to that value and add $c$ to the basis. Each step costs at most $n/2$ in log-base-five size. After $k$ steps at most $5^{(d-k)n}$ lists are possible, so $k\le0.04d$. Stop with this restricted fibre, still denoted $\mathcal X$, and $k=\dim D\le d/10$.

Let $B$ be the $k$-row matrix of fixed combinations of the addresses, one per basis vector of $D$. Its rows are independent by full rank of any surviving $X$. Put $Z=\ker B$ and $\mathcal C=D^\perp\subset\mathbb F_5^d$. For uniform $z\in Z$, except on an $o(1)$ fraction of seeds, simultaneously for all $\beta\in\mathcal C$,
\[
        \Pr_{X\in\mathcal X}[Xz=\beta]\ge \tfrac34 5^{k-d}.        \tag{7}
\]
Indeed $Xz$ belongs to $\mathcal C$. For $c\notin D$ and $\omega=\exp(2\pi i/5)$, orthogonality gives
\[
  \mathbb E_{z\in Z}\left|\mathbb E_X\omega^{c^\top Xz}\right|^2
      =\Pr_{X,Y}[c^\top(X-Y)\in\operatorname{rowspan} B]
      \le 5^{k-n/2},
\]
where $X,Y$ are independent in the final fibre, and the bound follows by fixing $Y$ and using the stopping condition. With probability $1-o(1)$ all these absolute biases are at most $5^{-n/8}$ by a union bound of $5^{d+k-n/4}$. Inverting on $\mathbb F_5^d$, the $D$ terms contribute $5^{k-d}$ on $\mathcal C$, and the remainder has absolute value at most $5^{-n/8}$. This proves (7).

The code contains zero and a pivot word $\beta_*$ as in item 2. For completeness take a check matrix with rows a basis of $D$ and columns $b_i$. Starting with $\{0\}$, let $S$ be the subset sums of $2b_j$ so far. If $b_i\in S-S$, writing the difference on the other side gives a word with 1 at $i$ and other entries $0,\pm2$. Otherwise on a line parallel to $b_i$ there are at most two points of $S$ (no adjacent pair on a five-cycle). Union with its translate by $2b_i$ increases one point to two and two to at least three. All $d$ steps cannot fail since $(3/2)^d>5^k$. This is the pivot argument of 47I §1.

### 3.3. Charge the errors on the same fibres

For a list $X$ let $f_X(z)=\sum_i f_{X_i}(z)$. For either $\beta=0,\beta_*$,
\[
 \mathbb E_{z\in Z}\mathbb E_X [Xz=\beta]f_X(z)
                         \le 5^{k-d}d\kappa.                       \tag{8}
\]
For fixed $X$, the entire affine fibre $Xz=\beta$ lies in $Z$ and has relative size $5^{k-d}$ there. Now use (6), which holds for this word even though the word was chosen later. By Markov the sum of the two inner expectations is at most $6\cdot5^{k-d}d\kappa$ on at least $2/3$ of $Z$. Intersect with (7), leaving at least half. Divide by the lower bound $3\cdot5^{k-d}/4$ on both word probabilities and choose a list at most the conditional mean in each word. This gives (5). Each good $u$ now has at least a $5^{-d}/2$ fraction of working $z$ in the **whole** seed space. Averaging over the original $u,z$ gives the claimed common seed and $U$.

A direct appeal to an isolating seed of probability $5^{-O(d)}$ followed by conditioning arbitrary errors would not suffice. Property (6) and the matching normalization in (7)–(8) are both needed here.

## 4. Square-root degree and the arbitrary-error bound

### 4.1. Compress data rows and translate columns

Take $r=n-d-12$, $K_0=5^r$. There is a linear map $L:\mathbb F_5^n\to\mathbb F_5^r$ missing at most a $4\cdot5^{-12}$ fraction of outputs on $U$. For random $L$ and independent uniform output the preimage count in $U$ has mean $|U|/K_0$ and variance at most the mean, since two distinct inputs hit that same random output with probability $K_0^{-2}$. Use Chebyshev and averaging. Pick one $u(w)$ at every present $w$. Missing rows will be charged as errors.

Write $W=w\cdot y$ on the compressed square. For each $j\in\mathbb F_5$ and $\lambda\ne0$ use
\[
             v=\lambda L^\top y+\tau,\qquad
             e=-1-\lambda j-u(w)\cdot\tau.                         \tag{9}
\]
Here $\tau$ is a common uniform vector, later fixed. The substituted inner product plus $e$ is $-1+\lambda(W-j)$. For $W=j$ the target flips just the pivot. When $\lambda(W-j)=2$ all targets vanish. In the first case the difference between the two sums of $Q$ bits is nonzero mod $p$, and in the second it is zero, whenever all selected XORs are correct. Let $D_{\lambda,j}$ test nonzero difference. Thus
\[
                 \prod_{\lambda\ne0}D_{\lambda,j}=[W=j]             \tag{10}
\]
on correct entries. The product has four factors because every other $W$ has one forcing zero. For fixed $w,y$ the column $v$ is uniform over $\tau$, and the possibly dependent choice of $e$ costs a factor at most five by summing over all offsets. By (5) the expected fraction lost to the twenty substitutions is at most $800d\kappa$. Without $\tau$ the smaller column space might lie inside a sparse error set. With fixed $\tau$ each slot has rank at most $5R_q$ on present rows over $q$, by splitting the rows into the five values of $e$. The actual factors for each substitution share the same dictionary of at most $5R_q$ functions of $y$ by using one rank factorization of $Q$.

### 4.2. Evaluate the foreign residue approximately

Complement the second list's bits. The test is $[k-d\ne0\bmod p]$ on their combined weight $k$ with the first list. We use a pointwise probabilistic polynomial of degree $O(\sqrt d)$ over $q$ at a fixed small error. This is the constant-error symmetric-function bound of [Alman–Williams, Theorem 1.2](https://arxiv.org/pdf/1507.05106#page=3). Here is a self-contained version for the finite fields needed here.

Pad the $2d$ bits by zeros to a power of two $M<4d$. At level $i$ the current length is $l=M/2^i$. Estimate the weight by twice the recursively computed weight of a uniform half-sample without replacement. Stop at length one with the exact answer. Give this level failure budget $\eta_i=(10^{-6}/4)(3/4)^i$. For $l\ge2$ let $P_i$ be the least power of $q$ at least $4\sqrt{l/\eta_i}$. Also compute the true current weight modulo $P_i$. Return the nearest integer in $[0,l]$ in that residue class to the doubled estimate, with fixed tie breaking. For the **true** half-weight the doubled estimate is unbiased with variance at most $l$ by nonpositive covariance of samples without replacement. A deviation of at least $P_i/2$ costs at most $\eta_i$. The recursive failure bound holds conditionally on any sampled bits. Summing the budgets gives error at most $10^{-6}$ on every input.

Represent each possible returned integer by its own indicator polynomial. All residue indicators are linear combinations of $\binom{k}{j}$ for $0\le j<P_i$. Indeed the evaluation on $0,\ldots,P_i-1$ is unit triangular and the binomial functions are periodic modulo $q$ with period $P_i$ in this range of $j$, by $(1+X)^{P_i}=1+X^{P_i}$. Each function is an elementary symmetric polynomial on the bits. The decoder sums products of one recursive indicator and one residue indicator. Degrees therefore **add**, and the total is at most
\[
         1+\sum_{i:l\ge2}P_i=O(\sqrt M)\sum_{i\ge0}(2/3)^{i/2}
                             =O(\sqrt d).
\]
Sum the returned indicators for the accepting weights. This proves the needed bound including simultaneous consistency of the indicators.

Using the shared right factors in (9), a degree-$D_0$ polynomial of the slots has rank at most $\binom{5R_q+D_0}{D_0}$, counting all monomials including lower degrees. Coefficients may depend on the row. With $D_0=O(\sqrt d)$ the log rank is $O(\sqrt d\log(2+R_q))$, using the crude ordered count $(1+5R_q)^{D_0}$ if smaller. The product in (10) costs four such factors. Weight the five answers by $\theta^j$ and sum, where $\theta$ is a primitive fifth root in $\overline{\mathbb F}_q$. Set missing rows to zero. Fix $\tau$ and polynomial coins by averaging. This gives an approximation to $\theta^{w\cdot y}$ with error at most
\[
                 4\cdot5^{-12}+800d\kappa+20\cdot10^{-6}
                    < 1/512                                       \tag{11}
\]
when $\delta d\le10^{-9}$ and $n$ is sufficiently large.

The additive group has order $K_0$ invertible in characteristic $q$, exponent five, and these are all its distinct characters by geometric summation. A primitive root exists by separability. [CQW v1, Theorem 3.1 (5), p. 10](https://arxiv.org/pdf/2612.21418v1#page=10) gives more than $2^{-9a^2}K_0^2$ errors at rank at most $2^{a\sqrt{\log K_0}}$ for $\log K_0\ge100$ and $1\le a\le\sqrt{\log K_0}/10$. We use $a=1$ and take this theorem as an input. Thus
\[
                   \sqrt d\log(2+R_q)=\Omega(\sqrt n).              \tag{12}
\]
Take $d=\max(1,\lceil100R_p/n\rceil)$. If $d>n/20$ the near-quadratic claim already follows. If $\delta d>10^{-9}$ we have $n+R_p=\Omega(n/\delta)$. Otherwise use (12). This proves (1) on (4). A literal table of the $2d$ bits in (10) would give only $d\log(2+R_q)=\Omega(\sqrt n)$, or $n^{3/2}/\log n$ in the polynomial regime at sufficiently small error.

At zero error one can instead interpolate the exact test in degree $2d$ and use full character rank on the present rows by orthogonality, yielding $(n+R_p)\log(2+R_q)=\Omega(n^2)$ without CQW. Tuning the CQW parameter alone does not remove the logarithm in (1). For example the general error-$2^{-9a^2}/100$ symmetric-function bound of Alman–Williams costs $O(a\sqrt d)$ degree, cancelling the factor $a$ on the rigidity side even when the other errors fit that budget. This comparison is for those estimates, not a lower bound on the best possible approximation.

### 4.3. Return to uniform bits and fixed parties

Split the $m$ pairs into groups of sixteen, ignoring the surplus for the moment. In a four-by-four grid the left codeword fills the first $x$ rows and the right the first $y$ columns for symbols $0$ through $4$. Their overlap is $xy$. Mark groups where both strings are codewords, independently with probability $25/2^{32}$. With probability $1-o(1)$ there are at least $2n+1$ such groups for a small absolute $n/m>0$ (round $n$ down). Retain the first $2n+1$ and fix all remaining bits. Conditional on these choices the retained symbols are uniform and independent. Require the last retained left symbol to be 1, costing a factor five. Its right symbol supplies the offset $e$ after absorbing the fixed contribution. Some such rectangle has error at most $10\epsilon$ for large $m$. For fixed choices the substitutions act separately on rows and columns, so ranks cannot rise. This proves (1) with changed constants. For later marginal estimates at **constant** error one can instead keep all $2n+1$ pairs with no last-symbol requirement, using their full inner product plus a fixed shift and averaging over the rectangles.

For $[\sum x_i y_i z_i=0\bmod5]$ on three uniform bit strings, fix the third to a word of weight at least $m/3$, then fix all inactive positions of the two others. These choices give some IP5 restriction with at most twice the original error for large $m$, by concentration and averaging. A CP summand becomes a rank-one matrix. This also permits charging different singleton flattenings on the two shares by keeping both specified singleton blocks live, or one extra block if they coincide. For fixed larger numbers of parties the active fraction after fixing the other blocks remains a positive constant. The same argument applies to CP ranks. No statement on a sum of arbitrary NOF intersections follows.

For the $A_5$ identity word take $r:i\mapsto i+1$ and $h:i\mapsto-i$ on five symbols. Both are even, $hrh^{-1}=r^{-1}$, and $r^{x_i}h^{y_i}r^{-x_i}h^{-y_i}=r^{2x_i y_i}$. Concatenate, separating the $x$ and $y$ letters. Replace each letter $w_i$ by $g_{i-1}^{-1}w_i g_i$ with $4m$ independent uniform group elements $g_0,\ldots,g_{4m-1}$ and $g_{4m}=g_0$. This conjugates the product. Given the word and $g_0$, the first $4m-1$ new letters are uniform independent by solving successively for each $g_i$. Thus the density relative to uniform valid letters is at most 60. Fixing coins by averaging gives the bit result with at most 60 times the group error and separate substitutions on the indicated cut.

### 4.4. Constant error by pairing entire lists

There is a second bound, with a different use of row sums. For either order,
\[
 \boxed{\displaystyle \epsilon\le 2/25,\quad
     \log(2+R_q)\le m^{1/16}
     \quad\Longrightarrow\quad R_p=\Omega(m\log m).}               \tag{13}
\]
In particular both polynomial native ranks must be superlinear at error $1/100$. We use the full uniform field grid on $n=\Theta(m)$ coordinates with a fixed shift $e_0$, obtained in §4.3 without imposing a last symbol. Some grid has error $\delta\le1/10$. Write $F(x,y)=[x\cdot y+e_0=0]$ there. The following proof uses the joint entries of the target and the two shares. We write $P,Q$ for the shares of native ranks $R_p,R_q$ in that order, allowing these bounds to be upper bounds after restriction. A comparison of native full-row energy numbers alone would not give the Fourier estimate below.

**A correlation fact on a projected row distribution.** Let $T$ range over a finite row set with a subprobability law $\mu$. Associate $b_T\in\mathbb F_5^n$ with each row, with mass at most $5^{-n/2}$ at every value. Suppose $V(T,y)$ is a bit of rank over $q$ with $\log(2+\operatorname{rank}_q V)\le n^{1/8}$, and $y$ is uniform independent. Then
\[
       \left|\sum_T\mu(T)\mathbb E_y
              (-1)^{V(T,y)}\omega^{b_T\cdot y}\right|
                      =O(n^{-1/8}),\qquad \omega=\exp(2\pi i/5).    \tag{14}
\]
To see this first use a full field grid of dimension $r=\lfloor n/4\rfloor$. On that grid any bit of the stated rank, also with a constant-factor rank increase, has
$\Pr[V=1,w\cdot y'=j]=\Pr[V=1]/5+O(n^{-1/8})$.
Indeed in the translate test of §5.1 below, a range greater than $n^{-1/8}$ separates cyclic translates by at least $n^{-1/8}/4$. Use $\lceil10^7 n^{1/4}\rceil$ trials and tolerance $n^{-1/8}/16$. The five empirical means fail with probability at most $5\cdot256/(4\cdot10^7)<1/512$ by Chebyshev. Use an arbitrary decoder on **all** the trial bits by exact multilinear interpolation, at log rank $O(n^{1/4}n^{1/8})=o(\sqrt r)$. This contradicts CQW. Applying the estimate to a bit and to the constant one gives the correlation bound on the full grid by summing against $\omega^j$.

Choose a linear projection $L:\mathbb F_5^n\to\mathbb F_5^r$. For a uniform random map the expected squared $\ell_2$ difference of the projected masses from the uniform measure of the same total mass is at most $\sum_b\mu(b)^2\le5^{-n/2}$, writing $\mu(b)$ for the mass at $b$. Expand the collision probability, using $5^{-r}$ for distinct $b$. Fix $L$ with $\ell_1$ difference at most $5^{r/2-n/4}$ by Cauchy–Schwarz. Substitute $y=L^\top y'+\tau$ with uniform independent $\tau$, leaving the original column law uniform. For fixed $\tau$ replace the projected masses by uniform ones at this $\ell_1$ cost, retaining the conditional distribution of $T$ at $w=Lb_T$. For missing rows use any dummy sign and phase. Independently select a representative per row from these conditional laws and then average. At fixed choices the sign bit on $w,y'$ is a row and column pullback, with dummy rows chosen constant. Split the row phase $\omega^{b_T\cdot\tau}$ into five masks and apply the full-grid estimate to each mask times the bit and to each mask itself. This proves (14) without dividing by the total mass of $\mu$.

**A lower bound that survives noise.** Take $d=\lfloor(\log n)/100\rfloor$. Draw a list $X$ of $d$ independent uniform rows with replacement. Its label $\sigma(X)$ is the sum of its $P$ rows over $p$. Draw $Y$ independently from the conditional law at that same label. Equivalently sample the label with its actual probability and then two independent lists in its fibre. For $\xi=\exp(2\pi i/p)$ put
\[
       Z(x,y)=\xi^{P(x,y)}(-1)^{Q(x,y)+F(x,y)}.
\]
For $p=2$ this is the sign of the error. For $p=3$ the two correct values $1,-\xi$ have arguments $0,-\pi/3$. Rotating by $\pi/6$ gives both real part $\sqrt3/2$, and errors negate them. Consequently $|\mathbb E Z|\ge(\sqrt3/2)(1-2\delta)$ in both cases. At each column the phases from $P$ cancel between the lists. Therefore for $T=(X,Y)$ and $V$ the parity of all $2d$ selected $Q$ bits,
\[
\begin{aligned}
 \Gamma
 &=\mathbb E_{T,y}(-1)^{V(T,y)}\prod_{x\text{ in }T}(-1)^{F(x,y)}\\
 &=\mathbb E_{y,\sigma}\left|\mathbb E_{X\mid\sigma}
                                  \prod_{x\text{ in }X} Z(x,y)\right|^2\\
 &\ge \mathbb E_y|\mathbb E_x Z(x,y)|^{2d}
 \ge \big((3/4)(1-2\delta)^2\big)^d\ge(12/25)^d.
\end{aligned}                                                     \tag{15}
\]
The first inequality averages over the label before squaring and uses the original independent rows. This avoids requiring even a single list to be error-free. The bit $V$ has rank at most $(1+R_q)^{2d}$ by evaluating the parity truth table on row pullbacks, so (14) applies for large $n$.

**Control the exceptional frequencies.** Let $\pi$ be the law of $T$ and $\pi_0$ the law of $2d$ independent uniform rows. Relative to $\pi_0$ the density equals $1/\Pr[\sigma]$ on pairs having the same label $\sigma$, and zero otherwise. Hence
\[
             \mathbb E_{\pi_0}(d\pi/d\pi_0)^2
                    =\#\{\text{occupied labels}\}\le p^{R_p}.        \tag{16}
\]
For each $\lambda\in\mathbb F_5^{2d}$ put $b_\lambda(T)=\sum_i\lambda_i T_i$. Mark $\lambda$ at $T$ when $b_\lambda(T)$ lies in the set of values of $\pi$-mass greater than $5^{-n/2}$ for that particular linear combination. There are at most $5^{n/2}$ such values per combination. If $k=\lceil d/20\rceil$ independent combinations are marked, one of at most $5^{2dk}$ ordered choices occurs. For each fixed choice under $\pi_0$ the images are independent uniform vectors, so the probability of hitting all the designated sets is at most $5^{-nk/2}$. Cauchy–Schwarz costs the square root of (16) times the square root of this probability. After a union bound the probability under $\pi$ of this bad event is at most
\[
                  5^{2dk}p^{R_p/2}5^{-nk/4}
                     \le 5^{-\Omega(nd)}
                      \quad\text{if } R_p\le nd/100.               \tag{17}
\]
Off it there are at most $5^{k-1}$ marked frequencies at each $T$, including zero.

Expand $(-1)^{[s+e_0=0]}$ on the five-cycle. The coefficient at zero is $3/5$, and the other four have magnitude $2/5$, by subtracting twice a point indicator from one. The product in (15) has coefficients of magnitude at most $(3/5)^{2d}$ and absolute sum $(11/5)^{2d}$. For each frequency use (14) on the subprobability law obtained by deleting the rows where **that** frequency is marked. The marked terms on the good tuples are bounded by their number times the largest coefficient. On the bad tuples charge the entire absolute sum for the marked terms. This yields
\[
 \Gamma\le O(n^{-1/8})(11/5)^{2d}
       +5^{d/20}(3/5)^{2d}+5^{-\Omega(nd)}(11/5)^{2d}
       =o((12/25)^d).                                             \tag{18}
\]
Indeed $(9/25)5^{1/20}<12/25$ and $(121/12)^{1/100}<2^{1/8}$. The contradiction proves (13). No bound on the number of label fibres was applied to the pointwise correlation of a sparse conditional law.

At error $1/100$ the three-block restriction in §4.3 still fits (13), as does the word reduction at error $1/1000$ on uniform group letters. At growing $d$ the factor $(11/5)^{2d}$ against the inverse-polynomial saving in (14) limits this proof to logarithmic list length. The smaller-error selection argument of §3 avoids that expansion.

## 5. What the circuit simulation buys for each top table

Use a list of $s$ distinct conjunctions $E_j$ of arbitrary affine MOD6 tests on bits. A test can accept any subset of the six residues. A binary score and a ternary score are arbitrary affine combinations of this list in their respective fields. A two-by-three Boolean table decodes them. This includes one affine score modulo six by CRT, with any bias and arbitrary repetitions, and separate scores followed by a top table. Charge any bypass as a term. A ternary column predicate has degree at most two in its score. We also consider two pairs of native success bits with output $P_1Q_1\vee P_2Q_2$. There is no bound on how many $E_j$ are active.

### 5.1. A quantitative marginal test

For the IP5 label $W$ on $m$ bit pairs let $H$ be any Boolean predicate of ordinary rank $R$ in **one** of the two fields. For every fixed $\rho>0$ and fixed $D>0$, there is $c_\rho>0$ such that for $\log(2+R)\le c_\rho\sqrt m$ and large enough $m$,
\[
 \left|\Pr[H=1,W=j]-\Pr[H=1]/5\right|
                  \le \rho\Pr[H=1]+m^{-D} \quad\text{for all }j.   \tag{19}
\]
Small constant-size lists of same-field predicates can be combined using multilinear interpolation, reducing the permissible constant. The result compares each prime separately to $W$.

Here are details including the dependence on rare events. First use a uniform field grid as in §4.3 of dimension $l=\Theta(m)$ with $W=x\cdot y+e_0$ and fixed $e_0$. Put $\Delta=\Pr[H=1]$, $\nu_j=\Pr[H=1,W=j]$. If $\Delta\le m^{-D}/2$ there is nothing to prove. If the range of $\nu$ exceeds $\rho\Delta$, the sup distance between any two different cyclic translates exceeds $\rho\Delta/4$, since a nonzero step traverses the cycle. At a fixed input translate both arguments by independent uniform field vectors $a,b$. The change of label is $\sigma=x\cdot b+a\cdot y+a\cdot b$. The bit
$H(x+a,y+b)[\sigma=i]$ has mean $\nu_{W+i}$ and rank at most $5R$ at fixed coins, by splitting the left residue.

Use $M=\lceil B/\Delta\rceil$ independent translations for fixed $B$ sufficiently large depending on $\rho$ (take $0<\rho\le1$). Each count has variance at most $M\Delta$. By Chebyshev, except with probability at most $1280/(B\rho^2)<1/512$, all five counts divided by $M$ are within $\rho\Delta/16$ of their means. Nearest translate recovers $W$, and each count is at most $2(B+1)$. On this fixed integer box compute $\theta^{W-e_0}$ by multivariate interpolation in binomial functions of the counts, as in §4.2. The triangular evaluation matrices have unit diagonal before reduction. Thus the degree is bounded solely in terms of $B$, and log rank is $O_B(\log(2+R)+\log M)$ by expanding the elementary symmetric polynomials. Since $M=O_B(m^D)$, a small enough $c_\rho$ contradicts CQW after fixing coins. This proves the bound on each grid. In the bit reduction, the probability of too few marked groups is exponentially small since for $k$ groups with marking probability $\pi$, the moment of $2^{-\#\mathrm{marked}}$ is $(1-\pi/2)^k$, and $2^{\pi/2}(1-\pi/2)<1$. Retain at most $\pi k/2$ groups. Average the bounds over grids and absorb the tail, giving (19).

### 5.2. The 46 tables, the 18 tables and the two-branch decoder

Columns have types $00,01,10,11$, written in binary row order. There are $4^3-2\cdot3^3+2^3=18$ tables with both $01$ and $10$. Consider first the remaining 46. Orient the binary bit $P$ so all switching columns, if present, output $P$. Let $C$ be the event of a constant-one column and $S$ the event of a switching column. Let $c,s_0,p_0$ be the respective masses of $C,S,P=1$. For each label the possible output-one probabilities under couplings with these marginals lie between
\[
       L=c+\max(0,p_0+s_0-1),\qquad U=c+\min(p_0,s_0).
\]
The width is at most $1/2$. Under (19) the **joint masses** on each label lie between $L/5-O(\rho+m^{-D})$ and $U/5+O(\rho+m^{-D})$ by the union bound and the intersection upper bounds, using (19) also for the constant one. Hence the error is at least
\[
            (1-U+4L)/5-O(\rho+m^{-D})\ge 1/10-O(\rho+m^{-D}).       \tag{20}
\]
The bound $1/10$ is tight for this information alone. Take a uniform label, no constant-one mass, and fair events $P,S$ equal on label zero and opposite otherwise, with a constant-zero column for $S=0$. The resulting AND makes precisely that error. This is a coupling example, with no rank claim. Taking $\rho$ sufficiently small in (20) rules out error at most $1/20$ when all native ranks have small enough log rank relative to $\sqrt m$.

For the 18 other tables put $Q$ equal to the indicator that the column accepts row zero, so the output on switching columns is $P\oplus Q$ with the original row bit. A constant column gives the wrong answer on at least one label. At error $\epsilon$, (19) with $\rho=1/10$ makes its mass at most $10(\epsilon+m^{-D})$. There is at most one such column. Thus XOR error is at most $11\epsilon+10m^{-D}$. For polynomial native ranks, (1) applies to $P,Q$ with this error. The rank of $Q$ is at most the sum of the selected column indicator ranks. At error $1/100$, using $\rho=1/100$ and $D=2$ in (19) gives constant-column mass at most $(1/100+m^{-2})/(1/5-1/100)$. Thus the resulting XOR error is below $2/25$ for large $m$, giving (13) for both relevant bits at polynomial ranks.

For two branches, the event that either fixed family of success bits is $00$ misses the positive label and has mass at most $10(\epsilon+m^{-D})$. Its $11$ event forces error on a fixed negative label unless the other family is $00$, hence has mass at most $110(\epsilon+m^{-D})$ by (19). Off these four events both pairs are singletons and the output equals both $P_1\oplus Q_2$ and $P_2\oplus Q_1$. Each XOR has error at most $241(\epsilon+m^{-D})$. Thus at polynomial ranks each of the four bits has the near-quadratic rank lower bound for $\epsilon=O(\log^2 m/m)$, by taking $D=2$. These reductions use (19) only for predicates native to one field. They require no assumptions about the joint law between fields.

### 5.3. From arbitrary conjunctions to simultaneous replacements

For clarity we give the simulation argument from 47I §6.2 with the rank dependence needed here. At error $0<\eta\le1/2$ on independent fair input bits one $E_j$ has a deterministic one-sided replacement of rank $(1/\eta)^{O(1)}$ in either field on any fixed cut. It has the analogous CP bound on any fixed number of blocks.

Split a test into a table on at most one linear reading over each prime, along with individually read guard bits. Absorb constants and coefficients of its own guards. Put $b=64$. Process types in decreasing number of readings, separating prime sets, then decreasing guard count for a fixed set. The maximum guard counts with two, one and zero readings are $0,2b,3b$ respectively. Remove tautologies and halt on contradictions. There are a constant $J$ of types.

A witness of $h$ tests at a type has disjoint guards and, per prime present, $b$ invertible $h$-column minors on the reading rows. All minor positions are disjoint across primes and copies and avoid all witness guards. With zero readings only guard disjointness is required. Subsets qualify by thinning the minors. The unconditional probability that a fixed witness passes is at most $\exp(-c h)$ for an absolute $c>0$. To see this, each test independently on its guards has probability at least $2^{-3b}$ to forbid some tuple. Condition on these guards and retain the $k$ active tests. With no readings any active test rejects. Otherwise let $M$ be the product of the primes present and $\gamma=\sqrt3/2$. Any point in the joint readings has probability at most
\[
                  M^{-k}\prod_{p\ \mathrm{present}}
                               (1+(p-1)\gamma^b)^k .
\]
Indeed expand by complex characters. A nonzero coefficient at one bit in either prime gives a nontrivial sixth root by coprimality, with averaged modulus at most $\gamma$. On the designated minors for prime $p$, frequency $v$ costs a factor at most $\prod_{j=1}^b\gamma^{\mathrm{wt}(vM_j)}$. Sum over $v$ using Hölder with exponents $b$ and invertibility of each thinned minor $M_j$. Disjoint positions allow multiplication of the bounds. At most $(M-1)^k$ tuples pass, so the base is at most $(5/6)(1+\gamma^{64})(1+2\gamma^{64})<1$. Averaging over guard activations proves the claim.

At type $i$, return zero early if there is a witness of threshold size $h_i$. Otherwise query the guards, readings and minor bits of a maximal smaller witness in at most $C h_i$ queries. Settle those tests. For another test of this type a queried guard reduces its guard count. Otherwise try extending each minor successively by the new row and a fresh column. Subtract the old row combination matching that row on the minor. A nonzero residual coefficient outside queried positions, its own guards and previously chosen fresh columns gives an extension. If all extensions work, maximality fails. At the first failure the reading is determined by queried readings, queried bits, own guards and at most $2b$ additional bits for two readings or $b$ for one. Absorb it and move to a later type. For no readings maximality forces a guard hit. The argument includes an empty initial witness.

Use
\[
        h_i=\left\lceil c^{-1}\left(\ln(J/\eta)
                       +C\ln 6\sum_{j<i}h_j\right)\right\rceil.
\]
There are at most $6^{C\sum_{j<i}h_j}$ nodes at this stage. A missed positive at a node requires its witness to pass even when the path conditions are dropped. A union bound gives error at most $\eta$ and the total depth is $O(\log(1/\eta))$. Every answer predicate splits into at most $6^k$ boxes by the $k$ partial residues for fixed $k$ blocks. Multiply along each accepting path and sum over paths to get the claimed ranks. This proof bounds a union of witness events, potentially **many nodes per term**. A missed positive is contained in an event, and the final output error is contained in the union of the term errors. Equality with a union of $s$ fixed witness-pass events need not hold.

Use $\eta=1/(100(s+1))$ per term for constant total error. Native sums and quadratic column indicators give log ranks $O(\log(2+s))$. An IP5 circuit of uniform error at most $1/100$ now has simulated error at most $1/50$. For any of the 46 tables, (20) therefore forces
\[
                              s=2^{\Omega(\sqrt m)}.                \tag{21}
\]
This covers the usual singleton or complementary singleton MOD6 gate with dense arbitrary bottom tables and unbounded ANDs. For a top gate specified by **any** accepting residue set it leaves the 18 tables. There is no activity cap or locality hypothesis in (21). This gate bound takes the stated CQW theorem as an input. For GIP5 fix a sufficiently heavy third word and inactive inputs as in §4.3. This preserves the gate syntax and still leaves error below $1/20$ after simulation for original error $1/100$.

For the mixed cases take per-term error $1/(m(s+1))$. At polynomial size on exact IP5, the simulated binary score must have rank $\Omega(m^2/\log^2 m)$ by §§4–5.2, and so must the relevant ternary predicate. In particular every such simultaneous replacement giving the prescribed total accuracy and polynomial native ranks obeys
\[
           1+\sum_j\operatorname{rank}_2 \widetilde E_j
                              =\Omega(m^2/\log^2 m).               \tag{22}
\]
For a score using only some terms the sum need only include them. The same estimate holds under $O(1/m)$ original error. With bounded inner fan-in this gives a near-quadratic gate bound even then, since each exact term costs constant rank. With unbounded fan-in the cost per replacement in this simulation may exceed the entire right side. Both switching orientations really can implement XOR by choosing the column as a function of the ternary bit. The same is true of two successes using opposite pairs. Hence (20) does not apply to all top tables.

## 6. A sharp cost for simulating conjunctions one at a time

There are two different issues with using a small exceptional set as though it were a low-rank perturbation.

**Single term.** For $K=2^h$ take $h$ independent parity readings $L(x)$ on the left and $R(y)$ on the right, using disjoint blocks of 32 bits per reading on each side. The labels are independent uniform $h$-bit words. For any offset $c$, let
\[
                         E_c=[L(x)+R(y)=c]
\]
with binary addition. This is one AND of $h$ legal parity tests, expressible by bottom MOD6 tables. The $h$ equations have 64 disjoint identity minors by taking the corresponding position of each block on each side. Their pass probability is $1/K$. If $h$ meets the binary-only threshold, the procedure of §5.3 returns zero on this entire term. This is an actual witness with no guards. The zero replacement misses a permutation matrix on the bucket labels, of rank $K$ in both fields and with no way to delete it by removing fewer than $K$ row and column labels in total.

For any matrix approximating $E_c$ at error $\eta$, even with arbitrary changes, its rank in either field is at least
\[
                                K-\eta K^2.                         \tag{23}
\]
Select one independent uniform representative per left and per right label. The expected number of errors is $\eta K^2$ (or less), and a single entry edit changes rank by at most one. The exact term has rank $K$. Keeping $r$ matched label pairs and zeroing the rest attains error $(K-r)/K^2$ at rank $r$ for $0\le r\le K$. Thus the bound rounded up and truncated at zero is sharp. At $\eta=1/(2K)$ some single terms need rank $\Omega(1/\eta)$. Conversely for plain equality on uniform long strings, the zero answer already has error inverse exponential. If the diagonal must be right, comparison of $h$ prefix bits has false-positive mass at most $2^{-h}$ and rank $2^h$ in both fields. Neither observation addresses the balanced IP5 grid.

**Several terms and several slots.** Use $s\le K$ different offsets. For one-sided Boolean underestimates the missed supports are disjoint, so simultaneous failure $\le\epsilon$ implies $\sum_j\eta_j\le\epsilon$. Summing (23) gives, in either field,
\[
                    \sum_j\operatorname{rank}\widetilde E_j
                       \ge sK-\epsilon K^2.                        \tag{24}
\]
For $K$ a power of two in $[s/(4\epsilon),s/(2\epsilon)]$ and $0<\epsilon\le1/4$ this is $\Omega(s^2/\epsilon)$, with a matching order by using exact terms in this example. The input needs just $64h$ bits and can be padded. One-sidedness is important to the equality between the sum and the union. The statement concerns simultaneous individual replacements. It gives no lower bound of that order on the rank of their *score* or on the best simulation of a final decoder.

One can also insert $h$ address bits by adding them to the label, and choose $t$ different address values and $s$ offsets with all $ts$ sums different, for example by using disjoint bit ranges when $\lceil\log t\rceil+\lceil\log s\rceil\le h$. The 64 minors still work. If the witness is stopped, these $ts$ supports are disjoint on the common data grid. Their union has probability exactly $ts/K$. At most one slot then flips, so signed cancellation cannot remove an error in the **sum** of the compared bits. This example tests the accumulation step alone. The slots need not be the relations selected on a hard target, nor need the output decoder be wrong on their entire union. For arbitrary errors the same disjoint-support example works without requiring a stopping threshold. Thus a generic union estimate cannot be made independent of the number of slots merely from witness-pass structure. In (24) the accuracy and $K$ are chosen for the rank lower bound, independently of the larger threshold that the particular tree might use to stop.

## 7. Verification and scope

Run from the checkout root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_48i_beyond_n2logn_and_approx_cross_char_rank_ac0_6/probe_seam48i.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -O -W error -B rhofloor/sketches/blueprints/seam_48i_beyond_n2logn_and_approx_cross_char_rank_ac0_6/probe_seam48i.py)
~~~

Both listed runs exited zero and their standard outputs agreed byte for byte. The final output was 384 bytes with SHA-256 `5ed749ac0b15457573b78bcc76489a08800600f5ddc7c388228c49a29a08d22e`. The probe uses integer arithmetic, rational probabilities and finite fields. The reported summaries are checked by explicit exceptions in both interpreter modes. The finite models check proof steps, with smaller dimensions than the asymptotic constructions.

* On all 512 three-label equality splits, both matrix directions and degrees 1 and 2, (2) is tight 60 and 4 times in the two field orders. A directed evaluation space changes dimension under transposition. All four tested principal-bucket inequalities fail as intended.
* For a small power-section example, 140 four-address collisions and no two-address collisions occur. Hash occupancy profiles have multiplicities 60 and 80. With row-dependent choices on 81 nonzero-block words, the 15 common hash restrictions have sign ranks from 31 to 49 with sum 577. The short test uses direct multiplication on four-bit addresses rather than the long-input hash's polynomial evaluation stage.
* The frozen-direction example uses 120 full-rank address lists, with all 25 projected words checked for the residual-equation variance calculation. The minimum, maximum and sum of those variances are $24/25,84/25,196/5$. On each field order the $25\times25$ affine decoder checks 3,125 label decisions, all correct. Forgetting the signs produces 0 and 1,600 wrong decisions respectively. Character orthogonality is checked by exact residue counts.
* For the one-level half-sample decoder at length 36 the worst error fractions for periods 16 and 9 are $3339893/324111975$ and $280909/1550775$. These use smaller periods than the proof budget. All 64 top tables, a grid of marginals and the singleton-pair decoding rule are checked. The coupling minimum is $1/10$.
* For the noisy paired-list example the two field orders give 8 and 14 sum classes, 89 and 53 supported ordered pairs of lists, and exact moments $101/125$ and $117/125$. The largest dimension of a span of marked frequencies is 3 in both small examples. The probe checks the squared conditional expectation against the direct parity statistic, the density second moment and the cyclotomic inverse transform.
* The three-label perturbation test finds 8 tight Boolean matrices per field among 512 possibilities. Twelve offset comparisons on 16 labels attain union mass $3/4$.

**Remaining wall.** The average-error argument pays for $2d$ potentially corrupted slots. At fixed error the separate paired-list proof gives $\Omega(N\log N)$, with its list length limited by the absolute sum of the target Fourier coefficients. The product-space inequality needs a bound using more than the number of formal monomials, and the forced-conversion example rules out a uniform exact shortcut based on relation length and polynomial dictionary size alone. For the mixed circuit tables, an improvement must exploit how the errors interact with the chosen relation or the final score, or use another resource. A polynomial rank lower bound, even superquadratic, does not by itself beat an unspecified polynomial simulation cost. No separation for unrestricted $\mathrm{AC}^0[6]$, $\mathrm P/\mathrm{poly}$ or $\mathrm P$ versus $\mathrm{NP}$ follows.
