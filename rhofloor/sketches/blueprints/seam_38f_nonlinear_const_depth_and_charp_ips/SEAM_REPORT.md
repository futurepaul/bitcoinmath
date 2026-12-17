# Seam 38F · Nonlinear IPS over fixed fields through the Boolean correction

Stage 1 on base `8e930a5776e0155a9e57bab58bb0bee205bf45de`. [Exact probe](probe_seam38f.py). The results below are proposed theorems. I make no claim of priority.

## 1. Result and boundary

There is an explicit family of two polynomial equations, with the Boolean axioms, over **every field including the prime field of two elements**. The equations have polynomial-size constant-depth formulas. Over every field of characteristic different from two there is also a **single-equation** version. For fixed product-depth $\Delta\ge1$, Theorem A gives both families the size bound
\[
     s\ \ge\ n^{\Omega_\Delta((\log n)^{1/(4^\Delta-1)})}.             \tag{1}
\]
Here $n$ counts input variables, $s$ counts wires and gates, and the model includes arbitrary nonlinear use of the main axiom placeholders. The proof never takes their linear coefficients. There is a restriction on one part of the **Boolean correction**, specified next. Section 5 gives a rank tradeoff for *all* certificates and a more permissive sufficient condition for (1).

Use input variables $X$ in $d$ blocks and $d$ additional variables $t=(t_1,\ldots,t_d)$, where $d=\Theta(\log n)$. Write $B(v)=v^2-v$ coordinatewise. For main equations $f=0$ an IPS certificate is any polynomial satisfying the formal identities
\[
  C(X,t,0,0,0)=0,\qquad C(X,t,f,B(X),B(t))=1.
\]
The last three arguments are lists $y,w,z$. Set
\[
       S(X,t,z)=C(X,t,0,0,z),\qquad
       K(X,t)=1-S(X,t,B(t)),\qquad T=\prod_i t_i.                    \tag{2}
\]
The first zero in $S$ sets **all** main placeholders to zero. No restriction is placed on the terms killed by this specialization.

**Theorem A.** Fix $\Delta$ and put $\alpha=1/(4^\Delta-1)$. For any $r=o(d^\alpha)$, (1) holds for both families if every monomial of $S$ has at most $r$ distinct variables of exponent at least two. One can take, for example, $r=\lfloor d^{\alpha/2}\rfloor$. The repeated variables can differ in every monomial, with arbitrary exponents. This is a condition on the computed polynomial, after cancellation. There is no syntactic multilinearity condition on any gate. In particular ordinary depth-three $\Sigma\Pi\Sigma$ certificates in this fragment have $\Delta=1$ and require $n^{\Omega((\log n)^{1/3})}$ size. A sufficiently small constant times $d^\alpha$ works as well.

In particular, the certificate may be nonlinear in *every* placeholder and non-multilinear in every input variable. It can even have terms of arbitrarily high individual degrees in all variables at once outside $S$. Theorem A concerns a restricted fragment. It does **not** cover all polynomials of individual degree two. Section 6 constructs polynomial-size constant-depth refutations when the restriction is removed. The constructions both certify the scope of the theorem and rule out using these instances for unrestricted bounded-depth IPS.

The difference from the one-equation reciprocal argument in Seam 37F is essential here. In the two-equation construction both main inputs are identically **one** on the Boolean cube. The functional IPS test is solved by a single placeholder. Off the cube the common factor of the two inputs depends on *two* bits. The dependence on both bits is visible in the third and higher powers of the pivot variables in (2). It survives over $\mathbb F_2$.

## 2. The bit tests

Take consecutive Fibonacci numbers $a,b$, starting with $(2,3)$ and replacing $(a,b)$ by $(b,a+b)$. Set $d=a+b$, $N=2^{ab}$. Partition the same $ab$ bit positions into $b$ consecutive intervals of length $a$ on the left and $a$ consecutive intervals of length $b$ on the right. Each interval is one block of $X$, with one variable per local binary string. Thus
\[
        n=b2^a+a2^b+d,\qquad \log_2 n=b+O(\log b).
\]
This is an explicit infinite sequence. To index by all sufficiently large input counts one can take the last fitting pair, pad with unused Boolean variables and fix those variables and their placeholders to zero. Consecutive logarithms differ by a bounded factor.

Number the right intervals from zero. A right interval together with the left intervals it meets is a star. A star passes if exactly one variable in each of its blocks is one and the chosen strings agree on all overlaps with its center. Its indicator is an explicit multilinear polynomial. Sum over consistent choices, and for each block multiply the chosen variable by $1-x$ for every other variable of the block. The indicators are disjoint on the cube. There are at most three neighbors of a center, so even enumerating all choices takes at most $2^{4b}$ terms per star.

Let $A$ be the product of the even stars and $D$ the product of the odd stars. Each left interval meets at most two consecutive right intervals. Within each color the stars are disjoint. Hence $A,D$ are individually multilinear, Boolean-valued, polynomial-size constant-depth formulas. They can share left variables *between* colors.

For a polynomial or function $H(X)$ define its $N$ by $N$ matrix $M(H)$ as follows. Index a row by a complete left string and a column by a complete right string. In each block these specify a distinguished variable. For $J\subseteq[d]$ let $v_J$ turn on exactly the distinguished variables of blocks in $J$. Set
\[
        M(H)_{\sigma,\tau}
          =\sum_{J\subseteq[d]}(-1)^{d-|J|}H(v_J).                    \tag{3}
\]
Thus the matrix records sums of coefficients of monomials whose support is *exactly* the distinguished variables, irrespective of exponents. This follows by inclusion-exclusion on the blocks. It also works in characteristic two. For any scalar table $\phi$ on two bits,
\[
    M(\phi(A,D))=\delta I_N,\qquad
    \delta=\phi(1,1)-\phi(1,0)-\phi(0,1)+\phi(0,0).                  \tag{4}
\]
Indeed constant terms and either color alone miss a right block. The product $AD$ vanishes on every proper selection. On the full selection it tests equality of the two bit strings. Expanding the two-bit table on $1,A,D,AD$ proves (4).

## 3. Forcing by a common factor

For a polynomial $V(t)$ put
\[
       L_j(V)=\sum_{\nu_i\ge j\ \forall i}[t^\nu]V .
\]
In particular $L_0(V)=V(\mathbf1)$ and $L_1(V)$ is the alternating sum over all Boolean $t$. These maps also act coefficientwise with $X$ left formal. For $i\ge0$,
\[
                L_j(T^i V)=L_{\max(0,j-i)}(V).                      \tag{5}
\]
We will use the following elementary fact. If $P(T)$ has degree $k$ in $T$ with nonzero leading coefficient and $P(T)Q(t)$ has no monomial divisible by $T^h$, $h\ge k$, then $Q$ has no monomial divisible by $T^{h-k}$. Otherwise take one of largest total degree among the latter monomials. Its shift by the leading term cannot cancel, since a lower shift would need an even larger monomial in the same region. This is a polynomial argument, including when the characteristic divides $k$.

### 3.1 Two equations over any field

Use the polynomials
\[
       U=1+(T^2-T),\qquad V=1+(T^2-T)T,\qquad
       W=1+(T^2-T)(T+1).
\]
All equal one at $0,1$. They are pairwise coprime over every field. The pair differences are, up to sign, $(T^2-T)$ times $1,T$ or $1-T$, with roots only at $0,1$. Use the table
\[
             (P_{ij})_{i,j=0,1}=
                 \begin{pmatrix}V&V\\ U&W\end{pmatrix}.
\]
The bits select the row and column products in the two equations
\[
 \begin{split}
       f_1&=(1-A)V^2+A U W,\\
       f_2&=(1-D)V U+D V W .                                        \tag{6}
 \end{split}
\]
Both equations are understood with right-hand side zero. Both left-hand sides equal one on the cube. Each has individual degrees at most one in $X$ and at most six in each $t_i$. The input uses small formulas even though its full expansion need not be sparse.

Fix Boolean $X$ with $A=i,D=j$, keeping all $t$ **formal**. By subtracting the two specializations of $C$ in (2) and the refutation identity, $K$ belongs to $(f_1,f_2)$ after this fixing. In detail, every term of the difference has at least one main placeholder before substitution. Both inputs have factor $P_{ij}$, hence
\[
                   K=P_{ij}Q,\qquad Q|_{\{0,1\}^d}=1.              \tag{7}
\]
The latter assertion uses $C(X,t,0,0,0)=0$ and $P_{ij}=1$ on the pivot cube. The other row and column factors $P_{i,1-j}$ and $P_{1-i,j}$ are coprime. They occupy opposite corners and are always distinct, including in row zero where the row product has a repeated factor. Thus the common factor is exact, and Bézout coefficients in the single indeterminate $T$ realize it.

Suppose $K$ at this $X$ has no monomial divisible by $T^4$. Since $\deg P_{ij}\in\{2,3\}$ the elementary fact above gives $L_2(Q)=L_3(Q)=0$. Also $L_0(Q)=1$ and $L_1(Q)=0$. By (5),
\[
       L_3(K)=[T^3]P_{ij}=\phi(i,j),\qquad
                (\phi(i,j))=\begin{pmatrix}1&1\\0&1\end{pmatrix}.     \tag{8}
\]
Its mixed difference is one. Without the support assumption the *exact* error in (8) is
\[
          E(X)=[T]P_{ij}\cdot L_2(Q)+L_3(Q).                         \tag{9}
\]
Here and below the quotient is taken separately at each Boolean assignment. No circuit complexity bound for division is being assumed.

### 3.2 One equation in characteristic different from two

Set $g=1+A,\ h=1+D$ and
\[
               f=g+(h-2g)T+gT^2.                                    \tag{10}
\]
At Boolean $t$ the value is $g$ or $h$, both in $\{1,2\}$. At fixed Boolean $X$ the leading coefficient is always nonzero. The same subtraction gives $K=fQ$, with $Q=1/g$ on the pivot cube except at all ones where it equals $1/h$. Therefore $L_1(Q)=1/h-1/g$. Now
\[
 \begin{split}
     L_3(K)&=g/h-1+E(X),\\
     E(X)&=(h-2g)L_2(Q)+gL_3(Q).                                     \tag{11}
 \end{split}
\]
Again $T^4$-free $K$ implies zero error. The mixed difference of the main term is $-1/2$, nonzero also in characteristic three. No extension field is needed for the instances.

### 3.3 A multilinear input variant

In characteristic zero or $p\ge5$ set $g=1+A$, $h=3+D$, except take $h=3+2D$ in characteristic seven. Take the **multilinear** input
\[
                         f=(1-T)g+Th.                                \tag{12}
\]
Here $h-g\ne0$ at every Boolean $X$. Use $L_2(K)$ in place of $L_3(K)$. The main term is $(h-g)(1/h-1/g)$ and the error is $gL_2(Q)$, zero if $K$ has no multiple of $T^3$ in its support. The mixed difference is
\[
        (h_1-h_0)\left(\frac12+\frac1{h_0h_1}\right)
\]
where $h_i=h(D=i)$. This is $7/12$ with the ordinary choice. The change in characteristic seven makes it nonzero. All three constructions have polynomial-size constant-depth inputs. For (12) the sufficient monomial restriction of Theorem A counts $t_i,z_i$ **together** as a single group, repeated when their total exponent is at least two. Indeed a product $t_i z_i$ alone already supplies a cubic after substitution.

## 4. An any-field circuit rank bound with repeated variables

For a polynomial $H(X)$ let $M_{\le r}(H)$ count in (3) only monomials with at most $r$ of their distinguished variables raised to power at least two. Let $M_{>r}=M-M_{\le r}$. All terms missing a block or using two different variables from one block are immaterial. Exponents are unbounded.

**Lemma.** Suppose $H=L_j(K)$ with $j=2$ or $3$ and $C$ has product-depth $\Delta\ge1$ and size $s$. There are constants $c_\Delta,C_\Delta>0$ such that for $0\le r\le d/2$ and all sufficiently large parameters,
\[
 \frac{\operatorname{rank} M_{\le r}(H)}{N}
   \ \le\
  (s+2)^{C_\Delta}
  2^{C_\Delta d\log_2(d+1)+br-c_\Delta b d^{1/(4^\Delta-1)}} .        \tag{13}
\]
Negative exponents of two in rank estimates denote ordinary real bounds. The arithmetic of the circuits and matrices is in the given field. Here product-depth counts multiplication gates on a path. Linear combinations, including scalar weights, are free for depth. Unbounded fan-in counts every input wire with multiplicity.

### 4.1 Extracting only small prescribed exponents

Every operation $L_j$ is a product over the $t_i$ of evaluation at one minus the sum of coefficient extractions at $0,\ldots,j-1$ in that variable. For a prescribed exceptional set $R$ of at most $r$ blocks, freeze a choice of one distinguished label per exceptional block and zero out all others there. Use the same operation with $j=2$ on the remaining variable of each such block. On the other blocks take the ordinary set-multilinear projection, keeping degree one in each of them. This counts exactly the terms with repeated set $R$ for these labels.

The simultaneous coefficient extractions in the first two steps cost only $2^{O(d)}(s+2)^{O(\Delta)}$ evaluations, even if the exceptional variables have very high degrees. Expand the evaluation-minus-coefficients operators. Each term prescribes exponents $e_i\le2$ on a subset of variables, with the other fixed coordinates already evaluated. Scale the prescribed variables by a single scalar and extract total degree $\sum e_i$ in them by univariate interpolation. A degree bound is $2(s+2)^\Delta$ by the wire convention and (2). On this homogeneous piece take the tensor product of linear functionals on grids of size $e_i+1$ extracting degree $e_i$ from univariates of degree at most $e_i$. A wrong monomial with the same total degree is too small in at least one coordinate and dies there. This uses at most $3^{2d}$ grid points per term. All evaluations of $t$ specialize $B(t)$ to constants. Thus the remaining circuits have product-depth at most $\Delta$. One may interpolate over an infinite extension, since rank of the resulting base-field matrix is unchanged by extension, by minors.

### 4.2 Projecting the remaining blocks

Here is the any-field conversion used in the proof, following Forbes (CCC 2024). For each gate keep projections onto every subset of the remaining blocks, of degree one per selected block and zero elsewhere. Constants and linear combinations are immediate. For a product of $m$ children, partition the requested block set into nonempty parts according to which child contributes them. Assign these parts injectively to children. The other children supply constants.

All children with zero constant have to receive a part. Assign them first, enumerating at most $d^d$ possibilities, or return zero if there are too many. For the others factor out all their constants and divide their projections by the corresponding nonzero constants. If $u_{ij}$ is the resulting projection for remaining part $i$ at child $j$, the sum over injections is
\[
  \sum_{\pi}\prod_{B\in\pi}
       (-1)^{|B|-1}(|B|-1)!
       \left(\sum_j\prod_{i\in B}u_{ij}\right),                      \tag{14}
\]
over partitions of the remaining parts. For each map, its coefficient is the product over its fibers of the sum of permutation signs on that fiber, by grouping permutations by cycles. A fiber of size at least two gives zero by a transposition. Thus the identity holds integrally, with no division by factorials. Every multiplication combines disjoint block sets. The two partitions, frozen assignments and subset bookkeeping cost $2^{O(d\log(d+1))}\operatorname{poly}(s)$ gates and wires by sharing projections. Each original product adds at most two product layers, including multiplying in the assigned zero-constant children at the outer product. The result is a set-multilinear circuit of product-depth at most $2\Delta$.

### 4.3 The imbalance estimate

Normalize a coefficient matrix on $u$ left and $v$ right blocks by dividing its rank by $2^{(au+bv)/2}$. The normalized rank is at most $2^{-|au-bv|/2}$, is subadditive for a fixed set of blocks and multiplies for disjoint products by the Kronecker rule. For $1\le k=u+v\le b/2$,
\[
                            |au-bv|\ge b/(4k).                       \tag{15}
\]
Indeed $\rho=(\sqrt5-1)/2$ has conjugate of absolute value less than two. Taking the nonzero integer norm gives $|u\rho-v|\ge1/(2k)$. The Fibonacci identity $|a^2+ab-b^2|=1$ gives $|a/b-\rho|\le1/b^2$ by factoring the quadratic. Subtraction proves (15).

For fixed product-depth $\ell\ge1$ a set-multilinear circuit of size $s'$ on $k\ge1$ blocks therefore has normalized rank at most
\[
             (s'+1)^\ell\,2^{-c_\ell b k^{\beta_\ell}},
                   \qquad \beta_\ell=1/(2^\ell-1),                  \tag{16}
\]
for some $c_\ell>0$. To prove this, flatten the top linear operations into a linear combination of at most $s'$ product gates or single variables. At depth one each product has singleton factors, giving the claim since $a>b/2$. Discard scalar factors. At the next depth let $\beta=\beta_{\ell-1}$ and $R=k^{1/(2+\beta)}$. A product with a child on at least $R$ blocks gets the previous bound on that child and normalized rank at most one on all others. Otherwise every child has size $k_i<R\le b/2$ for large $b$, since $k\le d<2b$. By (15) the loss in the exponent is at least
\[
              \frac b8 \sum_i 1/k_i \ \ge\ \frac{bk}{8R^2}.
\]
Both cases give exponent proportional to $bk^{\beta/(2+\beta)}$. This is the next $\beta_\ell$. Singleton outputs obey the estimate directly. The linear combination costs the last factor $s'+1$. This induction needs no independence between different gates.

Finally, a choice of frozen labels gives a submatrix embedded by zero padding into the full matrix. Its normalization denominator on the remaining blocks is at most $N$. Sum ranks over at most $2^d2^{br}$ choices of sets and labels, over the evaluations in §4.1, and apply (16) with $k\ge d-r$ and $\ell=2\Delta$. This proves (13).

## 5. The tradeoff and the restricted lower bound

**Theorem B.** Fix $\Delta\ge 1$ and take sufficiently large parameters. For *every* IPS certificate of product-depth at most $\Delta$ let $H=L_j(K)$, with $j=3$ for (6),(10) and $j=2$ for (12), and use the corresponding error function $E$ from §3. For $0\le r\le d/2$,
\[
 \begin{split}
 N\ \le\ &\operatorname{rank} M(E)
             +\operatorname{rank} M_{>r}(H)\\
          &+N(s+2)^{C_\Delta}
              2^{C_\Delta d\log_2(d+1)+br-c_\Delta b d^\alpha}.
 \end{split}                                                        \tag{17}
\]
In particular for polynomial size and $r=o(d^\alpha)$ at least one of the first two matrices has rank at least $(1-o(1))N/2$.

Indeed (4) and §3 give $M(H)-M(E)=\delta I_N$ with $\delta\ne0$. Split $M(H)$ according to the repeated variables and apply (13). If the first two ranks sum to at most $2N/3$, taking logarithms proves (1), since $d\log(d+1)=o(bd^\alpha)$ for every fixed $\Delta$. This allows even dense repeated terms and high pivot powers when the two error ranks are small. A simpler sufficient condition is that the relevant forbidden pivot support be absent at the $v_J$ of (3), and only the terms of $H$ selecting exactly one variable per block have at most $r$ repetitions. No other monomials of $H$ are tested.

To deduce Theorem A, a term $t_i^{e_i}z_i^{f_i}$ can supply exponent at most $e_i+2f_i$ after substitution. With $e_i,f_i\le1$ this is at most three. To contribute a multiple of $T^4$ requires a repetition for **every** $i$, impossible for $r<d$. The grouped convention for (12) gives the analogous exclusion of $T^3$. The operations on $t,z$ cannot introduce any repeated $X$ variable. Both ranks on the first line of (17) therefore vanish. This also proves the stated small-constant relaxation of $r$ by absorbing $br$ into $c_\Delta bd^\alpha$.

In particular the expression being lower bounded is an actual slice of a formal refutation. One can add arbitrarily many products of main placeholders, or arbitrary powers of individual $w_i$, without making the slice larger. These operations alone cannot defeat (1) while retaining both formal identities.

## 6. Attacks, repairs and existence of proofs

### Loop 1. Collapse the reciprocal

On a fixed $\mathbb F_p$ an affine form $f$ nonzero everywhere on the cube has $f^{p-1}=1$ there. The certificate $y^{p-1}$ has a Boolean repair of polynomial size at fixed $p$. Expand the degree-$p-1$ residual $1-f^{p-1}$ and reduce each variable by $x^2-x$. The multilinear remainder vanishes by uniqueness on the cube. Over $\mathbb F_2$ itself a nonconstant affine form always has a Boolean root. This fails over growing binary extensions. On conflicting unit clauses the exact certificate $y_1+y_2-y_1y_2-w$ works for inputs $x,1-x,B(x)$. Thus a direct transplant of distinct-value Cauchy rank or linear-coefficient extraction fails.

The repair is (2), using divisibility off the pivot cube. All main-placeholder powers occur in the discarded difference. No assertion about a first derivative at zero is needed. For example $y_i(y_i-f_i)$ can be added to any proof without affecting (2) or either formal identity.

### Loop 2. Make the leading coefficient disappear

A first attempt uses $f=(1-T)(1+A)+T(1+D)$. If $A=D$ it becomes constant as a polynomial in $T$. The degree argument for $Q$ then loses a whole power. In characteristic two even the endpoints can be zero. For the constant specialization $f=1$, $K=1+c(T^2-T)$ obeys both endpoint requirements for arbitrary $c$, so the second-power measurement is undetermined.

Equation (10) keeps the leading coefficient nonzero when $2\ne0$. For (12) disjoint endpoint values do the same job, but the mixed difference must be checked separately. The initial choice $h=3+D$ loses all the rank in characteristic seven. Changing its second value to five repairs it. For characteristic two the two equations in (6) force a common polynomial of degree at least two even though the inputs take identical values on every Boolean assignment. Picking two different polynomials of degree three alone would not distinguish their top coefficients over $\mathbb F_2$. The degree-two entry is what changes (8).

### Loop 3. Concentrate high degree in the pivots

If the restriction on pivot support is removed, (6) has a small refutation using **only the first equation**. Write $f_1=1+(T^2-T)R(A,T)$ by explicit univariate division of the two row polynomials. Then
\[
   Z=\sum_i z_i\prod_{k<i}t_k^2\prod_{k>i}t_k,\qquad
                        C=y_1-ZR(A,T)                               \tag{18}
\]
works by telescoping. Here $K=f_1$. It has no dependence on $D$, so $M(H)=0$ since an odd right block is absent. In fact $M_{>r}(H)=0$ for every $r$ and $M(E)=-\delta I_N$. This realizes one extreme of (17). The correction contains a multiple of $T^4$ after substitution.

For (10) or (12) another bypass is to take a polynomial $K_0(T)$ independent of $X$, divisible by all four possible $f_{ij}(T)$ and equal to one at both endpoints. Multiply their product by a linear interpolant of the two inverse product values. None of the endpoint values is zero. At each flag pair use $yK_0/f_{ij}$, interpolating the four coefficients in $A,D$. The flag corrections described below make the identity formal, and the term $1-K_0$ is realized with $Z$ as in (18). Again the $X$ matrix is zero. This works even if every power of $X$ in the specialized slice is prohibited.

The repair in §3 excludes only simultaneous high powers. A polynomial such as $1+B(t_1)t_1^L t_2^L$ with a third pivot absent has arbitrarily high degree and agrees with one on the cube. Multiplying a cubic $P(T)$ by this polynomial introduces no multiple of $T^4$. The elementary largest-degree argument is why a bound on the **whole** degree of $K$ is unnecessary.

### Loop 4. Repeat a variable to implement the rank witness

The product $AD$ has polynomial-size constant-depth formulas and $M(AD)=I_N$. It has individual degree at most **two**. Thus the rank upper bound on arbitrary low individual degree polynomials would be false even for this small degree. Already $x^2$ gives Boolean finite difference one, but its derivative at zero is zero, and at one it is two. Taking a squarefree formal coefficient also gives zero. This is why (3) counts powers by support and §4 pays for their locations.

Here is an actual small proof exploiting the repetition while keeping pivot powers low. For each of the four settings of $A,D$ choose a main-axiom combination $L_{ij}$ linear in $y$ and its value $K_{ij}$ as follows.

* For (6), take Bézout coefficients of $P_{i,1-j}$ and $P_{1-i,j}$ giving one. Multiply those coefficients by $y_1,y_2$, respectively, and add. This gives $K_{ij}=P_{ij}$.
* For (10) and (12), take $L_{ij}=y((1-T)/g_i+T/h_j)$ and let $K_{ij}$ be its value on the input for that flag pair.

These choices have $K_{ij}$ of degree at most three in $T$ (two for (12)) and $K_{ij}=1$ at both endpoints. Interpolate $L,K_*$ separately from $L_{ij},K_{ij}$ using the indicators
\[
            I_{ij}=A^i(1-A)^{1-i} D^j(1-D)^{1-j}.
\]
To lift $1-K_*$, extend the substitutions below linearly on monomials, taking the product of the images across distinct pivots. Use
\[
          1\mapsto1,\quad t_i\mapsto t_i,\quad
          t_i^2\mapsto t_i+z_i,\quad
          t_i^3\mapsto t_i+z_i+t_iz_i .                              \tag{19}
\]
Denote this lift by $J$. It substitutes back to $1-K_*$. It vanishes formally at $z=0$ since the result there is the multilinear representative on the pivot cube of zero. The formulas stay small since each table polynomial has only constantly many powers of $T$. In (12) no pair $t_i,z_i$ is used together in a monomial of $J$.

For completeness, the discrepancy $K_*-L(f)$ is a polynomial of constant degree in the two formal flags with coefficients in the pivot ring. It vanishes for each Boolean flag pair. Division by $A^2-A,D^2-D$ in the flag ring gives zero remainder and constant-size combinations with coefficients of bounded degree in $T$. Each flag has a small formal Boolean proof of its idempotence. For a star, expand its square over pairs of indicators. Different choices contain opposite literals and hence a factor $-B(x)$. For one indicator telescope its squared literals against the literals, using $B(1-x)=B(x)$. For a color telescope the products of squared stars against the stars. Replacing each displayed $B(x)$ by $w_x$ gives a constant-depth polynomial-size correction $R_w$ for the discrepancy which vanishes at $w=0$. Thus
\[
                           C=L+J+R_w                                 \tag{20}
\]
is an exact small IPS proof. Its $K$ equals $K_*$, so $E=0$ and $M(H)=\delta I_N$. In $S=J$ only the $X$ variables can be repeated and they have degree at most two. By (13) the high-repetition matrix in (17) must have rank $(1-o(1))N$ at polynomial size. This is the other extreme. The proof of (1) therefore counts repeated coordinates **per relevant monomial**.

### Loop 5. Check that the hard fragment actually contains proofs

There is a potentially exponential-size proof with no repeated variables in $S$. For each Boolean assignment of **all** $X$ take its full assignment indicator times the corresponding $L_{ij}$ and the lift of $1-K_{ij}$ from (19). Sum over assignments. The resulting polynomial vanishes when all placeholders are set to zero. After substitution the residual vanishes at every Boolean $X$ as a **polynomial in $t$**. Divide it by the $B(X)$, with coefficients in the pivot ring. The multilinear remainder is zero and the quotients give a correction linear in $w$. Only the lifted terms survive in $S$, which is multilinear there. Expanding into monomials even gives a depth-three proof. Adding the nonlinear graph identity of Loop 1 preserves this property.

The finite examples in (20) and the interpolation proof distinguish three issues. A functional solution can be tiny, a formal proof can be tiny, and the fragment measured by Theorem A can nevertheless require superpolynomial size. This rules out an inference from (1) to unrestricted constant-depth IPS for these equations.

### Loop 6. Frobenius on the actual hard instance

Over characteristic $p>0$ raise (18) to power $p$. Then $y_1^p-Z^pR^p$ has no linear main term and is still an exact polynomial-size constant-depth proof at fixed $p$. The identity holds formally, including away from prime-field points. This attack cannot preserve the fourth-power exclusion. In fact if after $w=0$ all terms involving main placeholders have main degree at least two, then for the flag pair $(0,0)$ in (6) the difference defining $K$ is divisible by $V^2$. The quotient cannot be zero, since $K$ is one on the pivot cube. The largest-degree argument now forces a monomial divisible by $T^6$. The all-zero $X$ already realizes this flag pair. Thus even a proof with an arbitrary number of nonlinear interactions faces an additional obstruction if it tries to erase *all* first-order terms in this way.

## 7. Sources and comparison

The locators refer to the specified papers and versions. Sections 2–5 include the needed circuit argument to make the dependence on characteristic and the treatment of repeated powers explicit.

| Work | What is used or compared |
|---|---|
| Forbes, Shpilka, Tzameret and Wigderson, *Proof Complexity Lower Bounds from Algebraic Circuit Complexity*, Theory of Computing 17(10), 2021, §§5–7, Corollaries 5.15, 7.3 | Functional lower bounds for linear certificates and the distinct hard-multiples method. Corollary 7.3 already permits nonlinear roABP proofs in characteristic greater than the number of variables. Here the main difference is a common univariate factor after specializing only some Boolean variables. The full cube in (6) has no reciprocal hardness at all. |
| Limaye, Srinivasan and Tavenas, FOCS 2021, *Superpolynomial Lower Bounds Against Low-Depth Algebraic Circuits*, Theorem 2 and Corollary 4 | The set-multilinear rank bound works over any field. Their passage to general low-depth circuits for iterated matrix multiplication uses characteristic zero or greater than the degree. Section 4.3 uses their imbalance principle with an elementary Fibonacci estimate. |
| Govindasamy, Hakoniemi and Tzameret, FOCS 2022, *Simple Hard Instances for Low-Depth Algebraic Proofs*, Theorems 3–4, arXiv 2205.07175 | The three-author paper proves a characteristic-zero multilinear linear-in-axioms bound for a lifted subset sum. Its block strings and interval overlaps motivate §2. The present proof takes two products of disjoint stars and forces their mixed difference through the Boolean correction. |
| Forbes, CCC 2024, LIPIcs 300, article 31, *Low-Depth Algebraic Circuit Lower Bounds over Any Field*, Theorems 10, 13 and Lemma 26 | The arithmetic lower bound has been extended to all fields. The Binet–Minc conversion used in (14) avoids the large-characteristic homogenization step. Applying the rank argument directly to the projection avoids any need to infer a functional IPS result from the arithmetic theorem alone. |
| Hakoniemi, Limaye and Tzameret, *Functional Lower Bounds in Algebraic Proofs*, arXiv 2412.20114v1, Theorems 44, 65 | Theorem 44 states a characteristic-zero low individual degree bound for a specified inverse. A cap on the **number** of repeated variables in relevant monomials permits very high powers of a few variables and prohibits simultaneous squaring of too many. Neither restriction implies the other in general. The functional barrier is especially visible for (6). |
| Behera, Limaye, Ramanathan and Srinivasan, ICALP 2025, LIPIcs 334, article 22, Theorems 6, 8 | Their multilinear constant-depth IPSLIN′ bound uses growing fields in arbitrary positive characteristic. They also give non-multilinear upper bounds. Here the base field itself can be fixed and all main placeholders are unrestricted. |
| Elbaz, Govindasamy, Lu and Tzameret, *Lower Bounds against the Ideal Proof System in Finite Fields*, arXiv 2506.17210v1, Theorems 24–25, 60 | Theorem 24 covers multilinear constant-depth IPSLIN′ at $p\ge5$. Our bit tests use related disjointness within a color. Theorem A also covers $p=2,3$, with a different instance and restriction. The finite-field transfer to CNFs needs a sufficiently strong system. The imposed condition on (2) gives no such closure. |
| Andrews and Wigderson, FOCS 2024, arXiv 2404.10839, §1.2 and Theorem 1.1, and Bhattacharjee, Kumar, Rai, Ramanathan, Saptharishi and Saraf, CCC 2026, LIPIcs 383, article 16 | The first paper gives piecewise arithmetic upper bounds for GCD and LCM on coefficient inputs in zero or large characteristic. The second extends the GCD result to sufficiently large fields of any characteristic. We only use constant univariate Bézout identities obtainable by Euclid even over the prime field. The cost here lies in combining flag-dependent answers under a support restriction. |
| Behera, Hansen, Limaye and Srinivasan, *Separation Results for Constant-Depth and Multilinear Ideal Proof Systems*, arXiv 2601.06299v1, Theorem 1.5 | A characteristic-zero IPS depth hierarchy uses hard multiples. For each of our families the same support restriction with $r=0$ gives hardness at every fixed depth, alongside explicit small unrestricted proofs. It gives no separation between unrestricted depth budgets. |
| Fabris, Limaye, Srinivasan and Yehudayoff, CCC 2026, LIPIcs 383, article 22, Theorem 29 | Their $2^{\Omega(m^{1/5})}$ result for sums of interval multilinear ABPs addresses a different model. Seam 37F's proposed $1/3$ exponent uses a common cut for many orders. Here a single unequal-block matrix suffices, and nonlinear placeholder elimination takes place before the circuit decomposition. There is no claim of an improved ABP exponent. |

No lower bound for unrestricted IPS, Frege, or CNFs follows. In particular neither a VP versus VNP separation nor an NP versus coNP separation is deduced here. The two unrestricted upper bounds in §6 are constructive limitations of this particular approach.

## 8. Reproduction

From the repository root run

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B rhofloor/sketches/blueprints/seam_38f_nonlinear_const_depth_and_charp_ips/probe_seam38f.py)
```

The [probe](probe_seam38f.py) exited 0 with zero stderr bytes and printed `Seam 38F PASS`. It uses only integers, modular arithmetic and exact fractions.

* Over $\mathbb F_2,\mathbb F_3,\mathbb F_5,\mathbb F_7,\mathbb Q$ it checks 18 sparse **formal** certificates for (6) and (10) on small flags, with two pivots, including the $y(y-f)$ perturbation, independent flags and flags sharing an input. The formal checks use coefficients even on finite fields. The grouped multilinear variant is checked on all four flag settings where applicable. The Frobenius proof of Loop 6 is checked over all four prime fields.
* All 32 block subsets per entry of the $64$ by $64$ matrices at $(a,b)=(2,3)$ give the predicted nonzero diagonal for each applicable main term. A separate short product has 256 terms, 64 of which select exactly one label per block with one repeated coordinate. Those terms alone have rank 64. This verifies the failure of a squarefree-only interpretation.
* The tests cover high powers on proper subsets of the pivots, simultaneous shifts with cancellation, nonzero error terms in (9) and (11), the filters distinguishing linear from repeated coordinates, small-grid extraction after total-degree interpolation, injection sums with zero constants, and 29,278 instances of (15).
* These finite computations distinguish the algebraic identities and counterexamples. The growing-parameter rank loss, size bound and quantifiers over all circuits rely on the proofs above.
