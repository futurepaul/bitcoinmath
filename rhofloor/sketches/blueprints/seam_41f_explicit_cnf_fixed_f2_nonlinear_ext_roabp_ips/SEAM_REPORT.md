# Seam 41F · Clause products, formal padding and a binary CNF separation with restrictions

Stage 1, Core 7. Base `ada3e3921c45f0387b31e65196559c6e8053cf0d`. [Exact probe](probe_seam41f.py).

## 1. Result and boundary

**The full 41F target remains open.** The results separate three issues.

1. There is a polynomial-time explicit family of unsatisfiable **1546-CNFs** with polynomial-size formal circuit IPS refutations over fixed $\mathbb F_2$. In the sum model below, with $t\le n$ chained quadratic extensions, at most $\log_2 n$ different orders on a designated pool of data bits, and at most $2^{n}$ distinct sets of jointly active test placeholders in the Boolean reduction of §5, every refutation has **total width at least $2^n$**. In particular this covers linear proofs with these orders, and proofs of unbounded degree in each placeholder whose test placeholders per monomial come from at most $\lfloor n/4096\rfloor$ vertices, for all sufficiently large $n$. The positions and relative orders of all other layers are unrestricted. The bound is stretched exponential in the explicit bit length. A second version allows **all** mixed placeholder products and instead charges the number of monomials in certain padding variables after a formal substitution. The two charges can be combined arbitrarily, even after seeing the proof.
2. For any fixed width cap a larger constant-arity version allows **arbitrarily many private orders**. It requires exponentially many summands under a linear bound on the number of vertices whose test placeholders occur together, or under the alternative formal padding condition. The arity depends on the width cap. See the last theorem of §5.
3. For **every** unsatisfiable CNF, the formal clause values cannot simultaneously vanish anywhere over a field. A width-two nonlinear product passes arbitrary finite tests of both IPS identities over finite extensions, including bounded jets. A stronger version passes a particular kind of test even at transcendental samples. This obstructs a direct transplant of 40F's root argument.

The quantitative inequality in §5 applies to every proof, including arbitrary orders. It can become weak for many interleaved orders or for simultaneous dense dependence on padding and test placeholders. It does **not** imply the requested unrestricted superpolynomial bound. The positive argument uses a new instance. No lower bound is inferred by dropping data-dependent Tseitin variables.

### Model

Write $B(x)=x^2+x$. Every variable of the CNF, including every selector, gate and padding variable, has its Boolean equation. The clause for a forbidden local assignment is represented by the product of its assignment literals, $x$ for a forbidden one and $1+x$ for a forbidden zero. Thus the polynomial is the **violation** indicator. Clause and Boolean placeholders are distinct. A sum of $p$ programs of widths $w_i\ge1$ has total width $s=\sum_i w_i$. Each is a product of univariate polynomial matrices with constant boundary vectors, reading each variable and placeholder once in its own order, padding skips by identities. All label degrees and sparsities are free.

Allow $t$ shared definitions $e_j=L_j(X,e_{<j})M_j(X,e_{<j})$ with binary affine forms, independent of placeholders. In the certificate substitute the definitions and zero their defining-equation placeholders, writing $\bar C$ for the result. Require the two **polynomial identities**
\[
 \bar C(X,0,0)=0,\qquad \bar C(X,F(X),B(X))=1.                 \tag{1}
\]
They are necessary also for IPS with the definitions as axioms. Optional Boolean placeholders on extensions take zero in the first identity and their actual values in the second. Nothing is required term by term. The lower bounds are for sufficiently large powers of two $n$. All ranks below may be taken over extension fields. The equations, proofs and extension definitions in the theorem have binary coefficients.

## 2. The explicit clauses

Take $n\ge16$ a power of two, $d=193$, $m=2dn$, and a pool of $P=1024n^2$ Boolean variables $X_1,\ldots,X_P$. The following finite loops specify the formula. Vertex indices run from $1$ to $n$. Use charges $b_1=1$, $b_v=0$ otherwise, in $\mathbb Z/3$. These residues only index truth tables.

* For each $s\in[d]$ introduce a Boolean $n$ by $n$ permutation matrix $R_s$. In every row and column forbid each pair of ones by a binary clause and require the OR to be one. Implement an OR list by left-associated binary OR gates and a positive output unit.
* Each outgoing slot $(v,s)$ has four independent addresses in $[P]$, each coded in $\log_2 P$ fresh raw bits using index minus one. The four addressed data values in order are $x^+,y^+,x^-,y^-$. Denote the formal slot value in residues by $q=x^+y^+-x^-y^-$. At vertex $v$, incoming slot $s$ takes its addresses from the unique $u$ with $R_s(u,v)=1$. Compute each incoming address bit as the OR over $u$ of the AND of this selector and the outgoing bit. **Only addresses** pass through these gates.
* For each vertex list all outgoing slots in order and then all incoming slots in order, giving $8d$ addresses. For every ordered tuple $I\in[P]^{8d}$ create a pin $p_{vI}$ testing equality of this address list to $I$ by AND of the required bit literals. Use NOT gates and left-associated binary ANDs. Every gate in these rules has a fresh output. Include one clause forbidding each wrong row of its AND, OR or NOT truth table on inputs and output. In all tables omit inconsistent rows on repeated variables and keep a repeated identical literal once.
* For every binary string $\eta$ of length $8d$ consistent on repeated addresses of $I$, evaluate the slots using its bits. Whenever
\[
        \Delta_v=\sum_s q^{\rm out}_{vs}-\sum_s q^{\rm in}_{vs}-b_v
                          \ne0\pmod 3,
\]
create a fresh variable $a_c$, where $c=(v,I,\eta)$. Include the unit $a_c$ and the clause with violation polynomial
\[
               a_c\,p_{vI}\prod_{j\in{\rm image}(I)}
                     [X_j=\eta(j)].                               \tag{2}
\]
Here $\eta(j)$ is the common bit at positions addressed by $j$. Call (2) a **test**. The unit has polynomial $1+a_c$. There are no additional data gates or main equations. For complete determinism all indexed gate lists use increasing index order, with fresh gates at each occurrence and the specified output wires shared by their users.

The maximum arity is $8d+2=1546$. Each clause polynomial has width one in **every** order, as does every Boolean polynomial. There are $O(n P^{8d} 2^{8d})$ tests and $O(n P^{8d}\log P+n^3\log P)$ or fewer control clauses up to absolute constants. Binary indices and the Boolean axioms fit in $N\le n^{3100}$ bits eventually (the main exponent before logarithms is $3089$). The constants are large. The generator performs no graph search. Every setting of the permutations and outgoing addresses has consistent controls. On the cube the units activate the tests. They force every $\Delta_v=0$, impossible since the sum is $-1$. Each individual clause can be satisfied.

## 3. Short formal general IPS and non-vacuity

Here is a circuit proof including the accounting for Boolean reasoning. In the following derivation an equality means its difference is obtained as a circuit combination of the input polynomials. Retain a vector of multipliers per line. Addition is componentwise, and replacing factors uses
$uv+u'v'=(u+u')v+u'(v+v')$. With sharing, a polynomial-length derivation using polynomial-size intermediate circuits gives a polynomial-size **linear** IPS circuit by dotting the final vector with the placeholders.

All circuit bits are idempotent by $B(x+y)=B(x)+B(y)$ and $B(xy)=x^2 B(y)+y B(x)$. To verify a true table on $r$ bits, sum its $2^r$ disjoint assignment indicators, which partition unity by expansion. Under an indicator each bit equals its specified value by idempotence. Propagate this through the circuit. A forbidden row vanishes by its clause. This proves each gate equation. All local table uses below have $r=O(\log n)$ or constant. For large ORs use $1+\prod(1+x_i)$, proved inductively by the binary gate equation. Pairwise exclusion makes it equal to $\sum x_i$ by multiplying one factor at a time. Hence rows and columns of every $R_s$ are orthogonal partitions of unity. Address pins partition unity by the bit expansion, with polynomially many tuples since $d$ is constant. For each address define its routed data bit by summing $X_j$ times the indicator of address $j$. Under $p_{vI}$ the routed bits are exactly the listed bits. Multiplying the incoming address circuits by $R_s(u,v)$ selects the specified outgoing address by orthogonality, so it also selects the same routed bits.

Use $\mathbb F_4=\mathbb F_2[\omega]/(\omega^2+\omega+1)$, doing each operation on two binary coordinates. Set $\chi(z)=\omega^z$ for residues $z$. For a slot form the circuit $U=\chi(q)$ by its four-bit table, and $U^{-}=\chi(-q)$ similarly. Their product is one by the same table. At vertex $v$ derive
\[
        \prod_s U^{\rm out}_{vs}
                 =\chi(b_v)\prod_s U^{\rm in}_{vs}.                \tag{3}
\]
Indeed condition on $p_{vI}$ and the distinct addressed data bits. Every wrong row vanishes by (2) and its unit, using $f=a_cf+(1+a_c)f$ for the unpadded factor. Sum the cases. No joint enumeration over vertices occurs.

For clarity, the permutation of the products also has a short derivation. For fixed $s$ form the double product over $u,v$ of $1+R_s(u,v)(1+U^{\rm out}_{us})$. Grouping by $u$ yields the outgoing product by row selection. Grouping by $v$ yields the incoming product by column selection and the routing equality. Each selection follows by multiplying by each one-hot bit and summing. Multiply (3) over vertices, identify the two slot products and multiply by the product of $U^{-}$ to get $1=\omega$. Taking the $\omega$ coordinate gives the binary contradiction. All substitutions and rearrangements use ring operations, with polynomial cost. This proves the asserted formal upper bound.

For a finite restricted refutation there is an even simpler **formal** construction. For each full Boolean assignment, pick one violated clause. Its distinct literal factors divide the full assignment indicator as a polynomial. Attach the quotient to the chosen placeholder and sum over assignments. Substitution gives exactly $\prod_i(X_i+(1+X_i))=1$, without using Boolean placeholders. This is a finite sum of width-one programs, even in one order, with no extensions. It works for every unsatisfiable CNF in the distinct-literal convention. In particular the specialization $1+\bar C(X,0,B(X))$ can be identically one even for a genuine formal proof. Its value alone cannot witness a lower bound.

## 4. One rank witness

### A restriction available in the formula

Choose the first permutation to be the directed $n$-cycle. The other 192 permutations can be chosen so that every set of $n/2-1$ vertices has at least $10n$ directed edges leaving it, counting multiplicities. To see this take independent uniform permutations. For a fixed set of size $k=n/2-1$, there are $D=192k$ trials from inside the set. The probability that any specified $h$ of their targets all lie inside is at most $2^{-h}$, by sampling without replacement within each permutation and independence across permutations. The probability of fewer than $D/8$ exits is at most
\[
 \sum_{j\le D/8}{D\choose j}2^{-7D/8}
 \le (9/8)^D 8^{D/8}2^{-7D/8}<2^{-D/4}.
\]
Use the binomial theorem with weight $1/8$, then $(9/8)^4<2$. Since $D/8\ge 10n$, union over at most $2^n$ sets suffices. The graph is only a restriction of controls in the proof.

Choose distinct physical data variables at all $4dn=2m$ outgoing addresses. Assign $m$ of them to the $x$ positions, the rest to the $y$ positions, with arbitrary bijections within the two sides. Fix all other pool bits to zero and complete the controls. The unpadded tests with live pins are now functions $f_c(x,y)$, products of literals on the two sides. Dead tests have zero placeholder and their pads can be set to one. Write $\mathcal C$ for the live tests. There are at most $n2^{8d}$ of them. A test can fire only at a vertex with $\Delta_v\ne0$. This last condition is the only local equation property needed by the rank witness.

### Matrices

Rows and columns are all assignments to $x$ and $y$ respectively, of side $H=2^m$. Use entrywise products unless ordinary matrix multiplication is indicated. Rank is subadditive and the rank of an entrywise product is at most the product of ranks, by expanding outer products. In particular $f_c$ acts just by row and column restrictions with zero padding.

For $p\in(\mathbb Z/3)^n$ write $z(p)=|\{v:p_v=0\}|$. Define
\[
 U(x,y)=\chi\left(\sum_{\text{edges }e}(x_e^+y_e^++x_e^-y_e^-)\right),
 \qquad
 W=U\sum_{p:\ z(p)>n/2}\chi\left(\sum_v p_v\Delta_v\right).         \tag{4}
\]
The following two estimates are simultaneous for all tests.
\[
 {\rm rk}(W)\ge H\,2^{-2(n-1)},\qquad
 {\rm rk}(W f_c)\le H\,2^{-8n}.                                    \tag{5}
\]

**Proof.** A summand has scalar $\chi(-\sum_v p_v b_v)$ and on edge $u\to v$ has the tensor product of the two matrices
\[
 M_{1+p_u-p_v},\ M_{1-p_u+p_v},\qquad
 M_j=\begin{pmatrix}1&1\\1&\omega^j\end{pmatrix}.
\]
$M_0$ has rank one, the other two rank two. Multiply on the left and right on every bit by the binary row and column difference operations taking $M_j$ to $\operatorname{diag}(1,1+\omega^j)$. Keep only the principal submatrix with both diagonal indices set to one on the $n-1$ edges of a spanning path of the first cycle. Every nonconstant potential then dies, because at a change one index $j$ is zero. Of the constant potentials only zero occurs in (4). Its remaining diagonal entries are all nonzero. This proves the first estimate without subtracting the ranks of near-constant potentials.

For the second estimate fix the other $n-1$ potentials at the vertex $v$ of test $c$. If they have more than $n/2$ zeros all three choices of $p_v$ occur. On the support of $f_c$ they sum to zero by $1+\omega+\omega^2=0$. If fewer than $n/2$ are zero no choice occurs. In the remaining case only $p_v=0$ occurs, leaving exactly $n/2-1$ nonzero vertices. Every edge exiting this set loses one bit of rank, and there are at least $10n$ such edges. The row and column restrictions cannot increase rank. Summing over at most $3^n\le2^{2n}$ possibilities proves (5). In particular for every nonempty $S\subseteq\mathcal C$,
\[
              {\rm rk}\left(W\prod_{c\in S} f_c\right)
                      \le H\,2^{-8n}.                              \tag{6}
\]
Only one test is needed for the saving. This matters for products with arbitrarily many factors. $\square$

### How many orders can be cut?

For program $i$ delete everything but the $2m$ chosen pool bits from its order and let $b_i'$ count the changes of side in the resulting word on $x,y$. At scalar settings of all other layers, expanding at the changes gives rank at most $w_i^{b_i'}$. This is because every segment then depends on just one side. It remains true when each placeholder layer is separately replaced by a constant matrix, for instance by taking one coefficient of its label.

With pads fixed to arbitrary field scalars and extensions substituted, the two inputs of each gate have a binary linear part in the live bits, plus a scalar and earlier gate terms. Record the two binary parities for each gate. At each of $2^{2t}$ records, all gate values, even along a chain, and all their Boolean layers are scalars by substitution. Each record indicator is a product of $2t$ tests of the form constant plus a row and a column function, of rank at most $2^{2t}$ in total. Thus the sum with a possible extra constant has rank bounded by
\[
                    L=1+2^{4t}\sum_i w_i^{b_i'}.                   \tag{7}
\]
The record calculation does not expand any extension power.

For **any** $q\le\log_2 n$ induced orders on the full pool one can make $b_i'=1$ simultaneously. Start with two disjoint equal lists of $P/2$ pool bits. In each successive order, compare the positions of the lower medians of the two current lists. Retain the earlier list's first half and the later list's last half in that order, preserving list identities. The halves are separated and all previous separations persist. Each list retains at least $P/2^{q+1}\ge512n\ge m$ bits. Use $m$ from each list. The direction of separation can differ from program to program. This permits unrestricted differences in where all controls, unused data, pads, extensions and placeholders occur. For more orders (7) still holds for every choice of distinct addresses but the exponent may be large.

## 5. Formal coefficient extraction with arbitrary degrees

Fix any restriction of §4. Split the live tests **arbitrarily** into $A$ and $D=\mathcal C\setminus A$. Leave pads $a_c$ for $c\in A$ formal, set all other pads to one. In $1+\bar C$ substitute true Boolean values of the data (as matrix indices), controls and gate assignments. Use actual Boolean **polynomials** on the formal pads and extensions, actual unit placeholders $1+a_c$ and zero at satisfied controls and dead tests. Leave the test placeholders $Y_A,Y_D$ as variables. Reduce $Y_D$ only modulo its separate Boolean polynomials, so each positive power becomes the first power. Call the resulting matrix polynomial $G$. This reduction is legitimate because those tests will be used only at zero or at Boolean values. Equations (1) imply
\[
          G(1,0,0)=\mathbf J,\qquad G(a,(a_cf_c)_{c\in A}, f_D)=0, \tag{8}
\]
where $\mathbf J$ is all ones. The second identity holds entrywise as an identity of polynomials in $a$.

Expand uniquely
\[
         G=\sum_{\alpha,T,r} a^\alpha Y_D^T Y_A^r\,G_{\alpha,T,r},
         \qquad T\subseteq D,\quad \alpha,r\in\mathbb N^A.
\]
Let $K$ count the pairs $(\alpha,T)$ occurring with a nonzero matrix for **some** $r$. Let $M$ count the distinct such $\alpha$. These are semantic counts after summation. They ignore individual powers in $Y_A$ entirely. Both are positive by (8). Put $h$ equal to the largest dimension, for fixed $T,r$, of the binary span of the scalar entry polynomials in $a$ of $[Y_D^T Y_A^r]G$. Thus $1\le h\le M\le K$.

**Theorem.** Every refutation obeys, for every such restriction and split,
\[
                      K h^2 L\ \ge\ 2^{6n+2}.                       \tag{9}
\]

**Proof.** At fixed scalar $a$, extraction of $[Y_D^T Y_A^r]$ uses a separate constant matrix at each test layer. For a selected bit in $T$ use the sum of all positive-degree coefficients, and for an unselected bit use the constant term. At $A$ take the specified exact coefficient. Consequently (7) applies, including to the constant correction.

Each $G_{\alpha,T,r}$ has rank at most $hL$. Indeed on the entry space for $T,r$ the coefficient functional is a combination of at most $h$ evaluations over an infinite extension of $\mathbb F_2$. Evaluations span the dual after scalar extension, since otherwise a nonzero polynomial would vanish identically on an infinite field's entire affine space, impossible by induction on the variable count and the root bound. Binary independence of a finite polynomial list persists by a nonzero coefficient minor. Use the same evaluations for every entry of this matrix. This step handles interleaved pad, unit, Boolean and extension layers, where an unqualified coefficient cut on the pad itself would be invalid.

Take coefficient $a^\beta$ in the second identity of (8). The term with $T=\varnothing$ and $r=0$ is $G_{\beta,\varnothing,0}$. Every other contribution has the form
\[
        G_{\alpha,T,\beta-\alpha}
             \prod_{c\in T\ \cup\ {\rm supp}(\beta-\alpha)} f_c,
                  \qquad \alpha\le\beta.                           \tag{10}
\]
Indeed $f_c^j=f_c$ at the matrix entries for every positive $j$. Each pair $(\alpha,T)$ contributes at most once, regardless of the degrees of the labels. By (6), the rank of $W G_{\beta,\varnothing,0}$ is at most $K h L H 2^{-8n}$. To recover $W$ one must still sum these bounds over $\beta$ in the first identity of (8). A direct summation would charge an extra $M$.

Instead choose a basis of the span of the matrices $G_{\beta,\varnothing,0}$ consisting of such coefficient matrices. Its dimension is at most the dimension of the span of the entry polynomials for $(\varnothing,0)$, by row rank equals column rank in the coefficient array. In particular it is at most $h$. The all-ones matrix belongs to this span by (8). Combining with the lower estimate in (5) gives (9). $\square$

### Consequences

With at most $\log_2 n$ pool orders choose the separated restriction. With $t\le n$, $L\le1+2^{4n}s\le2^{4n+1}s$. Thus $K h^2s\ge2^{2n+1}$.

* With $A=\varnothing$ we have $h=1$. $K$ counts exactly the sets surviving in the squarefree expansion of $G$ in the test placeholders, including its constant support. If $K\le2^n$, then $s\ge2^{n+1}$. An order-independent sufficient condition is that at most $2^n$ sets, counting the empty set, occur before restriction on the tests. Arbitrary mixed powers on a set are allowed. So are all powers and products in Boolean, unit and control placeholders. The condition in §1 on the reduced support is required on the chosen separated restriction, or uniformly on all of them.
* Still with $A=\varnothing$, in (10) discard every $T$ with $\prod_{c\in T} f_c=0$. There is only $\beta=0$, so the same proof charges only the remaining supports, counting the empty one. At each vertex at most one live test can fire on a given assignment. Thus a monomial touching at most $r=\lfloor n/4096\rfloor$ vertices has a surviving support among at most
\[
  \sum_{j\le r}\binom{n}{j}2^{1544j}
  \le 2^{1556r}(1+2^{-12})^n <2^n .
\]
  The inequality uses weight $2^{-12}$ and $(1+2^{-12})^2<2$. This proves the vertex version in §1. This counts supports after removing incompatible tests, even when there are exponentially many syntactic monomials. In particular a bound of $\sqrt n$ distinct tests per monomial suffices eventually.
* With $A=\mathcal C$ there is no restriction on the test products or their powers. Now $K=M$ counts only monomials in the formal pads after folding in the units, Boolean layers and definitions but **before** substituting the tests. Thus $M^3s\ge2^{2n+1}$. This forces exponentially many pad exponents in a small proof with these orders. For instance even $M\le2^{n/3}$ forces $s\ge2^n$. The general split charges actual span dimensions instead of automatically cubing the support count.
* For unrestricted private orders (7) and (9) still apply. In particular, if $b_i'\le b$ for all $i$, $p$ summands of width at most $w$ must satisfy $K h^2 p w^b\ge2^{2n+1}$ for $t\le n$. The changes can differ in every program. There is no simultaneous small-change lemma here for an arbitrary list of polynomially many orders.

By the length estimate in §2 the $2^n$ conclusion is at least $2^{\Omega(N^{1/3100})}$. It implies a bound also on $\max(p,\max_i w_i)$ by taking a square root. The general-IPS construction uses neither the rank witness nor the proof-dependent choice of controls.

### Arbitrarily many private orders at any fixed width

**Further theorem.** Fix any integer $a\ge1$. In §2 take
\[
 r=2a+1,\quad d=1+16r\,16^r,\qquad
 P=\text{least power of two at least }8dn^2 .
\]
For this version of the family with arity $8d+2$, allow every program its **own arbitrary order**, with $w_i\le2^a$. For $p\le2^n$ one can choose the restriction so (9) holds simultaneously for every split with $L=1+2^{4t}p$. In particular with $t\le n$ and tests from at most $\lfloor n/(32d)\rfloor$ vertices per monomial, **more than $2^n$ summands are necessary**. The same conclusion holds with arbitrary mixed products if $M\le2^{n/3}$ at the all-formal split on every such restriction. The construction and the upper bound are unchanged except for the parameters. Now $N\le n^{16d+12}$ eventually. The width cap is fixed **before** generating the family. Taking it to grow with $n$ would lose constant arity.

**Proof.** Strengthen the graph choice to at least $(d-1)n/6$ exits from every set of $n/2-1$ vertices. With $D=(d-1)(n/2-1)$ trials as in §4, let $I_j$ indicate an internal target and $Z$ count exits. Then
\[
 \mathbb E\,2^{-Z}=2^{-D}\mathbb E\prod_j(1+I_j)\le(3/4)^D .
\]
Expand and use the same joint bound on internal targets. Since $D\ge(7/16)(d-1)n$, $d-1\ge192$ and $2^{33}(3/4)^{84}<1$, Markov and a union bound suffice. For each boundary potential left after the local cancellation of §4 at least $(d-1)n/3$ edges change value, since each permutation has as many entrances as exits. Each change gives one pair with matrix $M_0$, an all-ones factor. Denote the number of such pairs by $V$.

Randomly inject the $2m=4dn$ outgoing positions into the pool. Fix a program order and a boundary potential. In the induced order on all $2m$ bits, mark the $x$ endpoints of the $V$ all-ones pairs. These marks are a uniform $V$-subset, with density $\theta=V/(2m)\ge1/16$. Partition the order into consecutive disjoint intervals of $r$ positions, ignoring a final remainder. Under independent marks with probability $\theta$, the number $J$ of completely marked intervals is binomial with mean
\[
       \mu=\lfloor4dn/r\rfloor\,\theta^r\ge 3dn/(r16^r)\ge48n .
\]
Thus $\Pr[J<10n]\le 2^{10n}\mathbb E 2^{-J}\le 2^{10n}e^{-\mu/2}\le2^{-14n}$. Conditioning on exactly $V$ marks costs at most $2m+1$ since the integer mean is a mode by consecutive binomial ratios. Union over $3^n$ potential vectors and $p\le2^n$ orders proves a simultaneous choice for sufficiently large $n$. The good intervals may differ between terms and potentials.

For each such pair of term and potential keep $10n$ good intervals. **Fix only the other row bits**, in all $2^{m-10nr}$ ways, retaining all columns. On each row block the potential tensor depends only on columns because every surviving row bit has an all-ones pair. Products of tests act by row and column restrictions. For scalar-specialized programs expand at the ends of the kept intervals, at most $20n$ cuts. Within the intervals only row bits are read, and outside only column bits or scalars remain. The resulting rank bound for a single potential tensor times a program times the test product is
\[
                 2^{m-10nr} (2^a)^{20n}=H\,2^{-10n}.
\]
Fixing both sides of the other pairs would have cost too much here. The estimate applies also with a record indicator at cost $2^{2t}$, since entrywise multiplication by the indicator has that rank cost. Sum over records, programs and at most $3^n$ surviving potential terms. For each nonempty test product this gives the same $H 2^{-8n} L$ bound used in §5, directly for its product with $W$ and the scalar-evaluated coefficient program. Use (6) for the constant if needed. The coefficient interpolation and basis argument are unchanged. Finally the count of compatible supports on up to $n/(32d)$ vertices is bounded by
\[
                   2^{(8d+12)n/(32d)}(1+2^{-12})^n<2^n
\]
by the same binomial estimate. This proves the further theorem. $\square$

## 6. Five adversarial loops

### 1. Try a literal Tseitin translation of 40F

In 40F write $B(u)=u^2+u$ and $M_h=1+B(u)\prod_j(1+T_j A_{jh})$. Its relevant equations are selector times $M_h$ times a group equality. On the cube the mask is always one. A compiler that simplifies the mask first erases the entire interpolation parameter. Even a gate-by-gate compiler using full Boolean truth tables cannot just set the gate placeholders to zero under the old rational specialization. For example the gate $z=u\land u$ is the copy relation, with clauses of polynomials $u(1+z)$ and $(1+u)z$. Their sum is $u+z$, and vanishing forces $B(u)=0$. At a root with $B(u)\ne0$ the formal assignment $z=u^2$ does not satisfy them. The same issue applies when squaring is replaced by a copy. More generally if changing one input bit with the other bits fixed changes a gate output, no field-valued output satisfies its full wrong-row encoding when that input is nonbinary. Both input literals are then nonzero.

**Repair attempted.** Keep all gate values visible. An explicit gate for equality can be used as a width-one layer on a consistent data assignment. If $z_i$ stores the equality of two $D$-bit strings, reading $z_i$ has rank $2^D$ on the corresponding matrix, and multiplying these layers realizes the full diagonal. A hybrid evaluation setting a violated gate placeholder to its actual value also reintroduces the data. Thus the scalar-layer hypothesis of 40F's rank estimate cannot simply be asserted. In §2 only control-dependent wires are compiled. The new data constraints are local tables from the outset.

### 2. Try to force the old roots directly by a different CNF

**Proposition.** For every unsatisfiable CNF, the clause polynomials alone have no simultaneous zero over any field extension. Indeed, at a common zero each clause would have some literal factor zero. Freeze the coordinates already equal to zero or one and round every other coordinate arbitrarily to a bit. The zero factor in each clause remains zero. This gives a satisfying Boolean assignment. The clause-only formal identity in §3 gives an independent algebraic proof.

In 40F one can make an inner mask vanish, make one outer group of that seed equal, keep all other outer groups unequal on valid codewords, and satisfy the entire main list with nonzero Boolean residuals. This is an off-cube common zero of the **main** equations. No encoding as clauses, even with arbitrarily many auxiliary bits, can reproduce that event for an unsatisfiable CNF.

**Repair attempted.** Use only sampled second identities and interpolate the specialization with the main placeholders zero. The next test shows why more formal information is necessary.

### 3. Attack finite sampling, jets and Frobenius

For any finite list of sample assignments over the algebraic closure of $\mathbb F_2$, take a common finite field $\mathbb F_Q$ containing their entries. For accuracy modulo the $k$th power of each point's maximal ideal, set $E=(Q-1)2^j$ with $2^j\ge k$. Then
\[
                         C=1+\prod_c(1+Y_c^E)                      \tag{11}
\]
over **binary** coefficients passes the first identity formally and the second to that accuracy at every sample. At each point some clause is nonzero, so the corresponding factor vanishes to order at least $2^j$ by Frobenius. This has width two in every order, ignores Boolean placeholders and has $1+C(X,0,B(X))=1$ identically. The same proof works for a finite family of finite local rings of characteristic two with residue fields contained in $\mathbb F_Q$ and maximal ideals killed by their $k$th powers.

For a finite list of points even over a transcendental overfield, allow just the clause labels to have coefficients in that overfield. Replace each factor in (11) by $\prod_{v\in V_c}(1+Y_c/v)^k$, where $V_c$ is the finite set of **nonzero** sample values of clause $c$. Its constant term is one and it kills every required nonzero value to order $k$. In particular any argument using only these second-identity tests, the first identity, and a binary univariate space for the zero-main-placeholder specialization, while allowing scalar clause labels from the sample field, fails this test. The specialization here is constant. This extension-coefficient observation alone would not rule out arguments exploiting the binary coefficients of the *active* clauses at transcendental points.

Neither construction is a formal refutation for a CNF without empty clauses. Every clause gives a nonzero factor after formal substitution, and a polynomial ring over a field is a domain. The repair in §5 uses a full formal identity in an independent pad for each selected test.

### 4. Attack the formal padding and the mixed products

The [shared prefix calculation](../../../../HISTORY.md#L733) writes $1+\prod_i(1+f_i)$ as $\sum_i f_i\prod_{j<i}(1+f_j)$. It works functionally on the entire cube. Padding alone also admits an exact shortcut on the much larger specialization (8). With $U_c$ the placeholder of unit $a_c$, take on the restricted test list
\[
                        C_*=1+\prod_c(1+U_c+Y_c).                  \tag{12}
\]
This has width at most three by reading each pair consecutively and adding the constant. It has identically zero value with placeholders zero. With $U_c=1+a_c$ and $Y_c=a_c f_c$ the residual is **formally** $\prod_c a_c\prod_c(1+f_c)$, zero for Boolean data and all formal pads. In fact using all tests gives the same conclusion at every consistent selector setting. When $D$ pads are fixed to one, its $G$ is $\prod_{c\in A}(a_c+Y_c)\prod_{c\in D}(1+Y_c)$, which has $K=2^{|\mathcal C|}$ for every split. This explains how the width stays small despite (9). Squaring (12) any number of times keeps this obstruction, with all pad and test exponents scaled on $A$. On formal data the displayed residual is a nonzero polynomial for our chosen live tests, since each $f_c$ is a nonconstant product of literals. A correction from the Boolean equations is still required.

The **repair actually proved** is to keep the support and dimension costs in (9). Dropping the full coefficient convolution or the number of mixed supports by appealing just to width is unjustified. In particular (12) disproves any unrestricted lower bound derived only from (8) and the small width of the certificate with its displayed layers. It says nothing about the size of the missing formal correction.

### 5. Attack the private orders and extensions

One order can put the endpoints of every predetermined pair consecutively. The two-list restriction fixes the pairs after the orders are known. Iterating it for polynomially many arbitrary orders would need an exponentially large pool at the current parameters. More sharply, take $q$ independent uniform permutations of the pool. For any fixed disjoint $m$-sets the chance of separation in all $q$ orders is $(2/\binom{2m}{m})^q$. There are at most $P^{2m}$ choices, and $\binom{2m}{m}\ge2^m$ by taking one element per pair. For $q=\lceil4\log_2 P\rceil$ the union bound is below one. Thus even an optimal search cannot guarantee those **single cuts** for that many orders. The interval proof in §5 instead saves rank at a cost depending exponentially on the interval length. It needs a constant length larger than twice the logarithm of the width, hence the changed arity and the fixed cap.

A chain using a mixed expression such as $(a_1+X_i)(1+X_j)$ can feed arbitrarily high powers of the pad to a single extension layer. Treating its coefficients as scalar before fixing pads would miss the interaction. The record bound (7) is used only after scalar evaluation, then the entry space in §5 is used to recover coefficients. The charge covers arbitrary binary affine products including repeated squaring. Free dense quadratic maps and placeholder-dependent definitions have not been covered.

## 7. Comparison and remaining gap

* **Local 40F**, commit `8a95b3bfa5109a93c57a107e6497c13c4596c873`, report §§3–8. It obtains $2^{\Omega(N^{1/280})}$ over fixed binary coefficients for independently ordered nonlinear sums with arbitrary label degrees and $n$ chained extensions. Its growing-arity equations have separate width-seven programs. Here the input is directly clausal and has width one in every order, with a polynomial general IPS upper bound in both cases. The lower bounds here have extra hypotheses. The matrix (4) exploits cancellation at a local violation instead of interpolating at a common main zero.
* [Hakoniemi, Limaye and Tzameret, 2605.04544v1](https://arxiv.org/pdf/2605.04544v1), Theorems 9 and 18. Their span-program interpolation and selector lifting give a CNF lower bound over **any** field for linear certificates in any one common order. At fixed binary coefficients the first theorem here permits logarithmically many pool orders, additional extensions and certain nonlinear products. The second permits independent orders at fixed width under the stated product conditions. These results do not establish the full requested strengthening. The proof above is a direct rank calculation, with switches for the data addresses in the spirit of selector lifting.
* [Forbes, Shpilka, Tzameret and Wigderson, Theory of Computing 2021](https://theoryofcomputing.org/articles/v017a010/v017a010.pdf), Corollary 7.3, already treat nonlinear single roABPs by hard multiples for an algebraic system in characteristic greater than the number of variables. The hypotheses differ on inputs, field and sums.
* [Elbaz, Govindasamy, Lu and Tzameret, 2506.17210v1](https://arxiv.org/pdf/2506.17210v1), Theorems 24, 46 and 49 and §6, study finite-field multilinear and roABP bounds, the functional barrier and transfer to CNFs under simulation assumptions. No closure of the sum model under arbitrary gate substitution is used here.
* [Chatterjee, Ghosal, Mukhopadhyay and Sinhababu, FSTTCS 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol360-fsttcs2025/LIPIcs.FSTTCS.2025.22/LIPIcs.FSTTCS.2025.22.pdf), Theorems 1.6 and 4.8, handle sums with independent orders for linear placeholder proofs on polynomial systems, including positive-characteristic variants. Their order generality is important. The single-cut argument of §4 has no such generality.
* [Behera, Hansen, Limaye and Srinivasan, 2601.06299v1](https://arxiv.org/pdf/2601.06299v1) separate constant-depth and multilinear IPS fragments. Their depth and multilinear restrictions differ from both costs in (9).

There is no priority claim. To prove the full statement by this route one must control many changes of side at growing width **and** use information beyond (8) to handle proofs with exponentially many active supports and pad exponents. The order counterexample excludes a universal one-cut guarantee. The padding counterexample already works with a single order. Neither gives a short formal refutation in the unrestricted sum model.

## 8. Reproduction

From the repository root run

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B rhofloor/sketches/blueprints/seam_41f_explicit_cnf_fixed_f2_nonlinear_ext_roabp_ips/probe_seam41f.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -O -W error -B rhofloor/sketches/blueprints/seam_41f_explicit_cnf_fixed_f2_nonlinear_ext_roabp_ips/probe_seam41f.py)
```

The [probe](probe_seam41f.py) uses integers and exact binary-field arithmetic with explicit exceptions. Both runs end in `Seam 41F PASS`.

* The control tests cover the six valid order-three permutation matrices among all 512 candidates, repeated addresses and 2,240 local table and unit cases. At $n=16$ a concrete graph with 193 permutations has minimum exit count 757 over 11,440 relevant sets. All 40,320 second orders on eight positions are checked against a fixed first order.
* On a four-cycle with one signed pair of products per edge the matrix of side 256 has rank 200. All 601 live test restrictions have ranks between 6 and 15. The probe checks character cancellation and diagonalization separately. This small cycle does not have the asymptotic expansion. Sampling six marks on twelve positions gives counts 594, 324 and 6 for zero, one and two fully marked triples. The toy width-two interval test attains rank 16 on side 32.
* The padding test covers 12,096 systems of coefficients including exponents $2^{17}$. A separate example checks the missing Boolean correction formally through power $2^{14}$. The probe also checks 64 elements of a truncated local ring, both off-cube copy failures and 16,384 extension record evaluations. Finite controls do not prove the asymptotic theorem.
