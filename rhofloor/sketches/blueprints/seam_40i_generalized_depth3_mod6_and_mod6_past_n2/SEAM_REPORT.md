# Seam 40I · Generalized bottom tests and large pools

Stage 1. [Exact checks](probe_seam40i.py). This report proves a superpolynomial lower bound with **arbitrary bottom accepting sets**, including negations, and gives several ways of going beyond a quadratic number of distinct forms. An arbitrary polynomial pool remains open here, even for ternary equalities alone. Loop 4 proves a limitation of common restrictions at exactly $M=n^2$. Loop 6 reduces the remaining problem to pointwise approximation by sums of ternary characters in characteristic two.

## Statements and conventions

Let $T(x)=[|x|=0\bmod 5]$ on the Boolean cube. The circuit tests
\[
 S(x)=b+\sum_{j=1}^s a_j [E_j(x)]\pmod 6,\qquad
 E_j=\bigwedge_i [L_{ji}(x)\in A_{ji}\bmod 6].
\]
The top accepts zero or accepts nonzero. Shifting $b$ covers any singleton or its complement. Bottom sets $A_{ji}$ are arbitrary, separately at each occurrence. Repeated wires, negated input literals and constants are absorbed in integer coefficients and biases. We count a generalized test as one gate, with negation part of the accepting set. The AND and modular gates have unrestricted fan-in. The stated bounds count **middle gates** even with arbitrary sharing. $M$ counts distinct bottom coefficient vectors before biases, since biases can be absorbed in accepting sets. All conclusions are nonuniform, for exact computation, and asymptotic lower bounds are for sufficiently large $n$. Logs are natural unless marked.

**A. Generalized gates, elementary bound.** Put $R=\max(1,M/n)$. Then
\[
                  \log(s+1)=\Omega(n/R^{42}).                    \tag{A}
\]
In particular linear pools require exponentially many middle gates. For every fixed $0\le\delta<1/42$, $M=O(n^{1+\delta})$ requires $\exp(\Omega(n^{1-42\delta}))$ middle gates. The power 42 is a proof cost.

**B. Generated pools, elementary bound.** More generally take a bank of $B$ arbitrary affine readings modulo six. Each bottom test can be *any* Boolean function of at most $k$ bank readings and $l$ individual raw bits, for fixed integers $k\ge1,l\ge0$. These are descriptions of the tests, with no extra layer charged. For $R_B=\max(1,B/n)$,
\[
 \log(s+1)=\Omega_{k,l}(n/R_B^D),\quad
 D=\sum_{d=1}^{2k}\min(k,d)\left(1+l+t_k\sum_{i=d+1}^{2k}i\right). \tag{B}
\]
Here $t_1=20$, and for $k>1$ use $t_k=64(k+1)$. Thus for **any fixed polynomial pool size**, using bounded-length linear combinations of a linear bank still costs $\exp(\Omega(n))$ middle gates. Both prime projections can have more than $n^2$ distinct vectors. The generating assumption matters. Taking $B=M,k=1,l=0$ gives A.

**C. Equality gates, elementary bound.** Let $B_p$ count the distinct nonzero projected linear forms modulo $p$, up to nonzero scaling. For singleton bottoms,
\[
 \log(s+1)=\Omega\left(\min\{n,n^2/\max(1,B_2,B_3)\}\right).       \tag{C}
\]
This is the 39I referee's sampling argument with separate banks. It covers arbitrary pairings of two pools of size $o(n^2/\log n)$, hence can cover nearly quartic $M$. It also applies to conjunctions of pure prime equations. A repeated identical equation costs nothing. Loop 4 gives a matching obstruction to the strategy of simplifying every term on a common fiber at exactly $M=n^2$.

**D. Unrestricted binary projection, with a recent rigidity theorem.** For equality gates one can drop $B_2$ entirely and obtain
\[
 \log(s+1)=\Omega\left(\min\{\sqrt n/\log n,n^2/\max(1,B_3)\}\right). \tag{D}
\]
In particular $B_3=o(n^2/\log n)$ suffices with *no* constraint on the number or structure of binary forms. More generally each $E_j$ may conjoin arbitrary binary equations with a system as in B. Replace the second entry of the minimum by $n/R_B^D$ in that case. Loop 5 specifies the external input and proves the reduction. A–C do not use it.

**E. Generalized gates with no global bank limit, using the same rigidity theorem.** Fix $l\ge0$. Suppose that for each conjunction separately there is a ternary row space of dimension at most $\eta_l n$ such that every ternary row of that conjunction differs from a member of that space on at most $l$ coordinates. The spaces may be unrelated, the exceptional coordinates may vary by row, and all binary rows are unrestricted. For a sufficiently small constant $\eta_l>0$,
\[
                        \log(s+1)=\Omega_l(\sqrt n/\log n).       \tag{E}
\]
For $l=0$ one can take $\eta_0=10^{-8}$. The case $l=1$ already permits every local ternary rank to equal $n$ by using the unit vectors. This is a structural condition on the ternary coefficients only. The proof even permits adjoining a separate $J_j$ system as in D, with the corresponding minimum in the bound.

## Loop 1 · Try projected rank, then insist on a common certificate

For $i=1,\ldots,n-1$ require both $3x_0+4x_i\ne0$ and $4x_0+3x_i\ne0$ modulo six. Each prime sees a full basis. The two rows each test $x_0\lor x_i$. The probability is $1/2+2^{-n}$. Querying $x_0$ leaves either the entire cube or a singleton on the other bits. With $h$ pivots and disjoint leaf sets of sizes $b_j\ge1$, the probability becomes $\prod_j(1/2+2^{-b_j-1})$. Each projected rank is still $n$. At $h=O(\log n)$ density can still be inverse polynomial. A single fixed pivot no longer suffices.

There is a dense version. For $n$ a positive multiple of six, set $U_i=\sum_{j\ne i}x_j\bmod2$ and $V_i=\sum_{j\ne i}x_j\bmod3$. Test $3U_0+4V_i\ne0$ and $3U_i+4V_0\ne0$ for $i>0$. Every coefficient vector has full support modulo six. The matrix $J-I$ is invertible in each field since a kernel vector is constant and $(n-1)c=0$ forces $c=0$. Acceptance contains $U_0=1,V_0\ne0$, i.e. the weight on the last $n-1$ bits is 1 or 5 modulo six. Its probability tends to $1/3$ by the six-character filter, since each nontrivial normalized factor $(1+\exp(2\pi i j/6))/2$ has modulus less than one. Pinning a bounded number of bits cannot determine $U_0$ as $n$ grows. Two **readings** still identify this branch.

Here is the exact tool we use after simplification, restated from 39I Loop 2. Write $S_p=S\bmod p$ for $p=2,3$. Correctness supplies a weight class $Z$ on which **both** vanish and a different class $Y$ on which at least one is nonzero at every point. For a zero top take $Z=0,Y=1$, and interchange these for a nonzero top. Nothing requires the same nonzero projection on all of $Y$.

Over an algebraic closure of $\mathbb F_p$ put $q=6/p$, $A=\mu_q$ the group of $q$th roots. Use sums of terms
\[
 P(x)\prod_i c_i^{x_i},\qquad c_i\in A,\qquad W=\sum 2^{\deg P}.
\]
Use multilinear representatives on bits and drop zero terms. Costs add for sums and multiply as upper bounds for products. An arbitrary single-row residue table modulo six costs at most $q2^{p-1}\le8$. Indeed interpolate its $p$-coordinate by degree at most $p-1$ at each other residue, then Fourier expand on that other coordinate by the finite geometric sum, valid since $p\nmid q$. This uses the two projections of the same input. A raw bit query costs at most two per answer. A single prime equation is a residue table modulo six. A raw bit can itself be pinned by a modulo-six reading.

If a nonzero $F$ vanishes at every point of a class $|x|=z\bmod 5$, then
\[
                         n\le30\ln W+34.                           \tag{1}
\]
For a primitive fifth root $\theta$, vanishing gives $F=-\sum_{j=1}^4\theta^{j(|x|-z)}F$. The right alphabet is disjoint from $A$ and has size $4q$. At each coordinate try $F_1-aF_0$, choosing $a$ of greatest cost on the left at this coordinate. A matching letter replaces the polynomial by $a(P_1-P_0)$, dropping degree by at least one or killing the term. Other degrees cannot grow. If this kills the whole function use the heaviest right letter $b$ instead, giving $(a-b)F_0\ne0$. Use the chosen operator on both sides. At every step a cost shrinks by a factor at most $1-1/(2q)$ on the left or $1-1/(8q)$ on the right. Both stay at least one. Thus $n\le 2q\ln W+8q\ln(4W)$, proving (1).

In particular a nonempty fiber $Q$ of $d$ affine readings has indicator of cost at most $8^d$. On this fiber suppose every $E_j$ is computable by a decision tree asking up to $u$ affine or bit queries on each path. Extend the tree by its answers on the whole cube. Summing accepting paths costs at most $48^u$ since every query has at most six answers. Then $[Q]S_p$ costs at most $8^d(s+1)48^u$. If
\[
                30(d\ln8+\ln(s+1)+u\ln48)+34<n,                   \tag{2}
\]
both restricted sums vanish by (1). Applying (1) also to $[Q]$ forces $Q$ to meet $Y$, a contradiction. This is why a common nonempty fiber, with possibly different trees for the terms, suffices. We will always pin to values at one actual random input.

## Loop 2 · Find independent obstructions to satisfaction

We adapt the communication rank idea of [Chattopadhyay–Wigderson](https://www.math.ias.edu/files/Chatt_Linear.pdf) and the variable-dependent constraints of [Chattopadhyay–Lovett, §§III–IV](https://www.math.ias.edu/files/Lovett_Linear.pdf). A small correlation for a conjunction does not itself give a lower bound at a modular top. We need many **simultaneously sampleable constraints** or a bounded list of queries simplifying every remaining constraint. The following proof includes both alternatives.

Split each bank reading into two prime readings, retaining the parent bank index. A constraint is a nonconstant table on $a$ binary readings, $b$ ternary readings and $g$ raw bits called its guard. Constant true constraints disappear, and a constant false constraint ends the branch with zero. Repeated readings within a table can be merged. Call $(a,b,g)$ its type and let $d=a+b$. Neither the number of parent indices nor the number of guards is the fan-in of the middle AND.

Fix a type and an integer $t$. A witness of size $r$ consists of $r$ constraints such that

* their parent index sets are pairwise disjoint, as are their sets of guard coordinates,
* for each prime having $e>0$ readings per constraint ($e=a$ or $b$), the $er$ projected rows have $t$ square invertible column minors of order $er$ over that field,
* all these column sets, including across primes, are pairwise disjoint and avoid all witness guards.

The raw-only case has no minors. Every subfamily inherits a witness by thinning each column set to a basis for the retained rows.

**High case.** For uniform independent bits and $t=t_k$ the probability of satisfying all $r$ constraints is at most $\exp(-c r)$, for a constant $c>0$ depending only on the bounded types. For independent bits of common bias in $[1/4,3/4]$ the same holds with $t=64(k+1)$. The estimate is unconditional on any previous query answers.

Here are details, including the issue of large tables. For the tuples of all readings on $h$ witness constraints, condition on their guard bits. Let $N=2^{ah}3^{bh}$. For a character with frequency vector $(u_2,u_3)$ the absolute expectation is at most
\[
        \prod_{p=2,3}\prod_{j=1}^t \rho^{\mathrm{wt}(u_p M_{pj})},
\]
omitting absent primes. Here $M_{pj}$ are the respective minors, $\mathrm{wt}$ counts nonzeros and $\rho=\sqrt3/2$ for fair bits or $15/16$ for the indicated biases. A nonzero coefficient in either projection gives a nontrivial sixth root. For bias $v$ the squared modulus of its normalized expectation is at most $1-v(1-v)$. Disjoint columns justify the product. Summing over each $u_p$ and applying Hölder to the $t$ factors gives at most $(1+(p-1)\rho^t)^{eh}$, since each minor permutes frequency vectors. Fourier inversion by geometric sums therefore bounds any tuple mass by
\[
               N^{-1}\big((1+\rho^t)^a(1+2\rho^t)^b\big)^h.       \tag{3}
\]
For $a,b\le1$ and $d>0$, multiplying the parenthesized factor by $1-1/(2^a3^b)$ gives a number strictly below one. For larger bounded $a,b$ we use the stated larger $t$.
Indeed $(15/16)^{64}<1/50$, so with $t=64(k+1)$ the logarithm of the factor is at most $3k/50^{k+1}<6^{-k}$, less than the negative log of the retained fraction if a tuple is forbidden. For $k=1$ the uniform estimate uses $(3/4)^{10}<1/17$ and $(5/6)(18/17)(19/17)<1$.

Each guard has probability at least $4^{-g}$ of choosing a slice with some forbidden tuple. These events are independent. Given the guards, use (3) on just the active constraints. Their joint survival is at most $\lambda^h$ for some fixed $\lambda<1$, where $h$ is the number active. Averaging gives $(1-4^{-g}(1-\lambda))^r$. With no readings, disjoint nonconstant raw tables alone give $(1-4^{-g})^r$. This proves the high case. Hölder above also follows by normalizing the $t$ factors to have $t$-norm one and applying arithmetic–geometric mean pointwise.

**Low case.** If no size-$r$ witness exists, take a maximal one. Query all its parent readings and all bits in $W$, the union of its guards and minor columns. This takes at most $(k+g+td)r$ queries. For every answer every constraint of this type either disappears, loses a guard bit with no increase in $d$, or loses at least one prime reading while adding at most $td$ guard bits. No new bank index is needed.

To see this, a constraint sharing a parent or guard with the queried set already simplifies. Otherwise let $V$ be its guard. Extend the minors one at a time. In a minor for $p$, subtract from each of the new $e$ rows the combination of the old rows agreeing on that minor. Seek $e$ new columns giving full row rank for these residuals outside $W$, $V$ and previously taken new columns. Success at every step would enlarge the witness, by block elimination. At a failed step a nontrivial combination of the new rows equals a combination of the old rows off these excluded columns. On the branch the old readings and bits in $W$ are known. The relation solves for one new reading using the others, the guard and at most $td$ earlier new columns. Biases merely change the constant. Substitution into the table proves the claim. For $d=0$ disjointness alone makes this a hitting set of guard bits. All identities need only hold on the branch. Empty branches are harmless.

## Loop 3 · Make one restriction work for all the branches

Dropping a rare branch could destroy exact vanishing on $Z$. There is also a cost to taking a union bound over all answer strings. We price both effects.

Process levels $(d,g)$ in decreasing lexicographic order, with
\[
        2k\ge d\ge0,\qquad G_d=l+t_k\sum_{i=d+1}^{2k} i\ge g\ge0.
\]
At each level process all splits $a+b=d$ together. On a branch, if any type has a size-$r$ witness, mark the branch with one such witness and end it. Otherwise apply the low case to each type as it stood on entry to this level, querying the union of the resulting lists. All other table descriptions may be left unchanged until their own level. Extra answers can only simplify the substituted descriptions. Losing a reading gives $g'\le G_d+t_k d=G_{d-1}$. Thus after these constantly many levels every unmarked leaf has an exact constant answer. The query count at a level is at most $C r$ for a fixed $C=C(k,l)\ge1$. The trees, including the mark at every stopped node, can be fixed before any sampling.

Sample each bank index independently with probability $\alpha=\gamma/R_B$ and each raw bit independently with probability $\gamma$, with $\gamma=1/10000$. Use an independent uniform $x$ and pin every sampled reading to its value at $x$. The expected query count is at most $2\gamma n$, so the probability of exceeding $n/1000$ is at most $1/5$. The fiber contains $x$.

At a marked branch of level $i=(d,g)$, each witness constraint is fully sampled independently of the others with probability at least
$\alpha^{m_i}\gamma^g$, $m_i=\min(k,d)$. This uses disjoint *indices*, even if distinct readings have dependent values. For the branch to meet the fiber at an accepting point, every fully sampled constraint must be satisfied at $x$ in its branch description. This necessary condition does **not** require $x$ itself to follow the branch. For fixed sampled indices, apply the unconditional high case to this subfamily, then average. If $I_j$ denotes full sampling of the $j$th witness constraint, then $\mathbb E\exp(-c\sum I_j)=\prod_j(1-(1-e^{-c})\Pr[I_j=1])$. The probability of such a survivor is at most
\[
          \exp(-c_0 R_B^{-m_i}r_i)                                \tag{4}
\]
with $c_0>0$ depending on $k,l$ only. There is no conditioning on a distribution inside a previous fiber.

For clarity, let $J$ be the number of levels, $H=\ln(10J(s+1))$ and choose, in processing order,
\[
       r_i=\left\lceil c_0^{-1}R_B^{m_i}
             \left(H+C\ln6\sum_{j<i} r_j\right)\right\rceil .
\]
There are at most $s\,6^{C\sum_{j<i}r_j}$ nodes at level $i$. By (4) the probability of any marked survivor over all levels is less than $1/10$. Also $\sum_i r_i\le C' H R_B^{\sum_i m_i}$ by induction, absorbing ceilings since $H,R_B\ge1$ and $J$ is constant. Raw-only levels add no power. With positive probability we may put zero at every marked leaf on the common fiber and use depth $u\le CC'H R_B^D$ in (2). If $H R_B^D$ is a sufficiently small multiple of $n$ this is impossible. Since $H=O_{k,l}(\ln(s+1))$ for $s\ge1$, this proves B. The constant circuit case is immediate. With $k=1,l=0$ there is one level with $d=2$ and $41$ levels with $d=1$, proving A.

**Stress tests.** A full collection of $r$ independent dense rows on repeated disjoint pivot blocks really can be killed. For example take $r$ a multiple of six, repeat $J-I$ horizontally 40 times and forbid zero on each row. The first 20 copies witness the binary minors, the last 20 the ternary ones. The density is exponentially small by (3). In the pivot example every row sees the same pivot in one projection or the other, so no more than two rows can be in such a witness. The argument makes no projected-rank to density inference for it.

For many dense forms, take $n$ a multiple of six and the $n$ whole readings of $J-I$ modulo six. Sum any three distinct rows. Both projections distinguish all $\binom n3$ triples by invertibility. The coefficients outside the triple equal 3 and inside equal 2. This is a full-support cubic pool with an exponential middle lower bound by B. For general fixed $k$ the sum of $k$ distinct rows still gives $\binom nk$ distinct vectors in each projection. No assumption on which combinations are used in which conjunction is required.

## Loop 4 · The quadratic ceiling and an exact obstruction to sampling

For equality tests split each equation into its two prime equations. For each $p$ sample $d_0=\lfloor n/1000\rfloor$ forms independently with replacement from its $B_p$ nonconstant representatives, skipping empty pools. Pin all samples at a common uniform $x$. A term of rank at least $r=\lfloor n/1000\rfloor$ over either field has $r$ independent rows there. If $K$ distinct members of this fixed basis are drawn, survival requires $K$ prescribed values, of probability at most $2^{-K}$ by conditioning on the nonpivot bits. This works also over three since the pivot solution is unique and might not be Boolean.

For an exact moment estimate independently mark each basis member with probability $1/2$. Then $\mathbb E2^{-K}$ is the probability of missing all marked members. With $H$ marks,
\[
 \mathbb E(1-H/B_p)^{d_0}\le
 ((1+e^{-d_0/B_p})/2)^r
 \le \exp(-r\min(1,d_0/B_p)/4).
\]
For sampling without replacement and $d_0\le B_p$, one has the sharper referee estimate $\exp(-rd_0/(2B_p))$. Indeed $2^{-K}$ is the product of sample weights $1/2$ on the basis and 1 elsewhere. Its average is at most the arithmetic mean to power $d_0$. Averaging two population entries at fixed sum cannot decrease the elementary symmetric sum, since only their product changes in the terms containing both. Repeatedly averaging largest and smallest converges to the constant list by the drop in sum of squared deviations. One can freeze the entire pool when it is smaller.

A union bound now deletes all high terms on a nonempty fiber if $\ln(s+1)$ is a sufficiently small multiple of the exponent in C. The others use fewer than $2r$ prime basis equations by elimination. Equation (2) with $d\le2d_0,u\le2r$ proves C (inconsistent or constant equations are settled first). One may sample the whole unprojected pool instead. This recovers the referee's range $M=o(n^2/\ln n)$ for superpolynomial bounds. For $M\asymp n^2$ and $r,d_0=\Theta(n)$ the probability of no direct hit on a fixed basis is bounded below by a constant when sampling uniformly. This only obstructs that estimate.

**An obstruction at exactly $M=n^2$, even with pins outside the circuit.** Fix $m_0\in\{2,3,6\}$ and take sufficiently large multiples of 100 for $n$. There are $100n$ conjunctions of $r=n/100$ affine equations modulo $m_0$, all $n^2$ coefficient vectors distinct, with the following simultaneous property. On *every* nonempty fiber of at most $d=\lfloor n/10000\rfloor$ arbitrary affine readings modulo six, all but fewer than $n/100$ conjunctions

* still accept at least one input, and
* cannot even individually agree there with a function of Loop 1 cost $W\le e^{n/1000}$ in **either** characteristic. In particular a decision tree of depth $d$ cannot suffice.

Pure equations are encoded by multiplying by $6/m_0$. The $m_0=6$ instance can have both projected pools of size $n^2$, even after removing scalar repetitions. The $m_0=2$ instance is covered by D.

First, any nonzero cost-$W$ function of Loop 1 has support fraction at least $2^{-6\ln W}$. Try the heaviest-letter contraction at each bit. If it is zero, take the zero slice, preserving support fraction since the other slice is a nonzero multiple. Otherwise the support of the contraction lies in the projection of the old support, so the fraction can grow by at most two. There are at most $2q\ln W$ nonzero contractions by the cost decrease and we finish with a nonzero scalar. This proves the claim. In particular such a fiber $Q$ has $|Q|\ge 2^{n-6d\ln8}$.

Choose all coefficients and biases independently uniformly modulo $m_0$. For any fixed $Q$, the indicators of satisfying a particular conjunction at distinct points are pairwise independent. Two different Boolean inputs differ by a unit in some coordinate, so that coefficient and the bias make the two values of each equation jointly uniform. The count on $Q$ has mean $\mu=|Q|m_0^{-r}\ge 2^{0.96n}$ and variance at most $\mu$. The probability of missing $Q$ or exceeding $2\mu$ is at most $1/\mu$ by the squared deviation bound. These bad events are independent across groups for a fixed $Q$. Padding the pins by zero equations if needed, the chance of $h=n/100$ or more bad groups for some nonempty fiber is at most
\[
                6^{(n+1)d}\binom{100n}{h}2^{-0.96nh}=o(1).
\]
Indeed $\log_2 6<3$ and $\binom{100n}h\le 2^{100n}$. For each prime dividing $m_0$ we may also insist on full row rank in every group and no scalar repetitions anywhere by union bounds $100n\,p^{r-n}$ and $O(n^4 p^{1-n})$ respectively. The rank bound follows by trying all nonzero combinations.

For a good group its accepting points on $Q$ have positive density in the **whole cube** at most $2m_0^{-r}\le2^{1-r}$. An agreeing function of the claimed cost, multiplied by $[Q]$, would instead have density at least $2^{-6(n/1000+d\ln8)}>2^{1-r}$ for large $n$. This proves the obstruction. It includes adaptive pinning since every realized transcript is a fiber. It concerns the strategy of making every term cheap on one fiber. No claim is made that these equations compute $T$, or that a common annihilator or cancellation of expensive terms is impossible.

## Loop 5 · Remove the binary bank, then challenge the asymmetry

### 5.1. A binary polynomial multiplier

Write $E_j=H_j\land J_j$, where $H_j$ is an arbitrary system of binary equations, and $J_j$ is a system as in B or a system of ternary equalities. In this subsection suppose $\ln(s+1)$ is below a sufficiently small multiple of the applicable bound in D. We prove
\[
                         \Pr[S_2\ne0]\le2^{-21}.                  \tag{5}
\]
We do not assume the circuit is correct off $Z$ for (5).

Use $r=f=\lfloor n/1000\rfloor$. Let $U$ be the union of the solution sets of the $H_j$ of rank at least $r$. Over characteristic two let $V$ be the space of degree at most $f$ multilinear polynomials. Its dimension is $D_0=\sum_{i\le f}\binom ni$ by triangular evaluation on subsets. A binary affine subspace of codimension at least $r$ has restriction rank at most $\sum_{i\le f}\binom{n-r}i$ by affine substitution. This is at most $2e^{-rf/n}D_0$ for large $n$, since successive terms backwards from $f$ fall by a factor at most $1/2$ and $\binom{n-r}f/\binom nf\le(1-r/n)^f$. Thus the fraction of points whose evaluation on $V$ lies in the span of evaluations on $U$ is at most $2s e^{-rf/n}$. Indeed translate a basis of point evaluations by a uniform binary vector. It remains independent by affine invariance, and at most $2s e^{-rf/n}D_0$ of its members can be in that span. Average and divide by $D_0$. Outside this exceptional set each $x$ has some $P\in V$ zero on $U$ and nonzero at $x$, by linear algebra.

Apply the sample argument to the $J_j$ only, using the random $x$ as anchor. The failure probability is at most $2^{-23}$ for large $n$. In Loop 3 replace $10J$ by $2^{25}J$ in $H$. The sample count has variance at most its mean, so exceeding $n/1000$ has probability $O(1/n)$ by the squared deviation bound. In Loop 4 take only the ternary samples, adding a constant to the required log margin. All these estimates use $\ln(s+1)\ge\ln2$ to absorb fixed additive constants. We can ensure $u\le n/500$ for $J_j$ in both applications, decreasing the implicit constant for B.

On a successful fiber $Q$, omit the high $H_j$ and compute each remaining one with fewer than $r$ binary queries. For any $P$ as above, $P[Q]S_2$ now has cost at most
\[
                 2^f8^{n/1000}(s+1)48^{u+r}.
\]
The log times 30 plus 34 is less than $n$ for large $n$ and small enough size constant. This product vanishes on $Z$, hence everywhere by (1). At the anchor outside the exceptional set it forces $S_2(x)=0$. Adding the two failure probabilities gives (5). The binary span was defined **before** sampling. If its equations were allowed to vary with the sampled values, averaging over translates in this way would not justify (5).

### 5.2. Approximation with no bank bound

For any conjunction of the bounded tables in B, with as many bank indices as desired, there is an affine query tree of depth $O_{k,l}(\ln(2/\epsilon))$ disagreeing with it on at most an $\epsilon$ fraction of uniform inputs. Use the trees of Loop 3, dropping marked leaves outright. The unconditional high case bounds each marked leaf's false-negative probability by $e^{-cr_i}$. Take $H=\ln(J/\epsilon)+1$ and $R_B=1$ in the recursion with $c$ in place of $c_0$. The same union bound on branches gives the result. This argument tolerates two-sided approximation later, but the tree itself only loses accepting points. The extra binary equations are included by adding as many bank entries as necessary. This is where the bounded table arity, rather than bounded fan-in of the conjunction, enters.

Use $\epsilon=2^{-22}/(s+1)$ per term and replace the terms in $S_3$ by these trees. We obtain $F$ over $\mathbb F_3$ agreeing with $S_3$ except on a fraction at most $2^{-22}$. Write $G=1-F^2$ for a zero top and $G=F^2$ for a nonzero top. By correctness and (5), $G$ agrees with $T$ except on a fraction at most $2^{-20}$. In fact on $S_2=0$ it suffices to test $S_3$ alone.

The XOR matrix $G(v\oplus w)$ over characteristic three has rank at most
\[
                          (n+1)^{O_{k,l}(\ln(s+1))}.             \tag{6}
\]
Indeed every readout of an affine residue is a sum of two parity characters times polynomials of degree at most two, as in Loop 1. A parity character separates on XOR. A bit $v_i\oplus w_i=v_i+w_i-2v_iw_i$ has matrix rank at most three, so a degree-two polynomial has rank at most $9(n+1)^2$. Ranks add as upper bounds under sums and multiply under entrywise products by expanding outer products. Summing over at most $6^u$ paths per depth-$u$ tree, then over $s$ trees and finally squaring proves (6). Restricting the last four input bits to constants gives the same bound by taking submatrices.

### 5.3. Rigidity input and contradiction

We isolate the only deep input in D and E. We use [Cao–Qi–Wang, Theorem 3.1 (5) and “Other matrices”, pp. 9–11](https://arxiv.org/pdf/2612.21418), in precisely this form. Over an algebraically closed field, a Kronecker product of $m\ge100$ invertible $2\times2$ matrices with no zero entries differs from every matrix of rank at most $2^{\sqrt m}$ in more than $2^{-9}4^m$ entries. This is the $a=1$ case. For clarity the general-factor extension uses [Tomar v5, Theorem 4.2](https://arxiv.org/pdf/2612.00720v5), whose Hypothesis F is the planar case of [Euclidean geometry in the asymptotic spectrum of tensors, Theorem 1.2](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf). These are recent preprint inputs. D and E should be read relative to this rigidity theorem. We have not independently verified the foundational spectral-plane construction. The reduction here needs no conjecture about a circuit class.

For completeness we derive the numerical bound for large $m$ from the rectangle results in those papers. For an order $2^m$ matrix write $P(L,W)$ for the base-two spectral price of the tensor with coefficient $M_{ij}$ at $(i,j,i,j)$ placed on a rectangle of height $L$ and width $W$, with copies of $i$ on the left. The inputs used are the upper bound $m(L+\sqrt{L^2+W^2})$ with equality for the stated target, subadditivity in $(L,W)$, the axis readings $W\log_2\operatorname{rank}$ at $L=0$ and $L\log_2|\operatorname{supp}|$ at $W=0$, and subadditivity of $2^{P/(L+W)}$ at a fixed rectangle (zero matrix valued at zero). These are [the spectral plane and rectangle rules, §2](https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf) with Tomar's maximal price for the target.

Take $m\ge10000$, $L=1$, $W=2/\sqrt m$. Relative to $2m$ the target gains $4/(\sqrt{1+4/m}+1)\ge199/100$. A rank-$2^{\sqrt m}$ summand gains at most $1/2+1$ by splitting the rectangle into $(1,1/\sqrt m)$ and $(0,1/\sqrt m)$, using $\sqrt{1+t}\le1+t/2$. An error of support at most $4^m/512$ gains at most $-9/2+4$ by splitting into $(1/2,0)$ and $(1/2,2/\sqrt m)$. Since $1+W\le 51/50$, after normalizing by the target value the two contributions sum to less than $2^{-12/25}+2^{-12/5}<3/4+1/5<1$ (indeed $2^{12}>(4/3)^{25}$ and $2^{12}>5^5$). This proves the needed large-$m$ version from the rectangle rules alone.

Put $m=n-4$ and let $c_j$ have four bits of weight $j$, $0\le j\le4$. In $\overline{\mathbb F}_3$ choose $\theta$ of order five. Then
\[
    \sum_{j=0}^4\theta^{-j}T(z,c_j)=\theta^{|z|}.
\]
The same combination with $G$ differs on at most $16\cdot2^{-20}$ of the $z$ by counting all errors in the five disjoint slices. Substitution $z=v\oplus w$ preserves this fraction. The target matrix is
\[
            \begin{pmatrix}1&\theta\\\theta&1\end{pmatrix}^{\otimes m},
\]
with nonzero entries and invertible factors since $\theta^2\ne1$. The approximant has rank at most five times (6), below $2^{\sqrt m}$ when $\ln(s+1)$ is a sufficiently small multiple of $\sqrt n/\log n$. The error fraction is below $1/512$. This proves D.

### 5.4. Independent local ternary spaces and sparse errors

For E split $E_j=H_j\land J_j$ again, with $H_j$ now satisfying the local hypothesis of E, and $J_j$ optional. We only change the proof of (5). First branch within each $H_j$ on a basis of its approximating ternary space. This uses at most $\eta_l n$ queries per path and at most $3^{\eta_l n}$ branches. On a branch every test is a Boolean function of at most $h=l+1$ **binary affine** readings, namely the original binary projection and the raw bits at the exceptional positions. The ternary residue is determined by the branch and those raw bits. When $l=0$ every remaining nonconstant test is a single binary equation. One can directly use §5.1 with $s3^{\eta_0 n}$ systems for the exceptional span. Indeed $\eta_0\ln3<10^{-6}$ and $rf/n=(10^{-6}+o(1))n$. The extra queries fit the budget in (1).

For general $h$, process the surviving nonconstant tables in descending arities $a=h,h-1,\ldots,1$ (delete constants as before). At stage $i=h+1-a$ take a maximal collection of arity-$a$ tables with all their $a$-tuples of linear parts jointly independent over $\mathbb F_2$. If it contains $r_i$ tables, keep just that many as a witness, mark the branch and stop. Otherwise query the values of all the selected readings. In each remaining arity-$a$ tuple a nonzero combination belongs to the selected span, by maximality. Substitution eliminates one reading, and smaller arities never increase. There are at most $hr_i$ binary queries at this stage.

A marked branch contributes to the exceptional set the points satisfying just its witness tables, with all prior path requirements **discarded**. On the raw space $V$ of §5.1 their restriction rank divided by $D_0$ is at most
\[
                (n+1)\exp(-r_i(f/n)^a).                           \tag{7}
\]
Complete the $ar_i$ independent linear parts to a coordinate system, translating to make a forbidden pattern the all-ones vector in each disjoint block of length $a$. Invertible binary affine changes preserve $V$. Any monomial containing a complete block vanishes on the witness. To count the remaining monomials, draw a random subset with independent inclusion probability $\tau=f/n$. Avoidance of all complete blocks has probability $(1-\tau^a)^{r_i}$. Each particular subset of size at most $f$ has probability at least $\tau^f(1-\tau)^{n-f}$. At size $f$ the binomial mass is at least $1/(n+1)$ because $f$ is a mode by consecutive ratios. Multiplying this minimum point probability by $D_0\ge\binom nf$ therefore gives at least $1/(n+1)$, proving (7).

For explicit scales take $\kappa=2000^{-h}$, $A=1+8h/\kappa$, $b_i=A^{i-h}/(2000h)$, $r_i=\lfloor b_i n\rfloor$. Choose $0<\eta_l\le\min(10^{-4},\kappa b_1/(8\ln3))$ for $l>0$. The number of marks at stage $i$ is bounded by
\[
                    s\,3^{\eta_l n}2^{h\sum_{j<i}r_j}.
\]
Here $h\sum_{j<i}b_j\le\kappa b_i/8$, $h\sum_{i=1}^h b_i\le1/1000$, and $(f/n)^a\ge\kappa$ for large $n$. Since $\ln s=o(n)$ in the contradiction regime, (7) and the sum over these marks give an exponentially small restriction-rank fraction. As in §5.1, the binary translates now give a polynomial $P$ separating almost every anchor from this entire exceptional set. No $J_j$ sample entered its definition.

Replace marked branches by zero. Multiplication by $P$ makes this exact, and unmarked branches use at most $(\eta_l+1/1000)n$ queries for $H_j$. Thus (1) still applies with $u+r$ in §5.1 replaced by $u+(\eta_l+1/1000)n$. This proves (5) for E. For §§5.2–5.3 work with the **original** systems, without expanding the local ternary branches. Each original generalized test is a table on one arbitrary reading, so the approximation rank is unchanged. If $J_j$ is absent, there is no need for a sample. This proves E.

The same rate holds for generalized single-row gates when $l=o(\sqrt{\ln n})$ and the approximating spaces have dimension at most $n^{1-\delta}$ for fixed $\delta>0$, without $J_j$. In fact $\kappa b_1=\exp(-O(h^2))=n^{-o(1)}$ in the displayed choices. The negative exponent from (7) still dominates $n^{1-\delta}\ln3$, the log size, rounding, and the sum over $h$ stages. The rank estimate (6) uses the original one-row arity and has absolute constants here.

## Loop 6 · Reduce the unrestricted problem to a single alphabet

### 6.1. A necessary approximation with no bank or rank hypothesis

There is a further consequence of §5.2 and the rigidity input of §5.3. If an unrestricted generalized circuit exists with $\ln(s+1)=o(\sqrt n/\ln n)$, then for $m=\lfloor n/1000\rfloor$ and a primitive fifth root $\theta$ in $\overline{\mathbb F}_2$, there must be a **distribution** of sums
\[
          \sum_{a=1}^{K} c_a\prod_{i=1}^m u_{ai}^{z_i},
       \qquad u_{ai}^3=1,\quad K\le(n+1)^{O(\ln(n(s+1)))}          \tag{8}
\]
equal to $\theta^{|z|}$ with probability at least $1-2^{-12}$ **at each input** $z$. Thus excluding these approximants even for polynomial $s$ would finish the polynomial-size case. We do not assume a common nonzero projection on all points of $Y$.

Choose an integer weight uniformly among those in $I=[\lceil n/3\rceil,\lfloor 2n/3\rfloor]$ congruent to $Y$, then a uniform point of that weight. Some $p\in\{2,3\}$ has $\Pr[S_p\ne0]\ge1/2$ under this law. For this fixed $p$ use the tree approximation of §5.2 with $t=128$ for the original one-row tests and per-term error $1/(100s(n+1))$. The proof using (3) gives **the same deterministic trees** for every product bias in $[1/4,3/4]$, since the combinatorial choices do not depend on the bias. Only the failure probability estimate uses the bias. At any weight $w\in[n/4,3n/4]$, the binomial law of bias $w/n$ places probability at least $1/(n+1)$ on its mode $w$. Thus the approximate sum $F_p$ differs from $S_p$ on at most $1/100$ of each such layer by summing the errors. The bit $D=F_p^{p-1}$ detects a nonzero sum there up to that error.

For any ordered pair of different residues $u,v$ modulo five, choose $k\in\{1,2,3,4\}$ with $k(u-v)=Y-Z$ modulo five. Feed $k$ copies of the whole $m$-bit input to the detector, with $b$ extra ones and enough zeros for length $n$, then permute uniformly. Take $b$ uniform in $I$ with $b=Z-kv\bmod5$. All resulting weights are in $[n/4,3n/4]$ for large $n$. At class $v$ the detection probability is at most $1/100$. At class $u$ the weight is uniform in the translate $I+k|z|$ on residue $Y$. Its statistical distance from the original weight law is below $1/20$ for large $n$. Indeed both lists have length at least $n/15-2$ and each loses at most $4m/5+2$ points from the intersection, so the distance is bounded by the latter quantity divided by the former. Detection therefore has probability above $2/5$.

Take $2^{23}$ independent trials per ordered pair and accept the pair if at least a fifth detect. This is a fixed Boolean table on the output bits, expressible exactly over either field by summing the products of literals on accepted strings. The average has variance at most $1/(4\cdot2^{23})$ and the gap from threshold is at least $19/100$ in the two promised cases. For each $u$ take the product of its four pair answers, then sum these five products with coefficients $\theta^u$, in the chosen characteristic. Except on probability at most $20/(4\cdot2^{23}(19/100)^2)<2^{-12}$ all promised comparisons are correct. Exactly the true class then survives, regardless of the unpromised answers.

All these trials and tables cost only a constant factor in the exponent. Identifying bits, permuting and fixing constants preserve affine queries. Every raw variable itself is a linear combination of 1 and a letter power $\xi^{z_i}$ by $(\xi^{z_i}-1)/(\xi-1)$ for $1\ne\xi\in\mu_{6/p}$. Expanding the degree-at-most-two polynomials in each query thus gives $O((n+1)^2)$ pure words per query. Products stay in the alphabet. With depth $O(\ln(n(s+1)))$ this yields the bound in (8) with letters of order dividing $6/p$. For $p=3$ those words have XOR rank one. Averaging over $z$ fixes a deterministic choice with at most $2^{-12}$ error, contradicting §5.3 since $\log_2 K=o(\sqrt m)$. Thus the available projection must be $p=2$, giving (8). All coefficients there may be taken in $\mathbb F_{16}$ since 3 and 5 divide 15. This step reduces the obstacle to ternary letters over characteristic two even if both banks are enormous.

### 6.2. Why the direct reversal fails

Why does D still mention the ternary bank? The uniform approximation of §5.2 applies over either field. But now even a **single** ternary character $\omega^{|x|}$ over $\overline{\mathbb F}_2$ gives the full-rank XOR matrix with factor $\left(\begin{smallmatrix}1&\omega\\\omega&1\end{smallmatrix}\right)$ for $\omega$ of order three. This obstruction applies to actual residue indicators too. The three indicator matrices sum with coefficients $1,\omega,\omega^2$ to that character matrix, so one has rank at least $2^n/3$. In fact each is a sum of three Kronecker powers with a rank-one constant component. Allowing a complement costs just one extra rank in either direction.

Switching the XOR gadget to a different fixed linear two-slice lift does not make all three letters rank one while keeping a higher-rank target. For a pencil $A+tB$, every two-row, two-column minor is a polynomial of degree at most two. Vanishing at $1,\omega,\omega^2$ forces identical vanishing, including at a primitive fifth root. This covers arbitrary dimensions of the two fixed slices. It leaves open larger blocks and non-rank measures.

There is a quantitative trap even with the rectangle prices. Multiply a word by a random product of ternary letters. With uniform independent twists, each fixed pure ternary word has one third of its XOR factors of rank one in expectation. A rank-one match costs two vertical binary wires, saving $\sqrt{1+w^2}-1$ per match at height one and width $w$. The twisted fifth-root target remains maximal in characteristic two. But a direct sum over $K$ terms costs $(1+w)\log_2 K$. If an error has only the support bound $4^m2^{-h}$, splitting off a support segment of length $v$ gives a price bound
\[
 (2m-h)v+m(1-v+\sqrt{(1-v)^2+w^2}).
\]
Its derivative at zero is $m(1-1/\sqrt{1+w^2})-h$, and the expression is convex. For a strict gain one needs $m(1-1/\sqrt{1+w^2})<h$. Thus even *all* $m$ matches can pay for fewer than $h$ bits of direct-sum cost, since $\sqrt{1+w^2}\le1+w$. The tree proof in §5.2 pays $O(\ln s+h)$ queries for error $2^{-h}$ with large constants before expanding products. Neither that estimate nor amplification of (8) supplies this budget. This barrier is for that accounting, without a lower bound on the size of every approximant. The asymmetry in D is substantive.

## Comparison and scope

[HISTORY.md, Part 5 §5](../../../../HISTORY.md#5-joint-residues-and-signed-sums--39i) asks for control of the same sum in the two fields. Loop 1 uses joint vanishing. Loop 5 uses that one sum is zero almost everywhere **before** interpreting the other as an approximate Boolean answer. Neither step multiplies marginal correlations. The 39I report, *Joint residues through shared rows*, Loop 4 used a rank-restriction argument for equality gates with a nearly linear pool. C uses the subsequent referee improvement. A and B address the co-singleton counterexample without a density assumption from projected rank. D trades some exponent for removing one bank. E uses unrelated local spaces instead of a common bank.

[Tomar v5, Theorem 3.40 and Lemma 3.42, pp. 31–34](https://arxiv.org/pdf/2612.00720v5) already give an exponential depth-two lower bound for a nonempty proper subset of weight residues modulo $q$ when $\gcd(q,mm')=1$, with bottom residue sets arbitrary modulo $m'$ and a zero or nonzero test modulo $m$ above their weighted sum. This includes $(5,6,6)$. The one-sided lemma propagates vanishing on a class to generic inputs for sufficiently short sums of periodic pieces with bounded block count, period coprime to the target modulus and field characteristic not dividing that modulus. An unbounded conjunction may require an unbounded common refinement. The preceding reduction to bounded query paths on a shared fiber addresses that issue for A and B. Tomar's geometric Theorem 4.2 enters D, E and the reduction in Loop 6 through §5.3.

[Barrington–Beigel–Rudich](https://cis.temple.edu/~beigel/papers/bbr-mods-cc.html) concern polynomial zero-set representations. For comparison let $p^{a_p}$ be the first power of $p$ above $\sqrt n$ and $e_i$ the elementary symmetric polynomials. In characteristic $p$, $e_{p^i}$ reads digit $i$ of $|x|$ by comparing coefficients in $(1+z)^{|x|}=\prod_i(1+z^{p^i})^{|x|_i}$. Then $G_p=1-\prod_{i<a_p}(1-e_{p^i}^{p-1})$ tests nondivisibility by $p^{a_p}$, of degree at most $p^{a_p}-1$. Lifting coefficients in $3G_2+4G_3$ gives degree below $3\sqrt n$ and zero set exactly the origin because the two powers have product greater than $n$. That singleton cannot supply the weight class needed in (1). Nor is an arbitrary modular zero-set polynomial a Boolean-valued polynomial.

The unrestricted polynomial-pool statement for general depth three, including the case of an arbitrary ternary equality pool, is unresolved here. No conclusion about all of constant-depth $\mathrm{AC}^0[6]$ or priority is intended.

## Reproduction

From the worktree root run the following, then repeat with `-O` before `-W`.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_40i_generalized_depth3_mod6_and_mod6_past_n2/probe_seam40i.py)
~~~

The probe uses finite exact checks and explicit failures in both interpreter modes. The asymptotic bounds follow from the arguments above. The probe does not certify the external geometry theorem.
