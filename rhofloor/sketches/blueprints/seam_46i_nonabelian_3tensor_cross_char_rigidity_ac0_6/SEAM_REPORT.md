# Seam 46I · Cross-characteristic XOR on address cubes and alternating-group words

Stage 1, 17 December 2026. [Exact checks](probe_seam46i.py). Logs are binary unless written as $\ln$.

## What changes from 44I

There is a **superpolynomial bound for growing-order tensor rank**, including at constant error. A separate two-party argument saves one logarithm on a different explicit target. **Superpolynomial ordinary matrix rank, fixed three-party rank and unrestricted depth four or five remain open here.**

For a tensor on a specified list of input blocks, write $C_p$ for ordinary tensor rank (CP rank) **over the prime field** $\mathbb F_p$. One summand is a product of arbitrary scalar functions, one per block. Flattening into two groups gives matrix rank at most $C_p$. Conversely, even simultaneous small rank on every cut allows exponentially larger $C_2$ (§7).

Here are the main bounds, with absolute constants unless indicated. All targets are in P by direct counting, indexing, comparison and finite group multiplication. All shares are Boolean, even when factored in characteristic three.

* On $F_m=[\sum_{i=1}^m x_i y_i=0\bmod5]$ take the first $n=\lfloor m/2\rfloor$ left bits as separate address blocks. Group the remaining left bits and all right bits into two more blocks. For **any** exact $F_m=A\oplus B$ with $C_3(B)\le 2^{O(\log^2 m)}$,
  \[
                 C_2(A)\ \ge\ 2^{(1-o(1))\log^2 m}.
  \]
  This part needs no external rigidity result. At sufficiently small constant uniform error the maximum of the two native ranks is still $2^{\Omega(\log^2 m/\log\log m)}$. The same lower bounds hold on the identity word problem of $A_5$ with individual letter blocks, under uniform independent group letters.
* On a second target with $N$ input bits (§4), $2^{\Omega(\log^2 N)}$ native CP rank is necessary even for **any fixed advantage over guessing**. This holds for an arbitrary table of up to $N^{c}$ signals in each characteristic, for some $c>0$. Only the binary side needs the many-block hypothesis. The ternary side needs low matrix rank on individual data slices. The lower bound tests a whole list of candidate binary answers and avoids testing a foreign parity of a long row relation. With $\Theta(b\log N)$ parties, §4.1 still gives $N^{\Omega(\log b)}$ for arbitrarily slowly growing $b$.
* For the **two-branch** $\mathrm{OR}\circ\mathrm{MOD}_6^{=}\circ\mathrm{AND}\circ\mathrm{MOD}_6$ and all **18 exceptional** single top tables, §5 gives the same respective superpolynomial bounds on the number of inner ANDs with a locality condition on the address inputs of the binary projection. The AND fan-ins and dependence on data are unrestricted. There is also a depth-five version with extra hypotheses. A single permitted dense bottom reading already defeats the needed degree reduction.
* For ordinary two-party ranks $R_2,R_3$, exact XOR on equality and on the target of §4 satisfies, in both orders,
  \[
              (1+R_p)\log(2+R_q)=\Omega(N^2)
              \quad\text{if both ranks are polynomial}.
  \]
  Thus **both** ranks are $\Omega(N^2/\log N)$. This application of Peng–Wu improves the $N^2/\log^2 N$ scale on a target with an equality submatrix. It does not improve 44I on plain two-party IP5. Equality alone has a cheap circuit and is easy at average error.

The approximate tensor and circuit statements use [Cao–Qi–Wang v1, Theorem 3.1 (5)](https://arxiv.org/pdf/2612.21418v1#page=10) (CQW). I use the stated theorem as a mathematical input and have not independently established the geometric price results underlying it. The two-party argument is proved below as well.

## 1. Exact cancellation on all small faces

Write $a=(x_1,\ldots,x_n)$, $b=(y_1,\ldots,y_n)$ and let $X,Y$ be the data tails. Allow the more general binary representation
\[
            A=\bigoplus_{i=1}^s L_i(a)\,D_i(b,X,Y),
\]
where each $L_i$ is a product of literals and $D_i$ is arbitrary. This includes CP rank $s$ because a nonzero unary bit factor over $\mathbb F_2$ is constant one or a literal. For each fixed $a,b$ require just $\operatorname{rank}_3 B(a,b,\cdot,\cdot)\le R$ across $X|Y$.

Set $r=\lfloor(m-n)/16\rfloor-1$. For any integer $1\le d\le n$, if $r\ge1$ and
\[
                   5(1+R)^{2^d}<5^r,
             \qquad\text{then}\qquad
                   s\ge \binom nd/2^d.                             \tag{1}
\]
Fix $b=1^n$. A face chooses $d$ live coordinates and fixes all others. Its derivative is the XOR of the values on it. A width-$w$ literal product has nonzero derivative exactly when it contains all live positions and its other literals agree with the fixing. Its fraction of covered faces is
\[
             \binom wd 2^{d-w}/\binom nd\le 2^d/\binom nd.
\]
If the bound fails some face cancels $A$ for **every** data pair.

On that face the target derivative is $c(W+e)$ for a fixed shift $e$, where $W=\sum X_iY_i\bmod5$ and $c(j)=\sum_{t\in\{0,1\}^d}[|t|+j=0\bmod5]\bmod2$. This word is nonconstant. Over $\overline{\mathbb F}_2$ its Fourier coefficient at a primitive fifth root $\theta$ is $(1+\theta^{-1})^d\ne0$. Roots exist since five is a unit and $T^5-1$ is separable. Over $\overline{\mathbb F}_3$ the same Boolean word has **some** nonzero nontrivial Fourier coefficient by geometric summation and inversion.

Embed a field pair $u,v\in\mathbb F_5$ into sixteen bit pairs by filling the first $u$ rows of a four-by-four grid on the left and first $v$ columns on the right. Representatives are $0,\ldots,4$ and the overlap is $uv$. Use $r$ such blocks and one block for an arbitrary extra shift $j$. On each shifted restriction the derivative of $B$ has ternary rank at most $(1+R)^{2^d}$ by expanding the multilinear XOR polynomial. Products here and below are entrywise. The bound follows by taking products of rank-one factors, with one constant choice per input. A linear combination of the five translates of $c$ gives a nonzero multiple of a nontrivial character of $u\cdot v$ on $\mathbb F_5^r$. This matrix has rank $5^r$, by pairing each row with inverse characters and summing a geometric series in a differing coordinate. Extension preserves rank by minors. This contradicts (1)'s premise.

Taking $d=\lfloor\log m-4\log\log m\rfloor$ proves the first claim by $\binom nd\ge(n/d)^d$. More generally $\log(1+R)\le m^\beta$ for fixed $0<\beta<1$ allows $d=(1-\beta)\log m-O(1)$. The saving over extracting a relation in an arbitrary row space comes from the small fraction of faces covered by **each product**, even when the number of products greatly exceeds the face size.

## 2. Two tools for error and circuits

### 2.1. A joint test with one hidden inner product

CQW states that for a finite abelian group of order $Q$ and exponent $e$, $L=\log Q\ge100$, over a field where $Q$ is invertible containing a primitive $e$-th root, rank $\le 2^{h\sqrt L}$ incurs more than $2^{-9h^2}Q^2$ errors in the character table when $1\le h\le\sqrt L/10$. Use $h=1$, the additive group of $\mathbb F_5^r$, and $\overline{\mathbb F}_p$ for $p=2,3$. Section 1 verifies the field and character properties. CQW's theorem here is for a matrix. Its tensor price formalism does not supply a multiparty XOR or NOF theorem.

Let $W$ be the inner product of $l$ fair independent bit pairs modulo five. Let $V$ be a list of $J$ bits, each of matrix rank $\le R$ on this left/right cut in **one** of the two fields, common to the list. For $0<\eta<1/4$, if
\[
                   \eta^{-2}(1+J\log(2+R))=o(\sqrt l),             \tag{2}
\]
the joint law of $(W,V)$ differs from $(U,V)$ by $O(\eta+1/l)$ in total variation, where $U$ is uniform on five symbols independent of $V$. All bounds are uniform in the functions. If the list has simultaneous replacements satisfying these rank bounds with failure probability $\epsilon$, add $2\epsilon$.

Indeed any Boolean predicate of the list has rank at most $(1+R)^J$ by multilinear expansion. First work on independent uniform field vectors of dimension $r=\Theta(l)$ with a fixed offset in $W$. For a predicate $P$ put $\nu_j=\Pr[P=1,W=j]$. If the range of $\nu$ exceeds $\eta$, all five cyclic translates have pairwise sup distance $>\eta/4$, since every nonzero shift generates the cycle. Translate the inputs by independent uniform $\rho,\tau$. For each fixed input the translated pair is uniform and the change in $W$ is
$\sigma=u\cdot\tau+\rho\cdot v+\rho\cdot\tau$. Each indicator $[\sigma=j]$ has rank at most five for fixed coins by expanding over left residues. The five bits $P(u+\rho,v+\tau)[\sigma=j]$ have means $\nu_{W+j}$. Sample $K=\lceil 10^7/\eta^2\rceil$ independent trials. By variance at most $1/(4K)$ per empirical mean and a union bound, with failure probability below $1/512$ all means are within $\eta/16$. Nearest translate then gives $W$.

Output the appropriate character, undoing the fixed offset. This arbitrary function of $5K$ bits has log rank at most $5K\log(1+5(1+R)^J)$, within the CQW bound by (2). Fix coins by averaging for a contradiction. Thus each $\nu_j$ differs from $\Pr[P=1]/5$ by at most $\eta$. For an arbitrary event of $(W,V)$ use a separate predicate for each of its five sections and sum. This proves the joint claim without summing a bound over $2^J$ outcomes.

For bits, flag each disjoint sixteen-pair block when both halves are grid codewords. The flags are independent with probability $\lambda=25/2^{32}$ and the two surviving symbols are uniform independent. With $k=\lfloor l/16\rfloor$, fewer than $\lfloor\lambda k/2\rfloor$ flags occur with probability $O(1/l)$ by the variance bound. Fix the flags and every bit except this many flagged blocks, including the padding. These are separate row and column substitutions, the remaining shift is fixed, and the field estimate applies on every such rectangle. Average and charge the exceptional probability. The replacement claim follows by coupling both laws.

### 2.2. Reducing binary address degree by a restriction

Fix all non-address inputs. Suppose a binary signal is the parity of $s$ conjunctions of arbitrary predicates, each predicate using at most $w$ address bits. A width-$w$ predicate is a CNF of width at most $w$ by excluding each forbidden assignment. No count of its clauses enters the following bound.

Independently leave each address bit live with probability $\rho$, otherwise fix it fairly. For integer $d\ge1$ and $z=8w\rho/(1-\rho)\le1/2$ the probability the restricted signal has $\mathbb F_2$ degree at least $d$ is at most
\[
                              2s z^d.                              \tag{3}
\]
Here is a switching proof. Fix clause and variable orders, remove tautologies and repeated literals. For one CNF take the first clause without a fixed true literal. If none exists return one, and if the selected clause is empty after restriction return zero. Otherwise query all its live variables as a block and recurse. Choose canonically a path reaching depth $d$ if there is one, stopping at the first complete block at or past $d$. For $j$ queries encode the restriction by replacing those stars with the values falsifying each selected clause at its own block. Record the queried positions in the successive clauses, block ends and actual path bits, at most $(4w)^j$ possibilities. Recover the next clause as the first falsified clause after restoring the previous path bits. Earlier clauses had a fixed true literal at that step, and all then-live variables of this clause were queried together. This recovers the positions and finally the original stars. The probability ratio of the old restriction to the encoding is $(2\rho/(1-\rho))^j$. Sum for $j\ge d$. A tree of depth below $d$ gives degree below $d$ by summing the indicators of its accepting paths. Union over conjunctions proves (3). Further fixing cannot raise degree. For zero width the assertion is immediate.

This proof also works if the predicates and their supports change arbitrarily with the fixed data. In particular $s$ CP terms give $w=1$. For $w\le m^{1-\delta}$, $0<\delta\le1$ fixed, take $\rho=m^{-1+\delta/2}$. Then $z=O(m^{-\delta/2})$. If $\log(2s)\le (\delta/4)d\log m$, failure is $o(1)$ for growing $d$. Randomly completing all stars gives fair bits. A choice of which stars to keep may depend on the star set and independently fixed inputs. All statements on degree below are averaged over the restriction **and** data. No common good restriction for all data is assumed.

## 3. Constant error for IP5 and the word problem

For each fixed data assignment allow $A$ the representation in §2.2 with $w\le m^{1-\delta}$. For each fixed $a,b$ suppose $B$ on $X|Y$ has a Boolean ternary-rank replacement with $\log(2+R)\le m^{1/8}$ and error at most $m^{-2}$ on independent fair tails. Then
\[
 \Pr[A\oplus B\ne F_m]\le 1/100
       \quad\Longrightarrow\quad
 \log(2s)=\Omega_\delta(\log^2 m/\log\log m).                       \tag{4}
\]

**Five incompatible answers.** Put $\ell=2\lceil\log m\rceil^2$ and $d=\lfloor\log m/(1000\log\log m)\rfloor$, for large $m$. Use (3), under the contrary bound $\log(2s)\le(\delta/4)d\log m$. Choose $b$ fairly. Among the live positions with $b_i=1$ keep the first $\ell$ and complete all other stars fairly. There are enough with probability $1-o(1)$ by the binomial mean $\Theta(m^{\delta/2})$ and variance at most the mean. The completed input is uniform before discarding failures. After fixing these choices the remaining target on the live bits $t$ has one of five truth tables
\[
              f_j(t)=[|t|+j=0\bmod5],\qquad j=W+e,
\]
where $e$ is fixed. With joint failure $o(1)$ the actual binary truth table at the sampled data belongs to the code $\mathcal C$ of degree below $d$ on $\ell$ bits.

For **every** five polynomials $P_j\in\mathcal C$, the union of the disagreements of $P_j\oplus f_j$ with one another has density at least $1/3$. Indeed at any other point
\[
             \sum_{j=0}^4\theta^{-j}P_j(t)=\theta^{|t|}=:H(t)
                     \quad\text{over }\overline{\mathbb F}_2,
\]
since the common bit cancels. Every function on the cube is $L+H M$ with $L,M$ of degree at most $\ell/2$. To see this, the products of selected factors $\theta^{t_i}$ form a basis by the invertible two-point evaluation in each variable. For more than half the factors write the product as $H$ times the product of the missing inverse factors, also affine per bit. On the agreement set all functions would therefore be spanned by degree at most $\ell/2+d$. Its size is bounded by $\sum_{i\le\ell/2+d}\binom\ell i$ since functions on any subset extend to the cube. Dividing by $2^\ell$ gives at most $1/2+(d+1)/\sqrt{1+\ell/2}<2/3$ eventually. The central atom bound follows by writing it as $\prod_{j=1}^{\ell/2}(1-1/(2j))$ and bounding the logarithm by the negative half harmonic sum.

**Sample only polynomially many positions.** Draw $J=\lfloor m^{1/16}\rfloor$ independent uniform $t$'s. With probability $1-o(1)$ every such disagreement union has empirical density at least $1/4$. The number of polynomial tuples is at most $2^{5D}$ where $D=\sum_{i<d}\binom\ell i\le(1+\ell)^d\le m^{1/100}$. For each tuple, if $T$ counts sampled disagreements, $\mathbb E[2^{-T}]\le(5/6)^J$ and $2^{1/4}5/6<1$. This proves the assertion by a union bound.

Let $v$ be the list of $B$ bits on these $J$ addresses, always at the same data. For each label $j$ define $D_j(v)$ as the minimum fractional distance between $v$ and the sampled list of $P_j\oplus f_j$ for $P_j\in\mathcal C$. For a good sample, choosing all five minimizers gives $\sum_j D_j(v)\ge1/4$ for **every** $v$. The joint test (2) with $\eta=m^{-1/8}$ permits replacing $W+e$ by an independent uniform label at cost $o(1)$ in expected distance. Indeed the exponent in (2) is at most $1/4+1/16+1/8<1/2$, and the simultaneous replacement cost is at most $Jm^{-2}$. Condition here only on the address restriction, $b$ and the sample, never on a data-dependent degree event. On degree success the actual sample error dominates $D_{W+e}(v)$. Charge one on degree failure. Averaging over everything shows uniform error at least $1/20-o(1)$, proving (4).

**Smaller errors.** For error $o(m^{-1/16})$ one gets $\log(2s)=\Omega_\delta(\log^2 m)$. Take $\ell=d=\lfloor(\log m)/16\rfloor$ live positions and read the entire face. Under the small-size negation in (3), with probability $1-o(1)$ the binary parity vanishes and no face point errs, by a union bound. The ternary list parity then predicts the nonconstant $c(W+e)$ from §1. Equation (2) precludes agreement above $4/5+o(1)$.

### Alternating-group words

Take $4m$ letters with value in $A_5$, accepted for product one. Identify the five points with $\mathbb F_5$. Both $r:i\mapsto i+1$ and $h:i\mapsto-i$ are even, the latter being a double transposition. With rightmost permutation applied first, use the four consecutive letters
\[
                  r^{x_i},\ h^{y_i},\ r^{-x_i},\ h^{-y_i}.
\]
Their product is $r^{2x_i y_i}$ since $hrh^{-1}=r^{-1}$. A product term over letters stays a product term over the bits after combining repeated occurrences. Hence (1) transfers. For uniform error, independently choose uniform $g_0,\ldots,g_{4m-1}\in A_5$, set $g_{4m}=g_0$, and replace letter $w_i$ by $g_{i-1}^{-1}w_i g_i$. Their product is conjugate to the original. For fixed word and $g_0$, the first $4m-1$ new letters are uniform independent by successively solving for the next $g_i$. The last is determined. The density relative to independent uniform letters is at most 60. Some fixed choices give bit error at most 60 times group error, and each letter still depends on one bit. This proves the constant-error claim, for example at error $1/6000$. A fixed six-bit encoding per letter gives a Boolean function, taking zero on invalid codes. Here the average-case statement uses uniform **valid letters**. The proof uses a dihedral subgroup for the embedding and the full group for randomization. It needs no irreducible-representation assumption in characteristics dividing 60.

## 4. A lifted target with error approaching one half

Set $k=\lfloor(\log m)/32\rfloor$, $M=2^k$, and take $k$ groups of $m$ fair address bits. Let $I$ be the $k$ group parities, regarded as an index in $\{0,1\}^k$. For each index $i$ take $k$ disjoint pairs of $m$-bit strings $X_{ij},Y_{ij}$ and let $W_{ij}=X_{ij}\cdot Y_{ij}\bmod5$. Add two $m M k$-bit strings $u,v$. Define
\[
        G=[u=v]\ \oplus\ \bigoplus_{j=1}^k [W_{Ij}\in\{0,1\}].      \tag{5}
\]
Use rows $(a,X,u)$, columns $(Y,v)$ with $km$ ignored padding bits on the right for a square matrix. The length $N=4mMk+2km$ has $\log N=\Theta(\log m)$. One may pad to intervening even lengths, since successive lengths have bounded ratio, using equally many dummy bits on either side. The equality bit gives the matrix application in §6. It can be dropped throughout this section.

Allow any fixed Boolean decoder on $t\le M^{1/4}$ binary and $t$ ternary-side bits, or fewer on either side. For CP ranks use individual address bits and two data blocks $(X,u),(Y,v,\text{padding})$. More generally suppose each binary signal has the §2.2 form with at most $s$ terms for every data fixing, $w\le m^{1-\delta}$. For each ternary-side bit and each fixing of **everything outside one data pair** $X_{ij},Y_{ij}$, suppose there is a Boolean ternary-rank replacement on that pair with log rank $\log(2+R)\le m^{1/8}$ and uniform error at most $m^{-2}$. Then
\[
   \log(2s)\le c_\delta\log^2 m
       \quad\Longrightarrow\quad \Pr[\text{correct}]\le 1/2+o(1) . \tag{6}
\]
All randomness here is in the fair input. This includes randomized representations by averaging over independent coins if the resource bounds hold for every fixing. In particular any fixed advantage forces maximum native CP rank $2^{\Omega(\log^2 N)}$. For example $t\le N^{1/200}$ fits eventually.

**Proof.** Apply (3) to every binary bit with $d=\lfloor k/32\rfloor$ and sufficiently small $c_\delta$. The extra factor $t$ in the union bound is harmless. With probability $1-o(1)$ each group has a live bit since $k(1-\rho)^m=o(1)$. Keep one per group, fixing the rest fairly. As the live bits vary they enumerate all indices exactly once by a translation. Except with joint probability $o(1)$ the binary tables belong to a known list of at most $2^{tD}$ tuples with $D=\sum_{i<d}\binom ki\le M^{1/2}$. Indeed $D\le 16^d(1+1/16)^k$ by the binomial theorem. The list contains all degree-below-$d$ tables, independently of the actual data.

Fix the restriction, $u,v$ and padding. Form the single vector $V$ of all $Mt$ ternary-side bits over the live cube. The joint law of $(V,(W_{ij})_{ij})$ changes by $o(1)$ when all $W_{ij}$ are replaced by independent uniform symbols independent of $V$. Replace them one at a time, conditioning on all other input pairs and any fresh independent symbols already used. Each step is §2.1 with $J=Mt,\eta=M^{-2}$, since $M^{4+5/4}m^{1/8}=o(\sqrt m)$, and total cost is
$O(Mk(M^{-2}+m^{-1}+Mt m^{-2}))=o(1)$. The actual vector $V$ keeps its original law. In particular, conditioning in one step fixes the other data pairs, while the current pair and the corresponding dependence of $V$ on it remain random. Do not condition this hybrid on the binary degree event.

Given $V$, at most $2^{tD}$ possible output words arise from the known list. Under replacement the $M$ target bits are independent, with absolute sign mean $5^{-k}$, by multiplying the biases of the $k$ tests. Any fixed word has probability at most $\exp(-\Omega_\epsilon(M))$ of agreement above $1/2+\epsilon$ for fixed $\epsilon>0$. For completeness, the exponential moment of the sum of the $M$ matching signs at positive $\lambda$ is at most $(\cosh\lambda+5^{-k}\sinh\lambda)^M\le\exp(M(\lambda^2/2+5^{-k}\lambda))$, by the series bound for cosh and $\tanh\lambda\le\lambda$. Use $\lambda=\epsilon$ and Markov at $2\epsilon M$. As $tD\le M^{3/4}$ the best agreement in the list has expectation at most $1/2+o(1)$. Transfer this bounded statistic back and charge the probability of degree or restriction failure. The uniform live address converts expected fractional agreement into success probability. This proves (6).

### 4.1. Only slightly more than logarithmically many parties

Partition each group of $m$ address bits into $b$ arbitrary nonempty blocks, $1\le b\le m$. Allow arbitrary local functions of an entire block in each binary tensor term. With $kb+2$ parties in total, for **any** $b=b(m)\to\infty$, (6) still holds with the premise changed to
\[
                          \log(2s)\le c k\log b                     \tag{6a}
\]
for an absolute $c>0$. Thus any fixed advantage needs maximum native CP rank $N^{\Omega(\log b)}$. For instance $b=\lceil\log\log m\rceil$ already gives a superpolynomial lower bound with $O(\log N\log\log N)$ parties. The number of parties can exceed $\log N$ by an arbitrarily slowly diverging factor.

In each group choose a uniform block, leave one designated bit of it live and fairly fix all other bits. This preserves uniform inputs and again enumerates all parity indices. For a single binary product term, let $p_i$ be the one-density of the factor on block $i$ of a group. The probability it varies in the designated bit after fixing the others is at most $2(1-p_i)$, since a varying pair has a zero endpoint. All unchosen blocks of the group have to give one for the product to vary. Thus its variation probability is at most
\[
                   \frac2b\sum_i(1-p_i)\prod_{j\ne i}p_j\le2/b,
\]
using the probability of exactly one zero. Choices in the groups are independent. A product of degree at least $d=\lfloor k/32\rfloor$ needs variation in at least $d$ groups. The failure bound replacing (3) is $st\binom kd(2/b)^d=o(1)$ under (6a), for example with $c=1/128$, since $t\le2^{k/4}$ and $\log b\to\infty$. The rest of (6) is unchanged.

There is a parallel exact refinement of (1). Split its $n$ address bits into $P$ arbitrary nonempty blocks. Choose $d$ blocks uniformly, freeing one designated bit of each and fairly fixing the rest. With $p_i$ now over these $P$ factors, the probability of a nonzero derivative is at most
\[
      \frac{2^d}{\binom Pd}
           \sum_{|S|=d}\prod_{i\in S}(1-p_i)\prod_{i\notin S}p_i
           \ \le\ 2^d/\binom Pd .
\]
The sum is the probability of exactly $d$ zeros. With the same data-rank premise, (1) holds with $\binom Pd$ replacing $\binom nd$. This gives superpolynomial exact CP rank as soon as $P/\log m\to\infty$. One may group the two occurrences of each address bit in the alternating-group reduction into these same blocks, keeping all remaining left and right letters in separate data blocks.

## 5. Circuit consequences and their hypotheses

A bottom test accepts any subset of residues of an affine integer form modulo six on bits. Each $E_j$ is a conjunction of any number of tests. A score is an affine integer combination of the $s$ distinct $E_j$. Its two readings are the binary and ternary residues, and any of the 64 tables can act on them. Biases, repetition and sharing are allowed, with identity gates charged where a counted layer is bypassed. A singleton equality is the intersection of one native equation in each field.

### 5.1. Data approximation with arbitrary AND fan-in

On independent fair data bits, after any fixing outside them, one $E_j$ has a Boolean replacement with error at most $\epsilon\le1/2$ and log rank $O(\log(1/\epsilon))$ on **any** bit partition over both fields. Here are details of the decision procedure from the 44I approach, specialized to bits so that dependence on address inputs can be separated out.

A residual table reads at most one linear form over each prime and some individual guard bits. Absorb constants in the table. Process types in descending number of forms, then descending guard count, separating the two one-form types. Put $b_0=64$. For two, one and zero forms allow at most $0,2b_0,3b_0$ guards respectively. Delete tautologies and stop on contradictions. The formal table on guards and residues suffices for these simplifications.

A witness of $h$ tables at one type has disjoint guard sets. For each prime present the $h$ coefficient rows have $b_0$ invertible $h$-column minors. All their bit positions are disjoint across all minors and both primes and avoid all witness guards. With zero forms only the guards matter. A subfamily qualifies by thinning each minor to full row rank on its surviving rows.

A fixed witness passes under the **original** product distribution with probability at most $\exp(-c h)$ for an absolute $c>0$. Each table independently has probability at least $2^{-3b_0}$ over its guards of forbidding some tuple. Condition on the guards and retain those $l$ active tables. Thin their minors. Let $Q$ be the product of the primes present. The maximum point probability of their $l$ tuples is at most
\[
           Q^{-l}\prod_{p\ {\rm present}} (1+(p-1)\gamma^{b_0})^l,
                    \qquad\gamma=\sqrt3/2 .
\]
Indeed Fourier-expand the indicators by finite geometric sums. For a frequency with nonzero combined coefficient in either prime at a bit, the absolute expectation there is at most $\gamma$ by averaging one and a nontrivial sixth root. Coprimality prevents cancellation between prime components. For frequency vector $u$ at prime $p$ the designated minors give the factor $\prod_j\gamma^{\mathrm{wt}(u M_j)}$. Sum over $u$ by Hölder with exponents $b_0$, using bijectivity of every $M_j$. This gives the displayed product since the designated coordinates are disjoint. At most $(Q-1)^l$ tuples pass. For $Q>1$ the resulting base is at most $(5/6)(1+\gamma^{64})(1+2\gamma^{64})<1$ since $(3/4)^{32}<1/100$. For zero forms an active table fails outright. Averaging over guards gives the exponential bound.

If there is a witness of threshold size return zero. Otherwise query the guards, readings and minor positions of a maximal smaller witness, at most $C h$ queries. Its tables are settled. For another table of this type, a guard among the queried positions reduces its guard count. Otherwise attempt to extend each minor in turn by its new row and one fresh column. Subtract the combination of the old rows matching the new row on that minor. A nonzero residual on a fresh bit extends it by elimination. Avoid queried positions, own guards and all newly selected extension positions. Success for every minor would contradict maximality. At the first failure a reading is determined by queried information, own guards and at most $2b_0$ extra bits for two forms, or $b_0$ for one. Absorb it and move to a later type. With zero forms maximality already forces a guard hit. Empty witnesses use empty minors. Thus one stage suffices for each type.

With $J_0$ types take successive thresholds
\[
       h_i=\left\lceil c^{-1}\left(\ln(J_0/\epsilon)
                    + C\ln6\sum_{j<i} h_j\right)\right\rceil .
\]
There are at most $6^{C\sum_{j<i}h_j}$ nodes at stage $i$. A missed positive there passes the fixed witness at that node even if the path conditions are dropped. The unconditional union bound gives total error at most $\epsilon$. Since $J_0$ is absolute the depth is $O(\log(1/\epsilon))$. Each answer indicator has rank at most six by splitting the partial sums. Summing products along accepting paths costs rank at most 36 to the depth. This proves the claim without any conditional independence assumption along a path.

For $s$ terms take per-term error $m^{-2}/(s+1)$. Forming a native score and any one-residue indicator costs log rank $O(\log(2m(s+1)))$ since a univariate predicate over $\mathbb F_p$ has degree at most $p-1$. In particular all the data assumptions above hold for quasi-polynomial $s$. These replacements are only made on data cuts. The binary address degree always concerns the **original** computation.

### 5.2. Depth three and four

Call a term binary-active when its coefficient in a relevant score is odd. Suppose every bottom test of each such term reads at most $m^{1-\delta}$ address bits, for fixed $0<\delta\le1$. It can read every other input. Terms used only in the ternary projection have no restriction. This implies (3) for each binary score bit, with $s+1$ allowing the bias. More generally it suffices for each binary-active term at each data fixing to admit the width-$m^{1-\delta}$ CNF description, regardless of its given syntax.

**On (5)** even arbitrary postprocessing of up to $\lfloor M^{1/4}/3\rfloor$ scores requires
$s=2^{\Omega_\delta(\log^2 N)}$ for any fixed advantage over guessing. Apply (6) with one binary bit and three ternary column indicators per score, using §5.1. Under the negation of this size bound, $\log(2+R)\le m^{1/8}$ eventually. This includes the reverse-polarity OR of two successes, as well as all top tables, without any marginal decoding argument.

One can even allow a **shared** list of $g$ extra dense address readings modulo six in the local predicates on the binary side if $6^g\le M^{1/8}$. The readings are fixed functions of the address alone. Enumerate their values, apply (3) separately to each case, and combine the tables according to the known values at the live points. The failure union bound gains a factor $6^g$. The log of the list size is now at most $6^g tD\le M^{7/8}$, still $o(M)$. This permits arbitrary use of the same dense readings within each local predicate, subject to the data-cut hypothesis, which still holds for the actual bottom-test syntax. The full vector of group parities would already have $M$ possible values.

Additionally each binary-active conjunction may use its **own** list of at most $\lfloor d/2\rfloor$ arbitrary dense affine parity readings of the address, for $d$ as in §4. Freeze all their values and run (3) at depth $\lceil d/2\rceil$, decreasing $c_\delta$ if needed. The extra factor $2^{\lfloor d/2\rfloor}$ in the failure union bound is polynomial. Multiplying by the indicator of the chosen parity values costs at most $\lfloor d/2\rfloor$ in binary degree. Sum over choices to recover degree below $d$ per shared case. This condition can hold even if all bottom gates are dense in the address. In the modular syntax it suffices that in each relevant test the nonlocal binary part factors through those parity readings and the nonlocal ternary part through the shared readings. The original data simulation is unchanged.

**On plain IP5** the OR of two successes and each exceptional table require $s=2^{\Omega_\delta(\log^2 m/\log\log m)}$ at sufficiently small constant uniform error, and $s=2^{\Omega_\delta(\log^2 m)}$ for exact computation. Here are the reduction details. Fix $a,b$ and write $e$ for the conditional error. Every predicate of a constant number of native bits from the same prime is independent of the five target labels up to additive $O(m^{-1/8})$ by §5.1 and (2) with $\eta=m^{-1/8}$. In particular if its occurrence forces error on one label except on a set of mass $f$, its probability is at most $5(e+f)+O(m^{-1/8})$.

For two successes write the output as $P_1Q_1\vee P_2Q_2$, binary and ternary success bits respectively. A zero pair in either family misses the positive label, so each has mass at most $5e+O(m^{-1/8})$. A pair of ones in either family forces error on a negative label except when the opposite family is zero. Its mass is at most $30e+O(m^{-1/8})$. Else both pairs are singletons and the output is $P_1\oplus Q_2=P_2\oplus Q_1$. Thus either XOR has error at most $71e+O(m^{-1/8})$.

For a table let $P$ be the binary row, $Z$ the ternary column and $D_0$ the accepting columns of row zero. The exceptional tables have both column orientations $01,10$. Their count by inclusion-exclusion is $4^3-2\cdot3^3+2^3=18$. On switching columns output is $P\oplus[Z\in D_0]$. There is at most one constant column, whose mass is at most $5e+O(m^{-1/8})$ by the opposite label. This gives XOR error at most $6e+O(m^{-1/8})$. Average the conditional estimates. Now use (4) or its smaller-error version, since $m^{-1/8}=o(m^{-1/16})$. In the two-branch proof locality actually suffices for just the chosen binary score, since §5.1 covers the other one. The reductions also apply directly to low CP success bits or to the row and low CP column indicators in the stated fields.

For $A_5$ words take as designated address positions the two occurrences of each of the first $n$ left bits in §3. Bound the number of those letter positions touched per relevant test by $m^{1-\delta}$. Substitution of each encoded letter gives an affine form on the corresponding bit since every unary integer bit function is affine. The exact and average-case circuit claims transfer with the error factor 60 from §3.

### 5.3. A depth-five consequence

Use an arbitrary top residue table of a score on $H$ upper ANDs of middle singleton equalities of scores on the $s$ inner terms. For each upper AND charged with odd top coefficient, require that after fixing data **each middle predicate there** depends on at most $m^{1-\delta}$ address bits. For each upper AND charged nontrivially modulo three, require that its binary equations on the formal term vector have an equivalent system of row weight at most $m^{1/16}$. No width restriction is made on its ternary equations. Under these hypotheses computing (5) with any fixed advantage requires
\[
                         s+H=2^{\Omega_\delta(\log^2 N)} .
\]
Indeed the first condition supplies (3) with $H+1$ terms. For the second, thin the equivalent binary system to a basis of augmented equations, size at most $s+1$, preserving the common zeros. On one data cut approximate the $E_j$ simultaneously as in §5.1 at total error $m^{-2}/2$. Over $\mathbb F_3$ each binary equation is computed exactly on the replacements by parity interpolation of degree at most $m^{1/16}$, using the XOR product formula. The ternary equations are affine. Hash all residuals at one upper gate by $\lceil\log_3(2(H+1)m^2)\rceil$ independent uniform ternary linear forms, and require all to vanish by multiplying $1-z^2$ tests. A nonzero vector passes a single form with probability $1/3$ by exposing one coefficient last. This adds at most $m^{-2}/2$ total error after fixing coins by averaging. The empty list always passes.

With $J=\log(2m(s+1)(H+1))$, each resulting top column indicator has log rank $O(m^{1/16}J^2)$ by expanding products of at most $O(m^{1/16}J)$ factors from the replacement list, summing the upper gates and applying a quadratic predicate. This is at most $m^{1/8}$ eventually under the small-size negation. Apply (6). The same reasoning gives the §3 IP5 bounds for an exceptional table if the binary top bit also has cheap **binary data rank**. A sufficient additional condition there is the analogous row-weight bound on the ternary equations of the odd-charged upper ANDs, using arbitrary Boolean interpolation on their bounded supports in characteristic two and hashing over two. These conditions exclude general dense foreign systems.

## 6. A logarithm on ordinary matrices

The following is a direct application of [Peng and Wu, Hexagon 2612.00564v1, Theorem 1.1(iii), Lemmas 2.1–2.5](https://hexagonmath.org/pdf/2612.00564v1#page=2). Their hypothesis is two square matrices on the same index set over possibly different fields, both diagonals nonzero with disjoint off-diagonal supports. Their bound for finite fields is $(\log K)^2\le9L\max\{L,r\log p\}$ for order $K$, ordinary ranks $h,r$ with the second field of order $p$, and $L=\log(h+1)$. Here is a self-contained proof with inessential constant losses.

Let $U,Z$ be these matrices and $z_i$ the rows of $Z$. For dyadic $t\ge1$ the number of collisions of sums of two lists of $t$ rows each is at least $K^{2t}p^{-r}$ by Cauchy–Schwarz on the sum fibres. We show it is at most
\[
                h^{\binom{2t}2}(2t)^{2t}K^t.                     \tag{7}
\]
A square matrix of rank $D$ on $q$ indices with nonzero diagonal has at least $q^2/D$ nonzeros. In a random order retain each index first among the nonzeros of its row. Their principal submatrix is triangular with nonzero diagonal. Thus the sum of the reciprocals of row support sizes is at most $D$, proving the assertion by Cauchy–Schwarz.

Start with $2t$ singletons, and recursively merge pairs of blocks. Every block is an ordered list on which all forward entries of $U$ are nonzero. Give singleton blocks value $z_i$, and a merged block the difference of the two old values. For a level of $2b$ blocks of length $a$, require their signed sum to be zero, using signs obtained by expanding the final iterated difference. The signs have equal positive and negative counts before the final level, so the starting count is the collision count. To make the ordering explicit, each pair has signs $\epsilon_i,-\epsilon_i$ according to the sign of its parent. The lists of $b$ left and $b$ right blocks therefore belong to the same fibre of the sum with signs $\epsilon_i$.

In a fibre, test each pair by interleaving its blocks in order left first, testing all $a^2$ forward cross entries of $U$. On the diagonal of the fibre these are loops or old forward entries. Each test has rank at most $h$ in the two lists, even for the reverse direction, by pulling back a rank factorization. Their entrywise product has rank at most $h^{ba^2}$. The support bound retains a fraction at least $h^{-ba^2}$ of the ordered pairs in each fibre. Each survivor maps injectively to a valid next configuration by interleaving, since odd and even positions recover the old lists and the signed value is preserved. The total exponent over levels is $\sum_{a=1,2,4,\ldots,t} ta=\binom{2t}2$.

At the end each label has zero signed multiplicity in the field of $Z$. Otherwise take the last occurrence of a label $j$ with nonzero coefficient among all such occurrences. Every other contributing label $i$ precedes it, hence $U_{ij}\ne0$ forces $Z_{ij}=0$. Coordinate $j$ contradicts the relation by $Z_{jj}\ne0$. In particular no label appears just once. At most $t$ distinct labels can occur, giving at most $K^t(2t)^{2t}$ choices by a list of labels and a position map. This proves (7).

Consequently
\[
       \log K\le r\log(p)/t + 2t\log h + 2\log(2t).
\]
For $A=r\log p$, $L=\log(1+h)$, take $t=1$ if $A<L$, otherwise the largest dyadic $t\le\sqrt{A/L}$. Using $\log(2t)\le t$ gives $(\log K)^2=O(L\max\{A,L\})$. Exchange the matrices for the other order.

**Application.** On an identity submatrix of order $2^l$, if $A\oplus B$ is exact, at least half the diagonal has the same orientation $(1,0)$ or $(0,1)$. Keep those indices. In the first case take $U=A,Z=1-B$, in the second $U=1-A,Z=B$. Off the diagonal the two original bits agree. Thus the two new supports are disjoint there, with both diagonals one. Complement costs at most one rank. For polynomial ranks in $l$, the $O(\log^2 l)$ alternative cannot account for $(l-1)^2$, giving $(1+R_p)\log(2+R_q)=\Omega(l^2)$ in each order. In (5) fix the address and data to make every selected test zero, for instance all dot products two. Then $l=mMk=\Theta(N)$. This argument also works for any matrix with such a restriction.

For an OR of $t$ arbitrary tables of a row bit and a three-valued column, group diagonal entries by one accepting gate and its accepting pair. Some fixed pair covers at least $2^l/(6t)$ diagonal positions. On that principal submatrix take the two indicator matrices of the chosen row and column. Both diagonals are one, and simultaneous off-diagonal ones would cause a false positive. Thus for polynomial $t$ and polynomial native indicator ranks **some accepting pair** has both ranks $\Omega(l^2/\log l)$. For two successful branches it suffices to group by the successful branch. This proof gives no rank lower bound on an unused branch.

For clarity, plain IP5 cannot contain an identity submatrix of exponential order. Its rank over five is at most $(m+1)^4$ by $1-(\sum x_i y_i)^4$. Also, an equality predicate on $l$ pairs is a single AND of bottom parity comparisons. Exact ordinary rank and the cost of unbounded conjunctions are distinct resources.

**Relation to matching vectors.** After orienting the diagonal as above, the off-diagonal pairs $(U,Z)$ for XOR are exactly $10,01$ among the allowed possibilities. With binary $U$ and ternary $Z$, packing $1-U,1-Z$ as $3(1-U)+4(1-Z)\bmod6$ gives zero diagonal and off-diagonal values in $\{3,4\}$. Conversely this residue pattern recovers an equality XOR by complementing one projection. A pair of field factorizations pads to the larger dimension and lifts each factor entry by CRT. An unrestricted matching vector construction allowing residue $1$ as well can have two simultaneous failures and lacks this XOR identity. This explains precisely why a weak composite-modulus OR representation does not automatically yield cheap equality shares.

## 7. Where the method stops

**One gate separates the rank notions.** On $n\ge4$ bits take $D(a)=[|a|=0\bmod3]$. This is one legal bottom table. Every binary cut has rank at most three by splitting residues. For $d=\lfloor n/2\rfloor$ its face parity on a $d$-face is a nonconstant function of the fixed offset by the argument of §1 using a primitive third root in characteristic two. For each live set at least a quarter of fixings give a nonzero parity, since two of the fixed bits realize any desired offset with probability at least $1/4$ after fixing the others. Every literal product covers at most the fraction in §1. Hence
\[
                  C_2(D)\ge \binom nd/(4\cdot 2^d)
                             \ge 2^{n-d}/(4(n+1)).
\]
This obstruction depends on the prime field. Over $\mathbb F_4$ the same function is a sum of three character products by geometric summation.

Even constant-error replacement cannot generally make this binary CP rank polynomial. For example suppose the error is at most $1/1000$. Hold out two bits and consider the three slices with offsets $0,1,2$ using fixings $00,01,11$. Each error is at most $4/1000$. Randomly restrict the other bits with $\rho=1/64$, retaining $\ell=2\lfloor n/512\rfloor$ live bits and completing surplus stars fairly. The probability of too few stars is $o(1)$ by variance. With $d=\lfloor\sqrt\ell/100\rfloor$ and $\log(2s)\le d$, (3) with $w=1$ puts all three restricted slices in degree below $d$ with probability $1-o(1)$. On that event their third-root weighted sum would agree with a nonzero multiple of $\theta^{|t|}$ off the union of their errors, using a primitive third root $\theta$. The basis argument in §3 forces that union to have density at least $1/3$. Averaging contradicts $12/1000$. Thus approximate $C_2$ is $2^{\Omega(\sqrt n)}$ already for this one gate.

**All small faces can be saturated.** Fix $k=O(\log n)$ with $1\le k\le n$. A polynomial-sized bank of unrestricted MOD3 readings can have its binary indicator span equal the entire truth-table space on **every** $k$-face. Choose $T=\lceil 3^k(3k\ln(2n)+3)\rceil$ independent uniform coefficient vectors in $\mathbb F_3^n$. On each $k$-set the probability some pattern in $\{0,1\}^k$ is absent is at most $2^k\exp(-T/3^k)$. Union over at most $n^k$ sets succeeds. Include all three indicators per reading. On a face the fixed offset permutes the indicators. Over $\mathbb F_4$ they span the characters $\theta^{v\cdot t}$ for those binary $v$. Their evaluation matrix is the $k$-fold product of the invertible two-by-two matrix with rows $(1,1),(1,\theta)$. The indicator matrix already has full rank over two by minors. This does not construct the correct data-dependent coefficients. It shows why a small list deduced solely from the available address span can fail, even with polynomially many gates and low matrix ranks.

**Which resources are left.** With three large parties, a single binary factor can already be an arbitrary function of the entire address. For any given $d$ the elementary symmetric polynomial of degree $d$ has derivative one on every $d$-face, since just the product of all live bits contributes. A bound on every flattening or on slice or partition rank gives no literal-product cover estimate. For ordinary matrices the dyadic proof pays for $\binom{2t}2$ cross tests, giving a term $O(t\log h)$ after division by $t$. This balances the collision cost at polynomial rank. The new argument at growing tensor order uses the smaller set of address patterns directly. It provides no mechanism enforcing that pattern bound for an arbitrary two-party factorization. Nor does it collapse an unrestricted OR to a small list of projected bits, or simulate dense foreign equations cheaply in depth five. There is no separation here for unrestricted $\mathrm{AC}^0[6]$ or $\mathrm{P}/\mathrm{poly}$.

## 8. Literature checks and finite verification

These are scope comparisons, with no additional lower-bound premises.

* [Alman–Williams, probabilistic rank and rigidity](https://arxiv.org/abs/1611.05558) and the two-party separation in [CQW §§1,3–4](https://arxiv.org/pdf/2612.21418v1) concern rank in one field at a time. Section 2 here spends that resource only on the list **in one characteristic**. No PH communication protocol for mixed XOR is inferred. The parity of rectangle indicators is precisely a binary rank factorization. A ternary rank factorization is a sum of rectangle indicators with coefficients modulo three, up to a factor four by splitting each local nonzero value. Boolean XOR of the two results adds a mixed decoding step. Charging its ternary rank by charging the binary input's binary rank would already fail for binary inner product, whose sign matrix has full ternary rank by character orthogonality.
* [Barrington–Beigel–Rudich on composite representations](https://doi.org/10.1007/BF01263424), [Saraogi on three-restricted matching vectors](https://arxiv.org/abs/2608.27859) and the December [Peng–Wu manuscript](https://hexagonmath.org/2612.00564v1) concern residue patterns relevant to §6. In particular the quadratic-over-log application there is credited to the two-field energy bound. [Bhrushundi–Hosseini–Lovett–Rao](https://arxiv.org/abs/1804.08176) use torus approximation. A low-degree approximation modulo integers does not come with the prime-field product cover assumed in §1. The [2026 symmetric modular results](https://arxiv.org/abs/2604.04760) impose permutation symmetry. The bottom gates here can have unrelated coefficients.
* [Chattopadhyay–Lovett](https://www.ias.edu/sites/default/files/math/Lovett_Linear.pdf) study linear systems over abelian groups. [Tomar v5, Theorem M / 3.3](https://arxiv.org/pdf/2612.00720v5#page=2) specifies the singleton or complementary singleton accepting set and bounded-weight linear-form bottom model. Neither supplies the missing general XOR decoder. [The December bounded-degree product paper, §1](https://arxiv.org/pdf/2612.00841#page=1) charges occurrences in a product of bounded-degree polynomials. An unrestricted mixed rank factorization supplies no such degree bound.
* The hypotheses and target complexities in [Williams's algorithmic approach](https://doi.org/10.1145/2559903), [Chen–Tell's bootstrapping results](https://eccc.weizmann.ac.il/report/2018/199/), and [the 2025 journal article on NQP average-case hardness](https://epubs.siam.org/doi/abs/10.1137/20M1321231) differ from the P targets and restricted circuits proved here. I found no applicable two-field theorem in the [mkanat/axioms complexity index](https://github.com/mkanat/axioms/tree/main/complexity). These checks do not establish a priority claim.

**Probe.** From the root of this checkout run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_46i_nonabelian_3tensor_cross_char_rigidity_ac0_6/probe_seam46i.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -O -W error -B rhofloor/sketches/blueprints/seam_46i_nonabelian_3tensor_cross_char_rigidity_ac0_6/probe_seam46i.py)
~~~

Both runs exited zero with identical output. The probe computes field ranks by row elimination and independently by a column basis, checks all five translates on a 25-by-25 grid, and counts active faces by direct derivatives and a support formula. It checks all $16^5$ affine candidates for the four-bit fifth-root problem, every possible common bit list on a three-cube, all $3^{10}$ restrictions of a width-two CNF, all $16^4$ products of four two-bit factors, all 4,096 six-pair group words and 7,200 gauge tests. It also enumerates all 65,536 four-by-four equality splits, the 64 top tables, and the interleaving counts $3008,2240,1728$ for a nonsymmetric example of order 32. These are finite checks of the mechanisms. The asymptotic claims rest on the arguments above.
