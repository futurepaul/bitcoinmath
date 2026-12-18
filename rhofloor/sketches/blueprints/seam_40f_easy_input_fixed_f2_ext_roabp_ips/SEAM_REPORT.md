# Seam 40F · Two equality tests for nonlinear IPS over the binary field

Stage 1. Base `ada3e3921c45f0387b31e65196559c6e8053cf0d`. Paper proof and an [exact probe](probe_seam40f.py).

## 1. Result

Let $n$ run through sufficiently large powers of two. There is an explicit polynomial-size list of polynomial equations over **fixed** $\mathbb F_2$ with the following properties.

* Every equation has a polynomial-size arithmetic formula and a roABP of width at most seven with labels of degree at most two. All variables of the instance have Boolean axioms. The list has no Boolean solution.
* There is a polynomial-size general arithmetic circuit IPS refutation. There also exist finite refutations by sums of width-one roABPs.
* **Theorem.** In the extended model below, with up to $n$ shared products of affine forms, any refutation by a sum of $p$ independently ordered width-$w$ roABPs satisfies
  \[
                         \max(p,w)>2^{c n}
  \]
  for an absolute $c>0$. All univariate labels are free, with **no degree or sparsity bound**, including labels on extension variables and every placeholder. The same bound holds for $t\le n$ successive products whose two affine forms may also use earlier gate outputs. In particular this includes the nonrecursive extension budget of 39F at scale $n$. The proof also gives a different tradeoff for individually degree-bounded extensions (§7).

This is the constant-roABP-width input option. The construction uses polynomial equations of growing arity and total degree. It leaves the CNF version open. The total explicit description length $N$ is polynomial in $n$ (even $N\le n^{280}$ eventually in the encoding below), so the bound is $2^{\Omega(N^{1/280})}$ or better. The proof does not require a circuit lower bound from the literature.

### Model

Write $B(v)=v^2+v$. For original variables $X$ and main list $F$, use main placeholders $Y$ and Boolean placeholders $Z$. Optional variables $e_i$ have definitions
$e_i=L_i(X,e_{<i})M_i(X,e_{<i})$ over $\mathbb F_2$, with an additional placeholder for each definition equation. Eliminate them in order and put their equation placeholders to zero. A certificate then satisfies the two formal identities
\[
       \bar C(X,0,0)=0,\qquad \bar C(X,F(X),B(X))=1.                 \tag{1}
\]
These follow by substitution from the usual IPS identities with the extension equations. Here and in 39F the default model has no Boolean axioms for the extensions. Even adding them works here if one uses their actual $B(e_i)$ in the second identity and zero in the first, with the small adjustment in §7. All definitions are shared and independent of placeholders.

Before elimination the proof is a sum of matrix products between constant boundary vectors. A product reads each of the variables, including the placeholders, in a permutation of its choice, one matrix of arbitrary univariate polynomials per variable. The intermediate dimensions are at most $w\ge1$. Identities can pad skipped variables. Only (1) is imposed on the sum. No linearity, syntactic degree condition or common order is imposed.

### Idea

For one easy equation, reducing each roABP layer modulo its Boolean polynomial gives a short proof (§9). Instead use two levels of groups of paired bits. A polynomial list of simple parity tests detects simultaneous inequality of all the groups. At the outer level this makes the system contradictory. At the inner level it lets a **list** of easy masks realize exponentially many different zeros, with the successful mask allowed to change from point to point.

The rank argument uses the inner diagonal and retains a union of equality events on the outer groups. For the inner groups, inclusion–exclusion isolates the full diagonal, and every proper intersection admits a rank saving on the remaining groups. For the outer groups we expand the actual placeholder values as a *function of equality bits*. When a mask vanishes, every term of this second expansion misses a whole set of groups. This extracts the effect of a product of masks without putting that product in any input axiom.

## 2. Groups and the parity tests

A collection has $m$ groups. Each group has $L$ buckets. In one bucket there are $2d$ physical bits indexed by the vectors of $\mathbb F_2^{\log_2(2d)}$. A nonzero shift $v$ pairs $a$ with $a+v$. Order the $d$ pairs by the smaller endpoint in binary order and choose independently which endpoint is left in each pair. The resulting strings in a group are $l,r$ of length $D=Ld$ each. For now the choices are fixed. The letters $l,r$ always use this logical indexing. The brackets $[j]$ denote the set of integers from one through $j$. Put
\[
 E_i={\bf1}[l_i=r_i],\qquad \delta_i=l_i+r_i,\qquad
 \rho=\lceil\log_2(4m)\rceil .
\]
Here $i$ indexes groups, and the addition is bitwise. We will use $L>\rho$.

### Code

Use a binary linear code $\mathcal D\subseteq\{0,1\}^{D}$. Require for each of the $d$ within-bucket positions separately that its $L$ bits $b_j$ satisfy
\[
           \sum_{j=1}^L a_j^s b_j=0,\qquad 0\le s<\rho-1,             \tag{2}
\]
where the $a_j$ are distinct in the field of order $L$ ($L$ a power of two, $a^0=1$). Use binary coordinates of each check. At most
$\lambda=d(\rho-1)\log_2 L$ independent binary conditions occur, so $|\mathcal D|\ge 2^{D-\lambda}$. A nonzero word meets at least $\rho$ buckets, by the invertible Vandermonde matrix on any smaller support in a nonzero column. In particular, this applies to every difference of distinct codewords.

### One seed for many groups

Choose a power of two $Q\ge 4mD$ and put $K=\mathbb F_Q$. For each $h=(a,b)\in K^2$ take the $D$ bits
\[
 H_h(j)=\operatorname{Tr}_{K/\mathbb F_2}(b a^j),\qquad 0\le j<D .
\]
For each group let $A_{ih}$ be the OR of the $L$ parities obtained by taking the inner product of $\delta_i$ with $H_h$ **separately in each bucket**. Use $\operatorname{OR}(z)=1+\prod(1+z_j)$ throughout. An equal group gives zero for every seed.

**Lemma 1.** For any strings with each $l_i,r_i$ in $\mathcal D$, one seed has $A_{ih}=1-E_i$ simultaneously for every group.

**Proof.** For each unequal group choose $\rho$ nonempty difference buckets. Write $P_j(A)$ for the sum of $A^u$ over its difference positions in chosen bucket $j$, with the global exponents $0\le u<D$. Every nonempty binary sum of these $\rho$ polynomials is nonzero by disjoint support. For any such sum $P$, the average sign $(-1)^{\operatorname{Tr}(bP(a))}$ over $a,b$ is at most $(D-1)/Q$. Indeed for nonzero $P(a)$ the two signs are equally frequent, since trace is a nonzero linear functional (its polynomial has degree $Q/2<Q$). There are at most $D-1$ roots. Expanding the product of the $\rho$ zero-bit indicators as real averages of signs gives failure probability at most $2^{-\rho}+(D-1)/Q\le1/(2m)$. A union bound proves existence. $\square$

All fields here serve to generate binary constants and binary linear tests. One can use polynomial bases with the first monic irreducible of the specified degree in lexicographic order, found by trial division in time polynomial in the field size. Existence also follows by taking the roots of $x^{2^s}-x$ in a splitting field. They form a field of size $2^s$ by Frobenius and separability, and elements of degree $<s$ lie among the roots of $x^{2^j}-x$ for proper divisors $j$ of $s$, fewer than $2^s$ in total. The Vandermonde claim follows by the polynomial root bound applied to the transposed system. No field-size assumption on the proof is used.

**Repetition convention.** We may concatenate $b_0$ independent copies of the $L$ buckets in each group, using the direct product code, testing each copy with the **same** seed, and taking the OR over all its buckets in all copies. $Q$ uses the original length $D$, regardless of $b_0$. Lemma 1 still holds by selecting just one unequal copy per unequal group to witness success. The new side length in bits is $D^*=b_0D$ and the loss in the log of the code size is at most $b_0\lambda$. Each physical bit still occurs only once in each such test.

## 3. Explicit equations and input width

Use these two collections of disjoint physical data. Set $k=n^2$, $L=n^2$ in both. Subscripts $I,O$ distinguish their parameters.

| collection | groups $m$ | half-bucket $d$ | base length $D$ | repetitions $b_0$ | total $D^*$ | shift choices |
|---|---:|---:|---:|---:|---:|---|
| Inner | $k$ | $n^3$ | $n^5$ | $n^{33}$ | $n^{38}$ | separate per bucket |
| Outer | $RQ_I^2$ | $n^{32}$ | $n^{34}$ | $1$ | $n^{34}$ | one per group |

Set $R=n^{12}$. Use the smallest powers of two $Q_I\ge4k n^5$ and $Q_O\ge32m_O^2 n^{34}$, respectively. The latter leaves room for the interpolation in §8. Index outer groups by $(h,s)$ where $h$ is an inner seed and $1\le s\le R$. Each such set of $R$ groups will be called the copies of $h$. Orientations in both collections are free per pair. The following rules generate the list, including the selector equations.

1. Use Boolean controls for each shift and each orientation. For example take $\log_2(2d)$ raw bits, translating the zero shift to the first nonzero shift. Compute one-hot bits $\sigma_v$ of the resulting choice. For each parity test needed in Lemma 1, supply a separate pin at each physical position giving the seed bit at the corresponding logical pair index. For each binary check (2) on each of the **two sides of every outer group**, supply separate pins giving its coefficients on physical positions, zero on the wrong side. A pin is a function only of controls. Concretely, for each possible shift, look up the fixed pair index and the coefficient, use the specified orientation bit if testing a side, AND with $\sigma_v$ and XOR the choices. Implement all these selector circuits by fresh gate variables and separate equations $z+ab$, $z+a+b$, $z+1+a$ or $z+a$ for AND, XOR, NOT or copy, allowing constants. Use copies for distinct pin occurrences. These gates see no data, $u$ or $T$ below. The equations force exactly the indicated values on the cube. Every choice used in the proof has a consistent completion.
2. Include the outer code tests just specified as equations. Each is a sum of products of a pin and a physical data bit. **No inner code checks are required as equations.** The inner code will only select a submatrix. Inside any $A_{ih}$ formula compute each bucket parity by the same pin-times-bit rule. The two endpoints have the same coefficient for a difference test.
3. Use additional Boolean inputs $u,T_1,\ldots,T_k$. For each inner seed $h$ form the mask
   \[
                 M_h=1+B(u)\prod_{j=1}^k(1+T_j A^I_{jh}).           \tag{3}
   \]
   For each outer group $i=(h,s)$ and nonzero shift $v$ include the equation
   \[
       F_{iv}=\sigma_{iv} M_h
                 \prod_{\text{buckets of }i}\,
                 \prod_{\{a,a+v\}}(1+x_a+x_{a+v})=0,               \tag{4}
   \]
   with each unordered pair once and the bucket index implicit in $x$. Thus on Boolean data and consistent controls only the selected shift can contribute, with value $E_i M_h$. This last statement holds with $u,T$ still formal.
4. For each outer seed $h'$ include
   \[
                        G_{h'}=\prod_i A^O_{ih'}=0.                  \tag{5}
   \]
   Finally include $B(X_j)=0$ for every original variable, controls and selector gates included.

Only the displayed main equations and selector and code equations have main placeholders. In particular the parities, the bits $A$, the equalities $E$ and the masks have **no data-dependent gate variables**.

**Unsatisfiability.** On the cube each mask is one. If some outer group is equal, (4) fails at its chosen shift. Otherwise the code equations and Lemma 1 give an outer seed for which (5) fails. If any control computation or check was incorrect there was already a violated equation.

**Width audit.** A sum of pin-times-bit terms has width three. Read pin and bit consecutively and keep a row $(1,S,\text{scratch})$, setting scratch to the pin and adding bit times scratch to $S$. A pair factor in (4) has width two. Products on disjoint variables concatenate scalar-output programs, contracting constant boundaries. Adding one uses at most one extra state by direct sum. Thus $1+$parity has width at most four, the OR of bucket parities at most five, $1+T_j A^I_{jh}$ at most six, and (3) at most seven. The factors in (4) use disjoint variables within that equation, including the single outer selector and the inner pins. Equation (5) has width at most five. Local gate equations are sums of at most three products of univariates, and Boolean axioms have width one. These same expressions are polynomial-size formulas, even with a binary multiplication tree. Reusing a pin across different equations would be harmless. Distinct pins within each equation avoid any repeated read. All widths refer to the input polynomials themselves before satisfying the selector equations.

Use a list of formulas with binary variable indices, or their programs omitting identity layers. For a coarse size check, $Q_I<8n^7$, $m_O<64n^{26}$ and $Q_O<2^{18}n^{86}$. The number of outer parity pin occurrences is $O(Q_O^2 m_O D_O)=O(n^{232})$. Code checks use $O(m_O d_O\rho_O\log L)$ rows of length $2D_O$. Each pin uses $O(d_O\log(2d_O))$ or fewer gates. There are $O(m_O d_O)$ equations (4), each with $O(D_O+kD_I^*)$ formula nodes up to a constant factor. These estimates also cover the smaller inner tests with their own selectors, and leave room for binary indices and all Boolean axioms in the stated length bound.

## 4. One choice of controls against all private orders

For the rest of the proof write $D$ for the **total** length $D^*$ and $\mathcal D$ for the corresponding product code. Thus $D_I=n^{38}$ and $D_O=n^{34}$ from now on. This choice leaves room to lose the cost of fewer than $n$ outer groups in the inner argument. Conversely $R$ outer groups have enough bits to pay for fixing the entire inner collection.

Hereafter suppose $p,w\le 2^{c n}$ with $c=2^{-16}$. Use $\ell=n^2$, which divides every bucket size. The following lemma is about physical positions alone. In particular a proof order may contain the very controls which will later choose its pairs.

**Lemma 2.** There is a single consistent control setting with the following property in all $p$ orders. Take $a$ inner groups and $b$ outer groups, with $b=0$ or $b\ge n$, and $a+b>0$. Write $V=aD_I+bD_O$. Delete all layers except the physical data of these groups. Divide the surviving order into consecutive blocks of length $\ell$. Color left endpoints red and right endpoints blue. Then
\[
              \sum_{\text{blocks}}|\#\text{red}-\#\text{blue}|
                         \ \ge\ V/(8n).                            \tag{6}
\]
The choice works simultaneously for every such set, independently of the values assigned to all deleted variables.

**Proof.** First choose shifts uniformly and independently at the granularity in the table. In the order induced on one bucket call an edge short if its endpoint positions differ by less than $\ell$. The partner of a vertex under a uniform nonzero shift is uniform among all other vertices. Thus the expected fraction of short edges is at most $2\ell/(2d-1)$, also after averaging over buckets with a common shift. Call a shift bad for this order if more than half its edges are short. The probability is at most $4\ell/(2d-1)$.

For each inner group the probability of at least $B_*/2$ bad buckets, where $B_*=n^{33}L$, is at most $2^{B_*}(4\ell/(2d_I-1))^{B_*/2}$. For the outer collection the probability of at least $n/2$ bad **groups** is at most
$\binom{m_O}{n/2}(4\ell/(2d_O-1))^{n/2}$.
Even using $m_O^{n/2}$, the base after combining factors is $O(n^{-3})$. Union over the $p$ orders and $k$ inner groups still gives $o(1)$. Fix shifts avoiding all these failures. In any indicated restriction at least $V/4$ edges are long. Both endpoints of each such edge survive, and all intervening positions from its own bucket survive, so it crosses blocks.

Now orient every pair by an independent fair coin. In a block having $s$ endpoints of crossing edges the signed imbalance is a sum of $s$ independent signs. Internal edges cancel. Its expected absolute value is at least $\sqrt{s}/2$ by the second and fourth moments $s,3s^2-2s$ and Hölder's inequality
$\mathbb E Z^2\le(\mathbb E|Z|)^{2/3}(\mathbb E Z^4)^{1/3}$ (the case $s=0$ is immediate). Since $s\le n^2$ and $\sum s\ge V/2$, the expected sum is at least $V/(4n)$. Changing a coin changes the sum by at most four. The probability of violating (6) is at most $\exp(-V/(2048 n^2))$. Indeed expose the $V$ coins sequentially. Each increment of the conditional expectation has conditional mean zero and absolute value at most four, so its conditional exponential moment at $\theta$ is at most $\cosh(4\theta)\le e^{8\theta^2}$ by convexity and the power series. Multiply the bounds and optimize Markov's inequality at deviation $V/(8n)$.

For each $a,b$ there are at most $k^a m_O^b$ sets. Summing over sizes and $p$ orders gives $o(1)$ since $V/n^2\ge(a+b)n^{32}$. This proves the lemma. A single shift for a whole outer group makes (4) easy. The $R$ copies and the larger outer bucket pay for its weaker concentration. $\square$

### Rank consequence, including extensions

Use matrices indexed by a tuple of left codewords against a tuple of right codewords on the same surviving groups. Write $H_I,H_O$ for the two code sizes, and $H_*=H_I^a H_O^b$ for the matrix side length. Fix the other original variables and all main placeholders to scalars in a field containing $\mathbb F_2$. The original Boolean placeholders of live bits are zero. Other original Boolean placeholders are scalars. All extension definitions are substituted.

In one ordinary program, expanding the product at block boundaries costs at most $w^{2V/n^2}$ terms. Each term is a product on disjoint blocks and on the full cube has rank at most $2^{V-V/(16n)}$. Indeed a block of imbalance $v$ has rank at most $2^{(\ell-|v|)/2}$ by its smaller dimension. Tensor products multiply ranks, and subsequently restricting rows and columns to codewords cannot increase rank.

For each extension record the two binary parities of the **live** data entering its two affine forms. At fixed values of these $2t$ parities, every extension and any extension Boolean placeholder is a scalar, inductively even in a chain. Insert the indicator of the recorded values. Its rank is at most $2^{2t}$ since each parity test is a sum of a row and a column function, and entrywise products multiply rank upper bounds by expanding outer products. Summing over records costs another $2^{2t}$. This uses the binary coefficients of the definitions, and is valid with nonbinary scalar specializations of the other variables. It has no dependence on the degrees of the labels.

In particular for $t\le n$ a specialized sum, with or without one extra constant, has rank at most
\[
     1+p\,2^{4t} w^{2V/n^2}2^{V-V/(16n)}
                  \ \le\ H_*\,2^{-V/(32n)}.                       \tag{7}
\]
For the last inequality use the relative code loss $O(\log^2 n/n^2)$ in both collections and $V\ge n^{34}$. The same estimate applies after fixing an arbitrary common codeword on each of any other groups. No control of the order of the scalar layers is needed. This is a binary specialization of the idea behind [Track 47, `extOrder_compile`](../../../RhoFloor/Frontier/Track47ExtRoABP.lean). Keeping one global parity record avoids paying an extension cost at every block.

For a subset $S$ of the groups in a matrix write $E_S=\prod_{i\in S}E_i$, with $E_\varnothing=1$. Entrywise multiplication by $E_S$ leaves a block diagonal matrix, one block for each choice of common words on $S$. If the remaining groups have total side length $V$ in bits and (7) applies on those groups, the resulting rank divided by the original side length is at most $2^{-V/(32n)}$. This remains true for sums by adding the bounds. When *all* groups are fixed by equality the normalized rank is exactly the fraction of nonzero diagonal entries.

## 5. A missing set of copies forces low rank on the outer matrix

Use the controls of Lemma 2, with their consistent gates. At Boolean data and scalar $u,T$ put
\[
 P(u)=1+\bar C(X,0,B(X)).                                           \tag{8}
\]
Here the zero tuple includes the pins' gate equations, checks, (4) and (5). Dependence on the data and $T$ is suppressed. We retain the true Boolean placeholders even when $u,T$ are off the cube. The identities may be specialized over any overfield since they are formal.

Fix the inner data and the scalars for now. Suppose $M_{h_*}=0$ for some inner seed. On the outer code matrix let $J$ be the $R$ copies of $h_*$ and $U$ all $m_O$ groups. Define
\[
 W=1+\prod_{i\in U}(1+E_i)=\sum_{\varnothing\ne S\subseteq U} E_S .
\]
It is one exactly if at least one group is equal. There **all** (5) vanish, as do the code checks. For an abstract bit tuple $b$ on $U\setminus J$, let $C_b$ be the certificate with only the selected (4) placeholders on these groups set to $b_i M_{h(i)}$, the remaining main placeholders zero, and the same Boolean placeholders as in (8). In particular $P=1+C_0$. With $b=E|_{U\setminus J}$, (1) gives $C_b=1$ wherever $W=1$.

The function $b\mapsto C_b+C_0$ has zero constant term in its unique multilinear expansion on the bit cube. Thus pointwise on the entire outer matrix,
\[
        W P=\sum_{\varnothing\ne S\subseteq U\setminus J} E_S D_S,
 \qquad D_S=\sum_{V\subseteq S} C_{{\bf1}_V}.                        \tag{9}
\]
Indeed the subset sums invert themselves in characteristic two, since any proper Boolean interval has even size. Each nonempty $E_S$ makes $W$ redundant. This is expansion in **equality bits** with all coefficients still allowed to depend on all data. No bound on the degree in a placeholder is implicit.

Every $S$ on the right misses at least $R$ groups. Every $C_{{\bf1}_V}$ in the subset sum has **scalar main** placeholders once the inner data and parameters are fixed. By (7) and block diagonality,
\[
    \frac{\operatorname{rank}(W P)}{H_O^{m_O}}
        \le 3^{m_O}2^{-R D_O/(32n)}
        \le 2^{-n^{45}/64}.                                        \tag{10}
\]
Juxtaposition of data matrices denotes entrywise multiplication, except for ordinary matrix powers explicitly used to check invertibility. The factor $3^{m_O}$ includes the cost of every subset expansion. In (10) $R D_O/n=n^{45}$, whereas $m_O=O(n^{26})$.

It matters that we **retain $W$**. Expanding its left side and trying to extract the full outer diagonal would require a saving when only one outer group remains. An order can protect exactly that group by reading its pairs together. Yet $W$ itself has rank at least $H_O^{m_O}-1$. Writing $\mathbf J$ for an all-ones matrix of the appropriate size, we have
\[
                W=\mathbf J+(I+\mathbf J_{H_O})^{\otimes m_O}.
\]
Since $H_O$ is even, $(I+\mathbf J_{H_O})^2=I$. Adding the rank-one term to an invertible matrix loses at most one in rank.

## 6. A common matrix at exponentially many roots

Let $I=[k]$ index all inner groups. On the full matrix of side $H=H_I^kH_O^{m_O}$ define
\[
                 \mathcal M(u,T)=E_I\,W\,P(u).                      \tag{11}
\]
Superscripts on equality indicators are suppressed when the index set specifies the collection. Fix any nonempty $A\subseteq I$ and scalars with
\[
              B(u)=z_A=\prod_{j\in A}(1+T_j)^{-1},                  \tag{12}
\]
where the denominators are nonzero. We claim
\[
                   \operatorname{rank} \mathcal M(u,T)
                              \le H\,2^{-n^{36}}.                   \tag{13}
\]

First replace $E_I$ in (11) by
\[
                E_{I\setminus A}\prod_{j\in A}(1+E_j).
\]
For every fixed pair of inner tuples where this is one, the differing groups are exactly $A$. By Lemma 1 with repetitions there is an inner seed $h_*$ for which $A^I_{jh_*}={\bf1}[j\in A]$ for **all** $j$. Hence (12) kills (3). The seed may depend on both tuples. Apply (10) separately to each outer block, paying even for $H_I^{2k}$ blocks. Normalized by $H$ the rank is at most $2^{kD_I-n^{45}/64}$, since $kD_I=n^{40}$.

On expansion, the replacement contains $E_I$ once. Every other term has at least one free inner group. We bound their ranks using the original expression (8), without substituting any data-dependent main placeholders. Expand $W$ on those other terms. Each resulting matrix is $E_S E_{S'}P$ for a proper inner subset $S$ and an outer subset $S'$. In blocks fixing the common words, write $a=k-|S|\ge1$ and $b=m_O-|S'|$. If $b=0$ or $b\ge n$, use (7) on the joint set of remaining groups. If $0<b<n$, fix both sides of the remaining outer groups in all possible ways and apply (7) just to the inner groups in each submatrix. Summing submatrix ranks costs at most $H_O^{2b}$, or $H_O^b$ after normalization. In all cases the normalized rank is at most
\[
                   2^{n D_O-D_I/(32n)}
                      =2^{n^{35}-n^{37}/32}.
\]
There are at most $2^{k+m_O}$ terms. Together with the first bound this gives (13) for all sufficiently large $n$. This explains both length choices and why the inner seed count had to stay small when the inner data grew.

## 7. Interpolation with unbounded labels

We need a common small *space* of univariates for the entire matrix, without a degree cutoff. Write the two affine forms of each definition as a sum of its linear part in $T$ and a form in the other original variables and prior extensions. Impose the at most $2t$ homogeneous linear equations making all those $T$ parts zero. By binary elimination there is a set $J_0$ of at least $k-2t$ free coordinates. Leave those $T_j$ algebraically independent and substitute binary linear forms in them for the rest. Denote the rational function field in the free coordinates by $K_0$. Setting all free coordinates to zero still sets all $T$ to zero. This is a substitution in the proof, with no change to the instance.

At any matrix entry the two input forms at each gate now see at most two binary constants from the fixed Boolean variables in addition to $u$ and earlier gate outputs. Consequently the whole vector of substituted extension values, as polynomials in $u$ over $\mathbb F_2$, has at most $2^{2t}$ possible versions across the matrix. This includes chains of arbitrary quadratic depth within the gate count. Any extension Boolean placeholders take the corresponding determined values. Apart from these layers only the $u$ and $B(u)$ layers depend on $u$. Expand a program at these at most $2+2t$ special matrices, choosing a row and a column index at each. The intervening products depend on the data and free $T$ but are independent of $u$. Thus all entries of (11) belong to the $K_0$-span of **one** list of binary univariate polynomials of cardinality at most
\[
                 h_0=1+p\,2^{2t} w^{4+4t}.                         \tag{14}
\]
The extra one covers the constant. The estimate uses all possible records, even those impossible for a particular row. There is no expansion into individual powers of an extension in this argument.

Each binary polynomial in $u$ has a unique expression $f_0(Z)+u f_1(Z)$ with $Z=u^2+u$. Reduce by $u^2=Z+u$ for existence and compare even and odd leading degrees for uniqueness. Apply the linear map $f\mapsto f_0$ entrywise to get $\mathcal M_0(Z,T)$. Its entries belong to the scalar extension of a binary subspace of dimension $h\le h_0$. For each nonempty $A\subseteq J_0$ take both roots $\alpha,\alpha+1$ of (12) in an algebraic closure. Then
\[
 \mathcal M_0(z_A,T)=(1+\alpha)\mathcal M(\alpha,T)
                               +\alpha\mathcal M(\alpha+1,T).       \tag{15}
\]
By (13) it has rank at most $2H\,2^{-n^{36}}$. Field extension preserves matrix rank, by minors.

For clarity, *any* $h$ distinct points $z_A$ give invertible evaluation on this subspace over $K_0$. In the independent variables $v_j=(1+T_j)^{-1}$ these are the distinct monomials $\prod_{j\in A}v_j$. Take a binary basis with strictly increasing degrees by leading-term elimination. Sort the points in increasing lexicographic order of exponent vectors. In the determinant of the evaluation matrix, the unique largest monomial uses the leading terms and pairs increasing degrees with increasing exponent vectors. Swapping an inversion increases the exponent sum by a positive integer times a lexicographically positive vector. Any lower term strictly decreases it, since the points are nonconstant monomials. Hence the leading coefficient survives in characteristic two. This argument includes sparse labels consisting entirely of Frobenius powers.

Under our assumptions $\log_2 h_0\le 1+cn+2n+(4+4n)cn<k/2$ eventually and there are $2^{k-2t}-1$ or more usable points. Interpolate the **evaluation at zero** by a common scalar combination of $h$ evaluations, the same combination for every entry. For $h=0$ the matrix is already zero. The coefficients of this combination can depend on the label space and on the free parameters, since all the sampled rank bounds hold over the same algebraic closure. Thus
\[
            \operatorname{rank}\mathcal M_0(0,T)
                        \le 2h H\,2^{-n^{36}}<H/2 .                 \tag{16}
\]
The entries on the left are polynomial in the free coordinates. Their rank cannot increase at $T=0$, by vanishing of minors, regardless of poles in the interpolation coefficients. But $\mathcal M_0(0,0)=\mathcal M(0,0)=E_I W$ by the zero-placeholder identity in (1). Its rank is at least $H_I^k(H_O^{m_O}-1)>H/2$. This contradiction proves the theorem.

### Other extension accounting

With nonrecursive products and no extension Boolean placeholders, suppose instead that each summand has individual extension degree at most $d_e$ before elimination. Keep all $T$ independent. After fixing data, the extension monomials contribute $u$-degree at most $2td_e$ even with $T$-dependent coefficients. At the $u$ and Boolean pivot layers use their at most $w^4$ pairs of entries, so (14) can be replaced by $1+pw^4(2td_e+1)$. Indeed take extension coefficients at their unique layers before substitution, retaining only exponents through $d_e$ even if higher coefficients cancelled. The rank record in (7) still costs $2^{4t}$. For example the same bound on $\max(p,w)$ follows whenever $t\le n^{30}$ and $\log_2(2td_e+1)\le k/2$ for large $n$. This version includes the $t\log_2(d_e+1)=o(n^{2/3})$ budget for positive $d_e$. The main theorem needs no such degree parameter.

## 8. A short general proof and existence in the restricted model

Here are details establishing a circuit-size separation as well as non-vacuity. Only the **outer** code and seed generator enter the upper bound. In this section $m,D,Q,\rho$ have their outer values from §2, without repetition.

### Proof accounting

Work modulo the input equations with circuit sharing. Each asserted equality means its difference has a circuit derivation as a sum of input multiples. Addition and multiplication of equalities cost polynomial overhead by retaining a vector of multipliers per line and using
$ab+a'b'=(a+a')b+a'(b+b')$. Thus polynomially many circuit operations and applications of proved equalities give a polynomial-size linear IPS proof. A binary extension field calculation abbreviates a vector of binary calculations in a fixed basis, using its multiplication table. A formal univariate calculation of polynomial degree can be performed coefficient by coefficient by convolution.

An equality valid only on the cube must still be derived. The following details specify the Boolean reasoning costs in this convention.

* Circuit bits satisfy $B=0$ by $B(x+y)=B(x)+B(y)$ and $B(xy)=x^2B(y)+yB(x)$. A bit product tests conjunction. A disjunction $d=1+\prod(1+x_i)$ satisfies $dx_i=x_i$ and is a sum of multiples of the $x_i$ by telescoping. Under a bit condition $e$ multiply each equality by $e$, using $e^2=e$. Cases given by disjoint bits summing to one combine by addition. Conditional reasoning below never enumerates all possible joint choices of different groups.
* Any identity on $O(\log n)$ bit inputs with polynomial-size circuits and valid truth table has polynomial-cost derivation from their Boolean equations. Expand the partition of unity into all assignment indicators. On each, propagate the prescribed values through the circuit. This also permits substituting previously constructed circuit bits. In particular use the field nonzero indicator $\nu(x)=x^{Q-1}$ and the convention that $x^{-1}$ is zero on zero. Field operations, trace and inverses on a constant number of field elements can all be verified this way. For many factors use $\nu(xy)=\nu(x)\nu(y)$ iteratively. If all factors have nonzero indicator one, their product has an explicitly available inverse.
* First-position selection on a list $b_i$ uses $s_i=b_i\prod_{j<i}(1+b_j)$, disjoint with sum $\operatorname{OR}(b)$. A selected value is a sum weighted by these bits. On multiplying by $s_i$ it is the indicated value. All of these rules follow by distributivity and idempotence, with linear or quadratic many operations per list.

On consistent selectors the two logical sides and the tested parities are available as circuits. To derive each routing identity, split locally by the one-hot shift and the orientation of the relevant pair, or use the gate disjunction for a pin. The one-hot property follows by the small truth table on raw shift bits. For a fixed shift, the difference of the two routed bits of a pair is the sum of its physical bits, in either orientation. After multiplying (4) by its selector, $B(u)=0$ makes the mask one. Summing the selected equalities gives $\prod_{j<D}(1+\delta_i(j))=0$ in each group. Thus every group has a nonzero difference. The two sets of code equations give (2) for the difference, and the bucket parity in (5) is the indicated trace test. These rewrites use only local routing, linearity and telescoping products.

### Selecting nonempty buckets without enumerating supports

In each group select $\rho$ distinct nonempty difference buckets by repeating first-position selection on the unused nonempty buckets. Test nonemptiness by OR. The following proves each step succeeds with polynomial cost. Suppose $r<\rho$ buckets have been selected with one-hot vectors, and condition on failure of the next selection. All unselected differences are then zero, by the OR equations. Write $c_1,\ldots,c_r$ for the selected field labels. In any column, the sums of the selected bits $b_i$ times $c_i^s$ vanish for $0\le s<r$ by (2). For each $i$ take the linear combination with coefficients of $\prod_{j\ne i}(A+c_j)$. This leaves $b_i\prod_{j\ne i}(c_i+c_j)=0$. The factors are invertible by local cases on the two selected positions, whose equality has been excluded by the unused-bit update. Thus all differences are zero, contradicting the group equation. For $r=0$ the contradiction is direct. This derives zero for the failure bit at each step. One-hot sums, the updated unused list and the displayed products require only polynomially many operations. Also select one nonzero position in each selected bucket.

### Two interpolations giving a seed

Write $P_{ij}(A)$ for the polynomial of selected difference bucket $j$ in group $i$ as in Lemma 1. For every nonempty $S\subseteq[\rho]$ put $P_{iS}=\sum_{j\in S}P_{ij}$ (use $P_{i\{j\}}$ for the individual polynomials). Each has a coefficient one at a selected position, because distinct buckets use disjoint exponents. There are $2^\rho-1<8m$ nonempty subsets per group.

We derive that for some $a\in K$ all $P_{iS}(a)$ are nonzero, in the form of an OR of explicit bit tests. Recall that $Q\ge32m^2D$ for this collection. Form $P^*=\prod_{i,S}P_{iS}$. Its degree is below $Q$. For completeness, its nonvanishing as a polynomial has a short derivation even though the leading positions depend on the data. For each factor select its highest nonzero coefficient by the reverse first-position rule. For a running product, the selected leading position is updated by adding the two positions with one-hot convolution. For each pair of positions, the coefficient at their sum is one and all higher coefficients zero, by convolution under that condition. This proves the invariant by induction with polynomial cost, since the total possible degree is polynomial. If every $a$ fails, $P^*(a)=0$ at all $Q$ points and the constant inverse Vandermonde matrix makes every coefficient zero, impossible. Equivalently the bit for total failure is zero.

Fix $a$ under its success condition. In each group put $v_j=P_{i\{j\}}(a)$, $v_S=\sum_{j\in S}v_j$, so all nonempty sums are nonzero. Let $s=\log_2 Q$ and $d_0=2^{s-\rho}$. Use the polynomial
\[
        R_i(B')=\sum_{\varnothing\ne S\subseteq[\rho]}
          v_S^{-d_0}\sum_{j=0}^{s-1} (v_S B')^{2^j}.                 \tag{17}
\]
At each field element $b$, this is a linear combination of the selected bucket parities for seed $(a,b)$ by trace linearity. Its coefficient at $d_0$ is one, since $2^\rho-1$ is odd. All higher ones vanish. In fact for $j>s-\rho$, $2^j-d_0$ is a sum of $j-(s-\rho)<\rho$ distinct powers of two. In summing $v_S^{2^j-d_0}$ include the empty subset, which contributes zero. This is summing a product of fewer than $\rho$ linear forms in the subset bits over their entire cube, hence zero. For a polynomial-cost derivation, multiply the forms one at a time in the squarefree subset basis ($2^\rho$ entries), replacing repeated subset bits by themselves. Coefficients of support exceeding the number of factors remain zero. Evaluation on each of the $2^\rho$ strings respects the updates, and every smaller support sums to zero. Frobenius linearity follows by squaring. This proves the cancellation without expanding $\rho^\rho$ terms.

Now $\prod_i R_i$ is monic of degree $m d_0<Q$. At each $b$ its value is zero. Indeed every selected parity is absorbed by multiplication by its group OR, so $R_i(b)=A^O_{i,(a,b)} R_i(b)$. Equation (5) kills the product. The inverse Vandermonde again gives a contradiction to monicity. This derives zero for each success bit of $a$ under that condition. Their OR was one, completing the polynomial-size derivation of $1=0$. All loops just used range over polynomial-size lists, with circuit sharing. No semantic proof rule for arbitrary true assertions was used.

### Existence by width one

Alternatively, on every Boolean assignment choose one violated input and attach its full literal indicator to its placeholder. The sum after substitution equals one on the cube. Divide the discrepancy from one successively by the monic $X_i^2+X_i$. Its multilinear remainder vanishes by interpolation in each bit. Attach the quotients to the Boolean placeholders. This is a formal linear certificate. Expanding into monomials gives a finite sum of width-one programs with no extensions.

## 9. Six adversarial checks

1. **Start with just one easy polynomial.** If $f$ is unsatisfiable on the binary cube, its value there is one. For a width-$w$ roABP reduce every layer $M_i$ to $N_i$ entrywise modulo $B(x_i)$. The product of the $N_i$ with its boundary vectors is the multilinear interpolant, hence one. Telescoping gives $f+1=\sum_i B(x_i)q_i$, where each $q_i$ uses preceding $N$ layers, the univariate quotient $(M_i+N_i)/B(x_i)$ and subsequent $M$ layers. This gives $Y+\sum Z_i q_i$ with $O(|X|)$ summands of width at most $w$. This exact barrier also explains the change from 39F. Equations (4) and (5) in the new list cover different cases, with every individual equation satisfiable. For (4) one can use an unselected shift, and all-equal zero data kill (5) and the code checks. Correct controls satisfy the selector equations.
2. **Use the prefix product or a split separator.** For any unsatisfiable binary list the width-two $1+\prod_i(1+Y_i)$ works on the cube, and restricting the index set gives the corresponding functional separator with all private variables retained. The [prefix control](../../../../HISTORY.md#L733) also gives the linear version with coefficients $\prod_{j<i}(1+F_j)$. On the present list the nonlinear product alone fails formally. Set all outer groups equal, choose unequal inner codewords precisely in a nonempty set, take $T=0$ and $u$ formal. Each selected (4) is $1+B(u)$, all other main equations vanish, and the product left over is $B(u)^{m_O}$. This survives every Frobenius power. Even allowing an arbitrary correction, (9)–(16) use a true identity at both roots, beyond the functional test. The prefix failure is only a check, not the lower bound.
3. **Align pairs in each private order.** A fixed physical pairing allows a product of equality tests at width two. Including one summand for each shift can protect any one outer group, so an attempted proof forcing a pointwise zero at a common outer diagonal entry fails its rank estimate. The copies, random shifts and independent orientations give (6) only in the stated ranges. Keeping $W$ intact in (10) and paying $H_O^b$ for a small remaining set in §6 avoid the false estimate. The choice of shifts and orientations is common to every root and every coefficient.
4. **Use all mixed products of main placeholders.** Truncating at the linear part would lose precisely the prefix attack. In (9) the actual selected value is $E_i M_{h(i)}$, so even a label $Y_i^{2^j}$ contributes at $E_i=1$ with its full scalar power. Products involving all surviving groups are included, and their entire cost is charged by $3^{m_O}$. The killed copies are absent even for those products. A version without the masks would leave no missing group and the full intersection could have rank one in normalized units.
5. **Add quadratic gates and use the pivot through them.** Counting only the main $u$ layer is unsound. For example a gate $(u+T_1)(1+T_2)$ can send an arbitrarily high power of a mixed expression into one label. The binary records give (7) after scalar substitution. For (14) the common kernel of the gate inputs' $T$ parts is essential to the stated small-space argument. The surviving free coordinates still index exponentially many masks. Both the gate layers and possible gate Boolean layers are charged. There is no claim for unboundedly many free definitions or for arbitrary dense quadratics presented as single gates.
6. **Hide the correction in Frobenius powers or a univariate annihilator.** On Boolean centers squaring preserves all values and can destroy the desired formal coefficients. Indeed any finite list of constant sample points could be evaded by a single high-degree label. Here the samples $z_A$ are distinct monomials in independent rational functions, the label basis is binary, and both preimages under $B$ are used in (15). Leading-term elimination handles even purely additive labels. The minors in (16) are specialized only after obtaining a polynomial matrix of low rank. Direct substitution into rational interpolation coefficients at $T=0$ would risk division by zero.

## 10. Comparison and scope

* **Local 37F**, commit `92e8e89458746c85798b8dc8f884e397ca1a36f6`, §§2–4 and 6. Its binary-value restriction uses distinct reciprocal values and pays for a specialized degree. The affine-extension example there uses additive polynomials to defeat free-degree width. Here the exponent comes from many block imbalances as well, but the reference matrix is an equality union, and no reciprocal on the binary cube is needed.
* **Local 39F**, commit `05f7b9ec77aebf8fd2c07e86f91d93a86ff28831`, §§4 and 6. Its leading-monomial evaluation argument motivates §7. Its single input is hard by the same test applied to the input. Splitting the old decoding circuit into gate equations would give new data layers to the proof. The present approach uses a list of parity tests, with only control-dependent pins exposed. The missing-copy identity and the two matrix levels replace that decoder. The lower bound applies to the placeholder certificate, with the input widths verified separately for every axiom.
* [Forbes–Shpilka–Tzameret–Wigderson, Theory of Computing 2021](https://theoryofcomputing.org/articles/v017a010/), Corollaries 5.15 and 7.3. The former uses a functional inverse for a lifted cubic over suitable large characteristic. The latter already gives a nonlinear any-order single-roABP lower bound via hard multiples for the product of pair factors and a weight equation in characteristic greater than the variable count. That product is itself hard. Here the sum bound and the input widths are simultaneous.
* [Elbaz–Govindasamy–Lu–Tzameret, 2506.17210v1](https://arxiv.org/abs/2506.17210v1), Theorems 24, 46 and 49 and Corollary 43. Their finite-field results include multilinear low-depth bounds in characteristic at least five and roABP-IPSLIN′ placeholder bounds. The functional obstruction for a small single input is consistent with check 1. We use several easy inputs and the off-cube identity. Their CNF transfer has additional simulation hypotheses, which are not used here.
* [Chatterjee–Ghosal–Mukhopadhyay–Sinhababu, FSTTCS 2025](https://doi.org/10.4230/LIPIcs.FSTTCS.2025.22), Theorems 1.6, 4.8 and A.5. Independent orders already occur in their sum-of-roABPs IPSLin′ lower bounds, including positive-characteristic variants. Our argument keeps all powers and mixed products, works over the binary field and charges extensions explicitly.
* [Hakoniemi–Limaye–Tzameret, 2605.04544v1](https://arxiv.org/abs/2605.04544v1), Theorems 9 and 18. Their span-program interpolation gives a genuine CNF result for roABP-IPSLIN over any field with a common order. Their CNF conclusion is stronger on input syntax. Here orders can differ and dependence on placeholders is unrestricted. The controls do not justify adding gate variables for the data tests or for the mask products. A conversion to a bounded-arity system preserving the lower bound remains open in this argument.

The comparison concerns the stated models and versions. No priority claim, lower bound for general IPS, or implication separating NP from coNP is intended.

## 11. Reproduction

From the repository root run

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B rhofloor/sketches/blueprints/seam_40f_easy_input_fixed_f2_ext_roabp_ips/probe_seam40f.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -O -W error -B rhofloor/sketches/blueprints/seam_40f_easy_input_fixed_f2_ext_roabp_ips/probe_seam40f.py)
```

The [probe](probe_seam40f.py) uses integers, exact fractions and binary fields. Checks raise explicitly under either interpreter setting. The two runs give identical output ending in `Seam 40F PASS`.

* At $L=8,d=2,\rho=3$ the code has 256 words. All 65,536 pairs of differences have a common detecting seed, and the largest single miss fraction is $41/512$. Routing checks cover 28,672 bucket assignments with shifts and orientations. For two sample differences the first product in §8 has degree 48 and 2,046 successful field points out of 2,048. The trace products are nonzero at 1,664 points at the chosen first coordinate.
* Three orders include one aligned with a whole group. All 33 tested restrictions retaining at least two groups have a positive width-two rank saving of at least 29 bits. A separate four-group equality matrix has rank 256. With two copies missing, four nonlinear tests in (9) have ranks 16, 16, 20 and 20.
* The small two-level example uses three masks, each missing a different nonzero difference of a four-word subcode. It checks the specialized certificate on Boolean data with a scalar pivot. The four ranks for the exact inner difference patterns, starting at the zero pattern with Boolean pivot, are 128, 32, 32 and 48. This illustrates the first step of §6. At this scale the full asymptotic saving after expanding proper intersections is not asserted.
* All 1,365 four-point evaluation determinants on the 15 nonconstant squarefree monomials in four variables are checked for a basis including degree 65,536. There are 64 two-root interpolation checks, 4,096 chained extension evaluations, a formal prefix residual and correction, and integer checks on the exponent inequalities at four powers of two. These finite tests do not establish the universal or asymptotic statements.
