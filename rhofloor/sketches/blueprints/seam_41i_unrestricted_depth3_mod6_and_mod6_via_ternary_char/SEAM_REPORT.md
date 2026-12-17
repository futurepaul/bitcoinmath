# Seam 41I · Unrestricted modular conjunctions and the ternary alphabet

Stage 1. [Exact probe](probe_seam41i.py). Logs are base two except for $\ln$.
The explicit function used for the unrestricted bound is
\[
 W(x,y)=\sum_{i=1}^m x_i y_i\bmod 5,\qquad
 T_A=[W\in A],\qquad x,y\in\{0,1\}^m.
\]
Here $\varnothing\ne A\subsetneq\mathbb F_5$ is fixed. In particular $A=\{0\}$ gives binary inner product mod 5. Five running states suffice after reading the bit pairs, so the function is in P. One can ignore a last unused bit at odd input lengths.

## What is proved

A circuit forms
\[
 S=b+\sum_{j=1}^s w_j E_j\bmod 6,\qquad
 E_j=\bigwedge_i [L_{ji}(x,y)\bmod 6\in A_{ji}].
\]
Each $L$ is integer affine. Each $A_{ji}$ is an arbitrary subset of the six residues, including singletons and their complements. The output is $[S=0]$ or $[S\ne0]$. The bias allows any singleton or its complement at the top. Repeated and negated literals, constants, bottom sharing, arbitrary fan-in and arbitrary integer top weights are allowed. Negating a middle output in the sum only changes weights and bias. Empty AND means true. We charge **only the number $s$ of middle ANDs**. There is no bound on the total number of distinct bottom tests, on either projected bank, or on any local rank. A bottom signal bypassing the AND layer can be charged as a singleton AND. The model is nonuniform. We do not claim arbitrary top accepting sets.

* **Unrestricted composite top.** Put $\pi=1-|A|/5$ for a zero top and $\pi=|A|/5$ for a nonzero top. Under independent uniform bits the error is at least
  \[
     \min\{\pi,(1-\pi)/2\}-
         O\!\left(\frac{\log(2m(s+1))}{\sqrt m}\right).                 \tag{1}
  \]
  Thus exact computation requires $s=2^{\Omega(\sqrt m)}$. This holds even at error below the displayed cutoff by a fixed positive gap, also for randomized circuits by fixing coins. At $A=\{0\}$ the two cutoffs are $1/10$ and $1/5$ respectively.
* **One prime.** With the same unrestricted bottom and middle, a single MOD$_2$ or MOD$_3$ top needs $2^{\Omega(m)}$ middle gates for exact computation. More generally the proof gives a rank tradeoff at exponentially small error.
* **Single alphabet.** For the phase of binary inner product the pointwise ternary-word problem has a $2^{\Omega(\sqrt m)}$ lower bound at error $2^{-12}$, even allowing arbitrary separated summands. For the symmetric phase $\theta^{|z|}$ a sum of $K=2^{o(n)}$ words makes at least $2^{n-o(n)}$ errors, and no nonzero multilinear polynomial of degree at most $\lfloor n/8\rfloor$ in characteristic two can vanish on all those errors. We also give a sharp obstruction for tensor products of block substitutions. **The constant-error symmetric problem and the unrestricted circuit lower bound for symmetric MOD$_5$ remain open here.** The IP theorem uses the alternative explicit target.

The IP claims use the character-table rigidity theorem of Cao–Qi–Wang (CQW) as an external preprint input. The symmetric arguments in Loops 1–3, apart from the discussion of the rectangle method, are elementary. Loops 4–6 give the complete transfer from the stated rigidity input. No conclusion for all depths of $\mathrm{AC}^0[6]$ follows.

## Loop 1 · Check the field and the two small-cost shortcuts

The outstanding alphabet in Seam 40I, Loop 6, equation (8), is
\[
     f(z)=\sum_{j=1}^K c_j\prod_{i=1}^n u_{ji}^{z_i},
       \quad u_{ji}\in\mu_3,\quad c_j\in\overline{\mathbb F}_2,
       \qquad g(z)=\theta^{|z|},                                  \tag{2}
\]
with $\theta$ of order five. In characteristic **three**, $X^3-1=(X-1)^3$, so there is only one such letter. It is characteristic **two** that has the three distinct letters (already in $\mathbb F_4$), and $\mathbb F_{16}$ contains both alphabets. The opposite projection has parity letters in characteristic three. By a pointwise approximation we mean a distribution of sums, each of at most $K$ terms, satisfying the error guarantee separately at every input. This implies a fixed sum at the same average error under any one input law by averaging. The reverse implication is unnecessary. In 40I a polynomial-size symmetric circuit would give $\log K=O(\log^2 n)$ at error $2^{-12}$ after a constant-factor reduction of input length. This is the parameter range to test.

**Finite control.** The two terms
\[
 E_0=\bigwedge_i[3z_i=0\bmod6],\qquad E_5=[|z|=5\bmod6]
\]
are disjoint. Their sum with a nonzero top computes symmetric MOD$_5$ through $n=9$ and misses weight 10. The second term uses just the parity and one ternary weight reading. No small-length extrapolation is used below.

**Try pinning the high-rank terms.** Here is the pure ternary version of the obstruction in 40I, Loop 4. For large multiples of 100, take $100n$ independent groups of $r=n/100$ uniform ternary affine equations. There is a choice with $n^2$ distinct coefficient vectors up to scaling and each group of full rank, such that on *every* nonempty fiber of $d=\lfloor n/10000\rfloor$ or fewer mod-six affine readings, fewer than $n/100$ groups fail the following test. A passing group accepts between 1 and $2|Q|3^{-r}$ points on the fiber $Q$ and cannot be represented there by a depth-$d$ affine query tree. An affine query here reads a residue modulo six, including reductions to either prime and raw bits.

For the proof use sums of polynomials times letter words as in (2) in characteristic two, or with $\mu_2$ in characteristic three. The cost is $\sum 2^{\deg P}$ for the multilinear polynomials $P$ of the nonzero summands. Costs add and multiply as upper bounds. A reading indicator costs at most 8 by interpolation of the characteristic-$p$ residue (degree $\le p-1$) and the $6/p$-term character expansion of the other residue. This expansion follows from summing a finite geometric series. Thus a depth-$d$ tree costs at most $48^d$, and a fiber costs at most $8^d$.

A nonzero function of cost $C$ has support fraction at least $2^{-6\ln C}$. At a bit choose the letter $a$ of maximum total cost and contract to $F_1-aF_0$. If nonzero, this reduces cost by a factor at most $1-1/6$ because matching polynomials lose one degree or disappear. The support fraction increases by a factor at most two. If zero, keep $F_0$, preserving the fraction since $a$ is nonzero. Finish at a nonzero scalar after at most $6\ln C$ nonzero contractions. This proves the support claim.

A fixed nonempty fiber $Q$ has size at least $2^{n-6d\ln 8}$. For one group the expected number of hits is $\mu=|Q|3^{-r}\ge 2^{0.96n}$ and the variance is at most $\mu$. At two distinct Boolean points, one differing coordinate and the bias make the pair of values jointly uniform in each equation. The chance of zero hits or more than $2\mu$ hits is at most $1/\mu$. Independence across groups and padding the pins by constants bound the failure probability by
\[
   6^{(n+1)d}\binom{100n}{n/100}2^{-0.96n^2/100}=o(1).
\]
Rank defects and zero or proportional rows cost at most $100n\,3^{r-n}+O(n^4 3^{-n})$ by union bounds over dependencies and row pairs. For a passing group a putative tree multiplied by $[Q]$ has nonempty support of fraction at most $2\cdot 3^{-r}$, contradicting the lower bound $2^{-6d\ln(8\cdot48)}$. Ternary equations are legal by multiplication by 2. This also handles adaptive transcripts. It rules out a particular simultaneous simplification, without constructing a circuit for the target. In Loop 5 we instead allow omissions on a set of small **unconditional** measure, separately for each term.

## Loop 2 · Block substitutions, arbitrary pencils and the rectangle budget

Try to pull (2) back to a matrix on $m$ independent bit pairs. A single linear pencil $A+tB$ of any dimensions cannot have rank at most one at all three letters and higher rank at $\theta$, since each two-by-two minor has degree at most two. More generally a linear map on a block truth table gives entries multiaffine in its letters. Each minor has individual degrees at most two. Iterating univariate interpolation on the three-point grid gives the identical obstruction for any block size.

Here is a quantitative version when the lift has to carry pointwise errors. Work in characteristic two. For each of $m$ disjoint blocks of arbitrary length $b_i$ apply a linear map from block truth tables to $2\times2$ matrices. Tensor the maps and assume that every target block maps to an invertible matrix with all entries nonzero. For each block let $c_i$ be the mean over its four cells of the number of nonzero input coefficients in the corresponding linear functional. Write $C=\prod c_i$. Then $C$ is exactly the mean number of input values read by an output entry. The direct union bound transfers pointwise error $\epsilon$ to mean entry error at most $C\epsilon$.

For a block reading just one value per cell, write the matrix entries as nonzero scalars $d_{ab}$ times word evaluations at strings $z_{ab}$. Set
\[
      D=z_{00}+z_{11}-z_{01}-z_{10},\qquad
      \lambda=d_{00}d_{11}/(d_{01}d_{10}).
\]
On the uniform word with frequencies $v\in\mathbb F_3^{b_i}$ and primitive third root $\omega$, rank one means $\lambda\omega^{v\cdot D}=1$. If $D=0\bmod3$, then $D=0$ over the integers because its entries lie in $[-2,2]$. Target invertibility forces $\lambda\ne1$ then. Otherwise the dot product is uniform. Thus the probability of rank two is **at least $2/3$**, attained for $z_{ab}=ab$, $d_{ab}=1$. This proof allows a different gadget at each block.

Write $e$ for the number of blocks reading more than one value in some cell. Each has $c_i\ge5/4$, since every cell reads at least one value, so $e\le\log_{5/4}C$. On each such block choose a cell of minimum support $k_i\le c_i$. It is nonzero on at least a $1/k_i$ fraction of all words. Indeed extend its coefficients by zero to $\mathbb F_3^{b_i}$. The span of all translates has dimension equal to the number of nonzero Fourier coefficients, by diagonalization of the translation matrix using the invertible character table (geometric sums). A basis of translates must cover every position, so its size times $k_i$ is at least $3^{b_i}$. Therefore with probability at least $1/C$ no exceptional factor is zero. Independently, among $l=m-e>0$ other factors the number of rank-two factors has mean at least $2l/3$ and variance at most $l/4$. By the variance bound and multiplicativity of rank, for any $t>0$ a uniform word satisfies
\[
  \Pr[\operatorname{rank}\ge 2^{2l/3-t}]
    \ \ge\ C^{-1}(1-l/(4t^2)).                                    \tag{3}
\]
For bounded $C$, this rules out a general low-rank guarantee even for a uniformly twisted single word. At $C=1$ the $2/3$ rate is sharp by the attaining example and concentration. An arbitrary tensor-block lift also has some full-rank word by the minor interpolation above. These statements concern separate word estimates. Cancellation between words, correlated blocks and other error measures are outside (3).

**Price check.** In the direct twist-and-sum estimate from 40I, Loop 6.2, write $w>0$ for rectangle width at height one, $D_w=\sqrt{1+w^2}$. Even $m$ rank-one matches save just $m(D_w-1)$ relative to the maximal price $m(1+D_w)$. The direct sum of $K$ such estimates spends $(1+w)\log K$. For errors of support at most $4^m2^{-h}$ the support split at $0\le v\le1$ has cost
\[
 (2m-h)v+m(1-v+\sqrt{(1-v)^2+w^2}).
\]
It agrees with the target at zero and is convex, with derivative there $m(1-1/D_w)-h$. Hence improvement requires $h>m(1-1/D_w)$. Since $D_w\le1+w$, the entire match budget divided by $1+w$ is less than $h$. This cannot pay even $\log K\ge h$ by those rules. The calculation uses the rectangle bounds of [CQW, §2](https://arxiv.org/pdf/2612.21418v1#page=8) and the full-factor price discussed on p. 12. It is an obstruction to that estimate only.

## Loop 3 · Leave the square, then charge the errors

Let $P$ be the cyclic shift of order three. Lift $h$ on the Boolean cube to
\[
     \sum_z h(z)\bigotimes_i P^{z_i}.
\]
The local support of $I+tP$ is a six-cycle. It has rank two on $\mu_3$ and rank three at $\theta$ by its determinant $1+t^3$ and a unit two-by-two minor. Thus exact equality in (2) requires $K\ge(3/2)^n$. This escapes the demand for rank **one**. However a single erroneous coefficient gives an invertible permutation matrix times a scalar. Also the lifted target has only $6^n$ nonzeros in $9^n$ cells. Directly applying full-support rigidity here would be invalid.

**Repair by restriction.** Let $t=\lfloor\log_{3/2}K\rfloor+1\le n$ for $K\ge1$. Fix all but $t$ coordinates arbitrarily. Each term restricts to a scalar times a word, and the target to a nonzero scalar times the shorter target. Since $K<(3/2)^t$, every such face has an error. Partitioning by the fixed bits gives
\[
           |E|\ge 2^{n-t},\qquad
           \epsilon_{\rm pointwise}\ge 2^{-t}\ge\tfrac12 K^{-\log_{3/2}2}.
\]
Here $E$ is the disagreement set and the randomized inequality follows by averaging. This gives the stated $2^{n-o(n)}$ count. It permits constant error when $K$ grows.

**Repair by moments.** The next estimate also controls the linear span of the errors, which size alone does not do. For $0\le d\le n$ put
\[
 D_d=\sum_{i=0}^d\binom ni,\qquad
 B_d=3^{-n}\sum_{i=0}^d\binom ni 2^{n-i}.
\]
For *every* sum (2) and error set $E=\{z:f(z)\ne g(z)\}$,
\[
                        |E|\ge (1-K B_d) D_d.                     \tag{4}
\]
This is a lower bound on pointwise randomized error too after division by $2^n$ and averaging. It uses the same frequency grid as the cycle.

Choose $t$ uniformly in $\mu_3^n$. For a fixed word the number of coordinates with $t_i u_{ji}=1$ is binomial $(n,1/3)$. Except on a fraction at most $KB_d$, every word has more than $d$ matches. For such a good $t$ and every multilinear polynomial $R$ of degree at most $d$,
\[
 \sum_z f(z)t^z R(z)=0,\qquad t^z=\prod_i t_i^{z_i}.
\]
For each monomial and word, a matching coordinate outside the monomial supplies the factor $1+1=0$. Meanwhile
\[
 \sum_z g(z)t^z R(z)=\prod_i(1+\theta t_i)\,R(q(t)),\qquad
 q_i(t)=\frac{\theta t_i}{1+\theta t_i}.
\]
This follows by factoring the sum for each monomial. All factors are nonzero. Subtracting shows that evaluation at $q(t)$ lies in the span of the evaluations at $E$ on this polynomial space.

Each coordinate of $q(t)$ is uniform on three distinct values. Independently at each coordinate choose a uniform ordered pair of different values from these three. Use the first values as base point and switch to the second ones on every subset of size at most $d$. The $D_d$ resulting evaluation functionals are linearly independent. After affine rescaling in each coordinate the evaluation matrix is the inclusion matrix on those subsets, unit triangular by size. Each individual point has the uniform product law of $q(t)$. At most $|E|$ points of this list can belong to the error span, and their expected number is at least $(1-KB_d)D_d$. This proves (4).

**No low-degree annihilator.** If a nonzero multilinear $R$ of degree at most $d$ over $\overline{\mathbb F}_2$ vanishes on $E$, the preceding identities force $R(q(t))=0$ at every good $t$. On the three-point product grid it is nonzero on at least a $(2/3)^d$ fraction. Indeed take the variables of a highest-degree monomial. Fixing all other variables preserves its coefficient, and a nonzero multilinear polynomial containing the full monomial on $k$ variables has at least $2^k$ nonzero evaluations there. Induct on $k$ using the nonzero coefficient polynomial of the last variable and at least two choices avoiding a root. Thus $KB_d\ge(2/3)^d$. By weighting the binomial sum at $1/4$, $B_d\le(3/4)^n4^d$. At $d=\lfloor n/8\rfloor$ this requires
\[
        K\ge (4/3)^n6^{-d},
\]
which is exponential since $(4/3)^8>6$. In particular, for subexponential $K$ every nonempty binary affine fiber of codimension at most $\lfloor n/8\rfloor$ contains an error, since its indicator is a product of that many binary affine tests. This restricts the possible error sets while leaving the shared-fiber obstruction of Loop 1 intact.

**Scope of the span estimate.** More precisely (4) holds for the dimension of the span of the evaluations at $E$ in place of $|E|$. For $\log K=o(n)$ this gives dimension at least $2^{(H_2(1/3)-o(1))n}$ at a suitable $d$, where $H_2(x)=-x\log x-(1-x)\log(1-x)$. For fixed $0<\alpha<1/3$ take $d=\lfloor\alpha n\rfloor$. For $0<t<1$, $B_d\le ((2+t)/3)^n t^{-d}$ by the binomial theorem. The logarithm of $(2+t)t^{-\alpha}/3$ has positive derivative at 1, so a fixed $t<1$ close enough gives exponential decay. Also $\binom nd\ge 2^{nH_2(d/n)}/(n+1)$ since $d$ is a mode at bias $d/n$ by successive ratios. Let $\alpha$ increase to $1/3$. This rate is the ceiling of the right side of (4) for $K\ge2$. Positivity requires $B_d<1/2$, hence $d\le n/3+O(\sqrt n)$ by the variance $2n/9$. For $d\le n/2$, $D_d\le 2^{nH_2(d/n)}$ by weighting subsets at bias $d/n$ (and $D_0=1$). The fraction certified by (4) can therefore be exponentially small. This does **not** exclude constant-error pointwise approximants. It also explains why an exponentially large absolute number of errors is insufficient.

## Loop 4 · Change the phase and keep the alphabet

For independent Boolean row and column inputs every pure word in (2) on their concatenation has rank one. Now the target $\theta^{W(x,y)}$ has a genuine interaction. We use the following external theorem throughout the remaining loops.

**Rigidity input.** For $r$ field coordinates put $N=5^r$, $L=\log N$. For $L\ge100$ and $1\le a\le\sqrt L/10$, over either algebraic closure in characteristics two and three, every matrix of rank at most $2^{a\sqrt L}$ disagrees with
\[
               H(u,v)=\theta^{u\cdot v},\qquad u,v\in\mathbb F_5^r
\]
on more than $2^{-9a^2}N^2$ entries. This is [Cao–Qi–Wang v1, Theorem 3.1 (5), p. 10](https://arxiv.org/pdf/2612.21418v1#page=10). Here and below $\theta$ is chosen in the field being used. The additive group has exponent five, $N$ is invertible there, and the $N$ displayed characters are distinct by testing unit vectors. We use only the character-table case for the positive theorems, including in characteristic two. The Euclidean tensor-price existence result underlying CQW is external. We have not independently verified it.

**Check of the rigidity constants.** Here is a direct derivation over the full stated $a$ range, extending the fixed-width calculation in 40I, §5.3. Use just the external [rectangle rules in CQW, Theorem 2.1 and §2.1](https://arxiv.org/pdf/2612.21418v1#page=8). For an order-$N$ matrix $M$, put copies of the row index on the two left corners of a rectangle and copies of the column index on the two right corners, with coefficient $M_{ij}$ for indices $(i,j,i,j)$ in reading order. The associated log price $P_M(h,w)$ at height $h$, width $w$ is subadditive in the dimensions and at most $L(h+\sqrt{h^2+w^2})$, with equality for $H$. The two axis prices are $w\log\operatorname{rank}M$ at height zero and $h\log|\operatorname{supp}M|$ at width zero. At fixed dimensions $2^{P_M/(h+w)}$ is subadditive in $M$, with zero value for the zero matrix.

Suppose $H=B+E$ violates the bound. Set $x=a/\sqrt L\le1/10$ and $(h,w)=(1,2x)$. Subtract $2L$ from every price. The target gains $4a^2/(1+\sqrt{1+4x^2})\ge (99/50)a^2$, since $\sqrt{1+4x^2}\le 1+2x^2$. For $B$, split off $(0,x)$ at rank cost at most $a^2$. The remaining $(1,x)$ contributes at most $2L+a^2/2$ before subtraction. Thus the gain is at most $3a^2/2$. For $E$, split off $(1/2,0)$ at support cost at most $L-9a^2/2$. The remaining $(1/2,2x)$ costs at most $L+4a^2$, so the gain is at most $-a^2/2$. The fixed-rectangle sum rule divided by the target value, with $1+2x\le6/5$ and $a\ge1$, would give
\[
       1\le 2^{-2/5}+2^{-31/15}<19/25+6/25=1.
\]
The strict bounds follow from $4\cdot19^5>25^5$ and $2^{31}6^{15}>25^{15}$. This proves the required inequality from the rectangle rules.

**Eight positions.** Use binary vectors of length eight, written as decimal bit masks with intersection size denoted by $|X\cap Y|$. In field order $0,1,2,3,4$ take
\[
       X=(0,15,51,204,240),\qquad
       Y=(0,244,179,206,47).
\]
The matrix of integer intersection counts is
\[
 \begin{pmatrix}
 0&0&0&0&0\\
 0&1&2&3&4\\
 0&2&4&1&3\\
 0&3&1&4&2\\
 0&4&3&2&1
 \end{pmatrix}.
\]
Indeed the four nonzero $X$ masks select the low nibble, the low two bits in both nibbles, their complement and the high nibble respectively. Thus $|X_i\cap Y_j|\equiv ij\bmod 5$.

Eight is minimal for direct binary inner-product encodings of this table modulo five with $X_0=Y_0=0$. Suppose the length were at most seven, padding to seven. In either list any two vectors have distance at least four. The differences of their products with the other list cover all five residues, and lie in an integer interval of length at most their distance. In one list the ten distances sum to at most $7\cdot6=42$, by counting crossing pairs at each position. If both weight parities occur, at least four distances are odd, giving sum at least 44. All weights are therefore even, and at most one pair has distance six. At least three nonzero vectors in each list have weight four. Among the four pairs $(i,j)$ with $ij=4$ at least two have both weights four, so in each such pair $X_i=Y_j$. For that $j$ let $k$ satisfy $kj=3$. Then $|X_k\cap X_i|=3$ and distance at least four forces $|X_k|\ge6$. The two different $j$ give different $k$, impossible. The minimality assertion concerns just this encoding model.

**Pointwise transfer.** With $r=\lfloor m/8\rfloor$, concatenate these masks and pad by zero. Any matrix approximation can be pulled back by separate row and column maps without raising rank. For randomized pointwise error $2^{-h}$, averaging over the field inputs fixes a sample with at most this fraction of errors. For $9\le h\le 9L/100$ choose $a=\sqrt{h/9}$ in the rigidity input. Hence the maximum sample rank exceeds $2^{\sqrt{Lh}/3}$. In particular $h=12$ excludes $2^{o(\sqrt m)}$ separated summands in either characteristic. This proves the IP version of the single-alphabet lower bound. Substituting $z_i=x_i y_i$ into (2) would lose separability, as quantified in Loop 2.

**Uniform transfer.** A fixed code submatrix could consist entirely of errors under an average guarantee. We repair that next, in a form that will also handle a partially informative prime projection.

Divide the $m$ pairs into $b=\lfloor m/8\rfloor$ blocks. Call a block active if its two strings belong to the two lists respectively. Its uniform probability is $\lambda=25/2^{16}$. Generate the active flags independently with this probability and let $r=\lfloor\lambda b/2\rfloor$. Write $G$ for having at least $r$ active blocks. By variance,
\[
          \Pr[G^c]\le 4(1-\lambda)/(\lambda b).
\]
For sufficiently large $m$, $r=\Theta(m)$ and $\Pr[G]\ge 1/2$.

Given field inputs $u,v$ of length $r$, use the first $r$ active blocks in order, or the available prefix. On block $i$ of this prefix put
\[
                  X_{u_i+\rho_i},\quad Y_{v_i+\tau_i}
\]
with independent uniform field masks $\rho_i,\tau_i$. Extra active blocks take uniform code pairs. Inactive blocks take uniform noncode pairs (the complement of the Cartesian product), and leftovers are uniform. All draws other than the separate input substitutions are public randomness. For every fixed field input the unconditional result is precisely uniform on all Boolean pairs. Conditional on $G$ the law is independent of $u,v$ and is uniform conditioned on the flag event. On $G$,
\[
        W=u\cdot v+\sigma,\qquad
        \sigma=\sum_i(\tau_i u_i+\rho_i v_i+\rho_i\tau_i)+c,        \tag{5}
\]
where $c$ is the contribution from unused pairs. For fixed coins this is a row offset plus a column offset. The value need not be public. The phase $\theta^{-\sigma}$ has rank one and each indicator $[\sigma=j]$ has rank at most five by grouping rows by their offset. This distinction is important for decoding.

For example, if a rank-$R$ matrix approximates $\theta^W$ at uniform error $\epsilon$, the mean conditional error is at most $\epsilon/\Pr[G]\le2\epsilon$. Multiply by $\theta^{-\sigma}$ and fix good coins by averaging to approximate $H$ with rank at most $R$. In particular the preceding $2^{\sqrt{Lh}/3}$ bound holds for uniform error at most $2^{-h-1}$ with this smaller $r$. This construction uses a common law in both fields.

## Loop 5 · Remove both banks before testing the projections

**First attempt.** With $B$ total bottom gates, one can approximate an AND over $\mathbb F_p$ using independent random linear tests on the vector of failed conditions. A nonzero vector passes all $t$ tests with probability $p^{-t}$, and the product of $1-L^{p-1}$ over these tests implements the check. Each bottom matrix has rank at most six by grouping rows by their partial residue. Thus the rank estimate is $(1+6B)^{(p-1)t}$. It charges $B$, and $t$ has to grow to control the union of errors. Even this and Loop 6 would yield superpolynomial **total** size. For singleton bottom equalities alone, an AND is just equality between a row label and a column label (the vectors of all required residues). A shared random hash into $k$ buckets gives rank at most $k$ and pointwise error at most $1/k$, regardless of label length. Arbitrary accepting sets need more care.

**Repair.** We prove the following uniform approximation fact, specializing 40I, §§2–3 and 5.2. For every $0<\epsilon\le1/2$ a conjunction of arbitrarily many bottom tests agrees outside a fraction $\epsilon$ of the independent fair inputs with an affine query tree of depth $O(\log(1/\epsilon))$. The constants are independent of the list and input length. There are no false positives.

Split each reading into a binary and a ternary affine reading. Keep a table with at most one reading per prime and a list of $g$ raw bit coordinates called guards. A guard is just an additional input to that table. Remove constant true tables, and end a branch with zero at a constant false table. Process types in decreasing lexicographic order of $(d,g)$ where $d$ is the number of prime readings. At $d=1$ separate the two possible primes. Initially $(d,g)=(2,0)$. The bounds on $g$ will be 0, 40 and 60 at $d=2,1,0$ respectively.

Within one type, a witness of size $r$ consists of $r$ nonconstant tables with disjoint guards and, for each present prime, 20 disjoint sets of $r$ columns on which the $r$ reading rows give invertible square matrices modulo that prime. All column sets across the primes are also disjoint and avoid all the guards. With no readings only guard disjointness is required. A subfamily still works by thinning each column set to a basis. We use two facts.

1. **A fixed witness is rarely satisfied.** Under the original uniform bits this probability is at most $\exp(-c_0r)$ for an absolute $c_0>0$. Each guard list has probability at least $2^{-g}$ to select a slice forbidding at least one tuple. These events are independent. Condition on the guard bits and retain the $h$ tables with a forbidden tuple. For $d>0$ let $a,b'\in\{0,1\}$ indicate the presence of the binary and ternary readings and $Q=2^a3^{b'}$. Every given joint reading tuple on those tables has probability at most
   \[
        Q^{-h}\big((1+\gamma^{20})^a(1+2\gamma^{20})^{b'}\big)^h,
              \qquad \gamma=\sqrt3/2.                             \tag{6}
   \]
   To see this, expand the tuple indicator by ordinary complex characters on the product of residue groups, using geometric sums. A bit with a nonzero frequency coefficient in either prime contributes magnitude at most $\gamma$, since the combined root is a nonidentity sixth root. For the 20 minors $M_j$ of a present prime $p$, the product bound contributes $\prod_{j=1}^{20}\gamma^{\mathrm{wt}(uM_j)}$ at frequency $u\in\mathbb F_p^h$, where weight counts nonzero coordinates. The selected minor columns for different primes are disjoint, even if the readings themselves overlap. The sum over $u$ of this product is at most $(1+(p-1)\gamma^{20})^h$ by Hölder, since every $M_j$ permutes frequency vectors. Other factors have magnitude at most one. This proves (6) including after guard conditioning.

   There are at most $(Q-1)^h$ acceptable tuples. The resulting base is at most $(5/6)(18/17)(19/17)<1$ since $\gamma^{20}=(3/4)^{10}<1/17$. With no readings an active guard already forbids satisfaction. Averaging over the independent guards proves the exponential estimate with a common positive constant because $g\le60$.

2. **A maximal small witness simplifies the type.** Query all its readings and every guard bit and minor column bit it uses. With witness size below $r$ this costs at most $C_0 r$ queries, say $C_0=110$. Any other table sharing a guard with the queried bits loses one. For a remaining table try to extend the 20 minors per present prime one at a time. On a given minor subtract from its new row the linear combination of the old rows agreeing there. A nonzero residual on a fresh column enlarges the minor by elimination. Fresh columns avoid the old queried bits, the new table's guards, and the earlier chosen extension columns. If all extensions succeed, maximality fails. At the first failure the residual vanishes outside these excluded bits. On the branch, the old readings and old queried bits are known. Thus the new reading is determined by these answers, its own guards and at most $20d$ extra bits. Absorb it into the table and lower $d$ by one. Biases change only the constant. With $d=0$ maximality alone gives a hitting set for the guards. All substitutions preserve the original condition on the branch. They explain $40=20\cdot2$ and $60=40+20\cdot1$.

Fix the finite ordered list of stages including the prime choices, of length $J$. At stage $i$, if there is a witness of size $r_i$, stop with zero. Otherwise apply fact 2. A table losing a reading or a guard moves to a later stage, and unrelated tables may retain their old descriptions. After all stages output the exact remaining constant. Choose positive integers
\[
 r_i=\left\lceil c_0^{-1}
       \left(\ln(J/\epsilon)+C_0\ln6\sum_{j<i}r_j\right)\right\rceil .
\]
The number of nodes at this stage is at most $6^{C_0\sum_{j<i}r_j}$. An omitted accepting input must satisfy the fixed witness at its stopped node, even when we drop the requirements for reaching that node. Each substituted table at a node is just a fixed table on affine readings and raw bits, so the unconditional estimate in fact 1 applies. A union bound gives at most $\epsilon$. Since $J$ is absolute, the recursion gives $\sum_i C_0r_i=O(\log(1/\epsilon))$. No sampling at a shared fiber, or conditioning on a possibly very atypical fiber, occurs.

For the row/column partition, every single query answer has matrix rank at most six in **either** field. Expand the accepting paths of a depth-$u$ tree. A product of rank-$r$ and rank-$s'$ matrices entrywise has rank at most $rs'$ by multiplying outer products, and ranks add as upper bounds. Thus rank is at most $36^u$. Use error $\eta/(s+1)$ per term for $0<\eta\le1/2$. Write $S_p=S\bmod p$ and $C_p=[S_p\ne0]$. Sum the approximate terms with their coefficients in $\mathbb F_p$ and raise to $p-1$. The result $\widetilde C_p$ is Boolean everywhere and satisfies
\[
       \Pr[C_p\ne\widetilde C_p]\le\eta,\qquad
       \log(2\operatorname{rank}\widetilde C_p+2)
          =O(\log((s+1)/\eta)).                                    \tag{7}
\]
No expansion of a binary polynomial into ternary words is necessary on this partition. It is the reading itself that has constant rank. This avoids a factor of $\log m$ in the rank exponent.

## Loop 6 · A projection can change from point to point

A small-error circuit may use different prime projections on different inputs. We give the quantitative argument for individual marginals, based on the translated-count decoder of 40L, §5, then use an inequality about the union.

Let $C$ be any Boolean matrix of rank $R$ in either field. Put $\mu_j=\Pr[C=1,W=j]$ under uniform bits. We claim
\[
        \max_j\mu_j-\min_j\mu_j
                 =O(\log(2m(R+1))/\sqrt m).                        \tag{8}
\]
Use the experiment (5) conditioned on $G$ and put $\nu_j=\Pr[C=1,W=j\mid G]$. This changes each mass by at most $\Pr[G^c]=O(1/m)$. The $\nu_j$ are independent of the field input. Write $\Delta=\max\nu_j-\min\nu_j$ and assume $\Delta\ge1/m$, since otherwise the conclusion follows. For true dot product $w$, the five event probabilities of $[C=1,\sigma=j]$ are $\nu_{w+j}$. Every two translates differ in sup norm by at least $\Delta/4$, since repeated addition of their nonzero shift traverses the field and at most four steps suffice from a maximum to a minimum.

Take $T=\lceil 2^{20}/\Delta^2\rceil$ independent good samples. Each event count differs from its mean by less than $T\Delta/12$ simultaneously except with probability at most $5\cdot36/(T\Delta^2)<1/512$ by the variance bound. The closest translated probability vector in sup norm to the normalized counts now determines $w$. On this event each count belongs to the same consecutive integer interval from $T\min\nu_j-T\Delta/12$ to $T\max\nu_j+T\Delta/12$, rounded outward and clipped to $[0,T]$. Its length in steps is $D=O(1/\Delta)$.

On $D+1$ consecutive nonnegative integers the functions $\binom{x}{i}$ for $0\le i\le D$ form an invertible table in either characteristic. At start zero the matrix is unit triangular. A shift by $b$ right-multiplies by a unit triangular matrix by comparing coefficients in $(1+X)^{x+b}$. The binomial coefficients are computed as integers before reduction. For a count of bits, the $i$th function is the elementary symmetric polynomial of degree $i$. Tensor five such tables to implement the decoder output $\theta^w$ throughout the box by total degree at most $5D$, assigning ties arbitrarily. Its behavior outside the box is immaterial.

For fixed coins each event matrix has rank at most $5R$ by (5). Expanding a polynomial of degree at most $5D$ in $5T$ such matrices gives rank at most $(1+25TR)^{5D}$, by choosing a constant or one of the rank-one components in each slot. Some fixed coins give error below $1/512$ on the field input matrix by averaging. CQW with $a=1$ gives
\[
         \sqrt{r\log5}<5D\log(1+25TR)
                 =O(\Delta^{-1}\log(2m(R+1))).
\]
This proves (8). Applying it to the all-ones matrix also gives $\Pr[W=j]=1/5+O(\log(2m)/\sqrt m)$.

Use (7) with $\eta=1/m$ for large $m$ and transfer (8) to $C_p$ at additive cost at most $2\eta$. With $\alpha_p=\Pr[C_p=1]$ and $B=\log(2m(s+1))/\sqrt m$ this gives, for every $j$,
\[
             \Pr[C_p=1,W=j]=\alpha_p/5+O(B).
\]
The actual union $U=C_2\lor C_3$ is $[S\ne0]$ by the Chinese remainder theorem. Its desired label $Y$ is $1-T_A$ for a zero top and $T_A$ for a nonzero top. Its desired residue density is $\pi$. Put $t=\alpha_2+\alpha_3$. True positives have mass at most $\pi\min(1,t)+O(B)$ by the union bound and the size of $Y$. False positives have mass at least $(1-\pi)\max_p\alpha_p-O(B)$ by keeping just one event. Consequently the error is at least
\[
       \pi\max(0,1-t)+(1-\pi)t/2-O(B).
\]
Minimizing the piecewise linear expression gives (1). For an exactly uniform residue these marginal inequalities alone cannot improve the cutoff. Both tests can always be zero, or on positives exactly one can fire uniformly at random while on negatives both fire together with probability $1/2$. Each individual test in the second example has conditional mean $1/2$ on every residue. This example establishes sharpness only for the marginal argument.

**Stronger repair when there is one prime.** For exact computation with a single prime top the whole Boolean answer has the approximation (7), with a possible complement costing one more rank. Keep $m-4$ bit pairs and set the last four pairs in five fixed ways giving contributions $j=0,\ldots,4$. For the exact target the resulting matrices $T_j$ satisfy
\[
       \sum_{j=0}^4\theta^{-j} T_j=
                \theta^{W_{\rm kept}}\sum_{a\in A}\theta^{-a}.
\]
The second factor is nonzero in both characteristics. The order of both 2 and 3 modulo five is four, so a polynomial over the prime field vanishing at $\theta^{-1}$ vanishes on all four nonidentity roots by Frobenius. In degree at most four it must be a multiple of $1+X+X^2+X^3+X^4$, impossible for a nonempty proper indicator polynomial. Divide by the factor. The combined approximant has rank at most five times the original and uniform error at most $2^8\eta$ by counting errors in disjoint slices of eight bits.

For the shortened inputs use $r,L$ of the uniform transfer, so $L=\Theta(m)$. Take an integer $9\le h\le9L/100$ and $\eta=2^{-h-9}$. The phase approximation then has error at most $2^{-h-1}$. Loop 4 forces
\[
          C_1(\log(s+1)+h+1)\ \ge\ \sqrt{Lh}/3
\]
for an absolute $C_1$. Choose $h=\lfloor cL\rfloor$ with fixed positive $c<9/100$ so small that $C_1c<\sqrt c/6$. This yields $\log(s+1)=\Omega(m)$. For the mixed top we only have the marginals, and the rare-error phase reconstruction in this paragraph is unavailable.

## Comparison, checks and scope

* **40I** (commit `aa3ce51`, Loops 4–6) treats the symmetric target, removes the binary bank in its restricted results and gives the unrestricted necessary approximation (2). Loop 5 above reuses its uniform witness argument. For (2), the face and moment estimates in Loop 3 still leave a gap at constant error. For IP, the independent row and column inputs give rank one for both alphabets, while the fifth-root phase still carries interaction. Transferring the IP result back by a coordinatewise product would violate this rank accounting.
* **40L** (commit `ba654d0`, §§4–6) already proves the common-distribution transfer and the two-prime marginal bound, including the $1/10$ cutoff for IP with a zero top. Its general AND-layer simulation, or the first attempt of Loop 5, already implies a superpolynomial total-size bound when every bottom gate is charged. Here the exponent $\sqrt m$ holds for the **middle count alone**, including arbitrary bottom accepting sets. The eight-position construction replaces fixed joint-type balancing by additive field masks with a rank-five offset test. The masks give a small constant rate. The price of this choice affects constants only.
* [Tomar v5, Theorems 3.3 and 3.40, Lemma 3.42](https://arxiv.org/pdf/2612.00720v5) gives exponential depth-two results for IP with bounded integer linear-form gates and for symmetric modular targets with coprime moduli. The extra AND permits an unbounded list of tests in one term. The common refinement in the periodic-piece proof can have unboundedly many blocks. The [Kronecker result, Theorem 4.2](https://arxiv.org/pdf/2612.00720v5#page=36) is relevant to the rectangle control. The IP proof here uses [CQW's character-table case](https://arxiv.org/pdf/2612.21418v1#page=10) directly. No priority claim or independent audit of the geometric foundations is intended.

The probe checks finite identities, controls, constants, examples and the decoder algebra with explicit exceptions. Both interpreter modes gave identical output, including all 65,536 small pencils, 2,736 candidate short-code row lists, the exact 80-bit witness distribution and all 30 nontrivial residue sets in each field. It does not certify the asymptotic arguments or the external spectral theorem. From this directory run both commands.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B probe_seam41i.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -O -W error -B probe_seam41i.py)
~~~
