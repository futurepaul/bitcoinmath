# Seam 37F · Nonlinear IPS for one affine equation

Stage 1 on base `8e930a5776e0155a9e57bab58bb0bee205bf45de`. [Exact probe](probe_seam37f.py). Literature identifiers and theorem numbers appear in §8. The proofs below are self-contained. These are proposed results, with no claim of priority.

## 1. Main result

Consider the binary value principle
\[
  f(x)=1+\sum_{i=1}^n 2^{i-1}x_i=0,\qquad B_i(x)=x_i^2-x_i=0.             \tag{1}
\]
Work in characteristic zero. On the Boolean cube the values are exactly $1,\ldots,2^n$. The input has linear sparsity, $O(n^2)$ bits in ordinary binary notation and width two in **every** order. Indeed the product of upper unitriangular two-by-two matrices adds their upper-right entries.

A refutation is a polynomial $C(x,y,z)$ satisfying the two **formal** identities
\[
 C(x,0,0)=0,\qquad C(x,f(x),B(x))=1.
\]
Allow arbitrary powers and products of all placeholders, including the Boolean placeholders $z_i$. A read-once oblivious algebraic branching program (roABP) multiplies matrices of univariate polynomials in successive variables, in one chosen order, between source and sink vectors. Width bounds the intermediate dimensions. Each summand can have its own order on **all** variables. Measure ordinary size with degrees charged as in FSTW21, Corollary 7.3. The inequalities below specify exactly what happens if a label of enormous degree is given unit cost.

**Theorem A.** Write
\[
 \begin{split}
 D_0&=\deg_T C(x,T,0),\\
 D_i&=\deg_T C(x_{-i},x_i=T,\ y=0,\ z=e_i(T^2-T)),\quad 1\le i\le n,\\
 D_*&=\min_{0\le i\le n} D_i.
 \end{split}                                                        \tag{2}
\]
Here $e_i$ is the $i$-th coordinate vector. These are degrees of the **sum** after specialization. All are positive. For all sufficiently large $n$ the following hold.

* One roABP of width $w$ must have $wD_0\ge 2^{\lfloor n/2\rfloor}$. For **each** $i\ge1$, $wD_i^2\ge 2^{\lfloor(n-1)/2\rfloor}$. With $D_0=1$ the first width bound is tight up to a constant factor.
* For a sum of $t$ roABPs of maximum width $w$,
  \[
       \max\{t,w,D_*\}\ \ge\ 2^{\Omega(n^{1/3})}.                      \tag{3}
  \]
  In particular a polynomial number of polynomial-width summands forces **every** degree in (2) to be $2^{\Omega(n/\log n)}$ or larger. Thus a polynomial individual degree bound on even one pair $x_i,z_i$ rules out such a proof regardless of the degree in $y$.
* The same stretched exponential size bound holds for the sum of **interval** programs defined in §3. A path can grow an interval at either end. This permits exponentially many orders per program. The bound even allows repeated access to placeholders as parameters of the edge labels, subject to (2) and the specialization condition in §3.

The field can instead have prime characteristic $p>2^n$, or be a growing extension of any fixed prime field with the coefficients in §2. The latter includes characteristic two. **Fixed $\mathbb F_2$ is excluded.** There is a width-two counterexample over the growing binary extensions if exponentially large degrees are free (§6).

**Theorem B.** Over any field, a sum of interval programs computing a function with full Boolean evaluation rank at every balanced partition of $m$ variables ($m$ even) requires $2^{\Omega(m^{1/3})}$ vertices. This also holds for the balanced coefficient matrices of a multilinear polynomial. Over infinite fields the exponent $1/3$ is sharp for this full-rank hypothesis alone, already using ordinary sums of roABPs. This does not give a matching upper bound for the particular reciprocal in Theorem A.

The main improvement in B over FLSY26, Theorem 29, is the exponent $1/3$ in place of $1/5$. The argument controls **many** disjoint parts of each path, which gives the stronger degree tradeoff in A. Section 7 even permits $o(n^{2/3})$ input coordinates per summand to be read arbitrarily often. General circuits, general syntactically multilinear ABPs, unrestricted bounded-depth IPS, nonlinear roABP-IPS on fixed-field CNFs and both headline complexity separations remain open here.

## 2. A reciprocal forced in two different ways

Use the slightly more general affine input
\[
 f=c+\sum_{i=1}^n a_i x_i
 \quad\text{with all Boolean values distinct and nonzero}.              \tag{4}
\]
This forces $a_i\ne0$. In characteristic $p$, take any $n+1$ independent vectors over $\mathbb F_p$ in an extension, for example the first $n+1$ powers starting at $1$ of a generator of degree at least $n+1$. Use the last as $c$. Independence proves both requirements.

For an explicit binary realization take $d=2\cdot3^j$ minimal with $d\ge n+1$ and reduce modulo $u^d+u^{d/2}+1$. Its roots have order $3^{j+1}$ by factoring $u^{3^{j+1}}-1$ and removing the $3^j$-th roots. The order of $2$ modulo $3^{j+1}$ is $2\cdot3^j$. Indeed $4-1$ has 3-adic valuation one, cubing a number congruent to $1$ modulo $3$ increases that valuation of its difference from $1$ by exactly one, and the order divides $2\cdot3^j$ and is even. The Frobenius orbit therefore has length $d$, proving irreducibility. Here $d=O(n)$.

### 2.1 Cauchy matrices

For any subcube, split its live coordinates into $A,B$. The evaluation matrix of $1/f$ has entries $1/(u_a+v_b)$ with the fixed contribution absorbed on one side. Both label lists are separately injective. Every square submatrix of size $h$ is invertible. A dependence among columns gives a rational function $\sum_j b_j/(U+v_j)$ vanishing at $h$ distinct row labels. Its numerator after clearing denominators has degree $\le h-1$, so vanishes identically. Setting $U=-v_j$ in that numerator forces $b_j=0$. Thus rank is exactly $2^{\min(|A|,|B|)}$. This works unchanged after nonzero scalar multiplication of $f$.

On multilinear polynomials the coefficient and evaluation matrices are related by an invertible Boolean zeta matrix on each side. Its subset-order triangular form has diagonal ones, also in characteristic two. For arbitrary polynomials we use evaluations directly.

### 2.2 The two specializations

In each row below the parameter is $T$, the remaining variables are $X$, and $L(X)$ is affine. Denote the corresponding specialized certificate in (2) by $H(X,T)$.

| Slice | $X$ | $L(X)$ | Why $H(X,L(X))=1$ on the cube |
|---|---|---|---|
| $0$ | all $x$ | $f$ | Every Boolean placeholder evaluates to zero. |
| $i\ge1$ | $x_{-i}$ | $-(c+\sum_{j\ne i}a_jx_j)/a_i$ | Put $x_i=L$. Then $f=0$ and the sole possibly nonzero Boolean placeholder is $z_i=L^2-L$. |

The second row uses the *formal* refutation identity off the cube. Neither $0$ nor $1$ can equal this pivot value, since that would give a Boolean root. In either row $H(X,0)=0$ identically. Consequently $D=\deg_T H\ge1$ and
\[
 G(X,T)=H(X,T)/T,\qquad G(X,L(X))=1/L(X)\quad(X\text{ Boolean}).        \tag{5}
\]
In particular a coefficient of $y$ alone is unnecessary. Arbitrary interactions among Boolean placeholders in the original proof cause no difficulty. The bound $D_i\le\deg_{x_i} C+2\deg_{z_i}C$ holds even with cancellations.

**Interpolation cost.** Choose $D$ distinct nonzero scalars $\lambda_j$, passing to an extension field if necessary. Evaluation rank of a base-field matrix is unchanged by extension, by minors. Lagrange interpolation of $G$ in $T$ gives
\[
  G(X,L)=\sum_{j=1}^D \ell_j(L)\,H(X,\lambda_j)/\lambda_j             \tag{6}
\]
with $\deg\ell_j\le D-1$. At any partition, $\ell_j(L)$ has evaluation rank at most $D$ by collecting powers of the affine contribution on one side. Pointwise products multiply rank upper bounds, by expanding sums of outer products. Thus a rank upper bound $R$ for the specializations at a **common partition** gives $D^2R$ for (5). This argument needs no degree bound on individual summands. In fact it suffices to bound the maximum $T$-degree after evaluating the live $X$ on the cube.

**One roABP.** Specialization of all variables except $X$ gives width $\le w$ in their induced order. Cut at the middle, apply (6) and §2.1 to obtain $wD^2\ge 2^{\lfloor |X|/2\rfloor}$. For slice zero the variable $y$ is read only once. Put its layer on whichever side of the middle cut contains it and write $H=\sum_{j\le w} U_j(A,T)V_j(B)$, swapping sides as needed. Replace $U_j$ by the sum of its degree $1$ through $D$ terms divided by $T$. The sum now gives $G$ by linearity, even if higher powers previously canceled. After substituting $L=L_A+L_B$, expand in $L_B$. Each term has rank at most $D$, proving the sharper first inequality.

### 2.3 A matching single-order construction

The unique multilinear representative $g$ of $1/f$ on the cube has width at most $2^{\lfloor n/2\rfloor}$ in any desired order. For completeness, at each cut use a basis of the coefficient polynomials in the remaining variables, indexed before taking a basis by prefix monomials. Its size is bounded by both the number of prefix monomials and the dimension in the suffix. Expanding each basis element in the next variable gives the transition to the next basis with affine entries. Multiplying by $f$ via tensor products gives matrices $M_i(x_i)$ of degree at most two and at most twice this width for $gf$.

Replace every $M_i$ by its affine interpolant $N_i$ at $0,1$. With boundary vectors understood, $\prod N_i=1$ by multilinear uniqueness. Write $M_i-N_i=B_i Q_i$ with $Q_i$ constant. Then
\[
 C= y g-\sum_i (N_1\cdots N_{i-1})\, z_i Q_i\, (M_{i+1}\cdots M_n)
\]
works by telescoping. The sum uses two states in addition to the matrix index, before and after choosing $i$. For example the transition has diagonal blocks $N_i,M_i$ and upper-right block $z_i Q_i$. To read $x_i,z_i$ separately carry a temporary copy of the pre-transition first state through the $x_i$ layer and add its $z_iQ_i$ contribution in the next layer. Direct sum with $yg$ gives constant-factor overhead. This verifies actual ideal membership and tight width with a suitable interleaving.

## 3. Interval programs and the quantitative bound

An interval program has a fixed permutation of its $m$ coordinates. Each vertex has a set label, an interval in this permutation, empty at the source and full at the sink. On an edge the set grows by one element, and the weight is an arbitrary univariate polynomial in that element, possibly constant. There may be many vertices with the same set. The output is the sum over source-sink paths of products of weights. In the ordinary ordered model all set labels are prefixes. Here a path can choose either endpoint whenever available.

We allow edges preserving a set with constant weights, in a finite acyclic graph. They arise automatically when fixing variables, since deleting fixed elements of the permutation sends intervals to intervals. Count **all** vertices in the bound $s$ per program. For a standard roABP one can contract the constant layers to obtain $s\le(m+1)\max(1,w)$.

For IPS, one may use an interval program on the entire list $x,y,z$ or just on $x$ with arbitrary polynomial dependence on the placeholders in every weight. The only property used is that **for the slice being tested**, fixing $T$ to a scalar gives a sum of $t$ such programs with at most $s$ vertices each on the live variables, in orders independent of the scalar. Both models have this property, including after dropping another live variable by fixing it to zero. The latter operation lets us use even $m\ge n-2$ in either row of §2.2. For degrees use the pre-drop upper bound. If labels are univariate of degree at most $d$ in the full-list model, then $D_0\le d$ and $D_i\le3d$. For the parameter model the bounds below explicitly charge the specialized degree.

Color the $m$ variables by a balanced word $\chi$ of $+1,-1$. Write $\chi(S)=\sum_{i\in S}\chi(i)$. This gives the row and column sides of the evaluation matrix. A maximal interval chain grows from empty to full in unit steps. On it start with anchor zero. Each time the sum is at distance $k$ from the last anchor, record the vertex and reset the anchor to the present sum. Here $k$ is a positive integer. Flat steps never trigger a reset.

**Lemma 1 (many resets).** Put
\[
 b=\lfloor m/(128k^2)\rfloor,\qquad \epsilon=2^{-26},\qquad
 r=\lfloor\epsilon b\rfloor .
\]
For $b\ge1$ and a fixed order, the probability over a uniform balanced coloring that *some* maximal interval chain makes fewer than $r$ resets is at most
\[
               2(m+1)^2 \exp(-b/2^{18}).                              \tag{7}
\]

**Lemma 2 (rank).** Suppose $r\ge1$ and
\[
                  2t(m+1)^2\exp(-b/2^{18})<1.                        \tag{8}
\]
For a common coloring, each specialized sum of programs above has rank at most
\[
                  t s^r 2^{(m-rk)/2}.                                 \tag{9}
\]
Consequently the IPS slices satisfy
\[
                  2^{rk/2}\le D^2 t s^r.                               \tag{10}
\]

*Proof of Lemma 2.* Use (7) and a union bound over the $t$ orders. Fix a program. Group paths by the ordered tuple of their **first** $r$ reset vertices, at most $s^r$ choices. Fix a tuple that occurs. The allowed subpaths between consecutive vertices are exactly those that make the required first hit at the end, starting from the sum on the preceding vertex. The last suffix is unrestricted. Each test uses only its own segment and the prescribed endpoints. All choices concatenate independently in the DAG. Thus a group's path sum factors into $r+1$ polynomials on disjoint sets, including a possibly empty suffix.

A segment on $q$ variables with imbalance $a$ has rank at most $2^{(q-|a|)/2}$ by the smaller matrix dimension. The disjoint product is a Kronecker product up to permutations. Each of the first $r$ segments has $|a|=k$. Multiplication of the bounds, then summation over tuples and programs, proves (9). The choices are independent of edge weights. Apply (6) and full rank of the reciprocal to get (10). $\square$

**Consequences.** Take $k=\lfloor m^{1/3}\rfloor$. Then $b,r=\Theta(m^{1/3})$ eventually. If (8) fails, $\log_2 t=\Omega(m^{1/3})$. Otherwise (10) gives
\[
  2\log_2 D+\log_2 t+r\log_2 s\ \ge\ rk/2.
\]
If $\log_2 s<k/4$ and $\log_2 t<k/4$, this forces $\log_2 D=\Omega(m^{2/3})$. This proves (3) separately for every slice and hence for their minimum. For Theorem B use (9) directly on the full-rank function, equivalent to setting $D=1$ here. Since $\log_2(m+1)=o(m^{1/3})$, using roABP width in (3) costs nothing asymptotically.

If instead $s,t\le m^a$ for fixed $a$, take $k=\lceil 8(a+1)\log_2 m\rceil$. Now (8) holds and $r=\Theta_a(m/\log^2 m)$, forcing $\log_2 D=\Omega_a(m/\log m)$. In all uses above $m$ is even. For slice zero drop at most one coordinate, for another slice drop the pivot and at most one further coordinate. The all-subcube rank guarantee is what allows this choice.

## 4. Proof of the random-walk lemma

First use independent fair signs. Fix a gap in the permutation, including either outer gap. Grow an interval around this gap by reading the left side outward in reverse and the right side outward in forward order. Every maximal interval chain occurs for some such gap by choosing a gap next to the first element. Call the longer side's partial-sum walk $W$ and **negate** the other side's partial sums to get $V$. These are independent simple symmetric walks. The running discrepancy is $W(i)-V(j)$ along an interleaving. We control all interleavings at this gap simultaneously.

**Step 1. Many separated targets.** The long walk has length at least $m/2$. Use its first $b$ disjoint blocks of $64k^2$ increments, and write $W_h$ for its value at endpoint $h$, $0\le h\le b$. A block succeeds if $|W_h-W_{h-1}|\ge4k$. For $d=64k^2$ independent signs their sum $Z$ has second moment $d$ and fourth moment $3d^2-2d$, by expanding and retaining even multiplicities. Cauchy-Schwarz on $Z^2$ above $d/4$ gives success probability at least $(3/4)^2/3=3/16$. The probability of fewer than $b/16$ successes is at most $\exp(-b/64)$ by the multiplicative Chernoff half-mean bound. In detail, for the count $S$ with mean $\mu$, $\mathbb E 2^{-S}\le e^{-\mu/2}$, so $\Pr[S\le \mu/2]\le e^{-(1-\ln2)\mu/2}\le e^{-\mu/8}$.

**Step 2. Permit resets without guessing a path.** Condition on a successful long walk, meaning at least $b/16$ successful blocks. At the first interleaving time each endpoint $h$ is reached (initial time for $0$), the current anchor is $kq_h$, for an integer $q_h$. The remaining discrepancy has absolute value $<k$, with the anchor measured just after any reset. Thus the short walk must visit, **in order at weakly increasing times**, the intervals
\[
          I_h=[W_h-kq_h-k,\ W_h-kq_h+k],\qquad 0\le h\le b.             \tag{11}
\]
Fewer than $r$ resets implies $q_0=0$ and $\sum_{h=1}^b|q_h-q_{h-1}|\le r$. The number of possible offset sequences is at most
\[
       2^r \binom{b+1+r}{r}
        \le \exp\big(\epsilon b\ln(6e/\epsilon)\big)
        \le \exp(b/2^{18}).
\]
Encode the absolute increments by stars and bars and give each unit a sign. For $r>0$ use $\binom{M}{r}\le(eM/r)^r$, $M\le3b$ and monotonicity of $u\ln(6eb/u)$ for $0<u\le b$. The $r=0$ count is one. At least $b/16-r\ge b/32$ successful blocks have unchanged offset. For these pairs the distance between $I_{h-1}$ and $I_h$ is at least $2k$.

**Step 3. The cost of ordered hits.** Fix one candidate offset sequence. Extend the short walk indefinitely with fresh fair signs. Visit the intervals greedily, each time taking the earliest hit at or after the previous hit. Induction shows that every feasible schedule hits each target no earlier than the greedy one. This eliminates any assumption about how a path was chosen after seeing both walks.

Let $\theta>0$, $\alpha=\ln\cosh\theta$. For a walk starting at zero and the first time $\tau$ of hitting a level $a>0$,
\[
          \mathbb E[e^{-\alpha\tau}\mathbf1_{\tau<\infty}]
                   \le e^{-\theta a}.
\]
Indeed $e^{\theta V(j)-\alpha j}$ has constant conditional expectation from one step to the next. Stop at $\min(\tau,N)$, discard the nonnegative unfinished contribution and let $N$ grow. Reflection covers negative targets. At a finite greedy hit the unused increments are independent fair signs, by conditioning on the finite prefix up to the hit. The targets must be fixed before applying this assertion, which is why we union over possible offsets only afterwards. Each of the separated pairs therefore contributes a conditional Laplace factor at most $e^{-2k\theta}$, even when the required direction changes. All other factors are at most one. Successive conditioning therefore gives $\mathbb E e^{-\alpha T}\le e^{-2k\theta b/32}$ for the time $T$ of the final greedy hit, taking the integrand to be zero at infinity. Markov’s inequality yields
\[
 \Pr[T\le m]\le \exp(m\theta^2/2-kb\theta/16)
 \le \exp(-b/2^{17})
\]
on taking $\theta=kb/(16m)$. Here $\ln\cosh\theta\le\theta^2/2$ follows by integrating $\tanh u\le u$. The optimized exponent is $-k^2b^2/(512m)$, and $m<256 k^2 b$ for $b\ge1$.

Union over offset sequences and include the long-walk failure, giving $2\exp(-b/2^{18})$ per gap. Union over $m+1$ gaps and condition on balance. The central binomial mass is at least $1/(m+1)$ since it is the largest of $m+1$ probabilities. This proves (7). $\square$

In particular, with the single offset word zero, the probability of keeping two independent walks of total length $m$ within distance $k$ under any such interleaving is at most $2\exp(-\Omega(m/k^2))$ when $m\ge128k^2$. Holding one walk still for multiple steps was allowed throughout.

## 5. How far the rank argument can go

Here is the converse for the rank premise of B. In fact the upper construction has maximum possible rank on **every cut of every subcube** over any infinite field.

Take $k=\lceil m^{1/3}\rceil$. For any balanced selection of $h$ plus and $h$ minus coordinates, give all other coordinates sign zero. A uniformly random permutation induces a uniformly random balanced word on the selected coordinates. The probability that every prefix sum stays within $[-k,k]$ is at least
\[
            (k+1)^{-1}\cos^{2h}\!\big(\pi/(2k+2)\big)
                  \ \ge\ (k+1)^{-1}\exp(-O(m/k^2)).
\]
To see this, start with $2h$ independent signs. The probability of a return to zero within the strip is the central diagonal entry of $P^{2h}$, where $P$ has $1/2$ on each adjacent pair of positions in the strip and zero elsewhere. The cosine vector with entries $\cos(j\pi/(2k+2))$ at $-k\le j\le k$ is an eigenvector of eigenvalue $\cos(\pi/(2k+2))$, by cosine addition and the zero boundary entries just outside. Its squared norm is $k+1$ by summing the double-angle progression. All contributions to the diagonal from the even power are nonnegative. Conditioning on return can only increase this lower bound. The estimate follows from $\ln\cos u=-O(u^2)$ for $0\le u\le\pi/4$.

There are at most $3^m$ sign patterns. If $p_0$ is the uniform lower bound just obtained, $\lceil(m\ln3+1)/p_0\rceil$ independent orders miss some pattern with probability at most $e^{-1}$, by the union bound. Fix a successful family.

For any selected pattern use a good order. Greedily pair each new sign with an open opposite if available, otherwise store it. Ignore zeros. The number open is the absolute prefix sum. The polynomial
\[
                         \prod_{(i,j)\text{ paired}}(1+x_ix_j)         \tag{12}
\]
has width at most $2^k$ in that order. In the product expansion store one bit per open pair, choosing whether to include the corresponding variable at both its opening and closing. Open positions are fixed by the pattern and the order. The evaluation rank is $2^h$ by the two-by-two matrix with rows $(1,1),(1,2)$, of determinant one, and the tensor product rule.

Use a generic width-$2^k$ affine-label roABP for each order and sum them. For a prescribed subcube cut, take all coordinates on the smaller side and as many coordinates on the larger side. Color them oppositely and set the other signs to zero. Pick the square minor fixing the extra live coordinates to zero. Its determinant in the parameters is nonzero as a polynomial, witnessed by (12) in one summand and zero in the rest. The product over the finitely many requested minors is nonzero and has a nonvanishing assignment over an infinite field. The total number of vertices, even the total number of dense affine edge coefficients, is $2^{O(m^{1/3})}$.

This establishes sharpness for the full-rank test. It leaves room for stronger bounds exploiting other structure of the **specific** Cauchy entries, including their constraints across different cuts. A generic witness here need not be an inverse or an IPS certificate.

## 6. Attacks on the proof and successive repairs

### Loop 1. A short refutation defeats equal weights

Try $f=1+\sum x_i$ in characteristic zero. On a cut into $a,b$ variables only the two Hamming weights matter. The rank is exactly $\min(a,b)+1$ by deleting duplicates and using §2.1 on the remaining labels. More decisively, compute $g$ by summing over all Boolean strings $v$ the indicator polynomial $\prod_{i:v_i=1}x_i\prod_{i:v_i=0}(1-x_i)$ weighted by $1/(1+|v|)$. Tracking the weight read so far uses width at most $n+1$. Section 2.3 turns this into a small formal certificate, including the Boolean correction. The repair in (1) makes every pair of distinct subsets have different sums.

### Loop 2. Kill the linear coefficient

Even for (1), let $g_2$ be the multilinear representative of $1/f^2$. Then $1-f^2g_2=\sum B_i h_i$ by division by the monic Boolean polynomials. The remainder is multilinear, vanishes on the cube and hence is zero. The certificate $y^2g_2+\sum z_i h_i$ has zero coefficient of $y$. There is no size claim for $g_2$. This falsifies an extraction based just on differentiation at zero. Equation (5) instead divides the entire specialized polynomial and evaluates it at the axiom. Crucially, powers of an affine form have rank at most one plus their degree across **any** cut.

### Loop 3. Hide everything in a univariate label

For $S=f(\{0,1\}^n)$, the width-one functional candidate
\[
                         1-\prod_{v\in S}(1-y/v)
\]
passes every cube evaluation. Its residual after substitution is a nonzero polynomial for nonconstant affine $f$, since the polynomial ring is a domain. It has a Boolean-ideal repair by division, whose cost cannot be discarded. In (1) its degree is $2^n$. Section 2.2 tests the **other** part of a formal certificate by setting $f$ to zero. Even making $y$ free cannot save a small proof with a low-degree pair $x_i,z_i$. This slice also rules out an attempt to hide the correction solely in products $z_i z_j$ with $i\ne j$, or solely in terms containing $y$.

### Loop 4. Vary the order or grow it adaptively

A single flattening is insufficient. The product in (12) has full rank across the paired split and width two in an order reading consecutive pairs. A sum can choose different such orders and paths of an interval program can vary their choices at each step. Lemmas 1 and 2 choose a single coloring for the whole sum and cut at vertices determined by first hits, without a union bound over paths. Section 5 then supplies an adversarial upper bound on what this rank premise can prove.

### Loop 5. Frobenius really does beat degree-free width

On a fixed $\mathbb F_q$ any nonvanishing affine equation has the functional inverse $f^{q-2}$ on Boolean inputs. The product $f^{q-1}$ has a width-$2^{q-1}$ program by tensoring. The construction in §2.3 applies with $Q_i(x_i)=(M_i-N_i)/B_i$ now univariate, still read in the $x_i$ layer. This gives polynomial-size formal IPS for fixed $q$. Over $\mathbb F_2$ every affine equation with a nonzero variable coefficient has a Boolean root. Injectivity in (4) would require $q\ge 2^n+1$.

More sharply, take the binary extension family from §2. Write $W$ for the binary span of the $a_i$. The polynomial
\[
             P(T)=\prod_{w\in W}(T-w)=\sum_{j=0}^n p_j T^{2^j}
\]
is additive. Start with $T$ for the zero space. Adding an independent vector $a$ replaces the old polynomial $R$ by $R(T)R(T+a)=R(T)^2+R(a)R(T)$, proving the expansion by induction. Since $P(a_i)=0$,
\[
 \begin{split}
 H_i(Z)&=\sum_{j=1}^n p_j a_i^{2^j}\sum_{\ell=0}^{j-1} Z^{2^\ell},\\
 H_i(x_i^2-x_i)&=P(a_i x_i),\\
 C(x,y,z)&=\big(P(y)-\sum_i H_i(z_i)\big)/P(c).
 \end{split}                                                         \tag{13}
\]
The inner sum after substitution telescopes to $x_i^{2^j}-x_i$. The denominator is nonzero since $c\notin W$. Additivity gives the formal identity $C(x,f,B)=1$, and $C(x,0,0)=0$. A sum of univariate labels has width two. Here $D_0=D_i=2^n$ for **all** $i$, since $H_i$ has degree $2^{n-1}$. Formula (13) is small even with sparse binary-exponent labels or repeated squaring. The degree charge in A matters. The formal example also explains why the result over growing fields is compatible with small general circuits.

### Loop 6. Nonlinear products on actual clauses

For clause violations $f_j$ in $\{0,1\}$ on the cube, $1-\prod_j(1-y_j)$ always passes the functional test for an unsatisfiable CNF, with width at most two. The remaining product after substitution belongs to the Boolean ideal by multilinear uniqueness. For conflicting unit clauses with violations $x,1-x$ the exact certificate is $y_1+y_2-y_1y_2-z_1$, since the first three terms give $1+(x^2-x)$. The general cost of the repair is uncontrolled. Distinct affine values and elimination of the sole main placeholder in one pivot are essential to the present proof. There is no transfer here to unrestricted nonlinear CNF-IPS.

## 7. A further attack using repeated reads

Suppose each summand can choose up to $h$ exceptional **input** coordinates and use them arbitrarily often. In particular one can read these variables inside other edge labels. Assume only that after assigning them, the other inputs have an interval program in one order independent of the values assigned, of at most $s$ vertices. As before this is required after the scalar specialization under test. Ordinary oblivious programs with extra reads of these variables meet the condition, with $s$ counting their vertices. The exceptional sets and orders may differ across summands.

On the cube expand a summand over its exceptional assignments $\eta$ by multiplying the specialized answer by the indicator of $\eta$. Append the exceptional coordinates in a fixed order after the original interval program, multiplying by the literal indicators. This yields at most $2^h$ programs of at most $s+h+1$ vertices **in one order** for that summand. Coordinates removed by the slice or parity adjustment cost nothing. Equation (8) still uses just $t$ orders, whereas (10) becomes
\[
                 2^{rk/2}\le D^2\,2^h t (s+h+1)^r.                      \tag{14}
\]
In particular (3), with $s$ for $w$, persists for $h=o(n^{2/3})$. With $s,t$ polynomial and $h=o(n/\log n)$, every slice still requires degree $2^{\Omega(n/\log n)}$. These follow by subtracting $h$ in the logarithmic inequalities of §3. The same argument applies to any deleted set that leaves the stated order structure. A fully general read-twice program may need linearly many deletions, outside this conclusion.

## 8. Comparison with the literature and implication audit

The identifiers below locate the exact versions used. “Linear” here refers to the restriction on the main axiom in the single-equation functional reductions. The circuit computing the proof may have further restrictions. The proofs of A and B do not assume any of these lower bounds.

| Source | Result checked and relation to this seam |
|---|---|
| Grochow–Pitassi, JACM 2018, *Circuit Complexity, Proof Complexity, and Polynomial Identity Testing*, §4 Theorem 1.2, Lemma 4.2, also §3 Theorem 3.5 | A superpolynomial lower bound against Hilbert-like VP-IPS for tautologies implies VNP differs from VP over the corresponding ring, with a constant-free version. A lower bound for unrestricted IPS in that setting would suffice. The depth-preserving simulation of Frege with mod-$p$ connectives in characteristic $p$ makes unrestricted bounded-depth results on Boolean translations particularly significant. Our algebraic instance and restricted circuit class do not meet these hypotheses. |
| Forbes–Shpilka–Tzameret–Wigderson, Theory of Computing 17(10), 2021, *Proof Complexity Lower Bounds from Algebraic Circuit Complexity*, Lemmas 3.5–3.7, §4.2, §5, Corollaries 5.15 and 7.3 | Functional hardness for the lifted cubic $\sum_{i<j}z_{ij}x_ix_j-\beta$ gives $\exp(\Omega(n))$ any-order roABP-IPSLIN and $n^{\Omega(\log n)}$ multilinear-formula-IPS bounds on $2n$ core variables when the characteristic exceeds $\binom{2n}{2}$ and $\beta$ avoids the possible counts. Corollary 7.3 **already handles nonlinear** single roABP-IPS for $\prod_{i<j}(x_i+x_j-1)$ together with $\sum x_i-n$, characteristic $>n$, via hard multiples. That first input is itself hard. Here one affine equation is easy in every order and the lower bound includes sums. FSTW's depth-three powering model is a restricted class. |
| Limaye–Srinivasan–Tavenas, FOCS 2021, *Superpolynomial Lower Bounds Against Low-Depth Algebraic Circuits*, Theorems 1–2, Corollaries 3–4 | Corollary 4 is an arithmetic lower bound for iterated matrix multiplication at degree $d\le(\log n)/100$, characteristic zero or $>d$, of size at least $n^{d^{\exp(-O(\Delta))}}$ at product-depth $\Delta$. The set-multilinear and homogeneous steps work over any field. Forbes, CCC 2024, LIPIcs 300:31, subsequently obtained the general low-depth arithmetic lower bound over any field. Neither result alone provides a functional IPS lower bound. |
| Govindasamy–Hakoniemi–Tzameret, FOCS 2022, *Simple Hard Instances for Low-Depth Algebraic Proofs*, Theorems 3–4 | The three-author GHT paper proves a characteristic-zero **multilinear** IPSLIN bound for the lifted $\sum z_{ijk\ell}x_i x_j x_k x_\ell-\beta$, $\beta\notin\{0,\ldots,n^4\}$, for product-depth $\Delta\le(\log\log\log n)/4$. The theorem gives $n^{(\log n)^{\exp(-O(\Delta))}}$ size. The multilinearity restriction matters. |
| Andrews–Forbes, STOC 2022, arXiv 2112.00792, *Ideals, Determinants, and Straightening* | The determinantal-ideal method gives bounded-depth IPS hardness in the hard-input placeholder setting. It is a different paper from the next entry. |
| Andrews–Wigderson, FOCS 2024, arXiv 2404.10839, *Constant-Depth Arithmetic Circuits for Linear Algebra Problems*, §1.2 and Theorem 1.1 | Includes piecewise constant-depth arithmetic **upper** bounds for GCD and LCM on coefficient inputs, over characteristic zero or sufficiently large characteristic, allowing zero tests. Polynomial degrees contribute to the input/output length. This gives no compression of (13) with degree charged and is not an IPS lower-bound theorem. |
| Hakoniemi–Limaye–Tzameret, STOC 2024, arXiv 2412.20114, Theorems 41, 44, 65 | Invariant-based placeholder bounds include characteristic at least five. Theorem 44 extends the characteristic-zero constant-depth functional bound to low individual degree, including $\operatorname{poly}(\log\log n)$ for fixed depth. Theorem 65 treats the Boolean-instance barrier under its strength hypotheses. Our clause control isolates what already goes wrong on evaluations. |
| Behera–Limaye–Ramanathan–Srinivasan, ICALP 2025, LIPIcs 334:22, Theorems 3–6, 8 | Positive-characteristic work includes sparse linear, fixed-order bilinear and any-order lifted roABP-IPSLIN′ results with large extensions, and non-multilinear upper bounds for shifts outside a coefficient subfield. A growing extension and a fixed field must be distinguished. |
| Chatterjee–Ghosal–Mukhopadhyay–Sinhababu, FSTTCS 2025, LIPIcs 360:22, Theorems 1.6, 4.8, A.5 | Sums of independently ordered roABPs already have stretched exponential **IPSLin′** bounds for lifted instances, including an invariant product in characteristic at least five. Their proof uses the rank method of Chatterjee–Kush–Saraf–Shpilka, CCC 2024 (ECCC TR23-212). Theorem A allows nonlinear dependence on the main placeholder of a single affine input. Our construction uses direct linear independence over the prime field. It avoids a parameter issue in the printed Theorem 4.8, where $\mathbb F_{p^k}\subset\mathbb F_{p^{k+1}}$ would require $k\mid k+1$ by the tower law. |
| Elbaz–Govindasamy–Lu–Tzameret, arXiv 2506.17210v1, Theorems 24, 46, 49, 60 and Corollary 43 | Includes a multilinear constant-depth IPSLIN′ lower bound for $p\ge5$, finite-field roABP placeholder results, a single-axiom functional obstruction and an algebraic-to-CNF transfer under stronger proof-system assumptions. Theorem 46 states LIN′. Charging degree also permits expanding powers of its auxiliary $\prod(1-x_i)-1$ cheaply in the FSTW argument. We therefore do not base novelty on that distinction. |
| Behera–Hansen–Limaye–Srinivasan, arXiv 2601.06299v1, Theorem 1.5 | A characteristic-zero constant-depth IPS hierarchy separates depth budgets. It does not rule out every polynomial-size fixed depth for one instance. |
| Hakoniemi–Limaye–Tzameret, arXiv 2605.04544v1, *Hard CNF Instances for Ideal Proof Systems*, Theorems 9, 18 | Feasible interpolation gives any-field, any-order CNF hardness for roABP-IPSLIN, with the coefficient programs sharing an order. The present nonlinear result is for an algebraic principle. It leaves their CNF question for nonlinear proofs open. |
| Fabris–Limaye–Srinivasan–Yehudayoff, CCC 2026, LIPIcs 383:22, Lemmas 21–22, Theorems 23, 29 and §5.4 | Their interval-chain reduction to discrete Fréchet distance yields $2^{\Omega(m^{1/5})}$ for sums of interval mlABPs computing full-rank multilinear polynomials. Sections 3–5 use their interval model and walk viewpoint. Fixed blocks of length $\Theta(k^2)$, ordered first passages and a bounded number of anchor changes give (7)–(10) and the matching exponent for the rank premise. |

Cook–Reckhow's characterization (1979, *The Relative Efficiency of Propositional Proof Systems*) says $\mathbf{NP}=\mathbf{coNP}$ iff **some** Cook–Reckhow proof system is polynomially bounded. A superpolynomial lower bound for one named Boolean proof system does not by this fact imply $\mathbf{NP}\ne\mathbf{coNP}$. Moreover IPS verification involves polynomial identity testing. No claim about either headline separation follows from this report.

## 9. Reproduction and scope of checks

From the repository root run

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B rhofloor/sketches/blueprints/seam_37f_algebraic_ips_lower_bounds_and_vp_vnp/probe_seam37f.py)
```

The [probe](probe_seam37f.py) uses Python integers, exact fractions and finite-field operations only. The run exited 0, printed `Seam 37F PASS` and produced zero stderr bytes. No random seed or numerical tolerance is involved.

* All $4^n$ assignments of coordinates to left, right, pinned zero or pinned one gave full reciprocal rank at $n=6$ over $\mathbb Q,\mathbb F_{67}$ and $n=5$ over $\mathbb F_{64}$, totaling 9,216 cuts. The $4+4$ equal-weight control had rank $5$ out of $16$.
* Sparse formal division checks the linear, squared and interpolated certificates at $n=4$, the conflicting-unit repair, and the Fermat controls. The two specializations are checked on all corresponding Boolean inputs. Over $\mathbb F_{64}$ the additive annihilator and all coefficients of the Boolean correction are checked for $1\le n\le5$. Checking coefficients matters when interpreting identity tests over finite fields.
* The walk checks include ordered scheduling against exhaustive feasibility, the stopped exponential identity at $e^{-\theta}=1/2$ including unfinished paths, exact binomial moments and offset counts. Direct chain enumeration and a two-walk dynamic program agree for every balanced coloring at even $m=4,6,8,10$ and $k=1,2,3$. At $m=10,k=2$, 236 colorings allow zero resets and 16 require at least two. The constants of (7) are asymptotic and the bound is vacuous at these sizes.
* An eight-variable interval program over $\mathbb F_{257}$ with all 128 paths has 14 groups for its first two resets under the chosen coloring. The probe checks Cartesian factorization, group ranks and divided interpolation against direct path sums. It also checks the paired witnesses, prefix-width bounds, constrained bridges, and the repeated-read expansion of §7.

These checks can catch algebra and implementation errors. The unbounded-parameter conclusions rest on the proofs, particularly the ordered-hit argument and the common partition in (6)–(10). The generic construction in §5 matches all the subcube rank requirements without being required to satisfy the polynomial identities of IPS. Going beyond that test requires using more of the simultaneous identities.
