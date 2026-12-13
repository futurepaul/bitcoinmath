# Track 2 referee report for Paul

**Major revision required.** Keep the negation bound, the two-anchor rank identity and the combinatorial reduction. Withdraw the asserted Poisson refutation and the universal anomalous-curve diagnostic. The manuscript proves a restriction on exact representations. It gives no running-time bound for general ECDLP and no unrestricted-router impossibility beyond the square-root range.

I examined the [draft](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/PROOF_DRAFT.md), [brief](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/MORNING_BRIEF.md), [verification script](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/eraser4_overnight_audit.py), imported routines, the relevant Lean statements and the [literature summary](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/SKETCH.md:35). I ran the verification script with bytecode writes disabled and independently enumerated the small examples. [Reproducible checks](/tmp/rhofloor-track2-referee.WBh5e4Li/checks.py) use the Python standard library. I read the Lean sources without building them. The literature review covers sources I could verify by December 12, 2026. I cannot certify priority from search results.

| Item | Verdict | Novelty and scope |
|---|---|---|
| Lemmas 1.1 and 1.2, Theorem 1 | **VALID** for nonconstant branches and unwrapped transitions | Classical degree and extremal graph facts. The two-branch application to routed covers is a plausible contribution. Correct one divisor equality. |
| 1B doubling example | **VALID** | Simple functional identity. No exact solver follows. |
| 1B general repair | **NEEDS FIX** | Correct conditional on the degree of the whole span. The advertised per-wire degree substitution fails for rational inputs. |
| 1C | **NEEDS FIX** for distinct witnesses | Both original examples solve the equations with repetitions. New certificates below supply distinct points. |
| 1D | **VALID** as an implication | Contrapositive only. The extra incidence hypothesis is unproved. |
| 2A | **VALID** | Useful explicit basis of classical quadrics. The rank after evaluation is a separate problem. |
| 2B finite example | **VALID** | Concrete obstruction at a fixed degree and size. |
| 2B asymptotic claims | **BROKEN** | No asymptotic family, covering theorem or refutation of Blueprint1 is proved. |
| 3A | **VALID** | Elementary trace and root count for independent branches. Its application to this routing model may be new. |
| 3B | **NEEDS FIX** in the statement, **VALID** for an exact solver | The polynomial Möbius exclusion is the most useful new refinement here. State exactness and the depth model. |
| 3C | **NEEDS FIX** in scope, **VALID** for used affine branches after centering | The intercept identity is already formalized. Biclique forcing adds a necessary condition. |
| 4 | **BROKEN** as a universal comparison | The closed-orbit nonvanishing claim is false. The rank experiment changes the feature space. |

## 3A and 3B. The strongest result

[Lines 174–205](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/PROOF_DRAFT.md:174). The key is exact correctness at both signs, coupled with a common bucket. Negation alone says nothing about a branch's outputs. For a used bucket, both denominators are nonzero at each pair and the two labels are $k,n-k$. Their sum is $n$ in $\mathbb F_p$ even if $n=p$. The odd order excludes affine fixed points. The signs are distinct and so are their labels for $n\le p$.

Write $\iota(x,y)=(x,-y)$ and $g=x^3+ax+b$. The full exceptional family is
\[
 f+f^\iota=n\quad\Longleftrightarrow\quad f=n/2+yR(x),\qquad R\in\mathbb F_p(x).
\]
This follows immediately from the basis $1,y$ of the quadratic extension. The identity is in the function field. An equality at every sampled rational point need not be an identity there.

The proof can be shortened. For $f=P/Q$ use $H=P Q^\iota+P^\iota Q-n Q Q^\iota$. This polynomial has total degree at most $2D$ and is nonzero on the curve as a function by the stated exclusion. Its restriction has its only possible pole at $O$, of order at most $6D$. Thus each bucket contains at most $6D$ points. If $Q=1$, use degree $D$ and get $3D$. The argument works on any smooth short Weierstrass curve. The existing [Lean cubic root count](/home/futurepaul/.t3/projects/rhofloor/RhoFloor/StructuredScissorBridgeFloor.lean:678) is a natural route to formalization.

The univariate proof is also correct. The even and odd coefficients have degrees at most $\lfloor3D/2\rfloor$ and $\lfloor(3D-3)/2\rfloor$. The cleared expression is
\[
 Q_A(2P_A-nQ_A)-gQ_B(2P_B-nQ_B).
\]
The two degree bounds are $2\lfloor3D/2\rfloor$ and $3+2\lfloor(3D-3)/2\rfloor$, both at most $3D$. The denominator norm is nonzero. Each root supplies at most two points. No separability assumption about $f$ is needed.

[Lines 209–233](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/PROOF_DRAFT.md:209). Add “Suppose the circuit solves exact ECDLP.” Without it $M\equiv n/2$ is a counterexample if singular combiners are allowed, and arbitrary unsuccessful circuits violate the numerical conclusion. With exactness, the two distinct outputs force a nonzero determinant. A pure even wire cannot solve even one pair. For
$w=A+yC$ and $M(t)=(at+c)/(bt+d)$ the numerator is
\[
 \alpha(A^2-gC^2)+\beta A+\gamma,\qquad
 (\alpha,\beta,\gamma)=(b(2a-nb),\,2(ad+bc-nbd),\,d(2c-nd)).
\]
If $bd\ne0$ then $\alpha=\gamma=0$ would kill $ad-bc$. If $b=0$ or $d=0$, $\beta$ is nonzero. For nonconstant $A$, the norm has degree $\max(2\deg A,3+2\deg C)$, omitting the second entry when $C=0$. Its leading terms have different parity, and the degree exceeds $\deg A$. Thus $1,A,A^2-gC^2$ are independent. **There is no invertible Möbius counterexample for the stated polynomial wire.** For affine maps the numerator has degree $\deg A$, giving at most $2\deg A\le3D$ points.

Polynomiality matters. Over $y^2=x^3+7$ modulo 43, no rational points have $y=\pm1$. The rational wire $w=1/(1+y)$ has nonconstant even part $1/(1-g)$. Yet $M(t)=n/2+1/t-1$ gives $M(w)=n/2+y$ identically. This is a counterexample to extending the automatic criterion to rational wires. It does not contradict 3A.

The secp256k1 integer test is $n-1>3\cdot2^{254}=6\cdot2^{160}\cdot2^{93}=3\cdot2^{160}\cdot2^{94}$. Both strict degree bounds follow. Depth 94 or 95 requires binary arithmetic with degree-one inputs, constants and the usual degree-doubling bound for a compiled expression. Use the actual degree or the depth-derived bound in the inequality. An arbitrary loose upper bound $D$ need not itself satisfy $D\le 2^{\mathrm{depth}}$. In 3A the degree is that of each final numerator and denominator. It cannot silently mean the maximum over arbitrarily many rational input wires.

**Why the exception matters.** For independent branches any exact sign-invariant routing solution can be recentered branch by branch as $n/2+(f-f^\iota)/2$. This agrees on all assigned points and is identically exceptional. The construction costs at most $2D$ in rational degree and $D$ for polynomials. Thus the trace hypothesis excludes a natural normal form. This explains why the result gives no general lower bound for all such routers.

### Direct audit of the claimed equality case

[Test 5](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/eraser4_overnight_audit.py:340) samples at most 500 feature pairs with replacement across trials. It counts collinear points in $(w_+w_-,w_++w_-)$, without requiring that a single invertible Möbius map give all the labels or have valid denominators. It tests the affine count against $4D$, although 3B claims $2\deg A\le3D$. At $p=67$ the order is $79>67$, outside the theorem.

For the script's generator and $w=x+y$, the maximum number of points in complete correctly labelled pairs for one Möbius map is **four on each of the five primes**. For $n<p$ it suffices to take two pairs, find the unique map on three distinct wire values, check the fourth and group equal maps. I enumerated all invertible maps at $p=67$. On each of the four in-scope primes the same maximum of four holds for all four listed wires.

Here is a **genuine sharpness example**. Take $p=97$, $n=79$, $G=(1,28)$, $w=x+6y$ and $M(t)=(t+67)/(73t+18)$. The determinant is 74. For $k=30,31,37,42,48,49$ the corresponding $w(kG)$ are $69,53,92,50,51,3$ and denominators are $11,7,41,79,55,43$. All six outputs equal $k$ and these are three complete opposite pairs. This attains $6D$ for one bucket. It does not establish a sharp covering density.

## 3C and comparison with existing Lean work

[Lines 239–245](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/PROOF_DRAFT.md:239). Strict oddness means $A=0$. A constant $A=A_0$ gives a shifted odd wire. Let $v=w-A_0$. On every **used** exact affine branch the forced relation is
\[
 c_{j,0}+c_{j,1} A_0=n/2.
\]
The raw intercept equals $n/2$ when $A_0=0$. Unused branches have no constraint. For lower-half $k$, the equality $k(2P)=2k(P)$ then gives
\[
 c_{b,1}v(2P)-2c_{a,1}v(P)=n/2 .
\]
This sign is correct. For $0<n<2p$ the right side vanishes exactly when $n=p$. Nonzero right side does not imply inconsistency. For a nonconstant polynomial $v$ with pole divisor $d(O)$, the pullback under doubling dominates that divisor, so the affine difference has at most $4d$ zeros. This proves the missing $\mu=12$ estimate for $v=y$. Every used branch is nonconstant so even the $2B$ subtraction is unnecessary here. The numerical threshold $2^{167}$ pertains to $y$ and the stated cap, not to every possible odd wire.

**A repair for general Möbius maps on shifted odd wires.** Write $T(v)=M(A_0+v)-n/2=(av+b)/(cv+d)$. Its sum at opposite signs is $2(bd-acv^2)/(d^2-c^2v^2)$. Unless $ac=bd=0$, it vanishes on at most one pair of wire values. Distinct labels force the wire to be injective in the bucket, so at most one point pair fits. This single pair can be represented by a centered linear map since $v(P)\ne0$. In the identity case invertibility forces $T=\lambda v$ or $\lambda/v$, $\lambda\ne0$. Thus a general exact bucket can be normalized to one scalar and a discrete choice of these two types. Lemma 1.1 gives $\mu=5d$ across mixed types. At $v=y$, $\mu=15$ still suffices through $2^{167}$, with logarithmic cutoff 167.0621. The fixed-type system still only yields a necessary biclique.

[The Lean offset theorem](/home/futurepaul/.t3/projects/rhofloor/RhoFloor/XOnlyAndLsbBridgeFloor.lean:380) gives $n-1-K\le2K^2(12D+2)$ for $n<p$, independently of $B$, allowing identically exceptional branch formulas. The [affine variant](/home/futurepaul/.t3/projects/rhofloor/RhoFloor/PooledStripBridgeFloor.lean:1310) has one scale per class and an offset per bucket. [The instantiations](/home/futurepaul/.t3/projects/rhofloor/RhoFloor/XOnlyAndLsbBridgeFloor.lean:523) already give $D>2^{250}$ for $K=1$ and $D>2^{218}$ for $K=2^{16}$ at arbitrary $B$. Taking $K=B$ encodes independent formulas but loses the useful numerical bound at $2^{160}$. Thus the results are **incomparable**. The new bound applies to fresh per-bucket maps under the trace exclusion. The prior bound wins for small pools and has no such exclusion. The [odd intercept lemma](/home/futurepaul/.t3/projects/rhofloor/RhoFloor/XOnlyAndLsbBridgeFloor.lean:675) already handles multiple odd affine wires.

## 1. Pair multiplicity and bicliques

[Lines 15–26 and 42–66](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/PROOF_DRAFT.md:42). Define constant functions to have pole degree zero when taking maxima. The field-extension definition only applies to nonconstants. The monomial estimate for polynomials is correct. The inverse Möbius map exists under the determinant hypotheses and multiplication by 2 is invertible in the field. The function $F$ at line 51 vanishes **at** candidate points. It is nonzero in the function field. Multiplicativity of degrees gives $4d$ against $d$ even for inseparable $w$ and on CM curves. One may directly use $M_b(w\circ[2])-2M_a(w)$, whose pole degree is at most $4d+d$. The cleared form gives the same bound.

For $w=x$ the affine divisor is bounded by $2\sum_{T\in E[2]}(T)$, degree eight. At [line 64](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/PROOF_DRAFT.md:64) replace the product-divisor equality by $\le$. At a nonzero geometric 2-torsion point with $\gamma x(T)+\delta=0$, a zero cancels the pole. For example, use $y^2=x^3-x$, $\gamma=1$, $\delta=0$, $T=(0,0)$ for the general lemma. The equality holds under the global odd-order assumption because such an $x(T)$ would be rational and yield rational 2-torsion. The bound ten is always safe. CM endomorphisms do not change $[2]$ or its degree. On the lower half both $x(P)$ and $x(2P)$ are unchanged by negation and at most one sign occurs. Thus one can use **four and five** as the respective lower-half caps.

[Lines 70–80](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/PROOF_DRAFT.md:70). The orientation of the star count is correct. Above $r-1$, the falling factorial is a polynomial in $x-(r-1)$ with nonnegative coefficients and a nonnegative initial slope. Its zero extension below $r-1$ is convex. Strictness follows from $\binom Br<B^r/r!$ for $B\ge1,r\ge2$. Jensen therefore permits a non-strict forcing threshold.

[Lines 84–104](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/PROOF_DRAFT.md:84). Exactness, $n<p$ and injective doubling remove at most $2B$ bad starts. Each remaining lower-half transition is unwrapped. Upper-half transitions have an extra $-n$ and are outside the stated edge count. The graph is simple after parallel witnesses are combined. Different ordered pairs have distinct starting points since routing is a function. Left and right bucket sets may intersect. The displayed definition should explicitly require both route assignments and consistency when one endpoint is another start. The construction supplies those assignments. The graph proves neither disjointness of all endpoints nor independence of the equations. The counts $21>20$ and $52>51$ are correct as raw counts. With disjoint affine vertex sets the matrix always has the trivial null vector adding 1 to all left intercepts and 2 to all right intercepts.

For each row below I used integer bisection on
\[
 Q=(n-1)/2-(2+\mu(r-1))B,\qquad Q\ge0,\quad Q^r\ge\mu^r(t-1)B^{2r-1}.
\]
The table reports rounded $\log_2 B_{\max}$ for this sufficient inequality.

| Grid | $\mu$ | $\log_2 B_{\max}$ |
|---|---:|---:|
| $K_{3,7}$ affine $x$ | 8 | 150.6830075 |
| $K_{4,13}$ Möbius $x$ | 10 | 143.3039036 |
| $K_{2,3}$ affine $y$ | 12 | 167.2766917 |
| $K_{3,7}$ lower-half $x$ improvement | 4 | 151.2830075 |
| $K_{4,13}$ lower-half $x$ improvement | 5 | 143.8753322 |

None is a proved impossibility threshold. These are conditional consequences of an exact circuit existing.

### 1B. More than one wire

[Lines 108–122](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/PROOF_DRAFT.md:108). The two-wire identity using $x$ and $x\circ[2]$ is correct. Odd order excludes nonzero rational 2-torsion. It defeats the bare functional equation, without giving a routing or a correct discrete log. [Test 3](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/eraser4_overnight_audit.py:223) compares one table entry to itself and checks only one family for tripling.

The main flaw is $d_{\max}\le3D$. This follows for polynomial wires or wires with one common denominator of bounded total degree, and may separately be assumed. It fails for independent rational denominators in the setup. On $y^2=x^3+7$ over $\mathbb F_{43}$, neither 0 nor 1 occurs as a rational $x$. The degree-one rational wires $1/x$ and $1/(x-1)$ are defined everywhere required. Their sum has four poles counted geometrically, exceeding $3D=3$.

Two valid repairs are available.

1. Retain the actual $d_{\max}$ over the whole span and assume $d_{\max}<(p-1)^2$. For a nonconstant right branch the degree after composition is at least $2m^2$, strictly above $d_{\max}$ or $2d_{\max}$ with the respective choices in the draft. The quotient degree bound follows from the poles of the numerator and zeros of the denominator. The stated caps $(m^2+1)d_{\max}$ and $2(m^2+1)d_{\max}$ are valid. Remove constants before asserting nonidentity. The checklist's weaker $d_{\max}<2p^2$ fails, since $d_{\max}=2(p-1)^2$ makes the linear choice $m=p$.
2. For $S$ rational wires clear their denominators together. Each branch numerator and denominator then has total degree at most $SD$. Each is in $L(3SD\,O)$, hence their ratio has degree at most $H=3SD$ after canceling base points. For polynomial wires take $H=3D$. For both types of combiners choose $m=\lfloor\sqrt{H/2}\rfloor+1<p$ when this inequality is available. Then use $\mu_m=(m^2+1)H$.

For either repair require $n<p$ as in Theorem 1 and a nonempty unwrapped interval. Multiplication is injective on $1\le k\le\lfloor(n-1)/m\rfloor$ because the integer products are distinct and below $n$. The explicit sufficient condition is
\[
 \frac{\lfloor(n-1)/m\rfloor-2B}{\mu_m}
 \ \ge\ (t-1)^{1/r}B^{2-1/r}+(r-1)B .
\]
Writing $q=S+1$ or $2S+1$, the choices $r=q+1$, $t=qr+1$ give $rt-q(r+t)=1$. The exponents $r/(2r-1)$ check out for fixed $S$. With the second repair the scaling involves $n/H^{5/2}$ and constants depending on $S$. [Test 6](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/eraser4_overnight_audit.py:441) calculates only $256r/(2r-1)$, omitting $m,\mu_m,t$ and the lower-order terms. Delete “exact secp256k1 exponents” and any claim of uniform improvement for growing $S,D$.

### 1C and 1D. What the examples show

[Lines 126–136](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/PROOF_DRAFT.md:126). I reproduced rank 18 and **19 distinct starts out of 21** at both primes. [Test 1](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/eraser4_overnight_audit.py:83) chooses the first witness for each intercept independently. It never imposes distinctness across cells. These examples refute full rank for the relaxed equations. They leave the distinct-point issue unresolved on their own.

Here is an independently verified replacement over $p=211,n=199,G=(3,33)$ on $y^2=x^3+7$. Each line is an (intercept, slope) pair. Set $P_{ij}=K_{ij}G$.

```text
L = [(30,82), (128,132), (165,27)]
R = [(156,1), (6,18), (171,19), (195,34), (20,73), (15,149), (140,178)]
K = [[71,29,91, 5, 1,63,55],
     [97,27,25,41,19,21,45],
     [49,99,93,89,95,13,79]]
```

The starts are odd and in $[1,99]$, with 42 distinct endpoints including doubles. All 21 equations hold. The matrix has rank 18. Even the 42 assigned outputs are distinct in $[1,198]$ and all left outputs lie in the lower half. Nevertheless the first left output is 94 at $71G$. This is a **curve-only** example. A second certificate for $p=97$ in [the checks](/tmp/rhofloor-track2-referee.WBh5e4Li/checks.py) also has 42 distinct endpoints and rank 18.

The logical conclusion is limited. The equations and distinct starts alone cannot forbid all such configurations on all curves. This does not establish that any proof for a specific large curve must use a particular extra condition. The incidence-free hypothesis is sufficient, with no demonstrated necessity or ordering in difficulty against single-line bounds. If $B$ is small enough for Theorem 1, the contrapositive is valid.

[Test 2](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/eraser4_overnight_audit.py:172) only counts rich lines. The lower-half maxima are 3, 5, 4 and 5 respectively at $p=43,79,97,211$ for the chosen generators. Each is below 7, sufficient to certify absence of $K_{3,7}$ on those four inputs. No exhaustive search for $K_{3,4}$ or $K_{2,3}$ is implemented. The candidate right lines exclude size-two lines. The anomalous branch returns canned text after switching features. The heuristic $p^{20}(8/p)^{21}$ assumes independent edge events without a probability space or dependence analysis. It is not an incidence estimate for secp256k1.

## 2A and 2B. Cross-ratio linear algebra

[Lines 142–162](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/PROOF_DRAFT.md:142). Let $A=(k_1-k_j)(k_2-k_i)$ and $C=(k_1-k_i)(k_2-k_j)$. Expansion gives
\[
 (A-C)u_i u_j - Au_2u_i + Cu_2u_j,\qquad A-C=(k_1-k_2)(k_j-k_i).
\]
Every pair $3\le i<j\le M$ contributes a distinct pivot, and distinct labels make the pivots nonzero. Only the selected square submatrix is diagonal. The domain has $\binom M2$ coordinates and the number of rows is $\binom{M-2}2$. Subtraction gives $2M-3$. Use symmetric matrix coordinates $z_{ij}=u_i u_j$, or adjust the off-diagonal factor of two in a monomial basis. This convention does not alter rank in odd characteristic.

For the last implication define $V_D$ as restrictions of total-degree-$D$-or-less polynomials and $\mathrm{ev}$ as evaluation modulo constants. An exact map on such a bucket must be invertible, hence the wire values are distinct and cross-ratios are preserved. A nonzero wire class has a nonzero square, so a trivial common kernel excludes it. A nonzero kernel alone need not contain an admissible rank-one element.

**Geometric interpretation.** Modulo translation and projective scaling, inverse Möbius images have coordinates proportional to $(k_i-k_1)/(\gamma k_i+\delta)$ for $i=2,\ldots,M$. Clearing denominators gives forms
\[
 (k_i-k_1)\prod_{2\le s\le M,\ s\ne i}(\gamma k_s+\delta).
\]
Evaluating at $[1:-k_i]$ shows they form a basis of degree $M-2$ binary forms. This is a rational normal curve. The degree-two restriction has dimension $2(M-2)+1$ since products span the binary forms of twice the degree. Thus the anchored rows are a basis of **all** its quadrics, even over the algebraic closure. Adding more anchor choices cannot raise the rank. This explains both the utility and limited novelty of the diagonal argument.

[Brief line 22](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/MORNING_BRIEF.md:22) overstates the result. After evaluation the number of columns is $\binom{3D}2$ since $\dim(V_D/\mathbf1)=3D-1$. A necessary condition for full column rank is $M\ge3D+2$. The claimed $D<M/3$ admits $M=3D+1$. I reran the [two examples](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/eraser3_round2_loops_and_jenga.py:410). They give $28/36$ at $p=97,M=10,D=3$ and $91/105$ at $p=211,M=16,D=5$. Both fail exactly where the brief claims success. The retained $15,36,66$ row bases did reproduce, spread across 4, 6 and 7 buckets respectively.

[Lines 164–166](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/PROOF_DRAFT.md:164). For $p=211,n=199,G=(3,33)$ use
\[
 M(t)=\frac{t+190}{7t+147},\qquad k\in\{21,55,108,127,136,147,154,158\}.
\]
The determinant is 83, all denominators are nonzero and $M(x(kG))=k$. In the script's order starting with 108,147 the ambient rank is 15 and the evaluated rank is 2 out of 3. The control $k=1,\ldots,8$ has rank 3. It is an initial interval of labels, despite the script comment calling it an LSB bucket. The example excludes $c>1/8$ in a uniform $D\ge cM$ assertion that includes it. It says nothing about arbitrarily small positive $c$ or an asymptotic cutoff.

[The Poisson code](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/eraser1_adversarial_cheat_wall.py:571) inputs only bit length. At 200 fractions $f$ it finds the largest integer $m$ such that $3b\log 2-f+m\log f-\log(m!)\ge0$, then takes a harmonic mean. This gives 111.606, 156.827 and 202.870. It evaluates **no curve, map or cover**. A marginal occupancy estimate cannot justify a maximum of correlated occupancies or its repeated attainment on adaptively depleted sets. With $S=D=1$, a refutation needs a genuine exact cover with $156B<n-1$. None is supplied. [Blueprint1's premise](/home/futurepaul/.t3/projects/rhofloor/sketches/blueprints/Blueprint1_CrossStripBridge.lean:378) ends in `sorry` and its [downstream inequality](/home/futurepaul/.t3/projects/rhofloor/sketches/blueprints/Blueprint1_CrossStripBridge.lean:411) relies on it. Delete the refutation, the named 384-bit curve claim and the unexplained $2^{75}$ margin. For comparison, at $B=2^{160},S=2^{16},D=1$ the ratio of $n-1$ to the displayed proposed right-hand side is roughly $2^{58.83}$.

## 4. The anomalous comparison

[Lines 249–259](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/PROOF_DRAFT.md:249). The full-curve wrap and the centered doubling right side correctly detect $n\bmod p$. The closed-orbit identity is valid, but its left side is nonzero for every nonzero label precisely when $\operatorname{ord}_p(2)\nmid\operatorname{ord}_n(2)$ under $n<p$. **Counterexample:** $E:y^2=x^3+x+54$ over $\mathbb F_{127}$ has prime order 113 and generator $(2,8)$. The orders of two are 7 modulo 127 and 28 modulo 113. Both sides vanish modulo 127. This refutes the universal claim in the draft's general setup. For secp256k1 the special claim can be saved since $\gcd(p-1,n-1)=6$ and $2^6\not\equiv1\bmod p$. The four printed nonzero residues reproduce.

The abstract operator of 2A has the same rank on anomalous curves with distinct labels. The [comparison code](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/eraser3_round2_loops_and_jenga.py:471) adds a new coordinate $\varphi=ck$ only on the anomalous side. On both anomalous examples, $(x,y)$ alone gives $3/3$ and $(x,y,\varphi)$ gives $5/6$. Appending $k$ to $(x,y)$ gives $5/6$ on **all four ordinary test instances** as well. I reproduced $630/630$ at $p=211,D=12,B=19$ over 704 rows. That comparison uses a different degree and different coordinates. Smart's lift supplies an extra function on a finite set. Its oddness does not assign it degree one or a canonical polynomial representative in $\mathbb F_p(E)$. Neither 3A nor the degree argument needs anomalous exclusion. The nonzero right side in 3C leaves a compatibility question open.

## Literature and significance as of December 12, 2026

* **The closest prior art is the doubling lemma itself.** [Lange and Winterhof, COCOON 2002, `3](https://research.tue.nl/nl/publications/polynomial-interpolation-of-the-elliptic-curve-and-xtr-discrete-l/) studied polynomial interpolation of the half-range label from $x$ on dense sets. [Their AAECC 2003 paper, `5, Proposition 2 and Theorem 5](https://doi.org/10.1007/3-540-44828-4_7) gives $|S|\le4\deg F$ when one $F$ fits $x(kG)$ and $x(2kG)$ for $k\in S\subset[1,\lfloor n/4\rfloor]$. For arbitrary half-range sets, over the prime field in this regime their Theorem 5 gives $|S|(|S|-2)\le6(n-2)\deg F$. [Satoh, WCC 2005, `2](https://link.springer.com/chapter/10.1007/11779360_13) explicitly attributes the factor four to multiplication by two and uses degree-two and degree-three endomorphisms, including the $j=0$ example. Claim novelty, if any, for combining **two different branches** with forced complete bipartite subgraphs of the routing graph. The ingredients are [multiplicativity of degree and Silverman III.6](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=104) and the [Kővári–Sós–Turán bound](https://mathweb.ucsd.edu/~jverstra/Course-4-Revised.pdf#page=4).
* [Coppersmith and Shparlinski (2000)](https://doi.org/10.1007/s001450010002) treat multiplicative discrete logarithms and algebraic approximation. [Kopparty, Kothary and Shankar (October 2026)](https://arxiv.org/abs/2610.33452) give $(1+o(1))\sqrt{Dp}$ for univariate polynomials over $\mathbb F_p^\times$, $O(p^{2/5})$ for degree one and bivariate refinements. The $3/5$ exponent for covering by lines there would come from an actual single-function agreement bound. Here $3/5$ counts when a grid must occur. No corresponding impossibility follows without an additional theorem. These papers do not establish a Poisson covering lower or upper law for elliptic curves.
* For 2A, compare [the classical rational normal curve ideal](https://www.sciencedirect.com/science/article/pii/S0022404999001462) and the circuit polynomials in [Proudfoot and Speyer, Theorem 4](https://pages.uoregon.edu/njp/nbc.pdf). The latter is background over the complex numbers. The direct binary-form calculation above works in the field used here. The explicit anchored basis is a useful computational observation.
* [Smart (1999)](https://doi.org/10.1007/s001459900052) concerns trace-one curves and a lifted computation. The recent algorithm papers address a different complexity measure. [Akshima et al., 2026/3187](https://opencryptology.org/2026/3187/text) explicitly condition their analysis on the contraction result they use. [Kaarelson's project](https://github.com/kaarelkaarelson/fast-ecdlp) treats asymptotic running time. [Liu, Zhang and Ren, 2026/3020](https://opencryptology.org/2026/3020) and [Saroha's parameter analysis and extension, 2026/3145](https://opencryptology.org/2026/3145) address deterministic algorithms and crossover sizes. None supplies the missing incidence claim or conflicts with the restricted degree bound. I did not independently verify the separate Sulmone project claims in the sketch.
* I found no matching published theorem for exactly this trace-excluded, independently routed model. The geometric proof is elementary. Its main interest is in identifying precisely when the trace degeneracy is impossible for a polynomial wire. Priority and broad cryptographic significance are unestablished.

## Edits for the morning brief

1. [Lines 3–14](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/MORNING_BRIEF.md:3). Remove the proof-readiness, priority and blanket experimental claims. Use the sharpness example above. Explicitly distinguish a branch degree bound from a work factor. Say “nonconstant even part” since a shifted odd wire is also excluded.
2. [Lines 16–19](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/MORNING_BRIEF.md:16). Require an exact solver, a single nonconstant shared wire and lower-half starts. Give the $S>1$ scope separately. State that four small instances had no qualifying left line. Remove the claims of universal absence, uniqueness of the outstanding obstacle and comparative difficulty.
3. [Lines 21–23](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/MORNING_BRIEF.md:21). State the rank before evaluation. Retain the eight-point example. Delete the asymptotic disproof and the claimed full-rank range.
4. [Lines 27–39](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/MORNING_BRIEF.md:27). Keep the wrap and intercept identities only. Remove the universal orbit and feature-rank claims, Lean effort estimate and promise that one bucket suffices. Prioritize 3A, the corrected 3B and 2A for formalization.

**Suggested replacement.** An exact solver routing opposite points together has at most $6D$ points per branch when the branch and its negation do not sum identically to $n$. For a polynomial wire with nonconstant even part, every invertible Möbius combiner satisfies this exclusion. On secp256k1, $2^{160}$ buckets then require $D>2^{93}$, or $D>2^{94}$ for affine combiners. For unrestricted routing we can force certain incidence patterns in any putative small solver. We have no proof that such patterns are impossible. The cross-ratio calculation gives a rank formula before wire evaluation, and the eight-point example shows why the evaluated rank can be lower.
