# Seam 39F · What an IPS certificate can hide from a formal projection

Stage 1, base `ada3e3921c45f0387b31e65196559c6e8053cf0d`. Paper arguments and an [exact probe](probe_seam39f.py). No claim of priority or of independent verification of the imported circuit lower bounds.

## 1. Results and quantifiers

* **General obstruction (§2).** Over any field, every prescribed polynomial list of polynomial-order Taylor tests of an IPS proof can simultaneously see just a polynomial-size circuit, even on an exact linear certificate. Over $\mathbb F_2$ this holds at **all Boolean centers at once**. This rules out forcing a hard formal component by fixed small polynomial substitutions on every proof. There is also a converse characterization of the missing cost over $\mathbb F_2$ by the formal derivation of one explicit product from the Boolean axioms.
* **Transfer from the November results (§3).** Over any field, two small equations force directed Hamiltonian cycle from a linear combination of two coefficients of the Boolean correction, for arbitrary circuit depth and nonlinear use of all placeholders, subject to **two** semantic restrictions. One bounds a single pivot degree by four. The other allows unbounded powers on a growing number of different variables per monomial of that combination. The size bound is $\exp(\Omega((\log m)^2/(\log\log m)^2))$ using the November 24 HC paper. There is an independent weaker rate using the Anthropic theorem. Degree five already permits a polynomial-size linear proof with no repeated data variables in that slice. Allowing unrestricted repetitions permits a small linear proof even at degree three. These are actual formal proofs.
* **Independently ordered extended roABPs (§§4–6).** Over $\mathbb C$, even the single width-two binary value equation has a $2^{\Omega(n^{1/3})}$ tradeoff for nonlinear proofs, including quadratic extensions and all $n+1$ degree tests of 37F. Over **fixed $\mathbb F_2$**, a different single polynomial-size circuit equation gives a $2^{\Omega(q^{1/3})}$ bound for sums of independently ordered extended roABPs **even with free univariate labels of arbitrary degree**, with the precise extension budget in §6. Here $q$ is an indexing prime, the variable count is $O(q^2\log q)$, and the input itself is hard for the restricted representation. The lower bound concerns the placeholder certificate. The unrestricted proof is short.

There is **no general IPS size lower bound** here. Even a superpolynomial lower bound for one propositional proof system would not by itself separate NP from coNP.

Use a field $K$, variables $x$, and a list $F$ of small circuit polynomials including $B(x_i)=x_i^2-x_i$ for every Boolean coordinate. An IPS certificate is a circuit for a formal polynomial satisfying
\[
 C(x,0)=0,\qquad C(x,F(x))=1.                                      \tag{1}
\]
Write $y$ for main and $z$ for Boolean placeholders, with names refined below. A linear (Hilbert-like) certificate has the form $\sum Y_i g_i(x)$ in the full placeholder list $Y$. Size counts binary arithmetic gates, with sharing and field scalars. There is no degree bound unless stated. The lower bounds on ordered programs count the proof before substitution of the main equations. A polynomial given by a circuit need not have polynomial sparse encoding.

For use throughout, write $\operatorname{ml}_X$ for the unique polynomial affine in each $X_i$ giving the same Boolean values, leaving other symbols formal. Indeed
\[
 \operatorname{ml}_X H=\sum_{a\in\{0,1\}^X} H(a)\prod_{a_i=1}X_i\prod_{a_i=0}(1-X_i).
\]
Successive interpolation at zero and one proves uniqueness. Division by the monic $B(X_i)$ leaves precisely this remainder. Thus unsatisfiability on the cube gives existence of a linear proof, by choosing a nonzero equation and its inverse at every point, interpolating, and correcting the remainder. This is an existence argument without a size bound.

## 2. First two attacks on a universal projection

### Loop 1 · Try to force a hard functional inverse or separator

Take arbitrary jointly unsatisfiable main equations $f_1,\ldots,f_a$ over $\mathbb F_2$. Set
\[
 R=\prod_i(1-f_i),\qquad g_i=\prod_{j<i}(1-f_j),\qquad
 L=\sum_i y_i g_i.
\]
Sharing the prefixes costs $O(a)$ gates beyond the inputs. Formally $L(x,f)=1-R$, and $R$ vanishes on the cube. A single unsatisfiable $f$ has functional inverse one. For a split into $A,B$, even $1-\prod_{i\in A}(1-f_i)$ is zero on $A$-solutions and one on $B$-solutions when the private variables are retained. Substitution $C(x,f_A,0,0)$ likewise retains them. Nothing eliminates private variables here. Conflicting unit equations $x,1-x$ already have the exact proof $y_1+y_2-y_1y_2-z$.

**Repair and exact price.** For any positive integer $h$ of polynomial bit length, these three tasks have polynomially related circuit costs, including the inputs and $\log(1+h)$ in the cost.

1. Refute $(f,B)$ by general IPS.
2. Derive $R=\sum_i B(x_i)u_i(x)$ by circuits for the coefficients.
3. Derive $R^h$ in the same way.

In fact write $C(x,F)-C(x,0)=\sum F_i v_i$. This costs polynomial size even for exponential formal degrees. At each gate keep its two values and the vector for their difference, adding vectors at sums and using $ab-a'b'=(a-a')b+a'(b-b')$ at products. This proves linearization with the input circuits available. Multiply the resulting identity for one by $R$. Each main term contains $f_i(1-f_i)$. Over $\mathbb F_2$, the map $D(u)=u^2-u$ satisfies
\[
 D(u+v)=D(u)+D(v),\qquad D(uv)=u^2D(v)+vD(u).
\]
At variables $D(x_i)=B(x_i)$ and at constants $D=0$. Propagating vectors again proves 1 implies 2. Multiply by $R^{h-1}$ for 3. Conversely, given a derivation of $R^h$, add its placeholder version to $L(1+R+\cdots+R^{h-1})$. This gives a linear proof. Powers and geometric sums cost $O(\log(1+h))$ gates by concatenating pairs $(R^i,\sum_{j<i}R^j)$ by binary doubling. This equivalence does not keep depth, width or degree fixed.

In particular, for a circuit $U$ vanishing on the Boolean cube the single instance $1-U=0$ has exactly the formal Boolean-ideal problem for $U$, up to this overhead. A representation of the zero **function** has no bearing on its derivation cost.

### Loop 2 · Take formal coefficients or Hasse derivatives before Boolean reduction

For a set $S$ of base points put $J=\bigcap_{a\in S}(x-a)^{d+1}$, writing $(x-a)$ for the maximal ideal generated by the coordinate differences. A jet through order $d$ consists of all coefficients of total degree at most $d$ in $C(a+u,Y)$ with placeholders still formal. These are Hasse derivatives, including in small characteristic.

**Theorem 1 (simultaneous replacement).** For any IPS instance with an exact proof and any finite nonempty $S\subseteq K^n$, there is a polynomial $P(x,Y)$ linear in $Y$ of size polynomial in the input size, $|S|$ and $\log(d+2)$, and an exact linear proof $\widehat C$ such that
\[
                 \widehat C-P\ \in J K[x,Y].                         \tag{2}
\]
The construction of $P$ needs no proof. If a small proof exists, $\widehat C$ can also be taken small. For $K=\mathbb F_2$, $S$ the entire cube, the dependence on $|S|$ disappears.

**Proof.** More generally, for any ideal $J\subseteq K[x]$ and $P(x,0)=0$, the condition $1-P(x,F)\in J$ is necessary and sufficient for $P$ to agree modulo $J$ with an exact proof. Necessity follows by substitution. Given any proof $C_*$ use
\[
             \widehat C=P+(1-P(x,F))C_* .                            \tag{3}
\]
This preserves linearity if both are linear. Choose $i(a)$ with $F_{i(a)}(a)\ne0$, which exists by (1). Let $u_a=F_{i(a)}(x)/F_{i(a)}(a)$, $E=\prod_a(1-u_a)$. Telescoping as in Loop 1, replacing $u_a$ in the summand by $Y_{i(a)}/F_{i(a)}(a)$, gives $P_0(x,F)=1-E$. Use $P=P_0\sum_{j=0}^{d}E^j$. Its residual is $E^{d+1}\in J$. Over $\mathbb F_2$ simply use $E=R,P_0=L$. Apply (3), linearizing $C_*$ first if necessary. $\square$

**What this excludes.** Fix polynomially many polynomial substitutions $(x,Y)=(\phi(Z),\psi(Z))$ with small circuits and take components in $Z$ through polynomial degree $d$. Include $\phi(0)$ in $S$ for each map. Since each $\phi_i(Z)-\phi_i(0)$ has zero constant term, the results for $\widehat C$ equal those for $P$. At each wire keep degrees $0,\ldots,d$, using
$[uv]_j=\sum_{k=0}^j[u]_k[v]_{j-k}$, for $O((d+1)^2)$ overhead. The same proof allows arbitrary extra formal parameters in $\psi$, and Taylor orders in the original inputs by increasing the budget by the orders taken. In particular **no such fixed list can force even one hard component for every proof**. Any efficient circuit postprocessing of the same observations is equally exposed. The claim also holds for a fixed polynomial list of centers over an extension when working over that field. For any finite field of order $Q$, all rational centers can be treated simultaneously with $E=\prod_i(1-F_i^{Q-1})$ and placeholder factors $Y_iF_i^{Q-2}$, at $O(\log Q)$ power cost per equation.

This obstruction uses the quantifier over **all certificates**. It does not turn the local substitute into a global proof. In particular, if one assumes a small proof to derive structural facts specific to small circuits, the existence of a possibly large $\widehat C$ alone does not supply those facts. The theorem also does not make a sum over exponentially many evaluations cheap, treat substitutions with poles at the center, or bound the cost of interpolation that eliminates private variables. For a coefficient in a pivot leaving $X$ formal, a subsequent bounded-degree **formal** slice in $X$ still falls under the theorem. Reducing all of $X$ modulo $B$ first is a different operation, which will be essential next.

## 3. A hard coefficient at arbitrary depth and two explicit escape proofs

### 3.1 The instance and the coefficient identity

Let $m\ge3$, and use three families $x_{iab},u_{iab},v_{iab}$ of Boolean variables, jointly called $X$, with $i,a,b\in[m]$. Indices $i$ are cyclic. For a group of bits, the literal product specifying exactly a prescribed one-hot string is its chosen variable times the complements of the rest.

Construct two flags $A,D$.

* In $A$, for each $i$ test that the $x_i$ and $u_{i+1}$ tables are both one-hot, selecting $(a,b)$ and $(b,c)$ respectively. At $i=1$ require $a=1$. Also, for each $a$, test one-hotness among all $v_{iab}$ with this $a$. Multiply all these tests. A test is the sum of the literal products for its allowed choices.
* In $D$ require each triple $(x_{iab},u_{iab},v_{iab})$ to be equal, by multiplying $xuv+(1-x)(1-u)(1-v)$ over triples.

The groups *within each flag* are disjoint. Thus each flag is multilinear, Boolean-valued on the cube, and has a polynomial-size constant-depth formula with unbounded fan-in. Each alone even has a polynomial-width roABP by reading one group after another, taking a direct sum for its literal products. The two orders can differ.

A simultaneous pass picks one outgoing edge at each time, uses each tail once and joins its head to the next tail. Starting at 1 makes this a **unique** encoding of each directed Hamiltonian cycle. Exactly $3m$ bits are on. In the interpolation formula for $\operatorname{ml}_X(AD)$ every accepted point therefore contributes first in degree $3m$, with coefficient one. After keeping just that degree, send $u,v$ to one and $x_{iab}$ to $Z_{ab}$. The result is formally
\[
            \mathrm{HC}_m(Z)=\sum_{\pi\ \text{one cycle}}\prod_a Z_{a,\pi(a)}.   \tag{4}
\]
No sum over rotation choices and no division by $m$ occurs. In contrast, setting $u,v$ to one **before** taking the component is unjustified.

Take one more Boolean variable $t$, $B=t^2-t$ and
\[
 U=1+B,\qquad V=1+tB,\qquad W=1+(t+1)B.
\]
These are pairwise coprime. Their differences are up to sign $B,tB,(t-1)B$, and each polynomial is one at 0 and 1. Use the two equations
\[
 f_1=(1-A)V+A UW=0,\qquad
 f_2=V((1-D)U+DW)=0.                                                  \tag{5}
\]
Both left sides are one on the cube. Relative to 38F we change the flags, use a single pivot and remove a redundant factor of $V$ in the first row. This last change gives the exact cutoff below.

For an arbitrary proof write the placeholders as $(y_1,y_2,w,z)$ for $f_1,f_2,B(X),B(t)$ and define
\[
 \mathcal K(X,t)=1-C(X,t,0,0,0,B(t)),\qquad H=[t^3]\mathcal K+2[t^4]\mathcal K.                 \tag{6}
\]
At any Boolean $X$ with flags $i,j$, keep $t$ formal. Subtract the specialization in (6) from (1). Every surviving monomial of the difference used a main placeholder. Thus
\[
 \mathcal K=P_{ij}Q,\qquad (P_{ij})=\begin{pmatrix}V&V\\ U&W\end{pmatrix},
 \qquad Q(0)=Q(1)=1.                                                  \tag{7}
\]
Indeed $P_{ij}$ is the gcd up to a unit, as seen by cancelling it using pairwise coprimality. The endpoint values follow from (1). This uses no derivative with respect to $y$.

**If $\deg_t \mathcal K(a,t)\le4$ for every Boolean $a$**, then for the cubic entries $Q=1$, while for $U$ it can be $1+cB$. The functional in (6) kills $BU=t^4-2t^3+2t^2-t$. Hence
\[
 H(a)=1-A(a)+A(a)D(a),\qquad
              \operatorname{ml}_X(H-1+A)=\operatorname{ml}_X(AD).     \tag{8}
\]
The bound on the pivot is after evaluating $X$ and after cancellations. $\mathcal K$ may have arbitrarily high formal degree in $t$ with coefficients vanishing on the cube. Only coefficients through four are extracted by convolution. On the cube (8) is the precise consequence. Formal extraction requires one more step.

### 3.2 Cost of that step

For $N=3m^3$ variables let $M_i$ interpolate in $X_i$ at zero and one and $T_i=M_i-I$. These operators commute on different coordinates. Put
\[
       S_r=\sum_{J\subseteq[N],\ |J|\le r}\prod_{i\in J}T_i.
\]
A monomial with at most $r$ coordinates of exponent at least two is sent to its multilinearization. Indeed all omitted terms in $\prod(I+T_i)$ annihilate it. A $T_i$ uses three copies, including the unchanged argument. Consequently on a size-$s$ circuit this operator costs at most
\[
          O\!\left((s+N+1)\sum_{j\le r}\binom Nj 3^j\right).          \tag{9}
\]
Neither the locations of the repetitions nor any of their exponents are needed. An additional fixed set of $b$ exceptional coordinates, with no condition at all on them, can first be interpolated at a factor $O((b+1)2^b)$ by full assignment expansion. Equivalently apply $S_r$ on the remaining variables. No step requires gates to compute multilinear polynomials.

**Theorem 2.** Assume the Boolean pivot degree condition of (8). Suppose every monomial of $H$ repeats at most $r$ variables outside a fixed set of $b$ coordinates. Write $L_K(m)$ for any lower bound on binary arithmetic circuit size for exact directed HC over $K$. Then
\[
       L_K(m)\ \le\ (s+\operatorname{poly}(m))\operatorname{poly}(m)
                      \,2^b\sum_{j=0}^r\binom Nj 3^j .               \tag{10}
\]
Here $s$ is the size of the entire unrestricted-depth proof, with arbitrary nonlinear dependence on all placeholders. The same conclusion holds if the formal polynomial obtained by interpolating the exceptional set first meets the $r$ condition.

**Proof.** Use (6) at constant cost per gate and apply (9) to $H-1+A$, with the exceptional set treated first. By (8) this gives the full interpolant of $AD$. Keep homogeneous degrees through $3m$ at cost $O((3m+1)^2)$ per gate, as in §2, and use (4). All operations are over $K$. $\square$

Taking the [November 24 HC theorem, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf) as an external input gives, for each fixed characteristic, $s\ge\exp(\Omega(\ell))$ with $\ell=(\log m)^2/(\log\log m)^2$ when $b+r\log m=o(\ell)$. Indeed the loss in (10) has log $O(b+(r+1)\log m)$ after factoring out $s+1$. Independently [Anthropic's exact theorem](https://github.com/anthropics/formal-math/blob/main/vp-vnp/Statement.lean) gives the same implication with $\ell=(\log m)^{4/3}$. Converting subtractions into addition and multiplication by $-1$, and counting scalar and variable leaves as gates, costs at most a constant factor plus the input count. Both rates are superpolynomial in the actual polynomial input length. Exact circuits suffice. We do not require an approximation argument or an assertion about arbitrary multiples of HC.

### Loop 3 · Hide the entire correction in one more pivot power

The telescoping proof of 38F (18) applies before any lower bound is attempted. In (5),
\[
 R_A=(1-A)t+A(1+(t+1)U),\qquad
              f_1=1+B R_A,\qquad C=y_1-zR_A .                       \tag{11}
\]
This works formally over every field. Here $\mathcal K=f_1$ has pivot degree five at $A=1$, realized by a cycle. $H$ is affine in the multilinear $A$. The proof misses the degree condition by exactly **one**. It is even small as an ordered program in a suitable order. More precisely $[t^3]UW=0$ and $[t^4]UW=-1$, so $H-1+A=-2A$. In characteristic two the attempted extraction is identically zero for every $m$.

### Loop 4 · Keep degree three and repeat the data

At fixed flags, write $L_{ij}$ for a combination of the two placeholders giving $P_{ij}$ on the actual equations. Use $y_1$ in row zero. In row one cancel $P_{1j}$ from both equations. The remaining pair is $(W,V)$ or $(U,V)$. Use $-tW+(1+t)V=1$ and $(1-t^2)U+tV=1$, respectively. Interpolate $L_{ij}$ and $P_{ij}$ separately with the four literal products for flags $A,D$, obtaining $L_*$ and $P_*$. Use
\[
 C=L_*+z(1-P_*)/B+R_w .                                               \tag{12}
\]
The quotient is an explicit polynomial since all four entries are one at both endpoints. Choose $R_w$ linear in $w$ giving $P_*-L_*(f_1,f_2)$ on substitution. Here is a polynomial-size construction. The discrepancy has bounded degree in two abstract flag symbols and vanishes at their four Boolean pairs identically in $t$. Divide by the two flag Boolean polynomials. For a local flag test, expand its square on pairs of literal products. Distinct choices have a conflicting literal pair $x(1-x)=-B(x)$. For an individual product telescope the squared literals against the original ones using $B(1-x)=B(x)$. Telescope again for products of tests. This gives the required flag Boolean polynomials as small explicit combinations of $B(X)$. Replace those factors by $w$. It proves both identities of (1), including off the cube.

Now $\mathcal K=P_*$, $\deg_t \mathcal K\le3$, and $H=1-A+AD$ formally. Each data exponent is at most two. The product $AD$ realizes the entire Boolean signal by repetition, at small circuit size. A blanket extension of (10) to individual degree two would be false. Conversely the fragment is nonempty even with $r=b=0$. Instead of flag interpolation, interpolate $L_{ij},P_{ij}$ over **all** assignments to $X$ using full literal products. The discrepancy then vanishes on the cube formally in $t$ and division by $B(X)$ gives $R_w$. The specialized $H$ is multilinear. This proof may be exponential.

### 3.3 Residual and dual checks

When the pivot condition fails, define $E(a)=([t^3]+2[t^4])(P_{ij}(Q-1))$ pointwise using (7). For $G=H-1+A$ without any restrictions, the exact error accounting is
\[
 \operatorname{ml}_X(AD)
     = S_r G+(\operatorname{ml}_X-S_r)G-\operatorname{ml}_X E.         \tag{13}
\]
Here $\operatorname{ml}_X E$ denotes interpolation from its table. Equation (11) puts the difficulty in the last term. Equation (12) makes it zero but leaves the repetition correction. At $r=0$ the latter has a hard projection up to subtraction of a small projected circuit.

**Rank on the actual instance.** Write $\Pi$ for taking formal degree $3m$ and then applying the substitution of (4). Let $L_1=\sum_b Z_{1b}$ and $L=\sum_{a,b}Z_{ab}$. Each joined test in $A$ needs two positive literals, and each tail test needs one. At the minimum degree the complements supply constants, each $u$ choice supplies a factor $m$ after summation, and each $v$ choice a factor $m^2$. Hence
\[
       \Pi(AD)=\Pi(A)=m^{3m} L_1 L^{m-1},
\]
since $D$ has constant term one. Every permutation monomial has the same coefficient $\eta=m^{3m}(m-1)!$ here, zero in characteristic two.

Take $m=4h$ and partition the vertices into quadruples $a_i,b_i,c_i,d_i$ cyclically indexed by $i\in[h]$. Flatten coefficients by source rows, putting $a_i,b_i$ on the left and $c_i,d_i$ on the right. Index $2^h$ row monomials by independent swaps of the destination list $(c_i,d_i)$ from $(a_i,b_i)$. Index $2^h$ column monomials by independent swaps of $(b_i,a_{i+1})$ from $(c_i,d_i)$. Every combined monomial is a permutation. Equal swap bits give a two-step transition $a_i\to b_i$, $b_i\to a_{i+1}$, while a mismatch returns $b_i$ to itself in two steps. Thus (4) gives the identity matrix on this submatrix. With $J$ all ones, (11) has projected $\operatorname{ml}_X E$ matrix $-2\eta J-I$, and (12) at $r=0$ has projected $(\operatorname{ml}_X-I)G$ matrix $I-\eta J$. Both ranks are at least $2^h-1$, and exactly $2^h$ in characteristic two. For the squared proof (11) in characteristic two, $H=0$ and $G=1+A$, so the error again has full rank there. This computes the cost in this particular cut of discarding the respective terms. Rank at one cut alone gives no unrestricted circuit lower bound.

For more explicit rank and derivative controls take characteristic two. Write $D^{(\alpha)}$ for the coefficient of $h^\alpha$ in $F(X+h)$. Frobenius implies $D^{(\alpha)}F^{2^a}=0$ unless each $\alpha_i$ is divisible by $2^a$, in which case it is $(D^{(\alpha/2^a)}F)^{2^a}$. Thus a first mixed derivative kills squares. But for $U_0=\prod_{i=1}^k(1+l_i r_i)$ and $G_0=\prod_i(1+l_i^2 r_i)$, both Boolean matrices are tensor powers of the invertible matrix with rows $(1,1),(1,0)$. Their rank is $2^k$. Keeping only squarefree formal terms in $G_0$ leaves 1. The lost matrix has rank exactly $2^k-1$ by Boolean zeta triangularity, since $U_0-1$ has a diagonal coefficient matrix with just the empty entry removed. Squaring $U_0$ gives the same loss. Moreover
\[
             G_0-U_0=\sum_i B(l_i)r_i
             \prod_{a<i}(1+l_a^2 r_a)\prod_{a>i}(1+l_a r_a)
\]
is an explicit short Boolean correction. Replacing $U_0$ by $G_0$ in $1+B(t)U_0$ gives the same effect on the coefficient of $t$ in the pivot proof $y-zG_0$. In (11) itself squaring the certificate remains a proof, kills all odd Taylor powers, and destroys the pivot bound. The repeated-variable example (12) already needs no Frobenius powering.

A functional killing only bounded-degree shifts, as in the degree argument of [BP4 #4B](../../../RhoFloor/HybridSwapFmmAndBounty4BFloor.lean#L3401), has no implied bound on the products above. In the Boolean quotient a linear functional annihilating **all** shifts of a jointly unsatisfiable list kills one by Loop 1, so cannot be normalized at one. Rank preservation under even integral perturbations compares reductions of the *same* matrix. The two different matrices of formal squarefree terms and Boolean values here are not related by such a perturbation. This explains why the [Track 5 Frobenius rule](../../../RhoFloor/Frontier/Track5.lean#L3270) and its integer-lift inequality cannot remove the last two terms of (13).

## 4. How the ordered programs are charged

The next results are independent of the November lower bounds. A roABP multiplies matrices of univariate polynomials, one layer per variable in a fixed permutation, between constant boundary vectors. Width is the maximum intermediate dimension, at least one. Parallel labels at one entry are combined. A proof is a sum of $p$ programs of width at most $w$, in arbitrary **independent** orders of inputs, placeholders and extension variables. A skipped variable can be inserted with an identity matrix.

Allow $t$ nonrecursive extension definitions $e_j=L_j(x)M_j(x)$, products of two affine forms in the original inputs, with an equation $e_j-L_j M_j=0$ for each and its own placeholder. Extensions represent field values and have no extra Boolean axioms. The same arguments work if such axioms are allowed for definitions Boolean on the cube only when their placeholders also vanish on every slice being used. We impose no such extra axioms in the model. Substituting the definitions and setting their equation placeholders to zero yields an ordinary formal certificate $\bar C$ by (1), even for nonlinear use of those placeholders. For standalone representations the definitions can even differ per summand. The program polynomial before substitution has individual degree at most $d$ in the $e_j$ in each summand, with no restriction on the other variables unless specified. Call $\tau=t\log_2(d+1)$. Arbitrary dense quadratics, or chains of quadratic gates, need separate accounting.

### 4.1 Compilation after scalar specialization

Leave $M$ original bits live, fix all other inputs and all placeholders to scalars over a field extension if desired, and substitute the extension definitions. The induced order of live bits is independent of the scalars. At a prefix cut in one program, put the formal extension variables occurring before the cut on the left, the rest on the right. The matrix of coefficients indexed on each side by the Boolean assignments there and the exponent vectors of that side's extensions has rank at most $w$. Indeed, factor the matrix product at the cut and take coefficients on each side. One may truncate coordinates to $0,\ldots,d$ even if higher terms cancelled.

Each extension on the left is $(a(x_L)+b(x_R))(c(x_L)+e(x_R))$. Its $i$th power, $0\le i\le d$, is a sum of $(d+1)^2$ products of a function of $(x_L,i)$ and a function of $x_R$, by binomial expansion. The right functions use the powers of $b,e$, **independent of $i$**. Use the reversed statement for right extensions. Multiply the decompositions and sum out the exponent indices on their own sides. All prefix evaluation ranks are at most
\[
                         w'=w(d+1)^{2t}.                             \tag{14}
\]
This is precisely the mixed-cut computation of [Track 47](../../../RhoFloor/Frontier/Track47ExtRoABP.lean#L125), giving $w4^t$ at $d=1$. Its `extOrder_compile` is a statement about Boolean prefix ranks. To get actual programs, take at each cut a basis of the functions on the suffix obtained by fixing a prefix. Restriction of a basis member at the next bit to 0 or 1 lies in the next span. Interpolate the two transition matrices affinely in that bit. Boundary vectors select the original function and evaluate constants at the end. This gives width $w'$ on the cube, hence a prefix interval program with at most $(M+1)w'$ vertices. The zero function can use width one. This is a functional compilation, which is sufficient **after** using the formal IPS identity. The linear specialization `extIPS_specialize` alone would not establish a nonlinear identity off the cube.

### 4.2 A common partition and a cheaper extension estimate

Here is a self-contained prefix version of the many-imbalance argument of 37F. Only prefixes are needed after (14). Assume $M$ even. Take an integer $k\ge1$ with $b=\lfloor M/(4k^2)\rfloor\ge1$, and put $r=\lfloor b/16\rfloor$. In each order use $b$ consecutive blocks of $4k^2$ bits and a possible remainder. For a uniform balanced red-blue partition the probability that an order has fewer than $r$ blocks of absolute imbalance at least $k$ is at most
\[
                       (M+1)\exp(-b/64).                             \tag{15}
\]
For independent signs the sum $Z$ in a length-$h=4k^2$ block satisfies $\mathbb E Z^2=h$, $\mathbb E Z^4=3h^2-2h$ by expansion. Cauchy–Schwarz on $Z^2$ over $Z^2\ge h/4$ gives probability at least $3/16$. For the independent success count $S$ of mean $\mu\ge3b/16$, $\mathbb E2^{-S}\le e^{-\mu/2}$. Markov bounds $\Pr(S\le\mu/2)\le e^{-(1-\ln2)\mu/2}\le e^{-b/64}$. Conditioning on balance costs at most $M+1$ since the central binomial term is largest.

For a good order and width $w$, expand at block boundaries in at most $w^b$ choices of states. Each term is a product on disjoint blocks. A block with $h$ bits and imbalance $v$ has evaluation rank at most $2^{(h-|v|)/2}$ by the smaller dimension. Kronecker products multiply the ranks. Thus substituting (14) gives a per-program bound $(w4^t)^b2^{(M-rk)/2}$ when $d=1$. This alone allows $t=o(M^{1/3})$ with $k=\lfloor M^{1/3}\rfloor$.

There is a sharper choice. **Expand the program in the $t$ extension variables just once** before substituting their definitions. There are at most $(d+1)^t$ coefficients. Each has the original width $w$ and order, since one takes the specified coefficient matrix at the unique layer of each extension. Across the red-blue partition the substituted monomial has rank at most $(d+1)^{2t}$ by the same binomial argument. Entrywise multiplication costs at most the product of ranks by expanding outer products. Taking the better estimate and summing over programs yields the following bound for the whole sum whenever all its orders are good.
\[
 \operatorname{rank}\ \le p\,\min\{(w(d+1)^{2t})^b,\quad
                          w^b(d+1)^{3t}\}\,2^{(M-rk)/2}.              \tag{16}
\]
The event of goodness is independent of coefficients and scalar specializations. A common partition exists if $p(M+1)e^{-b/64}<1$. No prefix of a first program was assumed to be a prefix of another.

## 5. Loop 5 · Give every summand its own order and quadratic extensions

Use $f=1+\sum_{i=1}^n 2^{i-1}x_i$ over $\mathbb C$. Its Boolean values are exactly $1,\ldots,2^n$, and it has width two in every order by multiplying upper unitriangular matrices. Let $y,z$ be the main and Boolean placeholders. For the substituted certificate $\bar C$, form the following $n+1$ polynomials $H(X,T)$, where $X$ denotes the remaining inputs.
\[
\begin{array}{c|c|c}
 & H & L(X)\\ \hline
0 & \bar C(x,T,0) & f(x)\\
i\ge1 &\bar C(x_{-i},x_i=T,\ y=0,\ z=\mathbf e_i B(T))
 &-(1+\sum_{j\ne i}2^{j-1}x_j)/2^{i-1}.
\end{array}                                                         \tag{17}
\]
Write $D_j$ for the degree in $T$ of each row, $D_*=\min_j D_j$. If the pre-substitution individual degrees in $y,x_i,z_i$ are bounded by $d_y,d_i,d'_i$ per summand, then $D_0\le d_y$ and $D_i\le d_i+2d'_i+2td$. The latter term charges the definitions. In all rows fixing $T$ leaves precisely the scalar specialization of §4, even when an extension involves the pivot. Thus all $n+1$ rows meet the prefix interval hypotheses separately.

**Theorem 3.** For each row drop at most one more bit by fixing zero to leave even $M\ge n-2$ bits. If the common partition condition after (16) holds, then
\[
 2^{rk/2}\le D_j^2 p\,\min\{(w(d+1)^{2t})^b,\ w^b(d+1)^{3t}\}.         \tag{18}
\]
In particular for $\tau=o(n^{2/3})$, $\max(p,w,D_*)\ge2^{\Omega(n^{1/3})}$. For polynomial $p,w$ and $\tau=o(n/\log n)$, **each** $D_j$ is $2^{\Omega(n/\log n)}$ or larger.

**Proof.** In all rows $H(X,0)=0$ formally and $H(X,L)=1$ on the remaining cube. In the pivot row set $x_i=L$ in (1), killing $f$ and leaving only $B(L)$ potentially nonzero. This use of a non-Boolean input requires the formal identity. The affine $L$ is injective and never zero there. Hence $D_j\ge1$ and $(H/T)(X,L)=1/L$. At any balanced partition the evaluation matrix of $1/L$ is full rank $2^{M/2}$. Its entries are $1/(u_a+v_b)$ with each list distinct. A linear dependence of columns gives a rational function $\sum c_b/(U+v_b)$ vanishing at all row labels. Clear denominators. The numerator has degree less than their count, hence vanishes identically. Substitution $U=-v_b$ gives $c_b=0$.

Interpolate $H/T$ at $D_j$ distinct nonzero scalars and substitute $L$ into the interpolation basis. Each basis polynomial of $L$ has rank at most $D_j$ at any cut by collecting powers of the left affine contribution. Use (16) on all samples at the same cut and sum. This proves (18), even with degree cancellation between programs. Take $k=\lfloor M^{1/3}\rfloor$, so $b,r=\Theta(M^{1/3})$. Failure of the probability condition already forces the claimed $p$. Otherwise the inequality gives
\[
          2\log_2 D_j+\log_2 p+b\log_2 w+3\tau\ \ge rk/2 .
\]
Either $\log_2 w=\Omega(k)$ or the last two terms leave a positive constant fraction of $rk$ to $2\log_2D_j+\log_2p$. For polynomial $p,w\le n^a$ take $k=\lceil128(a+1)\log_2 n\rceil$. Then $r\ge b/32$ eventually, the probability condition holds, and $b\log_2w\le bk/128$. The remaining cost is $\Omega(n/\log n)$. $\square$

The shortcut (11) cannot apply to this main equation, whose values at the two endpoints of every input coordinate differ. A repeated data variable, as in (12), is already allowed in each univariate label. Taking its powers does not alter the rank bounds on Boolean evaluations. Re-reading the variable in a different layer is outside the model. An alternative attack puts $1-\prod_{v=1}^{2^n}(1-y/v)$ at just the $y$ layer. It passes the cube test but has a nonzero formal residual. (17) still tests every input and Boolean placeholder pair. The theorem charges at least one specialized degree. It is silent when they are all free. The distinct-value hypothesis fails over a fixed finite field. For example in characteristic two the binary weights reduce to a single bit, giving a root. We now change both the equation and the argument.

## 6. Loop 6 · Try unlimited powers in every layer over fixed $\mathbb F_2$

A two-valued pivot $1+B(\lambda)a(X)$ with a Boolean flag $a$ is a poor first attempt. Even the data-independent polynomial
\[
                    1-(1-y)(1+z-y)
\]
vanishes at zero placeholders and gives one at both $y=1,1+B(\lambda)$, $z=B(\lambda)$. The remaining discrepancy involves $B(\lambda)^2(a^2-a)$ up to sign, with a cheap general correction for any small $\mathbb F_2$ flag by Loop 1. A degree argument based just on the number of roots also fails for free labels. We instead arrange many distinct **formal** values and bound the dimension of the univariate label space.

### 6.1 An explicit single equation

Let $q$ run through sufficiently large primes, $k=\lfloor q^{1/3}\rfloor$, $I=\mathbb F_q^2$, $N=q^2$. The prime indexes a finite combinatorial design only. The proof field can be **any** $K$, in particular $\mathbb F_2$. For $c\in\{0,1\}^k$ use the graph
\[
 S_c=\{(a,\sum_{j=0}^{k-1}c_j a^j):a\in\mathbb F_q\}\subset I .
\]
Each graph has size $q$ and two different graphs meet in at most $k-1$ positions by the root bound.

Use $2N$ data bits and $2N$ addresses of $\lceil\log_2(2N)\rceil$ bits each. Read the data at the successive addresses into two tables $l,r$ indexed by $I$, using zero for invalid addresses. We only need settings that permute the data bits. Let $\Delta=\{a\in I:l_a\ne r_a\}$. Decode a word $c$ if $|\Delta|\ge k$ and $\Delta\subseteq S_c$, and output the zero word otherwise. Such a word, when present, is unique. Let $a_j$ be polynomial circuits giving the decoded bits.

The following construction bounds both the circuit size and its formal degree by polynomials in $q$. Read an address by summing its literal indicators times the corresponding bits. Form difference bits $\delta_a=l_a+r_a-2l_ar_a$. For each point in lexicographic order the bit for being the $j$th support point is its difference bit times the coefficient of $s^{j-1}$ in $\prod_{a\ \mathrm{earlier}}(1-\delta_a+s\delta_a)$. Track powers through $k$ by convolution. For the first $k$ points require that all exist and their first coordinates are distinct. These are polynomially many Boolean tests.

Interpolate the degree-$<k$ polynomial through those points. To see the circuit cost over **any** $K$, represent each element of the design field $\mathbb F_q$ by $q$ one-hot bits. A binary operation is implemented by summing products of indicator pairs giving each result, with a default for division by zero on rejected inputs. An iterated modular product or sum uses a sequence of these gates. Its formal degree is at most the sum of the argument degrees. Evaluate the Lagrange formula at each of the $q$ possible first coordinates by a sum of products of table lookups. Obtain the coefficient vector from the first $k$ evaluations by the fixed inverse Vandermonde matrix over $\mathbb F_q$, again using table lookups and iterated sums. Check that each coefficient is a bit and every support point agrees. Multiply the output bits by the conjunction of the validity tests. Extra products and sums here are a constant number of successive stages of polynomial arity, so the degree stays polynomial. The lookups simulate finite tables on bits, with no embedding of $\mathbb F_q$ into $K$.

Introduce Boolean inputs $\lambda,T_0,\ldots,T_{k-1}$ and use one main equation
\[
            f=1+B(\lambda)\prod_{j<k}(1+T_j a_j)=0.                  \tag{19}
\]
The circuit and its formal degree are polynomial in $q$. The Boolean cube gives $f=1$. An exact unrestricted linear proof is $y-z_\lambda\prod_j(1+T_j a_j)$. Thus this is a deliberate test of the restricted representation. A replacement for (19) by clauses or free extension gates is not part of the claim.

**Theorem 4.** In the model of §4, for (19) with $\tau=o(q^{2/3})$,
\[
                         \max(p,w)\ge 2^{\Omega(q^{1/3})}.            \tag{20}
\]
There is no charge for the degrees or sparsities of univariate labels on inputs and placeholders, including $y$. For $d=1$ this allows $o(q^{2/3})$ quadratic definitions. The statement even gives the following tradeoff for all sufficiently large $q$, with an absolute $\gamma>0$.
\[
        \log_2(2p)+\log_2(2w)+\tau/q^{1/3}\ge\gamma q^{1/3}.
\]
The latter form will follow by taking each normalized term sufficiently small in the proof.

### 6.2 Distinguishing labels without a degree bound

After eliminating extensions, fix all addresses and data to Boolean values, leave $\lambda,T$ formal, set their Boolean placeholders to their actual $B$ values and all other Boolean placeholders to zero. The polynomial
\[
                 P(Y)=1-\bar C(\ldots,Y,\ldots)
\]
is nonzero in $K(\lambda,T)[Y]$ since at $\lambda=T=Y=0$ it gives one. It belongs to the scalar extension of a single subspace $\mathcal U\subseteq K[Y]$ of dimension $h\le1+pw^2$. Use the span of one and every entry of every main-placeholder matrix. Each program traverses this layer once, all other entries being independent of $Y$. This remains true after substitution of the allowed definitions.

Put $\alpha_c=1+B(\lambda)\prod_{j:c_j=1}(1+T_j)$. Every nonzero $P$ in this extended span vanishes at **at most $h-1$** of the $\alpha_c$. To see this, choose a basis $u_1,\ldots,u_h$ over $K$ with strictly increasing degrees, by elimination of leading terms. The leading monomials of the $\alpha_c$ in lexicographic order with $\lambda$ first are the distinct $\lambda^2\prod_{c_j=1}T_j$. For any $h$ words sort their leading exponent vectors in increasing lexicographic order. The determinant of the evaluation matrix $u_i(\alpha_c)$ has a unique largest monomial among the leading terms of the permutation products. It assigns increasing degrees to increasing vectors. Indeed swapping any inversion raises the exponent sum lexicographically by a positive integer times a lexicographically positive difference. Lower monomials in any product cannot catch up. The leading scalar is nonzero in every characteristic. Thus any $h$ evaluations have zero kernel. If $h>2^k$ the asserted bound on zeros is automatic.

The scalar extension is just the rational-function field for the formal identity, with no input sampling from a growing field. In particular even a sparse label using iterated Frobenius powers is covered.

### 6.3 Forcing too many zeros

Take $M=2q$ and use $k$ above as the block parameter of §4.2, hence $b,r=\Theta(q^{1/3})$. Put $L=2^k$. Fix a uniform random permutation of the $2N$ bits by the addresses. For any word $c$, leave the two copies of $S_c$ live. In each fixed program order the red-blue word on these $2q$ live positions, red for $l$, blue for $r$, is uniform balanced. This follows by first conditioning on the set of live positions and then uniformly assigning the $q$ left positions there. **One** permutation is used for all words and all programs. By (15) the expected fraction of words bad in at least one order is at most
\[
                        p(2q+1)\exp(-b/64).
\]
If $\log_2 p$ is a sufficiently small multiple of $q^{1/3}$ this is less than $1/4$. Fix a permutation with at least $3L/4$ good words. No independence across words or common prefix assumption is used.

For a good word, assign any common string to $l,r$ outside $S_c$. On the two free tables of length $q$ form the $2^q$ by $2^q$ matrix of $P(\alpha_c)$, now allowing the data in $P$ to vary. Its entries are over $K(\lambda,T)$. At Hamming distance at least $k$ the support of differences decodes to $c$. The main value is then $\alpha_c$, so (1) forces the entry to be zero **as a polynomial in the formal parameters**. Every column has at most
\[
             V_q=\sum_{j<k}\binom qj\le k q^k
\]
nonzero entries. Conversely by (16), since $Y=\alpha_c$ is now a scalar and all extensions have the prescribed form on the live data, the rank is at most
\[
                        1+p w^b(d+1)^{3t}2^{q-rk/2}.                 \tag{21}
\]
A basis of columns covers the support of every column, so the number of nonzero diagonal entries is at most $V_q$ times (21). This step does not assume that diagonal entries are independent.

For uniform diagonal data $l=r$ on all $N$ positions the probability that $P(\alpha_c)\ne0$ is thus at most
\[
                  V_q(2^{-q}+p w^b 2^{3\tau-rk/2})<1/4             \tag{22}
\]
for every good word if $\log_2 p,\log_2 w$ are at most sufficiently small constants times $q^{1/3}$ and $\tau$ is at most a sufficiently small constant times $q^{2/3}$. Indeed $rk=\Theta(q^{2/3})$ and $\log_2 V_q=O(q^{1/3}\log q)$. This estimate is uniform in the fixed outside string. By averaging over the **same** diagonal data for all the good words, there is one setting with at least $9L/16$ zero evaluations. Yet $1+pw^2<L/2$ when the constants are small enough. Section 6.2 contradicts this, proving (20) and the tradeoff. $\square$

**Price of the input.** In fact the very same argument rules out a small representation of $f$ by this model. Replace $P$ by $Y-f$, with label span $\langle1,Y\rangle$. It is never the zero polynomial in $Y$, and at a scalar $Y=\alpha_c$ its matrices still obey (21). Thus the difficulty would already be present if the verifier needed to compute the input in the restricted class. Neither this argument nor a width claim for the main equation survives granting a free oracle for $f$. In contrast (17) uses a genuinely easy input but needs a degree charge. Both results allow unbounded proof depth.

## 7. Comparison and boundaries

The references here specify the mathematical inputs and nearby models. I inspected the statements and relevant arguments, without rebuilding the external Lean projects.

* [OpenAI, November 23, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/VP-and-VNP-are-different-November-23-2026/paper.pdf) uses a universal path-count polynomial and gives a degree-component border lower bound of $\exp(\Omega((\log n)^{5/4}))$. The [November 24 hierarchy paper, Theorem 1.1 and Lemma 4.2](https://github.com/openai/math/blob/main/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/paper.pdf) treats the grid state sum and separates the formula, branching-program, circuit and verifier-sum classes. Its balanced slot argument factors a degree-$d$ coefficient of a product across **complementary** sets of slots. After Boolean reduction multiplication uses $U\cup V=S$ with overlaps allowed. The two flags in §3 demonstrate exactly why the complementary-slot step fails there. We use the [November 24 HC paper, §§1 and 1.3](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf) only after restoring a literal coefficient identity. Its quantitative bound permits approximation of the degree-$m$ coefficients alone. The [formalization notes](https://github.com/openai/math/blob/main/lean/docs/379.md) distinguish this rate from the eventual exact superpolynomial HC result and the grid border statement.
* [Anthropic, definitions](https://github.com/anthropics/formal-math/blob/main/vp-vnp/Statement.lean) and [proof entry points](https://github.com/anthropics/formal-math/blob/main/vp-vnp/Solution.lean) use the same directed edge orientation as (4). `Solution.mainTheorem` invokes `Paper.thm_allfields` and `mainTheoremApprox` invokes `Paper.thm_approx`. The latter asks for a Laurent-series computation with specified constant coefficients and no negative powers, across all monomials. The exact bound used in (10) has an absolute positive constant and an eventual threshold per characteristic. Permanent would exclude characteristic two in both sources.
* [Grochow–Pitassi, §1, Lemma 1.12 and following discussion](https://arxiv.org/abs/1404.3820) describe the coset of certificates and the direction from appropriate IPS lower bounds to Valiant lower bounds. Theorem 1 exhibits a specific low-cost representative **modulo** a prescribed ideal and an exact lift using a proof. The polynomial cost of the lift itself remains the issue. [Forbes–Shpilka–Tzameret–Wigderson, §§5–7, Corollary 7.3](https://theoryofcomputing.org/articles/v017a010/) distinguish functional inversion and hard multiples, and already obtain nonlinear single-roABP hardness with a hard input in large characteristic. We use no hypothesis that all nonzero multiples of HC are hard.
* [Govindasamy–Hakoniemi–Tzameret](https://arxiv.org/abs/2205.07175) and [Hakoniemi–Limaye–Tzameret, Theorems 44 and 65](https://arxiv.org/abs/2412.20114v1) treat low-depth functional arguments, low individual degrees and the Boolean-instance barrier. [Behera–Hansen–Limaye–Srinivasan, Appendix A, Lemma A.1](https://arxiv.org/abs/2601.06299v1) already connect a polynomial-size multilinear IPSLIN′ proof of lifted subset sum to VP = VNP using Clique. Thus a multilinear inverse consequence of a new Valiant separation alone would be an inadequate comparison. Equation (8) uses the *Boolean correction* of nonlinear proofs, applies even at two elements and needs neither global multilinearity nor fixed depth. The two restrictions and short bypasses are essential.
* [Behera–Limaye–Ramanathan–Srinivasan, ICALP 2025](https://doi.org/10.4230/LIPIcs.ICALP.2025.22) distinguish growing extensions from fixed characteristic. [Elbaz–Govindasamy–Lu–Tzameret, Theorems 24, 46 and 49](https://arxiv.org/abs/2506.17210v1) include fixed-field multilinear low-depth and roABP results and a functional barrier. [Chatterjee–Ghosal–Mukhopadhyay–Sinhababu, Theorem 1.6](https://doi.org/10.4230/LIPIcs.FSTTCS.2025.22) give independently ordered sum bounds for IPSLIN′. Our fixed-field argument keeps all powers of the main placeholder and uses a polynomial input presented by a circuit. The input limitation of §6 matters in comparing these results.
* [Fabris–Limaye–Srinivasan–Yehudayoff, Theorem 29](https://doi.org/10.4230/LIPIcs.CCC.2026.22) address interval programs with exponent $1/5$ under full rank. The 37F report at `92e8e8945874`, §§2–4, proposes $1/3$ with an argument for all interval chains. Section 4 here needs only a prefix chain per summand and proves its common-cut estimate directly. The changes are the actual extension costs in (16)–(18) and the design and formal label argument of §6. The 38F report at `7c0fd3ef8df4`, §§3 and 6, supplied the common-factor test and the two attacks (18) and Loop 4. Both attacks work here on the new equations. The [local linear and split lemmas](../../../RhoFloor/VpVnpBooleanAndIpsFenceFloor.lean#L1129), [Sketch 63](../../63-border-det-depth5-and-functional-ips.md) and [Sketch 24](../../24-x2x-phase-transition.md) motivate the distinction between evaluations, multilinear representatives and formally computed polynomials.
* [Hakoniemi–Limaye–Tzameret on hard CNFs](https://arxiv.org/abs/2605.04544) use feasible interpolation for roABP-IPSLIN. [Alekseev et al., TR26-316](https://eccc.weizmann.ac.il/report/2026/316/) treat semantic polynomial calculus and semantic bounded-depth Frege with parity, with depth and instance hypotheses. The present systems are algebraic, with no CNF, semantic proof system or private-variable elimination result. In particular the existence of an efficient **shared-variable** interpolant does not follow from the split lemma. By [Cook–Reckhow](https://doi.org/10.2307/2273702), NP = coNP is equivalent to the existence of **some** polynomially bounded propositional proof system. IPS also raises a polynomial identity testing issue for deterministic verification. No conclusion about all such proof systems follows.

The exact remaining general task over $\mathbb F_2$ can therefore be phrased without placeholders. Produce small equations for which **every** circuit vector deriving the product $R$ of Loop 1 from $B(X)$ is large. Local derivative information alone is insufficient by Theorem 1. An argument via (13) would have to exclude the actual correction circuits (11) and (12), which is impossible on (5). A different unrestricted instance or a genuinely global invariant is needed.

## 8. Reproduction

Run from the repository root.

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B rhofloor/sketches/blueprints/seam_39f_unrestricted_depth_ips_from_nov2026_vp_vnp/probe_seam39f.py)
```

The [probe](probe_seam39f.py) uses only integers, finite-field arithmetic and exact fractions. Its checks raise explicitly even under `-O`. Both runs printed `Seam 39F PASS`.

* Formal identities include prefix residual powers 1 through 5, substitution at all four binary centers in two variables and three rational centers, both small proofs in §3 at the flag level, and division witnesses. There were 19 admissible quotients in (7) over the three fields of orders 2, 3 and 5 with degree cutoff four, counting flag pairs separately. The sieve tests include failure with one fewer repeated coordinate allowed. The Hasse and Boolean residual tests reach powers eight and rank loss 31.
* The tour comparison uses all permutations through $m=7$ and gives counts $2,6,24,120,720$ starting at three. For $m=3$ it also evaluates all $2^{18}$ assignments of the three copies restricted to the union of the two timed tours, then performs full integer Möbius inversion. This checks a restricted table within the $2^{81}$ cube. The swap construction independently traces every permutation in its submatrices at $m=4,8,\ldots,24$ and checks both projected residual ranks over $\mathbb F_2$ and their lower bounds over $\mathbb F_{101}$.
* The extended binary-value proof has four actual specialized degrees $8,9,9,9$, with 20 interpolations using nonconstant sample values and off-sample targets. The rank checks include 4,096 rectangular subcube cuts at $n=6$, attainment of $4^2=16$ for two mixed gates, 720 specialized prefix cuts (small enough that their width estimates alone are loose), and two different orders admitting 16 common balanced partitions where the block estimate for their sum is strictly below full rank.
* For a small design with $q=5,k=3$ chosen separately for overlap testing, the probe checks every subset of every graph, invalid supports and all 56 three-row evaluation determinants for one label basis including degree 65,536 over $\mathbb F_2$. At a separate specialization over $\mathbb F_{257}$ the eight matrices for the explicit proof have ranks $0,17,17,17,17,17,17,17$. A separate sparse matrix checks a nonvacuous column-cover bound. These finite tests do not establish the asymptotic probability estimates, the universal quantifiers over proofs, or the November theorems.
