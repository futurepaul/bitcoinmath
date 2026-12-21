# Seam 81X · Latin supports, ternary rigidity and periodic tests

All results below are proved here. Logs are binary. Averages on finite sets are uniform unless specified. A NOF term is a product of functions on the three pairs. Rank counts terms in an exact sum over the indicated field. Latin means one supported triple per pair in every projection. Amplitudes there can be arbitrary nonzeros. Changing them costs nothing by rescaling the first pair factors.

## 1 · Two routes past double logs

### Loop 1 · Coupling every occupied cell (unconditional, existential)

**Some Latin supports of side $2n$ have rank $\Omega(n^{1/3})$ simultaneously over all fields.** In fact the following random construction succeeds with probability $1-o(1)$.

Greedily choose $m=\lfloor n^2/6\rfloor$ triples on $[n]^3$ without repeating any pair, uniformly among legal choices. Each previous triple blocks at most $3n$ choices, so any one unordered support has probability at most $m!/(n^3/2)^m\le(1/(3n))^m$.

For a formal $r$-term expression with separate indeterminates for every pair, slot and term, associate to each support the integer polynomial multiplying the $m$ output entries there. This couples all its matched squares. Its coefficient vector is zero-one since each choice of summands is recoverable from its first-pair variables. The union of possible monomials has size at most
$$D=\binom{n^2}m^3 r^{3m}\le (21^3r^3)^m$$
for large $n$, by choosing occupied pairs and their term labels in each slot ($m!\ge(m/e)^m$ by integrating $\ln x$).

Among supports realizable at rank $\le r$ over even one field apiece, the $M$ coefficient vectors have distinct subset sums. Otherwise subtract and evaluate at a realization of any surviving support. All other products vanish by equal cardinality, and the surviving coefficient $\pm1$ works in every characteristic. Thus $2^M\le(M+1)^D$, with $\log(M+1)\le n^3+1$. Take $r=\lfloor n^{1/3}/32\rfloor$. Multiplying the bound on $M$ by the single-support probability gives $o(1)$.

To complete without changing the small cube, fill the holes of the $n$-square with $n$ new symbols by decomposing its bipartite graph into matchings. Indeed pad a bipartite graph on equal sides to maximum degree regular by pairing deficits with parallel edges. A positive regular bipartite graph has a perfect matching since every subset has at least as many neighbors by counting edges. For completeness, in a maximum matching an unmatched left vertex reaches by alternating paths only matched right vertices (else augment), whose partners together with the start give more left vertices than neighbors, impossible. Peel matchings repeatedly. Next color missing row-symbol incidences by the $n$ new columns by the same argument (maximum degree $n$, every row has degree $n$). Missing column-symbol incidences are now $n$-regular and give the last $n$ rows. Restriction proves the claim. This method has a counting ceiling of order $n^{1/3}$ for dense partial tables with $m=\Theta(n^2)$ using this $D$ and subset-sum test, since there are at most $\binom{n^3}m\le(O(n))^m$ supports. It does not select a hard group law.

### Loop 2 · Quasirandom Latin tables (unconditional, explicit)

**Theorem.** Suppose the Latin graph $\Lambda$ of side $N$ satisfies for all vertex boxes
$$\left||\Lambda\cap(X\times Y\times Z)|/N^2-xyz\right|\le\eta,$$
where lower case denotes ambient densities. If $L\ge2$ is integral, $N^{-1}\le\eta\le 2^{-2^{44} L^5}$, any subset of at least $2^{-L}N^2$ true triples has a false triangle, a triple outside $\Lambda$ whose three pairs occur in the subset. Consequently for $\eta=N^{-\Omega(1)}$ rank is $\Omega_q((\log N)^{1/5})$ over every fixed finite field of size $q$, with unrestricted cancellations.

For $xyz=1$ in a group (here letters are elements), the forbidden pairs are exactly
$$(x,y),\quad(xg,y),\quad(x,gy),\qquad g\ne1.$$
Indeed the false third coordinate must invert $x' y=x y'$, so $g=x^{-1}x'=y'y^{-1}$. The proposed $x'y'=xy$ reverses one step. The graph $y=x^{-1}$ is free since each row has only one point. The usual abelian corners follow in additive notation.

Let $k$ be the minimum coloring avoiding a single-color false triangle. For unit amplitudes each color yields a product of its projection indicators and these sum exactly to the target. Conversely a nonnegative real decomposition gives such a coloring by choosing one covering term per positive. Over a finite field at rank $r$, record at each positive, per term, first-factor zero if applicable, otherwise second-factor zero if applicable, otherwise both nonzero entries. Normalize the two lists on the double-nonzero positions by their respective first entries there. This set is nonempty. Mixing the first two factors from same-record positives gives their coordinatewise product at any third such positive up to a common nonzero scalar. Pairing with its third factors forces a nonzero. Thus
$$k\le ((2+(q-1)^2)^r-2^r)/(q-1)^2.$$
This proves the rank implication and also the **conditional** $\Omega_q((\log N)^c)$ implication for any abelian corner bound of density $\exp(-\Omega((\log N)^c))$.

**Explicit family.** Take $G=\mathrm{SL}_2(\mathbb F_s)$ for odd primes $s$, $N=s(s^2-1)$ by choosing a nonzero first column and then the second. Every nontrivial unitary action has dimension at least $(s-1)/2$. Indeed the upper unitriangular subgroup of order $s$ diagonalizes by the projections averaging against its $s$ complex characters (geometric summation). A nonzero frequency gives its whole orbit under multiplication by nonzero squares by conjugating with $\mathrm{diag}(a,a^{-1})$. If the subgroup acts trivially so does its lower conjugate, and elementary additions generate the group. To see the latter, make the upper left entry nonzero if needed, clear the lower left and upper right, and use
$U(a)V(-1/a)U(a)=\left(\begin{smallmatrix}0&a\\-1/a&0\end{smallmatrix}\right)$
for upper and lower additions, multiplying by the same expression at $-1$ to obtain the diagonal.

On functions on $G$ with uniform $L^2$ norm, $Tf(x)=\mathbb E_y f(y)(1_Z((xy)^{-1})-z)$ has squared Hilbert-Schmidt norm at most one by summing squared kernel entries with uniform weights. Reindex the output by $u=x^{-1}$, giving kernel $1_Z(y^{-1}u)-z$, invariant under simultaneous **left** translation. Hence $T^*T$ commutes with left translations. It kills constants, so every positive eigenspace is a nontrivial action and its eigenvalue is at most $2/(s-1)$ by the trace. Cauchy applied with $1_X,1_Y$ gives the box estimate with $\eta=\sqrt{2/(s-1)}$. This proof uses only the finite-dimensional spectral theorem (maximize the Rayleigh quotient and recurse on the orthogonal complement). A direct power family with fixed base such as $A_5^m$ has constant box discrepancy lower bound by projecting to one factor and taking three identity fibers.

**Proof of the box theorem.** Here and below $X,Y,Z$ denote current nonempty vertex sets. Keep the selected triples inside their box. Write $d$ for their number divided by $N^2xyz$, initially at least $2^{-L}$. Assume no false triangle. Put
$$p=8L,\quad b=4p(L+2),\quad H=2^{18}L^3,\quad a=2^{24}L^4,\quad T=2^{36}L^5.$$
We find a subbox increasing $d$ by a factor $>1+1/512$, retaining at least $2^{-a}$ of $X$ and $2^{-b}$ of each other side. Only $X$ pays for intersecting sparse neighborhoods. Through $2048L$ steps we have $y,z\ge2^{-H}$ and $xyz\ge2^{-T}$ by multiplication. Thus $d\le1+\eta 2^T<2$, whereas $(1+1/512)^{2048L}2^{-L}>2$ by binomial expansion. It suffices to prove one step under these bounds.

Use relative uniform averages on current sets. Normalize the three projection indicators on $XY,XZ,YZ$ to mean one, calling them $f,g,k$ respectively. Their denominators are $dz,dy,dx$. Each has a majorant of the form $\nu/d$, where on $XY$, $\nu$ is the indicator of completion in $Z$ divided by $z$, and likewise cyclically. Each $\nu-1$ has absolute rectangle integrals at most $\epsilon=\eta 2^T$ by hypothesis. The same holds against products of $[0,1]$ functions by averaging level sets, with factor four for signed functions bounded by one. On the two edges meeting $X$, $f,g,\nu\le M=2^{H+L}$. For clarity all error absorptions below follow from
$$\epsilon(10M)^{4p^2} 2^{4a+4b+4L}<2^{-100},\qquad
 2^{-a}M^{2p+1}<2^{-100},$$
by substitution.

Suppose no increment exists. Then on rectangles of relative sides at least $2^{-a},2^{-b}$, $f,g$ average at most $1+1/512$. Write $d_f(v)=\mathbb E_u f(u,v)$ for $u\in X,v\in Y$, and similarly for $g$. The set $d_f>1+1/256$ has measure below $2^{-b}$, and its integral is at most $2^L(2^{-b}+\epsilon)$ by the majorant. Thus $\mathbb E(1-d_f)_+=\mathbb E(d_f-1)_+<1/200$. The good set $Y_0=\{d_f\ge9/10\}$ loses at most $1/20$ in both uniform and $k$-marginal mass since the latter marginal equals $d_f$. Likewise take $Z_0$.

Put $D(v,w)=\mathbb E_u f(u,v)g(u,w)$ and $C=D-d_f-d_g+1$. The only triangles of projections are exactly the selected triples (by uniqueness of pair completion), so
$$\mathbb E kD=1/(N d^2xyz)<1/100.$$
On $Y_0\times Z_0$, $-C\ge4/5-D$. Hence $\mathbb E k\,1_{Y_0\times Z_0}|C|>7/10$. By convexity and $k\le2^L\nu$,
$$\mathbb E 1_{Y_0\times Z_0} C^p\ge 2^{-L}(7/10)^p-4\epsilon(2M)^{2p}>(1/2)^p.$$
Indeed $C=\mathbb E_u(f-1)(g-1)$, so expanding the power tests $\nu-1$ against separated functions with the indicated bound. This replacement avoids paying for the sparsity of $k$ in the moment order.

Expand again over $p$ independent $u$'s and apply Cauchy between the $v$ and $w$ averages. For at least one edge, say $f$, the kernel $A(v,v')=\mathbb E_u(f(u,v)-1)(f(u,v')-1)$ has $\mathbb E_{v,v'\in Y_0} A^p>(1/2)^p$ (conditioning only increases the resulting nonnegative integrals). Every integer moment of $A$ is nonnegative by expansion as an average of squares. To uncenter, take the odd power $s=2p+1$. On the good set $\mathbb E_u f(u,v) f(u,v')\ge4/5+A(v,v')$. The odd power is monotone even at negative values. Expand $(4/5+A)^s$ and retain just the term of degree $p$. On returning to the full sets this gives
$$\mathbb E_{Y^2}(\mathbb E_X ff')^s
 \ge (19/20)^2(4/5)\binom{2p+1}p(2/5)^p>(1+1/32)^s.$$
At $p=16$ the binomial coefficient is $1166803110$ and the last inequality holds by powering. The left side grows by $(2/5)(2p+3)(2p+2)/((p+1)(p+2))>3/2$ per unit increase, faster than the right. Indeed writing $B(u_1,\ldots,u_s)=\mathbb E_v\prod_i f(u_i,v)$, the left side before bounding is $\mathbb E B^2$ by expansion. By power means the complete $s$ by $s$ grid average $\mathbb E B^s$ exceeds $(1+1/32)^{s^2/2}$.

For the opposite bound put $U_j=\mathbb E_{v_1,\dots,v_j}(\mathbb E_u\prod_{i=1}^j f(u,v_i))^s$, $U_0=1$. For fixed samples write $R$ for the common neighborhood in $X$ of relative size $t$, and $m_0=1/(dz)\le M$. Their contribution before averaging is $(tm_0^j)^s$. Adding one sample multiplies it in expectation by $\mathbb E_v(\mathbb E_R f)^s$ for $t>0$. If $t<2^{-a}$ the new absolute contribution is at most $(2^{-a}M^s)^s$. Otherwise $\mathbb E_R f>1+1/512$ on a set of measure at most $2^{-b}$ by the no-increment assumption. Also $\mathbb E_R\nu>2$ on a set of measure at most $2^a\epsilon$ by rectangle discrepancy. Consequently the multiplier is at most
$$(1+1/512)^s+2^{-b}2^{(L+1)s}+2^a\epsilon M^s<(1+1/256)^s.$$
Thus $U_s\le (1+1/256)^{s^2}(1+s(2^{-a}M^s)^s)$, a contradiction. This proves the step and the theorem.

**Limits.** Box mixing alone on one rectangle cannot be applied to arbitrary pair tests. For example the three completion indicators for a subset of triples have true product mean equal to its density, even if each pair density is small. Each step pays for neighborhoods in $X$ at a cost depending on $y,z$, while the other sides pay only $b$ bits each. Charging all sides the neighborhood cost could compound across steps. Linear prime-field rank for these groups, a power of bit length for every Latin table and an all-field power bound for a fixed group law remain open here.


## 2 · Walsh rigidity and depth three

### Loop 3 · A self-contained moment proof (unconditional)

Write $N=2^n$, $\chi_y(x)=(-1)^{x\cdot y}$ on binary vectors and $H=(\chi_y(x))$. Over $\mathbb F_3$, changing at most one percent of entries leaves rank
$$r\ge \max_{t\in\mathbb Z_{\ge0}}\frac{t(n-7)-3t^2}{\log 3}.$$
In particular $r>n^2/80$ for $n\ge16$, by rounding $(n-7)/6$ to the nearest integer and using $\log 3<8/5$. Without errors $H^2=NI$ by character orthogonality.

Factor the changed table as $a_x\cdot b_y$ in dimension $r$ (choose a column basis). Retain the rows $X$ of error at most $1/50$ so $|X|\ge N/2$. Set $\omega=\exp(2\pi i/3)$, $\phi_\eta(x)=\omega^{\eta\cdot a_x}$, $F_y(\eta)=\mathbb E_X \chi_y\phi_\eta$, $F=F_0$, $T_j=\mathbb E_\eta|F|^{2j}$ for uniform ternary frequencies. Then $T_0=1$, $T_j\ge3^{-r}$ from zero frequency. Orthogonality (a nontrivial character averages to zero by translation) gives
$$\sum_y |F_y|^2=N/|X|.$$

At step $j\ge1$ sample $\eta$ with density $|F|^{2j}/T_j$ and $y$ uniformly from a column set $Y$. For any complex $e_y(x)$ with rowwise $\mathbb E_Y|e_y(x)|^2\le v$,
$$\mathbb E_{\rm sampled}\left|\frac{\mathbb E_X e_y\phi_\eta}{F}\right|^2\le v.$$
Indeed expand $|F|^{2j-2}|\mathbb E_X e_y\phi_\eta|^2$. Averaging $\eta$ retains tuples of $2j$ rows with equal sums of the two halves of $a$-vectors. Their proportion is $T_j$ by the same expansion. The two error factors average in absolute contribution to at most $v$ by Cauchy. Dropping zero-$F$ frequencies before expanding only decreases the nonnegative average. Also with $R=T_j/T_{j-1}$, $U=F_y/F$, 
$$\mathbb E_{\rm sampled}|U|^2\le N/(|X||Y|R).$$

Take all columns. Put $h_y=\omega^{a_x\cdot b_y}$ and $e_y=h_y+1/2-i\sqrt3\,\chi_y/2$. Both $e_y,\chi_y e_y$ have $v=3/50$ since distinct cube roots are at squared distance three. If $R>2^{15}/N$, with probability at least $1/8$ we have $|U|\le1/32$ and the absolute error ratios above at most $5/16,5/8$ respectively. The union bound costs at most $1/16+(3/50)((16/5)^2+(8/5)^2)$. On this event
$$|F(\eta+b_y)|,\ |F_y(\eta+b_y)|\ \ge |F(\eta)|/8,$$
by expanding $h_y$ and $\chi_y h_y$ (the two lower ratios are $1/2-\sqrt3/64-5/16$ and $\sqrt3/2-1/64-5/8$).

Integrate $|F|^{2j}$ over the event with uniform measures. Upper bound it there by $8^{2j}|F(\eta+b_y)|^{2j-2}|F_y(\eta+b_y)|^2$. Translation and the displayed sum of squares give $T_j/8\le 8^{2j}(2/N)T_{j-1}$. For $j\ge2$ both alternatives give $R\le2^{6j+4}/N$. For $j=1$, $T_1$ is the collision probability of row labels. Distinct Walsh rows disagree on half the columns so retained labels are distinct by the error bound, giving $T_1=1/|X|$. Multiplying gives the claimed inequality.

### Loop 4 · Robust residue gates without squaring the score rank

Suppose $X_*,Y$ are arbitrary subsets of the binary sides, $l=\log(|X_*||Y|/N)$. A ternary score matrix $W$ whose fixed residue test predicts the Walsh sign on this rectangle with error fraction $\le2^{-20}$ has
$$\mathrm{rank}_3 W+1\ \ge\ \max_{t\in\mathbb Z_{\ge0}} [t(l-19)-3t^2]/\log 3.$$
For a constant test and $l\ge 19$, this is vacuous as a hypothesis since the mean Walsh sign has magnitude at most $2^{-l/2}$ by orthogonality and Cauchy. For $l<19$ the bound is trivial.

Otherwise subtract the singleton residue from $W$ at cost at most one in rank, and use $\tau=\pm\chi_y$ with the singleton corresponding to $+1$. Retain half or more of the rows with error $\le2^{-19}$. Factor the shifted score and repeat Loop 3. For $h_\pm=\omega^{\pm a_x\cdot b_y}$ on correct entries,
$$(1+\tau)h_\pm=1+\tau,\qquad h_++h_-=(1+3\tau)/2.$$
Each of the three differences has modulus at most four. With $R>2^{17-l}$, the probability of any of these three error ratios exceeding $1/64$, or $|U|>1/64$, is at most $3\cdot 16\cdot2^{-19}64^2+2^{-16}64^2<1/2$.

Write $A_\pm=\mathbb E_X\phi_\eta h_\pm/F$, $B_\pm=\mathbb E_X\tau\phi_\eta h_\pm/F$. On success
$$|A_\pm+B_\pm-1|\le2/64,\qquad |A_++A_--1/2|\le(5/2)/64.$$
Some orientation has both moduli at least $1/8$. Otherwise each $A$ is within $1/8+2/64$ of zero or one, impossible on summing. Translate as before, summing both orientations. This yields $R\le2^{6j+3-l}$ in this case, hence $R\le2^{6j+16-l}$ overall. Multiply to conclude.

**Circuit consequence.** Bits come in $h$ triples $(x_i,y_i,z_i)$. Let $F=\bigoplus x_i y_i z_i$. Use any acceptance set modulo three or six on $W=c_0+\sum c_j Q_j$ for integer weights and arbitrary binary quadratics (parities of degree at most two monomials). Active means $3\nmid c_j$. Let $b_j$ be the binary rank of its $xy$ coefficient block, $b$ the analogous rank for the combined parity $P=W\bmod2$ at modulus six, zero at three. With uniform error $\le2^{-23}$ on $F$,
$$2+\sum_{\rm active}2^{b_j}\ \ge\
 \max_{t\in\mathbb Z_{\ge0}}\frac{t(\lceil h/2\rceil-b-21)-3t^2}{\log 3}.$$

Indeed choose $z$ with weight $n\ge\lceil h/2\rceil$ (probability at least half) and fix the inactive input coordinates of $x,y$, incurring error at most $2^{-22}$ by averaging. On the remaining Walsh problem split rows into cosets of the left kernel of the parity block. Inside each, parity splits into a row bit plus a column bit by expanding about the representative. Keep a largest class on each side. These rectangles together have mass at least $1/4$, so one has error at most $2^{-20}$, with $l\ge n-b-2$. At modulus three skip the parity step. On this rectangle use the fixed ternary branch. Over $\mathbb F_3$ each bit equals its sign minus one. A quadratic sign has rank at most $2^{b_j}$ since removing row and column signs leaves that many possible Walsh rows. Apply the robust bound. This gives a quadratic gate bound for bounded $b_j$ and $b\le(1/2-\epsilon)h$, even with unrelated dense pure blocks. For a single unrestricted cross block, one sign can already be the full Walsh matrix. Thus the low-score-rank premise cannot be deduced just by counting gates.

### Loop 5 · Exponential exact bound with arbitrary interactions off one direction

**Theorem (unconditional).** Choose any invertible affine change separately inside each triple. In the new coordinates $(x,y,z)$ require only that the polar matrices on the $x$ variables of the active quadratics have rank at most $r$. A polar is the symmetric binary matrix of off-diagonal coefficients with diagonal zero. All other coefficients and the entire parity mask are free. For exact computation of $F$, with $S$ active gates,
$$\log(1+S)\ \ge\ \tfrac12\min\{(h/2)\log(4/3),\,h/4-3r\}.$$
In particular $r\le h/32$ suffices for exponential size. The same holds with $h$ replaced by the number of selected triples on which the condition holds, by fixing the rest.

If $r\ge h/12$ the right side is nonpositive, so assume $r<h/12$. Work over $\mathbb F_3$. A sign of a quadratic of polar rank $b$ on $x$ has Fourier support in an affine coset of its polar image of size $2^b$. Indeed translating by any kernel vector multiplies the sign by a scalar, so all occupied characters agree on the kernel. Characters are a basis by orthogonality. With $y,z$ varying the coset is shifted by an affine function of them. On each triple the cubic coefficient of the target is still one, since XOR of all eight values extracts it and permutations preserve XOR. Thus up to a scalar the target as a function of $x$ is one character with frequency $s=y\wedge z$ plus an affine shift.

For any fixed codimension $m$ subspace and any affine shift of this frequency, the probability of membership is at most $(3/4)^m$. Expand the membership test by averaging real characters over the orthogonal space. A character of weight $w$ has expectation in modulus at most $2^{-w}$ since each occupied bit contributes a two-bit product plus linear terms, of bias $1/2$ in modulus by summing one bit. Pivot on $m$ independent positions of the orthogonal space, whose bits are uniform independent. Ignoring other positions gives the claim.

The target sign has a representation $f+(-1)^P g$ where $f,g$ each sum at most $D=1+S+\binom S2$ scalar quadratic signs, each involving at most two active gates. Indeed interpolate either parity branch by the three residue indicators $1-(W-u)^2$ and combine by half-sum and half-difference. Use the sign conversion and square signs to one. At modulus three take $g=0,P=0$. The summands have $x$ polar rank at most $2r$. Write $b$ for that of $P$.

If $b\le h/2-2r$, the target frequency must occur in some summand, including its optional parity shift. Thus $1\le 2D(3/4)^{h/2}$. If $b>h/2-2r$ and $g$ is nonzero for some fixed $y,z$, then
$$2^b\le (D2^{2r})(1+D2^{2r}).$$
Here is the needed uncertainty argument. Multiplying the input by the parity sign conjugates translations of $x$ to translations times characters of every frequency in the polar image, by taking first differences. Equivalently, translating the **physical input** leaves its frequency support fixed and shifts the **output frequency support** by every vector of that image, up to nonzero signs. Thus the span of those translated physical inputs has dimension at most the input support size, while their images need at least $2^b$ divided by output support size since a basis selected among them must cover their union of supports. Apply this with the Fourier sparsities of $g$ and target minus $f$.

If $g$ vanishes identically the first coverage argument works with $b=0$. Also $S\ge1$ since a function of the parity bit alone has binary degree at most two. Thus $2D\le(1+S)^2$. The first case gives $2\log(1+S)\ge(h/2)\log(4/3)$, and the second gives $2\log(1+S)>h/4-3r+1/2$ by $1+D2^{2r}\le2D2^{2r}$.

**Separation of hypotheses.** Even $r=0$ permits all $xy,xz,yz,yy,zz$ blocks independently. For example take an arbitrary invertible dense $xy$ matrix and its single off-diagonal-entry flips as gates, with arbitrary $xz,yz$ blocks. The span modulo within-triple quadratics has dimension at least $h(h-1)$. These small flips alone could be charged as low rank changes. To see separation even after allowing such changes, take a family of $h$ matrices on the first $\lfloor h/2\rfloor$ rows and last $\lfloor h/2\rfloor$ columns such that every nonzero binary sum has rank $>\lfloor h/10\rfloor$. Independent uniform matrices work for large $h$ since any rank $\le t$ matrix of side $m$ factors through dimension $t$ and there are at most $2^{2mt}$ such products, so union bound over $2^h-1$ sums. For bounded-rank residuals of rank $C\ge1$ this forces independence of every $\lfloor h/(10C)\rfloor$ representatives modulo locals by subadditivity, already linear. No explicit circuit computing the target is presumed. Unrelated quadratics without a directional restriction remain open.


## 3 · Loop 6 · 80W periodic test to modulus six · SPLIT PORT

**PORT.** Write the accepted sign $A$ on residues as $\sum_{t=0}^5 a_t \zeta^{tW}$ with $\zeta=\exp(2\pi i/6)$, $a_t=\mathbb E_{v\bmod6} A(v)\zeta^{-tv}$. Orthogonality gives $\sum|a_t|^2=1$, hence mass at most $\sqrt6$. Reduction modulo six is exact for arbitrary integer weights.

Fix the party $z$. For each harmonic reduce $tc_j$ modulo six. Drop zeros, combine **all threes** by XOR into one quadratic sign (including their mixed blocks). Of the rest, factor every gate on $xz$ or $yz$ alone as a local phase. A quadratic with both kinds of terms and no $xy$ block need not be local as a bit phase of order three or six. For each remaining bit use
$$\xi^Q=(1+\xi)/2+((1-\xi)/2)(-1)^Q,\qquad \xi=\zeta^{tc_j}.$$
The two absolute coefficients are $1/2,\sqrt3/2$ in some order. Thus if $u_t$ bits are expanded, the mass for this harmonic is $|a_t|c^{u_t}$ with $c=(1+\sqrt3)/2$. Combine identical products by adding coefficients, absorbing constant signs. Keep local phases when comparing products.

Each resulting term $j$ of coefficient $w_j$ has, at fixed $z$, two unit local factors and sign $(-1)^{x^\top B_j y}$ for a **fixed** binary matrix. Put $\lambda=1/\sqrt2$, $\rho=(1+\lambda)/2$. Its unsigned correlation with the target sign is at most $\lambda^{\mathrm{rk}(B_j+\mathrm{diag}(z))}$. Indeed for rank $b$ the Walsh matrix of the sum block has $2^b$ orthogonal row types of squared length $2^h$, each repeated $2^{h-b}$ times. Cauchy, or projecting onto the normalized row types, gives the bound after division by $2^{2h}$. Therefore exact agreement requires
$$1\le \min_z\sum_j |w_j|\lambda^{\mathrm{rk}(B_j+\mathrm{diag}(z))}
 \le\sum_j |w_j|\mathbb E_z\lambda^{\mathrm{rk}(B_j+\mathrm{diag}(z))}
 \le\rho^h\sum_t |a_t|c^{u_t}.$$

**Sharp averaging.** Reveal the diagonal in order. For any fixed leading principal block of rank $b$ and fixed bordering column and row, both enlarged ranks are at least $b$, and at least one is at least $b+1$. Indeed border an invertible $b$-minor, whose new determinant toggles. Conditional expectation thus costs at most $\rho$ per step, with equality for diagonal $B$. This also proves stochastic domination of binomial rank by coupling the better bit to a fresh fair success each time. The exponential rate holds even for actual local-factor correlations. For a diagonal mask of even weight $2m$, pair the active bits and take the local $y$ sign of the sum of the $m$ paired products. Its Walsh transform on the active positions has constant normalized magnitude $2^{-m}$ by summing each pair, so choose the matching $x$ sign. At odd weight ignore one pair of input bits $x_i,y_i$ at cost $1/2$ instead of $\lambda$. Local choices may depend on $z$. Thus the rank envelope is attainable within a constant in the relaxed model.

In particular $u=\max_{a_t\ne0}u_t$ obeys $u\ge \alpha h-\log(\sqrt6)/\log c$, $\alpha=\log(1/\rho)/\log c$. Arbitrarily many local gates or order-two masks are permitted. For a joint list of $d$ binary generators for all the expanded bits one may replace $c^{u_t}$ by $\min(c^{u_t},2^{d/2})$ if those bits are affine combinations of the generators and the generators are quadratic. Expand the unit phase on the entire generator cube by Walsh characters and use Parseval and Cauchy. The generators need not attain every pattern. The same proof gives a uniform-error test by replacing the lower bound of one on the **average** correlation side by $1-2\Pr[\text{error}]$.

**STOP above the slope, even with pointwise testing.** For every fixed $\alpha<\theta<1$, all large $h$ admit examples with $u=\theta h+O(1)$ where the minimum over $z$ exceeds one even after collecting equal signs, for each choice of the fixed party. The examples witness only a limitation of the numerical test.

Take $u$ not divisible by three, $m=u-4$, $W=2\sum_{i=1}^u Q_i$, and sign $2[W=0\bmod6]-1=-1/3+(4/3)\Re\omega^{\sum Q_i}$. Choose each of the three pair blocks of $Q_i$ diagonal with independent uniform binary diagonals. For a fixed pair write $L$ for the $h$ by $u$ matrix of these columns. With probability at least $1-2^{u-h}$ it is injective by union bound over nonzero strings. Then the subset signs have distinct mixed matrices even after conditioning. Each nonempty subset $t$ has coefficient magnitude at least
$$(2/3)w(t),\qquad w(t)=(1/2)^{u-|t|}(\sqrt3/2)^{|t|},$$
since the phase angle before taking real parts is $u\pi/3-|t|\pi/2$ with absolute cosine at least $1/2$.

Use just the first $m$ columns $L_0$ and weights $w_m$ defined at length $m$. For each $z$ put
$$V(z)=\sum_{0\ne t\in\mathbb F_2^m}w_m(t)\lambda^{|L_0t+z|}.$$
Distinct nonzero binary strings are pairwise linearly independent, so their images are pairwise independent uniform vectors. Thus the mean over matrices is $\mu=(c^m-2^{-m})\rho^h$ growing exponentially, and variance is at most $(3/4)^h$ by $\sum w_m^2=1$. By the second moment bound and Markov, except with probability $\le4/\mu^2$, the fraction with $V(z)<\mu/2$ is at most $(3/4)^h$. Given such a matrix, for any $z$ all four independent last columns shift it into this bad set with probability at most $(3/4)^{4h}$. Union bound over $2^h$ points tends to zero. Choose a realization working for all three pairs and injective, possible by summing the failure bounds. At each $z$ take all subsets with a good single last column and no other last column. Their total priced contribution is at least $(2/3)(\sqrt3/16)\mu/2$, proving the obstruction.

**A second port when every nonparity bit is expanded.** If no local phases are left out, use $(3/4)^h$ in place of $\rho^h$ in the average test, counting all nontrivial nonparity bits. Indeed the squared absolute bias of $F+Q$ equals the average bias of its first differences over uniform shifts by independently sampling two inputs. Each shifted triple with nonzero displacement contributes a quadratic polar of rank two (the three off-diagonal coefficients are the three displacement bits in reverse order, giving a nonzero alternating matrix with a kernel vector). The derivative of $Q$ contributes only affine terms. A quadratic of polar rank $b$ has absolute bias at most $2^{-b/2}$ by squaring again, since only kernel shifts give constant derivatives. Thus squared bias is at most $((1+7/2)/8)^h$. This rate and the slope $\log(4/3)/\log c<1$ are sharp for summing absolute global correlations. Use the same residue test with $Q_i=x_i y_i$, $u\le h$, $3\nmid u$. Every subset has actual absolute correlation $(3/4)^h$ since each modified triple simply moves its unique negative point. The nonempty coefficients already cost at least $(2/3)(c^u-2^{-u})$. Neither absolute-value argument excludes superlinear unrestricted counts. Further cancellation or a different invariant would be needed.


## Finite replay

The probe checks small cases, including all quadratic perturbations on two triples, normalized color counts, signed Fourier moments and a rational version of the random-mask variance. It does not certify the asymptotic theorems. The verification log records both modes and both mutation audits.
