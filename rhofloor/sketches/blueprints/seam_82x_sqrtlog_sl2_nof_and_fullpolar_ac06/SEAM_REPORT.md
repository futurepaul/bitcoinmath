# Seam 82X · Corners, Walsh tests and three pair factors

Binary logs, uniform probability measures unless specified. A NOF term is
$a(x,y)b(x,z)c(y,z)$ with arbitrary pair functions. Rank counts terms in an exact sum. Theorems are unconditional.

## Loop 1 · A square-root exponent for box-mixing Latin graphs

**Theorem.** A Latin graph $\Lambda$ has one completion of each pair, on three sides of size $N$. Suppose on every vertex box of side densities $x,y,z$,
$$\left||\Lambda\cap{\rm box}|/N^2-xyz\right|\le\eta.$$
Put $L\ge2$ integral, $K=2^{24}L,\ M=2^{4KL}$. If
$1/N\le\eta\le M^{-100000}$, every selection of at least $2^{-L}N^2$ graph points contains the three pairs of a point outside the graph (a false triangle).

Use one penalized box and truncate singular values before taking two-column moments.

**Box and operators.** Assume a counterexample. In a nonempty box $X,Y,Z$ let $d$ be the number selected inside divided by $N^2xyz$. Maximize $d(xyz)^{1/K}$ **among boxes with $xyz\ge M^{-1}$**. Then $d\ge2^{-L}$ and $d\le1+M\eta<2$, so $xyz\ge 2^{-(L+1)K}$. On each pair take its selected projection indicator divided by its relative mean, giving $f,g,k$ on $XY,XZ,YZ$ with denominators $dz,dy,dx$. On $XY$ write $\nu$ for the indicator of completion in $Z$ divided by $z$, and likewise on other pairs. Then $0\le f\le 2^L\nu\le M$, likewise cyclically. Every relative rectangle of positive side measures $a,b$ has
$$\mathbb E_{\rm rect} f\le (ab)^{-1/K}\qquad(ab\ge 2^{-2KL}).\tag{1}$$
Indeed it defines an eligible smaller box with $d$ multiplied by this average. Likewise cyclically.

Use normalized $L^2$ spaces and integral operators, e.g. $fv=\mathbb E_y f(\cdot,y)v(y)$. A kernel has Hilbert-Schmidt norm equal to its $L^2$ norm. We use singular expansions obtained by diagonalizing the real symmetric Gram operator (maximize the Rayleigh quotient and recurse on the perpendicular space). In particular $\|AB\|_{HS}\le\|A\|_{op}\|B\|_{HS}$ by summing over an orthonormal basis, and likewise with norms exchanged by transposition.

On each pair $\|\nu-1\|_{op}\le M^{-10000}$. Rectangle integrals have absolute value at most $M\eta$, so tests by two functions bounded by one cost at most $4M\eta$ by integrating positive and negative level sets. For singular value $\sigma>0$ the two unit singular functions are bounded by $2M/\sigma$ by their equations. Hence $\sigma^3\le16M^3\eta$. In particular for $j\in\mathbb Z_{\ge1}$ and real vector functions $a,b$,
$$|\mathbb E(\nu-1)\langle a,b\rangle^j|
 \le M^{-10000}(\mathbb E\|a\|^{2j}\mathbb E\|b\|^{2j})^{1/2}.\tag{2}$$
Apply the norm bound coordinatewise to tensor powers and sum by Cauchy.

Keep singular values at least $\delta=M^{-100}$ in $f,g$ to obtain $F,G$. Their columns are orthogonal projections of the original columns, and similarly for rows. On either side, except for measure $\le M^{-1000}$, the new vector norm is at most $B=2^{L+1}$. Indeed consider the right singular functions $u_i$ kept for $f$. There are $\le M^{202}$, each bounded by $M^{101}$. For every pair the function $(\nu-1)(u_i u_j)$, in operator notation, has norm $\le M^{-10000}M^{202}$. By squaring and a union bound, outside the stated exception the weighted Gram entries $\mathbb E_y\nu(x,y)u_i(y)u_j(y)$ differ from identity by at most $M^{-204}$, and $\mathbb E_y\nu(x,y)\le2$ as well. Thus each unit combination $u$ has weighted second moment at most two by Cauchy, so $|\mathbb E_y f(x,y)u(y)|\le2^{L+1}$. Transposition proves the other bound.

**Forced moment.** Retain columns $Y_0,Z_0$ of $F,G$ with that norm bound and mean at least $9/10$. Each loses less than $1/20$ in its $k$-marginal. The $Y$ marginal equals $m(y)=\mathbb E_X f(\cdot,y)$. Its set above $1+1/512$ has measure below $2^{-20L}$ by (1), using $(1+1/512)^{512}\ge2$. Its integral is at most $2^L(2^{-20L}+M^{-10000})$ by (2). Thus $\mathbb E(1-m)_+=\mathbb E(m-1)_+<1/400$. The set $m<.91$ has measure below $1/36$ and even smaller marginal mass. Projected means differ by more than $.01$ on measure at most $10^4\delta^2$ by the operator error. Multiply this and the norm exception by $M$. The same reasoning applies to $Z$.

Write $I=1_{Y_0\times Z_0}$, $D=F^*G$ and $C(v,w)=\langle F_v-1,G_w-1\rangle$ for columns. Projection triangles are precisely selected triples by Latin uniqueness and the assumption. Thus
$$\mathbb E k(f^*g)=1/(Nd^2xyz),\quad
 \|D-f^*g\|_{HS}\le2M\delta,\quad \mathbb E k I D<1/100.$$
The last bound uses nonnegativity of $f^*g$ before replacement. On retained pairs $-C\ge4/5-D$, so $\mathbb E k I|C|>7/10$. For $p=8L$, Jensen, $k\le2^L\nu$ and (2) give
$$\mathbb E I C^p\ge 2^{-L}(7/10)^p-M^{-10000}(B+1)^{2p}>2^{-p}.$$
This is the inner product of the averages of the two retained centered tensor powers (zero elsewhere). Hence one, say on $Y$, has squared norm $>2^{-p}$. Put $A(v,v')=\langle F_v-1,F_{v'}-1\rangle$, $H=F^*F$ and $J=1_{Y_0^2}$. Every moment $\mathbb E J A^i$ ($i=0,\ldots,s$) is a squared norm. For $s=2p+1$ monotonicity of odd powers and expansion give
$$\mathbb E J H^s\ge\mathbb E J(4/5+A)^s
 \ge(4/5)\binom{2p+1}p(2/5)^p>(33/32)^s.\tag{3}$$
At $p=16$ the binomial is $1166803110$ and the middle bound grows per step by $(2/5)(2p+3)(2p+2)/((p+1)(p+2))>3/2$.

**Two-column upper bound.** For $j=1,\ldots,128L$ put $\beta=2^{-128Lj}$. We claim
$$\Pr[J=1,\ H>2^{j/32}]<\beta.\tag{4}$$
Otherwise a set $U$ of first columns of measure $\alpha\ge\beta/2$ has for each $v\in U$ a set $V_v$ of such partners of measure $b_v\ge\beta/2$, by averaging. Put $b=\beta/2$, $t=2\lceil2048L/j\rceil$. On $X\times U$ take
$$r(u,v)=1_{\{\|F(u,\cdot)\|_2\le B\}}\mathbb E_{w\in V_v} F(u,w).$$
This pairs a trimmed row with $1_{V_v}/b_v$, of norms at most $B,b^{-1/2}$ respectively. Put $R=B/\sqrt b$. We will use
$$R^t\le 2^{KL/2},\quad t\le K/2,\quad b^{-1}\le M^{1/100}.$$
Indeed $t\le4352L/j$, $\log R\le 67Lj$, $\log(1/b)=128Lj+1$.

For fixed $v$, $q=\mathbb E_{V_v} f(\cdot,w)$ satisfies $\Pr(q>a b^{-1/K})\le a^{-K}$ for $1\le a\le 2^L$ by (1), since $a^{-K}b\ge 2^{-2KL}$. Beyond this use $2^{-KL}$. Integrating the tail of $\min(q,R)^t$ gives at most
$$b^{-t/K}\left(1+\int_1^\infty t a^{t-1-K}\,da\right)+2^{-KL}R^t
 \le 2 b^{-t/K}+2^{-KL/2}.$$
Before trimming rows the average defining $r$ differs from $q$ in $L^2(X)$ by at most $\delta/\sqrt b$. Except on measure $M^{20}\delta^2/b$, therefore, $|r|\le\min(q,R)+M^{-10}$, also on trimmed rows. The exception costs at most $M^{20}\delta^2R^t/b$, and adding $M^{-10}$ costs at most $t M^{-10}(R+M^{-10})^{t-1}<1/10$. Apply (2) with the second vector zero off $U$ and divide by $\alpha$. This proves
$$\mathbb E_{X\times U}\nu |r|^t\le3 b^{-t/K}$$
since the transfer costs at most $M^{-10000}R^t/\alpha$.

Averaging $H(v,w)$ over $v\in U,w\in V_v$ gives $\mathbb E_{X\times U} f r$ up to error $<M^{-1}$. Indeed $\langle F_v,F_w\rangle=\langle f_v,F_w\rangle$ by projection, and discarded rows cost at most $M^{-1000}M^2/\sqrt b$ by the row norm bound $\|F(u,\cdot)\|\le M$ before trimming. Hölder with weight $f$, (1) and the preceding estimate now imply
$$2^{j/32}<M^{-1}+\alpha^{-1/K}(3\cdot 2^L)^{1/t} b^{-1/K}<2^{j/32},$$
since the product has log at most $2(128Lj+1)/K+(L+2)j/(4096L)<j/128$. This proves (4).

On retained pairs $H\le B^2\le 2^{128L/32}$. Thus the left side of (3) is at most
$$2^{s/32}+\sum_{j=1}^{128L}2^{-128Lj+(j+1)s/32}<(33/32)^s.$$
Indeed $s\le17L$, the sum is below $1/2$, and $2^{1/32}<1.023$ while $(33/32)^{33}-2^{33/32}>1/2$. This contradiction proves the theorem.

## Loop 2 · Group consequences and the limits of slice rigidity

**Explicit rank.** For the graph $xyz=1$ of a finite group, the three positive pairs of a false triangle correspond in the first two coordinates to
$$(x,y),(xg,y),(x,gy),\quad g\ne1.$$
Indeed the off-base products must satisfy $x'y=xy'=z^{-1}$, giving $g=x^{-1}x'=y'y^{-1}$. The relation $x'y'=xy$ instead inverts one step.

In any exact $r$-term sum over $\mathbb F_q$ color each positive by the entire vectors $(a_i(x,y),b_i(x,z))_i$. Three positives of one color covering the pairs of a triple would give the value at the positive supplying its $c$ vector, necessarily nonzero. Thus each class avoids false triangles, and $q^{2r}>2^L$ under the theorem. This works for arbitrary nonzero amplitudes. With box discrepancy $\le N^{-\epsilon}$ for fixed $\epsilon>0$ take $\eta=\max(N^{-1},N^{-\epsilon})$ and $L=\lfloor c_\epsilon\sqrt{\log N}\rfloor$ with sufficiently small positive constant. Hence
$$R_{\mathbb F_q}=\Omega_{q,\epsilon}(\sqrt{\log N}),\qquad
 \text{corner-free density}\le 2^{-\Omega_\epsilon(\sqrt{\log N})}.$$

Assume every nontrivial unitary group action has dimension at least $D$. With $Z$ a vertex set of density $z$ the centered kernel $1_Z(y^{-1}u)-z$, $u=x^{-1}$, has squared Hilbert-Schmidt norm at most one, kills constants and commutes with left translation. Each positive eigenspace of its Gram operator is invariant and perpendicular to constants, so has dimension at least $D$. The trace bound gives operator norm $\le D^{-1/2}$ and testing on two sets gives this box bound.

Take $G=\mathrm{SL}_2(\mathbb F_s)$, $s$ an odd prime, $N=s(s^2-1)$ by choosing the first nonzero column then the second. Here $D=(s-1)/2$ works, giving $\eta=O(N^{-1/6})$. Diagonalize the generator of the upper additions $U(t)$ (its order divides $s$). A nonzero frequency gives all its multiples by nonzero squares by conjugating by $\mathrm{diag}(a,a^{-1})$, hence at least $D$ dimensions. If all frequencies vanish, the lower additions $V(t)$ act trivially too by conjugacy. These generate by row reduction since
$U(a)V(-1/a)U(a)$ has rows $(0,a),(-1/a,0)$ and multiplying by the same expression at $-1$ gives the indicated diagonal.

**Lower construction.** There are corner-free sets of density at least
$$(s+1)^{-1}2^{-O(\sqrt{\log s})}=N^{-1/3-o(1)}.$$
A cyclic group of size $m$ has a set of density $2^{-O(\sqrt{\log m})}$ with no nonconstant three-term progression, including repeated endpoints. For large $m$ take $l=\lfloor\sqrt{\log m}\rfloor$, $b=\lfloor(m/4)^{1/l}/2\rfloor$ and use $l$ base-$2b$ digits below $b$. Numbers are below $m/4$, and sums have no carries. One squared digit norm occurs at least $b^l/(1+lb^2)$ times, enough since $b\ge(m/4)^{1/l}/4$. Equal squared norms force a midpoint to have identical endpoints by expanding squares. Small sizes use a singleton. Taking pairs whose difference belongs to this set gives the same density without corners.

For any subgroup $H$ fill tiles $aH\times Hb$ with copies of a free subset of $H^2$ in coordinates $(ah,h'b)$. These exclude steps $g\in H$. For normal $H$ choose occupied tiles from a free set on the quotient, excluding all other steps, so densities multiply. Apply inside the upper triangular subgroup $B$ to the normal additive upper additions and cyclic diagonal quotient of order $s-1$. To see cyclicity, in the multiplicative group combine elements of maximal prime-power orders for each prime (take powers to isolate them). Their product has order the exponent by coprimality, and the polynomial $X^{\rm exponent}-1$ bounds the group size by that exponent. Finally take all $aB\times B$ in $G^2$. Both second coordinates lie in $B$, forcing $g\in B$, and $[G:B]=s+1$.

The index loss is sharp up to factor two for excluding exterior steps **by tiles alone**. Label tile axes by the lines $x\ell,y^{-1}\ell$ where $\ell$ is the first coordinate line stabilized by $B$. The group is transitive on ordered distinct lines by scaling a basis to determinant one. At a tile with another chosen tile in both its row and its column, choose $g$ moving $\ell$ and choose $x,y^{-1}$ sending respectively $(\ell,g\ell)$ and $(\ell,g^{-1}\ell)$ to the prescribed base and arm lines. This realizes an exterior corner among full tiles. Thus every chosen edge in the tile incidence graph needs a degree-one endpoint, giving at most $2(s+1)$ edges.

**Direct mixing barrier.** Three dense vertex sets do not describe three compatible pair tests. Even the normalized discrepancy between the graph law and the independent law against a single pair product can be constant. Take indicators of the three projections of a selection retaining graph points independently with probability half. Their expected product under the graph law is $1/2$, versus $1/(2N)+(1-1/N)/8$ under independence since every false triangle uses three distinct points. This rules out a vanishing uniform error in that substitution. **Conditional.** A polynomial corner-free density bound, open here, would imply linear fixed-field rank. Coloring just by rows shows the color-count implication alone cannot exceed linear in $\log N$.

**Walsh obstruction in all directions.** For $h\ge3$ the sign of
$$x\cdot y+x\cdot z+y\cdot z+x_1 y_2 z_3\pmod2$$
has exact ternary NOF rank **two**. Factor out the three pair signs and expand $1-2x_1 y_2 z_3$. A single term is impossible since products over even and odd vertices of any two-by-two-by-two subcube agree for a pair product, and disagree when toggling the three displayed bits. Yet every slice in every direction is Walsh up to row and column signs and permutations. Its mixed matrix is identity with at most one off-diagonal toggle, hence invertible. Consequently every slice simultaneously has the full Walsh rigidity profile at every error count by invertible monomial transformations. Dropping the cubic gives rank one with the same profile. More generally for fixed $z$, an $r$-term tensor has slice rank as a matrix at most $\sum_i {\rm rank}(a_i)$ by diagonal scalings, with equality possible already at one term for every matrix. The matrix estimate gives no control of these free ranks. Superlinear explicit polynomial-time NOF rank via a constraint coupling different slices remains open here.


## Loop 3 · One percent error for a ternary residue test

**Theorem.** On nonempty row and column subsets $X_*,Y$ of the binary $m$-cube let $\tau$ be Walsh $(-1)^{x\cdot y}$ up to row and column signs. Put $\ell=\log(|X_*||Y|/2^m)$. If any fixed Boolean test on a ternary matrix $W$ predicts the sign with error $\le .0105$ then
$$1+{\rm rank}_3 W\ge\max_{t\in\mathbb Z_{\ge0}}
 \frac{t(\ell-43)-9t^2}{\log 3}.\tag{5}$$
A constant test is impossible when $\ell>43$ by the mean bound $2^{-\ell/2}$ from Cauchy and Walsh orthogonality (pair terms differing in a bit). Otherwise that case is trivial. Orient $\tau$ so the singleton residue predicts $+1$, and subtract that residue from $W$, increasing rank by at most one. Keep rows $X$ of error $\le .011$, at least $|X_*|/32$ by Markov. Factor the shifted score as $a_x\cdot b_y$ in dimension $r\le 1+{\rm rank}_3 W$ using a column basis.

Let $\omega=\exp(2\pi i/3)$, $\phi=\omega^{\eta\cdot a_x}$ for uniform $\eta\in\mathbb F_3^r$. Put $F=\mathbb E_X\phi$, $F_y=\mathbb E_X\tau\phi$, $T_j=\mathbb E_\eta |F|^{2j}$. Then $T_0=1$, $T_j\ge3^{-r}$ from zero frequency and $\mathbb E_Y|F_y|^2\le 2^{5-\ell}$ by completing the sum to all Walsh columns.

At step $j\ge1$ sample $\eta$ with density $|F|^{2j}/T_j$ and $y$ uniformly in $Y$. Write $[e]=\mathbb E_X e(x,y)\phi/F$ (zero denominators have sampled probability zero), $U=[\tau]$, $R=T_j/T_{j-1}$. Then
$$\mathbb E_{\rm samp}|U|^2\le 2^{5-\ell}/R,\quad
 \mathbb E_{\rm samp}\|[e]\|^2\le \sup_x\mathbb E_Y\|e(x,y)\|^2.$$
For the second bound include points with $F=0$ after cancellation of the denominator, which only increases the expression. Expand $|F|^{2j-2}\|\mathbb E_X e\phi\|^2$. Averaging $\eta$ selects $2j$ rows with equal sums of the two halves of their labels by geometric summation. Their proportion is $T_j$. Each surviving inner product averaged over $y$ is bounded by the stated supremum by Cauchy.

Put $h_\pm=\omega^{\pm a_x\cdot b_y}$, $A_\pm=[h_\pm]$, $B_\pm=[\tau h_\pm]$. Let $u,v$ be brackets of mistake indicators at $\tau=+1,-1$ respectively and $w$ the bracket at positive mistakes weighted by $+1,-1$ for shifted residues $1,2$. Set
$$E_0=A_++A_--(1+3U)/2,\qquad
 E_\pm=A_\pm+B_\pm-1-U.$$
Entrywise substitution gives
$$E_0=3v-3u,\qquad E_\pm=-3u\pm i\sqrt3\,w.$$
The four quantities $E_0,E_0-E_+,E_0-E_-,E_0-E_+-E_-$ have squared moduli at most
$Z=21(3|u|^2/4+|v|^2+|w|^2/4)$ by weighted Cauchy. The vector estimate gives $\mathbb E Z\le21\cdot .011$, since a single mistake contributes total weight one inside the parentheses.

Suppose $R>2^{34-\ell}$. With probability at least $1/32$ both $|U|\le1/512$ and $Z<.49^2$, since $2^{-11}+.231/.49^2<31/32$. Some orientation has $|A_\pm|,|B_\pm|\ge1/512$. Otherwise choose one small entry in each orientation and subtract $E_\pm$ from $E_0$ just where $B_\pm$ was chosen. The result has modulus at least $1/2-(2+3/2)/512>.49$, a contradiction.

On this event, translate by $\pm b_y$ in the successful orientation. Both $|F|,|F_y|$ at the translated point are at least $|F(\eta)|/512$. Integrating $|F(\eta)|^{2j}$ on the event with uniform measures and bounding by $512^{2j}|F|^{2j-2}|F_y|^2$ there at the translated point gives
$$T_j/32\le 2\cdot512^{2j}2^{5-\ell}T_{j-1}$$
by summing both translations. Thus always $R\le 2^{18j+34-\ell}$. Multiply through $t$ and use $T_t\ge3^{-r}$ to prove (5).

## Loop 4 · Full pure polars, arbitrary parity, dense mixed blocks

The target is the sign of $F=\bigoplus_{i=1}^h x_i y_i z_i$. A depth-three circuit tests any set of residues modulo three or six of $W=c_0+\sum c_j Q_j$ with integer weights and binary quadratics (parities of ANDs of fan-in at most two, with affine terms allowed). A polar is the symmetric binary matrix of quadratic coefficients with diagonal zero. Active means $3\nmid c_j$ and $S$ counts active gates. Let $B_j$ be the $xy$ block, viewed as mapping $x$ to a linear functional on $y$. Write $P$ for the $xy$ block of $W\bmod2$ at modulus six and zero at three.

**Theorem.** Choose any binary $m$-space $U$ ($m\ge1$) on the $x$ side and space $D$ of functionals on $y$ containing $P U$. Set
$$b_j=\dim((B_j U+D)/D),\qquad
 w=\min_{0\ne u\in U}|u|.$$
If $w\ge m+\dim D+10$, then at uniform error at most one percent,
$$2+\sum_{\rm active}2^{b_j}\ge
 \max_{t\in\mathbb Z_{\ge0}}\frac{t(m-63)-9t^2}{\log 3}.\tag{6}$$
For exact computation,
$$1+\sum_{\rm active}2^{b_j}\ge 2^{(m-2)/2}.\tag{7}$$
No pure polar restriction occurs. The $xz,yz$ blocks are arbitrary.

Indeed for uniform $z$, each $\mathrm{diag}(z)u$ is uniform on the coordinate subspace supported on $u$. By a union bound, except with probability $\le 2^{m+\dim D-w}\le2^{-10}$, the map on $U$ is injective modulo $D$. For each such $z$ choose an $m$-space $V\subset D^\perp$ giving a perfect pairing with these images. The restrictions of the images of a basis are independent on $D^\perp$ by double annihilation, so solve for dual vectors there. Partition both sides into cosets of $U,V$. In dual coordinates the target on each product is Walsh up to row and column signs by expansion. The parity bit there splits into a row bit plus a column bit. Split both sides by those bits, discarding classes of relative mass below $2^{-10}$ on each side. At least $1-5\cdot2^{-10}$ of all inputs remain, so some resulting rectangle has error $\le .0105$ and $\ell\ge m-20$. On it the test uses a fixed ternary branch. Each sign $(-1)^{Q_j}$ has ternary matrix rank at most $2^{b_j}$ by removing row and column signs and counting possible mixed Walsh rows. As bits equal their signs minus one over $\mathbb F_3$, (5) proves (6).

For (7) split by parity using largest classes only. A fixed ternary branch is a polynomial of degree at most two by the indicators $1-(W-a)^2$. Entrywise products multiply rank bounds by expanding ordinary outer products, and the constant outer product was included in the score bound. Thus output rank is at most $(1+\sum 2^{b_j})^2$. Its rank is at least $2^{m-2}$ **over the ternary field**. To see this for any Walsh submatrix on $A,C$, all translates of the row set have equal rank on $C$ by column signs. For each translate this rank is at least the number of its rows in a fixed row basis on $C$ of size $|C|$ (full Walsh is invertible by orthogonality). Averaging gives $|A||C|/2^m$, as required.

**Scope.** Take $m=\lfloor h/32\rfloor$. For all large $h$ a space $U$ with $w\ge h/4$ exists. Map an $m$-bit space by a random independent fair matrix. Each nonzero input has probability at most $(2^{1/4}3/4)^h$ of weight below $h/4$ by Markov on two to minus weight. Union bound suffices, also ensuring injectivity. Taking $D=PU$ allows bounded mixed rank with a completely unrestricted parity mask. One gets $\Omega(h^2)$ active gates at one percent error and exponential size exactly. More generally $D$ can include any space of dimension $\lfloor h/8\rfloor$ in addition to $PU$. In particular all $B_j$ can be arbitrary invertible maps preserving $U$ after identifying the two ambient coordinate spaces. Even with all three mixed blocks equal to such a matrix, and all three pure polars nonsingular for even $h$ (use disjoint pairs, then arbitrary invertible congruences), this applies. The family of invertible maps fixing $U$ pointwise includes identity plus every map from a complement into $U$ vanishing on $U$, hence has span dimension at least $m(h-m)$. The exact test still gives exponential size at $b_j\le m/3$.

Conversely, for any fixed $U,D$, an unrestricted block can have $b_j=m$ when the quotient has room, by extending independent images. The pure two-input Walsh bit itself is a **single** quadratic, accepted directly at either modulus, also for bottom fan-in bounds $k\ge2$. A gate can have full matrix rank even after arbitrary pure signs. Thus ternary matrix rigidity alone cannot give a growing unrestricted middle-gate bound for that target.


**Directional separation.** For sufficiently large even $h$ and any fixed mixed blocks, choose the pure alternating polars independently uniformly. For even $h$, each is nonsingular with probability at least $2^{-h/2}$. Expose the leading nonsingular block two indices at a time. Conditioned on success and the new border columns above the last two rows, the remaining two-by-two Schur complement is alternating with a fair off-diagonal bit (inverse of an invertible alternating matrix is alternating by change of basis). It succeeds half the time.

Fix any $\ge h/2$ triples and one nonzero direction per triple. At least $n\ge h/6$ directions use a common party. On these the induced polar is uniform alternating, by varying just that party's pure coefficients. Rank $\le t=\lfloor n/2\rfloor$ requires a kernel of dimension at least $n-t$. The number of such candidate $(n-t)$-spaces is at most $2^{(n-t)(t+1)}$ by counting ordered bases (each successive independent vector has at least $2^{n-t-1}$ choices inside the space). For a fixed candidate at most $2^{\binom t2}$ forms descend to the quotient. Thus failure probability is $2^{-\Omega(n^2)}$ by dividing by $2^{\binom n2}$. A union bound over $\le8^h$ choices costs less than the probability of all three nonsingular. The resulting gate has rank $>h/12$ along every such selection, including directions from invertible affine changes within triples. The argument works for any fixed positive fraction $c>0$ and sufficiently large even $h(c)$, choosing $\lceil l/3\rceil$ agreeing indices for length $l$ and obtaining rank $>l/12$.

## Loop 5 · Unrestricted budgets for the cubic target

**Gates and wires.** Without hypotheses on blocks, one percent error forces
$$.98\le \sqrt6\,((1+\sqrt3)/2)^S (3/4)^h.$$
Expand the accepted sign in complex characters of the top cyclic group. The sum of absolute Fourier coefficients is at most $\sqrt6$ by orthogonality and Cauchy. In each harmonic every inactive bit supplies one or a quadratic sign. For active bits with phase $\xi$ a sixth root, expand $\xi^Q=(1+\xi)/2+((1-\xi)/2)(-1)^Q$. The coefficient mass is at most $(1+\sqrt3)/2$. Each resulting quadratic sign has correlation at most $(3/4)^h$ with the target. Indeed square the bias of $F+Q$ by introducing a uniform shift and averaging the bias of the first difference. Each triple with nonzero shift contributes rank two to the derivative polar (its three off-diagonals are the three shift bits in reverse order, a nonzero alternating three-by-three of determinant zero). The derivative of $Q$ is affine. A quadratic of rank $b$ has absolute bias at most $2^{-b/2}$ by squaring again, since only kernel shifts have constant derivatives. Thus squared correlation is at most $((1+7/2)/8)^h$. The computed correlation is at least $.98$.

There is also an unrestricted **exact** bottom-size consequence. If the number of middle gates is polynomial in $h$, even with sharing, at least $\Omega(h^2/\log h)$ distinct bottom pair ANDs are required. On the $x$ indices join pairs used together in any quadratic monomial, say $e$ edges. There is an independent set of size $l\ge h^2/(h+2e)$ by taking vertices earliest in their closed neighborhood in a random order and using Cauchy. Fix other triples to zero. Interpolate the output sign on each parity branch as in (7), then combine by half-sum and half-difference times the parity sign. Expansion in $\mathbb F_3$ gives $\le 2(1+S)^2$ signs of binary quadratics (including constants) whose exponents are affine in $x_I$ for fixed $y,z$, with frequencies affine in $y,z$. Their union includes $y\wedge z$ for every $y,z$ by ternary Walsh orthogonality; we then bound coverage probability over $\mathbb R$. For any affine guess the success probability is at most $(3/4)^l$. Expand the equality indicator in real characters. A character of weight $a$ has expectation in modulus at most $2^{-a}$ by independence since a two-bit product plus affine terms has absolute bias $1/2$. Average over characters. Thus $1\le2(1+S)^2(3/4)^l$, proving the bound, likewise separately for $y,z$. Negated literals merely change affine terms in expanding an AND of two literals.

**Open here.** A superlinear unrestricted middle-gate bound for this cubic at fan-in two. At fan-in three one parity suffices.

## Loop 6 · Sparse Forster to NOF rigidity — STOP

Use strict real NOF sign-rank, the fewest terms giving the prescribed signs. Let $\Delta$ be the minimum over input laws of the largest absolute correlation against a single product of three real pair functions bounded by one. Define margin $\gamma$ by maximizing the minimum signed score over convex mixtures of those products. Then $\gamma\le\Delta$ by averaging. Indicator cylinder discrepancy differs by at most a factor eight by signed level sets.

A two-party OR of equalities carried on one pair has NOF sign-rank one. Even the product of three arbitrary pair sign matrices has rank one although fixed-party slices can have arbitrarily high ordinary sign-rank, since only row and column signs change. The counting proof below works for ordinary matrices too, replacing the three pair arrays by two vector arrays and degree three by two. Thus a slice cannot justify the Forster normalization for the three-factor model.

For genuine three-way equality let $T$ be negative iff some $x_i=y_i=z_i$ on $[Q]^d$, $Q\ge3$. Then for large $d$,
$$\Omega(\sqrt d/\log d)\le {\rm sr}_{NOF}(T)\le d+1,\qquad
 (1+2d)^{-1}\le\gamma\le\Delta\le O(d^{-1/4}).$$
In particular no exponential separation in inverse discrepancy or inverse margin is possible on this family, and constant exact size also fails. The score $1-2\sum_i[x_i=y_i][y_i=z_i]$ proves both elementary bounds by normalization. At uniform error $d/Q^2$ the constant positive sign suffices by union bound. In the worst choice of input law the lower bound on rank holds even at one percent sign error.

**Proof of the lower bounds.** Every sign tensor on side $n=\lfloor\sqrt d\rfloor$ is a local substitution into $T$. Use one coordinate per first-two index pair $(a,b)$. The first player puts symbol zero on input $a$, one otherwise. The second puts zero on $b$, two otherwise. The third puts zero just on the negative fiber above $(a,b)$, one otherwise. Pad with unequal symbols. Thus pair products pull back to pair products.

For $m$ polynomials of degree at most three in $k\ge1$ real variables there are at most $(6m+1)^k$ strict sign patterns. Pick one representative per realized pattern. For polynomials $p_i$ form
$$\prod_i p_i^2-\epsilon\sum_{j=1}^k x_j^{6m+2}.$$
Choose $\epsilon>0$ sufficiently small for positivity at all representatives. This goes to minus infinity at infinity and is nonpositive on any zero boundary, so in each pattern there is an interior maximum. The gradient equations express every $x_j^{6m+1}$ in lower total degrees. On their common real solutions all polynomial evaluations are thus spanned by the $(6m+1)^k$ reduced monomials by induction. On any finite subset all assignments interpolate by multiplying linear factors separating each point from the others and normalizing. Hence there are at most that many distinct critical points.

Apply with $m=n^3,k=3rn^2$ to entries of an $r$-term expression. For $r=\lfloor n/(100\log n)\rfloor$ the pattern count is below $2^{m/4}$ for large $n$. A one-percent Hamming ball has size below $2^{m/4}$ by bounding it by $16^{m/100}(1+1/16)^m$ from binomial expansion. Thus a uniform random tensor fails all such approximations except with probability $\le2^{-m/2}$. Push the uniform input law forward under its substitution.

For any fixed pair sign product, the correlation with this random tensor under the uniform law exceeds $4/\sqrt n$ in absolute value with probability at most $2\exp(-8n^2)$ by exponential Markov (each independent sign has moment generating function $\cosh t\le\exp(t^2/2)$ by series, take $t=4/\sqrt n$). There are $2^{3n^2}$ products. Multilinearity extends the bound to bounded factors by maximizing at endpoints. Hence a tensor satisfying both conclusions exists, giving the discrepancy claim under the same pushed law. These polynomial bounds leave the optimal powers open.

The probe checks finite instances only.

