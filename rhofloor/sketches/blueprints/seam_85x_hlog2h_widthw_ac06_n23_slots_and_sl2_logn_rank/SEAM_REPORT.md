# Seam 85X · Entropy of short sums and coupled spectra

All logs are binary. All averages are uniform unless reweighted explicitly.
For fixed $w\ge1,\rho>0$ and a fixed error below one in the slot bound,
$$
 W=\Omega_{w,\rho}\left(h\left(\frac{\log h}{\log\log h}\right)^2\right),
 \qquad D=\Omega(n^{2/3}).
$$
Here $W$ counts wires into XOR gates against degree $w+1$ and $D$
counts complex spectral slots for a new two-coordinate phase.

## Loop 1 · Charge syndrome entropy instead of dimension

On $h$ blocks of $w+1$ independent fair bits predict the sign of the XOR
of the full block products. A circuit tests any residue set modulo three
or six of an integer weighted sum with offset. Each summand is a binary
XOR of ANDs of at most $w$ literals, allowing constants and negations.
Count all incoming wires $W$ to these XORs with multiplicity, including those
used for parity. Bottom gates can be shared. Assume absolute sign correlation at least
$\rho>0$ and flip the test for positive correlation if necessary.

Work first on $m$ blocks with no AND meeting two blocks. Write $H=\log m$,
$Q=2^w$, $\alpha=1/(8Q)$. Write $b_i$ for the number of blocks met by
gate $i$, using upper bounds if desired. Designate some gates and also
the entire parity of the integer sum (zero at three). Freeze the last $w$
bits $y$ of every block. All gates become affine on the remaining bits
$x$. Write $B$ for the designated frequency rows, including parity, and
$u$ for the target frequency row. In each column of $[B;u]$ the XOR of its $Q$
possible values equals the last unit vector $e$. Indeed the coefficient
of $x$ in each gate has degree $\le w-1$ in that block, so every monomial
occurs evenly often. Only the full product contributes once. This square
or cube cancellation uses no assertion that cubic polars are bilinear.

Define the nondecreasing function
$$
 f(v)=\begin{cases}v\log(e_{\rm nat}/v)&0<v<1/2,\\
 2&v\ge1/2,\\0&v=0,\end{cases}
$$
where $e_{\rm nat}=\exp(1)$. For integral $1\le t\le m^{1/3}$ suppose
$$
 2+\sum_{\rm designated\ gates} f(tb_i/(\alpha m))<tH/2. \tag{1}
$$
For large $m$, except with probability $2^{-\Omega_w(m)}$ there are $n\ge c_w m/t$
disjoint supports of size at most $2Qt$, each summing to $e$.

**Proof.** Expose columns in order in any fixed subset missing at most
$\epsilon m$ blocks. Call a column new if it is not a sum of at most
$2t$ earlier ones. The new columns have no nonempty vanishing sum of
length at most $2t$, by the last index. If there are $r\ge\alpha m$,
a uniform $t$-subset of them therefore has distinct sum for every choice.
Its entropy is $\log\binom rt\ge t\log(r/t)>tH/2$. But each gate bit of
this sum has probability at most $tb_i/r$ of being one, by the expected
number of touches. Its entropy is bounded by the corresponding $f$, using
$-(1-p)\ln(1-p)\le p$. The other two bits cost at most two. Joint entropy
is at most the sum of individual entropies, since the expected log ratio
of product law to joint law on the joint support is at most zero by
concavity of log. This contradicts (1).

Until $e$ is represented with at most $2Qt$ columns there is conditional
probability at least $1/Q$ of a new column, since representing all options
already gives $e$. Count successes on new columns or automatically when
already represented. With $M$ exposures, failure costs at most
$2^{\alpha m}(1-1/(2Q))^M$, by taking the expectation of two to minus the
success count step by step. Choose $0<\epsilon<1/4$ so small that
$f(\epsilon)<1/(8Q)$. There are at most $2^{mf(\epsilon)}$ subsets
to check by expanding $(1+\epsilon)^m$ and weighting sizes up to
$\epsilon m$. Thus the simultaneous failure probability is exponentially
small. Repeatedly represent and delete until more than $\epsilon m$
columns were removed. Take $c_w=\epsilon/(2Q)$. This also works with
earlier-block dependence in the column options if their XOR is unchanged
and footprints are deterministic, by freezing deleted blocks first.

## Loop 2 · The scales and their price

Assume $\sum b_i\le mH^2$, since otherwise the local conclusion holds.
For each integer $H/8\le j\le H/4$ set
$$
 T=m2^{-j},\qquad t=\lfloor\lambda 2^j/H\rfloor,\qquad
 \lambda=c_w(\rho/100)^2/1024.
$$
Designate gates with $b_i>T$. I claim (1) **must fail** at every scale
for large $m$. Otherwise on each good freeze partition the $x$ cube
into cosets of the disjoint directions just found. On every coset the
designated signs are constant and the target is full parity up to sign on
$n$ independent direction bits. Each other sign is a character of weight
at most $T$ by disjointness. Over $\mathbb F_3$ a bit equals its sign
minus one. The fixed parity branch is a polynomial of degree at most two
in the ternary score by indicators $1-(s-a)^2$. Thus the computed sign
$P$ has at most $(1+mH^2)^2$ frequencies, each of weight at most $2T$.

For a fair random subset $R$ of $[n]$, toggling a fixed such frequency
changes its size by a sum of at most $2T$ fair signs. With $a=\rho/100$,
the probability **any** change has magnitude at least $a\sqrt n$ is at most
$$
 2(1+mH^2)^2\exp(-a^2 n/(4T))=o(1),
$$
by exponential Markov and $\cosh v\le\exp(v^2/2)$ from the series.
Here $n/T\ge c_wH/\lambda$. Sign characters form a ternary basis by
orthogonality. Multiply characters with $|R|<n/2-a\sqrt n$ avoiding these
shifts by $P$ and project to weights above $n/2$. All vanish, whereas
multiplication by the target gives distinct high characters up to signs.
So multiplication by the error has rank at least their count. In point
coordinates this counts disagreements. Their fraction is at least
$1/2-2a-o(1)$ by symmetry and the largest binomial atom bound $2/\sqrt n$
(for $2r$ bits use $\prod_{i=1}^r(1-1/(2i))\le1/\sqrt{r+1}$ by the
harmonic sum, then convolve for odd length). Averaging contradicts $\rho$.

Divide the reverse of (1) by $t$. A gate of footprint $b>0$ contributes
at most
$$
 \frac b{\alpha m}\sum_{j:\,2^jb/m>1}
 \frac{f(v_j)}{v_j},\qquad v_j=tb/(\alpha m),
$$
on the chosen range. These arguments start above $\lambda/(2\alpha H)$
and at least double. Below $1/2$ there are $O_{w,\rho}(\log H)$ terms
of size $O_{w,\rho}(\log H)$, above it a bounded geometric sum.
The extra $\sum 2/t=o(1)$. Thus
$\sum b_i=\Omega_{w,\rho}(mH^2/(\log H)^2)$.
Both log losses are necessary for these scalar inequalities. Give footprint
$\lfloor m2^{-l}\rfloor$ to $\lceil C2^l H/(\log H)^2\rceil$ gates
for every integer $0\le l\le H/4$. At scale $j$ each
$1\le j-l\le(\log H)/2$ gives $v_j=O_{w,\rho}(H^{-1/2})$, hence
$f(v_j)/v_j\ge(\log H)/3$ eventually. These bins alone meet every
reversed inequality for large $C$, at the displayed order of total cost.
This supplies no circuit.

Finally assume $W\le h(\log h)^2$ and sample $m=\lfloor h^{1/3}\rfloor$
whole blocks. The chance any bottom term spans two sampled blocks is at
most $W\binom w2(m/h)^2=o(1)$, even for terms also touching frozen bits.
Expected intersected gate footprint sum is at most $wWm/h$. Choose a
clean sample costing at most twice that and freeze its exterior by
averaging signed correlation. The local bound proves the claimed wire
theorem. For width three the column cube has eight options and support
length bound $16t$. Using degree $w$ as target instead costs just $h$
wires. The unrestricted superlinear gate question remains open.

## Loop 3 · Active gates on mixed directions

Return to width two and cubic bit $C=\sum x_i y_i z_i$. Differences
$\Delta_u$ add a translate in binary arithmetic. Let $T$ be the third
difference of $C$, constant and trilinear by expansion. Take linear
spaces $U,V$ with zero intersection in the full input with
$$
 T(U,U,V)=T(U,V,V)=0,\qquad
 r=\max_a {\rm rank}_2 T(a,U,V)=\omega(\sqrt h).
$$
For each gate let
$B_i$ be its second difference on $U,V$, and $P$ the analogous matrix of
the parity branch, zero at three. Put
$b_i=\min({\rm rank}_2 B_i,{\rm rank}_2(B_i+P))$.
At uniform error at most one percent,
$$
 1+\sum_{3\nmid c_i} 2^{b_i}=\Omega(r^2), \tag{2}
$$
with $c_i$ the gate weights. In particular $r=\Omega(h)$ and
$b_i\le(1-\gamma)\log h$ for active gates ($0<\gamma\le1$) give $\Omega(h^{1+\gamma})$ active gates.
The spaces may mix all parties and there is no distance condition.

On the coset through $a$, $\Delta_u\Delta_v C(a)=M_a(u,v)$ is bilinear
by the two vanishing conditions (adding directions introduces a third
difference). Apart from row and column bits this is the whole target.
For either $D=0,P$, the mean rank of $M_a+D$ is at least $r/2$ by
pairing translates differing by a maximizing direction. Changing one
input bit changes rank by at most two by the single-block derivative.
Thus variance is at most $12h$, by revealing bits successively and summing
squared conditional-mean increments, orthogonal by conditioning. Except
on $o(1)$ of the cosets both ranks are at least $r/4$ by Chebyshev.

Find $d=\lfloor r/12\rfloor$ row directions with $M_a$ images
independent modulo the span of their $P$ images. If $\operatorname{rank} P<2d$,
quotient by the whole $P$ image, leaving rank at least $d$.
Otherwise successively take vectors with the two images independent
modulo all earlier images. Before $d$ steps the quotient maps $M_a$
and $M_a+P$ remain nonzero, and $P$ has rank at least two.
If no such vector exists, $M_a$ sends $\ker P$ into every nonzero
$P$ image line by comparing vectors with their translates. Thus it
factors through $P$, sending each image to itself or zero. By addition
the factor is scalar, impossible. This proves the count. Rank three for both
$M_a$ and $M_a+P$ need not give two directions. Take $M_a=I$ and $P$ multiplication by a primitive element of the
eight-element field. Two independent images of each kind cannot fit.

Choose dual column directions annihilating those $P$ images. Partition
into the resulting $d$-cube products, then split rows and columns by
their separate parity bits, discarding classes of relative size below
$2^{-10}$ on either side. A rectangle of error $\le .0105$ survives by
averaging since retained mass is $\ge1-4/1024-o(1)$. The target is Walsh
$(-1)^{x\cdot y}$ up to row and column signs. Each active gate sign has ternary rank at
most $2^{b_i}$ there, since $P$ restricts to zero as a mixed block, and after
removing pure signs the distinct mixed rows number at most $2^{b_i}$.
A fixed Boolean test on a score of rank bounded by the left side of
(2) remains.

**Walsh estimate (82X Loop 3).** On such a rectangle retain rows of error $\le .011$,
a fraction $\ge1/32$. A constant test fails by Walsh orthogonality and
Cauchy. Orient the target $\tau$ for a singleton positive residue, shift
the score to make it zero, and factor that score as $a_x\cdot b_y$ in
dimension $s$ at most one plus its former rank. For uniform ternary
$\eta$ let $\phi=\omega^{\eta\cdot a_x}$, $\omega=\exp(2\pi i/3)$, $F=\mathbb E_x\phi$, $F_y=\mathbb E_x\tau\phi$ and
$T_j=\mathbb E_\eta|F|^{2j}$. Then $T_j\ge3^{-s}$ from $\eta=0$ and
$\mathbb E_y|F_y|^2\le2^{25-d}$ by completing all Walsh columns.

For $j\ge1$ sample with density $|F|^{2j}/T_j$ and independent uniform
$y$. Write $[g]=\mathbb E_x g\phi/F$, $U_0=[\tau]$, $R=T_j/T_{j-1}$.
Then $\mathbb E|U_0|^2\le2^{25-d}/R$ and
$\mathbb E\|[g]\|^2\le\max_x\mathbb E_y\|g(x,y)\|^2$.
Indeed cancel denominators, including zeros for an upper bound, and
expand $|F|^{2j-2}\|\mathbb E_x g\phi\|^2$. Character averaging keeps
exactly tuples with equal sums of the two halves of row labels, of mass
$T_j$. Bound each averaged inner product by Cauchy.

Put $h_\pm=\omega^{\pm a_x\cdot b_y}$, $A_\pm=[h_\pm]$,
$B_\pm=[\tau h_\pm]$. Let $u,v$ bracket positive-target and negative-target
mistake indicators respectively, $w'$ the former signed by residue
$\pm1$. Direct substitution gives
$$
 E_0=A_++A_--(1+3U_0)/2=3(v-u),\quad
 E_\pm=A_\pm+B_\pm-1-U_0=-3u\pm i\sqrt3 w'.
$$
Subtract any subset of $E_\pm$ from $E_0$. The squared magnitude is
at most $21(3|u|^2/4+|v|^2+|w'|^2/4)$ by weighted Cauchy, of expectation
$\le .231$ by the vector bound. If $R>2^{60-d}$, with probability
$\ge1/32$ this bound is below $.49^2$ and $|U_0|\le1/1024$ by Markov.
Then some orientation has both $|A_\pm|,|B_\pm|\ge1/1024$, since
otherwise subtract where $B$ is small to leave two small terms and
a constant of magnitude at least $1/2$ up to $O(U_0)$ (coefficient
at most $7/2$). Translate $\eta$ by that signed $b_y$. Both new
$|F|,|F_y|$ exceed or equal the old $|F|/1024$. Integrating the old
$|F|^{2j}$ on this event, summing over the two translations, gives
$T_j/32\le 2^{1+20j+25-d}T_{j-1}$. Hence always
$R\le2^{60+20j-d}$. Multiply to $\lfloor d/40\rfloor$ to get
$s=\Omega(d^2)$, proving (2).

**Example.** Duplicate a half-length vector by $D$, with even half-length
$m=h/2$. Use directions $(Du,Du,Du)$ and $(Dv,DLv,DL^2v)$ where $L$
is a sum of two-dimensional companion blocks for $X^2+X+1$.
Duplication kills the third differences on the sum, while changing all
first-half $z$ bits gives pairing $I+L$ of rank $m$. On this sum $x$
is a linear function $J(y,z)$ since $L+L^2=I$. Thus
$(x+J(y,z))^t B y$ permits arbitrary original $xy$ blocks independently
while costing $b_i=0$. The criterion concerns the chosen directions.

## Loop 4 · TRY 84S.quadpencil to 85X.jointrank · SPLIT PORT

For a ternary pair $A,B$ count the least number $l$ of common rank-one
matrices spanning both, with separate coefficients. A simultaneous
diagonalization by invertible left and right changes gives
$$
 \sum_{M=A,B,A+B,A-B} {\rm rank}\,M=3\,{\rm rank}[A\ B].
$$
Indeed each active position contributes three. For arbitrary shared
terms the left side is at most $3l$ by the same projective count.
For a direct sum of $a$ copies of
$$
 H=\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad
 K=H J,\qquad J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
$$
all four ranks are $2a$ since $J^2=-I$. So diagonalization fails.
Even better, $l=3a$. Over $\mathbb F_3[i]/(i^2+1)$ (adjoin a root of the
irreducible quadratic), $K-iH$ per block has rank one. In a minimal
representation the left and right factor matrices each have rank $2a$
and the intervening diagonal for this combination is invertible, since
nonzero ternary coefficient pairs cannot cancel. Thus $a\ge4a-l$ by
restricting to the image of the right factor. Three terms suffice per
block since the squares $vv^t$ for $v=(1,0),(0,1),(1,1)$ span symmetric
matrices. The four ranks over the base field alone give only $l\ge8a/3$.

**Robust extraction.** There are $h$ binary bilinear forms $Q_j=x^tB_j v$
on $h$ by $2h$ bits such that the following holds simultaneously on
every pair of affine $m$-spaces, $1024\log h\le m\le h$, for large $h$.
Keep any fraction $\ge1/32$ of the rows. Give both sides a free extra bit
$s,t$ respectively. Take the two ternary scores summing signs of
$$
 Q_j+st,\qquad Q_j+st+s+t
$$
over the same $\ge h/2$ indices with the same arbitrary nonzero weights.
Add to either score arbitrary weighted binary quadratic signs, at most
$h/8$ total. Suppose on the column space each added pure column polar
(holding $t$ fixed) is a sum of a member of a common binary span of
dimension $\le m/(8b)$ and a form of rank $\le b/8$, where
$b=\lceil16\log h\rceil$. This includes $\lfloor m/(8b)\rfloor$ totally
unrestricted additions or linearly many with unrelated small residuals.

After these changes the pair contains, by common row and column linear
operations over the ternary field, $a=h^7$ exact blocks as above.
Thus its shared cost is at least $3h^7$. Using bits for signs and adding
arbitrary sums of single-triple functions in both scores still leaves
$3h^7-O(h)$, by subadditivity, since each such function on $(x_i,y_i,z_i)$,
$v=(y,z)$, costs rank at most two and conversion costs a constant matrix.

**Proof.** Draw all $B_j$ independently uniformly. On fixed direction
bases the restrictions are independent uniform square matrices by basis
extension. Include zero and join pairs differing by rank $\le m/2$.
With positive probability uniformly over all spaces fewer than $h/4$
originals meet edges. Otherwise a spanning forest contains at least
$\lceil h/8\rceil$ edges. Differences on those edges are independent
uniform by rooting, starting at zero where present. For one matrix the
bad probability is $\le2^{-m^2/8}$ since kernel dimension
$d=\lceil m/2\rceil$ costs $2^{-md}$ on a given space and at most
$2^{md-d(d-1)}$ spaces occur by counting ordered bases. Union over
$2^{3hm}$ basis pairs, $(h+1)^{2h}$ edge lists of the required size and
all $m$ costs $o(1)$.

Each addition's mixed matrix lies within rank $m/4$ of at most one
isolated original. Thus some retained $j$ differs by rank $>m/4$ from
zero and all competitors. Choose $b$ column directions on which every
such difference is injective and all common-span polars vanish in
pairs. After $u<b$ choices the polar equations cost codimension at
most $m/8$. Each forbidden preimage of previous image span costs fraction
at most $2^{u-m/4}$, so their union cannot exhaust the available space.

Restrict to a translate of this span. Fourier transform in its $b$
directions only. For each row, holding $s,t$ fixed, an added sign occupies
at most $2^{b/8}$ fixed labels translated by its mixed linear map on the row.
Indeed on the radical of the residual polar, translation multiplies the
sign by a constant sign, imposing independent frequency equations.
Original signs have one label each. The distinguished label and each
difference with any competitor's individual label are uniform over
$b$ bits for a uniform row by transposing those injections.
For one random kept row, collision with another term in any of the
four positions costs $O(h2^{-7b/8})$, including conditioning loss 32.
The same estimate holds for collision of that label with any term in
an independent second row, including $j$ itself, by conditioning on the
second. Sample $2h^7$ rows. Expected faults are $O(h^{15}2^{-7b/8})=O(h)$.
Delete one row per fault and keep $a$ survivors. Retain both selector
positions per row and both per private column frequency. Off-block
entries vanish. The diagonal blocks are common nonzero multiples of
$H,K$ from the two selector signs, removable by row scaling.

The shared bound uses two linked scores. Diagonalizability says little about
the rank of a specified combination, as $A=B=I$ shows. Conversely a
failed identity on a tiny summand persists under padding with common
identity blocks even though the shared excess stays one.

## Loop 5 · Two coupled field coordinates

Let the field $k$ have order $n$, $\psi$ a nontrivial complex additive character,
and take
$$
 L(x,y)=(xy,x^2y),\qquad T(x,y,z)=\psi(L(x,y)\cdot z),\quad z\in k^2.
$$
The first two inputs $x,y\in k$ may each have a spare field coordinate
for equal side size $N=n^2$. Fix these spares when proving bounds.
A slot uses a character of $z$ of frequency $u(x)+v(y)$ with arbitrary
coefficient on $(x,y)$. Allow a common product of arbitrary modulus-one
pair factors multiplying the slot sum. Then mean squared error $\delta$
requires
$$
 D\ge (1-\delta)n^{2/3}/144. \tag{3}
$$
For large squares this exceeds the separate $2\sqrt n-1$ covers.
Indeed in a quadratic extension read the second coordinate by $f$ in a
basis starting with one. Guess $xy$ by zero and nonzero subfield
multiples of $x^2$ or $xf(1/x)-yf(1/y)$ (extend at zero). The first
two types cover dependent pairs. Cell coefficients select a correct guess. For independent pairs divide the last
expression by $xy$ to get a nonzero subfield determinant. Substitute
$x^2$ for $x$ to cover the second phase separately.

**Weighted walk proof.** In general suppose every closed alternating
walk of length $2j$ on the complete bipartite graph whose alternating
edge-label sum is zero uses every visited edge at least twice.
Our $L$ has this property at $j=3$. Delete immediate backtracks
cyclically, which remove opposite labels. A nonempty reduced walk of
length at most six must be a simple four- or six-cycle, since a repeated
vertex would split it into two walks each of length at least four.
At each visited left vertex $x$ the two neighbor values have nonzero
difference $d_x$ in cyclic order. Then
$\sum d_x=\sum x d_x=\sum x^2d_x=0$ is impossible by interpolation at
the distinct vertices (use products of linear factors isolating each).

For unit-bounded pair functions $b(x,z),c(y,z)$ set
$A_{xy}=\mathbb E_z Tbc$, $p=\mathbb E_{xy}|A_{xy}|^2$. Assume $p>0$.
Use weights $r_x=1+\sum_y |A_{xy}|^2/(np)$ and analogous $s_y$.
Form the ordinary matrix
$$
 M_z(x,y)=\bar A_{xy}T(x,y,z)/\sqrt{np r_x s_y}.
$$
Every row and column has squared norm at most one. Then
$$
 n^2 p\le 2n\sqrt{np}\,\mathbb E_z\|M_z\|_{op},\qquad
 \mathbb E_z {\rm tr}((M_z M_z^*)^j)\le (2j)^{2j}n .
$$
The first follows by pairing against the weighted $b,c$ vectors since
each weight family sums to $2n$. For the second expand the trace. Character orthogonality by translation kills walks
of nonzero sum. For each surviving equality pattern of vertices bound
the absolute product by the product of squared entry magnitudes on a
spanning tree, dropping other factors of magnitude at most one. Relax
distinctness when summing the tree. Peeling leaves costs at most one
each, leaving $n$ choices of root. At most $(2j)^{2j}$ patterns occur
by recording first occurrence positions. The largest singular value to
power $2j$ is bounded by this trace, by diagonalizing the positive Gram.
Thus
$$
 p\le \kappa_j=4(2j)^2 n^{-1+1/j}.
$$
The normalization by **both** marginals is what allows sparse,
uneven coefficient arrays.

After dividing by the common gauges, each proposed Fourier coefficient
of the target has this squared mean bound, absorbing its character
into $b,c$. At each cell project onto the distinct listed characters,
orthonormal by translation, and sum the bounds to prove (3).
More generally allow different unit gauges per slot. If the unit vectors
in the $z$ space at each cell have Gram with least **positive**
eigenvalue $\ge\lambda$, then $D\kappa_j\ge\lambda(1-\delta)$ since
on their span the sum of squared inner products dominates $\lambda$
times squared norm by singular decomposition. For common gauges deduplication gives $\lambda=1$.

With more coordinates use $L=(x^a y^b)_{1\le a,b<j}$. At most $j$
vertices per side occur. Pure and constant moments cancel around a walk.
Interpolating on both sides now forces the signed multiplicity of every
edge to vanish in $k$, ruling out singleton edges in any characteristic.
Thus one obtains exponents arbitrarily close to one, relative to $n$.
$n$ slots always suffice by guessing one input.
For (3) make all slices character tables up to permutations and phases.
With $l=2$ use inputs $(x,u),(y,v)$,
$(z,t)$ with $u,v,z\in k^l$ and add to the phase
$$
 z\cdot(u+v)+t(x+y)+xv_1+yu_1+\sum_{i=2}^l u_i v_i .
$$
For fixed first or second input the frequency map is triangular bijective.
For fixed last input the coefficient of $v_1$ recovers
$x$, the other $v_i$ recover $u_i$, and the $y$ coefficient recovers
$u_1$. Dropping $L$ leaves the same slice property and one pair product.

**Unrestricted rank, dense tensors.** A term here is any
$a(x,y)b(x,z)c(y,z)$, with no spectral conditions. Take $k$ of order
$n=q^d$, a nonzero $\mathbb F_q$-linear functional $\ell$ on $k$, and
the polynomial tensor $\ell(L\cdot z)$ for the two coordinates.
Its exact rank over fixed $\mathbb F_q$ is $\Theta_q(\log N)$.
Expanding $y$ in a basis costs $d$ terms. For the lower bound compose
with a nontrivial character of $\mathbb F_q$ (use a nonzero prime-field
coordinate), giving the phase above. A rank-$r$ sum partitions by its
two vectors of $a,b$ values into $\le q^{2r}$ cases, each giving a
unit-bounded complex pair product after composition and masking.
Each has correlation $\le\sqrt{\kappa_3}$ by Cauchy, so
$1\le q^{2r}\sqrt{\kappa_3}$.
The same lower bound holds for fixed disagreement below half by real
part. It also works on the sign tensor itself in odd coefficient
characteristic when $k$ is binary, decoding the signs by lookup.

Even on $G={\rm SL}_2(k)$ the dense tensor
$\ell({\rm tr}(XYZ))$ has rank $\Theta_q(\log |G|)$. Expand one
matrix into $4d$ coordinates for the upper bound. Restrict to
$I+xE_{12}, I+yE_{21}, I+z\left(\begin{smallmatrix}1&1\\-1&-1\end{smallmatrix}\right)$,
all of determinant one. The cubic coefficient is one, lower terms
become pair phases, and $xy,j=2$ works since a simple four-cycle has
nonzero product of differences.
Here $|G|=(n^2-1)n$ by choosing columns. This elementary discrepancy
route concerns dense values. It gives no improvement for the sparse
Latin indicator $XYZ=I$ or unrestricted complex rank.

## Loop 6 · Intermediate overlaps that survive truncation

A Latin graph completes each pair uniquely. A free selection projects
to no triangle outside the graph. With middle degree $pN$ let $A,B$
be first and last neighborhood intersection sizes divided by $pN$.
We have $A+B\le1$ off diagonal since the matching at one middle vertex cannot
send a shared first neighbor to a shared last one, since that makes a
false triangle at the other vertex. Both Grams dominate $p{\bf1}{\bf1}^t$
by centering. Write $H=A/p$ for the column Gram of the first
projection scaled to mean one, using uniform averages. Write $H'$ for the Gram after dropping singular values below
$\delta$ in normalized operator convention.

**Actual free example.** In the cyclic group of size $m=2^{l^2}$ take a
progression-free set of density $a=2^{-4l}$ for large integral $l$.
Use $l$ digits below $2^{l-1}$ in base $2^l$ and take one squared-norm
level. There are $2^{l^2-l}$ points on at most $1+l 2^{2l-2}\le 2^{3l}$
levels, so some level has at least $2^{l^2-4l}=ma$ points.
No carries or wrap occur in sums (each summed digit is at most $2^l-2$),
and equal norms force a midpoint to equal both endpoints by expanding
squares. Trim arbitrarily.

Thin independently with probability $a$, obtaining a subset $S$ of
density $q\in[a^2/2,2a^2]$ with every nonzero shift intersection of size
at most $2ma^3$. Indeed the original directed pairs for a fixed shift
are a matching by progression exclusion including repeated endpoints.
Thus the retained count $X$ has $\mathbb E2^X\le\exp(ma^3)$.
Union bound with Markov and Chebyshev for the size give existence.
All choices can be made by first successful subset in lexicographic order.

On the square of the cyclic group select $(x,y,-x-y)$ when
$x-y\in S\times S$. A false triangle would require also $(x+g,y)$
and $(x,y+g)$ selected for nonzero $g$, a forbidden progression.
Here $N=m^2$, $p=q^2$, $L=\log(1/p)=16l+O(1)$. Condition on the
first coordinates of $y,y'$ agreeing. Then $\mathbb E H=1/q$ by
averaging the other shift, and off diagonal $pH\le4a$.

At $\delta=1/(4\sqrt m)$ the conditional mean square of $H-H'$ is
at most $1/(16q^2)$. Indeed the projection is convolution, diagonal
in cyclic characters by substitution. The Gram eigenvalues sum to
$1/p$ by its diagonal, and those dropped are below $\delta^2$.
On equal first coordinates their Fourier coefficients group in batches
of $m$, each sum at most $m\delta^2$. Sum their squares by orthogonality.
Consequently the conditional mean of $\min(H,H')$ is at least $3/(4q)$.
The diagonal costs at most $1/(mp)$, so on ambient mass at least
$q/(4m)$ both exceed $1/(4q)$ off diagonal since $H\le1/p$.
Even requiring $pH'\le 5a$ loses at most $q^2/(16a^2)$ conditionally
by the same square bound, at most $q/8$. Hence even post-cutoff
the contribution to the $\lceil16L\rceil$-th moment is at least
$(q/(8m))(4q)^{-\lceil16L\rceil}=2^{\Omega(L^2)}$.
Box mixing fails by testing the index-two subgroup on all sides.

**Barrier for the inequalities in isolation.** Here is a separate
regular pair model at $L=o(\sqrt{\log N})$. Use $q=2^{L/2}$ for even
$L$, $1\le K=o(L)$ integral, $d=8K$, $D=L^3$. In dimension $b$ use
the incidence matrix $R_b$ on $(u,t),(v,s)$ over the field of order
$q$, with vectors of length $b$ and $t+s=u\cdot v$. Take both projections
equal to $R_d\otimes R_D$, so $N=q^{d+D+2}$, $p=q^{-2}$.
In each factor distinct columns have relative overlap zero for parallel
labels and $1/q$ otherwise by solving one equation. Hence $A+B\le1$
off diagonal and both centered Gram tests hold, including all tensor
moments. The density-normalized factor has nonconstant positive
singular values $q^{-b/2}$ since its Gram kernel is
$1+1_{v=v'}(q1_{s=s'}-1)$, so acts off constants by $q^{-b}$ times
projection onto fluctuations within parallel classes.

On rectangles of relative area $z\ge2^{-2KL}$ the normalized mean is
at most $1+q^{-d/2}(1-z)/\sqrt z\le z^{-1/K}$ by testing centered
indicators and $\ln(1/z)\ge1-z$. Even the box inequality of 84X holds
with $\eta=N^{-1/4}$. On any rectangle write $r,s$ for unnormalized
row and column means, $\mu$ for density. In averaging the indicator
times $r$ dominate the indicator by the fine factor alone, costing
at most $\mu/q+q^{-1-D/2}/\sqrt z$ by its operator estimate, likewise
for $s$. Thus $\mathbb E r^2+\mathbb E s^2\le\mu+4\eta/z^2$.

At cutoff $q^{-d}$ only the coarse factor survives with fine factor
constant. Thus $H'=q$ on equal coarse labels, mass $q^{-d-1}$, where
also $H=q$ except for parallel fine labels of conditional mass $q^{-D}$.
Order $16L$ overwhelms any constant to that power. This rules out
closing the moment comparison using only these constraints at sublinear
$K$. A Latin realization is impossible. Every incident first-last
pair has multiple common middle neighbors by solving at most one vector
equation per factor, whereas a selected pair needs exactly one.
Exploiting that extra matching information together with mixing to
improve the square-root logarithm remains open.

The probe checks finite witnesses only.
