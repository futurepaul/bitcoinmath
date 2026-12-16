# Track 96 proof guide

The [kernel record](BRIEF.md) gives the exact statements. This guide describes
how to assemble them, including the interfaces at which the mathematical
argument changes models. All numbers in the pass are rationals.

## 1. Signing on the variable coordinates

### Conventions and the local equation

Write a spin as $(-1)^x$. Each literal is a coordinate or a constant together
with a complement bit. The pin $u$ is one such affine form and $w$ is the sum
of two. For an output sign $s$ the local hit condition is

$$
u^2=1,\qquad (w,su)\in\{(-2,-1),(0,1),(2,1)\}.
$$

The signed gate evaluator takes the XOR of the pin and the AND of the
two tail bits. Its literal signs absorb any output complement. The truth
table proof is valid even when the three occurrences refer to the same input.
A constant has zero gradient. The initial and later tail offsets belong to
the affine forms and never add a coordinate to the inverse.

The formal state contains a matrix $S$, vector $l$ and constant $c$. The
sign convention for $l$ is the negative of the coefficient convention in
the report. In these coordinates

$$
 F(z)=z^TSz-2l^Tz+c,\quad z_*=S^{-1}l,\quad
 \mu=c-l^Tz_*,\quad \Phi(D,F)=\lambda\,{\rm tr}(DS^{-1})-\mu .
$$

Expanding about $z_*$ gives $F(z)-\mu=(z-z_*)^TS(z-z_*)$. The rational
identity is proved first. The real minimum follows independently by moving
the rational linear solve through the cast homomorphism and factoring the
centered form. The cast identity also identifies the rational values on
the spin cube with the real expression.

### Positive definiteness at equality

Let $U,V$ denote the two gradient columns, $c'=sr$, $\delta=c'^2-ab$ and

$$
 T=S+aUU^T+bVV^T-c'(UV^T+VU^T).
$$

The two scalar prices in denominator-free form are $\delta g\le b$ and
$\delta f\le a$, where $g=U^TS^{-1}U$ and $f=V^TS^{-1}V$. The first
inequality is automatic at $g=0$. For $g>0$ it is equivalent to
$a\ge r^2/b-1/g$. Rearranging the second gives $a\ge r^2f/(1+bf)$.

Here is a way to avoid a spectral argument and any square-root comparison.
Take a nonzero test vector $z$, set $e=z^TSz$, $X=U^Tz$, $Y=V^Tz$, and
$Q=z^TTz$. For $\delta\le0$ the expression

$$
 bQ=be-\delta X^2+(bY-c'X)^2
$$

is positive. Otherwise inverse Cauchy gives $\delta X^2\le be$ and
$\delta Y^2\le ae$. In particular $a\ge0$. Use also

$$
 aQ=ae-\delta Y^2+(aX-c'Y)^2.
$$

If $Q\le0$, both displayed squares vanish. Substitution gives $Q=e>0$,
a contradiction. This proves positivity for each sign, including equality
in both prices.

### The shared two-dimensional correction

Put $j=U^TS^{-1}V$ and $G=\left(\begin{smallmatrix}g&j\\j&f\end{smallmatrix}\right)$.
Use $H$ with diagonal $a,b$ and off-diagonal $-c'$. Define

$$
 d=1+ag+bf-2c'j-\delta(gf-j^2),\qquad
 B=\begin{pmatrix}a-\delta f&\delta j-c'\\
 \delta j-c'&b-\delta g\end{pmatrix}.
$$

If $U=0$, then $d=1+bf$. Otherwise testing $T$ on $S^{-1}U$ gives a
strictly positive value. Adding $(gf-j^2)(b-\delta g)$ to that value gives
$gd$, proving $d>0$. The four scalar equations in the inverse block lemma
give $(I+HG)B=dH$, so $K=B/d$. Every use in the formalization is
denominator-cleared.

For the inverse identity solve $Tz'=z$. Testing this equation against
$S^{-1}U$ and $S^{-1}V$ gives a two-dimensional system with old projections
$x,y$ and new projections $X,Y$. Explicitly

$$
 \binom{x}{y}=\binom X Y+
 G\binom{aX-c'Y}{bY-c'X}.
$$

Eliminating $X,Y$ gives the correction $\binom{x}{y}^TK\binom{x}{y}$.
Testing against $S^{-1}z$ identifies this with
$z^T(S^{-1}-T^{-1})z$. This quadratic-form identity on all rational vectors
determines the symmetric matrix by polarization.

For the change in minimum, let $p,t$ be the constant terms of the two
forms, where $t$ now includes the tail shift. Update the linear coefficient
to $l-(ap-c't)U-(bt-c'p)V$ and the constant to
$c+ap^2+bt^2-2c'pt$. The new minimizer solves that same updated linear
system. The two-dimensional equation above holds with $x,y$ the affine
values at the old minimizer and $X,Y$ those at the new one. Testing against
the old minimizer and expanding the two constants identifies the correction
with $\mu'-\mu$. This establishes the same $K$ for both quantities.

For the remaining matrix $D'$ define $R(U,V)$ as

$$
 \lambda\,{\rm tr}(D'(S^{-1}U)(S^{-1}V)^T)+
 (U^Tz_*+p)(V^Tz_*+t).
$$

The diagonal versions use the same argument in both positions. Equality of
weighted traces follows by applying the rational PSD trace comparison of
Track 73 in both directions. The gain is exactly

$$
 d(\Phi(D',F)-\Phi(D',F')) =
 (a-\delta f)R(U,U)+(b-\delta g)R(V,V)+2(\delta j-c')R(U,V).
$$

Both diagonal terms are nonnegative. For $\delta>0$,
$\delta^2 j^2\le(\delta f)(\delta g)\le ab<r^2$. Choosing the sign of the
off-diagonal contribution therefore suffices. When $\delta\le0$, each
update increases the form pointwise and decreases its inverse in quadratic
order. Neither case requires an assumption that either gradient is nonzero.
Removing the current term from $D$ costs exactly $\lambda(g+p_0 f)$.

### Four regions and rounding

Set $p_0=55/100$, $t_0=174/1000$, $\lambda=9513/1000$,
$h=25691/10000$ and $\varepsilon=1/100000$. With $q=g+p_0f$ use the
following bounds $g\le Xq$, $p_0 f\le Yq$.

| Shift | Lower endpoint | Upper endpoint | X | Y | First margin | Second margin |
|---:|---:|---:|---:|---:|---:|---:|
| .804 | 0 | .17 | 1 | 1 | 58165 | 108334 |
| .804 | 0 | unbounded | .735 | 1 | 10485 | 87 |
| .680 | .17 | .24 | 1 | .265 | 16348 | 296837 |
| .545 | .24 | unbounded | 1 | .265 | 24 | 4478 |

The first two rows form the first branch. With $b,r,C$ as in the report,
substitute $D_0=-h-C$ into

$$
 X\lambda q^2+X(D_0-r^2/b)q+1,\quad
 \lambda bYq^2+(\lambda p_0+Y(bD_0-r^2))q+D_0p_0 .
$$

The region lemmas prove strict positivity by translating each square to its
vertex or the nearest endpoint. The last two columns are the values there
multiplied by a million and floored, with both enclosing inequalities
checked in Lean. The Python calculation recomputes the vertex and clips it
to the interval. If a linear factor multiplying $g$ or $f$ has the favorable
sign, nonnegativity of $g,f$ suffices. Otherwise use the regional upper
bound. In either case the maximum of the two prices is less than
$\lambda q-h-C$. At $g=0$ only the tail price participates.
Rounding up to the rational grid costs strictly less than $\varepsilon$.

At a hit all three tail choices give the same loss $C+a$. This includes
the initial charge $u^2+p_0(w+t_0)^2$. Consequently each local cost is
strictly less than $\lambda q-h+\varepsilon$.

### Sweep and the wire certificate

Use a duplicate-free enumeration of the rows. At each step evaluate both
potentials and choose the smaller one, breaking ties in favor of the
positive sign. The output data retain the sign and the two rational
leverages. Initially $S=\varepsilon I+D$, and the initial affine form is
nonnegative. Bounding the trace by the trace of $SS^{-1}$ gives
$\Phi\le\lambda m$. The weak inequality suffices because each local cost
has strict slack. The sweep proves simultaneously

$$
 \sum_i\lambda q_i-\mu_{\rm end}\le\lambda m,\qquad
 F_{\rm end}(z)=\varepsilon\|z\|^2+\sum_i {\rm cost}_i(z).
$$

The second equality holds for all rational inputs, independently of hits.
On the spin cube $\|z\|^2=m$. At the integer threshold the sum of all
the budgets plus $\varepsilon m$ is at most the terminal minimum.
A hit in every row would be strictly below that minimum.

At $N=4m$ the same transcript supplies a degree-two certificate. Eliminate
a positive diagonal entry of the centered quadratic matrix, subtracting the
outer product of its column divided by that entry. A zero diagonal of a PSD
matrix has zero column. Induction gives a finite list of real vectors, with
each term the square of a linear form on $z-z_*$. The resulting affine
squares, the local cost identities on the four-point fibers and the spin
norm identities give the contradiction. The certificate is represented by
functions and their equalities on the fibers. There is no polynomial parser
or proof-complexity bound on the encoded transcript.

For a mixed family, at most $m$ additional rows leave enough pure rows.
More than $m$ outputs of any kind already fail surjectivity by counting.
For affine rows there is also a direct witness. Take a nonzero kernel
vector of the transpose and flip a nonzero coordinate of that vector in
the offset word. Dotting with the vector contradicts any proposed preimage.
Gaussian elimination gives a deterministic implementation of this step.

The pass specifies rational comparisons and updates using mathematical
matrix inversion. The grid bounds the numerators of the coefficients added
per step on literal inputs, since the unrounded price is at most $r^2/b$.
There are just three shifts and a fixed set of denominators. Standard minor
bounds thus give polynomial bit lengths under rational elimination. The
Lean theorems prove the arithmetic and correctness, without formalizing a
machine cost model.

### Scalar floor

Apply the adaptive guarantee at $(g,f)=(q,0)$ and take the $+2$ tail.
Completing the square gives
$h+1+p(2+t_0)^2\le\lambda q+1/q$.
For $(g,f)=(0,q/p)$ average the $0,-2$ tails. Discarding two nonnegative
squares gives
$h+1+p(1+(t_0-1)^2)\le\lambda q+p/q$.
The first inequality uses just one endpoint. Its linear term cancels the
one in the second inequality at weights one third and two thirds.

Substitute $q=1/\sqrt\lambda$ and $q=\sqrt p/\sqrt\lambda$, respectively.
The weighted quadratic term in the offset is $p(8/3+t_0^2)$.
Dropping its square gives
$h\le2\sqrt\lambda(1+2\sqrt p)/3-1-8p/3$.
Use the square of $\sqrt\lambda(1+2\sqrt p)-3(1+8p/3)$ and finally
$(4\sqrt p-3)^2$ to obtain

$$
 \lambda/h \ge 9(1+8p/3)/(1+2\sqrt p)^2 \ge 18/5.
$$

The last comparison is tight at $\sqrt p=3/4$. This calculation uses a
uniform guarantee for every nonnegative leverage pair. It makes no claim
that the whole class of procedures attains the lower bound.

## 2. Supplied formulas and exact padding

### Parity and projected checks

Charge every shared entry once and every private pad once. With $P$ total
pads, $L>0$ payloads, $s$ description bits and $A$ table entries, cancellation
of $L$ gives

$$
 \frac{L+P}{s+A+P}=\frac{1+P/L}{(s+A)/L+P/L}.
$$

In the parity problem first remove columns with zero affine decoder
coefficient. Move the constant to the right. The remaining rows consist of
one payload and a set $J$ of checks. Restrict the pads to those essential in
at least one remaining output. The projected checks at data zero are still
onto, so their number is at most the number $R$ of essential pads.

Each data bit must be read somewhere, by testing the zero and singleton
inputs. A pad essential in some row has a change witness. That change must
also affect another row, since the XOR of all rows is unchanged. Counting
read incidences first by row and then by variable gives

$$
 k+2R\le4(|J|+1)\le4(R+1).
$$

This argument allows nonlinear rows. With truncated natural subtraction the
minimum is $(k-3)/2$ using integer division, or
$\max(0,\lceil(k-4)/2\rceil)$. It also bounds the original pad count.

For sufficiency use vertices $0,\ldots,R$ with pad $p_i$ between $i-1$
and $i$, and $p_0=p_{R+1}=0$. Removing the incident pad slots leaves
$4+2R$ positions including the single-vertex case. Place the data bits
in any $k$ slots. With vertex data parity $x_i$, emit
$x_i+p_{i+1}-p_i$. For desired check values $y_i$ at the first $R$
vertices take $p_i=\sum_{j<i}(y_j-x_j)$ for $i\le R$. The check values
are exact and the total telescopes. The proof separates slot counting
from this full-fiber solve.

### Weighted centroid

The predicate Formula is the induction principle of the least class
generated by public leaves, arbitrary private Boolean functions of a
common parameter, and binary Boolean gates. Its weight vector adds
coordinatewise. A repeated public leaf contributes again. Unary nodes
can use a constant child.

For $p=\sum_i w_i>1$ fix $b=\lfloor p/2\rfloor$. Starting at the root,
follow a child of weight greater than $b$ when one exists. The induction
proves a stronger invariant for every subtree of weight greater than $b$.
It returns a gate whose two children each have weight at most $b$ but
together have weight greater than $b$. It also returns a unary context
$H$ reading only the exterior. Lifting through a parent composes that
context with the sibling computation and adds the sibling weight to the
exterior. At the root this gives exterior weight at most $b$. This is
the undirected centroid property, including the edge toward the parent.

Take $q=H(0)$ and $h=H(0)+H(1)$ over the binary field. The output is
$q+h\,g(U,V)$. Each of the four functions factors through restriction
to its support by extending that restriction with zeros. Each support has
at most $b$ variables. Hence $A\le4\cdot2^b$, with four table reads and
no pad. Every fixed private parameter supplies a single simultaneous
choice of those four tables for all rows.

If $b+12\le\ell$, greedily pick a fresh triple outside each of the four
supports, counting the exterior twice. The resulting 12-variable cube
has $4096$ rows. Each restricted table uses at most nine live variables
and therefore has at most $2^{512}$ possible truth tables. The product
of the four family sizes is strictly less than $2^{4096}$. A missing
restricted word extends to an avoiding word by ignoring the other
variables. This works for $p\le(2-\eta)\ell$ once $\eta\ell\ge24$.
The direct enumeration here is finite with a large constant.

### Direct restriction without private enumeration

Take the $r$ least frequent variables by successively minimizing the
remaining weight, with ties arbitrary. Let $u$ be their total weight.
Summing the inequalities between every selected and unselected weight
gives $u(\ell-r)\le(p-u)r$, hence $u\ell\le pr$.

The contraction induction actually allows fixed inputs whose values
depend on the private parameter. Each live variable has a common
function on the restricted domain $X$. At zero live occurrences the
value is constant on $X$ for each parameter. For $u>0$, cover all
restricted words, including their images under all four unary maps,
by at most $2^{4u-2}$ words. The leaf case costs four. One constant
child can be absorbed in the unary map. With two live children the
new cover has size at most four times the product of the child sizes,
which gives exactly the stated exponent. This proves the uniform
bound $2^{4u+1}$ including $u=0$.

On a Boolean cube of dimension $r$ the condition
$4pr+\ell<2^r\ell$ therefore suffices. Take
$r=\lceil\log_2\ell\rceil+C$, $2^C>8c+2$, and
$p\lceil\log_2\ell\rceil\le c\ell^2$. The kernel checks the inequality
with $C\le\lceil\log_2\ell\rceil$ and $r\le\ell$. Any fixed real
constant in the asymptotic statement can be covered by increasing the
integer $c$. For fixed $c,C$ and a polynomially accessible supplied tree,
the cover has $2^{O_c(\ell)}$ words of length $O_C(\ell)$. Enumerating
it and finding a missing word by sorted order takes polynomial work in
$2^\ell$. No bound on the set of private descriptions enters the proof.
The Lean conclusion is the finite cover and existence of a missing word.

In the other direction, surjectivity on a block forces $|X|-1\le4u$.
Sum over disjoint blocks. For the addressed example use $|B|$ blocks
of $|A|$ variables, one selector bit per block and $2^{|A|}$ table bits.
Selecting a single block and varying the table realizes every subfunction
there. The exact inequality is

$$
 |B|(2^{|A|}-1)\le4p .
$$

Taking $|A|=\lceil\log_2\ell\rceil-2$ and
$|B|=\lfloor\ell/(3(|A|+1))\rfloor$ fits the variable budget for large
$\ell$ and gives the $\Omega(\ell^2/\log\ell)$ lower bound.

### Monomial partition

For an XOR/AND circuit, substitute affine expressions in reverse AND
order, reducing powers using Boolean idempotence. A term starts with at
most one placeholder. Each step either shrinks its support or erases
one placeholder and inserts at most two operands from a product of
affine factors. The support induction gives degree at most $k+1$ after
$k$ steps. This is a theorem about each expansion path. No parser for
a particular circuit representation is needed.

Use residues modulo $k+2$ as block colors. Each class contains at least
$\lfloor\ell/(k+2)\rfloor$ variables, witnessed by the successive numbers
of that residue. Assign each surviving monomial to a missing color.
Summing over fibers of this assignment preserves every weighted sum,
so evaluating the complementary tables gives the original polynomial.
Their total size is at most
$(k+2)2^{\ell-\lfloor\ell/(k+2)\rfloor}$. For $k\le2$ their XOR already
has locality at most four.

## 3. Matching construction and the real wire moments

### Independent pivots, counts and a small projection

Index each side by the same finite additive group $I$ of size $n=2^k-1$.
The edge $(i,j)$ has unique shift $j-i$, with inverse parametrization
$(i,i+t)$ for shift $t$. Translation is a permutation, so each shift
gives a perfect matching. Use a bijection between $I$ and the nonempty
subsets of $k$ positions. The associated incidence vectors label pins
within every shift. A line is a triple of distinct leaves of one matching
whose labels sum to zero. Two different labels determine the third.
Counting ordered pairs and allowing six orders per line gives at least
$n(n-1)/6$ lines, enough for the density calculation.

For a nonsingleton label $S$ let $i$ be its least element. Take the XOR
of the pins at $S,S\setminus\{i\},\{i\}$. Given arbitrary demands, use
free singleton values and solve in order of increasing cardinality. The
recursive solution establishes independence for all $n-k$ rows in each
matching. At zero demand, every pin becomes its label applied to the
free singleton bits of its matching. Single-coordinate tests distinguish
the masks within a shift, different shifts, and all source coordinates.
Each functional is nonzero. Consequently

$$
 m_{\rm eff}=m=n^2+2n,\quad N=n^2+n(n-k),\quad
 N/m=2-(k+4)/(n+2).
$$

For $k=5$ the independent count is $1767$ and $m=1023$. Keeping all
$961$ product rows, take $1085$, $2108$ or $3131$ line rows to obtain
$2m,3m,4m$. All three sizes lie between the independent row count and
the available line count. Extra rows may be dependent over the binary
field. The real moment construction works with all lines at once.

To see the separate combinatorial hole, make every product target zero.
The pins must be the rectangle of the two source vectors. Use seven
consecutive labels in a three-coordinate subspace, in order $1$ to $7$.
Their four independent row masks are $7,25,42,97$ in decimal, with
least significant bit first. Use shifts zero through four. The 20
selected equations see at most seven left and eleven right bits, allowing
wraparound and coincidences. The map from 18 to 20 bits misses a word
by cardinality. The lifting theorem takes an embedding of the selected
rows and extends the missing word to the other checks. For every $k\ge3$ the independent projection theorem constructs the
selection in the cyclic group of order $2^k-1$. Map the seven small
labels along the order-preserving embedding of the first three positions.
Extend the assignment of these labels to consecutive vertices by a
permutation. Erasing the least position commutes with that embedding,
so each selected row really is a pivot row. The five shifts are distinct
and the four pivot labels within each shift are distinct. The same full
family of row triples is used in the surjectivity proof for the XOR map
on unrestricted pins.
In the specified order the verifier obtains exactly 94,092 words and
first missing integer 4 by exhaustive enumeration.

### Base law and the degree-two part

Take independent bits with probabilities $2/3$ on the left and $3/4$ on
the right. Define each pin as the actual product of its two source bits.
The product density is strictly positive everywhere. Factoring averages
by flipping one coordinate proves normalization and the needed independence
identities on the finite sample space. In spin notation each pin has
mean zero. Two distinct pins have pair moment $1/2$ when they share the
left endpoint, $1/3$ when they share the right endpoint, and zero when
disjoint. Distinct pins in a matching are disjoint.

For affine positivity use the bit basis consisting of the constant, all
source bits and the distinct products. A linear combination vanishing
on every sample has zero constant by evaluation at zero, zero linear
coefficients on singletons, and zero remaining coefficients on pairs.
Full support therefore gives strictly positive expected square for each
nonzero coefficient vector. The spin basis is an invertible affine
change of coordinates, with diagonal factors $-2$ on nonconstant terms.
Flipping selected pin spins preserves this property.

### Cubics and all local equations

Keep the base moments through degree two. Give the unordered lines
arbitrary signs $s$. A request on the ordered triple $A,B,Z$ from a
line $A,B,C$ specifies

$$
 M(A,B,Z)=s\,\mathbb E[CZ].
$$

Use all cyclic placements of the requested pair. Swapping the pair
preserves the line and its sign. A fixed pair has only one completing
label, by cancellation and injectivity. If two requests use different
pairs, all three pins belong to the same matching. The pair moments
on the right vanish unless the completing pin is the remaining one.
In that case both requests are for the same unordered line. These facts
prove agreement, symmetry and the repeated-wire reduction. An unrequested
cubic keeps the original moment.

If two wires come from the same product gate the original moment is
preserved. For a source incident to a requested pin, the other pin in
the pair is disjoint and fair, giving zero on the original side. The
completing pin is also disjoint from that source. A product gate has
only one pin, which handles the remaining cases with repetitions.

The local test vector has coordinates $1,X,Y,Z,XY,YZ,ZX,XYZ$ after
Boolean reduction. For each product gate average a vanishing test on its
actual four-point fiber. For a quadratic test multiply first by any wire,
then average, using the preserved cubics. For XOR the four evaluations
at $(x,y,sxy)$ imply that the test annihilates every vector of the form

$$
 (o,x,y,z,sz,sx,sy,so).
$$

Apply this first to the local moments and then to the moments with an
additional wire for a test with zero cubic coefficient. The pair requests
give all three required cyclic equations. The four evaluations also force
every coefficient of an affine relation on either fiber to vanish, for
either output sign. Thus no additional affine relation needs to be
multiplied by two wires. The repeated-wire rule handles
the Boolean identities. Together with the unchanged Gram, these are the
degree-three wire conditions under the vanishing-equation convention.
The library proves the conditions directly in coordinates.

For product signs $\sigma$ and requested XOR signs $\tau$, normalize the
line sign to $\tau\prod_{p\in{\rm line}}\sigma_p$. Multiply each pin
spin back by its sign. The signed fiber, parity and marginal lemmas check
this transport, including repetitions. A constraint subset is obtained by
extending its signs arbitrarily to the unused lines.

### Triple marginals

For signs $x,y,z$ evaluate the Fourier numerator

$$
 1+x\mathbb E U+y\mathbb E V+z\mathbb E W+
 xy\mathbb E[UV]+xz\mathbb E[UW]+yz\mathbb E[VW]+xyzM(U,V,W).
$$

Division by eight gives the marginal. Summing over the last sign cancels
the terms depending on it, giving the prescribed two-wire marginal.
Symmetry gives the other projections. For unchanged triples the numerator
is an average of a product of three nonnegative factors. For a requested
pair and an incident source the preceding product argument still applies.
For the remaining sources, the formula reduces to the two-wire bound for
the completing fair pin and that source.

For a third pin from another shift, at most one matching leaf shares its
left source and at most one shares its right source. These leaves can be
different. The sum of absolute values of the three relevant correlations
is at most $1/2+1/3<1$. Within the same shift at most one correlation
can be one and all others vanish. This proves nonnegativity even when
a nonzero original cubic is reset to zero. It proves feasibility for
every target in the wire representation, including targets that binary
elimination can rule out.

## 4. Tree elimination and binary matrix images

### One tree

Root a trivalent tree at a distinguished product leaf. Write $s$ for
the other $q-1$ leaves and index each edge by the set of its descendants
on the side away from the root. The inductive cut representation starts
from a singleton and joins disjoint children by adding their union.
Nonemptiness and disjointness make the union fresh. Induction gives
$|E|+1=2|s|$, all singletons and $|s|-1$ internal cuts.

Put one binary variable on each edge. The equation at a branch is the
parent minus its two children. Every internal cut has a split into two
strictly smaller cuts. If a kernel assignment is zero on the singletons,
strong induction makes it zero everywhere. Restriction to singletons is
therefore injective on the kernel. Rank-nullity and the count of branches
force rank $q-2$ and kernel dimension $q-1$. Conversely every choice of
singleton values lifts by summing them over each cut. Testing a mask on
singletons recovers the entire cut. This proves there are $2q-3$ distinct
nonzero edge functions, including the case $q=2$.

A fixed compatible syndrome translates the homogeneous solution. Absorb
that translation in the output offsets. If the leaf values away from the
root are $y_i=v_i+x_i$ and the adjusted root target is $z-\sum x_i$,
adding the leaf equations eliminates $x$. Conversely set $x_i=y_i-v_i$.
Thus precisely the adjusted XOR remains and every attainable target has
its tree lift.

### Global counts

Use row numbers starting at one in this calculation. The term count
and the number of pads in the error construction are

$$
 L=n^2,\qquad T=n\sum_{i=1}^n\min(i,d)=dn^2-nd(d-1)/2,\qquad P=2T-L.
$$

Each cell has one more product than its triangular term count. Thus
$N_Q=T+L$. The tree ranks sum to $T-L$. Each of the $C_H$ interpolation
equations has a separate guessed pivot. After back-substitution in
topological order the full linear system has the form $(x,p)\mapsto
p-Hx$. Its range is full by setting $x=0$. The formal global rank
statement takes this reduced linear map as input. The tree rank proof
separately establishes the pivot count before reduction.

$$
 N_X=\operatorname{rank} X=T-L+C_H,\qquad
 \dim\ker X=2nd+B+h+T,\qquad m=2nd+B+h+C_H+P.
$$

For the effective count, keep the original unit forms including inactive
triangular slots. Distinct trees use disjoint free blocks. Add the tree
masks and the $Z$ distinct nonzero interpolation forms after excluding
units. The union lemma takes the disjoint sets with these cardinalities
and yields $m_{\rm eff}=2nd+B+h+P+Z$. Here $Z$ depends on the actual XOR
network. It is not the number of interpolation checks. In the finite
example the 63 nontrivial prefixes per row recur across 64 blocks,
so $Z=4096\cdot63$.

| $n$ | $d$ | $m$ | $N_Q$ | $N_X$ | $\dim\ker X$ | $m_{\rm eff}$ |
|---:|---:|---:|---:|---:|---:|---:|
| 4096 | 1024 | 30,077,616,128 | 15,051,259,904 | 15,034,220,544 | 15,043,395,584 | 30,061,359,104 |

### Quotient image

A matrix has row rank at most $d$ exactly when its rows are combinations
of at most $d$ vectors. The triangular version uses row $i$ in the span
of the first $\min(i,d)$ vectors. Scan in row order and append a vector
only when the current row is independent of the preceding span. The rank
increases by one at such a step, so the array has capacity. Earlier
representations persist because their prefixes are unchanged. This proves
both directions for the triangular image.

At fixed residual $c$, write the linear interpolation map as $H^\top$
(the argument named $H$ in the Lean image theorems). For each permissible
active block choice $J$, distribute $P_J$ over $\delta(c)+H^\top x$.
Conversely a vector in the range of $P_J H^\top$ comes with a witness
$x$. Thus for both presentations the image after tree elimination is

$$
 \{Y:\operatorname{rank}Y\le d\}+
 \bigcup_J (P_J\delta(c)+\operatorname{im}(P_J H^\top)).
$$

The parameters for the clean part and the interpolation part are
independent. The formula applies to arbitrary supplied projections and
offsets. It does not assert that this enlarged image is exactly a sparse
error ball, or that an unknown triangular tensor satisfies an unrestricted
tensor recognition promise.

## 5. Permutation chart for clean products

### Invertibility and support

A frame consists of a counter $r$ and an invertible linear map from rows
to their current coordinates. Read the next row in this frame as $y$.
If there is no one at a position $i\ge r$ in zero-based indexing, keep
the frame. Otherwise choose the least such $i$. On current coordinates
apply

$$
 x\longmapsto x+x_i(e_i-y)
$$

and then swap positions $i,r$. The transvection is invertible because
$(e_i-y)_i=0$. This sends $y$ to $e_r$ and fixes every vector whose
coordinates at $i,r$ are zero. Increment the counter. Both directions
know the emitted $y$, hence they use the same next frame. Equality of
chart outputs forces equality of the first input rows and inductively of
the remaining rows. Finiteness gives a permutation on the full matrix
space, without a rank promise.

Maintain a processed subspace $P$ inside the ambient row span $W$,
with $r\le\dim P$ and every vector of $P$ supported in the first $r$
frame coordinates. A pivot lies outside $P$, so adjoining its row raises
the dimension by one. The rotation establishes the support invariant
on the enlarged span. If $\dim W\le d$, every nonzero suffix beyond
the first $d$ coordinates requires a pivot. At most $d$ rows have such
a suffix.

### Packing and the error example

Let $\mathcal B$ consist of all words with at most $d$ active suffixes.
For a fixed set of at most $d$ row indices, fill all $nd$ prefix bits
and at most $d(n-d)$ suffix bits. A union over at most $2^n$ sets gives

$$
 |\mathcal B|\le2^{nd+n+d(n-d)}\le2^{2nd}
 \quad(n=4d,\ d\ge4).
$$

Place $2nd$ input bits in the first $2d$ columns and set every other
column to zero. This is a fixed ordering of the padded bit string with
locality one. There are $n^2=2(2nd)$ outputs and no syndrome. The set
of words with every suffix active has size greater than $2^{2nd}$,
already by fixing the final bit of every row to one and freeing all
$n(n-1)$ other bits.

Enlarge $\mathcal B$ to the padded image size using only all-active
words. Extend a bijection from the padded image to this set to a
permutation of all words, then apply the inverse chart. This decoder
covers every clean rank-at-most-$d$ matrix and excludes every chart
weight strictly between $d$ and $n$. Lean proves the finite permutation
statement. The explicit order in the frozen report is an implementation
choice for the bijection. Its ranking by support, prefixes and nonzero
suffix digits uses binomial counts and base conversion. Running time and
a particular order within each support size are outside the formal claim.

Finally take rows $e_{d+1},\ldots,e_{2d}$ and subsequent zero rows in
one-based indexing. Their span has dimension at most $d$. Flip the entry
in row $d+1$, column $2d+1$. Each fresh unit position is fixed by all
earlier updates. The perturbed chart therefore has exactly $d+1$ active
rows, strictly below $n$. This particular error escapes the decoder
while the clean word is covered. The result concerns general permutation
decoding with no syndrome. The translation-only and sparse-error
compiler questions remain open.
