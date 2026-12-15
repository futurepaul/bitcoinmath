# Higher-order avoidance and binary matrix products, round 15A

The six sections below state the results proved here. Each computation in
[the verifier](probe_alien15a.py) checks an identity or an instance. The
arguments with unbounded parameters are mathematical proofs. No proof
assistant or numerical SDP solver is involved.

## Conventions

A bit has spin $z_x=(-1)^x$. The gate names denote the signed representatives
$ab+c$ and $a+b+c$ over $\mathbb F_2$ of the 0x03fc and 0x3cc3 orbits.
Input complements and specified output bits are included when decoding.
A missing target for a projection lifts by solving its linear output
equations. Arbitrary unused target coordinates may be filled with zeros.

The matrix variables are $U\in\mathbb F_2^{n\times r}$ and
$V\in\mathbb F_2^{r\times n}$. At $r\ge3$, entry $ij$ has $r$ leaf gates
$u_{ik}v_{kj}+m_{ijk}$ and $r-2$ ternary parity gates forming a path with
$r-3$ private internal wires. The first two leaves feed the first parity
gate, then a new leaf enters each step, ending with two leaves. At $r=3$
there is one parity gate on all three leaves. At $r=2$ there are two leaf
gates **sharing one mask** and no parity gate. Thus
$m=2nr+n^2(2r-3)$ and $N=n^2(2r-2)$. XOR of the outputs in an entry is
$Y_{ij}$. Every solution of $UV=Y$ lifts uniquely by forward substitution.
Changing the fixed gate right sides while preserving $Y$ amounts to
complementing private wires. We normalize to the product bits at the
leaves and put the decoded sign at the end. Stretch means $n>2r$.
Several small unsatisfiable targets below occur even without stretch.

For the **wire** relaxation work modulo $x^2=x$ or $z_x^2=1$. A degree
$D$ functional $E$ has $E1=1$ and kills every gate-local polynomial
vanishing on its prescribed fiber, times every monomial with **sum of
degrees** at most $D$ before Boolean reduction. It suffices to use bases
of each local filtered ideal. For a product bit $c=ab$ the quadratic basis
is $ab-c,c(1-a),c(1-b)$. For a parity triple it is
$z_a z_b-\sigma z_c$ and its cyclic variants. The four fiber points
are affinely independent, so the three relations exhaust the quadratic
kernel. Multiplication by a variable supplies the missing cubic relation.
In particular there are no local linear constraints on distinct slots.

* SOS also requires $E f^2\ge0$ for $\deg f\le\lfloor D/2\rfloor$.
  Odd degrees add ideal multiples. In an even-only hierarchy round an
  odd separating degree up to the next even degree.
* The SA version used here imposes nonnegative probabilities on all
  assignments to at most $D$ wires, with the same lifted equalities.
  Taking Fourier marginals gives exactly consistent distributions.
  Merely testing whole constraints inside each local set can be weaker.
* Binary PC means ordinary polynomial calculus with Boolean equations,
  linear combination and multiplication by a variable, measuring maximum
  total degree. A row-cancellation test below is defined by its actual
  rows. There is no identification of general Kikuchi algorithms with SOS.

## Theorem 15A-1A. Wire degrees and the hyperbola extension

For $Y=I_n$ at $r=2$, the first SOS degree is **3 for $n=3$** and
**2 for $n\ge4$**. The first SA degree as defined above is **3 for all
$n\ge3$**. Hence even for identity targets a single first SOS degree
depending only on $r$ cannot describe all $n>r$.

For every $r\ge3$, every $n$ and every target, both wire relaxations pass
degree three. At $r=3$, with a row containing both decoded signs, degree
four SOS cannot retain the original hyperbola pair moments with bit
probabilities $(2/3,3/4)$. This last assertion is a restriction on the
extension, not a degree-four refutation of the unrestricted instance.

### Rank two, degree two

Write the two products as $U_i V_j=M_{ij}$ and $W_i Z_j=M_{ij}$ off the
diagonal, $W_i Z_i=1-M_{ii}$ on it. These are bit identities, now in the
real Boolean ring. At $n=3$, use orthogonal centered spaces with triples
$D_i,F_i$ having squared norms $1/16,1/8$, respectively, and pair inner
products minus half the respective squared norms. For instance subtract
the mean from three coordinate vectors and weight the two spaces by
$3/32,3/16$. Constants are multiples of an orthogonal unit vector. Use

$$
\begin{aligned}
U_i,W_i&=3/4+F_i\ \pm D_i,&
V_i,Z_i&=3/4-F_i\ \pm D_i,\\
M_{ii}&=1/2+2D_i,&
M_{ij}&=19/32+(19/24)(F_i-F_j)+H_{ij}\quad(i\ne j).
\end{aligned}
$$

The $H$ directions are private and orthogonal, of squared norm
$(19/32)(13/32)-(19/24)^2(3/8)=19/3072$.
All squared norms equal the corresponding means. On the diagonal the
product inner products are $1/2$ and the products against their own mask
or complement are also $1/2$. Off diagonal the product inner products are
$9/16+1/16-1/32=19/32$, and the four incident input inner products with
$M_{ij}$ are $(3/4)(19/32)+(19/24)(3/16)=19/32$. These are precisely
the required equations. The Gram rank is 11. For SA at degree two and
any $n$, one can instead set the diagonal quadruple to $(U_i,V_i,W_i,Z_i)
=(B,B,1-B,1-B)$ for a fair bit $B=M_{ii}$, each off-diagonal mask to
zero and each off-diagonal product pair to opposite fair bits. These
pair laws have consistent singletons. Fill unspecified pairs independently.

For the SOS obstruction restrict to four indices. Average over simultaneous
index permutations, transposition and swapping the products (complementing
diagonal masks). In the following expressions $E$ means the averaged
functional. Put

$$
R_i=(U_i+W_i)/2,\quad B_i=(U_i-W_i)/2,\quad
S_i=(V_i+Z_i)/2,\quad D_i=(V_i-Z_i)/2.
$$

Write $p=EU_i$, $x=EB_i^2$, $y=EB_iD_i$, $a=ER_i^2=p-x$,
$b=ER_iS_i=1/2-y$, $c=ER_iS_j$, $o=EB_iD_j$ for $i\ne j$.
Then $t=EM_{ij}=c+o$, $EM_{ij}(R_i+S_j)=2t$.
The following inequalities are just nonnegative squares.

$$
 c\le(2a+b)/3,\quad o\ge(y-2x)/3,\quad x\ge y,\quad
 x+y\ge 1-p-1/8,\quad a+b\ge 3p-9/8.
$$

Indeed for four exchangeable vectors of squared norm $v$, the common
off-diagonal product is in $[-v/3,v]$ by the sums and differences of
vectors. Apply this separately to $R\pm S$ and $B\pm D$, then subtract.
For the penultimate inequality use $E(B_i+D_i)(M_{ii}-1/2)=1-p$ and
expand the square of $B_i+D_i-(M_{ii}-1/2)$. For the last use the square
of $R_i+S_i-3/2$. Together these imply $p\le3/4$.

Set $L=7/8,\ \beta=-35/48,\ T=1-2\beta-4L=-25/24$. Then

$$
0\le E(M_{ij}-\beta-L(R_i+S_j))^2
=\beta^2+4\beta Lp+2L^2(a+c)+T(c+o).
$$

Since $2L^2+T>0>T$, substitution of the two off-diagonal bounds gives
at most $157/256-25p/36-335x/288-49y/96$. Replacing $x,y$ by their
average increases this bound. Use $x+y\ge7/8-p$ to get slope $41/288$
in $p$, so the maximum at $3/4$ is $-7/576$. This contradicts positivity.
All steps use squares and linear identities, and the degree-one relaxation
is feasible.

### Rank two, degree three

Restrict to three indices and average as before. Set
$C_i=B_i+D_i,\ G_i=R_i-S_i,\ d_i=M_{ii}-1/2$. Write bars for the
three-index average and brackets for the average over ordered $i\ne j$.
Let $\lambda=27/16,\ k=3/2$. Modulo the lifted ideal,

$$
\begin{aligned}
&\bar C^2+\lambda^2\bar d^2+3\bar G^2\\
&\quad+\tfrac13\left\langle(C_i-C_j-\lambda(d_i-d_j))^2\right\rangle
+\left\langle(G_i-G_j-k(M_{ij}-1/3))^2\right\rangle=-295/1024.
\end{aligned}
$$

For details, multiplying by $M_{ii}$ and $1-M_{ii}$ gives
$EU_iW_i=EU_iZ_i=2p-1$ (in each part one of the factors equals one).
Thus $EC_i^2=5/2-3p$ and $EG_i^2=p-1/2$. Also
$EM_{ii}M_{ij}=EV_jM_{ii}$ by $U_iM_{ii}=M_{ii}$.
Swapping products gives $EM_{ii}M_{ij}=t/2$, so
$EC_id_i=1-p$ and $EC_id_j=t-p$.
Further $EU_jM_{ij}=EU_iM_{jj}=t/2$, and the transposed and swapped
relations give $E(G_i-G_j)M_{ij}=t$. The average squared difference of
three scalars is three times their mean square minus three times the
square of their mean. Expansion now gives
$1+\lambda^2/4+k^2/9-4\lambda/3=-295/1024$ with the $t$ terms canceling.
The expression is invariant under the averaging group. The verifier also
reduces the polynomial itself to zero after adding $295/1024$, using
exact sparse rational row operations on the degree-three multiples.

For SA, $U_i=0$ forces $W_i=1$ and $Z_i=1$ by diagonal mask implications.
In particular $E(1-U_i)(1-W_i)=0$. For $j\ne i$,
$E(1-U_i)W_i Z_j=E(1-U_i)M_{ij}=0$. Triple nonnegativity therefore
forces $Z_j=0$ when $U_i=0$. Such implications compose using consistent
triple marginals. By the same argument with sides and products exchanged,
$U_i=0\Rightarrow Z_j=0\Rightarrow U_k=0\Rightarrow Z_i=0$ for distinct
$i,j,k$, a contradiction. All four input types must thus be one almost
surely, contradicting the diagonal.

### Rank at least three

Start with independent bits $u,v$ of probabilities $2/3,3/4$, product
leaves and independent fair internal bits. In centered spin coordinates
a product spin expands as
$(3/4)\tilde z_u+(2/3)\tilde z_v-\tilde z_u\tilde z_v/2$.
The single-spin Gram factors by a unit triangular change of basis with
diagonal weights $1,8/9,3/4,1/6,1$ for constant, inputs of either type,
private leaf residuals and internal spins. Distinct residuals are
orthogonal even when one input is shared. In an entry the mask spins are
independent fair signs. This is the degree-two construction of round 14A.

Keep all moments of order at most two. For each tree triple $a,b,c$ with
sign $\sigma$ impose, cyclically, on distinct wires

$$
 E z_a z_b z_w=\sigma E z_c z_w .
$$

Leave every other triple at its original value. For $w=c$ the new value
is $\sigma$. For $w$ outside the triple a nonzero right side requires
$c$ a leaf and $w$ sharing an input with it. The two displayed factors
$a,b$ then use disjoint independent sources from $w$ and each other.
No changed triple contains a pair of wires in one product gate. Two
different tree triples imposing a value on the same three wires must
share a tree wire and lie in one entry. Unless the three wires are one
gate, the resulting pair correlations there vanish. This proves
consistency, including the zero prescriptions, and preserves every
product-gate multiple. Repeated-wire equations reduce to the old pair
equations. In each modified triple the only nonconstant Fourier terms
are the singleton at $w$ and the triple. They give nonnegative probabilities
because $|E z_w|+|E z_c z_w|\le1$ for a fair sign $z_c$ under the original
law (also true for $c=w$). Fourier inversion with higher moments set to
zero gives a signed global extension. The original probability law itself
violates each parity gate with probability $1/2$.

At $r=3$ take two entries of opposite sign in a row, with respective
leaf spins $a_k,b_k$. Put $X_k=a_k b_k$. Multiplying the two ternary
relations successively gives $E X_i X_j=-E X_k$ for distinct $i,j,k$
at degree four. The pair prescription gives $E X_k=1/2$. Hence
$E(\sum X_k-3/2)^2=-9/4$. More generally the square of $\sum X_k-1$
forces $\sum E X_k\le1$. With independent homogeneous input probabilities
$p_u p_v=1/2$, the same-row correlation is $2p_v-1$ and the same-column
one is $2p_u-1$. Opposite signs in both directions would require
$p_u,p_v\le2/3$, impossible. These calculations leave unrestricted
degree four open at $(n,r)=(4,3),(5,3),(7,3)$.

### Further bounds

For $2D\le r$ there is another SA construction, valid for arbitrary $Y$.
For any at most $D$ wires collect all row and column labels needed to
evaluate them. Each mask needs just one of each. For $a$ rows and $b$
columns, $a+b\le r$, take the uniform law on independent row covectors
and independent column vectors with the specified $a\times b$ pairing
matrix. Existence follows by using the first $a$ coordinates for the
covectors and adding distinct fresh unit coordinates to the columns.
The general linear group acts transitively. Indeed the prescribed map
between the two column spans respects the evaluation maps to
$\mathbb F_2^a$. Extend first on their intersections with the kernels
to a kernel isomorphism, then lift a complementary basis of the
evaluation image. This gives an isomorphism respecting both frames.
Projection to any smaller frames is invariant and therefore uniform.
Compute wires by the actual gates. For a lifted equality include its
gate and the multiplier wires at once. A whole gate uses only one
pair of labels, so they fit, and the projected distributions agree.
No SOS positivity is asserted for this construction.

For any $\operatorname{rank}Y>r$, select $r+1$ rows with independent
target rows. Fix all their $U$ bits. There is a target column outside
their column image. Fix the $r$ bits of that column of $V$. Let $P$
be the indicator of these choices, degree $r(r+2)$. For one mismatched
entry, $P$ times the product of its $r$ leaf spins reduces to the
prescribed parity times $P$ by contracting the tree, or by canceling
the common mask at rank two. Replacing leaves instead by their quadratic
spin formulas gives the opposite sign times $P$, since every input
literal is fixed on $P$. Replace one leaf at a time, immediately reducing
fixed factors. Degree at most $r(r+2)+r+1$ suffices. Summation over the
column bits, then the row bits, gives $1=0$. This upper bound uses
ideal equations alone. With only a single degree-$2r$ product-spin
equation per eliminated entry the same proof uses $r(r+2)+2r$ and
there are no equations below $2r$ by that presentation. Neither
statement specifies an exact general real threshold.

## Theorem 15A-1B. Eliminated Boolean PC has exact degree $r+2$

Let $q_{ij}=\sum_{k=1}^r u_{ik}v_{kj}$ over $\mathbb F_2$. For $r\ge1$
and $\operatorname{rank}Y>r$, the equations $F_{ij}=q_{ij}+Y_{ij}=0$
with the usual individual Boolean axioms have minimum PC refutation
degree **$r+2$**. This holds for rectangular outer dimensions as well.
The proof below uses characteristic two throughout. It measures degree
after XOR elimination, and gives no small proof-size guarantee. For
comparison, [Garlík, Gryaznov, Ren and Tzameret](https://eccc.weizmann.ac.il/report/2026/133/)
study weak rank and size lower bounds for several encodings. We do not
use a transfer from a size lower bound.

### Upper bound by descent

Restrict to an invertible $(r+1)$-minor of the target and multiply the
selected equations on the right by its inverse. This just replaces
the selected $V$ columns by linear forms and the target by the identity.
Let $\Delta_{I,K}$ be a minor of $U$ of size $s\le r$, and choose
$j\notin I$ among the selected rows. Expand in the last column to get

$$
\sum_{i\in I\cup\{j\}}\Delta_{(I\cup\{j\})\setminus\{i\},K} F_{ij}
=\Delta_{I,K}+
 \sum_{k\notin K} v_{kj}\Delta_{I\cup\{j\},K\cup\{k\}} .
$$

Here $F,V$ denote the transformed equations and forms. Repeated columns
cancel and signs disappear in characteristic two. Descend from $s=r$
to $s=0$. Each left term has degree at most $s+2$. Larger minors have
already been derived, so their products with one linear form can be
subtracted. The last minor is one.

### Lower bound, the top homogeneous equations

We give details because ordinary row rank at one Macaulay degree does
not by itself rule out degree falls in a dynamic proof.

Filter the multilinear Boolean ring by degree. The associated homogeneous
ring $R$ has the same squarefree basis with **squares zero**. Call all
variables with one inner index a color. Write $R(C)$ for the ring on
a set $C$ of colors and $q_i(C)$ for the quadratic restricted to these
colors, using a single label $i$ for an outer pair. Fix *any subset* $J$
of the outer pairs. Define $K_t(C)$ to be a free $R(C)$-module on
multisets of $t$ labels in $J$, and $K_0=R$. Define

$$
 d(f[e])=\sum_{i:e_i>0}q_i(C) f[e-\mathbf 1_i].
$$

Each distinct label is used once, independently of its multiplicity.
Then $d^2=0$ by pair cancellation and $q_i^2=0$. Restriction setting
whole colors to zero commutes with $d$. The coefficient degree excludes
multiset labels. The differential increases it by two.

**Claim.** For $t\ge1$, every cycle of homogeneous coefficient degree
$s<|C|$ is a boundary, with a primitive of coefficient degree $s-2$.
Negative degree modules mean zero.

Induct on $|C|$, the empty case being vacuous. First prove the following
gluing fact at the current size using the claim for smaller color sets.

Suppose $p\in R(C)_s$, $s<|C|$, belongs to the ideal of the restricted
quadratics after deletion of **each** single color. Then $p$ belongs
to $(q_i(C):i\in J)$. For a collection of vectors indexed by deleted
sets of size $l$, denote by $\delta$ the sum of restrictions to each
deleted set of size $l+1$ from its immediate predecessors. Include size
zero. Then $\delta^2=0$ and $\delta d=d\delta$. At each fixed coefficient
degree $h<|C|$ this augmented sequence is exact, separately in each
$K_t$. Indeed, fix a squarefree monomial and multiset label. It survives
on exactly the deleted sets disjoint from its color support. Some color
is absent. The operation reading the coefficient on a set enlarged by
that one color, and returning zero if the set already contains it,
satisfies $\delta H+H\delta=1$.

Start with $h_0=p$. By assumption choose $h_1$ on singleton deletions
in $K_1$ with $d h_1=\delta p$. Recursively choose $h_l$ on $l$-fold
deletions in $K_l$ of degree $s-2l$ with $d h_l=\delta h_{l-1}$.
For $l\ge2$ the right side is a cycle in $K_{l-1}$ since $\delta^2=0$.
The required induction inequality is
$s-2(l-1)<|C|-l$. Thus the choice is possible, and the sequence stops
at zero by degree. Descend starting at the last nonzero index. Whenever
$\delta h_l=0$, write $h_l=\delta b$ by the augmented exactness and
replace $h_{l-1}$ by $h_{l-1}+d b$. It is now $\delta$-closed, with
unchanged differential. At size zero a closed element is zero. This
expresses $p$ as a boundary in $K_0$ and proves the gluing fact.

Now take a cycle $\sum_{i\in J} f_i[i]$ in $K_1$. In
$\sum_i q_i f_i=0$ extract the coefficient in **one color $k$** of
exactly $u_{ak}v_{kb}$, for $i=(a,b)$. This coefficient is the
restriction of $f_i$ deleting $k$, plus a sum of restricted quadratics
times the respective two-variable coefficients of the $f_j$.
No other term of color $k$ can supply that pair. Gluing gives
$f_i=\sum_{j\in J} q_j h_j$ for this one component. Subtract
$d\sum_j h_j[i,j]$, which clears the component, including $j=i$
because a double label differentiates once. Repeat with the smaller
label set. This uses gluing for arbitrary subsets, not an assertion
that a previous clearing is automatically preserved. It proves the
claim for $t=1$.

For $t>1$ induct on $t$ and within it on $|J|$. Choose a label $i$.
The operation $\partial_i$ lowering its multiplicity by one (zero if
absent) commutes with $d$ and is surjective to the previous module.
For a cycle $z$, write $\partial_i z=d v$ by the result at $t-1$,
then lift $v=\partial_i w$. Now $z+d w$ involves no $i$ and is a cycle
on the smaller label set. This completes both inductions.

### Passage back to PC

Work in the multilinear Boolean ring with $x^2=x$. In an expression
$\sum_i f_i F_i$ with maximum multiplier degree $s<r$, if the component
of degree $s+2$ vanishes, the top parts of the $f_i$ are a $K_1$
cycle in the square-zero ring. Lift its primitive back to squarefree
polynomials. A distinct pair lifts to the exact syzygy
$F_i[j]+F_j[i]$, and a double label lifts to $(F_i+1)[i]$ since
$F_i^2=F_i$. Subtract their multiples. This leaves the represented
polynomial unchanged and strictly lowers maximum multiplier degree.
Consequently every nonzero such represented polynomial of degree $e$
has a representation with multipliers of degree at most $e-2$.

In a PC derivation of degree at most $r+1$, reduce every line modulo the
Boolean axioms. By induction every nonzero reduced line has this last
representation. Addition initially uses multipliers of degree at most
$r-1$ and then permits the descent. A line multiplied by a variable had
formal degree at most $r$ before multiplication, so the resulting
multipliers still have degree at most $r-1$. Boolean axioms reduce to
zero. A nonzero constant cannot have such a representation. This proves
the lower bound. The same proof handles a multiplication rule in which
the **operand** must have degree at most the degree budget minus one.
It does not charge only a post-cancellation output degree.

The verifier checks the ranks of the top maps through $s=r-1$.
With $l=n^2$ labels and $b=2nr$ variables, exactness predicts
$\sum_{j\ge1}(-1)^{j-1}\binom{l+j-1}j\binom b{s+2-2j}$
by successive rank-nullity. It also checks every descent identity for
one choice of $j$ per minor, using actual monomial sets.

For comparison, a test restricted to products of **whole decoded
output signs** seeks a nonempty output parity constant on the range.
It never succeeds on $UV$ for $r\ge1$, since the range contains zero
and all matrix units. More generally row cancellation among pure
characters indexed by output masks cannot identify two such characters.
A method using additional input characters or PSD inequalities is
outside this statement.

## Theorem 15A-2A. Recognizing and avoiding a scrambled product

Let $n\ge2$, $1\le r<n$. Given the coefficients of a Boolean quadratic
map $q:\mathbb F_2^{2nr}\to\mathbb F_2^{n^2}$, there is a deterministic
polynomial-time recognition algorithm for
$q(x)=T(U(x)V(x))$ with $x\mapsto(U,V)$ and $T$ linear isomorphisms.
It outputs a missing word on every accepted instance. Require $q(0)=0$,
or subtract a known constant and put it back in the output.

The input here is the **decoded coefficient map**. For local gates
with a linear mask block one can take the left nullspace of that block
to eliminate the masks, retaining the projection on outputs. Free
input coordinates must actually parametrize the remaining map. In
particular XOR-tree masks cancel exactly on taking entry syndromes.
If a general affine substitution is used, fix the selected linear
output target first and verify the resulting map. An arbitrary circuit
does not come with a canonical choice of hidden mask subspace. The
recognizer does not search all such subspaces.

### Recovering a matrix basis

Compute the vector-valued polarization
$\beta(x,y)=q(x+y)+q(x)+q(y)$ and solve the linear system
$\beta(Ax,y)=\beta(x,A^*y)$ for pairs of endomorphisms.
In true coordinates $\beta((U,V),(P,Q))=UQ+PV$. Its radical is zero
by testing matrix units, so the partner is unique. In these coordinates
the algebra of first components consists exactly of

$$
 A(U,V)=(UH,KV),\qquad A^*(P,Q)=(PK,HQ).
$$

Indeed testing two $U$-side arguments, each supported in a different
single row, makes the two cross terms supported in distinct rows.
Varying the other row arbitrarily forces both cross maps to vanish.
Two $V$-side arguments in distinct columns do the same for the other
cross maps. Testing opposite sides forces the image of a single row
to stay in that row and likewise for a column. Equality of the scalar
pairings for every row and column forces the same right multiplier on
every row and its corresponding left multiplier on every column.
The two directions are independent. Thus the algebra is a product of
two full matrix algebras (one opposite). Compute its center by linear
equations. Either central element other than zero and identity is a
projection $P$ onto one side, with $P^*=1-P$. Interchanging the sides
only transposes the output chart.

Inside the corner of $P$, find a primitive idempotent $e$ by the
procedure below. Its ambient rank is $n$. Take bases $x_i$ of its image
and $y_j$ of the image of $e^*$. The $n^2$ vectors $\beta(x_i,y_j)$
are a basis of the output. In true coordinates the internal rank-one
idempotent has form $a b^\top$ with $b^\top a=1$.
The two images have the form $u b^\top,a v^\top$ and their products
are $u v^\top$. Hence in this basis all outputs have rank at most $r$.
The avoided word is $\sum_i\beta(x_i,y_i)$.

### Deterministic corner splitting over the two-element field

This paragraph supplies the algorithmic step needed to avoid assuming
that a minimal-rank slice is already known. A current idempotent $e$
of ambient rank $nk$ has corner algebra $A=e\mathcal A e$ isomorphic
to $M_k(\mathbb F_2)$, with identity $e$. If $k>1$ find a nonzero
singular element as follows. Invertibility here refers to the corner.

Start with $B=\langle e\rangle$. Enlarge the commutative algebra $B$
by a commuting element outside it and close under products by repeated
linear span. Initially any nonscalar works. In a commutative algebra
the squaring map is linear. A nonzero element in its kernel is singular,
as is any fixed point other than $0,e$. Otherwise $B$ is a field.
Indeed squaring is bijective, so each element satisfies $z^{2^h}=z$
for some positive $h$. For nonzero $z$, $z^{2^h-1}$ is a nonzero
idempotent and hence the identity. No enumeration of the field is used.

Let $d=\dim_{\mathbb F_2} B>1$. Solve $Xb=b^2 X$ on a basis of $B$.
A nonzero solution exists since the natural $k$-space is a vector
space over $B$ and coordinatewise Frobenius is such a map in any
$B$-basis. Return $X$ if singular. Otherwise $X^d$ centralizes $B$
since $b^{2^d}=b$. This field identity follows from the order of the
multiplicative group. If $X^d\ne e$ it lies outside $B$, as it commutes
with $X$ and would otherwise be a nonzero fixed point. Thus another
strict enlargement is possible. If $X^d=e$, return $X+e$. It is
nonzero since Frobenius is nontrivial, and singular since it kills
$e+X+\cdots+X^{d-1}\ne0$. To see the latter inequality, the maps
$X^j$ are independent over $B$ for $0\le j<d$. In a shortest relation
evaluate at $bv$ and subtract $b^{2^j}$ times the relation at $v$ to
remove one term while keeping another. Such $b$ exists since distinct
power maps here differ by a nonzero polynomial of degree below $2^d$.
A single term cannot be a relation.

For the returned $a$, solve $aha=a$ linearly for $h\in A$. This is
possible by splitting the kernel and image in the natural space.
Replace $e$ by $ah$, an idempotent with the same image as $a$ and
strictly smaller positive rank. All dimensions, numbers of strict
increases or decreases, product closures and linear systems are
polynomially bounded. On failures of the predicted conditions reject.
Use the ambient dimension as a cap on strict rank decreases and the
algebra dimension on strict enlargements, also on unpromised inputs.

### Verification without the promise

In the candidate output basis compute
$C_{ia,jb}=[\beta(Pe_a,(1-P)e_b)]_{ij}$ for standard input vectors
$e_a,e_b$. Check rank $r$ of this flattened matrix and verify that
$\sum_{ab} C_{ia,jb}x_a x_b$ equals the proposed coordinate $q_{ij}$
by comparing the values on units and all polar coefficients. Check zero
polar radical as well. A rank factorization of $C$ gives $r$ columns
of input forms and $r$ rows of input forms realizing each coordinate
as a dot product. A common kernel of these $2nr$ forms would belong to
the polar radical, hence the input change is invertible. In the promised
case the two projected sides give exactly this factorization. Checking
the diagonal values is essential because polarization forgets linear
terms.

## Theorem 15A-2B. Row errors and the comparison with Goldreich

Assume the **decoded** image consists of all $UV+S$ with each row of
$S$ of Hamming weight at most $s$, in specified error coordinates.
A restricted encoder need not attain all these errors. Then the exact
test for a proposed $Y$ is

$$
 \rho_r(Y)=\min_{\dim W\le r}\max_i\min_{w\in W}
                       \operatorname{wt}(Y_i+w)>s.
$$

Indeed a matrix of rank at most $r$ has all rows in one such space,
and every choice of approximants in it factors. The formula may require
exponential search. A linear output scramble need not preserve row
weight. The recognizer's recovered basis need not reveal the error
coordinates even if the product part is known.

* For $r<n$, the clean identity target works exactly at $s=0$.
  At $s=1$ the error alone can be the identity, with rank $n$.
  Consequently rank of the word alone is insufficient. For a target
  supported on $r+1$ nonzero rows with disjoint supports of size $w$,
  the exact radius is $w$. A dependence of $t$ approximating rows would
  require canceling $tw$ ones with at most $ts$ changes. Erasing one
  row suffices at $s=w$. This yields a deterministic construction for
  $(r+1)(s+1)\le n$, sharp for this equal-block design.
* For $1\le r<n$, all words are hit if
  $s\ge\lfloor(n-r+1)/2\rfloor$. Take the first $r-1$ coordinate
  vectors and the all-one vector on the rest. For $r=1$ this threshold
  is exact. Use two rows of weight $\lceil n/2\rceil$ on opposite ends
  of the coordinate interval, padding with zero rows. At radius below
  $\lfloor n/2\rfloor$ neither row can use zero, and their distance
  $2\lfloor n/2\rfloor$ precludes a common nonzero approximant.
  At $r=0$ the maximum radius is $n$.
* A sufficient existence test is
  $2^{2nr}(\sum_{i=0}^s\binom ni)^n<2^{n^2}$ by counting inputs and
  errors. This gives no efficient extraction. If errors are generated
  nonlinearly, the entire coefficient map can even cease to be
  quadratic. Independent additive linear error variables instead give
  a polar radical and unrestricted linear image on those coordinates.
  Neither model licenses treating arbitrary sparse errors as an
  invertible input change.

The row metric is the one considered in
[Alon and Cohen's discussion of row rigidity](https://web.math.princeton.edu/~nalon/PDFS/rigid5.pdf).
At $n=4r$ the disjoint-block construction gives only constant errors.
There is no claimed general optimal explicit-rigidity threshold here.

For an output functional given by coefficients $H$, the polarization
of $\langle H,UV\rangle$ has rank $2r\operatorname{rank}H$.
Reorder the inputs by inner index to get $r$ copies of the block matrix
with off-diagonal blocks $H,H^\top$ and zero diagonal. Thus the minimum
over nonzero functionals is $2r$ and the span has dimension $n^2$.
For a nonempty Goldreich family $x_a+x_b+x_c+x_d x_e$ with five distinct
slots, one coordinate already has polar rank two. If some combination
loses its quadratic part the minimum can even be zero. These facts
survive invertible input and output changes. They separate the map
classes for $r\ge2$. No assertion that finding the minimum by exhaustive
search is polynomial is necessary.

This invariant gives no common PC or SOS refutation degree on arbitrary
Goldreich wirings. For example take the four linear triples
$012,034,135,245$ with common product $x_6 x_7$. Their XOR vanishes
identically, so any odd target has a degree-two binary refutation in
the decoded presentation (there are only quadratic initial equations).
Disjoint five-slot outputs are surjective. At the other extreme, for the
two-mask compilation $de+r,\ a+r+s,\ b+c+s$ every target passes degree
two on distinct slots. Use independent orthogonal unit directions
$e_0,e_i$ and private directions for both masks per gate. Put
$z_r=\tau(e_0+e_d+e_e)/2+f_r/2$ and
$z_s=\sigma\tau e_a/2+(\sqrt3/2)f_s$, where $\tau,\sigma$ are the
first two prescribed signs. All norms are one. The product mask has
mean and incident correlations $\tau/2$. The first XOR has only
$\langle e_a,z_s\rangle=\sigma\tau/2$ nonzero among its pair products,
and the last has all zero. This gives rational Gram entries. The
argument makes no prediction for typical expanding instances at higher
degree.

## Theorem 15A-3A. Two prices for signed gates and a weight-five obstruction

### Rational avoidance on arbitrary wiring

For $m$ input bits there is a deterministic polynomial-time rational
avoider for signed product-XOR-pin gates, allowing repeated slots, at
$N\ge\lceil 4309(m+1)/1000\rceil$. For a mixture with signed ternary
XOR gates it suffices that
$N\ge m+\lceil4309(m+1)/1000\rceil$. This improves the sufficient
constants $4.5$ and $5.5$ in round 14A. It uses quadratic matrices with
a gate weight chosen during signing. It does not establish an optimal
constant or require a higher SOS level.

Let $d=m+1$, and $z$ the vector of spins with a leading one. For each
gate take a signed unit pin vector $u$ and a vector $v$ with
$v^\top z=1+z_a'+z_b'$ for the signed tail spins. The sign of
$(u^\top z)(v^\top z)$ is the gate spin up to a known complement.
Thus if the prescribed sign $s$ is hit, the signed product equals
$t=|v^\top z|\in\{1,3\}$. Write $U=uu^\top,V=vv^\top$ locally in
this proof and $B=U+pV$. Fix the following rationals.

$$
 p=328/1000,\qquad L=943/100,\qquad h=2189/1000,\qquad
 \epsilon=1/10000 .
$$

Start at $D=\sum B_i,\ S=D+\epsilon I$. At each gate, in arbitrary
order, put $q=\operatorname{tr}(S^{-1}B)>0$ and use

$$
 b=\begin{cases}11/10&q\le23/100,\\ 2p&q>23/100,\end{cases}
 \quad w=4(p+b),\qquad
 a_*=\max\left\{\frac{w^2}{4b}-\frac1q,
                      \frac{w^2q}{4(bq+p)}\right\}.
$$

Round $a_*$ **up** to a multiple $a$ of $\epsilon$. Delete $B$ from
$D$, writing $D'=D-B$, and choose the sign minimizing
$\operatorname{tr}(D' S_s^{-1})$ where

$$
 S_s=S+aU+bV-s(w/2)(uv^\top+vu^\top).
$$

Use a fixed tie rule. Update to $D', S_s$.

**Matrix step.** Put $W=[u,v]$, $G=W^\top S^{-1}W=
\left(\begin{smallmatrix}g&j\\j&f\end{smallmatrix}\right)$,
$H_s=\left(\begin{smallmatrix}a&-sw/2\\-sw/2&b\end{smallmatrix}\right)$
and $\delta=w^2/4-ab$. If $\delta\le0$, $H_s$ is PSD so either
update works. Otherwise $g\le q,\ f\le q/p$ and the two price inequalities
give $b\ge\delta g,\ a\ge\delta f$. Both determinants relative to $S$
are positive. Indeed

$$
 \det(I+H_sG)=1+ag+bf-swj-\delta(gf-j^2).
$$

In the worst sign the $|j|$-dependent part decreases up to $\sqrt{gf}$
since $\delta\sqrt{gf}\le\sqrt{ab}<w/2$. Thus this is at least
$1-(w-2\sqrt{ab})\sqrt{gf}\ge
1-2\sqrt{ab}/(w/2+\sqrt{ab})>0$.
Conjugate by $S^{-1/2}$. The perturbation has at most one negative
direction, so positive determinant implies positive definiteness.
This argument also permits dependent columns of $W$.

By multiplication of two-by-two matrices,

$$
 S^{-1}-S_s^{-1}=
 S^{-1}W\,\frac{\begin{pmatrix}
 a-\delta f&-sw/2+\delta j\\-sw/2+\delta j&b-\delta g
 \end{pmatrix}}{\det(I+H_s G)}\,W^\top S^{-1}.
$$

Both diagonal numerators are nonnegative. The two off-diagonal
numerators bracket zero. Against the PSD matrix
$W^\top S^{-1}D'S^{-1}W$, one sign therefore gives nonnegative trace.
It follows that the new potential is at most
$\operatorname{tr}(D'S^{-1})=\operatorname{tr}(DS^{-1})-q$.
Since the initial potential is at most $d$, altogether $\sum q\le d$.

**Scalar step.** Put $A=3(p+b)-1-h$ and $c=4(p+b)^2$. The two
inequalities $a_*\le A+Lq$ are equivalent to nonnegativity of

$$
 Lq^2+(A-c/b)q+1,\qquad
 Lbq^2+(Ab+Lp-c)q+Ap.
$$

For $b=11/10$ the first polynomial has negative derivative and positive
value at $23/100$, while the second has negative discriminant.
For $b=2p$ the first has negative discriminant and the second has
positive derivative and positive value at $23/100$. All leading
coefficients are positive. These are exact rational tests in
the verifier. The weight choice equalizes the two possible losses,

$$
 1+a+(p+b)t^2-wt=1+a-3(p+b)\le Lq-h+\epsilon
 \qquad (t=1,3).
$$

Here the initial $B$ was included once. A simultaneous hit would give
$0<z^\top S_{\rm final}z\le(\epsilon+L)d-(h-\epsilon)N<0$
at the stated threshold, since $L/(h-2\epsilon)<4309/1000$ and
$N\ge d$. All updates have bounded entries on a fixed rational grid
because $0<a_*\le w^2/(4b)$. Entries of $S,D$ are $O(N+1)$,
and determinants and exact inverse comparisons have polynomial bit
length by the determinant expansion. The sign algorithm thus uses
polynomial bit work. For the mixture, more than $m$ affine outputs
admit a violated dependency by binary elimination. Otherwise the
quadratic block alone suffices. One can also fix compatible linear
outputs and substitute forced constants and equalities or complements,
using the resulting dimension in this bound. Substitution of a
weight-three equation at a pin produces $ab+c+d$, whose restriction
$a=b$ is parity on three bits. No quadratic sign representation is
possible by orthogonality to all lower characters under that restriction.
This is an obstruction to that particular substitution strategy.

### Exact minimum weight for the twin construction

Let $H$ be a simple bipartite graph of girth at least six. At each edge
emit two products on disjoint copies of its endpoints, each XORed
with the same private pin. Let $P$ be the edges where the target bits
differ. Then $P$ is hit exactly when the following quotient is
loopless and three-colorable. Keep the endpoints of $P$, take the
induced graph and contract all edges outside $P$. The remaining edges
are those of $P$, including any loops formed by contraction.

Indeed give each vertex a vector of its two copy bits. The twin parity
is the binary dot product at an edge. Active endpoints must be nonzero
and all other vertices can be set to zero. Use the three nonzero vectors
as colors on the left and interchange the two coordinates on the right.
Dot product zero then means equal colors. This proves both directions,
since pins fit the first target bit independently.

All targets of weight at most four are hit. The simple quotient without
loops would have at most four edges, hence is three-colorable by repeatedly
removing a vertex of degree at most two. A loop would give a simple
cycle with exactly one positive edge and all vertices active. With at
most eight active vertices this is a six- or eight-cycle. Neither can
have a chord, as bipartiteness would then give a four-cycle. The other
cycle vertices must each be incident to a positive edge going outside
the cycle. Even for length six this needs four further positive edges.
This contradiction excludes a loop.

Conversely take any six-cycle whose vertices all have degree at least
three. Choose one positive cycle edge and a positive edge going outside
from each of the remaining four vertices. The other five cycle edges
give an equality path joining the ends of the positive edge. Set just
one bit on each positive twin pair. Weight five is therefore exact.

In the incidence graph of $PG(2,q)$ over a finite field, points and
lines are one-dimensional vector classes and nonzero covector classes
in dimension three, with incidence by annihilation. Each side has
$h=q^2+q+1$ vertices, each degree $q+1$, and two points determine
one line, excluding four-cycles. Three noncollinear points give a
six-cycle. Thus the minimum is five for **every prime power $q\ge2$**,
with $m=(q+5)h$ and $N=2(q+1)h$. The construction is polynomial from
the incidence list, for example by enumerating six-cycles. At $q=4$
the verifier finds positive edge indices $1,7,27,30,45$ in its
zero-based order and checks all $3^{10}$ active labelings. The lower
bound is by proof, with all 22,156 old weight-at-most-two replays also
checked. This does not establish an avoider at $(2-\epsilon)m$ on
arbitrary unsigned wiring.

## Theorem 15A-3B. Two matched families, exact degree four on a rectangle

Use disjoint selectors $a_i$, groups $k$ with their own three bits,
and at most one gate for each $(i,k)$. In spin notation let the group
bits be $x_k,y_k,z_k$. The first predicate chooses $x$ if $a=+1$
and $y$ otherwise, then multiplies by $z$ (0x1be4 representative).
The second has output spin $yz(1+a+x-ax)/2$ (0x1ee1 representative).
Here the letters stand for spins, and output signs are $t_{ik}$.
The correspondences are up to the fixed literal choices of the
representatives. The group may also share its last bit with other
groups for the positive avoidance argument.

If the selector/group incidence graph on groups of degree at least
three has a cycle, a deterministic avoider exists, with a degree-four
wire SOS refutation for the target constructed below. On the full
$3\times2$ rectangle with two disjoint groups and target columns
$(+,-,+),(+,+,-)$, the first wire SOS degree is exactly **four for
both predicates**. The six gates use nine wires. One may embed this
pattern into bigger circuits. The lower witness below actually applies
to every target on arbitrary disjoint groups with these slots.

**Upper bound.** Make each cycle group nonconstant. Two opposite
signs in one group force $x=-y$ for the multiplexer or $x=-1$ for
the AND predicate. The remaining equations are then $axz=t$ or
$ayz=t$. A pair of selectors in the same group must have product
$t_{ik}t_{jk}$. Assign these products around the cycle to multiply
to $-1$. A third gate lets a group be nonconstant even when the two
designated signs agree. Fill unused coordinates arbitrarily. This is
a linear-time graph and binary cancellation test from the group list.
For example more edges than the number of incident vertices in this
subgraph suffice. In particular there are linear-size structured
families admitting avoidance below $m^{3/2}$. For the rectangle even
the two designated selector products already disagree.

For degree four use the real quadratic equations (one column at a time)

$$
\begin{array}{ll}
\mathrm{MUX}: &(1+a)(x-tz)=0,\ (1-a)(y-tz)=0,\
 (x+y)z=t(1+xy),\\
\mathrm{AND}: &(1+a)(y-tz)=0,\ (1+x)(y-tz)=0,\
 2yz=t(1+a+x-ax).
\end{array}
$$

Each equation vanishes as a vector in the Gram space of monomials of
degree at most two, by testing its square. For MUX the two signs force
$E(1+xy)=0$, so $x+y$ and $a(x+y)$ have zero squared norm. Substitute
$y=-x$ into the first two vector equations and add to obtain
$ax=tz$ as vectors. Thus $E a_i a_j=t_{ik}t_{jk}$ by inner products.
For AND the two equations with factor $1+x$ force $(1+x)z=0$ as
a vector and hence $1+x$ and $a(1+x)$ have zero norm. The last
equation becomes $yz=ta$, with the same selector conclusion.
Correlations of absolute value one identify unit vectors up to sign,
contradicting the cycle. This is a level-two cancellation calculation
using the degree-two monomial rows. After the forced binary restriction
the ternary parity rows themselves suffice at degree three. Write the
remaining data spin as $b$. Multiplying $bz=t_i a_i$ by $a_j$ and
$bz=t_j a_j$ by $a_j$ gives $t_i E a_i a_j=t_j$. Degree two of
that reduced XOR system passes by the identity Gram matrix.

**Lower bound.** For MUX take single and pair moments of independent
fair selectors and fair pairs $x_k,z_k$, with $y_k=-x_k$. Set distinct
third moments to zero except
$E a_i x_k z_k=t_{ik}$ and $E a_i y_k z_k=-t_{ik}$.
For AND take single and pair moments of independent fair selectors
and fair $y_k,z_k$, with $x_k=-1$. Set distinct third moments to zero
except

$$
 E a_i y_k z_k=t_{ik},\qquad
 E a_i a_j x_k=-2t_{ik}t_{jk}\quad(i\ne j)
$$

for present pairs of gates. No value is prescribed twice inconsistently.
In both cases the degree-one Gram matrix is PSD by construction.
For local verification, the displayed quadratic equations span the
three-dimensional degree-two kernel. On the eight-point fiber the
eleven monomials of degree at most two have rank eight, and the
quadratics and their singleton multiples have rank seven among the
fifteen monomials of degree at most three. These finite statements are
checked on both fibers by exact row Gram elimination in the verifier.

In MUX, multiplying either of the first two equations by the chosen
data bit or $z$ uses the prescribed signed triple and $E xy=-1$.
The other data bit gives the opposite sign. Multiplying the last
equation by $a$ cancels the two triples. All outside multipliers give
zero terms. In AND, the first equation times $y$ or $z$ uses the
prescribed triple. The second uses $E x=-1$. The last times $a$ gives
$2t$ on both sides, and times another incident selector $a_j$ gives
$2t_{jk}$ on both sides by the exceptional moment. For an outside
fixed $x_l$, $E x_l+E x_k x_l=0$. All remaining checks reduce to
zero or the original equations. These verifications cover every gate
and multiplier since groups have disjoint slots. No degree-three SOS
refutation exists. The exceptional moment has magnitude two, so the
AND witness is not an SA witness. Neither the rectangle nor the
cycle argument gives a universal density threshold for arbitrary
bipartite wiring.
