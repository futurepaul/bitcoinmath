# Track 75 · Proofs and certificate format

The two independent calculations use the same ordered graph data. One is a
symbolic restriction of the polynomial. The other is a contraction on a given
64-entry tensor. This distinction matters because nonzero evaluations alone say
nothing about membership in a secant ideal.

## 1. The polynomial

Number slots by $(b,i)$ with $0\le b<5$ and $0\le i<4$, abbreviated $bi$.
For permutations $p,q$ of the five rows use these ordered blocks.

$$
A_b=(b0,b1,b2,b3),\quad
B_b=(b0,b1,p(b)2,p(b)3),\quad
C_b=(b0,b2,q(b)1,q(b)3).
$$

Write $P=(01)(234)$, $Q=(01234)$ and $R=(012)(34)$ in cycle notation.
The four successive pairs are $(P,P),(Q,Q),(P,Q),(P,R)$. Their coefficients
are $-175,-1440,3540,228$, with gcd one. This is primitivity in the four-graph
coordinates. No claim of primitivity of the expanded monomial coefficients is needed.

For each block choose a permutation of four letters. Multiply all 15 permutation
signs and the 20 tensor entries selected by the three labels at each slot, then
sum over the choices. Every summand has degree 20 and integral coefficient.
This is the signed witness sum used in the VNP description. In a family of
ordered graphs, encode each label in binary, test that each block is bijective,
count inversions for its sign and select the appropriate input by equality tests.
Each Boolean operation has a constant-size arithmetic realization on bits.
The witness length and verification circuit size are polynomial in the explicit
graph and input sizes. This also describes a uniform family whenever the graphs
are uniformly constructible. A single fixed example gives no asymptotic lower bound.

If $T=\sum_s U_s\otimes V_s\otimes W_s$, expand the product first. Fixing the
color $c(e)$ selected at each slot makes the 15 permutation sums independent.
The Leibniz formula gives exactly

$$
P_H(T)=\sum_c\prod_b
\det U_{c(A_b)}\det V_{c(B_b)}\det W_{c(C_b)}.
$$

Columns retain block order. Multiplying all vectors of one mode by $g$ multiplies
the expression by $\det(g)^5$. Every tensor has a coordinate decomposition, so
this proves the three-mode invariant statement. The Lean files for contraction and
invariance establish these facts for arbitrary commutative rings.

## 2. Exact six-color restriction

This proof works in the polynomial ring over the integers on the 72 entries of
three independent four-by-six matrices. A block with a repeated color has
determinant zero. The remaining terms are precisely proper colorings of the
union of the 15 four-cliques.

For one mode define $[ij]$ for $i<j$ to be the determinant on the four remaining
columns in increasing order, multiplied by the sign of the permutation consisting
of those four indices followed by $i,j$. Put $[ji]=-[ij]$. An ordered block with
colors $v$ and missing colors $i<j$ therefore contributes
$\operatorname{sgn}(v,i,j)[ij]$. The verifier encodes a product of five such
brackets by a base-eight exponent vector on the 15 unordered pairs. No digit
exceeds five. There are three independent vectors per term.

### An independent reduction to 16 parameters

The Lean ideal is the kernel of evaluation at the tensor assembled from
the 72 generic coordinates. **Hyper.ideal_test** equates membership with
vanishing of the restriction. **Hyper.bracket_test** gives the proper
coloring expression used here. **Hyper.chart_test** gives another test
which reduces the input to 16 independent indeterminates.

For each generic mode write $A$ for its first four columns and $b,c$
for its fifth and sixth. Put $a=\operatorname{adj}(A)b$. The polynomials
$\det A$ and $a_i$ all specialize to one at $A=I$ and $b=\mathbf 1$.
They are therefore nonzero in the integral polynomial ring. Pass to its
fraction field and act by
$\operatorname{diag}(a_i^{-1})\operatorname{adj}(A)$. This sends the
first four columns to weighted standard basis vectors, the fifth to the
all-ones vector, and the last to a vector with four coordinates. Merge
the three weights of each diagonal summand by multiplication. The result is

$$
\sum_{i=1}^4 d_i e_i^{\otimes 3}
 + \mathbf 1^{\otimes 3} + u\otimes v\otimes w .
$$

If the polynomial in $d,u,v,w$ is zero, evaluate it at these rational
functions. The determinant factors from the three actions are nonzero.
The original restriction is zero in the fraction field and hence in
the integer polynomial ring by injectivity. The converse is immediate
by specialization. **Hyper.universal_criterion** proves the resulting
equivalence for arbitrary commutative rings, even for substitutions where
the normalization itself would divide by zero. The verification below
uses the complementary brackets directly and needs no divisions.

### A complete enumeration

Choose a deterministic vertex order by maximizing the number of already ordered
neighbors, breaking ties by vertex number. Label an uncolored vertex by any
available old color or by the next new color, stopping at six. Equivalently,
give the classes of every proper set partition consecutive names in order of
first appearance. Induction on the visited vertices shows this reaches each
orbit exactly once. Each block is multiplied in as soon as its last slot has
been colored. The signed counters include the coefficient of the graph.

| Graph | Proper coloring orbits | Cumulative keys before sorting |
|---|---:|---:|
| $H_1$ | 3,398,232 | 101,931 |
| $H_2$ | 1,475,273 | 385,815 |
| $H_3$ | 1,859,048 | 465,122 |
| $H_4$ | 2,464,208 | 477,606 |

If color $i$ occurs $m_i$ times, its bracket degree in **each** mode is
$d_i=5-m_i$. Degrees agree across modes and sum to ten. These degrees organize
the calculation. They do not determine a term. All three oriented bracket
products must be retained.

### Recovering the color labels

Under relabeling by $\pi$ each bracket acquires $\operatorname{sgn}(\pi)$ and
an additional minus sign if its image pair is reversed. There are five
brackets per mode, so the first factor occurs once per mode after reduction
modulo two. Sort the common degree vector into decreasing order, relabeling
the three products with those signs. For each sorted weight $d$ let $F_d$ be
the resulting sum and $G_d$ its subgroup of permutations of equal-degree
colors. There are 93,824 keys across 23 sorted weights before discarding zeros.

For fixed $d$ the original labeled sum is recovered by summing
$\sum_{\pi\in G_d}\pi F_d$ over coset representatives for the other degree
orders and dividing by $u!$, where $u$ counts unused colors, equivalently
entries $d_i=5$. Indeed each orbit representative enumerates each labeling
$u!$ times since the unused colors can be permuted freely. The factor is
constant within a weight, including when some colors are absent. It is enough
to establish zero for every subgroup sum. Cancellation of the integer $u!$
takes place in a torsion-free polynomial ring before any reduction modulo a prime.

### Straightening

For four distinct indices $i<j<k<l$ the complementary brackets satisfy

$$
[ik][jl]=[ij][kl]+[il][jk].
$$

To see the signs, put the two shared columns first, then the four varying
columns in increasing order. Apart from the common permutation sign, the
complementary pair signs are $+,-,+,+,-,+$ in lexicographic order.
Transposing determinants, call the shared rows $u,v$ and abbreviate
$\det(u,v,a,c)$ by $D(a,c)$. Cramer's adjugate identity writes $D(a,c)b$
as a combination of $u,v,a,c$, with last two coefficients $D(b,c),D(a,b)$.
Taking the determinant against $u,v,d$ proves the displayed rewrite over
any commutative ring. This is the Lean theorem **Hyper.crossing**.

Resolve one crossing at a time. Replacing the two crossing chords by either
smoothing removes their mutual crossing. A third chord crosses no more of
the smoothed chords than before, as seen by separating the four endpoints
by its two arcs. Thus the process terminates. The calculation uses only
addition and multiplication of integers. It does not require linear
independence of the resulting noncrossing monomials.

For each weight straighten $F_d$, apply all permutations in $G_d$, and
straighten again in the three modes. The verifier requires **every** final
coefficient dictionary to be empty. It also perturbs one surviving orbit
coefficient and requires a nonempty remainder. All 23 sums vanish. Hence
$P_{20}(\sum_{s=1}^6 U_s\otimes V_s\otimes W_s)=0$ as an integral polynomial
identity. Base change gives the identity over every commutative ring. Over
a field the polynomial vanishes on the geometric Zariski closure of these
sums, establishing $P_{20}\in I(\sigma_6)$.

## 3. Evaluating the witnesses

Index the second exterior power by $01,02,03,12,13,23$. Index $5-i$ gives
the complement of pair $i$. The sign of the ordered concatenation with that
complement is negative just for indices 1 and 4.

Form a 36-by-36 matrix $A$ with row $(i,j)$ and column $(k,l)$. The row
specifies the sorted pairs for $(b_0,b_1)$ and $(c_0,c_2)$. The column
specifies the complementary pairs for $(b_2,b_3)$ and $(c_1,c_3)$. For each
of the 16 choices of orientations take the signed determinant with columns

$$
T_{:,b_0,c_0},\ T_{:,b_1,c_1},\ T_{:,b_2,c_2},\ T_{:,b_3,c_3}.
$$

Include the two complement signs at the column end. This accounts for each
choice of the B and C permutations exactly once. An epsilon is nonzero
precisely when the two pairs are complementary, and its sign is the product
of the two orientations and the complement sign. The A permutation sum is
the determinant above. Thus summing matched indices of five copies of $A$
is exactly the ordered contraction from section 1. There are no factorial
normalizations. Reversing the direction of all wires only reverses the
cyclic presentation of the same traces.

With $B=A^2$, $C=A^3$, $L=\operatorname{tr}_B B$ and
$R=\operatorname{tr}_C B$ where subscripts indicate the mode traced out,
the four graphs give

$$
\operatorname{tr}(B)\operatorname{tr}(C),\quad
\operatorname{tr}(BC),\quad
\operatorname{tr}(L\,\operatorname{tr}_B C),\quad
\operatorname{tr}(A(R\otimes L)).
$$

The third graph closes two B cycles while its single C cycle joins the
pieces. In the fourth graph removing the shared row leaves a two-row piece
on each side, one closing a B cycle and the other closing a C cycle.
These trace formulas are the mathematical link to the Lean evaluator.
It reduces the arithmetic modulo 10007 and stores each residue in 14 bits.
Python uses the 24-term expansion of a determinant and ordinary unbounded
integer matrices without any packing.

| Input | $H_1$ | $H_2$ | $H_3$ | $H_4$ | $P_{20}$ |
|---|---:|---:|---:|---:|---:|
| Matrix multiplication | 1646 | 2562 | 9954 | 3928 | 2923 |
| Reciprocal subset sum | 9572 | 146 | 944 | 6767 | 7203 |
| Reciprocal Semaev | 6149 | 7481 | 2830 | 3499 | 7985 |

Use row-major matrix indices and the untransposed output. For zero-based
$i,j,k<4$ the subset denominator is $2^i+16\cdot2^j+256\cdot2^k-5000$.
The Semaev denominator is the quadratic resultant for pairs $(1+i,10+j)$
and $(20+k,77)$ on $y^2=x^3+7$. The coefficient triple for $(x,y)$ is

$$
((x-y)^2,-2((x+y)xy+14),(xy)^2-28(x+y)).
$$

For triples $(a,b,c),(d,e,f)$ use $(af-cd)^2-(ae-bd)(bf-ce)$.
Both checks validate the inverses. If $D$ is the product of the integer
denominators then $D$ is a unit modulo 10007. Consequently
$P_{20}(DT)=D^{20}P_{20}(T)$ is a nonzero integer, proving nonvanishing
over the rationals and complex numbers. Matrix multiplication directly
gives $-1318809600$ over the integers. For the Semaev reciprocal the
verifier also computes the nonzero residue
**0xd90b657d9b63741597c0c14ebf65d81932d93d9ddc415515ed276de7108d5488**
modulo $2^{256}-2^{32}-977$.

### Why the upper bound is seven

Strassen's seven terms are checked in Lean over any commutative ring.
For a uniform geometric upper bound consider the map from 84 scalars to
64 entries given by seven independent rank-one summands. Choose the integral
coordinate with zero-based indices $s,m,i$ to be the least residue of
$(3+12s+4m+i)^7$ modulo 101. The verifier constructs all 64 by 84 first
derivatives and finds 64 pivots modulo 10007 and modulo the secp256k1 prime.
The former also certifies rank 64 over characteristic zero.

Freeze the other 20 coordinates. Translate the selected input and its
output to zero. The resulting map has an invertible linear term. A nonzero
polynomial relation on the image would retain a nonzero lowest homogeneous
part after this invertible substitution, a contradiction. The argument is
over the algebraic closure, so a polynomial vanishing everywhere is zero.
This proves density, and hence geometric border rank at most seven for all
three tensors. Together with sections 2 and 3 it gives equality. No finite
field rational-point surjectivity is inferred.

## 4. Rank methods

### Cubic arcs

Take a maximum-rank member $A$ of the rank-one pencil, with rank $r\le s$.
Consider any cubic arc $A+tB+t^2C+t^3D$ satisfying the rank bound $\le r$ for
every nonzero $t$. If a polynomial vector of degree at most three belongs to
its image for all nonzero $t$, its constant term belongs to the image of $A$.
Otherwise extend a basis of this image by that constant term. Map the family
to its independent coordinates at zero. The determinant polynomial has constant
term one. Its product with the variable has degree at most $3(r+1)+1$, so there
is a nonzero scalar giving nonzero determinant whenever $|K|>3(s+1)+1$.
This contradicts the rank bound. The argument covers infinite fields.

If $Ax=0$, divide the arc applied to $x$ by $t$ and specialize to obtain
$Bx\in\operatorname{im}A$. If additionally $Bx=0$, divide by $t^2$ to
obtain $Cx=Ay$. Apply the arc to $x-t^2 y$, divide by $t^3$ and specialize.
This gives $Dx-By\in\operatorname{im}A$.

Let $T$ be the span of the tangent matrices and $A$. Project onto
$\operatorname{im} A$ and evaluate all members of a basis of $T$ after
this projection. The common kernel has codimension at most $r\dim T$.
Every vector there is killed first by $A$ and then by every tangent
matrix by the preceding specialization. Choose a section $l$ of $A$
on its image. The span of all $B l(\operatorname{im}A)$ for $B\in T$
has dimension at most $r\dim T$, contains $\operatorname{im}A$, and
contains $B(E)$ since $x-lAx\in\ker A$. The cubic coefficients take
the common kernel into this fixed span. The same holds for all their
linear combinations. Rank-nullity bounds the result by $2r\dim T$.

For three modes the three tangent subspaces each have dimension at most
$m$ and contain $A$. Unless $A=0$ this saves two dimensions, giving
$(6m-4)s$. In one symmetric mode the radial derivative is $3A$.
If this scalar vanishes, the derivative has a nontrivial radial kernel
whenever $A$ needs to be adjoined. Thus $\dim T\le m$ and the bound is
$2ms$ for the symmetric tensor model spanned by pure cubes. Ordinary
homogeneous cubics have the same bound when 6 is invertible.
Apply Euler twice to express a cubic as a sum of products of three linear
forms. The alternating finite difference of the cube of their sum equals
six times their product, so cubes span. Lean proves this directly for the
homogeneous submodule of the polynomial ring.

Independently, any three-tensor is a sum of $m^2$ pure tensors obtained
by fixing its first two indices and taking the corresponding slice as the
third vector. Matrix rank is subadditive. Thus $m^2 s$ is an upper bound
over every field and implies the claimed $(6m-4)s$ bound for $m\le5$.
For larger $m$ the argument above retains its field-size hypothesis.

Over the binary field an ordinary binary cube has equal mixed coefficients.
Their difference defines a linear scalar pencil vanishing on all cubes
but taking value one on $x^2y$. Even if a positive bound $s$ is required,
multiplying that functional by the identity of size five violates the
proposed $2m$ bound for $m=2,s=1$.

### Immanants

Work over rational matrices (the same argument extends over any field of
characteristic zero, whereas in positive characteristic such as characteristic
two the $2\times 2$ permanent coincides with the determinant and vanishes
uniformly at rank at most one). Use the dual Jacobi–Trudi expansion of the
Schur character. For column heights $h_j$, its term for permutation $\sigma$
has sign $\operatorname{sgn}\sigma$ and elementary factors of degrees
$h_j-j+\sigma(j)$. Under polarization, each such product is the sum
over labeled partitions of the matrix indices into sets of those sizes
of the product of their principal determinants. Indeed expanding the
determinants assigns the sign of each permutation restricted to each
stable block, the induced product of sign characters. Negative sizes
have no assignments. This is the definition used in Lean.

The first block has size at least the height. Below that rank every
summand vanishes. On the matrix with entries $[r(i)=r(j)]$ for the row
labels of the diagram, the rank is at most the height. A determinant
factor is one if all its row labels differ and zero otherwise.
For a surviving assignment the first $t$ columns use at most
$\sum_i\min(t,\lambda_i)$ cells. Compare to the original columns.
At the first position moved by $\sigma$, its value must increase, exceeding
this capacity. Thus only the identity permutation contributes and the
original column assignment supplies a positive term.

For the hook $(a,1^k)$ with $1\le a\le k$, the cyclic permutation block
forces a full $k$-cycle. The horizontal removal has insufficient room
since $a-1<k$. The vertical strip has sign $(-1)^{k-1}$ and leaves a
row, whose character is one. Summing the remaining terms produces the
permanent with this sign. The Lean hook file uses this recursive character
definition independently of the general determinant expansion.

Rank-based vanishing at threshold $rs$ and one nonzero evaluation require
$rs<h\le\operatorname{rank}M\le bs$, where $b=6m-4$ or $2m$.
Thus $r<b$. The determinant has the largest height. For a different shape
the height is smaller, though rounding to integer tensor thresholds can
produce ties. Additional cancellations on a specific pencil image require
a separate analysis.

### Pieri and Koszul

For a four-row partition let $x,y,z$ be consecutive gaps. Adding to row
two requires $x>0$. With the usual GL₄ to GL₃ branching dimensions, the
common pieces have twelve times dimension
$6(i+y+2-j)(i+3+y+k)(j+k+1)$ for $0\le i<x$, $0\le j\le y$,
$0\le k\le z$. Lean sums this expression and compares three times the
sum with twice the smaller Weyl dimension in the cases $x=1,y=0$,
$x=1,y>0$, and $x\ge2$. Row three follows by dualizing and exchanging
source and target. The outside rows have one entire side common.
The hook family $(k,1)\to(k,1,1)$ for $k\ge1$ gives $6-6/(2k+7)<6$. The
underlying branching and nonzero Pieri action on each common piece are
representation-theoretic inputs to this interpretation. The odd subspace Koszul
ratio is $4(2p+1)/(p+1)$ with $2p+1\le4$. The strict threshold is at most five.

## 5. Cubics and IPS

For ternary cubics take the six off-diagonal matrix units in row-major
order and the two successive diagonal differences. On a cube, Ottaviani's
matrix factors through the three-dimensional skew cross-product matrix.
Its determinant vanishes so the rank is at most two. The verifier expands
all $6^4$ tetrahedron terms and the Pfaffian recursively. Lean uses the
25 collected coefficients to prove $8\operatorname{Pf}=-S_4$ over
commutative rings. The invariant is affine along every weighted cube
direction. A quartic with this property on three coordinate directions
is zero there, as follows by doubling and induction on the number of
nonzero coordinates in characteristic zero.

Euler's formula places $f$ in the span of $x_i\partial_j f$ whenever 3
is invertible. The product rule places every third derivative of $f^2$
there too, since second derivatives of $f$ are linear and third derivatives
constant. This gives the $m^2$ dimension bound.

For the local inverse system, dehomogenize at the distinguished variable.
The polynomial, its $m-1$ first partials, the $m-1$ variables and one
span a derivative-stable space. Its dimension is at most $2m$. In the
characteristic-zero apolar interpretation with ordinary derivatives,
write $f=\sum c_\alpha x_0^{3-|\alpha|}y^\alpha$ and use the adjusted
local form $g=\sum(3-|\alpha|)!c_\alpha y^\alpha$. The same bound applies
to this dehomogenization of the adjusted cubic. Adjustment accounts for
the factorials of ordinary differentiation in $x_0$. The annihilator of
$g$ contains the fourth power of the maximal ideal. Its quotient is local
of length $\dim\operatorname{Diff}(g)$ and Gorenstein for $g\ne0$ by the
nondegenerate pairing $(D,E)\mapsto (DEg)(0)$. Homogenizing a degree-$e$
annihilator gives an operator killing $f$, since the coefficient of
$y^\delta$ after local differentiation differs from the homogeneous
one by the factor $(3-e-|\delta|)!$ wherever the latter is defined.
Apolarity then gives cactus rank at most $2m$ and filling at that length.
The zero form is immediate. The scheme interpretation is outside the
Lean dimension calculation.

For the equality system put $E_i=1-u_i-v_i+2u_iv_i$, $E=\prod E_i$.
On bits the inverse matrix is $(I+J)/2$ with determinant
$2^{-2^k}(1+2^k)$. In the singular characteristics a nonzero constant
vector belongs to the kernel. Adding a rank-one matrix to twice the inverse
table recovers the identity, so the rank is exactly $2^k-1$ in that case.
For the syntactic certificate use
$R_i=(1-2v_i)^2z_i+(1-2u_i)^2w_i-4z_iw_i$. At the Boolean equations
it equals $E_i^2-E_i$. Starting with $(P,Q)=(1,0)$ prepend one factor
by $(E_iP,R_iP+E_i^2Q)$. This costs a constant number of operations per
bit and preserves $Q=P^2-P$. Thus $(3y-y^2+Q)/2$ vanishes at zero
placeholders and becomes one identically at $y=2-E$ and the Boolean
equations. This proof works in a polynomial ring with 2 invertible.
One explicit binary-gate schedule computes $E_i$ in five gates and $R_i$
in sixteen, without sharing within either formula. Given the previous
two registers, recompute subexpressions as needed. The first output takes
six gates, the second thirty, and the final combination takes five.
The result has size $36k+5$ and exact degree two in $y$ over any nonzero
commutative ring with a half.
For any prime $p$ and function $f:X\to\mathbb F_p$ with $f(x)\ne0$ throughout
its domain, Fermat powering $f(x)^{p-1}=1$ provides a functional certificate at
nonroots. Its binary chain uses 19 multiplications for exponent 10006.

Finally the twelve clow words are checked by enumerating increasing heads.
Six are cycle covers. For each $i<j$ the remaining two words differ by
the order of $X_{jj}$ and $X_{ji}$ after $X_{ij}$. Their signed difference
is $X_{ij}[X_{jj},X_{ji}]$. In the commutative monotone evaluation these
pairs each contribute twice the shared monomial.
