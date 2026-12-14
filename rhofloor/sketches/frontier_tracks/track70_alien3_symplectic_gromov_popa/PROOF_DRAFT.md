# Proof draft · Track 70

## Walsh algebra and Popa energy

Write $V$ for a finite vector space over $\mathbb F_2$, $N=|V|$,
$\chi(t)=(-1)^t$, and $\Delta_a f(x)=f(x+a)+f(x)$. Track 58 defines
degree at most $d$ by constancy of every $d$-fold difference. The phase
space is $V\times V^*$. For $p=(a,b)$ put

$$
h_p(x)=\Delta_a f(x)+b(x),\qquad
\Xi(p)=\mathbb E_x\chi(h_p(x)),\qquad m(p)=\Xi(p)^2.
$$

The sign convention omits the complex Pauli phase. This does not affect
squared magnitudes. Fourier inversion follows by summing characters over
the dual. Parseval on a derivative row gives $\sum_b m(a,b)=1$.
For $q=(y,d)$ put $\omega(p,q)=b(y)+d(a)$. The same inversion applied
to a translate gives

$$
\sum_d m(y,d)\chi(\omega(p,(y,d)))=
\mathbb E_x \chi(\Delta_y h_p(x)).
$$

Averaging over $y$ gives $m(p)$ by independence of $x$ and $x+y$.
See `row_twist` and `self_dual` in [Fourier](../../../RhoFloor/Frontier/Track70Fourier.lean).

For a cut $V\times W$ put $L=|W|$ and
$R(x,y)=\mathbb E_z\chi(f(x,z)+f(y,z))$. The reduced state has
entries $\rho(x,y)=R(x,y)/N$. The signed permutation for shift $(a,t)$
has entry $\chi(f(u)+f(v))$ when $v=u+(a,t)$ and zero elsewhere.
Normalized partial trace over $W$ vanishes unless $t=0$, and in that
case leaves the entry $R(x,x+a)$ at column $x+a$. Its squared normalized
Hilbert–Schmidt norm is $\mathbb E_x R(x,x+a)^2$. Thus

$$
L\,\mathrm{Int}=\mathbb E_{x,y} R(x,y)^2
=\mathrm{Tr}(\rho^2)=N^{-1}\sum_{a,b}m((a,0),(b,0)).
$$

The last step applies Parseval in $x$ for each $a$. The diagonal gives
$1/N$ as a lower bound. Expanding the square and interchanging the two
pairs of variables gives equal complementary purities and the stronger
$1/\min(N,L)$ bound. [Popa](../../../RhoFloor/Frontier/Track70Popa.lean)
defines all three quantities separately.

## Support and the reduced plane maximum

Translating $h_p$ by $a$ adds $b(a)$. In particular, support implies
$Q(p)=b(a)=0$. Since $Q(p+q)=Q(p)+Q(q)+\omega(p,q)$, every supported
triangle has area zero. This proves both the termwise and normalized
vanishing statements, with positive volume from the origin term.

The signed average for $m(p)$ equals one exactly when $p$ commutes with
every supported label. Its equality set $S$ is a subspace, contains only
supported points, and is isotropic. Equivalently $h_p$ is constant.
Adding such a label changes any translated sign test by a constant,
so $m$ descends to $S^\perp/S$. Supported points belong to $S^\perp$.
Consequently the radical on $S^\perp$ is exactly $S$. The implementation
quotients by equality of the restricted area functionals. `coset_iff`
proves this is precisely congruence modulo $S$. The lifted addition,
alternating form, nondegeneracy, mass and plane maximum are checked on
this quotient in [Reduction](../../../RhoFloor/Frontier/Track70Reduction.lean)
and [Geometry](../../../RhoFloor/Frontier/Track70Geometry.lean).

If $S^\perp=S$, Parseval supplies a supported label at each shift,
so every first derivative is affine. Conversely, for a quadratic the
graph of the linear parts of the first derivatives lies in $S$.
Subtracting the graph point at the same shift from a perpendicular
label leaves a pure frequency annihilating all shifts. It is zero.

Define $P$ to be the largest $m(p)+m(q)$ among supported pairs of
area one, or zero when none exist. Every nonstabilizer has a supported
anticommuting partner by the signed average. This covers even the plane
with just one supported nonzero label. By the triangle obstruction the
three-point plane sum cannot have three positive terms, and any two of
its labels have area one. Hence on a nontrivial quotient $P$ is exactly
the maximum in `mw_formula` and `reduced_formula`. The capacity is
$1-P$ there and zero on a trivial quotient. Character expansion of the
two orthogonality constraints gives the actual probability of the
cylinder as $(1+m(p)+m(q)+m(p+q))/4$.

For an anticommuting pair, take the two tests at $x$ and respectively
at $x+q_1$ and $x+p_1$. Their four bits sum to one, even after adding
independent constant offsets to the two tests. The four signs sum to
at most two. Averaging and optimizing offsets gives
$|\Xi(p)|+|\Xi(q)|\le1$. A pair of positive masses therefore has sum
strictly below one. This proves $0\le c<1$ and the exact zero criterion.

## Symmetries, product and ceiling

Input translations change signs only. A linear change acts on shifts
and inverse-dually on frequencies. Adding a quadratic $g$ induces the
linear shear $(a,b)\mapsto(a,b+B_g(a,-))$ with $B_g$ the polarization
of $g$. Its symmetry preserves area. Adding a linear function is a
special case. More generally any area-preserving bijection transporting
the mass preserves the maximum.

For disjoint inputs the mass factors and the two areas add in the
binary field. An area-one pair therefore projects to an area-one pair
in one factor. The other factor has masses at most one, and embedding
with zero labels realizes each separate peak. Thus the product peak
is the maximum. This gives the minimum of two nonquadratic capacities,
and adjoining a quadratic preserves the original capacity, including
a dummy wire. Normalized moments instead multiply. See [Product](../../../RhoFloor/Frontier/Track70Product.lean).

For $N\ge4$ in the nontrivial case select a row of a supported
nonstabilizer and a maximal entry $M=m(p)$ in it. Its shift $a$ is
nonzero, and the row contains at most $N/2$ allowed frequencies,
so $NM\ge2$. The maximizer is still a nonstabilizer, since a unit
entry consumes the entire row. For $y\ne0,a$ exactly $N/4$ frequencies
$d$ satisfy $d(y)=0$ and $\omega(p,(y,d))=1$. Each has mass at most
$P-M$. For $y=0,a$ the signed row sum is one. Averaging the deficit
from one over all rows gives

$$
2(1-M)\le(N-2)(P-M),\qquad (N-2)P\ge 2+(N-4)M\ge4(N-2)/N.
$$

The two exceptional rows are essential to this exact bound. The
Lagrangian case follows directly. [Ceiling](../../../RhoFloor/Frontier/Track70Ceiling.lean)
also handles $n<2$ with truncated natural subtraction.

## The three-AND wall

The proof bypasses the proposed classification in five variables.
Throughout this section a violation means $c>1/2$. Then $P<1/2$,
every nonstabilizer has mass below $1/2$, and any two labels of mass
at least $1/4$ commute.

### Four effective bits

The ceiling and the power-of-two cardinality reduce a putative violation
on at most 16 inputs to exactly 16 points. For a nonzero shift $a$
choose a linear functional taking value one at $a$. Its kernel selects
eight representatives. A supported sign test is constant on each pair.
Thus each supported coefficient is an integer multiple of $1/4$.
Two allowed frequencies in this row differ by a character changing
four signs on the transversal, so the coefficients differ by a
multiple of $1/2$. If a positive nonstabilizer mass were below $1/4$,
its coefficient would be $\pm1/4$. Every other supported coefficient
in that row would be an odd quarter-integer. A unit entry is impossible
by Parseval and magnitude $3/4$ violates the strict mass bound. At
most eight terms of square $1/16$ cannot sum to one. Every supported
nonstabilizer thus has mass at least $1/4$, contradicting the existence
of an anticommuting supported pair. This argument in [Small](../../../RhoFloor/Frontier/Track70Small.lean)
uses no truth-table enumeration.

Any function invariant along the common kernel of four linear forms
splits as a function on a complement of at most 16 points and a dummy
factor. A useful variant handles $AB$ when three controls fix $A$
and all derivatives of $B$ along their kernel are constant. Those
constants are linear in the shift on the kernel. Extending this
functional supplies the fourth control.

### Two algebraic shapes

Write $A=ab+e$ for one AND with affine inputs and arbitrary affine
output correction. Three controls, the slopes of $a,b,e$, fix it.
The first two make its derivative constant. The polar form of $A$
is the determinant of the first two controls.

Suppose $B$ is balanced and shifts $x,y$ fix $B$. If the polar form of
a quadratic $A$ pairs $x,y$ to one, set $L=\Delta_x A$. Then $y$
toggles $L$ while fixing $B$. The derivative of $AB$ at $x$ is $LB$.
Averaging in pairs gives $\mathbb E\chi(LB)=1/2$, and also
$\mathbb E\chi(LB+L)=1/2$. Exchanging $x,y$ gives a second row.
The slope of $L$ in the first row and zero frequency in the second
have area one. Hence, in a violation, the polar form of $A$ vanishes
on all shifts fixing $B$. For affine $B$, its nonconstant case is
balanced. Testing against one shift outside its kernel gives one
additional linear control forcing a constant $A$ derivative. The
compression variant now proves `controlled_wall` for **any** quadratic
times affine function. Constant $B$ is immediate.

For two one-AND factors, first rule out a shift toggling $A$ and
fixing $B$. It exposes $B$ as a derivative. The corrected-gate bias
lemma gives a heavy frequency in that row. Translating the test by
any $z$ preserves the magnitude and shifts the frequency by the polar
functional $B_B(z,-)$. If a shift $y$ fixing $A$ has a nonconstant
$B$ derivative, then $\Delta_y(AB)=A\Delta_y B$ has a heavy frequency
because the correlations with and without the balanced affine
$\Delta_y B$ sum to one. Commutation with all translates in the
first row forces $B_B(z,y)=0$ for every $z$, a contradiction. Thus
the three controls of $A$ and the compression variant suffice.

If $B$ is balanced, the determinant of the first two $A$ controls
vanishes on the kernel fixing $B$. One more coordinate therefore
forces both controls to vanish, and the excluded toggle case makes
$A$ fixed. If neither factor is balanced, neither can toggle, so the
first two controls of each suffice. This proves `product_wall`.
See [Witness](../../../RhoFloor/Frontier/Track70Witness.lean) and
[Wall](../../../RhoFloor/Frontier/Track70Wall.lean).

### From the actual circuit to these shapes

[Track 58](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean)
lists gates newest first. The empty wire space is the full affine
space. Each step adjoins the span of the product of two legal wires.
The output may be any element of the last space.

Over the binary field a wire in $W+\langle A\rangle$ is old or $A+u$.
Idempotence gives $(A+u)(A+v)=(A+u)(1+u+v)$. Thus a product has at
most one operand containing the newest gate. A copy of that gate in
the output correction is absorbed by toggling the opposite operand
and correcting by an old wire.

Let $A$ be the first gate. Two parallel products of wires above $A$
sum, modulo quadratics, to $A$ times an affine form. In the nested
case the last product has shape $(rs+u)v$ with all four wires above
$A$. If $v=A+b$, multiplication by $v$ allows replacing $A$ by $1+b$
throughout the other operand. Both factors then use one AND each.
If $v$ is affine, either $rs+u$ is quadratic or it equals
$(A+c)d+e$ with affine $c,d,e$. Multiplication by $v$ leaves
$(A+c)(dv)$ modulo quadratics. This proves the result for three gates,
and zero-product padding covers every smaller circuit. [Circuit](../../../RhoFloor/Frontier/Track70Circuit.lean)
carries this out directly on the legal wire spans.

[Sharp](../../../RhoFloor/Frontier/Track70Sharp.lean) gives the legal
two-gate circuit for the cubic monomial. A nonconstant second difference
rules out degree two. Its nonstabilizer coefficients are half-integers
of magnitude below one, so its peak is at most $1/2$. The wall gives
equality.

## Topology and Floquet

[Nerve](../../../RhoFloor/Frontier/Track70Nerve.lean) uses all nonempty
affine subsets. Ternary closure characterizes them over the binary field.
The flatness test is the vanishing third difference for each base and
three step endpoints in the subset. Simplices are families of such
flats with a common point. Affine changes transport the test and the
intersection. Quadratic additions have zero third difference. For
quadratics the full space is a cone point. Barycentric interpolation
to this vertex gives a continuous homotopy in the actual realization.

[Khovanov](../../../RhoFloor/Frontier/Track70Khovanov.lean) presents
the component vector space as vertex labels modulo the span of the
two endpoint generators of each monochromatic edge. Adding directions
enlarges the relation space, giving quotient merge maps. The differential
on representatives sums over erasures. Double erasures cancel in pairs.
A variable flipping the output gives no monochromatic edges in that
direction, so the corresponding merge is a linear isomorphism. Inserting
the coordinate on cochains that lack it, and assigning zero otherwise,
gives a degree-lowering homotopy with $dH+Hd=1$. The image of degree
$k$ cycles modulo boundaries is zero for every $k$.

For [Floquet](../../../RhoFloor/Frontier/Track70Floquet.lean) let $H$
denote the symmetric perfect binary pairing and $J$ the polar operator,
so $f(x+y)=f(x)+f(y)+f(0)+H(Jx,y)$. Set
$G(b)=\mathbb E_y\chi(f(y)+H(b,y))$. Then the normalized Walsh-operator
product has rational kernel $U(x,y)=\chi(f(x))G(x+y)$.
Inversion gives $U^TU=I$. If $J^2=I$, shifting by $Jb$ gives
$G(b)=G(0)\chi(f(Jb)+f(0))$. Parseval gives $NG(0)^2=1$.
Expanding the phase in the square yields $U^2=U^T$, hence $U^3=I$.

[Rigidity](../../../RhoFloor/Frontier/Track70Rigidity.lean) proves
necessity as well. If $U^3=sI$ for a nonzero rational $s$, then
$U^2=sU^T$. Remove the row sign of $U^2$ to get
$\sum_y G(x+y)\chi(f(y))G(z+y)=sG(x+z)\chi(f(x)+f(z))$.
Translating both arguments by $Jv$ multiplies the left side by
$\chi(H(x+z,v))$ and the right side by $\chi(H(J^2v,x+z))$.
Bentness makes every factor cancellable. Symmetry and nondegeneracy
force $J^2v=v$. The binary path on four vertices gives a concrete
counterexample to dropping the involution condition.
