# Proof guide for the Track 64 formalization

Every complex lower bound ends with Track 58's
`grassmannian_linearSubspace_border_dc_lb`. It uses the dimension of the largest
linear vanishing space through a smooth point. Each application supplies
continuity, homogeneity and an actual smooth zero. The ambient coordinates are
finite function spaces. In particular `borderDC` is the existing extended-natural
quantity for the form in question.

## Permanent and cubic forms

### T64.A1 and 64A-1

`Track64Perm` converts a matrix to the indexing convention of
`Matrix.permanent` by transposing the grid. Consequently the slice used in the
construction is a column in the original matrix convention. A zero slice gives a
kernel of dimension at least n² − n. Otherwise relabel the two indices
simultaneously and use Track 58's `rowScaling`. Its distinguished row belongs
to the kernel of the Laplace functional, and each other row has one independent
scale parameter. The range vanishes identically, contains the given point and
has dimension at least (n − 1) + (n − 1). Both arguments work over any field.

The smooth real minimum is an `IsLeast` statement. The witness and upper bound
come from Track 61's `alphaLin_real_permAn_eq`. At a smooth real zero the
differential kernel is proper. Differentiating the restriction to the constructed
space once and twice puts that space in the kernel and makes its Hessian
quadratic form vanish. Any tangent subspace on which every nonzero vector has
nonzero Hessian value intersects it trivially. The dimension formula gives
n² − 1 − (2n − 2), bounding both signs at once.

### T64.A3a

`Track64Cubics` uses the literal sum of products of coordinates indexed by
`Fin 3 × Fin k`. Scale the first entry of each triple by a nonzero Track 61
binary weight. These weights sum to zero and no proper nonempty subcollection
does. The all-ones point is now a smooth zero in normalized coordinates.

For a triple with weight w the polarized matrix has diagonal zero and off-diagonal
entries wz, wy, wx. Its determinant is 2w³xyz. Taking a pencil against the matrix
at one proves the three-factor characteristic polynomial. The block determinant
gives the product of all the coordinate factors. If a vanishing space through
one had half the ambient dimension, polarization and `lagrangian_closure`
would make it invariant under each normalized operator. The operators are
self-adjoint for the polarized form at one. Thus
`lagrangian_hessianAlgebra_charpoly_sq` makes each characteristic polynomial a
square.

Every pivot coordinate must have a second coordinate with the same restriction.
Otherwise simultaneous avoidance of finitely many hyperplanes would make
that pivot a simple root, as the polynomial derivative confirms. The pairs
exhaust the coordinates by dimension. Choose a pivot absent from one fixed
triple, possible because the dimension exceeds three. Subtract its pivot vector
from one. The surviving triples form a nonempty proper subset with zero weight
sum, a contradiction. Taking a pointed subspace first handles larger spaces.

### T64.A3b

`Track64Trace` proves the six-variable polynomial equals the trace of the cube of
the displayed symmetric matrix. For c³ = −9, multiplying x + yc + zc² by its
quadratic cofactor gives x³ − 9y³ + 81z³ + 27xyz. Lean computes the Stage 1
values 3055392, −236029032, 69934528000 and −42948542008 and checks all seven
nonvanishing conditions.

For the elimination, use the slice where the third diagonal coordinate vanishes.
At diag(1,2,c), the two remaining diagonal coordinates become (−4t,t) and the
quadratic equation becomes

    18t² + 3u² + (1+c)v² + (2+c)w² = 0.

If the original space had dimension at least three, choose a nonzero vector
in this slice with t = 0. The cubic forces uvw = 0. In each of the three
branches the other two entries are nonzero by the quadratic. Choose a second
nonzero slice vector with one of these entries zero. Polarization forces the
other to vanish too. Its remaining equations are 18t² + h z² = 0 and
−63t³ + 3l t z² = 0, with (h,l) equal to (3,−3), (1+c,−4) or (2+c,1).
Eliminating z² gives (−63h − 54l)t³ = 0. Each coefficient is nonzero, so this
vector would be zero. This slice simplifies the three final certificates.

## Power sums and hook forms

### T64.A2a and T64.A2b

`Track64Vandermonde` proves separability of Xᴺ + X + 1 by comparing the norms
in the two equations for a repeated root. For the smooth point it uses a
different seed, the N distinct roots of unity. The first d power sums vanish
by a geometric series. For a nonempty proper S, adjoin the sum of the d-th
powers indexed by S to these d functions. A linear dependence on the rows of
the derivative would give a polynomial of degree below d, with the coefficient
of degree d − 1 modified on S. Either S or its complement has at least d
entries. Vandermonde invertibility on the larger side and a nonzero coordinate
on the other side kill the dependence.

This surjectivity lets the proof vary the last output locally while fixing
the first d. The complex submersion theorem applies to the polynomial map.
Previously achieved inequalities, nonzero coordinates and distinctness are open
conditions. Finite induction over subsets therefore gives `free_point_exists`
without a genericity hypothesis.

`Track64Jets` indexes a positive-weight power-sum expression by its degree and
its coefficient a on the single power sum of that degree. Products have
coefficient zero. Along p + t(pu), the coefficient of tʲ in the k-th power sum
is binomial(k,j) times the weighted sum of uʲ with weights pᵢᵏ. The linear
coefficient proves smoothness for nonzero a. Impose the first d − 2 weighted
linear equations on u. In a product, a weight-one factor then vanishes on
the line. Otherwise both factors have order at least two, killing the cubic
coefficient. A vanishing line thus forces the weighted cube sum to vanish.
For p_d + c p₂^(d/2), one linear equation on p₂ makes the coupling term
divisible by tᵈ, isolating the coefficient of degree d − 1 for every c.

`Track64WeightedFermat` uses Track 61's mixed separation, quadratic base,
two-step dimension growth and catalecticant orthogonality with weights pᵢᵈ.
A normalized space V through one vanishing on the weighted k-th power sum
satisfies (k + 2) dim V ≤ 2N, with small dimensions handled directly.
Intersecting with m linear equations costs at most m dimensions. This gives
⌈kN/(k + 2)⌉ − m. The applications take (k,m) = (3,d − 2) and (d − 1,1).

`Track64Hooks` defines the elementary and complete homogeneous forms by the
Newton recurrences with signs −1 and +1. The hook uses the first-row expansion
of Jacobi–Trudi. Induction computes the one-part coefficients (−1)^(d−1)/d,
1/d and (−1)^k/d for the hook (d − k,1^k), k < d. Thus the hook factor
after multiplication by d is exactly the nonzero character (−1)^k.

## Boolean and reversible circuits

### T64.B1

`Track64Differences` uses `Track58.Circuit`, `Legal`, `wires`, the difference
operators and Reed–Muller spaces. In `Budget f d j`, either f vanishes or f
belongs to some degree i with i + j ≤ d. A negative remaining degree therefore
forces the zero function. The top annihilator consists of directions killing
the d-fold form. Alternation shows it has codimension at least d by successively
taking nonzero leading differences.

Replace the first AND q by a fresh input and lift every subsequent legal wire.
Substitution along the graph of q costs at most one degree. Saturation of the
original output forces saturation of the lifted output G and prevents the
vertical direction from lying in its annihilator. Project the lifted space
injectively and impose the two linear control equations. This gives an
invariant space of codimension at most d on which q is unchanged.

A difference on the graph is a lifted difference plus, if its fresh bit is
one, a translated vertical difference. Vertical differences are independent
of the fresh bit, so all subsequent lifted directions act there without further
correction. Induction accounts for two degrees per direction. The resulting
space lies in the top annihilator, hence equals it by the codimension bounds.
Mixed coordinate differences at zero recover ANF coefficients. Restricting to
a translate gives degree at most ⌊d/2⌋.

The extra degree drop in T64.B1c uses a stronger induction invariant.
Call a function of cost j one whose m-fold annihilator differences have
budget j + 2m for all m. Translations preserve this condition. Ordinary
differences raise the cost by one and annihilator differences raise it by
two. The invariant `Represents` says that each annihilator difference of
the output is a sum of ordinary second differences of that output and terms
of cost at least three. It holds for affine functions because their
annihilator differences vanish.

To transport the invariant across the first gate, let T be the projected
annihilator of G and let D be the intersection of T with the kernels of
both linear control parts. The codimension bounds above force both cuts
to be independent on T. Thus every direction can be adjusted by a member
of T so that it fixes both controls. Each discarded difference costs two
degrees after graph substitution, even if its fresh bit differs from its
lift. The discrepancy is a translated vertical difference, and restriction
of that difference costs no extra degree. In a pair of ordinary differences
the adjustment therefore contributes only terms of cost at least three.
The adjusted pair commutes with restriction to the graph.

It remains to represent the vertical difference B itself. Take x,y in T
dual to the two control parts, with respective lifts (x,b),(y,c). Writing
F for the restriction of G to the graph gives the identity

    ΔₓF = (Δ_(x,b) G) ∘ graph(q) + P · B(· + x),    P = Δₓq + b.

Here P is affine, invariant along D, and ΔᵧP = 1. Apply Δᵧ. The first term
has cost at least three. The difference ΔᵧB has cost four since the lifted
y-difference costs two and the vertical difference costs another two after
restriction. Multiplication by P loses at most one. Translating B changes it
by a term of cost three. Thus ΔᵧΔₓF represents B up to cost three. This
establishes the invariant for the larger circuit.

Once a first difference has cost three in ordinary degree, commute it through
the representation of the next annihilator difference. The ordinary pair
saves two more degrees, and the error already satisfies the required weighted
bound. Iteration proves `saturated_one_extra_drop`, which needs the extra
drop in only one direction. In particular `saturated_zero_top_diff` gives
the full d − 2k − 1 bound, including vanishing when 2k = d.

`Track64Blade` applies the sharpening at equality and the general budget
above equality. Restriction to the second block contradicts the exact degree
of its full product, proved by parity.

### T64.B2, 64B-1 and T64.B4

`Track64Clean` represents a register up to reversible affine layers by the
span of its wire functions and one. `Run.gate` protects a bank containing
both controls, reserves a target z and replaces it by z + uv. Its history
is the sum of the endpoint spaces. This includes uv by subtraction, and
the updated target lies in the span of the old register and uv. Consequently
the total history is exactly the input space plus all control products.
A clean run connects the input and output spaces with scratch initialized
and returned to zero.

`Track64Registers` justifies this representation. Two physical states with
equal augmented spans read each other affinely. The resulting map on their
centered spans is invertible there and extends to an ambient linear equivalence.
A translation completes the free layer. If uv is already protected, the gate
leaves the span unchanged. Otherwise 1,u,v are independent, so extend them to
a bank basis and use distinct positions for u,v and the target. The unused
positions are zero. `Physical.run` and `Run.compile` give the two directions.

For a subrun between A and B with history H and t gates, dim H is at most
either endpoint dimension plus t. At a cut the middle register lies in both
histories. The dimension formula implies the bound on their intersection
in `clean_cut_rank`. The stronger invariant

    dim A + dim B + t ≤ w + 1 + dim H

passes to both subruns. At one gate it bounds the protected bank by w.
Thus `Run.resize` rebuilds the run at width w with the same gate count
and history. At clean endpoints take w = N + (t − L). Compiling to
`Physical` may drop redundant gates.

For Bennett's span bound, expand a legal forward circuit and the inverse
circuit pulled back along F. Starting from the opposite end in the opposite
order reaches the same augmented span. Reverse the second expansion.
Each distinct product contributes at most one dimension even when revisited.
The infima defining `spanCost` and `mc` range over these actual witnesses.

`Track64Moments` intersects the inverse output linear space with the span after
the first k ANDs. A nonzero intersection would violate the moment test by
parity of degree at most N − 1. The disjoint-space cost bound gives N + k.
A four-point set spans either an affine plane or an affine three-space.
The plane uses quotient coordinates. In the three-space case the simplex
indicator is 1 + x + (x + y)(x + z), followed by the remaining affine tests.
Taking an output plane and its four-point preimage yields a common signal
at budgets N − 3 and N − 2. Applying this to the inverse and using parity
again proves `flags_one_universal_cap`.

### N64.B1

`Track64Moore` works in a finite field K of dimension N over the binary field.
It writes a reverse product as Tr(ay)Tr(by) and subtracts the linear function
Tr(ab y²) before substituting y = x^(2ᴺ − 2). This cancels the diagonal terms
in the Frobenius expansion. Power sums over the nonzero field elements then
kill all first moments. Only the two matchings of pairs of distinct binary
exponents survive in the second moment. The resulting bilinear form is

    (u,v) ↦ Tr(au)Tr(bv) + Tr(av)Tr(bu).

The trace pairing is nondegenerate. Distinct nonzero a,b give independent
linear forms, so the map onto the two trace coordinates is surjective and
the map back into the dual is injective. The actual moment map has rank two.

## Finite checks

The independent script evaluates the DFT Hessian modulo 1000033. It projects
away the radial direction, constructs and verifies a hyperbolic basis, and
evaluates the cubic jet differential in 84 directions. Swapping one hyperbolic
pair changes spinor component. Rank 21 on each chart is a local result.
For the two quintics it differentiates sparse monomials and reduces each
derivative space over the rationals. The dimension lists alone cannot establish
the stronger comparison of every Koszul flattening.

For the finite permutations the script derives both truth tables from field
arithmetic, checks parity, and inverts the first-moment map by a dictionary.
A binary Möbius transform gives the complementary second moments after linear
correction. Reduced echelon bases enumerate all two-planes. Modulo affine
outputs, two parallel products give sums of two such quadratics. A dependent
second gate gives (d + δ)ab + dc. For each nonzero linear d, take a complement
modulo d for a,b,c. Changing a or b by d only changes terms absorbed by c
and affine outputs. Projecting the moment matrix modulo the seven-dimensional
space of dc finds every candidate with zero or decomposable second moment.
The script reconstructs the corrected truth table for each hit and directly
checks its double difference. These checks supply the finite predicates used
by the Stage 1 reverse-product criteria.
