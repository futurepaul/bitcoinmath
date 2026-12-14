# Track 67 · From wire traces to prescribed moments

The source of the paper proofs is **`cave-math/geometry/reverse/` at
`00150da`**, full revision `00150dadd180c18cb7885f4a8c9b44ddedaf9898`.
This guide follows the Lean theorems, including changes to the block
construction. References to the paper are relative to that read-only
directory. The [master theorem](../../../RhoFloor/Frontier/Track67.lean)
collects 31 statements. The [verification record](TRACK67_LEAN_STATUS.md)
includes the complete module inventory and replay commands.

## 1. Clean traces and the two ends

[Program](../../../RhoFloor/Frontier/Track67Program.lean) uses the binary
field and represents a wire by its truth function. A register is a family
of wires. Write \(A(x)\) for the span of the constant one and the register
rows. An AND program starts at a space \(S\) and adds a product of two
members of the current space at each step. All outputs may read the whole
final space. The product of spaces means the span of pointwise products.

[Circuit](../../../RhoFloor/Frontier/Track67Circuit.lean) gives a typed
syntax for a simultaneous execution. A `Gate` names its physical wire
indices and certifies the target differs from every control. Toffoli's
two controls differ too. A `Path` records the input and output register,
the exact debit and a space W. Its only constructors are the empty trace,
one gate with the specified target update and unchanged nontarget wires,
and sequential composition. The span index on composition is the sum of
the two spaces. These indices cannot be freely chosen. A
`CleanToffoliCircuit` starts at \((X,0)\), and `computes` requires equality
of the entire result to \((F(X),0)\).

For an update \(x_i\gets x_i+a\), the toggle is recovered by adding the
old and new target rows. Thus W is exactly the span of \(1,X\) and the
Toffoli products. Every NOT or CNOT toggle is already available.
The controls are unchanged, so reversing the gates traverses the very
same space with the same debit. `Path.program` proves both endpoint
descriptions by applying `Program.append` in the corresponding direction.
`Path.restrict` specializes all evaluations together. In `borrowed_mixed`
choose the initial scratch parameter for which all auxiliary wires are
zero. Restoration gives the same final setting.

[Flags](../../../RhoFloor/Frontier/Track67Flags.lean) proves the following
stronger way to handle a short or redundant trace. For either starting
space \(S\), `Program.flag` produces an available prefix space of dimension
\(\min(\dim S+j,\dim W)\) using at most \(j\) products. Dependent additions
leave the space unchanged. At an independent addition, `Program.compact`
can recover the previous space with exactly its rank increase in gates.
The affine spaces at both ends have dimension \(N+1\) by surjectivity.

If every common signal with budgets \(j,k\) is constant, the two prefix
spaces intersect in dimension at most one. Their sum lies in W. With
\(D=\dim W\), this gives

\[
 \min(N+1+j,D)+\min(N+1+k,D)\le D+1.
\]

Since \(D\ge N+1\) and \(N>0\), a saturated minimum equal to D is
impossible. Consequently \(D\ge N+1+(N+j+k)\), and each Toffoli increases
D by at most one. The specialization \(j=k=N-5\) gives `symmetric_bound`.
This is the conditional implication in `asymptotic.md`. The small-support
enumeration and the random threshold are not asserted in Lean.

## 2. Degree, support and the exterior detector

[Degree](../../../RhoFloor/Frontier/Track67Degree.lean) identifies
\(A(v)^d\) as the linear span of square-free products on v of degree at
most d. The product of zero factors gives constants. Since every binary
signal satisfies \(p^2=p\), the positive powers of \(S+\langle p\rangle\)
are contained in \(S^m+S^{m-1}\langle p\rangle\) at exponent m when
\(1\in S\). If p is a product of two members of S the result is contained
in \(S^{m+1}\). Iteration gives `Program.power` and the \(j+1\) degree bound.

A monomial missing an input coordinate sums to zero by pairing each
point with the point differing in that coordinate. For an X test of
degree at most r and a forward prefix of length \(j=N-r-2\), all products
have degree below N. Hence the parity pairing with the forward prefix
vanishes. If it detects every nonconstant signal of cost at most k in Y,
the two-prefix theorem applies. `moment_bound` uses just degree r,
and [through_degree_bound](../../../RhoFloor/Frontier/Track67Leading.lean)
allows all nonconstant tests through degree r. Both give
\(D\ge N+1+(2N+k-r-2)\).

For a k-product program over Y, `Program.support` tracks a space U
of direct linear operand parts. At each gate write the two operands
as linear rows plus earlier contributions. Append at most those two
linear rows to U. The full space is contained in the sum of the input
linear space and a residual space with the degree bound over U.
In particular \(\dim U\le 2k\). For true degree \(d\ge2\), the free
linear readout drops out of the leading part. `restrict_degree` projects
the linear coordinates onto U. Transport this projection back along F,
which is bijective. Substitution fixes all polynomials in U and sends
degree-d polynomials to degree at most d over U. Thus `leading_form`
gives a nonzero vector of degree-d square-free coefficients in a basis
of U modulo lower degree. Degree one needs only one form.

[Moore](../../../RhoFloor/Frontier/Track67Moore.lean) embeds the binary
coefficient vector in the field of degree \(B=2^{\lceil\log_2 N\rceil}\).
For a binary linear form with image u use the column
\((u,u^2,\ldots,u^{2^{2k-1}})\). On b independent forms, \(b\le2k\),
a dependence of the first b rows yields an additive polynomial of
degree at most \(2^b-1\) vanishing on \(2^b\) points. The root bound
forces the polynomial and its distinct coefficients to vanish.
Column independence follows for the square restriction and hence the
whole matrix.

[Exterior](../../../RhoFloor/Frontier/Track67Exterior.lean) uses Mathlib's
exterior powers. For each d, `Reads` requires a binary additive
measurement to kill lower monomials and give the exterior column on
degree d. Repetitions lower degree on the Boolean side and give zero in
the wedge. Permutation signs act trivially in characteristic two.
`Reads.forms` extends from coordinate monomials to arbitrary linear
factors. Independent images give independent wedges on all d-subsets
of a basis of U. Therefore zero measurement forces the degree-d
coefficients to vanish. `Reads.drop` iterates down to a single affine
form in `exterior_detect`. The determinant expression for each coordinate
is proved in [minor_formula](../../../RhoFloor/Frontier/Track67Decoder.lean).

## 3. The deterministic layout

The family uses rows \((R,j)\) where R ranges over all subsets of the
\(2k\) Moore rows and j selects one binary field coordinate. Assign a
different r-subset I to each row. Columns J range over all coordinate
sets of size at most \(k+1\). A bit is active exactly when
\(0<|J|=|R|\) and the j-th bit of the corresponding minor is one.
The measurement on row \((R,j)\) must have that value at matching
degree and zero at smaller degrees. Contributions at larger degrees
are immaterial.

[Tower](../../../RhoFloor/Frontier/Track67Tower.lean) gives recursive
field coordinates. Start with the binary field and seed 1. Given a seed
a outside the image of \(x^2+x\), adjoin z with \(z^2+z=a\). Use the pair
\((p,q)\) for \(p+qz\). The polynomial is irreducible by absence of a
root, and the two coordinates give a linear equivalence by dimension.
The next seed is \((0,a)\), since the second component of
\(x^2+x\) is \(q^2+q\). The multiplication formula in `join_mul` uses
only the preceding arithmetic and a. The isomorphisms to Mathlib's
finite fields are chosen classically. The pair arithmetic does not
depend on which representative root was used.

[Tags](../../../RhoFloor/Frontier/Track67Tags.lean) orders subsets by
their binary masks. It orders tuples by mixed-radix indices and assigns
rows by rank. For the outer code take \(m\) to be the least power of
two at least \(\lceil\log_2 N\rceil\). This rounding lets the tag code
use the same tower. Pack the label consisting of row, J and one of
three sides into b symbols. Evaluate the degree-bounded polynomial with
those coefficients at \(2b\) distinct field points. Distinct messages
differ at least at b positions by the polynomial root bound. Each
symbol is encoded with \(4m\) bits using greedy numeric order and
forbidden radius \(\lfloor m/2\rfloor\). The weighted binomial estimate

\[
 |\mathcal B(n,d)|a^n\le a^d(1+a)^n
\]

at \(a=4\) proves there are enough choices. The concatenated distance
exceeds \(2(k+1)\) because \(mb>4(k+1)\). Even after overwriting up to
\(k+1\) header positions, at most one label fits.

[Parameters](../../../RhoFloor/Frontier/Track67Parameters.lean) supplies
both layouts without asymptotic rounding assumptions.

* For \(N\ge65536\), set \(r=\lfloor N/512\rfloor\), \(k=4r\),
  \(b=\lfloor13k/m\rfloor+1\). Then \(128k\le N\le129k\) and
  \(\binom Nr\ge512^r=2^{9r}\ge B2^{2k}\).
  The weighted estimate with \(a=128\) and
  \(129^{129}\le4\cdot128^{129}\) gives at most \(2^{9k+7}\)
  columns. Multiplying by the row count and three sides fits in
  \(mb\) bits. With \(u\) the least power of two at least \(r+k+2\),
  the layout needs \(8mb+k+1+2u\le N\) positions. The logarithmic
  bound uses \(2048\lceil\log_2 N\rceil\le N\) throughout this range.
* For \(N\ge4097\), set \(r=2,k=5,b=10\).
  Then \(\binom N2\ge2048N\ge1024B\), and at most \(7N^6\) columns
  suffice. The same construction fits using
  \(256\lceil\log_2 N\rceil\le N\). This proves the fixed-parameter
  result of `flags.md` without its separate arbitrary-matrix synthesis.

## 4. A three-point variant of the paper's swaps

The Lean construction changes the eight-point implementation of
`uniform.md`. The proof uses full faces including their zero vectors,
two stored field symbols, and a constant third side. It needs no separate
padding register w. Here is the exact cancellation argument.

For a key \((R,j,J)\), put \(p\in\mathbf F_2^I\) and
\(q\in\mathbf F_2^J\). Pack their pair injectively as one field element
v in degree u. For every nonzero z in this field construct three points
C, D and E. Each starts with its own protected tag and zeros elsewhere.
XOR p on I for C and q on J for D. E has no patch. Store z and zv
in the first available slots after the header skipping the side's patch
positions. These definitions are in
[Encoding](../../../RhoFloor/Frontier/Track67Encoding.lean).
A valid point has a unique tag. Reading the two symbols and dividing by
z recovers the packed pair. Re-encoding validates the entire point.
`Layout.disjoint` proves injectivity for every address.
[Decoder](../../../RhoFloor/Frontier/Track67Decoder.lean) proves
`decode_encode`, rejection outside the support, and `local_correct`
in both directions.

On active keys exchange D and E, then C and D. This sends
\(C\to D\to E\to C\). Inactive keys and all other points are fixed.
Each exchange consists of disjoint transpositions and is involutive.
Reversing the order gives the inverse. The cube of the permutation is
the identity, so its sign is one. See
[Swaps](../../../RhoFloor/Frontier/Track67Swaps.lean).

For tested monomials f and g take the moment change relative to identity.
For fixed key, p and q each coordinate of each point is affine in the
u bits of z. Its contribution to the change has degree at most
\(r+k+1<u\). The sum over nonzero z therefore equals the value at zero,
where both dummy symbols vanish. Now C depends only on p, D only on q
and E on neither. The change at zero is

\[
 f(C)(g(D)+g(C))+f(D)(g(E)+g(D))+f(E)(g(C)+g(E)).
\]

The active faces both have positive dimension. Every term missing p
or q cancels in the double sum. Only \(f(C)g(D)\) survives and factors
as the product of the two translated face sums. A missing variable gives
zero and the matching face gives one.
[Mixed](../../../RhoFloor/Frontier/Track67Mixed.lean) proves these
facts on arbitrary faces, including overlapping I and J.

For a degree-r X test, a surviving block must use exactly its assigned I.
Row injectivity forces that same row, so its active J has size
\(d=|R|\). On a Y test of degree at most d the second face sum can
survive only on that exact J. The identity contributes zero in the
whole tested window. Thus [triangular](../../../RhoFloor/Frontier/Track67Prescription.lean)
realizes every required entry without interference. Packing the bit
readings back into wedge coordinates proves `Layout.realizes`, hence
`Layout.detects`. Substitution into the two-end bound gives both
unconditional headlines.

## 5. Compression and cleanup

The scratch argument comes from `finite/README.md` and `README.md`.
At a split let P and Q be the two subtrace spans. They sum to W and
the intermediate affine wire span is contained in their intersection.
The proof in [Compression](../../../RhoFloor/Frontier/Track67Compression.lean)
passes the invariant
\(\dim A(x)+\dim A(y)+t\le\dim W+w+1\)
to both subtraces. Here w is the available register width, and x,y are
the current endpoints. The opposite subtrace can add at most its cost
in rank. This invariant bounds both endpoint ranks by \(w+1\) and
allows recursion through arbitrary sequential compositions.

[Wiring](../../../RhoFloor/Frontier/Track67Wiring.lean) proves equal
affine row spans permit free conversion. It pivots an independent row
into place, swaps by three CNOTs, and overwrites dependent rows by
affine toggles. [Simulation](../../../RhoFloor/Frontier/Track67Simulation.lean)
handles one nonlinear transition. Write the old and new spans as
\(R+\langle c\rangle\) and \(R+\langle c+ab\rangle\), with R the
nontarget span including one. If \(ab\in R\), free conversion suffices.
Otherwise at least one target is independent modulo R, so there is
room for R on the nontarget wires. The controls are independent modulo
constants and can be pivoted to distinct positions. Apply one physical
Toffoli and rewire to the desired endpoint. Finally take
\(w=N+t-L\). A numerical cost bound alone would not give this invariant.

[Cleanup](../../../RhoFloor/Frontier/Track67Cleanup.lean) proves the
existence of the two minima, including finite synthesis by point
indicators. From X compute the entire forward product space, then
uncompute with the joint span of X and Y retained. This costs at most
twice the forward multiplicative complexity. Run the analogous inverse
procedure backward to erase X and reach Y. Free endpoint rewiring restores
the standard register layout. Reading any clean trace in either direction
gives the other inequality. `bennett` and `cleanup_threshold` formalize
the two-sided relation and the \(8N-12\) observation.

## 6. Uniform evaluation and remaining scope

At the mathematical level `uniformPerm` and `uniformInverse` are explicit
permutations, including a local evaluation identity. Subset ranking can
use binomial counts in binary-mask order. Greedy inner scanning has
\(2^{4m}\) candidates, polynomial in N since \(m<2\lceil\log_2 N\rceil\).
For an algorithmic outer decoder, nearest inner decoding on a valid tag
gives at most \(4(k+1)/m\) incorrect symbols, below \(b/2\). A monic
locator of degree \(\lfloor b/2\rfloor\) and the numerator can be found
by the interpolation system of `uniform.md`. The root bound forces the
same message at every valid solution. Recheck the recovered label,
payload and point, then evaluate the specified minor and apply the two
swaps in the requested order.

Lean uses finite ranks and equivalences, a unique radius predicate for
the header and a mathematical inverse of the packing injection. It
does not extract the interpolation solver, optimized ranking routine,
or a bit-time bound. The lower bound uses no algorithmic hypothesis.
The asymptotic probability estimates, the separate exponential family,
and the nine-bit enumeration remain outside this formalization.
