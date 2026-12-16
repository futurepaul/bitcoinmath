# Proof draft · Seam 20A

The claim index is the ordered signature block in [BRIEF.md](BRIEF.md).
Each statement there is a direct conjunct of `RhoFloor.Track102.track102_master_capstone`.
The arguments use finite populations, including their multiplicities. The symbol
\(V\) denotes a finite-dimensional binary vector space. Write \(\chi(b)=(-1)^b\).
A flat is given by an anchor \(x\) and a linear subspace \(W\). All logarithms in
bit counts are base two. The logarithm in the tail inequality is natural.

The conditional statements separate the finite mathematics from uniform
construction and machine simulation. In particular the PCP compiler, the
asymptotic success estimate for the compressed bank, the short-seed preprint
bound and computational security are inputs. The elementary XOR generator
below uses no preprint hypothesis.

## 1. One-sided coverage

### 1.1. Padding and the verifier

Fix the compiler's constant \(K\) once. Use the specific schedule

\[
 N(m)=m+K\lceil\log_2(m+1)\rceil+K .
\]

This is the referee's P2 correction. The definition `pad` computes the ceiling
with `Nat.clog`. Repeated doubling from one up to the first power at least
\(m+1\) takes \(O(\log(m+1)+1)\) operations on \(O(\log(m+1)+1)\)-bit numbers,
hence polynomial time, including at length zero. The increasing first term
and the monotonicity of the ceiling give strict increase. `pad_schedule` proves
\(2^{N(m)}\le 2^m(4(m+1))^K\). If a bill times every fixed power of \(N\)
is eventually bounded by \(2^N\), use the power \(a+2K\) and \(4(m+1)\le m^2\)
for \(m\ge8\). Then the bill times \(m^a\) is eventually bounded by \(2^m\).
This last implication is `padded_clock`. Polynomial simulation costs must be
included, as must the work on malformed guesses.

Expand each edge into atoms indexed by the edge and its actual conditioned
seed. Multiply its signed weight by the atom probability. Repeated endpoints
remain separate. For \(W=\sum_i|a_i|>0\), choose atom \(i\) with weight
\(|a_i|/W\), then either endpoint with probability \(1/2\). The endpoint
distance in `endpoint` is the probability of disagreement under that law.
Each changed violation bit requires at least one changed endpoint. The triangle
inequality therefore gives

\[
 |S(C)-S(C')|\le 2W\,\Pr_D[C\ne C'] .
\]

Suppose \(W\le B\). A perfect filling has score zero, so distance strictly below
\(1/(16B)\) gives score strictly below \(1/8\). For two-sided estimation,
bit error \(1/(8B)\) or sign error \(1/(4B)\) costs at most \(1/8\) after
aggregation. The identity behind the factor two is \(s=1-2p\).
An estimate below \(1/4\) separates true completeness below \(1/8\) from
soundness at least \(1/2\). `noncoverage_distance` also gives the converse
lower bounds on score and endpoint distance for a rejected estimate.

For the one-sided interface use a supported guess with a sound upper bound
strictly below \(1/4\). If all sufficiently large YES lengths had such a guess,
existence of an accepting guess would eventually agree with \(H\), since
every word on a NO length costs at least \(1/2\). The compiler premise of
`one_sided` includes hardwiring the finitely many exceptions. It would put
\(H\) in the forbidden class, a contradiction. Thus infinitely many YES
lengths have no qualifying guess. This is per fixed verifier. A statement
about arbitrary circuits would still require an implication from containment
to successful guesses for this verifier. The Lean interface treats the unary
hierarchy and PCP construction of the report as hypotheses.

`contract_example` has one unit edge, scores zero and one, and endpoint
distance \(1/2\). `noncoverage_model` instantiates the logical contract with
even lengths, a two-element witness type and a deliberately restricted
support. Its abstract class of eventually false predicates and zero bill
test consistency of the quantifiers, without modeling a machine hierarchy.

## 2. Rigid encodings

* For \(C(y,t)=t g(y)\), the reference vanishes and the edge mean equals
  the mean of \(g\). Universal zero of \(C\) is equivalent to universal zero
  of \(g\). With \(h\) more matched bits the product count is \(s+1+h\).
  The cancellation \(tg+(1+t)g+g=0\) permits even a zero filling to contain
  a shared arbitrary computation.
* The public comparison \(P+g-2Pg\), using real zero-one values, is the
  disagreement bit. It vanishes exactly at equality. The individual term
  \(P\) can still carry the original counting problem.
* In the strict projected decoder, a separate bit tag detects address one
  by ANDing \(n\) signed address literals. Charge **\(n-1\) products** for
  this tag, for \(n>0\). Pad the \(p\) tags including this one to a binary
  tree with \(p\le p'<2p\) leaves. A mux is \(l+t(l+r)\), so a complete
  transcript implementation costs \(s+(n-1)+(p'-1)\). This is the P3-1
  clarification in `strict_decoder`. The original output tag alone costs
  \(s\). Routing and checker auxiliaries require their own accounting.

For degree at most \(D\), index multilinear coefficients by subsets of
\([r]\) of size at most \(D\), giving \(M(r,D)=\sum_{j\le D}\binom rj\).
A lossless injection from all \(2^m\)-bit messages into these coefficients
requires \(2^m\le M(r,D)\) by cardinality. The tilted binomial sum and
\(\cosh z\le e^{z^2/2}\) give
\(M(r,D)/2^r\le e^{-2t^2/r}\) when \(D+t\le r/2\) and \(t\ge0\).
Taking logarithms yields \(2t^2\le r(r-m)\log 2\). Consequently logarithmic
redundancy forces \(D\ge r/2-O(\sqrt{r\log r})\). The finite bound uses
an explicit square root in `logarithmic_redundancy`. At \(r=5\) the two
capacities for degrees one and two bracket \(2^4\), with equality for two.
The lossless quantifier over all messages matters here.

## 3. Directional obstruction

### 3.1. Quadratic lists and error

`Quad` asks for a bilinear polar form. `Degree` is the recursive
finite-difference degree, starting with constants. `Star r f` excludes
every affine agreement of an entire derivative \(D_v f\), \(v\ne0\),
on a flat of dimension at least \(r\). The direction need not lie in that
flat. For the list argument work in the intrinsic coordinates of a \(d\)-flat.

For \(f=g+T(Q)\) and \(k<d\) two inputs collide under the \(k\)-bit map \(Q\).
Let them be \(x,x+v\). The equation \(Q(x+u+v)=Q(x+u)\) is the kernel
condition on the linear part of the derivative at \(x\). Its solution space
contains \(v\) and has dimension at least \(d-k\). The table cancels on its
translate, leaving \(D_v g\), an affine function. `quadratic_lookup` gives
both the equation defining the entire flat and its dimension.

For an approximate lookup and \(k+r\le d\), every nonempty direction collision
flat contains an \(r\)-space. On each translate of that space the derivative
has a disagreement with the proposed affine derivative. Either endpoint can
be erroneous, and translation by \(v\) preserves the whole collision flat.
Counting ordered pairs first by direction and then by fibre, with \(M_y\)
the fibre size and \(e_y\) its error count, gives `weighted_collisions`

\[
  2\sum_y e_y(M_y-1)\ \ge\ 2^{-r}\sum_y M_y(M_y-1).
\]

Lean clears the positive denominator. Empty and singleton fibres contribute
zero. This weighting does not imply a uniform per-fibre error bound.

### 3.2. Gate lists and the lower price

A `Circuit` is a topologically ordered list of binary products, each operand
affine in inputs and preceding products, followed by an affine output.
`circuit_cuts` derives a cut after each prefix of length \(m\).
For \(b=s-m\) suffix gates keep the \(2b\) prefix-dependent operand terms
in \(T\), and a separate prefix-dependent output term \(c\). Equal \(T\)
values force identical suffix products by induction. Hence the residual
output factors through \(T\) even away from its image, by arbitrary extension.

If \(2b<n\), select a colliding pair before restricting anything. At each
prefix product, one operand or their sum is equal on the pair. Holding that
form fixed preserves both points, costs at most one dimension, and makes the
product affine because a Boolean square equals its base. At the end, every
coordinate of \(T\) is affine and invariant along the pair difference on
the remaining flat. The output derivative is constant there. Cutting at
\(\min(s,n-r)\) yields `circuit_lower`

\[
 s\ \ge\ n-r+\lceil n/2\rceil \qquad(0<n,\ r\le n).
\]

The three-bit product supplies a two-gate `Circuit` and satisfies
\((*)_3\). The lower price is attained in this finite instance. The proof
of the obstruction never needs a single list covering all pinning choices.

### 3.3–3.7. The compressed bank and the conditional limit

The finite algebra is divided among `Wedge`, `Growth`, `Bank`, `Fourier` and
`Readout`. Several generic lemmas adapt the finite arguments of Track 99.
They are included here with no dependency on an older project module.

1. For a subspace \(U\) of wedge rows with
   \(\dim U+\binom t2<t^2\), successive independent exceptional first
   factors would add at least \(t-j\) dimensions at stage \(j\). They
   therefore lie in a space of dimension below \(t\). Counting the two
   cases bounds the number of pairs mapping into \(U\) by \(2^{t+1}|V|\).
2. A code symbol represents an operand pair. A ball of radius \(w\) has at
   most \(\sum_{j\le w}\binom bj3^j\) words. `distance_union` charges each
   nonzero source and each bad image under the flat marginal hypothesis.
   The shift vector \((v,Z(x+v)-Z(x))\) is nonzero because \(v\ne0\).
3. For growth, disjoint leading factors have the required union pivot.
   Missing partners must be disjoint from the current pivot. They may overlap
   each other, as `overlapping_candidates` illustrates. Counting distinct
   unions with the stated multiplicity bounds gives `pivot_growth` and
   `selector_span`. The low-rank exception in a coset plus the other masks
   contributes at most \(2^{-2t}+2^{-t}\) in `deficient_failure`.
4. On an active operand, varying the other side changes the difference by
   the variation times the first shift. Restricting variations to the kernel
   of the \(r+1\) difference constraints loses at most \(r+1\) dimensions.
   If the resulting monotone rank stays below or equal to \(Tr\), all but
   at most \(Tr\) active trials must be failures.
5. Character orthogonality gives exact inversion. The bilinear character
   sum is controlled by rank. Two low-rank masks in one coset force a
   low-rank difference. `triple_union` bounds the resulting point mass by
   \(2^{t+1+2h(2t)-d}+(2/2^t)^s\) under its inversion, collision, and fibre
   count hypotheses. `all_flats` carries out the finite union bound over
   tables and flats, without an independence assumption across stages.

For counts \(p,b,g,t\) of initial products, compressed products, growth
products and final triples, `bank_bill` bounds \(p+b+g+2t\) by
\((3/2+6\lambda)n+2\) and records the degree budget. Choose
\(\lambda=\eta/10\) and absorb rounding for large \(n\). Stage 1 gives the
tighter logarithmic cutoff \(r_\eta(n)=\lceil C_\eta\log_2 n\rceil\) for
each fixed rational \(0<\eta<1/4\). Its coefficient \(C_\eta\) grows
without bound as \(\eta\to0^+\).

`sharp_infimum` fixes one schedule \(r=o(n)\) **before** quantifying over
all real \(\eta>0\). Take \(r(n)=\lceil\log_2^2 n\rceil\) for \(n\ge1\)
and \(r(0)=0\), or any common sublinear cutoff with \(r(n)/\log_2 n\to\infty\).
Given \(\eta>0\), choose a rational \(0<\delta<\min(\eta,1/4)\). Eventually
\(r(n)\ge r_\delta(n)\), with the starting length allowed to depend on
\(\delta\). If a derivative were affine on a flat of dimension at least
\(r(n)\), it would remain affine on an \(r_\delta(n)\)-dimensional subflat.
Thus Stage 1's survivors satisfy `Star` at the fixed cutoff by monotonicity,
and their \((3/2+\delta)n\) bill fits the requested \((3/2+\eta)n\) budget.

The sampler hypothesis requires eventual finite pools with the stated
circuit bill and fewer bad descriptions than total descriptions.
Every surviving description must satisfy the directional property. Selecting
a survivor gives the upper rate. The gate-list lower price excludes every
smaller rate. This is a conditional greatest-lower-bound theorem. Assembly
of the random sampler, uniformity of all its conditional masks, and the
asymptotic estimates needed to furnish those pools remain at the paper level.

### 3.8–3.9. Adaptive prefixes of bounded quadratic rank

A reachable path records all its answers. Select \(q'\le q\) answers \(P\)
whose quadratic parts form a basis modulo affine maps. Every answer is of
the form \(A z+M(Pz)+c\) in vector notation. Equal answers recover equal
\(P\) values because the chosen coordinates belong to the path.
`prefix_cell` turns that certificate into the exact anchored cell
\(S=\{y:y-x\in\ker A,\ P(y)=P(x)\}\).
`adaptive_tables` takes this per-path certificate, an arbitrary finite
cover, and a separate lookup and added quadratic at each leaf. The length
of the recorded path has no uniform bound in the theorem.

If the terminal list is injective on \(S\), its \(2^k\) entries suffice
to pay for the cell. Otherwise take a colliding pair \(x,x+v\) and write
\(d=\dim\ker A\). Imposing zero difference on both lists gives a flat
\(B'\) of dimension \(D\ge d-q'-k\). Its directions include \(v\).
All prefix coordinates are invariant under \(v\) there. In particular the
derivative agrees with the derivative of the added quadratic on \(B'\cap S\).

Suppose \(D\ge(q'+1)r\) and \(r>0\). Reserve \(v\) and work first in a
complement of its line. Extend a \(j\)-space where \(P\) has the anchor value.
Intersect a complement of that space with the kernel of the map sending a
candidate direction to its polar pairing against the old space. This loses
at most \(j+q'j\) dimensions. For \(j\le r-2\) there remain at least
\(D-1-(q'+1)j\ge2q'+1\) dimensions. The all-equations indicator is a product
of \(q'\) degree-two factors, hence has degree at most \(2q'\). Its sum in
the binary field vanishes by `cube_parity`, proved by splitting off a
coordinate and reducing the degree by a difference. Since zero is a solution,
there is another. Polar orthogonality makes the entire extended space a
solution. After \(r-1\) dimensions append \(v\) for free. The case \(r=1\)
uses just the reserved line.

This produces the forbidden flat, so `adaptive_collision` gives the strict
bound \(d<k+q'+(q'+1)r\). In both cases
\(|S|\le2^k2^{q+(q+1)r}\). Summing over the cover gives a total charge

\[
 \sum_i 2^{k_i}\ \ge\ 2^n/2^{q+(q+1)r}.
\]

Using a real quotient preserves the bound for negative exponents. It charges
each terminal table separately, including a one-entry table for \(k=0\).
`nonlinear_extension` reaches \(D=(1+1)3\) with a genuine quadratic
on six bits. In `adaptive_model` the prefix \(ab\) partitions the three-bit
product into cells of sizes six and two, with outputs zero and the last bit.

## 4. Two products and five live bits

Take \(f=t+d(ab+c)\). Compute \(ab\) and then \(d(ab+c)\).
The three quadratic indices \(t,d,ab+c\) suffice. To exclude two indices,
let \(g\) be any quadratic vanishing on \(f=e\). When \(d=0,t=e\) it
vanishes identically. The \(d\)-difference at this slice is affine and
vanishes on \(c=ab\). The four graph points affinely span the three-bit
space, so \(g\) vanishes at \(d=1,t=e\) for all \(a,b,c\). Now use the
\(t\)-difference at \(d=1\) and the spanning graph \(c=ab+1\) to get
the other \(t\)-slice. This proves the full factorization

\[
 g(a,b,c,d,t)=(1+d)\,g(a,b,c,0,t).
\]

A two-bit truth table is affine or has a colour with singleton preimage.
An affine combination would itself be quadratic. In the singleton case
both indices are constant on that colour of \(f\), hence constant on all
of \(d=1\) by the factorization after subtracting those constants. Varying
\(t\) contradicts this. `five_no_two` quantifies over all quadratic inputs
and arbitrary two-bit tables. This refutation concerns the exact global
lookup model without a free added quadratic.

## 5. Estimating signed means

### 5.1. Pointwise lifting and the elementary generator

Average the approximating polynomials before replacing the input law and
again afterwards. Pointwise error at most \(\xi\) under the approximation
coins costs at most \(\xi\) on each side. A bit fooling error \(\epsilon\)
therefore becomes \(\epsilon+2\xi\). Uniform-input Hamming error alone
would give no control on the generator side.

For a vector of violations \(Q\), use \(\prod_{i=1}^j(1+a_i(Q))\) with
independent uniform binary linear forms. On the zero vector this is exact.
On each nonzero vector it is one with probability \(2^{-j}\) by character
orthogonality and the product law. If every parity has degree at most \(d\),
the degree is at most \(jd\). Across \(S\) systems a union bound gives
\(S2^{-j}\), even if masks are reused between systems. `xor_systems`
combines degree, error and lifting for the original XOR evaluator.

For a self-contained sign estimator take \(a,b\) uniform in a binary field
of order \(2^\ell\) and a nonzero binary linear functional \(L\).
Output \(L(ba^i)\) at coordinate \(0\le i<n\). Every nontrivial parity
has a nonzero polynomial \(p\) of degree below \(n\). Averaging in \(b\)
gives zero unless \(p(a)=0\). Root counting gives bias \(\beta\le n/2^\ell\).

Let \(X\) be one such sample and \(Y\) independent with degree-\((D-1)\)
sign error \(e\). For a degree-\(D\) phase sign \(g\), set
\(\mu=\mathbb E_U g\) and \(\nu=\mathbb E_{Y,X}g(Y+X)\).
The square of the smoothed mean uses two independent draws of \(X\).
Their translated product has phase a first difference. Replace \(Y\) by
uniform in this product and apply Parseval to get
\(\nu^2\le e+\mu^2+\beta^2\). Replacing the second draw instead by a
uniform draw gives \(|\mu\nu-\mu^2|\le e\). Consequently
\((\nu-\mu)^2\le\beta^2+3e\). The induction in `xor_recursion` writes
\(\beta=t^{2^{D-1}}\) with \(0\le t\le1\). The preceding step uses \(t^2\),
so \(D\) independent draws give error at most \(4t\). The base case is
the character bound for affine phases.

For error \(\tau\), choose \(n/2^\ell\le(\tau/4)^{2^{D-1}}\).
Enumerating the \(2D\) field elements in the seed costs an exponent of
order \(D(\log n+2^D\log(4/\tau))\), including field construction at
\(2^{O(\ell)}\) cost. For inverse-polynomial precision and
\(D\le a\log_2 n\) with fixed \(a<1\), this is bounded by
\(C(\log n)^2 n^a=o(n)\), as in `subexponential`. The report's
\(a=0.08\) fits. The argument needs the small leading coefficient.
Lean works with the field, its cardinality and \(L\) as parameters.

For the quasipolynomial transfer, Theorem 4.3 of arXiv:2609.28839 is a
separate input identified in the frozen report. `quasipoly_transfer`
takes its degree fooling and seed bounds in finite form. With both seed
population and evaluation cost at most \(2^{L^a}\), the cost is at most
\(2^{2L^a}\) and the sign error is at most twice the bit error. Uniform
implementation and the advertised seed length are required for this use.

### 5.2. Full degree and slicing

Use affine labels \(c\) and \(h\) free coordinates. Each label supplies
its own list of zero systems. The simultaneous equations \(x_i+1=0\)
represent the product of all input bits. That product has odd weight,
so the parity lemma proves degree at least the full width. Pair the two
endpoint lists for a difference. At most \(2S\) systems occur, and
\(16S\le\tau2^j\) suffices when the generator uses bit error \(\tau/2\).
Intersect the edge distribution with each slice, skip empty intersections
and weight by their actual masses. `convex_error` keeps the maximum error
without a factor for the number of slices.

The paper's width and degree conditions bound description and evaluation
cost per slice by \(2^{o(h)}\). `slice_cost` charges each of \(2^{N-h}\)
labels. `slice_saving` proves the full polynomial slack for the total
\(2^{N-h+o(h)}\) from the explicit growth and overhead hypotheses. These
parameters must include parsing, sorting partner labels and all estimates.

### 5.3. Nonlinear charts

In the nonempty slice let the condition \(Hy=a\) have rank \(b\), hence
cardinality \(|V|/2^b\). Supply the two bijections and the checked identity
\(\Phi_{c+\delta_c}(\tau(z))=\Phi_c(z)+\delta_y\) for every \(z\).
Change variables by \(\Phi_c\) and cancel the second inverse. `chart_mean`
then gives the exact conditional sign mean

\[
 2^b\mathbb E_z\left[\mathbf1_{H\Phi_c(z)=a}
 (-1)^{P_c(z)+P_{c+\delta_c}(\tau(z))}\right].
\]

The indicator stays inside the expectation. The difference of the two
joint bit probabilities needs accuracy \(1/(2^b16B)\) each for a final
\(1/(8B)\) tolerance. The triangular shear \((u,v,w)\mapsto(u,v,w+uv)\)
is its own inverse. For a shift \((a,b,c)\), adjust the third input by
\(c+ub+va+ab\). `shear_model` checks this for all shifts. The general
formula accepts a proved bijection and translation, with no implicit
algorithm for validating a purported chart description.

### 5.4. Shortcut tests

For \(n=2m\) the product of \(m\) disjoint two-bit bent signs has every
unnormalized Walsh magnitude \(2^m\), hence normalized magnitude \(2^{-m}\).
Condition on the positive sign using \((1+s)/2\). `bent_failure` proves
bias \(1/(2^m+1)\) at each nonzero character and phase mean exactly one.
For any empirical distribution with distinct support size \(K\),
Cauchy–Schwarz on the support and Parseval yield
\(|V|\le K(1+(|V|-1)\beta^2)\). Repeated samples are allowed.

The third difference of the three-bit product is the determinant of the
three directions. Averaging its sign gives \(11/32\). Tensorization proves
the eighth power of the \(U^3\) norm is \((11/32)^m\). For the modular
phase \(i^{|y|}\), every one-bit transform factor has squared magnitude
two before normalization. The product has squared magnitude \(2^m\).
Finally `simultaneous` bounds the probability of a miss over an entire
finite test set by its cardinality times the individual tail bound. When
that product is below one, a common sample exists. Efficient deterministic
selection is a separate issue.

## 6. What the cryptographic constants measure

### 6.1. Fixed-key hashing

All products are charged after fixing the key. For distinct inputs
\(x_1,\ldots,x_q\) each nonzero difference vanishes under \(\ell\)
independent uniform rows with probability \(2^{-\ell}\). The union bound in
`hash_collision` is \(\binom q2 2^{-\ell}\). For the adaptive hybrid,
first condition on the ideal random-function transcript, independent of the
hash. Only distinct queries need be listed. Up to a hash collision the new
ideal answers can be coupled one by one. That security hybrid belongs to the
reduction premise of `prf_infimum`.

For a mask \(b\) outside the row span, some \(v\in\ker A\) has \(b(v)=1\).
Otherwise \(b\) descends to the image and extends to a row combination.
Translation by \(v\) cancels the two signs of \(F_K(Ax)+b(x)\) exactly.
`balance_model` uses two inputs and the two coordinate projections.

A core costing \(O(\ell^a)\) with \(\ell=\lfloor n^{1/(2a)}\rfloor\) costs
\(o(n)\), with polynomial overhead in the change of security parameter.
Under the hash reduction, the greatest lower bound of eventual secure rates
is zero. At exactly zero products the output is affine. On four distinct
parallelogram points its parity is always zero, versus eight of sixteen
equally likely random answer patterns. `affine_four` proves both facts.

### 6.2. Stretch and the dense-linear variant

For \(n\) inputs, \(n+\Delta\) outputs and \(s\) product wires, subtract
the constant output offset and view the remainder as a linear map on the
\(n+s\) transcript coordinates. Deficient rank yields a nonzero deterministic
output relation by `deficient_image`. Otherwise the map is onto and
`transcript_image` identifies the target fibre with a kernel translate of
exact size \(2^{s-\Delta}\). Testing the product equations on these candidates
is exact image membership. The image has uniform mass at most \(2^{-\Delta}\).
A polynomial-size nonuniform distinguisher can include the implementation.
Thus security against this enumeration requires superpolynomial enumeration
size. `enumeration_margin` converts precisely that hypothesis to an eventual
margin above every constant multiple of the logarithm. `transcript_model`
realizes a two-element fibre.

For \(P_5=x_i+x_j+x_k+x_lx_m\), choose a representative for each distinct
unordered nonlinear pair, ordering its two endpoints. The polar evaluation
at their unit vectors is the corresponding standard basis vector, since
all affine terms vanish. Every polar value must lie in the image of the
linear map from product coordinates to outputs, so \(d\) distinct pairs
require at least \(d\) products. One per pair achieves this and repeated
pairs reuse them. `p5_exact` works with arbitrary linear output terms.
`pair_model` checks two pairs on five coordinates.

**Referee P3-2.** For simultaneous equality with a target, use the polynomial-time
degree-two zero-system additive CAPP argument of **Track 88 / 15B §1A**.
Each character of the residual vector is a quadratic sign. Its uniform sum
is exact by eliminating pairs, using
\(\sum_{u,v}(-1)^{uv+uL+vM+D}=2(-1)^{LM+D}\), then handling the affine
remainder by orthogonality. Average over a polynomial-size small-bias list
of masks at inverse-polynomial precision. `dense_mq` proves the additive
error bound for this bridge. The quadratic elimination implementation and
time analysis belong to the cited method.

For \(\Delta=\lceil\alpha n\rceil\), the full-rank condition forces slope
at least \(\alpha\). Assuming a secure public \(P_5\) family with at least
\(\ell^{1+\beta}\) outputs for fixed \(\beta>0\), use
\(\ell=\lceil((\alpha+2)n)^{1/(1+\beta)}\rceil\).
Retain \(\ell+\Delta\) outputs and append independent unused seed bits.
The bill is at most \(\ell+\Delta\). `prg_infimum` takes the stretch,
sublinearity, rounding, enumeration lower bound and security-preserving
reduction as explicit premises. It proves the conditional rate infimum
\(\alpha\), including one for doubling.

For the AIK variant let \(m>0\) be divisible by four. Use \(m\) disjoint
eightfold ANDs for the noise \(E(y)\), and output \((Mx+E(y),Ay)\) with
a dense linear \(A\) of width \(31m/4\). The schedule uses \(7m\) products
on \(17m/2\) inputs for \(35m/4\) outputs. Its ratio is \(14/17\).
The noise rate is \(1/256\). The exponential-moment tail at weight \(m/128\)
is bounded by \(2\exp(-m(1/256)^2/2)\). Conditioned on a typical pattern
of weight \(w\), each non-active block has 255 choices and each active block
has one. The integer inequality \(2^{79m}< (255^{m-w})^{10}\) verifies
the entropy bound without rounding \(7.9\) to an integer.

On each such conditional population assume the distinct-pair collision
bound of a uniform linear map. `hash_l2` bounds expected squared Euclidean
error by the reciprocal population size. Cauchy–Schwarz then gives

\[
 \mathbb E_A\,\mathrm{TV}\ \le\
 \tfrac12\,2^{(31/4-7.9)m/2}.
\]

Average over patterns with unit loss on the tail and fix one matrix by
`fix_matrix`. This is nonuniform. Security of the noisy codeword and the
reduction from the joint distribution remain hypotheses. No optimality
claim is made for that schedule.

### 6.3. Implementation costs

A free LowMC layer with \(b\) disjoint boxes has three distinct pairs per
box. Charging that schedule for \(r\) rounds gives \(3br\). For binary
MiMC with odd \(n>1\), cubing permutes the field because \(3\) is coprime
to \(2^n-1\). Its polar evaluated at \((u,tu)\), for \(t\ne0,1\), ranges
over the field as \(u\) varies. The product-coordinate image bound gives at
least \(n\) products for this one free-state layer. For six balanced Feistel
layers costing \(h\) each, the charge is \(6h=3(2h)\). The recurrence for
quadratic substitution gives degree at most \(2^6\) starting from degree
one. The schedule checks concern the stated implementations.

### 6.4. Robust adaptive additive CAPP

Let the state contain the full transcript and reduction randomness. Pad
queries to one finite sample domain as necessary. For a test whose range
has diameter at most one, centre by its mean and symmetrize with an
independent draw. The cosh bound gives a moment generating function at
most \(\exp(t^2/2)\). Tensor the moments for \(m\) draws, use the two
exponential tails and obtain failure probability at most
\(2\exp(-m\epsilon^2/2)\).

The recursion `risk` stops on the first inaccurate answer. Otherwise it
updates the state with the empirical mean and samples a fresh batch.
Induction on \(q\) bounds failure by \(2q\exp(-m\epsilon^2/2)\), even
for adaptive states. `barrier` also checks the scaling from the centred
sum to the empirical mean. `polynomial_simulation` uses \(1+x\le e^x\)
to give the convenient sufficient condition \(8q<g m\epsilon^2\)
for risk below \(g/2\). Set \(g\) to half the intended advantage, making
each of the two experiments lose less than a quarter of the advantage.
`simulation_gap` retains more than half.

This applies to reductions correct for every sequence of accurate replies.
At inverse-polynomial tolerance and advantage with polynomially many
explicit polynomial-time queries, the sample budget and randomized
simulation are polynomial. Ordinary randomized polynomial security therefore
already rules out such a robust reduction. The argument leaves open
reductions sensitive to deterministic uniform construction, different
resource scales or stronger oracle guarantees.

## Evidence and scope

[TRACK102_LEAN_STATUS.md](TRACK102_LEAN_STATUS.md) records compiler output,
the two audit paths, the independent script, and mutation tests. The Lean
results use finite algebra, explicit quantitative implications and eventual
bounds. The Python replays test small instances independently. Neither
source claims an unrestricted deterministic influence estimator for all
\(3N\)-product circuits, an unconditional cryptographic construction, or a
complexity-class separation.
