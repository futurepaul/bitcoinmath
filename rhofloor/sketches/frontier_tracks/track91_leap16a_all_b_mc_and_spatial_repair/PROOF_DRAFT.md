# Track 91 · Proofs of the return fare bounds

This note uses the finite models in the Lean statements. The final two sections give all source theorem signatures, including every implicit type, instance, and hypothesis. The umbrella is the conjunction of the first group in order. Its expanded signature and the commands for that group are in [BRIEF.md](BRIEF.md). The frozen argument and the independent checks have different roles. The proof below follows the constructions checked in Lean.

## Boolean signals on many blocks

Take a finite set of active indices s in a finite type ι. The i-th input is a binary word indexed by Iᵢ and its output is a word indexed by Oᵢ. Input index types are finite for dimension and program bounds. Several algebraic identities need fewer hypotheses, as recorded below. Keep the entire dependent product of the input word types as a common domain even after a deletion. An inactive index contributes no generator. This represents deletion by a change of allowed inputs without relabelling the remaining blocks.

Signals form the vector space of functions to the two-element field with pointwise operations. Given local subspaces Vᵢ, form their lifted sum with the constants. Taking Vᵢ to be the affine signals gives A. Taking Vᵢ to be the entire signal space gives J. Thus J contains every sum of separate functions. Equivalently, in squarefree algebraic normal form every nonconstant monomial of such a sum lives on a single block. The Lean definition uses the sum of spaces.

A program starts with A. Each of t products of two available signals adjoins that product to the span. W is the resulting cumulative space. Output satisfaction means that each prescribed output coordinate of each active block belongs to W on the entire input domain. Affine combinations are free. Track 67's program cost and compression lemmas give

    d(W) = dim W − dim A ≤ t

and a program producing W with exactly d(W) products. This permits arbitrary dependent gates, intermediate sharing, and later cancellation. The image of W under the quotient by J has dimension μ. Rank-nullity gives μ + dim(W ∩ J) = dim W. The dimension formula for sums then gives μ + dim J = dim(W + J). In particular μ = 0 exactly when W ⊆ J.

### Separable prefixes

Let Eᵢ clear block i and let Rᵢ insert a word in block i with all other blocks zero. These substitutions act by precomposition on signals. Clearing a block maps a bank onto its surviving bank. Restriction to a present block maps the bank onto Vᵢ when Vᵢ contains constants. For f in J the rectangle identity is

    f(x with i set to v) + f(Eᵢx) = f(Rᵢv) + f(0).

Both sides agree on each lifted generator and on constants. In particular every f in J splits into a function of the other blocks and a normalized function of i.

Suppose f, g belong to a current space P containing 1 and f, g, fg belong to J. Let l and r denote the normalized changes on the chosen side and on its complement. Expanding the three rectangle identities gives

    l(f)(v) r(g)(x) = l(g)(v) r(f)(x).

If there is a nonzero pair on each side, both pairs and every further nonzero pair belong to the same one-dimensional line over the bits. For the three possible nonzero directions, either f is constant, g is constant, or g is f plus a constant. A unary function of an available bit is affine in that bit, so fg already belongs to P. Hence a new product has both operands on the same side of every cut. Taking a block where one operand changes forces both operands to be local there. The proportional case only asserts affine dependence on an available signal, which may itself be nonlinear in the original inputs.

Induction on a separable program prefix now shows that clearing i preserves membership in its current space P. At a dependent gate the space stays the same. A new gate clears to a constant or stays unchanged. The rectangle identity gives membership also for the lifted restriction to i. Consequently P is the sum of the erased prefix and the lifted local restriction. Restricting the erased prefix to i gives exactly the constants. Modulo that common constant line the sum is direct. Both summands are independently achievable by precomposition.

For a subspace U of W and linear map D, the two rank-nullity equations imply

    dim(DW) + dim U ≤ dim(DU) + dim W.

Use D equal to restriction to i and U the erased prefix. Local compression and exact single-copy cost c give at least c extra dimensions on i. The affine dimension lost is at most dim(vars Iᵢ)−1, since the lifted local affine space and the surviving bank share 1. Subtracting input dimensions therefore charges at least c. Induction on s gives d(W) ≥ |s|c if μ = 0.

### Nonlinear substitution and the historical bound

Assume μ ≠ 0. Extract the first product q=fg outside J with prefix P ⊆ J. The first factor cannot be constant. Varying coordinates one at a time gives i in s and a word v with f(Rᵢv)+f(0)=1. There must be another block. On a singleton active set both factors would be local and their product would belong to J.

Write u(x)=f(Eᵢx). Substitute u(x)·v for the discarded word, so the two fixed words are zero and v. Let T denote the resulting precomposition. It is linear **on signals**, preserves products, and kills f and hence q by the rectangle identity. Any discarded local function becomes a unary function of u. The erased prefix R contains u, so TA ⊆ R and TJ ⊆ J′. Every signal in R belongs to P and T fixes R. Replay the entire surviving prefix first and then chain the substituted program from TA. The retained extra prefix does not enlarge TW because R ⊆ TW. For a prefix of length j this gives a j+t gate replay, with unchanged remaining outputs. The bound concerns the dimension of its image and does not require the replay length to decrease.

For mixed dimension apply the displayed rank inequality with U=(W ∩ J)+span(q). Its image lies in TW ∩ J′. The extra dimension of q vanishes. The two historical rank identities imply μ(TW)+1 ≤ μ(W).

For the non-affine charge put V equal to local affine signals plus the span of the discarded output coordinates. Its dimension is dim(vars Iᵢ)+ρᵢ, where ρᵢ is output rank modulo affine signals. Put U=R+liftᵢ(V). This space lies in W ∩ J. Restriction to i takes R to constants and U onto V. Thus dim U ≥ dim R + dim V−1. The larger space U+span(q) has dimension dim U+1 and maps inside R. Apply the rank inequality and subtract the affine input loss to get

    d(W) ≥ d(TW) + ρᵢ + 1.

This dimension argument accounts for u even when u is nonlinear. Projecting u away as if it were an affine input could lose a dimension.

Suppose every active map has the same exact single-copy AND cost c and output rank at least r modulo affine functions. In the no-mixing case take l=0. Otherwise delete one block, recurse on the erased active set, and add one to l. Each such step loses at least one mixed dimension and leaves at least one block. With b=|s| the result is

    t ≥ d(W) ≥ (b−l)c + l(r+1),     0 ≤ l ≤ min(μ,b−1).

Natural subtraction is truncated, so the empty case has l=0 as well. If t<bc, then r+1<c and bc−t ≤ μ(c−r−1). This integer form is equivalent to the ceiling lower bound on μ. Taking r=ρ gives the claimed bound for copies. The price c belongs to the AND program model. Neither a clean reversible lower bound relative to a different single-copy price nor a bound from peak mixing alone follows from this argument.

### Unequal blocks and exact prices

Now assume instead that every active map has strictly positive output rank rᵢ modulo the space of products of affine signals. This product space includes the affine signals. A nonempty solution cannot stay affine, since local restriction would make each residue zero. Extract the first non-affine product q. Both factors are affine, so q is quadratic. Pick a varying block of the first factor. Within that block the normalized restriction is linear. Decomposing a varying word into single-bit vectors shows that some coordinate k has nonzero coefficient. Set every other bit of the discarded block to zero and k to the erased factor u. Here u is affine in the surviving inputs. This kills q, and every output of that block becomes affine because it is a unary function of u. The substituted input space lies in A′, and precomposition, enlarged by A′, computes TW in t steps.

Take U=W ∩ T⁻¹(A′). It contains A+span(q) and every discarded output. Restriction to i followed by the quotient modulo quadratics kills A+span(q), while its image on U contains all rᵢ residue directions. Hence dim U ≥ dim A + 1 + rᵢ. The rank inequality for T gives d(W) ≥ d(TW)+1+rᵢ. Induction yields the sum of rᵢ+1 over all active indices. No assumption about separability of the earlier nonlinear history enters this proof.

Precompose a Track 84 copies program with the ordinary flattening of the block grid. This maps its starting affine bank onto A and gives the required outputs. For r>0, rank at least r and cost at most r+1, the sum bound and Track 84 concatenation coincide for every natural b. For inversion use its four face detectors and five-gate program. For inverse χ₅ use the five rotated row detectors and the six-gate odd-ring construction. For H₃ use the cycle witness with one erased predecessor at each of the three positions and the four-gate two-pass upper bound. Track 84 also supplies the section law, preserved by taking copies. The resulting exact prices are 5b, 6b and 4b. No cubic-degree assumption about H₃ or freedom to choose joint preimages is used.

### Cyclic clean borrowing

Take b=n+2 lanes. Each has unchanged bits x₀,x₁, a bit z and a target t. The next lane supplies u,v from its two unchanged bits. Compute a=x₀x₁ on zero scratch. Form a+u and z+v, toggle t by their product, undo both sums, toggle by av, form z+v again, toggle by u(z+v), undo the sum, and clear a. The three target changes total az. The trace records the flag for each charged Toffoli and the three mutable wire values after each of the eleven gates. Counting flags and their complements gives 5b and 6b.

Write m₀=av and m₁=zu. The second intermediate target equals m₁ modulo J. The two intermediate targets sum to m₀. Independence of these 2b monomials modulo J follows from mixed rectangles. For m₀ set the local word to (1,1,0,0) and the next to (0,1,0,0). For m₁ use (0,0,1,0) and (1,0,0,0). Every single-block restriction of each monomial is zero and the two-block evaluation singles out the desired coefficient. The probes also distinguish opposite edges for b=2.

At each step scratch and z are sums of separate functions. All inactive lane wires can be any subspace of J, in particular the already toggled or still original lanes. The live span adjoins the three mutable wires to this subspace. At most the current target contributes one direction, and at zero-based step 6 the second intermediate target contributes exactly one. The supremum of the live spans contains all intermediate targets and is bounded by their span plus J. Thus the peak is one and the history is 2b. These are counts for this clean schedule, with no optimality assertion for it.

## Spatial repairs in characteristic two

Use the quadratic algebra on the bits with relation ω²=ω+1 from Track 52. Its four elements form a field. The field product of (a,b) and (c,d) has coordinates ac+bd and ac+(a+b)(c+d). For trit vectors let the phase be ω raised to e times the dot product. The exponent e is nonzero whenever inversion or sampling is invoked. Additivity of exponents factors a phase by coordinates. The three-term sum of paired opposite phases is one when the two trits coincide and zero otherwise. Distributing finite products over sums gives orthogonality on all coordinates and on the product of two half grids. In particular the opposite-sign transform is the inverse, with no scalar correction.

Write m=3ᵏ and N=m². Each site holds two bits. Encoding and unpacking are inverse. L is encoding followed by the positive-sign two-dimensional transform. On a given plane write R,C for row and column sums. Define H(a,b) as L of the plane-wise outer product R(a)C(b). Factoring the two sums gives precisely the sum over t of ωᵗ times the row and column half transforms. This proves the equivalence to the planted computation. H is additive in both inputs, S(x)=H(x,x), and β(a,b)=H(a,b)+H(b,a). Polarization gives S(a+b)=S(a)+S(b)+β(a,b). On a unit bit S equals L.

The spatial correction in each plane is

    Eᵤᵥ = (∑_{w≠v} xᵤw) Cᵥ + xᵤᵥ (∑_{z≠u} xzᵥ) = RᵤCᵥ + xᵤᵥ.

The last equality uses binary idempotence. The transform of this expression cancels S and leaves Lx. For any active error bit either the first product is nonzero or the second is. Select active summands in its two factors. Their positions are distinct by the exclusion, and crossing the first row and second column recovers the error position. Thus the support is contained in the image of the ordered off-diagonal of the active bits. Its size is bounded by min(2N,r(r−1)) for bit weight at most r.

### Slot masks and obstruction

For any finite list of unit-bit positions, packed means the sum of those bits. Expand S by induction to obtain L plus the sum of β over all earlier/later slot pairs. For the first two entries a,b and remaining sum z, the call β(a+z,b+z) pays β(a,b+z)+β(b,z). The z,z term vanishes. Iterating on the tail removes every pair exactly once and uses ⌊length/2⌋ calls. Specializing produces the first-slot versus full-input repair through length two and the odd-slot versus tail repair through length three. The charged construction fixes the scanning order independently of the input. For a four-entry list the residual is exactly β of the second and fourth entries. On a 3 by 3 grid take the low-plane sites (0,0),(0,1),(0,2),(1,0) in that order. Their sum has weight four. The crossed atoms at the opposite corners differ, so invertibility witnesses the failure.

On r formal slots the off-diagonal operator sends a vector to itself plus its coordinate sum broadcast to every position. A kernel vector is constant. For even r only zero works, for odd r the whole constant line works. Its rank is therefore 2⌊r/2⌋, including r=0. Each mask pair contributes an operator landing in the span of its two columns. The entrywise matrix equality in `mask_optimal` consequently forces at least ⌊r/2⌋ pairs. In the explicit factorization, for i<j exactly pair ⌊i/2⌋ contributes. Symmetry and the zero diagonal give all entries. This is an optimality statement within the specified linear-mask representation.

Two distinct rows and two distinct columns give two diagonals with the same marginals. Both inputs have weight at most two and the first corner distinguishes them. L is injective. Therefore a correction that depends only on the two marginals cannot work on the bit ball of radius two, since S itself also depends only on those marginals.

### Binary gate accounting

`Build W n V` is a derivation appending binary XOR and AND gates to whole-domain wire functions in W. Previously computed wires remain available. Padding changes an upper bound only. The input pool exposes constants and the input coordinates. Parallel synthesis sums the individual budgets and function substitution replays a derivation from any pool supplying its substituted inputs. These rules preserve one circuit on every input.

A sum of d bits costs at most d−1 XORs with zero available. The 4m marginals cost at most 4m(m−1). Each of 4m half transforms has two direct bit sums of at most m terms and a third XOR for their sum. Multiplication by a fixed phase on a binary summand either keeps or zeros each component. The total projection budget is at most 12N. Each site then needs three ANDs and two XORs in each plane plus three recombination XORs, for 13N. The direct plant therefore costs at most 25N.

The scan follows a duplicate-free enumeration of positions. Under a hit it appends one active slot. The first flag is initially one and changes by its product with the current bit. The parity flag is initially one and changes by the current bit. Either scan, including the emitted masks, costs two gates per position. Deleting the first active slot uses the first mask and one further XOR per position. The repair through weight two uses the first scan, one fresh set of projections and the plant projections. Weight three uses both scans, the tail XORs and two fresh projection sets. Two H calls and two image additions cost 30N. Additional costs are respectively 4N+12N+30N and 10N+24N+30N. Including the direct plant yields 71N and 89N.

For arbitrary radius, computing both exclusions by XOR from existing marginals, multiplying twice and adding costs five gates per plane per site. Replay a solver on E and add its output to S using 2N more gates. A direct linear implementation witnesses that the unconditional minimum exists. Taking this minimum gives

    cond(p,W,r) ≤ p + 12N + uncond(k,min(2N,r(r−1))).

Here p and W satisfy the plant interface, which includes an actual program with that budget, its marginals, the half-transform triples and S. The correction is required to vanish on the intersection of the accepted ball and the unit ball. The proofs use injective bit encoding and S=L there. The interface measures extensions of an available pool. It does not recover syntax from a truth table.

## Fourier sampling, packing, and mixed bases

For a nonzero four-element-field vector on k trits suppose all Fourier samples through weight j vanish. At frequency zero the sum vanishes, requiring at least two support points. Choose a coordinate on which two such points differ. Multiplication by a fixed-value indicator in that coordinate is a sum over three phases by the one-trit identity. The transform of the resulting zero-extended slice is consequently a combination of three frequencies, each changing at most that coordinate. For j+1 vanishing levels, each of the two nonempty disjoint slices vanishes through j. Induction gives support at least 2^(j+1) for vanishing through j. The strict numerical inequality u < 2^(⌊log₂ u⌋+1) proves the sample theorem. In j+1 dimensions the product of the two-point differences is the indicator of the binary subcube, since the field has characteristic two. It has 2^(j+1) entries. The factored transform has a zero two-term sum at each zero trit, so all weights through j vanish.

For D left vertices and K right cells take eight labelled edges per left vertex. For a fixed l-set and fixed 4l-set on the right, exactly (4l)^(8l) K^(8D−8l) assignments trap those edges. With 4s ≤ K, every failure at sizes 1 through s can be covered by such a trap, enlarging the neighbor set if necessary. Summing over the two choices of sets gives `unionCost`. If that count is less than K^(8D), an expanding graph exists. Equivalently for positive K one may divide by the full count to obtain the probability bound. No asymptotic estimate on the binomial sum is needed for the finite theorem.

When a live set of size l has more than 4l neighbors, the sum of cell degrees is 8l. If every occupied cell had at least two edges this sum would be too large. Removing all vertices incident to a degree-one cell strictly reduces the live size until empty. Every subset stays within the expansion guarantee, so n iterations suffice whenever the original size is at most both s and n. Repeated edges count separately.

For a finite set of marked natural positions the rank is the number strictly before a position. If i is marked and i<j then rank increases by at least one and by at most j−i. In a common interval of width w this positive gap is below w. Hence the ranks are distinct modulo w. At w=2^(stage+1), agreement of lower rank bits forces different exit bits at that stage. The lemma works for any common interval, including the aligned intervals of the switching network.

For b supported on at most s symbols in the two-dimensional grid, put d=spec(−1,b). Each embedded bit plane is a fixed linear combination of d and its pointwise square. Squaring commutes with sums and reverses ternary phases. Each plane's transform is therefore supported in the same set U=supp(b)∪−supp(b). The row and column half transforms are axis restrictions. Any nonzero S(unpack d) has first and second coordinates in the corresponding projections of U. The product of their sizes is at most (2s)², improving the requested 8s² estimate.

Finally, two s-sparse spectra agreeing on a translate of frequencies of weight at most ⌊log₂(2s)⌋ are equal. Modulate their difference by the center phase, which preserves its support of size at most 2s. Its low-weight samples vanish, contradicting the sampling theorem unless the difference is zero. This holds for either nonzero sign. For x=a+dft(−1,b), use any 2s+1 pairwise disjoint such translates. Each view chooses a sparse spectrum consistent with its observed samples if one exists. A wrong answer certifies a hit on supp(a). Disjointness injects wrong views into that support, so at most s are wrong. The strict majority test accepts exactly b. The argument leaves corrupted views unrestricted and is an identifiability theorem. It makes no complexity claim for the choice operation or for finding the disjoint translates.

## Exact hypotheses and conclusions of all public components

These are the Lean types in the same order as the capstone. Together with their definitions they specify the scope of the proofs above, even for empty finite types and zero budgets.

```text
@RhoFloor.Track91.bank_le : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)}
  {V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))},
  1 ≤ W → (∀ i ∈ s, ∀ a ∈ V i, (RhoFloor.Track91.liftAt I i) a ∈ W) → RhoFloor.Track91.bank s V ≤ W
@RhoFloor.Track91.bank_mem : ∀ {ι : Type} {I : ι → Type} {s : Finset ι} {i : ι}
  {V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))},
  i ∈ s → ∀ {a : RhoFloor.Track84.SignalOn (I i)}, a ∈ V i → (RhoFloor.Track91.liftAt I i) a ∈ RhoFloor.Track91.bank s V
@RhoFloor.Track91.unitA : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}, 1 ≤ RhoFloor.Track91.A I s
@RhoFloor.Track91.separate : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}, RhoFloor.Track91.A I s ≤ RhoFloor.Track91.J I s
@RhoFloor.Track91.con : ∀ {X : Type} {U : RhoFloor.Track67.Space X},
  1 ≤ U → ∀ (c : RhoFloor.Track67.B), (fun x => c) ∈ U
@RhoFloor.Track91.unary : ∀ {X : Type} {U : RhoFloor.Track67.Space X} {a : RhoFloor.Track67.Word X},
  1 ≤ U → a ∈ U → ∀ (k : RhoFloor.Track67.B → RhoFloor.Track67.B), (fun x => k (a x)) ∈ U
@RhoFloor.Track91.project_bank : ∀ {ι : Type} {I : ι → Type} {s : Finset ι} {i : ι}
  {V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))} [inst : DecidableEq ι],
  i ∈ s →
    1 ≤ V i → Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i)) (RhoFloor.Track91.bank s V) = V i
@RhoFloor.Track91.clear_bank : ∀ {ι : Type} {I : ι → Type} [inst : DecidableEq ι] (s : Finset ι) (i : ι)
  (V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))),
  Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) (RhoFloor.Track91.bank s V) =
    RhoFloor.Track91.bank (s.erase i) V
@RhoFloor.Track91.outside : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} {i : ι}
  {V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))} [inst : DecidableEq ι],
  f ∈ RhoFloor.Track91.bank s V →
    i ∉ s → ∀ (x : RhoFloor.Track91.Grid I) (v : RhoFloor.Track67.Word (I i)), f (Function.update x i v) = f x
@RhoFloor.Track91.rectangle : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι],
  f ∈ RhoFloor.Track91.J I s →
    ∀ (i : ι) (x : RhoFloor.Track91.Grid I) (v : RhoFloor.Track67.Word (I i)),
      f (Function.update x i v) + f (RhoFloor.Track91.clearAt I i x) = f (RhoFloor.Track91.injectAt I i v) + f 0
@RhoFloor.Track91.split_block : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι],
  f ∈ RhoFloor.Track91.J I s →
    ∀ (i : ι) (x : RhoFloor.Track91.Grid I),
      f x = f (RhoFloor.Track91.clearAt I i x) + (f (RhoFloor.Track91.injectAt I i (x i)) + f 0)
@RhoFloor.Track91.cut_gate : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {P : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {f g : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)}
  [inst : DecidableEq ι],
  1 ≤ P →
    f ∈ P →
      g ∈ P →
        f ∈ RhoFloor.Track91.J I s →
          g ∈ RhoFloor.Track91.J I s →
            f * g ∈ RhoFloor.Track91.J I s →
              f * g ∉ P →
                ∀ (i : ι),
                  ((∀ (x : RhoFloor.Track91.Grid I), f (RhoFloor.Track91.clearAt I i x) = f 0) ∧
                      ∀ (x : RhoFloor.Track91.Grid I), g (RhoFloor.Track91.clearAt I i x) = g 0) ∨
                    (∀ (x : RhoFloor.Track91.Grid I), f (RhoFloor.Track91.clearAt I i x) = f x) ∧
                      ∀ (x : RhoFloor.Track91.Grid I), g (RhoFloor.Track91.clearAt I i x) = g x
@RhoFloor.Track91.prefix_split : ∀ {ι : Type} {I : ι → Type} {s : Finset ι} {t : ℕ}
  {P : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι],
  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t P →
    P ≤ RhoFloor.Track91.J I s → ∀ (i : ι), Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P ≤ P
@RhoFloor.Track91.next_diff : ∀ {n : ℕ} (i : RhoFloor.Track91.Lane n), RhoFloor.Track91.nextLane i ≠ i
RhoFloor.Track91.borrow_identity : ∀ (a z u v : RhoFloor.Track67.B), (a + u) * (z + v) + a * v + u * (z + v) = a * z
RhoFloor.Track91.borrow_clean : ∀ (x y : RhoFloor.Track67.Cube 4),
  (RhoFloor.Track91.borrowTrace x y).getLast? = some (true, 0, x 2, x 3 + RhoFloor.Track91.scratch x * x 2) ∧
    (List.filter Prod.fst (RhoFloor.Track91.borrowTrace x y)).length = 5 ∧
      (List.filter (fun p => !p.1) (RhoFloor.Track91.borrowTrace x y)).length = 6 ∧
        List.map (fun p => p.2.2.2) (RhoFloor.Track91.borrowTrace x y) =
          [x 3, x 3, x 3, RhoFloor.Track91.middle x y false, RhoFloor.Track91.middle x y false,
            RhoFloor.Track91.middle x y false, RhoFloor.Track91.middle x y true, RhoFloor.Track91.middle x y true,
            x 3 + RhoFloor.Track91.scratch x * x 2, x 3 + RhoFloor.Track91.scratch x * x 2,
            x 3 + RhoFloor.Track91.scratch x * x 2]
RhoFloor.Track91.independent_borrow : ∀ (n : ℕ),
  LinearIndependent RhoFloor.Track67.B fun p =>
    (Submodule.mkQ (RhoFloor.Track91.baseWords n)) (RhoFloor.Track91.mixedMon p)
RhoFloor.Track91.borrowing_history : ∀ (n : ℕ),
  ∀ W ≤ RhoFloor.Track91.baseWords n,
    RhoFloor.Track91.mu Finset.univ (W ⊔ RhoFloor.Track67.lin RhoFloor.Track91.stock) = 2 * (n + 2)
RhoFloor.Track91.borrowing_peak : ∀ (n : ℕ),
  ∀ W ≤ RhoFloor.Track91.baseWords n,
    ∀ (i : RhoFloor.Track91.Lane n),
      (∀ (p : RhoFloor.Track91.Lane n × Bool),
          RhoFloor.Track91.mu Finset.univ (RhoFloor.Track67.plus W (RhoFloor.Track91.stock p)) ≤ 1) ∧
        RhoFloor.Track91.mu Finset.univ (RhoFloor.Track67.plus W (RhoFloor.Track91.stock (i, true))) = 1 ∧
          RhoFloor.Track91.mu Finset.univ (W ⊔ RhoFloor.Track67.lin RhoFloor.Track91.stock) = 2 * (n + 2) ∧
            1 < RhoFloor.Track91.mu Finset.univ (W ⊔ RhoFloor.Track67.lin RhoFloor.Track91.stock) ∧
              ∀ (x : RhoFloor.Track91.Registers n),
                ∑ j,
                      (List.filter Prod.fst
                          (RhoFloor.Track91.borrowTrace (x j) (x (RhoFloor.Track91.nextLane j)))).length =
                    5 * (n + 2) ∧
                  ∑ j,
                      (List.filter (fun p => !p.1)
                          (RhoFloor.Track91.borrowTrace (x j) (x (RhoFloor.Track91.nextLane j)))).length =
                    6 * (n + 2)
@RhoFloor.Track91.ordered_bits : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.packed (RhoFloor.Track91.ordered x) = x ∧
    (RhoFloor.Track91.ordered x).length = (RhoFloor.Track91.nz x).card
RhoFloor.Track91.scan_cost : ∀ (k : ℕ) (d : Bool) {W : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)},
  RhoFloor.Track91.Input k ⊆ W →
    ∃ V,
      RhoFloor.Track91.Build W (4 * (3 ^ k) ^ 2) V ∧
        RhoFloor.Track91.HasBits V fun x => RhoFloor.Track91.scanMask d (RhoFloor.Track91.ordered x)
@RhoFloor.Track91.charged_two : ∀ {k n : ℕ} {W : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)},
  RhoFloor.Track91.Plant k n W → RhoFloor.Track91.Corrects W 2 (46 * (3 ^ k) ^ 2)
@RhoFloor.Track91.charged_three : ∀ {k n : ℕ} {W : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)},
  RhoFloor.Track91.Plant k n W → RhoFloor.Track91.Corrects W 3 (64 * (3 ^ k) ^ 2)
RhoFloor.Track91.fixed_budgets : ∀ (k : ℕ),
  ∃ W p q r,
    RhoFloor.Track91.Plant k p W ∧
      RhoFloor.Track91.Corrects W 2 q ∧
        RhoFloor.Track91.Corrects W 3 r ∧ p + q ≤ 71 * (3 ^ k) ^ 2 ∧ p + r ≤ 89 * (3 ^ k) ^ 2
@RhoFloor.Track91.copy_program : ∀ {K L : Type} {F : RhoFloor.Track67.Word K → RhoFloor.Track67.Word L} {b t : ℕ},
  RhoFloor.Track84.Computes (RhoFloor.Track84.copies b F) t →
    ∃ W,
      RhoFloor.Track67.Program (RhoFloor.Track91.A (fun x => K) Finset.univ) t W ∧
        RhoFloor.Track91.Solves Finset.univ (fun x => F) W
@RhoFloor.Track91.copies_exact : ∀ {K L : Type} [Fintype K] {F : RhoFloor.Track67.Word K → RhoFloor.Track67.Word L}
  {r : ℕ} (b : ℕ),
  0 < r →
    r ≤ RhoFloor.Track84.cubicRank F →
      RhoFloor.Track84.Computes F (r + 1) → RhoFloor.Track84.Exact (RhoFloor.Track84.copies b F) ((r + 1) * b)
RhoFloor.Track91.inversion_copies : ∀ (b : ℕ),
  RhoFloor.Track84.Exact (RhoFloor.Track84.copies b RhoFloor.Track84.inv4) (5 * b)
RhoFloor.Track91.inverse_chi_copies : ∀ (b : ℕ),
  RhoFloor.Track84.Exact (RhoFloor.Track84.copies b ⇑(Equiv.symm (RhoFloor.Track84.chiPerm 2))) (6 * b)
RhoFloor.Track91.section_copies : ∀ (n : ℕ),
  RhoFloor.Track84.SectionOf (RhoFloor.Track84.copies n (RhoFloor.Track84.cyclic 3))
      (RhoFloor.Track84.copies n RhoFloor.Track84.H3) ∧
    RhoFloor.Track84.Exact (RhoFloor.Track84.copies n RhoFloor.Track84.H3) (4 * n)
@RhoFloor.Track91.plane_spectrum : ∀ {k : ℕ} (t : Bool) (d : RhoFloor.Track91.Image k) (f : RhoFloor.Track91.Site k),
  RhoFloor.Track91.spec 1 (RhoFloor.Track91.plane t d) f =
    (if t = true then 1 else RhoFloor.Frontier.Track52.f4Omega ^ 2) * RhoFloor.Track91.spec 1 d f +
      (if t = true then 1 else RhoFloor.Frontier.Track52.f4Omega) * RhoFloor.Track91.spec 1 d (-f) ^ 2
@RhoFloor.Track91.axes : ∀ {k : ℕ} (t : Bool) (d : RhoFloor.Track91.Image k) (f : RhoFloor.Frontier.Track52.V3 k),
  RhoFloor.Track91.halfFT (RhoFloor.Track91.rows (RhoFloor.Track91.unpack d) t) f =
      RhoFloor.Track91.spec 1 (RhoFloor.Track91.plane t d) (f, 0) ∧
    RhoFloor.Track91.halfFT (RhoFloor.Track91.cols (RhoFloor.Track91.unpack d) t) f =
      RhoFloor.Track91.spec 1 (RhoFloor.Track91.plane t d) (0, f)
@RhoFloor.Track91.spectral_sparsity : ∀ {k s : ℕ} (b : RhoFloor.Track91.Image k),
  (RhoFloor.Track91.nz b).card ≤ s →
    (RhoFloor.Track91.nz (RhoFloor.Track91.S (RhoFloor.Track91.unpack (RhoFloor.Track91.spec (-1) b)))).card ≤
        4 * s ^ 2 ∧
      (RhoFloor.Track91.nz (RhoFloor.Track91.S (RhoFloor.Track91.unpack (RhoFloor.Track91.spec (-1) b)))).card ≤
        8 * s ^ 2
@RhoFloor.Track91.translated_unique : ∀ {k s : ℕ} {e : ZMod 3},
  e ≠ 0 →
    ∀ (c : RhoFloor.Frontier.Track52.V3 k) {a b : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4},
      (RhoFloor.Track91.nz a).card ≤ s →
        (RhoFloor.Track91.nz b).card ≤ s →
          (∀ f ∈ RhoFloor.Track91.tests k s c, RhoFloor.Track91.dft e a f = RhoFloor.Track91.dft e b f) → a = b
@RhoFloor.Track91.majority : ∀ {k s : ℕ} (c : Fin (2 * s + 1) → RhoFloor.Frontier.Track52.V3 k),
  (∀ (i j : Fin (2 * s + 1)), i ≠ j → Disjoint (RhoFloor.Track91.tests k s (c i)) (RhoFloor.Track91.tests k s (c j))) →
    ∀ (a b : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4),
      (RhoFloor.Track91.nz a).card ≤ s →
        (RhoFloor.Track91.nz b).card ≤ s →
          ∀ (z : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4),
            s < RhoFloor.Track91.votes s c (a + RhoFloor.Track91.dft (-1) b) z ↔ z = b
RhoFloor.Track91.field_model : Fintype.card RhoFloor.Frontier.Track52.F4 = 4 ∧
  RhoFloor.Frontier.Track52.f4Omega ^ 2 + RhoFloor.Frontier.Track52.f4Omega + 1 = 0 ∧
    RhoFloor.Frontier.Track52.f4Omega ≠ 1 ∧
      ∀ (a b c d : ZMod 2),
        { re := a, im := b } * { re := c, im := d } = { re := a * c + b * d, im := a * c + (a + b) * (c + d) }
@RhoFloor.Track91.in_nz : ∀ {X Y : Type} [inst : Fintype X] [inst_1 : Zero Y] [inst_2 : DecidableEq Y] {a : X → Y}
  {x : X}, x ∈ RhoFloor.Track91.nz a ↔ a x ≠ 0
@RhoFloor.Track91.phase_add : ∀ {k : ℕ} (e : ZMod 3) (f g x : RhoFloor.Frontier.Track52.V3 k),
  RhoFloor.Track91.phase e (f + g) x = RhoFloor.Track91.phase e f x * RhoFloor.Track91.phase e g x
@RhoFloor.Track91.phase_symm : ∀ {k : ℕ} (e : ZMod 3) (f x : RhoFloor.Frontier.Track52.V3 k),
  RhoFloor.Track91.phase e f x = RhoFloor.Track91.phase e x f
@RhoFloor.Track91.phase_prod : ∀ {k : ℕ} (e : ZMod 3) (f x : RhoFloor.Frontier.Track52.V3 k),
  RhoFloor.Track91.phase e f x = ∏ i, RhoFloor.Frontier.Track52.f4OmegaPow (e * (f i * x i))
@RhoFloor.Track91.delta : ∀ {e : ZMod 3},
  e ≠ 0 →
    ∀ (x a : ZMod 3),
      ∑ t, RhoFloor.Frontier.Track52.f4OmegaPow (e * (t * x)) * RhoFloor.Frontier.Track52.f4OmegaPow (-(e * (t * a))) =
        if x = a then 1 else 0
@RhoFloor.Track91.orthogonality : ∀ {k : ℕ} {e : ZMod 3},
  e ≠ 0 →
    ∀ (f g : RhoFloor.Frontier.Track52.V3 k),
      ∑ x, RhoFloor.Track91.phase e f x * RhoFloor.Track91.phase (-e) x g = if f = g then 1 else 0
@RhoFloor.Track91.inversion : ∀ {k : ℕ} {e : ZMod 3},
  e ≠ 0 →
    ∀ (a : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4),
      RhoFloor.Track91.dft e (RhoFloor.Track91.dft (-e) a) = a
@RhoFloor.Track91.slice_dft : ∀ {k : ℕ} {e : ZMod 3},
  e ≠ 0 →
    ∀ (a : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4) (i : Fin k) (z : ZMod 3)
      (f : RhoFloor.Frontier.Track52.V3 k),
      RhoFloor.Track91.dft e (RhoFloor.Track91.part a i z) f =
        ∑ t, RhoFloor.Track91.dft e a (f + Pi.single i t) * RhoFloor.Frontier.Track52.f4OmegaPow (-(e * (t * z)))
@RhoFloor.Track91.vanishing_size : ∀ {k j : ℕ} {e : ZMod 3},
  e ≠ 0 →
    ∀ (a : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4),
      a ≠ 0 →
        (∀ (f : Fin k → ZMod 3), (RhoFloor.Track91.nz f).card ≤ j → RhoFloor.Track91.dft e a f = 0) →
          2 ^ (j + 1) ≤ (RhoFloor.Track91.nz a).card
@RhoFloor.Track91.low_weight_sample : ∀ {k : ℕ} {e : ZMod 3},
  e ≠ 0 →
    ∀ {u : ℕ} {a : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4},
      a ≠ 0 →
        (RhoFloor.Track91.nz a).card ≤ u →
          ∃ f, (RhoFloor.Track91.nz f).card ≤ Nat.log 2 u ∧ RhoFloor.Track91.dft e a f ≠ 0
RhoFloor.Track91.sampling_sharp : ∀ (j : ℕ) (e : ZMod 3),
  (RhoFloor.Track91.nz (RhoFloor.Track91.differences (j + 1))).card = 2 ^ (j + 1) ∧
    ∀ (f : Fin (j + 1) → ZMod 3),
      (RhoFloor.Track91.nz f).card ≤ j → RhoFloor.Track91.dft e (RhoFloor.Track91.differences (j + 1)) f = 0
@RhoFloor.Track91.Build.le : ∀ {X : Type} {n : ℕ} {W U : RhoFloor.Track91.Pool X}, RhoFloor.Track91.Build W n U → W ⊆ U
@RhoFloor.Track91.Build.thenAdd : ∀ {X : Type} {m n : ℕ} {W U V : RhoFloor.Track91.Pool X},
  RhoFloor.Track91.Build W n U → RhoFloor.Track91.Build U m V → RhoFloor.Track91.Build W (n + m) V
@RhoFloor.Track91.Build.union : ∀ {X : Type} {m n : ℕ} {W U V : RhoFloor.Track91.Pool X},
  RhoFloor.Track91.Build W n U → RhoFloor.Track91.Build W m V → RhoFloor.Track91.Build W (n + m) (U ∪ V)
@RhoFloor.Track91.Build.replayOn : ∀ {X Y : Type} {n : ℕ} {W V : RhoFloor.Track91.Pool X},
  RhoFloor.Track91.Build W n V →
    ∀ (e : Y → X) {A : RhoFloor.Track91.Pool Y},
      (∀ a ∈ W, a ∘ e ∈ A) → ∃ C, RhoFloor.Track91.Build A n C ∧ ∀ a ∈ V, a ∘ e ∈ C
@RhoFloor.Track91.batch_build : ∀ {X I : Type} {n : ℕ} {W : RhoFloor.Track91.Pool X} [inst : Fintype I]
  (Q : I → RhoFloor.Track91.Pool X → Prop),
  (∀ (i : I) (A B : RhoFloor.Track91.Pool X), A ⊆ B → Q i A → Q i B) →
    (∀ (i : I), ∃ V, RhoFloor.Track91.Build W n V ∧ Q i V) →
      ∃ V, RhoFloor.Track91.Build W (Fintype.card I * n) V ∧ ∀ (i : I), Q i V
@RhoFloor.Track91.xor_sum : ∀ {X I : Type} {W : RhoFloor.Track91.Pool X},
  0 ∈ W →
    ∀ (s : Finset I) (a : I → X → ZMod 2),
      (∀ (i : I), a i ∈ W) → ∃ V, RhoFloor.Track91.Build W (s.card - 1) V ∧ (fun x => ∑ i ∈ s, a i x) ∈ V
@RhoFloor.Track91.input_bits : ∀ {k : ℕ}, RhoFloor.Track91.HasBits (RhoFloor.Track91.Input k) id
RhoFloor.Track91.slots : ∀ (k : ℕ), Fintype.card (RhoFloor.Track91.Slot k) = 2 * (3 ^ k) ^ 2
@RhoFloor.Track91.add_image : ∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X} {a b : X → RhoFloor.Track91.Image k},
  RhoFloor.Track91.HasImage W a →
    RhoFloor.Track91.HasImage W b →
      ∃ V, RhoFloor.Track91.Build W (2 * (3 ^ k) ^ 2) V ∧ RhoFloor.Track91.HasImage V fun x => a x + b x
@RhoFloor.Track91.margins : ∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X} {a : X → RhoFloor.Track91.Bits k},
  RhoFloor.Track91.HasBits W a →
    0 ∈ W → ∃ V, RhoFloor.Track91.Build W (4 * 3 ^ k * (3 ^ k - 1)) V ∧ RhoFloor.Track91.HasMargins V a
@RhoFloor.Track91.project_all : ∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X} {a : X → RhoFloor.Track91.Bits k},
  RhoFloor.Track91.HasBits W a →
    0 ∈ W →
      ∃ V,
        RhoFloor.Track91.Build W (12 * (3 ^ k) ^ 2) V ∧ RhoFloor.Track91.HasMargins V a ∧ RhoFloor.Track91.HasProj V a
@RhoFloor.Track91.eliminate_mixed : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)},
  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
    RhoFloor.Track91.Solves s F W →
      RhoFloor.Track91.mu s W ≠ 0 →
        ∃ i ∈ s,
          (s.erase i).Nonempty ∧
            ∃ v u f g j P,
              RhoFloor.Track67.Program (RhoFloor.Track91.A I s) j P ∧
                P ≤ RhoFloor.Track91.J I s ∧
                  P ≤ W ∧
                    f ∈ P ∧
                      g ∈ P ∧
                        f * g ∈ W ∧
                          f * g ∉ RhoFloor.Track91.J I s ∧
                            u = (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) f ∧
                              have T := RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u);
                              (∀ (a b : ((a : ι) → RhoFloor.Track67.Word (I a)) → RhoFloor.Track67.B),
                                  T (a * b) = T a * T b) ∧
                                T (f * g) = 0 ∧
                                  Submodule.map T (RhoFloor.Track91.J I s) ≤ RhoFloor.Track91.J I (s.erase i) ∧
                                    RhoFloor.Track67.Program (RhoFloor.Track91.A I (s.erase i)) (j + t)
                                        (Submodule.map T W) ∧
                                      RhoFloor.Track91.Solves (s.erase i) F (Submodule.map T W) ∧
                                        RhoFloor.Track91.mu (s.erase i) (Submodule.map T W) + 1 ≤
                                            RhoFloor.Track91.mu s W ∧
                                          RhoFloor.Track91.debt (s.erase i) (Submodule.map T W) +
                                                RhoFloor.Track91.rho (F i) +
                                              1 ≤
                                            RhoFloor.Track91.debt s W
@RhoFloor.Track91.historical_bound : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [Fintype ι] [(i : ι) → Fintype (I i)]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)} {c r : ℕ},
  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
    RhoFloor.Track91.Solves s F W →
      (∀ i ∈ s, RhoFloor.Track84.Exact (F i) c) →
        (∀ i ∈ s, r ≤ RhoFloor.Track91.rho (F i)) →
          RhoFloor.Track91.debt s W ≤ t ∧
            ∃ l ≤ min (RhoFloor.Track91.mu s W) (s.card - 1), (s.card - l) * c + l * (r + 1) ≤ RhoFloor.Track91.debt s W
@RhoFloor.Track91.saving : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [Fintype ι] [(i : ι) → Fintype (I i)]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)} {c r : ℕ},
  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
    RhoFloor.Track91.Solves s F W →
      (∀ i ∈ s, RhoFloor.Track84.Exact (F i) c) →
        (∀ i ∈ s, r ≤ RhoFloor.Track91.rho (F i)) →
          t < s.card * c → r + 1 < c ∧ s.card * c - t ≤ RhoFloor.Track91.mu s W * (c - r - 1)
@RhoFloor.Track91.pack_active : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.packed (RhoFloor.Track91.active x) = x ∧
    (RhoFloor.Track91.active x).length = (RhoFloor.Track91.nz x).card
@RhoFloor.Track91.pack_cons : ∀ {k : ℕ} (p : RhoFloor.Track91.Slot k) (l : List (RhoFloor.Track91.Slot k)),
  RhoFloor.Track91.packed (p :: l) = RhoFloor.Track91.atom p + RhoFloor.Track91.packed l
@RhoFloor.Track91.beta_add : ∀ {k : ℕ} (a b c : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.beta a (b + c) = RhoFloor.Track91.beta a b + RhoFloor.Track91.beta a c
@RhoFloor.Track91.beta_swap : ∀ {k : ℕ} (a b : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.beta a b = RhoFloor.Track91.beta b a
@RhoFloor.Track91.beta_self : ∀ {k : ℕ} (a : RhoFloor.Track91.Bits k), RhoFloor.Track91.beta a a = 0
@RhoFloor.Track91.beta_zero : ∀ {k : ℕ} (a : RhoFloor.Track91.Bits k), RhoFloor.Track91.beta a 0 = 0
@RhoFloor.Track91.pair_step : ∀ {k : ℕ} (a : RhoFloor.Track91.Slot k) (l : List (RhoFloor.Track91.Slot k)),
  RhoFloor.Track91.pairs (a :: l) =
    RhoFloor.Track91.beta (RhoFloor.Track91.atom a) (RhoFloor.Track91.packed l) + RhoFloor.Track91.pairs l
@RhoFloor.Track91.cross_terms : ∀ {k : ℕ} (l : List (RhoFloor.Track91.Slot k)),
  RhoFloor.Track91.S (RhoFloor.Track91.packed l) =
    RhoFloor.Track91.L (RhoFloor.Track91.packed l) + RhoFloor.Track91.pairs l
@RhoFloor.Track91.mask_step : ∀ {k : ℕ} (a b z : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.beta (a + z) (b + z) = RhoFloor.Track91.beta a (b + z) + RhoFloor.Track91.beta b z
@RhoFloor.Track91.odd_repair : ∀ {k : ℕ} (l : List (RhoFloor.Track91.Slot k)),
  (RhoFloor.Track91.masks l).length = l.length / 2 ∧
    RhoFloor.Track91.S (RhoFloor.Track91.packed l) +
        (List.map (fun p => RhoFloor.Track91.beta p.1 p.2) (RhoFloor.Track91.masks l)).sum =
      RhoFloor.Track91.L (RhoFloor.Track91.packed l)
@RhoFloor.Track91.mask_two : ∀ {k : ℕ} (l : List (RhoFloor.Track91.Slot k)),
  l.length ≤ 2 →
    RhoFloor.Track91.S (RhoFloor.Track91.packed l) +
        RhoFloor.Track91.beta (RhoFloor.Track91.firstMask l) (RhoFloor.Track91.packed l) =
      RhoFloor.Track91.L (RhoFloor.Track91.packed l)
@RhoFloor.Track91.mask_three : ∀ {k : ℕ} (l : List (RhoFloor.Track91.Slot k)),
  l.length ≤ 3 →
    RhoFloor.Track91.S (RhoFloor.Track91.packed l) +
        RhoFloor.Track91.beta (RhoFloor.Track91.oddMask l) (RhoFloor.Track91.packed l.tail) =
      RhoFloor.Track91.L (RhoFloor.Track91.packed l)
@RhoFloor.Track91.ball_two : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k),
  (RhoFloor.Track91.nz x).card ≤ 2 →
    RhoFloor.Track91.S x + RhoFloor.Track91.beta (RhoFloor.Track91.firstMask (RhoFloor.Track91.active x)) x =
      RhoFloor.Track91.L x
@RhoFloor.Track91.ball_three : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k),
  (RhoFloor.Track91.nz x).card ≤ 3 →
    RhoFloor.Track91.S x +
        RhoFloor.Track91.beta (RhoFloor.Track91.oddMask (RhoFloor.Track91.active x))
          (RhoFloor.Track91.packed (RhoFloor.Track91.active x).tail) =
      RhoFloor.Track91.L x
RhoFloor.Track91.fourth_failure : (RhoFloor.Track91.nz (RhoFloor.Track91.packed RhoFloor.Track91.fourSlots)).card = 4 ∧
  RhoFloor.Track91.S (RhoFloor.Track91.packed RhoFloor.Track91.fourSlots) +
      RhoFloor.Track91.beta (RhoFloor.Track91.oddMask RhoFloor.Track91.fourSlots)
        (RhoFloor.Track91.packed RhoFloor.Track91.fourSlots.tail) ≠
    RhoFloor.Track91.L (RhoFloor.Track91.packed RhoFloor.Track91.fourSlots)
@RhoFloor.Track91.rectangle_collision : ∀ {k : ℕ} {u w v z : RhoFloor.Frontier.Track52.V3 k},
  u ≠ w →
    v ≠ z →
      have a := RhoFloor.Track91.atom (false, u, v) + RhoFloor.Track91.atom (false, w, z);
      have b := RhoFloor.Track91.atom (false, u, z) + RhoFloor.Track91.atom (false, w, v);
      (RhoFloor.Track91.nz a).card ≤ 2 ∧
        (RhoFloor.Track91.nz b).card ≤ 2 ∧
          RhoFloor.Track91.rows a = RhoFloor.Track91.rows b ∧
            RhoFloor.Track91.cols a = RhoFloor.Track91.cols b ∧ RhoFloor.Track91.L a ≠ RhoFloor.Track91.L b
@RhoFloor.Track91.no_marginal_repair : ∀ {k : ℕ} (u w v z : RhoFloor.Frontier.Track52.V3 k),
  u ≠ w →
    v ≠ z →
      ¬∃ D,
          ∀ (x : RhoFloor.Track91.Bits k),
            (RhoFloor.Track91.nz x).card ≤ 2 →
              RhoFloor.Track91.S x + D (RhoFloor.Track91.rows x) (RhoFloor.Track91.cols x) = RhoFloor.Track91.L x
@RhoFloor.Track91.peeling_union : ∀ {D K s : ℕ},
  4 * s ≤ K → (RhoFloor.Track91.badGraphs D K s).card ≤ RhoFloor.Track91.unionCost D K s
@RhoFloor.Track91.expander_exists : ∀ {D K s : ℕ},
  4 * s ≤ K → RhoFloor.Track91.unionCost D K s < K ^ (8 * D) → ∃ g, RhoFloor.Track91.Expands g s
@RhoFloor.Track91.unique_neighbor : ∀ {D K : ℕ} {g : RhoFloor.Track91.Graph D K} {a : Finset (Fin D)},
  4 * a.card < (RhoFloor.Track91.neighbors g a).card →
    ∃ p ∈ RhoFloor.Track91.edges a, RhoFloor.Track91.degree g a (g p) = 1
@RhoFloor.Track91.parallel_peeling : ∀ {D K s : ℕ} {g : RhoFloor.Track91.Graph D K},
  RhoFloor.Track91.Expands g s →
    ∀ (a : Finset (Fin D)), a.card ≤ s → ∀ (n : ℕ), a.card ≤ n → (RhoFloor.Track91.peel g)^[n] a = ∅
RhoFloor.Track91.consecutive : ∀ (a : Finset ℕ) {i j : ℕ},
  i ∈ a →
    i < j →
      RhoFloor.Track91.rankAt a i < RhoFloor.Track91.rankAt a j ∧
        RhoFloor.Track91.rankAt a j ≤ RhoFloor.Track91.rankAt a i + (j - i)
RhoFloor.Track91.aligned_distinct : ∀ (a : Finset ℕ) {i j lo w : ℕ},
  i ∈ a → i < j → lo ≤ i → j < lo + w → RhoFloor.Track91.rankAt a i % w ≠ RhoFloor.Track91.rankAt a j % w
RhoFloor.Track91.switch_safe : ∀ (a : Finset ℕ) {i j lo stage : ℕ},
  i ∈ a →
    i < j →
      lo ≤ i →
        j < lo + 2 ^ (stage + 1) →
          RhoFloor.Track91.rankAt a i % 2 ^ stage = RhoFloor.Track91.rankAt a j % 2 ^ stage →
            RhoFloor.Track91.rankAt a i / 2 ^ stage % 2 ≠ RhoFloor.Track91.rankAt a j / 2 ^ stage % 2
@RhoFloor.Track91.cross_cost : ∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X} {a b : X → RhoFloor.Track91.Bits k},
  RhoFloor.Track91.HasProj W a →
    RhoFloor.Track91.HasProj W b →
      ∃ V,
        RhoFloor.Track91.Build W (13 * (3 ^ k) ^ 2) V ∧
          RhoFloor.Track91.HasImage V fun x => RhoFloor.Track91.H (a x) (b x)
@RhoFloor.Track91.extend_proj : ∀ {X : Type} {k : ℕ} {W V : RhoFloor.Track91.Pool X} {a : X → RhoFloor.Track91.Bits k},
  W ⊆ V → RhoFloor.Track91.HasProj W a → RhoFloor.Track91.HasProj V a
RhoFloor.Track91.direct_plant : ∀ (k : ℕ), ∃ W, RhoFloor.Track91.Plant k (25 * (3 ^ k) ^ 2) W
@RhoFloor.Track91.error_cost : ∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X} {a : X → RhoFloor.Track91.Bits k},
  RhoFloor.Track91.HasBits W a →
    RhoFloor.Track91.HasMargins W a →
      ∃ V, RhoFloor.Track91.Build W (10 * (3 ^ k) ^ 2) V ∧ RhoFloor.Track91.HasBits V fun x => RhoFloor.Track91.E (a x)
@RhoFloor.Track91.finish_plant : ∀ {k m n : ℕ} {W V : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)}
  {d : RhoFloor.Track91.Bits k → RhoFloor.Track91.Image k} {r : ℕ},
  RhoFloor.Track91.HasImage W RhoFloor.Track91.S →
    RhoFloor.Track91.Build W n V →
      RhoFloor.Track91.HasImage V d →
        (∀ (x : RhoFloor.Track91.Slot k → ZMod 2),
            (RhoFloor.Track91.nz x).card ≤ r → RhoFloor.Track91.S x + d x = RhoFloor.Track91.L x) →
          n + 2 * (3 ^ k) ^ 2 ≤ m → RhoFloor.Track91.Corrects W r m
@RhoFloor.Track91.conditional_repair : ∀ {k m n : ℕ} {W : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)} {r : ℕ},
  RhoFloor.Track91.Plant k n W →
    RhoFloor.Track91.Solver k (min (2 * (3 ^ k) ^ 2) (r * (r - 1))) m →
      RhoFloor.Track91.Corrects W r (12 * (3 ^ k) ^ 2 + m)
@RhoFloor.Track91.cross_finish : ∀ {k m n : ℕ} {W V : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)} {r : ℕ}
  {a b : RhoFloor.Track91.Bits k → RhoFloor.Track91.Bits k},
  RhoFloor.Track91.HasImage W RhoFloor.Track91.S →
    RhoFloor.Track91.Build W n V →
      RhoFloor.Track91.HasProj V a →
        RhoFloor.Track91.HasProj V b →
          (∀ (x : RhoFloor.Track91.Slot k → ZMod 2),
              (RhoFloor.Track91.nz x).card ≤ r →
                RhoFloor.Track91.S x + RhoFloor.Track91.beta (a x) (b x) = RhoFloor.Track91.L x) →
            n + 30 * (3 ^ k) ^ 2 ≤ m → RhoFloor.Track91.Corrects W r m
RhoFloor.Track91.solver_min : ∀ (k r : ℕ), RhoFloor.Track91.Solver k r (RhoFloor.Track91.uncond k r)
@RhoFloor.Track91.return_fare : ∀ {k p : ℕ} {W : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)},
  RhoFloor.Track91.Plant k p W →
    ∀ (r : ℕ),
      RhoFloor.Track91.cond p W r ≤
        p + 12 * (3 ^ k) ^ 2 + RhoFloor.Track91.uncond k (min (2 * (3 ^ k) ^ 2) (r * (r - 1)))
@RhoFloor.Track91.split_rank : ∀ {X Y : Type} [Fintype X] [inst : AddCommGroup Y] [inst_1 : Module RhoFloor.Track67.B Y]
  (D : RhoFloor.Track67.Word X →ₗ[RhoFloor.Track67.B] Y) (U : RhoFloor.Track67.Space X),
  Module.finrank RhoFloor.Track67.B ↥(Submodule.map D U) + RhoFloor.Track67.dim (U ⊓ D.ker) = RhoFloor.Track67.dim U
@RhoFloor.Track91.balance : ∀ {X Y : Type} [Fintype X] [inst : AddCommGroup Y] [inst_1 : Module RhoFloor.Track67.B Y]
  (D : RhoFloor.Track67.Word X →ₗ[RhoFloor.Track67.B] Y) {U V : RhoFloor.Track67.Space X},
  U ≤ V →
    Module.finrank RhoFloor.Track67.B ↥(Submodule.map D V) + RhoFloor.Track67.dim U ≤
      Module.finrank RhoFloor.Track67.B ↥(Submodule.map D U) + RhoFloor.Track67.dim V
@RhoFloor.Track91.historical_rank : ∀ {ι : Type} {I : ι → Type} [Fintype ι] [(i : ι) → Fintype (I i)] (s : Finset ι)
  (W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)),
  RhoFloor.Track91.mu s W + RhoFloor.Track67.dim (W ⊓ RhoFloor.Track91.J I s) = RhoFloor.Track67.dim W ∧
    RhoFloor.Track91.mu s W + RhoFloor.Track67.dim (RhoFloor.Track91.J I s) =
      RhoFloor.Track67.dim (W ⊔ RhoFloor.Track91.J I s)
@RhoFloor.Track91.unmixed_iff : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [Fintype ι] [(i : ι) → Fintype (I i)],
  RhoFloor.Track91.mu s W = 0 ↔ W ≤ RhoFloor.Track91.J I s
@RhoFloor.Track91.input_loss : ∀ {ι : Type} {I : ι → Type} [inst : DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)]
  (s : Finset ι) (i : ι),
  RhoFloor.Track67.dim (RhoFloor.Track91.A I s) + 1 ≤
    RhoFloor.Track67.dim (RhoFloor.Track91.A I (s.erase i)) + RhoFloor.Track67.dim (RhoFloor.Track84.vars (I i))
@RhoFloor.Track91.projection_gain : ∀ {X Y : Type} [Fintype X] [Fintype Y] {U V : RhoFloor.Track67.Space X}
  {S : RhoFloor.Track67.Space Y} (D : RhoFloor.Track67.Word X →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Word Y),
  U ≤ V →
    Submodule.map D U ≤ S →
      RhoFloor.Track67.dim U +
          Module.finrank RhoFloor.Track67.B ↥(Submodule.map (Submodule.mkQ S) (Submodule.map D V)) ≤
        RhoFloor.Track67.dim V
@RhoFloor.Track91.survives : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)},
  RhoFloor.Track91.Solves s F W →
    ∀ (i : ι) (v : RhoFloor.Track91.Grid I → RhoFloor.Track67.Word (I i)),
      RhoFloor.Track91.Solves (s.erase i) F (Submodule.map (RhoFloor.Track91.pull fun x => Function.update x i (v x)) W)
@RhoFloor.Track91.restore : ∀ {ι : Type} {I : ι → Type} {s : Finset ι} {t : ℕ}
  {P : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι] (i : ι),
  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t P →
    P ≤ RhoFloor.Track91.J I s →
      ∀ {a : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)},
        a ∈ P → (RhoFloor.Track91.liftAt I i) ((RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i)) a) ∈ P
@RhoFloor.Track91.local_replay : ∀ {ι : Type} {I : ι → Type} {s : Finset ι} {t : ℕ}
  {P : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι],
  i ∈ s →
    RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t P →
      P ≤ RhoFloor.Track91.J I s →
        RhoFloor.Track67.Program (RhoFloor.Track84.vars (I i)) t
            (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i)) P) ∧
          RhoFloor.Track67.Program (RhoFloor.Track91.A I (s.erase i)) t
              (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P) ∧
            P =
                Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P ⊔
                  Submodule.map (RhoFloor.Track91.liftAt I i)
                    (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i)) P) ∧
              Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i))
                  (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P) =
                1
@RhoFloor.Track91.local_charge : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι] [Fintype ι]
  [(i : ι) → Fintype (I i)] {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)} {c : ℕ},
  i ∈ s →
    RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
      W ≤ RhoFloor.Track91.J I s →
        RhoFloor.Track91.Solves s F W →
          RhoFloor.Track84.Exact (F i) c →
            RhoFloor.Track91.debt (s.erase i) (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) W) +
                c ≤
              RhoFloor.Track91.debt s W
@RhoFloor.Track91.unmixed_bound : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)} {c : ℕ},
  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
    RhoFloor.Track91.mu s W = 0 →
      RhoFloor.Track91.Solves s F W → (∀ i ∈ s, RhoFloor.Track84.Exact (F i) c) → s.card * c ≤ RhoFloor.Track91.debt s W
RhoFloor.Track91.slot_rank : ∀ (r : ℕ), RhoFloor.Track67.dim (RhoFloor.Track91.off r).range = 2 * (r / 2)
@RhoFloor.Track91.mask_optimal : ∀ {r n : ℕ} (a b : Fin n → RhoFloor.Track67.Cube r),
  (∀ (i j : Fin r), (if i = j then 0 else 1) = ∑ k, (a k i * b k j + b k i * a k j)) → r / 2 ≤ n
RhoFloor.Track91.slot_factorization : ∀ (r : ℕ) (i j : Fin r),
  (if i = j then 0 else 1) =
    ∑ q,
      (RhoFloor.Track91.oddLeft r q i * RhoFloor.Track91.oddRight r q j +
        RhoFloor.Track91.oddRight r q i * RhoFloor.Track91.oddLeft r q j)
@RhoFloor.Track91.error_formula : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.E x = RhoFloor.Track91.outerBits x x + x
@RhoFloor.Track91.error_support : ∀ {k r : ℕ} (x : RhoFloor.Track91.Bits k),
  (RhoFloor.Track91.nz x).card ≤ r →
    (RhoFloor.Track91.nz (RhoFloor.Track91.E x)).card ≤ min (2 * (3 ^ k) ^ 2) (r * (r - 1))
@RhoFloor.Track91.encode_pair : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k) (p : RhoFloor.Track91.Site k),
  RhoFloor.Track91.encode x p = { re := x (false, p), im := x (true, p) }
@RhoFloor.Track91.unpack_encode : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.unpack (RhoFloor.Track91.encode x) = x
@RhoFloor.Track91.encode_unpack : ∀ {k : ℕ} (x : RhoFloor.Track91.Image k),
  RhoFloor.Track91.encode (RhoFloor.Track91.unpack x) = x
@RhoFloor.Track91.spec_inverse : ∀ {k : ℕ} {e : ZMod 3},
  e ≠ 0 → ∀ (a : RhoFloor.Track91.Image k), RhoFloor.Track91.spec e (RhoFloor.Track91.spec (-e) a) = a
@RhoFloor.Track91.L_injective : ∀ {k : ℕ}, Function.Injective RhoFloor.Track91.L
@RhoFloor.Track91.L_add : ∀ {k : ℕ} (x y : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.L (x + y) = RhoFloor.Track91.L x + RhoFloor.Track91.L y
@RhoFloor.Track91.L_zero : ∀ {k : ℕ}, RhoFloor.Track91.L 0 = 0
@RhoFloor.Track91.char_two : ∀ {k : ℕ} (x : RhoFloor.Track91.Image k), x + x = 0
@RhoFloor.Track91.spatial_repair : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.S x + RhoFloor.Track91.L (RhoFloor.Track91.E x) = RhoFloor.Track91.L x
@RhoFloor.Track91.half_product : ∀ {k : ℕ} (a b : RhoFloor.Track91.Bits k) (f g : RhoFloor.Frontier.Track52.V3 k),
  RhoFloor.Track91.H a b (f, g) =
    ∑ t,
      RhoFloor.Track91.basisBit t *
        (RhoFloor.Track91.halfFT (RhoFloor.Track91.rows a t) f * RhoFloor.Track91.halfFT (RhoFloor.Track91.cols b t) g)
@RhoFloor.Track91.H_left : ∀ {k : ℕ} (a b c : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.H (a + b) c = RhoFloor.Track91.H a c + RhoFloor.Track91.H b c
@RhoFloor.Track91.H_right : ∀ {k : ℕ} (a b c : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.H a (b + c) = RhoFloor.Track91.H a b + RhoFloor.Track91.H a c
@RhoFloor.Track91.polarize : ∀ {k : ℕ} (a b : RhoFloor.Track91.Bits k),
  RhoFloor.Track91.S (a + b) = RhoFloor.Track91.S a + RhoFloor.Track91.S b + RhoFloor.Track91.beta a b
@RhoFloor.Track91.row_atom : ∀ {k : ℕ} (a c : Bool) (u v i : RhoFloor.Frontier.Track52.V3 k),
  RhoFloor.Track91.rows (RhoFloor.Track91.atom (a, u, v)) c i = if c = a ∧ i = u then 1 else 0
@RhoFloor.Track91.col_atom : ∀ {k : ℕ} (a c : Bool) (u v j : RhoFloor.Frontier.Track52.V3 k),
  RhoFloor.Track91.cols (RhoFloor.Track91.atom (a, u, v)) c j = if c = a ∧ j = v then 1 else 0
@RhoFloor.Track91.single_outer : ∀ {k : ℕ} (p q : RhoFloor.Track91.Slot k),
  RhoFloor.Track91.outerBits (RhoFloor.Track91.atom p) (RhoFloor.Track91.atom q) =
    if p.1 = q.1 then RhoFloor.Track91.atom (p.1, p.2.1, q.2.2) else 0
@RhoFloor.Track91.single_correct : ∀ {k : ℕ} (p : RhoFloor.Track91.Slot k),
  RhoFloor.Track91.S (RhoFloor.Track91.atom p) = RhoFloor.Track91.L (RhoFloor.Track91.atom p)
@RhoFloor.Track91.first_exit : ∀ {ι : Type} {I : ι → Type} {s : Finset ι} {t : ℕ}
  {W U : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)},
  RhoFloor.Track91.A I s ≤ U →
    RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
      ¬W ≤ U →
        ∃ j P,
          RhoFloor.Track67.Program (RhoFloor.Track91.A I s) j P ∧
            P ≤ U ∧ P ≤ W ∧ ∃ a ∈ P, ∃ b ∈ P, a * b ∈ W ∧ a * b ∉ U
@RhoFloor.Track91.varying : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι] [Fintype ι],
  f ∈ RhoFloor.Track91.J I s → (f ≠ fun x => f 0) → ∃ i ∈ s, ∃ v, f (RhoFloor.Track91.injectAt I i v) + f 0 = 1
@RhoFloor.Track91.fix_other : ∀ {ι : Type} {I : ι → Type} [inst : DecidableEq ι] (i : ι)
  (v : RhoFloor.Track67.Word (I i)) (u a : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)),
  (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u))
      ((RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) a) =
    (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) a
@RhoFloor.Track91.change_bank : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {P : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι]
  {V : (i : ι) → RhoFloor.Track67.Space (RhoFloor.Track67.Word (I i))}
  {u : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} (v : RhoFloor.Track67.Word (I i)),
  RhoFloor.Track91.bank (s.erase i) V ≤ P →
    u ∈ P → Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u)) (RhoFloor.Track91.bank s V) ≤ P
@RhoFloor.Track91.replay : ∀ {ι : Type} {I : ι → Type} {s : Finset ι} {t : ℕ}
  {P W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι],
  i ∈ s →
    ∀ (v : RhoFloor.Track67.Word (I i)),
      RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
        ∀ {j : ℕ},
          RhoFloor.Track67.Program (RhoFloor.Track91.A I s) j P →
            P ≤ RhoFloor.Track91.J I s →
              P ≤ W →
                ∀ {u : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)},
                  u ∈ Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P →
                    RhoFloor.Track67.Program (RhoFloor.Track91.A I (s.erase i)) (j + t)
                        (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u)) W) ∧
                      Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u))
                          (RhoFloor.Track91.J I s) ≤
                        RhoFloor.Track91.J I (s.erase i)
@RhoFloor.Track91.kill_factor : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι],
  f ∈ RhoFloor.Track91.J I s →
    ∀ {v : RhoFloor.Track67.Word (I i)},
      f (RhoFloor.Track91.injectAt I i v) + f 0 = 1 →
        ∀ (g : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)),
          (RhoFloor.Track91.pull
                (RhoFloor.Track91.replaceBit i v ((RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) f)))
              (f * g) =
            0
@RhoFloor.Track91.drop_mu : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} {i : ι}
  [inst : DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)]
  {D :
    RhoFloor.Track67.Word (RhoFloor.Track91.Grid I) →ₗ[RhoFloor.Track67.B]
      RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)},
  Submodule.map D (RhoFloor.Track91.J I s) ≤ RhoFloor.Track91.J I (s.erase i) →
    f ∈ W →
      f ∉ RhoFloor.Track91.J I s →
        D f = 0 → RhoFloor.Track91.mu (s.erase i) (Submodule.map D W) + 1 ≤ RhoFloor.Track91.mu s W
@RhoFloor.Track91.mixed_charge : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι}
  {P W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} {i : ι}
  [inst : DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)},
  i ∈ s →
    ∀ (v : RhoFloor.Track67.Word (I i)) {j : ℕ},
      RhoFloor.Track67.Program (RhoFloor.Track91.A I s) j P →
        P ≤ RhoFloor.Track91.J I s →
          P ≤ W →
            RhoFloor.Track91.Solves s F W →
              ∀ {u : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)},
                u ∈ Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.clearAt I i)) P →
                  f ∈ W →
                    f ∉ RhoFloor.Track91.J I s →
                      (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u)) f = 0 →
                        RhoFloor.Track91.debt (s.erase i)
                                (Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i v u)) W) +
                              RhoFloor.Track91.rho (F i) +
                            1 ≤
                          RhoFloor.Track91.debt s W
@RhoFloor.Track91.trace_class : ∀ {n : ℕ} (i : RhoFloor.Track91.Lane n) (t : Fin 11),
  ∀ W ≤ RhoFloor.Track91.baseWords n,
    RhoFloor.Track91.live W i t ≤ RhoFloor.Track91.baseWords n ∨
      ∃ b,
        RhoFloor.Track91.live W i t ≤
            RhoFloor.Track67.plus (RhoFloor.Track91.baseWords n) (RhoFloor.Track91.stock (i, b)) ∧
          RhoFloor.Track91.stock (i, b) ∈ RhoFloor.Track91.live W i t
@RhoFloor.Track91.trace_dimensions : ∀ {n : ℕ}
  (W : RhoFloor.Track91.Lane n → RhoFloor.Track67.Space (RhoFloor.Track91.Registers n)),
  (∀ (i : RhoFloor.Track91.Lane n), W i ≤ RhoFloor.Track91.baseWords n) →
    (∀ (i : RhoFloor.Track91.Lane n) (t : Fin 11),
        RhoFloor.Track91.mu Finset.univ (RhoFloor.Track91.live (W i) i t) ≤ 1) ∧
      (∀ (i : RhoFloor.Track91.Lane n), RhoFloor.Track91.mu Finset.univ (RhoFloor.Track91.live (W i) i 6) = 1) ∧
        RhoFloor.Track91.mu Finset.univ (RhoFloor.Track91.fullHistory W) = 2 * (n + 2)
@RhoFloor.Track91.affine_elimination : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [inst : DecidableEq ι] [Fintype ι] [(i : ι) → Fintype (I i)]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)},
  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
    RhoFloor.Track91.Solves s F W →
      ¬W ≤ RhoFloor.Track91.A I s →
        ∃ i ∈ s,
          ∃ k u a b,
            a ∈ RhoFloor.Track91.A I s ∧
              b ∈ RhoFloor.Track91.A I s ∧
                a * b ∈ W ∧
                  a * b ∉ RhoFloor.Track91.A I s ∧
                    u ∈ RhoFloor.Track91.A I (s.erase i) ∧
                      have T := RhoFloor.Track91.pull (RhoFloor.Track91.replaceBit i (Pi.single k 1) u);
                      T (a * b) = 0 ∧
                        (∀ (l : O i),
                            T ((RhoFloor.Track91.liftAt I i) (RhoFloor.Track67.coords (F i) l)) ∈
                              RhoFloor.Track91.A I (s.erase i)) ∧
                          RhoFloor.Track67.Program (RhoFloor.Track91.A I (s.erase i)) t (Submodule.map T W) ∧
                            RhoFloor.Track91.Solves (s.erase i) F (Submodule.map T W) ∧
                              RhoFloor.Track91.debt (s.erase i) (Submodule.map T W) +
                                  (RhoFloor.Track84.cubicRank (F i) + 1) ≤
                                RhoFloor.Track91.debt s W
@RhoFloor.Track91.unequal_bound : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι} {t : ℕ}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} [Fintype ι] [(i : ι) → Fintype (I i)]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)},
  RhoFloor.Track67.Program (RhoFloor.Track91.A I s) t W →
    RhoFloor.Track91.Solves s F W →
      (∀ i ∈ s, 0 < RhoFloor.Track84.cubicRank (F i)) →
        RhoFloor.Track91.debt s W ≤ t ∧ ∑ i ∈ s, (RhoFloor.Track84.cubicRank (F i) + 1) ≤ RhoFloor.Track91.debt s W
```

## Internal lemmas

These signatures were elaborated with private imports of all component modules. They record the local premises used in the argument.

```text
@RhoFloor.Track91.local_word : ∀ {n : ℕ} (i : RhoFloor.Track91.Lane n)
  (a : RhoFloor.Track67.Cube 4 → RhoFloor.Track67.B), (fun x => a (x i)) ∈ RhoFloor.Track91.baseWords n
@RhoFloor.Track91.stock_decomp : ∀ {n : ℕ} (i : RhoFloor.Track91.Lane n),
  RhoFloor.Track91.stock (i, true) + RhoFloor.Track91.mixedMon (i, true) ∈ RhoFloor.Track91.baseWords n ∧
    RhoFloor.Track91.stock (i, false) + RhoFloor.Track91.stock (i, true) = RhoFloor.Track91.mixedMon (i, false)
@RhoFloor.Track91.probe_delta : ∀ {n : ℕ} (p q : RhoFloor.Track91.Lane n × Bool),
  RhoFloor.Track91.mixedMon q (RhoFloor.Track91.probePair p) = if q = p then 1 else 0
@RhoFloor.Track91.mono_local_zero : ∀ {n : ℕ} (p : RhoFloor.Track91.Lane n × Bool) (i : RhoFloor.Track91.Lane n)
  (w : RhoFloor.Track67.Cube 4), RhoFloor.Track91.mixedMon p (RhoFloor.Track91.injectAt (fun x => Fin 4) i w) = 0
@RhoFloor.Track91.append_hit : ∀ {k : ℕ} (d : Bool) (l : List (RhoFloor.Track91.Slot k)) (p : RhoFloor.Track91.Slot k),
  RhoFloor.Track91.scanMask d (l ++ [p]) =
    RhoFloor.Track91.scanMask d l + RhoFloor.Track91.flag d l.length • RhoFloor.Track91.atom p
@RhoFloor.Track91.absent : ∀ {k : ℕ} (d : Bool) (l : List (RhoFloor.Track91.Slot k)),
  ∀ p ∉ l, RhoFloor.Track91.scanMask d l p = 0
@RhoFloor.Track91.scan_update : ∀ {k : ℕ} (d : Bool) (l : List (RhoFloor.Track91.Slot k)),
  ∀ p ∉ l,
    ∀ (x : RhoFloor.Track91.Bits k),
      have a := RhoFloor.Track91.hits l x;
      have b := RhoFloor.Track91.hits (l ++ [p]) x;
      have q := RhoFloor.Track91.flag d a.length;
      (RhoFloor.Track91.flag d b.length = q + if d = true then x p else x p * q) ∧
        RhoFloor.Track91.scanMask d b p = x p * q ∧
          ∀ i ∈ l, RhoFloor.Track91.scanMask d b i = RhoFloor.Track91.scanMask d a i
@RhoFloor.Track91.tail_cost : ∀ {k : ℕ} {W : RhoFloor.Track91.Pool (RhoFloor.Track91.Bits k)},
  RhoFloor.Track91.Input k ⊆ W →
    ∃ V,
      RhoFloor.Track91.Build W (6 * (3 ^ k) ^ 2) V ∧
        RhoFloor.Track91.HasBits V fun x => RhoFloor.Track91.packed (RhoFloor.Track91.ordered x).tail
@RhoFloor.Track91.square_sum : ∀ {X : Type} (a : X → RhoFloor.Frontier.Track52.F4) (r : Finset X),
  (∑ i ∈ r, a i) ^ 2 = ∑ i ∈ r, a i ^ 2
@RhoFloor.Track91.wave_square : ∀ {k : ℕ} (f x : RhoFloor.Track91.Site k),
  RhoFloor.Track91.wave 1 (-f) x ^ 2 = RhoFloor.Track91.wave 1 f x
@RhoFloor.Track91.modulate : ∀ {k : ℕ} {e : ZMod 3} (a : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4)
  (c f : RhoFloor.Frontier.Track52.V3 k),
  RhoFloor.Track91.dft e (fun x => RhoFloor.Track91.phase e c x * a x) f = RhoFloor.Track91.dft e a (f + c)
@RhoFloor.Track91.split_support : ∀ {k : ℕ} {e : ZMod 3}
  {a : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4},
  a ≠ 0 → RhoFloor.Track91.dft e a 0 = 0 → ∃ x ∈ RhoFloor.Track91.nz a, ∃ y ∈ RhoFloor.Track91.nz a, x ≠ y
@RhoFloor.Track91.slice_zero : ∀ {k j : ℕ} {e : ZMod 3},
  e ≠ 0 →
    ∀ {a : RhoFloor.Frontier.Track52.V3 k → RhoFloor.Frontier.Track52.F4},
      (∀ (f : Fin k → ZMod 3), (RhoFloor.Track91.nz f).card ≤ j + 1 → RhoFloor.Track91.dft e a f = 0) →
        ∀ (i : Fin k) (z : ZMod 3) (f : Fin k → ZMod 3),
          (RhoFloor.Track91.nz f).card ≤ j → RhoFloor.Track91.dft e (RhoFloor.Track91.part a i z) f = 0
@RhoFloor.Track91.half_bit : ∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X}
  (v : X → RhoFloor.Frontier.Track52.V3 k → ZMod 2),
  0 ∈ W →
    (∀ (i : RhoFloor.Frontier.Track52.V3 k), (fun x => v x i) ∈ W) →
      ∀ (f : RhoFloor.Frontier.Track52.V3 k) (l : RhoFloor.Frontier.Track52.F4 →+ ZMod 2),
        ∃ V, RhoFloor.Track91.Build W (3 ^ k - 1) V ∧ (fun x => l (RhoFloor.Track91.halfFT (v x) f)) ∈ V
@RhoFloor.Track91.single : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι],
  f ∈ RhoFloor.Track91.J I s →
    s.erase i = ∅ → f = (RhoFloor.Track91.liftAt I i) ((RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i)) f)
@RhoFloor.Track91.four : ∀ {k : ℕ} (a b c d : RhoFloor.Track91.Slot k),
  have l := [a, b, c, d];
  RhoFloor.Track91.S (RhoFloor.Track91.packed l) +
      RhoFloor.Track91.beta (RhoFloor.Track91.oddMask l) (RhoFloor.Track91.packed l.tail) =
    RhoFloor.Track91.L (RhoFloor.Track91.packed l) +
      RhoFloor.Track91.beta (RhoFloor.Track91.atom b) (RhoFloor.Track91.atom d)
@RhoFloor.Track91.trapped_count : ∀ {D K : ℕ} (a : Finset (Fin D)) (b : Finset (Fin K)),
  (RhoFloor.Track91.trapped a b).card = b.card ^ (8 * a.card) * K ^ (8 * D - 8 * a.card)
@RhoFloor.Track91.triple_mul : ∀ {X : Type} {W : RhoFloor.Track91.Pool X} {u v : X → RhoFloor.Frontier.Track52.F4},
  RhoFloor.Track91.Triple W u →
    RhoFloor.Track91.Triple W v →
      ∃ V, RhoFloor.Track91.Build W 5 V ∧ (fun x => (u x * v x).re) ∈ V ∧ (fun x => (u x * v x).im) ∈ V
@RhoFloor.Track91.cross_site : ∀ {X : Type} {k : ℕ} {W : RhoFloor.Track91.Pool X} {a b : X → RhoFloor.Track91.Bits k},
  RhoFloor.Track91.HasProj W a →
    RhoFloor.Track91.HasProj W b →
      ∀ (f g : RhoFloor.Frontier.Track52.V3 k),
        ∃ V,
          RhoFloor.Track91.Build W 13 V ∧
            ∀ (t : Bool), (fun x => RhoFloor.Track91.unpack (RhoFloor.Track91.H (a x) (b x)) (t, f, g)) ∈ V
@RhoFloor.Track91.small_correct : ∀ {k : ℕ} (x : RhoFloor.Track91.Bits k),
  (RhoFloor.Track91.nz x).card ≤ 1 → RhoFloor.Track91.S x = RhoFloor.Track91.L x
@RhoFloor.Track91.full_row : ∀ {k : ℕ} (p : RhoFloor.Track91.Slot k),
  ∃ W,
    RhoFloor.Track91.Build (RhoFloor.Track91.Input k) (Finset.univ.card - 1) W ∧
      (fun x => RhoFloor.Track91.unpack (RhoFloor.Track91.L x) p) ∈ W
@RhoFloor.Track91.pure_wire : ∀ {n : ℕ} (i : RhoFloor.Track91.Lane n)
  (a : RhoFloor.Track67.Cube 4 → RhoFloor.Track67.B), (fun x => a (x i)) ∈ RhoFloor.Track91.baseWords n
@RhoFloor.Track91.controls_clean : ∀ {n : ℕ} (i : RhoFloor.Track91.Lane n) (t : Fin 11),
  (fun x => (RhoFloor.Track91.frame i t x).2.1) ∈ RhoFloor.Track91.baseWords n ∧
    (fun x => (RhoFloor.Track91.frame i t x).2.2.1) ∈ RhoFloor.Track91.baseWords n
@RhoFloor.Track91.target_frames : ∀ {n : ℕ} (i : RhoFloor.Track91.Lane n) (t : Fin 11)
  (x : RhoFloor.Track91.Registers n),
  (RhoFloor.Track91.frame i t x).2.2.2 =
    if ↑t < 3 then x i 3
    else
      if ↑t < 6 then RhoFloor.Track91.stock (i, false) x
      else if ↑t < 8 then RhoFloor.Track91.stock (i, true) x else x i 3 + RhoFloor.Track91.scratch (x i) * x i 2
@RhoFloor.Track91.stock_mem : ∀ {n : ℕ}
  (W : RhoFloor.Track91.Lane n → RhoFloor.Track67.Space (RhoFloor.Track91.Registers n))
  (p : RhoFloor.Track91.Lane n × Bool),
  RhoFloor.Track91.stock p ∈ RhoFloor.Track91.live (W p.1) p.1 (if p.2 = true then 6 else 3)
@RhoFloor.Track91.quad_inc : ∀ {K : Type}, RhoFloor.Track84.vars K ≤ RhoFloor.Track84.vars K ^ 2
@RhoFloor.Track91.low_slice : ∀ {ι : Type} {I : ι → Type} {s : Finset ι} {i : ι} [inst : DecidableEq ι],
  i ∈ s →
    Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i)) (RhoFloor.Track91.A I s) ≤
      RhoFloor.Track84.vars (I i) ^ 2
@RhoFloor.Track91.see_output : ∀ {ι : Type} {I O : ι → Type} {s : Finset ι}
  {W : RhoFloor.Track67.Space (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι]
  {F : (i : ι) → RhoFloor.Track67.Word (I i) → RhoFloor.Track67.Word (O i)},
  i ∈ s →
    RhoFloor.Track91.A I s ≤ W →
      RhoFloor.Track91.Solves s F W →
        RhoFloor.Track67.aff (RhoFloor.Track67.coords (F i)) ≤
          Submodule.map (RhoFloor.Track91.pull (RhoFloor.Track91.injectAt I i)) W
@RhoFloor.Track91.choose_bit : ∀ {ι : Type} {I : ι → Type} {s : Finset ι}
  {f : RhoFloor.Track67.Word (RhoFloor.Track91.Grid I)} {i : ι} [inst : DecidableEq ι] [(i : ι) → Fintype (I i)],
  i ∈ s →
    f ∈ RhoFloor.Track91.A I s →
      ∀ {v : RhoFloor.Track67.Word (I i)},
        f (RhoFloor.Track91.injectAt I i v) + f 0 = 1 → ∃ k, f (RhoFloor.Track91.injectAt I i (Pi.single k 1)) + f 0 = 1
```
