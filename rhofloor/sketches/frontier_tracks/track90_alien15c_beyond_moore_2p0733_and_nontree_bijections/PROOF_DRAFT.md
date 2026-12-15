# Track 90 proof draft

## How to read this document

The final section gives the exact Lean statements of all 125 public components in capstone order, including every binder, strict inequality and dependence on a proof. The capstone is their right-associated conjunction. The brief also prints it in full. The exposition below explains how the components interact. Where a premise is a named predicate, the description specifies that predicate. All integer subtractions in natural-number expressions truncate at zero.

The binary scalar field is ℤ/2. A word on X is a binary-valued function. A space is a submodule of such words. The notation 1 in a space expression denotes the constants. Track 67's `Program` starts from an affine space and adds one product of available words per step, retaining all old words and allowing all linear combinations. A cost witness has exactly its displayed number of steps. `MC` is the least such number from the affine input space to the affine output space. `Tclean` minimizes Toffolis in Track 67's reversible model including affine wiring and clean scratch restoration.

## 1. Packing, capacity and clean prices

### Finite book choices and recovery

For a fixed orientation of weight w in a block of length L, the projection of any earlier face rules out at most its cardinality in translates. With fewer than 2^(L−2w) earlier faces of size at most 2^w, this prohibits fewer than 2^(L−w) translates. For 2w > L the premise forces the earlier list to be empty. Select the least available index. This proves uniqueness of the selected representative even when more than one choice is free. Only projections in the current book enter the count.

For the shared light book, group previously used faces by weight. With at most L+1 groups, the per-group bound 8(L+1)|faces| ≤ 2^(L−w) gives 8|used| ≤ 2^(L−w). At least half of the slots are eligible by hypothesis. The same minimum argument works. The theorem takes the eligible-set and grouped-count hypotheses as input. In particular it does not assume that all translate weights are acceptable.

The capacity at a block is natural subtraction L−2w. Its difference from the unclipped signed capacity is the nonnegative correction (2w−L)₊. Charging one bit per nonnegative real rank pays for rounding up. The strict aggregate premise gives positive final slack and some block without a deficit. For a queue with nonnegative net blocks first and nonpositive ones last, all partial sums in the first group are bounded below by the starting balance. In the second group use the final balance. Both endpoints must meet the lower bound L. To spend a whole orientation at a step one uses the additional fact that its cost is at most L.

For a nearest-symbol distance a between zero and the true error count e, use confidence c = max(0,1−2a/δ), with δ positive. Under a uniform retention threshold, the two expected charges for a correct or incorrect decision are 1−c and 1+c. The incorrect case uses δ ≤ a+e. Each is at most 2e/δ, and summation gives the aggregate bound. The threshold result bounds the displayed charge formula. It does not formalize a probability space or an implementation of a decoder. In the pilot calculation a unit charge needs 1000w ≥ 165L and a double charge needs 1000w ≥ 330L. The strict total-weight hypothesis implies 1000 times total charge is below 995 times the number of blocks.

For parsing, the readout law on encoded triples gives the key including its side, the nonzero field symbol z, and z times an injective packing of the payload. Cancellation recovers the payload. This gives uniqueness on the image, with no condition on the parser off the image. For cycle cancellation the two positive-dimensional patch sums are independent indices even when their coordinate sets overlap. Five of the six old and new terms disappear by an unused patch sum. The remaining product of face sums is one precisely on equal row and column sets. The column-size bound is needed only when the row matches. For a salt polynomial of degree below u, summation over all binary u-words gives zero, so the sum off zero equals the value at zero.

### Finite generating functions

In a suffix ending at its Ath free slot and containing v patch slots, the orientation count is (A+v−1 choose v) for A positive. Allowing the last slot to vary increases the bound to (A+v choose v). Extract its term in ((2z)+(1+2z))^(A+v) with z positive. Over the remaining N−A−v positions use the term indexed by w in (1+4z)^(N−A−v). After charging one bit per suffix position and two per main patch, the result is

    C(A+v−1,v) C(N−A−v,w) 2^(A+v+2w) z^(v+w)
        ≤ (1+4z)^N (2/(1+2z))^A.

The row coefficient at i early and j late indices obeys

    C(k+1,i) C(k−1,j) t^(k+1)
        ≤ (1+t/z)^(k+1) (1+t²/z)^(k−1) z^(i+j)

when i+2j ≤ k+1 and 0 < t ≤ 1. Multiply the two bounds using the actual degree i+j = v+w. The factors in z cancel. The proofs bound each indicated class. The number of possible integer counts and the field-bit labels have to be included separately in a finite encoder.

### Numerical certificates and asymptotic qualifications

All logarithms in the budget statements have base two. For a rational x scaled by 2^n, set t = (x−2^n)/(x+2^n). The logarithm interval proof checks the first eleven odd terms through exponent 21 and bounds the tail by t^23/(1−t²). Its rational tests bracket the natural logarithm of two using proved Mathlib bounds. Tangents follow from log u ≤ u−1. The independent Python check clears rational denominators and compares powers. It does not run the Lean checks or the Stage 1 probe.

| Reservation rule | x | y | x−y | Certified charge parameters |
|---|---:|---:|---:|---|
| Cave fixed region | .056 | .016 | .0400 | f = 4.5, m = .548 |
| Optimized fixed region | .061 | .0167 | .0443 | f = 4.01, z = .026 |
| Shared full list | .088 | .0265 | .0615 | z = .028 |
| Shared weighted list | .1025 | .0292 | .0733 | b = .6573, z = .0283, t = .0693 |

Each row certifies the inequalities printed in its capacity theorem. The shared rows reserve 1/10000 for the header and use the strict pilot inequality. The header theorem checks the inner entropy, nominal distance product and the two endpoint charges. The witnesses do not establish global optimality among codecs.

The highest-degree consecutive minor is nonzero on independent binary columns. The filtered list retains all first k+1 indices in that degree. For one disjoint active key per column, the displayed injective placement gives

    C(N,d) 2^(r+d) (2^u−1) 3 ≤ 2^N.

The limiting disjoint-address cap takes H(x)+2(x+y) ≤ 1, x ≤ 1/2 and 0 < y < 1 as premises. Combining with the full or filtered row budget gives strict upper bounds 2.095210 and 2.101378. The proof uses entropy monotonicity for large y and an entropy tangent for small y. Finite placement and the limiting inequalities are distinct statements.

### Detector-to-price implication

The `samples` vector has all degree-r input moments. `Prescribed` requires a single family of additive maps on these samples. For every degree between one and k+1 and every injective ordered row tuple of allowed weight, the map kills every lower-degree output polynomial and sends any degree-d product of output linear forms to its lifted Moore determinant. There is no higher-column constraint.

`FilteredTop` supplies, for a nonconstant cheap f, a degree d in that range, at most 2k independent output forms, a selected subfamily of size at most k+1, and a sum of products of d distinct forms modulo degree d−1. There is a distinguished term with support different from every other term. Each term has at most k+1−d exceptional positions outside the selected subfamily. Only the distinguished support must be unique. This is a binary presentation condition without a nonvanishing minor premise.

`physical_realization` uses Moore independence on the full basis and on the selected subfamily. A dual basis distinguishes the designated support. The prescribed linear maps kill the low part and read the remaining determinants term by term. This constructs `Realized`, which alternatively allows arbitrary field coefficients, an early-injective subspace, a nonzero unfiltered minor and agreement on all allowed minors. If every degree-r moment vanishes, every allowed read is zero by additivity. Row shear then contradicts the nonzero full minor. The resulting detection statement is exactly Track 67's moment hypothesis. Its clean two-ended flag argument applies when r+k+1 < n.

For any family satisfying the two displayed eventual premises of `prescribed_rate`, put k = ⌊41n/400⌋ and r = ⌊73n/2500⌋. For n ≥ max(N₀,3) the degree window holds and the exact lower bound is

    Tclean ≥ 2n + ⌊41n/400⌋ − ⌊73n/2500⌋ − 2 ≥ 2.0733n − 3.

The last comparison pays less than one bit for the first floor and uses the favorable direction of the second. `filtered_rate` takes the more general realization hypothesis. The other three price implications use their respective detection hypotheses at n ≥ 3.

Uniformity is external to these implications. To apply the shared estimate to a uniform construction, one must supply algorithms generating the permutations and their inverses with the desired complexity, prove the prescribed reader identities eventually, and show that every cheap nonconstant signal admits the stated presentation. The graph coefficient lemma below proves the weighted vanishing step. The implementation does not derive all presentation data from a program or implement the global asymptotic encoder. It gives no unconditional existence theorem for a polynomial-time family at this rate.

## 2. The weighted detector

### Graph filtration

Take independent ambient coordinates on n+k bits, a linear output space Y of dimension n, k operand pairs given by A, an affine remainder per pair and a linear readout L. The graph product multiplies the pairwise products plus those remainders. Let R be the span of the operands and L. Then dim R ≤ 2k+1. In the intersection with Y select E of dimension min(k+1, dim(R ∩ Y)). The dimension formula gives dim R ≤ k+dim E. Adding arbitrary complementary masks M thus gives dim(R+M) ≤ k+dim(E+M).

Expand the graph product by the subset S of quadratic factors. After multiplication by L and a mask polynomial b of degree at most n−d, this part uses at most 2|S|+1+n−d degrees inside R+M. Boolean idempotence also bounds its degree by dim(R+M). The other k−|S| factors are affine. When k+1+dim(E+M) < d+n, the smaller bound plus k−|S| is below n+k. Thus every expanded summand has zero total sum. For a complementary coordinate span M, n−dim(E+M) counts the omitted coordinates outside E. This argument uses an ambient graph polynomial and requires no assertion that an arbitrary graph defines a permutation.

### Shear and full nonvanishing

The determinant sum is over a finite family of d-tuples. Let the early coordinate map on U be injective. Extend its left inverse linearly and subtract from each late functional its value on that reconstruction. Late functionals now vanish on U. In either direction the change of rows expresses each early row using only early rows. Multilinearity expands the determinant sum and never increases the number of late positions on a term with nonzero coefficient. Repeated rows give zero. With too many late rows the determinant expansion would inject all late positions into a strictly smaller exceptional set. Thus the changed coordinates all vanish, and the reverse expansion gives the original coordinates. This proof works over an arbitrary field and allows cancellation among terms.

For independent column vectors take a left inverse of their linear-combination map. On the chosen term its selected rows yield the identity matrix. On any other support a column is zero. If every original full minor were zero, expansion in the original rows would force this distinguishing minor to be zero as well.

### Count, limit and examples

The catalog chooses j late indices from k−1, then i early ones from k+1 with i+2j ≤ k+1. Removing the empty choice gives `rows k`. Multiplying the count including the empty choice by b^(k+1) for 0 < b ≤ 1 gives the upper bound (1+b)^(k+1)(1+b²)^(k−1). At the positive root of 2b³+b² = 1, take a largest term from each binomial expansion. Ratios of neighbors put the resulting weight within four of k+1 and no higher. Multiplying by b⁴ and paying the two lengths (k+2)k proves the reverse bound. In the logarithmic limit, constant terms divided by k and log(k)/k tend to zero. The nonempty count differs by at most a factor of two. The certified base-two exponent lies in [1.85228597, 1.85228602].

The `row_ceiling` inequalities give distinct-row upper bounds 2.1609641 and 2.1904165 and feasible gains .160964 and .1904163. At k = 204 the exact integer count times 512 fits within C(512,113). The corresponding formal price is 1113, so 1113/512 exceeds 2.160964. This is only a row-space witness.

In degree five at k = 4, every permitted choice has five early rows. The determinant on any five independent field elements is nonzero. Scaling all five by z scales it by z^31. Since 31·181 = 22·255+1, the resulting map is onto the field of 256 elements. The fifth exterior power has binary dimension 56 and the map has rank eight, hence nullity 48.

For independent binary forms on s pairs the polar map of their product sum is evaluation on all forms followed by linear combination with the two halves exchanged. Independence makes the first map onto and the second injective, giving rank 2s. For s positive and the embedded factors binary independent, vanishing of the first s field syndromes would make the first s+1 Frobenius rows orthogonal to the exchanged rows. Both matrices have rank s+1 by Moore independence. Their zero product would require their ranks to sum to at most 2s. This assumes an independent paired presentation.

## 3. Graph directions, selectors and inverse costs

### Ring images and graph tests

For a fixed data word x, a common normal evaluates on a control direction h as b(h) plus the sum of dᵢ fᵢ(h) x_{π(i)}. The permutation π makes each data position uniquely selectable. Data zero forces b = 0. The unit word at π(i) and a direction where fᵢ is nonzero then force dᵢ = 0. In the parity-completed ring the exposed controls are the m projections and the remaining linear part is their sum. They are all nonzero for m ≥ 1. The last offset prevents the all-ones control setting. Equal outputs with unequal data at one index would propagate disagreement and a one control around the entire ring. Equality of data then also recovers the original controls. A translation of controls by any function of the fixed data just reindexes that cell. This includes the indicated quadratic twist from size three on.

In the paired selector, start with s maps into a binary plane from a finite-dimensional space of dimension at least s. After i choices the chosen image on each touched pair is a line. Imposing these lines costs at most s−l dimensions for l untouched pairs. On any ⌊(l−i−1)/2⌋ untouched pairs impose both zero coordinates. The remaining dimension is greater than i. Select a vector outside the chosen subspace. It preserves all old lines, and every previously untouched pair has image dimension at most one after the extension. The maintained count is l+i ≥ (q−1)2^(q−i)+1, including the final step. The thresholds are 1, 5, 17 and 49.

Represent the s operand pairs by the linear map A from the direct sum of s binary planes. In the graph restriction the codimension of Y in H is at most s. The inverse image of Y under A therefore has dimension at least s. Apply the selector to the coordinate projections on that inverse image and extend their images to lines. The q selected dimensions map into Y, possibly dependently. Enlarge their image to a q-dimensional mask space M. The selected lines together with the masks map to a space T of dimension at most s by rank-nullity. Each quadratic factor plus its affine remainder lies in (1+H)(1+T), by idempotence for the sum of the two operands. Even after multiplying in a product of masks from M, degree in T saturates at s, so total degree is at most 2s.

The dual `bladePass` test requires D+q ≤ n. For every q-dimensional mask subspace M of Y it requires some b of degree at most q in M and some complementary test t of degree at most n−D−q in Y giving nonzero total graph moment with the readout. The selected M makes every such moment zero when D+q > s+1. The proof uses the graph convention on n+s independent bits and the stated affine readout, operand and remainder hypotheses. The result is the complementary-moment version of the blade obstruction. It does not translate arbitrary objects from a separate Boolean syntax. The numerical conclusion has the given selector threshold.

For positive s with s+1 ≤ n, isolate the leading operand product of degree at most 2s. The residual degree is at most 2s−1. Against a mask of degree n−s−1 and a linear input readout the residual sums to zero. The leading part vanishes on operand readouts by degree saturation in their span. On Y it vanishes by the explicitly assumed fiber-moment law through n−1. If the joint span has codimension at least two all moments vanish by the same saturation argument. Otherwise they factor through a space of dimension at most one. Hence all displayed two-by-two minors vanish, allowing rank zero.

### Direct operand rank and the inverse program

A circuit trace records evaluated operands u, their products, and the cumulative space W. The predicate `traceOK` requires the operand and product inclusions and the following propagation property. For each linear functional c vanishing on constants, shifting inputs by its values on the input coordinates shifts every w in W by c(w) whenever the prescribed differences respect all product equations at the starting input. The extraction theorem proves this inductively. Each new product equation propagates the difference from its two earlier operands.

The associated `directSpan` records a subspace U of the input linear forms, dim U ≤ 2s. The evaluated pairs determine U, W lies in the input linear span plus constants and products, and every product is a function of the U observations. The induction takes the span of the direct linear parts of the two operands at each gate. The statement allows any U satisfying its displayed properties. Observation coordinates are the values of a basis. A complementary basis in the linear output functions completes them to a bijective chart by injectivity and finite cardinality.

For dim U = 2s the observation map factors through the evaluated pairs. Surjectivity and equal cardinalities make this last factor a bijection. In the unrestricted evaluated-pair chart the operand affine span has dimension 2s+1 and the product span has dimension s. They intersect trivially by testing zero and then all unit settings. Their combined space E has at most 2s independent linear input forms since E is determined by the pairs. This forces W to have dimension n+1+s, including for a nonminimal program.

If c kills the output affine space and every nonzero prescribed product shift has a nonzero operand shift on its pair, then for each pair a binary assignment realizes the desired difference. The four possible operand settings are checked directly. A zero shift is consistent with zero difference. Joint surjectivity realizes the assignments simultaneously. Propagation gives identical outputs, so bijectivity forces equal inputs and c vanishes on W. Applying this to functionals killing all products proves W equals the output affine span plus the product span. Dimension now gives pivot functionals cⱼ reading the individual products modulo the output affine span.

Draw an edge from j to i when cⱼ sees at least one operand of i. If some nonempty set has no source, take a minimal such set. Deleting any vertex j either empties it or produces a vertex whose only incoming edge from the set was j. These choices are injective and hence exhaustive. Summing the pivot functionals on this set shifts precisely its products and has a nonzero operand shift at every one of its vertices. The collision argument rules this out. Recursively compute a source pair using the output affine space and already recovered products. After s products all W is available. Pullback along the inverse turns this program into a cost witness for the inverse function.

For the remaining rank range let D₀ be all functions of the U observations, and V the intersection of D₀ with the output linear span. The sum-dimension formula gives dim V ≥ dim U. Factoring the surjective V observations through U gives the reverse inequality by cardinality. Thus both determine exactly the same functions. Another dimension comparison places every input in the output affine space plus D₀. This is the common inverse quotient.

The predicate `derivativePass` tests each (q−1)-dimensional mask space M inside the output linear forms. For every subspace of output translations fixing M of dimension at least n−(D+q+1), there must be a translation and a polynomial b of degree at most q−1 in M whose product with f has difference outside output degree D+q−3. Allowing any such b is a necessary test for a specified mask product. Choose M inside V when possible, otherwise containing V. The common kernel fixing the larger space has dimension at least n−max(dim V,q−1). In this kernel the nonlinear part is invariant and the affine part changes by a constant. The product difference has degree at most q−1, at most D+q−3 when D ≥ 2. With 1 ≤ q ≤ n this proves dim V ≥ D+q+2. Under the excess and violation premises, the direct rank lies between s+4 and 2s−1, requiring s ≥ 5. The optimal-cost version uses the compact-program dimension identity.

### Small budgets and four bits

On one observation every binary function is affine. On three observations compute the three pair products and, if needed, the triple. The delta function at each binary triple differs from the triple product by a polynomial of degree at most two. Adding these identities with the function values as coefficients eliminates the triple whenever the truth table has even parity. Padding observations with zero preserves all functions of the original set. The common quotient therefore costs at most four for two gates of deficient direct rank and costs zero for deficient rank at one gate. Full rank uses the preceding recovery argument. The zero-gate case is included.

For four bits choose a complement Z of the common input/output affine part inside the input affine space. It has dimension at most min(4,MC F). If dim Z ≤ 3, choose a nonzero linear output mask t orthogonal under the sum pairing to its basis. This is a linear system with at most three equations and four unknowns. Complete t by three independent coordinates p. Write each basis answer as a(p)+t b(p). The parity of b is the total parity of the answer, which vanishes by degree. The pairing with t forces even parity on the t=1 slice, so a also has even parity. Three shared pair products and one product per answer suffice. If dim Z = 4, use arbitrary t and add the shared triple product, giving at most eight gates. This suffices for the factor-two comparison. This proof does not assert the sharper seven-gate upper bound from the sketch for that case.

## 4. Exact five-bit cubing

### Representation and arithmetic

Position i in a packed integer is the value on binary input i, low polynomial coefficient first. The code tests both directions of the coordinate codec. Reduction on multiplying by X uses the polynomial with bit mask 37. All 32 cube values agree with the output masks, are in range, and compose both ways with the inverse masks. Nonzero elements have multiplicative inverses under the displayed operation. The proof uses the explicit polynomial representation without selecting an isomorphism to Mathlib's abstract finite field.

`joined` adds the translate of a finite XOR-closed pool by one word. `tables` computes the binary span of a list. The membership, inclusion, closure, cancellation, size and prefix lemmas permit dependent gates and repeated words. A new independent word doubles the size. A binary sum of subspaces with trivial intersection has the product cardinality. The initial affine pool contains the constant and all input masks, has 64 elements, and unpacks exactly to the initial affine space by dimension. Unpacking preserves XOR and AND. Values stay below 2^32, where unpacking is injective. Induction translates programs in both directions, so the table results transfer to `Track67.MC` with the exact same gate count.

### Forward obstruction and upper witness

The code generated by the affine pool and the five cube outputs has size 2048. Any nontrivial first product is covered modulo affine functions by the 155 listed directions. Each lies outside this code, and its coset has one of the 31 representatives. At most six gates starting from 64 tables could reach at most 4096 tables. A successful program would therefore have to fill the entire code extended by its first direction.

For each representative the certificate lists at most five directions which, with the affine pool, span a subspace S of the candidate V. Kernel-checked bit counts show every word of V outside S has weight at least nine. For x,y in S with xy in V outside S, the four words xy, x+xy, y+xy, 1+x+y+xy would all be outside S. They partition the 32 positions and cannot each have weight at least nine. This proves closure for all steps staying inside V. The smaller subspace has at most 2048 tables. Six gates are impossible. Seven listed products of affine forms supply all cube outputs by XOR. The independent verifier instead computes actual closure in each candidate.

### Inverse obstruction and upper witness

For each normalized first direction g put S equal to the affine pool extended by g. The parity certificates supply a mask m odd on the low inverse table h = 4196241618, even on S and all products of two words in S. Testing generators suffices by bilinearity. For every v in S either m is supported on v or there is a second mask p disjoint from v, even on S and odd on h.

Write the second gate as b = rs with r,s in S. If the last product uses only S then the answer belongs to S plus b and a product of S, contradicting m. Otherwise distributivity and b² = b reduce the answer to a+(u+b)v for a,u,v in S. A readout copy of b can be absorbed by complementing v and adjusting a. If m is supported on v the masked product has the parity of u+b, which is even. In the other case p kills that product by disjointness. Both cases contradict the target parity. A three-product preparation and one final product realize h.

Precomposing by field multiplications preserves the initial affine pool and both Boolean operations. The finite orbit checks supply transformations in both directions for every nonzero inverse parity, giving exact scalar cost four. If at most seven gates supplied the vector inverse, pad to seven and take the first three. Their space meets the 32-element inverse span only in zero. Their sum would require a factor of 32 in size, whereas the remaining four gates allow at most 16. Hence at least eight gates are necessary.

## Exact component statements

The following is the component portion of the same strict signature run reproduced in the brief. All notation, including natural subtraction, has the same meaning as in the source. The final theorem adds no assumptions and uses each component exactly once.

```text
RhoFloor.Track90.five_codec : (∀ (x : RhoFloor.Track67.Cube 5),
RhoFloor.Track90.placeFive x < 32 ∧ RhoFloor.Track90.asFive (RhoFloor.Track90.placeFive x) = x) ∧
∀ (i : Fin 32), RhoFloor.Track90.placeFive (RhoFloor.Track90.asFive ↑i) = ↑i
@RhoFloor.Track90.unpack_program : ∀ {V : Finset ℕ} {k : ℕ}
(h : RhoFloor.Track90.XorGates RhoFloor.Track90.affinePool k V),
RhoFloor.Track67.Program (RhoFloor.Track67.inputs 5) k
(RhoFloor.Track90.unpacked V (RhoFloor.Track90.gates_spec RhoFloor.Track90.affine_spec.left h).right.left) ∧
∀ x ∈ V, x < 2 ^ 32
@RhoFloor.Track90.repack_program : ∀ {k : ℕ} {W : RhoFloor.Track67.Space (RhoFloor.Track67.Cube 5)},
RhoFloor.Track67.Program (RhoFloor.Track67.inputs 5) k W →
∃ V,
∃ (p : RhoFloor.Track90.XorGates RhoFloor.Track90.affinePool k V),
W = RhoFloor.Track90.unpacked V (RhoFloor.Track90.gates_spec RhoFloor.Track90.affine_spec.left p).right.left
@RhoFloor.Track90.exact_tables : ∀ {k : ℕ} (F : RhoFloor.Track67.Cube 5 → RhoFloor.Track67.Cube 5) (l : List ℕ),
(∀ (i : Fin 5), ∃ a ∈ l, ∀ (x : RhoFloor.Track67.Cube 5), RhoFloor.Track90.unpack a x = F x i) →
(∀ a ∈ l, a < 2 ^ 32 ∧ ∃ i, ∀ (x : RhoFloor.Track67.Cube 5), RhoFloor.Track90.unpack a x = F x i) →
(RhoFloor.Track67.Cost (RhoFloor.Track67.inputs 5) (RhoFloor.Track67.aff (RhoFloor.Track67.coords F)) k ↔
RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool k l)
RhoFloor.Track90.cubing_MC : RhoFloor.Track67.MC ⇑RhoFloor.Track90.cubePerm = 7 ∧
8 ≤ RhoFloor.Track67.MC ⇑(Equiv.symm RhoFloor.Track90.cubePerm)
RhoFloor.Track90.header_capacity : RhoFloor.Track90.entropy 0.46 < 0.997 ∧
1 + 512 * (RhoFloor.Track90.entropy 0.46 - 1) < 0 ∧
0.98 * 0.46 * 4.5 = 2.0286 ∧
RhoFloor.Track90.entropy 0.165 + 0.33 < 0.999 ∧
(1 - 0.165) * RhoFloor.Track90.entropy ((0.416 - 0.165) / (1 - 0.165)) > 1 - 2 * 0.165 ∧
(1 - 0.33) * RhoFloor.Track90.entropy ((0.416 - 0.33) / (1 - 0.33)) > 1 - 2 * 0.33
RhoFloor.Track90.cave_capacity : have x := 56e-3;
have y := 16e-3;
have m := 1 - (4.5 + 3) * x - 2 * y;
x - y = 4e-2 ∧
m = 0.548 ∧
2 * x < RhoFloor.Track90.entropy y ∧
RhoFloor.Track90.entropy x + 4 * x < m ∧
RhoFloor.Track90.entropy x + RhoFloor.Track90.entropy y + 2 * y < m ∧ RhoFloor.Track90.entropy x + 2 * x < m
RhoFloor.Track90.fixed_capacity : have x := 61e-3;
have y := 167e-4;
have m := 1 - (4.01 + 3) * x - 2 * y;
x - y = 443e-4 ∧
2 * x < RhoFloor.Track90.entropy y ∧
m * RhoFloor.Track90.lg (1 + 4 * 26e-3) + (1 - m) * RhoFloor.Track90.lg (1 + 26e-3) +
x * RhoFloor.Track90.lg (1 / 26e-3) +
2 * x <
m ∧
RhoFloor.Track90.entropy x + RhoFloor.Track90.entropy y + 2 * y < m ∧ RhoFloor.Track90.entropy x + 2 * x < m
RhoFloor.Track90.shared_full_capacity : have x := 88e-3;
have y := 265e-4;
have a := 2 * (x + y);
x - y = 615e-4 ∧
2 * x < RhoFloor.Track90.entropy y ∧
RhoFloor.Track90.lg (1 + 4 * 28e-3) + a * (1 - RhoFloor.Track90.lg (1 + 2 * 28e-3)) +
x * RhoFloor.Track90.lg (4 / 28e-3) <
1 - 1 / 10000 ∧
a + RhoFloor.Track90.entropy x + RhoFloor.Track90.entropy y + 2 * y < 1 - 1 / 10000 ∧
a + RhoFloor.Track90.entropy x + 2 * x < 1 - 1 / 10000 ∧ x < 0.995 * 0.165 * (1 - a - x)
RhoFloor.Track90.shared_filtered_capacity : have x := 0.1025;
have y := 292e-4;
have a := 2 * (x + y);
x = 41 / 400 ∧
y = 73 / 2500 ∧
x - y = 733e-4 ∧
x * RhoFloor.Track90.lg ((1 + 0.6573) * (1 + 0.6573 ^ 2) / 0.6573) < RhoFloor.Track90.entropy y ∧
RhoFloor.Track90.lg (1 + 4 * 283e-4) + a * (1 - RhoFloor.Track90.lg (1 + 2 * 283e-4)) +
x * RhoFloor.Track90.lg ((1 + 693e-4 / 283e-4) * (1 + 693e-4 ^ 2 / 283e-4) / 693e-4) <
1 - 1 / 10000 ∧
a + RhoFloor.Track90.entropy x + RhoFloor.Track90.entropy y + 2 * y < 1 - 1 / 10000 ∧
a + RhoFloor.Track90.entropy x + 2 * x < 1 - 1 / 10000 ∧ x < 0.995 * 0.165 * (1 - a - x)
RhoFloor.Track90.row_exponent : ∃ b,
0 < b ∧
b ≤ 1 ∧ 2 * b ^ 3 + b ^ 2 = 1 ∧ 1.85228597 ≤ RhoFloor.Track90.rowRate b ∧ RhoFloor.Track90.rowRate b ≤ 1.85228602
@RhoFloor.Track90.row_ceiling : ∀ {c : ℝ},
1.85228597 ≤ c →
c ≤ 1.85228602 →
(∀ (x y : ℝ), 0 < y → y < 1 → 2 * x ≤ RhoFloor.Track90.entropy y → 2 + x - y < 2.1609641) ∧
(∀ (x y : ℝ), 0 < y → y < 1 → c * x ≤ RhoFloor.Track90.entropy y → 2 + x - y < 2.1904165) ∧
2 * (0.160964 + 0.2) ≤ RhoFloor.Track90.entropy 0.2 ∧ c * (0.1904163 + 0.21688593) ≤ RhoFloor.Track90.entropy 0.21688593
@RhoFloor.Track90.address_ceiling : ∀ {x y : ℝ},
x ≤ 1 / 2 →
0 < y →
y < 1 →
RhoFloor.Track90.entropy x + 2 * (x + y) ≤ 1 →
(2 * x ≤ RhoFloor.Track90.entropy y → 2 + x - y < 2.095210) ∧
(1.85228597 * x ≤ RhoFloor.Track90.entropy y → 2 + x - y < 2.101378)
RhoFloor.Track90.catalog_size : ∀ (k : ℕ), Fintype.card (RhoFloor.Track90.Catalog k) = RhoFloor.Track90.rowSum k
@RhoFloor.Track90.suffix_charge : ∀ {A v w N : ℕ},
A + v ≤ N →
∀ {z : ℝ},
0 < z →
↑((A + v - 1).choose v) * ↑((N - A - v).choose w) * 2 ^ (A + v + 2 * w) * z ^ (v + w) ≤
(1 + 4 * z) ^ N * (2 / (1 + 2 * z)) ^ A
@RhoFloor.Track90.row_charge : ∀ {k i j : ℕ},
i + 2 * j ≤ k + 1 →
∀ {z t : ℝ},
0 < z →
0 < t →
t ≤ 1 →
↑((k + 1).choose i) * ↑((k - 1).choose j) * t ^ (k + 1) ≤
(1 + t / z) ^ (k + 1) * (1 + t ^ 2 / z) ^ (k - 1) * z ^ (i + j)
@RhoFloor.Track90.joint_charge : ∀ {A v w N k i j : ℕ},
A + v ≤ N →
i + j = v + w →
i + 2 * j ≤ k + 1 →
∀ {z t : ℝ},
0 < z →
0 < t →
t ≤ 1 →
↑((A + v - 1).choose v) * ↑((N - A - v).choose w) * 2 ^ (A + v + 2 * w) * (↑((k + 1).choose i) * ↑((k - 1).choose j)) ≤
(1 + 4 * z) ^ N * (2 / (1 + 2 * z)) ^ A * ((1 + t / z) ^ (k + 1) * (1 + t ^ 2 / z) ^ (k - 1)) / t ^ (k + 1)
@RhoFloor.Track90.binary_mem : ∀ {S T : Finset ℕ} {x : ℕ},
x ∈ RhoFloor.Track90.binarySum S T ↔ ∃ a ∈ S, ∃ b ∈ T, a ^^^ b = x
@RhoFloor.Track90.binary_closed : ∀ {S T : Finset ℕ},
RhoFloor.Track90.closedXor S →
RhoFloor.Track90.closedXor T → RhoFloor.Track90.closedXor (RhoFloor.Track90.binarySum S T)
RhoFloor.Track90.xor_cancel : ∀ (x y : ℕ), x ^^^ (x ^^^ y) = y
@RhoFloor.Track90.binary_card : ∀ {S T : Finset ℕ},
RhoFloor.Track90.closedXor S →
RhoFloor.Track90.closedXor T → (∀ x ∈ S, x ∈ T → x = 0) → (RhoFloor.Track90.binarySum S T).card = S.card * T.card
RhoFloor.Track90.affine_spec : RhoFloor.Track90.closedXor RhoFloor.Track90.affinePool ∧
RhoFloor.Track90.affinePool.card = 64 ∧ 4294967295 ∈ RhoFloor.Track90.affinePool
RhoFloor.Track90.code_spec : RhoFloor.Track90.closedXor RhoFloor.Track90.reachableCode ∧
RhoFloor.Track90.reachableCode.card = 2048
@RhoFloor.Track90.xor_sub : ∀ {S : Finset ℕ} {a b : ℕ}, RhoFloor.Track90.closedXor S → a ∈ S → a ^^^ b ∈ S → b ∈ S
@RhoFloor.Track90.test_gate : ∀ {S V : Finset ℕ} {x y : ℕ},
RhoFloor.Track90.closedXor V →
RhoFloor.Track90.closedXor S →
S ⊆ V →
4294967295 ∈ S → (∀ t ∈ V, t ∉ S → 9 ≤ RhoFloor.Track90.weightBits 32 t) → x ∈ S → y ∈ S → x &&& y ∈ V → x &&& y ∈ S
@RhoFloor.Track90.sieve_bound : ∀ {V : Finset ℕ} {c : ℕ × List ℕ},
c ∈ RhoFloor.Track90.forwardCases →
V ⊆ RhoFloor.Track90.joined RhoFloor.Track90.reachableCode c.1 →
∀ x ∈ V, x ∉ RhoFloor.Track90.sums RhoFloor.Track90.affinePool c.2 → 9 ≤ RhoFloor.Track90.weightBits 32 x
@RhoFloor.Track90.six_closed : ∀ {V : Finset ℕ} {k : ℕ} {c : ℕ × List ℕ},
c ∈ RhoFloor.Track90.forwardCases →
RhoFloor.Track90.XorGates RhoFloor.Track90.affinePool k V →
V ⊆ RhoFloor.Track90.joined RhoFloor.Track90.reachableCode c.1 →
V ⊆ RhoFloor.Track90.sums RhoFloor.Track90.affinePool c.2
RhoFloor.Track90.weight32_eq : ∀ (x : ℕ), RhoFloor.Track90.wt32 x = RhoFloor.Track90.weightBits 32 x
RhoFloor.Track90.code_distance : (RhoFloor.Track90.forwardCode.all fun u =>
RhoFloor.Track90.affine5.all fun a => decide (u ^^^ a = 0 ∨ 9 ≤ RhoFloor.Track90.wt32 (u ^^^ a))) =
true
RhoFloor.Track90.coset_sieve : RhoFloor.Track90.forwardCases.all RhoFloor.Track90.inspectCoset = true
RhoFloor.Track90.field_tables : RhoFloor.Track90.inputMasks =
[4294967295, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760] ∧
(∀ (x : Fin 32),
RhoFloor.Track90.decode5 RhoFloor.Track90.inputMasks.tail ↑x = ↑x ∧
RhoFloor.Track90.decode5 RhoFloor.Track90.cubeMasks ↑x = RhoFloor.Track90.fieldCube5 ↑x ∧
RhoFloor.Track90.fieldCube5 ↑x < 32 ∧
RhoFloor.Track90.decode5 RhoFloor.Track90.inverseMasks (RhoFloor.Track90.fieldCube5 ↑x) = ↑x ∧
RhoFloor.Track90.fieldCube5 (RhoFloor.Track90.decode5 RhoFloor.Track90.inverseMasks ↑x) = ↑x) ∧
∀ (x : Fin 32), x ≠ 0 → ∃ y, RhoFloor.Track90.fieldMul5 ↑x ↑y = 1
@RhoFloor.Track90.pad_gates : ∀ {k : ℕ} {V S : Finset ℕ},
RhoFloor.Track90.closedXor S → RhoFloor.Track90.XorGates S k V → ∀ (j : ℕ), k ≤ j → RhoFloor.Track90.XorGates S j V
@RhoFloor.Track90.inverse_scalar_exact : ∀ {u : ℕ},
u ∈ RhoFloor.Track90.inverseCode →
u ≠ 0 →
RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool 4 [u] ∧
∀ (j : ℕ), RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool j [u] → 4 ≤ j
@RhoFloor.Track90.inverse_vector_lower : ∀ {k : ℕ},
RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool k RhoFloor.Track90.inverseMasks → 8 ≤ k
@RhoFloor.Track90.collision_test : ∀ {n s : ℕ} {u : RhoFloor.Track90.Network n s}
{W : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)} {F : Equiv.Perm (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.traceOK u W →
RhoFloor.Track90.outputs F ≤ W →
Function.Surjective (RhoFloor.Track90.adjusted u) →
∀ (c : RhoFloor.Track90.Signal n →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
RhoFloor.Track90.outputs F ≤ c.ker → (∀ (i : Fin s), c (RhoFloor.Track90.node u i) ≠ 0 → ∃ b, c (u i b) ≠ 0) → W ≤ c.ker
@RhoFloor.Track90.acyclic_inverse : ∀ {n s : ℕ} {u : RhoFloor.Track90.Network n s}
{W : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)} {F : Equiv.Perm (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.traceOK u W →
RhoFloor.Track90.outputs F ≤ W →
Function.Surjective (RhoFloor.Track90.adjusted u) →
RhoFloor.Track67.dim W = RhoFloor.Track67.dim (RhoFloor.Track90.outputs F) + s →
W = RhoFloor.Track90.outputs F ⊔ RhoFloor.Track67.lin (RhoFloor.Track90.node u) ∧
(∃ c,
(∀ (j : Fin s), RhoFloor.Track90.outputs F ≤ (c j).ker) ∧
(∀ (j i : Fin s), (c j) (RhoFloor.Track90.node u i) = if i = j then 1 else 0) ∧
RhoFloor.Track90.sourceOrder fun i j => ∃ b, (c j) (u i b) ≠ 0) ∧
RhoFloor.Track67.Cost (RhoFloor.Track90.outputs F) W s
@RhoFloor.Track90.filtered_span : ∀ {X : Type} {k : ℕ} [Fintype X] {R Y H : RhoFloor.Track67.Space X},
R ≤ H →
Y ≤ H →
RhoFloor.Track67.dim R ≤ 2 * k + 1 →
RhoFloor.Track67.dim H ≤ RhoFloor.Track67.dim Y + k →
∃ E ≤ R ⊓ Y,
RhoFloor.Track67.dim E ≤ k + 1 ∧
∀ (M : RhoFloor.Track67.Space X), RhoFloor.Track67.dim (R ⊔ M) ≤ k + RhoFloor.Track67.dim (E ⊔ M)
@RhoFloor.Track90.graph_filtration : ∀ {n k : ℕ}
(A : RhoFloor.Track90.PairSpace k →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + k)))
(r : Fin k → RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + k)))
(L : RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + k))),
∀ Y ≤ RhoFloor.Track90.linearInputs (n + k),
RhoFloor.Track67.dim Y = n →
A.range ≤ RhoFloor.Track90.linearInputs (n + k) →
(∀ (i : Fin k), r i ∈ RhoFloor.Track67.inputs (n + k)) →
L ∈ RhoFloor.Track90.linearInputs (n + k) →
∃ E ≤ Y,
RhoFloor.Track67.dim E ≤ k + 1 ∧
∀ d ≤ n,
∀ M ≤ Y,
k + 1 + RhoFloor.Track67.dim (E ⊔ M) < d + n →
∀ b ∈ (1 ⊔ M) ^ (n - d), ∑ x, (RhoFloor.Track90.graphProduct A r * (L * b)) x = 0
@RhoFloor.Track90.first_gate : ∀ {x y : ℕ},
x ∈ RhoFloor.Track90.affinePool →
y ∈ RhoFloor.Track90.affinePool →
∃ g ∈ RhoFloor.Track90.firstMasks, x &&& y ∈ RhoFloor.Track90.joined RhoFloor.Track90.affinePool g
RhoFloor.Track90.coset_cover : ∀ g ∈ RhoFloor.Track90.firstMasks,
∃ c ∈ RhoFloor.Track90.forwardCases, g ^^^ c.1 ∈ RhoFloor.Track90.reachableCode ∧ g ∉ RhoFloor.Track90.reachableCode
@RhoFloor.Track90.cube_lower : ∀ {k : ℕ},
RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool k RhoFloor.Track90.cubeMasks → 7 ≤ k
RhoFloor.Track90.parallel_gates : ∀ (l : List (ℕ × ℕ)),
RhoFloor.Track90.admissibleInputs l = true →
∃ V,
RhoFloor.Track90.XorGates RhoFloor.Track90.affinePool l.length V ∧
∀ (x : ℕ), RhoFloor.Track90.availableAfter l x = true → x ∈ V
RhoFloor.Track90.cube_exact : RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool 7 RhoFloor.Track90.cubeMasks ∧
∀ (k : ℕ), RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool k RhoFloor.Track90.cubeMasks → 7 ≤ k
RhoFloor.Track90.inverse_four : RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool 4 [4196241618]
@RhoFloor.Track90.inverse_residual : ∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
∃ Z ≤ RhoFloor.Track67.inputs n,
RhoFloor.Track67.dim Z ≤ n ∧
RhoFloor.Track67.dim Z ≤ RhoFloor.Track67.MC ⇑F ∧ RhoFloor.Track67.inputs n ≤ RhoFloor.Track90.outputs F ⊔ Z
RhoFloor.Track90.four_bit_inverse : ∀ (F : Equiv.Perm (RhoFloor.Track67.Cube 4)),
RhoFloor.Track67.MC ⇑(Equiv.symm F) ≤ 2 * RhoFloor.Track67.MC ⇑F
@RhoFloor.Track90.extend_masks : ∀ {X : Type} [Fintype X] {q : ℕ} (P Y : RhoFloor.Track67.Space X),
P ≤ Y → RhoFloor.Track67.dim P ≤ q → q ≤ RhoFloor.Track67.dim Y → ∃ M, P ≤ M ∧ M ≤ Y ∧ RhoFloor.Track67.dim M = q
@RhoFloor.Track90.degree_cap : ∀ {X : Type} [Fintype X] {s : ℕ} (T H : RhoFloor.Track67.Space X),
T ≤ H → RhoFloor.Track67.dim T ≤ s → ∀ (j : ℕ), (1 ⊔ T) ^ j ≤ (1 ⊔ H) ^ s
@RhoFloor.Track90.graph_restriction : ∀ {X : Type} [Fintype X] {s q : ℕ}
(A : RhoFloor.Track90.PairSpace s →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Word X) (r : Fin s → RhoFloor.Track67.Word X)
(Y H : RhoFloor.Track67.Space X),
Y ≤ H →
A.range ≤ H →
(∀ (i : Fin s), r i ∈ 1 ⊔ H) →
RhoFloor.Track67.dim H ≤ RhoFloor.Track67.dim Y + s →
RhoFloor.Track90.threshold q ≤ s →
q ≤ RhoFloor.Track67.dim Y →
∃ M ≤ Y, RhoFloor.Track67.dim M = q ∧ ∀ b ∈ (1 ⊔ M) ^ q, RhoFloor.Track90.graphProduct A r * b ∈ (1 ⊔ H) ^ (2 * s)
@RhoFloor.Track90.track51_barrier : ∀ {s q n D : ℕ}
(A : RhoFloor.Track90.PairSpace s →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s)))
(r : Fin s → RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s)))
(Y : RhoFloor.Track67.Space (RhoFloor.Track67.Cube (n + s)))
(L : RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s))),
Y ≤ RhoFloor.Track90.linearInputs (n + s) →
RhoFloor.Track67.dim Y = n →
A.range ≤ RhoFloor.Track90.linearInputs (n + s) →
(∀ (i : Fin s), r i ∈ RhoFloor.Track67.inputs (n + s)) →
L ∈ RhoFloor.Track67.inputs (n + s) →
RhoFloor.Track90.threshold q ≤ s →
s + 1 < D + q → ¬RhoFloor.Track90.bladePass Y (RhoFloor.Track90.graphProduct A r) L n D q
@RhoFloor.Track90.inverse_top_rank_one : ∀ {s n : ℕ},
0 < s →
s + 1 ≤ n →
∀ (A : RhoFloor.Track90.PairSpace s →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s)))
(r : Fin s → RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s))),
∀ Y ≤ RhoFloor.Track90.linearInputs (n + s),
A.range ≤ RhoFloor.Track90.linearInputs (n + s) →
(∀ (i : Fin s), r i ∈ RhoFloor.Track67.inputs (n + s)) →
(∀ t ∈ (1 ⊔ Y) ^ (n - 1), (RhoFloor.Track67.moment (RhoFloor.Track90.graphProduct A r)) t = 0) →
∀ (a b : RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s))),
a ∈ RhoFloor.Track90.linearInputs (n + s) →
b ∈ RhoFloor.Track90.linearInputs (n + s) →
∀ (f g : RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s))),
f ∈ (1 ⊔ Y) ^ (n - s - 1) →
g ∈ (1 ⊔ Y) ^ (n - s - 1) →
(RhoFloor.Track67.moment (RhoFloor.Track90.graphProduct A r * f)) a *
(RhoFloor.Track67.moment (RhoFloor.Track90.graphProduct A r * g)) b =
(RhoFloor.Track67.moment (RhoFloor.Track90.graphProduct A r * f)) b *
(RhoFloor.Track67.moment (RhoFloor.Track90.graphProduct A r * g)) a
@RhoFloor.Track90.inverse_tests : ∀ {g : ℕ},
g ∈ RhoFloor.Track90.firstMasks →
∃ m,
RhoFloor.Track90.parity32 m 4196241618 = 1 ∧
(∀ u ∈ RhoFloor.Track90.firstSpace g, RhoFloor.Track90.parity32 m u = 0) ∧
(∀ u ∈ RhoFloor.Track90.firstSpace g, ∀ v ∈ RhoFloor.Track90.firstSpace g, RhoFloor.Track90.parity32 m (u &&& v) = 0) ∧
∀ v ∈ RhoFloor.Track90.firstSpace g,
m &&& v = m ∨
∃ p,
p &&& v = 0 ∧
RhoFloor.Track90.parity32 p 4196241618 = 1 ∧ ∀ u ∈ RhoFloor.Track90.firstSpace g, RhoFloor.Track90.parity32 p u = 0
@RhoFloor.Track90.no_third_gate : ∀ {g r s x y : ℕ},
g ∈ RhoFloor.Track90.firstMasks →
r ∈ RhoFloor.Track90.firstSpace g →
s ∈ RhoFloor.Track90.firstSpace g →
x ∈ RhoFloor.Track90.joined (RhoFloor.Track90.firstSpace g) (r &&& s) →
y ∈ RhoFloor.Track90.joined (RhoFloor.Track90.firstSpace g) (r &&& s) →
4196241618 ∉ RhoFloor.Track90.joined (RhoFloor.Track90.joined (RhoFloor.Track90.firstSpace g) (r &&& s)) (x &&& y)
@RhoFloor.Track90.inverse_low_exclusion : ∀ {V : Finset ℕ},
RhoFloor.Track90.XorGates RhoFloor.Track90.affinePool 3 V → 4196241618 ∉ V
@RhoFloor.Track90.physical_realization : ∀ {n k r : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.Prescribed F r k →
(∀ (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
RhoFloor.Track67.Cheap (RhoFloor.Track67.aff (RhoFloor.Track67.coords ⇑F)) k f →
f ∉ 1 → RhoFloor.Track90.FilteredTop F k f) →
RhoFloor.Track90.Realized F r k
RhoFloor.Track90.prescribed_rate : ∀ (F : (n : ℕ) → Equiv.Perm (RhoFloor.Track67.Cube n)) (N₀ : ℕ),
(∀ n ≥ N₀, RhoFloor.Track90.Prescribed (F n) (73 * n / 2500) (41 * n / 400)) →
(∀ n ≥ N₀,
∀ (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
RhoFloor.Track67.Cheap (RhoFloor.Track67.aff (RhoFloor.Track67.coords ⇑(F n))) (41 * n / 400) f →
f ∉ 1 → RhoFloor.Track90.FilteredTop (F n) (41 * n / 400) f) →
∀ n ≥ max N₀ 3,
2 * n + 41 * n / 400 - 73 * n / 2500 - 2 ≤ RhoFloor.Track67.Tclean (F n) ∧
20733 * n ≤ 10000 * (RhoFloor.Track67.Tclean (F n) + 3)
@RhoFloor.Track90.weighted_row_limit : ∀ {b : ℝ},
0 < b →
b ≤ 1 →
2 * b ^ 3 + b ^ 2 = 1 →
Filter.Tendsto (fun k => RhoFloor.Track90.lg ↑(RhoFloor.Track90.rows k) / ↑k) Filter.atTop
(nhds (RhoFloor.Track90.rowRate b))
RhoFloor.Track90.log_interval : ∀ (x a b : ℚ) (n : ℕ),
RhoFloor.Track90.intervalTest x a b n = true → ↑a ≤ RhoFloor.Track90.lg ↑x ∧ RhoFloor.Track90.lg ↑x ≤ ↑b
@RhoFloor.Track90.entropy_tangent : ∀ {p y : ℝ},
0 < p →
p < 1 →
0 < y →
y < 1 → RhoFloor.Track90.entropy y ≤ y * RhoFloor.Track90.lg (1 / p) + (1 - y) * RhoFloor.Track90.lg (1 / (1 - p))
@RhoFloor.Track90.every_column_active : ∀ {K : Type} [inst : Field K] [inst_1 : CharP K 2]
[inst_2 : Algebra RhoFloor.Track67.B K] {d : ℕ} (v : Fin d → K),
LinearIndependent RhoFloor.Track67.B v → (RhoFloor.Track90.consecutive K d) v ≠ 0
RhoFloor.Track90.detector_kernel_8 : let K := GaloisField 2 8;
have D := exteriorPower.alternatingMapLinearEquiv (RhoFloor.Track90.consecutive K 5);
Module.finrank RhoFloor.Track67.B ↥(⋀[RhoFloor.Track67.B]^5 K) = 56 ∧
Module.finrank RhoFloor.Track67.B ↥D.range = 8 ∧ Module.finrank RhoFloor.Track67.B ↥D.ker = 48 ∧ ¬Function.Injective ⇑D
@RhoFloor.Track90.quadratic_syndromes : ∀ {K : Type} [inst : Field K] [CharP K 2]
[inst_2 : Algebra RhoFloor.Track67.B K] {s : ℕ},
0 < s →
∀ (u : Fin s ⊕ Fin s → K),
LinearIndependent RhoFloor.Track67.B u → ∃ j, 1 ≤ j ∧ j ≤ s ∧ RhoFloor.Track90.polarRead u j ≠ 0
@RhoFloor.Track90.quadratic_rank : ∀ {s : ℕ} {V : Type} [inst : AddCommGroup V] [inst_1 : Module RhoFloor.Track67.B V]
(L : Fin s ⊕ Fin s → V →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
LinearIndependent RhoFloor.Track67.B L →
(∀ (x y : V),
((RhoFloor.Track90.polar L) x) y =
RhoFloor.Track90.quadratic L (x + y) + RhoFloor.Track90.quadratic L x + RhoFloor.Track90.quadratic L y) ∧
Module.finrank RhoFloor.Track67.B ↥(RhoFloor.Track90.polar L).range = 2 * s
@RhoFloor.Track90.book_base : ∀ {I X : Type} [inst : DecidableEq X] (L w : ℕ) (earlier : Finset I)
(faces : I → Finset X) (project : X → ℕ),
(∀ i ∈ earlier, (faces i).card ≤ 2 ^ w) →
earlier.card < 2 ^ (L - 2 * w) →
∃! b,
b < 2 ^ (L - w) ∧
b ∉ Finset.image project (earlier.biUnion faces) ∧
∀ c < 2 ^ (L - w), c ∉ Finset.image project (earlier.biUnion faces) → b ≤ c
@RhoFloor.Track90.aggregate_slack : ∀ {I : Type} (S : Finset I) (L w : I → ℕ) (rank : I → ℝ),
(∀ i ∈ S, 0 ≤ rank i) →
∑ i ∈ S, rank i + ↑S.card < ∑ i ∈ S, (↑(L i) - 2 * ↑(w i)) →
∑ i ∈ S, ↑⌈rank i⌉₊ < ∑ i ∈ S, ↑(L i - 2 * w i) ∧ ∃ i ∈ S, ⌈rank i⌉₊ ≤ L i - 2 * w i
RhoFloor.Track90.clipping : ∀ (L w c : ℕ), ↑(L - 2 * w) - ↑c = ↑L - 2 * ↑w - ↑c + ↑(2 * w - L)
@RhoFloor.Track90.threshold_charge : ∀ {e a δ : ℝ},
0 < δ →
0 ≤ a →
a ≤ e →
∀ (correct : Bool),
(correct = false → δ ≤ a + e) →
0 ≤ RhoFloor.Track90.confidence a δ ∧
RhoFloor.Track90.confidence a δ ≤ 1 ∧
(if correct = true then 1 - RhoFloor.Track90.confidence a δ else 1 + RhoFloor.Track90.confidence a δ) ≤ 2 * e / δ
@RhoFloor.Track90.queue_safe : ∀ {I : Type} (L start : ℤ) (cost supply : I → ℤ) (first last : Finset I),
(∀ i ∈ first, cost i ≤ supply i) →
(∀ i ∈ last, supply i ≤ cost i) →
L ≤ start →
L ≤ start + ∑ i ∈ first, (supply i - cost i) + ∑ i ∈ last, (supply i - cost i) →
(∀ A ⊆ first, L ≤ start + ∑ i ∈ A, (supply i - cost i)) ∧
∀ A ⊆ last, L ≤ start + ∑ i ∈ first, (supply i - cost i) + ∑ i ∈ A, (supply i - cost i)
@RhoFloor.Track90.unambiguous_parse : ∀ {I X K P : Type} [inst : Field K] (pack : P → K),
Function.Injective pack →
∀ (write : I × P × Kˣ → X) (read : X → I × K × K),
(∀ (i : I) (p : P) (z : Kˣ), read (write (i, p, z)) = (i, ↑z, ↑z * pack p)) →
Function.Injective write ∧ ∀ x ∈ Set.range write, ∃! a, write a = x
@RhoFloor.Track90.cycle_cancellation : ∀ {n : ℕ} (I J A C : Finset (Fin n)) (x y z : RhoFloor.Track67.Cube n),
0 < I.card →
0 < J.card →
A.card = I.card →
(A = I → C.card ≤ J.card) →
∑ p,
∑ q,
(RhoFloor.Track67.Mono A (x + RhoFloor.Track67.mask I p) *
(RhoFloor.Track67.Mono C (y + RhoFloor.Track67.mask J q) + RhoFloor.Track67.Mono C (x + RhoFloor.Track67.mask I p)) +
RhoFloor.Track67.Mono A (y + RhoFloor.Track67.mask J q) *
(RhoFloor.Track67.Mono C z + RhoFloor.Track67.Mono C (y + RhoFloor.Track67.mask J q)) +
RhoFloor.Track67.Mono A z * (RhoFloor.Track67.Mono C (x + RhoFloor.Track67.mask I p) + RhoFloor.Track67.Mono C z)) =
if I = A ∧ J = C then 1 else 0
@RhoFloor.Track90.salt_elimination : ∀ {u d : ℕ},
∀ f ∈ RhoFloor.Track67.aff (RhoFloor.Track67.coords id) ^ d, d < u → ∑ z, f ↑z = f 0
@RhoFloor.Track90.address_volume : ∀ {n r u d : ℕ}
(put :
RhoFloor.Track67.Layer (Fin n) d × RhoFloor.Track67.Cube (r + d) × { z // z ≠ 0 } × Fin 3 → RhoFloor.Track67.Cube n),
Function.Injective put → n.choose d * (2 ^ (r + d) * ((2 ^ u - 1) * 3)) ≤ 2 ^ n
@RhoFloor.Track90.shared_book : ∀ {I X : Type} [inst : DecidableEq X] (L w : ℕ) (groups : Finset I)
(eligible : Finset ℕ) (faces : I → Finset X) (project : X → ℕ),
groups.card ≤ L + 1 →
2 ^ (L - w) ≤ 2 * eligible.card →
(∀ i ∈ groups, 8 * (L + 1) * (faces i).card ≤ 2 ^ (L - w)) →
∃! b,
b ∈ eligible ∧
b ∉ Finset.image project (groups.biUnion faces) ∧
∀ c ∈ eligible, c ∉ Finset.image project (groups.biUnion faces) → b ≤ c
@RhoFloor.Track90.pilot_charge : ∀ {I : Type} (S : Finset I) (w cost : I → ℕ) (L D : ℕ),
(∀ i ∈ S, cost i = 0 ∨ cost i = 1 ∧ 165 * L ≤ 1000 * w i ∨ cost i = 2 ∧ 330 * L ≤ 1000 * w i) →
∑ i ∈ S, w i ≤ D → 1000 * D * 1000 < 995 * 165 * L * S.card → 1000 * ∑ i ∈ S, cost i < 995 * S.card
@RhoFloor.Track90.decoder_average : ∀ {I : Type} (S : Finset I) (e a : I → ℝ) (correct : I → Bool) (δ : ℝ),
0 < δ →
(∀ i ∈ S, 0 ≤ a i) →
(∀ i ∈ S, a i ≤ e i) →
(∀ i ∈ S, correct i = false → δ ≤ a i + e i) →
(∑ i ∈ S,
if correct i = true then 1 - RhoFloor.Track90.confidence (a i) δ else 1 + RhoFloor.Track90.confidence (a i) δ) ≤
(2 * ∑ i ∈ S, e i) / δ
RhoFloor.Track90.parity_sieve : RhoFloor.Track90.probes.all RhoFloor.Track90.passMasks = true
@RhoFloor.Track90.seen_one : ∀ {X I : Type} (p : X → I), 1 ≤ RhoFloor.Track90.seenBy p
@RhoFloor.Track90.seen_mul : ∀ {X I : Type} {p : X → I} {a b : RhoFloor.Track67.Word X},
a ∈ RhoFloor.Track90.seenBy p → b ∈ RhoFloor.Track90.seenBy p → a * b ∈ RhoFloor.Track90.seenBy p
@RhoFloor.Track90.observed : ∀ {X : Type} [inst : Fintype X] (U : RhoFloor.Track67.Space X),
U ≤ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes U)
@RhoFloor.Track90.complement_in : ∀ {X : Type} [Fintype X] (U L : RhoFloor.Track67.Space X),
U ≤ L → ∃ V, U ⊔ V = L ∧ RhoFloor.Track67.dim U + RhoFloor.Track67.dim V = RhoFloor.Track67.dim L
@RhoFloor.Track90.observes_surj : ∀ {n : ℕ} {U : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)}
(F : Equiv.Perm (RhoFloor.Track67.Cube n)),
U ≤ RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F) → Function.Surjective (RhoFloor.Track90.observes U)
@RhoFloor.Track90.common_quotient : ∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
∀ U ≤ RhoFloor.Track90.linearInputs n,
RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F) ≤
RhoFloor.Track90.linearInputs n ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes U) →
∃ V ≤ RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F),
RhoFloor.Track67.dim V = RhoFloor.Track67.dim U ∧
RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V) = RhoFloor.Track90.seenBy (RhoFloor.Track90.observes U) ∧
RhoFloor.Track67.inputs n ≤ RhoFloor.Track90.outputs F ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V)
@RhoFloor.Track90.extract_network : ∀ {n s : ℕ} {W : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)},
RhoFloor.Track67.Program (RhoFloor.Track67.inputs n) s W →
∃ u U, RhoFloor.Track90.traceOK u W ∧ RhoFloor.Track90.directSpan u W U
@RhoFloor.Track90.independent_pairs : ∀ {n s : ℕ} {W U : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)}
{u : RhoFloor.Track90.Network n s},
RhoFloor.Track90.directSpan u W U → RhoFloor.Track67.dim U = 2 * s → Function.Surjective (RhoFloor.Track90.adjusted u)
@RhoFloor.Track90.independent_inverse : ∀ {n s : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)}
{u : RhoFloor.Track90.Network n s} {W : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.traceOK u W →
RhoFloor.Track67.Program (RhoFloor.Track67.inputs n) s W →
RhoFloor.Track90.outputs F ≤ W →
Function.Surjective (RhoFloor.Track90.adjusted u) → RhoFloor.Track67.MC ⇑(Equiv.symm F) ≤ s
@RhoFloor.Track90.direct_rank_window : ∀ {n s q D : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)}
{f : RhoFloor.Track90.Signal n} {u : RhoFloor.Track90.Network n s}
{W U : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.traceOK u W →
RhoFloor.Track67.Program (RhoFloor.Track67.inputs n) s W →
RhoFloor.Track90.outputs F ≤ W →
RhoFloor.Track90.directSpan u W U →
f ∈ RhoFloor.Track67.inputs n →
2 ≤ D →
1 ≤ q →
q ≤ n →
RhoFloor.Track90.derivativePass F f D q →
s + 1 < D + q →
2 * s < RhoFloor.Track67.MC ⇑(Equiv.symm F) →
s + 4 ≤ RhoFloor.Track67.dim U ∧ RhoFloor.Track67.dim U ≤ 2 * s - 1 ∧ 5 ≤ s
@RhoFloor.Track90.filtered_detection : ∀ {n r k : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.Realized F r k → RhoFloor.Track67.Layout.Detects F r k
@RhoFloor.Track90.clean_price : ∀ {n r k : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
r + k + 1 < n → RhoFloor.Track90.Realized F r k → 2 * n + k - r - 2 ≤ RhoFloor.Track67.Tclean F
RhoFloor.Track90.filtered_rate : ∀ (F : (n : ℕ) → Equiv.Perm (RhoFloor.Track67.Cube n)) (N₀ : ℕ),
(∀ n ≥ N₀, RhoFloor.Track90.Realized (F n) (73 * n / 2500) (41 * n / 400)) →
∀ n ≥ max N₀ 3,
2 * n + 41 * n / 400 - 73 * n / 2500 - 2 ≤ RhoFloor.Track67.Tclean (F n) ∧
20733 * n ≤ 10000 * (2 * n + 41 * n / 400 - 73 * n / 2500 - 2 + 3)
@RhoFloor.Track90.full_rates : ∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
3 ≤ n →
(RhoFloor.Track67.Layout.Detects F (16 * n / 1000) (56 * n / 1000) → 204 * n ≤ 100 * (RhoFloor.Track67.Tclean F + 3)) ∧
(RhoFloor.Track67.Layout.Detects F (167 * n / 10000) (61 * n / 1000) →
20443 * n ≤ 10000 * (RhoFloor.Track67.Tclean F + 3)) ∧
(RhoFloor.Track67.Layout.Detects F (265 * n / 10000) (88 * n / 1000) →
20615 * n ≤ 10000 * (RhoFloor.Track67.Tclean F + 3))
@RhoFloor.Track90.graph_directions : ∀ {m s : ℕ}
(f : Fin s → RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B) (π : Equiv.Perm (Fin s)),
(∀ (i : Fin s), f i ≠ 0) →
∀ (b : RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B) (d : RhoFloor.Track67.Cube s),
RhoFloor.Track90.closedHyps f π b d → b = 0 ∧ d = 0
@RhoFloor.Track90.ring_bijective : ∀ {m : ℕ} (shift : RhoFloor.Track67.Cube (m + 1) → RhoFloor.Track67.Cube m),
Function.Bijective (RhoFloor.Track90.ringCell shift)
@RhoFloor.Track90.ring_no_normal : ∀ {m : ℕ},
1 ≤ m →
∀ (shift : RhoFloor.Track67.Cube (m + 1) → RhoFloor.Track67.Cube m)
(b : RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B) (d : RhoFloor.Track67.Cube (m + 1)),
(∀ (x : RhoFloor.Track67.Cube (m + 1)) (a a' : RhoFloor.Track67.Cube m),
RhoFloor.Track90.normalValue b d (RhoFloor.Track90.ringCell shift (a, x)) =
RhoFloor.Track90.normalValue b d (RhoFloor.Track90.ringCell shift (a', x))) →
b = 0 ∧ d = 0
@RhoFloor.Track90.twisted_ring : ∀ {m : ℕ} (b : RhoFloor.Track67.Cube (m + 2) →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B)
(d : RhoFloor.Track67.Cube (m + 3)),
(∀ (x : RhoFloor.Track67.Cube (m + 2 + 1)) (a a' : RhoFloor.Track67.Cube (m + 2)),
RhoFloor.Track90.normalValue b d (RhoFloor.Track90.ringCell RhoFloor.Track90.twist (a, x)) =
RhoFloor.Track90.normalValue b d (RhoFloor.Track90.ringCell RhoFloor.Track90.twist (a', x))) →
b = 0 ∧ d = 0
RhoFloor.Track90.finite_rows : RhoFloor.Track90.rows 204 =
76519096524054417373482885119673105033627004048136827408380579689115201972898803730956557425365433480160854873263 ∧
512 * RhoFloor.Track90.rows 204 ≤ Nat.choose 512 113 ∧ 2 * 512 + 204 - 113 - 2 = 1113 ∧ 2160964 * 512 < 1113 * 1000000
RhoFloor.Track90.row_upper : ∀ (k : ℕ) {b : ℝ},
0 < b → b ≤ 1 → ↑(RhoFloor.Track90.rowSum k) * b ^ (k + 1) ≤ (1 + b) ^ (k + 1) * (1 + b ^ 2) ^ (k - 1)
@RhoFloor.Track90.row_lower : ∀ {k : ℕ},
1 ≤ k →
∀ {b : ℝ},
0 < b →
b ≤ 1 →
2 * b ^ 3 + b ^ 2 = 1 →
(1 + b) ^ (k + 1) * (1 + b ^ 2) ^ (k - 1) * b ^ 4 ≤ (↑k + 2) * ↑k * ↑(RhoFloor.Track90.rowSum k) * b ^ (k + 1)
@RhoFloor.Track90.selector_stage : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Module RhoFloor.Track67.B V]
[FiniteDimensional RhoFloor.Track67.B V] {s q : ℕ} (f : Fin s → V →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube 2),
s ≤ Module.finrank RhoFloor.Track67.B V →
RhoFloor.Track90.threshold q ≤ s →
∀ i ≤ q,
∃ W,
Module.finrank RhoFloor.Track67.B ↥W = i ∧
(∀ (j : Fin s), RhoFloor.Track67.dim (Submodule.map (f j) W) ≤ 1) ∧
∃ A, (q - 1) * 2 ^ (q - i) + 1 ≤ A.card + i ∧ ∀ j ∈ A, Submodule.map (f j) W = ⊥
@RhoFloor.Track90.paired_selector : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Module RhoFloor.Track67.B V]
[FiniteDimensional RhoFloor.Track67.B V] {s q : ℕ} (f : Fin s → V →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube 2),
s ≤ Module.finrank RhoFloor.Track67.B V →
RhoFloor.Track90.threshold q ≤ s →
∃ W, Module.finrank RhoFloor.Track67.B ↥W = q ∧ ∀ (j : Fin s), RhoFloor.Track67.dim (Submodule.map (f j) W) ≤ 1
RhoFloor.Track90.selector_thresholds : RhoFloor.Track90.threshold 1 = 1 ∧
RhoFloor.Track90.threshold 2 = 5 ∧ RhoFloor.Track90.threshold 3 = 17 ∧ RhoFloor.Track90.threshold 4 = 49
@RhoFloor.Track90.weighted_shear : ∀ {K V T : Type} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : Module K V]
[inst_3 : Fintype T] {d : ℕ} {E L : Type} [Fintype E] [Fintype L] (c : T → K) (w : T → Fin d → V)
(f : E ⊕ L → V →ₗ[K] K) (U : Submodule K V) (budget : ℕ),
(Function.Injective fun x i => (f (Sum.inl i)) ↑x) →
(∀ (t : T), ∃ P, d + P.card ≤ budget ∧ ∀ j ∉ P, w t j ∈ U) →
(∀ (r : Fin d → E ⊕ L),
Function.Injective r → d + (RhoFloor.Track90.lateSet r).card ≤ budget → RhoFloor.Track90.minorSignal c w (f ∘ r) = 0) →
∀ (r : Fin d → E ⊕ L), RhoFloor.Track90.minorSignal c w (f ∘ r) = 0
@RhoFloor.Track90.minor_nonzero : ∀ {K I T : Type} [inst : Field K] [inst_1 : Fintype T] {d : ℕ} [Fintype I]
[DecidableEq I] {m : ℕ} (v : Fin m → I → K),
LinearIndependent K v →
∀ (p : T → Fin d ↪ Fin m) (a : T),
(∀ (t : T), t ≠ a → ∃ j, ∀ (i : Fin d), (p t) j ≠ (p a) i) →
∃ r, (RhoFloor.Track90.minorSignal (fun x => 1) (fun t => v ∘ ⇑(p t)) fun i => LinearMap.proj (r i)) ≠ 0
@RhoFloor.Track90.interpolate_three : ∀ {X : Type} (p : X → RhoFloor.Track67.Cube 3) {P : RhoFloor.Track67.Space X},
RhoFloor.Track90.readyThree p P →
∀ (f : RhoFloor.Track90.Signal 3), ∑ x, f x = 0 ∨ RhoFloor.Track90.triple p ∈ P → f ∘ p ∈ P
@RhoFloor.Track90.prepare_three : ∀ {X : Type} (p : X → RhoFloor.Track67.Cube 3) (S : RhoFloor.Track67.Space X),
1 ≤ S →
(∀ (i : Fin 3), RhoFloor.Track67.coords p i ∈ S) → ∃ P, RhoFloor.Track67.Program S 3 P ∧ RhoFloor.Track90.readyThree p P
@RhoFloor.Track90.pad_observations : ∀ {X : Type} {n : ℕ} [inst : Fintype X] (V : RhoFloor.Track67.Space X),
RhoFloor.Track67.dim V ≤ n →
∃ p,
(∀ (i : Fin n), RhoFloor.Track67.coords p i ∈ V) ∧
RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V) ≤ RhoFloor.Track90.seenBy p
@RhoFloor.Track90.small_support : ∀ {X : Type} [inst : Fintype X] {V S : RhoFloor.Track67.Space X},
1 ≤ S →
V ≤ S →
(RhoFloor.Track67.dim V ≤ 1 → RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V) ≤ S) ∧
(RhoFloor.Track67.dim V ≤ 3 → RhoFloor.Track67.Cost S (S ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V)) 4)
@RhoFloor.Track90.inverse_cost : ∀ {n s : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)},
RhoFloor.Track67.Cost (RhoFloor.Track90.outputs F) (RhoFloor.Track67.inputs n) s →
RhoFloor.Track67.MC ⇑(Equiv.symm F) ≤ s
@RhoFloor.Track90.best_trace : ∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
∃ u W U,
RhoFloor.Track90.traceOK u W ∧
RhoFloor.Track90.directSpan u W U ∧
RhoFloor.Track67.dim W = RhoFloor.Track67.dim (RhoFloor.Track90.outputs F) + RhoFloor.Track67.MC ⇑F ∧
RhoFloor.Track90.outputs F ≤ W ∧ RhoFloor.Track67.inputs n ≤ W
@RhoFloor.Track90.inverse_alternative : ∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
RhoFloor.Track67.MC ⇑(Equiv.symm F) ≤ RhoFloor.Track67.MC ⇑F ∨
∃ V ≤ RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F),
RhoFloor.Track67.dim V < 2 * RhoFloor.Track67.MC ⇑F ∧
RhoFloor.Track67.inputs n ≤ RhoFloor.Track90.outputs F ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V)
@RhoFloor.Track90.two_gate_inverse : ∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
RhoFloor.Track67.MC ⇑F ≤ 2 → RhoFloor.Track67.MC ⇑(Equiv.symm F) ≤ 2 * RhoFloor.Track67.MC ⇑F
@RhoFloor.Track90.joined_mem : ∀ {S : Finset ℕ} {x g : ℕ},
x ∈ RhoFloor.Track90.joined S g ↔ x ∈ S ∨ ∃ a ∈ S, a ^^^ g = x
RhoFloor.Track90.joined_sub : ∀ (S : Finset ℕ) (g : ℕ), S ⊆ RhoFloor.Track90.joined S g
@RhoFloor.Track90.joined_new : ∀ {S : Finset ℕ},
RhoFloor.Track90.closedXor S → ∀ (g : ℕ), g ∈ RhoFloor.Track90.joined S g
@RhoFloor.Track90.joined_closed : ∀ {S : Finset ℕ},
RhoFloor.Track90.closedXor S → ∀ (g : ℕ), RhoFloor.Track90.closedXor (RhoFloor.Track90.joined S g)
@RhoFloor.Track90.joined_le : ∀ {S T : Finset ℕ} {g : ℕ},
RhoFloor.Track90.closedXor T → S ⊆ T → g ∈ T → RhoFloor.Track90.joined S g ⊆ T
RhoFloor.Track90.joined_card : ∀ (S : Finset ℕ) (g : ℕ), (RhoFloor.Track90.joined S g).card ≤ 2 * S.card
@RhoFloor.Track90.joined_double : ∀ {S : Finset ℕ} {g : ℕ},
RhoFloor.Track90.closedXor S → g ∉ S → (RhoFloor.Track90.joined S g).card = 2 * S.card
@RhoFloor.Track90.sums_spec : ∀ {S : Finset ℕ},
RhoFloor.Track90.closedXor S →
∀ (l : List ℕ),
S ⊆ RhoFloor.Track90.sums S l ∧
RhoFloor.Track90.closedXor (RhoFloor.Track90.sums S l) ∧
(∀ x ∈ l, x ∈ RhoFloor.Track90.sums S l) ∧ (RhoFloor.Track90.sums S l).card ≤ 2 ^ l.length * S.card
RhoFloor.Track90.tables_closed : ∀ (l : List ℕ), RhoFloor.Track90.closedXor (RhoFloor.Track90.tables l).toFinset
@RhoFloor.Track90.gates_spec : ∀ {S V : Finset ℕ} {k : ℕ},
RhoFloor.Track90.closedXor S →
RhoFloor.Track90.XorGates S k V → S ⊆ V ∧ RhoFloor.Track90.closedXor V ∧ V.card ≤ 2 ^ k * S.card
@RhoFloor.Track90.prefix_gates : ∀ {S V : Finset ℕ} {k : ℕ},
RhoFloor.Track90.XorGates S k V → ∀ j ≤ k, ∃ P ⊆ V, RhoFloor.Track90.XorGates S j P ∧ V.card ≤ 2 ^ (k - j) * P.card
@RhoFloor.Track90.sums_le : ∀ {S V : Finset ℕ},
RhoFloor.Track90.closedXor V → S ⊆ V → ∀ {l : List ℕ}, (∀ a ∈ l, a ∈ V) → RhoFloor.Track90.sums S l ⊆ V
@RhoFloor.Track90.tables_le : ∀ {V : Finset ℕ},
RhoFloor.Track90.closedXor V → ∀ {l : List ℕ}, (∀ a ∈ l, a ∈ V) → ∀ a ∈ RhoFloor.Track90.tables l, a ∈ V
@RhoFloor.Track90.essential_bound : ∀ {n D q : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)}
{V : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)} {f : RhoFloor.Track90.Signal n},
V ≤ RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F) →
f ∈ RhoFloor.Track90.outputs F ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V) →
2 ≤ D → 1 ≤ q → q ≤ n → RhoFloor.Track90.derivativePass F f D q → D + q + 2 ≤ RhoFloor.Track67.dim V
@RhoFloor.Track90.escape_window : ∀ {n D q : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)}
{f : RhoFloor.Track90.Signal n},
f ∈ RhoFloor.Track67.inputs n →
2 ≤ D →
1 ≤ q →
q ≤ n →
RhoFloor.Track90.derivativePass F f D q →
RhoFloor.Track67.MC ⇑F + 1 < D + q →
2 * RhoFloor.Track67.MC ⇑F < RhoFloor.Track67.MC ⇑(Equiv.symm F) →
5 ≤ RhoFloor.Track67.MC ⇑F ∧
∃ V ≤ RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F),
RhoFloor.Track67.inputs n ≤ RhoFloor.Track90.outputs F ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V) ∧
RhoFloor.Track67.MC ⇑F + 4 ≤ RhoFloor.Track67.dim V ∧ RhoFloor.Track67.dim V ≤ 2 * RhoFloor.Track67.MC ⇑F - 1
```
