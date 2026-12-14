# Track 48 proof draft

All scalars are binary. A degree bound means vanishing of all iterated additive differences one order higher. The top form of a degree-at-most-`d` function is its order-`d` difference at zero. This difference is independent of the base point. The product rule at the sum of the two degree bounds gives the exterior product of top forms. Positive-degree exterior squares vanish.

## 1. Contractions and rigidity

### T48.1–3

`curryIter` composes left contraction by the head with contraction by the tail. The target degree is the first summand in `n+m`, so recursion on `m` is definitional. Whenever degree arithmetic permutes summands, `finCongr` reindexes the arguments. The wedge derivative splits a first contraction into two wedges.

1. For factors of degrees `a,b` with `m < a,b`, both residual factors stay positive. Induction and addition of partition decompositions give at most `2^m` products. At zero contractions the original wedge itself supplies the single term.
2. For degrees `k,p` with `1 ≤ p < k`, add the endpoint `A(v)B` to the contracted wedge. At `p=1`, the zero-form contribution cancels. In the induction step one branch has both degrees above the remaining contraction count, and the other has a smaller endpoint problem. The total is `2^p−1`.
3. At equal degrees `k ≥ 2`, commute the first branch to put its smaller degree last. Apply the previous estimate twice. Adding both endpoints `B(v)U + U(v)B` leaves at most `2(2^(k−1)−1) = 2^k−2` products.

Contract the mixed syzygy by any `p`-tuple. The contracted total vanishes. The estimates above express `∑ Aᵢ(v)Bᵢ` with at most `(2^p−1)s + 2^p r` products. Every extra term has its own factorization with both degrees above `p`. The strict rank gap forces every coefficient to vanish. Extensionality gives the result for all forms. An empty extra family gives T48.2.

### T48.4

For a single form the equal-degree identity rules out `B(v)=0, U(v)=1` under the threshold `2^k−1`. The earlier `form_collinear` lemma now yields `U=0` or `U=B`. Rank positivity and the vanishing square identify the kernel with the line spanned by `B`. For a cubic every nontrivial product has degrees one and two up to commutation. A degree-one factor dies on a hyperplane. Subadditivity gives slice rank at most partition rank, and the converse follows from the existing slice-to-product bound. Thus the cubic threshold is seven.

For a family write `T(v)=(τᵢ(v))`, `U(v)=(uᵢ(v))` and `Lτ(c)=∑ cᵢτᵢ`, with `Lu` defined similarly. Rank positivity makes the original forms independent. A functional killing all `T(v)` would give a zero combination of the forms, so these evaluations span the coefficient space. Choose an evaluation basis and let `M` send each chosen evaluation to its corresponding `U(v)`.

Set `D = Lu + Lτ ∘ M` and `a=2^k−2`. The endpoint estimate bounds the partition rank of `Lu(T(v))+Lτ(U(v))` by `as`. On the chosen basis this bounds `D`, hence `D(c)` has rank at most `as²` for arbitrary `c`. Adding the two expressions at `T(v)` yields `Lτ(M(T(v))+U(v))` with rank at most `as(s+1)`. The hypothesis forces `M(T(v))=U(v)`. The rows of the matrix of `M` now express the `uᵢ`. Applying the bound on `D` to the coordinate vectors forces the difference of every row and corresponding column to vanish.

The linear map from upper-triangular coefficient arrays reflects entries across the diagonal and sends the resulting symmetric matrix to its combinations of the `τᵢ`. Diagonal terms die and off-diagonal terms cancel in pairs. Independence proves injectivity and interpolation proves surjectivity onto the kernel. The number of upper-triangular slots increases by `s+1` from size `s` to `s+1`, giving `s(s+1)/2` even for the empty family.

### T48.5, T48.5b and N48.1

Use the diagonal function on tuples of labels, equal to one exactly when all entries coincide in a specified finite set `S`. A split function is the product of two functions reading complementary nonempty sets of slots. Orient every split so the first slot is on the left. Let `A` index the terms whose left side reads only the first slot. For each label form its vector of left evaluations indexed by `A`. Choose a largest subset `T ⊆ S` with vector sum zero. The vectors on `S ∖ T` are independent, since a nonzero binary dependence would enlarge `T`. Thus `|S| ≤ |T|+|A|`.

Sum over first labels in `T`. All singleton terms disappear and the remaining terms still split on the tail. The diagonal becomes the diagonal for `T`. Induction on arity proves the lower bound. At arity one there are no proper splits. Empty label sets cost nothing.

Each exterior product restricted along label maps expands by shuffles into at most `M = binom(k,⌊k/2⌋)` such split functions. Index the terms by the original product and its shuffle. The diagonal estimate gives `|S| ≤ M × partRank`. For the simplex construction label blocks by a binary vector of length `s` and a copy index in `Fin (T M)`. Each block contributes the determinant of its `k` coordinates, weighted by the corresponding label bit. On slot-specific coordinate vectors the determinant matrix is diagonal. Any nonzero coefficient vector has a one at some index `j`. All `T M` copies of the unit label at `j` are active. This proves the target rank after cancelling the positive `M`.

For the divided power, evaluation on four arguments proves the addition identity with cross term `A ∧ B`. The Plücker identity gives zero on each blade. With the first two blades `A,B` and tail sum `C`, the divided power equals that of `C` plus `(A+C) ∧ (B+C)`. Two-step induction gives the floor bound.

For N48.1 let `a,b,c,d,e,f` be the minors in order 01, 02, 03, 12, 13, 23. The three forms are `c+d, b+c+e, f` and the witness is `b`. The relation `af+be+cd=0` forces `b=0` on their common zeros. Evaluations on the four coordinate pairs 12, 13, 23, 02 prove independence of the three forms together with the witness.

## 2. Exterior ideals and obstructions

### T48.6

Work in the coordinate exterior algebra. `RegularQ` measures the matrix rank of every nonzero combination of quadratic symbols. Injective reindexing preserves the lower bound, by extending coefficients by zero. Restricting to a linear subspace of codimension `c` costs at most `2c` in matrix rank.

At rank `2(d+p−1)r+2` the Track 39 theorem puts every homogeneous degree-`p` syzygy on square-free `d`-fold products in its trivial relation submodule. For `p<2` this is zero. Otherwise, projection to any coordinate gives a sum of generators times degree-`p−2` coefficients. Lean proves this by span induction on the two generator types. This is the universal ideal theorem for positive `d`.

The disjoint pullback uses the singleton case on finite subfamilies. Remove `i` from the multiplying set `S`. With `y` the original coefficient times the remaining symbols, write the given membership as a relation on `{i} ∪ T` whose coefficient at `i` is `y`. The singleton result puts `y` in the enlarged ideal. Induct on the smaller multiplying set, weakening the bound. The empty case is the original membership. The low-degree convention makes ideal membership mean zero below degree two.

### T48.7 and its degree-five counterpart

Fix three directions `x,y,z`. For each pooled quadratic cut the three partial linear forms in those directions. In a generator `A ∧ (B ∧ H)` of the error space, `A,B` belong to the pool and `H` is any two-form. The terms with one argument entering `A` vanish on the cut. With none entering it the residual cubic is `A` wedged with a linear form. With two entering it each term is a scalar times `B` wedged with a partial of `H`. Group these by pooled quadratic. Span induction gives one linear form per pool entry for the whole error. Cut these as well.

For each cubic pair use the six partials given by the three pairs of directions in each cubic. The only surviving terms are the two endpoints. Their total vanishes after the common cuts, proving the slice bound `6n+4r`. In degree five, contract by two directions. The generators have a linear third factor. Each outer quadratic leaves its own residual linear coefficient or contributes a scalar times the inner product. Two partials per pooled quadratic, one final form per entry and three partials per mixed pair fit the same bound.

### W48A

Take the three full-rank alternating forms from the existing Galois family in dimension `6R` and lift them to Boolean quadratics `a,b,c`. Use the three functions
`P=ab`, `Q=1+b+c+ac`, `H=a+b+bc`.
Binary evaluation gives `P²+QH=a`. The fourth derivatives of the three functions are the three pair wedges. The existing pair-independence result applies at minimum matrix rank eight. This proves exact degree four initially. Every cut of codimension at most `3R−4` retains rank at least eight. A representation of `a` by a constant and these operands on that cut would have all three coefficients zero by the same derivative test. A constant restriction of `a` contradicts the surviving rank of its polar form.

## 3. Degree-eight programs

### Exact lifting

For a pool of quadratic functions on a subspace, `PairRep W Q p f` means
`f = ∑_{|I|=2} a_I ∏_{i∈I} Qᵢ` on `W`, with coefficient degrees at most `p`. The coefficients themselves live on `W`. This representation adds, restricts and permits multiplication of a degree-zero representation by a bounded-degree function.

If the sum has degree at most `p+3`, its degree-`p+4` symbol gives a two-fold syzygy. At rank `2(2+p−1)r+2` use the full Track 39 relation submodule. For `p ≥ 2` lift a degree-`p−2` multiplier symbol to a function `g` of that degree bound. The two generator types lift as follows.

- For `i ∈ I`, put `gQᵢ + g` in slot `I`. Multiplication by the slot product gives zero because `Qᵢ²=Qᵢ`.
- For a triple `J` with marked `u,v`, put `gQᵤ` and `gQᵥ` in slots omitting the corresponding index and add the two arrays. Their contributions are equal and cancel.

Span induction lifts the entire symbol array to an exact identity, also covering the zero submodule below degree two. Add this identity to the original coefficients. The represented function stays unchanged and every coefficient loses its top form. At positive `p` this lowers the coefficient bound by one. At zero the coefficients vanish. A finite basis identifies any current subspace with a coordinate space. Pulling back the bilinear rank through an injection uses restriction to its range and a dual equivalence. This justifies every change of space in the argument.

### Pivots and the two passes

Suppose `∑ AᵢBᵢ + z` has degree at most `p+2` with degrees `(p,3)` for `p=3` or `2`, and `z` has a pair representation of coefficient degree `p−1`. Taking the top derivative gives exactly the error space of the preceding contraction lemmas. When the leading top form of `A₀` is nonzero, evaluate at a tuple on which it is one. The evaluation vector `a` has `a₀=1`. In equal degree take `b` from the second forms on the same tuple, and in mixed degree take `b=0`. The bounds give a cut making `L = ∑ aᵢBᵢ + ∑ bᵢAᵢ` quadratic. The Boolean identity used in Lean is

```text
∑ AᵢBᵢ = L A₀ + (∑ aᵢbᵢ) A₀ + ∑_{i>0} (Aᵢ+aᵢA₀)(Bᵢ+bᵢA₀).
```

The middle summand belongs to the earlier span. If the first top form already vanishes, keep the lowered operand at `p=3`. At `p=2` cut one affine linear part to make the operand constant and absorb its product into the span. In either case the remaining sum with the same `z` retains the required degree bound by cancellation. Induction spends at most `3n(n+1)+4nr` per pass.

For a relation `f` of global degree at most four, let `A,B` be cubic-span operands and `z=f+∑ AᵢBᵢ` have a degree-four pair representation. Its actual degree is at most six. Drop the coefficient bound from four to three to two. The first pass produces an earlier-span term and `n` products of degrees `(2,3)`. Hence `z` has degree at most five on the new space, and its coefficient bound drops to one. The second pass gives products of degrees `(2,2)`. Now `z` has degree at most four and its coefficients drop to constants. Writing `C(n,r)=6n(n+1)+8nr`, the initial rank requirement `2(C(n,r)+5r)+2` covers all four drops after restriction.

### Chronological preservation and accounting

For each prefix `k` let `G(k)` be the good-wire affine span strictly below `k`. For a finite pool `S`, the space `PoolRep W (G k) S` is generated by this span, products of two entries already in this span, and functions vanishing on `W`. Squares are absorbed into `G(k)`. Thus every represented function agrees with an element of `G(k)` plus a constant-coefficient pair expression. Conversely such expressions belong to the space when the entire pool is available.

For any monotone family `G` such that every pool entry belongs to some common `G(k)`, if rank falls below `2(ar+b)+2`, pick a nonzero combination witnessing failure. Its bilinear rank is at most `2(ar+b)+1`. An isotropic subspace costs at most `ar+b+1` dimensions and one more linear cut removes the affine tail. The resulting combination is constant. Among participating entries choose one with maximal least prefix of membership in `G`. Substitute it using the others and the constant. Whenever a prefix could use the removed entry it can also use every replacement. The square of the pivot reduces to the pivot itself in the earlier span. Induction on strict subsets terminates, preserving every earlier representation. The potential
`P(a,b,r)=ar(r+1)+2(b+2)r`
decreases by exactly twice the allowed drop cost.

Induct on the wire prefix. Maintain coverage of every shorter prefix for all globally degree-four-or-lower affine combinations. When a leading wire is good, subtract that single wire. For a bad wire retain only bad terms from a combination using it, giving a degree-at-most-four relation led by that wire. Fix just one such relation if any exists. Subtraction of it clears the leading coefficient of every relevant combination. Where none exists, no combination in the required degree range uses the wire.

At bad index number `j+1`, the chosen relation contains `n ≤ j+1` products of earlier quartic-or-lower factors. Peel the old pool first. Use previous coverage on each factor `U,V`, obtaining span elements `A,B` with constant-coefficient pair errors. The identity `UV+AB=(U+A)V+(V+B)A` gives precisely the required degree-four pair representation. Apply the two passes and adjoin the resulting at most `2n` quadratic restrictions. All new operands remain globally in the good span. Earlier representations are preserved.

Write `L(j)=j(j+1)`, `Φ(r)=P(8t+5,6t(t+1),r)`, `H=C(t,L(t−1))`. At `j` bad wires, codimension `D` and size `r`, the invariant is

```text
r ≤ L(j)
2D + Φ(r) ≤ Φ(L(j)) + 2jH
2D ≤ Φ(L(j−1)) + 2jH.
```

Subtraction on counts is truncated. A peel to size `u ≤ r` pays for itself by the potential difference. Before a new step `u ≤ L(t−1)`, so the rank threshold suffices and the cascade costs at most `H`. Adding at most `2(j+1)` entries increases the potential by at most `Φ(L(j+1))−Φ(L(j))` by expansion of the quadratic. This proves both inequalities including an idle step. The final peel uses `a=1,b=0`. The doubled cost is at most

```text
Φ(L(t−1)) + 2tH + P(1,0,L(t)) ≤ 2(6t⁵ + 9t⁴ + 4t³ + 7t² + 4t).
```

Lean checks zero separately and expands the successor case. The final rank `2r+2` makes every degree-zero pair expression of actual degree at most three vanish. Thus every globally degree-at-most-three combination agrees with a good-wire combination of the same prefix on the final subspace.

### Rebuilding and extraction

Apply prefix elimination separately to the two earlier affine operands certifying each good gate. Truncate the resulting masks to the gate prefix, using the support bound. Set the other gates to zero. Induction on wires gives agreement for good wires and zero at bad gates, and every new wire has restricted degree at most three. In the quotient modulo degree two, every new class is an old restricted class or zero. Restriction is linear on the quotient and cannot increase the original dimension. Elimination at the full prefix transfers every required output.

The existing degree-three one-cut lemma spends at most that quotient dimension and expresses all remaining polar forms in a common family of size `3150 × mcSize`. The affine constants disappear under polarization. The two existing extraction theorems give the claimed rank bounds at size `n` or `⌊n/2⌋` reduced by the integer square root of the combined budget. The squaring case uses the off-diagonal extraction lemma.

## 4. Supports and matrix products

### Weight, fibres and rank floors

For a nonzero degree-at-most-`d` function the support has size at least `2^(dim E−d)`. A nonzero constant has full support. A nonzero first difference has degree one less and its support injects into two copies of the old support, by choosing the nonzero endpoint and recording which endpoint was used. If every first difference vanishes, reduce to the constant case. Above the ambient dimension nonemptiness suffices. Applying this to `∏(1+qᵢ)` proves the binary Warning bound. A function supported on a linear subspace therefore costs at least the codimension, and a point mass costs the full dimension.

A floor `a` on a set means every nonzero function supported there has degree bound at least `a`. If a degree-`d` function on a product has first-coordinate support in that set, any nonzero second-variable fibre has degree at most `d−a`. First restrict at a nonzero point to see `a ≤ d`. For positive `a`, take `d−a+1` differences in second-variable directions. For each fixed second coordinate the resulting first-variable function has degree at most `a−1` and the same support constraint, hence vanishes. At zero floor use ordinary affine restriction.

For matrices of rank at most `k`, pick a support point `A` of maximal rank `j`. Choose complements to its kernel and image. Perturb by an arbitrary map from the kernel into the image complement, extended by zero on the chosen domain complement. A nonzero perturbation increases rank because the original image is retained and a new independent vector appears. The function on the perturbation space is a point mass. Its degree costs `(n−j)(m−j) ≥ (n−k)(m−k)`. For the upper witness set all rows from index `k` onward to zero by multiplying the corresponding entry indicators. This yields degree at most `n(m−k)` and settles rank zero.

### Exact boundaries and rectangular lifting

At rank at most one the nonzero pattern is a rectangle by the two-by-two minor identities. Pick a support matrix with inclusion-maximal pattern. For a nonempty rectangle list its used rows and columns by two length-`n` sequences covering their ranges, possible since `m ≤ n`. Multiply by the `n` paired entries. Any surviving matrix contains the whole rectangle, hence equals the chosen point by maximality. The point-mass cost gives `d+n ≥ mn`. An empty maximal pattern is already a point mass.

For rank below `m` the proof uses a relative statement on tuples of `m` vectors in `E`. Given `W` with `dim W + m ≤ dim E`, a function supported on tuples dependent modulo `W` and of degree strictly below `dim E−dim W` vanishes. Induct on tuple length. At zero length there is no support. Fix a first vector `b` outside `W` and enlarge `W` by its span. Shearing any tail slot by `b` preserves the relative span. For positive degree the corresponding first difference on the tail is supported on dependent tails and has degree one lower. Induction makes it zero.

The top tail derivative is independent of the fixed first vector. The shear identities therefore annihilate its first direction in each individual slot for all `b` outside `W`. Any vector inside `W` is a sum of two outside vectors. Linearity and decomposition by slots kill the full top tail derivative. The tail degree has now dropped, so induction also kills the original fibre outside `W`. In degree zero the empty-tail case is immediate and a nonempty tail leaves enough dimension for induction. Remaining first-variable fibres are supported inside `W`, contradicting the subspace floor if nonzero. Apply the relative result to the rows with `W=0` for the rank-`m−1` boundary.

For a new column split off that column. If the old matrix reaches rank `k` at a support point, the new-column fibre there is supported on its column space. The old floor plus the codimension `m−k` gives the claimed degree. Otherwise all old matrices on support have rank at most `k−1`. The second assumed floor suffices since `m ≤ n`. The row-zero witness supplies the upper bound.

### T48.9–10 and W48B

Let `V` contain the support of a nonzero degree-at-most-`d` function on the packed pair. Write `D` for the dimension of the span of the constant one and product entries on `V`, minus one. Distinct product outputs give distinct evaluation functionals. For a nonempty family of distinct outputs, adding a binary multiple of one fixed evaluation embeds the family times the binary field in the full dual. The value on the constant recovers that multiple. Thus there are at most `2^D` distinct outputs in the family.

Pick a support pair with maximal first-matrix rank `j`. The fibre degree bound deducts its determinantal floor `a(j)`. Vary the second matrix from the chosen point by columns in a complement of the first kernel. This space has dimension `nj`, and multiplication separates its points. Minimum weight and the evaluation count give `nj ≤ d−a(j)+D`. Hence any common lower bound on `a(j)+nj` bounds `D+d`. With `a(j)=(n−j)²`, completing the square gives `⌈3n²/4⌉`. With `n ≤ 3` every proper rank is a proved boundary, so `a(j)=n(n−j)` suffices, including the trivial full-rank floor. Use the common-zero mask for the stated variety inequalities.

Pack the first `cn` row entries in pairs using `x+y+xy` and leave a singleton when needed. Two-step induction yields exactly `⌈cn/2⌉` equations with total degree budget `cn`. Their zero set forces the first `c` rows to vanish. The surviving output coordinates give the upper dimension bound. Padded arbitrary lower rows with second matrix the identity supply enough distinct outputs for equality. At `c=n` the mask witnesses degree at most `n²` on the zero-product locus. For `n ≤ 3` the sharp support bound and zero output dimension give the reverse inequality.

The umbrella introduces no new premises. Its conjunction is constructed directly from all 36 component theorems.
