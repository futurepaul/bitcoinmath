# Track 53 · Proof draft

The three modules share the namespace `RhoFloor.Frontier.Track53`. The umbrella [`track53_master_capstone`](../../../RhoFloor/Frontier/Track53.lean#L17) states the results as explicit conjuncts. Throughout, a predicate with a natural rank argument means an upper bound. Exact positive ranks are certified by that bound and the failure of the preceding one.

## A3 · Reduction of polynomial points

Let K be any field, R = K[X], L its fraction field, and V a subspace of Lⁿ. The space [`evalSpace`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L24) consists of the evaluations at zero of **all** polynomial points of V. Addition and multiplication by constant polynomials preserve this set. A fixed list of polynomial generators need not suffice. The row [X] has rational rank one and all its polynomial multiples reduce to zero.

For V nonzero, choose a coordinate j nonzero on some vector. Express each entry as a quotient and multiply through by the product of the denominators. Among polynomial points whose j-th entry is nonzero, minimize the trailing degree of this one-by-one minor. If the entire vector vanishes at zero, every coordinate is divisible by X. Dividing the vector by X preserves membership in V and decreases the chosen degree. Thus [`pivot`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L35) finds a polynomial point with a coordinate nonzero at zero. The successful coordinate can differ from j.

Intersect V with the kernel of that coordinate projection. The rational dimension falls by exactly one, by rank-nullity. The new reduced space lies in the old one and misses the successful point. Induction starting from dimension zero proves [`dvr_poly_subspace_eval0_dim`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L76), namely dim over K of the reduced space is at least dim over L of V. Taking the span of t rationally independent rows gives [`dvr_independent_rows`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L105). This uses fraction-field arithmetic with no topology or auxiliary local ring.

### Slices and border

Pair a k-way array T with k vectors by summing `T(a) ∏ᵢ xᵢ(aᵢ)` over index tuples. [`HasSliceRankLe`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L116) means this pairing is zero on a product of subspaces with total codimension at most r. [`SliceDecomposition`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L226) is the explicit sum of at most r terms `uᵢₜ(aᵢ) Bᵢₜ(a)`, where B is unchanged by varying coordinate i.

For [`slice_decomposition_iff`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L329), take the kernel of the matrix with rows uᵢₜ in each mode. The codimension is at most the row count. Splitting the index sum at i factors out the zero pairing with that row, as in [`single_zero`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L236). Conversely, choose a complement of each subspace Vᵢ. Write each standard basis vector as its Vᵢ part plus a linear combination of complement basis vectors. In the pairing on standard basis vectors replace the slots by their Vᵢ parts from left to right. The initial value is T(a) and the final value is zero. Each successive difference is a sum indexed by the complement basis, with coefficients depending only on aᵢ and the remaining factor independent of aᵢ. Telescoping gives exactly the stated slice count in [`sum_of_slice`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L282). Empty sums and empty products retain their ordinary meanings.

[`HasBorderSliceRank`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L122) asks for a polynomial array P with P(0) = T and a dual slice witness over L of cost at most r. For the forward direction of [`borderSliceRank_eq_sliceRank`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L154) reduce each witness subspace as above. The total codimension cannot increase. Lift the chosen reduced vectors to polynomial points. Their pairing with P is zero over L, hence zero over R by injectivity, and evaluation gives the required vanishing over K. In the other direction take the constant array. In [`extend_slice`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L126) the mapped basis columns stay independent under field extension. Expanding in these columns proves vanishing on the extended subspaces.

[`PolynomialSliceDegeneration`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L232) requires a polynomial slice sum equal to XᵉP for some natural e, with P(0) = T. This is the sketch's error term because P − T is divisible entrywise by X. In [`polynomial_slice_iff_border`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L332) map the decomposition into L and absorb the inverse of Xᵉ into each first factor. Conversely the preceding closure result gives ordinary slices, which lift as constants with e = 0. All statements allow k or the common dimension d to be zero.

For [`mod2_borderSliceRank_rigidity`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L174), apply closure over ℚ to the integral array Y = Z + 2G. With at least one mode, Track 47's `mod2_sliceRank_rigidity` bounds the rank of Y modulo two by its rational rank, itself at most the given bound. The reduction of Y equals that of Z. With no modes the witness forces the unique scalar Y to vanish. The empty family then witnesses cost zero in characteristic two.

## A4 · Two exact partition-rank separations

Use four modes of size m+2 with **7 ≤ m**. The low indices are 0 and 1. Let e and f be their indicator functions. Put W = e⊗f − f⊗e and let I be the identity on the m high indices, zero elsewhere. Write
`D(A) = A₁₂ A₃₄ − A₁₃ A₂₄ + A₁₄ A₂₃`.
Here subscripts give the ordered slots of a factor. Expanding the products shows D(W) = 0 and

```text
D(W + tI) = t T + t² E
T = W₁₂ I₃₄ + I₁₂ W₃₄ − W₁₃ I₂₄ − I₁₃ W₂₄ + W₁₄ I₂₃ + I₁₄ W₂₃
E = D(I)
Z = T + 2E
```

These are [`T_m`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L367), [`remainder`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L372) and [`Z_m`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L375). [`deform`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L718) realizes the three products including an optional common scalar. Use t = X for [`HasBorderPartRank`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L400), where the allowed polynomial sum equals XᵉP with P(0) prescribed. For Z over ℚ use t = 2 and scalar 1/2. Modulo two the extra term vanishes. Collecting e at each slot in T gives four singleton terms with alternating signs, with the remaining factor `fᵢ Iⱼₖ − fⱼ Iᵢₖ + fₖ Iᵢⱼ`. This is [`four_upper`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L672). The four kernels of coordinate 0 also witness slice cost at most four by [`slice_four`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L682).

### Covering all seven bipartitions

[`Profile`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L391) counts singleton terms a,b,c,d and pair terms p,q,r for 12|34, 13|24, 14|23. Consider a decomposition of zP over a domain, z nonzero, where a ring map φ to a field sends P to T + tE. We use the identity on a field or evaluation at zero on K[X]. In both cases any row (u,v) has an annihilating pair (x,y) with at least one nonzero image. For the polynomial case [`primEval`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L442) applies the pivot argument to the rational kernel of a single row. Its dimension is at least one.

Suppose the total cost is at most three. With slots 1,2 low and 3,4 high the reduced array is W₁₂ I₃₄. If p = 0 and a+b ≤ 1, interchange the two low slots if necessary. Choose an annihilating pair for the one possible singleton in slot 1, or use (1,0) if none. Contract that slot by the pair and choose low index 0 or 1 in slot 2 so the wedge contraction is nonzero. The resulting high matrix before multiplication by z reduces to a nonzero scalar identity. Its determinant is therefore nonzero in the domain. Multiplying by z preserves that fact, **even if φ(z) = 0**. But all uncancelled terms are outer products, at most three in total. This contradicts rank m by [`big`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L419) and [`low`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L505).

Permuting slots changes the sign if needed. Applying [`cover`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L563) in all six orders gives the following alternatives, two for each pair partition.

| Missing pair | Necessary singleton counts |
| --- | --- |
| p = 0 | a+b ≥ 2 and c+d ≥ 2 |
| q = 0 | a+c ≥ 2 and b+d ≥ 2 |
| r = 0 | a+d ≥ 2 and b+c ≥ 2 |

Thus [`unique_profile`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L580) forces (0,0,0,0,1,1,1), excluding cost two. This proves the lower bounds for the polynomial degeneration and the rational lift in [`plucker_sep_tensor_border_partRank_eq_3`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L727).

For T itself write the 12|34 term as U₁₂ V₃₄. If the high block of U vanishes, fixing the last two slots at 0,1 realizes an identity as a sum of only two outer products. Otherwise fix a high pair on which U is nonzero. T vanishes on four high indices, so the high block of V has rank at most two by solving for it using the two crossed terms. Now fix the first two slots at 0,1. The high identity has rank at most 2+1+1, again impossible. This argument in [`final_pair`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L638) proves [`plucker_sep_tensor_partRank_eq_4`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L702) over every field, including characteristic two. [`part_le_slice`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L750) converts any dual witness to singleton terms by the decomposition theorem, giving [`plucker_slice_exact`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L768). In particular Z has rational partition rank three and binary reduction of partition rank four.

## B1 · Cubical transport

A vertex is a bit string of length d. A cell is a string of fixed bits and free symbols, with dimension the number of free positions. Read the tuple (v₀,…,vₖ) in reverse chronological order relative to the sketch. Scan the positions from left to right. If j free positions have been seen, a fixed bit must equal the current bit of vⱼ. A free position requires different bits in vⱼ and vⱼ₊₁, then increments j. Accept exactly when all tests pass and j ends at k. [`hypercubeFillK`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L31) implements this over 𝔽₂. Induction gives [`hypercubeFillK_support`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L125) and [`hypercubeFillK_vertex`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L141), including the empty string.

[`cubicalBoundary`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L44) sums the coefficients of cofaces obtained by freeing one fixed position. For [`hypercubeFillK_boundary_eq_alt`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L107) induct on d and split the first position. Write δ(a,c) for equality and ε(a,b) for inequality, as binary numbers. At a fixed first bit c the coface that frees it and the first deletion in the remaining boundary combine by `ε(a,b) + δ(a,c) = δ(b,c)`. At a free first position the first two deletion terms combine by `ε(b,c) + ε(a,c) = ε(a,b)`. All other deletions retain the same leading factor and use induction. A vertex has zero boundary. In dimension zero all positive-degree chains vanish and the two endpoint contributions at degree one cancel. This gives the sum of all deletions with no apex.

For a given k-cell each bit position imposes one condition on k+1 bits, either fixing one or requiring a specified pair to differ. Both leave 2ᵏ choices. In the free step of the recursive count the discarded vertex also has arbitrary remaining bits. Splitting tuples by their first bits gives [`hypercubeFillK_exact_usage_pow`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L206), namely `(2^d)^k`. For **1 ≤ k ≤ d** a k-cell exists and every such load divided by that positive number is one. If H is at most the sum over the first vertex of A for every fixed tail, and each A is bounded by the weighted cost of the corresponding chain, sum over the tails, exchange the two finite sums and divide by the common load. This proves `H ≤ ∑ w` in [`hypercube_k_skeleton_congestion_eq_one`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L240). The exact coefficient describes this construction, without optimizing over other fillings.

## B2 · Blocks and congestion

For M positive, k positive and a pseudometric placement q, assume `H ≤ k ∑ⱼ dist(o,q(rep j))` at every center. Route all ordered pairs by valid walks. If each edge usage is at most U, the Cat0 all-pairs inequality for H/k gives [`superleg_usage_ceiling`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L271) with coefficient kU/M. It sums the center inequalities over representatives and applies the triangle inequality along the walks. For S positive edges take U = M²D/S and kM = N. Then [`superleg_block_cancellation_ceiling`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L285) gives ND/S. A bound on total length alone only controls the average edge usage.

[`superleg_exact_certificates`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L327) covers k = 1, 2, 4. On Möbius-16 use representatives ki and the existing walks. [`LadderCert`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L301) checks `k usage(e) ≤ 2M` with equality at edge zero. The k = 1 case uses the upstream certificate and the others use finite kernel computations. For Q₄ the k cosets have free dimensions 4, 3, 2 respectively and M = 2ᵈ. [`shiftLoad`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L314) indexes an active edge by its coset and one-cell, and collects inactive edges under a zero-load case. Each active edge has summed load M by the cube theorem. [`CubeCert`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L319) therefore gives maximum averaged load M/k and coefficient one. Fixed axes carry zero load.

## B3 · Integer fillings

From (x,y,z), forward X adds one to x, Y adds one to y and x to z, and Z adds one to z. For inverse runs [`integrateRun`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L351) negates the forward sum starting at the opposite endpoint. The cochain [`beta`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L363) has X-value z−xy and the other values zero. Substitution in XYX⁻¹Y⁻¹Z⁻¹, XZX⁻¹Z⁻¹ and YZY⁻¹Z⁻¹ gives closed paths with periods −1, −1 and 0 at every basepoint by [`heisenberg_coboundary`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L374).

In [`loopWord`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L370) each letter of `XYxyXYXyxx` is repeated r times, with lowercase indicating inverse steps. The initial commutator ends at (0,0,r²). Its reverse X run contributes `−∑ᵢ₌₀ʳ⁻¹(r²−ir)`. The next X run contributes r³. After Y the point is (r,r,2r²), so the next X run contributes `∑ᵢ₌₀ʳ⁻¹(r²−ir)`. The remaining steps return to the origin with zero contribution. [`heisenberg_loop`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L385) gives length 10r and period r³ for every natural r. [`Fills`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L402) equates boundaries against every integer edge cochain, which includes single-edge tests. Apply it to β and take absolute values. Each face contributes at most its absolute coefficient, proving [`heisenberg_gersten_cochain_cubic_area`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L406) for every finitely supported integer filling. No existence assumption for a particular finite box is needed.

## C1a · A quarter-weight cubic

Here degree ≤ d means every (d+1)-fold additive difference is zero. For a cubic, third differences give a basepoint-independent alternating trilinear form. Track 44 measures its slice rank by the smallest codimension of a subspace on which this form vanishes. This is a single-subspace invariant, distinct from the multiple-mode definition used in A3. Track 23 provides the four-fiber pigeonhole argument. Its general quarter-weight dichotomy alone does not give the required bound two, so we prove the following stronger geometric fact directly.

### Light quadratics

On a finite binary vector space E of size n, [`minimum`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L24) uses Track 48 to give `2^d wt(q) ≥ n` for every nonzero function of degree ≤ d. Call a nonzero quadratic light if its weight is strictly below 3n/8. Its alternating polar map A is nonzero, since otherwise it would be affine. For support points x,y set a = x+y. If Δₐq is nonzero it has weight at least n/2, and `q(1+Δₐq)` is a nonzero cubic at x with weight at least n/8. But counting the two translated supports in [`overlap`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L38) gives

```text
wt(Δₐq) + 2 wt(q(1+Δₐq)) = 2 wt(q) < 3n/4.
```

Consequently Δₐq = 0 and A(a,−) = 0. Thus support differences lie in ker A, as proved in [`light`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L57).

If A(a,b) = 1, every translate of the plane spanned by a,b meets the support, since the four values sum to one. For x orthogonal to a and b, choose a support point w and another of the form w+x+ca+db. Their difference is in ker A. Pairing it with a and b forces c = d = 0, proving [`Light.detect`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L101).

Suppose three light quadratics have polar maps A+B+C = 0. Their kernels cannot span E. Indeed, if a,b lie in ker C and A(a,b) = 1, the A and B rows at these vectors agree. For arbitrary x the vector `z = x + A(b,x)a + A(a,x)b` is orthogonal to both a,b for A and B. Detection puts z in both kernels, so Cx = Cz = 0 for all x, impossible. Thus A vanishes on ker C × ker C. For a in ker C the row A(a,−) already kills ker A and equals B(a,−) on all of E. If the three kernels spanned E we would have ker C ≤ ker A by [`shared`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L131). Cyclically we obtain ker B ≤ ker C, forcing A = 0. Therefore [`common`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L169) supplies a nonzero functional L vanishing on all three kernels. Each support lies in a single level of L and misses the other by [`avoidFiber`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L189).

### Enlarging a zero flat

For a degree-at-most-three f of weight at most a quarter, choose a largest-dimensional affine flat of zeros. A zero exists by the weight bound. Translate this flat to a subspace W and choose a complement V. For v in V the restriction `qᵥ(w) = f(w+v)` is a quadratic because it equals the derivative along v on W. For nonzero v it is nonzero by maximality, since two parallel zero cosets would give a larger flat.

If codimension is at least three then |V| ≥ 8. Each nonzero coset has weight at least |W|/4 and all weights sum to at most |W||V|/4. At most two nonzero cosets can have weight ≥ 3|W|/8. The light nonzero cosets therefore occupy more than half of V. Intersect this set with its translate by one of its elements to obtain distinct a,b with a,b,a+b light, as in [`light_plane`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L201). The fourth difference in directions a,b,x,y for x,y in W gives zero sum of the three polar maps because f vanishes on W.

Choose the common functional L and levels s,t,u missed by the three supports in that order. Pick e in W with L(e) = 1 and set c = s+t+u. The flat

```text
ce + ker L + span{a + (s+c)e, b + (t+c)e}
```

lies in the zero set. The component in W has L-value c,s,t,u on the four cosets 0,a,b,a+b respectively. Its dimension is dim W + 1 by independence of a,b modulo W. This contradicts maximality by [`enlarge`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L240) and proves [`flat_bound`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L296). Restricting the third differences to the original affine flat makes them zero, and the fourth-difference identity allows translation back to zero. This proves [`quarter_weight_sliceRank_le_two`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L361).

For u,v,uv of degree at most three, one of the four functions `(u+b)(v+a)` has weight at most a quarter because the four supports partition the domain. Its third form is that of uv plus a times that of u and b times that of v. The constant contributes zero. This gives [`rm3_product_coset_sliceRank_le_two`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L396) for every number of variables.

## C1b · Elimination and the determinant

[`IsDeg3Program`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L420) specializes the chronological Track 23 program predicate to degree three. The following elimination uses a restriction of the input space instead of a bound on individual gate contributions. Let the circuit have g AND gates and **r ≥ 1** output bits. Put p = max(0,g+1−r). The last g−p columns of the output masks define a linear map on r coefficients with fewer than r target coordinates. A nonzero kernel vector cancels all those columns.

By [`affine_prefix`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L427) the first p gates are simultaneously affine on a linear subspace of codimension at most p. Initially the input wires are linear. At each step the next two operands are affine on the current space. Restrict to the kernel of the linear part of one, costing at most one dimension. That operand becomes constant, so its product with the other remains affine. Earlier wires remain affine on the smaller space. Thus [`affine_combination_prefix`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L469) gives a nonzero combination of outputs affine on this subspace, without a depth bound.

If the program has degree ≤ 3, every output combination is cubic or lower. Its third form vanishes on the subspace for the combination just found. A common lower bound **S ≥ 1** on the ranks for all nonzero coefficient vectors gives S ≤ p, ruling out p = 0. Hence `g ≥ r+S−1 ≥ r+⌈S/2⌉−1`, the two conclusions of [`isDeg3Program_arbitrary_depth_sliceRank_prefix_lb`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L511).

### Full determinant on nine field coordinates

For m ≥ 1 choose binary linear coordinate equivalences for three rows in E = GF(2ᵐ)³ and for the output field. A nonzero coefficient vector defines a nonzero functional λ on the field, by surjectivity of the output equivalence. Write τ for λ applied to the row determinant. The Track 42 contraction theorem gives rank **2m** at every nonzero first row on the **3m**-dimensional row space. We need an estimate on the **9m**-dimensional input space.

Apply the affine-combination argument with r = m. On its subspace W let X,Y,Z be the three row maps. Take A = X(ker Z ∩ ker Y), B = Y(ker Z), C = Z(W). Rank-nullity along this filtration and injectivity of the three maps together give dim W = dim A + dim B + dim C. For x in ker Z ∩ ker Y and y in ker Z, the second difference of the affine restriction at z in directions x,y equals τ(Xx,Yy,Zz) by multilinearity. Thus τ vanishes on A × B × C by [`flag_bound`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L590).

If any of the three spaces is zero the dimension sum is at most 6m. Otherwise fix a nonzero element of A. Its contraction has kernel dimension m and maps B into the annihilator of C, of dimension 3m − dim C. Thus dim B + dim C ≤ 4m. Permuting the roles gives the other two bounds. Summing and dividing by two proves [`row_bound`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L540). So W has codimension at least 3m, and `g ≥ 4m−1 ≥ ⌈5m/2⌉−1` by [`galois_det3`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L638). This argument imposes no degree bound on intermediate wires. The improvement over m+3 grows linearly in m and hence in the input length 9m.

## C3 · Degree on the rigidity image

For any finite list of directions the following holds by [`ball`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L667). If f has degree ≤ d and vanishes on all subset sums of size at most d, it vanishes at the full sum. Induct on the indexing set. Remove one direction v and apply induction to f on the remaining list. The derivative along v vanishes on all sums of at most d−1 of the remaining directions by comparing with the sums including v. Apply induction to that derivative. At d = 0 every first derivative vanishes directly. Empty lists and repeated or zero directions are allowed.

[`f2Degree`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L692) is the least difference degree. For N × N binary matrices the indicator of a point A at B is the product over entries of `1+Aᵢⱼ+Bᵢⱼ`. Summing point indicators weighted by P(A) proves by [`degree_spec`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L694) that a finite degree always exists and is attained. [`RigidityImage`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L720) consists of a rank-at-most-r matrix plus a matrix with at most s nonzero entries. The rank bound is equivalent by matrix factorization to a product through r coordinates.

Suppose **r < N**, P is nonzero and vanishes on this image, and its degree d is at most r+s. Split an arbitrary M into single-entry matrices. In any subset of at most d entries, put up to r entries in a first sum and the rest in a second. The first has rank at most r by factoring through the selected positions, and the second has support at most s by [`atom_bound`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L725). Thus all such subset sums lie in the image. Applying the derivative lemma gives P(M) = 0, a contradiction. This direct argument proves [`avoid_isRigidityGen_min_deg_ge`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L748) without a change of basis. It also covers s = 0. If the image is full, the nonzero hypothesis cannot hold. For N > 0, [`valiant_min_degree`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L765) substitutes `r = ⌊N/4⌋` and `s = ⌊N²/16⌋`.

For [`sylvester_hadamard_f2_rank_eq_log`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L774) take the binary dot-product matrix indexed by k-bit words. It factors as BBᵀ with B listing all words. The k unit words give an identity submatrix, so its rank is exactly k even at k = 0. The associated signs have orthogonal rows because every nonzero binary functional takes each bit equally often. The Lean rank assertion concerns the binary matrix.

## C2 · Immunity

For positive t, [`HasAI`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L792) requires a nonzero degree-at-most-t function vanishing on one color and excludes every nonzero function of degree at most t−1 vanishing on either color. For z+uv and x₀+x₁+x₂x₃ take the predicate itself for the upper bound. In [`quadratic_ai`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L800) let a,b be the two product directions and z a direction toggling the output. The zero fiber contains 0,a,b,a+b+z and the one fiber contains their z-translates. For any affine function vanishing on one fiber, summing the four values shows its linear part kills z. Translation by z then gives vanishing on both fibers. This proves [`gate_ai_two`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L831) and [`goldreich_ai_two`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L840).

For [`maj5_ai_three`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L870) the product of the first three coordinates vanishes on the zero fiber. Each fiber contains the radius-two Hamming ball around its constant word. Translate that word to zero and apply the subset-sum lemma to the five single-coordinate directions of an arbitrary input difference. A quadratic vanishing on that ball vanishes everywhere. Finally [`ai_ge_three_submodular_threshold`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L895) reduces `k−t/2 < k−1` over the rationals to `2 < t`, equivalent to `3 ≤ t` for natural t. This establishes the numerical threshold. It does not construct hypergraphs meeting expansion conditions.

## A1 and A2d · Formal and Boolean identities

Over 𝔽₂, [`frobenius_mod_boolean`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L906) proves P²−P belongs to the ideal generated by Xᵢ²−Xᵢ. Constants satisfy the identity and squaring is additive. For the multiplication step use `(PX)²−PX = X²(P²−P) + P(X²−X)`. Evaluation of a square agrees with evaluation of P at every binary point, while its formal partial derivatives are sums of two identical terms. This is [`frobenius_sq_formal_grad_zero`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L923).

For [`mod3Adder`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L930) let p = (a+b)(c+d), q = ac and r = bd. Return (a+c+p+q, b+d+p+r) with all bit arithmetic binary. [`mod3_adder_3and_deg2`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L940) checks the nine input pairs with ab = cd = 0. The two output bits are disjoint and represent the sum modulo three under the encoding (a,b) ↦ a+2b. Each component has degree at most two by construction and its second difference in the a and d directions is one. This certifies a local three-product construction with exact degree two. It does not give a lower bound on the number of products or a global constant-degree polynomial-calculus derivation.

## Scope

**WL53-A is open** for the projective invariant beyond the restricted program model. **WL53-B is open** for semantic fillings beyond the polylogarithmic regime. **WL53-C is open** for a non-polynomial white-box avoidance algorithm. No complexity-class separation follows from these statements.
