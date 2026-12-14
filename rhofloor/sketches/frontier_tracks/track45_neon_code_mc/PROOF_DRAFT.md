# Track 45 · Proof draft

This is a guide to `track45_master_capstone` [L22](../../../RhoFloor/Frontier/Track45.lean#L22). Its numbering below follows the conjunctions in order. All dimensions and tensor ranks are over F₂. The three fields used for the coding estimates refer only to alphabet sizes. The encoders are binary-linear.

## Models and coordinates

`encode` [L29](../../../RhoFloor/Frontier/Track45WalshUpgrade.lean#L29) identifies bit vectors with `V n = Fin n → ZMod 2`.
`blocks` [L47](../../../RhoFloor/Frontier/Track45WalshUpgrade.lean#L47) splits the 3k coordinates into three consecutive blocks, including the equality cast on their length. `fieldVec` [L53](../../../RhoFloor/Frontier/Track45WalshUpgrade.lean#L53) uses Track 38’s `gf2Basis` for k ≥ 1. `trGF2kTripleMul` [L58](../../../RhoFloor/Frontier/Track45WalshUpgrade.lean#L58) evaluates the ordinary algebra trace of the product of the three decoded field elements and returns one bit.

`progWireDepth` [L420](../../../RhoFloor/Frontier/Track45CodeMC.lean#L420) assigns primary inputs depth zero. Each AND has depth one plus the larger of the depths of its two affine operands, each computed from the selected mask positions. `size_layers` [L486](../../../RhoFloor/Frontier/Track45CodeMC.lean#L486) counts *all* program gates at depth at most two. `gate_access` [L518](../../../RhoFloor/Frontier/Track45CodeMC.lean#L518) extends each gate’s operand masks through subsequent gates by zero padding. When `oneLinear` [L436](../../../RhoFloor/Frontier/Track45CodeMC.lean#L436) holds, it places a primary-affine operand on the right, swapping the operands when necessary. `layer_one` [L588](../../../RhoFloor/Frontier/Track45CodeMC.lean#L588), `layer_two` [L598](../../../RhoFloor/Frontier/Track45CodeMC.lean#L598) and `out_expand` [L608](../../../RhoFloor/Frontier/Track45CodeMC.lean#L608) then give the two-layer normal form

- Each first-layer value is a product of two affine forms.
- A second-layer operand is an affine form plus a masked sum of first-layer values.
- An output is another expression of this latter kind plus a masked sum of second-layer values.

No claim depends on gates being listed in layer order. `IsDeg3Program` [L620](../../../RhoFloor/Frontier/Track45CodeMC.lean#L620) requires the fourth differences of every wire to vanish. `program_of_anf` [L1604](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1604) proves that the Track 38 hypothesis of ANF degree at most three on each wire suffices, by peeling three coordinates from a monomial and then taking linear combinations.

## 1–2 · Rank geometry and additive shortening

`cube` [L244](../../../RhoFloor/Frontier/Track45CodeMC.lean#L244) is the polar of the directional difference. Swapping two directions leaves it unchanged. Two equal directions give zero. `High` [L248](../../../RhoFloor/Frontier/Track45CodeMC.lean#L248) requires these slices to be bilinear and to have rank at least 2k in nonzero directions.

For a form B vanishing on U × U, the image of B restricted in the first argument to U lies in the annihilator of U. Its kernel embeds in the kernel of B. Rank-nullity gives
`2 dim U + rank B ≤ 2 dim V` in `iso_bound` [L185](../../../RhoFloor/Frontier/Track45CodeMC.lean#L185).
For a nonzero u in a totally isotropic U, use B = T(u,−,−). This gives dim U ≤ 2k. At equality, if a nonzero u in U were radical for T(w,−,−) on U with w outside U, symmetry and alternation would make U + span(w) isotropic for T(u,−,−). Its dimension exceeds 2k, a contradiction. This proves `maximal_isotropic_rigidity` [L205](../../../RhoFloor/Frontier/Track45CodeMC.lean#L205), including the zero-subspace case.

For an encoder into m blocks of b bits, let q = 2^b. Every column has kernel size at least M/q on a message space of size M. `column_bound` [L48](../../../RhoFloor/Frontier/Track45CodeMC.lean#L48) clears denominators and `plotkin` [L66](../../../RhoFloor/Frontier/Track45CodeMC.lean#L66) sums over columns and messages. Counting the M − 1 nonzero messages gives
`M(qd − (q−1)a) ≤ qd` on a active columns, with natural subtraction. `shorten` [L95](../../../RhoFloor/Frontier/Track45CodeMC.lean#L95) takes the kernel of the projection onto the other m − a columns. Its dimension is at least K − b(m − a). Thus `shortened_additive_plotkin` [L118](../../../RhoFloor/Frontier/Track45CodeMC.lean#L118) gives

```text
a = min(m, ⌊(qd − 1)/(q − 1)⌋)
2^max(0,K − b(m − a)) · (qd − (q − 1)a) ≤ qd.
```

The logarithm in `shorten_log` [L128](../../../RhoFloor/Frontier/Track45CodeMC.lean#L128) needs a positive gap. Using the untruncated cutoff additionally needs a proof that the cutoff fits in m. Both applications below obtain that fact from the general first-layer bound in item 11.

## 3–4 · Slice ranks and the two bilinear-linear codes

For the tripartite form t, `NoZeroPairs` [L296](../../../RhoFloor/Frontier/Track45CodeMC.lean#L296) asks that for each nonzero x,y there be a z with t(x,y,z) ≠ 0. For fixed nonzero x, the map y ↦ t(x,y,−) is injective into a dual space of the same dimension and hence surjective. Repeating with y fixed proves `division_iff` [L298](../../../RhoFloor/Frontier/Track45CodeMC.lean#L298). In the trace example multiplication by a nonzero product is invertible, and the trace of the separable finite extension is a nonzero functional. This supplies `trace_division` [L396](../../../RhoFloor/Frontier/Track45CodeMC.lean#L396) even for even extension degree. No step assumes Tr(1) = 1.

`cube_triple` [L311](../../../RhoFloor/Frontier/Track45CodeMC.lean#L311) expands the six permutations. If the first block of w is nonzero, a radical vector of its slice with first block zero must have both remaining blocks zero, by testing against vectors in the other blocks. `cross_radical` [L323](../../../RhoFloor/Frontier/Track45CodeMC.lean#L323) also treats the second and third blocks. Projection to a nonzero block of w therefore embeds the radical into k bits. Rank-nullity proves `tripartite_high` [L351](../../../RhoFloor/Frontier/Track45CodeMC.lean#L351). The general hypothesis is a lower bound. It does not assert equality for arbitrary division tensors.

Write aᵢ,bᵢ for the linear parts of first-layer operands. `bilinear_collapse` [L751](../../../RhoFloor/Frontier/Track45CodeMC.lean#L751) collects third differences as those of a sum of aᵢ bᵢ cᵢ. The cᵢ vanish on the joint kernel U of the second-layer linear multipliers, with dim U ≥ 3k − m₂. Hence U is totally isotropic and m₂ ≥ k.

`rank_weight` [L166](../../../RhoFloor/Frontier/Track45CodeMC.lean#L166) bounds a sum of active contributions by twice their number. Each contribution is killed in its first argument by two linear equations. Taking their joint kernel and using rank-nullity proves the bound without assuming that the individual terms have disjoint support.

`bilinear_codes` [L927](../../../RhoFloor/Frontier/Track45CodeMC.lean#L927) implements two uses of that argument.

1. On U, only the pairs (aᵢ(w),bᵢ(w)) matter. An inactive pair contributes zero. An active term satisfies the two-equation bound by `det_cost` [L780](../../../RhoFloor/Frontier/Track45CodeMC.lean#L780). Every nonzero message has block weight at least k, so the encoder is injective.
2. If m₂ = k then dim U = 2k. Restrict both arguments of an outside slice to U. Only cᵢ(w) times the first-layer polar remains. Rigidity gives rank 2k, so the binary map w ↦ (cᵢ(w)) has kernel exactly U and image dimension k, with distance at least k.

`bilinearLinearDepth2_codeMC_plotkin_all_k` [L972](../../../RhoFloor/Frontier/Track45CodeMC.lean#L972) applies the first code with b = 2 and a = ⌊(4k−1)/3⌋. Substitution of dim U ≥ 3k − m₂ and m₂ ≥ k gives `20k ≤ 6m + 3⌊log₂(4k)⌋ + 6`.
The finite-size conclusion in `bilinearLinearDepth2_beyond` [L1625](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1625) needs more detail. If m < 3k and m₂ = k, the second code forces 2^k ≤ 2k, impossible for k ≥ 3. If m₂ > k, use the exact integer cutoff at k = 4, and `log_estimate` [L1610](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1610) for k ≥ 5. The remaining k = 3 case is item 5. `tripartite_codeMC` [L1668](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1668) uses precisely the first no-zero-pairs hypothesis.

## 5–6 · Exact minima on nine and six inputs

For k = 3, item 11 gives m₁ ≥ 4. With m ≤ 8 and m₂ = 3, the binary code has length at most five, dimension three and distance three. Its Plotkin inequality would give 8 ≤ 6. With m₂ ≥ 4, only (m₁,m₂) = (4,4) remains. Shortening the four-symbol code to three columns leaves at least three message bits and a gap of three, forcing 24 ≤ 12. This is `bilinearLinearDepth2_trF8_lower` [L989](../../../RhoFloor/Frontier/Track45CodeMC.lean#L989).

For k = 2, item 11 gives m₁ ≥ 3. A circuit of at most four gates has at most one second-layer gate. At least one must occur in the output mask, since a quadratic output has zero third differences. The sole selected gate has the same third differences as the target. Bilinearity of the slices implies that this gate is cubic by `quad_of_pol` [L1264](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1264). Apply items 7–9 to write its third differences using polar forms A,B and linear multipliers s,t. One of A,B,A+B is simple. The common kernel of s,t has dimension at least four and is isotropic, hence has dimension exactly four. Choose an outside direction in the kernel of t, s, or s+t, respectively. Such a kernel has dimension at least five. On the common kernel the outside slice is now a single simple polar of rank at most two. Rigidity requires rank four. `single_obstruction` [L1271](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1271) and `general_depth2_trF4_lower` [L1326](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1326) cover all affine shifts at once.

The matching circuits come from `compile_bilinear` [L1451](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1451). It constructs a program by appending gates and pads all previous masks. `trace_expand` [L1471](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1471) writes each third-block coefficient as a symmetric matrix M. `threeForms` [L1531](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1531) and `sixForms` [L1516](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1516) use all coordinate products xᵢyᵢ and all pair products (xᵢ+xⱼ)(yᵢ+yⱼ) with i < j. Each pair coefficient is Mᵢⱼ and each diagonal coefficient is the row sum. Multiplying the resulting k linear combinations by the corresponding third-block bits takes k more ANDs. `compile_trace` [L1497](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1497) verifies the actual Boolean readout. Thus `bilinearLinearDepth2_trF8_eq_9` [L1545](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1545) and `general_depth2_trF4_eq_5` [L1555](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1555) have both universal lower and existential upper halves in the same field basis.

## 7–10 · Cubic wires and trilinear collapse

Let A and B be the polar forms of quadratics f and g. Each first difference is affine. The Boolean product rule has three terms, including the product of the two differences. This last term is quadratic. If fg is cubic, applying three more differences gives the six-term relation `joined_of_cubic` [L1027](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1027). In exterior notation it is A ∧ B = 0. A simple form is a wedge of two linear forms, allowing zero.

`pfaffian_alternative` [L1134](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1134) proves that A, B or A+B is simple. When A is nonzero pick u,v with A(u,v) = 1. Replace B by A+B if necessary so B(u,v) = 0. Write a,b and c,d for the two pivot rows of A and B respectively. The relation gives B = a∧d + b∧c. Dependent c,d make B simple. Otherwise the residual P = A + a∧b satisfies P∧c = P∧d = 0. By choosing dual test directions for c,d, `split_pair` [L1068](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1068) forces P = 0 or P = c∧d. In the second case A+B = (a+c)∧(b+d). Reversing the replacement gives the claimed alternative. When neither input polar is simple the sum must be simple, so its three-term Pfaffian vanishes on every four vectors by `pfaffian_sum_zero` [L1157](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1157).

For simple A, `simple_contact` [L1172](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1172) produces affine l,m with fg = fm + gl + lm. Indeed f = ab + l after normalization. On the support of ab the pivot expansion of g agrees with an affine m. Multiplying (f+l)(g+m) gives zero. The zero-polar case follows directly from affinity. Swap the factors or replace g by f+g for the other alternatives, using f² = f. Thus `gate_collapse` [L1212](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1212) uses only the two existing quadratic polars.

`deg3_depth2_pfaffian_collapse` [L1242](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1242) collects all contributions by first-layer gate, and `trilinear_mod_quad` [L1652](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1652) gives the explicit identity modulo quadratics with one term per first-layer gate. Each nonzero direction activates at least k triples by the same two-equation argument. The global encoder in `global_code` [L864](../../../RhoFloor/Frontier/Track45CodeMC.lean#L864) has 3k message bits and m₁ three-bit blocks. Taking a = ⌊(8k−1)/7⌋ yields `trilinear_rank_ge_fifteen_sevenths_k` [L886](../../../RhoFloor/Frontier/Track45CodeMC.lean#L886) and the integer bound `45k ≤ 21m₁ + 7⌊log₂(8k)⌋ + 21`.

## 11–12 · General depth two and trace specialization

`general_layer_code` [L817](../../../RhoFloor/Frontier/Track45CodeMC.lean#L817) takes the common kernel of the two linear parts of every first-layer AND. Its dimension is at least 3k − 2m₁. Every first-layer value is fixed under translation by a vector w in that kernel. Each second-layer operand therefore changes by a constant linear in w. In the derivative polar only a binary combination of first-layer polars remains, even if individual gates have degree four. Every nonzero message has weight at least k. With two or more message bits `binary_two` [L135](../../../RhoFloor/Frontier/Track45CodeMC.lean#L135) forces 3k ≤ 2m₁. With at most one bit, dimension alone gives 3k − 1 ≤ 2m₁. This proves `general_depth2_layer1_ge_three_halves_k` [L850](../../../RhoFloor/Frontier/Track45CodeMC.lean#L850). `trace_depth2_bounds` [L1674](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1674) specializes all three regimes with no field-rank premise.

## 13–17 · Walsh divisibility and unrestricted upgrades

`walshSum` [L98](../../../RhoFloor/Frontier/Track45WalshUpgrade.lean#L98) sums the sign of the output plus a primary-input dot product. For χ(t) = (−1)^t the exact last-gate identity `sign_and` [L115](../../../RhoFloor/Frontier/Track45WalshUpgrade.lean#L115) is

```text
2χ(t+uv) = χ(t) + χ(t+u) + χ(t+v) − χ(t+u+v).
```

In `wires_div` [L132](../../../RhoFloor/Frontier/Track45WalshUpgrade.lean#L132) the induction hypothesis covers any affine readout of the prefix. The final coefficient is absorbed into one operand. The four right-hand readouts are affine on the preceding wires. Clearing the factor two loses at most one power of two per AND. An affine readout of primary variables has sum zero by translation, or ±2ⁿ when constant. For m ≥ n the divisor is one. Including the primary mask gives `walsh_two_adic_divisibility_mc` [L170](../../../RhoFloor/Frontier/Track45WalshUpgrade.lean#L170) for all frequencies.

`beyond_eval` [L308](../../../RhoFloor/Frontier/Track45WalshUpgrade.lean#L308) unfolds the imported Track 38 target, including its fold initialized at true. For each nonzero output mask and each enabled prefix, a nonzero first field input induces a nonzero linear functional in the second input. Only zero contributes to the inner bias. Every disabled prefix contributes 2^(2r). Thus `beyond_bias` [L328](../../../RhoFloor/Frontier/Track45WalshUpgrade.lean#L328) gives `2^r ((2^(D−2)−1)2^r+1)`. The parenthesis is odd even at D = 2. Track 38 gives enough gates to remove the last r − 1. `prefix_mask` [L197](../../../RhoFloor/Frontier/Track45WalshUpgrade.lean#L197) finds a nonzero left-kernel vector for their output columns and constructs the earlier prefix with precisely that linear combination as readout. Divisibility forces at least D + r − 2 prefix gates, hence D + 2r − 3 in all.

For the scalar product there are 2^(k+1) − 1 pairs with xy = 0. Every other pair has balanced trace in z. `tr_bias` [L276](../../../RhoFloor/Frontier/Track45WalshUpgrade.lean#L276) gives `2^k (2^(k+1)−1)`, so 3k − m ≤ k. Both B₂ conclusions follow by Track 38’s evaluation-preserving compilation with MC size equal to the nonlinear count. These arguments impose no wire-degree, layer or fan-out condition.

## 18–20 · Field-multiplication output codes

`R11` [L1688](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1688) restricts functions to the product of the two grids consisting of zero and the coordinate vectors. This ring homomorphism implements the quotient by its vanishing ideal. `mixed_grid` [L1698](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1698) reads a mixed coefficient by summing four corners. Pure-variable gates can have nonzero affine parts. Their mixed coefficients vanish. Each second-layer operand also has zero mixed coefficients. Expanding the product gives a sum of two outer products by `mixed_product` [L1720](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1720). A nonzero field-product mask has full rank k by `field_full` [L1755](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1755). Hence k ≤ twice the weight of its second-layer output mask.

`pureVariableIdealQuotient` [L1806](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1806) identifies the range of the actual mask map, proves dimension k by injectivity, and applies binary shortening with d = ⌈k/2⌉, a = 2d − 1. The length is at least k and k = 1 is handled separately. This gives m₂ ≥ 2k − ⌈log₂ k⌉ − 1. Independently `binary_griesmer` [L1888](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1888) deletes the support of a minimum nonzero word v. The weights of x and x+v add to wt(v) plus twice the residual weight. The projection kernel lies in span(v), and the residual distance is at least half the original distance rounded up. Induction proves the exact recursive sum, specialized in `pureVariable_griesmer` [L1924](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1924).

For mixed gates `OperandChoices` [L2072](../../../RhoFloor/Frontier/Track45CodeMC.lean#L2072) lets W contain one operand form or the sum of the two forms for each first-layer polar. On U = Wᵒ all first-layer polars vanish. `field_polar` [L2034](../../../RhoFloor/Frontier/Track45CodeMC.lean#L2034) identifies the masked product polar with an isomorphism E to the dual. `gram_interlacing` [L1940](../../../RhoFloor/Frontier/Track45CodeMC.lean#L1940) carries the restricted radical by E onto the kernel of the inverse Gram form on W. Rank-nullity gives `rank(B|U) + 2 dim W = 2k + rank(G)`. `mixed_gram_code` [L2076](../../../RhoFloor/Frontier/Track45CodeMC.lean#L2076) bounds the left-hand rank by twice the mask weight.

## 21–23 · Negative controls

`chain_anf` [L2154](../../../RhoFloor/Frontier/Track45CodeMC.lean#L2154) computes the three-gate chain exactly. Its derivative in direction e₀ is x₁x₄+x₂x₃+x₄. The first coordinate is the sole radical direction. `depth3_chain_obstruction` [L2228](../../../RhoFloor/Frontier/Track45CodeMC.lean#L2228) also checks the three actual layer counts.

`hidden_eval` [L2165](../../../RhoFloor/Frontier/Track45CodeMC.lean#L2165) uses Q = x₁x₄+x₂x₃ and z = (1+Q)x₀. The final gate (Q+z)(1+z) equals Q. `output_weight_one_obstruction` [L2242](../../../RhoFloor/Frontier/Track45CodeMC.lean#L2242) checks its one-wire readout, rank four, and the universal lower bound of two ANDs from exact bias eight. Finally `gram_zero_diagonal` [L2025](../../../RhoFloor/Frontier/Track45CodeMC.lean#L2025) proves that with identity mask matrix and diagonal choices the matrix P is diagonal, so P + Pᵀ vanishes in characteristic two. This last statement concerns the identity matrix case and entails no bound on the other masks.
