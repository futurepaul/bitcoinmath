# Track 93 · Proof draft and verification boundary

The question is whether a permutation can force a large clean Toffoli count by detecting the cheap output signals even when many high-degree columns lie in the kernel of the moment matrix. The decisive measurements here are the outgoing changes on a chain. Every row acts on the same cube as the permutation.

## Scope of the result

Let `p, τ, s, b, γ, a, ρ` be one of the rows below. All decimals in this draft denote rationals. Put `k = ⌊pN⌋` and `r = ⌊ρN⌋`.

| Family | p | τ | s | b | γ | a | ρ | Weight clique m | Cost clique M | Collision factor c |
|---|---|---|---|---|---|---|---|---|---|---|
| Base | .602 | .60201 | .1469 | .1643 | .793 | .34085 | .3409 | 100000 | 1000 | 1/2 |
| Pruned | .6332 | .6332003 | .159537 | .187219 | .634 | .366769 | .36677 | 1000000 | 1000 | .576 |

The paper conclusion for all sufficiently large widths is an even permutation with a deterministic polynomial-time evaluator in each direction and

$$
T_{clean}(P_N) \ge  2N + \lfloor pN\rfloor  - \lfloor \rho N\rfloor  - 2 \ge  (2+p-\rho )N - 3.
$$

Thus the coefficients are 2.2611 and 2.26643 respectively. The second set of parameters belongs to the referee's §5 extension. Its selection step differs from the frozen baseline.

**Lean status.** `baseline_construction` and `upgrade_construction` prove the eventual mathematical bounds given finite sample geometry (`Shape`), test coverage, a numerical union bound (`Budget` or `AnchorBudget`) and count and rate inequalities (`Slack`). These inputs contain no polynomial list, successful hitting set, permutation, clean circuit or assertion about eventual widths. Lean derives the good local list probabilistically and assembles it into the global detector. The construction of the specific finite candidate sets and the cardinality estimates discharging these hypotheses below remain paper arguments. The Python replay independently certifies the rational inequalities used there. It does not enumerate the large table. The choice-based Lean family does not certify the runtime algorithm. The stronger polynomial hitting lemma for calibration is also a paper step.

A fixed finite block suffices because all rate inequalities are strict. This draft freezes one large block for each row, which removes any need for a moving-block limit in Lean. The frozen report uses a growing block. Both versions have impractical constants.

## 1. Track 67 interface and the three corrections

Work over the two-element field. A scalar program starts with the affine span of the coordinates and adds a product of two available signals at each step. The span is enlarged after each addition. Products can depend on earlier products without restriction on depth.

For the available space after `j` gates its `b`th power lies in degree at most `b+j`. The induction expands in the latest product, contracts its repetitions by idempotence, then uses its two operands. This gives `product_degree` by the existing Track 67 program power lemma. In particular a budget-`k` readout has degree at most `k+1`.

Fix any word `w`. Maintain affine representatives for all helpers on an affine flat through `w`. At a gate fix one representative operand to its value at `w`. The new product is affine on the resulting flat. After the gates fix the representative of the readout. At most `k+1` equations were imposed, allowing redundant equations. This proves `cheap_flat` without requiring `2k ≤ N`.

For a permutation `P` put `m(f,h) = ∑ₓ f(x)h(Px)`. If vanishing against all input tests of degree at most `r` forces every cheap output readout to be constant, then any common signal with input budget `N-r-2` is constant. Its product with any such test has degree at most `N-1` and sums to zero over the cube. Pull back the output program along the inverse to obtain the output readout. This proves `Separated`. Track 67's `two_end` applies to the clean circuit with restored ancillary wires. Its prefix dimension bound gives `N+(N-r-2)+k` toggles. `Tclean_spec` lets us apply the result to a minimum implementation. This is the **degree-at-most** interface correction. No exact-degree `Layout.Detects` premise is used.

The other two corrections concern the separate §8 nine-bit check. Three ones and two paired target zeros leave **four residual bits**, correcting the comment that says five. The sample count is **20 = 4 × (1 + 4)** per candidate, correcting the printed 24. The two independent pair switches give four masks. The unpaired part is empty or one of the four residual bits. There are `27 × C(20,2) = 5,130` checks. Both Stage 1 files remain byte-identical.

## 2. The matching and its return edges

Swapping the current images of `a,b` changes the moment by

$$
(f(a)+f(b))(h(Pa)+h(Pb)).
$$

This includes the case `a=b`. On a duplicate-free list the permutation sends an entry to its cyclic successor. Subtracting the identity contribution, which is the same as adding it in characteristic two, gives the sum of `f(xᵢ)(h(xᵢ)+h(xᵢ₊₁))`. These are `swap_change` and `cycle_change`.

Use disjoint sets `X,H`, a subset `S` of `X`, at least two elements of `H`, at least `|H|-1` centers, and a nonempty `X ∖ S`. The structural hypotheses are as follows.

* Every flat of codimension at most `k+1` meets `H`.
* Each such flat through a center meets `X ∖ S`.
* The size and disjointness conditions above hold.
* Degree-at-most-`r` tests vanishing on `H` realize all functions on `X`, and `r+k+1<N`.

Order the returns `y₀,…,yₘ₋₁`, assign distinct centers `x₁,…,xₘ₋₁`, and put every unused word of `X` into a list `B`. Cycle the concatenation

$$
B, y₀, x₁, y₁, …, x_{m-1}, y_{m-1}.
$$

An odd length has positive sign. For even length, separate the last two entries. The remaining cycle and the transposition each have negative sign. With suffix `z,x,y` the only possible changes of outgoing images are at `z,y`, both returns. The edge `x → y` survives. `split_even` proves exactly this exclusion in both cases. `order_exists` constructs the list by adjoining a center and a return recursively, keeping the main chain nonempty.

For tests zero on `H` and output degree at most `k+1` the identity term vanishes. Outside `X ∪ H` the permutation is fixed. Hence `no_returns` gives

$$
m(f,h) = \sum _{x\in X} f(x)(h(x)+h(Px)).      \tag{1}
$$

Interpolation makes every outgoing difference zero if all tests vanish. The chain and `y₀` share one value. The constant flat of each center reaches the chain, making all assigned centers and then all returns share that value. The constant flat through every word meets a return. This proves `four_conditions` and the clean bound.

## 3. Tagless tests, interpolation and dense readings

In a block of length `L` let `Q` have `L` entries of degree at most `D`. Count the number `z` of leading zero entries in its output, allowing `z=L`. Use local cost `L-z`. Lean indexes in reverse, taking the largest one-based position of a one, with zero for an empty support. Write `C` for the sum of the full-block costs, ignoring the tail. Put `A=⌊aN⌋` and `h₀=⌊τN⌋`. Then

* `H` consists of the words with `C ≤ h₀`.
* `X` consists of words with weight at most `A` and `C > h₀`.

For `x ∈ X` take the first one-bit polynomial on each block of positive cost at `x` and the constant one on every other block. Their product `qₓ` is one at `x`. At any word where it is one each cost is at least the corresponding cost at `x`. It therefore vanishes on `H`. Its degree is bounded by the number of blocks times `D`. Multiplying it by the monomial with support `x` gives the triangular row. In increasing weight it has diagonal one and no entries at lower weights or other supports of equal weight.

For the explicit dual use

$$
E_x(w)=q_x(w)\sum _{J \supseteq  supp(x), |J|\le A} \prod _{j\in J} w_j.
$$

On the ball the sum counts the interval between the two supports modulo two. It equals one only at equality. The dual vanishes throughout `H`, including points outside the ball. Any prescribed values are realized by a linear combination. `shared_rows` uses the actual sum `F = ∑ₓ Eₓ` and the rows `F+Eₓ`. Adding their readings recovers the individual dual readings for any output function. For distinct omitted words the joint active support on `X` has size `|X|-2`. The rows have no private labels in the permutation. The weight and separator budgets add to at most `r`.

## 4. Finite sampler and concentration in Lean

Choose a uniform list of `L` independent functions from the binary space of degree at most `D=⌈log₂(2L²)⌉`. Write `m₀=2L²`. For any at most `m₀` distinct words, evaluation onto all bit assignments is surjective. To isolate a point, choose a shifted linear functional equal to one there. Each other point survives for half the functionals. Some choice keeps at most half the others. Repeat and multiply, using at most `D` factors. Sum these isolators for any target labels.

The additive evaluation map is onto on lists as well. Translation by a preimage preserves the uniform measure. `fair_translate` and `eval_fair` prove complete independence on such a set. In particular the chance of at least `i` leading zeroes is exactly `2⁻ⁱ`. For a finite set `F` of at most `m₀` distinct arguments, `joint_zeroes` multiplies these probabilities. Union over at most `(L+1)^|F|` possible vectors of zero counts gives

$$
Pr[\sum _{v\in F} z(x+v) \ge  K] \le  (L+1)^{|F|} 2^{-K}.
$$

The origin in a difference set is always charged zero in `saving`. Keeping its random leading-zero count in this upper estimate only increases the risk.

For a fixed flat of codimension `j` with `j+t≤L` count its successful points of cost at most `j+t`. The mean is `μ=2ᵗ`. Expand the even centered moment of order `m₀`. A tuple with a singleton index has zero expectation. With `v` distinct indices left, each repeated centered Bernoulli factor costs at most its second moment and hence at most its success probability. Group by the map taking each position to the first occurrence of its index. There are at most `m₀^m₀` maps, and the remaining factors contribute at most `μᵛ ≤ μ^(m₀/2)` including the assignments of indices. On zero successes the centered power is `μ^m₀`. This proves the required `m₀^m₀ μ^(-m₀/2)` bound. Larger codimensions need no test. Lean applies this to each translated subspace in `miss_failure`.

The expected number of words of cost at most `j` is `2ʲ`. Markov and union over `0≤j≤L` bound the risk of exceeding `2^(j+t)` anywhere by `(L+1)2^(-t)`. The extra test `z(0)≤t` costs at most `2^(-t)`. The same estimate applies at a given center. For a family of rank tests the risk `riskSum` adds the previous vector bound with `K=⌊γL rank(F)⌋+1`. In the code the input to `riskSum` is the full coefficient `γL`.

For the baseline reject the center on any failed rank test. For the upgrade test each anchor sample separately and discard failing anchors. Reject a center if more than half its samples were discarded. In either case reject centers with `z(x)>t`. Markov bounds the event of losing more than half the centers. No independence between the different anchors or centers is used. If `R` bounds a center's baseline rank risk or a single anchor's upgraded risk, the two sufficient strict inequalities are

$$
flatRisk + (L+1)2^{-t} + 2^{-t} + 2(2^{-t}+jR)<1,
 \qquad j=1\text{ or }2.
$$

`select_original` and `select_retained` prove the existence of one list satisfying all tests and leaving enough centers. In the latter case the original sample count is at least twice the target count. Any set of at most `M` surviving samples satisfies the rank test by choosing one of its surviving anchors. Empty sets or singletons contribute zero.

## 5. Two collision laws

### Whole direction sets

For base samples require

$$
\sum _{v\in F} z(x+v) \le  \gamma  L\, rank(F)                     \tag{3}
$$

for every nonempty set of at most `M²` nonzero differences. For a probability distribution on at most `M` points let `λᵥ` denote its two-draw difference law. In decreasing order of `λ` the rank of each prefix is its number of greedy pivots. Summation by parts gives

$$
\sum _{v≠0} λ_v z(x+v) \le  \gamma  L \sum _{v\in I} λ_v.
$$

`prefix_rank` proves the summation identity with the prefix inequalities. `greedy_rank` constructs the independent set directly by peeling the minimum weight, subtracting it, recursing and extending the span if needed. Extend the functional equal to one on its basis to the entire cube. A difference belonging to `I` forces the source values under that functional to disagree. Their probability of disagreement is `2q(1-q) ≤ 1/2`, also when the original samples repeat locally. This is `functional_bound` and `original_collision`.

### Pruned sample sets

Normalize `d(v)=z(x+v)/(γL)` for nonzero differences, and put `d(0)=0`. For every subset `T` of a given support require

$$
\sum _{v\in T+T} d(v) \le  rank(T+T).                      \tag{4}
$$

Write `E` for the expected cost of two independent draws, `α` for the largest probability and `σ` for the sum of squared masses. We prove `E<576/1000` under (4). This proof is unconditional in the support size and the real weights.

For `n` distinct samples of affine dimension `r` a fixed nonzero difference occurs in at most `n-r` unordered pairs. Its pairs are disjoint. Remove one endpoint of each, and give back the single direction. The remaining points and that direction span all differences. Thus the unordered cost is at most `r(n-r)≤n²/4`. This proves the matching estimate on every subset.

For arbitrary masses `qᵢ` use the polynomial

$$
2E-(\sum q_i)^2-\alpha \sum q_i+\sum q_i^2.
$$

The diagonal costs vanish, so this expression is affine separately in each coordinate. Moving one coordinate at a time to a maximizing endpoint of `[0,α]` bounds it by a vertex value, which is nonpositive by the subset estimate. This is the finite rounding proof of

$$
E\le (1+\alpha -\sigma )/2.                                     \tag{5}
$$

For four independent draws the six costs sum to at most three if the four points are affinely independent. Otherwise the bound four follows by summing the four triangle inequalities and dividing by two, including repetitions. A collision of any given pair has probability `σ`. The probability of a specified difference is at most `σ` by `2qᵢqⱼ ≤ qᵢ²+qⱼ²` along its partial matching, the finite Cauchy–Schwarz estimate. Conditioning on the other pair bounds the four-term zero-sum event by `σ`. The six collision events and this last event cover the exceptions. Consequently

$$
6E\le 3+7\sigma ,                                         \tag{6}
$$

and elimination of `σ` gives

$$
E\le 1/2+7\alpha /20.                                     \tag{7}
$$

For the same support maximize energy on the compact probability simplex. At a positive-mass vertex `a` of the support, vary the distribution by `(1-t)q+tδₐ` for small `t` of either sign. The derivative at zero vanishes. Thus the expected incident cost at `a` equals the optimum energy. Take `a` of maximum mass `α`. Deleting its mass leaves nonnegative energy `(1-2α)E`. A positive optimum therefore has `α≤1/2`. Multiply the triangle inequality for `a,i,j` by the remaining masses and sum. This gives `(3-4α)E≤2(1-α)²`, or

$$
E\le 2(1-\alpha )^2/(3-4\alpha ).                               \tag{8}
$$

Equation (8) is used at the maximizing distribution. For `α≤.216` equation (7) bounds the optimum by .5756. On `[.216,.5]` subtract `.576(3-4α)` from `2(1-α)²`. This convex quadratic is negative at both endpoints and hence throughout. The zero optimum is immediate. The resulting strict bound applies to every distribution by maximality. `referee_collision` derives all local inequalities directly from (4). `push_mass` transports the uniform distribution on globally distinct samples to a possibly repeated local distribution.

## 6. Discharging the finite inputs on paper

Here is a specific block size for both rows of parameters. This section gives the combinatorial arguments that are missing from the Lean instantiation. `fixed_block` in the verifier uses exactly these integer choices and rational inequalities, without constructing exponentially large integers.

Let `g=10¹⁵`, `L=g²=10³⁰`, `t=g`, `D=⌈log₂(2L²)⌉` and `K=M²=10⁶`. Divide the block into `g` groups of length `g`. In each put exactly `w=sg` ones. A candidate center is any such concatenation, so there are `C₀=binom(g,w)^g` candidates. In all but the last group pair each one with a different zero of the next group, in sorted order. There are enough zeros because `w<g-w`. Sources are ones and targets are zeros, so no two pairs share a coordinate. There are

$$
A_0=(g-1)w, \qquad U=L-gw-A_0
$$

pairs and residual zeros, respectively. The denominators of `s,b` divide `10⁶`, so `w` is integral and divisible by `10⁹`. Consequently `bU` is integral. Each sample chooses any subset of the pairs to flip and exactly `bU` residual zeros. The total sample count is `B₀=2^A₀ binom(U,bU)`. The choices are recovered from the flipped positions. For the upgrade the target count is `B₀/2`, an integer since `A₀>0`.

Adding a sample difference to a candidate preserves the weight of each selected pair. Each selected residual flip increases weight by one. If only pairs changed, the sum of group numbers of the ones strictly increases. This cannot happen between candidates. This last argument is `paired_changes`. The weight and escape identities, the sample size and its constant residual mass give `Shape` with total center weight `gw`. Empty pair differences are allowed for repeated local projections.

### Count estimates

Put `H₂(x)=x log₂(1/x)+(1-x)log₂(1/(1-x))`. At bias `j/n` the term indexed by `j` of the binomial probability distribution is maximal by the adjacent-term ratio. It therefore lies between `1/(n+1)` and one. This bounds `binom(n,j)` between `2^(nH₂(j/n))/(n+1)` and `2^(nH₂(j/n))`. For weights through `2bU<U/2` all binomial coefficients are bounded by the one at the endpoint.

Write `J=bit_length(L)` and `Jg=bit_length(g)`. They bound `log₂(L+1)` and `log₂(g+1)` respectively. Then

* `log₂ C₀ ≥ L H₂(s) - g Jg`.
* `log₂ B₀ ≥ A₀ + U H₂(b) - J`.
* The logarithm of the number of allowed direction choices in the base argument is at most `B = A₀ + U H₂(2b) + J`. There are at most `U+1` weights and arbitrary pair flips.
* For the anchored argument use `B = A₀ + U H₂(b) + J`, bounding the logarithm of the number of samples. The extra `J` is harmless.

For the baseline let the tests at a center be the family of nonempty sets of at most `K` distinct nonzero differences. For the upgrade and a fixed anchor `a₀` take the distinct sets `T+T` with `a₀ ∈ T` and `2≤|T|≤M`. This gives precisely the two coverage hypotheses in `Construction`. The additional zero in an upgraded test has zero charge and does not affect rank. In both families every test has at most `K ≤ 2L²` elements and rank `1≤e≤K`.

At rank `e` a baseline test has a basis of `e` choices from the direction universe. An anchored test is spanned by `e` differences from the anchor to other members of `T`, hence by `e` choices from the sample universe. This is where keeping the anchor fixed matters. In either case there are at most `2^(eB)` basis lists. In its span each test can be encoded by at most `K` words of `e` bits with a sentinel for unused positions. Sort the set and pad. There are at most `2^((K+1)K)` codes per list. Thus `riskSum` is bounded by summing

$$
2^{e(B-\gamma L)+(K+1)K+KJ}
$$

over the possible ranks. The exponent uses `⌊γLe⌋+1>γLe`. For both choices the exact replay verifies

$$
B<\gamma L,\qquad B-\gamma L+(K+1)K+KJ+bit\_length(K)<-10.
$$

Hence `R = 2^(-10)` suffices in both budgets. A binary subspace can be specified by a basis padded to `L` vectors, giving at most `2^(L²)` choices. There are `2^L` translates counted with redundancy. The log₂ of `flatRisk` is bounded above by `L²+L+2L²D-tL² < -10`. The volume term has log₂ at most `J-t < -10`. Including the two applications of Markov, even the upgraded risk is at most `(1+1+1+2+4)2^(-10)<1`.

### Exact rate comparisons

In the rational replay the following strict tests finish `Slack`. The center and sample comparisons allow the possible loss of half in either count. Replacing log₂ by natural logarithm in the corresponding Lean statements multiplies both sides by the same positive constant.

$$
\begin{aligned}
 \tau L+t+J &< L H_2(s)-gJ_g-1,\\
 pL &< A_0+U H_2(b)-J-1,\\
 pL+t &< \tau L < L-t,\\
 aL+D &< \rho L, \qquad gw<aL,\\
 (gw+2U b(1-b))m &< aL(m-1),\\
 (t+c\gamma L)M &< (1-\tau )L(M-1).
\end{aligned}
$$

The weight estimate here deliberately charges the diagonal to the center weight as well. `baseline_slack` and `upgrade_slack` check the strict limiting inequalities with this stronger charge. With `u=1-2s` and `v=2b` for the baseline or `v=b` for the upgrade, the Lean rate theorems also prove the original entropy comparisons

$$
p<\tau <\min(H_2(s),s+uH_2(b)),\quad s+uH_2(v)<\gamma ,
 \quad \tau +(1-\tau )/M<1-c\gamma ,
$$
$$
s+2ub(1-b)<s+2ub(1-b)m/(m-1)<a<\rho <1-p.          \tag{2}
$$

All analytic approximations have rational certificates. For `0≤z<1` the logarithm of `(1+z)/(1-z)` lies between twice the first eleven odd terms `z^(2i+1)/(2i+1)` and that sum plus `2z^23/(1-z²)`. Lean proves soundness against `Real.log`, extracts powers of two, and checks the rational endpoint tests by kernel reduction. Python uses an independent unscaled eighty-term sum with remainder bounded by `2z^161/(161(1-z²))`. It replays the finite inequalities above as well. The two floor bounds in Lean hold for all natural widths by integer arithmetic. In the verifier the residues through 99,999 cover a common period after subtracting the rational slope.

## 7. Global assembly in Lean

Freeze one successful block list and its surviving center set `G`. Use `m₁=⌊N/L⌋` equal blocks and a tail of length `N mod L`. Global centers range over `G^m₁` and have zero tail.

The local volume bounds imply

$$
|H|\le 2^{h_0+m_1t+(N\bmod L)}(L+1)^{m_1}.
$$

Enumerate block-cost vectors, multiply their local counts and allow all tail words. By the first slack inequality this is eventually at most `|G|^m₁`. At a projection step, take the image of the current subspace in one block and continue on the kernel after choosing a cheap representative of the affine image. Rank-nullity says exactly how much dimension remains. `projection_step` proves by induction that a flat of codimension at most `k+1` has a point of cost at most `k+1+m₁t`. This is eventually at most `h₀`. Hitting the two distinct values of a coordinate gives at least two returns. The zero word and each global center have cost at least `m₁(L-t)>h₀` eventually. Zero is outside the centers. The weight and degree inequalities imply membership in the ball and the required interpolation budget.

For a flat through a center, map the product sample set to its syndrome under the linear parts of the flat equations. There are at most `2^(k+1)` syndromes. By sample growth one class eventually exceeds the constant `binom(m+M-2,m-1)`. Every pair in it gives a word on the flat, and distinct samples give a word outside the centers by at least one changed block.

On any `m` of these samples the mean unpaired distance with replacement is the sum of `2θᵢ(1-θᵢ)` over the residual positions. The common flip count gives mean coordinate mass `b`. Summing the squares `(θᵢ-b)²` bounds the mean distance by `2m₁U b(1-b)`. The strict weight inequality precludes a clique of overweight distinct pairs, even after paying the factor `m/(m-1)`. For any `M` distinct samples the expected cost deficit from `N` is at most the tail length plus `m₁(t+cγL)`. The `t` covers equal local projections. Removing the diagonal and using the cost inequality excludes a clique of returns. The elementary two-color Ramsey recursion then gives a pair that avoids both exclusions. This establishes the center-flat property of §2.

`tile_data` combines these steps. `fixed_table` proves the eventual thresholds for one table by bounded error from linear slopes, including the tail, natural division and the constant Ramsey factor. `block_price` uses the four conditions. `fixed_baseline` and `fixed_upgrade` apply the two floor bounds. The stronger entry points `baseline_construction` and `upgrade_construction` supply the table using the probability proof of §4.

## 8. Fixed-degree calibration

Start the main chain with the weight-at-most-`d₀` ball, beginning at zero. For fixed `d₀` this is possible eventually because at most `d₀` full blocks differ from zero and every center has growing weight. The ball words have cost at least `(m₁-d₀)(L-t)`. The chain readings telescope to `h(0)+h(w)` for each such point. Summing over subsets of a nonempty support eliminates the constant and recovers its positive ANF coefficient. `mono_coeff` proves the Kronecker identity by interval parity. `low_exact` proves exact reconstruction of every low-degree polynomial.

For `g=low d₀ h` replace each edge difference by

$$
h(x)+h(Px)+g(x)+g(Px).
$$

The constant part of `g` cancels. `calibrated_reading` expresses the corrected functional in the span of the original edge readings under the prefix hypothesis. `realize_reading` converts any such linear combination into one test vanishing on the returns, of degree at most `r`, for all allowed output functions. All columns through `d₀` are zero after correction. If the raw system detects nonconstants of the form `h+g`, with `h` cheap and `g` arbitrary of degree at most `d₀`, then a higher-degree cheap signal cannot vanish. This last implication is `calibrated`.

Here is the additional hitting argument on paper. On each constant flat of the cheap signal, disagreement with a given bit after adding `g` is a polynomial of degree at most `d₀`. To preserve nonvanishing during projection, coordinatize the flat by affine block image coordinates and independent fiber coordinates. If a top-degree pure fiber monomial occurs, its coefficient is constant one and every block choice works. Otherwise choose any successful block value. The degree in the remaining coordinates drops, so at most `d₀` such choices cost an extra `L` each. The strict slack absorbs this constant.

For a flat through a center where the disagreement polynomial is one, require the pair to have value one as well. A clique of failed pairs forms an identity matrix by evaluating at `x+v+w` including its diagonal. For fixed `w` this polynomial in `v` has degree at most `d₀`. The columns are independent. `green_clique` bounds the size by `∑_{i≤d₀} binom(N,i)`. Merge overweight and return pairs into one color whose clique size is bounded by the previous constant Ramsey number. Against this fixed argument the binomial Ramsey bound grows polynomially in the green bound. The syndrome class grows exponentially, forcing an allowed pair. Propagate equality as in §2. The extension from the raw detector to this polynomial hitting property has not been formalized.

## 9. Deterministic evaluation on paper

Search lexicographically for the first local polynomial list passing the finite checks, using the stated paired samples and either rank rule. All checks use finite binary linear algebra and rational comparisons. The size of this search is a constant independent of `N` for the fixed choice of `L`. A successful list is guaranteed by §§4–6. A prefix-count dynamic program stores partial weight, partial cost, and whether the completed blocks still form a center. Enumerate completions of each individual block, matching the supplied prefix. The tail contributes weight, has zero cost and must vanish for centers. Counts fit `N+1` bits. There are polynomially many states.

Use lexicographic ranks for returns and centers. Assign the first `|H|-1` centers. For any prefix their count is the size of the intersection of its center rank interval with this initial interval. Subtract this count from the eligible input count to rank the main chain. Put the low-weight ball first by a separate weight cutoff. Unranking asks for the size of the next zero branch. A return of index zero occupies position `|B|`, and center-return pair `i≥1` occupies positions `|B|+2i-1, |B|+2i`. Increment or decrement within the correct cyclic interval after the parity split, then unrank. Outside the lists use the identity. At widths where the layout preconditions fail use the identity as well. This gives uniform deterministic polynomial time in both directions with enormous constants.

For an individual dense row at `w`, count eligible `x` with support included in `w`, requiring all selected separator factors to evaluate to one. The same dynamic program tracks weight and cost. For each final weight multiply modulo two by the sum of the binomial coefficients through `A-|x|` on `|w|-|x|` coordinates. This computes `F(w)`. Toggle one dual for an omitted word. For fixed `d₀` the calibration uses polynomially many ball edges. The common-row response on a low monomial can be counted on `H` and `P(H)` by imposing its one-bits and tracking the center cutoff. Only the initial chain point and assigned centers occur in `P(H)`. This is a runtime argument for the specified ordering, independent of the noncomputable selection in the formal price theorem.

## 10. Width-eight separation

Order the 92 nonzero words of weight at most three by integer value, bit zero low. For a splitting bit take the ordered subsequences of each value, cycle them separately, and fix all other words. The first split uses `Y₀Y₁+Y₂Y₃`. Lean checks lengths 78 and 14 and the nonconstant two-gate program. Its value is invariant. Every input test through degree three therefore has moment zero by the identity degree bound.

The second split separates the triples containing coordinate zero. Its lengths are 71 and 21. Both signs are positive and the support is exactly the punctured ball in both examples. The positive monomial basis through degree three and the nonempty interval-dual basis differ by a unit triangular matrix. In the latter basis the moment linear map is the edge-difference map since `3+3<8`. Restricting a kernel vector to one representative per cycle identifies the kernel with two independent bits. Rank-nullity gives 90 in both cases. `two_cycle_rank` performs this argument with actual moments.

For the second split suppose a two-gate output has all moments zero. By the dual readings its values on the two cycles are constants `a,b`. On a constant flat through any point the last seven coordinate syndromes lie in a group of size at most eight. A repeat gives a zero-sum pair. If all are distinct, choose one nonzero syndrome. The six remaining syndromes and their translate by that element intersect. This gives three distinct indices with zero sum. All these moves avoid coordinate zero.

Apply this at the origin to get `h(0)=a`. Apply it at the first unit vector. A pair reaches a triple of value `b`. A triple reaches a word of weight four. On this four-set the top coefficient vanishes by the cubic degree bound. Summing the values on all its proper subsets gives `b` as well. Hence `a=b`. Degree-three uniqueness on the whole ball makes the function constant. `eight_detects` proves detection for all cheap outputs without enumerating circuits. The independent rank replay uses positive monomials directly.

## 11. Audit record

The capstone and exact component signatures are in [BRIEF.md](BRIEF.md). The audit checks the constant proof tree against the source theorem inventory, checks definitional equality, traverses all source definitions from the capstone or `main`, and imports all modules with trust level zero. Its final command reparses the source and requires the parser to consume only whitespace or comments after that command. The status file includes the deliberate EOF failure in both modes.

Signature SHA-256 `624797e90698b9225cf1ba369ece45fdc54bbb3713b2141dd1882a579198010f`

Transcript SHA-256 `b2c8c8a6f6f5691662f36ce9a326bb9bcfd1e3d8aedf8e39a97e6757884889ac`

The bytes below are the stdout of the runtime audit followed immediately by the repository foundation check. Each ends in one LF. The verifier checks the two record digests in both documents and independently pins both complete documents.

### Audit transcript

```text
PASS 182 kernel signatures match BRIEF.md
PASS 9 ranged definitions reachable from main
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track93 1 0 1 1 0 1 0
RhoFloor.Frontier.Track93Assembly 11 2 13 4 0 6 2
RhoFloor.Frontier.Track93Calibration 18 5 23 9 0 14 5
RhoFloor.Frontier.Track93Collision 3 4 7 3 0 3 4
RhoFloor.Frontier.Track93Construction 7 1 8 5 0 6 1
RhoFloor.Frontier.Track93Cycles 6 0 6 5 0 5 0
RhoFloor.Frontier.Track93DetectEight 4 8 12 3 1 4 8
RhoFloor.Frontier.Track93Draws 15 2 17 9 0 12 2
RhoFloor.Frontier.Track93Eight 20 21 41 8 0 14 21
RhoFloor.Frontier.Track93Energy 15 7 22 4 2 10 7
RhoFloor.Frontier.Track93Entropy 7 20 27 5 10 6 20
RhoFloor.Frontier.Track93Events 8 4 12 5 0 6 4
RhoFloor.Frontier.Track93Failure 15 4 19 8 0 12 4
RhoFloor.Frontier.Track93Fixed 5 1 6 3 0 4 1
RhoFloor.Frontier.Track93Geometry 11 5 16 5 1 7 5
RhoFloor.Frontier.Track93Greedy 5 2 7 3 0 4 2
RhoFloor.Frontier.Track93Isolation 3 2 5 3 0 3 2
RhoFloor.Frontier.Track93Log 4 1 5 2 0 2 1
RhoFloor.Frontier.Track93Matching 3 6 9 2 1 2 6
RhoFloor.Frontier.Track93Matrix 10 0 10 4 0 8 0
RhoFloor.Frontier.Track93Means 5 12 17 3 0 4 12
RhoFloor.Frontier.Track93Pairs 5 5 10 4 0 4 4
RhoFloor.Frontier.Track93Projection 8 2 10 3 0 5 2
RhoFloor.Frontier.Track93Ramsey 4 5 9 3 1 3 5
RhoFloor.Frontier.Track93Rank 10 1 11 5 0 7 1
RhoFloor.Frontier.Track93Rates 7 2 9 4 0 6 2
RhoFloor.Frontier.Track93Readings 7 4 11 5 0 5 4
RhoFloor.Frontier.Track93Retained 4 8 12 3 3 4 8
RhoFloor.Frontier.Track93Risk 3 4 7 3 0 3 4
RhoFloor.Frontier.Track93Rows 17 7 24 9 0 13 7
RhoFloor.Frontier.Track93Savings 6 7 13 5 0 5 7
RhoFloor.Frontier.Track93Selection 10 8 18 4 0 5 8
RhoFloor.Frontier.Track93Simplex 6 0 6 5 0 6 0
RhoFloor.Frontier.Track93Slope 9 0 9 8 0 8 0
RhoFloor.Frontier.Track93Syndrome 5 2 7 5 0 5 2
RhoFloor.Frontier.Track93Table 9 1 10 5 0 6 1
RhoFloor.Frontier.Track93Tail 8 7 15 3 3 5 7
RhoFloor.Frontier.Track93Tiles 17 0 17 8 0 11 0
RhoFloor.Frontier.Track93Uniform 12 1 13 7 0 9 1
PASS 39 modules 494 entries 323 public 171 private, 494 distinct kernel names
PASS 182 source components + 1 capstone, 22 private source theorems, 60 public helpers
PASS direct proof constants and isDefEq 182/182
PASS 80 ranged definitions reachable from RhoFloor.Track93.track93_master_capstone
Closure 35981 constants, assumptions #[propext, Classical.choice, Quot.sound]
RhoFloor.Frontier.Track93: 1 decls checked, bad=0
RhoFloor.Frontier.Track93Assembly: 13 decls checked, bad=0
RhoFloor.Frontier.Track93Calibration: 23 decls checked, bad=0
RhoFloor.Frontier.Track93Collision: 7 decls checked, bad=0
RhoFloor.Frontier.Track93Construction: 8 decls checked, bad=0
RhoFloor.Frontier.Track93Cycles: 6 decls checked, bad=0
RhoFloor.Frontier.Track93DetectEight: 12 decls checked, bad=0
RhoFloor.Frontier.Track93Draws: 17 decls checked, bad=0
RhoFloor.Frontier.Track93Eight: 41 decls checked, bad=0
RhoFloor.Frontier.Track93Energy: 22 decls checked, bad=0
RhoFloor.Frontier.Track93Entropy: 27 decls checked, bad=0
RhoFloor.Frontier.Track93Events: 12 decls checked, bad=0
RhoFloor.Frontier.Track93Failure: 19 decls checked, bad=0
RhoFloor.Frontier.Track93Fixed: 6 decls checked, bad=0
RhoFloor.Frontier.Track93Geometry: 16 decls checked, bad=0
RhoFloor.Frontier.Track93Greedy: 7 decls checked, bad=0
RhoFloor.Frontier.Track93Isolation: 5 decls checked, bad=0
RhoFloor.Frontier.Track93Log: 5 decls checked, bad=0
RhoFloor.Frontier.Track93Matching: 9 decls checked, bad=0
RhoFloor.Frontier.Track93Matrix: 10 decls checked, bad=0
RhoFloor.Frontier.Track93Means: 17 decls checked, bad=0
RhoFloor.Frontier.Track93Pairs: 10 decls checked, bad=0
RhoFloor.Frontier.Track93Projection: 10 decls checked, bad=0
RhoFloor.Frontier.Track93Ramsey: 9 decls checked, bad=0
RhoFloor.Frontier.Track93Rank: 11 decls checked, bad=0
RhoFloor.Frontier.Track93Rates: 9 decls checked, bad=0
RhoFloor.Frontier.Track93Readings: 11 decls checked, bad=0
RhoFloor.Frontier.Track93Retained: 12 decls checked, bad=0
RhoFloor.Frontier.Track93Risk: 7 decls checked, bad=0
RhoFloor.Frontier.Track93Rows: 24 decls checked, bad=0
RhoFloor.Frontier.Track93Savings: 13 decls checked, bad=0
RhoFloor.Frontier.Track93Selection: 18 decls checked, bad=0
RhoFloor.Frontier.Track93Simplex: 6 decls checked, bad=0
RhoFloor.Frontier.Track93Slope: 9 decls checked, bad=0
RhoFloor.Frontier.Track93Syndrome: 7 decls checked, bad=0
RhoFloor.Frontier.Track93Table: 10 decls checked, bad=0
RhoFloor.Frontier.Track93Tail: 15 decls checked, bad=0
RhoFloor.Frontier.Track93Tiles: 17 decls checked, bad=0
RhoFloor.Frontier.Track93Uniform: 13 decls checked, bad=0
TOTAL: 39 modules, 494 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```
