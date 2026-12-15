# Track 81 | Proof draft

The [brief](BRIEF.md) gives every formal statement and the precise scope of the conclusions. The sources are the frozen 11B blueprint and the read-only 12A companion. Lean imports the Track 73 atlas, its coverage and threshold results, and the rational signing schedule. All new arguments live in `RhoFloor.Track81`.

## 1. Reduce finite claims to certificates

The atlas stores a checked bit set for each NPN orbit. Track 73 proves unique membership, the existence of a permutation and sign masks realizing a hit, orbit sizes and the two classifications. The new checks operate on representatives and weight by the certified size. The independent Python pass constructs all 24 permutations, all masks and both output polarities and checks pairwise disjointness and total coverage.

### Boolean algebra

The four in-place Möbius updates XOR the low half of each block into its high half. Each update takes the Boolean difference in one variable. After four updates the set bits index the multilinear coefficients. Degree is read by masks of subset sizes 4, 3, 2, 1. The masks also index the layers used later for Bernstein coefficients.

Every nonconstant affine Boolean form is a nonzero parity or its complement. Such a form annihilates one fiber exactly when its support lies entirely in the other. `ai_census` scans these 30 supports. Each row of `witnesses` supplies both a nonzero quadratic annihilator and a denominator for a degree-at-most-three fraction. To test degree two, try all 31 nonzero affine denominators \(B\) and compute the only possible numerator \(P B\). Degree one would require \(B=1\) and an affine predicate. The exceptional three fail all degree-two trials. On this finite list the short-fraction flag equals the existence of a plane with all eleven signed character sums zero. The check directly exhibits such planes for the two corrected examples.

For a pair sharing slots \(i,j\), write an arbitrary affine equation on the seven coordinates as \(a(x)=b(w)\) subject to \(x_i=w_j\). Each fiber realizes both values of its shared coordinate. Choose a representative from the right fiber for each such value and call its value under \(b\) the function \(g\). On the left fiber \(a(x)=g(x_i)\). This extends to the whole cube because every unary Boolean function is affine and the fiber spans. Extend on the right in the same way. This proves the claimed equation already holds on the full joined space. The quadratic count separately generates the 32 affine forms and all choices of the six distinct squarefree quadratic monomials. Counts of vanishing forms are powers of two, so their base-two logarithms give the corresponding kernel dimensions.

### Rational optimality

A dual sample is a nonempty list, with repetition encoding integer multiplicity. Its normalized counting functional \(D\) has \(D[s_P z_i z_j]=0\) for every pair, including constant slots. For a primal certificate,
\[
1\le D[s_P Q+L]=D[L]\le t\sum_i|\beta_i|.
\]
This proves weak duality without a separation oracle. A matching positive primal and dual with \(bt=1\) certify both minima. If \(t=0\), the inequality is impossible. If any offset, even quadratic, has cost below one, divide \(Q\) by \(1-\mathrm{cost}(A)\) to obtain an ordinary threshold certificate. This gives the universal cost floor. Every one of the 41 non-threshold rows has either a zero-radius witness or a matching optimum. Inverse permutation and sign changes transport the dual functional. Direct substitution transports primals, with the output sign absorbed into \(Q\). This establishes the law for all four-bit tables outside the quadratic threshold class.

At a unit pin \(k\), the same averaging gives \(D[z_k]=1\) for every dual. For a split wiring the pin-zero slice realizes an affine parity code on the other three slots. For a tier-three bound with offset \(3(1-2p_j)\), the summed lower bound is \(-2N+6\sum p_j\). It is nonpositive exactly for \(\sum p_j\le N/3\). These are algebraic obstructions to the indicated estimates. No computational necessity of a particular oracle follows from them.

### Fiber laws and acyclic joins

Tilt \(D\) by \(1+(-1)^b s_P\). The result is normalized, supported on the desired fiber, and has the original moments through order two. This also proves the asymmetric obstruction by averaging the two fiber inequalities with any bias in \([0,1]\) and taking a maximum on the cube.

For zero-radius duals every singleton mean is zero. Take independent laws on two components, keep separate copies of the common vertex and tilt the product by \(1+z_i z_j\). The factor kills disagreements and has mean one. Within-component moments are unchanged. A cross moment is the product of the corresponding two moments with the common vertex. A missing socket uses weight one. This proves the induction for any forest presented by successive joins, including disjoint unions. Applying any quadratic to the two laws thus gives equal expectations. Opposite unit margins would force those expectations apart.

## 2. Linear avoidance

Opposite signed copies on the same distinguished wire cancel the offsets on the subdomain where paired outputs agree. Their averaged quadratic has cost at most \(L\). Apply the Track 73 rational partial signing on this subdomain, then repeat the target in the two blocks. There are \(|J|\) averaged coordinates and \(2|J|\) original outputs, accounting for the factor 108.

For weighted or unsigned applications a full signing is useful. For \(n\) remaining indices in dimension \(d>0\), when \(n\ge54d\) choose the largest \(K\) with \(54K^2d\le n\). Sign half of a block of that size by the Track 73 schedule. Since \(n<216K^2d\), this removes at least an eighth of the indices. A rational upper bound \(a^2\ge nd\) can be replaced by \((15a/16)^2\) in the recursion. The signed block contributes at most \(27LKd\le27La\). The invariant is \(432La\), with arbitrary remaining signs when \(n<54d\). This is a one-sided estimate. Choosing \(a=N/(864L\Lambda)\) gives the strict inequality in `signing_budget`.

For normalized weights, sum the weighted margins on a supposed hit. Cancellation leaves a lower bound \(N\) against a strict upper bound below \(N\). For the unsigned unit-pin case use a complementary target in the two blocks and sign the differences of their quadratics, of cost at most \(2L\). Every pair must see at least one active input slot. Wire multiplicity domination implies at least \(|J|/\Lambda\) active pin occurrences. Each contributes two to the lower bound, contradicting the signing estimate. All uses count slots, including repeated occurrences of a wire.

## 3. A pure rational power argument

### Fourier bookkeeping and descent

A label is a subset of the sign indices. Its phase is the product of the corresponding signs. Each directed matrix edge toggles one or two indices. For an unresolved sign, the average of the two extensions of a partial assignment agrees on every character with the current conditional expectation. A character has expectation zero until its entire support has been fixed.

`walkTrace` expands closed walks, passing the accumulated character to the final kernel. This sum is linear in the kernel, so the two children average to the parent. `greedy` compares the two rational values and fixes the cheaper sign. It starts with the kernel supported on the empty set. At termination the kernel evaluates all phases. The same descent works for a sum of any finite family of such potentials.

Suppose an absolute row sum is at most one and the absolute load of each sign index in a row is at most \(r^3/(2p)\), where \(0<r\le1\) and \(p>0\). For a current label set \(S\) of size at most \(2p\), edges meeting it have total mass at most \(r^3\). Fresh edges increase its size by at least one. Other edges lose at most two indices. Weighting states by \(r^{|S|}\), the two contributions are bounded by \(r\) and \(r^3r^{-2}=r\) times the original weight. Induction for \(|S|+2n\le2p\) gives the bound \((2r)^n r^{|S|}\) on the expected walk applied to any vector bounded by one. Summing at the basis vectors gives initial trace at most \(|V|(2r)^p\).

### Why trace controls the final form

Normalize each row by a positive diagonal \(d\) and use the rational bilinear form \(\langle x,y\rangle_d=\sum d_i x_i y_i\). The two orientations make the transfer \(A\) reversible in this form. At \(p=2^{k+1}\) the trace is a sum of nonnegative squared norms of \(A^{p/2}e_i\) divided by \(d_i\). Weighted Cauchy–Schwarz gives
\[
\|A^{p/2}x\|_d^2\le \mathrm{tr}(A^p)\|x\|_d^2.
\]
For \(\delta>0\), if \(|\langle x,Ax\rangle_d|>\delta\|x\|_d^2\), iterating Cauchy–Schwarz at successive squares forces the left side to be at least \(\delta^p\|x\|_d^2\) for nonzero \(x\). Thus trace below \(\delta^p\) suffices. This argument uses rational inequalities throughout. The separate congruence lemma takes a symmetric rational \(R\), \(\det U=1\) and positive strict row diagonal dominance of \(URU^\top\). The quadratic bound on each off-diagonal entry yields positive definiteness there and invertibility transfers it to \(R\).

### Cubic decomposition

Use the constant coordinate of the augmented cube to pad terms to triples. The atlas supplies at most 15 terms per gate, normalized by seven. For a single column write the cubic sum as \(\sum_i s_i w_i x_{a_i}x_{b_i}x_{c_i}\) in spin notation, \(|w_i|\le1\). In this paragraph \(M\) counts augmented wires and \(n\) counts surviving gates.

* Route all large \((a,b)\) multiplicities to the first graph, then remaining large \((a,c)\) multiplicities to a second. The threshold is \(\tau\). Use pair vertices and represent a singleton by pairing it with a fixed wire. The extra spin has magnitude one. The positive diagonal includes \(n/M^2\), the two endpoint degree counts and an additional \(\tau\) on the singleton side. Its volume is at most \(4n\) when \(\tau M\le n\).
* For the remaining terms group by \(a\). Set \(k_v=n/M+\deg_a(v)\). Weighted Cauchy–Schwarz bounds the square by \(2n(M+E)\). The diagonal contribution is at most \(M\). The ordered off-diagonal pairs with equal \(a\) give edges from \((b_i,b_j)\) to \((c_i,c_j)\) of weight \(w_iw_j/k_{a_i}\), labeled by the two distinct gate indices. Their total absolute weight is at most \(n\). Each endpoint load for one label is at most \(2\tau/(n/M)\). The base diagonal \(n/M^2\) absorbs \(\tau\) times this amount when \(2\tau^2M^3\le n^2\). The remaining diagonal is the sum of absolute endpoint masses.

The scale also requires \(\tau\ge10^8\) and \(4p\le\tau r^3\). Thus the normalized graphs satisfy the row conditions. With \(\delta=10^{-8}\), the two heavy bounds and the square bound give at most \(n/500\) per column. Sum all 45 nonnegative trace potentials, whose initial sum is at most \(45 M^2(2r)^p\). `simultaneous` requires the separate trace-budget hypothesis \(45 M^2(2r)^p<\delta^p\) (not implied by `Scale` alone; both concrete schedules below establish it). Every final trace is then below \(\delta^p\). A hit would give \(n\le7\cdot15n/500\), impossible since \(n>0\).

The fixed schedule uses \(p=32,\ r=(400000000R)^{-1},\ \tau=128(400000000R)^3\). The adaptive schedule uses \(r=1/400000000,\ \tau=4p(400000000)^3\). For fixed power, each step can enumerate a polynomial number of walks, each of fixed length in a graph of polynomial size. Rationals can be summed using polynomial bit lengths by bounding the product of all denominators in this expansion. This complexity observation is separate from the kernel propositions. Finally project onto the Track 73 coordinates if there are at least \(19495m+19494\) of them. Otherwise enough survivors remain. The small eight-wire, sixty-output instance is checked independently on all 256 inputs. That test certifies absence of a hit for the stored target, without relying on how it was found.

## 4. Two-cycles and longer cycles

The shared linear pair cancels in `0x1ee1`. Complement the two nonlinear input slots to obtain AND terms. The cost-seven quadratic for their XOR works on all sixteen assignments. For `0x1be4` the shared slots in `two_cycles` give the five-bit twist. Its cubic has unit margin, whereas a distribution on eight points annihilates all signed quadratic characters. This certifies both degree claims with their respective slot conventions.

In `disjoint_pairs`, the case \(k=0\) returns the empty matching directly; for \(k>0\), if the number of occupied linear-pair bins plus \(2k\) is at most the number of gates, the map cannot be injective and a collision exists. Removing its two members and recursing yields \(k\) disjoint colliding pairs. For the probability bound fix the first half, whose occupied set is \(S\). If \(|S|+2k<n\), failure is impossible. Otherwise \(|S|\ge20r|I|^2\) under the scale hypotheses. On each independent second-half draw the centered upper test \(20r-\mathbf1_S\) has nonpositive mean. Failure would imply fewer than \(2k\) second-half hits on \(S\), hence a tail event at least \(10rn\). The rational product bound below controls it. For \(k>0\), taking \(r=k/(5n)>0\) in `birthday_scale` satisfies the hypotheses at \(n^2\ge80km^2,\ n\ge4k\) (and `birthday_avoid` enforces \(k\ge2646(m+1)>0\)). For \(k=2646(m+1)\) and \(n\) of order \(m^{3/2}\), the resulting error tends to zero. The two halves need no independence assumptions on the other gate slots because the conclusion after finding the pairs is deterministic.

For \(B_L\) multiply the \(L\) linear tests \(1+z+z'\). On the diagonal where each pair is duplicated the sign is parity. Every summand of degree below \(L\) misses a diagonal coordinate. Flipping that bit pairs its contributions with opposite signs. A positive margin would have positive sum. This proves exact degree. The implication for the cycle-count threshold is the arithmetic equivalence stated in the brief.

## 5. Homogeneous inputs

### Exact finite and continuous checks

The weight of layer \(j\) in four independent Bernoulli draws is \(\binom4j t^j(1-t)^{4-j}\). Each control ordinate is twelve times the average sign on that layer. The operators for splitting at one half multiply all ordinates and the common denominator by 16. The polynomial identities for the two children and sign reversal hold over any field. Nonnegative Bernstein weights sum to one on the unit interval, proving that a lower bound on the five child ordinates holds there. The recursive checker needs one passing channel on each leaf. The first run permits depth five with five signed tests in both orientations and an additional excess. This excess is zero away from the two core representatives and equals \(1-\mathbb E A\) there after input negation. The second run permits depth four with eleven signed tests in both orientations. Each uses the rational floor \(1/294\).

`samples` counts the preimages of each four-bit pattern by factoring independent coordinate choices. `law_of_four` identifies the resulting expectations with the actual polynomials. The two factors of a degree-two character give two wire selectors with a dummy constant. Reversal of the first spin vector changes the sign of the score. Input shifts are proved by the four bit exchanges and permutations act by a bijection on the uniform wire space. The output complement can likewise be absorbed in one vector.

### Rational tail bound

For independent draws, assume \(|Z_j|\le2,\ \mathbb E Z_j\le0,\ 0<u\le1/4\). The factors \(1+uZ_j\) are positive and
\[
\frac{1+u^2}{1+uZ_j}\le1+10u^2-uZ_j.
\]
When \(\sum Z_j\ge10uN\), the average of the ratios is at most one. Their product is bounded by one by repeatedly merging two entries on opposite sides of one. The product of the original factors is therefore at least \((1+u^2)^N\). Summing over the uniform product space factors the expectation. Summing over a finite index set of tests gives `simultaneous_tail`.

Choose one signed witness to the mean gap for each input before drawing the wiring. For a missed input its empirical score is below \(N/600\). Apply the tail bound to \(1/294\) minus its per-gate score with \(u=10^{-4}\) and \(2^m\) choices. For uniform output signs and fixed wires use the signed score itself, \(u=10^{-9}\), and \(11\cdot2^{2(m+1)}\) possible tests. Except on the resulting small set every sign score is at most \(N/10^8\).

### From sign scores to a Gram test

Each row vector has squared norm at most one. A common random sign projection preserves pairwise inner products in expectation and has fourth moment at most three. Clip to zero outside \([-128,128]\). The pointwise product error times 16384 is bounded by the sum of fourth powers. Hence aggregate expected error is at most \(6N/16384\). For fixed clipped vectors, maximizing a linear form over each box in turn bounds the score by \(128^2\) times the maximum sign score. Combining the two estimates gives
\[
\mathrm{GramScore}\le 16384N/10^8 + 6N/16384 < N/1000
\]
for positive \(N\). Conversely a sign witness fits on a single Gram coordinate. The predicate `High` asks for rational vectors in dimension \(2(m+1)+1\) with value at least \(N/800\). The two parity orbits use exact linear image membership and the elementary image-cardinality bound.

For the algorithmic interpretation, a Gram matrix of \(2(m+1)\) rows with diagonal bounded by one is positive semidefinite. Rational vectors are dense in the row unit balls by first shrinking and then rounding coordinates. Consequently the strict gap between the sign and small-score regimes allows weak SDP optimization with additive error smaller than \(N/5000\). One may threshold the approximate value at \(N/800\) on these separated regimes. This paragraph explains the interpretation of the rational estimates. The formal statements quantify over the displayed rational tests and make no assertion about a particular SDP solver, its complexity or decisions on intermediate values.

### Interior product zeros

Fix two coordinates and vary the other two. At an interior mean vector every conditional corner weight is positive. If the positive sets of two faces, allowing a complement, are strictly nested, their signed sums cannot both vanish. The exact six-axis comparison eliminates all representatives except `0x1ee1` and the two high parities. Cylinder indicators are products of two affine bit indicators. Conversely the constant, singleton and pair characters are linear combinations of these cylinders. Since fixed-bit probabilities are positive, their vanishing tests are precisely the conditional equations used in `ProductZero`.

On `0x1ee1` three individual faces force the hyperbola and two zero means. Substitution verifies every face. For the mux bound set \(x=z_0,y=z_1,z=z_2\). If \(yz\ge0\) the first square already suffices. Otherwise reverse both \(y,z\) if needed to get \(y\ge0\ge z\). The inequalities \((1+x)y(1+z)\ge0\) and \((1-x)(-z)(1-y)\ge0\) imply \(y-z+x(y+z)\ge-2yz\). The two squares are then at least \((1+yz)^2+4(yz)^2=4/5+(5yz+1)^2/5\).
