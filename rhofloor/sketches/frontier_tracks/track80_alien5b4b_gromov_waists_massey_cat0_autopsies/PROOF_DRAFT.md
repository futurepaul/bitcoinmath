# Track 80 proof guide

Declaration names below are relative to `RhoFloor.Track80`. The umbrella theorem `track80_master_capstone` conjoins every public component theorem, with the hypotheses and quantifiers retained. The common Boolean model comes from [Track67Program](../../../RhoFloor/Frontier/Track67Program.lean) and [Track67Degree](../../../RhoFloor/Frontier/Track67Degree.lean).

## 1. Observations and degree · 6A-1 and 5B-1A–B

For every natural \(n\), `Signal n` is the space of functions from \(\mathbb F_2^n\) to \(\mathbb F_2\). Submodule multiplication is the linear span of pointwise products. Thus `A n` contains constants and coordinate linear combinations, and `Q n` is its square. `Track67.degree_induction` and `Track67.mon_mem` give the square-free interpretation of the powers of \(A\).

An observation bank \(V\) starts at the constants. `Same V x y` means that all its functions agree at the two inputs. Adjoining one observation replaces this relation by its intersection with equality of the new bit (`same_plus`). Membership in `flat V S` requires a representative from \(S\) on every nonempty fiber. An empty fiber accepts zero. The four constructors of `Kind` select the admissibility predicate in `legal`, and `Tests` records successive choices. The triangular case allows dependence on the entire previous fiber.

For a single extra bit \(a\), choose the two representatives over each old cell, filling nonexistent branches by zero. Their first value and their difference give
\[
  f=p+a q,\qquad p,q\in\mathrm{flat}(V,S).
\]
This is `split_flat`. With \(S=A^d\) and \(a\in\mathrm{flat}(V,A^j)\), `descend` raises the old degree bound to \(d+j\). Consequently `Tests.degree` gives \(d+2k\) after eliminating any \(k\) tests and `Tests.linear_degree` gives \(d+k\) for linear tests. The argument covers triangular tests even when their global degrees exceed two.

`affine_parts` splits an affine bit into a linear map and a constant. Constants do not affect equality of tests. `to_projection`, `from_projection`, `projection_iff` and `minimum_projection` identify the linear minimum with the least \(k\) for a map to \(\mathbb F_2^k\) admitting a quadratic on every fiber. Rows can initially be redundant. `full_tests` gives an observation space of dimension \(k+1\) including constants whenever \(w_L\le k\le n\), so the minimum has no rank defect.

`dim_A` gives dimension \(n+1\). The lemmas `grow`, `generate` and `interpolate` extend an affine bank to all coordinates and descend one degree per missing dimension. This proves `ceiling_fit`, `universal_ceiling` and `hierarchy` for all natural \(n\). All natural subtractions truncate at zero.

`pull_waist` applies to any map pulling affine functions back to affine functions. `pullFlat` restricts representatives and the factorization \(uv+\ell\) pulls back termwise. A section gives equality by `retract_waist`. In `stabilize` the projection forgets coordinate zero and the section inserts zero. `change_basis`, `translate`, `shift_affine` and `shift_quad` give the other four invariances for every kind. Adding a quadratic twice cancels.

The full AND has odd weight, so `Track67.low_sum` forces degree at least \(n\) (`and_degree`). Paired products freeze all but at most two factors whenever the observed products are all one. A zero product kills the output. The result `and_separation` gives \(w_L=n-2\) and \(w_S=w_Q=w_T=(n-1)\mathbin{\mathrm{div}}2\). For \(n\ge2\) this is the ceiling of \((n-2)/2\). The separate `and_mc_lower` uses the program degree bound \(s+1\) for any realizing budget \(s\). The large-budget linear waist inequality alone would give a weaker circuit bound.

## 2. Unrestricted circuits · 6A-2 and 5B-1D–E

The predicate `MCle f s` is `Track67.Cheap (A n) s f`. Every gate retains the old span and adds the product of two arbitrary elements of it. `budget` pads with zero products up to the prescribed budget. Thus no use of a gate is consumed when it is read.

**Linear tests.** The Boolean identity \(xy=x(1+x+y)\) lets `normalize_gate` move all dependence on the newest wire to at most one operand. `freeze_prefix` spends two affine tests per early gate. At each stage the entire bank lies in \(A+\mathrm{flat}(V,1)\), so the affine part of a wire can be tested globally even if the constant varies between cells. This uniformity is needed at the end of the prefix.

Among the last four gates, `first_gate` and `second_gate` spend one test each to make both outputs affine on every cell. Apart from quadratics the final new contribution is a triple product \(abc\). Its three factors have coefficients on the two preceding wires in \(\mathbb F_2^2\). `drop_wire` and `pigeonhole` give one of the seven nonempty sums in the prefix bank. Test its affine part. If a singleton is frozen eliminate that factor. If a pair is frozen its product reduces to a multiple of one factor. If the whole sum is frozen use \((a+b+c)ab=abc\). These are `lock_triple` and `last_pair`.

For all \(n\), `linear_one` gives zero at budget one and `linear_two`, `linear_three`, `linear_small` give at most \(s-1\) for \(2\le s\le4\). For \(s\ge4\), `linear_tail` and `linear_large` give \(2(s-4)+3=2s-5\). Smaller realized sizes are included.

**Rank-one test.** Work over a prefix bank \(P\) containing one, affine on each old cell. Let \(g\) be the first of the final three products, \(h\) the second. Normalize the last product to \(ts\), where \(s\) uses at most \(g\) and \(t\) may also use \(h\). If the output omits the last gate or it does not need \(h\), test \(g\). If \(s=g+v\) for \(v\in P\), test \(s\). Now \(g\) is locally affine, \(h\) locally quadratic and \(s\) constant.

Otherwise absorb the optional output copy of \(h\) into a constant shift of \(s\). The residual has form \((r+h)w\) with \(r\in P+\langle g\rangle\), \(w\in P\). If \(h\) uses only \(P\), test \(w\). In the other case normalization writes \(h=(u+g)e\) with \(u,e\in P\). Write \(r+h=l+(u+g)t'\), where \(t'=e\) or \(1+e\) according to the coefficient of \(g\) in \(r\). Test \(t'w\). The result is \(lw+(u+g)(t'w)\), quadratic on either branch. This is the construction in `sr_residual` and `sr_last`.

At budget three, `sr_witness`, `both_fibers` and `sr_wall` specialize to \(P=A\), and `sr_factorization` proves the exact one-test equivalence with \(p+(uv+\ell)q\), \(p,q\in Q\). The converse bound is `sr_obstruction`. For every \(s\ge3\), `tri_prefix` instead observes the first \(s-3\) gate outputs. These are locally quadratic. The preceding construction supplies one last locally quadratic test, proving `triangular_wall` with budget \(s-2\).

## 3. Sharp examples · 6A-2 and 5B-1F

Use the affine bilinear form \(G_f(a,b)=\sum_x f(x)a(x)b(x)\). The kernel computes the small tables by `sumCube_eq` and enforces the dual bases using `dual_certificate`. In particular `five_rank` has rank eight on eight affine coordinates, and `maj_rank` has rank at least six on seven.

If a linear bank \(V\) flattens \(f\), then \(fa\) and \(fab\) remain locally quadratic for \(a,b\in V\). At \(k+2<n\), summation kills \(fab\), so \(V\) is totally isotropic. At \(k+3<n\), the second factor can be arbitrary affine, placing all of \(V\) in the radical. These are `isotropic_bound` for full Gram rank and `linear_radical` for general rank.

* `five_program` realizes the prescribed seven-bit DAG with five gates. Four tests would give an isotropic space of dimension five in a nondegenerate space of dimension eight. Hence `sharp_five` gives linear waist five, an explicit five-gate program and exclusion of budget four.
* `maj6` uses weight at least four. Two linear tests would require radical dimension at least three, contradicting rank at least six. For one rank-one test, \(f=p+(uv+\ell)q\) puts both \(1\) and \(u\) in the radical since \(fu\) still has degree at most four. A constant \(u\) would force degree at most three and zero Gram matrix. This is `sr_six_lower`. The pair parities give the linear upper bound (`maj_linear_upper`). The second elementary symmetric function of the first four bits splits into two rank-one tests (`maj_graded`). The result `maj_exact` gives waists \((3,2,1)\) and excludes three gates.
* `Scrambler.killer_program` realizes the four-gate example. Suppose one test \(h=uv+\ell\) worked. Both \(fu\) and \(fv\) have degree at most four. Their first moments force \(u,v\) constant along directions with little-endian masks 35 and 36 (`Scrambler.directions`). One of these directions or their sum also kills the slope of \(\ell\). Along that direction the derivative would have form \(r+hs\) for affine \(r,s\). For each of the three derivatives \(d\), direct identities certify \(d\in Q\) and a quadratic \(z\) with \(G_{dz}\) of rank at least six. If \(d=r+hs\), then \(ds=rs+d+r\) is quadratic. Hence \(1,s\) are in the radical of \(G_{dz}\), forcing \(s\) constant. Now \(d\) itself has rank at most one, so testing it flattens \(dz\), contradicting `sr_six_lower`. See `Scrambler.rank_resistant`, `Scrambler.killer_lower` and `Scrambler.killer_exact`. Two linear forms of masks 46 and 53 suffice, and a separate general quadratic suffices. The exact waists are \((2,2,1)\).

## 4. Counting and weighted partitions · 5B-1B–C

`Counting.quad_dim` bounds the dimension of \(Q\) by \((n+1)^2\) using products of an affine basis. `Counting.pool_step` uses the two branch representatives to square the pool-size bound at each test. `Counting.reach_bound` counts reachable banks by a union bound. Thus `Counting.triangular_count` counts all functions of triangular waist at most \(k\) by at most \(2^{(n+1)^2(2^{k+1}-1)}\). For natural \(n,k,b\) with \((n+1)^2(2^{k+1}-1)+b\le 2^n\), `Counting.random_tail` bounds their fraction by \(2^{-b}\). This finite statement implies the usual high-probability lower bound \(n-2\log_2 n-O(1)\) by leaving a fixed positive fraction of the table bits unspent.

`Strata.refine_cover` creates global literals for tests chosen separately on each cell. The cells form a unique cover, with empty labels allowed. At budget \(s+1\), fixing just the first operand of each of the first \(s\) gates leaves those gates affine per cell. The last product is quadratic. `Strata.affine_partition` gives \(2^s\) labels, improving the three-way split. The labels are conjunctions of affine equations. `Strata.compress` replaces any such system by at most \(n+1\) equations, using a basis with zero padding. `Strata.encode_partition` and `Strata.partition_count` give at most \(2^{2(n+1)^2m}\) outputs at \(m\) labels. Empty labels allow padding.

For the dictionary cost, a depth-\(k\) triangular tree needs at most \(2(2^k-1)\) complementary test literals. Add at most one quadratic per leaf and one product term per leaf. This gives \(4\cdot2^k-2\) by `Strata.expansion_from_cover`. With \(k=s-2\) for \(s\ge3\), padding budget two to three and handling zero and one directly, `Strata.weighted_wall` bounds cost by \(2^s+s\) for every natural budget. The formal cost charges written terms even if some combine or vanish. The usual minimum with one coefficient per subset can only decrease under this simplification.

`Strata.encode_weighted` and `Strata.dictionary_count` bound the number of outputs at fixed dictionary size \(k\) and term count \(m\) by \(2^{(n+1)^2k+(k+n+1)m}\). The subset masks contribute \(km\). The inference that this count alone forces random cost \(\Omega(2^n/n^2)\) is invalid when both parameters grow. For example, at even \(n\) and \(k=m=2^{n/2}\), the mask charge already equals \(2^n\). This observation concerns the proof, leaving the stronger claim open.

## 5. Boolean evaluation and the non-étale lift · 5B-2A–B

For a field \(k\), any natural \(n\) and any subset \(V\subseteq\{0,1\}^n\), `Boolean.indicator_eval` gives a polynomial indicator for each point, multiplying \(X_i\) or \(1-X_i\) according to its bit. Interpolation proves `Boolean.onto` even for the empty set. With \(I(V)\) defined as the kernel of restriction, the Boolean ideal lies in \(I(V)\) by `Boolean.boolean_le`. The first isomorphism theorem gives the algebra equivalence `Boolean.split`. Semisimplicity transfers from the product of fields in `Boolean.etale_collapse`. Each centered variable evaluates to zero at its point by `Boolean.point_differential`. The centered differential is therefore zero on exterior generators. For a defined triple with zero differential the adjacent products vanish and zero defining chains suffice (`Boolean.zero_triple`). This statement means zero belongs to the product even if its indeterminacy is nontrivial.

For \(P_4\) use exactly
\[
 A=k[X_0,X_1,X_2,X_3]/(X_0^2,X_1^2,X_2^2,X_3^2,X_0X_1,X_1X_2,X_2X_3).
\]
`PathRing.kill` proves the seven relations. Each generator is integral by its square relation, and together they generate the quotient algebra, proving `PathRing.artinian`. This lift retains nilpotents. The proof takes this specified quotient as input and makes no assertion identifying general projective reductions.

In `Koszul` the chain groups are \(A,A^4,A^6,A^4,A\), indexed by increasing exterior subsets in lexicographic order. The complex ends at four, so there are no top boundaries. The maps `d1` through `d4` are signed deletion maps. The positive-degree products `m11`, `m12`, `m13`, `m31`, `m22` use exterior signs, with other orders determined by graded commutation and products above degree four zero. `complex`, `associative`, and `leibniz11`, `leibniz12`, `leibniz13`, `leibniz22`, `leibniz23`, `leibniz14` check the coordinate identities over an arbitrary commutative ring.

Set \(a=x_0e_0,b=x_2e_1,c=x_3e_3\). They are cycles. Choose \(u=x_0e_{012}\), \(v=0\). Then \(du=ab,dv=bc\) and \(uc+av=x_0x_3e_{0123}\) by `PathRing.cycles`, `PathRing.primitives` and `PathRing.triple_value`. The plus sign corresponds to homological degree one. `Koszul.cycle` proves closedness. `Koszul.change_system` puts differences of values in the indeterminacy, and `Koszul.representatives` proves equality of value sets after adding arbitrary degree-two boundaries to the inputs.

**The cancellation check matters.** A single component of a three-cycle need not be annihilated separately by each variable in its exterior index. Instead, for arbitrary defining chains let \(a',b'\) be the 012 and 013 coefficients of the first chain and \(c',d'\) the 023 and 123 coefficients of the second. Two of the coupled boundary equations give
\[
 a'x_2+b'x_3=x_0x_2,\qquad c'x_0+d'x_1=0.
\]
The coefficients of 02 and 13 force the linear coefficients \([x_0]a'=1\) and \([x_3]d'=0\). Reading 03 in \(a'x_3+x_0d'\) now gives one. These coefficient tests descend to the quotient because no generator divides a surviving pair (`PathRing.vanishes`, `PathRing.read_pair`, `PathRing.separate`). The argument permits arbitrary, even inhomogeneous, coefficient-ring elements and works over every field. `PathRing.excludes_zero` and `PathRing.path_massey` establish the obstruction modulo the full degree-three cycle indeterminacy.

The separate Python calculation uses bidegrees (homological, internal). Multiplying 3-cycles representing \(H_{3,4}\) by \(a\) on the left or \(c\) on the right adds \((1,2)\). The indeterminacy image \(aH_{3,4}+H_{3,4}c\) in \(H_{4,6}\) has dimension two over both \(\mathbb Q\) and \(\mathbb F_2\). Its basis consists of the classes of \(x_0x_2e_{0123}\) and \(x_1x_3e_{0123}\). Each has homological degree four and internal degree six, counting two polynomial factors and four exterior generators. No boundaries enter from homological degree five.

## 6. Vertex links and intrinsic distance · 5B-3A–B

For any natural \(n\) and \(f\in Q\), the difference \(D_c f(x)=f(x+c)+f(x)\) lies in \(A\) by expanding products (`quadratic_diff`). Its first differences are constant by `affine_stable`. Evaluating such a difference at \(x\) and \(x+a\) gives the eighth corner from the other seven, at either level \(t\) (`zero_link`). More generally, if \(x\), every single displacement and every pair of distinct displacements in a finite list give value \(t\), `flag_link` proves the sum does too. Apply this to each sublist to obtain the cube on a clique of coordinate directions. This is local information.

For every \(n\ge3\), `Coil.all_coils` gives length \(6\cdot2^{\lfloor(n-3)/2\rfloor}\). The seed is the six-cycle through 000, 001, 011, 111, 110 and 100. `Coil.doubling` removes its last vertex, runs the path forward in layer 00 and backward in 11, and adds the endpoint bridges in 01 and 10. Cross-layer chords are impossible by Hamming distance. The bridges meet only the corresponding endpoints. The old endpoint wrap edge disappears. `Coil.pad` inserts a constant bit for even dimensions.

For an induced cycle of length \(L\ge6\), `Coil.adjacent` identifies every edge. `Coil.walk_lower` and `Coil.walk_exact` certify the intrinsic distance \(\min(|i-j|,L-|i-j|)\) by a one-step bound and a shortening walk. `Coil.twiceDelta` is the least integer four-point defect bound. For even \(L=2m\ge6\), the points \(0,m,\lfloor m/2\rfloor,m+\lfloor m/2\rfloor\) give \(2\delta\ge2\lfloor L/4\rfloor\) by `Coil.four_quarters`. This retains the floor at the seed. `Coil.exponential` yields \(\delta\ge2^{\lfloor(n-3)/2\rfloor}\). The witness in `Coil.escape` beats \(Cn\) beyond any prescribed natural threshold \(N\), for every natural \(C\). Only the lower bound on hyperbolicity is needed.

## 7. Walsh coefficients and affine gluing · 7A-1 and 8A-1

`Walsh.coefficient` uses the product of coordinate signs for \((-1)^{\alpha\cdot x}\). Orthogonality factors the unmodified sum into one-bit sums, giving zero or \(2^n\) (`Walsh.baseline`). Each truth-table one changes it by \(-2\) modulo four (`Walsh.correction`). For every odd-weight Boolean table on \(n\ge2\) inputs and every frequency, `Walsh.parity_lock` gives remainder two, divisibility by two and failure of divisibility by four. `Walsh.one_bit_failure` exhibits the counterexample to the attempted \(n\ge1\) extension.

Write \(D_a f(x)=f(x+a)+f(x)\). The plane with parallel edges at \(x,y\) is flat exactly when these differences agree. Degenerate choices impose tautologies. `sections f` consists of the functions \(g\) satisfying every such equality. For each fixed direction, \(D_a g\) factors through the single bit \(D_a f\). It is constant or differs from \(D_a f\) by a constant. Thus either \(g\) or \(f+g\) has a constant difference in that direction. Each set of constant-difference directions is closed under addition (`stable_add`). Two proper such sets cannot cover the vector space, since adding witnesses outside each would give a direction outside both. By `affine_stable` one function is affine. This proves `sections_eq` in every dimension, with no base-case enumeration.

The whole-cube flat-plane-compatible parity quotient `Glue f` is \(\mathrm{sections}(f)/A\). For every \(n\), `glue_dimension` gives dimension zero if \(f\in A\) and one if \(f\notin A\). In the second case the class of \(f\) generates it (`glue_nonaffine`).

Let \(U\) be the union of the nondegenerate flat affine 2-planes (`flatCover`). The Čech connecting image for this cover uses restrictions to \(U\). Compatible local affine functions give a function on \(U\), and any such function extends arbitrarily off \(U\) to a whole-cube section. Indeed, on a four-point plane the single parity equation is equivalent to affineness. The connecting class vanishes exactly when one global affine function agrees on every plane. Thus the image is modeled by \(\mathrm{sections}(f)|_U / A|_U\). Restriction can lose a class when \(U\) misses vertices.

For every \(n\ge2\) and \(x_0\), take \(f=1_{\{x_0\}}\). A plane with independent directions has four distinct vertices, so its parity is odd exactly when it contains \(x_0\) (`pointMass_flat_iff`). Two coordinate directions at \(x_0\) witness non-affineness (`pointMass_nonaffine`), hence `pointMass_glue` gives dimension one. Every flat plane avoids \(x_0\), so \(f|_U=0\) (`pointMass_vanishes`). Each compatible section therefore agrees with one global affine function throughout \(U\) (`pointMass_restriction`), giving connecting image dimension zero. For \(n=2\) the cover is empty. For \(n=3,x_0=0\), `pointMass_three` exhibits a flat plane, and the verifier counts seven.

Adding an affine function preserves plane parity and changes the restricted signal by the same affine function. The verifier computes both quotient dimensions on every affine coset and independently tests for a single affine lift on \(U\). Exactly the point-mass cosets give discrepancies, \(8/16\) at \(n=3\) and \(16/2048\) at \(n=4\).

## 8. Curvature and dimension · 9A-1

For all natural \(r\), let \(w,g:\mathbb F_2^r\to\mathbb R\). The conventions are \(Lg(x)=\sum_a w(a)(g(x+a)-g(x))\), \(\Gamma(g,h)=(L(gh)-gLh-hLg)/2\), \(\Gamma_2=(L\Gamma(g,g)-2\Gamma(g,Lg))/2\). See `Cayley.generator_identity`. With \(g(0)=0\), `Cayley.gamma_zero` and `Cayley.iter_identity` yield
\[
 \Gamma(g,g)(0)=\tfrac12\sum_a w(a)g(a)^2,\qquad
 \Gamma_2(g,g)(0)=\tfrac14\sum_{a,b}w(a)w(b)(g(a+b)-g(a)-g(b))^2.
\]
Interchanging the two increments cancels the mixed terms. These identities require no sign or normalization condition on the weights.

Let \(M=2^r\), \(S=\sum g\) and \(E=\sum g^2\). Translation invariance gives the unweighted double sum \(3ME-2S^2\) (`Cayley.square_sum`). For constant off-zero weight \(t\), the three values \(Lg,\Gamma,\Gamma_2\) at zero are \(tS,tE/2,t^2(3ME-2S^2)/4\) (`Cayley.uniform_moments`). Cauchy–Schwarz gives \(S^2\le(M-1)E\), with equality for the indicator of the punctured cube. For \(r\ge1,t>0\), `Cayley.uniform_sharp` and `Cayley.optimal` give the best separate bounds \(K\Gamma\le\Gamma_2\), \((Lg)^2\le N\Gamma_2\), with \(K=t(M+2)/2\), \(N=4(M-1)/(M+2)\). The witness has positive denominators. `Cayley.bounded_dimension` proves \(N<4\). At \(t=1/M\) this gives \(K=1/2+1/M\) (`Cayley.complete_walk`). At \(t=1/(M-1)\) it gives the strictly larger \((M+2)/(2(M-1))\) (`Cayley.loopless_walk`). Centering and translating a test function explains why the origin calculation is the relevant one for a Cayley chain.
