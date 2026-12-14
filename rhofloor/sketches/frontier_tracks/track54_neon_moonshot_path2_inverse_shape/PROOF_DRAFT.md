# Track 54 · Proofs and scope

The results are in the RhoFloor.Frontier.Track54 namespace. [track54_master_capstone](../../../RhoFloor/Frontier/Track54.lean#L14) states all 45 conclusions together. The [audit](TRACK54_LEAN_STATUS.md) records the imports, declaration locations, build and exact dependency output. Numerical cross-checks below use [a separate verifier](verify_track54.py).

## 1 · Which wires are available together?

### T54.0a · The obstruction and its exact model

Write $F=\mathbb F_2$, $B_n=F^{F^n}$ with pointwise operations, and $W[z]=W+Fz$ for $W\le B_n$. An [MCAffine](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L20) mask evaluates to a constant plus a dot product. A length-$s$ [MCProgram](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L32) starts with the input vector and appends products of two affine masks on the current vector. An [MCCircuit](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L36) reads affine masks on the final vector. This is the local affine-mask model used to avoid importing the large certificate dependencies of the older Boolean MC development.

The space [wireSpace](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L52) consists of all available affine readouts, including one. Its initial value $W_0$ is the affine subspace. Splitting off the last mask coefficient, and conversely appending that coefficient to an old mask, gives [wireSpace_gate](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L82). Appending the product $uv$ replaces $W$ by $W[uv]$ exactly.

For [StratifiedCircuitObstruction](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L101), let $b$ be the initial bound and $T$ the monotone step, with $b\le T(b)$. The initial inequality and gate inequality give $\phi(W_j)\le T^j(b)$ by induction. Since $\phi_{\rm tgt}(f)\le\phi(W_j)$ whenever $f\in W_j$, computing $f$ at cost $j\le s$ would imply $\phi_{\rm tgt}(f)\le T^s(b)$. This proves [stratified_obstruction_mc_lb](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L114) in any preorder.

For [flagClosure](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L129) the ordered set is the powerset of subspaces, ordered by inclusion. Send $W$ to its down-set and $f$ to the singleton containing $Ff$. Start at the down-set of $W_0$. One step sends $S$ to all $V$ for which there are $W\in S$ and $u,v\in W$ with $V\le W[uv]$. Both inputs must come from the same space. Zero products allow padding. Inductively each space reached after $j$ steps lies in the readout space of one length-$j$ program. Choose affine masks for the two inputs there, append the product and use the gate equality. In particular, reaching $Ff$ supplies a readout for $f$. The preceding lower bound gives the converse in [stratified_obstruction_universal_exact](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L144). At budget zero, evaluating a putative affine AND at 00, 10 and 01 sets its three coefficients to zero, contradicting 11. This is [flagClosure_separates_and](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L169).

[bool_program_flag](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L230) inducts on the Cslib program used by the repository. Keep every old wire as a readout, with false and true encoded as 0 and 1. Constants and NOT use a zero product, AND uses $uv$, and OR reads $u+v+uv$. Each original gate consumes one slot. If a family on $n$ inputs had HasPolySizeCircuits with input-length function id, some $c,d\in\mathbb N$ would suffice at every length with budget $cn^d+c$. Separation for each such pair at some length contradicts this simulation, yielding [stratified_obstruction_superpoly_not_ppoly](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L258). The separation hypothesis remains substantive.

### T54.1–3 · Three ceilings

[diamond](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L276) starts with two indeterminates over ℤ and sends $(u,v)$ to $((u+v)u,(u+v)v)$. Sharing the sum uses two multiplication gates per layer. The new sum is $(u+v)^2$. Initially the first polynomial and the sum both have degree one. Their positive degrees ensure nonvanishing, so total degrees add in products. Thus both degrees double, giving $2^d$ for the first output and $2d<2^d$ from $d=3$ onward by induction in [diamond_formula_ceiling](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L282). Addition is free in this count. The witness uses ordinary polynomial degree before Boolean reduction.

For $n\ge1$ split off the first coordinate. The bijection $F\times F^{n-1}\simeq F^n$ partitions the domain into exactly $2^{n-1}$ lines parallel to the nonzero first basis vector. On the line with tail $y$ take $a=f(0,y)$ and $b=f(1,y)-a$. The two field elements exhaust the tests of $a+bt$. This includes $n=1$ in [universal_affine_partition_le_two_pow_pred](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L326).

Suppose a natural-valued statistic satisfies $\phi(W[z])\le\phi(W)+1$ for **every** $z$. Adjoin the $m$ desired outputs themselves to $W_0$, one by one. [vector_space_functor_cap](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L308) gives a containing space with statistic at most $\phi(W_0)+m$, including the empty list. [vector_space_single_cap](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L321) specializes the argument to one extension. Such an arbitrary extension may lack a product representation, so the cost bound applies to the relaxed test.

### T54.4a · Triangular elimination

Let $R$ be any commutative ring. In [GateSeq](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L352) the right side $C_j$ lies in $R[x,z_{<j}]$ by its type. Products of affine forms are a special case. Rename into the full ring and put $g_j=z_j-C_j$. Recursively substitute earlier expanded right sides to obtain $p_j=C_j(x,p_{<j})$ in $R[x]$. The map [sigmaC](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L391) fixes inputs and translates $z_j$ by $+p_j$. Translation by $-p_j$ is inverse because each $p_j$ uses only inputs.

In any quotient killing the earlier $z_i$, the translated right side equals $p_j$ by equality of substitution maps on generators. Hence the translated $g_j$ equals $z_j$ there by [shifted_test](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L399). First take the quotient by all gate variables to get one ideal inclusion. Then take the quotient by the translated ideal and induct on $j$ to get the reverse inclusion. This proves [gateIdeal_triangular_automorphism_eq_vars](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L420) at arbitrary depth. Equality holds for the ideals. Individual generators can differ by earlier-variable terms.

Evaluation at $z=0$ has the input inclusion as section. In the quotient by the variable ideal, inclusion after evaluation equals the quotient map on every generator, so the kernel is precisely that ideal by [dropGates_ker](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L441). Transport the quotient along the equivalence and use surjectivity to get [gateIdeal_quotient_equiv](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L462), also when there are no gates. The separate finite Hilbert and colon checks for homogeneous examples in Python make no general assertion about homogenization.

### T54.5 · Inverting by simultaneous constraints

[gateCheck_iff](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L482) removes the last coordinate and restores it with the prescribed product. By induction the satisfying vectors are exactly the full runs on some input, including the empty program. [quadLift](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L494) imposes these $s$ quadratic constraints and the $n$ affine output equations for $y$. If the forward circuit computes a bijection $e$, its run on $e^{-1}(y)$ satisfies the constraints. Every satisfying run has that input by injectivity. This proves [quadLift_collapse_of_bijection](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L497). The original coordinates survive every append, giving [quadLift_reads_inverse](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L509). Solving the system in the reverse direction has no imposed evaluation order.

In $\mathbb F_{32}$, $x^{32}=x$ implies $x^{63}=x$, including zero. Since $3\cdot21=63$, both composites are the identity. [gf32_inverse_quadLift](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L525) also gives $(x+t)^3-x^3-t^3=x^2t+xt^2$ in characteristic two. Frobenius squaring is binary linear, so each of the five output coordinates of the cube is quadratic at most. Python uses the basis modulo $t^5+t^2+1$ and Möbius inversion to check exact maximum coordinate degrees 2 and 3. Lean proves the field identities and the general circuit theorem separately.

## 2 · Multiplication in the wire space

### T54.6 · A dimension increment independent of depth

Assume $1\in W$. Write $W^2$ for the span of pointwise products. The subspace [reduced](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L17) of functions vanishing at the zero input represents $W/F1$ by $w\mapsto w-w(0)1$. Multiplication modulo $W$ is bilinear and alternating since $w^2=w$. Hence [wireMulModW](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L33) is a linear map out of the second exterior power. Its range is $W^2/W$ by [wire_range](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L37). Indeed the products of reduced representatives differ from arbitrary products by elements of $W$, and decomposable blades span. Put $r=\dim W$ and write $K(W)$ for the kernel dimension. Rank-nullity and $\dim\Lambda^2(F^{r-1})=\binom{r-1}2$ give [nullity_identity](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L65),

$$
K(W)+\dim W^2 = \binom r2+1 .
$$

For any $z$, let $A=\{w\in W:zw\in W^2\}$ as in [absorb](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L84). Since $z^2=z=z1$, the product space of $V=W[z]$ is $W^2+zW$. Modulo $W^2$ the added image has dimension $r-\dim A$ by [product_growth](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L87). If $z\notin W$, subtract the two dimension identities and use $\dim V=r+1$ to get [wire_extension_nullity](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L145),

$$ K(V)=K(W)+\dim A . $$

For $z=uv$, $u,v\in W$, all of $1,u,v$ lie in $A$ by idempotence. They are independent. A constant $u$ would put $uv$ in $W$, as would $v=c+du$ since $u^2=u$. This gives [absorption_three](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L122). Induction on a [QuadraticFlag](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L154) of $s$ strict extensions proves [wire_algebra_mul_kernel_ge_three_mul_s](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L159), starting even at a non-affine base containing one. Apply [flag_of_program](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L176) to obtain [wire_kernel_mcCircuit](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L185) for any number of outputs. Repeating a wire need not increase the kernel, which explains the nonredundancy hypothesis.

### Exact disjoint and chain dimensions

For a support $A$ let $m_A$ be its squarefree monomial. Evaluation on the indicator of $A$ sums coefficients indexed by subsets of $A$. Induction on strict subsets proves [mono_independent](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L199). Products correspond to unions, so for a family $S$ containing the empty support, [mon_nullity](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L241) gives

$$ K(\langle m_A:A\in S\rangle)=\binom{|S|}2+1-|\{A\cup B:A,B\in S\}| . $$

For the empty support and all singletons the product supports have sizes at most two, giving zero nullity by [singles_nullity](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L364). Suppose a new support $Z$ is already an old pairwise union and each old support is contained in $Z$ or disjoint from it. An old support $T$ not contained in $Z$ contributes a distinct new union $Z\cup T$ since it can be recovered by removing $Z$. Two old supports cannot already give this union. Covering $Z$ and an outside point would require one disjoint support and one containing all of $Z$, forcing the latter to equal the missing $Z$. All contained supports contribute just $Z$. The displayed identity therefore increases by the number of contained supports, as in [laminar_step](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L255).

For pairwise disjoint two-element supports, the contained old supports are the empty set and two singletons. This proves [wire_kernel_disjoint_exact](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L413) with value $3s$. For nested supports of size $i+2$ at zero-based step $i$, each new support is a union of the previous one and one new singleton, starting with two singletons. The count is $1+(i+2)+i=2i+3$. Summing gives $s(s+2)$ in [wire_kernel_chain_exact](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L436). Both cover $s=0$.

### T54.6b · Disconnected inflation

[b3Masks](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L482) takes the empty support, six singletons, the three pairs on indices 0,1,2 and their triple. The 11 supports give 35 unions, hence $K=55+1-35=21$. [f1](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L487) is the sum of the full monomial and supports 04, 25, 234, 13 and 015 in zero-based notation. The full support occurs in neither the unions nor the tail. Independence excludes $f_1$ from $W^2$, hence from $W$. The extension therefore has dimension $12=7+5$ and kernel at least $21>3\cdot5$ by the arbitrary-extension identity. This is [wire_kernel_b3_inflation_counterexample](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L489). The extension is intentionally disconnected from the previous product span. Independent bit-vector elimination gives exact extended nullities 25 for $f_1$ and 22 for the second sketch target. The value 21 is exact for the base only.

### T54.7 · Annihilators give natural properties

[BoolPoly](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L527) represents squarefree Boolean ANF with degree bound $D$ on $N$ inputs, allowing constants at every bound. A split represents $R+x_0Q$ on $N+1$ inputs with degree bound $D+1$, where $R,Q$ on the tail have bounds $D+1,D$. This decomposition groups monomials according to whether they use $x_0$. Nonzero means the evaluated function is true somewhere.

For the two restrictions, [weight_split](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L539) adds the weights of $R$ and $R+Q$. If $Q$ is nonzero, every point where it is one contributes exactly one, and induction on $Q$ suffices. Otherwise the weight doubles and induction applies to nonzero $R$. A nonzero constant is one. Thus [reed_muller_min_weight](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L548) gives $2^N\le 2^D\operatorname{wt}(P)$ even for overestimated degree.

[polyCircuit](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L583) implements each constant with one gate and each split with one AND and four gates for XOR via $(x\lor y)\land\neg(x\land y)$. Composition and wiring prove [polyCircuit_eval](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L589). For size $S$, the stronger induction hypothesis $S+5\le6(N+1)^D$ closes because $(N+2)^{D+1}\ge(N+1)^{D+1}+(N+1)^D$. See [polyCircuit_size](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L607). For $N=2^n$, packing is a bijection from truth tables onto Boolean vectors, so it transports the weight sum. Vanishing on every packed ComputableInSize $s$ table gives usefulness. Together these are exactly [annihilator_of_circuit_range_is_natural_proof](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L622), with numerator 1, denominator $2^D$, construction budget $6(2^n+1)^D$ and exclusion budget $s$. No cryptographic assumption enters.

### T54.7b · The small hypersurface

Pack input $(x,y,z)$ at bit $x+2y+4z$. Denote the ANF coefficients of $x,y,z,xy,xz,yz,xyz$ by $a,b,c,d,e,g,h$. [P3_anf](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L650) computes them by subset parity and evaluates over $\mathbb F_2$

$$ P_3=h(ab+ac+bc)+d\,e\,g+de(b+c)+dg(a+c)+eg(a+b). $$

For a singled-out variable the four assignments of the other two select rows of the outer binary gate. Its two rows can be arbitrary bit pairs and the four selector bits are an arbitrary inner table. This is [twoGates](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L666). [B2Size3Le2](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L699) allows each of the three choices. Any two-gate circuit using all three variables must have this shape up to argument order. Functions using at most two variables are included by passing the inner result through. Constants and repeated inputs are covered as well.

[fits_iff](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L675) checks that one observed row together with one of the other three covers all four, equivalent to the existence of two rows and four selectors. Kernel reduction on all 256 bytes gives [exact_deg3_hypersurface_b2_size_le_2_n3](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L706) and [P3_exact_weight](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L712). There are 152 zeros and 104 ones. Python independently enumerates arbitrary gate inputs with constants and all 16 binary operations. It also checks degree three and one-dimensional annihilator space through degree three on the 152 zeros.

## 3 · Relative area and shared proofs

### T54.8a · Triangular definitions

Let $X$ be any type of old generators. [Definitions](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L13) assigns each new $z_j$ a word $W_j$ on $X$ and earlier generators. Recursively evaluating that word defines [expandWord](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L17). Freeness extends this assignment and the identity on $X$ to [psi](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L22). Applying the homomorphism to old words gives them back by [psi_old](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L30). Applying it to $z_j W_j^{-1}$ gives one by [psi_kills](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L36).

A cell contributes $c r^{\pm1}c^{-1}$. Given a list representing an old word with relators from the old image or the extensions, filter for membership of the underlying relator in the old image, retaining such cells even in case of overlap. Map their conjugators and relators through the retraction and keep their signs. Every dropped factor maps to one. List induction gives the same product in the old group and exactly the filtered length in [freeGroup_ext_retraction_preserves_relator_area](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L52). Consequently the least old area is at most the number of old cells in any such representation. Conversely, an old representation embeds with its full length. No estimate on expanded word length is needed.

### T54.8b–c · Congestion, grids and free cones

A filling assigns a finite subset of $S$ triangle indices to each ordered triple from $N$ vertices. Count incidences by triples and then by triangle. With at least $\delta$ members per set and at most $\kappa N^2$ uses per triangle,

$$ N^3\delta\le\sum_t\operatorname{usage}(t)\le S\kappa N^2 . $$

Cancel $N^2$ for positive $N$. For $N=0$ use $\kappa\ge0$. This proves [superlinear_dehn_2d_congestion_lb](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L92) for rational $\kappa$. With bounded congestion and superlogarithmic $\delta$ along growing $S$, the inequality forces $S/N$ to exceed every constant multiple of $\log S$ for positive $N$. The geometric load and area estimates are hypotheses.

Use additive edge labels $H,V,D$ for horizontal, vertical and northeast edges. In square $(i,j)$ the two oriented triangles give $H_{ij}+V_{i+1,j}-D_{ij}$ and $D_{ij}-H_{i,j+1}-V_{ij}$. Summing cancels internal edges and leaves [gridBoundary](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L110) by [grid_triangles_fill](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L113). For the integer weights $H=0$, $V_{ij}=2i$, $D_{ij}=2i+1$, both triangles have weight one by [grid_unit_triangle_weights](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L145). The boundary weighs $2L^2$. Any sum of $t$ integer contributions bounded above by one with this total has $t\ge2L^2$.

Free cone triangles instead contribute the oriented boundary edge plus $r_i-r_{\pi(i)}$. For any enumeration of the four sides and any permutation $\pi$ the radial terms cancel by [grid_cone_fill](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L154). In particular take cyclic order. [free_cone_grid_collapse](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L130) counts $4L$ such triangles against $2L^2$, with strict inequality for $L>2$. These statements use additive chains and the old unit-weight bound. Free cone faces have no such bound.

### T54.9 · A linear derivation in BS(1,2)

Write $T_n=b^nab^{-n}$. [BS12DagProof](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L176) stores equalities of free words in reverse chronological order. A line can introduce $bab^{-1}=a^2$, square an earlier equality, conjugate by $b$, use transitivity, or finish from $u=a^k$ by concluding $uau^{-1}a^{-1}=1$. In every group satisfying the relation the rules preserve equality by [BS12DagProof.sound](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L184). The last rule uses commutation of a power with its base. The rational permutations $a(x)=x+1$, $b(x)=2x$ satisfy $2(x/2+1)=x+2$, yielding [bs12_sound_affQ](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L214).

At level $j\ge0$ retain the two lines

$$ b a^{2^j} b^{-1}=a^{2^{j+1}},\qquad T_{j+1}=a^{2^{j+1}} . $$

At level zero one line serves both roles. Square the first line to advance it, conjugate the second to obtain $T_{j+2}=b a^{2^{j+1}} b^{-1}$, then use transitivity. These three additions prove [bs12_shared_lines](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L226) with $3j+1$ lines. Take $j=n-1$ and finish once. [bs12_commutator_linear_dag_proof](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L251) uses two lines at one and $3n-1$ for $n\ge2$. At 12 this is 35. The comparison expression $2(2^{12}-1)=8190$ is arithmetic. A lower bound for uncompressed van Kampen area, bit length of the words and an Extended Frege translation are outside this derivation.

## 4 · Stabilizers, degeneration and flattening

### T54.10a · What the Jacobian counts

For a nonzero homogeneous polynomial $f$ of degree $d>0$ over ℚ in finitely many variables define [jacAction](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L571) by

$$ J(A)=\sum_{i,j} A_{ij} X_j\partial_i f . $$

The Lie stabilizer of the line is $J^{-1}(\mathbb Q f)$, while the kernel consists of linear syzygies of the listed partial derivatives. Euler gives $J(I/d)=f$. Subtracting an appropriate multiple of $I/d$ leaves a kernel vector. The added line meets the kernel trivially as $f\ne0$. This is [stabilizer_kernel_plus_one](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L557) applied in [lie_stabilizer_dim_eq_jacobian_betti_add_one](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L576). The Betti terminology here measures the linear relation space on this presentation. For dependent generators one must distinguish it from a Betti number after minimizing the presentation.

For the three concrete cubic computations, [code3](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L723) encodes the nine exponents as base-four digits. Each digit is at most three. [derivativeColumn](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L730) replaces each occurrence of $i$ in turn by $j$, retaining its coefficient. This counts multiplicities and represents $X_j\partial_i$ on triples. [jac_euler](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L756) counts the three diagonal contributions to each term, including repeated variables. The concrete [symDims](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L783) uses this coefficient matrix and its cubic vector. The abstract polynomial identity above is separate.

For a sparse column $v$, read coefficients by summing all occurrences at each index. A nonzero pivot $c=v_i$ clears another column $w$ to $cw-w_i v$ when $w_i\ne0$, leaving it unchanged otherwise. With $v$ retained this preserves the span over ℚ. Every cleared column has zero coordinate $i$, so the pivot contributes one independent dimension by [pivot_step](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L655). A column without a pivot is zero. Induction with fuel equal to the list length proves [sparseRank_correct](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L701) and [jac_rank](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L742) identifies the computed number with matrix rank.

[signedCubic](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L778) uses the six row-major permutation terms, assigning the argument to odd permutations. With arguments $-1,1$ and then the Fermat sum of nine cubes, kernel reduction gives ranks $65,77,81$ on 81 columns. The polynomials have explicit nonzero coefficients. Rank-nullity and the extra line give [det3_stabilizer_17_16](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L799), [perm3_stabilizer_5_4](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L802) and [generic_cubic_witness_1_0](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L805). The last is a witness of minimal stabilizer dimension. A nonzero maximal minor at that point also explains why the corresponding full-rank condition holds on a nonempty open set. Lean certifies the point, leaving generic-locus and asymptotic density statements outside the theorem.

### T54.10b · Singular affine determinant pencils

Let $M(x)=A+\sum_i x_iB_i$ be an $s$-square affine pencil over any field in $N$ variables, $q=\det M$, and $q(x)=0$. Select a nonzero right nullvector $w$ of $M(x)$. Define $L$ by its columns $B_i w$. For $u,v\in\ker L$ the formal pencil on $x+tu+zv$ still kills the nonzero constant vector $w$. Thus the restricted determinant is identically zero as a polynomial. The derivative of this substitution is proved in [plane_deriv](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L26) by polynomial induction. Differentiating in the two parameters at zero gives $u^THv=0$ for $H=\operatorname{Hess}q(x)$ by [plane_zero](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L39). The argument works over finite fields because it uses polynomial identities.

Take a basis matrix $B$ for $\ker L$ of dimension $r$. From $B^THB=0$ we obtain $\operatorname{rank}(HB)\le N-r$. The rank inequality for a product gives $\operatorname{rank} H+r-N\le\operatorname{rank}(HB)$. Hence $\operatorname{rank}H\le2(N-r)=2\operatorname{rank}L\le2s$ by [isotropic_bound](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L60) and [det_s_singular_hessian_rank_le_two_mul_s](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L108). The premise is singularity of the matrix value. No smoothness or corank-one assumption is required.

### The integer witness

Index the nine entries in row-major order. The permanent [perm3](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L216) has its usual six monomials. At [tiny](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L220),

$$ A_*=\begin{pmatrix}1&-1&-1\\-1&1&1\\1&-1&2\end{pmatrix}, $$

[perm3_tiny_zero](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L241) gives zero over every commutative ring. Formal second partial derivatives evaluated over ℤ give the displayed matrix [H9](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L277) by [perm3_tiny_hessian](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L327). In [H9_det](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L312), permute rows by $(0\ 4)(1\ 3)(2\ 5)$ to obtain $PH$. The kernel checks $L_9 PH=U_9$ and triangularity of [L9](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L288) and [U9](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L299). Their diagonal products are 576 and $-73728$. With $\det P=-1$ this forces $\det H=128$. Coefficient maps commute with differentiation and determinants by [map_hessDet](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L176). Integer transport proves [perm3_tiny_witness_hessian_det_eq_128](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L336) over any commutative ring. Since $128=2^7$, [perm3_hessian_full_rank_9](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L350) gives rank nine over every field of characteristic different from two.

### Why the bound passes to a border

[Place](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L140) comprises a GCD domain $O$, a local homomorphism $O\to E$ into a field and an embedding $k\to E$ of the target field. Here locality means that elements mapping to units are units. [BorderDet](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L154) asks for a polynomial $q$ over $O$ reducing to the given polynomial over $E$ and becoming a size-$s$ affine pencil determinant over $\operatorname{Frac}O$. The pencil entries themselves may have poles. [borderDetComplexity](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L161) takes the infimum of such sizes in the extended naturals. This covers constant specializations and discrete valuation degenerations. Equivalence with other definitions via orbit closure is outside the formal result.

Suppose $2s<9$. For the generic determinant $p$, put $D(p)=\det\operatorname{Hess} p$. For every prime ideal containing $p$, pass to the fraction field of the quotient. The images of the variables give a singular point of the coefficient-extended pencil, so the rank bound forces $D(p)$ to vanish there. The quotient embeds into this field, hence $D(p)$ belongs to every such prime. The radical criterion [singular_radical](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L183) yields $p\mid D(p)^m$ for some $m$.

Apply the line substitution [across](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L222), $x=A_*+t(I-A_*)$. The restriction of $q$ is primitive over $O$ because its reduction evaluates to one at $t=1$ by [across_one](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L238). Every common scalar divisor therefore maps to a unit and must itself be a unit. The generic divisibility descends along this line by Gauss's lemma. Reduce it and evaluate at $t=0$. The divisor becomes zero, forcing the reduced Hessian determinant power and hence the determinant itself to be zero. Injectivity of $k\to E$ gives [border_specialization](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L245). This avoids assuming that $A_*$ is already a zero of the generic pencil. The integer certificate now contradicts $s<5$ in characteristic other than two, proving [borderDetComplexity_perm3_ge_five](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L356).

For finiteness, put $x$ equal to the first row, $y$ equal to the last row transposed, and let $M$ have zero diagonal with off-diagonal entry $M_{ij}$ equal to the middle-row variable in the remaining column. The matrix [seven](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L813) is

$$ \begin{pmatrix}0&x&0\\0&I_3&M\\y&0&I_3\end{pmatrix}. $$

Two Schur complements give determinant $xMy=\operatorname{perm}_3$ by [seven_det](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L820). All entries are zero, one or variables, hence form a pencil by [perm3_determinant_size_seven](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L846). Using the identity place gives [borderDetComplexity_perm3_le_seven](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L858) over any field.

### T54.10c · Euler padding at a zero

Assume a symmetric matrix $H$ over a field, $Hx=(d-1)g$, $x^Tg=0$, $\ell\ne0$ and $d-1\ne0$ in that field. Put $c=k/\ell$, $y=cx/(d-1)$ and $B=[I\mid y]$. Then $Hy=cg$ and $y^THy=0$, so

$$ \begin{pmatrix}H&cg\\cg^T&0\end{pmatrix}=B^THB . $$

The right-hand rank is at most that of $H$, and the left contains $H$ as a submatrix. Scaling by the nonzero $\ell^k$ preserves rank. This is [euler_padding_hessian_rank_invariant](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L373), including $k=0$. For a homogeneous $f$ evaluated at a zero, these are the Euler identities and the block formula for the Hessian of $\ell^k f$ with a fresh variable $\ell$. The theorem assumes the identities directly. The restriction on $\ell$ matters. At zero and $k=1$ the mixed gradient block can survive while the original block vanishes. Python computes rank two there at the permanent witness.

### T54.11a · A first Koszul flattening

Use four coordinates per factor. [T_MM2](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L422) has a one at $((i,j),(j,k),(i,k))$ for binary indices with each pair encoded row-major, and zeros elsewhere. For rows $((i,j),c)$ with $i<j$ in lexicographic order and columns $(p,b)$, [K1](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L414) has the 24 by 16 entries

$$ [p=i]T_{jbc}-[p=j]T_{ibc}. $$

For $T=a\otimes b\otimes c$ the matrix factors through four dimensions. The right factor sends the column $(p,j)$ to $b_j e_p$. The left factor takes a vector $v$ to the entries $(v_i a_j-v_j a_i)c_k$. It kills $a$, and is zero if $a=0$. This proves [koszul_flattening_K1_rank1_le_3](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L425) over any field.

The row and column orders [minorRow](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L452) and [minorCol](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L453) select a lower triangular minor with diagonal product one over ℤ in [mm2_minor_integer](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L457). Transport to ℚ and use the rank of the minor and the 16-column bound to prove [koszul_flattening_K1_mm2_rank_16](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L475). This exceeds the ordinary four-dimensional flattening ceiling after normalization since $\lceil16/3\rceil=6$.

[TensorSize](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L480) represents a sum of $r$ simple tensors over ℚ, allowing zero summands. Linearity of the flattening and subadditivity of rank yield rank at most $3r$ in [K1_size](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L489). [BorderTensor](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L484) requires every rational polynomial vanishing on the size-$r$ set to vanish at the target as well. For $r<6$ the determinant of the selected minor is one such polynomial, since $3r<16$. Its value at matrix multiplication is one. Taking the infimum gives [borderTensorRank_mm2_ge_six](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L510). The 64 coordinate tensors, each scaled by its entry, represent any tensor, proving [borderTensorRank_le_sixty_four](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L529).

## Open boundaries

**WL54.1** is open for an output-connected quadratic flag obstruction beyond $n$. **WL54.2** is open for white-box avoidance of the universal simulator. **WL54.3** is open for superpolynomial compressed Dehn bounds. **WL54.4** is open for a quantitative GCT multiplicity gap. The exact closure theorem, the finite annihilator, the shared derivation and the small algebraic lower bounds do not supply these missing steps.
