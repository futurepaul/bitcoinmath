# Proof guide for Track 79

All names below are relative to `RhoFloor.Track79` unless qualified by an earlier track. [Track79.lean](../../../RhoFloor/Frontier/Track79.lean) assembles the actual theorem constants. The algebraic structures, counting conventions and exceptions below are part of the statements.

## 1. Phase states and Walsh spectra

**8C, Theorem 3.2.** Take a finite additive commutative group $V$ with an $\mathbb F_2$-module structure and $f:V\to\mathbb F_2$. Write $N=|V|$, $\Delta_a f(x)=f(x+a)-f(x)$ and $\epsilon(t)=(-1)^t$. The $n$-qubit case takes $V=\mathbb F_2^n$, including $n=0$. In `phaseState` and `weyl` the amplitude is $\epsilon(f(x))/\sqrt N$ and the real Weyl operator uses translation $a$ and the sign of a dual vector $b$. The coefficient is

$$
\Xi_f(a,b)=\mathbb E_x\epsilon(\Delta_a f(x)+b(x)).
$$

`weyl_eq` identifies the real expectation with the rational coefficient from Track 70. Multiplication by the conventional Pauli phase does not affect absolute values or fourth powers. The first absolute moment `pauliL1` divides the sum over both indices by $N$. By `pauli_derivative` it equals the average over $a$ of the Walsh $\ell_1$ norm of the derivative sign, using normalized coefficients.

For fixed $a$, write $g=\epsilon\circ\Delta_a f$. Fourier inversion gives $\mathbb E_x g(x)g(x+y)=\sum_b\widehat g(b)^2\epsilon(b(y))$. Taking the second moment over $y$ gives $\sum_b\widehat g(b)^4$ by orthogonality (`row_fourth`). Squaring a mean is averaging a sign times its translate. Applied once more, this gives

$$
\mathrm{fourth}(f)=\frac1N\sum_{a,b}\Xi_f(a,b)^4
 =\mathbb E_{a,y,z,x}\epsilon(\Delta_z\Delta_y\Delta_a f(x))
 =\mathrm{u3pow}(f).
$$

The declarations are `magic_gowers`, `u3_eighth` and `magic_log`. The identity coefficient has square one, so `fourth_pos` supplies positivity. With $U=(\mathrm{u3pow}(f))^{1/8}$, $M_2=-\log_2\mathrm{fourth}(f)=-8\log_2 U$. For the coordinate space, `pauli_normalization` gives both scalings. Using $2^{-2n}$ yields exactly $2^{-n}U^8$. For $n>0$ the strict inequality is `strict_normalization`.

**8C, Theorem 3.5.** `mean_bound` iterates the difference identity and Jensen's inequality to give $(\mathbb E\epsilon(f))^8\le U^8$. `mean_density` identifies the mean with $1-2p$ for $p=|\{x:f(x)=1\}|/N$. Under $p<1/2$, `sparse` takes the eighth root and uses monotonicity of the real base-two logarithm. Thus $U\ge1-2p$ and $M_2\le-8\log_2(1-2p)$. The endpoint is excluded for the logarithm.

## 2. Circuits and stabilizer bounds

**8C, Theorem 3.3.** In `Track58.Circuit`, gates appear newest first. A legal gate multiplies two elements of the span of earlier gate outputs and all affine functions. The output can be any wire in the final span. `Budget s f` means that some legal circuit of at most $s$ gates has output $f$. `RM V d` expresses degree at most $d$ via iterated differences.

Let $C$ be legal, $s=C.\mathrm{mcSize}\ge1$ and $f\in\mathrm{wires}(C.\mathrm{gates})$. For every gate except the newest, record the first input. The map `tags` takes values in $\mathbb F_2^{s-1}$. Inductively, older wires restrict to affine functions on each older fiber. Fixing one more affine bit preserves closure under $x+y+z$ and reduces that product to zero or its other input. This is `freeze_all`. The final unrestricted product has degree at most two on each fiber, giving `partition_quad`. Empty fibers are allowed.

For each nonempty fiber $S$ let $\delta_S=|S|/N$. The vector supported on $S$ with entries $\epsilon(f(x))/\sqrt{|S|}$ has norm one (`vector_unit`). The vectors are orthogonal (`orthogonal`), their coefficients are $\sqrt{\delta_S}$ (`coeff_sq`), and their sum with these coefficients is the state (`reconstruct`). The squared overlap with the original state is $\delta_S$ (`overlap`). Empty fibers have zero coefficient. `total_fraction`, `heavy` and `extent` apply the pigeonhole principle and Cauchy–Schwarz. The combined witness is `stabilizer_bounds`.

`Quantum.Stabilizer` uses the binary affine-support normal form. On a nonempty flat, the sign is quadratic and may be multiplied by a unit complex constant and a product of $i^{b(x)}$ for binary linear forms $b$. `Quantum.stabilizer_unit` checks normalization. `Quantum.Expansion` permits arbitrary complex coefficients, requiring each nonzero term to use a stabilizer. `Quantum.rank` takes the infimum over slot counts, `Quantum.extent` the infimum of squared coefficient $\ell_1$ costs, and `Quantum.fidelity` the supremum of squared absolute overlaps. `Quantum.score_bound` supplies boundedness. `Quantum.measures` proves

$$
\chi\le2^{s-1},\qquad \xi\le2^{s-1},\qquad F_{\rm stab}\ge2^{-(s-1)}.
$$

This development uses the amplitude normal form as the definition. No classification of Clifford orbits is required.

For the magic bound, let a flat $S$ of density $\delta$ carry a sign agreeing with a quadratic. If $S$ is empty then $\delta=0$ and $\mathrm{fourth}(f)\ge0$ holds directly by fourth-moment nonnegativity. For a nonempty flat $S$, a cut affine sign on $S$ has Walsh coefficients $w$ vanishing or satisfying $w^2=\delta^2$ (`flat_walsh`), by translating between pairs of points of $S$. Against the corresponding unrestricted derivative coefficients $x$, Fourier inversion gives $\sum wx=\delta$ and Parseval gives $\sum w^2=\delta$. Summing $x^4\ge4\delta^2wx-3\delta^2w^2$ gives the row bound $\delta^3$ (`flat_row`). For nonempty $S$, the shifts preserving $S$ are its translates by any point in $S$, so their density is $\delta$; combining both cases, `flat_magic` gives $\mathrm{fourth}(f)\ge\delta^4$. Use a heaviest fiber to obtain `mc_magic`, namely $M_2\le4(s-1)$. The rearrangement $\mathrm{MC}\ge1+M_2/4$ assumes positive minimum MC.

## 3. A Clifford operation changes exact MC

**8C, Theorem 3.4.** The namespace `Jump` groups the six bits into pairs. Put $u=x_0x_1$, $v=x_2x_3$, $z=(x_4,x_5)$. Then `f3` is $(u+z_0)(v+z_1)$ and `doubleCCZ` is $uz_0+vz_1$. `hadamard` evaluates the four-term Walsh sum in $z$. `clifford_jump` gives $CZ_{4,5}(I^{\otimes4}\otimes H\otimes H)|f_3\rangle=|\mathrm{doubleCCZ}\rangle$. The two CCZ factors are on triples $(0,1,4)$ and $(2,3,5)$. `signed_permutation` changes the last displacement-frequency pair $(a,b)$ to $(b,a+\mathrm{swap}(b))$ up to sign. `fourth_perm` therefore preserves the fourth moment. By `ccz_moment` the eight first-difference rows have one value $1$ and seven values $1/4$. The average is $11/32$. `double_moment` factors over the two triples and `f3_moment` gives $(11/32)^2$.

`Jump.f3_exact` uses three gates and a nonzero fourth derivative to exclude two. For the reverse side, `readings` records both inputs of every gate. Equal readings at $x,y$ force translation by $x+y$ to change every wire by a constant (`shift_law`). With no nonzero constant-derivative direction the readings are injective (`reads_injective`). At equality $|V|=4^s$ they are onto. If the newest gate is unused, the earlier readings already inject into $4^{s-1}$ possibilities. Otherwise choose two shifts fixing the earlier readings and toggling opposite inputs to the last gate. The second difference is identically one (`active_pair`). Thus for a nonempty legal list, if every second difference has a zero and the function is essential, `strict_input_bound` gives $|V|<4^s$. `Jump.double_essential` and `Jump.double_zero` check these hypotheses, with the second test factored over triples. The empty list is excluded by injectivity. The four-gate construction and this lower bound give `Jump.double_exact` and `Jump.clifford_gap`.

## 4. Exact trace sums

**8C, Theorem 3.6.** `BinaryField` assumes a finite field $F$ with an algebra structure over $\mathbb F_2$. Set $\epsilon(x)=(-1)^{\mathrm{Tr}_{F/\mathbb F_2}(x)}$ using `Algebra.trace`. `psi_square` uses the Frobenius equivalence and `psi_sum` uses trace surjectivity. The map $T(t)=t^2+t$ has fibers of size zero or two, with roots differing by one (`roots`). Its image has trace zero. The pointwise multiplicity is bounded by $1+\epsilon(u)$ and both total masses equal $|F|$. Hence `artin_weight` proves the exact change of variables for every rational summand.

Take $a\ne0$ and $c^2+c=ab$. This already implies $\mathrm{Tr}(ab)=0$ and permits $b=0$. Set $x=at$ and $u=T(t)$. `rephase` gives $\epsilon(bat)=\epsilon(c^2u)$. For $u\ne0$ the inverse sum is $(au)^{-1}$. At $t=0,1$ it is $a^{-1}$ because $0^{-1}=0$. The two poles contribute $2\epsilon(a^{-1})$. Expand the weight $1+\epsilon(u)$ and substitute $y=au$ in the nonzero terms. `kloosterman_split` gives

$$
S(a,b)=2\epsilon(a^{-1})+K(c^2/a)+K((c+1)^2/a),\quad
K(r)=\sum_{y\ne0}\epsilon(ry+y^{-1}),
$$

where `spectrum` sums $\epsilon((x+a)^{-1}+x^{-1}+bx)$ over every $x\in F$. Replacing $c$ by $c+1$ just exchanges the two terms.

## 5. Uniform games and sum-check

**8C, Theorems 2.1–2.3.** All game declarations are in `Games`. For binary CHSH questions, XOR of the four winning constraints would imply $0=1$. The zero tables win three (`chsh_local`). In an associative real algebra, assume $x,y,u,v$ square to one, $(u+v)x=x(u+v)$ and $(u-v)y=y(u-v)$. For $r=\sqrt2/2$ and $\beta=x(u+v)+y(u-v)$, `tsirelson_sos` expands

$$
2\sqrt2\,1-\beta=r\big((x-r(u+v))^2+(y-r(u-v))^2\big).
$$

`tsirelson_bound` needs only a real linear functional of value one at the identity and nonnegative values on those two squares. `tsirelson_state` derives the bound for a real star algebra, self-adjoint settings and $E(a^*a)\ge0$ for all $a$. With one bit Alice sends $x$ and answers zero, Bob answers $xy$. `chsh_signal` and `chsh_cost` prove perfect play and exact cost one via the failed affine parallelogram identity.

For the square, Alice's rows have even parity and Bob's columns have parities $(0,0,1)$. Total parity forbids nine agreements. The all-zero row table and `reply 0` attain eight (`square_local`). For `square_quantum`, `pauli_mul` and `pauli_transpose` implement signed permutations on two bits over the rationals. The rows of observables are

$$
(XI,IX,XX),\quad (IZ,ZI,ZZ),\quad (XZ,ZX,YY),
$$

where juxtaposition here denotes tensor product. All squares are identity, each row and column commutes internally, row products are identity and column products have signs $+,+,-$. The maximally entangled correlation is $\mathrm{tr}(MM^\mathsf{T})/4=1$ at every intersection. This is an observable certificate for perfect play. In the signaling model, encode $0,1,2$ by $00,01,10$. Alice returns a zero row and sends the high bit $m$. With column high bit $t$, Bob returns $(mt,0,t+mt)$. `square_signal` proves the parity and intersection conditions, and `square_cost` checks the shared wire circuit within the two-AND budget.

**8C, Theorem 1.1.** `SumcheckProver` gives round $i$ a polynomial depending only on the preceding $i$ challenges. For $g$ over a finite field $F$ with decidable equality, $n\ge0$, and $d:\mathrm{Fin}(n)\to\mathbb N$ with $\deg_i(g)\le d_i$, `sumcheckAccepts` tests the degree cap and the sum at zero and one, specializes the head variable and recurses. At dimension zero it checks the actual value. `honestRound` sums over all Boolean suffixes. Specialization preserves remaining caps. Induction gives `sumcheck_completeness` for every challenge vector and `sumcheck_completeness_probability` equal to one.

For a false initial claim a valid first message differs from the honest polynomial. At most $d_0$ challenges are roots of their difference. Bound those branches by every suffix, and on all other branches apply induction to the adaptive tail strategy. `sumcheck_soundness_card` bounds accepting vectors by $(\sum_i d_i)|F|^{n-1}$ for positive $n$, with zero accepting vectors at $n=0$. `sumcheck_soundness` divides by $|F|^n$. The challenges are independent and uniform, with no requirement that the bound be below one. The coordinatewise argument refines the verifier in `RhoFloor.SumcheckIPFloor`.

## 6. Binary Plücker cones and ANF degree

**6A-1B.** Let $J$ be a finite linearly ordered set, $n=|J|$, $M_k=\binom nk$ and $N=2^n$. In `Grass`, `Edge J k` consists of the $k$-subsets of $J$. A frame has one binary $k$-vector per vertex. Its Plücker coordinates are the corresponding maximal minors. `Cone` is the image of this map and `points` is its finite enumeration. For $k>0$ it includes the zero form. Repeated indices give zero, permutations give the same value in characteristic two (`minor`). A nonzero pivot lets us right-normalize the selected rows to identity (`chart`). Replacing a pivot row reads the corresponding entry (`recover`). These readings prove uniqueness and give the bijection in `chart_sum` and `pivot_sum`.

For an accepted set $S\subseteq\mathbb F_2^I$, `coef S H` is the ANF coefficient on $I\setminus H$, namely $\sum_{p\in S}\prod_{i\in H}(1+p_i)$. `anfDegree` takes the natural-number supremum of complement sizes with nonzero coefficient (so `anfDegree ∅ = 0` by the empty-supremum convention). Expanding each product gives `coef_complement` and the inverse transform `coef_inverse`. `Vanish S d` means vanishing parity sums of products of fewer than $d$ coordinates, with repetitions allowed. For $0\le d\le |I|$, `Vanish S d` is equivalent to `anfDegree S ≤ |I| - d`; `anf_upper`, `anf_vanish`, `vanish_affine` and `vanish_map` establish and transfer these degree bounds through affine coordinates and affine bijections of accepted sets.

For $1\le k<n$, take a nonempty family of $r<n$ distinct minors. Some vertex occurs fewer than $k$ times and is omitted by one selected minor. For $r<k$ one can start outside any selected edge. Otherwise sum incidences to obtain $rk<nk$. Normalize at an edge missing this vertex. Holding other rows fixed, the fewer than $k$ requested values involving that row are linear in it and have a common nonzero kernel direction. Translation pairs equal contributions (`Grass.row_cancel`, `Grass.light_row`, `Grass.small_moment`).

For the empty product fix a $k$-set $B$. Clear the minors meeting each vertex outside $B$ in succession. Upon inserting a condition at a minor through $v$, pivot there and choose a row $j\in B$ outside the pivot. Adding row $v$ to row $j$ is a fixed-point-free involution preserving earlier cleared rows and every minor through $v$. Thus the parity stays unchanged (`Grass.star_count`). The remaining points are zero and the unit vector at $B$ (`Grass.origin_parity`). This proves `Grass.cone_vanish` and `Grass.grassmannian_upper`, degree at most $M_k-n$.

For $k=2$ and $n\ge3$, fix an edge and multiply by the edges of a path through all remaining vertices joining its endpoints. In the normalized chart each intermediate row sums out by
$\sum_x\det(u,x)\det(x,v)=\det(u,v)$ on binary pairs (`Grass.cross_square`, `Grass.paths_sum`). The endpoint determinant is one. This odd product of $n$ affine readings gives `Grass.cycle_odd` and `Grass.gr2_degree`, degree exactly $M_2-n$.

For $k\le n$, `Grass.big_cell` sets a pivot and the $k(n-k)$ neighboring minors to one. There is exactly one normalized frame with these values. `Grass.grassmannian_lower` gives degree at least $M_k-k(n-k)-1$. `restrict_step` pairs assignments differing at a free bit, reducing the restricted sum to a sum of first differences. `restricted_zero` and `Track61.wire_degree` imply `degree_budget`, ANF degree at most $s+1$ on budget $s$. Thus `Grass.gr2_lower` gives $M_2-n-1$ for $n\ge3$, and `Grass.gr3_lower` gives $M_3-3(n-3)-2$ for $n\ge4$. Natural-number differences truncate at zero.

### Total one-AND recognition

`one_iff` gives the exact representation $f=ab+c$ with all three forms affine. By `polar_product`, the quadratic data $f(e_i+e_j)+f(e_i)+f(e_j)+f(0)$ are the minors of the pair of slopes. Conversely every such form is realized with arbitrary origin and unit values (`Grass.lifting`). The linear `Grass.signature` stores the minors together with these $n+1$ values. `Grass.signature_inj`, `Grass.interpolate_right` and `Grass.interpolate_left` show that these data interpolate uniquely in degree at most two. `Grass.membership` requires the quadratic cone condition and equality to the interpolation, even on arbitrary input tables.

For $n\ge3$ the low-coordinate accepted set is the product of the rank-two cone and a free $(n+1)$-cube. A product of fewer than $2n+1$ coordinates vanishes in parity on at least one factor. The odd cycle product times every free coordinate attains the threshold. `Grass.sig_bij`, `Grass.total_vanish` and `Grass.low_witness` transfer both directions through the linear maps. Hence `Grass.mcsp_degree` gives $N-2n-1$ on the original $N$ truth-table bits. `Grass.mcsp_lower` gives at least $N-2n-2$ ANDs.

### Why the cubic quotient matters

`Grass.two_normal` reduces every circuit of at most two ANDs to $abc+q$ with $a,b,c$ affine and $q\in\mathrm{RM}(2)$. `Grass.two_product` realizes $abc$. Taking a third difference on coordinate directions annihilates $q$. The product difference formula `Grass.third_step` and the polar determinant give the three-row minor (`Grass.third_minor`). Consequently `Grass.cubic_image` says exactly that $p$ belongs to the rank-three cone iff some two-AND output has `top3` equal to $p$. This holds for every finite ordered $J$.

A literal pure cubic need not realize its own coefficient vector within two gates. `Grass.serial_face` uses Boolean idempotence to write a nonquadratic two-gate output as $(g_1+x)y+a$ with $x,y,a$ affine and $y\ne1$. Such an output agrees with $a$ on $y=0$. In `Grass.Boundary`, `pure5` is the sum of triples $012,013,023,024,034,123,124,134$ in zero-based notation. The frame with rows $100,010,001,111,110$ supplies its top component (`simple5`). For each affine cut except the empty one, `cuts` checks three corners of a parallelogram on which the fourth value violates affine parity. `no_two` also checks a nonzero third difference. Thus `cubic_boundary` refutes the literal homogeneous reading of the Stage 1 statement.

## 7. Linear AND counts

**6A-1B, constructions.** `Compile.batch` extends a legal circuit by a finite family of products, preserving every old wire. `Compile.masked` and `Compile.gather` exploit identically zero entries. `Compile.priority` orders candidate bits by key and makes every Boolean reading of the chosen index available by XOR. `Compile.choose_pivot` reserves a maximal-key candidate as fallback, spending $M-2$ ANDs on the other $M-1$ candidates. For all-zero input the fallback is harmless. Otherwise the pivot has minimal first vertex. The identity `Grass.pivot_correct` says that membership is exactly equality with the reconstructed minors, including the all-zero case. `Compile.check_budget` conjoins $M$ equality tests in $M-1$ more gates.

* **Pairs, $n\ge3$.** Use $M=M_2$ and pivot $(a,b)$ with $a<b$. The row $u_j=p_{aj}$ uses only increasing entries, hence $M$ products. The row $v_j=p_{bj}$ omits the diagonal and the least possible first vertex, hence $2M-(n-1)$ products. The same count suffices for the ordered products $u_iv_j$, since $u$ vanishes at the least vertex. XOR the two orientations for each reconstructed minor. `Grass.skip_count`, `Grass.two_cost`, `Grass.gr2_compile` and `Grass.gr2_budget` give
  $$(M-2)+M+2(2M-(n-1))+(M-1)=7M-2n-1\le7M-7.$$
* **Full table, $n\ge3$.** `Grass.residual` subtracts the interpolation from the table. It lands in the signature kernel of dimension $N-n-1-M_2$ by rank-nullity (`Grass.residual_dim`). Testing zero in any linear basis adds one gate per coordinate to the existing answer (`Compile.extend_checks`). Thus `Grass.mcsp_budget` gives $N+6M_2-n-8$. A direct basis of checks uses the entries of degree greater than two in the Boolean Möbius transform.
* **Triples, $n\ge4$.** Put $M=M_3$, $Q=\binom{n-1}2$. For pivot $(a,b,c)$ gather the slice $p_{aij}$ using at most $M$ products. Its rows at $b,c$ recover the second and third columns of the normalized frame with $4Q$ products, omitting the least vertex. Use $Q(n-2)$ products to gather the first column $p_{ibc}$. The cross minors of columns two and three use $2Q$ ordered products. Another $Q(n-2)$ products reconstruct all triples by cofactor expansion. The declarations in `Grass` are `read_slice`, `read_rows`, `read_first`, `cross_bank`, `triple_bank`, `incidence_count`, `three_cost` and `gr3_budget`. The sum is bounded by
  $$(M-2)+M+4Q+Q(n-2)+2Q+Q(n-2)+(M-1)
    =9M+2Q-3\le9M+(3n^2-n-28)/2.$$
  At $n=4$, $M=4$, $Q=3$ and the construction costs at most 39. `Grass.gr3_four` certifies the requested budget 44. This is an upper bound on a constant predicate at this endpoint.

## 8. Partial tables and the zero path

**6A-1D.** In `Buddy` let $G$ be any finite simple graph, with decidable equality on the vertex type, $v$ vertices and $e$ edges. The coordinate type has original and buddy copies of every vertex. `sizes`, `distinct` and `sample_correct` certify a table on $2v$ bits with $3v+e+1$ distinct samples. The origin and all $2v$ units have value zero. Every original-buddy pair and every original edge pair has value one. This also works for an empty graph and for isolated vertices.

The three nonzero binary pairs are the colors. Their determinant equals one precisely for distinct nonzero pairs (`det2_one`). A proper coloring extends to all buddies by $(a,b)\mapsto(b,a+b)$, with determinant one (`Buddy.mate_det`). Form the product of the two linear forms of the assigned columns and add a linear diagonal correction (`realize_budget`, `realize_zero`, `realize_unit`, `realize_pair`). Conversely, `extract_colors` reads the two slopes of a one-gate solution. The zero samples identify every queried pair value with its polar value. Buddies enforce nonzero columns and edges enforce distinctness. This proves both directions of `Buddy.reduction` and the indexed-table version `Buddy.table_reduction`.

For ordinary explicit encodings, writing the samples takes $O((v+1)(3v+e+1))$ bits up to encoding overhead. `Buddy.certificate` expresses one-gate evaluation by three affine forms, using $3(d+1)$ bits for input dimension $d$. These are checked by dot products on the listed rows in polynomial time. Thus the reduction from the standard NP-complete 3-COLORING problem and certificate verification imply NP-completeness for partial one-AND recognition. With no rows, a constant is immediately feasible. The total problem has a polynomial-time algorithm in the full truth-table length via interpolation, a pivot scan and minor checks. The Lean statements cover finite graphs, witnesses, circuits and equivalences. The machine-model complexity argument and the NP-completeness of 3-COLORING are background mathematics.

**6A-2B.** `Extends` tests existence of a completion with a given next bit. `greedy` tries a rejected child, taking zero in a tie. If the variety contains zero and every unit vector, the zero prefix has both children feasible at each fresh position (`both_children`). Induction on any list without duplicates disjoint from the assigned positions gives `trapped`. `grassmannian_trap` uses `Grass.origin` and `Grass.basis_form` for $k>0$. `delta_budget` realizes a point indicator as the conjunction of $n$ affine equalities with $n-1$ gates, truncated at zero. Therefore `mcsp_trap` holds at every $s\ge n-1$. The rule for ties is essential.

## 9. Cubic cancellation and separation

**6A-1C.** In `Cubic`, write $ijk=x_ix_jx_k$ and use the six variables in zero-based order. Take
$$
t=012+034+135,\qquad h=012+345,\qquad
e=(x_0+x_3)(x_1+x_4)(x_2+x_5)+h.
$$
These are `tan`, `hyp` and `ell`. Put $Q_1=x_0x_4+x_1x_5$, $Q_2=x_0x_1$ and $L=x_2+x_4+x_5$. Boolean idempotence gives $Q_1Q_2=Q_2(x_4+x_5)$ (`koszul`). The product has degree at most three (`wedge_zero`), so its fourth exterior component vanishes. Then
$$(Q_1+L)(Q_2+x_3)=t+Lx_3.$$
The three first products and this last one are checked as a legal circuit in `tanProgram`. `cancellation` and `tan_four` give the bound modulo quadratics.

For wedge rank, `Grass.slice_relation` expands the three-term Plücker relation through any fixed vertex. If $p$ and $p+t$ were both simple, subtract their relations. When the two nonzero entries of the slice of $t$ are complementary pairs on the four other chosen vertices, the corresponding two entries of $p$ must sum to one (`Grass.slice_obstruction`). At vertices $0,1,3$ this forces the three values $p_{012},p_{034},p_{135}$ to be pairwise distinct binary scalars. `tan_not_two` rules this out, and `tan_wedge_rank` supplies the three summands.

For $e$, use three gates for $a=x_0x_1$, $b=x_3x_4$ and $c=(x_0+x_3)(x_1+x_4)$. Two more yield $(a+c)x_2+(b+c)x_5=e$ (`ell_identity`, `ell_five`). This also gives an upper bound modulo quadratics. No claim of minimality follows from the invariant split.

`triples` orders the twenty three-subsets lexicographically with the first bit least significant. `codes` proves that `decode` sends $16513,524289,83496$ to $t,h,e$. `phi2` pairs complementary triples, whose indices sum to 19. `arf6` evaluates a square-free ANF by testing inclusion of each monomial mask. `support_shape` checks strict order, range and degree of each list, giving 120 degree-five and 240 degree-six terms. `arf_split` proves $(\Phi_2,I_6)=(0,0),(1,0),(1,1)$ respectively.

The verifier separately generates the orbit of $e$ using the six-cycle, a transposition and an elementary transvection. The first two generate coordinate permutations, and conjugates of the third generate all elementary additions. Binary row reduction therefore gives the whole general linear group. The orbit has 166,656 elements. Möbius inversion of its indicator over all 1,048,576 masks returns exactly the two lists in Lean. This finite computation establishes the orbit interpretation independently of the checked evaluations. It is separate from the Lean proof, as is the classification of possible four-gate programs needed for an elliptic lower bound.
