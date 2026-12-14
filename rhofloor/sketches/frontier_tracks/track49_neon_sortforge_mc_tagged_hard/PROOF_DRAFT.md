# Track 49 · Proof draft

The order follows [track49_master_capstone](../../../RhoFloor/Frontier/Track49.lean#L18). Theorems use the binary field \(F=\mathbb Z/2\mathbb Z\), the Boolean cube of flat inputs and the Track 38 submodule \(\mathcal P_d=\mathrm{PolyLe}(n,d)\) spanned by square-free monomials of degree at most \(d\). A circuit has free affine combinations of its inputs and previously appended products. [ExactMC](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L265) requires an attaining circuit and a lower bound for every circuit computing the same single output.

## 1. Weighted fillings and cones

Write \(c_{ouv}(e)\) for the natural multiplicity of face \(e\) in the chosen filling. Binary chains use multiplicities zero and one. The cycle label may have any type. All the geometry needed for [universal_2d_filling_congestion_ceiling](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L24) enters through the filling inequality. Add the star bounds over the two fixed indices, apply the filling inequality termwise, then commute the finite sums. For nonnegative face prices this gives

\[
 N^2 H \le \sum_{o,u,v} A(z_{ouv})
 \le \sum_e \left(\sum_{o,u,v} c_{ouv}(e)\right) w_e
 \le N^2\kappa\sum_e w_e .
\]

Cancel \(N^2>0\). The example [concentrated_usage](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L104) explains why the final estimate needs control of each face individually.

For a cone, index a triangle by its base edge. Let \(m_{ij}(e)\) count the occurrences of the edge, ignoring orientation. The [coneRaw](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L50) chain adds the counts for \((o,u),(u,v),(v,o)\). Each count has one unused index. Thus [cone_raw_usage](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L57) gives the identity \(U_{\rm raw}(e)=3N\,\mathrm{edgeUsage}(e)\). Reducing each multiplicity modulo two gives [coneF2](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L54). Since \(a\bmod2\le a\), [cone_lift_2d_congestion_le_three_mul_1d](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L70) bounds reduced usage by raw usage and raw usage by \(3\kappa_1 N^2\). Apply the weighted theorem separately in [cone_price_ceiling](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L83) and [cone_f2_price_ceiling](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L92).

The boundary of a cone chain \(c\) has base part \(c\) and spoke part \(\partial c\), with one incidence contribution at each end of every base edge. The cycle equation for a chain \((c,s)\) says \(s+\partial c=0\), hence \(s=\partial c\) over \(F\). This proves [cone_cycle_filled](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L116). Induction on the oriented edge list in [walk_boundary](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L129) shows that an actual walk contributes the two endpoint indicators on the spokes. At each internal vertex two indicators cancel. In [cone_fills_walk_cycle](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L149) each of the three terminals occurs twice and all spoke contributions vanish. Casting after reduction modulo two preserves the base part.

For the imported 16-terminal walks, the existing congestion certificate gives valid walks, edge counts at most 32 and equality at edge zero. Thus the raw maximum is \(3\cdot16\cdot32=1536\). In [reduced_usage_table](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L161) the kernel checks the three nested sums separately for every edge. All 16 rim edges give 936, all eight chords give 588. Dividing both maxima by \(16^2\) proves [cone_mobius16_exact_2d_congestion_cert](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L166).

On the complete six-vertex skeleton let the undirected cochain be symmetric with all triangle sums zero, including the zero diagonal convention. Taking \(g(i)=f(0,i)\) yields \(f(i,j)=g(i)+g(j)\) from the triangle through zero. This is [complete_skeleton_cocycle_cut](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L184). On [rpFaces](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L193), pair unordered edge chains with the five chords \(13,24,35,41,52\). The pairing vanishes on each of the ten boundaries and therefore on their span. The triangle \(013\) has zero vertex boundary and pairs to one. This gives [rp2_unfillable_cycle](../../../RhoFloor/Frontier/Track49SimplicialCeiling.lean#L199). The separate expansion computation in [the verifier](verify_track49.py) gauges away the five edges from zero, then checks the distance to all 32 cuts for each remaining representative.

## 2. Element distinctness

### Matching parity and degree

Use [words](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L20) to regroup a flat \(Mw\)-bit input into \(M\) words. In [perm_parity](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L86) sum one over permutations preserving the word at every vertex, zero over the rest. On an injective input only the identity contributes. On a colliding input left multiplication by a transposition of equal words pairs equal terms without fixed points. The sum is therefore the injectivity indicator.

Inversion preserves word preservation. The permutations distinct from their inverses cancel in pairs. Each remaining permutation is an involution. Store exactly the pairs \((i,\sigma i)\) with \(i<\sigma i\). Conversely each matching exchanges its paired vertices and fixes all others. The proof [edges_inj](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L44) recovers each moved vertex from the stored edges, so taking the finite image does not change multiplicities. [respects_prod](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L67) identifies the indicator of preservation with the product of the word equalities over those pairs. This proves [distinctness_matching_identity_f2](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L109), including the empty product.

The smaller endpoints and their images are disjoint and have equal size, which proves [matching_card](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L130). Word equality at positions \(i,j\) is the product over bit positions \(b\) of \(1+x_{ib}+x_{jb}\). Equal words make every factor one and a differing bit makes one factor zero. Each factor belongs to \(\mathcal P_1\). [product_degree](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L145) inducts over a finite product using Track 38's multiplication rule. Applying it to bits and then to matched pairs, followed by closure under sums, gives [distinctness_degree_le](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L174) with \(\lfloor M/2\rfloor w\le\lfloor Mw/2\rfloor\).

### Truth weight and arbitrary-depth floors

The accepting subtype is equivalent to embeddings of \(\mathrm{Fin}(M)\) into the alphabet of size \(2^w\). Thus [distinctness_weight](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L189) gives \(W=(2^w)^{\underline{M}}\), the descending factorial. For \(0<i<2^w\), the exact powers of two dividing \(i\) and \(2^w-i\) have exponents at most \(w\). Each power therefore divides \(2^w\), and subtraction transfers divisibility in both directions. The lemma [sub_val](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L199) justifies replacing each later factor by its offset for valuation purposes. Induction on \(k=M-1\), followed by Legendre's digit-sum identity for \(k!\), gives [distinctness_weight_valuation](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L212)

\[
 v_2(W)= w + k-s_2(k).
\]

For \(N=Mw\) and MC size \(m\), Track 45 gives \(2^{N\dotminus m}\mid 2^N-2W\) at the zero mask, where \(\dotminus\) denotes natural subtraction. The same power divides \(2^N\) and hence \(2W\). The alphabet condition ensures \(W>0\). Thus \(N\dotminus m\le1+w+k-s_2(k)\), even when the DC coefficient vanishes. Because \(w\ge1\), rewriting \(N=k(w-1)+k+w\) gives [distinctness_unrestricted_mc_floor](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L237). Track 38 compiles any full B₂ circuit to an equal-output MC circuit whose cost is its nonlinear count. This proves [distinctness_unrestricted_b2_nl_floor](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L257).

### Attaining programs

For two words the equality product is complemented, using one AND at width two and two at width three. For three width-two words set \(a=x+y\), \(b=y+z\). The determinant \(a_0b_1+a_1b_0\) tests whether the two differences are nonzero and unequal. For four words one more product tests both coordinates of \(x+y+z+t=0\), and one final product conjoins that result with the determinant. The kernel evaluates the actual masks and program semantics on every flat input. [exact_distinct](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L289) combines these checks with the general floor, yielding [exact_mc_D22_eq_1](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L297), [exact_mc_D23_eq_2](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L300), [exact_mc_D32_eq_2](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L303) and [exact_mc_D42_eq_4](../../../RhoFloor/Frontier/Track49DistinctnessMC.lean#L306).

## 3. Symmetric functions

For [symm_jacobian_syzygy_all_n](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L25), unequal input bits annihilate the prefactor. Equal input bits make the two flipped inputs permutations of one another. Symmetry makes their function values equal, so their coordinate differences cancel. The proof allows equal indices as well.

Define [elementaryF](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L39) as the sum of monomials indexed by all \(k\)-subsets and [elementary](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L41) as its Boolean readout. The surviving subsets are exactly the \(k\)-subsets of the support. Thus [elementary_choose](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L45) identifies the value with \(\binom{\mathrm{wt}(x)}k\) in \(F\).

### Derivative classes and the Hodge obstruction

A coordinate-face sum kills degrees below the face dimension. Among monomials of exactly that degree it selects precisely the free set. Applying this rule to the elementary polynomial gives [elementary_face](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L68). Flipping bit \(i\) and adding the original monomial erases \(i\) if present and gives zero otherwise. Consequently [partial_face](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L95) evaluates the derivative on a face of dimension \(k-1\) to one exactly when \(i\) lies outside the free set. The only possible contributing monomial has free set enlarged by \(i\).

For \(k=n-2\), sum a putative degree-\(\le n-4\) combination of these derivatives over the face complementary to a triple. The three corresponding coefficients sum to zero. Given two indices, choose two further indices outside them. Comparing triples using those same two further indices makes the original coefficients equal. A triple of equal coefficients then forces the common value to vanish. This gives [deriv_span_e_nm2_eq_n](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L143) by the finite linear independence criterion in the quotient and [derivative_quotient_finrank](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L159) by the dimension of the span of an independent family.

If \(m<n-2\), Track 38's top-degree blade theorem expresses the degree-\(n-2\) face sums as minors of one matrix. Its Hodge theorem writes the minor omitting \(i,j\) as \(u_i v_j+v_i u_j\). Each such minor is one for distinct indices. Therefore the vectors \((u_i,v_i)\) must be distinct and nonzero. There are only three possibilities in \(F^2\), contradicting \(n\ge4\). This proves [elementary_nm2_mc_floor](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L165) without a full rank computation. The same compiler gives [elementary_nm2_b2_nl_floor](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L201).

### Building the adder

A live function has a concrete affine readout of the current Track 38 program. [Live.add](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L234) adds two readouts by XOR, and [Live.mul](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L243) appends one gate. Each old mask extends by a zero coordinate, preserving every earlier readout.

Start a column with accumulator zero for an even list, or remove the first bit to initialize it for an odd list. Consume the remaining bits in pairs. For bits \(a,b,c\), the new low bit is \(r=a+b+c\) and the carry is \(q=(a+c)(b+c)+c\). The eight Boolean cases in [fa](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L265) prove the integer equality \(a+b+c=r+2q\), interpreting each bit as zero or one. The initial zero implements a half adder. [even_column](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L269) and [column](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L297) give exactly \(\lfloor l/2\rfloor\) carries and that many appended gates, preserving previous readouts. The total input equals the low bit plus twice the carry total.

Strong induction in [all_columns](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L330) builds a common prefix for every \(k\le l\). With \(j=\lfloor l/2\rfloor\), its added cost is \(j+j-s_2(j)=l-s_2(l)\). Lucas's single-digit congruence in [lucas_step](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L313) reduces \(k\) to \(\lfloor k/2\rfloor\) on the carry list, adjoining the low bit exactly when \(k\) is odd. The selected list has length \(s_2(k)\). [live_product](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L360) multiplies it with \(s_2(k)\dotminus1\) more gates, using constant one for the empty product. Applying this to the primary input wires gives [legendre_hamming_adder_mc_le](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L378). For residues 2 and 3 modulo 4, subtracting two clears the second bit. Applying the digit recursion twice gives \(s_2(n-2)=s_2(n)-1\). At \(n\ge6\) this yields cost \(n-2\), proving [exact_mc_e_nm2_mod4](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L402) together with the lower bound.

## 4. Quartic classes on six variables

For a Boolean polynomial \(f\) of degree at most four and linear functions \(\ell_u\), take the bilinear moment

\[
 B_f(u,v)=\sum_{x\in\{0,1\}^6} f(x)\ell_u(x)\ell_v(x)\quad\text{in }F .
\]

The full cube sum extracts the degree-six coefficient. Since \(\ell_u^2=\ell_u\) pointwise, [moment_alt](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L534) proves alternation. For injectivity on top classes, fix a four-set with complementary indices \(i,j\). The face sum with outside bits zero is the full sum against \((1+x_i)(1+x_j)\). Constant and linear terms vanish by degree and the remaining term is a moment. If all moments vanish, Track 38's face criterion therefore drops the degree to three, as proved in [moment_drop](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L540).

In [split_alt](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L434), if the alternating form is zero choose any dimension-compatible equivalence. Otherwise pick \(a,b\) with \(B(a,b)=1\). Alternation implies symmetry in characteristic two. The projection \(x\mapsto(B(b,x),B(a,x))\) has right inverse \((u,v)\mapsto ua+vb\). Rank-nullity gives the kernel dimension and addition of this section to the kernel coordinates is a linear equivalence. Mixed terms vanish, leaving one symplectic pair and the restricted alternating form. Two splits followed by expanding the last pair give [dickson](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L480), with three pair coefficients \(a,b,c\in F\).

The resulting basis of linear forms supplies six new input bits. [coord_dot](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L577) expands every linear probe in these coordinates and [coords_bij](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L591) proves bijectivity by testing the original coordinate probes. Write \(p,q,r\) for the three pair products. For \(a qr+b pr+c pq\), each summand fixes two of the input pairs to \((1,1)\) in the moment sum. The four possibilities for the remaining pair give its symplectic form, independent of the two constant offsets in the probes. [normal_moment](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L624) combines these three sums.

Three gates compute \(p,q,r\). In [last_product](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L644) a fourth computes

\[
 \begin{cases}
 p(cq+br),& a=0,\\
 (q+bp)(r+cp),& a=1.
 \end{cases}
\]

The difference from the normal polynomial is \(abc\,p\), of degree at most two. The program uses only live linear forms for the first three gates. The normal polynomial has the same moment as \(f\) by change of variables, so their difference lies in \(\mathcal P_3\). Adding the quadratic correction preserves this conclusion. [lambda4_f2_6_mc_le_4](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L719) supplies both quadratic factors and the circuit computing their product.

## 5. Walsh duality and the two-copy bound

Let \(H\) be the unnormalized real Walsh transform, \(D=2^n\), and \(s(x)=(-1)^{f(x)}\). [char_orth](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L765) reduces the character sum to the vanishing bias of a nonzero binary linear form, or to \(D\) when the masks agree. Exchanging finite sums gives \(H^2=D I\) and self-adjointness. Hence \(\langle Hs,Hs\rangle=D^2\). Cauchy–Schwarz gives \(L^2\le D\) for \(L=\sum_a |Hs(a)|/D\).

For a signed test \(\mu\) with \(|H\mu(a)|\le1\), the transform inner-product identity gives \(|\langle\mu,s\rangle|\le L\). The maximizing test in [dual_saturated](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L827) is \(H(\operatorname{sgn}(Hs))/D\), taking sign one at zero. Every transformed coordinate has magnitude one. This proves attainment and the logarithmic ceiling in [signed_measure_l1_mc_ceiling](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L857). For the original ratio take \(\nu=\mu s\). Twisting twice is the identity. For nonzero \(\nu\), Walsh inversion forces the maximum magnitude of \(H(\nu s)\) to be positive. Divide by that maximum to use the normalized test inequality. The maximizing test already has maximum one, proving [signed_measure_ratio_exact](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L1104). A constant affine bit only changes the sign of a probe.

For [signed_gate_step](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L871), Track 45's sign identity expresses twice the phase of \(t+uv\) as the sum of the phases of \(t,t+u,t+v\) minus that of \(t+u+v\). Multiplying by the signed measure and summing gives a bound \(2M\) from four bounds of size \(M\).

Take input maps \(X,Y\) on a binary cube of dimension \(d\). [AffineInputs](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L894) says that every affine readout pulls back to a constant plus a linear form. A joint readout is an affine readout on each copy followed by addition. At the empty program every feasible test bounds the joint correlation by one. [peel_readout](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L921) truncates the final coefficient from a readout mask and absorbs that coefficient into the gate's right operand. Thus appending a gate gives a joint readout of the form

\[
 t + u_X v_X + u_Y v_Y.
\]

If \(u_X=u_Y\) throughout the parametrization, combine the two right operands and apply the gate step once. Otherwise [joint_two](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L965) applies it twice using closure of previous joint readouts under addition. Induction in [joint_bound](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L997) gives a factor \(2^{2m-r}\) where \(r\) is the actual count in [matchesOn](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L901). Applying the maximizing signed test gives the same bound on the Walsh norm.

For a single copy, use identical parametrizations, all gates matched and zero readout on the second copy. This proves [single_copy_l1_floor](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L1043). For two copies, let \(t\) be the sum of their actual output bits, \(k\le r\) and \(d+k=2n\). Then \(L(t)\le2^{2m-k}\), while the independent Parseval bound gives \(\log_2 L(t)\le d/2\). The two conclusions of [two_copy_l1_mc_ceiling](../../../RhoFloor/Frontier/Track49SymmetricJetsWall.lean#L1059) therefore read

\[
 \frac{\log_2 L(t)+k}{2}\le m,\qquad
 \frac{\log_2 L(t)+k}{2}\le\frac{n+k/2}{2}.
\]

The affine maps need not be injective for this argument. For a genuine codimension-\(k\) affine coupling, one can use affine coordinates on the coupled flat. The hypotheses still require agreement of the selected left operands on that whole flat.
