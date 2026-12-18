# Seam 43O · Disjointness with arbitrary entries and linear circuits at prescribed depth

Stage 1 research report, 17 December 2026. Logarithms are base two. Theorems below are comparisons with the specified sources. No claim of priority beyond those sources is intended.

## Results and limits

* **Every field, every weighting.** Put \(N=2^n\). Every matrix with precisely the disjointness support, including independent nonzero complex entries, requires at least
  \[
  \boxed{N+\tfrac12 N\log N}
  \]
  depth-two wires with direct wires charged once. Two strict layers require at least \(2N+\tfrac12 N\log N\). No assumption on either endpoint degree, the field size, coefficient growth, or the inner dimension is used. The proof counts ranks at the nodes of a binary tree and works without spectral theorems. This goes beyond the trivial finite-size bound in [Ye, Question 10.15, p. 81](https://arxiv.org/pdf/2612.05835#page=81). **The lower exponent for unrestricted support over characteristic zero and unrestricted growing fields remains 1 here.** In particular this does not settle the question at the level of Ye's asymptotic exponents.
* **A polynomial tradeoff.** A rank-\(r\) completion of the entrywise reciprocals, allowed to err at \(e\) supported positions, forces \(rS+e\ge N^{E_4}\) even with direct wires. This covers large alphabets without requiring a power map. There are legal weights for which even the best error-free completion has rank at least \(\sqrt N\).
* **One zero-one matrix over all fields.** For each \(q\ge 6\), let \(t\) be the largest power of two at most \(q/3\). An explicit unimodular zero-one matrix \(U_q\) has
  \[
    S_d(U_q^{\otimes n})\ \ge\ d\,(t^{E_d}+q-3t)^n .
  \]
  Its lower exponent is at least \(E_d-E_d\log_q6\), approaching the full rectangle ceiling for fixed \(d\). For \(q\ge 2^{16d^2}\), \(d\ge2\), this exceeds both Ye's full Theorem 17.7 exponent and \(1+b_{2d-1}/(2d)\) from Seam 42O, Loop 5 (commit cited below). This comparison changes the explicit seed. The construction uses a quotient by triples of equal coordinates and works even in characteristics two and three.
* **Transitive junctions.** The order-three example over \(\mathbb F_7\) extends to order \(q=3^s\) for \(s\equiv1\bmod3\). A second bound on the **same new family** beats the junction exponent at depth two already at order 81, giving more than \(13/12\), and for every fixed \(d\) at sufficiently large \(s\). At \(s=1\) the construction is precisely the old one. The improved exponents do not transfer back to that seed.
* **Logarithmic depth.** For fixed invertible nonmonomial seeds, the excess over the compulsory \(dN\) wires in strict layers has order \(N(\log N)^{1/2+o(1)}\) at \(d=\Theta(\log N)\). The entire size has this order with shortcuts. These deductions use Tomar and Ye. The leading layered and shortcut exponents in that regime already match known upper bounds. There is no improvement here to \(E_d\) for Walsh, \(E_{2d}\) for the two-by-two zeta seed, or the leading logarithmic-depth exponents.

Write
\[
 b_j=\sqrt{(j-1)^2+1}-(j-1),\qquad E_j=1+b_j/j,\qquad
 \rho_d=b_{2d-1}/(2d).
\]
Throughout, \(S_d\) denotes minimum **strictly layered** size. A depth-\(d\) realization is a product \(L_d\cdots L_1\) of arbitrary compatible dimensions, with \(s_i=\operatorname{nnz}L_i\) and size \(\sum_i s_i\). A shortcut circuit has distinct source inputs, distinct sink outputs and at most \(d\) edges on a path. Every scalar-weighted edge costs one, including a bypass of any length. Dead nodes and zero edges may be deleted and parallel edges combined. At depth two this gives \(A=LR+D\) of size \(S=s_L+s_R+z\), with \(z=\operatorname{nnz}D\). We count a direct edge at both endpoints for **degrees**, once for **size**. There are no coefficient or cancellation restrictions. A wire bound on a product of sizes will always be converted by taking a root before applying AM–GM.

## Loop 1 · Change the weights before trying to remove them

Complementing the row index turns disjointness into inclusion. Write \(Z[x,y]=[y\subseteq x]\) for subsets of \([n]\), identified with bit strings. Support recognition means that \(A_{xy}\ne0\) exactly where \(Z_{xy}=1\). Numerical order makes every such \(A\) triangular with nonzero diagonal. Thus the rank is **always** \(N\), including after any positive entrywise power. Flat rank by itself cannot separate the cases. Moreover \(I\) lies in the closure after diagonal scalings. Normalize the diagonal and multiply entry \(x,y\) by \(u^{|x|-|y|}\) on the support. At \(u=0\) this is \(I\). Closed sublevel sets transfer an upper bound to that specialization. Hardness cannot be inferred from this degeneration.

**Try to beat the all-ones weighting.** On two bits in numerical order take the two singleton gates \((0,0),(3,3)\), and the two unit rectangles
\[
 \{1,3\}\times\{0,1\},\qquad \{2,3\}\times\{0,2\}.
\]
These take 12 layered wires. The result is \(Z+e_3e_0^T\), legal in characteristic different from two. Its cycle on rows \(1,3\) and columns \(0,1\) has nonunit cross ratio. The same wiring cannot compute \(Z\) exactly, even over \(\mathbb C\). Three entries of each rectangle are unique to it, hence forced to one. The rank-one identity forces its fourth entry to one too, making their sum two. Over characteristic two this wiring with unit coefficients even misses an edge. In the unrestricted architecture \(Z\) itself takes 12 wires by acting on the two coordinates in succession. Loop 2 proves optimality for both legal targets. This separates the feasible wirings without separating their minimum sizes. Tensoring the example on \(m\) blocks gives \(2\cdot 6^m\) wires at order \(4^m\), a poor upper exponent.

**Larger adversaries.** [Ye, Example 9.12, pp. 66–67](https://arxiv.org/pdf/2612.05835#page=66) and [Alman–Li, Appendix C](https://arxiv.org/pdf/2509.14489) give the optimal OR cover exponents \(\log\sqrt5\) for size and \(\log(2/\sqrt3)\) for endpoint degree. These are two separate optimizations. Use one rank-one gate per covering rectangle. Over \(\mathbb Q,\mathbb R,\mathbb C\), positive unit coefficients give the multiplicity of each edge. Alternatively take distinct positive prime bases raised to independent nonnegative powers as gate weights. All nonempty sums survive. Over \(\mathbb C\) one can also use nonreal weights in a common open half-plane through the origin. The unrestricted support upper exponent is thus at most \(1.160965\), below Ye's partition construction \(1.198864\) in Theorem 7.7. The latter is an **upper** bound on exact computation. This comparison gives no strict separation of optima.

The same OR upper exponents hold along **every** sequence of finite fields with sizes \(Q_n\to\infty\). Choose a block length \(h\le\sqrt n\) tending to infinity with \(3^h<Q_n\). On one \(h\)-bit cover put independent uniform field elements on the gates, each as one scalar multiplying its entire rectangle. Each supported entry is a nonempty sum of independent uniform variables and vanishes with probability \(1/Q_n\). The union bound gives positive probability of success. Zero gates can be removed. Tensor successful block circuits, padding the last fewer than \(h\) bits by a trivial exact factorization of size \(2^{O(h)}\). At either layer the sizes multiply under tensoring, and the corresponding maximum endpoint degrees multiply as well. Thus the block errors in the exponent vanish even if \(Q_n\) grows arbitrarily slowly. This argument only needs the cited OR upper bounds.

## Loop 2 · Force many independent ranks and charge each wire once

A global rank argument allows a single gate to help on many restrictions. The following choice makes that multiplicity countable.

**Tree theorem.** For every word \(p\) of length \(k<n\) test the submatrix with row prefix \(p1\) and column prefix \(p0\), leaving the last \(n-k-1\) bits free. Also test all singleton diagonal entries at the leaves. In each internal test the suffix labels have exactly the inclusion support, with arbitrary nonzero weights. Its rank is \(2^{n-k-1}\). The sum of all tested ranks is
\[
    R=N+\sum_{k=0}^{n-1}2^k2^{n-k-1}=N+nN/2.                       \tag{1}
\]
This argument only uses the zeros above the suffix diagonals and nonzeros on those diagonals.

Consider one nonzero outer product, with row and column supports \(U,V\) viewed as sets of leaves of the **same** binary tree. It contributes rank at most one per test. An internal test that sees it has a leaf of \(U\) in its right child and one of \(V\) in its left child. Thus it is a branching vertex of the tree spanned by \(U\cup V\) and the root. A rooted binary tree with \(l\) leaves has \(l-1\) branching vertices, by summing outdegrees and allowing unary vertices. At most \(|U\cap V|\) leaf tests see the term. The total count is at most
\[
   |U\cup V|-1+|U\cap V|=|U|+|V|-1.
\]
A direct wire contributes at most one by taking both supports singleton. Rank subadditivity on each test and summation now give, for \(w\) live middle gates,
\[
             S\ \ge\ R+w,\qquad w\ge N-\operatorname{rank}D.          \tag{2}
\]
The second inequality follows from rank of the whole matrix. This proves both stated wire bounds. In particular the larger maximum endpoint degree in strict layers is at least \(1+n/4\). The same bound holds if a shortcut is counted at both endpoints, by subdivision. Restricting partial match to the two columns per coordinate identified in [Ye, §10.4, p. 76](https://arxiv.org/pdf/2612.05835#page=76) gives the same bounds in terms of the order \(2^n\) of the restricted block. They do not give superlinear size relative to the \(3^n\) side of the full problem or a bound on the specific query of Proposition 11.14.

**Attack the proof.** Erase all entries for which \(|x\setminus y|\ge2\). The resulting matrix has exactly \(R\) nonzeros and still passes every tested rank, even if the bit order is changed. Direct wires realize it with \(R\) wires, and factoring through the identity takes \(R+N\) wires. Thus these rank tests alone are sharp in both models. This counterexample deliberately loses required support. It is a barrier to this proof, never an upper bound for the original support problem.

## Loop 3 · Replace the field exponent by a property of the entries

**What fails.** In \(\mathbb F_{p^h}\), multiplying \(p-1\) copies of each of the \(h\) Frobenius images gives exponent \((p-1)\sum_{j<h}p^j=p^h-1\). Seam 42O, Loop 6 uses \(t=h(p-1)\) factors, including a separate argument to avoid endpoint caps, to give
\[
 \sqrt{s_Ls_R}\ge N^{1+b_{2t+2}/(4t)}.
\]
This is polynomial for fixed field. The excess tends to zero as \(t\to\infty\). In characteristic zero any product of \(t\) field embeddings sends the rational number 2 to \(2^t\). Even after free row and column scalings, a cycle with cross ratio 2 obstructs such normalization. For any proposed finite list of primes there is a rational input with a cycle ratio divisible by all of them. For instance change the \((3,0)\) entry of the two-bit \(Z\) to the product of those primes, leaving the other three cycle entries one. No scaling can make all four entries units at any listed prime. This defeats a uniform finite list of good reductions even before denominators of the circuit are considered. It does not rule out all valuation methods.

**Spectral inputs used from now on.** We state the imported theorems explicitly. No spectral input is required for (1)–(2). Over an algebraic closure, form the tensor
\[
 C_M=\sum_{x,y} M_{xy}\,e_x\otimes e_x\otimes e_y\otimes e_y.
\]
Place the two copies of each index on its side of a rectangle of height \(u\) and width \(1-u\), \(0\le u\le1\). Let \(P_u(M)\) be the multiplicative spectral value, with \(P_u(0)=0\). In Ye's notation \(\Phi_j=P_{1/j}\). The following facts are [Ye, Fact 17.1 and Remark 17.2](https://arxiv.org/pdf/2612.27217#page=28), [Tomar v5, Theorems 2.4–2.6 and 4.2](https://arxiv.org/pdf/2612.00720v5#page=11) and the underlying [OpenAI Euclidean geometry preprint of 24 November, Theorems 1.2, 5.3 and §16.3](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf). The planar existence statement used as Hypothesis F in the early papers is a theorem in this chain of results.

1. Values multiply under Kronecker products, add under direct sums, and are subadditive under ordinary addition. Linear maps applied separately at the four sites cannot increase value. In particular monomial row and column operations preserve value. A wire of dimension \(r\) costs \(r^{\text{length}}\), so \(P_u(J_q)=q^{2u}\) for the order-\(q\) all-ones matrix, by the two independent vertical wires. For the identity \(P_u(I_q)=q\) by direct sums.
2. For nonzero matrices \(\log P_u\) is convex in \(u\), with endpoints \(\log\operatorname{rank}\) and \(\log\operatorname{nnz}\). At \(u=1/j\), a square matrix of order \(Q\) has value at most \(Q^{E_j}\). Equality holds for a split abelian character table of order prime to the characteristic, and for products of invertible two-by-two factors without zero entries. Call such an equality at every \(j\) maximal. Scalar extension is allowed throughout since it preserves the given circuit and its supports.
3. For a \(j\)-layer product \(M\) and \(m\ge j\), with square target order \(N\),
   \[
      P_{1/m}(M)\le N^{1-j/m}\Big(\prod_{i=1}^j s_i\Big)^{1/m}.        \tag{3}
   \]

For completeness, the circuit step in (3) is the Obuchi and meteosimaji argument restated in [Ye, §17.1](https://arxiv.org/pdf/2612.27217#page=29). The case \(j=1\) at \(m=j\) is exact. Otherwise remove dead gates and split paths according to dyadic bins of incoming degrees at the \(j-1\) internal levels. For one bin choice let \(l_i\) nodes at level \(i\) have indegrees in \([h_i,2h_i)\). The partial matrix is a product with selectors at those levels, of rank at most each \(l_i\). Its support is at most \(s_j\prod_{i<j}2h_i\), by tracing paths backwards from the final edge. Since \(l_i h_i\le s_i\), support times rank to power \(j-1\) is at most \(2^{j-1}\prod_i s_i\). Convexity between the endpoints and subadditivity bound the full price at \(1/j\) by the \(j\)-th root times the number of profiles. Apply the estimate to tensor power \(k\) of the whole product. Layer sizes become \(s_i^k\), the number of profiles is polynomial in \(k\) for the fixed circuit, and the price is the original price to power \(k\). Taking roots and letting \(k\to\infty\) removes both losses. Interpolation with rank at most \(N\) proves (3). Zero terms are immediate.

**Repair by reciprocal completion.** Suppose an \(N\times N\) matrix \(C\) of rank \(r\) over some extension satisfies \(C_{xy}=1/A_{xy}\) on all but \(e\) of the nonzero positions of \(A\). The other positions are free. Write \(C=\sum_{i=1}^r u_i v_i^T\). Then
\[
       Z=\sum_i \operatorname{diag}(u_i) LR \operatorname{diag}(v_i)
               +C\circ D+E,\qquad \operatorname{nnz}E\le e .
\]
The sum concatenates middle layers and uses at most \(r(s_L+s_R)\) wires. The direct term uses at most \(z+e\) wires. Subdividing it gives layers with at most \(rs_L+z+e,rs_R+z+e\) wires. Any factorization \(Z=L'R'\) obeys \(\sqrt{s_{L'}s_{R'}}\ge N^{E_4}\). Indeed \(Z\operatorname{diag}(1,v)^{\otimes n}Z^T=\left(\begin{smallmatrix}1&1\\1&1+v\end{smallmatrix}\right)^{\otimes n}\) is maximal for \(v\ne0,-1\) in the closure, and (3) applies at four layers. Thus
\[
      N^{E_4}\le\sqrt{(rs_L+z+e)(rs_R+z+e)}
      \le r(s_L+s_R)/2+z+e.                                           \tag{4}
\]
For \(r\ge1\) this gives the announced tradeoff. For \(r=0\) necessarily \(e=3^n\), so it holds as well. For instance \(A_{xy}=1/(a_x+b_y)\) on the support with nonvanishing denominators allows \(r=2\), including arbitrarily many distinct rational values. More generally \(r\le N^\delta\), \(\delta<E_4-1\), and \(e=o(N^{E_4})\) suffice for a fixed polynomial gain.

**Attack the repair.** For \(n=2m\), restrict to rows containing all first \(m\) coordinates, and columns contained in those first \(m\). This is an all-supported \(l\times l\) block with \(l=2^m\). Choose reciprocal values \(J_l+I_l\) there over \(\mathbb Q\), all other supported reciprocals one. This forces rank at least \(l\), since \(J_l+I_l\) has determinant \(l+1\). The example costs only \(l\) entry corrections to the rank-one completion. To defeat the allowance of larger error counts one needs a different example. Over \(\mathbb C\) choose the \(3^n\) supported reciprocals algebraically independent over \(\mathbb Q\). Then \(2Nr\ge 3^n-e\), because a rank factorization supplies at most \(2Nr\) scalar generators for all the matched entries. The identical parameter count applied to the original circuit forces \(S\ge 3^n\) for these weights (inversion preserves independence). Thus generic hardness coexists with failure of this repair. Neither fact controls the easiest weighting.

## Loop 4 · Test transitivity on a larger circulant family

**The junction lemma and its scope.** Suppose \(B\) of order \(N\) has a transitive column permutation group for which \(BP_g B^T\) is maximal for every \(g\). In a product \(B=L_d\cdots L_1\) write \(c_y=\operatorname{nnz}L_1[*,y]\). The two layers at the join can be multiplied into one. Its expected size satisfies
\[
  \mathbb E_g\operatorname{nnz}(L_1P_g L_1^T)
       \le\mathbb E_g\sum_y c_y c_{gy}=s_1^2/N .
\]
Choosing a shift no worse than average and applying (3) at \(k=2d-1\) gives \(N^{k+b_k}\le(\prod_i s_i)^2/N\), or \((\prod_i s_i)^{1/d}\ge N^{1+\rho_d}\). This is the lemma of Seam 42O. It needs only one transitive side and a condition on the **composites**. [Alman–Li, Theorems 6.2 and 6.3](https://arxiv.org/pdf/2509.14489#page=36) instead relate asymptotic size and endpoint degree for square matrices fixed by a bitransitive monomial action, with \(\sigma(M)=q\,\delta(M)\) at order \(q\). In a bitransitive exact depth-two example the transfer from a degree bound to a size exponent can therefore already be available. Neither theorem supplies a general method of uniformizing the internal layers at depth \(d\). For inclusion the support degrees differ. Even the junction hypothesis fails for the full translation group. If a permutation moves the empty column, the \((\varnothing,\varnothing)\) corner of \(A P_g A^T\) vanishes, excluding maximality at \(j=1\). Thus the all-heights hypothesis cannot be invoked here. At a single height the argument would only need the corresponding price lower bound. The vanishing corner alone does not disprove that weaker condition.

**Larger seeds.** Work over \(\mathbb F_7\). Let \(G=\mathbb F_3^s,\ q=3^s,\ Q(x)=\sum x_i^2\) in \(\mathbb F_3\), \(\omega=2\) of order three in \(\mathbb F_7\). Put
\[
  F[x,y]=\omega^{Q(x-y)},\qquad B_s=F-J_q.
\]
This is a group-circulant. Its zero set consists of differences with weight divisible by three. Since \(-2=1\) in the exponent field, \(F\) is a Fourier matrix up to diagonal factors. Its row sum is \(5^s\), by the product of \(1+2\omega\) over the coordinates. Completing the square in the sum over \(z\) uses
\[
   Q(x-z)+Q(y-z)=2Q(z-(x+y)/2)+Q(x-y)/2.
\]
Consequently
\[
 B_s B_s^T=2^s\,(\omega^{2Q(x-y)})_{x,y}+(3^s-2\cdot5^s)J_q,          \tag{5}
\]
since \(1+2\omega^2=2\) in the coefficient field. The scalar correction vanishes exactly for \(s\equiv1\bmod3\), as \(5/3=4\) has order three and \(2\cdot4=1\). The remaining chirp is maximal. Translations commute through \(B_s\) so they merely permute the composite. These properties tensorize on \(G^n\). At \(s=1\), \(B_1=J_3-I_3\). At \(s=2\) the correction does not vanish, a control on extrapolating the identity.

**Improve the exponent on these larger seeds.** At \(u=1/d\), subadditivity on \(F=B_s+J_q\) gives \(P_{1/d}(B_s)\ge q^{E_d}-q^{2/d}\). Keeping the junction test as well, for \(N=q^n\), \(d\ge2\) and \(s\equiv1\bmod3\),
\[
  \boxed{(\prod_i s_i)^{1/d}\ge
       \max\{q^{1+\rho_d},\ q^{E_d}-q^{2/d}\}^{n}}.                    \tag{6}
\]
The second term comes from the rank-one correction, independent of the junction lemma. It need not win at small \(q\). For \(q=81,\ d=2\), \(E_2>1.207\) and \(81^{207/1000}>123/50\), while \(81^{1/12}<73/50\). Thus the second term before powering exceeds \(81^{13/12}\). For all \(d\ge2\),
\[
   E_d-1>1/(2d^2),\qquad \rho_d<1/(4d^2),\qquad E_{2d}<1+\rho_d.       \tag{7}
\]
Indeed \(b_j\) is the positive root of \(x^2+2(j-1)x-1=0\), and decreases strictly with \(j\). Substitution proves the first two inequalities. If \(s\ge4d^2\), then \(q^{E_d-1-\rho_d}>3\), whereas \(q^{2/d}\le q\). This proves a strict gain for every fixed depth on the indicated larger examples. For \(s\ge4\) these matrices have zeros even at nonzero differences, and are neither tensor powers of \(B_1\) nor zero-one matrices. In particular the second term at \(q=3,d=2\) is below the rank bound. Formula (6) leaves the original ternary exponent unchanged.

## Loop 5 · Seek one explicit zero-one example in every characteristic

Using Walsh alone loses characteristic two. A permutation lift of a root of unity can introduce a large singular block when the auxiliary channels are summed. [Tomar v5, Corollary 4.6](https://arxiv.org/pdf/2612.00720v5#page=38) projects a binary encoding over \(\mathbb F_2\) to an \(\mathbb F_4\) transform on the copied tensor. The next construction combines such a projection with an integral completion, so one matrix is invertible even before choosing the field.

**Construction.** Take \(t=2^a,\ a\ge1\), and \(\mathcal E=\mathbb Z[w]/(w^2+w+1)\). The element \(\lambda=1+w=-w^2\) satisfies \(\lambda^6=1\), and \(\lambda-1=w\) is a unit. Encode \(\lambda^j\) by a binary column \(v_j\) read by the covector \((1,w,w^2)\). In order \(j=0,\ldots,5\) the columns, written vertically by transposing the following strings, are
\[
              100,\quad110,\quad010,\quad011,\quad001,\quad101.
\]
Let \(P\) send coordinate \(h\) to \(h+1\bmod3\). For \(x,y\in\{0,1\}^a\), put \(j=|x\cap y|\bmod 6\). Use the following three columns for the \((x,y)\) block of the order-\(3t\) matrix \(V_t\),
\[
                  \big[\,v_j\ \ Pv_j\ \ [x=y]\mathbf1_3\,\big].      \tag{8}
\]
For any \(q\ge6\) use the largest such \(t\le q/3\) and \(U_q=V_t\oplus I_{q-3t}\), omitting an empty block.

**Integral invertibility.** The map \((a_0,a_1,a_2)\mapsto(a_0-a_2)+(a_1-a_2)w\) identifies \(\mathbb Z^3/\mathbb Z\mathbf1_3\) with \(\mathcal E\) as a free abelian group. The third columns in (8), one per \(y\), give a basis of the entire kernel of the rowwise quotient. The first two columns per \(y\) descend to the images of the basis \(1,w\) in coordinate \(y\) under the \(\mathcal E\)-linear map
\[
 T[x,y]=\lambda^{|x\cap y|},\qquad
 T=\begin{pmatrix}1&1\\1&\lambda\end{pmatrix}^{\otimes a}.
\]
Indeed \(P\) acts as multiplication by \(w\) on the quotient. The two-by-two determinant is the unit \(w\), so \(T\) is invertible over \(\mathcal E\). The descended columns give an integral basis of the quotient. Lifting a basis of this quotient and adjoining the displayed kernel basis gives an integral basis of the whole lattice, by first solving uniquely in the quotient and then uniquely in the kernel. This proves \(|\det U_q|=1\).

**Price.** In the algebraic closure of the circuit field choose any root \(w\) of \(w^2+w+1=0\). In characteristic three this is the repeated root 1. In every characteristic \(w\ne0\), \(\lambda=-w^2\ne0\) and \(\lambda-1=w\ne0\). On the two column sites of \(C_{V_t}\) keep only the first channel in each triple and erase that channel index. On the row sites send \(e_{x,h}\) respectively to \(w^h e_x\) and \(e_x\). These independent local maps produce \(C_T\), including the correct single power of the weight. Thus \(P_{1/d}(V_t)\ge t^{E_d}\) by Tomar's two-by-two theorem. The direct sum, tensor product and (3) give for \(N=q^n\)
\[
  \frac{S_d(U_q^{\otimes n})}{d}\ \ge\
      \max\{q,t^{E_d}+q-3t\}^n.                                       \tag{9}
\]
Here the additional \(q\) is the rank bound per seed. The argument also works over every nonzero commutative ring with identity by passing to a residue field, since such reduction cannot increase the wire count.

**Comparison to the full bound.** For \(m=2^{\lfloor\log q\rfloor}\) the exponent in [Ye, Theorem 17.7](https://arxiv.org/pdf/2612.27217#page=32) is \(\log_q(m^{E_{2d}}+q-m)\le E_{2d}\). The inequality follows from \(m^{E_{2d}}\le m q^{E_{2d}-1}\). It includes the case \(q=m\). In (9), \(t>q/6\). For \(d\ge2\), \(E_d<5/4\), so the rounding loss \(E_d\log_q6\) is below \(4/\log q\). By (7), whenever \(\log q\ge16d^2\),
\[
       E_d-E_d\log_q6>1+\rho_d>E_{2d}.
\]
For example at \(q=3\cdot2^{16}\), \(d=2\), (9) already gives more than \(13/12\) by \(2^{16\cdot1207\cdot12}>(3\cdot2^{16})^{13\cdot1000}\). The construction is independent of \(d\). For small \(q\) and large \(d\) (9) can give just the rank bound. At any specified \(q,d\), the better of Ye's construction and (9) gives a lower bound for the worst seed. This does not assert that one seed attains both bounds. For **every** field, including a fixed finite field, the worst-seed exponent at fixed depth has limit inferior at least \(E_d\) as \(q\to\infty\). The ceiling limits this spectral method. Actual circuit complexity could be higher.

## Loop 6 · Short paths, long depth and the compulsory layer cost

**Bypasses.** For any depth-at-most-\(d\) circuit of size \(S\), decompose its matrix as \(\sum_{j=1}^d M_j\) by exact path length, summing products of edge coefficients. For each \(j\) the corresponding input-output block of the \(j\)-th power of the weighted adjacency matrix gives a \(j\)-layer product of size product \(W_j\le S^j\). For length \(d\), give each internal node its longest input distance and the outputs level \(d\). Every length-\(d\) path uses only consecutive levels. Conversely, the product of the \(d\) consecutive-level edge matrices is \(M_d\). Their total size is at most \(S\), whence \(W_d\le(S/d)^d\) for this improved choice. An absent part can be assigned zero.

For \(P_{1/d}(M)\ge N^{1+\gamma}\), (3) gives
\[
 N^{1+\gamma}\le S/d+\sum_{j<d,\ j\ge1} N^{1-j/d}S^{j/d}.           \tag{10}
\]
For fixed \(d\) and fixed \(\gamma>0\), either \(S>dN^{1+\gamma}\), or the sum divided by \(N^{1+\gamma}\) is \(O_d(N^{-\gamma/d})\). This gives \((d-o(1))N^{1+\gamma}\) for the price terms in (6) and (9) whenever superlinear. At depth two one has \(N^{1+\gamma}\le(S-z)/2+\sqrt{Nz}\), by separating direct wires before applying (3). Completing a square gives \(S\ge2N^{1+\gamma}-N\).

For the junction term in (6), use \(k=2d-1\). On \(M_iP_gM_j^T\) merge the incident layers as in Loop 4. Transitivity gives expected product of sizes at most \(W_iW_j/N\) over \(i+j-1\) layers, including when both paths are direct. Subadditivity, (3) and concavity of the \(k\)-th root give
\[
 N^{1+b_k/k}\le
     \sum_{i,j=1}^d N^{1-(i+j)/k}(W_iW_j)^{1/k}.                     \tag{11}
\]
Indeed the left hand side is attained for every shift on the **full** composite. We average the entire upper bound, without picking different shifts in different terms. For \(S\le dN^{1+\rho_d}\), each \(i+j<2d\) term is smaller than the left side by a factor \(O_d(N^{-\rho_d/k})\). The remaining term uses \(W_d\le(S/d)^d\), proving \(S\ge(d-o(1))N^{1+\rho_d}\) for fixed \(d\). Padding by relays always gives the layered bound divided by \(d\) for shortcuts. Neither small-error estimate is uniform at logarithmic depth.

**Subtracting the baseline.** In a layered circuit for an invertible map of order \(N\), prune unused nodes. Every noninput level has at least \(N\) nodes by rank, and every remaining node has positive indegree. A node of indegree \(f\) can be implemented with \(f-1\) binary linear gates, absorbing scales along unary wires and allowing scaled readout. Thus if \(\mathcal C(M)\) counts binary gates in this convention, the precise inequality is
\[
                 S_d(M)\ge dN+\mathcal C(M).                          \tag{12}
\]
In a shortcut circuit the same conversion gives \(S\ge\mathcal C(M)\). Treating each bypass as an entire chain in (12) would be incorrect. Even the identity has \(N\) direct wires.

For a fixed order \(q\) and any invertible nonmonomial \(A\), [Tomar v5, Theorem 5.21](https://arxiv.org/pdf/2612.00720v5#page=56) gives \(\mathcal C(A^{\otimes n})=\Omega_q(N\sqrt n)\) over fields. [Ye, Theorem A.1 and Corollary A.2](https://arxiv.org/pdf/2612.27217#page=53) give depth and size at most \(C_{q,\epsilon}n^{1/2+\epsilon}\) and \(C_{q,\epsilon}Nn^{1/2+\epsilon}\). At \(d=\Theta(n)\) take \(0<\epsilon<1/2\). Pad the latter circuit by identity layers for strict depth, or leave it alone for shortcuts. With the same \(N=q^n\), (12) therefore yields
\[
 \begin{split}
 S_d(A^{\otimes n})-dN &= Nn^{1/2+o(1)},\\
 \min_{\text{depth at most }d,\ \text{shortcuts}} S &= Nn^{1/2+o(1)}.
 \end{split}                                                        \tag{13}
\]
More precisely each quantity is at least \(c_q N\sqrt n\) and at most \(C_{q,\epsilon}N n^{1/2+\epsilon}\). The proof works whenever \(d\ge n^{1/2+\delta}\) for fixed \(\delta>0\), by choosing arbitrarily small \(\epsilon<\delta\). It applies to Walsh outside characteristic two, exact zeta, (5) when its correction vanishes, and (8) with padding. In (5) invertibility follows from the invertible composite. The seed in (8) has columns with multiple nonzeros. At logarithmic depth \(d(N^{E_d}-N)=\Theta_q(N)\), since \(E_d-1=\Theta(d^{-2})\). Thus (12) strengthens the **additive** lower bound obtained from the rectangle price. The binary lower bound is imported, and the leading order \(dN\) is already attained asymptotically in Ye's model.

## Comparison and verdict

The depth comparisons below use \(N\) for the order of the matrix being computed. For the new fixed-depth results, (10) and (11) keep the layered exponent in the once-charged shortcut model. All fixed-depth statements concern unbounded coefficients unless explicitly qualified.

| Source and setting | Published or previous comparison | What changes here |
|---|---|---|
| [Ye, §§10.4–10.8](https://arxiv.org/pdf/2612.05835#page=75) | Exact disjointness size exponent \(E_4\), degree excess \(E_4-1\), support consequence over \(\mathbb F_2\). Table 2 gives \(1\) and \(0\) as the rational support lower exponents. | (1)–(2) give a logarithmic factor for arbitrary weights, with (4) polynomial for specified reciprocal complexity. No new exact zeta exponent or answer to Questions 10.13, 10.14 or 10.16. |
| Seam 42O, Loops 3–6 | Exact maximum-degree geometric mean excess \(b_3/4\), total size \((d\,4^{1/d}-o(1))N^{E_{2d}}\), finite-field support excess \(b_{2t+2}/(4t)\), and ternary junction excess \(\rho_d\). | Take the stronger applicable bound. In particular (2) applies uniformly as the field grows. The gain in (6) begins on larger seeds. |
| [Tomar v5, Theorems 4.5, 4.10, 4.12](https://arxiv.org/pdf/2612.00720v5#page=38) | Dense exponent \(E_d\), exact zeta \(E_{2d}\), with polylog losses in the depth estimates and a possible factor \(d\) for shortcuts. Theorem 5.21 supplies the unrestricted binary lower bound. | (3) already appears without logarithms in Ye. (9) extends the binary encoding idea to a single unimodular example across characteristics. (13) isolates the excess in strict layers. |
| [Ye, Theorems 14.1–14.3, 17.5 and 18.14](https://arxiv.org/pdf/2612.27217#page=5) | Walsh \(dN^{E_d}\) to \(d^{O(1)}N^{1+O(1/d^2)}\). At depth two \(E_2=1.207106\ldots\) to \(1.377857665\ldots\) asymptotically, with \(O(N^{1.378})\) wires. For even depth, grouping depth-two blocks gives \(1+2\gamma/d\) for an achieved upper degree exponent \(\gamma\), with a floor \(1+(\sqrt2-1)/d\) for that grouping. | No increase of the Walsh lower exponent, decrease of either upper exponent, or improvement over the bounded-coefficient comparison \(dN^{1+1/d}/c^2\) for bound \(c\) on absolute coefficients. Walsh is all ones in characteristic two. |
| [Ye, Theorems 14.2, 17.7, 17.12 and Corollary 17.14](https://arxiv.org/pdf/2612.27217#page=32) | General products \((dq)^C N^{1+C/d^2}\). Explicit binary lower exponent at least \(1+1/(32d^2)\), with the stronger formula compared in Loop 5. Generic lower exponent \(E_d\) in all characteristics and worst-seed lower exponent \(E_d\) over infinite fields. | (9) improves the explicit all-field comparison for sufficiently large \(q\), including the finite-field worst-seed comparison, with loss \(O(1/\log q)\) from \(E_d\) at fixed depth. It leaves the generic exponent and the order \(1+\Theta(1/d^2)\) unchanged. |
| [Ye, Appendix A](https://arxiv.org/pdf/2612.27217#page=53) | Polynomial overhead in \(n\) over \(N\) forces Walsh depth \(\Omega(\sqrt{n/\log(2n)})\). Depth \(O_\epsilon(n^{1/2+\epsilon})\) achieves size \(O_\epsilon(Nn^{1/2+\epsilon})\). Beyond \(n^{1/2+\epsilon}\) the layered size is \((1+o(1))dN\) for invertible bounded-order products. | (13) quantifies the remaining term for fixed nonmonomial powers. No removal of the subpower loss at the square-root threshold. |
| [Ye, Appendix B, Theorem B.1 and Proposition B.3](https://arxiv.org/pdf/2612.27217#page=65) | Fixed \(n,d\), \(q\to\infty\), upper exponent \(1+O(\max\{d^{-2},n^{-2}\})+o(1)\), matching order for generic characteristic-zero seeds. Proposition B.3 gives \(q^{n+1/(4(n-1))}/(3\sqrt3)\) for \(n\ge2\). | (9) gives \(E_d-O(1/\log q)\) also for fixed \(n,d\), but supplies no independent \(n^{-2}\) contribution. It makes no genericity assumption. |

**Barrier status.** The easiest possible reweighting is still unknown. The tree proof handles unrestricted rational, real and complex weights and all growing fields simultaneously. It gives no fixed positive excess in the exponent. The two-bit obstruction concerns a chosen wiring only. The field-size-independent polynomial lower bound for all support representations, separation from the exact optimum, and a better exponent on the original ternary or Walsh seed remain unresolved in this investigation.

## Reproduction

Run in this directory on Linux.

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B probe_seam43o.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -O -W error -B probe_seam43o.py)
```

The probe uses integer, rational, residue and quadratic-ring arithmetic and explicit exceptions. It checks the finite claims independently of interpreter optimization. It does not prove the external spectral results or replace the asymptotic arguments. The earlier report is available in the local Git history at commit `4bb13b047de4df29dc4567fcb53c78935c197b7c`, path `rhofloor/sketches/blueprints/seam_42o_valiant_linear_circuits_from_dec2026_fourier_rigidity/SEAM_REPORT.md`.
