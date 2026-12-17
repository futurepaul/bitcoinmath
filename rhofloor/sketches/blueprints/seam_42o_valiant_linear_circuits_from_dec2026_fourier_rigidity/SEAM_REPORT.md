# Seam 42O · What survives at a circuit junction?

Stage 1 research note, 17 December 2026. All logarithms are base two. Write
\[
 b_j=\sqrt{(j-1)^2+1}-(j-1),\qquad E_j=1+b_j/j.
\]
The distinction between the two parameters matters. A depth-\(j\) lower bound on the **product** of layer sizes has excess exponent \(b_j\). The **wire** exponent is \(E_j\).

## Findings

The strongest change of model here is an answer to the finite-field part of [Ye, Question 10.15](https://arxiv.org/pdf/2612.05835#page=81). Let \(R_n[x,y]=[x\cap y=\varnothing]\) for subsets of an \(n\)-set, \(N=2^n\). In a depth-two factorization \(A=LR\), allow **arbitrary, independently chosen nonzero values** at the ones of \(R_n\), zero elsewhere. For every fixed finite field \(\mathbb F_{p^h}\), set \(t=h(p-1)\). Then
\[
 \boxed{\sqrt{\operatorname{nnz}L\,\operatorname{nnz}R}
       \ \ge\ N^{1+b_{2t+2}/(4t)}}.                                      \tag{1}
\]
Thus even support recognition costs polynomially superlinear wires. For both \(\mathbb F_3\) and \(\mathbb F_4\) the excess is \((\sqrt{26}-5)/8\). No bounded-coefficient, uniformity or width assumption is used. Over infinite fields the proof covers certain value sets, including arbitrary complex unit phases. General support recognition over the rationals or complexes remains open here.

Other gains over the named baselines are as follows.

* For **exact** disjointness over every field, if the maximum output and input degrees are \(D_L,D_R\), then \(\sqrt{D_LD_R}\ge N^{(\sqrt5-2)/4}\). The excess grows from \((\sqrt{10}-3)/4\) to \((\sqrt5-2)/4\), i.e. from about 0.04057 to 0.05902. The latter divided by \(t\) holds for the support problem above. There is also a bound for every coloring. For **total wires** in exact disjointness with unrestricted degrees the gain at fixed depth \(d\ge2\) is a constant factor, to \((d\,4^{1/d}-o(1))N^{E_{2d}}\), including skipped layers. In particular it is \((4-o(1))N^{E_4}\) at depth two.
* For the explicit group-circulant \(B=(J_3-I_3)^{\otimes n}\) over \(\mathbb F_7\), \(N=3^n\), every layered depth-\(d\) circuit has at least
  \[
       d N^{1+b_{2d-1}/(2d)}
  \]
  wires. At each fixed \(d\ge2\) this improves the exponent \(E_{2d}\) obtained by ordinary serial composition. It holds with \(d-o(1)\) in front for general depth-\(d\) circuits. A weighted complex variant works too.
* For Fourier itself, with direct wires charged once, the depth-two bound here is \(2N^{E_2}-N\). At every fixed depth \(d\ge2\) the bound with skipped layers is \((d-o(1))N^{E_d}\). These strengthen the leading coefficient in the **unlayered** model. The layered Fourier exponent stays \(E_d\).

The comparisons cover the cited results. Priority beyond those sources has not been established. The arguments use theorems of recent preprints, in particular the Euclidean tensor theorem, as proved mathematical inputs. No complexity conjecture or new rigidity hypothesis is assumed. The finite checks do not certify those papers.

## Models and inputs from the literature

A linear circuit over a field \(K\) is a DAG with \(N\) inputs as sources and \(N\) distinct sink outputs. A wire has one arbitrary scalar coefficient. Every other vertex computes a weighted sum, with unlimited fan-in, fan-out and cancellations. Size is wires, depth is maximum input-output path length. Delete useless vertices and combine parallel wires. A layered depth-\(d\) circuit means \(M=L_d\cdots L_1\) with arbitrary compatible inner dimensions and size \(\sum_i s_i\), \(s_i=\operatorname{nnz}L_i\). At depth two \(L=L_2,R=L_1\). Degrees \(a_x=\operatorname{nnz}L[x,*]\), \(c_y=\operatorname{nnz}R[*,y]\) are at **endpoints**, with maxima \(D_L,D_R\). A direct wire is an added entry in a matrix \(Z_0\) in \(LR+Z_0\). Subdivision costs two wires and preserves endpoint degrees when an original direct wire counts toward both degrees. In general assign internal nodes their longest distance from an input and outputs level \(d\). Inserting relays costs at most \(d\) times the original size. The binary-gate model is specified separately below.

Here are the relevant sources and dependency boundaries.

* [Tomar v5](https://arxiv.org/pdf/2612.00720v5), Theorems 4.5, 4.10 and 4.12, gives \(\sum_i\sqrt{u_i v_i}+\operatorname{nnz}Z_0\ge N^{E_2}\) for a dense hard target decomposed into outer products of support sizes \(u_i,v_i\) and direct entries. For layered size \(s'\) the depth bound is \(2s'(\log s'+1)^{2d-2}\ge N^{E_d}\), with \(s'=ds\) allowed for general size \(s\). For disjointness, zeta and Möbius it is \(4s'(\log(2s')+1)^{4d-2}\ge N^{E_{2d}}\), in particular \(8s(\log(4s)+1)^6\ge N^{E_4}\) at depth two with direct wires. Dense targets here include split abelian character tables and products of invertible two-by-two factors without zeros. Tomar's Theorems E and 5.21 also treat unrestricted binary gates for invertible nonmonomial fixed-order factors. That result by itself gives no fixed-depth polynomial exponent for the ternary seed below.
* [Ye, New Perspectives](https://arxiv.org/pdf/2612.05835), §10, Theorem 10.6 uses trapezoids to obtain all tilted volumes for dense targets. Corollary 10.7 gives the disjointness degree excess \(E_4-1\) and the exact size exponent lower bound \(E_4\). Its support conclusion is for \(\mathbb F_2\). Questions 10.13–10.16 separate the dense exponent, the price of the one-zero seed, support recognition and coefficient restrictions. Theorem 7.7 gives partition size exponent at most 1.198864 for disjointness.
* The stronger comparison is [Obuchi, §§1–4, including the tensor-power refinement by meteosimaji](https://github.com/ObuchiYuki/fourier-bounded-depth/blob/main/PROOF.md) and [Ye, 16 December, Fact 17.1 and Theorems 17.5, 17.7](https://arxiv.org/pdf/2612.27217). These already give **log-free** \(dN^{E_d}\) for layered Walsh and \(dN^{E_{2d}}\) for layered zeta. Ye gives \(d^{O(1)}N^{1+O(1/d^2)}\) constructions for fixed-order factors and a depth-two Walsh upper exponent below 1.378. This supersedes the older upper comparisons. We do not count removal of Tomar's polylogarithms as a gain.
* [OpenAI, finite Fourier transforms, 24 November, Theorems 1.1–1.2](https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf) already proves \(\Omega(JN\sqrt{\log N})\) and \(O_\epsilon(JN(1+\log N)^{1/2+\epsilon})\) **binary gates**, unrestricted depth, for \(J\) independent transforms even with mixing. One gate forms \(au+bv\), readout can scale a single value for free. The robust lower theorem allows unique linear feedback, rank \(\beta JN\) and support \(\eta JN\,2^{\sqrt{\log N}/8}\) corrections and geometric closure, for absolute positive constants. Binary expansion of sums bounds binary gates by wires. This remains the unrestricted Fourier baseline throughout.
* Tomar and the first Ye paper call planar spectral flats Hypothesis F. The actual input is [OpenAI, Euclidean geometry, Theorem 1.2 and end of §16.3](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf). [Ye, Remark 17.2](https://arxiv.org/pdf/2612.27217#page=29) explicitly treats F as proved. See also [OpenAI's formalization scope](https://github.com/openai/math/blob/main/lean/docs/130.md) and Obuchi §0. This note invokes those preprint theorems in the same sense as Ye's later paper. I did not rebuild their formalizations.

### Price facts used in the proofs

Here is the full external spectral input, to make the deductions independent of notation in the papers. Work over an algebraic closure, which preserves supports and ranks. In the rectangle of height \(u\), width \(1-u\), put two copies of each row label on the left and two copies of each column label on the right. Write \(\Phi_u(M)\) for the spectral value of
\(\sum_{x,y}M_{xy} e_x\otimes e_x\otimes e_y\otimes e_y\) at these sites. This note indexes by **height**, so Ye's \(\Phi_j\) in the second paper is our \(\Phi_{1/j}\). The half-perimeter is one.

By [OpenAI, finite Fourier transforms, Theorems 2.1–2.2, (2.2)–(2.4)](https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/build/main.tex) and [Tomar, Theorem 4.2](https://arxiv.org/pdf/2612.00720v5#page=36), a common choice has these properties.

1. \(\Phi_u(0)=0\). Values multiply under Kronecker product, are subadditive under ordinary matrix addition, and are unchanged by monomial row and column operations. Local maps at the four sites cannot increase value. A common label of size \(m\) shared by a set of sites costs \(m^\Delta\) where \(\Delta\) is the half-perimeter of their hull.
2. On a nonzero matrix, \(\log\Phi_u\) is convex in \(u\), with endpoint values \(\log\operatorname{rank}\) and \(\log\operatorname{nnz}\) at zero and one respectively.
3. Put \(e(u)=u+\sqrt{u^2+(1-u)^2}\). For a matrix supported on \(r\) rows and \(s\) columns,
   \[
      \Phi_u(M)\le(rs)^{e(u)/2}.                                           \tag{2}
   \]
   Indeed send the row label to the two left corners and the center, and similarly on the right. Each triangle has half-perimeter \(e(u)/2\). At the center apply the functional sending the pair to \(M_{xy}\). An unused center does not change price. Zero sizes give the zero case.
4. Equality with \(r=s=N\) holds at all \(u\) for character tables of finite abelian groups of order \(N\) with \(N\ne0\) in the field and a primitive root of the group exponent, and for Kronecker products of invertible two-by-two matrices without zeros. Call these and their monomial equivalents **maximal**. In particular \(e(1/j)=E_j\). For \(H_n[x,y]=(-1)^{x\cdot y}\) one needs characteristic different from two. In characteristic two \(H_n=J\).

We also use the following known circuit consequence, proved here from the input. For any \(j\)-layer product \(M\),
\[
       \Phi_{1/j}(M)^j\le \prod_{i=1}^j s_i.                              \tag{3}
\]
For \(j=1\) this is equality. Otherwise remove dead nodes and group paths by the dyadic bins of the **incoming** degrees at their \(j-1\) internal nodes. Each group computes the product with diagonal selectors on these layers. If bin \(i\) contains \(m_i\) nodes of degrees in \([h_i,2h_i)\), the rank is at most each \(m_i\). There are at most \(s_j\prod_{i<j}2h_i\) paths by tracing back from a last edge. Each nonzero entry needs a path. Hence for that group its support times rank to power \(j-1\) is at most \(2^{j-1}\prod_i s_i\), since \(m_i h_i\le s_i\). Convexity between 0 and 1 bounds its value by the \(j\)-th root. Sum over at most \((1+\log\max_i s_i)^{j-1}\) groups. Now take tensor powers of the whole factorization of order \(k\). All \(s_i\) become \(s_i^k\). Multiplicativity and taking \(k\)-th roots remove the polynomial in \(k\) and the constant. Zero products are immediate. This is Obuchi's argument with only one degree binned per layer.

For later use, interpolation with rank gives for \(1\le j\le m\) and square target order \(N\)
\[
   \Phi_{1/m}(L_j\cdots L_1)
       \le N^{1-j/m}\left(\prod_{i=1}^j s_i\right)^{1/m}.                  \tag{4}
\]

## Loop 1 · Test the small-rank premise before extrapolating

[Cao–Qi–Wang v1](https://arxiv.org/pdf/2612.21418v1), Theorems 1.1, 1.2 and 3.1 (5), give, writing \(m=\log N\) and \(R_M(r)\) for minimum entry changes to rank at most \(\lfloor r\rfloor\),
\[
 R_F(2^{\sqrt m})>N^2/512\quad(m\ge100),\qquad
 R_F(N^\alpha)\ge N^{1+\sqrt{1-\alpha^2}-O(1/\sqrt m)}
\]
for fixed \(0<\alpha<1\) and split character tables \(F\) as above. Their p. 12 discussion extends the interpolation to dense invertible two-by-two products. The distinction between a single point and the whole curve is material.

**Cut test.** Assume \(m\ge100\). Put \(r=\lfloor 2^{\sqrt m}\rfloor\). In any depth-\(d\) DAG with \(S\ge N\) wires for a full-rank map, erase all internal vertices of incoming degree strictly above \(T=S/(r+1)\). At most \(r\) vertices are erased. The difference map has rank at most \(r\), by factoring paths at their first erased vertex, using prefixes avoiding earlier erasures and unrestricted suffixes. Every surviving last edge has at most \(T^{d-1}\) paths ending with it, by induction backwards with an input contributing one. Here \(T\ge1\). Thus
\[
 R_F(r)\le S^d/(r+1)^{d-1},\qquad
 S>(N^2(r+1)^{d-1}/512)^{1/d}.                                             \tag{5}
\]
With maximum internal fan-in \(f\ge1\) substitute \(\min(f,T)\) for \(T\) in \(S T^{d-1}\). With fan-in \(f\) also at outputs, density alone forces \(f^d\ge N\). If at most \(r\) internal gates exceed \(f\), erasing those gates gives \(R_F(r)\le S f^{d-1}\), even with unrestricted output degrees. Coefficients have no magnitude restriction. For fan-in two, a size bound on wires also bounds the number of nonsource gates up to a factor two when outputs are counted as gates.

At depth two a sharper calculation allows direct entries. Put \(z=\operatorname{nnz}Z_0\). Sort middle gates by decreasing \(w_i=\sqrt{u_i v_i}\). The first \(r\) give rank at most \(r\). With \(a=w_{r+1}\) (zero if absent) the remaining support is at most
\(\sum_{i>r}w_i^2\le a(\sum_i w_i-ra)\le(\sum_i w_i)^2/(4r)\).
Thus
\[
 R_F(r)\le z+(S-z)^2/(16r)\le\max\{S,S^2/(16r)\}.
\]
The small-rank point forces \(S>\min\{N^2/512,\,4N\sqrt{r/512}\}\). This is superlinear but \(N^{1+o(1)}\). At fixed \(d\ge3\) (5) with just that point loses even to rank. A bounded internal fan-in \(f\) at depth two gives \(S f>N^2/512\) after removal of the exceptions. No logarithmic-depth superlinear conclusion follows from this calculation.

**Repair.** Use the whole curve in (5). The excess in the exponent, apart from vanishing losses, is
\[
 \frac{\sqrt{1-\alpha^2}-(d-1)(1-\alpha)}d .
\]
Cauchy–Schwarz gives maximum \(b_d/d\) at \(\alpha=(d-1)/\sqrt{1+(d-1)^2}\). This recovers the known \(E_d\), no more. In particular the price-curve point that matters for depth two is near rank \(N^{1/\sqrt2}\). For a control at the level of **these inequalities**, substitute \(S=N^{E_d}\) in the normalized bound for support at rank \(N^\alpha\), ignoring constants and vanishing losses. Its upper exponent dominates the entire lower arc by the same maximization. This argument gives a ceiling only for that optimization.

**Non-rigidity control.** [Valiant, §6, especially Corollary 6.3](https://www.cs.princeton.edu/courses/archive/spr08/cos598D/valiantrigidity.pdf#page=11) connects linear size at logarithmic depth with the failure of a bound \(R_M(\epsilon N)\ge N^{1+\delta}\) with fixed \(\delta>0\). The original corollary uses \(\epsilon=1/2\) and excludes simultaneous linear size and logarithmic depth under the stated rigidity condition. [Alman–Williams, Theorem 1.1](https://arxiv.org/pdf/1611.05558) allows \(N^\eta\) edits per row at rank at most \(N^{1-c_\eta}\) for small fixed \(\eta>0\) over every field. Only positivity of \(c_\eta\) is needed here, avoiding the log-factor issue noted on p. 7 of Cao–Qi–Wang. [Dvir–Liu, Theorem 6.1](https://arxiv.org/pdf/1902.07334#page=23) gives for complex abelian tables rank at most \(N/\exp(\eta^8(\log N)^{0.32})\) with at most \(N^{19\eta}\) changes per row and column, for fixed \(0<\eta<0.01\) and large enough \(N\). Both ranks eventually lie above \(2^{\sqrt m}\) and below every fixed positive rank fraction. At half rank the example \(H_{2k}-2^k I\) over \(\mathbb Q\) already costs \(N\) edits. Indeed the square of \(H_{2k}\) is \(NI\) and its trace is zero for \(k>0\), so the two eigenspaces have the same dimension. Cao–Qi–Wang Theorems 1.3 and 1.6 also distinguish smaller rank fractions from half rank. An \(N2^{\Omega(\sqrt m)}\) lower bound there is compatible with non-rigidity.

## Loop 2 · Recover the cost of full paths in circuits with shortcuts

**Failed shortcut.** Charging every direct entry twice silently changes the size convention. Subdividing every edge can discard a factor \(d\).

**Repair.** For each length \(j\) let \(M_j\) be the sum of the weighted paths of that length. This has a \(j\)-layer realization with each layer size at most \(S\) by making a copy of the adjacency operator at each step with the source and sink restrictions at the ends. For length \(d\) only edges between consecutive longest-distance levels can occur. Their \(d\) sizes sum to at most \(S\), and their product as matrices computes exactly \(M_d\). Hence for any maximal target
\[
 N^{E_d}\le S/d+\sum_{j<d,\ j\ge1} N^{1-j/d} S^{j/d}.                     \tag{6}
\]
Indeed apply (3), (4) and subadditivity. If \(S\le dN^{E_d}\), the sum divided by \(N^{E_d}\) is at most \(d^2N^{-(E_d-1)/d}\), which vanishes for fixed \(d\). The other case needs no argument. At depth two the two terms spend disjoint budgets. Specifically \(N^{E_2}\le (S-z)/2+\sqrt{Nz}\) so \(S\ge2N^{E_2}-N\) by completing the square. These bounds are for sink outputs. They do not charge wires to values read for free from internal nodes.

The \(n\)-stage Walsh butterfly uses \(2nN\) wires. Grouping axes into \(d\) sets of sizes \(n_i\) costs \(\sum_i N2^{n_i}\), as each layer applies the dense transform on its own axes. For equal blocks the cost is \(dN^{1+1/d}\), above (3) for \(d>1\). Replacing Walsh by the cyclic DFT allows the usual diagonal twiddle factors in Cooley–Tukey and gives the same check on factorizable lengths.

## Loop 3 · Combine the two layers touching the same endpoint

Use \(Z=\begin{pmatrix}1&0\\1&1\end{pmatrix}^{\otimes n}\), the subset zeta matrix. Complementing row labels yields \(R_n\). Möbius is diagonally equivalent to \(Z\), since its signs split into row and column signs. This extends to products of invertible two-by-two seeds with exactly one zero, by permuting the zero to the same corner and scaling the three remaining entries to one. In an algebraic closure choose \(v\ne0,-1\). With \(D=\operatorname{diag}(1,v)^{\otimes n}\),
\[
 ZDZ^T=\begin{pmatrix}1&1\\1&1+v\end{pmatrix}^{\otimes n},\quad
 Z^TDZ=\begin{pmatrix}1+v&v\\v&v\end{pmatrix}^{\otimes n}.                   \tag{7}
\]
Both are maximal. Over characteristic different from two the first at \(v=-2\) is Walsh. Extending scalars makes the lower bound valid even if no \(v\) exists in the original field.

**Degree theorem.** Given \(Z=LR\), keep \(L\) and \(L^T\) as the two outside layers. The single middle layer \(RDR^T\) has at most \(\sum_y c_y^2\) entries by the union of the squares of the column supports. By (3),
\[
 N^{3+b_3}\le(\operatorname{nnz}L)^2\sum_y c_y^2
 \le N^3 D_L^2D_R^2.                                                        \tag{8}
\]
The reverse orientation gives the same estimate with \(a,c\) exchanged. This proves the stated product bound. More generally for \(Z=L_d\cdots L_1\),
\[
   N^{2d-1+b_{2d-1}}\le
       \left(\prod_{i=2}^d s_i\right)^2\sum_y\operatorname{nnz}(L_1[*,y])^2. \tag{9}
\]
Consequently if the boundary degrees are at most \(S/N\) on that side, one gets \(S\ge N^{1+b_{2d-1}/(2d)}\). Equation (9) is the more precise tradeoff.

For a coloring of the depth-two middle gates let \(A_i,C_i\) be the maximum degrees at outputs and inputs in color \(i\), discarding unused colors. Expand \(Z D Z^T\) over ordered pairs of colors \(i,j\). The corresponding three layers have sizes at most \(NA_i,NC_i C_j,NA_j\). Direct application of (3) gives a sum of cube roots. To avoid that loss, tensor the colored circuit \(k\) times and group color words **by their counts**. A type with \(m\) words and counts \(k_i\) has degree bounds \(m\prod_i A_i^{k_i},m\prod_i C_i^{k_i}\). There are at most \((k+1)^{\#\text{colors}}\) types. The geometric mean of each pair of bounds is at most \((\sum_i\sqrt{A_i C_i})^k\) by the multinomial theorem. Subadditivity and (3) on pairs of types therefore give
\[
 N^{kE_3}\le(k+1)^{2\#\text{colors}}N^k\left(\sum_i\sqrt{A_i C_i}\right)^{4k/3}.
\]
Taking roots proves \(\sum_i\sqrt{A_i C_i}\ge N^{b_3/4}\), the balanced colored-volume version in Ye's terminology.

**Threshold consequence.** For the Boolean function \(f(x,y)=[x\cap y\ne\varnothing]\), an exact sum of \(s\) real threshold gates implies \(1+s(n+2)\ge N^{b_3/4}\). A threshold gate compares two lists of scores, one for each side. Order the combined \(2N\) items with ties broken to implement the chosen comparison. Partition winning comparisons by the first differing bit of the two ranks and their common prefix. Each piece is a rectangle and each endpoint occurs at most once per bit. Ranks from 0 through \(2N-1\) need \(n+1\) bits, so \(n+2\) suffices. The sum, together with a constant term for \(1-f\), yields the asserted degree bound. For exact equality gates each endpoint is in at most one score rectangle, giving \(1+s\) in place of \(1+s(n+2)\). A single \(\mathrm{MOD}_p\) top with accepting set any fixed subset of \(\mathbb F_p\) gives \((1+s(n+2))^{p-1}\ge N^{b_3/4}\). Indeed interpolate the complement of its truth table by a polynomial of degree at most \(p-1\) in the weighted count. Expand as products of \(p-1\) terms drawn from the constant and the gates, using the same constant slot to pad smaller degrees and collecting ordered tuples. Intersections multiply degree bounds. This strengthens the disjointness-based exponent in [Tomar, §6](https://arxiv.org/pdf/2612.00720v5) for those models.

**Attack on the inference to size.** The inequality \(\sum c_y^2\le(\sum c_y)^2/N\) is backwards. For a useful square invertible example take \(R=I+\sum_{i>1}e_i e_1^T\), \(L=I\). Its first column is dense, the others singletons. Then \(RR^T\) has every off-diagonal entry nonzero and \(R\) has only \(2N-1\) wires. The matrix \(Z\) itself also has column degrees \(2^{n-|y|}\), with sum \(3^n\) and sum of squares \(5^n>(9/2)^n\). The degree exponent in (8) does not follow for total size by this route.

## Loop 4 · Force different wires to pay in the two orientations

This is an unrestricted **size** improvement for exact zeta. Fix \(d\ge2\). Put \(m=2d,\ \gamma=b_m/m\), and take
\[
 0<c<b_m-b_{m+1},\qquad T=N^{\gamma+c}.
\]
The interval is nonempty by rationalizing \(b_m\). Assume \(S\le C N^{1+\gamma}\) for \(C=4d\), since larger circuits satisfy the claim. Work with the full-length part \(M_d\) from Loop 2. Call a row of its final layer or a column of its initial layer heavy if its degree exceeds \(T\). There are at most \(C N^{1-c}\) heavy labels on either side. Denote the corresponding wire counts by \(s_{d,H},s_{1,H}\) and the remaining counts by \(s_{d,L},s_{1,L}\). Put \(P=\prod_{i=2}^{d-1}s_i\), with empty product 1. These sizes count only consecutive-level wires.

We claim
\[
 \begin{split}
  s_{d,L}P s_{1,H}&\ge (1-o(1))N^{d E_m},\\
  s_{1,L}P s_{d,H}&\ge (1-o(1))N^{d E_m}.                                  \tag{10}
 \end{split}
\]
For the first, expand \(Z D Z^T\) by lengths \(i,j\). If \(i+j<m\), (4), absorbing \(D\) into a neighbor, bounds its value at \(1/m\) by \(N^{1-(i+j)/m}S^{(i+j)/m}=O_d(N^{E_m-\gamma/m})\) or less. The full-length pair therefore retains at least \((1-o(1))N^{E_m}\) by subadditivity. Project **both outer endpoints** of that pair to light labels. The discarded part is a sum of two matrices restricted to heavy rows or heavy columns, so (2) charges \(O_d(N^{E_m-c E_m/2})\). No projection has been made at the junction yet.

Split the projected product at the diagonal \(D\) into light and heavy **junction** terms. Call the light one \(Q\). As in (9), it uses \(m-1\) layers with product of sizes at most \(S^{m-2} TS\), since \(\sum_{y\ {\rm light}}c_y^2\le T S\). Here \(c_y\) denotes its initial layer column degree. At the two nearby heights,
\[
 \log_N\Phi_{1/(m-1)}(Q)
 \le 1+\frac{m\gamma+c}{m-1}+O_d(1/\log N),\qquad
 \log_N\Phi_{1/(m+1)}(Q)\le E_{m+1}.
\]
The second bound is the universal ceiling (2). The first bound interpolated with **rank alone** would have the wrong sign. Instead use convexity at \(1/m\) with weights \((m-1)/(2m),(m+1)/(2m)\), as in the nearby rectangle comparisons of [Cao–Qi–Wang, §2](https://arxiv.org/pdf/2612.21418v1#page=8). This gives
\[
       \Phi_{1/m}(Q)\le O_d(1)N^{E_m-(b_m-b_{m+1}-c)/(2m)}=o(N^{E_m}).
\]
The zero case needs no logarithm. Thus the heavy junction and light outside term carries at least \((1-o(1))N^{E_m}\). Applying (3) at the **original** \(m\) layers to that term gives the first inequality of (10), since its product bound is \((s_{d,L}P s_{1,H})^2\). Apply exactly the same argument to \(Z^T D Z\) using the transposed full-length factorization for the second inequality. The transpose interchanges the two endpoint partitions, without any need to choose new levels.

Multiply (10) and take the square root. Since \(\sqrt{s_{i,L}s_{i,H}}\le s_i/2\) at both boundaries, \(\prod_{i=1}^d s_i\ge(4-o(1))N^{dE_m}\). AM–GM proves
\[
                S\ge (d\,4^{1/d}-o(1))N^{E_{2d}}.                         \tag{11}
\]
For \(d=2\) take \(c=1/50\). All three discarded fractions are \(O(N^{-1/500})\), since \(\gamma/4>1/500,\ cE_4/2>1/500\) and \(1+\sqrt{10}-\sqrt{17}>9/250\). Thus one may use \(4-O(N^{-1/500})\) in (11). The proof permits direct wires charged once. The two orientations share internal layers, explaining the factor \(4^{1/d}\) rather than a uniform doubling for all \(d\).

## Loop 5 · A transitive junction gives a better exponent

Here is a case where the failed second-moment inequality can be replaced by an exact first-moment identity. Let \(B\) be an \(N\)-by-\(N\) matrix, \(P_g\) a finite transitive permutation group on its columns. Suppose \(B P_g B^T\) is maximal for every \(g\), allowing a monomial equivalence depending on \(g\). For \(B=L_d\cdots L_1\) put \(c_y=\operatorname{nnz} L_1[*,y]\). Then
\[
 \mathbb E_g\operatorname{nnz}(L_1 P_g L_1^T)
    \le \mathbb E_g\sum_y c_y c_{g y}=s_1^2/N.
\]
Each \(g y\) is uniform, with no independence between different labels needed. Take a shift at most the average. The other \(2d-2\) layers of the product are unchanged. By (3) with \(k=2d-1\),
\[
   N^{k+b_k}\le(\prod_i s_i)^2/N,\qquad
   (\prod_i s_i)^{1/d}\ge N^{1+b_k/(2d)}.                                 \tag{12}
\]
The same reasoning for any two factorizations of \(B\) replaces the squared product by the product of their layer counts. The exponent is strictly above \(E_{2d}\), since \(b_{2d-1}>b_{2d}\).

**Skipped layers.** Write \(B=\sum_{i=1}^d M_i\) as in Loop 2, with layer products \(U_i\le S^i\), \(U_d\le(S/d)^d\) (take zero for an absent part). For \(M_i P_g M_j^T\), combining the contacting layers gives \(i+j-1\) layers with expected product of sizes at most \(U_i U_j/N\). Apply (4) at \(1/k\), then concavity of the \(k\)-th root and subadditivity. The result is
\[
     N^{1+b_k/k}
       \le\sum_{i,j=1}^d N^{1-(i+j)/k}(U_iU_j)^{1/k}.
\]
Even \(i=j=1\) is covered since the product is a single layer. Put \(\rho=b_k/(2d)\). If \(S\le d N^{1+\rho}\), terms with \(i+j<2d\) are \(O_d(N^{1+b_k/k-\rho/k})\). The remaining term implies \(S\ge(d-o(1)) N^{1+\rho}\) at fixed \(d\). Padding alone gives \(S\ge N^{1+\rho}\) for all \(d\).

**Explicit family.** Take \(B=(J_3-I_3)^{\otimes n}\) in characteristic seven. Its entries test inequality in every coordinate. It is group-circulant on \((\mathbb Z/3)^n\), so translations commute with \(B\). At one coordinate \(B_1 B_1^T=J_3+I_3\). Write \(\omega=2\) in \(\mathbb F_7\), a primitive third root. Its \((i,j)\) entry is
\[
  \omega^{\,1-(i-j)^2}=\omega^{1-i^2}\,\omega^{2ij}\,\omega^{-j^2}
     \qquad (i,j\in\mathbb Z/3).
\]
This is the order-three Fourier table with row permutation and nonzero scalings. Thus every shift gives a maximal matrix, proving (12) over \(\mathbb F_7\) and extensions. At depth two it gives \(2N^{1+(\sqrt5-2)/4}\) layered wires. This seed has zeros and cannot itself reach a weighted swap by Tomar Proposition 4.3.

For a complex example, let \(P\) be the three-cycle, take \(\omega\) a primitive complex cube root and choose a root \(z\) of \(z^2-\omega z+1=0\). Then \(B_1=I+zP\) satisfies \(B_1 B_1^T=z(J_3+(\omega-1)I_3)\) with the same chirp identity. Transposes here are algebraic transposes, with no conjugation. The same construction works over splitting fields of characteristic different from three. In contrast the zeta junction is not transitive. Swapping its two columns gives \(\left(\begin{smallmatrix}0&1\\1&2\end{smallmatrix}\right)\) after multiplying by \(Z_1^T\), with a zero. More generally, the first row of \(Z\) is supported on the empty set alone. A permutation moving that label gives a zero at the empty-empty entry of \(ZP_g Z^T\). Every transitive group on more than one label includes such a permutation. At height one the support is then strictly below the ceiling.

**Checks against easy decompositions.** For the ternary family the direct \(d\)-block factorization takes \(N\sum_i 2^{n_i}\) wires, since every row of each active seed has two nonzeros. At depth \(n\) this is \(2nN\). For zeta the corresponding count is \(N\sum_i(3/2)^{n_i}\). All these upper bounds exceed the lower exponents. [Alman, Theorem 1.8](https://arxiv.org/pdf/2102.11992#page=6) precludes fixed positive Valiant parameters for fixed-order Kronecker factors. For this particular finite-field group-circulant [Dvir–Liu, Theorem 8.5](https://arxiv.org/pdf/1902.07334#page=36) also applies since \(7\nmid 3^n\). Each small-depth proof uses the price of a **product** and does not transfer Fourier rigidity to either factor.

For a direct non-rigidity check covering even arbitrary reweightings of disjointness, remove rows and columns of weight below \(a=\max(0,\lfloor n/2-C\sqrt n\rfloor)\). The removed part is supported on at most \(2\sum_{i<a}\binom ni\) rows plus columns counted together, hence has rank at most that number. Chebyshev's inequality bounds this by \(N/(2C^2)\). In any retained row \(x\), a disjoint \(y\) of weight at least \(a\) misses at most \(n-2a\) elements of the complement of \(x\). Each row and column thus has at most \(\sum_{j\le n-2a}\binom nj=2^{O_C(\sqrt n\log n)}\) remaining entries. This is the support argument of [Alman, §5](https://arxiv.org/pdf/2102.11992) and [the Boolean zeta research note](https://github.com/xingzhicn/mathematical-conjectures/blob/main/problems/04-rigidity-and-range-sums.md). It works regardless of characteristic or the chosen nonzero values.

## Loop 6 · Support recognition without an endpoint cap

**Obstacle.** A circuit for the right zero pattern need not give the right matrix. Already in \(R_2\) an all-one two-by-two rectangle may have one corner changed to 2 over \(\mathbb F_3\). Its cross ratio is no longer one, so independent row and column scalings cannot repair it. See [Ye, Proposition 10.12](https://arxiv.org/pdf/2612.05835#page=79). Raising each nonzero value to a power repairs the entries over finite fields but can send the sum of the endpoint degrees to a much higher moment. Applying a maximum-degree theorem and silently replacing maxima by averages is invalid.

**General statement.** Suppose \(A=LR\) has the support of \(Z\), after a row permutation if needed. Assume \(t\ge1\) field embeddings \(\sigma_1,\ldots,\sigma_t\) into a common extension, repetitions allowed, satisfy \(\prod_{i=1}^t\sigma_i(a)=1\) for every nonzero entry \(a\) of \(A\). For \(K=\mathbb F_{p^h}\) take each of the \(h\) Frobenius powers \(p^j\), \(0\le j<h\), repeated \(p-1\) times. The exponent is \(p^h-1\). Over \(\mathbb C\), identity and conjugation suffice for entries of modulus one. The assumption concerns entries of \(A\), without limiting coefficients of \(L,R\). Work in an algebraic closure of the common extension.

Entrywise multiplication of the \(t\) factorizations gives a factorization \(Z=UV\). At a tuple of middle indices \((i_1,\ldots,i_t)\), use \(\prod_j\sigma_j(L_{x,i_j})\) and \(\prod_j\sigma_j(R_{i_j,y})\). Expansion of the sums proves the identity, and injectivity gives degrees \(a_x^t,c_y^t\) exactly. From (8),
\[
     \sqrt{D_LD_R}\ \ge\ N^{b_3/(4t)} .                                     \tag{13}
\]
For colored volume, color the tuples by their ordered tuple of colors. The degree bounds multiply across colors, so the same conclusion holds for \(\sum_i\sqrt{A_i C_i}\). In particular (13) applies to any support representation of partial match restricted to the disjointness block from [Ye, §10.4](https://arxiv.org/pdf/2612.05835#page=76). The wire count (1) also holds on the restricted block, which has \(2^n\) rows and columns. It gives no superlinear bound measured against the larger side \(3^n\) of the full partial-match instance.

**Wire theorem.** Put \(s_L=\sum_x a_x,\ s_R=\sum_y c_y,\ m=2t+2\). We prove the slightly stronger
\[
 \left(\prod_x a_x\right)^{1/N}\frac{s_R}{N}
       \ \ge\ N^{b_m/(2t)}.                                                \tag{14}
\]
There is a transposed version with \(c_y,s_L\). AM–GM proves (1) from either. The roles of the two sides differ. The outer labels can be restricted to a typical set. The junction labels require a different argument.

1. Fix \(A\) and take \(k\) tensor copies of its circuit. Write \(Q=N^k,\ g=(\prod_x a_x)^{1/N}\). Degrees in the original tensor power are products \(a_{\bf x},c_{\bf y}\) of the corresponding \(k\) degrees, which are positive since the support has no empty row or column. After the entrywise construction they are \(a_{\bf x}^t,c_{\bf y}^t\). Form (7) for \(Z^{\otimes k}\). Its value at height \(1/m\) is \(Q^{E_m}\).
2. Fix \(\epsilon>0\). Keep outer labels with \(a_{\bf x}\le(g2^\epsilon)^k\) on **both** sides. The excluded fraction is \(o(1)\) by Chebyshev applied to the average of \(k\) independent copies of the bounded random variable \(\log a_x\) with \(x\) uniform. The excluded part consists of a matrix on \(o(Q)\) rows plus one on \(o(Q)\) columns. By (2) it costs \(o(Q^{E_m})\). Thus the retained matrix has value at least \((1-o(1))Q^{E_m}\). The two outer layers now have size at most \(Q(g2^\epsilon)^{kt}\) each.
3. Partition the junction labels into bins \(h\le c_{\bf y}<2h\) for powers of two \(h\). There are \(O_A(1+k)\) bins. For a bin with \(l>0\) labels, each of its two inner layers has at most \(l(2h)^t\) wires and \(lh\le s_R^k\). Insert **\(2t-2\) identity layers of width \(l\)** at the junction, absorbing the diagonal into a neighbor. This is a valid \(m\)-layer product for the bin. The inserted layers turn the higher moments into a bound using the first moment, since
   \[
        \big[l(2h)^t\big]^2 l^{2t-2}=(2lh)^{2t}\le(2s_R^k)^{2t}.
   \]
   The restriction to the bin is essential. Identities of the full width \(Q\) would not pay this cost. If \(t=1\) no identities are required.
4. Summing the bin values using (3) gives
   \[
   (1-o(1))Q^{E_m}\le O_A(1+k)
       \big[Q^2 (g2^\epsilon)^{2kt}(2s_R^k)^{2t}\big]^{1/m}.
   \]
   Take \(k\)-th roots and let \(k\) tend to infinity, then let \(\epsilon\) decrease to zero. This gives \(N^{m+b_m}\le N^2 (g s_R)^{2t}\), proving (14).

This is a finite-instance inequality even though the proof amplifies a fixed instance. A direct-wire circuit of size \(S\) gives \(s_L+s_R\le2S\), hence \(S\ge N^{1+b_{2t+2}/(4t)}\). Without direct wires the leading factor is two. For \(t=1\) the exponent is exactly \(E_4\) and (11) gives the stronger leading factor. A field whose size grows with \(N\) need not give a fixed polynomial excess. For an entry 2 over \(\mathbb Q\), the product of its images would be \(2^t\), so the embeddings condition can fail.

## Classical controls and scope

[Lokam's survey, pp. 23–24 and §§3.2–3.3](https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/lokam-book.pdf) separates the totally nonsingular depth-two superconcentrator bound \(\Omega(N\log^2N/\log\log N)\) from the bounded-coefficient arguments of Morgenstern, Chazelle and Pudlák. The [Gál–Hansen–Koucký–Pudlák–Viola code theorem](https://www.cs.utexas.edu/~panni/ecc-ckt.pdf) instead gives \(\Omega(N(\log N/\log\log N)^2)\) for good binary codes at depth two with arbitrary gates, improving the earlier Pudlák–Rödl comparison in that setting. Neither statement gives an unrestricted \(N^{3/2}\) lower bound for Walsh.

For the unnormalized complex Fourier transform \(|\det F|=N^{N/2}\) by orthogonality. With binary gates and coefficients of modulus at most one, adjoining a linear form can at most double the largest absolute determinant of \(N\) available forms by multilinearity, giving Morgenstern's \(N\log N/2\) bound. For depth two, \(\|F\|_*=N^{3/2}\) since all singular values are \(\sqrt N\). If coefficients are bounded by \(B\ge1\), each outer product has nuclear norm at most \(B^2\sqrt{u_i v_i}\), hence the layered cost is at least \(2N^{3/2}/B^2\). This control is specific to the coefficient model. See also [Pudlák's bounded-coefficient result](https://www.sciencedirect.com/science/article/pii/S0020019000000582) and [Ye, Corollary 10.10](https://arxiv.org/pdf/2612.05835#page=77).

**Barrier verdict.** The strict advances in this note concern finite-field support recognition, degree or moment bounds, unrestricted size on the specified ternary family, and leading factors. Neither the price of the disjointness seed on the square nor its unrestricted exact wire exponent has been determined. The \(E_2\) Fourier exponent is still short of the best upper bound. At \(d=\Theta(\log N)\) the factor \(N^{E_d-1}\) tends to one, and the full-path estimates are not uniform there. Charging \(dN\) for an invertible layered circuit just counts \(N\) or more wires at each level. No new logarithmic-depth binary-gate lower bound, Valiant-parameter rigidity, or general Reed–Solomon lower bound is claimed.

## Reproduction

From the directory containing this report run

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B probe_seam42o.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -O -W error -B probe_seam42o.py)
```

The checks use explicit exceptions, integer arithmetic and finite fields. They test identities and bounds on finite instances, including small exact rigidity by enumerating subspaces. The asymptotic deductions above use proofs, without numerical fitting.
