# Track 55 • Proofs and certificate boundaries

The statement [track55_master_capstone](../../../RhoFloor/Frontier/Track55.lean#L13) collects the kernel theorems. This draft distinguishes identities in arbitrary commutative rings, calculations over the rationals, and the representation-theoretic interpretation over the complex numbers. The [independent verifier](verify_track55.py) uses integers and fractions.

## 1. Boolean differences and the prefix bound

Write $F=\mathbb F_2$, $\chi(t)=(-1)^t$, and let $X$ be a finite additive abelian group. All averages are uniform. Set $\Delta_y f(x)=f(x)+f(x+y)$ for $F$-valued $f$. In [Deg](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L41), degree at most $d$ means that $\Delta_{y_1}\cdots\Delta_{y_d}f(x)$ is independent of $x$. Denote its value at zero by $\Phi_d f(y)$. Repeated differences commute, and
$$
\Delta_{u+v}f(x)=\Delta_u f(x)+\Delta_v f(x+u).
$$
Applying the remaining differences and using basepoint independence gives additivity in every argument. For a tensor $T$ set $b(T)=\mathbb E_y\chi(T(y))$.

### 1.1. Three inequalities

For a rational function $g$, write $C_y g(x)$ for the product over the $2^k$ vertices of the cube with steps $y$ and basepoint $x$. Vertices are counted with multiplicity. Put $G_k(g)=\mathbb E_{y,x}C_y g(x)$. Translation invariance followed by Cauchy–Schwarz gives
$$
G_{k+1}(g)=\mathbb E_y\mathbb E_{x,a}C_y g(x)C_y g(x+a)
=\mathbb E_y(\mathbb E_x C_y g(x))^2\ge G_k(g)^2.
$$
At degree at most $d$, $C_y(\chi\circ f)(x)=\chi(\Phi_d f(y))$ for $d$ steps. Thus a sign mean at least $1/2$ implies bias at least $2^{-2^d}$ by iteration. See [gowersSum_step_sq_le](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L126) and [gowersG_eq_tensorBias_of_deg_le](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L129).

For $d\ge1$ suppose $u,v,uv$ have degree at most $d$. Pointwise the signs of $uv,uv+u,uv+v,uv+u+v+1$ sum to two. Some mean is at least $1/2$. The added constant disappears under differentiation. Consequently for some $a,b\in F$,
$$
b(\Phi_d(uv)+a\Phi_d u+b\Phi_d v)\ge 2^{-2^d}.
$$
The constant in the fourth sign is essential. See [rm_product_coset_bias_ge](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L171).

For additive $l$, the sign mean equals $\mathbf1_{l=0}$ by translation by a point with value one when $l\ne0$. This proves [fourierCoeff_sliceBias_nonneg](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L209) and
$\mathbb E\chi(l)\mathbb E\chi(l')\le\mathbb E\chi(l+l')$.
For two multilinear forms $T,U$, fix independent tails $y,z$ and apply this inequality in their first slots. The resulting upper bound for $b(T)b(U)$ is
$$
\mathbb E_{x,y,z}\chi(T(x,y)+U(x,z))
=\mathbb E_x b(T_x)b(U_x)\le\mathbb E_x b(T_x+U_x)=b(T+U).
$$
The last inequality is induction on order, starting with equality for scalar signs. Positive-order biases are nonnegative by averaging the first slot. Finite induction proves [multilin_tensorBias_mul_le_add](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L263). At order at least two on $F^n$, the slice with the first argument zero has bias one and the others are nonnegative. This proves [tensorBias_floor](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L275), $b(T)\ge 2^{-n}$. At order one a nonzero linear functional gives zero.

### 1.2. Elimination at arbitrary depth

In [Gates](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L319), $W_0$ consists of affine functions. A multiplication chooses any $u,v\in W_i$ with $\deg(uv)\le d$ and sets $W_{i+1}=W_i+Fuv$. Thus linear operations cost nothing and no layering is assumed. For $d\ge2$ all starting top tensors vanish. Inductively every $f\in W_i$ has degree at most $d$ and $b(\Phi_d f)\ge 2^{-2^d i}$. Indeed choose $p=uv+au+bv$ as above. The new coset is $p+W_i$, and the sum inequality multiplies the two lower bounds. This is [prefix_bias](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L339).

Suppose $m$ gates yield $f_1,\ldots,f_r$ with $r\ge1$, and $b(\Phi_d(\sum c_j f_j))\le2^{-A}$ for every $c\ne0$, where $A\ge1$ is integral. Set $t=\min(r-1,m)$. The $2^r$ coefficient vectors have at most $2^t$ images modulo the first $m-t$ gates. Explicitly, partition them by membership in the preceding space, translate the complementary part by the final product, and descend in the larger class. Translation cancels in the sum of two representatives. This is backward binary elimination, including redundant gates, as proved by [suffix_collision](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L378). Two distinct coefficient vectors have a nonzero sum whose output belongs to $W_{m-t}$. Comparing bounds gives $A\le 2^d(m-t)$. Positivity forces $t<m$, so $t=r-1$ and
$$
m\ge r+\left\lfloor\frac{A+2^d-1}{2^d}\right\rfloor-1.
$$
See [isDegDProgram_arbitrary_depth_bias_prefix_lb](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L407). No real logarithm or rounding of a numerical estimate enters this argument.

### 1.3. Explicit blocks and a linear excess

The monomial $M_d=\prod_i x_i$ on $F^d$ is the indicator of the all-ones vector. Its order-$d$ difference is the parity of solutions of $Y^\mathsf{T}c=\mathbf1-x$, with rows $y_i$ in $Y$. An invertible matrix gives a unique solution. Otherwise translation by a nonzero kernel vector pairs all solutions. Hence [monomial_det](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L464) identifies the difference with $\det Y$. For $d\ge1$ count independent columns successively to get
$$
\beta_d=1-2\frac{\prod_{j=0}^{d-1}(2^d-2^j)}{2^{d^2}}
=1-\prod_{i=2}^d(1-2^{-i})\le\tfrac12-2^{-d}<\tfrac12.
$$
For the bound start at $d=1$ and multiply the lower bound $1/2+x$ for the product by $1-x/2$, where $x=2^{-d}\le1/2$. The result is at least $1/2+x/2$. See [block_bias](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L521) and [block_bias_bound](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L539).

For disjoint variable blocks the sign expectation factors exactly by [block_product](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L620). For a **multilinear** tensor $T$ and an additive map $e:Y\to X$, pulling every slot back along $e$ can only increase bias; multilinearity is essential (without it, restricting a higher-degree function such as the indicator of $(1,1,0,0)\in F^4$ to its first two coordinates yields the quadratic monomial $M_2$ while dropping the order-two bias from $43/64$ to $1/4$). First restrict one slot using the zero-character criterion, then induct on the remaining slots as in [restrict_bias](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L565). A degree-$\le d$ block that restricts to $M_d$ therefore has bias at most $1/2$. Assuming $d\ge2$, this proves [disjoint_block_floor](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L681) for $k\ge1$ blocks and [code_lifted_floor](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L654) whenever each nonzero output combination isolates such a monomial on at least $A$ blocks and the local combinations have degree at most $d$. An ordinary binary generator matrix works with its minimum distance. One bit per block imposes $r\le k$.

For larger alphabets (again with $d\ge2$) split one block into $d$ groups of $s$ bits. A pattern chooses one bit per group and multiplies them. Restricting to the coordinates of a pattern annihilates every different pattern. Thus a nonzero combination of distinct patterns always restricts to $M_d$. If $k>2^d$ and $s\ge kd$, then $s^d\ge kds$, so repeat $kds$ distinct patterns on $k$ blocks and sum across the blocks, one output per pattern. The floor with $A=k$ exceeds $kds$ by [repeated_gt_inputs](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L743). The first $kds$ patterns in lexicographic order suffice.

For a linear gain, take $d\ge2$, $a>2^d$, $s\ge4d$, $r=N=2ads$, $\ell=4ds\le s^d$. Use $2a$ blocks and choose a binary linear map $G:F^r\to(F^\ell)^{2a}$ by uniform independent images of basis vectors. For $c\ne0$ the image $Gc$ is uniform since varying one active basis image translates it arbitrarily. Define
$$
D(y)=\prod_{i=1}^{2a}(1+2^\ell\mathbf1_{y_i=0}).
$$
Its mean is $2^{2a}$. The expected sum of $D(Gc)$ over $c\ne0$ is at most $2^{r+2a}<2^{\ell a}$, since $ds>1$. Choose a map with sum below this threshold. No nonzero image can have $a$ zero blocks, so at least $a$ blocks are active. This proves [packet_distance](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L822). Use the $\ell$ bits of each block as coefficients of distinct patterns and apply the preceding distance theorem. Exporting the pattern embedding $p$, the packet generator $G$, the distance certificate, and the local degree-$\le d$ bounds for `coded p G`, [linear_excess](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L863) gives
$$
m\ge N+\lceil a/2^d\rceil-1>N.
$$
At fixed $d,s$ the excess is at least $N/(2^{d+1}ds)-1$. The proof is existential. An exhaustive search for the lexicographically first map satisfying the finite tests also specifies a family, without any efficiency guarantee.


## 2. Two rank conventions at degree four

For [sliceRank](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1140) use the least number of linear equations whose common kernel kills the alternating form on all four slots. For [partRank](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1146) use the least number of degree-two times degree-two products giving the top difference. These are the exterior conventions in the quartic statement. Ordinary partition rank of a four-index array is treated separately by [HasPartRank](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L992).

For $k\ge1$ split $4k$ variables into two halves and put $q(x,y)=x^\mathsf T y$ on each half. Its polar form has invertible matrix $J$ swapping the two $k$-tuples. Given fewer than $k$ linear equations, the kernel restricted to each half has dimension $t>k$. A basis matrix $B$ for this space cannot have $B^\mathsf T JB=0$ since the ranks of $B^\mathsf T$ and $JB$ would imply $2t\le2k$. Choose a pair with polar value one in each kernel. On these four vectors the fourth difference of $q_L q_R$ is the product of the two polar values by [separated_deriv](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1129). Zero products cannot represent this nonzero form and one product does. This proves [quartic_product_sliceRank_blowup](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1161). The gate count here concerns multiplication of two available quadratics.

For $e_4(x)=\binom{|\operatorname{supp}x|}{4}\bmod2$, the fourth difference on coordinate vectors is one exactly for four different indices. Repeated steps cancel in pairs. For distinct steps only the full subset of the four contributes. See [elementary_entries](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L906). With $\delta_{ij}$ the equality indicator, [mobius_ten_term](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L973) states
$$
\mathbf1_{\mathrm{distinct}}=1+\sum_{i<j}\delta_{ij}
+\delta_{12}\delta_{34}+\delta_{13}\delta_{24}+\delta_{14}\delta_{23}.
$$
For multiplicity patterns $1111,211,22,31,4$ the integer term counts are $1,2,4,4,10$. Group the constant with $\delta_{23},\delta_{24},\delta_{34}$, then group $\delta_{13},\delta_{14}$, then take $\delta_{12}$. Each group omits a slot. Append a zero slice and the three pair products to obtain [mobius_phi4_e4_partRank_le_seven](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L995) for every $n$, including $n<4$. The theorem is on coordinate entries, which specify the multilinear tensor.


## 3. Highest-weight polynomials

### 3.1. Integral evaluation

For a partition $\lambda$ of $e$, divide the slots consecutively into columns of its Young diagram. For each height $h$, take the determinant of the first $h$ coordinates of the corresponding vectors. Write $[v]_\lambda$ for the product. Expanding the determinants gives signed words $(a,\epsilon_a)$, where $a$ assigns one coordinate to every slot. For permutations $p,q$ of the slots, use
$$
H_{p,q}(T)=\sum_{a,b,c}\epsilon_a\epsilon_b\epsilon_c
       \prod_{i=0}^{e-1}T_{a_i,b_{p(i)},c_{q(i)}}.
$$
The three word lists use $\lambda,\mu,\nu$, respectively. In [hwvEval](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L25) the innermost sum is a bracket. Distributing the product over $T=\sum_{j=1}^r u_j\otimes v_j\otimes w_j$ and reindexing gives [hwv_pure](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L54),
$$
H_{p,q}(T)=\sum_{z:[e]\to[r]}
 [u\circ z]_\lambda [v\circ z\circ p^{-1}]_\mu
 [w\circ z\circ q^{-1}]_\nu .
$$
The evaluator commutes with ring maps by [hwv_map](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L594). For a lower triangular $g$ the leading $h$ coordinates transform by its leading block, so each determinant scales by $\prod_{i<h}g_{ii}$. The bracket scales by $\prod_i g_{ii}^{\lambda_i}$. The explicit lists are certified by [weights_5](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L261), [weights_67](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L269) and [perm_cov](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L256). Applying the three laws in the displayed sum gives [hwvEval_gl3_equivariant](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L73). Every tensor has a pure presentation by expanding in the coordinate basis. This is the highest-weight convention on polynomial functions evaluated on transformed tensors. The scalar law is for triangular changes, while the evaluation matrices below range over arbitrary invertible changes.

Use zero-based slots. The tables give the permutations as strings of successive images and the partitions as tuples. The easy tensor in each case is $\sum_{i=0}^{r-1} e_i^{\otimes3}$.

| Case | $r,e$ | $(\lambda,\mu,\nu)$ | $(p,q)$ in column order |
| --- | --- | --- | --- |
| G1 | $3,5$ | $((3,1,1),(3,1,1),(2,2,1))$ | $(41023,13240),(13024,13420)$ |
| G2 | $4,6$ | $((3,2,1),(3,1,1,1),(3,1,1,1))$ | $(524103,231045),(512043,314520)$ |
| G3 | $4,7$ | three copies of $(3,2,1,1)$ | $(0542613,2345601),(4216053,1435026),(1546023,2064351),(6501234,5061243)$ |

### 3.2. Two universal vanishing identities

Write $[abc]_u$ for the leading three-coordinate determinant on vectors with labels $a,b,c$ and $u_a$ in a singleton position for its first coordinate. Use analogous notation for other heights and factors.

**G1.** In the two sums order the labels as $(a,b,c,x,y)$ and $(c,a,b,x,y)$. The $u$ determinant forces $a,b,c$ distinct. The $v$ determinants force $x=a$, and the $w$ determinants then force $y=b$. After deleting common singleton factors, the surviving products are
$$
[abc]_u[cba]_v[bac]_w[ba]_w,\qquad
[cab]_u[bca]_v[bca]_w[ab]_w.
$$
The signs are opposite. Every term is paired integrally, proving [gct_gap_G1_3x3x3_e5_exact_Z_vanish](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L377).

**G2.** Use $(x,c,y,d,a,b)$ and $(x,c,b,a,y,d)$. Both $v$ determinants force $a,b,c,d$ distinct. Both $w$ determinants leave $(x,y)=(a,b)$ or $(b,a)$. Define
$$
P=[acb]_u[adcb]_v v_b v_a [dbac]_w w_a w_b .
$$
The first sum gives $2P[da]_u u_b$ since interchanging $x,y$ reverses two determinants. The second gives $P[ab]_u u_d$, its other term having a repeated $u$ label. This is [reduce6](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L426). Swapping $a,b$ changes the sign of $P$. Adding the swapped contribution gives
$$
2P\big([da]_u u_b-[db]_u u_a+[ab]_u u_d\big)=0.
$$
The parenthesis is a determinant with a repeated row by [cramer](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L440). Fixed points of the swap already vanish. Summing this involution proves [gct_gap_G2_mm2_e6_cramer_vanish](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L455). The proof uses no division by two. Both cancellations hold in every commutative ring and zero summands pad shorter presentations.

### 3.3. Exact witnesses and border rank

The eleven triples in [edges3](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L484) give the support of the first hard tensor, each with coefficient one. For the other two cases [edges4](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L486) lists exactly $(2i+j,2j+k,2i+k)$ for $i,j,k\in\{0,1\}$. Use the indicated integer changes, each having three nonzero determinants, hence invertible over $\mathbb Q$. In order, the matrices of evaluations are
$$
\begin{array}{c|c|c}
 &\text{changes}&\text{hard evaluations}\\\hline
G1&g_{30},g_{31}&\begin{pmatrix}-24&-104\\0&-24\end{pmatrix}\\[3pt]
G2&g_{40},g_{42}&\begin{pmatrix}0&16\\4&0\end{pmatrix}\\[3pt]
G3&g_{40},g_{42},g_{43},g_{44}&
\begin{pmatrix}480&-400&24&40\\-128&60&0&20\\40&0&0&-40\\320&288&0&-224\end{pmatrix}
\end{array}
$$
Their determinants are $576,-64,-35389440$. The easy evaluations of the first two pairs are $(-16,16)$ at [g32](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L517) and $(-6,6)$ at [g45](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L574). The second polynomial of G3 gives $-4$ at [g40](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L530) on the unit tensor by [G3_occurs](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L923). The kernel checks the integer changes, transformed coordinates, and signed evaluations. The definition [evalRank](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L684) takes the rational dimension of the span of all evaluation rows for the displayed family over all nonsingular integer changes. A nonsingular square submatrix supplies the full lower bound. The universal cancellations bound the two easy pair ranks by one. See [gap_G1](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L735), [gap_G2](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L755) and [gct_gap_G3_mm2_e7_det4_nonzero](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L895).

Define rational border rank by [BorderTensor](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L237) and [borderTensorRank](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L239). A tensor belongs to the rank-$r$ closure when every rational polynomial vanishing on all sums of $r$ simple tensors vanishes there. The polynomial [obstruction](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L655) is the sum of the two degree-six polynomials after the fixed change $g_{40}$. Change of basis preserves a presentation with four terms, and the sum is zero on these by G2. The first hard evaluation row gives $16$. Functorial evaluation in the polynomial ring therefore gives [borderTensorRank_mm2_ge_five](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L664). The universal identity also works over $\mathbb C$.

### 3.4. From evaluation ranks to multiplicities

This subsection uses characteristic-zero Schur–Weyl theory and finite character arithmetic outside Lean. It explains exactly how the kernel's lower bounds give the full multiplicities. All integer minors remain nonzero over $\mathbb C$. A linear dependence of the corresponding restricted highest-weight functions would give a column dependence at every evaluation point. Thus each minor bounds the dimension of the appropriate highest-weight space from below. The same functions restrict to the orbit and its closure with identical linear relations by density.

For the upper bounds, the simultaneous symmetric-group invariants in the three $e$-fold tensor powers give the ambient multiplicity
$$
k(\lambda,\mu,\nu)=\sum_{\rho\vdash e}\frac{\chi_\lambda(\rho)\chi_\mu(\rho)\chi_\nu(\rho)}{z_\rho},
\qquad z_\rho=\prod_i i^{m_i(\rho)}m_i(\rho)! .
$$
Restriction to a closed invariant subvariety cannot increase it by complete reducibility. A second upper bound follows by evaluating an equivariant copy at the base point. This gives an invariant functional under any stabilizing subgroup. If it is zero then equivariance forces all values on the orbit to be zero, so evaluation is injective on the multiplicity space. Dualizing does not change invariant dimensions here.

For the unit tensor use matching permutations in the three factors and diagonal changes with pointwise product one. The torus projection keeps just equal weight vectors across factors. For a permutation of cycle type $\rho\vdash r$ write $X_j$ for the product of diagonal variables around cycle $j$. On one factor the complete symmetric functions have generating series $\prod_j(1-X_j t^{\rho_j})^{-1}$ by taking the reciprocal characteristic polynomial $\det(I-tD\sigma)^{-1}$. Let $c_{\lambda,\rho}(b)$ be the coefficient of $X^b$ in the Jacobi–Trudi determinant $\det(h_{\lambda_i-i+j})$, with negative subscripts zero. Only weights fixed by the permutation contribute to its trace, and those are constant on each cycle. Equal exponents across all three factors therefore give the torus projection exactly. Averaging over matching permutations yields
$$
M_r=\sum_{\rho\vdash r}\frac1{z_\rho}\sum_b
c_{\lambda,\rho}(b)c_{\mu,\rho}(b)c_{\nu,\rho}(b).
$$

For matrix multiplication take the three changes of basis on the two-dimensional index spaces. On the three tensor factors these act by paired standard and dual representations, with the dual convention on the output chosen to preserve the displayed tensor. Decomposing a Schur functor of a tensor product gives coefficients $k$ by Schur–Weyl duality. At each internal index Schur's lemma matches the two partitions and contributes one. Thus the invariant bound is
$$
O=\sum_{\substack{x,y,z\vdash e\\ \ell(x),\ell(y),\ell(z)\le2}}
 k(\lambda,x,y)k(\mu,y,z)k(\nu,z,x).
$$
Only a stabilizing subgroup is needed. The verifier computes each character by extracting $x^{\lambda+\delta}$ from $\prod_{i<j}(x_i-x_j)\prod_j(\sum_i x_i^{\rho_j})$, where $\delta_i=\ell(\lambda)-i$ in one-based indexing. This is the alternant form of the Frobenius formula. It computes $M_r$ independently by the complete-function determinant above.

| Case | $M_r$ | $k$ | $O$ | Easy and hard multiplicities |
| --- | ---: | ---: | ---: | --- |
| G1 | 1 | 2 | — | $1<2$ |
| G2 | 1 | 2 | 2 | $1<2$ |
| G3 | 1 | 8 | 4 | $1<4$ |

The minor lower bounds and these upper bounds coincide. In all three cases the easy multiplicity is positive, so occurrence alone cannot separate the two varieties at the selected weight. As a control the triple $((3,1,1),(2,1,1,1),(2,1,1,1))$ at $r=4,e=5$ gives $(M_r,k,O)=(0,1,1)$.


## 4. Row length and determinant pencils

For a column of length $r$, map each position to a slot of $[e]\times[d]$. Over a characteristic-zero domain let $f$ on $S_r$ be unchanged under left multiplication by a swap of positions in the same block. If $r>e$ there is such a swap of two different positions. Reindex the signed sum by it. The sum equals its negative and hence is zero. This is [row_length_pigeonhole](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L796). In the usual Young symmetrizer description of $\operatorname{Sym}^e(\operatorname{Sym}^d V)$, the inner block symmetries give this hypothesis for each first-column alternation on a block-symmetric tensor. A nonzero constituent needs a nonzero such alternation after slot labeling, so $\ell(\lambda)\le e$. The Lean statement is the alternation lemma. The identification with Schur functors uses the usual characteristic-zero interpretation.

Consider $D(x)=\sum_{j=1}^m x_j D_j$ for $s\times s$ matrices. Varying the $(i,k)$ entry of $D_j$ differentiates $\det D(x)$ to
$$
x_j(-1)^{i+k}\det D(x)_{\widehat i,\widehat k}
$$
by expansion in row $i$. Evaluating selected derivatives at selected integer points gives [jacSample](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L931). The explicit pencils, points, directions and scaled inverses are in the same module. For clarity, the following table gives each certificate $JB=bI$.

| $s,m$ | Size $\binom{s+m-1}{s}$ | $b$ | Certificate |
| --- | ---: | ---: | --- |
| $3,2$ | 4 | 54 | [cert32](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L966) |
| $3,3$ | 10 | 648 | [cert33](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1005) |
| $3,4$ | 20 | 93744 | [cert34](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1066) |
| $4,2$ | 5 | 768 | [cert42](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1095) |
| $4,3$ | 15 | 6690816 | [cert43](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1147) |

Taking determinants and extending scalars proves [jacobian_full_rank](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1154). Evaluation cannot increase the span dimension of the derivative polynomials. Since the sizes equal the dimensions of the spaces of forms, these differentials are surjective. Over $\mathbb C$, restriction to the selected parameter directions and the inverse function theorem imply a Euclidean open image locally, hence Zariski density. This last dominance deduction is mathematical. The verifier also differentiates the Leibniz expansion directly in coefficient coordinates.

## 5. The determinant and permanent cubics

### 5.1. A ring identity and a skew rank lemma

Over a commutative ring and for $s\ge3$ define
$$
D(A,B)=AB+BA-\operatorname{tr}(A)B-\operatorname{tr}(B)A+
(\operatorname{tr}(A)\operatorname{tr}(B)-\operatorname{tr}(AB))I .
$$
Set $C=[A,B]$, $U=(s-2)C$, $P_A=\operatorname{tr}(A)C-AC-CA$ and define $P_B$ analogously. Cyclicity gives $\operatorname{tr} C=\operatorname{tr}(AC)=\operatorname{tr}(BC)=0$, so the partners have trace zero. Substitution gives $D(I,P_A)=D(A,U)$ and $D(I,P_B)=D(B,U)$. The scalar trace terms in $D(A,P_B)-D(B,P_A)$ vanish since $\operatorname{tr}(AP_B)=\operatorname{tr}(BP_A)$. The remaining terms cancel by $ABC+CBA=BAC+CAB$, which says $[A,B]C=C[A,B]$. This proves [adj3_commutator_kernel_universal](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L63) including rings where $s-2$ is zero.

Over a characteristic-zero field let $M^\mathsf T=-M$ have rank $r$. Choose $D$ whose $r$ columns map under $M$ to a basis of its image. There is an $L$ with $MDL=M$, and transposing gives $L^\mathsf T D^\mathsf T M=M$. Thus $B=D^\mathsf T MD$ has rank $r$ since $L^\mathsf T BL=M$. Its nonzero determinant equals $(-1)^r\det B$, which proves [skewSymm_rank_even](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L99).

### 5.2. Two kernel vectors and specialization

On $3\times3$ matrices define $\mathcal D(A,B,C)=\operatorname{tr}(D(A,B)C)$. The inclusion-exclusion identity [polar_det](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L353) identifies it with the third polarization of determinant. In particular simultaneous left multiplication by $S$ scales it by $\det S$. For a basis $E$ and a triple $V$ put $H_t(i,j)=\mathcal D(V_t,E_i,E_j)$. The $27$-square matrix [makeK](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L373) has block rows $(0,H_2,-H_1),(-H_2,0,H_0),(H_1,-H_0,0)$. It is skew. A triple $U$ in basis coordinates lies in its kernel if
$\mathcal D(V_i,U_j,Y)=\mathcal D(V_j,U_i,Y)$ for all $i,j,Y$.

Write $V=S(I,A,B)$ with $S$ invertible and $[A,B]\ne0$. Symmetry supplies $U=V$. The ring identity at $s=3$ and left multiplication by $S$ supply $U'=S(C,P_A,P_B)$. The first components are independent, since $\alpha I+\beta C=0$ implies $3\alpha=0$ by trace and then $\beta=0$. Rank is at most $25$ and hence at most $24$ by parity. See [det_generic](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L454).

For $S=V_0$ take the polynomial
$$
q(V)=\det S\cdot[\operatorname{adj}(S)V_1,\operatorname{adj}(S)V_2]_{00}.
$$
It is nonzero at $(I,E_{01},E_{10})$. On $q\ne0$ the preceding hypotheses hold for $A=S^{-1}V_1$, $B=S^{-1}V_2$. A polynomial $p$ vanishing there satisfies $pq=0$ on every rational triple. Infinitude and the integral domain property imply $p=0$. To transport rank, if a specialization had rank $r>24$, take its compression $D^\mathsf T MD$ from the skew rank argument. The compressed determinant is polynomial in the entries, vanishes wherever rank is at most $24$ and is nonzero at the specialization. This contradiction proves [symK1_det3_rank_le_24](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L593) for every triple and frame.

The coordinates [HCubic](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L623) record the polarized values at all rational $V$ and two basis elements. A change $A\in GL_9(\mathbb Q)$ replaces the triple by $AV$ and the frame by $AE$. Definition [orbitClosureDet3](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L700) uses all rational polynomials in these coordinates vanishing on the orbit. Symmetry is a linear equation there. The compressed determinant argument now gives [orbitClosure_rank](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L704). For the permanent, the polar value at two matrix units is zero for repeated rows or columns, and otherwise is the remaining entry of $V$, since exactly one permutation matches. The triple [P_wit](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L617) has eleven nonzero entries. Deleting the first row and column of the resulting skew matrix gives a $26$-square integer matrix $J$ with $J\,B=2I$ by [perm_inverse](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L660). Thus $J$ is invertible over $\mathbb Q$ and parity forces full matrix rank exactly $26$ by [symK1_perm3_witness_rank_26](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L687). This proves [perm3_notin_orbitClosure_det3](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L724).

The separating polynomial uses finitely many polar coordinates, each linear in the coefficients of the cubic. Its pullback to change-of-basis matrices is polynomial. Vanishing on rational invertible matrices implies polynomial vanishing by multiplying by the determinant and using infinitude as above. It therefore also separates the complex orbit closure. The kernel conclusion uses the rational definition.

## 6. The second Koszul map

For a projection $P$ to five coordinates, the $(c,b)$ block of [K2](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L193) is exterior multiplication by $\sum_i P_{\cdot i}T_{ibc}$ from $\bigwedge^2 F^5$ to $\bigwedge^3 F^5$, with the pairs and triples in lexicographic order. Here $F$ can be any field. For a nonzero vector $v$, the map $x\mapsto v\wedge x$ has kernel of dimension at most one by looking at a nonzero coordinate of $v$. Its image lies in the kernel of $v\wedge -$ on pairs. That map consequently has rank at most $10-4=6$, and the bound holds at zero as well. On a simple tensor the other two factors give an outer product, proving [rank_K2_rank1_le_6](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L200). Linearity and rank subadditivity give $6r$ on a sum of $r$ terms.

For matrix multiplication of size three and the sixteen-entry projection [P5](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L216), matching the carried index gives [mm3_decompose](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L225),
$$
K_2(T_{\mathrm{MM}_3},P_5)=J_{30}\otimes I_3 .
$$
The $30$-square matrix has $(i,j)$ blocks given by exterior multiplication by the $(i,j)$ column of $P_5$, up to the displayed ordering of indices. Its integer certificate [core_inverse](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L300) is $J_{30}B=2I$. Thus the $90$-square determinant is nonzero over the rationals. This determinant is polynomial in the original tensor entries, vanishes on sums of at most fourteen terms since $84<90$, and excludes the corresponding closures. This proves [koszul_K2_mm3_rank_90_lb_15](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L332).

## 7. Homogeneous chains and the last gate

Put $g_1=hz_1-x_1x_2$, $g_2=hz_2-z_1x_3$, $g_3=hz_3-z_2x_4$. Expanding gives [deep_chain](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L73),
$$
h^3z_3-x_1x_2x_3x_4=h^2g_3+hx_4g_2+x_3x_4g_1 .
$$
This proves literal membership for this chain. Counting two affine inputs at each gate and one affine output gives $2\sum_{i=0}^{s-1}(n+i+1)+(n+s+1)=(2s+1)n+(s+1)^2$. Thus [parameter_count](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L78) yields $102>64$ and $184<256$ for $(6,5),(8,7)$ respectively. The first comparison alone says nothing about surjectivity of the circuit parameterization.

For a finite domain let $W$ be a binary wire space containing one. Write $WW$ for the span of all products. For $z\in W$ let
$$
A_z=\{a\in W:(f+z)a\in W+Ff\},\qquad
\operatorname{Abs}_f(W)=\max_{z\in W}(\dim A_z-1).
$$
The spaces contain the constants. The formal definition [absF](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L744) takes the base-two integer logarithm of the cardinality, with natural subtraction. Suppose $u,v\in W$ and $f\in(W+Fuv)\setminus W$. Then $z=f+uv\in W$, $uv\notin W$ and $f=z\cdot1+uv\in WW$. The three functions $1,u,v$ are independent. Indeed multiplying a relation by $u$ forces the coefficient of $v$ to vanish since $u^2=u$ and $uv\notin W$. Multiplying by $v$ then eliminates the coefficient of $u$. All three are absorbed for this $z$ by idempotence. This proves [last_gate](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L764). In [minimal_mcCircuit_absF_ge_two](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L821) the prefix is produced by $m$ gates and the minimality hypothesis excludes $f$ from every such prefix. The direct argument only requires $f\notin W$ and applies at any depth.

For a concrete inflated space let $x,y\in F^3$ and take $W$ to be all $b(x)+l(y)$ with $l$ linear. This adds the three quadratic and one cubic monomials on the first three inputs to the affine space. Let $f(x,y)$ indicate $x\ne0$ and $y\in\{0,x\}$ as in [killTarget](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L847). For any $g\in WW$ the sum of its values at $y=0,b,c,b+c$ is independent of $x$, by expanding a product. For $g=fh$ it must then be zero, by the fiber $x=0$. For each $x\ne0$ choose $b,c$ independent modulo the line of $x$. The sum forces $h(x,0)=0$. Next use $b\notin\{0,x\}$ and $c=x$ to force $h(x,x)=0$. In particular $f\notin WW$.

If $a\in A_z$, then $(f+z)a+cf\in W$ for some bit $c$, whence $f(a+c)\in WW$. The preceding argument gives $a(x,0)=a(x,x)=c$ for every nonzero $x$. This kills the linear part in $y$ and leaves just two free values according as $x=0$ or $x\ne0$. At shift zero all four choices work. Thus [B3_inflation_kill](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L924) gives exact absorption one. The Python checks independently enumerate the shifts modulo constants for this witness and the two original six-bit targets in the frozen probe.

## 8. Scope

**WL55-A1 remains open.** The degree restriction and the use of many outputs in Section 1 are material. The final-gate test gives a necessary condition only. **WL55-A2 remains open.** The finite-dimensional orbit and tensor separations give no scalable boundary multiplicity obstruction for padded permanent against determinant.
