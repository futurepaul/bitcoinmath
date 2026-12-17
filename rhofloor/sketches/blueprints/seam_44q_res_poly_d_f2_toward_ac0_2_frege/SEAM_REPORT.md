# Seam 44Q · Polynomial clauses, sparse edits and the semantic cutoff

Stage 1 research draft, 17 December 2026. No formalization or priority claim. The new arguments below, particularly the uniform perturbation estimate in §4, merit independent review. The finite checks are separate from the proofs.

## 1. Results and prior work

Orient a loopless graph with \(b\) vertices and \(m\) edges. Put three bits \(x_{e,j}\), \(j\in\mathbb Z/3\), on each edge. Require exactly one by an OR and pairwise exclusions. At each vertex forbid every incident tuple whose signed sum (out minus in) differs from its charge \(\beta_v\). Use the clause of negated selected indicators. Take \(\sum_v\beta_v\ne0\), so summing the demands proves inconsistency. For bounded degree this gives \(n=3m=\Theta(b)\) bits on connected graphs, linear size and constant width. All expansion constants and graph degree bounds below are fixed.

**Theorem A (unrestricted DAGs).** On every connected bounded-degree edge expander, including the explicit cubic family in §7, allow arbitrary disjunctions of degree-\(\le d\) equations over \(\mathbb F_2\), \(d\ge1\). Allow \(g\) acyclic definition bits, each an unbounded OR of degree-\(\le d\) tests of input and earlier bits. Let \(S\) count lines including used axioms. For the syntactic rules of Pang and even the certified binary rules of §2 there are constants \(c>0,C>1\) such that, for all sufficiently large \(n\),
\[
 d(1+g+\ln S)\ \ge\
 c\max\{n/C^d,\ n^{1/3}/(\ln n)^4\}.                         \tag{1}
\]
For the certified version use PC certification degree at most \(2d\). In fact \(S\) can be replaced by the number of distinct spans of the lists of truth tests, including the zero span if used. Neither the number of tests, their monomial counts, inference depth, nor reuse is charged. For each fixed \(d\) the bound is exponential even with a sufficiently small linear budget of definitions. For \(d\le n^\epsilon,\ 0<\epsilon<1/3\), it gives \(\exp(\Omega(n^{1/3-\epsilon}/\ln^4 n))\) lines even with \(g\) up to a sufficiently small constant times the exponent. The width of the cubic input stays three.

**Theorem B (semantic threshold).** Fix \(B\ge3\). On \(B\)-regular edge expanders of edge connectivity \(B\), binary semantic inference on all Boolean assignments has the following exact transition in integer degree.
* If \(1\le d<B/2\), even XORs of products of degree-\(\le d\) bits as line falsities require \(\exp(\Omega_B(n))\) distinct product functions, allowing \(g\le c_B n\) definitions as above. On polynomial clauses this counts distinct lines. The bound even counts product functions only on valid trits with the definition bits still free.
* At \(d=\lceil B/2\rceil\) polynomial clauses alone have \(O_B(n)\)-line semantic refutations with no definitions. In particular **semantic quadratic resolution is easy on cubic mod-3 Tseitin**. Degree two is exponentially hard on the width-five family. More generally every width-\(w\) unsatisfiable CNF has linear-in-clause-count semantic refutations for \(d\ge w\).

**Theorem C (syntactic modular Frege).** On the same expanders as A, in the calculus of [Xiao, §2.2](https://arxiv.org/pdf/2612.22450v1) at \(p=2\), let \(M\) count distinct OR subformulas, including the empty one, and let \(h\) count only OR gates on a longest formula path. Use De Morgan for AND. Then
\[
             [C_0\ln(2M+2)]^h \ \ge\ c_0 n^{1/3}/(\ln n)^4 .     \tag{2}
\]
In particular this gives a stretched exponential at every fixed positive depth. Exact sharing of subformulas costs nothing extra. This result concerns the specified syntactic rules. The binary semantic version on CNFs collapses, as explained in §8.

### Literature comparison

* [The 2025 bounded-depth work](https://arxiv.org/abs/2507.23008) concerns nearly quadratic inference depth. [Braun, v2, Thm 1.1](https://arxiv.org/pdf/2609.23015v2) obtains unrestricted parity DAG size \(>\exp(N/(32768\ell^2))\) on bit PHP with \(N=2^\ell,\ell\ge32,N+1\) pigeons. The common kernel is a key precursor.
* [Pang, v2, Thms 1.1 and 7.2](https://arxiv.org/pdf/2610.00837v2) already gives, at \(p=2\), \(\ln S\ge D(D/(16n))^d/(128d)\) if PC cannot refute through \(D\ge\max(32d,8w)\) for width \(w\). This covers constant degree and a logarithmic range on wrong-characteristic expanders and random CNFs. We take no credit for that range without definitions. The first term of (1) gives a direct operator proof with extensions. The second term avoids exponential deterioration in \(d\).
* [Alekseev, Gryaznov, Itsykson, Pitassi, Robere and Tzameret, TR26-316](https://eccc.weizmann.ac.il/report/2026/316/), Thm 2.4 and §§6–8, compare semantic sum-of-products systems, including logarithmic-width random inputs and unrestricted bottom fan-in **total size** on weak unary PHP and lifted CNFs. The high-rank approximation approach here is related. B locates both sides of a degree threshold on graph CNFs. The [parallel syntactic work with Shekhovtsov](https://cs.mcgill.ca/~robere/papers/progress-on-ac02-frege-lower-bounds.html) uses majority substitution and reaches a depth-3.5 fragment, with a [reported](https://www.doc.ic.ac.uk/~itzamere/Pub.html) \((\log n)^{3/2}\) polynomial degree range. These comparisons use the authors' summaries and TR26-316 §1, without importing a lower bound.
* [Xiao, v1, Thm 1.1, Lemmas 3.3–3.5, 4.1–4.2, §5](https://arxiv.org/pdf/2612.22450v1) is particularly important. That paper already states a syntactic modular Frege bound with exponent \(1/(200h)\) in the variable count for ordinary depth \(h\), on a complete graph with centers stretched into paths. Its local evaluation, minimum-growth argument, rank halving and equivariant potentials are used below with proofs. Even a direct application of its local evaluation to polynomial clauses would reach a small power of \(n\). The additional step here is a different stability argument on **all vertices of a routed graph**, giving radius \(\Omega(b^{1/3}/\ln^4 b)\). It uses a covariant Gaussian tensor, a restricted resolvent estimate and concentration conditional on the unchanged coordinates. Neither a worst-case operator norm bound on edited rows nor independence between the old and new matrices is assumed.
* The read-only Seam 43Q report, §§2–6, motivates the definition choice and Fourier packing. Its parallel-hyperplane argument fails for higher degree. For instance \(xy=1\) and \(xy=0\) split the square into sets of sizes one and three. The latter cannot be an affine sheet. The two replacements below are local operator rank for certified inferences and a trit evaluation rank with a higher-order packing estimate for semantic inferences.

## 2. Local evaluation, rank and inference

A clause \(L\) lists truth bits \(u_i\) and asserts some \(u_i=1\). Write \(u_i=1+H_i\) for an equation \(H_i=0\). The empty clause is false. Everything polynomial in this section is multilinearized on Boolean bits over \(\mathbb F_2\), with scalars extended to \(\mathbb F_4=\mathbb F_2[\omega]/(\omega^2+\omega+1)\) for operators. Equal functions have equal multilinear representatives by triangular evaluation on subsets.

In a certified step from \(A,B\) to \(L\), require for each truth bit \(a\) of \(A\) and \(b'\) of \(B\) a PC derivation of \(ab'=0\) from \(u_i=0\) for \(L\), of degree at most \(2d\). Unary steps use just \(a\), and logical axioms use 1. Use linear combinations and multiplication by a variable through the degree bound, with Boolean axioms. Require the degree bound before reducing each multiplication. For every displayed multiplier below, apply its monomials one variable at a time and sum. Ordinary unreduced PC certificates also work by multilinearization. This condition is sound by evaluating at a falsifier of \(L\). Syntactic weakening, contraction, permutation and false-constant deletion qualify. For the combination rule replacing pivots \(H,J\) by \(\alpha H+\beta J\), the product \((1+H)(1+J)\) equals itself times \(1+\alpha H+\beta J\) on the cube. For degree accounting write it as a multiple of the new truth bit by \(1+J\) if \((\alpha,\beta)=(1,0)\), by \(1+H\) for \((0,1)\), and by \(1+H\) for \((1,1)\) since \((1+H)H=0\). For \((0,0)\) multiply 1 by the product. Context products use one context factor. Replacing \(H\) by \(HG\) uses \((1+H)(1+HG)=1+H\). Logical axioms \(0=0\) and \(x=0\vee x=1\) qualify. Thus all of Pang's rules are included. A definition \(y=\bigvee_j u_j\) supplies the clauses \(\neg y\vee\bigvee_j u_j\) and \(y\vee\neg u_j\) for every \(j\). Other fresh bits may be specialized to zero.

### The linear algebra

Suppose a nonzero space \(U\subset V\) and operators \(T_i\) on a finite-dimensional \(V\) obey Boolean evaluation through \(D\) on \(U\). This means words of length \(\le D\) applied to \(U\) depend only on the set of variables occurring. Input falsity products annihilate \(U\). One may thus commute, reduce, and use Boolean identities within a displayed degree budget. A zero at a vector in \(U\) stays zero after applying any operator on the left. Reordering the result needs the degree budget anew.

Let \(\mathcal M_a\) be all words through length \(a\), including identity, and write \(\mathcal M_a Y\) for their collective span on \(Y\). Assume \(\dim\mathcal M_a U\le R\dim U\). Minimize \(\rho=\dim\mathcal M_a W/\dim W\) over nonzero \(W\subset U\), and put \(Z=\mathcal M_a W\). Then \(\rho\le R\). For a stack \(F\) of polynomial operators of degrees \(\le D-a\),
\[
        \operatorname{rank}(F|_Z)\le\rho\operatorname{rank}(F|_W).
\]
Indeed \(\mathcal M_a\ker(F|_W)\subseteq\ker(F|_Z)\) by commutation, and minimality gives the required kernel dimension. Boolean evaluation holds through \(D-a\) on \(Z\).

For an arbitrary list \(u_i\) of Boolean polynomials of degree \(\le a\), form an approximate falsity product \(P\), initially 1. After \(t\) factors \(1+Q\), with \(Q\) a binary linear combination of the \(u_i\), one can achieve
\[
    \operatorname{rank}((Pu_i)_i|_Z)\le (1-1/(2R))^t\dim Z,
    \qquad 1+P=\sum_i V_i u_i,\quad \deg V_i\le(t-1)a,          \tag{3}
\]
provided \((t+5)a\le D\). The identity follows by telescoping. For one iteration let \(F=(Pu_i)_i\) and \(Y=FW\). Acting componentwise on \(Y\), the \(u_i\) commute, square to themselves and have zero common kernel since \(u_i\) fixes the \(i\)-th component of each vector there. No invariance of \(Y\) is required. Put \(Y_j=Y\cap\bigcap_{i<j}\ker u_i\). Choose coefficients backwards. The chosen tail \(Q_0\) and \(Q_0+u_j\) agree on \(Y_{j+1}\), with image killed by \(u_j\). After applying \(u_j\) on \(Y_j\) the two maps differ by \(u_j\), of rank \(\dim Y_j-\dim Y_{j+1}\). One choice thus gains at least half this difference beyond the common image rank. Summing gives \(\operatorname{rank}(Q|_Y)\ge\dim Y/2\). The new kernel on \(Z\) contains the old one and \(QW\), since \(Q(1+Q)=0\). Modulo the old kernel this gains \(\dim FQW=\dim QY\ge\operatorname{rank}(F|_Z)/(2R)\). All uses of commutation fit the stated bound. This proves (3), the operator form of Razborov–Smolensky approximation.

### All slices at once

Take \(a=d\). For each distinct span of truth tests and **every** specialization of the \(g\) definition bits, apply (3) using a basis of the specialized span selected from the list. The error kernel then works for the entire span and the telescoping identity rewrites in any generating list with the same coefficient bound. Choose
\[
 t=\lceil 2R\ln(2^{g+1}S)\rceil .
\]
If \((2t+g+8)d\le D\), the sum of the error ranks is at most \(\dim Z/2\). Choose a common nonzero vector in \(Z\). Fix definitions in order. When some \(u_j\) acts nontrivially on the current vector, apply it and set \(y=1\). Otherwise set \(y=0\) and leave the vector unchanged. The final vector \(\xi\ne0\) is obtained by at most \(g\) factors of degree \(d\). In the chosen slice all errors still vanish at \(\xi\) by commutation. Each definition clause has a truth bit acting as identity there, by idempotence in the first case and the zero tests in the second. All subsequent computations at \(\xi\) have budget \(D-d-gd\).

Inductively \(P_L\xi=0\) on every line. A definition follows from its identity bit. On an input, \(P_L\) times the exact falsity equals \(P_L\) at \(\xi\) by removing the literal factors one at a time, using \(P_Lu_i\xi=0\). The input annihilation holds also after all appended factors by commutation. For this input step, one can take the fixed width at most \(D/10\) for all sufficiently large inputs. Since \(t\ge g\), \((t+g+1)d\le 2D/3\) by the assumed budget, so the extra input factors fit. For a certified step replay each PC certificate at \(P_L\xi\), giving \(P_Lab'\xi=0\). For each fixed \(a\), summing \(P_Lab'V_{B,b'}\xi=0\) gives \(P_La(1+P_B)\xi=0\), whence \(P_La\xi=0\) by induction on \(B\). Repeat with \(A\) to get \(P_L\xi=0\). Omit these eliminations for missing parents, using the corresponding shorter certificate. Eliminating one list at a time keeps total degree at most \((2t+1)d\), even on lines of unbounded width. The empty product 1 at the end contradicts \(\xi\ne0\). Consequently
\[
                   D< (2t+g+8)d.                               \tag{4}
\]
This argument never expands a full high-width falsity polynomial.

## 3. Operators from edge labels

Let \(\partial\) be the signed vertex-edge matrix over \(\mathbb F_3\), \(\nabla=\partial^\top\) and \(\Omega=\mathbb F_3^E/\operatorname{im}\nabla\). A potential is a vertex function modulo global constants. Its weight is the minimum support size among representatives. Choose a minimum representative \(\nu\) with fixed tie breaking. A representative of weight strictly less than \(b/2\) is unique since two such representatives agree somewhere.

Suppose \(s(c+\nabla r)=s(c)+[r]\) for edge labelings \(c\). A class \([c]\) is good at radius \(D\) if
\[
       |s(c+z)-s(c)|_{\min}\le b/20
                       \quad\text{whenever } |\operatorname{supp}z|\le D.    \tag{5}
\]
Use basis vectors \(e_{[c]}\) of \(V=\mathbb F_4^\Omega\) and the span \(U\) of any chosen good classes. For edge unit \(\delta_e\) use
\[
 X_e e_{[c]}=\omega^{\beta\cdot\nu(s(c+\delta_e)-s(c))}e_{[c+\delta_e]},
 \qquad T_{e,j}=3^{-1}\sum_{k=0}^2\omega^{-jk}X_e^k .
\]
Equivariance makes this well defined. From a good start, set \(d(z)=\nu(s(c+z)-s(c))\). Along a word on at most \(D\) distinct edges, a step from \(z\) to \(z+\delta_e\) uses exactly \(d(z+\delta_e)-d(z)\), of support at most \(b/10\). Thus phases telescope and every word depends only on the net shift. In particular \(X_e^3=I\) locally. The three Fourier projections on one edge sum to \(I\), are pairwise orthogonal idempotents, and \(X_eT_{e,j}=\omega^jT_{e,j}\), by summing the three roots. This proves Boolean evaluation and the edge axioms. At a vertex \(v\) the shift by \(\nabla 1_v\) returns to the same class with phase \(\omega^{\beta_v}\) since \(d(\nabla 1_v)=1_v\). Multiplication by a tuple projector of signed sum \(j\) on the star also gives phase \(\omega^j\). If \(j\ne\beta_v\) the projector kills the vector. Here \(D\) exceeds the maximum graph degree. This proves input annihilation even though intermediate labels need not be good.

**Linear radius with growth cost.** Suppose \(|\partial_E A|\ge h_0\min(|A|,b-|A|)\) for every vertex set, with \(0<h_0\le1\). A gradient supported on \(s_0<h_0 b/2\) edges has a potential representative supported on at most \(s_0/h_0\) vertices. Indeed if no level set exceeded \(b/2\), summing expansion over the three level sets would give \(2s_0\ge h_0b\). Subtract the majority value and apply expansion to its complement. Set \(K=D=\lfloor h_0 b/100\rfloor\). Choose a minimum edge-weight representative for each class and define \(s(c)\) by the gradient difference of \(c\) from that representative. Connectivity gives equivariance. Every class with a representative of weight at most \(K\) satisfies (5), because the difference of potentials has gradient weight at most \(2K+2D\).

Write \(B_j\) for the set of classes with minimum weight at most \(j\), so \(\dim\mathcal M_d U\le |B_{K+d}|\) for \(U\) spanned by \(B_K\). If a class has weight \(j>0\), erasing one position of a minimal representative gives \(j\) distinct weight-\((j-1)\) neighbors **counted with their single-edge moves**. Each predecessor has at most \(2m\) moves back. Thus \(|B_j|\le(1+2m/j)|B_{j-1}|\), and \(R=C^d\) suffices for a fixed \(C\). This and (4) prove the first term in (1), trivially also when \(d>D\).

## 4. A larger good set at radius near the cube root

We prove the following lemma. Write \(L=\ln b\). Assume a fixed path for each unordered vertex pair, with at most \(K_0 b L\) paths using any edge, and \(m=O(b)\). For some fixed \(c_*>0\) and all large \(b\), there is an equivariant \(s\) satisfying (5) on at least half the classes for
\[
                   D=\lfloor c_* b^{1/3}/L^4\rfloor .            \tag{6}
\]
Constants implicit in inequalities in this section are independent of \(c_*\le1\). We use complex numbers only to select a finite map. The operators of §3 still act over \(\mathbb F_4\).

### 4.1. Routing and the two arrays

Bounded-degree expanders have the required paths. With maximum degree \(k\), take the symmetric walk \(P=I-\mathcal L/(2k)\), where \(\mathcal L\) is the graph Laplacian. Its spectrum is in \([0,1]\) by the sum-of-squares formula. For a nonnegative \(f\) supported on at most half the vertices, summing boundaries of the level sets of \(f^2\) by integration gives
\[
 h_0\sum f_i^2\le\sum_{ij\in E}|f_i^2-f_j^2|
 \le (\sum_{ij\in E}(f_i-f_j)^2)^{1/2}(2k\sum f_i^2)^{1/2}.
\]
Apply to the positive and negative parts after subtracting a median. The two energies sum to at most the original energy and the two squared norms sum to at least the centered squared norm. This bounds the mean-zero norm of \(P\) by \(1-h_0^2/(4k^2)\). For \(l=O(L)\) large enough all \(P^l_{ij}\ge1/(2b)\) by the spectral bound. Independently for each \(i<j\) sample a length-\(l\) walk from \(i\) conditioned to end at \(j\) and erase loops. Summing expected uses of any fixed edge at any fixed step over all ordered endpoints costs at most \(2b\) times the sum over starts of the unconditioned probability, at most \(2b\) by double stochasticity. Thus each load is a sum of independent indicators of mean total \(\le2bl\). Its exponential moment at 1 is at most \(\exp(2(e-1)bl)\) by \(1+x\le e^x\). A union bound at \(8bl\) gives the paths. They are proof witnesses only.

Write \(h_{ij}(c)\) for the signed sum on the chosen path \(i\) to \(j\), with reverse path negating the sum and \(h_{ii}=0\). A gradient adds \(r_i-r_j\). Put \(\zeta=e^{2\pi i/3}\). Take a normalized GUE matrix \(A^0\) with independent upper off-diagonal entries \((X+iY)/\sqrt{2b}\), diagonal \(X/\sqrt b\), and independent tensor \(T^0\) with \(b^3\) ordered entries \((X+iY)/\sqrt2\). Each real variable is an independent standard normal. Use the **same** arrays everywhere, setting
\[
 A_{ij}=A^0_{ij}\zeta^{h_{ij}},\qquad
 T_{ijk}=T^0_{ijk}\zeta^{-h_{ik}-h_{jk}}.                       \tag{7}
\]
Each fixed labeling gives the original joint law. For \(D_r=\operatorname{diag}(\zeta^{r_i})\), a gradient sends \(A\) to \(D_r A D_r^*\) and \(T\) to the trilinear form \(T'\) with \(T'[D_rx,D_ry,D_rz]=T[x,y,z]\), since \(3r_k=0\) modulo three. If \(v\) is a unit top eigenvector, put \(H=T[v,v,v]\) and
\[
                 F(A,T)=(\overline H/|H|)\,v^{\otimes3}.         \tag{8}
\]
This is independent of the phase of \(v\). It specifies a unit vector up to a **cube root of unity**, by rotating \(v\) until \(H\) is positive. Moreover \(F\) transforms by \(D_r^{\otimes3}\). A scalar reference tied to a fixed vertex would put that vertex at risk under a single targeted perturbation.

### 4.2. A set of typical pairs

Here and below \(C\) in estimates may increase by fixed factors. Let \(\eta=b^{-2/3}\), and let \(\lambda=\lambda_1>\lambda_2\ge\cdots\) be the ordered eigenvalues. With probability at least \(0.98\) for all large \(b\), we may impose all of the following conditions for fixed constants \(a_0>0\) small and \(C\) large. The only imported asymptotic random matrix theorem is specified below.
1. \(|\lambda-2|\le C\eta,\ \lambda-\lambda_2\ge 4a_0\eta,\ \sum_{j>1}(\lambda-\lambda_j)^{-2}\le C b^{4/3}\).
2. \(\|v\|_\infty\le C\sqrt{L/b}\), and at most \(b/1000\) coordinates have modulus \(<a_0/\sqrt b\).
3. For real \(|u-\lambda|\le a_0\eta\), use the reduced resolvent
\[
 G(u)=\sum_{j>1} v_jv_j^*/(u-\lambda_j)
\]
where \(v_j\) are orthonormal eigenvectors. Every column has norm at most \(C\sqrt L\, b^{1/6}\) and off-diagonal entries have modulus at most \(CL b^{-1/3}\).
4. \(|H|\ge a_0\). Uniformly in the same interval, every contraction of \(T\) on three choices, repetitions allowed, from \(v\) and the columns of \(G(u)/(C\sqrt L\, b^{1/6})\) has modulus at most \(C'\sqrt L\). Use the column bound constant from item 3 in this normalization.

Here are details establishing this event.

The GUE density is proportional to \(\exp(-b\,\operatorname{tr}A^2/2)\). Its eigenvalue density includes the factor \(\prod_{i<j}(\lambda_i-\lambda_j)^2\). Indeed repeated spectra have measure zero by the discriminant, and the differential of unitary diagonalization at a diagonal matrix has the eigenvalue differentials on the diagonal and \((\lambda_j-\lambda_i)K_{ij}\) off it, with \(K\) skew Hermitian modulo diagonal phases. Each complex entry gives the squared factor and unitary invariance makes the angular volume independent of the eigenvalues. Thus \(\sqrt b\,\lambda_j\) have the Hermite law (1.1) at parameter 2 of [Ramírez–Rider–Virág, v4, Thm 1.1 and Prop 3.5](https://arxiv.org/pdf/math/0607331). For the top two ordered values of that law, \(b^{1/6}(2\sqrt b-\sqrt b\,\lambda_j)\) converge jointly in distribution to finite strictly ordered limits. Hence the first two bounds of item 1 have probability arbitrarily close to one by choosing fixed \(C\) large and \(a_0\) small.

For the sum bound we supply a short edge estimate. Put \(z=2+i\eta\), \(s=b^{-1}\sum_j(\lambda_j-z)^{-1}\), \(\mu=\mathbb E s\). Integration by parts in the unordered eigenvalue density gives
\[
                \mathbb E s^2+z\mu+1=0.
\]
Indeed the derivative of \(f(x)=(x-z)^{-1}\) is \(-f^2\), each pair gives \(2(f(x)-f(y))/(x-y)=-2f(x)f(y)\), and \(xf(x)=1+zf(x)\). Boundary terms vanish by Gaussian decay. Also
\[
             \mathbb E|s-\mu|^2\le \operatorname{Im}\mu/(b\eta).
\]
To see this, orthonormalize \(1,x,\ldots,x^{b-1}\) in Gaussian weight \(e^{-bx^2/2}\,dx\) and multiply the resulting polynomials by \(e^{-bx^2/4}\) to obtain \(\phi_i\). The unordered density is \(\det(\phi_i(x_j))^2/b!\) by Vandermonde and orthonormality. With \(K(x,y)=\sum_i\phi_i(x)\phi_i(y)\), integrating all but one or two coordinates gives the sum densities \(K(x,x)\) and \(K(x,x)K(y,y)-K(x,y)^2\) for one point and ordered distinct pairs. In the double permutation expansion integrated indices must match, leaving only identity and interchange on two free indices. The variance of \(\sum f\) is thus \(\int |f|^2K(x,x)\,dx-\sum_{ij}|\int f\phi_i\phi_j|^2\), proving the bound. Now
\[
 |\mu+z/2|^2\le |z^2/4-1|+\operatorname{Im}\mu/(b\eta)
              \le 2\eta+b^{-1/3}|\mu+z/2|.
\]
It follows that \(\operatorname{Im}\mu=O(b^{-1/3})\) and \(\mathbb E\sum_j|\lambda_j-z|^{-2}=O(b^{4/3})\). Markov's inequality and \(|\lambda_j-z|\le(\lambda-\lambda_j)+(C+1)\eta\) for \(j>1\) yield item 1.

By unitary invariance a random eigenline has the coordinate moduli of a normalized standard complex Gaussian vector. This follows by applying an independent uniform unitary, obtainable by Gram–Schmidt on independent Gaussian columns, whose law is left invariant. Squared Gaussian moduli are independent exponentials of mean one by polar integration. Their sum lies between \(b/2\) and \(2b\) with probability tending to one by variance, and a union bound on exponential tails (or the exact unit-sphere tail \((1-t^2)^{b-1}\) at modulus \(t\), by conditioning on the other exponentials) gives the maximum bound simultaneously over all eigenvectors. The expected fraction of small coordinates of \(v\) is at most \(2a_0^2+o(1)\). Markov gives item 2. Squaring the column norm of \(G\) now gives at most \(O(L/b)\sum_{j>1}(\lambda-\lambda_j)^{-2}\). To bound an off-diagonal entry in column \(j\), the projection of this column off the \(j\)-th axis has invariant direction under unitaries fixing that axis, for each fixed offset \(u-\lambda\). Applying an independent such rotation and the sphere tail gives an additional \(O(\sqrt{L/b})\) factor relative to the column norm. Use a mesh of spacing \(\le b^{-10}\) with \(O(b^{10})\) points in the offset interval. The union over mesh and indices still succeeds with probability tending to one by taking the tail constant large. The derivative norm is at most \((3a_0\eta)^{-2}\), proving item 3 between mesh points.

Conditional on the matrix, \(H\) is standard complex Gaussian. Each normalized contraction has variance at most one by independence and the product of squared norms. Gaussian tails and the same polynomial mesh give item 4, since \(\|T\|_F\le b^2\) with probability tending to one by its second moment, and the derivative bound just used controls interpolation by multilinearity. These probability losses can each be made below \(1/1000\) for large \(b\) by choosing constants in order, enlarging the column normalization if needed. The four conditions are invariant under the gradient action, including the contractions since each column transforms by \(D_r\) times a scalar phase.

### 4.3. Concentration on the edited coordinates only

Consider any two typical pairs that coincide outside a symmetric matrix mask of \(M\ge1\) ordered entries with row counts \(r_i\), and outside a tensor mask of at most \(2bM\) entries. Let \(\delta\) be the Euclidean distance in **standard real Gaussian coordinates** on these masks, counting the independent matrix entries once. Write \(E=A'-A\), \(w\) for the new unit top vector aligned to \(v\) with nonnegative inner product, and \(\mu'\) for its eigenvalue. Then
\[
 \|E\|_F\le\delta/\sqrt b,\quad \|T'-T\|_F\le\delta,\quad
 |\lambda-\mu'|\le CL\sqrt M\, b^{-3/2}\delta,\quad
 \|Ew\|_1\le C\sqrt{LM}\,b^{-1}\delta .                         \tag{9}
\]
The eigenvalue comparison tests each matrix at the other's top vector and uses flatness on the mask. The last estimate uses the sum of absolute entries of \(E\), at most \(\sqrt M\|E\|_F\).

We claim that on this restricted set each complex coordinate of (8) has Lipschitz constant
\[
 l_{ijk}=C L^3\left(\sqrt M\, b^{-7/3}
      +(\sqrt{r_i}+\sqrt{r_j}+\sqrt{r_k}) b^{-11/6}\right),
 \qquad
 \Big(\sum_{ijk}l_{ijk}^2\Big)^{1/2}\le C' L^3\sqrt M\,b^{-5/6}. \tag{10}
\]
The sum uses \(\sum r_i=M\). To prove the first bound put \(x=L\sqrt M\, b^{-5/6}\delta\). If \(x\) exceeds a sufficiently small fixed constant, the bound follows from \(|F_{ijk}|\le C(L/b)^{3/2}\). Otherwise (9) puts \(\mu'\) in the resolvent interval and the **exact** projected eigenvector equation reads
\[
       w=\alpha v+G(\mu')Ew,\qquad \alpha=v^*w\in[0,1].
\]
Thus \(w-\alpha v\) is a linear combination of the normalized columns in item 4 with sum of absolute coefficients \(\le Cx\), and \(1-\alpha\le\|w-\alpha v\|^2\le Cx^2\). This gives \(|T[w,w,w]-H|\le C\sqrt L\,x\) by expansion in those columns. Also \(|(T'-T)[w,w,w]|\le C\delta\sqrt{bM}(L/b)^{3/2}\le C\sqrt L\,x\). Normalizing the two scalars costs at most \(2/a_0\) times their difference. The point of this tensor is that a worst-case bound using its full norm on the moving vector would be too large.

For coordinate \(i\), bound the off-diagonal part by \(CL b^{-1/3}\|Ew\|_1\) and the diagonal part by \(C\sqrt L b^{1/6}|(Ew)_i|\), where \(|(Ew)_i|\le C\sqrt{Lr_i}\delta/b\). Including the \((1-\alpha)v_i\) part gives
\[
 |w_i-v_i|\le C L^{3/2}\delta\big(\sqrt M\,b^{-4/3}+\sqrt{r_i}\,b^{-5/6}\big).
\]
Expanding the difference of the triple products one factor at a time and using the normalized phase bound proves (10). No typicality along a segment between the two pairs has been used.

For clarity, a real \(l\)-Lipschitz function \(f\) of standard Gaussians satisfies
\[
 \Pr(|f-\mathbb Ef|\ge l u)\le 2\exp(-2u^2/\pi^2)\quad(l>0).
\]
For independent Gaussian vectors \(X,Y\), interpolate by \(X\cos t+Y\sin t\) for \(0\le t\le\pi/2\). Its derivative is independent standard Gaussian at each fixed time. Jensen first replaces the centered exponential moment by that of the difference, then bounds the exponential of the derivative integral by the average of exponentials of \(\pi/2\) times the derivative. The conditional Gaussian moment gives \(\exp(\pi^2 l^2 s^2/8)\) at parameter \(s\). Optimize Markov and use both signs. Smooth Lipschitz functions suffice by Gaussian convolution at arbitrarily small scale, preserving the Lipschitz constant and converging uniformly in each fixed dimension.

Fix \(c\) and an edit \(z\) of at most \(2D\) edges. The affected paths give a mask of \(M\le 4K_0DbL\) ordered entries, and (7) uses at most \(2bM\) affected tensor entries. Zero masks need no estimate. Condition on **all unchanged Gaussian coordinates**. Inside the masks the two arrays have identical standard Gaussian marginals, related by fixed planar rotations. For each real and imaginary coordinate of \(F\), extend its values on the typical subset of this fiber to the whole fiber with constant \(l_{ijk}\), by the infimum of \(f(y)+l_{ijk}\|x-y\|\) over typical \(y\), using zero on an empty fiber. The triangle inequality gives agreement and the Lipschitz bound. One extension works for both marginals. For a fixed fiber the probability that both endpoints are typical yet their coordinate difference exceeds \(2l_{ijk}u\) is at most \(4e^{-2u^2/\pi^2}\) for each real component, since both concentrate about the same mean. We integrate the measurable **endpoint event** only, so no joint selection of extensions is needed.

Take \(u=C_1\sqrt{DL}\). A union bound over \(2b^3\) real coordinates and at most \((1+3m)^{2D}\) edits tends to zero for \(C_1\) sufficiently large. Equations (6) and (10) imply that, for a fixed \(c\), except with probability \(o(1)\), every such edit with both endpoints typical has
\[
       \|F(c+z)-F(c)\|_2\le C_2 L^3 \sqrt{DbL}\, b^{-5/6}
                        \sqrt{DL}\le C_2 c_* .                  \tag{11}
\]
Here it is essential that atypical endpoints were excluded **inside** the bad event. A union bound over their individual typicality failures would be invalid.

### 4.4. Rounding and filling the holes

For two oriented unit vectors \(v,w\) in (8), after the positive-\(H\) rotation, write \(v^*w=re^{i\theta}\) and change \(w\) by a cube root to make \(|\theta|\le\pi/3\). Then
\[
 \min_j\|v-\zeta^jw\|^2=2(1-r\cos\theta)
       \le 2(1-r^3\cos(3\theta))=\|v^{\otimes3}-w^{\otimes3}\|^2.
\]
Indeed \(\cos\theta\ge0\) and \(\cos(3\theta)\le\cos\theta\). Round the phases of the oriented vector after independent uniform rotations per coordinate, shared by all labelings, to their nearest cube roots. The result is a potential class. With probability one all eigenvectors in the finite family have no zero coordinates and no rounding ties. Equivariance holds because the oriented vector changes by \(D_r\) up to one common cube root.

For a fixed typical start the expected fraction of phases within \(\tau\) of any rounding boundary is at most \(3\tau/\pi\). Choose the constant \(\tau>0\) so small that with probability \(>0.99\) at most \(b/1000\) are exceptional by Markov. Exclude also the \(b/1000\) small coordinates from item 2. A changed label at any remaining position, after the common rotation adjustment, costs at least \(a_0\sin(\tau)/\sqrt b\) in Euclidean distance to the old coordinate, by distance to the sector boundary. Choose \(c_*\) in (6) small enough that (11) permits at most \(b/1000\) further changes. These estimates apply simultaneously to every typical endpoint in the radius-\(2D\) ball.

Averaging over the arrays and rotations fixes them with more than half of all starting labelings typical and successful in these tests. The typical set is gradient invariant. For **every** labeling choose a nearest typical labeling in edge Hamming distance, choosing itself if typical. Make the choice once per gradient orbit and translate it along the orbit. This is well defined because the translating gradient as an edge vector is unique, and addition preserves distance. Use the chosen labeling's rounded potential for \(s\). This is equivariant. For a successful start \(c\), the chosen typical representative of \(c+z\) for \(|z|\le D\) is at distance at most \(2D\) from \(c\), because \(c\) itself was eligible. Hence (5) holds, since \(3b/1000<b/20\). Goodness is constant on cosets, all of the same size. This proves the lemma.

Taking \(U\) spanned by the good classes gives \(R\le2\) for every \(a\le D\). Equation (4) now proves the second term of (1). All matrices, paths, and tensors in §4 serve only to prove existence of \(U\). They are absent from the formula and from the permitted inference rules.

## 5. Passing through more than one OR layer

We spell out Theorem C to make the modular Frege scope precise. Use formulas built from variables, NOT, OR on sets, and the two tests of a multiset sum modulo 2. Identify singleton ORs with their child and use empty OR for false. Use input clauses, excluded middle, weakening by adding disjuncts or writing \(A\vee B\) from \(A\), cut of \(A,\neg A\) with arbitrary side contexts, and merging or unmerging a disjunction inside a top-level disjunction. Allow the empty modular tests with their true signs and the recurrence axioms of Xiao (2.1)–(2.2) below. Depth \(h\) counts ORs on a formula path, including those in written axioms. NOT and modular gates cost zero in this count.

Put \(t=\lceil4\ln(4M+4)\rceil\), \(a=t^{h-1}\) for \(h\ge1\), and \(A_*=t^h\). If \(D\ge100 A_*\) from (6), use §2 with this \(a\) and \(R=2\). Assign a truth polynomial \(B_H\) once per distinct subformula in bottom-up order. Variables use their bits, fresh variables zero, NOT uses complement, modular test of residue \(j\) uses \(1+j+\sum B_i\), and each OR uses \(1+P\) from (3) on its child polynomials. At OR depth \(j\) the degree is at most \(t^j\). The error ranks sum to less than \(\dim Z\). Choose a common nonzero \(\xi\in Z\). Write \(R\simeq R'\) for equality on it. For each OR \(H\) with children \(i\),
\[
 (1+B_H)B_i\simeq0,\qquad
 [R B_i\simeq0\text{ for all }i]\ \Longrightarrow\ R B_H\simeq0 . \tag{12}
\]
The second follows by telescoping in (3). These identities also hold for empty and singleton OR. Apart from input clauses, all statements below use degree at most \(20A_*\) on \(Z\), as each application of (12) adds at most \(2A_*\) to the displayed multiplier degree and equalities are reused only after reducing to their stated degrees.

For an OR of at most three children the complement agrees at \(\xi\) with \(Q=\prod_i(1+B_i)\). Indeed \(1+B_H\simeq (1+B_H)Q\) by removing factors, while \(QB_H\simeq0\) by (12). Binary AND thus acts by multiplication. For an input clause of any fixed width \(w\), the same argument applies with \(Q\) the product of the actual literal failures. This uses degree at most \(w+2A_*\le D-a\) for large inputs since literals have degree one. The product kills \(Z\) by input annihilation on \(W\) and commutation with words of length at most \(a\). Thus input clauses evaluate to one. Excluded middle uses idempotence. For modular recurrence let \(X\) test a list for \(j\), \(Z'\) test it for \(j-1\), and \(Y\) test the list with \(B\) appended for \(j\). Their polynomials obey \(B_{Z'}=1+B_X,\ B_Y=B_X+B_B\), which is exactly the Boolean multiplexer \((X\wedge\neg B)\vee(Z'\wedge B)\). This proves the biconditional axiom using the usual two implications and all four clauses expressing \(B=0\Rightarrow Y=X,\ B=1\Rightarrow Y=Z'\). For the degree bound, temporarily treat the occurrences of the modular tests and the appended child as atoms. The unfolded biconditional uses ten such occurrences in its two implications. Replacing a small connective by its polynomial on these atoms, one occurrence at a time, multiplies its equality by at most nine other atom or subformula factors. Empty modular axioms hold literally.

Induct on proof lines. For weakening, the complement of the new line kills the old disjuncts, hence the old line, which acts as one. In a cut let \(R\) be the complement of the conclusion. It kills all context children. Then \(R(1+B_A)\) kills every child of the first premise, so is zero by (12) and induction. Similarly \(RB_A\simeq0\). Thus \(R\simeq0\). For merging, let \(G=\bigvee\Gamma,\ H=G\vee\bigvee_{i\in\Delta}i\) with \(G\) a single child, and \(J=\bigvee(\Gamma\cup\Delta)\). The complement of \(J\) kills each child of \(G\) and every member of \(\Delta\), hence \(G\) and \(H\). The complement of \(H\) kills \(G\) and therefore each child \(i\) of \(G\) by \(B_GB_i\simeq B_i\). Thus it kills \(J\), proving \(B_H\simeq B_J\). These arguments include a singleton or empty context. The empty conclusion cannot act as one. This proves (2) by choosing constants, as \(D<100t^h\).

## 6. Where full semantic inference changes the answer

Here a step is allowed whenever its at most two premises imply the conclusion on the entire Boolean cube with all definition variables free. For a sum of products \(L\), the line asserts \(L=0\), so \(L\) is its falsity bit. For a clause the falsity is a single product. Inputs and definitions have their actual falsity functions, and the last line has falsity one.

### 6.1. Short proofs at and above the threshold

On any unsatisfiable CNF the OR of all clause falsity tests is a tautology. At degree at least the width it is a legal clause. Infer it from any input and delete one test at a time using the corresponding input and a binary semantic step. This proves the universal upper bound.

For the sharper graph bound include local failure tests for each edge, namely \(1+\sum_jx_{e,j}\) and all pair products. Absence of these failures enforces exactly one. Split each star into halves \(I,J\) of sizes at most \(\lceil B/2\rceil\). Let \(\sigma_e\) denote the local incidence sign, and use both binary coordinates in basis \(1,\omega\) of
\[
 \prod_{e\in I}\sum_{j=0}^2\omega^{\sigma_e j}x_{e,j}
 +\omega^{\beta_v}\prod_{e\in J}\sum_{j=0}^2\omega^{-\sigma_e j}x_{e,j}.       \tag{13}
\]
They have degree at most \(\lceil B/2\rceil\). On valid trits both vanish exactly when the charge holds. Thus some edge or vertex test must be one on every assignment. Derive the OR of these tests semantically. Each test equals zero as a consequence of the local input constraints. To derive that unit equation in constant size, branch on the at most \(3B\) local bits. At an assignment violating a premise weaken that premise to the assignment-exclusion clause with the target appended. At a satisfying assignment the same conclusion is tautological. Resolve out the branch bits with ordinary binary steps. Delete each failure test by its unit equation. This costs \(O_B(b)\) lines. In contrast, using the OR as a certified logical axiom would require a low-degree PC derivation of 1 from the zero tests. On the cubic family an entire short certified proof is excluded by (1).

### 6.2. The trit filtration and a large surviving space

Suppose \(2d<B\). Work on the full trit cube, so all edge axioms hold identically. Write \(V_k\) for functions of trit degree at most \(k\), the span over \(\mathbb F_4\) of products using at most \(k\) distinct coordinates, with arbitrary one-coordinate factors. A basis uses on each coordinate either 1 or one of the indicators of values 1 and 2, by invertible evaluation. Equivalently use characters \(\chi_u(z)=\omega^{u\cdot z}\) with \(|\operatorname{supp}u|\le k\), by interpolation at three distinct roots. Thus \(N_k=\dim V_k=\sum_{i\le k}2^i\binom mi\). Bit degree upper bounds trit degree, and degrees add as upper bounds on products.

Use the linear-radius construction of §3 with \(D=\lfloor h_0 b/100\rfloor\). Define \(J(f)=f(T)e_{[0]}\) on \(V_D\), using edge projections or equivalently \(\chi_u\mapsto X^u\). This is well defined by Fourier inversion and the local identities. If \(J(f)=0,\ \deg f+\deg g'\le D\), then \(J(fg')=0\) by applying the second operator on the left and reordering. Also \(J\) kills each input falsity. Frequencies in distinct gradient classes have independent images, each a nonzero multiple of its class vector.

For all sufficiently small fixed \(\alpha>0\) and \(k=\lfloor\alpha m\rfloor\le D\) we claim
\[
         \operatorname{rank}(J|_{V_k})\ge
            \tfrac12 N_k\exp(-C_B m\alpha^{d+1}).                \tag{14}
\]
Constants may also depend on expansion. Choose \(r\) with \(2d/(r+1)<h_0\). Allow only edge sets in which every vertex ball of radius \(2r\) is incident to at most \(d\) selected edges. A union of two allowed sets cannot contain a nontrivial cut. In the smaller side take a connected component \(W\). Choose a maximal collection of vertices in \(W\) at pairwise intrinsic distances \(>2r\). Their radius-\(2r\) balls cover \(W\). If there is only one center, the two sets together cover at most \(2d<B\) boundary edges, contradicting edge connectivity. Otherwise the disjoint intrinsic radius-\(r\) balls each contain at least \(r+1\) vertices by paths to another center. Thus the two sets cover at most \(2d|W|/(r+1)<|\partial_E W|\) boundary edges. Any nonzero gradient contains a cut in its support by taking a level set. This proves independence for all frequencies on allowed supports.

To count supports let \(A_j\) count ordered allowed lists of \(j\) distinct edges. There are at most \(C_B m\) ordered forbidden \((d+1)\)-tuples of distinct edges incident to a common ball by bounded degree. For \(j\ge d\),
\[
        A_{j+1}\ge(m-j)A_j-\binom jd C_B m A_{j-d}.
\]
Indeed an illegal distinct append completes some tuple, and the other positions still form an allowed list. For \(j<d\) the first term is exact. Inductively \(A_{j+1}/A_j\ge (m-j)(1-C'_B(j/m)^d)\ge m/2\) through \(j<k\), using the previous \(d\) ratios and choosing \(\alpha\) sufficiently small. Multiplying and using \(1-x\ge e^{-2x}\) for \(0\le x\le1/2\) bounds \(2^k A_k/k!\) from below by \(2^k\binom mk\exp(-C''_B m\alpha^{d+1})\). The lower layers contribute at most another top layer by consecutive ratios. This proves (14). A pairwise exclusion packing for every \(d\) would instead pay order \(m\alpha^2\), too much even to separate constants reliably at \(d=2\).

### 6.3. Exact error rank on trit points

For a subset \(X\) of trit assignments let \(h_k(X)\) be the rank of evaluation of \(V_k\) on \(X\). For \(2d\le k\le m\),
\[
                  h_{k-d}(X)\ge(k/(6m))^d h_k(X).              \tag{15}
\]
Order the indicator basis by degree then lexicographically on the underlying two bits per trit and greedily retain independent evaluation columns. Retained monomials form a down-set. A rejected monomial has an expression in earlier ones, and multiplying by an indicator of a new coordinate preserves precedence, or gives zero or lowers relative degree by overlap. Thus its multiples are rejected. Each retained degree-\(i\) monomial has \(i\) immediate predecessors and each predecessor at most \(2m\) extensions. Hence \(h_i\le(1+2m/i)h_{i-1}\). Iterate to prove (15).

For a product of bits \(1+u_i\) of degree at most \(d\), start with 1 and approximate by \(P=\prod_{j=1}^t(1+Q_j)\), using binary linear combinations of the \(u_i\). At any stage the errors \(X\) are points where \(P=1\) and some \(u_i=1\). Choose \(h_{k-d}(X)\) independent evaluation rows in degree \(k-d\). A uniformly random combination \(Q\) takes value one on each such point with marginal probability \(1/2\), so some choice hits at least half the rows. The subspace \(Q V_{k-d}\) on \(X\) has rank at least that count and vanishes on the new errors \(X\cap\{Q=0\}\). Rank-nullity and (15) give after \(t\) steps
\[
             h_k(X_{\rm final})\le N_k\exp(-t(k/(6m))^d/2).    \tag{16}
\]
The argument needs only one-bit marginals. It works for quadratics of arbitrarily high bias rank as well as products of coordinates.

Let \(P_*\) be the count of distinct product functions on trits and the free definition bits. Choose one representation for each. Approximate every such product separately on each of the \(2^g\) slices. Let \(E\) be the union on the trit cube of all resulting errors. If
\[
               k+gd+\max\{B,d,3td\}\le D,                      \tag{17}
\]
then \(h_k(E)\ge\operatorname{rank}(J|_{V_k})\). Otherwise by rank-nullity choose \(f\in V_k\) vanishing on \(E\) with \(J(f)\ne0\). For each definition in order, if \(J(fu_i)\ne0\) for some test, replace \(f\) by \(fu_i\) and set the output to one. The long definition clause then has weighted falsity zero pointwise. Otherwise set the output to zero, with the remaining weighted failures \(fu_i\) killed by \(J\). Later multiplications preserve these facts by (17). The final \(f\) still vanishes on \(E\) and has nonzero image.

On this slice let \(P_L\) denote the sum of approximants for line \(L\), of degree at most \(td\). Pointwise \(fP_L=fL\). Thus input and definition multiples are killed by \(J\), including any high-degree long clause whose multiple is zero. For a semantic inference,
\[
           fP_L=(fP_A)P_L+(fP_B)P_L(1+P_A)
\]
by pointwise soundness on the support of \(f\). Missing parents have falsity zero. Apply the multiplication property of \(J\) to the two terms using (17). Induction ends in \(J(f)=0\), impossible. In particular this argument works despite cancellations, arbitrary line reuse and the absence of any short certificates.

Combining (14)–(16) by subadditivity of evaluation rank on unions gives
\[
        \ln P_*+g\ln2\ \ge\ \tfrac t2(k/(6m))^d
                                    - C_B m\alpha^{d+1}-\ln2 .
\]
Take \(t=\lfloor D/(8d)\rfloor\), choose \(\alpha\) small enough that \(k\le D/8\) and the order-\(\alpha^{d+1}\) cost is less than half the order-\(\alpha^d\) gain, then \(g\le c_B n\) small enough to have \(gd\le D/8\) and preserve half the remaining gain. This proves Theorem B.

## 7. An explicit supply at every regular degree

Here are details so no expander existence theorem is needed. This uses the zig-zag construction as in Seam 43Q §6. Fix \(q=2^{16}\), \(a=q^2\). On \(\mathbb F_2^{64}\) of order \(a^2\) choose the first list of \(q\) generators, repetitions allowed, such that every nonconstant sign character averages to absolute value \(\le1/16\). For independent uniform generators each character gives independent fair signs. Its moment generating function per sign is \(\cosh t\le e^{t^2/2}\) by series. Taking \(t=1/16\) for both signs, the union bound is \(2a^2e^{-q/512}<1\). This finite constant search gives a symmetric Cayley walk \(H\) of mean-zero norm \(\le1/16\) since the characters are an orthogonal basis by sign cancellation.

Start with the uniform looped complete walk on \(a\) vertices of degree \(a\). For a walk \(G\) of this degree with reversal pairing its ports, let \(P\) reverse length-two walks on the vertex times \(a^2\) ports. Form \((I\otimes H)P(I\otimes H)\). It has degree \(q^2=a\), with ports the two generator choices, reversed on return. On port-constant vectors the compression of \(P\) is \(G^2\). For a mean-zero unit input, after the first small walk its port-constant part has norm at most one and its orthogonal part at most \(1/16\). If the mean-zero norm of \(G\) is at most \(1/2\), symmetry bounds the absolute quadratic form of the new walk by \(1/4+2/16+1/256<1/2\). This proves the invariant from the uniform starting walk and the sizes grow by \(a^2\).

Take the bipartite double cover to remove loops. Its normalized eigenvalues are \(\pm\lambda_i(G)\) by adding and subtracting the two copies, so the second largest is at most \(1/2\). The quadratic form of identity minus this walk on a set indicator equals its boundary divided by degree. Removing the mean shows expansion at least \(a/4\). Duplicate every edge, giving degree \(p=2a\) and expansion \(p/4\).

Replace each vertex by a cycle of \(p\) ports in two identical successive lists, with one external edge per port. For a set of \(s\) ports of size at most half with boundary \(j\), at most \(P_0\le j/2\) cycles are partial. Rounding cycles to majority (ties arbitrary) changes at most \(pP_0\) ports. For the smaller number \(u\) of whole cycles on either rounded side, base expansion gives \(pu/4\le j+pP_0\), while \(s\le pu+pP_0\) by using the rounded smaller side and its original size. Hence \(s\le(4+5p/2)j\). A cut of size at most two cannot consist of whole cycles by expansion of the base. Otherwise it splits one cycle with just two transitions and no external crossings. The duplicate ports there must have the same memberships as their counterparts half a cycle away, since their neighbors lie on the same unsplit cycle. A nonconstant repeated cyclic list has at least four transitions. This proves edge connectivity three on a simple cubic expander.

For degree \(B\) take the Cartesian product of this graph with a clique on \(k=B-2\) vertices. The degree is \(B\). In the \(k\) cubic layers take the smaller side of a cut, with \(x\) partial layers. If all layers are partial the boundary is at least \(3k\ge k+2\). If both a full and empty layer occur the boundary is at least the cubic graph size, sufficient for large graphs. Otherwise complement if necessary to have an empty layer and no full layer. For a nontrivial cut the boundary is at least \(3x+x(k-x)\ge k+2\) for \(1\le x<k\), by the partial layers and edges to empty ones. This gives connectivity \(B\). For expansion, round partial **clique fibers** to majority. Each partial fiber costs a boundary edge, and rounding changes at most \(k\) vertices per such fiber, altering at most three cubic edges per changed vertex. If the boundary was \(j\) and the smaller rounded side has \(u\) fibers, then \(k h_{\rm cubic}u\le(1+3k)j\) and the original smaller side has size at most \(ku+kj\). This proves constant expansion. The construction runs in polynomial time in output size with fixed constants. Orient by enumeration and take one unit charge.

## 8. Boundaries and verification

* The identity \((1+H)(1+HG)=1+H\) supports a syntactic multiplication step. Arbitrary semantic weakening would also license the tautological OR of the local failures in §6.1. No common-error estimate for certified proofs may simply be asserted for that step. For semantic Frege allowing conjunctions of clauses as lines, conjoin the inputs by binary steps and infer false. This costs linear many lines even at fixed depth.
* Equivariance by itself does not permit global commutation. On \(K_4\) orient edges from lower to higher index, with charge one at vertex zero only. Take \(r_0=0, r_i=-c_{0i}\), \(q=c-\nabla r\), and \(s(c)=[r+1_{q\ne0}(0,1,1,0)]\). This is equivariant since the tree integration absorbs any gradient up to a constant. Break minimum-support ties lexicographically in \(0,1,2\) order. Starting at zero, shifting edges \(01,03\) in that order gives phase exponents \(0,0\), while reversing them gives \(2,0\). Indeed the first potentials before normalization are respectively \((0,0,1,0)\) and \((0,1,1,2)\), and the remaining differences are single-coordinate shifts. Both paths end at the same edge class. The probe finds 20 unequal phase products among the 405 class and unordered-edge-pair choices.
* For a high-rank example \(Q=\sum_{i=1}^r x_i y_i\), the polar form has rank \(2r\) (independent off-diagonal pairs), and \(\mathbb E(-1)^Q=2^{-r}\) by independence. Any affine restriction making \(Q\) affine has direction space \(U\subset U^\perp\) under this nondegenerate form, hence dimension at most \(r\) by rank-nullity, attained by \(y=0\). Spare coordinates add just their number to the maximum. Thus a nearly full-dimensional affine collapse already fails for one test. Neither proof requires such a collapse.
* Equation (2) reaches fixed-depth syntactic \(\mathrm{AC}^0[2]\)-Frege in the stated presentation. At polynomial size it forces \(h=\Omega(\ln n/\ln\ln n)\) by taking logs. It gives no superpolynomial bound once the approximation degree \(t^h\) exceeds the available radius. Equation (1) also loses force for \(d\) comparable to the radius or too many arbitrary chained definitions. There is no unrestricted Frege, extended resolution, or complexity-class separation here.

The adjacent probe uses integer bitsets, rational arithmetic, finite fields and exact arithmetic in the Eisenstein integers. It checks finite identities, including the phase action and the conditional mask estimates, and exercises both the short semantic proof and the rank arguments. It also verifies the Gaussian resolvent identity through order 14 at matrix size two by exact moments and the variance formula in a discrete orthogonal polynomial ensemble. The six-vertex local test checks all labels supported on two edges or on one star and their internal transitions. Its support bounds are checked directly, without assuming that this graph meets the asymptotic radius estimates. No finite sample is used to infer a random matrix limit or an asymptotic lower bound. From the repository root run

```sh
p=rhofloor/sketches/blueprints/seam_44q_res_poly_d_f2_toward_ac0_2_frege/probe_seam44q.py
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B "$p")
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -O -W error -B "$p")
```
