# Seam 43Q · What must cross each affine width?

Stage 1 research sketch, 17 December 2026. All the lower bounds proved below allow repeated use of earlier lines, arbitrary depth, and arbitrary repeated parities.

## Outcome

Pang already proves the requested unrestricted size lower bounds for both random constant-width CNFs and wrong-characteristic Tseitin. The question pursued here is stronger. **Can exponentially many lines be concentrated inside a few larger affine sheets, or bypassed using a small number of nonlinear extension bits?**

**Theorem A.** Consider either of the following families.

* Take a loopless cubic graph with edge expansion at least a fixed \(h>0\) and edge connectivity at least three. Use mod-3 flow with arbitrary charges of nonzero total. Use either the two-bit width-six CNF or the one-hot width-three CNF in §5. Put \(n=2|E|\). An explicit infinite family is given in §6.
* Take independently sampled uniform signed \(k\)-clauses, each on \(k\) distinct variables among \(n\), with fixed \(k\ge3\) and \(\lceil\Delta n\rceil\) clauses for fixed \(\Delta\ge 2^k\). The conclusion holds with probability tending to one, simultaneously for all the proofs and extensions below.

There are constants \(\eta,c>0\) such that for all large \(n\) the following hold. Permit up to \(\eta n\) fresh bits, each defined by an **unbounded OR of affine Boolean tests of original and earlier bits**, even in a chain. Give the proof all defining clauses. For the one-hot version measure sheets after the fixed affine substitution in §5, retaining the extension coordinates.

1. In unrestricted DAG-like \(\mathrm{Res}(\oplus)\), at **each integer** \(4\eta n\le T\le6\eta n\), retain only rank-\(T\) premise sheets used in essential binary inferences with conclusion rank below \(T\). Any cover of their union by affine sheets of codimension at least \(\lceil3\eta n\rceil\) needs at least \(\exp(cn)\) sheets. This also holds for covers of the projection of their union onto the \(n\) original coordinates, with the same codimension requirement there. In particular exponentially many **distinct** rank-\(T\) sheets must occur. A proof that revisits one sheet arbitrarily often receives no extra credit.
2. Even for lines given by arbitrary XORs of products of affine functions, interpreted as equations to zero, and **every sound binary inference**, the union of the supports of product terms of rank at least \(T\) needs the same cover size. There is no bound on the number of low-rank terms. In fact the cover conclusion applies to the joint error set of any simultaneous degree-\(<T\) approximations to all line falsity functions. This part does not localize individual crossing inferences.
3. **Order of the gate budget for mod-3 Tseitin.** For every fixed \(0<\epsilon<1\), \(O_\epsilon(n)\) fan-in-two Boolean extension gates suffice for ordinary resolution of size \(\exp(O_\epsilon(n^\epsilon))\). Thus the minimum gate budget for subexponential **line count in parity resolution** has order \(n\). In part 2 the bound counts distinct high-rank product supports, and unrestricted sum-product-sum lines can each have many such terms. No matching leading constant or polynomial-size upper bound with linear gates is asserted.

The last conclusion applies to the first family only. A more general estimate, proved in §4, is \(M\ge\frac12\exp((r-t)^2/(16Cn))\) for the number of covering sheets of codimension at least \(r\), for \(t\) definition bits, \(8C\le r-t\), \(r\le T\le\delta n/4\), and fixed family constants \(C,\delta\). For example, with no definitions and \(r=T=\lceil n^{2/3}\rceil\) it forces \(\exp(\Omega(n^{1/3}))\) distinct sheets at that exact rank.

The report and finite probe make no formalization or priority claim. The principal strengthening over a line count is the joint cover obstruction, including exact ranks and the extension budget. The proof below is independent of any quoted lower bound.

## 1. Audit and proof conventions

### What the late papers actually do

* [Braun, 2609.23015v2](https://arxiv.org/pdf/2609.23015v2), Theorem 1.1, Lemmas 6.5–6.6, §§6–9. For \(N=2^\ell,\ \ell\ge32\), the bit PHP with \(N+1\) pigeons needs more than \(\exp(N/(32768\ell^2))\) lines. This is unrestricted DAG size. A bounded-degree PC simulation introduces blocks of coefficient variables for products of random-looking affine tests. Low-rank blocks are packed exactly, inconsistent blocks have a constant witness, and high-rank proper blocks admit one multiplier in a common restriction kernel. Weighted replay yields a nonzero low-degree row-linear consequence at degree at most \(N/2\). Matching moments and chessboard homology separate those polynomials. The generic Theorem 9.1 requires a large separated space, stronger than absence of a low-degree refutation. It is neither a regularity theorem nor a switching argument.
* [Pang, 2610.00837v2](https://arxiv.org/pdf/2610.00837v2), Theorem 1.1. For a width-\(w\) CNF on \(n\) bits, if ordinary PC over \(\mathbb F_p\) cannot derive 1 through degree \(D\ge\max(32(p-1)^2r,8w)\), every syntactic \(\mathrm{Res}(\mathrm{PC}_r/\mathbb F_p)\) refutation has
  \[
    \ln S\ \ge\ \frac{D}{32p^2r}\left(\frac{D}{16n}\right)^{(p-1)r}.
  \]
  At \(p=2,r=1\) this is \(D^2/(2048n)\). For polynomial-clause inputs see Remark 1.2, using \((p-1)\max_i\sum_j\deg H_{ij}\) for the width parameter. Corollary 1.3 gives the affine version. Theorem 7.2 already includes random fixed-width CNFs, prime-modulus Tseitin on bounded-degree regular expanders in differing characteristic, several PHP versions and bit PHP with \(O(N)\) pigeons, the latter with \(\exp(\Omega(N))\) size. Corollary 7.3 supplies the linear same-characteristic upper bound. The system of Theorem 7.2 has no free defining axioms.
* In Pang §§3–5, true indicators \(g_i=1-H_i^{p-1}\) are multilinearized. For each line one chooses \(P=\prod_j(1-q_j^{p-1})\), \(q_j\in\operatorname{span}\{g_i\}\). One controls the rank of \(f\mapsto([fPg_i])_i\) modulo derivable degree-\(D\) consequences. Frobenius descent, specialization and a down-set count reduce the rank per factor by a fraction at least \((1-1/p)N_n(K-d)/N_n(K)\), \(d=(p-1)r\), with \(N\) defined below. A common surviving \(f\) annihilates all errors in the quotient. The simulation telescopes \(1-P\) and replays each syntactic step. We use the quotient and multiplier differently, demanding exact vanishing on the **projected union** and accounting for unbounded gates by preserving nonmembership in the quotient kernel.
* [Itsykson–Sokolov, MFCS 2014](https://doi.org/10.1007/978-3-662-44465-8_32) and [APAL 2020](https://doi.org/10.1016/j.apal.2019.102722) treat linear splittings and tree-like resolution over \(\mathbb F_2\), including exponential PHP lower bounds. [Efremenko–Garlík–Itsykson](https://doi.org/10.1137/24M1696640) is [TR23-187](https://eccc.weizmann.ac.il/report/2023/187/), **STOC 2024**, SICOMP 2025. Its binary PHP size bound \(2^{\Omega(N^{1/3}/\log N)}\) uses regularity (bottom-regular terminology), with a separate linear affine-width result for general DAGs. A single large width does not give the cover bound.
* Other overlaps matter. [Alekseev et al., TR26-316](https://eccc.weizmann.ac.il/report/2026/316/download/), §§1.3, 6, already obtain exponential distinct-product lower bounds for semantic sum-product-sum PC on random 3-CNF and several PHP encodings using high-rank pseudo-reductions. The semantic replay here is closely related. [Conneryd, 2610.40397](https://arxiv.org/pdf/2610.40397), §3, gives the matching-deficiency construction used in §7. [Xiao, 2612.22450v1](https://arxiv.org/pdf/2612.22450v1), §§2–5, reports a stretched-exponential lower bound for syntactic constant-depth modular Frege on a different family of degree-three graphs via local operators and stable potentials. Our conclusions do not extend to arbitrary modular Frege lines.

### Systems

A Boolean variable has values 0 and 1. A linear clause is a finite OR of equations \(H=0\) with \(H\) affine over the designated field. Positive and negative literals use \(1-x=0\) and \(x=0\). Empty OR means false. A refutation is a finite DAG from input and logical axioms to that empty clause. Size counts nodes, including used axioms. Unmentioned auxiliary variables can be fixed to zero.

For syntactic \(\mathrm{Res}(\mathrm{lin}_{\mathbb F_p})\) use logical axioms \(0=0\) and \((x=0)\vee(x-1=0)\), permutation, contraction, adjoining disjuncts, deletion of false constants and
\[
 \frac{A\vee(H=0)\qquad B\vee(J=0)}
 {A\vee B\vee(\alpha H+\beta J=0)}\qquad(\alpha,\beta\in\mathbb F_p).
\]
Pang's degree-\(r\) system allows degree at most \(r\) throughout and substitution of \(HG=0\) for a disjunct \(H=0\) when the degree permits. At degree one this adds scaling or weakening. In characteristic two we use the stronger convention of arbitrary sound inferences from at most two premises. Equivalently up to constant cost, use semantic weakening \(A\models B\) and resolution of \(A\vee(u=0)\) with \(B\vee(u=1)\) to \(A\vee B\). The proof of the constant-cost conversion is in §3. No semantic weakening claim for odd prime fields is needed.

A permitted definition \(y=\bigvee_j g_j\) uses affine Boolean functions \(g_j\) and has axioms
\[
  (y=0)\vee\bigvee_j(g_j=1),\qquad
  (y=1)\vee(g_j=0)\quad\text{for each }j.
\]
Dependencies follow a topological ordering. This includes NOT and OR and implements AND by complements. No other defining axioms are supplied. A sum-product-sum line states \(L=0\), \(L=\sum_i\prod_j a_{ij}\) with affine \(a_{ij}\) over \(\mathbb F_2\). Thus \(L\) is its falsity bit. Its input axioms have the same falsity functions as the stated clauses. Soundness is tested on **all** Boolean assignments to the current variables, with definitions used as actual premises. It is not tested only on satisfying assignments of the whole CNF.

## 2. An exact common-kernel lemma with definitions

Work in the ring of multilinear functions on the original \(n\)-cube over \(\mathbb F_4=\mathbb F_2[\omega]/(\omega^2+\omega+1)\). The squarefree monomials are a basis by triangular evaluation on subsets. Multiplication always multilinearizes. Write \(V_K\) for the degree-\(\le K\) space and \(N_n(K)=\sum_{j=0}^K\binom nj\) for its dimension, with out-of-range binomials zero. Given the input falsity polynomials \(Q\) of degree at most \(w\), let \(C_D\subset V_D\) be the least linear subspace containing \(Q\) and closed under \(u\mapsto x_i u\) for \(\deg u<D\). This is the degree-bounded multilinear PC space with the **displayed** multiplication bound. The ordinary calculus uses the Boolean axioms \(x_i^2-x_i\), input polynomials, linear combinations and multiplication by one variable, bounding the pre-reduction degree. Multilinearization maps such derivations into this space. We use only
\[
 u\in C_D,\quad\deg u+\deg v\le D\ \Longrightarrow\ uv\in C_D,
 \qquad H_K=\dim\big(V_K/(V_K\cap C_D)\big).
\]
The implication follows by multiplying monomial by monomial. This quotient is a vector space. We never multiply arbitrary cosets as in a ring.

For \(B\) in the original cube let \(h_K(B)\) be the rank of evaluation of \(V_K\) on \(B\). A sheet of dimension \(b\) has \(h_K=N_b(K)\), by affine parametrization and extension of its coordinate functions. Ranks are subadditive on unions. Write \(\pi(x,y)=x\) for projection off the \(t\) definition bits.

**Gate lemma.** Given \(f_0\in V_K\setminus C_D\), \(K+t+1\le D\), we can fix all \(y\) to constants and obtain \(f\notin C_D\) of degree at most \(K+t\), supported inside \(\operatorname{supp} f_0\), such that \(f\) times each specialized definition's falsity function belongs to \(C_D\).

**Proof.** Process the definitions in order with current weight \(u\). If some \(ug_j\notin C_D\), fix \(y=1\) and replace \(u\) by \(ug_j\). The long clause then has zero weighted falsity pointwise, since \(g_j(1-g_j)=0\). The other clauses are true. If all \(ug_j\in C_D\), fix \(y=0\) and keep \(u\). The long clause is true and the remaining weighted falsities are exactly \(ug_j\). Later steps multiply earlier certificates by at most one affine factor each, with final displayed degree at most \(K+t+1\) for the nonzero certificates. The long clause never has to be expanded in PC. This proves the assertion, including gates of fan-in zero. \(\square\)

**Joint-error lemma.** Suppose \(L_i\) are the falsity bits of any sound binary DAG refutation as above. Choose any polynomials \(P_i\) of degree \(<T\) on the enlarged cube. Set \(E_*=\bigcup_i\{L_i\ne P_i\}\). If \(T\ge1\) and
\[
           K+t+\max\{w,1,3(T-1)\}\le D,                         \tag{1}
\]
then
\[
                         h_K(\pi E_*)\ \ge\ H_K.                \tag{2}
\]

**Proof.** Otherwise the kernel of evaluation has dimension greater than \(\dim(V_K\cap C_D)\), so choose \(f_0\notin C_D\) vanishing on \(\pi E_*\). Apply the gate lemma. On the resulting slice, \(fP_i=fL_i\) pointwise, including at points where \(f=0\). The input multiples are in \(C_D\) by (1), and gate multiples by the lemma. Tautologies have zero multiple. For an inference with parents \(A,B\) and conclusion \(L\), soundness gives
\[
 fP_L(1-P_A)(1-P_B)=0,\qquad
 fP_L=(fP_A)P_L+(fP_B)P_L(1-P_A).                             \tag{3}
\]
Equality holds as functions, hence as reduced polynomials. The two products use completed lines and have displayed degrees bounded by (1). In particular we only multiply a completed low-degree conclusion, even if its derivation reached degree \(D\). A unary step uses just the first term. Induction gives \(fP_{\rm end}=f\in C_D\), a contradiction. In fact **every** degree-\(\le K\) polynomial vanishing on \(\pi E_*\) is in \(C_D\). \(\square\)

A product of affine bits is either zero or the indicator of an affine sheet. Its rank is the codimension of that sheet, and choosing independent equations represents the same product in that degree. For sum-product-sum lines discard terms of rank \(\ge T\) and keep all others in reduced form. Their joint error is contained in the union of discarded supports. This proves (2) for that union, even if the original representations contain cancellations. A cover by \(M\) sheets of codimension \(\ge r\) in the enlarged cube therefore satisfies
\[
                  M\,N_{n+t-r}(K)\ \ge\ H_K,                    \tag{4}
\]
since projection cannot increase dimension. For a cover directly in the original cube replace \(n+t-r\) by \(n-r\). In particular **individual** high-rank terms need not be charged when many are contained in one larger sheet.

## 3. Localizing to an exact rank

For a parity clause \(C\) its sheet \(Z(C)\) consists of points falsifying all its equations. Falsifying \(a=b\) means \(a=b+1\). A tautology has empty sheet and is ignored. For a nonempty sheet use the codimension as rank. The empty clause has rank zero. Binary soundness is exactly
\[
                   W=Z(L)\ \subseteq\ Z(A)\cup Z(B).
\]
If either parent contains \(W\), keep just that parent. Otherwise call the step essential. The two intersections are proper affine subspaces of \(W\), each with at most half the points. They must be disjoint parallel hyperplanes covering \(W\). Parallelism follows because two distinct independent affine tests on \(W\) take every pair of values. Extend their separating test \(u\) to the ambient space. Two semantic weakenings to \(L\vee(u=0)\) and \(L\vee(u=1)\), in the appropriate order, followed by resolution suffice. The equivalent affine game starts with the whole cube at the conclusion, follows containment or a split, and may forget constraints by enlarging the selected half to its parent sheet. A leaf lies in an input falsifier. DAG sharing and forgetting are allowed.

In an essential step each parent has rank at most \(\operatorname{rank}(L)+1\). Define \(B_T\) to be the union of **only** the rank-\(T\) parents of essential steps to a nonempty sheet of rank \(<T\). Such a conclusion necessarily has rank \(T-1\), and a rank-\(T\) parent is the entire corresponding half. We have
\[
                              h_K(\pi B_T)\ge H_K               \tag{5}
\]
under (1). Indeed start with a proposed surviving weight vanishing on \(\pi B_T\) and apply the gate lemma. Induct only on lines of rank \(<T\), representing their falsities exactly in degree \(<T\). A containing parent has rank at most that of the child. For an essential step each untracked parent has rank exactly \(T\), and its falsity can be replaced by zero on the support of the weight. Identity (3) therefore still works. Low-rank gate inputs are covered even if their syntactic widths are enormous. Rank and the choice of essential steps here are made **before** the gate lemma fixes the extension bits. This proves (5) and hence (4) with \(B_T\) instead of the term union. In fact for (5) alone the \(3(T-1)\) in (1) may be reduced to \(2(T-1)\). On an essential split the two parents are disjoint inside the conclusion, so \(fP_L=(fP_A)P_L+(fP_B)P_L\) suffices.

This is how the sheet construction enters the bound. In `Track31.lean` the Boolean sheet, its scalar extension, and the first-capture argument distinguish binary steps from containment. A proper binary split need not cover the extended sheet over \(\mathbb F_4\). Neither fiber confinement nor soundness of an arbitrary CNF on an extension-field variety is assumed here. The Walsh counts of `Track46Hyperbolic.lean` and rectangular avoidance bounds of `Track46Rect.lean` concern particular varieties. Instead we charge the restriction rank of the **whole crossing union** on Boolean points. The scalar field \(\mathbb F_4\) supplies characters and coefficients only. The sparse and quadratic chains in `Track47Mod3Ext.lean`, collected by `Track47.lean`, give syzygy degree statements. The gate lemma handles a different calculus, using one more degree per OR decision irrespective of the support of its tests.

## 4. A quantitative cover bound at intermediate widths

We will obtain constants \(0<\delta<1/4\) and \(C\ge1\) with \(D=\lfloor\delta n\rfloor\). There will be \(n\) degree-one factors, with a symmetric incompatibility relation including every diagonal pair and at most \(Cn\) ordered pairs in total. Products on distinct unordered compatible \(K\)-sets will be independent modulo \(C_D\) whenever \(K\le D\).

**Counting lemma.** Let \(A_i\) count ordered compatible \(i\)-tuples. Then \(A_0=1, A_1=n\), and
\[
                    A_{i+1}\ge nA_i-iCnA_{i-1}\qquad (i\ge1).
\]
Indeed an illegal last entry conflicts with some earlier position. Choose that position, the ordered conflicting pair and the remaining compatible tuple, allowing overcount. Thus if \(A_i/A_{i-1}\ge n/2\), the next ratio is at least \(n-2Ci\), itself at least \(n/2\) for \(i\le n/(4C)\). Consequently
\[
       H_K\ \ge\ A_K/K!\ \ge\ \frac{(n-2CK)^K}{K!}
       \quad\text{for }K\le\min(D,n/(4C)).                     \tag{6}
\]
In particular even vertices of very high conflict degree may be left in the count.

Let \(M\) count a cover by sheets of codimension at least \(r\), where \(8C\le l=r-t\) and \(r\le T\le\delta n/4\). Choose \(K=\lfloor l/(4C)\rfloor\). Then \(K\le T/4\), and \(K+t+3(T-1)\le 4T\) because \(K\le T-t\). Condition (1) follows for large \(n\) since the input width is fixed. At \(b=n-l\) consecutive lower binomial terms have ratio at most \(K/(b-K+1)\le1/2\), hence \(N_b(K)\le2b^K/K!\). For both kinds of cover in (4), including the exact crossing version (5), this gives
\[
 M\ \ge\ \tfrac12\left(\frac{n-l/2}{n-l}\right)^K
    \ \ge\ \tfrac12\exp(lK/(2n))
    \ \ge\ \tfrac12\exp(l^2/(16Cn)).
\]
Here \(\ln(1+x)\ge x/(1+x)\) for \(x\ge0\), and \(K\ge l/(8C)\). For covers directly in the original cube the stronger denominator \(N_{n-r}(K)\) is available.

Take \(\eta=\delta/32\), \(r=\lceil3\eta n\rceil\), \(t\le\eta n\) and \(4\eta n\le T\le6\eta n\). Then \(l\ge2\eta n\) and \(c=\eta^2/(8C)\) works for all sufficiently large \(n\). Each crossing sheet is itself a permissible covering sheet. There is no union bound over proofs, widths, definitions or covers.

## 5. Mod-3 flow and a large surviving space

Write \(v=|V|\), \(m=|E|\), \(n=2m=3v\), and orient each edge. Let \(d_z\in\mathbb F_3^E\) have \(+1\) on outgoing and \(-1\) on incoming edges at \(z\). Require \(d_z\cdot a=b_z\) with \(\sum_z b_z\ne0\). Summing proves inconsistency. Write \(\partial U\) for the crossing edges and assume \(|\partial U|\ge h\min(|U|,v-|U|)\). Decrease \(h\) to at most one if needed.

In the two-bit encoding let \((x_{e1},x_{e2})\) indicate values 1 and 2, forbidding 11. Forbid each wrong valid tuple at a vertex by its full bit clause. In one-hot use three indicators per edge, at-least-one and pairwise exclusions, and for each wrong tuple forbid the conjunction of its three chosen indicators. Precompose the entire one-hot proof by
\[
                 X_{e0}=1+x_{e1}+x_{e2},\quad X_{e1}=x_{e1},\quad X_{e2}=x_{e2}.
\]
This sends affine tests to affine tests and preserves global semantic soundness, including for arbitrary XORs of products. The transformed input falsities have degree at most three. Every edge axiom vanishes on valid trits, and every vertex falsity restricts to one wrong tuple. The two-bit input has the same restrictions and \(w\le6\). For one-hot the rank conclusions concern the pulled-back proof. No lower bound on a specified unreduced one-hot rank is inferred by reversing the substitution.

### A local character quotient

Use \(\delta=h/48\), \(D=\lfloor\delta n\rfloor\), so \(D\le hv/16\). Restrict a function to valid trits, then expand it in characters \(\chi_u(a)=\omega^{u\cdot a}\), \(u\in\mathbb F_3^E\). On one trit \(1,\omega^a,\omega^{2a}\) are independent by interpolation at three distinct field points. Taking products gives a basis on all trits. An original polynomial of degree \(j\) uses only frequencies of Hamming weight \(\le j\), because one bit depends on one trit. Conversely a single-edge character is affine in the two bits on valid encodings, with representative \(1+(\omega^i-1)x_{e1}+(\omega^{2i}-1)x_{e2}\) for index \(i=1,2\).

For weight at most \(D\) group indices by differences \(\nabla s=\sum_z s_z d_z\). If \(u-u'=\nabla s\), the number of edges joining different values of \(s\) is at most \(2D\). If every value class had size at most \(v/2\), summing expansion over them would give at least \(hv/2>2D\) such edges. Subtract the unique majority value. The resulting potential, unique by connectivity, has support at most \(2D/h\). For three such indices, the three normalized potentials implementing the successive differences around the triangle sum to a constant. Their supports together have size at most \(6D/h<v\), forcing that constant to be zero. It is thus consistent to impose
\[
         [\chi_u]=\omega^{s\cdot b}[\chi_{u'}]\quad(u-u'=\nabla s)
\]
using normalized potentials. Explicitly take one independent vector per class and use differences to its representative. The triangle calculation ensures that every relation holds, including classes with more than two indices. Call the resulting linear map on degree-\(\le D\) polynomials \(R\).

All input falsities are killed. Edge axioms already vanish on trits. On a forbidden star tuple of charge \(c\ne b_z\), its indicator \(q\) satisfies \(\chi_{d_z}q=\omega^c q\). Every frequency of \(q\) and its shift is on that star, so both are within the cutoff for large \(v\). The normalized potential for the shift is the unit at \(z\). Thus \(R(\chi_{d_z}q)=\omega^{b_z}R(q)\) in the character quotient, forcing \(R(q)=0\).

If \(R(p)=0\) and \(\deg p<D\), its restricted expansion is a linear combination of pair relations **among indices of weight at most \(D-1\)**. Indeed group its own terms by class and subtract multiples of any one present term, whose residual coefficient is then zero. Multiplication by one bit shifts both sides by the same single-edge frequency or zero, with the same normalized difference, and keeps weight \(\le D\). Hence \(R(x_i p)=0\). We have proved \(C_D\subseteq\ker R\). This is the local low-degree use of roots of unity familiar from [Buss–Grigoriev–Impagliazzo–Pitassi](https://www.math.ucsd.edu/~sbuss/ResearchWeb/lineargaps/stoc.pdf). Normalization is essential because a global constant potential can have nonzero pairing with the charges.

### Packing frequencies

Choose an integer \(R_0\) with \(2/(R_0+1)<h\). Use the \(n\) single-edge nonconstant characters as factors. Use at most one factor per edge. In each product require distances between **any endpoints** of distinct chosen edges to exceed \(2R_0\). A selection excludes only a constant \(C\) of the choices including itself, since the degree is three. For example \(C=12\cdot 3^{2R_0+1}\) suffices by counting endpoints and incident edges.

No union of two such supports contains a nonempty cut. To see this, take the smaller side of the cut and any connected component \(U\) of its induced graph. The whole boundary of \(U\) is in the cut. For each support count its boundary edges by their endpoints inside \(U\). If it has at least two, the radius-\(R_0\) balls in \(U\) about these endpoints are disjoint, each with at least \(R_0+1\) vertices by a shortest path to another endpoint. Thus either both counts are at most one and their sum is at most two, strictly below the edge connectivity, or \(|U|\ge R_0+1\) and the sum is at most \(2|U|/(R_0+1)<|\partial U|\). This proves the claim.

A nonconstant potential has gradient support containing a nonempty cut, for instance the boundary of one of its level sets. Distinct chosen products therefore give distinct classes and independent images under \(R\). The counting observation gives (6). The separation argument uses the two nonconstant characters per edge. Using just one loses a factor \(2^K\) in the count and would not justify §4.

## 6. An explicit cubic graph supply

Here are construction details to make the family independent of an expander existence assumption. Efficiency means polynomial time in the output size, with large absolute constants. We use the [Reingold–Vadhan–Wigderson zig-zag construction](https://people.seas.harvard.edu/~salil/research/zigzag-abs.html) in the following elementary form.

Put \(d=2^{16}\), \(a=d^2\). On the group \(\mathbb F_2^{64}\) of size \(a^2\) choose the lexicographically first list of \(d\) generators, with repetition permitted, having every nontrivial character average of absolute value \(\le1/16\). This is a fixed finite search. For independent uniform generators a particular nontrivial sign character gives independent fair signs. Their sum has exponential moment \((\cosh u)^d\le\exp(du^2/2)\) by the power series. Applying Markov at \(u=1/16\) and both signs gives failure at most \(2e^{-d/512}\), and \(2a^2e^{-128}<1\). The sign characters form an orthogonal basis by cancellation under translation. Thus the symmetric Cayley walk \(H\) has norm at most \(1/16\) on mean-zero vectors.

Begin with the complete uniform walk with loops on \(a\) vertices, degree \(a\). Edge ports are labelled and paired by reversal, an involution. Given such a walk \(G\), pair length-two ports by reversing two-step walks, yielding the permutation matrix \(P\) on vertices times \(a^2\) ports. Take the new walk \((I\otimes H)P(I\otimes H)\) of degree \(d^2=a\), with ports the choices of the two generator indices, reversed for the return walk. It is symmetric. On the subspace constant on each vertex's ports the compression of \(P\) is \(G^2\). For a mean-zero unit vector, decompose its image after the first small walk into its port-constant part of norm at most one and orthogonal part of norm at most \(1/16\). If \(G\) has absolute nontrivial norm at most \(1/2\), the absolute quadratic form after the entire step is at most \(1/4+2/16+1/256<1/2\). This proves the invariant, initially true with norm zero. Vertex counts grow by \(a^2\) per step.

Take the bipartite double cover to remove loops. Its normalized matrix has off-diagonal blocks \(G,G\), hence eigenvalues \(\pm\lambda_i(G)\). Its second largest eigenvalue is at most \(1/2\). For a set of size \(s\) in a graph of size \(v_0\), subtract the mean of its indicator and apply \(I-G_{\rm cover}\). The quadratic form equals the boundary divided by the degree, and is at least \(s(1-s/v_0)/2\). Duplicate every edge. This gives a loopless multigraph of degree \(b=2a\) and expansion at least \(b/4\).

Replace each vertex by a cycle of \(b\) ports, in an order consisting of two identical lists of incident original edges. Join paired ports externally, one per port. The result is cubic. For a set of \(s\le bv_0/2\) ports with boundary \(q\), let \(P_0\) count partially occupied cycles and \(U\) the cycles occupied by a majority, breaking ties arbitrarily. Then \(2P_0\le q\). Rounding to whole cycles changes at most \(bP_0\) ports and hence at most that many external boundary edges. Consequently
\[
 (b/4)\min(|U|,v_0-|U|)\le q+bP_0,\qquad
 s\le b\min(|U|,v_0-|U|)+bP_0\le(4+5b/2)q.
\]
For the second inequality use the rounded set or its complement and \(s\le bv_0-s\). A nontrivial cut of size at most two would either use only whole cycles, impossible by base expansion, or split exactly one cycle in one interval and have no external crossing. In that case duplicate ports on the split cycle must have equal membership since their other ends are on the same unsplit cycle. No nonconstant cyclic bit string of period \(b/2\) has just two transitions. This proves edge connectivity at least three. Orient edges by an enumeration and use one unit charge to finish the explicit construction.

## 7. Random fixed-width formulas

We prove (6) with high probability from a deterministic small-set condition. Clauses are indexed, including any repetitions. Write \(N(A)\) for the variables in a set \(A\) of clauses. Require for some \(s=\lfloor\gamma n\rfloor\)
\[
              |N(A)|\ge 3|A|/2\quad(1\le |A|\le2s).           \tag{7}
\]
Use \(\delta=\gamma/4\) and \(D=\lfloor\delta n\rfloor\). Assume \(n\) large enough that \(D\ge k\) and \(s/2>D\).

### A local reduction, with its rank accounted for

We include the matching argument of [Conneryd, §3](https://arxiv.org/pdf/2610.40397) to specify precisely which monomials survive. For \(|T|\le D\) maximize
\[
             d_T(A)=|A|-|N(A)\setminus T|,\qquad |A|\le2s.
\]
The empty set gives zero and (7) makes every set of size at least \(s\) ineligible for the maximum. The function is supermodular, since neighborhood size outside \(T\) is submodular. Two maximizing sets have admissible union and intersection, so both are also maximizing. Write \(A_T\) for the largest maximizer. We need the following facts.

* If \(T\subseteq T'\), then \(A_T\subseteq A_{T'}\). Indeed \(d_{T'}-d_T\) is increasing with inclusion. For \(A=A_T,B=A_{T'}\) supermodularity gives \(d_T(A)+d_{T'}(B)\le d_T(A\cap B)+d_{T'}(A\cup B)\). Both right-hand terms must attain their maxima.
* If \(U\subseteq T\cup N(A_T)\), \(|U|\le D\), then \(A_U\subseteq A_T\). For \(A=A_T,B=A_U\), the difference \(d_U(B)-d_U(A\cap B)\) is at most \(d_T(A\cup B)-d_T(A)\), since \(U\cup N(A\cap B)\subseteq T\cup N(A)\). The former is nonnegative and the latter would be strictly negative for a proper enlargement of \(A\).
* For \(A=A_T\subseteq B\), \(|B|\le2s\), the clauses in \(B\setminus A\) have distinct representatives outside \(T\cup N(A)\). Indeed every subset \(J\) of them has at least \(|J|\) such neighbors by \(d_T(A\cup J)\le d_T(A)\). To recall the matching proof, take a maximum matching. From an unmatched clause follow unused edges to variables and matched edges back. If any reached variable is free one can augment, and otherwise the reached clauses outnumber their neighboring variables, impossible. Set the representatives to satisfy their own clauses. This assigns no variable of \(T\cup N(A)\).

For a clause set \(B\), let \(J_B\) be the Boolean-ring ideal generated by its falsity bits. Use a degree-first total monomial order with lexicographic tie break. A monomial is reducible if it leads some nonzero element of \(J_B\). Subtracting such elements in descending order yields a unique linear remainder \(R_B(p)\) on irreducible monomials, since the difference of two remainders cannot lead an ideal element. The degree cannot increase. For a monomial on a set \(S\supseteq N(B)\) reducibility can be witnessed inside \(S\) by setting all other bits to zero. Thus \(R_B(p)\) uses only variables of \(p\) and \(N(B)\).

For \(A=A_T\subseteq B\) as above, \(R_A\) and \(R_B\) agree on polynomials supported on \(T\cup N(A)\). A leading monomial there, reducible modulo \(J_B\), stays leading under the representative assignment, which maps \(J_B\) into \(J_A\). Other terms either stay smaller, disappear or drop degree. The reverse reducibility implication follows by inclusion. Support locality and uniqueness prove agreement.

Set \(R(x_T)=R_{A_T}(x_T)\) for squarefree monomials \(x_T\) of degree at most \(D\), extending linearly. For an input clause with variable set \(T\), \(A_T\) contains the clause, since adding it would otherwise increase \(d_T\). Every monomial of the input can be reduced using \(A_T\) by monotonicity and agreement. The input is killed. For \(|T|<D\), put \(T'=T\cup\{i\}\), \(B=A_{T'}\). Every term of \(x_iR(x_T)\) has support inside \(T'\cup N(B)\) and degree at most \(D\). The second fact and agreement allow reduction of each such term with \(B\). Since the initial reduction is congruent modulo \(J_B\), this gives
\[
                    R(x_i R(x_T))=R_B(x_ix_T)=R(x_ix_T).
\]
It follows that \(C_D\subseteq\ker R\). If \(|N(A)\setminus T|\ge|A|\) for all admissible \(A\), a matching satisfies \(A_T\) outside \(T\). Such a restriction fixes \(x_T\) and kills \(J_{A_T}\), so \(x_T\) cannot lead any element of that ideal. Therefore \(R(x_T)=x_T\).

Join variables sharing a clause in a graph. Require that chosen variables have pairwise distance greater than \(2R_1\), with \(R_1=2k\). For each connected component of a nonempty admissible clause set \(A\) (connect clauses sharing a variable), write \(a\) for its number of clauses. Its variable union is connected and has at most \(ka\) vertices. If it contains at least two chosen variables, disjoint balls inside this union, as in §5, show it contains at most \(ka/(R_1+1)\le a/2\) chosen variables. If it contains just one, (7) and integrality give at least \(a+1\) variables. In either case at least \(a\) remain available. Components have disjoint neighborhoods. All such \(x_T\) therefore survive independently.

### Probability estimates

Let \(M=\lceil\Delta n\rceil\). A fixed assignment satisfies all clauses with probability \((1-2^{-k})^M\), so by the union bound satisfiability has probability at most \(\exp(n\ln2-n)\). For (7), union bound over \(a\) indices and a containing set of \(j=\lfloor3a/2\rfloor\) variables. Its probability contribution is at most
\[
 \binom Ma\binom nj(j/n)^{ka}
     \le [C_{k,\Delta}(a/n)^{k-5/2}]^a.
\]
Indeed \(\binom xy\le(ex/y)^y\) by expanding \((1+y/x)^x\), \(a\le j\le3a/2\), and a random distinct \(k\)-set lies inside with probability at most \((j/n)^k\). Choose \(0<\gamma<1/4\) so the bracket is at most \(1/2\) for \(a\le2\gamma n\). For \(a\le\sqrt n\) sum a geometric bound with ratio tending to zero, and above that sum the \(2^{-a}\) tail. This proves (7) with probability tending to one.

For (6) we need only a **linear total** of ordered variable pairs at distance \(\le2R_1\). A shortest path of length \(j\ge1\) uses distinct variables and distinct witnessing clauses, since reusing a clause would give a shortcut. For an upper bound, count all labelled paths with these distinctness conditions, whether shortest or longer. There are at most \(n^{j+1}M^j\) choices and each has probability \([k(k-1)/(n(n-1))]^j\), giving expectation \(O(n)\) for the sum through this fixed length. Its variance is \(O(n)\) as well. Disjoint clause index sets give independent events. For two paths sharing an index, fix their equality pattern among variables and among clause indices. With \(u\) distinct variables, \(a\) distinct clauses and \(e\) distinct required incidences, there are \(O(n^{u+a})\) labellings of probability \(O(n^{-e})\), by independence across clauses and sampling without replacement inside each clause. The incidence graph is connected, so \(e\ge u+a-1\). Each covariance is bounded above by the joint probability and there are only constantly many patterns. This proves the variance assertion. By Chebyshev, including the \(n\) diagonal pairs, the total is at most \(C n\) with probability tending to one for a fixed \(C\).

Use the \(n\) variables as degree-one factors and precisely these ordered pairs as conflicts. The matching argument proves independence, so §4 gives (6) simultaneously for every choice of signs on this incidence structure. The separate unsatisfiability estimate concerns the sampled signs. This completes the lower bounds.

## 8. A larger linear extension budget suffices for subexponential size

Here is an upper bound using only ordinary resolution with weakening and binary Boolean definitions. It helps distinguish a genuine extension threshold from a limitation of the restriction-rank calculation.

Represent trits by two bits as in §5 and always derive range clauses. A constant-size Boolean circuit computes addition modulo three on valid inputs, with arbitrary fixed output conventions on invalid ones. For example form the OR of pair indicators with the desired output bit, using binary AND, OR and NOT, and expand AND by De Morgan. Negation of a trit swaps its bits. A relation on constantly many trits is represented by all clauses excluding falsifying bit patterns. Range and addition tables follow from gate definitions and input ranges by truth tables. In general, on \(l\) bits, every entailed ordinary clause can be derived in \(O(2^l)\) lines. Fix the bits falsifying the target and branch on every other bit. At each leaf weaken a falsified premise to the clause excluding that complete assignment. Resolve back to the target. Ignore tautological targets. This also justifies every bounded-table inference below, even when its premises were derived using more variables.

**Permutation lemma.** Given two orders of \(L\) labelled trits (the labels can carry repeated or correlated values), introduce running sums of both orders with initial value zero. Let \(b\ge2\). Equality of the two final sums has an ordinary resolution derivation with
\[
 O\big(L\,2^{O(1+\lceil\log_b L\rceil)}\big)
 \quad\text{extension bits and}\quad
 O\big(L\,2^{O(1+\lceil\log_b L\rceil)}\big)\,2^{O(b)}
 \quad\text{lines}.
\]
All constants in this lemma are absolute. Empty sums use constants.

**Proof.** For \(L\le b\) use the table argument on \(O(b)\) bits. Otherwise let \(r=\min(b,\lceil\sqrt L\rceil)\). Split both lists into \(r\) consecutive nearly equal blocks. Put a labelled entry in cell \((i,j)\) if it lies in first block \(i\) and second block \(j\), choosing the same internal order for that cell in both readings. Define each cell sum \(z_{ij}\) by a running sum. Read a row in increasing column order and a column in increasing row order. Recursively prove that the original order of each first block and its row reading have equal sum, and do the same for second blocks and column readings. These are \(2r\) subproblems of total length \(2L\).

For clarity, the following details make these comparisons local.

1. For a concatenation, the running total after a segment equals the running total before it plus that segment's own sum. Derive the analogous identity for each partial segment by moving one position using the two addition tables, the preceding identity, and associativity on three trits. Each step is a constant-size truth table. Inducting on segment boundaries then equates the original total with the running sum of the segment totals. This costs linear work in entries plus segments. Use this for the original blocks and for the grouped readings with their shared cell sums. Equal lists of summands give equal running sums by the same local argument.
2. It remains to compare the sum of row totals and the sum of column totals of the matrix \(z\). Define \(c_{ij}=\sum_{\ell\le i}z_{\ell j}\), \(W_i=\sum_{j=1}^r c_{ij}\) and \(U_i\) the running sum of row totals through row \(i\), all by addition chains. Derive \(W_i=U_i\) from \(W_{i-1}=U_{i-1}\). Only the two successive vectors of column partial sums, the current row of cells, their three summing chains and the update of \(U_i\) are needed. These have \(O(r)\) bits including gate internals. The implication follows by adding \(c_{ij}=c_{i-1,j}+z_{ij}\) over \(j\) in \(\mathbb F_3\), so the table argument applies. The base is zero. At the last row \(W_r\) sums the column totals. The argument has no truth table on \(r^2\) bits.

The nonrecursive work uses \(O(L+r^2)=O(L)\) new bits and \(O(L)2^{O(b)}\) lines. If \(L>b^2\) the largest subproblem has length \(\lceil L/b\rceil\). If \(b<L\le b^2\) it has length at most \(b\). Thus the height is \(O(1+\lceil\log_b L\rceil)\), and the total length at level \(j\) is at most \(2^jL\). Summation proves the bounds. All definitions are acyclic because they only compute sums of designated inputs, partial sums, and previously defined sums. \(\square\)

Apply the lemma to the \(2m\) signed incidences, ordered first by vertex and second by edge. The one-hot inputs give the two-bit values directly by keeping the indicators of 1 and 2. Vertex constraints and ranges on constantly many bits imply each vertex total equals its prescribed charge. The edge order consists of inverse pairs, each summing to zero. The segment identities force the first total to be the nonzero total charge and the second to be zero. Their proved equality yields contradiction. With \(b=\max(2,\lceil(2m)^\epsilon\rceil)\), the height is bounded in terms of \(\epsilon\). This proves part 3. The same recurrence with \(b=\lceil\log_2 L\rceil\) (at least two) gives polynomial size with \(L^{1+O(1/\log\log L)}\) bits. The recurrence does not prove polynomial size with \(O(L)\) bits.

## 9. Six adversarial passes and the limits of the result

1. **Characteristic check.** Adding ordinary mod-2 vertex equations cancels every edge twice and leaves the false constant for odd charge. Each local affine equation follows from its bounded-width CNF in constant size. Indeed on the constantly many local bits, branch on all bit values, weakening a violated clause at a bad assignment and using semantic containment at an assignment satisfying the equation to obtain the desired disjunction with the assignment-exclusion clause. Resolve the branch bits. For syntactic parity proofs the same assignment case follows by taking the affine linear combination of the assumed bit equalities under their common exclusion context, using the Boolean axioms. Add the vertex equations in a chain. This costs \(O(v)\) lines at bounded degree. For one-hot mod-3 over \(\mathbb F_3\), use \(X_{e1}+2X_{e2}\) and the identical syntactic argument. The repair is to work across characteristics. A nonzero \(\mathbb F_4\) coefficient does not change characteristic.
2. **A cover of the input sheets is cheap.** Every unsatisfiable CNF already gives such a cover, here with \(O(n)\) sheets. The two clauses \(x=0,x=1\) cover the Boolean line by their falsifiers but miss both nonbinary elements of \(\mathbb F_4\). The empty conclusion captures them. Hence binary soundness alone cannot transport a full cover to the extension field. The repair is the Boolean crossing union (5), measured by a quotient on the input bits.
3. **A large width or a large list is insufficient.** The two sibling sheets \(x_1=\cdots=x_{T-1}=0,\ x_T=i\), \(i=0,1\), cover a rank-\((T-1)\) sheet. This attains the one-step rank loss. Also the \(2^s\) different rank-\(T\) sheets obtained by varying the last \(s\) fixed bits all fit in a single rank-\((T-s)\) sheet. Their indicator sum equals the latter indicator, and duplicating any term cancels it. This defeats arguments charging formal occurrences or distinct terms without geometry. Equations (2) and (5) survive cancellation. Essentiality matters because an irrelevant second parent may have any rank. With unbounded semantic fan-in the original clauses imply the empty clause in one step.
4. **A nonzero weight may already be derivable.** The consistent axiom \(x=0\) derives \(x\), which is a nonzero function vanishing on its satisfying sheet. Ordinary nonvanishing gives no contradiction. Conversely \(1\notin C_D\) alone supplies no useful near-full dimension bound, as the axioms \(x_i=0\) for all \(i\) leave just constants. Use \(H_K\) and actual surviving bases. For mod-3, a bridge makes two frequencies differing by a bridge gradient equivalent, while a two-edge cut can identify single-edge frequencies. This is why the packing proof checks the small cuts. For random CNFs a bound on maximum variable degree by a fixed constant is unnecessary.
5. **Naive gate substitution has unbounded degree.** The OR of \(l\) independent bits has multilinear degree \(l\), since \(1-\prod_i(1-x_i)\) contains the full monomial. Even dropping a single gate coordinate can reduce a sheet's codimension by one, as \(y=0\) projects onto the entire original cube. The gate lemma and the loss of up to \(t\) in (4) handle both issues. The permutation lemma rules out extending an exponential bound to every linear budget. The proof leaves the best constant and the exact polynomial-size gate threshold open.
6. **Trying to read more from the approximation.** The sound inference from \(x=0\) and \(x=1\) to false is destroyed if both falsity polynomials are replaced by zero with no common support restriction. Equation (3) uses exact agreement on a single support and has a three-factor degree cost. For XORs of many products a crossing need not be a single affine half, so (5) is only for linear clauses. Nor can one allow arbitrary succinct ANDs of input clauses with semantic inference and retain hardness. Build their conjunction by binary steps and infer false. The simultaneous low-degree approximation claim then says the joint error cannot have a cheap cover. It gives no lower bound on the number of such unrestricted conjunction gates.

## 10. Reproduction and scope

The adjacent `probe_seam43q.py` uses integer bitsets, finite-field arithmetic and exact counting. The two invocations from the repository root are

```sh
p=rhofloor/sketches/blueprints/seam_43q_res_xor_tseitin_and_random_cnfs_via_2609_2610/probe_seam43q.py
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B "$p")
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -O -W error -B "$p")
```

The finite checks audit local mechanisms and counterexamples. They include all 7,546 ordered essential splits on three bits, 248 extension chains, 7,177 frequencies on an irregular test graph, 130 monomials in the matching reduction, 29,160 permuted lists and all 1,024 symmetric conflict relations with diagonal on five factors. In particular no small graph is used as evidence for an asymptotic expander estimate. The proof of Theorem A is in §§2–8. No claim is made for ordinary mod-2 Tseitin hardness, unrestricted extended resolution, or a separation of complexity classes.
