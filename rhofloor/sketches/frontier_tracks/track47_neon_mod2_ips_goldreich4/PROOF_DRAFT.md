# Track 47 proof draft

The numbers below refer to [the capstone table](BRIEF.md). All vector spaces and index sets used for ranks are finite dimensional or finite, respectively. All polynomial arithmetic in the last two sections takes place in the canonical Boolean ring over the field of two elements. Its basis consists of squarefree monomials \(X_M\). Multiplication takes unions of supports. A polynomial is determined by its evaluations on the cube.

## 1–10. Substituting products at a prefix cut

Fix a cut of the original bits with assignments \(a\in A,b\in B\). Partition the t gates according to their read side, with sizes l and r. The left exponents i range over \(\{0,\ldots,d\}^l\) and the right exponents j over \(\{0,\ldots,d\}^r\). Write
\[
 U((a,i),b)=\prod_h z_h(a,b)^{i_h},\qquad
 V((b,j),a)=\prod_h w_h(b,a)^{j_h}.
\]
The hypothesis `ExtCut` supplies the coefficient matrix H with border factor rank at most W and the evaluation identity
\[
 M(a,b)=\sum_{i,j} H((a,i),(b,j)) U((a,i),b)V((b,j),a).
\]
For a width-W read-once program, the states at the cut give W products of a prefix and suffix. Taking coefficients on each side gives the indicated factorization. For a deformation, taking coefficients is linear and the same cut yields the border version. Lean starts with this coefficient condition. It uses `hasFactorRank_of_hasBorderFactorRank` on the finite matrix H to obtain actual factors L and R indexed by states k.

For a left gate \(z=(u(a)+s(b))(v(a)+w(b))\) the first factor to exponent e has expansion
\[
 (u+s)^e=\sum_{i=0}^d u^{e-i}\binom ei s^i.
\]
Terms with i greater than e have zero binomial coefficient, using truncated natural subtraction in the exponent. Thus all powers through d together cost d+1 right functions. The second affine factor gives another d+1. The product has a factorization indexed by pairs. Across l gates, distribute products of sums using one choice of pair per gate. The resulting bound for U is \(p=((d+1)^2)^l\), and the reversed argument gives \(q=((d+1)^2)^r\) for V. This only requires that the functions split by side, so no restriction on the affine coefficients is needed. A pure product \(u(a)s(b)\) instead uses one right function per exponent, reducing the two bounds to \((d+1)^l,(d+1)^r\).

For each k, summing \(L((a,i),k)U((a,i),b)\) over i changes only the left factor of a p-term decomposition. The corresponding sum for R and V has rank at most q after transposition. Multiplying these two matrices entry by entry takes at most pq terms. Distributing and summing over k gives M and costs at most Wpq. This proves rows 1–2, including l or r zero.

In a linear IPS identity substitute the prescribed gate values. Each multiplier of a defining difference is multiplied by zero. The remaining coefficient C times the base polynomial equals one at every assignment. At d=1 the cut argument at each original prefix gives the imported `AnyOrderRoABP` condition at width \(W4^t\). Apply the imported S₃ and S₄ theorems with their injectivity, frozen input and nonvanishing hypotheses. In order of rows 4–7 the strict thresholds are \(2^{41},2^{85},2^{28},2^{61}\).

For S₅ take the diagonal reciprocal matrix with arguments \((x,c,z,R,R)\). The same cut calculation supplies its factorization. With the stated nonzero cubic and denominator conditions, `semaevS5_inv_evalMatrix_factorRank_lb` bounds that factor count below by
\[
 \min\{\lfloor(\max(a-3,0)+40)/41\rfloor,\lfloor(b+7)/8\rfloor\}
\]
where a,b are the two cardinalities. Substitution of the two pairs of lower bounds \(2^{51}\) and \(2^{104}\) gives the strict thresholds \(2^{45}\) and \(2^{98}\), respectively. This step requires the indicated cut.

## 11. Simultaneous freezing

Give each side a vector of t pairs of b-valued labels. For a product of split affine forms the labels encode the two local contributions. The gate rule requires only that equal local pairs and equal earlier outputs imply equal current outputs. There are at most \(b^{2t}\) label vectors on each side. The sum of fiber sizes is the size of the side. Taking a largest fiber on each side retains at least the reciprocal fraction on each. On their product, induction in the gate order proves equality of all outputs to those at a single representative pair. If a side is empty, choose arbitrary output constants. At the frozen assignment specialize the assumed width-W border matrix to exact factor rank and restrict its rows and columns. No degree estimate is needed.

This is a per-side result. On three distinct two-bit labels on each side, the product \((1+a_0+b_0)(1+a_1+b_1)\) tests equality over the binary field. An all-one rectangle has at most one pair. An all-zero rectangle has disjoint label sets and hence at most two pairs. Thus an area fraction of one quarter cannot be guaranteed for one gate on arbitrary rectangles.

## 12–18. Filtered PC and static membership

In a commutative ring with designated scalar constants and variable generators, `Low d` means representability at degree at most d. Constants have degree zero, variables one, addition takes a common bound, multiplication adds bounds and weakening increases a bound. Membership is a property of the resulting element, permitting cancellation and quotient identities. `QuadDepth` starts with the variables and iterates the degree-two filtration. An arbitrary number of values may occur at each level.

Suppose a ring map preserves designated scalars and sends each source generator to degree at most b. Induct on the five filtration rules to obtain degree at most bd after mapping any element of degree at most d. Applying this to the identity map at successive layers gives \(b=2^\Delta\). Extension equations that vanish under the map cost no derivation. Any remaining starting equation must map to a base equation. For standard free polynomial extensions the map is substitution of the recursively expanded gates. Additional Boolean relations require zero images in the base quotient.

The dynamic rules are initial equation at the budget, zero, addition, scalar multiplication and multiplication by one variable from a premise of degree at most D−1. If p is derived and has degree at most d and q is representable at degree at most e with d+e within the budget, then qp is derived within that budget. Induct on q's representation. For a product first multiply by its right factor, recording the new degree bound, then by its left factor. Addition distributes, scalars and variables are rules, and weakening only enlarges the allowance. This verifies all intermediate lines. Map a dynamic proof by induction, applying this multiplication lemma at a variable step with bounds bd and b. The static proof instead maps a sum of products term by term with both factor budgets multiplied by b.

For numerical transfer, represent a variable in the mixed-radix quotient by the corresponding shift of one. Multiplication by this element is the imported digit shift by `varMul_polyMul` and the unit law. Multiplication by a box constant is coefficient scaling. The shift increases total degree by at most one. In a coefficient above the new bound the top-digit contribution has an input index at least as large in degree, and a predecessor, when present, has degree exactly one less. Both coefficients vanish. Induction on `Low` bounds the degree of a product with any box polynomial of bounded degree. Apply this to the unit. A second induction now sends the dynamic rules to `TotalDegPC`, allowing a larger budget. The imported literal floors prohibit budgets 45,89,41,74 in rows 14–17 respectively. At depth one this forces \(2D\) strictly above the corresponding number. Finally the binary encoding of four bits ranges from zero to fifteen, with distinct residues modulo 31. Direct enumeration gives the unique fiber at five.

## 19–23. Reduction of tensor invariants

### Primitive pivots and matrix kernels

For a rational subspace V let \(\overline V\) consist of reductions modulo two of its integral points. Addition of lifts and multiplication by an integer representative of a scalar show this is a binary subspace. Clearing odd denominators leaves residues unchanged, so these are also the residues of all vectors in V integral at two.

Assume V is nonzero. Choose a nonzero vector and a coordinate where it is nonzero. Multiplying by the product of the coordinate denominators gives an integral vector still nonzero at that coordinate. Among all such integral vectors in V choose one minimizing the absolute value there. If every coordinate were even, division by two would contradict minimality. Choose an odd coordinate j of this primitive vector. This implements removal of the common power of two without a valuation library.

Let W be the kernel within V of projection to j, viewed in the ambient space. It is proper and its dimension is at least dim V−1 by rank-nullity. Its reduction is a proper subspace of the reduction of V, since it vanishes at j and the chosen vector has a nonzero residue there. Induction on dimension proves \(\dim\overline V\ge\dim V\). The zero case is immediate. Applying this lemma to the annihilator of r independent vectors in dimension d supplies at least d−r independent residues. For an integral matrix, reducing integral vectors in the rational kernel lands in the binary kernel by compatibility of integer sums and products with reduction. Rank-nullity on the common column dimension proves row 19.

### Slice rank

Lean uses the minimum total codimension of a product of linear subspaces on which the tensor's multilinear pairing vanishes. The minimum is attained because the zero spaces work and the costs are natural numbers. The mode family is nonempty, so evaluation at the zero tuple is zero. This definition is equivalent to counting slices in finite dimension. Indeed, annihilating the single-mode linear factors of a slice decomposition gives a vanishing product with no larger cost. Conversely choose bases extending bases of the vanishing subspaces. In the coordinate expansion of the multilinear form, coefficients using only subspace coordinates vanish. Assign every remaining term to its first complementary coordinate, after fixing an order of modes. Grouping by that mode and coordinate uses at most the total codimension in slices. This equivalence explains the definition. The Lean proof works entirely with the minimum.

Take a rational minimizing family. Reduce the integral points of each member by the primitive pivot lemma. Every tuple in the reduced product lifts to an integral tuple of the original product. Its pairing with the integer coefficient array is an integer zero in the rationals and hence zero modulo two. The reduced family is a witness whose total codimension has not increased. This works for arbitrary unequal mode sizes.

After reduction of \(\Delta_3(d)+2G\), the pairing is exactly \(\sum_i x_i y_i z_i\). For vanishing subspaces U,V,W choose x in U of largest support S. Projection of U onto S is injective, since adding a nonzero vector vanishing on S strictly increases the support. Hence \(|S|\ge\dim U\). The map sending y in V to the functional \(z\mapsto\sum_i x_i y_i z_i\) lands in the annihilator of W of dimension d−dim W. Its kernel injects into coordinates outside S, as testing against single-coordinate vectors proves. Rank-nullity gives \(\dim V\le d-\dim W+d-|S|\), so the total codimension is at least d. By row 21 the rational lift has at least this rank. The little CW form used here is
\[
 \sum_{j\ne 0}(x_0 y_j z_j + x_j y_0 z_j + x_j y_j z_0).
\]
It vanishes when each input lies in the kernel of projection to zero. Each kernel costs at most one. For d at least four the two bounds are strict in the indicated order.

For ordinary CP rank the odd parity table is half the difference of the cubes of (1,1) and (1,−1) over the rationals. Over the binary field the entry is i+j+k, giving three pure summands. A zero-term or one-term expression is impossible over either field since the first matrix slice has nonzero determinant. Both binary slices are invertible. If there were two binary pure summands, neither first-mode coefficient could be zero on either slice, since that would leave a single rank-one matrix. Every such coefficient must therefore be one, forcing the two slices to coincide. Their (0,0) entries differ.

## 24–26. Chained extensions of mod-3 Tseitin

An odd finite set splits into two complementary predicate fibers whose cardinalities add to an odd number. One is odd. Repeating on any finite family by induction gives a nonempty odd subset on which every predicate is fixed. The degree proof uses an independent restriction argument.

Let T be the union of the direct original input coordinates of all gates. Agreement on T forces equality of every gate value by induction on gate index. In a degree-D extended certificate fix an arbitrary assignment a to T and specialize the gate variables to the resulting constants. In every monomial each original factor remains a variable and each gate factor becomes a constant. The projected multipliers retain degree at most D−2. On original assignments agreeing with a, the first block of pins evaluates to the base pins and all remaining pins vanish by `GateLift`. Evaluating the certificate identity thus gives a restricted base identity of the same budget.

Glue the restrictions inductively. For a coordinate i with restricted multipliers \(q_0,q_1\) use \((1+x_i)q_0+x_iq_1\) separately for each base pin. At either value of the coordinate the correct identity holds. Each gluing step costs at most one degree. At the empty restriction, equality on the cube gives equality of Boolean polynomials. Thus a base certificate would exist at budget \(D+|T|\). The union bound gives \(|T|\le2st\). The imported expander theorem for n ≥ 2, unbalanced charge and the specified edge expansion forbids that degree when \(3c_{den}(2st+D+1)<c_{num}n\).

There is also a different argument without sparsity for a sequential chain. Substitute the last gate polynomial of degree at most two. The degree of a substituted monomial is at most its original cardinality plus the indicator that it contains the last variable. This follows by induction on its set of variables. Boolean multilinearization ensures at most one occurrence. Evaluation gives the old identity with the new multiplier degree at most one higher. Repeat for t gates. The imported theorem applies at D+t, proving row 26. Neither argument gives degree robustness under additional arbitrary dense parity constraints.

## 27–31. Majority, closure and degree

Let each pin i select a set \(A_i\) of five inputs. Write N(U) for the union over i in U. The expansion assumption is \(15|U|\le4|N(U)|\) whenever \(|U|\le s\). For a target y the polynomial of pin i is the sum of the elementary squarefree polynomials of degrees three and four on \(A_i\), plus \(y_i\). At input weight w these elementary polynomials count the triples and quadruples of ones modulo two. Evaluating \(\binom w3+\binom w4\) at w from zero through five gives 0,0,0,1,1,1. Thus the pin vanishes precisely when the majority equals its target. Every monomial is internal to the pin and has degree at most four.

### Closure and peeling

For input coordinates A, minimize
\[
 \Phi_A(U)=8|N(U)\setminus A|-29|U|
\]
over pin sets of size at most \(\lfloor s/2\rfloor\), taking a largest minimizer C(A). Let \(V(A)=A\cup N(C(A))\). The empty competitor has score zero. Every set of size at most s with nonpositive score has size at most \(8|A|\), since expansion gives \(30|U|\le8|N(U)|\le29|U|+8|A|\).

Suppose \(16|A|\le s\). For any disjoint nonempty addition W of size at most half the cutoff the score increment is \(8|N(W)\setminus V(A)|-29|W|\). If it were nonpositive then the union, initially of size at most s, would by the previous bound have size at most half the cutoff. This contradicts the largest-minimizer rule. In particular a pin whose five variables lie in A belongs to C(A).

If \(A\subseteq V(B)\) and \(16|B|\le s\), put U=C(A), V=C(B) and W=U minus V. The increment for adding W to their intersection with input set A is nonpositive by minimality of U. Since \(A\cup N(U\cap V)\subseteq V(B)\), the increment for adding W to V at B is no larger. Strict outside expansion forces W empty. This proves both monotonicity and footprint absorption.

For W outside C(A) put X=N(W) minus V(A). Count incidences on X, giving one extra count to a variable belonging to just one pin of W. Every variable in X is counted at least twice. If every pin had at most two private variables in X, the total count would be at most \(5|W|+2|W|\). This contradicts \(8|X|>29|W|\). Choose a pin i with at least three such private variables F. Setting all of F to \(y_i\) forces the correct majority and leaves all other remaining pins and the footprint unchanged.

### Leading relations and reduction

Order the squarefree monomials by cardinality, breaking ties by a fixed numbering of the finite set. The Lean key is cardinality times the total number of monomials plus that number in the enumeration. A leading relation for M on U expresses \(X_M\) on the solutions of U as a sum of strictly smaller monomials. A polynomial is normal if none of its monomials has such a relation.

For M in the footprint, use the private variables of the pin above. Substitution leaves M fixed. Each smaller term is unchanged, zero, or loses variables and hence decreases in the order. The substituted relation holds on the solutions with i removed, because fixing its private variables sends each such solution to an old solution. Induct on the number of extra pins to prove row 28.

For any U and region V containing its neighbors and M, there is a normal representative of M supported inside V of degree at most the cardinality of M. If there is no leading relation take M itself. Otherwise set the variables outside V to zero in a leading relation, preserving M and every pin in U. Recursively replace each smaller surviving monomial by its representative. The order decreases strictly, and cancellation in a sum only removes support. A normal polynomial vanishing on all solutions must be zero. Otherwise remove its largest monomial. In characteristic two the remaining sum expresses that monomial on all solutions, contradicting normality.

Choose the representative \(r_M\) on C(M) with region V(M). Define \(R(p)=\sum_{M\in\mathrm{supp}(p)}r_M\). Additivity follows coefficient by coefficient from the imported `DualLinear` evaluation rule. For the empty monomial the size bound forces empty closure. Agreement on all cube points gives \(R(1)=1\).

Suppose \(16|A|\le s\), every M in p lies in V(A) with \(16|M|\le s\), and p vanishes on the solutions of C(A). Absorption gives \(C(M)\subseteq C(A)\). Each term of \(r_M\) remains normal there by row 28, since the added pins number at most half the cutoff. Therefore R(p) is normal there, and it agrees there with p. Normal uniqueness gives R(p)=0.

For a pin shift \(X_M f_i\) use \(A=M\cup A_i\). It contains all required monomials and the closure includes i. Thus the shift reduces to zero if \(16(|M|+5)\le s\). The empty coefficient of R gives a normalized binary dual. Expanding any static multipliers with degree plus four at most D into monomials shows that a certificate for one would make R(1)=0. The same shift statement in fact covers multiplier monomials up to size D.

For multiplication by a variable \(x_j\), apply the vanishing criterion to \(x_j(X_M+r_M)\) with \(A=M\cup\{j\}\). Monotonicity places C(M) inside C(A), so the polynomial vanishes there. Its terms lie inside V(A) and have degree at most \(|M|+1\). It follows that \(R(x_j X_M)=R(x_j r_M)\). Sum over M to obtain \(R(x_j p)=R(x_jR(p))\) for every p of degree at most D under the advertised cutoff. Hence the kernel is preserved even for a variable multiplication whose premise and result both have degree D. Zero, addition and the initial equations preserve the kernel as well. These operations suffice for scalar combinations over the binary field. Induction rules out a dynamic derivation of one.

### Stretching existence

Set \(C=(4\cdot24^5)^4\). Assume \(m\ge5\) and \(Cs\le m\). Independently draw five coordinates with replacement for each of m+1 pins. For r pins, \(1\le r\le s\), put \(k=\lfloor15r/4\rfloor\). The event that the r pins draw only from a fixed k-set has exactly
\[
 k^{5r}m^{5(m+1-r)}
\]
outcomes. Union bounding over both sets gives a fraction at most
\[
 \binom{m+1}r\binom mk(k/m)^{5r}.
\]

For completeness the elementary binomial estimate used in Lean follows from \(j!\ge2^{j-1}\) for positive j, by induction. Expanding \((n+1)^n\), the j-th term for positive j is at most \(n^n/2^{j-1}\), by the falling factorial formula. Summing the finite geometric series gives \((n+1)^n\le3n^n\) for positive n. Inductively \(r^r\le3^r r!\), hence \(\binom nr\le(3n/r)^r\) for positive r.

Put \(X=6m/r\) and \(Y=4r/m\). As \(r\le k\le4r\), the fraction is at most \(X^{r+k}Y^{5r}\). We have XY=24, \(4(4r-k)\ge r\), and \(X\ge C\). Thus \(X^{4r-k}\ge(4\cdot24^5)^r\), making the fraction at most \(4^{-r}\). The sum of these bounds is at most one third. Take an outcome outside all events and pad each set of distinct draws to five elements, possible since m ≥ 5. A violating union of r padded pins could be enlarged to a k-set, contradicting the choice of outcome. This proves row 29 with no permutation or collision hypothesis.

Taking \(s=16(D+5)\), there are \(2^m\) possible inputs and \(2^{m+1}\) targets. Some target is absent. The degree obstruction for all targets therefore applies to an unsatisfiable instance. For sufficiently large m one may take \(D=\lfloor m/(16C)\rfloor-5\), giving linear degree.

## 32–33. Four-bit obstruction

The Boolean monomials up to degree two number \(1+4+6=11\). Their support subsets give \(2^{11}\) different polynomials. Evaluation on eight points has only \(2^8\) outputs. Two different supports collide and their sum is a nonzero polynomial vanishing on that set. This proves the immunity ceiling for each balanced fiber.

For \(P(x)=x_0+x_1+x_2x_3\), the polynomial \(P+b\) vanishes on the fiber b and is nonzero at \((b+1,0,0,0)\). Every affine p satisfies \(p(a+c+d)=p(a)+p(c)+p(d)\) since its constant occurs three times. Fix an arbitrary x outside the fiber and write \(w(u,v)=(b+x_1+uv,x_1,u,v)\). All these points are in the fiber. Using \(P(x)+b=1\), one has
\[
 x=w(x_2+1,x_3)+w(x_2,x_3+1)+w(x_2+1,x_3+1).
\]
An affine polynomial vanishing on the fiber vanishes everywhere and is the zero Boolean polynomial. This yields exact immunity two without establishing a degree lower bound for the literal four-input printer.
