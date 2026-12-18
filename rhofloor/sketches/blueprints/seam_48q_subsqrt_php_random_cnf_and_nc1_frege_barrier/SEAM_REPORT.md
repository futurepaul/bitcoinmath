# Seam 48Q · Local matrices, hidden states and the degree of OR trees

Stage 1, 17 December 2026. Research arguments and reproducible binary calculations. No formal verification or priority claim.

## 1. Outcome and conventions

* **A.** Functional PHP with binary OR trees has an exact local radius cutoff. For \(n+1\) into \(n\) and \(D\ge3\), evaluation exists exactly when \(D\le\lceil n/2\rceil\). The obstruction uses a rectangle of pigeons and holes, with one spare multiplication for upgrading a column. The lower direction uses classical matching homology. At five holes and radius three the infimum of growth through three lies in \([11/2,65]\). The lower endpoint uses two small impossibility certificates. The upper endpoint uses a noncommuting binary matrix quotient. Ordinary tree PHP already differs at four holes. Radius three works there without row exclusions.
* **B.** Even without row functionality, the one-step excess test of 47Q works with \(r+O(1)\) spare cell queries in place of \(2r+O(1)\). A separate sparse construction gives growth \(C^a\) through linear radii on width-three and bit PHP. Every starting subspace in the specified filtration of that construction costs \(\exp(\Omega(a))\) for width three. The universal excess test still has the square-root scale.
* **C.** For **any** unsatisfiable input, every scalar moment with nonzero constant term has exponentially large rank across a split in a word. An arbitrary operator representation must have exponentially large simple factors contributing to its starts. Even a bounded-cost sum of hidden computations with arbitrary time-dependent binary matrices incurs exponential growth at fixed hidden width. There need be no Boolean, commutation, group or uniformity laws on a hidden computation. The precise cost includes the number of summands. These tests apply below the square-root scale.
* **D.** On high-density random fixed-width formulas, repairing the odd-XOR constraints requires robust rank in products of the nonlinear errors, for arbitrary representations. We give the explicit tradeoff, including deletion of the largest errors. This does not force constant average normalized rank at small radius.
* **E.** For universal polynomial elimination there is a sharp \(2^h\) worst-case exact cost at binary OR fan-in, even with cancellation. Even matrix numerators and invertible matrix denominators with constant average rank error below \(1/2\) require \(\Omega(2^{h/2})\) degree. The latter uses the classical wrong-modulus dimension argument. It tests agreement on the cube. We distinguish it from consistency on a vector picked after the proof is read.

**Still open here.** No bounded or subexponential growth construction at diverging radius on either requested target, and no general growth exclusion at \(a=n^{1/10}\). No unconditional fixed-depth size lower bound for these targets or separation for logarithmic-depth Frege follows. In particular a radius merely \(\omega(\log n)\) does not by itself meet the available transfer for every fixed depth. See §7.

The reference points are [Xiao v1, §3](https://arxiv.org/pdf/2612.22450v1), 45Q §§2–4 (commit **2b1a014**), 46Q §§2–4 (**a0b0919**) and 47Q §§2–7 (**cbbffa4**). Use finite-dimensional spaces over a field of characteristic two, with the binary field specified where needed. For input letters \(T_i\in\operatorname{End}(V)\), a nonzero starting subspace \(U\) has radius \(D\) if words of length at most \(D\) on it depend only on the set of letters and every input violation polynomial kills it. Each input costs its width \(w_C\le w\le D\). A literal's complement is its falsity bit and the clause violation is the product of those bits. Equivalently we sometimes specify a list of binary polynomial zeros of degrees at most \(w\). All proofs charge degree before reordering. Boolean polynomials equal on the cube have equal multilinear reductions by triangular evaluation on subsets. One can always multiply a zero on the left. On \(\mathcal M_jU\), the span of all words through \(j\) including the identity, commutation and inputs persist with the remaining budget \(D-j\). Write \(R_a=\dim\mathcal M_aU/\dim U\).

The six loops below record both constructions and their failure tests. The nonexistence of a class of evaluations gives no proof upper bound.

## 2. Loop 1 · Maximizing the functional radius and then minimizing growth

### Theorem A, upper cutoff

Use cell letters \(P_{ih}\) with pairwise row and column conflicts zero and \(\sum_h P_{ih}=1\) on \(U\). These are also the consequences needed from the functional width-three encoding. Require the root of each binary row tree by a unit and impose \(\neg y\lor u\lor v,\ y\lor\neg u,\ y\lor\neg v\) at a parent \(y\) with children \(u,v\). Include all row and column exclusions. The clauses give \(yu=u,\ yv=v,\ y=u+v+uv\) on \(U\) through three. Inductively each child is the sum of its descendant leaves there. Their product is zero by substitution one factor at a time using commutation and row conflicts. Thus every tree bit is linear on \(U\), and by moving it to the right the span filtration equals the cell filtration. Conversely these sums implement all the tree clauses given the algebraic identities through three. This argument needs row exclusions.

Let \(t=\lceil n/2\rceil,\ l=n-t+1\). Suppose \(D\ge t+1\) and the stated cell identities hold. For a \(t\)-set \(S\) of columns and any \(l\)-set \(I\) of pigeons,
\[
 \prod_{h\in S}\left(1+\sum_{i\in I}P_{ih}\right)
 =\prod_{i\in I}\left(1+\sum_{h\in S}P_{ih}\right)
 =\prod_{i\in I}\sum_{h\notin S}P_{ih}=0\quad\text{on }U.       \tag{1}
\]
The first two products expand into the same partial matchings of the rectangle, each once. The last requires \(l\) different columns among \(l-1\). The cost is \(\max(t,l)\le t+1\).

Write \(E_h=1+\sum_iP_{ih}\). Multiply the left zero in (1) by one \(E_h\) with \(h\in S\). The two factors at \(h\) reduce to \(E_h\) by idempotence and column conflicts. This **replaces** one factor in a zero of degree \(t\), returning to degree \(t\) each time. Repetition gives \(\prod_{h\in S} E_h=0\). Yet through order \(D\) the coefficient identity on \(U\) is
\[
 \prod_h(1+zE_h)=(1+z)^{n-(n+1)}.                              \tag{2}
\]
Indeed adjoining all \(1+zP_{ih}\) on the left groups by columns into \((1+z)^n\), while the adjoined factors group by rows into \((1+z)^{n+1}\). Each coefficient costs its index, and cancellation is formal triangular recursion. At order \(t\) the right side is one, a contradiction. With \(m>n\) rows the exponent becomes \(n-m\), which need not have an odd coefficient at \(t\). The \(n+1\) case is essential to this last argument as written.

For bit PHP at \(n=2^\ell\) use the \(\ell\)-bit name indicators and width \(2\ell\) collisions. The same upper proof costs \((t+1)\ell\), assuming the input widths fit. It does not give a sharp bit cutoff. Raw unary positives need their actual widths.

### Feasibility and dimensions

The matching degree lower direction is classical. See [Impagliazzo, Pudlák and Sgall, TR97-042](https://eccc.weizmann.ac.il/report/1997/042/) and [Braun v2, §4 and Appendix A](https://arxiv.org/pdf/2609.23015v2). We use the latter's chessboard filling fact over \(\mathbb F_2\). On an \(s\)-by-\(n\) board with \(n\ge2s-1\), the augmented boundary on matchings, deleting one cell at a time and summing, is exact at size \(s-1\). For the finite instances the probe checks this directly. We make no claim that the PC degree threshold is new.

Take basis symbols for partial matchings through \(t\). Multiply by adding a cell, with conflicts zero and repetitions unchanged. Quotient by the relations
\[
    [M]=\sum_{h\ \mathrm{unused}}[M\cup\{(i,h)\}]
     \quad (|M|<t,\ i\ \mathrm{unused}).                       \tag{3}
\]
Every functional on the quotient through size \(s-1\) extends to size \(s\le t\). Indeed on each fixed set of \(s\) rows its old values prescribe the boundary on matchings of size \(s-1\). The next boundary vanishes since the two ways of summing out missing rows give the old value twice. At size one the augmentation can realize any value. Filling gives the extension independently for each row set. Thus no earlier relations are introduced, the empty matching survives, and the dimensions are
\[
 H_0=1,\qquad H_s-H_{s-1}=\binom{n+1}s\big((n)_s-\operatorname{rank}\partial_{s}\big),
\]
where \((n)_s\) is a falling factorial and the boundary here uses exactly those \(s\) rows. Multiplying (3) below the top by one cell gives another such relation, a conflict, or a tautology. Thus multiplication descends from each earlier filtration piece to the next.

Retract the full quotient linearly to its piece through \(t-1\), fixing that piece. Use multiplication followed by this retraction as each endomorphism. Starting through \(j=t-D\), only the very last of \(D\) steps can see the retraction. All ordered word laws and zeros therefore persist. The full reachable dimension through \(D\) is \(H_{t-1}\), since every matching there splits into an initial piece and added cells. Growth is \(H_{t-1}/H_j\). A global Boolean ideal quotient would split into genuine assignments and fail. Here multiplication on the top generally fails to commute.

### Finite bounds, through the entire stated radius

A dash means impossible. Intervals bound the infimum over **all** finite-dimensional functional width-three evaluations, with no claim of attainment at the lower endpoint.

| Holes | \(D=3\) | \(D=4\) | \(D=5\) |
|---:|---:|---:|---:|
| 3 | – | – | – |
| 4 | – | – | – |
| 5 | \([11/2,65]\) | – | – |
| 6 | \([5/2,65]\) | – | – |
| 7 | \([110/49,65]\) | \([1320/343,6685]\) | – |
| 8 | \([33/16,65]\) | \([429/128,6685]\) | – |

The generic lower entries multiply \((n+1+D-j)/n\) for \(0\le j\le D-2\), from (2) and the rank charge below. Generic unpinned upper bounds are printed by the probe. Pin extra pigeons to separate extra holes and forbid them to all others to carry the best smaller upper bound forward. Feasible entries also give ordinary tree PHP examples on dropping row exclusions. Infeasible entries need the functional hypotheses. For the bit cases only three and four holes have collision width within the requested range. The exact PC tests at \(D=4,5\) give no evaluations in either case, using two bits and explicitly forbidding name 11 at three holes. Radius three fails the width test, as do all three radii at five through eight holes.

Here is the additional five-hole calculation. In (3) impose extra linear equations and close under all cell multiplications of relations of degree at most two. Eliminate in a basis ordered by size, keeping the largest pivot. Every combination of degree at most two uses only pivots of degree at most two by uniqueness of the largest pivot. Thus it suffices to multiply those pivots, including newly obtained ones, and check closure. The same argument on squarefree bit monomials gives the bit test, starting with the actual clause violations. Every step is sound on a purported starting vector. Conversely a proper closed space gives a local cyclic model by quotient multiplication and final retraction. These tests decide feasibility, independently of ambient dimension.

* With zero-based indices remove cells \((i,i),(i,i+1\bmod 5)\) for \(0\le i<5\). The dimensions are \(1,15,65,75\). Retract to 65. The probe checks all words through three and the tree clauses. Forbidding **any one** of the remaining 20 cells collapses this candidate. This is inclusion minimal in its allowed cells.
* On the full board, imposing \(E_0=0\) alone, or deleting three cells from one row, makes the quotient zero. By symmetry \(E_h\) is injective on \(U\), and any three cells of any one row form an injective stack. Summing triple inequalities gives \(\sum_h\operatorname{rank}(P_{ih}|_U)\ge(5/3)\dim U\).

For the last lower bound write \(W_j=\mathcal M_j U\) in cells. For any \(m\)-into-\(n\) functional evaluation the column images \(E_h W_j,P_{ih}W_j\) for fixed \(h\) are independent in \(W_{j+1}\) through \(j+2\), by applying their own projectors. Row sums give at least \(m\dim W_j\) total cell rank. If the order-\(r\) coefficient in (2) with exponent \(n-m\) is odd and \(j+r\le D\), the \(r\)-fold empty products jointly inject on \(W_j\). Choose a basis of \(W_j^*\) among rows of these maps and tag each by its \(r\) holes. Each selected functional factors through every tagged \(E_h\), so their total rank is at least \(r\dim W_j\). Hence the one-step factor is at least \((m+r)/n\).

At five holes \(E_h U\) is a start through two for six pigeons into four, while \(P_{ih}U\), when nonzero, gives five into four. The omitted cells vanish there by the conflicts and the identities of the selected projector. The order-two coefficients are respectively 3 and 1 over the integers. Thus \(E_h W_1\) has dimension at least \(2\dim U\) and \(P_{ih}W_1\) at least \(7/4\) times its original rank, by commutation and the one-step bound. Adding by columns gives \(H'_2/H'_0\ge2+(6/5)(5/3)(7/4)=11/2\) for \(H'_j=\dim W_j\). This deduction uses the two finite impossibility calculations and allows arbitrary asymmetry in the matrices.

## 3. Loop 2 · Trying to conceal repeated choices in the ordinary encoding

### A strict difference at four holes

Build each tree by repeatedly taking the first two entries of a queue and appending their parent, starting from the leaves in column order. Without row exclusions the three-hole instance fails at radius three, but at four holes **radius three works and four fails**. The probe eliminates in the full Boolean monomial basis on \(2(n-1)(n+1)\) bits after substituting all roots by one. This substitution is exact. The unit fixes the root on the start, so moving it to the right in the downward clause leaves the two-child positive clause. Conversely a constant root satisfies the upward implications. Retain all other tree bits, every column collision and all three clauses at each non-root internal node. With the same closed-space test as §2 the four-hole degree-three quotient has dimension 156 through degree two, with a surviving repeated hit in a row. The retraction gives \(R_3=156\) from a one-dimensional start. At the two failed tests the constant is eliminated. For larger boards the functional constructions still supply positive cases. We have not classified every ordinary tree case where the functional test fails.

### Theorem B1, saving the simultaneous expansion cost

Allow multiple hits in a row. Suppose the cells are binary polynomials of degree at most \(e\) in the underlying bits, column conflicts hold, \(W_j\) spans products through \(j\) cells, \(r\ge1\), and
\[
 (j+r+1)e\le D,\qquad W_{j+r}\cap\bigcap_h\ker P_{ih}=0\quad\text{for every row }i.
\]
Then \(n\dim W_{j+1}\ge(n+1+r)\dim W_j\). The improvement over 47Q §3 is the budget. It comes from changing a dual basis separately for each row.

Put \(F_{i,t}=[z^t]\prod_h(1+zP_{ih})/(1+z)\). Column grouping gives
\[
 \prod_h(1+zE_h)\prod_i\left(\sum_{t=0}^r z^t F_{i,t}\right)
      =(1+z)^{-1}\pmod {z^{r+1}}\quad\text{on }W_j.
\]
Take a dual basis from the rows of the individual product maps in the order-\(r\) coefficient. These maps jointly inject since they sum to identity. Each empty-hole tag contributes one to its rank exactly as in §2.

Fix **one** row \(i\). A tagged product involving \(F_{i,t}\), \(t>0\), has the form \(F_{i,t}L\) at cost \(r\), with \(L\) of cost \(r-t\). Its row space on \(W_j\) is contained in the sum of row spaces of
\[
        \left(\prod_{h\in J}P_{ih}\right)L,\qquad |J|=t+1.
\]
Indeed a common kernel vector \(v\) makes \(P_{ih}F_{i,t}Lv=0\) for each \(h\), since the smaller terms cancel using idempotence, leaving just the indicated sets containing \(h\). Apply row injectivity to \(F_{i,t}Lv\). This uses \(r+1\) additional cells. Each replacement row factors through all its \(t+1\) selected cells.

Expand each of the \(b_i\) basis elements tagged with row \(i\) as a sum of such replacement rows, keeping all other basis elements. Multilinearity of the nonzero determinant supplies one independent choice per element. In the span of the \(b_i\) new rows, intersections with the individual cell row spaces therefore contribute at least the sum of their \(t+1\)'s. Modulo that span the cell row spaces still jointly span the quotient by row injectivity, adding \(\dim W_j-b_i\). This proves the row charge with the **original** tags. Restart with the original basis at the next row. No product in which two rows have both been expanded is needed. Summation and column independence prove the claim.

For ordinary binary row trees one may take \(e=1,\ D\ge\max(3,j+r+2)\). First derive \(y=u+v+uv\) on \(U\) as in §2, without using row exclusions. This degree-two identity and the root unit persist on \(W_{j+r}\). If all leaves kill one vector, two vanishing children at each node force the parent to vanish, contradicting the root. The induction uses the same vector throughout. For a raw unary row require \(D\ge j+r+n\). In the tree case taking \(j<a,\ r=a\) needs only \(2a+1\) levels. At four holes and \(D=3\), take \(j=0,r=1\) and then use just row injectivity and column independence at \(j=1\). This gives \(R_3\ge(6/4)(5/4)=15/8\). The bound \((1+(a+1)/n)^a\) still tends to one for \(a=o(\sqrt n)\). Merely tightening this charge does not close the gap.

### Theorem B2, a sparse non-monomial construction and its cost

For all large \(n\), there are local evaluations at radius \(\Omega(n)\) of both tree versions and of power-of-two bit PHP, with \(R_a\le C^a\). This also gives bounded growth at **each fixed** radius. Here is a direct variant of the matching closure in 46Q §4. Sparse graph PHP degree bounds have substantial precedent, e.g. [Mikša and Nordström](https://arxiv.org/abs/1505.01358).

Give each of \(n+1\) rows at most eight neighboring holes. Row \(i\) for \(1\le i\le n\) has first choice \(i\), and the extra row has any first choice. Add seven independent uniform choices per row, erasing repetitions while preserving order. For small fixed \(\gamma>0\), set \(s=\lfloor\gamma n\rfloor,\ T=\lfloor s/4\rfloor\). Some board has \(|N(A)|\ge2|A|\) on every row set of size at most \(2s\). For size \(r\) the failure probability is at most
\[
 \binom{n+1}r\binom n{2r}(2r/n)^{7r}\le [C(r/n)^4]^r .
\]
Use \(\binom ab\le(ea/b)^b\) from the binomial theorem. Sum to \(\sqrt n\) with vanishing ratio and above it with ratio at most \(1/2\) by the choice of \(\gamma\).

A hole takes a neighboring row label or a blank. Use one binary indicator \(x_{hi}\) per nonblank option, at most \(8(n+1)\) in total. Products selecting at most one label per hole form a basis of all functions, by tensoring the constant and singleton indicators. Repeats reduce and conflicts vanish. Require each row to occur at least once by its falsity product. Temporarily allow it to occur several times.

For a set \(I\) of at most \(T\) holes let \(A_I\) be the largest maximizer of \(|A|-|N(A)\setminus I|\) through \(2s\) rows. Every maximizer has size at most \(|I|\) by comparison with zero and expansion. The objective is supermodular by the union bound for neighborhoods with their intersection counted, so unions of maximizers are admissible and maximize. We use three facts.

1. Enlarging \(I\) enlarges \(A_I\). The increase in the objective is monotone in \(A\), so comparing the old and new optima with their intersection and union respectively gives equality and the inclusion.
2. If \(J\subseteq I\cup N(A_I)\), \(|J|\le T\), then \(A_J\subseteq A_I\). For \(A=A_I,B=A_J\), the gain from \(A\cap B\) to \(B\) at \(J\) is nonnegative and bounded by the gain from \(A\) to \(A\cup B\) at \(I\), by subtracting newly covered holes. Largest maximality gives the conclusion.
3. In any enlargement \(A_I\subseteq B\) through \(2s\), the additional rows match to distinct holes outside \(I\cup N(A_I)\). Every subcollection has enough such neighbors by maximality. Otherwise alternating paths from an unmatched row of a maximum matching reach a free hole or witness a deficient set. Assign those matched labels, setting other exterior positions blank. This extends any solution of the old rows on the protected holes.

Use degree then lex order on these products. For rows \(B\) take the linear remainder modulo the ideal of their falsity products by eliminating all attainable leading terms. Elimination decreases the order and the remainder is unique by taking the leading term of a difference. Reduction uses only initial holes and \(N(B)\), since setting other holes blank preserves a leading witness supported there. For products supported on \(I\cup N(A_I)\), reduction for the enlargement in item 3 agrees with reduction for \(A_I\). Any larger-ideal leading witness with such lead restricts to an old-ideal witness by the matched assignment, preserving that lead. Conversely the smaller ideal is included. This also applies to subsequent terms of the smaller remainder.

Reduce each monomial on \(I\) by \(A_I\) and extend linearly to obtain \(R\) through \(T\). Each row falsity vanishes since the full neighborhood forces that row into the maximizing set, and item 1 and agreement synchronize all subterms. For a new letter \(x\) on hole \(h\), put \(I'=I\cup\{h\}\). Every term in \(xR(m_I)\) uses only \(I'\cup N(A_{I'})\), and items 1–3 allow its reduction by \(A_{I'}\). Thus \(R(xR(m_I))=R(xm_I)\) below \(T\). The same reasoning without the extra factor shows surviving monomials are fixed. Also \(R(1)=1\). Use multiplication followed by reduction on fixed monomials below \(T\), extending arbitrarily at the top.

Select the first hit per row, setting all nonedges to zero. Each selected cell costs at most eight underlying letters. Every subtree bit and every name bit is the sum of its appropriate first-hit indicators. On the categorical cube these events are disjoint within a row and collisions between rows are impossible. Missing a row is a known zero. More explicitly, tree clauses other than the root are identities, the root falsity is exactly the row falsity, and multiplying a name collision by both rows' presence bits reduces it to zero. One can remove those bits using the row zeros. This costs at most \(8(w+2)\), with \(w=3\) or \(2\ell\). Products of substituted bit operators respect Boolean laws through \(T/8\) from 1 by reduction in the underlying product algebra.

Take the start through \(j=\lfloor T/2\rfloor\). For \(8a\le T-j\), growth is at most \(H_{j+8a}/H_j\) in the underlying filtration. Fixed products are downward closed. Multiplying a discarded relation by a fresh cell preserves strict order for surviving terms of equal new degree, and other terms drop or vanish. Counting immediate predecessors gives \(H_i/H_{i-1}\le1+8(n+1)/i\), proving the upper bound. For example use radius \(\lfloor T/32\rfloor\) for large \(n\), leaving room for the input charges.

**Attack on this construction.** A fixed monomial on \(I\) has at least \(n-2|I|\) fresh holes outside \(I\cup N(A_I)\). At each such \(h\), \(x_{hh}\) is itself an output cell by the first-choice rule. Its product with that monomial is fixed through \(T\). Indeed after adjoining \(h\) the old maximum remains a maximum since a proper enlargement previously lost at least one and can gain at most one, and the new largest maximum contains the old one. Thus the matching argument still works protecting \(h\) as well. A leading witness in the old ideal for the enlarged monomial would give one for the original by adding the restrictions at label \(h\) and blank at that hole, extracting its coefficient. The old generators omit that hole.

Consequently for any nonzero subspace through degree \(j\) and \(j+a\le T\), the width-three growth is at least
\[
                  \prod_{i=j}^{j+a-1}\frac{n-2i}{i+1}.
\]
Choose echelon leading products, multiply by each fresh first choice, and count at most \(i+1\) predecessors per distinct lead. Lesser terms remain lesser or drop upon multiplication. Iterate **only** the first-choice operators. For bit PHP one recovers those cells by full names at cost \(\ell\) per step when \(j+8\ell a+16\le T\), by inserting presence as above. We have no corresponding constant cost per bit selection from this argument. Arbitrary quotients or starts that use the free extension at the top require another test.

## 4. Loops 3 and 4 · Radical extensions, then cancellation between matrix computations

### Loop 3. A split-rank obstruction

Try to correct a small matrix model by adding nilpotent off-diagonal blocks, e.g. a representation on a filtered exterior algebra. The following test also applies in the absence of any such filtration.

**Theorem C1.** Let \(L\) be a scalar functional on Boolean polynomials through \(2t\), \(L(1)=1\), vanishing on all input zeros times monomials within this degree. Assume no Boolean assignment solves the input zeros. Let \(H_{t,t}\) have entries \(L(x_Ax_B)\) for \(|A|,|B|\le t\), interpreting products by Boolean reduction. Then for \(1\le q\le t,\ w\le q+1\),
\[
       \operatorname{rank}H_{t,t}\ \ge\
       B(t,q):=\sum_{i=0}^{\min(q,t-q)}\binom qi .                 \tag{4}
\]
In particular \(t=2q\) gives \(2^q\). The estimate also works when \(L\) is obtained by any contraction across a word split. No positivity is assumed.

First the columns through \(q-1\) cannot span the columns through \(q\) on the rows through \(q\). Otherwise quotient the polynomial space through \(q\) by the radical of its symmetric pairing \(L(fg)\). Representatives through \(q-1\) suffice. Define multiplication by \(x_i\) using such representatives. This is well defined since for a radical difference \(f\) of degree at most \(q-1\), \(L((x_i f)g)=L(f(x_i g))=0\) against all representatives through \(q-1\). These operators are self-adjoint for the nondegenerate pairing. They commute and are idempotent by testing products against two representatives and moving one factor to the other side. For instance the tested pair is \(L((x_i f)(x_j g))\), unchanged by exchanging \(i,j\).

On a product through degree \(q\) applied to the class of 1, the successive representatives up to the last step have degrees at most \(q-1\). Thus the class of 1 is cyclic, and for monomials through \(2q\) the scalar obtained by pairing their action on 1 against 1 is \(L\), by splitting into two parts of size at most \(q\). The commuting idempotents split into simultaneous Boolean eigenspaces by the products of the choices \(T_i,1+T_i\). For each input zero \(p\) we must show its action kills the class of 1. We test \(L(pg)=0\) for every representative \(g\) of degree at most \(q-1\). This is where (4) needs
\[
                         w\le q+1.                             \tag{5}
\]
Under (5) each such test costs at most \(w+q-1\le2q\), giving the vector zero by nondegeneracy. A nonzero simultaneous component of 1 now gives a solution, a contradiction.

Choose a degree-\(q\) monomial \(x_S\) outside the earlier span. Some linear combination \(\lambda\) of the test monomials through \(q\) gives \(L(\lambda x_S)=1\) and kills degrees below \(q\). For \(A\subseteq S\) with \(|S\setminus A|\le t-q\), use row test \(\lambda x_{S\setminus A}\) against the columns \(x_{A'}\) indexed by the same family. These rows cost at most \(t\). The diagonal is one, and whenever \(A\not\subseteq A'\) the tested product after the \(\lambda\) factor has degree below \(q\). Ordering by size gives a triangular minor after row operations, proving (4) under (5).

For a local evaluation with \(2t\le D\) take \(v\in U,\ \phi\in V^*,\ \phi(v)=1\) and \(L(f)=\phi(f(T)v)\). Each Hankel entry factors through the intermediate state \(x_B(T)v\) at the split, read by \(\phi x_A(T)\). In particular (4) applies to every such pair. There is an intrinsic restriction on **any** increasing flag \(0=V_0\subset\cdots\subset V_m=V\). For each layer \(i\) with \(\dim(U\cap V_i)>\dim(U\cap V_{i-1})\), set
\[
 b_i=\dim V_i/V_{i-1},\quad
 f_i=\dim(\mathcal M_t V_i/V_i),\quad
 g_i=\dim\big(\mathcal M_t^*(V_{i-1}^\perp)/V_{i-1}^\perp\big).
\]
Here the star uses dual words, and annihilators are algebraic. Choose \(v\) at that layer and \(\phi\) killing \(V_{i-1}\) with \(\phi(v)=1\). The state span projects modulo \(V_{i-1}\) into at most \(b_i+f_i\) dimensions. On the part inside \(V_{i-1}\) the test span has rank at most \(g_i\) by restriction. Hence
\[
                           b_i+f_i+g_i\ge B(t,q).               \tag{6}
\]
A one-sided small off-diagonal **image** is insufficient to bound both terms.

For an invariant flag, a stronger bound follows directly. The induced nonzero starts on each contributing factor inherit all the laws. From a single nonzero vector the word spans must increase strictly at each step \(1,\ldots,D-1\). Otherwise a span through \(j-1\) equaling the span through \(j\le D-1\) is invariant and the letters commute and are idempotent everywhere on it by the extra step. Splitting the starting vector into assignment components contradicts the inputs already known on it. The independent words selected in degree then lex order form a down-set by the same multiplication argument as in §3. A retained word of degree \(D-1\) forces dimension at least \(2^{D-1}\) on that factor. Thus for a composition series of the module \(V\) over the generated operator algebra only simple factors of dimension at least \(2^{D-1}\) can contribute to \(\dim U\). An arbitrary radical extension with smaller simple factors fails even at tiny starting density. A Clifford representation with large irreducible blocks escapes this particular test.

### Loop 4. Splitting into many small, independently faulty computations

A direct sum of truly invariant blocks was too restrictive. Try to realize the **word maps** through \(a\) by lifting, mixing and projecting, with even the intermediate matrices depending on time and no laws inside a block. We allow a common output error space. The next bound quantifies the necessary cost.

**Theorem C2.** For an inconsistent input as in C1 use binary matrices and \(Z=\mathcal M_aU\). Add a padding symbol acting by identity. Fix \(t,q\) as in (4)–(5) with \(2t\le a\le D\), and put \(s=2t,\ k=\lfloor a/s\rfloor\). Suppose every padded word of length \(ks\), as a map on \(U\) into \(Z\) modulo a fixed subspace \(E\subseteq Z\), is a sum of the form
\[
    \sum_{\nu} C_\nu X_{\nu,ks}(i_{ks})\cdots X_{\nu,1}(i_1) A_\nu .
\]
The maps \(A_\nu\) enter the hidden spaces and \(C_\nu\) project back. Spaces at the segment boundaries including both ends have dimension at most \(b\). At the **middle** of each segment of length \(s\) require dimension strictly below \(B(t,q)\). The other intermediate dimensions are unrestricted. Padding need obey no law in a hidden block. Write \(L_0=\sum_\nu\operatorname{rank} A_\nu\), \(\epsilon=\dim E/\dim U<1\). Then
\[
       \frac{L_0}{\dim Z}R_a\ \ge\
            (1-\epsilon)(1-2^{-b})^{-k}.                      \tag{7}
\]
One can also use \(\sum_\nu\dim\operatorname{dom} C_\nu\) in place of \(L_0\) by reversing words and transposing the projected map. A bound on entrance ranks already suffices here.

**Proof.** In the free binary space of words of length \(s\) let \(K\) be spanned by differences of words with the same nonpadding set, and padded expressions for every monomial multiple of every input zero within \(s\). A segment drawn uniformly from the affine space \(p+K\), with \(p\) the all-padding word, fixes \(U\) under the true evaluation, by linearity. A product of \(k\) such formal sums acts identically there. Commutations at a hidden block are never used.

Fix a block, a segment and an incoming state \(y\). Write \(M\) for the segment's map extended linearly to word sums. Then
\[
                           M(p)y\in M(K)y.                    \tag{8}
\]
Otherwise a linear functional separates it from this subspace with value one. Applied to the segment at \(y\), this gives a scalar \(L\) with all the required relations through \(2t\). Use padded words on the first \(t\) slots for the column and the last \(t\) for the row. The resulting \(H_{t,t}\) factors through the middle state of this segment, contradicting (4). This proves (8), including for a time-dependent alphabet.

Thus a uniform draw kills \(y\) with probability \(2^{-\dim M(K)y}\ge2^{-b}\). Condition on all preceding draws and apply this to a basis of the currently reached subspace. Expected new rank is at most the expected number of nonzero basis images, at most \(1-2^{-b}\) times the old rank. Use fresh draws across segments, **the same draws for all summands**. After projection and summation the true rank modulo \(E\) is at least \((1-\epsilon)\dim U\). Iteration and subadditivity give (7). In the reversed version the true map being compared is the transpose of the entire product on \(U\) after projection modulo \(E\). The transposed hidden computation starts with the transpose of the projected decoder. The same segment test works with reversed padded words since their prescribed relations are unchanged.

For width \(b\) throughout, choose \(q=\max(1,w-1,\lceil\log_2(b+1)\rceil),\ t=2q\). When \(a\ge8q\),
\[
 \log R_a\ge \frac{a}{8q\,2^b}
               +\log(1-\epsilon)-\log(L_0/\dim Z).
\]
For fixed \(b,w\), overhead \(\exp(o(a))\) and \(\epsilon\) bounded away from one this excludes subexponential growth. Even \(b\le(1-\alpha)\log_2 a\) for fixed \(0<\alpha<1\) excludes bounded growth with polynomial-in-\(a\) overhead, for fixed width. For bit PHP the segment cost also includes \(w=2\ell\). This is a restriction on a representation of the **whole family** of word maps with shared entrance and exit maps. In particular a sparse sum of bounded-state corrections to a diagonal lift still pays, even with malicious cancellation. A single arbitrarily wide noncommuting matrix model has no stated small middle dimension. Neither (6) nor (7) implies that \(\dim U\) is small compared with \(\dim Z\) for every quotient.

The test of (8) in the probe uses a shorter list of relations sufficient on its actual summands. It checks membership directly, without invoking (4) below its width budget.

## 5. Loop 5 · Nonlinear repairs to odd XOR on random clauses

Try replacing each clause by its satisfying odd parity and permitting a small exceptional event. In a local evaluation let
\[
                 L_C=1+\sum_{\ell\in C}\ell
\]
with the literals as truth bits, and denote its operator by the same symbol. This is affine even for large fixed width. On a satisfying triple it is the indicator of exactly two true literals. For any width it selects an even positive number on satisfying inputs. These identities hold on \(U\) through the input width since zero true literals is a known zero.

**Theorem D.** Take independent uniform \(k\)-sets of distinct variables with independent fair signs, \(k\ge3\) fixed and \(m=\lceil\Delta n\rceil,\ \Delta\ge2^k\). With probability \(1-o(1)\) the formula is unsatisfiable and the following holds simultaneously for all local evaluations, with no lift hypothesis. Delete an arbitrary set \(J\) of clause indices. Take \(1\le r\le s\le D-j\) with \(|J|+s-1\le\lfloor m/8\rfloor\). Then
\[
 \sum_{\substack{I\subseteq [m]\setminus J\\ |I|=r}}
       \operatorname{rank}\left(\prod_{C\in I}L_C\bigg|_{\mathcal M_jU}\right)
           \ \ge\ \binom sr\dim\mathcal M_jU.                  \tag{9}
\]
The same statement holds for **any** affine system whose distance in violated equations from every assignment is greater than \(|J|+s-1\). In this version only the word laws are needed.

For fixed assignment the odd-parity errors \(Y\) have \(\mathbb E2^{-Y}=(3/4)^m\). A union bound for \(Y\le m/8\) costs at most \([2^{1/4}(3/4)]^m=o(1)\), using \(m\ge8n\). Satisfiability costs at most \(2^n(1-2^{-k})^m\le(2/e)^n\). After any allowed deletions the remaining affine equations \(L_C=0\) are inconsistent, so the constant one is a binary linear combination of the remaining forms by elimination. This is a polynomial identity.

Consequently products of \(s\) **distinct** remaining errors jointly inject. Given a nonzero vector, successively delete all already used indices as well as \(J\). Some surviving form has nonzero action on the current vector by that linear identity. Keep its image. At the end commute the product within the budget. Choose a dual basis from these maps as in §2. Each tag factors through every \(r\)-subset it contains. Summation proves (9). Equivalently one may weight the \(r\)-sets by any nonnegative costs and replace the binomial coefficient by the minimum total contained cost of an eligible \(s\)-set, by the same count.

In particular one can delete the largest \(\lfloor m/16\rfloor\) single defects and still need at least \(s\) units of normalized rank on the tail for \(s\le\min(D-j,\lfloor m/16\rfloor)\). If surviving \(r\)-fold products all cost at most \(p^r\) in normalized rank, then
\[
              p\ge\left(\binom sr/\binom{m-|J|}r\right)^{1/r}.
\]
A repair supported on fewer than \(s\) simultaneous defects on the tested span is impossible. The loss can still be small at \(D=o(n)\). In particular one cannot infer a constant rank fraction from the ordinary assignment gap. Arbitrary nonlinear changes to the equations need not preserve the affine certificates. The result applies to actual errors of the decoded operators, even if constructed by a noisy or noncommuting quotient. It does not settle the affine-block support question at \(k\ge4\).

## 6. Loop 6 · Can a different order of projections remove the depth cost?

In 46Q §2 a disjunction of bits \(u_i\) of degree at most \(e\) uses the complement product of \(t\) affine tests on all the \(u_i\). Rank error shrinks like \((1-1/(2R))^t\) after choosing a minimum-growth subspace. This gives degree at most \(te\), hence a power on iteration. The cheaper written-size method samples constant-error trials but repeatedly recomputes independent children, then compares majorities. It still multiplies degree even for balanced trees. A proposed shortcut is to intersect the successful subspaces first and project back to the original low-degree span at every gate.

### Theorem E1, exact consistency

Suppose the output names at binary OR gates are polynomials of degree at most \(d\) with children \(u,v\) and output \(B\), on a fixed nonzero vector \(\xi\). Require the two conditions of 46Q §2 (7), namely \((1+B)u=(1+B)v=0\) there and for multipliers \(P\) through \(2d\), \(Pu=Pv=0\) there implies \(PB=0\) there. Assume degree at least \(3d\) available. Taking \(P=(1+u)(1+v)\) gives \(PB=0\), while the first conditions give \(P(1+B)=1+B\) there. Thus every such gate agrees there with the exact OR. Affine negations give exact AND on the vector as well.

On the free cube with the all-ones vector and diagonal variable maps, any such elimination of the complete AND tree on \(m=2^h\) different leaves has \(d\ge m\), by the unique multilinear representation. Exact products achieve \(m\). This includes any intermediate linear projections whose final names lie in the stated span and obey the two conditions. Pure OR with negations suffices for the test.

There is also a version **inside any unsatisfiable evaluation**. Fix a nonzero start \(\xi\) first. For \(m=2^h\le D-1\), some degree-\(m\) monomial on it is independent of all lower degrees by strict growth in §4. Use its leaves in the AND tree. Even allowing other input variables in the names, \(d<m\) is impossible when
\[
                  \max(3d,m,d+m/2)\le D .                     \tag{10}
\]
Indeed prove agreement with the exact subtree product by induction. If \(a,b\) are the two child names and \(A,B\) their exact products, then on the vector \(ab=ba=bA=Ab=AB\). The middle commutation costs at most \(d+m/2\). This uses just two child expressions at any step. The root would represent the independent monomial. In particular \(D\ge3\cdot 2^h\) suffices for the \(2^h\) lower bound. The hard tree may depend on \(\xi\). The quantifier order does not cover a proof-dependent choice of \(\xi\) made after seeing the tree.

### Theorem E2, bounded-error matrix fractions

To test a more flexible projective approach allow arbitrary matrix numerators and denominators. Put \(m=2^h\) and take \(\omega^2+\omega+1=0\) in \(\mathbb F_4\). Consider the two binary coordinates of
\[
                         f(x)=\omega^{\sum_i x_i}.
\]
Each has a polynomial written-size tree of OR depth at most \(h\), binary OR fan-in and affine gates. Encode a leaf by \(1+(\omega+1)x_i\), combine by field multiplication in a balanced tree, and express each coordinate by parity of a constant number of binary products. Each multiplication adds one OR layer by De Morgan and duplicates each input at most a fixed number of times, giving polynomial tree size.

For matrices \(P(x),Q(x)\) of size \(b\) with entry degrees \(\le d\) over \(\mathbb F_4\) and \(Q(x)\) invertible everywhere, put \(K_x=\ker(P(x)-f(x)Q(x))\). Then
\[
       \frac{\sum_x\dim K_x}{b\,2^m}
         \ \le\ 2^{-m}\sum_{i\le\lfloor m/2\rfloor+d}\binom mi . \tag{11}
\]
This is a matrix form of the wrong-modulus polynomial dimension argument. For background on probabilistic degree see [Srinivasan, Tripathi and Venkitesh](https://arxiv.org/abs/1910.02465). Here is a proof allowing arbitrary, point-dependent agreement spaces.

The functions \(y_S=\prod_{i\in S}\omega^{x_i}\) form a basis by the invertible two-by-two change on each bit. Row functions \(y_S e_j^\top Q(x)\), restricted at each \(x\) to \(K_x\), span the direct sum of the duals of all \(K_x\), since \(Q\) is invertible pointwise. For small sets \(|S|\le\lfloor m/2\rfloor\) they already have degree at most \(\lfloor m/2\rfloor+d\). For larger sets they agree on the indicated spaces with
\[
                  \prod_{i\notin S}\omega^{-x_i}\, e_j^\top P(x),
\]
of at most that same degree. Counting dimensions proves (11). The argument allows a distinct agreement subspace at every assignment, random draws by averaging, and scalar rational functions. If two binary coordinates have separate polynomial matrix outputs with denominator identity, add them in the field basis. Rank error is at most the sum of their rank errors.

The central binomial mass is \(O(1/\sqrt m)\). For even \(m=2u\) it equals \(\prod_{j=1}^u(1-1/(2j))\le1/\sqrt{u+1}\) by harmonic summation, and the odd central mass is no larger than the preceding even one. Thus average agreement \(1/2+\eta\), fixed \(\eta>0\), costs \(d=\Omega_\eta(2^{h/2})\). This already tests universal elimination on a free diagonal space with a uniform direct sum of inputs. There is no such conclusion from agreement of two samples with one another alone. A method maintaining only abstract subspaces without decodable low-degree names or fractions, or using a special distribution of proof-dependent survivors, could evade these tests.

## 7. Transfer audit and remaining wall

The depth parameter below counts OR gates along a path in the syntactic tree-line calculus of [Xiao v1, §2.2](https://arxiv.org/pdf/2612.22450v1) at two, with NOT and the two parity residues affine, line reuse and fresh variables, input and recurrence axioms, weakening, cut and whole-line merging. It is the system of 46Q §2, with no semantic inference rule.

Here is a convenient sufficient test from that section. Put \(a'=\min(a,\lfloor D/10\rfloor)\), \(R\ge R_{a'}\), \(M\) the number of distinct ORs, \(h\ge1\) their depth, and \(t=\lceil 2R\ln(2M+2)\rceil\). A refutation is impossible if
\[
                 t^h\le a',\qquad 1000t^h+10w\le D.           \tag{12}
\]
Indeed use minimum relative growth through \(a'\), choose the OR approximants bottom up, and condition on previously chosen child names. Each child degree \(e\) is at most \(t^{h-1}\), \(te+5a'\le D\) for the unweighted intrinsic stack, and the conditional relative error is at most \((1-1/(2R))^t\). The sum over \(M\) stacks is below one. A common nonzero kernel vector in the enlarged space has \(D-a'\ge50t^h+2w\) remaining and satisfies the multiplier implication by the telescoping expansion. Deterministic replay is 46Q §2 (7). This is the direct transfer, independent of the more involved written-size amplification.

Thus with \(D\) comparable to \(a\), \(w=o(D)\), a fixed \(h\) and \(R=O(1)\), it gives \(\ln(2M+2)=\Omega_h(a^{1/h})\). In general a sufficient test against every polynomial size at that depth is \(a^{1/h}/(R\ln n)\to\infty\), where the variable count is polynomial in \(n\). A positive power radius with \(R=n^{o(1)}\) works for each fixed depth. A radius \(\log n\log\log n\) at bounded growth does not meet this test at depth two. Even \(R=2^{o(a)}\) alone is too permissive for the displayed transfer. The small finite examples give no asymptotic lower bound. Applying (12) to the exponential upper estimate in §3 does not reach the target either.

For the **separate** substituted-operator hypothesis of 46Q §3, require \(p_0w\le\lambda B/8\), a starting vector with the underlying laws through \(\lambda B\), \(O(B)\) underlying bits and \(p_0=O(1)\). In B2 take \(B=n,\lambda=\gamma/16,\ p_0=8\), all large \(n\), using 1 before forming the filtered start. We have \(\lambda n\le T\), at most \(8(n+1)\) letters, and \(8(w+2)\le\lambda n/8\) eventually for both stated widths. Row presence is available for the two extra multipliers. For example even after forming the filtered start, reducing \(\lambda\) by two retains these laws and eventual width slack. In the random matching model of 46Q §4, \(p_0=1,\ B=n,\ \lambda\) a sufficiently small positive constant and \(w=k\) fixed give the required slack for large \(n\). Neither the arbitrary moment tests nor the small finite boards invoke the substituted transfer. Raw width-\(n\) rows are not paid for at sublinear radii. No chained definitions are used in (12).

Finally an inconsistent input on \(N\) bits has \(D<N+w\) by splitting the identity into full assignment projectors and multiplying each by one violated input. Thus a required cost \(c^h\), \(c>1\), caps this radius route at logarithmic depth. E1 is sharp for universal exact binary gate elimination and E2 survives average errors and matrix fractions. Neither is an impossibility theorem for every subspace method. In particular 45Q §8 and 46Q §5 already give short logarithmic-depth proofs on their ordered group examples. The open construction problem is a large, strongly mixing quotient whose **whole reachable space** remains small relative to its starting space. Large cyclic dimension alone is compatible with that. The stronger three-query group-coset observation accompanying 47Q is unnecessary for any argument here.

## 8. Exact checks and limits of the experiments

The adjacent [probe_seam48q.py](probe_seam48q.py) uses integers and rational and finite-field operations. Checks raise explicitly and remain active with optimization.

* The matching boundary test uses all faces on the indicated row sets, including the augmentation. For example at eight holes the dimensions through four are \(1,64,1540,17584,98350\). The negative certificate at each size checks both rectangle expansions, shortage at the first impossible positive product and strict changes at every upgrade on one representative rectangle. Row and column permutation handle the other rectangles. Independent integer multiplicities give \(\sum_{j=0}^t(-1)^j\binom{n+1}j\binom{n-j}{t-j}=(-1)^t\), the grouped coefficient of (2). The complete bit eliminations have ranks 163, 219 at three holes and 386, 638 at four. The initial violations are also evaluated on every bit assignment. The ordinary tree test of §3 retains every non-root gate. §2 gives the separate cell eliminations.
* A scalar coefficient of the sparse five-hole model is reconstructed on **all 29791** padded length-three words. Use \(d_0(b)=[b=0]\), \(d_i(b)=[b=i]+[b=0]\) for nonpadding \(i\), and invert on the last two axes. Pair the 233 nonzero terms \(g(a)d_i(b)d_j(c)\) into 117 computations, with two different invertible shears between slots. Each has a noncommuting pair of displayed internal matrices, and 109 have an individual projected violation on the tested relations. The interposed shears can be undone by time-dependent basis choices. Separately, in the 65-dimensional quotient itself the probe exhibits a nonzero commutator on an ambient basis vector. Output agreement is checked after recombination. Of the 59 blocks live on the padded unit, two have tested image dimension one and 57 dimension two. The affine segment test kills them with probabilities \(1/2,1/4\) respectively. This is a scalar contraction and one-segment check, not a small-overhead lift of the full local evaluation.
* The shifted triangular test uses the 26 five-bit strings of weight at most three together with the weight-four string 01111, a dual combination of four tests, and four derived rows inside rank 27. It exercises the independence step of C1, without treating this satisfiable support as an inconsistent input.
* The repeated-choice test uses two disjoint positive rows of lengths five and four with starts spanned by the constant, the nine bits and one bilinear term. The tag \(F_{1,2}F_{2,1}\) gives rank 10 of 11. For each row separately, no single replacement has enough rank, the full family spans the tag and a fresh selection restores a basis with the untouched complement. The cell rank sums are 49 and 39. This tests the local replacement step, independently of a global pigeon deficit.
* Forty different signed triples on ten live cells of the sparse quotient use a same-row exclusion pair and a third variable. Exhaustive distance to the associated odd-XOR system is 11. The probe compares actual two-true events against affine defects and finds 9693 nonvanishing triples of defects out of 9880. These are deterministic tests of (9), independent of the random model's probability calculation.
* The seven-bit matrix test uses a nonconstant invertible triangular denominator, computes agreement kernels by enumeration and verifies the high-degree replacement on every nonzero kernel element. There are 63 zero-dimensional and 65 one-dimensional kernels. The numerator bound in (11) is 198 out of 256. At \(h=8\) the binomial bound first permits three-quarter agreement at degree five.

Run from the repository root.

~~~sh
p=rhofloor/sketches/blueprints/seam_48q_subsqrt_php_random_cnf_and_nc1_frege_barrier/probe_seam48q.py
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B "$p")
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -O -W error -B "$p")
~~~
