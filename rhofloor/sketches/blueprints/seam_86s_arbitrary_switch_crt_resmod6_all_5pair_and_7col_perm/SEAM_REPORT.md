# Seam 86S · Common kernels and common axes

Binary logs. Arbitrarily many field switches under a mixing condition, general triangular coupling through five sign pairs, partial seven-column classification.

## 1. Two quotients with a shared local meaning

On oriented loopless multigraphs prescribe divergences $c$ summing to 1 over $F_5$, impossible by summation. Edges carry weights mod 5 of nine private bits. Forbid violating incident strings by clauses.

On $v$ vertices one can use degree at most 32 with every set of size $s\le v/2$ having at least $s$ exits. Take 16 independent permutations as undirected edges and discard loops. Failure entails at least $15s$ internal images. Specified images stay inside with probability at most $(s/v)^{15s}$ by sampling without replacement. The union bound per size is
$\binom vs\binom{16s}s(s/v)^{15s}\le[16e^2(s/v)^{14}]^s$
(use $j!\ge(j/e)^j$ by integrating log). The geometric sum is below one.

Require a giant above half after $3D$ deletions, $D$ exceeding maximum degree. In characteristics $p=2,3$ adjoin a primitive fifth root $\zeta$ modulo any irreducible factor of $1+X+\cdots+X^4$. Degree $\le D$ means sums of functions on at most $D$ edges. The characters $X_a(y)=\zeta^{a\cdot y}$ of support at most $D$ form a basis by summing geometric series on each edge.

Write $\partial$ for divergence. Identify frequencies differing by $\partial^t u$ and impose
$$X_a=\zeta^{u\cdot c}X_b,\qquad a-b=\partial^t u,$$
normalizing $u$ to zero on the giant after deleting both supports. The potential is constant there. Require zero charge sum on each component outside the original giant, so independent additive constants there do not affect phases. For three supports the simultaneous giant lies in every pair giant, so phases compose. Thus the quotient has one free coordinate per class, in particular $1\ne0$. Multiplication of a zero relation by degree $h$ is valid whenever its representative degree plus $h$ fits $D$. Expand in characters and use the giant after deleting also the multiplier support. Pair differences with phase generate all relations within each degree.

Consistent divergences are solvable per component by growing a spanning tree, setting nontree edges arbitrarily and solving leaves inward (last equation by summation).

On $h\le D$ edges a cylinder (values specified) is legal if extendible when subtracting 1 from a charge in the remaining giant. The choice there does not matter by tree solving. Illegal cylinders vanish in the quotient. Indeed some other remaining component fails its sum test, so its indicator potential gives a supported frequency whose prescribed phase differs from the cylinder value. Multiplying the cylinder's character expansion by this character stays on the same support and scales by both phases. This includes vertex violations, since reading all incident edges isolates the vertex. Substituting any fixed nine-bit representative of each value on $v\ge2$ vertices thus gives a degree lower bound greater than $D$ for polynomial calculus over both fields on the original graph. Boolean axioms and clause falsity products map to zero, and linear combinations and variable multiplication preserve this within the degree bound. For the expander take $D=\lfloor v/16\rfloor$ (with $v\ge528$ so $D>32$), since if all remaining components were small summing their exits would require at least $v/2$ deletions.

Let $V_{p,j}$ be the image through degree $j$. For $t+h\le D$ each legal cylinder indicator $I$ acts on $V_{p,t}$ with rank at least $5^{-h}\dim V_{p,t}$. Translation by zero-divergence flows preserves the identifications, and acts transitively on legal values by subtracting two solutions with the same toggle. Their indicators sum to identity modulo illegal ones, which act by zero.

## 2. Common multipliers for DAG Res(MOD 6)

Lines disjoin tests of affine mod-six scores for membership in arbitrary residue sets. A score is a pair of affine forms over $F_2,F_3$ since the six residues give six distinct pairs. In a step with at most two premises all unmarked premise tests persist. The conjunction of the marked premise disjunctions implies the marked conclusion disjunction pointwise on bits. At most 256 scores are marked in total. Allow marked tautologies and weakening. Count $S$ lines through contradiction. Set extra variables to zero.

Suppose bits have been substituted by functions of one live edge each or constants, so all input falsities vanish as bounded-degree relations. Color lines by $p=2$ or 3. Retain everywhere only tests marked anywhere or used as input literals. This preserves the rules with at most $CS$ distinct relevant tests for bounded-width inputs, regardless of line length.

Require these properties after substitution.

* On a line of color $p$, one adaptive tree reading at most $h$ live edges reduces every relevant hit indicator to degree $\le a$ over that field at each leaf, with integer $a\ge 3$.
* On an edge changing colors, a tree reading $\le h$ edges either certifies falsity of the supplying line or names a true retained test.

Suppose $m\le C_0D$ live edges. Choose an integer $\lambda$ with $\log\lambda> 16 C_0\log 5+16$. Set
$$k=\lfloor D/(64a)\rfloor,\quad l=\lfloor k/(2\lambda^a)\rfloor.$$
Independently of depth and switch count,
$$\log(2S)+h+1\ \ge\ \Omega(l). \tag{1}$$

Take $t$ maximizing $\prod_p\dim V_{p,t}/\lambda^t$ (one denominator for the product) through $D$. Since the numerator is at most $5^{2m}$, $t<D/4$. By monotonicity each $W_p=V_{p,t}$ grows by at most $\lambda^s$ through $t+s\le D$. We may assume $\log(2S)+h+1\le c l$ for sufficiently small $c$, so in particular all constant bounds below fit.

At each leaf extend the hits $f_i$ off the leaf by fixing queried variables to leaf values, preserving degree and Boolean range. Use random independent prime-field linear combinations $g_1,\ldots,g_k$ of the $f_i$ and the approximate falsity
$$T=\prod_j(1-g_j^{p-1}).$$
For a fixed $i$ expose the coefficients other than those on $f_i$. On its support this asks for a uniform target $z\in F_p^k$ for the remaining sums $g'$. Thus $Tf_i=f_i{\bf1}_{g'=z}$.

We prove
$$\mathbb E\,{\rm rank}(Tf_i:W_p\to V_{p,D})\le2^{-l}\dim W_p.$$
The vectors of squarefree monomials up to degree $l$ on the target grid have at least $\binom kl$ independent evaluation columns. Indeed on the Boolean subgrid subset inclusion is triangular with ones on the diagonal. Choose an independent set of that size and translate it uniformly. It stays independent by binomial expansion. For each selected target take inputs in $W_p$ giving a basis of its image. Multiply each input by the corresponding interpolator (a linear combination dual to its target column). These are independent in $V_{p,t+al}$, by multiplying a relation by each $f_i{\bf1}_{g'=z}$ in turn. Hence the sum of selected ranks is at most $\dim V_{p,t+al}$. Averaging and using $\binom kl\ge(k/l)^l$ proves the estimate.

Sum errors over all leaves, lines and relevant tests. In each color choose coins giving a common kernel of codimension at most $CS^2 5^h 2^{-l}\dim W_p<5^{-h}\dim W_p$, by subadditivity of ranks. For any vector $w$ in that kernel the line polynomial $P=\sum_{\rm leaves} I T$ satisfies $wP f=0$ for each hit $f$, represented by its own line tree. Degrees are $\le h+2ak$ for $P$, $\le h+a$ for hits.

Induct in proof order that $wP=0$ on the whole kernel of the line's color. For a premise of the same color write $M$ for its marked disjunction indicator. Then $wP_{\rm conclusion}(1-M)=0$. Indeed insert $P_{\rm premise}$ without change. By expanding leafwise, $1-P_{\rm premise}$ is a sum of multiples of hits (use the actual hit on the respective leaf). Unmarked ones are killed by inheritance and marked ones by $1-M$. The inserted product vanishes by induction.

For an incoming switch, on each false leaf $I$ of its naming tree we have $I P_{\rm premise}=I$. Hence $I$ kills the preceding color's whole kernel and must be illegal by the rank floor. It acts by zero in the new color too. Use as $M$ the sum of leaves naming marked hits, which certifies the actual marked part. All other true leaves name inherited hits, again giving $wP_{\rm conclusion}(1-M)=0$.

Insert all marked indicators $M$. Their product implies a marked conclusion hit, so the result is zero by expanding the indicator of the marked conclusion disjunction. This includes marked tautologies. For inputs insert the actual clause indicator, equal to 1 modulo its axiom, and use hit annihilation. The empty line has $P=1$, impossible. Each manipulation needs at most $t+4(h+2ak)+1024(h+a)$ degree, including the interpolation test and expanded hit factors. This fits for small $c$.

## 3. Reserving edges for both primes and a failure test

On $n=Kv'$ vertices put the §1 expander globally and separately inside $v'$ clouds of size $K$, retaining parallel edges. These bounded-width linear-size CNFs have linear PC degree in both fields. Fix background row spaces $U_2,U_3$ on bits of total dimension $r$, with $K(1+r\log(2+r))\le c_* n$ for small absolute $c_*$. Per line of color $p$ require each other-prime row to agree with some background row outside $h$ common edges and $a-2$ further edges per test. Native rows are unrestricted. At color changes require the naming tree above on original edge bits. Then (1) holds with $D=\lfloor K/16\rfloor$, $C_0=512$ for large $K$. For constant $a$ this gives exponential size in $K$ if $h$ is a sufficiently small fraction of $K$. E.g. take $K=r=n^{1/3}$.

Take $t_0=\lceil 2^{23}\log(2+r)\rceil$ and $L=16K t_0$. Delete a maximizer $Z$ of
$$ L\sum_p\dim U_p[Z]-|Z|,$$
where brackets denote background rows supported on those edges. Then $|Z|\le Lr$. The projected spaces together have at most $|X|/L$ dimensions supported on remaining $X$, by comparing with $Z\cup X$.

Pack $L$ column bases of each projected space's basis matrix, using at most one bit from each edge across the entire packing. Maximize total size of the $2L$ independent sets with that constraint. Start from unused edges. From each reached edge try every bit in each set's field. If spanned, reach every edge used with nonzero coefficient in its unique expansion there. A reachable free addition gives augmentation. Indeed take a shortest path to one, adding the last bit first and making exchanges backwards. In each original set the earlier entering bit's expansion has nonzero coefficient on the leaving bit. None of the later removed bits occurred in that expansion or the path could shortcut. The expansion remains valid in the changed independent set, so exchange maintains independence. The moves finish edge-disjoint with one more bit. Otherwise in each set the bits on reachable edges span all bits on those edges. All unreachable edges are used. The sum of rank losses under removal of the unreachable edges across all sets is at most their count by the support bound. Thus all sets are full.

Reserve the packed edges ($\le Lr$). By averaging some cloud loses at most $K/16$ local expander edges to deletion and reservation. Only its remaining local cloud-expander edges ($m\le16K$) are live (fixing even global edges with both endpoints in that cloud) and satisfy the giant condition since $K/16+3D<K/2$. Fix all other outputs from a global solution toggled in that giant. Residual charges are consistent outside the giant. Represent live values by arbitrary fixed strings in their fibers.

Give each live edge $t_0$ private bases per prime. Given fixed output, uniform nine-bit representatives have character modulus at most $\rho=1-2^{-20}$ for every nonzero CRT row. Differences in each prime span all nine directions. Indeed a weight strictly between zero and nine supplies all pair differences, and two weights differing by five change the sum. Thus some two character values differ, with squared distance at least one among sixth roots. The variance (half the mean squared pair distance) is at least $2^{-18}$, proving the bound.

On one private reserve every projected syndrome occurs. Sum absolute Fourier coefficients over row combinations. Independence bounds each modulus by the product of $\rho$ per nonzero basis coordinate, using separate edges. In rank $s$ the sum for one prime is at most $(1+(p-1)\rho^{t_0})^s$. Indeed each basis gives a bijection with all strings and the product of $t_0$ weights is at most the average of their $t_0$-th powers (apply concavity of log). The two bounds multiply to less than two by $1+x\le\exp x$. The trivial term is one, so geometric-series character inversion gives positive mass everywhere. Fix one correction per live value to cancel its contribution on all background rows. Fix unused bits in their fibers. Backgrounds are constant, each original edge depends on at most one live edge, and input falsities vanish by §1. At a leaf the native residue indicator has degree at most $p-1$ by $1-(x-b)^{p-1}$, and the foreign value depends on at most $a-2$ edges. Sum over accepted pairs to apply §2.

**Obstruction.** Separate score functions have rectangular joint zero sets. The hit $(|x|=0\bmod 2)\lor(|y|=0\bmod 3)$ on two independent $N$-bit strings has three corners without the fourth. Even allowing both components to see all bits, a common multiplier supported on misses is zero at degrees $2d<N$ in characteristic three and $3d+2\le N$ in characteristic two, respectively.

Fix the other string. In characteristic three multiplication by parity negates the polynomial and exchanges sign monomials on complementary subsets. These are a basis by the invertible one-bit change, so the degree ranges are disjoint. The parity-only threshold is exact by differencing balanced complementary monomials. In characteristic two adjoin a primitive cube root by the irreducible $X^2+X+1$. With $u=\omega^{|y|}$ we have $f+uf+u^2f=0$. Each summand is spanned by tensors agreeing outside $d$ slots with its constant choice of one-bit vector $(1,\omega^j)$. Pick a highest nonzero degree monomial of $f$ and take bit differences on its slots. This leaves a nonzero constant tensor in the first term. On two further disjoint groups of $d+1$ slots apply functionals killing respectively the second and third base vectors but preserving the first. Each competing tensor dies, impossible. This only excludes exact low-degree filters.

## 4. The whole pencil and an unsplit audit

Over $F_3$ use independent linear forms $u_i$ in any number of $z$ coordinates. In
$$\prod_i (u_i+(Aw)_i),\qquad w_j^2=0,$$
call the coefficients in $w$ completions. Survival means some squarefree $z$ coefficient is nonzero. For $u=Bz$ expansion then gives a nonzero permanent on distinct columns of $[A\ B]$.

For invertible $A$ of size seven with at least four full-support columns **or rows**, degree at most two always survives. Thus in arbitrary dimension this suffix may be preceded by disjoint leading blocks of nonzero permanent or unsigned cofactor rank at least three, with arbitrary links into the suffix, by §5.

Degree zero and one give the permanent and unsigned cofactors. If all vanish, the quadratic omitting columns $i,j$ has matrix $H_{ij}$ with zero diagonal and off-diagonal entries the permanents deleting also those rows (use $u^t H u/2$). Death requires diagonality after substitution, hence also on any basis of substitution columns.

**Exact test.** Modulo the common radical enumerate projective vectors $v$ (at most 1093). Retain those with $\dim\langle H_i v\rangle=1$, now indexing the family by $i$. Group by projective tuple $c$ in $H_i v=c_i u_v$. Diagonal axes off the radical qualify, so spanning is necessary. Conversely distinct groups are mutually orthogonal since the pairing tuple belongs to both lines. On a group span all forms are proportional to a single form, nondegenerate there if the groups span, since otherwise there is a common radical vector. This also makes the sum direct. Split off vectors of nonzero norm successively (if none, polarization gives zero). Lift the resulting basis and adjoin radical axes. This proves sufficiency.

**Reproducible enumeration.** Work up to signed permutations on either side.

* At five take three lightest columns. Enumerate multisets of five rows from zero and the 13 normalized directions, modulo column signs and permutations with row renormalization. Require independence. Append two independent projective columns at least as heavy as the third, testing zero cofactors. By expansion check each new column against the complementary matrix kernels of previous triples. Reduce by signed row permutations and unordered normalized columns. The 23 representatives give (radical codimension, retained dimension) counts $(4,0):9,(5,0):3,(5,1):9,(5,2):2$.
* At seven normalize four full columns likewise, using seven rows from eight sign directions. There are 30 independent prefixes. Let $F$ be their permanent with three more columns. For each of 1093 projective $x$ list all $y$ with $F(x,y,-)=0$. The remaining triple must be a triangle. Start at a smallest list breaking ties by index (at least four neighbors since two independent ones span a plane). Try its other two vertices in increasing order. For each prefix column deleted, contract the corresponding four-slot permanent with this triple and require zero identically in the last slot. This finishes all cofactor tests. Require no common nonzero annihilator of the seven columns. Reduce triples by the signed symmetries preserving the prefix, including permutations of equal rows. This leaves 254 cases with the four columns distinguished as a set. Test both orientations. Maximum retained dimensions at codimensions $4,5,6,7$ are respectively $0,-,3,4$ forward and $0,1,3,3$ transposed. Thus no cubic check is needed here.

The probe accumulates used row subsets. Tensor slices vanish on repeated indices. Pack 1 and 2 in separate bit planes, adding equal nonzeros into the opposite plane and cancelling unequal ones. Generate ternary spans adjoining slices with coefficients 0,1,2. Intersect bitsets of projective points perpendicular to rows. Use independent stacked columns as quotient coordinates with highest nonzero digit 1.

**Same axes.** If the quadratic test passes with radical $K$, the diagonal basis has a subset spanning $K$. For any cubic polar $T$ zero on $K^3$, all $T(v,-,-)|_K$ must diagonalize together there. Indeed the other axes pair to zero on distinct radical axes by cubic death, and radical axes contribute zero. Use polar entries given by the three-column completion pairing, valid on distinct axes without dividing by six.

For each retained five-direction above (13 in all), lift by zeroing nonpivot coordinates to $v$. Append a bottom sign pair with rows $(1,1),(1,-1)$, upper shifts $(v,0)$ and zero lower left. Filling both last columns gives precisely the quadratics $(H_i v\cdot u)t$ with $t$ the bottom linear completion for the second column. They span one product $\ell t$ of independent forms, diagonalizable by sum and difference. All other quadratics and lower completions vanish by the five audit. Selecting the second last-pair column alone gives cubics $t Q_i$ for the original quadratics. The radical is $\ell=t=0$. Thus the preceding test requires simultaneous diagonality of the old pencil restricted to $\ker\ell$ (with an extra radical coordinate). The pairs are $(3,2)$ ten times and $(4,0)$ thrice, excluding death. General seven remains open.

## 5. Five sign pairs, reduction and two layers

For block upper triangular $A$ of up to five sign pairs with arbitrary links, degree at most the number of pairs survives.

A leading block may supply any element of its completion ideal, substituting the later column shifts in its forms. Multiplication and later extraction preserve death modulo coordinate squares, and a surviving multiple bounds some original degree from above. A full pair alone gives zero. Choosing one column by combination gives its entire plane. Filling it with an incoming factor of column coefficients $(a,b)$ transfers to $f=(b-a,a+b)$ in that plane, by expansion. With one column chosen to give $t$ and an incoming factor $x$, get $xt+\gamma(f,t)uv$ for pair coordinates $u,v$, where $\gamma(f,t)=f_1t_1-f_2t_2$. Filling with two factors $x,y$ gives $xg+yf+\gamma(f,g)uv$ with transfers $f,g$. Expand modulo column squares.

Sources (no incoming links) supply free plane factors with later shifts. Fold any receiver fed by just one source and no others into two free sources. Indeed their ideal before remaining shifts contains the transfer image and $xt+\gamma(f,t)uv$. Full or zero image gives both planes' products. For a line image, modulo it the error for a complementary $t_0$ is $d(x)t_0^2$. Thus all products of the modified plane $x+d(x)t_0$ with the receiver plane belong. Repeat until the earliest receiver takes at least two sources.

**Insertion.** Given a surviving suffix position $T$ with row span $W$ (all suffix forms), insert independent source spaces of dimensions $>a$, $a\ge1$, if the axes of $T$ span at most $a$ modulo $W$. Intersect the unused sum with $W+$ chosen lines $+$ current axes. Choose a space with nonzero projection of this intersection when possible, and a vector outside the projection. A direction killing the latter ambient sum and detecting that vector differentiates the enlarged coefficient to the old one. At $T$ differentiated squares cannot contribute since the differentiating index would belong to $T$. Extend by one axis. Removing that space and adding its line drops positive intersection dimension by at least one (no cancellation along the new line), and the new axis adds at most one. This proves insertion and also §4's prefix claim.

Axes mean coordinate forms. Assume death through the stated degree. At most one receiver or two linked receivers allow insertion from degree at most one. First treat unlinked receivers, counting isolates flexibly.

With two sources and two or three receivers every active receiver takes both links. Filling two gives their double
$$H=f_X g_Y+f_Y g_X$$
in planes $A,B$ with transfers $f,g$, times any remaining plane $C$. With two receivers any nonzero double must be diagonal, hence gives an axis in $A+B$ by gradients. Some $AB$ product has a mixed position there (take the other factor zero there), starting insertion.

With three, a mixed coefficient $H_{ij}\ne0$ makes the gradient coefficient at $ij$ of $cH$ supported on $i,j$ by death, and equal modulo $A+B$ to $H_{ij}c$. Thus both axes belong to $W=A+B+C$, project independently modulo $A+B$, and $C$ restricts bijectively to them (a form zero there would give zero gradient coefficient). Choose $c$ with entries $1,0$. If no $abc$ extends $ij$, outside that pair
$$a_j b+b_j a=-(a_i b_j+b_i a_j)c.$$
Fix $b_j\ne0$ interchanging planes if needed. The left map on $A$ is injective even after deletion by the independent projections, impossible. This starts insertion.

Thus all doubles are diagonal. Rank four puts $A+B$ on axes, giving a mixed $AB$ position extendible by $C$ outside them. Otherwise nonzero doubles are products of two independent forms on two axes (matrix rank is twice tensor rank by the off-diagonal blocks). Neither axis lies in either plane since the two forms must be sign partners. For two such products $ab,a'c$ the axis sets are disjoint since an intersection lies in $A$. Choose $a,c$ and a second $B$ vector independent of $b$, having a coordinate outside both pairs. This starts insertion. Hence zero doubles connect the active receivers (treat isolates as sources if necessary). On each such edge equality of the two simple tensors up to sign forces rank one with common kernel per source and common image per receiver, by fixing each input in turn. Use either source's kernel vector and consume the other filling one receiver. This gives their kernel plane times a fixed receiver line times all remaining planes. Insert from the line.

For three nonisolated sources and two receivers $A,B$, filling both gives
$$\sum_{i<j} x_k H_{ij}+R,\qquad k\text{ remaining},\quad R\in\operatorname{Sym}^3(A+B).$$
Here $H_{ij}$ denotes a double. No axis in $A+B$ is possible by insertion from a mixed $AB$ position. For a mixed position of $H_{12}$ the cubic gradient there projects onto source 3 by varying $x_3$. Hence those axes project bijectively there and trivially to 1 and 2. Indeed for fixed successful inputs their projections to 1 lie on the chosen first line, and successful first inputs span the plane since they avoid a proper kernel. Likewise for 2. Thus different nonzero families have disjoint coordinate supports (isolated diagonal entries would give forbidden axes), hence disjoint gradient supports. Each uses a line in $A$ by contraction so some double vanishes.

Say it is 12. Both must feed both receivers by indegree and cancellation. Normalize active outputs to $(a,b),(a,-b)$. For third outputs $(u,v)$ the remaining doubles are $av\pm ub$. A single nonzero output, or two nonzero with either outside its line, gives intersecting gradient supports by contraction. Thus some active double, say 13, is proportional to $ab$. Take a mixed position there, projecting purely to 2. Fill $A$ and choose one column at $B$ giving $b$. With source 2 alone get a nonzero multiple of $ab$. Adding 3 extends this position by differentiation detecting 3, then insert 1 since only the new axis projects there.

## 6. Internal receiver links

Remain two sources $X,Y$ and receivers $A,B,C$ with maps $M:A\to B,L:A\to C,N:B\to C$ not all zero. Both sources feed $A$ by $f,g$. Assume $NM=0$ else a linear suffix finishes. Thus no suffix linear exists (filling all except one column requires the consecutive chain). Write $W=A+B+C$. No axis in $W$ can touch a mixed suffix quadratic position by insertion.

Quadratics after inserting $X$ alone are combinations of suffix quadratics, by expanding its shift. For a mixed position of one, inserting $Y$ gives a dead cubic whose gradient there projects onto $Y$ as before. Thus its two axes project bijectively to $Y$ and trivially to $X$ by varying successful $x$. The reverse holds for $Y$ alone.

If $N\ne0$, select one column each at $A,B$ giving $a,b$, fill $C$. The suffix quadratic is $a Nb$ plus terms on $B+C$. Filling $A$ with $X$ instead gives the same shape with $a=f(x)$. At any coordinate touching $Nb$, the gradient there projects nontrivially to $A$ for nonzero $f(x)$. This coordinate must touch a mixed position of that quadratic. Otherwise the axis belongs to $W$, impossible since the suffix gradient as $a$ varies projects onto all $A$, ensuring mixed incidence. Likewise for $Y$, contradicting opposite projections.

Now $N=0$. Suffix quadratics include $(Ma)c,(La)b$. With $X$ alone get $(Mf(x))c,(Lf(x))b$ by filling $A$ first. Suppose $m=Mf(x)\ne0$, swapping terminals or sources as needed. Every coordinate of $C$ or $m$ touches a mixed position of this family (at a coordinate of $m$ choose $c$ zero there). Thus $Mg=Lg=0$ by opposite projections, since either family would overlap on $C$ or $m$.

Fix this $x$. After filling $A$ obtain
$$x'g+y'f,$$
absorbing the $\gamma uv$ error in the two factors. Indeed $g$ lies on a fixed line independent of $f$, so expand $uv$ in their two directions, modifying $x$ by a fixed $A$ vector and $y$ by one linear in $y$. Apply later shifts throughout. With $Y$ alone the quadratic obtained by choosing $f$ at $A$ and filling both terminals is zero, since any such double on $BC$ would overlap $mC$ on $C$ (any nonzero tensor has gradient support meeting $C$, isolated diagonals touching $C$ give forbidden axes). Indeed $y'f$ differs from the one-column expression by a multiple of the unshifted kernel line, irrelevant when filling both.

Thus filling $B$ and selecting $c$ at $C$ gives $c Q_y$ with $Q_y$ on $Y+A+B$, projecting in its source terms to $ym$ alone. Indeed the extra $uv$-type term at $C$ has coefficient zero by the preceding double (transfer is invertible). Some $Q_y$ has a mixed entry since at any index of $m$ gradients project onto $Y$. Every such index lies in the support of $C$, since at every mixed pair $i,j$ the plane $C$ restricts bijectively by the gradient argument of §5.

Choose one mixed pair. The basis of $C$ restricting to $10,01$ has at most one extra coordinate per vector. For the first vector $t$, death on $ijh$ gives $Q_{jh}=-Q_{ij}t_h$ outside the pair. Death on $jhk$ now gives $2Q_{ij}t_h t_k=0$. Similarly for the second. Neither is singleton by the forbidden-axis rule. Within each supporting pair the axes project proportionally to $Y$, so $mC$ has no mixed entry there. If the pairs meet this precludes all mixed entries. If disjoint their projected lines are independent by existence of a mixed entry. Since $m$ projects to zero its restriction to each pair is proportional to the corresponding basis vector, impossible by the mixed-entry prohibition in odd characteristic.

It remains that $M,L$ kill both source images, on one line $k$. Both terminal maps must be nonzero. Otherwise say $L=0$. Both sources feed $C$ by folding. Choosing $a$ at $A$ and filling both terminals gives with either source alone $(Ma)c'$ for its nonzero transfer $c'$, contradicting opposite projections (the products share $Ma$, isolated diagonal axes are forbidden).

Now every coordinate touching $B+C$ is forbidden as an axis in $W$ by the suffix products. Filling $A$ with one source input in its kernel and the other active gives $k$ times either kernel vector with later shifts. If such a shift transfers to nonzero $b$ at $B$, obtain $kbC$. A mixed $kb$ position puts both axes in $W$ touching $C$ by §5. Diagonal $kb$ also gives a forbidden axis touching $b$. Likewise at $C$. Thus both kernel vectors are unshifted. Insert their plane and both terminal planes starting from $k$.
