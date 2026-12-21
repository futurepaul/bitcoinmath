# Seam 87S · Local syndromes and projections of axes

Logs are binary.

## 1. A different foreign space at every line

Fix integer $b\ge1$, put $a=b+2$. We give bounded-width CNFs of linear size and a bound for $S$-line DAG refutations at arbitrary depth and switch count.

Lines disjoin affine mod-six membership tests, equivalently tables on pairs of affine binary and ternary scores by distinctness of residue pairs. In a step of at most two premises, mark at most 256 test occurrences in total, counting the conclusion. Unmarked premise tests persist in the conclusion. The conjunction of the marked premise disjunctions implies the marked conclusion disjunction on all bit strings. Allow weakening, zero-premise tautology steps (marked subdisjunction tautological, $\le256$ occurrences) and setting extra bits globally to zero. Inputs are clauses, the end line is empty. Keep only tests ever marked or used as input literals. This preserves every step and leaves $O_b(S)$ distinct tests.

Color each line by either prime $p$. Its native rows over $p$ are arbitrary. Over the other prime $q$ allow a space of dimension $\le r$ **chosen separately on that line**. Each foreign linear part equals a member of that space plus an error on at most $h$ common edges and $b$ further edges per test. An edge carries nine bits. Then
$$
 (\log(2S)+h+r+1)(r+1)^{3+4a}=\Omega_b(n).                 \tag{1}
$$
Constant $r$ and small enough linear $h$ give exponential size even with dense rows of both kinds. No switch certificates are assumed.

**Graph.** Use 16 permutations on $n$ vertices as undirected edges, discarding loops. Require $j$ exits per $j$-set for $j\le n/2$. Failure needs $15j$ internal images. For independent uniform permutations sampling without replacement bounds failure per size by
$\binom nj\binom{16j}j(j/n)^{15j}\le[16e^2(j/n)^{14}]^j$
by integrating log to bound factorials. The geometric sum is below one. Replace each edge by $2^{2b}$ parallel copies. Orient them and prescribe divergences (outgoing minus incoming) summing to 1 modulo five, using as edge value the weight of its bits modulo five. Forbid every violating incident string by a clause. Summation proves inconsistency and the fixed degree bound proves the size claims.

**Restriction.** Independently halve each bundle uniformly for $2b$ rounds to one copy. Freeze discarded bits uniformly and independently, subtracting frozen divergences from charges. Put
$s=\log(2S)+h+r+1$.

At switches use both foreign descriptions for inherited tests (premise and conclusion). For marked premise tests use the premise foreign description and guess native scores. Guess both space values on original bits and pin common edges. Each test now uses $\le2b$ edges. Simultaneously for all such lists, even inconsistent guesses, we can obtain after restriction trees reading $O_b(s)$ live edges naming a hit or certifying all false. Later add frozen contributions to live guesses.

Initially there are $2^{O_b(s)}$ lists. At a round with width $w>0$, ignore identically false terms and stop at a constant hit. Greedily pack disjoint supports of possible hits. For a packing of size at least $M$, the chance none freezes true is $\le\exp(-c_b M)$ since we can choose $\ge M/(1+2b\,2^{2b})$ meeting disjoint bundles by greedy deletion. Each freezes true with probability $\Omega_b(1)$ since at round $i$ the frozen half has size $2^{2b-i}\ge 2b-i+1\ge w$, and one satisfying pattern costs $\le18b$ bits. For smaller packings query the live part of the union of the maximal packing, branching on at most $2bM$ edges. Width drops on all branches by maximality. Given the past, choose $M=C_i\lceil s\rceil$ with $C_i$ large enough to beat the count of current lists and branches with failure probability below $1/(4b)$. The next count is still $2^{O_b(s)}$. Sum the conditional failure bounds and fix a successful restriction.

**Two quotients.** There are $m\le16n$ live edges. Block $(y_e,z_e)\in\mathbb F_5\times[512]$ represents weight $y_e$ modulo five by any surjective labeling of its fiber. Degree counts blocks per summand. Put $D=\lfloor n/16\rfloor$. After deletion of any $3D$ edges there is a component above half (the giant), since otherwise counting exits requires at least $n/2$ deletions.

In characteristic $p=2,3$ adjoin a primitive fifth root $\zeta$ using an irreducible factor of $1+X+\cdots+X^4$. Use the basis of characters $X_d=\zeta^{d\cdot y}$ times tensor products of a fixed label basis containing 1. This follows by geometric summation and tensoring, with degree the union of supports. For the same label tensor impose
$$
 X_d=\zeta^{u\cdot c}X_f,\qquad d-f=\partial^t u
$$
through degree $D$, where $\partial$ is divergence, $c$ the adjusted charges and $u$ zero on the giant after deleting both supports. The potential is constant there and unique after normalization by connectivity. The giant for three supports lies inside all pair giants, so phases compose. Each class gives one free coordinate, so $1\ne0$. Lower-degree relations are generated by pairs within that degree. Multiplication of a zero relation by degree $j$ is valid if the starting degree plus $j$ fits $D$, by expanding and using the giant deleting also the multiplier support. Permuting labels independently preserves relations.

A cylinder pins $d\le D$ blocks. Legality means extendibility after subtracting 1 anywhere in the remaining giant. Only sum tests on other components matter. For consistent sums fix nontree edges arbitrarily and solve trees leaves inward, the last equations automatic. Illegal cylinders are zero. A failed component gives an indicator potential whose supported character multiplies the cylinder by different scalars pointwise and under the relations (expand on the same edges). This includes falsities of input clauses since the corresponding vertex is isolated.

Write $V_{p,i}$ for the image through degree $i$. A legal $d$-edge pin acts with rank at least $2560^{-d}\dim V_{p,t}$ on $V_{p,t}$ for $t+d\le D$. Translations by zero-divergence flows preserve relations and are transitive on legal values by using the same toggle vertex. Label permutations give transitivity on blocks. The indicators sum to identity with illegal ones acting by zero, proving the claim.

## 2. Deleting consistency equations

Supports count edges. Trim spaces off exposed edges by exposing each new nonzero projected support below threshold $L$ until none remain. Projected dimension drops, costing $\le RL$ edges at total dimension $R$. Formal values mean linear functionals on the original spaces. Given exposed bits, extension as linear values on the remaining bits is equivalent to agreeing on every row supported inside the exposure, by subtracting exposed contributions, descending to the projected space and extending a basis.

**Steering.** For total dimension $\le R$ across the two primes there is an absolute $C$ such that at distance (minimum nonzero row support in either space) $\ge B=C R$, at most $RB$ edges suffice to realize all simultaneous syndromes by varying labels there for *every* fixed value string and fixed other labels.

Indeed differences of representatives at each value span all nine coordinates in each prime. A weight strictly between 0 and 9 gives all pair differences and two weights differing by five change the sum by a unit. Thus a nontrivial character of the combined bit scores cannot be constant since equality of sixth roots forces equality in both prime parts. Its modulus after averaging uniform labels is at most $\rho=1-2^{-20}$ since two values have squared distance at least one and variance is half the mean squared pair distance. Keep an inclusion-minimal edge set preserving weight at least $B$ for every originally nonzero row. Each kept edge belongs to some row of weight exactly $B$ there. Bases among the tight rows cover their union, giving size $\le RB$. Every nontrivial joint character has modulus at most $\rho^B$ on these edges by independence. Choose an integer $C$ with $6^R\rho^{CR}<1$. Expanding each syndrome indicator in characters by geometric summation proves positive mass at every target. Empty spaces are harmless.

**Erasure.** Let a polynomial of block degree $d$ over characteristic $p$ on independent labels with fixed values, possibly vector valued, vanish whenever a $q$-system takes a specified syndrome, $q\ne p$. If the distance is at least
$$L=d+100(d+1)B,$$
the polynomial is identically zero. Work over a field containing a primitive $q$th root (for $q=3$ adjoin a root of $X^2+X+1$ if needed). Multiply by the character expansion of the fiber, clearing its invertible denominator. If the polynomial is nonzero choose a maximal-size support of a nonzero tensor coefficient in the label basis. Apply its coefficient functionals on that support. In the trivial character term a nonzero constant remains. Outside those slots take $d+1$ disjoint steering sets as follows. Split the edges by fair coins recursively to depth $j=\lceil\log(d+1)\rceil$. At each node one can give both children at least $w/2-2\sqrt{Rw}$ positions of each row of current weight $w$. Indeed a sum of $w$ independent signs has exponential moment $\cosh(t)^w\le e^{wt^2/2}$ by the series, so the two tails past $4\sqrt{Rw}$ cost $2e^{-8R}$ by taking $t=4\sqrt{R/w}$ and using the mean to bound exceedances. Union over $\le6^R$ rows works. Square roots of weights therefore drop to at worst the previous root divided by $\sqrt2$ minus $3\sqrt R$ (square when positive). The final roots exceed $\sqrt B$ since the accumulated loss is $<11\sqrt R$ and we take $C\ge100$. Use steering in each part. On each, average over one representative for each syndrome of that set. Every nontrivial character times each original monomial dies on at least one untouched set by geometric summation. This contradicts the constant term.

For a quotient expression times a value cylinder on $J$ use label degree on $J$. If multiplying by a label pin gives zero, substitute the pinned constants under that indicator. Permute the indicator to every assignment and sum, obtaining zero on evaluation. Apply vector erasure in the quotient, then reinsert and sum pins. Reserve degree for cylinders throughout.

A native score minus its target vanishes on its fiber in degree one. Even for foreign parity on independent bits in characteristic three the difference of complementary balanced sign monomials vanishes on even inputs in degree $\lceil N/2\rceil$. Below that degree only zero can do so, because multiplication by total parity negates it and exchanges complementary supports in the sign basis (the one-bit change is invertible).

## 3. The DAG induction

Take $R=1024(r+1)$ and $B$ as above. Let $T_0=\lfloor c_0 n/R^2\rfloor$, $k=\lfloor T_0/(4a)\rfloor$, $d=T_0+2ak$ and use $L$ of §2. Use small enough absolute $c_0$ that $10RL<D/4$ when $T_0$ is large. Take $\lambda=\lceil C_1 R^4\rceil$ with sufficiently large absolute $C_1$ and $\ell=\lfloor k/(2\lambda^a)\rfloor$. We can assume
$$ s\le c_b'\ell/R $$
for arbitrarily small fixed $c_b'>0$, since failure gives (1) after absorbing floors (bounded $T_0$ or $\ell$ also gives it).

Choose $t$ maximizing $\dim V_{2,t}\dim V_{3,t}/\lambda^t$ through $D$. For $j\ge T_0$ each dimension is at most $(2560 e m/j)^j$ by weighting the binomial expansion with $(j/(2560m))^i$ in degree $i$. Comparison to degree zero gives $t<T_0$. Monotonicity gives growth at most $\lambda^i$ from $W_p=V_{p,t}$ to $V_{p,t+i}$ in either field.

For each line of color $p$, trim its live foreign space from its common edges at threshold $L$, obtaining $E$ of size $\le h+rL$. Use the projected live linear parts throughout, folding frozen bits into constants. Guess all foreign space values $\sigma$ and pin just the common edges. Each resulting hit $f_i$ has degree $\le a$ by summing over accepted pairs, using $1-(x-u)^{p-1}$ for native equality and a foreign error table on at most $b$ edges. Extend off the pin by substitution. Put
$$ P=\prod_{j=1}^k(1-g_j^{p-1}) $$
for independent uniform prime-field linear combinations $g_j$ of these hits. Crucially there is **no guess of the trimming assignments** in this approximation.

For each hit, $\mathbb E\,\mathrm{rank}(P f_i:W_p\to V_{p,D})\le2^{-\ell}\dim W_p$. Expose all coins except the coefficients of that hit. On its support we ask for a uniform target in the $k$ remaining sums. Evaluation columns of squarefree monomials through degree $\ell$ on the target grid contain $\binom k\ell$ independent columns by subset triangularity on the Boolean grid. Uniform translation preserves independence by expansion. On a translated set, multiply inputs giving bases of the respective images by degree-$\ell$ interpolators dual to the selected columns, applied to the remaining sums. These vectors in $V_{p,t+a\ell}$ are independent since multiplying a relation by the hit times each target indicator isolates its basis. Average the resulting sum-of-ranks bound and use $\binom k\ell\ge(k/\ell)^\ell$ and growth.

Summing over $2^{O_b(s)}$ choices, fix coins with a common kernel $K_p$ on which every $P f_i$ vanishes, of codimension at most $2^{O_b(s)-\ell}\dim W_p$ in each field. We prove for every line and all its guesses
$$ w P I_E=0\quad(w\in K_p)                                      \tag{2} $$
for every block assignment to $E$ agreeing with $\sigma$ on rows supported there, using the indicated common pin. Inputs use empty spaces and literal tables. Insert the clause truth indicator, equal to 1 modulo its falsity, and expand it as a sum of multiples of hits. For the empty line use empty space, $P=1$. This contradicts positive kernel dimension.

**One step.** Denote the conclusion color by $p$. Form two joint spaces by taking every line's foreign space in its own field and the exact linear parts of all marked scores in both fields. Their total dimension is at most $R$. Start with all common edges and trim these joint spaces at threshold
$B+2b+1+u$, where $u=O_b(s)$ bounds the sum of switched tree depths in this step. Call the result $H$, of size $O_b(Rs)$. In particular any row supported on the common edges and at most $2b$ others is supported in $H$.

Consider joint guesses agreeing with all rows supported on $H$ at a fixed assignment there. They can be realized on actual bits by steering. Thus the marked implication holds on these guesses. Each switched premise now has the tree of §1, using its own foreign guess, the conclusion foreign guess for unmarked native scores and exact guesses for marked native scores. Fixing $H$ prunes the tree. Marked tests agree with exact guesses since their foreign errors are joint rows supported in $H$.

We claim a false leaf is illegal on $H$ plus the path. Otherwise let $I$ pin those blocks. For the switched premise (color $q$), let $Z$ test actual agreement with guesses on all joint $q$ rows and the premise foreign $p$ rows supported in its own trimming set $E'$.

This costs degree at most $2R+|E'|$ over characteristic $q$, using basis equalities and a local table. On $IZ$ its guessed line polynomial $P'$ equals 1, since every unmarked native score agrees with the conclusion description via the actual joint $q$ rows, and the marked native scores are fixed. Summing (2) over compatible pins of $E'$ and multiplying gives $w'IZ=0$ for all $w'\in K_q$.

After the path joint distance remains $\ge B$ without new dependencies. Steering gives $\le512^{RB}$ cyclic label shifts on fresh edges whose translates of $IZ$ cover $I$. Partition $I$ by the first successful shift. Each part is a multiple of that shifted indicator by a function of the same $E'$, the pinned edges, the steering blocks and the actual joint $q$ syndrome (changes are computed on the steering blocks). The degree of this function is at most $|E'|+|H|+u+RB+2R$ by table expansion. The intersection of the shifted kernels thus kills $I$. Its codimension is at most $2^{O_b(Rs)-\ell}\dim W_q$, smaller than the cylinder rank floor for sufficiently small $c_b'$. This proves the claim. An illegal leaf acts by zero in either field.

**Joining and forgetting.** Fix the conclusion data in (2). Let $J$ unite $H$ and all line trimming sets. First pin $J$ and assume that the conclusion foreign guess extends linearly after this pin. Choose a joint $q$ guess extending it consistently with the pin, by extending the residual functional. Split by actual joint $p$ values with degree $\le2R$ indicators. All joint guesses now agree on $H$ wherever these indicators are used. Branch further down the switched trees, which only need guesses and local bits. 

On each branch start with $wP$ times the branch indicators. It kills every conclusion hit. For a same-color premise insert its marked disjunction indicator $M$ without change. After multiplying by $1-M$ one can insert its polynomial $P'$ since $1-P'$ is a sum of multiples of hits, marked hits killed by $1-M$ and inherited hits by the conclusion kernel. Foreign descriptions of the same inherited row agree, since the difference of the two space parts is supported on common edges and at most $2b$ others and hence in $H$. Now apply (2) for that premise on its included pin. For a switched premise a false leaf is illegal and a leaf naming an unmarked hit already kills the product by inheritance. A named marked hit makes its marked disjunction true on the guesses. All marked tests agree with their exact guesses by the small-support observation and the actual $p$ values. The marked implication now forces a conclusion hit, giving zero. This also handles steps with no premises. Summing removes branches and actual $p$ indicators.

It remains to remove the extension hypothesis. Fix the values on $J$ and the blocks on the conclusion $E$. In the conclusion foreign space projected off $E$, take the subspace supported on $J\setminus E$. Its nonzero rows have distance at least $L$. Requiring its residual syndrome is precisely the extension hypothesis. The expression $wP$ has degree at most $d$ in the free labels there. Apply quotient erasure, then sum over the remaining values. This gives (2) without any loss per step.

Counting pins, the partition, interpolation and expanded hits, a degree bound is
$10RL+20(|H|+u+h+RB)+100(t+ak+R+256a)$,
using at most four copies of any one large pin, degree $2ak$ per approximant and $a$ per hit. Repeated factors on the same blocks can be taken as a single table. This is below $D$ by choosing $c_0$, then $c_b'$ small. This finishes (1).

Unrestricted mixing stays open. Fixed $b,r$ and $h=o(m)$ cover at most $p^{2mr}2^m[p^h(b+1)(pm)^b]^m=p^{o(m^2)}$ lists of $m$ rows on one bit per edge (encode generators, coefficients, common set and errors). Even lists nonzero on a prescribed first half of the edges outnumber this in either prime by free choice on the rest. This concerns syntax alone.

## 4. Six sign pairs and a projection rule

Over $\mathbb F_3$ take twelve independent linear forms in coordinates $z$ and add $Aw$, where $A$ is block upper triangular with six diagonal blocks
$\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$.
Multiply the twelve resulting forms modulo $w_j^2$. Seek a coefficient in $w$ with a nonzero squarefree $z$ term of degree $\le6$. Its scalar is a permanent on distinct columns of the combined matrix by expansion. Restrict to twelve independent substitution columns, so the forms are a basis. Call absence of success death.

A pair $u,v$ links to later pairs via nonzero shift blocks. A source has no incoming links, a receiver has some. One source column by combination supplies any plane vector with later shifts. Ideal multiples of coefficients before later shifts suffice since coordinate squares persist under multiplication **after** all shifts, so a squarefree success needs an original one of no higher degree.

An earlier factor $x$ entering a pair with column coefficients $(a,b)$ transfers to $f=(b-a,a+b)$ in its basis when filling both columns. The transfer map records the link invertibly. With two incoming factors $x,y$ transferring to $f,g$, filling gives
$$ xg+yf+\gamma(f,g)uv,\qquad \gamma(f,g)=f_1g_1-f_2g_2. $$
With one incoming and a column combination giving $t$, get $xt+\gamma(f,t)uv$. These are direct expansions, with later shifts still to apply.

Fold any receiver fed by just one source and no others into two free source planes. Indeed its ideal contains the transfer image. For full or zero image obtain all products of the planes. For line image choose complementary $t_0$ and reduce the one-column error modulo the image to $d(x)t_0^2$ for $t=t_0$. This gives all products of $x+d(x)t_0$ with the receiver plane. Update links and repeat. Use one factor per free plane and at least one column per receiver to stay within six.

**Insertion.** For a nonzero squarefree position $T$ of a partial extraction use as ambient span the receiver forms, already chosen source lines and coordinate forms indexed by $T$. If the unused source sum intersects this span in dimension at most one, insert all unused planes. Choose a plane seeing the intersection if positive, then a vector outside its projection. Differentiate the enlarged coefficient in a direction killing the ambient span and detecting this vector with value one. This returns the old coefficient, since shifts contribute only receiver forms. At $T$ no differentiated square contributes, as its index would be in $T$. Thus some one-axis extension survives. Removing the plane and adjoining the chosen line drops a positive intersection to zero by the projection choice. The added axis costs at most one. This proves the rule, also for arbitrary independent free planes without shifts.

Project axes onto the source sum along the receivers. Under death every mixed quadratic position obtained with some sources installed and others pending must have two independent projections **supported only on pending sources**. Indeed both axes must belong to the receiver span plus installed lines plus pending planes, independently modulo receivers and installed lines, by insertion. Successful inputs in each installed plane span it (vary that input outside the kernel of a nonzero linear functional), so its projected component belongs to every successful line and is zero. A surviving linear position always finishes.

## 5. At most two receivers

One receiver supplies a line, as do two linked receivers by transfer. With none start at 1. Suppose terminals $A,B$ are unlinked, each fed by at least two sources after folding. For source $i$ feeding $A$, filling it and choosing at $B$ supplies $f_i B$ for a nonzero image vector. Every coordinate touching $f_i$ or $B$ occurs in a mixed position. At a coordinate of $f_i$ take a nonzero $B$ vector zero there, and at a coordinate of $B$ outside $f_i$ pair with any index of $f_i$. Thus those axes have nonzero projection avoiding $i$. Reverse the roles too.

Without isolates, an axis touching $A$ can project only to $A$-only sources. At an $f_i$ position this requires another such source, so there are two, likewise two for $B$. The supports of the planes are disjoint. Number sources accordingly. Fill $A$ with both inputs. At an index $j$ of $f_1$ the quadratic gradient projects onto source 2 as its input varies, even ignoring coordinates touching $B$ (their axes project away from 2). Thus there is a mixed pair $j,k$ outside $B$. Axis $j$ projects only to 2.

Fill $B$ with source 3 alone. Any nonzero index of its image gives a surviving triple with $j,k$. Its axis projects only to 4. To prevent inserting 4 the three axes must span plane 4 modulo receivers and chosen lines. Thus $k$ must supply the second direction there and project to 3 within its chosen line. Vary successful third inputs to see its projection to 3 is zero. Interchange 3 and 4 for the same $j,k$, a contradiction.

With isolates some source $X$ feeds both. Axes touching $A+B$ avoid $X$, call all other indices outside. For two other active sources $i,j$ filling both gives
$H_{ij}=f_i g_j+f_j g_i$
where $g$ transfers to $B$. If the sole isolate $Z$ touches outside, $ZH_{ij}$ must vanish on mixed triples since only one axis can project to $X$. Hence $H_{ij}$ is diagonal, thus zero since a nonzero diagonal gradient gives a forbidden receiver axis. If $Z$ stays inside, use $f_i B Z$ (renumber terminals and sources as needed). It survives by inserting planes from the line. Insert $j$ then $X$, since the initial axes avoid both if $j$ feeds both, and otherwise take $j$ feeding only $B$ and fold $j,B$ with $X$ omitted. Then $f_i Z$ times the folded planes survives with $\le1$ outside axis (every term contains a $B$ factor); lift a surviving monomial by §4 before inserting $X$.

Thus all doubles between actives other than a common parent vanish. With just one common parent the others feed separate terminals, impossible. With two, a common and exclusive parent give a nonzero double. Cancellation between two common parents forces paired outputs $(a,b),(a,-b)$ up to scalars. Indeed fix an input with both components nonzero (two proper kernels cannot cover a plane). Then $f_i g_j=-f_j g_i$ equates simple tensors on independent planes, forcing the ratios by comparing coefficients. Three pairwise opposite ratios are impossible.

With two isolates, $f_X B$ times both isolates survives by insertion. To block the other active source, also common, two outside axes are needed. Hence the isolates have a mixed product outside, forcing the active double zero by the same diagonal argument. By cancellation both links of each source have a common kernel line. Fill $A$ with one active and the other in its kernel. This supplies a fixed image line times either kernel vector times $B$ and both isolates (the kernel contributes no shift). Insert these planes from the line.

## 6. Minimum remaining link count

After folding the earliest receiver needs two parents. Two sources require at least five links (first receiver needs two). Three sources need four. At equality two sources $X,Y$ feed $A$, the third $Z$ is isolated, and there is either a fork from $A$ to $B,C$ or a chain $A,B,C$. Write $f,g$ for the incoming transfers and $M:A\to B$. In a chain $N:B\to C$ kills $M$ or there is a linear suffix.

If $Mf,Mg$ are nonzero, filling $A,B$ with either alone gives $m C$ for transferred $m$. Thus $C$ axes project only to $Z$. Choose $m$ common if possible. Otherwise in the fork at least one source passes to $C$ too (the other map cannot kill two independent lines). Its corresponding products with $B$ exclude that source on all $B$ axes, so choose $m$ from the opposite source. Either way all axes touching $m,C$ project only to $Z$. Start from a nonzero index of $m$ and insert $C,Z$ together by §4; each surviving triple has $\ge2$ indices in $m$ or $C$, so $\le1$ axis projects to the other active source, allowing its insertion.

If only $Mf$ passes, fill $A$ with both and then $B$. The result before final shifts is $m y'$ with $y'$ ranging over a modified $Y$ plane. Indeed fix $x$ with $m=Mf(x)\ne0$. The $xg$ term contributes zero, $yf$ gives $ym$, and $M$ has rank one. The $uv$ error at $A$ gives multiples of $m$ even for two transfers since $\gamma(m,m)B_1B_2$ vanishes for sign directions and otherwise $m$ is axial. The correction is linear in $y$. Now $m$ has no shift, and $y'$ into $C$ folds. Insert from $m$ with these planes and $Z$. Reverse parents or fork terminals freely. If all paths die, both incoming images lie on one unshifted line. Filling with one active and one kernel again supplies that line times a free kernel plane. Fold the remaining chain link if present and insert.

Thus death requires two or three sources and at least five links. Any path through all receivers must have zero composite by successive transfer. At five links enumerate forward edge sets with sources first, each receiver fed by two or more nodes or by another receiver alone. Keep the lexicographically first sorted edge list over admissible relabelings. This gives 4 and 11 shapes respectively.

For each such representative and all $8^5$ signed single-entry links, six fixed columns already suffice. With zero-based indices take
$B_{ij}=(((i+1)(j+3)+i^2+7j+19)\bmod17)\bmod3$
of size $12\times6$ and rank six. Select one column per pair by bits low first of $(37k+13)\bmod64$ for $0\le k<14$. The probe finds a nonzero permanent for every one of 491520 cases. Enumerate choices using link entries in distinct rows and selected columns, assign remaining selected columns within their own blocks, then multiply by the permanent of $B$ on unused rows. This partitions matchings. Compute minors by appending columns to unused rows and accumulate signs in two bit planes (equal nonzeros flip, opposite cancel).

Two refinements apply at five links.

* Three sources into $A$ then chain $ABC$. Take $Nb\ne0$. Choosing at $A,B$ and filling $C$ gives $a Nb$ plus terms on $B+C$. At an index of $Nb$ the gradient projects onto $A$ as $a$ varies, so some mixed entry touches it. The axis thus projects nontrivially to sources. Feeding $A$ instead by any single source gives the same formula with nonzero transferred $a$. The gradient still sees $A$, hence cannot be diagonal there (it belongs to receiver span). This excludes every source projection.
* $X,Y$ both feed $A,B$, with $A\to C$ and isolate $Z$. If both pass through $A$, they give $m B$ with transfers $m$. Thus $B$ axes avoid both. Filling $B,C$ and choosing at $A$ with either source supplies its $B$ image times the $A\to C$ image, so $m$ axes avoid both too. Start from a nonzero index of $m$ and insert $B,Z$ together, then the remaining source as above. If neither passes, take the common unshifted line times the kernel plane folding into $B$, with $C$ free. One passing stays open.

Other shapes, denser graphs and unrestricted seven columns stay open.

