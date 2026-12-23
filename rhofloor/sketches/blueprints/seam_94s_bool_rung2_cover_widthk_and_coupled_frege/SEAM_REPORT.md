# 94S | Mixed counts and fixed memories

Binary logs. Walk and board arguments adapted from 93S and 000170.

## 1. Boolean alarms

Use bounded fan-in DAGs with each derived line implied by its premises on bits (or residues mod 6 for CSPs), ending empty. Lines disjoin hits conjoining up to k affine inequations mod 6. Split by CRT into ORs of prime inequations and distribute. Use product row spaces over both fields, summed dimension d, $d(P|U)=d(P)-d(P\cap U)$. Answers evaluate rows on one point.

A line's memory H certifies truth or falsity on all realizations or raises alarm. Nonnegative score on answered $Q\le H$ starts at 1, grows by at most $4^{d(Q'|Q)}$ on enlargement to Q', and reaches $2^r$ at full alarm. For any good answer on closed U and larger closed W require one random good extension satisfying for each fixed piece Q
$$ E f(Q\cap W)\le4 f(Q\cap U). \tag{1} $$

**PROVED | Packing.** A list in dimension d with at most $T\dim V$ entries in every product subspace V, with equality on the whole, splits into T bases per prime, using each entry in one field only. Offer each entry its projection in any one of T slots per field. Each sublist spans at least its size. Choose independent representatives. Solve any proper nonempty tight sublist first, quotient its spans and apply induction (condition by union). With none tight, take one nonzero option and quotient using strict slack. Size one is immediate.

In any list take a maximal sublist satisfying the inequalities, of size at most Td. Tight spaces for this sublist close under sum by counting and modularity, so every omitted entry belongs to their largest G. Entries selected inside G realize by subset sums every element of G for $T\ge C\log(2+d)$. A nontrivial phase contributes modulus at most $c=\sqrt{3}/2$ under fair inclusion. The sum of moduli over characters is at most $(1+2c^T)^d<2$ by convexity applied to T times average basis weight (nonzeros in dual coordinates, no phase cancellation between primes), then summing independently per basis. Inversion follows by summing geometric series, so the identity term dominates.

**PROVED | Instances.** Use the lexicographically first tuple of 16 permutations on n vertices with at least i exits per i-set up to half, each arc an undirected edge, dropping loops. Failure probability at most
$\sum_{i\le n/2,i>0}\binom ni\binom{16i}i(i/n)^{15i}<1$
by sampling without replacement and $\binom ab\le(ea/b)^b$ (sum bounded by geometric series of ratio $16e^2/2^{14}$). Edge bits require star parity 1 only at first vertex, impossible by addition. Allow up to $n/8$ edge pins completable after toggling one vertex in the remaining component above half (else summing exits requires $n/2$ deletions). Empty works by solving along a spanning tree leaves inward. Giants nest, giving restriction, and path flips move the toggle into the next giant before extending. Pinned stars isolate centers so are satisfied.

Encode edges by constant b-coordinate blocks, excluding violating star strings by clauses (computable constant-width instances via lexicographic search, O(1) uses/var, $N=\Theta(n)$). For integer $T>0$, $L=\lfloor n/(8T)\rfloor$, close X of rank $\le L$ to $X+V_A$, where $V_A$ is both coordinate spaces on A and A is the largest maximizer of
$$ T d(X\cap V_A)-|A|. $$
Supermodularity gives unions, $|A|\le Td(X)$ and closure factor $\beta=1+2bT$. If $X\le\bar Y$ with maximizing B for Y, adding A to B gains at least what A gained over their intersection for X by writing the scaled objective as $(2b-1/T)|A|-d(V_A|X)$ and comparing incremental dimensions. Hence $A\subseteq B,\bar X\le\bar Y$. Off A the residual Z (project X off A) satisfies $Td(Z\cap V_J)<|J|$ on every nonempty remaining J by maximality. Good means actual blocks on A giving allowed pins and arbitrary linear answers on Z. These restrict by nesting, include empty and satisfy inputs on remembered stars.

**EXACT OBSTRUCTION | Both Boolean routes.** Any t bits queried in both fields give maximum atom at least $2^{-t}$ versus formal $6^{-t}$, already ternary alone loses $(3/2)^t$. For this closure and goodness even arbitrary polynomial memory in r cannot handle Boolean width two with (1). Take any rank cap m, $t=m+1$, and t pairs of rows $a_i,b_i$ in primes 2,3 respectively, each summing D first bits on separate blocks, all supports disjoint. Use the line
$$ \bigvee_i(a_i\ne0\ \land\ b_i\ne0). $$
Take $D>100(T+C\log(2+m+2t))(m+2t)$, enough extra first bits and $L\ge m+2t$. All parameters fit polynomial n for polynomial m and $T=O(\log n)$ or constant.

No such H can certify falsity. From any point list individual bit-flip increments on an H basis and all pair rows. Apply packing with logarithmic parameter. Outside at most $C(m+2t)\log(2+m+2t)$ exceptional columns, all changes belong to G. Thus G projects onto all pair coordinates. Its part fixing H projects with codimension at most m, hence surjects on some pair (otherwise each disjoint pair costs one dimension). Subset sums therefore enable a hit keeping H.

Choose fresh bits $z_i$ independent modulo H plus pair rows in both fields (avoiding $\le2\times$ rank forbidden units). On U spanned by $a_i-z_i,b_i-z_i$ answer $0,-1$. U is disjoint from H, closed (no pinned blocks), good, and misses the line as $z_i$ is Boolean; every extension to $\overline{U+H}$ alarms, contradicting (1) for $Q=H,r>2$. For two ternary rows use two fresh bits $z_i,w_i$ per pair answering $a_i-z_i-w_i=-1,b_i-z_i+w_i=0\pmod3$ (unit det $-2$, outcomes $(2,0),(0,2),(0,1),(1,0)$ all miss; $H\cap U=0$).


## 2. PROVED | A Boolean replacement with a cover condition

For fixed k and structural constants we prove a $2^{N^{\Omega(1)}}$ line lower bound. On bits require a space of rank at most $N^\alpha$ per line, for sufficiently small fixed $\alpha>0$, so deleting atoms with rows in that space in each split hit leaves only binary atoms or one ternary atom. For k>2 also impose §4's row condition.

**Walk.** Suppose size at most $2^w$, integer $h=w\ge2$, $\delta=(h+3)w,r=4hw\delta$, rank bound $m\ge r$, (1), realizability and the stated closure conditions, with empty memory at the end. We show $L=O(\beta h^2m^2/\delta+mh)$.

For predetermined $\le2^{(h+1)w}$ pieces (B,Q), choose batch U to W raising each score on intersections by factor $\le2^\delta$ by Markov and union bound. Let $g_B(P|U)$ be maximum positive log growth from $Q\cap U$ to Q for listed $Q\le P$ per line B (zero for dead or empty). It is $\le2d(P|U)$.

Set $R=2\beta m,K=12hR/\delta$, cost $c(X)=d(X)/m-d(\bar X)/R\ge d(X)/(2m)$. For weights $p_B\ge0$ of mass M prepare $Y\ge X$, cost increase $\le K$, so $W=\bar Y,W_C=\overline{Y+H_C}$ have $d(W_C|W)\le R$ and for every $V$ of relative rank $D\le R$ over W
$$\sum_{B:d(H_B\cap V|W)>\delta/2}p_B\le MD/(6hR).$$
Add $H_C$ on size violation for free. On weight violation add only D generators modulo W, costing $\le D/m$ and increasing $\sum p_B d(H_B\cap W)$ by more than $MD\delta/(12hR)$. Its ceiling mM proves the budget. W strictly grows. Assume room $L\ge2mh(K+1)+R+(b_0+1)m$ for fan-in $b_0$, licensing all calls below.

Put $u=2^{1/(4h)},\lambda=u^{1/\delta},\phi(x)=(\lambda^x-u^2)_+,\eta_j=(u^{4j}-1)/(6hR)$. From a miss or absorbing alarm remembered in a good answer on $U=\bar X$, $c(X)\le(h-j)(K+1)$, walk $2^j$ steps backward to such C with good extension on $\overline{X+H_C}$ so for every intermediate $U\le P\le\overline{X+H_C}$
$$\sum p_B\phi(g_B(P|U))\le\eta_j M d(P|U)$$
for given weights and $\le2^{(h-j+1)w}$ pieces. At $j=0$ loop on alarm or batch to closure adding all premise memories. A realizing point misses some premise by soundness. Restrict there, gains $\le\delta$.

Otherwise prepare and batch to W. Walk first half there with pieces intersected with each $W_C$ (factor $\le2^w$). At endpoint E on $W_1=W_E$ reweight by $\lambda^{a_B}$ for its full gains a. New mass $\le(u^2+\eta_{j-1}R)M\le u^3 M$ since $u-1>1/(6h)$. Walk second half from $Y+H_E$ with original pieces and new weights, then restrict. Both costs fit. Test halves on $(P+W)\cap W_1,P+W_1$ respectively, relative dimensions summing to $d(P|W)\le d(P|U)$ by modularity. For contributing gain $g>2\delta$, telescope maximizing Q through intersections with W and $W_1$. Thus $g\le\delta+g_1+g_2$ with half gains, $g_1\le a_B$, and $d(Q|W)>\delta/2$. Preparation with $V=P\le W_C$ bounds contributing mass. Expanding gives
$\phi(g)\le u^5-u^2+u^3\phi(g_1)+u\lambda^{a_B}\phi(g_2)$.
Sum using $u^5-u^2\le u^4-1$ (difference $(u-1)(u+1-u^4)$), giving rate $(u^4-1)/(6hR)+u^4\eta_{j-1}=\eta_j$. Start empty at j=h with full pieces and unit weights. Depth forces alarm, yet on its memory $2^w-u^2\le2^w m/(6hR)$, impossible.

**Selective sampler.** Use binary inner product on B pairs, b=2B. Extend pins to new blocks, choose arbitrary outputs elsewhere off A. Draw independent uniform fibers off A conditioned on Z. For fixed small $\epsilon>0$, B sufficiently large, $T=C_B\lceil\log(2N)\rceil$, relative rank q prescriptions in one field have probability at most
$$ 4\cdot2^{-(1-\epsilon)q}\quad(p=2),\qquad 4\cdot2^{-\mu q}\quad(p=3) $$
for constant $\mu>0$. Project off pins and join test rows to Z giving F.

On one fiber any nonidentity joint character has mean of modulus at most $c=19/20$. Before conditioning one varying bit gives modulus at most $\sqrt3/2$, and insertion of the inner product sign gives at most $2^{-B/2}$ by Cauchy since its sign matrix has orthogonal rows of squared norm $2^B$. Divide the sum of bounds by $1-2^{-B}$. Pure binary nontrivial signs instead give at most $1/(2^B-1)$ by summing the second string first. Thus any j binary equations of rank j cost at most $2^{-j+\epsilon j/4}$, by inversion for $j\le B/2$ and dividing by fiber probability otherwise. Multiply over blocks by echelonizing by last block (ending equations have independent last parts).

Z has T column bases per field on distinct blocks even under weak sparsity. Offer block columns individually in T copies per field. Deleting J loses at most $|J|$ rank. Add common dummy options (blocks minus total dimension independent directions), apply §1's representatives and drop dummies.

Pick a uniform slot among $t_0$ such old bases. Extend from a uniform slot among $t_1$ disjoint full bases. Expected extra columns per block are $\le1/t_1$ (use $t_1=1/(2b)$ for arbitrary extension). For row combination of block weight s count nonzeros i,j on old and extra columns across fields. Thus
$2s\ge E(t_0 i+t_1 j)$.
Convexity as in §1 bounds summed absolute character means by
$$ (1+2c^{t_0/2})^{d_{\rm old}}(1+2c^{t_1/2})^{d_{\rm extra}} $$
since each fixed pair of bases parametrizes the row space. Thus old syndromes have at least half formal uniform probability (take $t_0=T$, old factor below 3/2). Applying this also to F with arbitrary extras proves the ternary bound since $1+2c^{1/(4b)}<3$.

For binary tests take a large constant R, maximize $R\,d(F\cap V_J)-|J|$, largest J. Then $|J|\le2R\,q$ by old sparsity and $T\ge2R$. The internal system $K=F\cap V_J$ costs at most
$2^{-d_2(K)(1-\epsilon/4)}$
ignoring its ternary part, of rank at most $|J|/T$ since all ternary rows are old. Fix J. Projected F off J has R disjoint bases. Lift its rows linearly into F so projected old rows lift into Z. For these old lifts use their T bases on the original blocks, and extend from the R projected bases off J. In the estimate above keep all T old slots but use weights $t_0=\theta T,t_1=R$ for small fixed $\theta>0$. For support outside J the inequality still holds with $\theta|J|$ added to the left, since old slots touch J in at most $|J|/T$ positions on average. Thus outside costs at most uniform times
$$ (3/2)c^{-\theta|J|/2}(1+2c^{R/2})^q . $$
Dividing by old probability gives total loss versus uniform at most
$3\cdot 2^{\epsilon(q+|J|/T)/4}3^{|J|/T}c^{-\theta|J|/2}(1+2c^{R/2})^q$
since $d(K)\le q+|J|/T$. Choose R large, then $\theta$ small, then $C_B$ large. Restrict the point for the good extension.

## 3. EXACT OBSTRUCTION | Mixed triangularity & poly-rank static memories (this closure, (1))

On s bits choose the least powers $p^{a_p}>\sqrt s$ for $p=2,3$. For string y and Hamming distance l to x put
$$ F_{py}(x)=1-\prod_{j<a_p}(1-\binom l{p^j}^{p-1})\pmod p . $$
The binomial coefficient is digit j by expanding $(1+z)^l$ in base p. It is elementary symmetric in mismatch bits. Thus F tests nondivisibility and is affine on the shared list of squarefree monomials through degree $\lceil3\sqrt s\rceil$ (reduce powers on bits). Use monomials as variables of joint rank $d=2^{O(\sqrt s\log s)}$. The paired trigger $F_{2y}\ne1,F_{3y}\ne1$ holds on the lifted x exactly for x=y since the powers' product exceeds s. Thus activity gives an identity of order $2^s$ in every characteristic. Append one private nonzero test per y. Modulo monomial rows all private rows can be picked at rank one with no earlier activations. Over the complex numbers even the binary sign matrix on u coordinates has $2^u$ orthogonal rows by cancellation, and the paired identity already precludes polynomial feature dimension.

On residues use fresh binary-component coordinates as private tests, one variable per block. Let U contain exactly the monomial blocks in both fields, counting full blocks in d. Set $r=4d+10$. For any H of rank polynomial in r some private row lies outside H+U. Pin U to its index lift. This is good and closed. Choose allowed pins first and vary unused coordinates to realize them since §4's gadget permits either output with its first coordinate fixed. Every answer after adjoining H is ambiguous on H by free linear variation with U fixed. All must alarm but (1) bounds expectation by $4^{1+d}$. Thus even replacing greedy by arbitrary static memory fails here. This applies already at k=3.

## 4. PROVED | Wider mixed hits

On residues use §2 on binary components, solving ternary rows uniformly independently. Atoms cost $4\cdot2^{\epsilon q}$ times formal uniform for mixed relative rank q by §2 on binary alone.

For either domain and fixed k>2 label each split hit by one of the primes. Require that for each p the union of p-row spans of hits labelled p meets every dimension-u subspace in at most $C(1+u)^C$ vectors per line, fixed C. Bounded support in a common basis on that side suffices by projection to u pivot coordinates. At k=2 omit labels. On residues omit cover. Then §2's bound holds.

Remember initially U=0 on residues, the cover on bits. Replace inequations by listing satisfying scalar values as patterns, except retain a residual ternary inequation on bits unsplit. At stages $j=k,\ldots,1$ continuing U answers have active (formally consistent) patterns of remaining rank at most j. With $t=\lceil C'(r+d(U))\rceil$ greedily pick rank-j patterns summing directly modulo U, each active at a continuing witness activating fewer than t previous picks. Separate retained ternary patterns into their own stage at rank one. Color avoiding earlier active colors using t colors. Activity tests at most k affine equations in U by elimination (at width two at most one). For picked retained patterns these just test fixed atoms. Group by color and label (at width two use the trigger prime as unbounded side). Fix the labelled equations, polynomially many lists in $1+d(U)$ by the row condition. On witnesses the remaining indicators are unit triangular yet degree at most 2k over the other field by Fermat, hence polynomial rank by counting monomials. Thus polynomially many picks.

Add picked rows to U. For old answers activating at least t picks, certify true on success among first t active, alarm otherwise. On continuing answers rank drops by maximality for the processed type. At rank zero decide exactly. Final m is polynomial in $r+d(U_{\rm initial})$, taking full input blocks separately.

For each stage and triggering old answer substitute it for dependencies. The t misses on j independent rows per pattern modulo U now give a necessary event on their span J (binary on bits except retained cases). For ordinary patterns score its formal uniform conditional probability given $Q\cap J$, times $2^{\epsilon d(J|Q)}$. For retained ternary misses use agreement with prescribed values on $Q\cap J$ times $2^{-\mu d(J|Q)}$. Growth is at most three per dimension, and (1) holds termwise by tower averaging and the atom bounds (intersection increments equal new dimensions modulo starting domain). Initial terms are at most
$\max((1-3^{-k})2^{k\epsilon},2^{-\mu})^t$.
Sum and normalize by initial sum. For small $\epsilon$ and large C' the at most $3^{d(U)}$ answers per stage cost altogether below $2^{-r}$, while full alarm contributes at least one before normalization. Empty sums need no alarm. Taking w a small enough power of N and likewise $\alpha$ contradicts the room bound.

**OPEN** unrestricted Boolean width two and unrestricted fixed mixed widths above two on either domain.

## 5. PROVED | Coupled dense bottom gates

OPHP on sides n and $n+g$ asserts exactly one incident edge per vertex by clauses. Fix depth D (flatten binary AND/OR, negations free), finite sound Frege templates under substitution, count axioms for empty list and recursion by final bit. Each inference including premises has one native prime (2 or 3) for arbitrary count gates. Also allow short counts mod 2,3,6 of fan-in $\le l$ and long designated counts mod 2,3,6 on board literals. Fix extra variables to zero. Across all designated lists including used designated prefixes, require coefficient matrices (in each dividing prime) after subtracting row-plus-column matrices and terms on $\le l$ exceptional stars per list (shared across CRT components; or $\le2l$ union) to span summed dimension $\le\sqrt n$. Designations are consistent. Imports between types use only ordinary, short and designated gates.

Put $n_0=\lfloor n^{1/3}\rfloor,n_{i+1}=\lfloor n_i^{1/8}\rfloor,W=n_D$, $s=\lfloor(\log W)/30\rfloor,g=a6^s$ for fixed positive integer a, $l=\lfloor 2^{s/(2D+2)}\rfloor$. Then symbol size S padded to n satisfies $\log S=\Omega(l)$.

**Cancellation.** Label cells by their entries in bases of the two residual spans. Reserve one collection of disjoint two-by-two squares per future row of an $(n_0+g)\times n_0$ board. Within each collection greedily take a square on unused vertices if its alternating vector sum can be added to the §1 packing inequalities with $T=C\lceil\log(2+n)\rceil$. Use the two perfect matchings as a switch with this change. Delete used vertices permanently. Each collection takes $O(n^{1/2}\log n)$ squares, so enough remain. Every surviving rectangle change belongs to that collection's tight G by maximality. Fix surplus balanced pairs outside the new board and squares.

On the new board subtract row-plus-column vectors using a reference row and column. Each remainder is a rectangle change. When a future row takes a partner, its collection cancels their cell remainder exactly by subset sums (baseline switches if vacant). Thus original edge bits are degree-one functions of a single vertex's partner, including vacancy. All old exclusions hold, and old vacancies are zero or new vacancies. On ignoring vacancies the designated sums are constants plus functions of at most l queried vertices. Additive parts use full coverage, remainders cancel and each original exceptional star depends on at most one new vertex. Evaluate these gates by querying those partners.

Actual literal sums differ from these local formulas by linear combinations of vacancies in their moduli. After fixing all local queries and last bit in a recursion, the resulting constant discrepancy is such a combination on the remaining board. It vanishes since comparing empty with every singleton matching shows row and column coefficients are opposite constants, and $6\mid g$. The same argument includes short lists evaluated literally.

**Shared trees.** Suppose $t=\lceil\log(2S)\rceil\le l/8$. Build partner-query trees bottom up in D rounds for common formulas, pruning fixed queries and starting literals at depth one, flipping negations, concatenating short gates. Depth stays $\le T=t l^D$ since ordinary gates reset to t.

For OR list accepting child paths as terms (dual for AND). Pin a uniform matching of size $r=N-u$ at sides $N=n_i,N+g,u=n_{i+1}$. Take first compatible term, reject if none, accept if present. Query both ends of its fresh edges skipping known vertices, accept if realized, else repeat. Stop a deterministic bad path after batch reaching t queries. Plant all $t/2\le j\le t+T$ fresh term edges into pins, disjoint since both ends queried. Record batch sizes, fresh indices per term and up to 2j partner indices, $\le(32Tu^2)^j$ records by compositions. Decode first present term (earlier conflicted before planting), remove its fresh edges and install recorded answers, repeat. Index among current free vertices after removal with future plants hidden since later plants avoid earlier answers. Erasing answers recovers pins. Consecutive matching counts have ratio $\le2u^2/(r+1)$ above size r. Failure thus costs $\le\sum_{j\ge t/2}(64Tu^4/(r+1))^j<1/(2DS)$. Choose successful pins each round.

Pin a false path of earliest common line admitting one (include final false). Keep producing type's steps through it with earlier common imports. Now $v\ge W-T$.

**Rank lemma.** On partial matchings of sides $m=v+g,v$, $v\ge W/2$, over native p, let $B_j$ span edge products to degree j, $I_j=\sum u_iB_{j-1}$ for vacancy indicators $u_i=1-\sum_{e\ni i}x_e$, $Q_j=B_j/I_j$. Multiplication by $B_t$ acts with shift $\ge t$. For $F=\sqrt{m!v!}$, $\dim Q_j\le F$ and the induced map $Q_k\to Q_{k+H}$ ($H=2^s-1$) has rank $\ge F/(2v)$ for some k.

Height h of an edge is longest strictly increasing chain ending there in both indices. Good means at least h earlier unused indices on each axis. Weight by sum of products of reversed positive indices. To prove good products span the quotient, for column failure remove a witnessing h-chain on rows R leaving L. Split free columns of L into U unused before chain end in original matching and remainder T. Since $|U|<h$,
$$0=x_L\prod_{i\in R}\sum_{j\in U}x_{ij}=x_L\prod_{i\in R}(1-u_i-\sum_{j\in T}x_{ij}).$$
Modulo lower degrees and vacancies this sums injections into T up to sign, original uniquely heaviest by earliest choice and increasing pairing (exchange inversions). Transpose and induct on size and weight.

Put $A=g/p^s,b=A(p+2)^s$. On b total vertices (both sides) with surplus g a mass-one evaluation sum kills $I_H$. Start with A isolated rows, degree zero. Replace vertices by p+1 copies plus a center opposite. Sum over independent p+1 colors of old vertices and edges, preserving mass. Surplus multiplies by p and size by p+2. Join centers to copies colored by incident match or own color if vacant, pair remaining like copies across matches. Copy vacancies and parallel edges are old vacancy or edge indicators times color-inequality with copy index. Center edges equal one minus sum of those terms for the copy. Other edges and center vacancies vanish. Thus vacancy tests through $2D+1$ expand into at most that many factors per term including vacancy. Singleton objects cancel by color summation, else idempotence leaves at most D old factors killed inductively. Pad by fixed pairs.

For good size k with $v-k-\max h\ge b-g$, form squares of height classes h plus h-th unused row and column. Tensor signed permutation sums there with above design on remainder. Cross edges vanish. A class of size q needs q factors by swapping two free rows, so $I_{k+H}$ dies. At degree k original uniquely lightest among nonzeros by latest indices and decreasing pairing in each square, with unique completion. This gives triangular independence.

Read columns in row order, inserting into increasing tableaux by bumping first larger entry down each successive row, appending if none. Record row indices at added boxes. Bumps move weakly left by column increase, preserving shape and strict increases. Remove largest recording corner and carry upward replacing rightmost smaller (above or farther right), inverse by the same inequalities. Thus all equal-shape pairs on used sets occur. First-row slot h tracks least end of length-h chains by the replacement rule, hence its two labels are least column and first row at height h. Prepending sorted unused sets gives tableaux exactly for good matchings.

Write $f^\lambda$ for tableau counts on consecutive labels from one, $w_r(\lambda)=f^{(r-|\lambda|,\lambda)}/\sqrt{r!}$ (invalid zero). By permutations these vectors are unit. Counts by lower shape are $F w_m w_v$ pointwise, giving upper bound. On support of $w_r,r=m-a12^s$, slack above suffices.

For $q=m-r,v-r$ take $L=\lceil\sqrt q r^{3/4}\rceil,M=r+L$. In a uniform permutation of M let Y count final L labels in recording row 1. Given shape, moving specified row-1 labels earlier increases joint probability weakly (row words with weakly decreasing prefix counts stay valid injectively). Thus conditional mean $\ge L f^{\lambda^-}/f^\lambda$ by deleting M (invalid zero). Squaring and averaging gives $EY^2\ge L^2/M$ as each smaller shape extends there. For prob P the first q of those L labels occur there, counting ordered distinct successes gives
$LP^{1/q}\ge\|(Y-q)_+\|_q\ge\|Y\|_2-q$.
Prefix ranks are uniform, so counting q first-row extensions gives
$\langle w_r,w_{r+q}\rangle=P\sqrt{(r+q)!/r!}\ge(1-L/(2r)-q\sqrt r/L)^q=1-o(1)$
since $q^6=o(r)$. Thus both vectors approach $w_r$ in norm. Their product on its support sums above half. Take most frequent nonempty size (empty contributes one).

**Contradiction.** Set $\Delta=(2l)^{D+1}$. Evaluate consistently as Boolean functions. Native counts use $1-(\sum f_i-r)^{p-1}$, small gates multilinear tables, foreign designated counts their trees (sum accepting path products, zero on incomplete paths). Designated native counts agree with trees modulo $I_{O(l)}$ by vacancy discrepancy on each path. Indeed path products sum to one modulo depth vacancies by telescoping missing branches. This also proves foreign recursion modulo $I_{O(l)}$ by concatenating involved trees and applying cancellation above.

Use $1-Z$ for flattened OR of inputs f with independent uniform field coefficients
$$Z=\prod_{i=1}^l(1-(\sum_f r_{if} f)^{p-1}),$$
dual for AND. Also use such $P_i=Z$ on failures $a_j$ of first i lines including imports, $P_0=1$. All degrees through these gates are at most $\Delta$ by depth, at most $(2l)^i$ at depth i. Always $1-Z\in\sum B_\Delta f$. Errors $fZ$ have total multiplication rank at shift $4\Delta$ from k at most $2S^2p^{-l}F$ for suitable choices. Fixing other columns and varying one input column gives disjoint indicators. Their direct sum factors through $Q_{k+2\Delta}$ by summing arguments multiplied by respective indicators then multiplying again by each. Average and choose successively.

Write $J_c=I_{c\Delta}+\sum B_{c\Delta}e$ over errors. Multiplying by $B_\Delta$ costs one index. To see binary discrepancies lie in $J_2$, for parent zero test Z and child tests X,Y expand
$Z-XY=Z(1-X)+ZX(1-Y)-XY(1-Z)$
using input multiples and union of lists. For singleton children take exact zero tests. Each common path times gate discrepancy from its leaf lies in $J_{O_D(1)}$ by induction. Presence uses one child path and parent error, absence uses conflict with opposite paths, summing each child's path partition before expanding $1-Z$. Concatenation substitutes leaf values by polynomial telescoping. Thus imports hold and pinned final value vanishes there. Board clauses follow by summing incident edge multiples plus vacancy for totality, or $1=(1-x)+x(1-y)$ for exclusions.

Hence $a_i\in J_C+\sum_{j<i}B_{C\Delta}a_j$ for fixed C. Partition by bounded template node values. On failed cells a premise fails or a gate discrepancy is nonzero, so multiply that witness by cell indicator dividing by its constant value. Count recursion uses just outer template by count identities. Multiply by $P_{i-1}$ to absorb earlier failures as errors. Expand both complements in $P_{i-1}(1-P_i)-P_i(1-P_{i-1})$ to obtain $P_{i-1}-P_i\in J_{C+2}$. Last prefix lies there by last failure times prefix being an error. Thus $1\in J_{C+2}$. A representative multiplied by every error into $I_{k+4\Delta}$ thus dies at shift $(C+6)\Delta\le H$. Codimension gives $1/(2v)\le2S^2p^{-l}$, impossible.

## 6. EXACT OBSTRUCTION | Diagonal CRT simulation

Reserve h disjoint two-by-two switches with $h=\lfloor v/4\rfloor$. Count one diagonal edge each modulo the other prime q. Any degree-d representation over p even up to $I_H$ restricts to degree d on these independent bits after applying the remaining board's mass-one design (fixed switches kill internal vacancies). For the residue-predicate family (or one fixed predicate via $q-1$ reserved offset switches on $h-q+1$ bits) combine outputs with weights $\zeta^r$ for a primitive q-th root (use $z^2+z+1$ over binary, or $-1$ over ternary), giving $\chi(x)=\zeta^{|x|}$.

Every degree-d approximation to this character errs on at least $\sum_{j<(h-d)/2}\binom hj$ inputs. Otherwise some nonzero multilinear f of degree below $(h-d)/2$ vanishes on errors by dimension. Then $f\chi$ has degree below $(h+d)/2$. But in product basis $1,\zeta^{x_i}$ it uses only levels above that threshold, expanding each monomial and retaining untouched factors. Impossible. Thus even randomized pointwise vanishing error fails for $d=o(\sqrt h)$ by averaging (central binomial mass $O(1/\sqrt h)$ by comparing $\sqrt h$ neighbors via consecutive ratios). Mod-six tests give either prime by summing residues. CRT splits polynomials and vacancy ideals componentwise, so requiring both components to represent the same Boolean tests inherits this obstruction. This does not bound arbitrary multiplication-rank errors.

**OPEN** unrestricted mixed Frege and arbitrary independent dense bottom lists.
