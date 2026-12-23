# 96S | Six loops (binary logs, adapting 95S)

## 1. EXACT OBSTRUCTION — multiplier rank

Tensor §5's board shift of rank R with all functions on free Boolean controls. For the hit
$[|x|\ne0\bmod2][|y|+a+b\ne0\bmod3]$
any matrix approximation of control degree d to hit times shift has mean error rank $\Omega(R)$ in **each** field on uniform controls, word lengths $n\ge100(d+1)^2$. Hence CRT sums fail. Tensor over integers dies by coprimality.

Compress shift to identity. In three fix second factor true (probability $\ge1/2$ by one bit), take $1-2$ times output. In two fix odd parity and combine three offsets linearly with constants to get cube-root phase over the extension adjoining a root of $X^2+X+1$; each offset costs $\le4$ by rank subadditivity. For either phase $\lambda^{|x|}$ multiply vector functions through degree $j=\lfloor(n-d-1)/2\rfloor$. In tensor basis $1,\lambda^{x_i}$ phase products use levels $\ge n-j$ by expanding monomials, approximant products levels $\le j+d$. Block diagonal error injects dimension $>R2^n/4$ by symmetry and central mass $\le1/\sqrt{\lfloor n/2\rfloor+1}$ by successive ratios.

Condition disjoint long sums mod two and three to equal fresh bit z and z minus one. Both branches miss with disjoint positive answer masses, so minimum splitting gives $\|u_0-u_1\|_2=\|u_0+u_1\|_2$ even on copies.

**OPEN** unrestricted Boolean pairs and residue triples.

## 2. PROVED — branching and residue triples

Bounded fan-in DAGs sound pointwise end false. Lines disjoin conjunctions (hits) of at most k affine mod-six inequations. Distribute CRT. Product row spaces have summed dimension d, $d(V|U)=d(V)-d(V\cap U)$, answers by evaluation.

Through generator rank L take closures $\bar X\supseteq X$ of rank $\le\beta d(X)$ with $X\le\bar Y\Rightarrow\bar X\le\bar Y$. Good closed answers restrict, include empty, have realizations and satisfy remembered inputs. Each line fixes its first query space; indexed line and prefix-answer pairs (counted separately by owner, including root and inputs) select memory $H_B$ including prefix, rank $\le m$ (zero at end), deciding value or alarming. Nonnegative score f on answered $Q\le H_B$ starts at one, grows by $\le4^a$ over rank increment a, reaches $2^r$ or more on full alarm. Require one good random extension from good U to larger closed W with
$$E f(Q\cap W)\le4 f(Q\cap U) \tag{1}$$
for each fixed piece on alarm-capable memories.

For $\le2^w$ indexed memories, integer $h=w\ge2$, put $\delta=2(h+3)w,r=4hw\delta,m\ge r$. Then
$$L=O(\beta m^2+mh).$$
By Markov a batch to W limits intersected score gains among $2^{(h+1)w}$ listed pieces to $2^{\delta/2}$. Let $g_B(P|U)\le2d(P|U)$ maximize positive log gain from $Q\cap U$ to Q over listed $Q\le P$ for B (zero default, ignore dead scores).

Set $R=2\beta m,K=12hR/\delta,c(X)=d(X)/m-d(\bar X)/R\ge d(X)/(2m)$. For weights $p_B$ totaling M enlarge X to Y raising cost $\le K$ so $W=\bar Y,W_C=\overline{Y+H_C}$ have $d(W_C|W)\le R$ and for every V with $D=d(V|W)\le R$
$$\sum_{B:d(H_B\cap V|W)>\delta/2}p_B\le MD/(6hR).$$
On size violation add $H_C$ for free. On weight violation add D generators modulo W, costing $\le D/m$ and raising $\sum p_Bd(H_B\cap W)$ by more than $MD\delta/(12hR)$. Ceiling mM proves budget. Assume $L\ge2mh(K+1)+R+(b_0+1)m$ for fan-in $b_0$, covering all calls.

Put $u=2^{1/(4h)},\lambda=u^{1/\delta},\phi(x)=(\lambda^x-u^2)_+,\eta_j=(u^{4j}-1)/(6hR)$. From remembered miss or absorbing alarm on $U=\bar X$, $c(X)\le(h-j)(K+1)$, walk $2^j$ steps back to such C extending on $\overline{X+H_C}$ so for all $U\le P\le\overline{X+H_C}$
$$\sum p_B\phi(g_B(P|U))\le\eta_j M d(P|U)$$
for given weights and $\le2^{(h-j+1)w}$ pieces. At $j=0$ loop on alarm or batch twice, adding premise prefixes then selected memories under closure. A realizing point misses some premise. Restrict there, gains $\le\delta$.

Else prepare and batch to W. Walk first half listing intersections with each $W_C$ (factor $\le2^w$). At endpoint E on $W_1=W_E$ scale weights by $\lambda^{a_B}$ for full first gains a. Mass becomes $\le(u^2+\eta_{j-1}R)M\le u^3 M$ since $u-1>1/(6h)$. Walk second half from $Y+H_E$ with original lists and new weights then restrict. Test on $(P+W)\cap W_1,P+W_1$ with increments totaling $d(P|W)\le d(P|U)$ by modularity. For $g>2\delta$ telescope maximizing Q through intersections with W and $W_1$. Thus $g\le\delta+g_1+g_2$, $g_1\le a_B$, and $d(Q|W)>\delta/2$. Preparation at V=P bounds contributing mass. Expanding gives
$$\phi(g)\le u^5-u^2+u^3\phi(g_1)+u\lambda^{a_B}\phi(g_2).$$
Sum using $u^5-u^2\le u^4-1$ since $u+1\ge u^4$, giving rate $(u^4-1)/(6hR)+u^4\eta_{j-1}=\eta_j$. Start empty at j=h with full pieces and unit weights. Depth forces alarm, yet on its memory $2^w-u^2\le2^w m/(6hR)$, impossible.

**Sampling.**

Use 16 permutations on n vertices with i exits per i-set or more up to half (forget orientation, drop loops). Failure $\le\sum_{0<i\le n/2}\binom ni\binom{16i}i(i/n)^{15i}<1$ by sampling without replacement and $\binom ab\le(ea/b)^b$. Incident parity odd exactly at vertex one contradicts summation. Allow $\le n/8$ pins completable after toggling a vertex in remaining giant above half (else exits require $n/2$ deletions). Solve empty by tree elimination. Giants nest so pins restrict, path flips move toggle into next giant to extend, pinned stars isolate centers hence satisfy inputs.

On b-coordinate edge blocks forbid bad stars by clauses (N coordinates). For $L=\lfloor n/(8T)\rfloor$ close X to $X+V_A$ with V both coordinate spaces there, A largest maximizing
$$Td(X\cap V_A)-|A|=(2bT-1)|A|-Td(V_A|X).$$
Then $|A|\le Td(X),\beta=1+2bT$. Supermodularity gives unions. For $X\le\bar Y$ with maximizing B for Y, adding A to B gains at least what A gained over intersection for X by conditional rank, hence $A\subseteq B$. Rows Z projected off A satisfy $Td(Z\cap V_J)<|J|$ on nonempty J by maximality. Good means allowed outputs on A, arbitrary Z. Remember input stars.

Z has T column bases per field on distinct blocks. Offer each block its individual columns in T slots per field (take direct sum in each field, combining the two matroids by disjoint union). Deleting J loses $\le|J|$ total rank. Add common dummies numbering blocks minus total dimension. Each subset spans at least its size so admits independent representatives. Solve tight proper nonempty subset first and quotient (by union), else take one nonzero and quotient by slack. Drop dummies.

Block outputs are B-bit binary inner products ($b=2B$). Extend pins, pick arbitrary other outputs and sample independent uniform fibers conditioned on Z. For $T=C(m+\lceil\log(2N)\rceil)^2$ relative rank $q\le m$ prescriptions cost $\le4\cdot2^{\epsilon q}$ times formal uniform on residues or binary tests on bits, $\le4\cdot2^{-\mu q}$ absolute on ternary tests on bits.

Before conditioning echelonize by last block (ternary residue digits independent uniform). On bits both fibers span affinely by unit differences using another pair, giving factor $1-2^{-2B}$ per ternary pivot block hence fixed $\mu>0$. Nontrivial binary signs on fibers have bias $\le1/(2^B-1)$ by summing second string first. Thus $j$ independent equations cost ratio
$\le\min(1+(2^j-1)/(2^B-1),2/(1-2^{-B}))\le2^{\epsilon j}$
by inversion or conditioning (split at $B/2$, B large).

Nontrivial joint block characters have mean modulus $\le c=19/20$. Fair varying bit costs $\le\sqrt3/2$. Inserting product sign gives $\le2^{-B/2}$ by Cauchy and orthogonal sign rows; divide sum by $1-2^{-B}$. Per coset of Z in joined rows, summed $c^{s/2}$ over characters of block weight s is $\le(1+2c^{T/2})^{d(Z)}$ by convexity on T times mean slot weight (nonzeros on chosen columns, each slot parametrizes coset). Above weight $T/(2m+2)$ total absolute contribution is $<1/4$ even over $3^q$ cosets for C large. Lighter rows span K disjoint from Z (any $m+1$ touch $<T$ blocks and Z has distance $>T$). Hence $d(K)\le q$ and K stays in tested fields. Fourier inversion gives Z $\ge1/2$ uniform, joined density ratio $\le$ unconditioned K ratio $+1/4$ summing K exactly; divide and restrict.

With prefix rank $\le n^\alpha$ for small fixed $\alpha$, residue triples cost $2^{n^{\Omega(1)}}$ lines under this condition after fixing each prefix (retaining width three). Modulo any rank-d core containing prefix, rank-one residual hits admitting private activity witnesses have span rank polynomial in d+1. Activity means formal extendibility to hit, private means active alone among chosen hits.

Strictness over unbranched test follows on s-bit x,y of distance l. For both primes use guards $\prod_{j<a_p}(1-\binom l{p^j}^{p-1})\ne0$, least $p^{a_p}>\sqrt s$. By expanding $(1+z)^l$ these test zero low digits, jointly equality. Binomials are elementary symmetric on mismatches so guards use monomial lifts through degree $\lceil3\sqrt s\rceil$. Append private bit per y and disjoin. Lifted x give identity size $2^s$ on $2^{O(\sqrt s\log s)}$ core dimensions ($s=\lfloor\log n\rfloor$). Query core leaving every retained positive-rank singleton with constant activity.

From memory U initially prefix descend residual ranks 3,2,1. Take $t=\lceil C(r+d(U))\rceil$ rounds per stage. Among current-rank hits disjoint modulo U from previous rounds' span add minimal subfamily covering activity on continuing answers. Each has private witness. Above rank one scalar consistency uses dependencies in at most one prime, so activity has bounded degree there by enumeration and Fermat. Group by prime, identity rank polynomial by monomial count.

If active every round take one per round, jointly independent modulo U. Certify truth on success, alarm on all misses. Else blank round ensures every active hit drops rank on adjoining accumulation. Decide rank zero directly.

Per triggering answer substitute dependencies using representatives spanning J disjoint from U. Score misses by formal uniform probability conditional on $Q\cap J$ times $2^{\epsilon d(J|Q)}$. Growth costs at most three per dimension, (1) by tower averaging since intersection increments are independent modulo old domain. Initial cost $\le((1-3^{-3})2^{3\epsilon})^t$. For small epsilon and large C sum over stages and $3^{d(U)}$ answers costs below $2^{-r}$, full alarm contributing one. Normalize, omit empty alarms. Thus m polynomial in $w+n^\alpha$. Take w sufficiently small power dominating $4n^\alpha$ so $2^{w/2}$ lines fit and $T^2m^2=o(n)$, impossible.

## 3. PROVED — Boolean pairs

Give each bit $K=\lceil n^{2\alpha}\rceil$ copies with one-hot selector (prefix ORs and pair exclusions). Guard star clauses for all copy choices by selectors. Independently choose uniform indices fixing selector circuitry, pin unchosen data fairly, restoring hard clauses.

Ignore selector coordinates. Except binary pairs require one side in prefix plus perturbation on $\le s=\lceil n^\alpha\rceil$ bits. For mixed pairs fix decompositions beforehand and require polynomially many distinct perturbation coefficient traces on every $j$ coordinates in $1+j+s$ (prefix fixed per branch, shifts unrestricted). Same exponential lower bound. This includes bounded supports. Disjoint s-sums on both sides of mixed pairs need linear-in-pair-count prefix rank under fixed support allowance by private pivots after omitting touched bits (a subfamily of constant fraction avoids each other's edits by greedy independent set).

Before restriction use fixed decompositions and both greedies below, counting prior core rank before pinning. Per ordered prime type greedily select
$t=\lceil CK(s+1)(r+n^\alpha)\rceil$
pairs with perturbation having a fresh bit and partner independent of preceding partners outside marked coordinates and current perturbation. Mark perturbation and fresh witness of independence there on at most t columns (column basis).

If t reached keep $q\ge t/(2s+1)$ pairs whose perturbations avoid retained witnesses (each meets at most s, repeatedly delete minimum-degree vertex and neighbors). Partners independent there by triangular testing. On a column basis report selected index per copy group if in basis and independent coin heads, else silence. Except with probability $e^{-\Omega(q/K)}$ get $b\ge q/(4K)$ columns by independent groups (exponential moment of minus count with mean count $q/(2K)$). Retain b independent rows there.

Conditional on reports each perturbation bit survives with probability $\le2/K$, independently across groups. More than $\gamma b$ survivors on these sides costs $\le(2es/(K\gamma))^{\gamma b}$ by subset union. Enumerate hypothetical selector, prefix and survivor answers without conditioning random pins on consistency. Expose side pins in selection order skipping sides whose chosen fresh pivot survived. Conditional firing chance $\ge1/2$ makes $<b/8$ successes cost $\le e^{b/8}((1+1/e)/2)^{(1-\gamma)b}$. Remember rows and surviving side bits; certify truth or alarm on $\ge b/8$ independent partner zeros. Per pattern score agreement on intersection times $2^{-\mu d(J|Q)}$ by §2 sampling (J on restricted partners). Union and initial sums fit with $\gamma<\min(.01,\mu/32)$ and C large.

If stopped early remember marks in both fields and selected partners. Each pair either has a core side or both supported mod core on perturbation. In latter repeatedly pick pairs with both supports nonempty and union $\ge3$ off marks, marking union. For any shifts success probability on fresh bits exceeds constant c: mixed failure identically forces ternary form to vanish on parity half hence supported on parity variables, impossible for $\ge3$ by pair flips (all pairwise signed coefficient sums zero); ternary multilinear product zero forces $a_i b_j+a_j b_i=0$ for $i\ne j$, hence equal supports of size $\le2$. Positive atoms are uniformly large since counts per coefficient type mod 6 have positive atoms $\ge1/32$ (averaging after five trials preserves minimum).

Stop at $B=\lceil C'(r+d(\text{prior core}))\rceil$. Reaching B gives certain truth after restriction except exponentially small probability. Use same survivor estimate without reports on $sB$ bits, skipping picks with fresh survivors. Sequential failure costs $(1-c)^{(1-\gamma)B}$ per assignment. Choose gamma sufficiently small. Union over survivors, core answers, prefixes and lines works throughout. The auxiliary coins only witness existence.

Else remember marks. Expand local pairs by assignments on remaining two or fewer bits with two core guards. Run §2 rounds at binary ranks two and one then ternary singletons. Core-sided pairs at positive rank are guarded singletons. For expansions group by binary consistency equations on U (support two gives polynomial possibilities by pivot projection), and if mixed by perturbed side core guard (polynomial by coefficient trace on marks). On group witnesses these hold, leaving one-field bounded degree. Charge binary misses as before, ternary zeros by agreement. Memory stays polynomial.

## 4. PROVED — simultaneous quadratic restriction

On partial matchings write $B_j$ for edge products' span through degree j, $I_j=\sum u_i B_{j-1}$ for vacancies $u_i=1-\sum_{e\ni i}x_e$. Freeze d quadratics (primes mixed) from sides $N+g,N$ to constants mod $I_8$ on $v+g,v$, $g\le v,v\ge3$, N sufficiently polynomial in $d+v$. Old edges depend on $\le4$ surviving edges, old vacancies persist or vanish; surplus balanced pairs are pinned.

First freeze polynomially many affine forms mod 2,3,4 plus binary inversion parity. Label disjoint $2\times2$ squares switching perfect matchings by alternating changes and parity change 1 (external comparisons change evenly). Per future cell and pair reserve separate batches. Pick squares growing subgroup in each batch until stuck. Batch subgroups descend so polynomially many squares in log ambient order suffice for $C\log$ order consecutive equal groups. Fair subset sums there fill group by inversion (nontrivial characters pay $\le\cos(\pi/12)$ per batch). Group contains surviving changes hence pure parity by summing three rectangles cyclically on $2\times3$. Subtract additive parts via reference row/column leaving rectangle changes. Switch conditional on each monomial to cancel these and inversion terms. Affine sums become constants plus linear vacancies, so $\binom L2\bmod2$ for integral affine L controlled mod 4 freezes mod $I_2$ by binomial addition and idempotence.

Reserve $C(d+1)$ collections per surviving monomial through degree 4. Units are two disjoint square bundles each toggling between two orientation strings (all squares vertex-disjoint). Require polar (mixed difference vector) zero between bundle directions across units. Greedily add units increasing within-unit polar span in either prime per collection ($\le d$ each). Let H intersect collection spans componentwise.

For each scalar functional in one field killing one collection span, remaining scalar polar matrices on mutually disjoint squares have polynomial rank. Orthogonality to earlier bundles takes $\le h$ tests across fields ($h=2d\times$ unit budget). Put $b=4(h+1)$ and allow bundles through b squares. On b disjoint squares two Boolean strings collide giving nonzero admissible difference in each field; hence on any list admissible differences span codimension $<b$ (else collide on b independent coordinate images mod span). Rank $\ge2b$ between two disjoint lists permits admissible directions pairing nontrivially, contradiction.

Choose such functionals spanning $H^\perp$. For each remove vertices of a maximum invertible minor. On fresh disjoint rectangles R,S scalar polar equals $L(R)^t M L(S)$ by bordering, L listing pairings with anchor rows and columns. Use symmetric M on remaining label span. Remove successive rectangle label bases until two consecutive spans coincide (nested). Pairing those bases proves symmetry there. In coordinates extended linearly subtract products of affine labels realizing this polar (diagonal half squares in three, integer binomials in two).

For zero disjoint polar, signed sums on permutations of ordered row and column triples are constant. Changing third row gives sum over its possible columns of polar pairings between oriented complementary rectangles and third-row cell change. Replace each such column by one fresh column since difference pairs disjoint rectangles. Complementary rectangles oriented cyclically sum to zero. Transpose similarly. Hence zero in three by antisymmetry. In two subtract inversion which has sum one and zero disjoint polar. Now affine modulo $I_2$ by §5 good spanning and triangularity since two singleton classes test disjoint polar, one double class tests signed triple sum (only degree two needed, no remainder design necessary).

Pin removed vertices and set unit baselines. Apply affine tool to product labels, inversion, leftover affine terms for low functionals and bundle first differences. Modulo vacancies baseline has nonconstant coefficients in H after rewriting by linear splitting, degree $\le4$. Unit effects add as constant four-choice tables; per monomial their sums realize a translate of H. Under independent uniform choices each character nontrivial on H loses a constant factor per collection (some mixed difference detected by CRT). By inversion probabilities within a coset differ by $<1/|G|$; a most likely value shifts arbitrarily by H. Pick it or its correction per monomial. Vacancy degrees fit by doubling old degrees and adding 4 for choice indicators.

## 5. PROVED — alternating Frege

Exactly one incident edge per vertex on $n+g,n$. Fixed depth D flattening binary AND/OR, free negation. Fixed finite sound Frege templates under substitution plus empty and last-bit count recursion. Each step including premises allows one prime for unrestricted counts. Switch freely via common formulas allowing ordinary gates, mod 2,3,6 counts through fan-in l and consistently designated longer counts (include long foreign prefixes used). Extra variables zero.

Designated levels 1 through D count signed literals or earlier designated outputs. Bound summed multiplicity rank over dividing primes per level by $n^\alpha$ after removing two arguments per list (two stars and additive terms at bottom). Outputs feeding below D require at most one exception recursively, into D allow up to two unary exceptions or two bottom stars.

Shrink D times to successively small powers ending at $n_0$ by §4 affine tool (without inversion or pair switches, one collection per cell), quadratic at D. Choose powers then $\alpha>0$ small to fit budgets. Substitute exception tests everywhere including vacancy. Unary partner functions are affine and two-partner quadratic by indicator expansion. Thus freezing bases leaves local sums modulo bounded-degree vacancies. Final tests need bounded partner queries.

Set $n_{i+1}=\lfloor n_i^{1/8}\rfloor,W=n_D,s=\lfloor\log W/30\rfloor,g=6^s,l=\lfloor2^{s/(2D+2)}\rfloor$. Symbol size S padded to n has $\log S=\Omega(l)$. Suppose $t=\lceil\log(2S)\rceil\le l/8$.

Build partner trees bottom-up on common gates in D pinning rounds. Queries pin free incident edges. Prune fixed queries, concatenate short gates, flip negations. Ordinary gates reset to t so depths $\le T=t l^D$.

For OR take accepting child paths as terms (dual AND). Pin uniform matching size $r=N-u$ on $N=n_i,N+g,u=n_{i+1}$. Reject without compatible term, else query both ends of first compatible term's fresh edges skipping known vertices. Accept if realized else repeat. Stop deterministic bad path after batch reaching t. Plant $t/2\le j\le t+T$ fresh term edges into pins, disjoint since both ends queried. Record batch sizes, fresh term indices and up to 2j partner indices, $\le(32Tu^2)^j$ choices by compositions. Decode first present term (earlier conflicted), remove fresh edges, install recorded answers and repeat. Index among current free vertices since later plants avoid earlier answers. Erase answers to recover pins. Consecutive matching counts have ratio $\le2u^2/(r+1)$ above r, failure per gate $\le\sum_{j\ge t/2}(64Tu^4/(r+1))^j<1/(2DS)$.

Pin false path of earliest common line admitting one, including final false. Keep producing prime's steps through it with earlier common imports. Now sides $m=v+g,v\ge W-T$.

**Rank.** Over native p, $Q_j=B_j/I_j,F=\sqrt{m!v!}$, dimension $\le F$, shift $Q_k\to Q_{k+H}$ ($H=2^s-1$) retains rank $\ge F/(2v)$ somewhere.

Height h is longest increasing edge chain ending there in both indices. Good requires h earlier unused indices each axis. Weight by sum of products of reversed one-based indices. On column failure remove witnessing h-chain on rows R leaving L. Split free columns of L into U originally unused before chain end and remainder T. Since $|U|<h$,
$$0=x_L\prod_{i\in R}\sum_{j\in U}x_{ij}=x_L\prod_{i\in R}(1-u_i-\sum_{j\in T}x_{ij}).$$
Modulo lower degrees and vacancies this sums injections into T up to sign, original uniquely heaviest by earliest choice and increasing pairing. Transpose and induct for good spanning.

On $b=(g/p^s)(p+2)^s$ total vertices surplus g build mass-one evaluation sum killing $I_H$. Start $g/p^s$ isolated rows degree zero. Replace vertices by p+1 copies plus opposite center. Sum independent p+1 colors per old vertex and edge preserving mass. Surplus multiplies by p. Join centers to copies colored by incident match or own color if vacant. Pair remaining like copies across matches. Copy vacancies and parallel edges equal old vacancy or edge times color inequality with copy index. Center edges equal one minus sum of these for that copy. Others and center vacancies vanish. Thus vacancy tests through $2D+1$ expand into at most that many factors including vacancy. Singleton objects cancel by color summation, else idempotence leaves at most D old factors killed inductively. Pad fixed pairs.

For good size k with $v-k-\max h\ge b-g$, form squares of height classes h plus h-th unused row and column. Tensor signed permutation sums there with design on remainder. Class size q needs q factors by swapping two free rows so $I_{k+H}$ dies. At degree k original uniquely lightest among nonzeros by latest indices and decreasing pairing within squares, unique completion. Thus triangular independence.

Insert columns in row order into increasing tableaux bumping first larger down successive rows or appending. Record row indices at added boxes. Bumps move weakly left by column increase preserving shape and strictness. Remove largest recording corner carrying upward replacing rightmost smaller (above or further right), inverse by same inequalities. Thus bijection with equal-shape pairs on used sets. First-row slot h tracks least end of length-h chains by replacement, hence labels least column and first row at height h. Prepend sorted unused sets as first rows giving tableaux exactly for good matchings.

With tableau counts $f^\lambda$ on consecutive labels, $w_r(\lambda)=f^{(r-|\lambda|,\lambda)}/\sqrt{r!}$ (invalid zero) are unit vectors by permutations. Counts by lower shape equal $F w_m w_v$ pointwise giving upper bound. On support of $w_r,r=m-12^s$ slack suffices.

For $q=m-r,v-r$ put $L=\lceil\sqrt q r^{3/4}\rceil,M=r+L$. In uniform permutation of M count Y final L labels in recording row one. Given shape moving specified first-row labels earlier by adjacent swaps weakly increases joint probability (each swap preserves decreasing prefix row counts injectively). Conditional mean $\ge L f^{\lambda^-}/f^\lambda$ deleting M there. Squaring and averaging gives $EY^2\ge L^2/M$ since every smaller shape extends there. For probability P first q of those L occur there counting ordered distinct successes gives
$LP^{1/q}\ge\|(Y-q)_+\|_q\ge\|Y\|_2-q$.
Prefix ranks uniform give by counting first-row extensions
$\langle w_r,w_{r+q}\rangle=P\sqrt{(r+q)!/r!}\ge(1-L/(2r)-q\sqrt r/L)^q=1-o(1)$
since $q^6=o(r)$. Thus both approach $w_r$ in norm, product on support sums above half. Take most frequent nonempty size.

**Simulation.** Use exact negations, short tables, native counts $1-(\sum f_i-r)^{p-1}$, designated local functions (native consistent modulo bounded vacancies). For foreign recursion query full and prefix local arguments and last argument (all for short lists). Resulting constant sum discrepancy belongs to bounded vacancy ideal on remaining board so zero by design in each dividing prime. Sum paths modulo $I_{O(l)}$ by telescoping missing vacancy branches.

Use $1-Z$ for flattened OR with independent uniform coefficients
$Z=\prod_{i=1}^l(1-(\sum_f r_{if}f)^{p-1})$,
dual AND. Also use $P_i=Z$ on first i failures $a_j$ including imports, $P_0=1$. Degrees $\le\Delta=32(2l)^{D+1}$ (each input edge has degree $\le4$, a final designated test expands on $\le4$ partner states giving degree $\le16$, yielding $32(2l)^i$ through depth $i$ and one extra factor $2l$ for prefixes; errors have degree $\le2\Delta$). Always $1-Z\in\sum B_\Delta f$. Errors $e=fZ$ have total multiplication rank from k at shift $4\Delta$ at most $2S^2p^{-l}F$ for some choices. Varying one column gives disjoint indicators whose direct sum factors through $Q_{k+2\Delta}$ by summing arguments multiplied by indicators then multiplying again by each. Average columns conditionally on earlier gates.

Put $J_c=I_{c\Delta}+\sum B_{c\Delta}e$. Binary discrepancies lie in $J_2$ by expanding parent vs child zero tests
$Z-XY=Z(1-X)+ZX(1-Y)-XY(1-Z)$
using input multiples and list union. Each common path times discrepancy from leaf lies in $J_{O_D(1)}$ inductively. Presence uses one child path and parent error; absence conflicts with opposite paths so sum child partitions before expanding $1-Z$. Concatenation telescopes leaves. Thus imports hold and pinned line vanishes there. Board clauses use edge multiples plus vacancy (totality) or $1=(1-x)+x(1-y)$ (exclusions).

Hence $a_i\in J_C+\sum_{j<i}B_{C\Delta}a_j$. Partition by bounded template node values; on failed cells multiply failed premise or discrepancy by cell indicator dividing by its nonzero value. Multiply by $P_{i-1}$ absorbing earlier failures as errors. Expanding complements in $P_{i-1}(1-P_i)-P_i(1-P_{i-1})$ gives $P_{i-1}-P_i\in J_{C+2}$. Last prefix lies there (last failure times prefix is error), so $1\in J_{C+2}$. Common kernel of errors dies at shift $(C+6)\Delta\le H$. Codimension gives $1/(2v)\le2S^2p^{-l}$, impossible.

## 6. PROVED — real bottoms

Before §5 allow m common strict affine thresholds and true bounded Boolean axioms on them and bits. Per test reserve $B=Cm^2v^2$ switches greedily of largest absolute alternating change on unused vertices, leaving v columns after balanced pins ($2mB+v\le n$, v polynomial for §5). Require remaining entries bounded by smallest respective reserved magnitude H. Fair orientations freeze all on partial matchings. Motion from empty $\le vH$. For $H>0$ condition on other switches, orienting for positive increments. Dangerous subsets meet a random maximal chain $\le2v+1$ times hence cost $O(v/\sqrt B)$ by central mass. Arbitrary column offsets allowed before entry bound on column-complete matchings by adding totals to bias; these suffice since bounded axiom paths extend to column-complete matchings, giving identities mod bounded vacancies.

**EXACT OBSTRUCTION.** For each binary row digit test whether more than j ones are vacant, $0\le j<g$ (half-integral cutoffs). Any two surviving rows can trade vacancy changing some additive test.

**PROVED.** Per prime, fixed maps $r_a(i),c_a(j)$ to cyclic groups of orders $q_a$ ($\sum q_a\le d$) with residual lists $\sum_a h_{L,a}(r_a(i)+c_a(j))$ give rank $\le d$ ($d_2+d_3$ jointly) by residue expansion. Individual matrix savings alone fail since all $q$ cyclic sum indicators with $(q,6)=1,n/q>ql+1$ keep rank $\ge q-1$ mod additive parts even deleting $l$ stars each (outside deletions every residue remains; additive combinations have constant first differences hence constant values).

**OPEN** unrestricted hybrid Frege and repeated quadratic levels.
