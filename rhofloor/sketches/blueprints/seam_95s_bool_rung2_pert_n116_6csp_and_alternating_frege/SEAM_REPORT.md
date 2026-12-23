# 95S | Six loops on modular proofs

**PROVED.** Binary logs. Walk, gadgets and board proof adapted from 93S–94S. Semantic bounded fan-in DAGs end false, each inference sound on all points. Lines disjoin hits conjoining k or fewer mod-six affine inequations. Split by CRT and distribute. Use product row spaces over fields two and three, summed dimension d, $d(V|U)=d(V)-d(V\cap U)$, answers by evaluation.

## PROVED — common walk

Through generator rank L use closures $\bar X\supseteq X$ of rank $\le\beta d(X)$ with $X\le\bar Y\Rightarrow\bar X\le\bar Y$. Good answers on images restrict to smaller images, include empty, are realizable, and satisfy remembered inputs. Line B remembers $H_B$ of rank $\le m$ (zero at the end), deciding truth or falsity on all realizations or raising alarm. Score f on answered pieces $Q\le H_B$ starts at one, is nonnegative and grows by at most $4^a$ over rank increment a. Require $f(H_B)\ge2^r$ on alarm. From any good U to larger closed W require one good random extension with
$$E f(Q\cap W)\le4 f(Q\cap U) \tag{1}$$
for each fixed piece. Track only alarm lines.

For at most $2^w$ lines, integer $h=w\ge2$, put $\delta=(h+3)w,r=4hw\delta,m\ge r$. Then
$$L=O(\beta m^2+mh).$$
Indeed a batch to W can keep every intersected score among $2^{(h+1)w}$ listed pieces within factor $2^\delta$ by Markov. Write $g_B(P|U)$ for the maximum positive log gain from $Q\cap U$ to Q over listed $Q\le P$ for B, zero for dead scores or empty maximum. It is at most $2d(P|U)$.

Set $R=2\beta m,K=12hR/\delta,c(X)=d(X)/m-d(\bar X)/R\ge d(X)/(2m)$. Given weights $p_B$ of mass M, enlarge X to Y at cost increase $\le K$ so $W=\bar Y,W_C=\overline{Y+H_C}$ have $d(W_C|W)\le R$ and for every V with $D=d(V|W)\le R$
$$\sum_{B:d(H_B\cap V|W)>\delta/2}p_B\le MD/(6hR).$$
On size violation add $H_C$ for free. On weight violation add D generators modulo W, costing $\le D/m$ and raising $\sum p_Bd(H_B\cap W)$ by more than $MD\delta/(12hR)$. Its ceiling mM proves the budget. W grows strictly. Assume $L\ge2mh(K+1)+R+(b_0+1)m$ for fan-in $b_0$, licensing these tests and all calls below.

Put $u=2^{1/(4h)},\lambda=u^{1/\delta},\phi(x)=(\lambda^x-u^2)_+,\eta_j=(u^{4j}-1)/(6hR)$. Starting at a certified miss or absorbing alarm remembered on $U=\bar X$, $c(X)\le(h-j)(K+1)$, walk $2^j$ steps backwards to such a C with good extension on $\overline{X+H_C}$ so for all $U\le P\le\overline{X+H_C}$
$$\sum p_B\phi(g_B(P|U))\le\eta_j M d(P|U)$$
for given weights and $\le2^{(h-j+1)w}$ pieces. At $j=0$ loop on alarm or batch adding all premise memories under closure. A realizing point misses some premise. Restrict there, gains $\le\delta$.

Otherwise prepare and batch to W. Walk first half there listing pieces intersected with each $W_C$ (factor $\le2^w$). At endpoint E on $W_1=W_E$ multiply each weight by $\lambda^{a_B}$ for its full first gain a. Mass becomes $\le(u^2+\eta_{j-1}R)M\le u^3 M$ since $u-1>1/(6h)$. Walk second half from $Y+H_E$ with original lists and new weights, then restrict. Both costs fit. Test halves on $(P+W)\cap W_1,P+W_1$ respectively, increments summing to $d(P|W)\le d(P|U)$ by modularity. For $g>2\delta$ telescope maximizing Q through intersections with W and $W_1$. Thus $g\le\delta+g_1+g_2$ with half gains, $g_1\le a_B$, and $d(Q|W)>\delta/2$. Preparation at V=P bounds contributing mass. Expanding gives
$$\phi(g)\le u^5-u^2+u^3\phi(g_1)+u\lambda^{a_B}\phi(g_2).$$
Sum using $u^5-u^2\le u^4-1$ since $u+1\ge u^4$, giving rate $(u^4-1)/(6hR)+u^4\eta_{j-1}=\eta_j$. Start empty at j=h with full pieces and unit weights. Depth forces alarm, yet on its memory $2^w-u^2\le2^w m/(6hR)$, impossible.

## PROVED — hard inputs and sampling

Take 16 permutations on n vertices with i exits or more per i-set up to half (undirected arcs, drop loops). Failure probability $\le\sum_{0<i\le n/2}\binom ni\binom{16i}i(i/n)^{15i}<1$ by sampling without replacement and $\binom ab\le(ea/b)^b$. Edge bits require odd incident sum only at vertex one, impossible by addition. Allow $\le n/8$ pins completable after toggling a vertex in remaining giant above half (else exits require $n/2$ deletions). Solve empty by tree elimination. Giants nest so pins restrict, path flips move toggle into next giant to extend, pinned stars isolate centers hence satisfy inputs.

Use constant b-coordinate edge blocks excluding bad star strings by clauses ($N=\Theta(n)$ coordinates). For $L=\lfloor n/(8T)\rfloor$ close X to $X+V_A$ with V both coordinate spaces there, A largest maximizing
$$Td(X\cap V_A)-|A|=(2bT-1)|A|-Td(V_A|X).$$
Then $|A|\le Td(X),\beta=1+2bT$. Supermodularity gives unions. For $X\le\bar Y$ with maximizing B for Y, adding A to B gains at least what A gained over intersection for X by conditional rank, hence $A\subseteq B$. Projected old rows Z off A satisfy $Td(Z\cap V_J)<|J|$ on nonempty J by maximality. Good means blocks realizing allowed pins on A, arbitrary answers on Z, restricting by nesting. Remember full input stars.

Z has T column bases per field on distinct blocks. Offer block columns individually in T slots per field. Deleting J loses $\le|J|$ total rank. Add common dummy options numbering blocks minus slot dimension. Each subset spans at least its size so admits independent representatives. Solve proper nonempty tight subset first and quotient (condition by union), else choose one nonzero and quotient using strict slack. Singleton immediate. Drop dummies.

Extend pins, choose arbitrary outputs elsewhere. On residues take $T=1$, majority of three binary inner products on disjoint B-bit string pairs reading binary components. Force two products avoiding pivots per block independently uniformly on desired fibers. Draw other free components uniformly, solve pivots. Relative rank q prescriptions cost $\le2^{\epsilon q}$ times uniform for small fixed $\epsilon$, B large. Elimination preserves rank. On a fiber nonconstant linear signs have mean magnitude $\le1/(2^B-1)$ by summing second string first in signed transform. Thus j independent binary equations cost ratio
$\le\min(1+(2^j-1)/(2^B-1),2/(1-2^{-B}))\le2^{\epsilon j}$
by inversion or conditioning (split at $B/2$). Multiply by echelonizing by last group.

On bits use one product, $T=C(m+\lceil\log(2N)\rceil)^2$, independent uniform fibers conditioned on Z. For single-field tests of relative rank $q\le m$ atom bounds are
$$4\cdot2^{-(1-\epsilon)q}\ (2),\qquad4\cdot2^{-\mu q}\ (3).$$
Before Z use preceding binary bound, ternary by echelon with factor $1-2^{-2B}$ per pivot block (both fibers span affinely by unit differences using another pair), hence fixed $\mu>0$.

Any nonidentity joint block character has mean modulus $\le c=19/20$. On fair bits one varying bit gives $\sqrt3/2$ at most. Inserting product sign gives $\le2^{-B/2}$ by Cauchy and orthogonal sign matrix rows. Divide sum by $1-2^{-B}$. Per coset of Z in joined rows, summed $c^{s/2}$ over characters of block weight s is $\le(1+2c^{T/2})^{d(Z)}$ by convexity on T times mean slot weight (nonzeros on chosen columns, each slot parametrizes coset). Thus above weight $T/(2m+2)$ total absolute contribution is $<1/4$ even over $3^q$ cosets for C large. Lighter rows including equality span K disjoint from Z since any $m+1$ together touch fewer than T blocks and Z has minimum weight above T. Hence $d(K)\le q$ and K pure test field. Fourier inversion by geometric sums gives old syndromes at least half uniform, joined density ratio at most unconditioned K ratio plus $1/4$ by summing K exactly. Division proves bounds. Restrict samples for extensions.

## 1. PROVED — Boolean pairs

Replace each bit by XOR of $s+2$ clones (enumerate bad strings), s fixed. Per line take A of rank $a\le N^\alpha$ for small fixed $\alpha>0$. Each split pair involving field three needs one row in A plus a perturbation on $\le s$ bits. For mixed pairs with nonzero perturbation allow uniformly polynomially many distinct A-shifts in $1+a$. Then line count is $2^{N^{\Omega(1)}}$. Zero perturbation includes the old cover. Disjoint mixed unit pairs already need linear cover rank.

Independently retain one uniform clone per group, pin others by fair bits, complement survivors to recover hard clauses or tautologies. Expand perturbed sides by assignments on perturbation bits, giving bit patterns with affine nonzero guard on A and arbitrary partner inequation. Explore each line separately under this restriction. Nodes share a prefix of pattern bits on exposed groups, initially empty. Put $t=\lceil C_1(r+a)\rceil$.

At each node greedily select patterns with remaining bits fresh and guard enabled at some A-answer enabling fewer than t previous selections here. Require partner independent of earlier partners in its field after projecting off exposed groups and its own remaining bits. Subtract successful preceding partners matching their pivot values, choose nonzero pivot outside exclusions. Expose pivot and remaining pattern groups. Success means pivot survives and remaining pattern bits pin as prescribed, conditional probability $\ge\rho>0$ even within one group. Successful partners stay independent on survivors by elimination. Color avoiding earlier enabled colors at the witness with t colors. Within color and guard prime evaluations on witnesses are triangular with nonzero diagonal of rank $\le a+1$, so $\le2t(a+1)$ picks.

Pass patterns touching newly exposed groups to children grouped by additional prescribed bits and values there, inheriting exposures. Depth $\le s$ gives polynomial nodes in $r+a$. Conditional on ancestors alone, for each A-answer enabling t picks at least $\rho t/2$ of its first t succeed except with probability $\exp(-\Omega_s(t))$ by iterating conditional exponential moments of minus success (factor $\le1-\rho+\rho/e$, pad missing trials by successes). Union over nodes, $3^a$ answers and $2^w$ lines works for large $C_1$.

Remember A, exposed groups and selected partners after restriction. When prefix holds with t enabled, use first t. Certify truth on a successful hit or alarm on failure of $\ge\rho t/4$ independent successful partners in one field. On continuing answers each unpassed pattern with prefix and guard true has partner in memory plus remaining bits by maximality. Discard those lacking this dependence and substitute prescribed bits into partners otherwise.

**PROVED — rounds.** From accumulated memory U, process descending residual ranks $j\le k_*=\max(2,s)$, keeping residual ternary singletons (possibly guarded on A) for a final stage. Activity at a continuing U-answer means formal extendibility to hit. Take $t'=\lceil C_2(r+d(U))\rceil$ rounds/stage. Among rank-j hits disjoint mod U from this stage's span, pick an inclusion-minimal subfamily covering all active answers and add its rows; each pick has a private witness.

Group by type, prime, and for local patterns by node, mixed-pair guard, and consistency equations of remaining bit literals on U ($\le s$ equations on support-$\le s$ U-rows, polynomially many by pivot-coordinate projection). Prefix holds on group witnesses. Remaining activity varies in one field (also for binary pairs or singletons with a fixed guard at positive residual rank). Indicators form a bounded-degree identity over that field by Fermat (listing consistent scalars), giving poly rank.

If active every round choose one per round, jointly independent modulo U by construction. Certify true on success or alarm on all misses. Otherwise every active hit drops rank upon adding accumulation to U by coverage in an empty round. Decide rank zero exactly. Thus $m=\mathrm{poly}(r+N^\alpha)$.

Per triggering U-answer substitute dependencies. On the span J of independent representatives modulo U score binary misses by formal uniform probability conditional on $Q\cap J$ times $2^{\epsilon d(J|Q)}$. For ternary prescriptions and tree alarms in either field use agreement on $Q\cap J$ times $2^{-\mu d(J|Q)}$, decreasing $\mu$ if needed. Growth costs at most three per dimension. Intersecting with batch domains gives new dimensions independent modulo old domain so (1) follows termwise by sampling and tower averaging. With $0<\epsilon<-\log(1-2^{-k_*})/k_*$, initial terms cost $\le\max((1-2^{-k_*})2^{k_*\epsilon},2^{-\mu})^{t'}$, or $2^{-\mu\rho t/4}$ per node and A-answer. Even summing over $3^{d(U)}$ answers per stage and all node charges costs below $2^{-r}$ for small $\epsilon$ and large constants. Normalize sum (omit empty alarms), full alarm contributing at least one before normalization. Take w a small power of N and similarly $\alpha$ so $T^2m^2=o(n)$, contradicting the walk.

## 2. EXACT OBSTRUCTION — adaptive menus

Allow B transcript spaces H of rank $\le m$ with the same certificates, score growth and alarm threshold, total initial mass M. For each good U allow any random selected transcript jointly realizable with U, requiring
$$E[1_{\rm selected\ H}f_H(H)]\le4f_H(U\cap H).$$
This follows under a common point law satisfying (1) on all requested spaces.

On uncloned bits use $\bigvee_{i\le t}(a_i\ne0\land b_i\ne0)$, $t=m+1$, disjoint sums of D first bits over two and three respectively, $D>100(T+C\log(2+m+2t))(m+2t),L\ge m+2t$.

**PROVED — packing.** In dimension d greedily select entries under caps $J\dim V$ in each product subspace V, $J=C\lceil\log(2+d)\rceil$. Tight spaces close under sum by counting and modularity. Omitted entries lie in largest tight G. Selected there split into J bases per prime by representatives with J slots, assigning each entry once via one projection. Subset sums fill G. Under fair inclusion nontrivial phases cost modulus $\le c=\sqrt3/2$ without interprime cancellation. Summed moduli are $\le(1+2c^J)^d<2$ by slot convexity as above, so inversion gives positivity.

Apply to bit-flip increments from any point on an H basis and all pairs. All but $J(m+2t)$ or fewer columns lie in G, giving full pair projection by disjoint supports. Fixing H costs codimension $\le m$ so still surjects onto some pair. Hence no H certifies falsity.

Draw t ordered distinct first bits $z_i$ from P fresh blocks. Answer $a_i-z_i,b_i-z_i$ by $0,-1$. Their span U is closed and good by long disjoint supports and forces falsity. For fixed H both new rows increase rank modulo H unless the fresh unit lies in H plus paired rows and preceding units in either field, conditional probability $\le(3m+2t)/(P-t)$ by dimension. Each exception adds at most two intersection dimensions. Iterate expectations of $4^{d(U\cap H)}$ and sum charges using certain alarm, giving
$$2^r\le4M(1+15(3m+2t)/(P-t))^t.$$
Thus under $M\le B$ and $P/m^2\to\infty$ even unit charges per branch require $(1-o(1))2^{r-2}$ branches, feasible on polynomial instances.

**OPEN** unrestricted Boolean pairs and other adaptive charges.

## 3. PROVED — $2^{\Omega(N^{1/16})}$ unrestricted residue pairs

Process all residue hits jointly at ranks 2 and 1 (incl. ternary singletons, no Boolean stage), scoring jointly with hit prob $\ge3^{-k}$. Rank-2 activity is constant; rank-1 with fixed atom uses its nonvanishing; two varying atoms exclude $\le2$ values mod 3 or force one affine equality mod 2. Affine nonvanishings suffice. Group rank-1 witnesses by activity prime; values on witnesses form a diagonal of rank $\le1+d(U)$. Stages cost $O(r),O(r^2)$, giving $n=O(w^{16})$.

At width three require mod any rank-d core a uniform polynomial span rank in $1+d$ for rank-1 residuals admitting an activity identity on some core answers. This gives $2^{N^{\Omega(1)}}$ lines. It bounds each last-round addition, higher ranks having dependencies in at most one field so bounded-degree activity there. This includes labelling each hit by a prime whose labelled row spans collectively meet each u-space in polynomially many vectors. Group by label and labelled consistency equations on core for all scalar tuples, polynomial possibilities, leaving bounded degree over other field. Strictness follows from common binary $z\ne0$ conjoined with all pairs of nonzero tests on nonzero forms from separate u-spaces in opposite primes. Labels cannot cover the grid by polynomially many rows and columns. With z fixed use width two on applicable witnesses, else rank-one residuals lie on z.

## 4. EXACT OBSTRUCTION — residue triples

For polynomial cap $m\ge1$ take $s=\lceil C\log r\rceil,2^s>2m$. For s-bit x,y of distance l and least powers $p^{a_p}>\sqrt s$ use
$$F_{py}=1-\prod_{j<a_p}(1-\binom l{p^j}^{p-1})\pmod p.$$
Binomials give digits by expanding $(1+z)^l$ in base p and are elementary symmetric in mismatches. Thus F is affine on squarefree monomials through degree $\lceil3\sqrt s\rceil$. Tests $F_{py}\ne1$ jointly select x=y since powers' product exceeds s. Append private binary nonzero per y.

Use first coordinates in separate blocks. Monomial blocks plus one private block cost $d=2^{O(\sqrt s\log s)}$ full dimensions. Disjoin $q=\lfloor r/(8d)\rfloor$ copies with disjoint variables. For $\log B\le q$ in §2 choose indices so every H misses some chosen private row modulo all monomial blocks, since random tuple failure costs $\le B(m/2^s)^q$ by independence of private rows. Pin monomial blocks to lifts and chosen private bits zero, filling these blocks U to allowed outputs by untouched products. U closed and good forces falsity but every H is ambiguous by varying a missing row while preserving H and lifts. Hence $2^r\le4M4^{qd}$, ruling out $M\le B\le2^q$ for this $q=\lfloor r/(8d)\rfloor=r^{1-o(1)}$.

**OPEN** unrestricted residue widths above two.

## 5. PROVED — sparse and dense bottom counts

OPHP clauses require exactly one edge per vertex on sides $n,n+g$. Fix depth D flattening binary AND/OR, negations free. Use fixed finite sound Frege templates under substitution and count axioms (empty and last-bit recursion). Each step including premises has one native prime 2 or 3 for unrestricted counts. Common gates are ordinary Boolean, mod-2/3/6 counts of fan-in $\le l$, and consistently designated lists (fan-in $>l$; used long foreign prefixes designated). Use one simultaneous decomposition choice for rank/unary bounds (shared exceptional arguments across CRT components); designated arguments denote their local Boolean functions (including vacancy) everywhere. Unlimited switches via common formulas; extra variables zero.

Choose fixed $1\ge b_0>b_1>\cdots>b_D>0$. Bottom designated lists count literals. After extracting constants, row-plus-column matrices, up to l exceptional stars and $n^c$ cells per list ($c+2b_0<2$, omit cells if $b_0=1$), bound summed span dimension over dividing primes by $n^{a_1}$, $a_i+b_i<b_{i-1}$. Supports shared across components.

## 6. PROVED — alternating layers

At level $2\le i\le D$ allow long designated counts on signed earlier designated outputs or literals. Require joint rank $\le n^{a_i}$ on formal argument multiplicity vectors, after removing terms on at most l distinct arguments per list. All arguments passed up must be unary, meaning bottom lists with no sparse cells and at most one exceptional star, higher lists with at most one exceptional argument, or literals. Prime order arbitrary.

Put $n_0=\lfloor n^{b_D}\rfloor,n_{j+1}=\lfloor n_j^{1/8}\rfloor,W=n_D,s=\lfloor(\log W)/30\rfloor,g=6^s,l=\lfloor2^{s/(2D+2)}\rfloor$. For both §§5–6 symbol size S padded to n satisfies $\log S=\Omega(l)$. Assume $t=\lceil\log(2S)\rceil\le l/8$.

Pin uniform matching leaving $\lfloor n^{b_0}\rfloor$ columns. Some pinning covers each surviving sparse part by l stars. Failure needs a surviving matching of size $j=\lceil l/2\rceil$ by maximal matching, costing $\le(4n^{c+2b_0-2})^j$ per list. This permits n cyclic diagonal lists (take $0<b_0<1/2,c=1$) even though no $\sqrt n$ rank plus l stars suffices. A dependence among $\lfloor\sqrt n\rfloor+1$ residuals would be additive outside $o(n)$ stars, impossible by a rectangle there with just one nonzero cell.

At level i shrink to $\lfloor n^{b_i}\rfloor$ columns. Unary arguments are functions of one partner including vacancy, hence affine on partial matchings. Thus residual rank on cells cannot increase. Label cells by entries of residual bases. Reserve one collection of disjoint two-by-two squares per future row, always on unused vertices. Greedily add squares while their alternating label sums fit §2 packing caps within that collection. They use $O(n^{a_i+b_i}\log n)$ vertices overall. All surviving rectangle changes belong to each tight G. Fix surplus balanced pairs. Subtract additive parts on survivors using a reference row and column. Each remaining cell vector is a rectangle change. When a row takes a partner cancel that vector by switches between the two perfect matchings of its collection via subset sums (baseline on vacancy). Old edges thus depend on single partners, old vacancies vanish or remain vacancies. Ignoring vacancy multiples, designated sums become constants plus functions of $\le2l$ partners, one for unary outputs. Use their local Boolean tests as argument functions at subsequent levels. Each sum on substituted arguments differs from its local expression by linear vacancy terms in its modulus.

A partner query pins a free incident edge. Build trees bottom up in D rounds for common formulas, pruning fixed queries and using literals and designated local tests of depths one and at most $2l$, flipping negations, concatenating short gates. Depth stays $\le T=t l^D$ since ordinary gates reset to t.

For OR list accepting child paths as terms (dual for AND). Pin a uniform matching of size $r=N-u$ at sides $N=n_i,N+g,u=n_{i+1}$. Take first compatible term, reject if none, accept if present. Query both ends of its fresh edges skipping known vertices, accept if realized, else repeat. Stop a deterministic bad path after batch reaching t queries. Plant all $t/2\le j\le t+T$ fresh term edges into pins, disjoint since both ends queried. Record batch sizes, fresh indices per term and up to 2j partner indices, $\le(32Tu^2)^j$ records by compositions. Decode first present term (earlier conflicted before planting), remove its fresh edges and install recorded answers, repeat. Index among current free vertices after removal with future plants hidden since later plants avoid earlier answers. Erasing answers recovers pins. Consecutive matching counts have ratio $\le2u^2/(r+1)$ above size r. Failure thus costs $\le\sum_{j\ge t/2}(64Tu^4/(r+1))^j<1/(2DS)$. Choose successful pins each round.

Pin a false path of earliest common line admitting one (include final false). Keep producing type's steps through it with earlier common imports. Now $v\ge W-T$.

**PROVED — rank lemma.** On partial matchings of sides $m=v+g,v$, $v\ge W/2$, over native p, let $B_j$ span edge products to degree j, $I_j=\sum u_iB_{j-1}$ for vacancy indicators $u_i=1-\sum_{e\ni i}x_e$, $Q_j=B_j/I_j$. Multiplication by $B_t$ acts with shift $\ge t$. For $F=\sqrt{m!v!}$, $\dim Q_j\le F$ and the induced map $Q_k\to Q_{k+H}$ ($H=2^s-1$) has rank $\ge F/(2v)$ for some k.

Height h of an edge is longest strictly increasing chain ending there in both indices. Good means at least h earlier unused indices on each axis. Weight by sum of products of reversed one-based indices. To prove good products span the quotient, for column failure remove a witnessing h-chain on rows R leaving L. Split free columns of L into U unused before chain end in original matching and remainder T. Since $|U|<h$,
$$0=x_L\prod_{i\in R}\sum_{j\in U}x_{ij}=x_L\prod_{i\in R}(1-u_i-\sum_{j\in T}x_{ij}).$$
Modulo lower degrees and vacancies this sums injections into T up to sign, original uniquely heaviest by earliest choice and increasing pairing (exchange inversions). Transpose and induct on size and weight.

Put $A=g/p^s,b=A(p+2)^s$. On b total vertices (both sides) with surplus g a mass-one evaluation sum kills $I_H$. Start with A isolated rows, degree zero. Replace vertices by p+1 copies plus a center opposite. Sum over independent p+1 colors of old vertices and edges, preserving mass. Surplus multiplies by p and size by p+2. Join centers to copies colored by incident match or own color if vacant, pair remaining like copies across matches. Copy vacancies and parallel edges are old vacancy or edge indicators times color-inequality with copy index. Center edges equal one minus sum of those terms for the copy. Other edges and center vacancies vanish. Thus vacancy tests through $2D+1$ expand into at most that many factors per term including vacancy. Singleton objects cancel by color summation, else idempotence leaves at most D old factors killed inductively. Pad by fixed pairs.

For good size k with $v-k-\max h\ge b-g$, form squares of height classes h plus h-th unused row and column. Tensor signed permutation sums there with above design on remainder. Cross edges vanish. A class of size q needs q factors by swapping two free rows, so $I_{k+H}$ dies. At degree k original uniquely lightest among nonzeros by latest indices and decreasing pairing in each square, with unique completion. This gives triangular independence.

Read columns in row order, inserting into increasing tableaux by bumping first larger entry down each successive row, appending if none. Record row indices at added boxes. Bumps move weakly left by column increase, preserving shape and strict increases. Remove largest recording corner and carry upward replacing rightmost smaller (above or farther right), inverse by the same inequalities. Thus all equal-shape pairs on used sets occur. First-row slot h tracks least end of length-h chains by the replacement rule, hence its two labels are least column and first row at height h. Prepending sorted unused sets gives tableaux exactly for good matchings.

Write $f^\lambda$ for tableau counts on consecutive labels from one, $w_r(\lambda)=f^{(r-|\lambda|,\lambda)}/\sqrt{r!}$ (invalid zero). By permutations these vectors are unit. Counts by lower shape are $F w_m w_v$ pointwise, giving upper bound. On support of $w_r,r=m-12^s$, slack above suffices.

For $q=m-r,v-r$ take $L=\lceil\sqrt q r^{3/4}\rceil,M=r+L$. In a uniform permutation of M let Y count final L labels in recording row 1. Given shape, moving specified row-1 labels earlier increases joint probability weakly (row words with weakly decreasing prefix counts stay valid injectively). Thus conditional mean $\ge L f^{\lambda^-}/f^\lambda$ by deleting M (invalid zero). Squaring and averaging gives $EY^2\ge L^2/M$ as each smaller shape extends there. For P the probability the first q of those L labels occur there, counting ordered distinct successes gives
$LP^{1/q}\ge\|(Y-q)_+\|_q\ge\|Y\|_2-q$.
Prefix ranks are uniform, so counting q first-row extensions gives
$\langle w_r,w_{r+q}\rangle=P\sqrt{(r+q)!/r!}\ge(1-L/(2r)-q\sqrt r/L)^q=1-o(1)$
since $q^6=o(r)$. Thus both vectors approach $w_r$ in norm. Their product on its support sums above half. Take most frequent nonempty size (empty contributes one).

**PROVED — conclusion.** Set $\Delta=(2l)^{D+1}$. Assign consistently exact negations, small multilinear tables, native counts $1-(\sum f_i-r)^{p-1}$, designated counts their local functions including vacancy. Designated native tests equal native evaluations modulo $I_{O(l)}$ by the linear vacancy difference. For foreign recursion with long full list, query full and prefix local vertices and last argument (all arguments for short prefix). On each complete path the constant sum discrepancy is a vacancy combination on remaining board. Comparing empty and each singleton forces opposite constant coefficients on sides, hence zero since $6\mid g$. Thus recursion holds modulo $I_{O(l)}$ by path summation (path products sum to one modulo depth vacancies by telescoping missing branches).

Use $1-Z$ for flattened OR of inputs f with independent uniform field coefficients
$$Z=\prod_{i=1}^l(1-(\sum_f r_{if} f)^{p-1}),$$
dual for AND. Also use such $P_i=Z$ on failures $a_j$ of first i lines including imports, $P_0=1$. All degrees through these gates are at most $\Delta$, with bound $(2l)^i$ at formula depth i. Always $1-Z\in\sum B_\Delta f$. Errors $fZ$ have total multiplication rank at shift $4\Delta$ from k at most $2S^2p^{-l}F$ for suitable choices. Fixing other columns and varying one input column gives disjoint indicators. Their direct sum factors through $Q_{k+2\Delta}$ by summing arguments multiplied by respective indicators then multiplying again by each. Average and choose successively.

Write $J_c=I_{c\Delta}+\sum B_{c\Delta}e$ over errors. Multiplying by $B_\Delta$ costs one index. To see binary discrepancies lie in $J_2$, for parent zero test Z and child tests X,Y expand
$Z-XY=Z(1-X)+ZX(1-Y)-XY(1-Z)$
using input multiples and union of lists. For singleton children take exact zero tests. Each common path times gate discrepancy from its leaf lies in $J_{O_D(1)}$ by induction. Presence uses one child path and parent error, absence uses conflict with opposite paths, summing each child's path partition before expanding $1-Z$. Concatenation substitutes leaf values by polynomial telescoping. Thus imports hold and pinned final value vanishes there. Board clauses follow by summing incident edge multiples plus vacancy for totality, or $1=(1-x)+x(1-y)$ for exclusions.

Hence $a_i\in J_C+\sum_{j<i}B_{C\Delta}a_j$ for fixed C. Partition by bounded template node values. On failed cells a premise fails or a gate discrepancy is nonzero, so multiply that witness by cell indicator dividing by its constant value. Count recursion uses just outer template by count identities. Multiply by $P_{i-1}$ to absorb earlier failures as errors. Expand both complements in $P_{i-1}(1-P_i)-P_i(1-P_{i-1})$ to obtain $P_{i-1}-P_i\in J_{C+2}$. Last prefix lies there by last failure times prefix being an error. Thus $1\in J_{C+2}$. A representative multiplied by every error into $I_{k+4\Delta}$ dies at shift $(C+6)\Delta\le H$. Codimension gives $1/(2v)\le2S^2p^{-l}$, impossible.

**OPEN** unrestricted mixed Frege and arbitrary independent dense lists.
