# Seam 83N | Relative error, ordered scores and restarts

Binary logs. PSD rank means minimum order of real symmetric PSD factors paired by trace of product. Orthogonal diagonalization gives Gram roots and nonnegative pairings. Errors are entrywise, with no rank constraint on the perturbed table. All lower bounds below are unconditional within the indicated models.

## Loop 1. Weighted interpolation near the full relative-error limit

Take large integer $n$, $s=\lfloor n^{1/40}/8\rfloor$, odd $m=2\lfloor n^{1/10}\rfloor+1$, $b=(m-1)/2$. On the Boolean cube of $m$ bits let $w$ be weight, $a=m/2$, $y=(w-a)^2$ and
$$f=1+C(w-b)(w-b-1)=1+C(y-1/4).$$
We use either $C=8$ or $C=8s^2$. Every integer weight gives $f\ge1$. Interpolation to $a$ gives $-g=1-C/4$.

Use squared distances $y_0=1/4,y_1=9/4$ and $Y_j=(sj+1/2)^2$ for $1\le j\le s$. Give each of the two slices at each distance half the Lagrange weight
$$\lambda_u=\prod_{v\ne u}v/(v-u)$$
at squared node $u$, averaging uniformly within a slice. Denote the resulting functional by $\mathcal L=\mathbb E D\,\cdot$ for uniform bits, i.e. divide each slice weight by its probability to get $D$, zero off the slices. Symmetrizing any polynomial in $w$ of degree at most $2s+2$ gives a polynomial in $y$ of degree at most $s+1$. Hence this functional evaluates slice averages of multilinear polynomials through degree $2s+2$ at $a$, since a monomial of degree $i$ has slice average $(w)_i/(m)_i$ in falling factorials.

The two inner coefficients have signs $+,-$ and magnitudes below $2$ for large $s$, since $\prod_j(1-y_i/Y_j)^{-1}\le\exp(4y_i/s^2)$ by $\sum j^{-2}\le2$. Also
$$\prod_{i\ne j}Y_i/|Y_i-Y_j|
\le e^{(1+\ln s)/s}\prod_{i\ne j}i^2/|i^2-j^2|
=e^{(1+\ln s)/s}\frac{2(s!)^2}{(s-j)!(s+j)!}\le 4.$$
Here the numerator correction uses $1+u\le e^u$ and the denominator differences only grow. Thus $|\lambda_{Y_j}|\le 10/Y_j^2$ by including the inner nodes. Every used slice has probability $\ge1/(2(m+1))$. From a mode of mass at least $1/(m+1)$ take at most $\sqrt m/16$ steps, each ratio at least $1-6(\sqrt m/16+1)/m$, and use Bernoulli's inequality. In particular $|D|\le L=4(m+1)$.

The positive part of the signed sum against $f$ has mass
$$P_+\le 2+40 C/s^2,$$
using $f\le2CY_j$ outside. Thus $\mathbb E|D|f=g+2P_+$. At $C=8$ one can sharpen this by taking the second inner distance $h+1/2$ instead of $3/2$ for any fixed integer $h\ge1$. The same estimates with constants depending on $h$ give $P_+\to (h+1/2)^2/((h+1/2)^2-1/4)$. Hence **every fixed relative error below $1/3$** works with a fixed choice of $h$, in the sense that $\mathcal L\widetilde f\le-\rho$ for some constant $\rho>0$ whenever $|\widetilde f-f|\le\epsilon f$. The threshold is sharp for the matrix below. At error $1/3$, $(16/3)y$ lies in the allowed interval for all lattice points, and is a square of an affine function up to scaling. At $C=8s^2$ keep $h=1$. Even at
$$\epsilon=1-1000/s^2$$
we have $\mathcal L\widetilde f\le -g+\epsilon(g+2P_+)\le-1$ for large $s$. At $\epsilon=(C-4)/(C+4)$ the square $(1-\epsilon)Cy$ already works by $y\ge1/4$. For $C=8$ even any fixed additive error below one works by taking $h$ large, since $\mathbb E|D|$ tends to $1+1/(2h(h+1))$ at fixed $h$. At additive one use $8y$. For growing $C$ the stated relative tolerance also works additively.

### Positivity on squares

For degree at most $s$ we have $\mathcal L p^2\ge0$. Reduce modulo $x_i^2=x_i$. In homogeneous squarefree degree $j$ split coefficient vectors orthogonally into the kernel of the down map summing over one-element extensions and the image of its transpose. The transpose on degree $j-1$ multiplies by $w-j+1$ on bits. Iteration writes $p$ as a sum of kernel polynomials times univariate factors in $w$ of degree at most $s-j$ (all constants are kernel).

For kernel coefficients $h_J$ of degree $j$, sums over all supersets of a given smaller set vanish by iterating down. Pair with a monomial on $I$, $|I|\le j$. Its slice pairing sums $h_J$ against a function of $|J\cap I|$ by the falling factorial formula. Expand that function in $\binom{|J\cap I|}{l}$ by triangular inversion. Every term with $l<j$ vanishes by the superset sums, leaving only a scalar times $h_I$ when $|I|=j$. Test $\prod_{i=1}^j(x_i-x_{i+j})$, in the kernel by cancellation, against the first $j$ variables' product. Specifying the ones and zeros gives the scalar
$$(w)_j(m-w)_j/(m)_{2j}.$$
All identities hold polynomially by interpolation on $0,\ldots,m$ since degrees are at most $2s$. Thus different kernel degrees are orthogonal, and at $a$ each degree contributes the positive displayed scalar times the squared norm of its combined coefficient vector evaluated at $a$.

## Loop 2. From the signed test to robust rank

For any integer $B\ge2$ index both sides by $[0,2^B)^n$ in integers, $N=2^{nB}$, and put
$$M_{xz}=1+C(x\cdot z-b)(x\cdot z-b-1).$$
Ordinary rank $d=\binom{n+2}2$ follows from the diagonal coupling of all monomials of degree at most two with nonzero coefficients and successive interpolation on the grid. All rows and columns are distinct. At the $C=8$ endpoint just discussed, outer squares of the two feature vectors for $x\cdot z-a$ give order $n+1$.

**Theorem.** In the error regimes of Loop 1 every approximant has PSD rank $> n^{s/8}$ for sufficiently large $n$. This is $d^{\omega(1)}$ even at $B=2$. At $B=n$ it gives the robust logarithmic-rank case, at $B=n^j$ for fixed $j>1$ rank $\Theta((\log N)^{2/(j+1)})$, and at $B=2^{n^2}$ rank $\Theta(\log\log N)$. These alphabet expansions change the relation to $N$, with no strengthening on the hard Boolean subtable. Entries have $O(B+\log n)$ bits and need only polynomial time in index length by integer arithmetic, with no search.

Suppose order $r\le n^{s/8}$ works. Use only Boolean rows and columns indicating uniform $m$-sets $S\subset[n]$. Compress to the support of the column mean, which contains every column image, and conjugate by its inverse square root, transforming rows inversely. Write factors $B_x,A_S$ with $\mathbb E A_S=I$. Use $\rho\le1$ as above (one for the growing $C$), and put $H=16Cm^2/\rho$. Then $\operatorname{tr}(B_x/\rho)\le H$ by averaging entries. Replace columns of trace $>2r$ by zero to obtain $A'_S$, retaining at least half. Set
$$Z(x)=\mathbb E_S D(x_S) A'_S.$$
Thus $-LI\preceq Z\preceq LI$ and $\mathbb E_x\operatorname{tr}((B_x/\rho)Z)\le-1/2$. An eigenvalue $\le-1/(4H)$ occurs with probability at least $1/(4HL)$ since the negative contribution elsewhere is at most $1/4$ and everywhere at most $HL$.

Take $l=\lceil128HL\log(32rHL)\rceil$, $P=(I-Z/L)^l$, $W=\mathbb E\operatorname{tr} P^2>0$. In trace weights $P^2$ the fraction above eigenvalue $-1/(8H)$ of $Z$ is bounded by
$$4rHL\left(\frac{1+1/(8HL)}{1+1/(4HL)}\right)^{2l}\le1/(32HL)$$
by $1-u\le e^{-u}$. Hence $\mathbb E\operatorname{tr}(ZP^2)\le-W/(16H)$.

Each entry of $P$ has Boolean degree at most $d_0=ml\le m^5$ eventually since $C=O(m^{1/2})$ and $\log r=O(m^{1/4}\log n)$. Expand in products of $1-2x_i$, orthonormal by independence and complete by dimension. Remove terms involving more than $s$ positions in $S$ to obtain $P_S$. Union over $s$ specified positions per product, each tuple included with probability at most $(m/n)^s$, gives
$$\mathbb E_{x,S}\|P-P_S\|_F^2\le W(d_0m/n)^s\le Wn^{-s/3}.$$
Given outside bits, $\operatorname{tr}(A'_S P_S^2)$ is a sum of squares of degree-$\le s$ polynomials by taking a Gram root. Its signed average is nonnegative. Replacing $P_S$ by $P$ costs at most $4rLW n^{-s/6}$ by expanding the difference of squares into two products, Frobenius Cauchy-Schwarz, $\|A'_S\|\le2r$ and $\mathbb E\|P_S\|_F^2\le W$. This is below $W/(16H)$, a contradiction.

## Loop 3. Rank three without enumeration or alphabet padding

**Theorem.** For $N\ge4$, $1\le i,j\le N$, integer $R\ge1$, use
$$A_{ij}=1+8R(i-j)(i-j-1).$$
The real PSD rank remains $\Omega(\sqrt{\log N})$ under absolute errors $\eta=R/(10\lceil\log N\rceil)$, hence also under relative errors $1/(100N^2\lceil\log N\rceil)$. Ordinary rank is three by the independent quadratic features on each side and invertible coupling. The unscaled $R=1$ family has logarithmic entry lengths. Taking $R=10\lceil\log N\rceil$ tolerates additive one with minimum entry still one. Both choices are evaluable in polynomial time in $\log N$.

Write $A_j(x)$ for the row polynomial. Suppose an approximant has order $r$ with $r^2\le\log N/10$. Normalize row factors to sum to identity on their support as in Loop 2 with sides exchanged, padding back to $r$. Thus row Gram roots have entries bounded by one. Denote column factors by $V_j$. From the coefficient vectors of
$$A_j(x)-\langle U,V_j\rangle$$
in features $1,x,x^2,U_{ab}$ for symmetric $U$, choose a maximum-volume basis in their span. Every vector has coordinates bounded by one in modulus in this basis by replacing one determinant column. Denote basis indices by $J$, $h=|J|\le 3+r(r+1)/2\le\lceil\log N\rceil$ for large $N$.

Use the continuous function
$$F(x,Z)=\sum_{j\in J}(A_j(x)-\langle ZZ^T,V_j\rangle)^2+\delta(x^6+\sum Z_{ab}^6)$$
on $1+r^2$ variables, $\delta>0$ sufficiently small that at the $N$ true row witnesses it is at most $2h\eta^2$. At each half-integer $x=j+1/2$ with $1\le j\le N$, the residual for that index is at most $1-2R\le-R$ by positivity. Thus $F\ge R^2/h>2h\eta^2$ there by Cauchy-Schwarz. In each slab $[i-1/2,i+1/2]$, $2\le i\le N$, coercivity gives a minimum interior in $x$, so at least $N-1$ distinct stationary points exist.

Each stationarity equation expresses one fifth power in terms of polynomials of total degree at most three after dividing by $6\delta$. Reduction by decreasing degree shows that on any finite set of stationary points all polynomial evaluations are spanned by at most $5^{1+r^2}$ monomials, exponents below five. But on any finite point set all functions are polynomial by multiplying affine separators of pairs to get point indicators. Thus $N-1\le5^{1+r^2}$, impossible for large $N$. This argument works also with row rank cap $t\le r$ by using rectangular $Z$ and $rt$ variables, provided the basis tolerance is adjusted to $\eta\le R/(10(3+r(r+1)/2))$. Alternatively use all $N$ residuals and $\eta\le R/(10\sqrt N)$ to obtain $rt=\Omega(\log N)$ without any basis restriction.

For scale, even nonnegative rank here is $O(\log N)$. Use positions $i,j+1/2$ in $[0,2^l]$, $l=\lceil\log(N+1)\rceil$. Fold both about the midpoint, replacing each by its absolute distance from it. Squared cross-distances decrease by four times the product of distances on opposite sides, zero on the same side, a sum of two nonnegative products. Repeat until the interval has length one. Integers and half-integers persist and the final squared distance is $1/4$. Telescope using $A=1+8R((i-j-1/2)^2-1/4)$. Thus this example cannot give polynomial growth in $N$. Its unbounded rank eventually exceeds every fixed power of its constant ordinary rank. This statement is distinct from an asymptotic separation with $d\to\infty$ as in Loop 2. A constant relative-error theorem in rank three and an efficient $N^{\Omega(1)}$ example remain open here.

## Loop 4. A sweep criterion with a factorial saving

Use $q=2^e$, $K=q+1$, $G=q^K$, and $q^a$ addresses per position. Alice selects one address in binary per position. Bob gives each labeled address an $e$-bit color. For every pair of positions, addresses there and common color, one input clause forbids those choices and colors. This explicit CNF has size polynomial in $q$ for fixed integer $a$ and is contradictory by pigeonholing. A semantic DAG of size $V$ points from contradiction to input clauses. At each internal vertex the assignments falsifying the line are covered by those falsifying one of at most two children. A section is the set of falsifying rows at fixed Bob input. Disjunctions of bit-linear inequalities give intersections of comparisons $h(x)\le g(y)$ by separation of the players. We allow arbitrary local functions subject to the stated restrictions.

Restrict to $m=q^4$ addresses per position and freeze the remaining colors. On these rows suppose at most $2^C$ possible sections per vertex, $C\ge 4Ke+1$ integral. Give each internal vertex at most $U$ fixed row orders (one at the full root). Assume that with probability at least $3/4$ under uniform independent remaining colors, simultaneously for every internal vertex and row in its section, some order's prefix through it lies inside the actual section. Define
$$J=16C,\quad L=\lceil\log(K+1)\rceil,\quad R=2^{16}qJL,\quad c_h=\prod_{i=1}^h\lceil R/i\rceil.$$
We show for large $q$ that
$$V\le G^{1/2},\quad m\ge R/K\quad\Longrightarrow\quad 2VUc_K>m^K.$$

### Rainbow lemma

Fix $K-h$ labeled addresses as a core, $1\le h\le K$. Suppose a distribution on extending rows has inclusion probabilities $\le 2(h/R)^i$ for every $i\ge1$ specified extra addresses. Designate a proper subrow per row. Conditional on any distinct coloring of the fixed core, the probability that no designated subrow is rainbow (all colors distinct) is at most $2^{-J}$.

Draw a row. On the free addresses of its designated subrow prescribe a uniform injection avoiding its fixed colors, on the other free addresses prescribe independent uniform colors. There are $Q\ge h-1$ available injection colors and at least as many as required. For $j>0$ specified injection colors the probability is at most $1/(Q)_j\le (3/Q)^j$ by geometric means and $Q!\ge(Q/3)^Q$ by integrating $\ln$. Then $Q\ge h/2$. Thus any specified $i$ address-color literals occur with probability $\le(12/R)^i$, with conflicting literals impossible.

Give each free address an independent uniform label in $[J]\times[L]$. For a fixed first label expose its $L$ batches in turn with their actual colors. Maintain masses on fragments of prescriptions starting with the original distribution. Each fragment together with exposed literals contains some original prescription. It uses only unexposed addresses and is a subset of the original draw carrying that mass, possibly different from the prescription just certified. Consequently the absolute mass containing any $i$ literals stays at most $(12/R)^i$.

Given previous batches freeze the incoming mass $\mu$ and its support $\mathcal T$. The next batch $W$ includes each remaining address independently with probability $p$ between $1/(JL)$ and $2/(JL)$ and a uniform color there. Let $w$ bound current lengths, initially $h$. Form a separate next-batch distribution: assign zero mass to any $S\in\mathcal T$ touched by $W$ (expected lost mass at most $wp$); for each untouched $S\in\mathcal T$ search all incoming $T\in\mathcal T$ with $T\subseteq W\cup S$ and $|T\cap S|\le w/2$, replacing $S$ by $T\cap S$ if found and discarding otherwise. The two invariants persist and lengths fall to $\lfloor w/2\rfloor$ (stop at zero).

To bound the second loss put $b=p/q$ with the incoming $\mu,\mathcal T$. Overwriting at the addresses of $S$ to force it into a fresh batch $Z$ gives density $f_S(Z)=\mathbf1[S\subseteq Z]b^{-|S|}$ by independence. On untouched samples this gives the union. Let $D_Z$ sum $\mu(S)f_S(Z)$ over contained $S\in\mathcal T$ with no contained $T\in\mathcal T$ of overlap at most $w/2$. The second expected loss is bounded by $\mathbb E D_Z$. Squaring yields
$$\mathbb E D_Z^2\le\sum_{S,T:|S\cap T|>w/2}\mu(S)\mu(T)b^{-|S\cap T|}
\le 2^w z^{\lfloor w/2\rfloor+1},\qquad z=12/2^{16}.$$
Incompatible pairs contribute zero. For each $S$ sum over possible intersections and use the absolute containment bound.

Total expected loss is at most $4K/(JL)+(1+\sqrt z)\sum_{i\ge1}(2\sqrt z)^i<1/8$ by Cauchy-Schwarz and grouping positive $w=2i-1,2i$ which do not repeat. Positive final mass certifies realization by this label alone. By averaging there is a fixed partition with sum of failure probabilities over first labels at most $J/8$. At least half then fail with probability at most $1/4$ each. They use disjoint independent colors, proving the lemma.

### Sweep proof

Suppose $VUc_K\le m^K/2$. Process children before parents. At each internal vertex scan each order separately on rows still present at its start. Select a row unless some proper subset of its labeled addresses already has $c_h$ selected extensions, $h$ the number missing. In that case record this subset as core and the $c_h$ witnesses. Every subset stays within its cap (full rows have cap one). Thus at most $c_K$ rows are selected per order. Delete all selections of this vertex globally after its scans. Conditional inclusion bounds in the lemma hold for uniform witnesses since $c_{h-i}/c_h\le(h/R)^i$.

For each section satisfying prefix coverage choose a canonical covering order per surviving row of that section. Its recorded witnesses are in the section, since they precede it on the scan. At leaves delete nothing and use the two addresses of the clause as core. Ties everywhere use fixed rules. Fix a parent, surviving row, and three such sections (repeat a lone child) in which the parent witnesses are covered by the children. Each witness survived both children. Assign it to a covering child and designate its canonical child core. The probability of a rainbow parent core and no rainbow designated core is at most $2^{-J}$ by the lemma. This bound does not condition on occurrence of the sections. Union over at most $V m^K 2^{3C}$ choices. With prefix coverage and no such failure, induction from leaves excludes any rainbow recorded core for surviving rows of actual sections, since both addresses of a falsified input clause repeat a color. But at least half the rows survive globally. On them use the uniform law and their root records, independent of all colors since the root is full. Inclusion costs at most $2m^{-i}$, so the lemma at the empty core forces a rainbow root record except with probability $2^{-J}$. Total failure probability including prefix coverage is below one, giving the contradiction.

## Loop 5. Sharing active words across comparisons

**Theorem.** At $a=9$ we obtain $V>G^{1/2}$ for one unrestricted comparison plus $k\le q^{1/32}$ ordered scores per internal vertex for all sufficiently large $e$. In particular this reaches six at nine and growing width on polynomial CNFs in the following model. No independence, even within a line, is assumed.

An ordered score uses a finite ordered branching tree on Bob's words. At each node the branch is an arbitrary function of at most $w\le q^{1/32}$ labeled words, possibly reread, with positions determined by the node. Leaves give real values in nondecreasing left-to-right order. Tree size and depth need no bounds. This includes lexicographic strings of arbitrary local digits with adaptive locations, overlapping anywhere between or within scores. For example take sums of signed linear forms on successive sets of $w$ words with each nonzero digit difference dominating the range of the remaining sum. Each digit may use unbounded precision, by scaling later digits sufficiently small. These are genuine linear comparisons. Even an arbitrary bit permutation order for each score is allowed. The extra unrestricted comparison can use any mixture of coefficients, including dense ones. Alice's functions are arbitrary throughout.

It suffices also to allow a common vector of at most $o(Ke)$ further advice bits per vertex computed arbitrarily from Bob, selecting the ordered trees and cutoffs (and the unrestricted comparison) before any reading. We prove this version by fixing and union bounding advice strings. For example, transmit dense integer sums with $o(Ke)$ bits of combined range, then compare ordered tails.

### A restriction estimate

Independently leave each address active with probability $p=2q^{-5}$ and otherwise freeze it to its actual independent uniform color. Think of the full sample as masks and independent colors at all addresses, also those left active. Fix a vertex, advice and row. For each comparison in turn descend the ordered tree until the cutoff is decided. In an interval of leaves the test accepts a suffix, so at a mixed node at most one child can still be mixed. A child on which the outcome is constant ends this test. Treat unreachable leaves as part of the order too. At a visited mixed node simplify its branch function using frozen colors and previously read words. If constant take that branch for free. Otherwise expose **all** still unknown words in its support list, in fixed order, and follow the actual branch. Cache the readings across the bank. Continue to the next test even after rejection.

Put $t=\lceil39K/16\rceil$. We bound the probability of reading at least $t$ distinct active words for this fixed execution. Stop charging at the first complete nonconstant node bringing the count to $u\ge t$, so $t\le u<t+w$. Change the restriction by freezing all $u$ words read. At each charged node freeze its newly read batch to values forcing a decisive child there, given the previously read **actual** answers. This is possible since at least two branches are possible and at most one is mixed. Use fixed tie breaking. The new sample changes the colors at these addresses to the forcing values. Record the old $u$ colors, the batch breaks, the number of charged nodes per comparison, and for each charged node the indices of its newly read words inside its support list. There are at most
$$q^u\, 2^u (u+1)^k w^u$$
such records for fixed $u$.

Decoding works successively within each named comparison. Start at its root with previously recovered words fixed to actual colors. Before the next charged node all intervening nodes had constant branch after the old restrictions and earlier readings. Additional freezings preserve these branches, which must continue into mixed children because a charge is pending. The sought node now has a fixed decisive branch, as all its unknown inputs were in this batch. Thus the first decisive branch locates it. Restore the indicated actual colors, remember their active status for final reconstruction, follow the actual branch, and repeat while charges remain in this comparison. Skip the uncharged suffix. No support location in the global address universe needs transmission. This is injective even with extensive rereading. The original sample has probability $(p/(1-p))^u$ times that of the changed sample since all full color arrays are uniform.

Consequently the probability that any row at any vertex incurs $t$ readings is at most
$$G^{9+1/2+o(1)}\sum_{u=t}^{t+w-1}(u+1)^k(2qw p/(1-p))^u=o(1)$$
under $V\le G^{1/2}$, since $(4-1/32)39/16>9.5$. This counts even rows that will later be removed. In each position the active count has mean $2q^4$ and variance at most that, so by squaring deviations and union bounding all positions have at least $m=q^4$ active addresses except with probability $o(1)$. Fix a mask with enough actives, keep the first $m$ per position and freeze all other colors so conditional success probability is at least $3/4$ by averaging. Keep the original mask for the reading protocol, using actual colors also for discarded actives when requested. The kept colors are still independent uniform before testing success.

### Turning executions into orders

For fixed advice, the sequence of charged batches in **one comparison** is reconstructible from just its number of charges and actual word answers, given the earlier comparisons' recovered readings. Follow the Bob tree alone, skipping constant gates until the desired number of nonconstant gates has been read. The node path up to the last charge is independent of Alice except for whether she stops early. A count of zero needs no simulation. Therefore a transcript with counts per comparison and the concatenated actual colors specifies a partial assignment independent of the row. Invalid transcripts may be dropped. List first those rows that pass the entire ordered bank for every completion consistent with these readings and fixed colors, using the indicated advice as a constant. Sort this block by increasing Alice cutoff of the unrestricted comparison. Append the other rows. Every actually passing row with a short execution has such a prefix. Its own comparisons were decided, and all preceding rows pass at the actual colors by the block definition and the sort. This works without a union over all completions in the restriction estimate.

We have
$$U\le 2^{o(Ke)}(t+1)^k q^t=G^{39/16+o(1)}.$$
Each comparison names a cut in a fixed order on $m^K$ rows given advice, so we can take $C=(k+3)(4Ke+1)$ including advice and leaves. Then $R/K\le q^{1+1/32+o(1)}$, $c_K\le(6R/K)^K\le G^{1+1/32+o(1)}$ by $K!\ge(K/3)^K$. Since $1/2+39/16+1+1/32<4$, Loop 4 gives the contradiction.

This saves the factor of width by charging distinct readings once in a joint execution, with counts costing $o(Ke)$ bits. It includes regimes with extremely many distinct cuts and no bound on individual weight bit lengths. It does **not** settle six arbitrary independent scores at nine. For example a tree representing the sum of one bit from each of many different words must at its first nonconstant branch separate possible sums into ordered ranges. If $b<n/2$ of $n$ summand words are consulted, each attainable branch realizes $[a,a+n-b]$ for some $a\in[0,b]$, hence contains $[b,n-b]$ ($\ge2$ shared integers), so an earlier branch can strictly exceed a later one. Two such branches cannot be ordered. Constant initial branches can be stripped. Even six independent copies can violate the tree hypothesis (small-range sums themselves can go into advice). This is a limitation of the representation argument. The unrestricted fixed-width problem beyond a single comparison remains open here.

## Loop 6. Tree interchange | SPLIT PORT

**PORT.** On explicit CNFs, semantic DAGs with unrestricted line width satisfy
$$D\log(2S)=\Omega(v^2/(w^3 2^w))$$
for depth in edges $D$, vertex count $S$, and $1\le w\le \sqrt v/100$. Each disjunct must have a true certificate of at most $w$ bits at every true input (arbitrary linear inequalities on at most $w$ bits suffice). This includes dense OR tests. For fixed $w$ the formula has polynomial size on $N=\Theta(v\log v)$ bits, giving exponential in $N^\epsilon/\log^2 N$ size for $D\le N^{2-\epsilon}$.

Use the hypercube on $v=2^l$ vertices. Each set of size $s$ has at least $\min(s,v-s)$ outgoing edges. Split across a dimension into sizes $a,b$ in halves of size $h$. Induction gives at least $\min(a,h-a)+\min(b,h-b)+|a-b|$, sufficient by taking $a\le b$, $a+b\le h$ by symmetry and complementation. Put $w+1$ bits per edge, their XOR its output. Require XOR of incident outputs equal to one at a single vertex and zero elsewhere. Forbid every violating local pattern by its clause. Summing contradicts parity.

A state fixes whole blocks on at most $B=\lfloor v/8\rfloor$ edges. Deleting these leaves a unique component of size above half by summing cut bounds otherwise. Use as law on fixed blocks the marginal of uniform outputs solving the equations with charge toggled at one vertex of this giant, then independent uniform bit encodings given outputs. Solutions exist by solving a spanning tree from leaves. Moving the defect along undeleted paths flips those outputs bijectively, preserving the marginal. Giants nest under further deletions, so these laws are exactly consistent. Use positive-mass states, querying new blocks by conditional probabilities. Any prescription on $\le w$ fresh bits has probability $2^{-j}$ for $j$ prescribed, since no entire fresh block is specified, regardless of outputs.

Call a line blocked if false on every Boolean completion. This persists. From a blocked parent, if a child is already blocked follow it. Otherwise read blocks for a compatible size-$\le w$ true certificate of the first child, using actual conditional answers. Every compatible size-$\le w$ true certificate of the second child must conflict with it on some fresh bit by coverage. Thus each surviving second certificate loses at least one open bit. Repeat until one child is blocked, following it with fixed ties. After $w$ rounds any surviving second certificate forces truth, blocking the first. Thus cost is at most $w^2$. A blocked leaf is impossible since fixing a violating pattern isolates its vertex outside the giant.

From a blocked node at state $F$ using at most $B/2$ blocks walk $\lfloor B/(4w^2)\rfloor$ steps. For each possible endpoint separately define a second tree from $F$, reading compatible size-$\le w$ certificates of that line until blocked, hit, or $t=\lceil2^w\ln(4S)\rceil$ misses. Exhaustion costs probability at most $(1-2^{-w})^t$. If $wt\le B/4$, run both trees hiding each history from the other, answering repeats consistently. Their order is immaterial. Each compatible pair of paths has probability exactly its union assignment mass divided by the initial mass by telescoping and consistency. Thus for the actual endpoint a hit is impossible by blocking, and exhaustion has probability at most $S(1-2^{-w})^t$ by interchanging per endpoint. Keep a successful second state alone, costing at most $wt$. Starting at contradiction concatenate $\lfloor B/(2wt)\rfloor$ segments. This proves the bound, and when $wt>B/4$ one walk suffices.

**STOP** for the unrestricted transfer. A unit-weight AND has hit mass $2^{-j}$ on one bit each of $j$ fresh blocks. Majority on these bits requires fixing half to decide. Worse, unrestricted semantic width and scores admit a shallow refutation of any unsatisfiable CNF. Group clauses in a balanced tree. Make a group's falsifying set the union of its clauses' violations by disjoining one exact assignment test (Hamming distance zero) per assignment satisfying the group. Use the original leaves and empty root. Coverage holds with linear vertex count in the number of clauses, though line lengths can be exponential. Thus vertex counting alone cannot support the unrestricted claim. No such shortcut for polynomial total symbol size is inferred.
