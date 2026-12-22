# 92W • Counts, pairs and blocks

§§1–3 adapt 91W. §4 adapts the dials of 000147.

## 1. PROVED — a sparse vector alongside one large counter

Logs binary. Fix rational $0<a<1/2$. Use floors on powers (compared by integer powering), $k=n^{a/200}$, $p=n^{a/40}$. Deterministic uniform CAPP costs $2^{n-k}\mathrm{poly}(n)$ to additive $2^{-k}$, with polynomial sizes and bit lengths. Votes test rational affine nonnegativity or a linear residue mod six on input bits. Count
$$S=\sum_i Y_i,\qquad \sum_{\rm THR}\sqrt{d_i}\le O(n^{4-a}),\qquad \#\mathrm{modular}\le O(n^{3-a})$$
with supports $d_i$, counting copies. Remove constants with offsets. This allows $O(n^{7/2-a})$ dense THRs.

Add counts $A_j$ of further votes without charge. On each coordinate cube of dimension $\le p$ require
$$B=(A_j-f_j(S))_j\quad\text{to take at most } n^{1-a}\text{ distinct values}.$$
Decode $(S,A)$ by any Boolean circuit. Supply a polynomial list of maps $f$ (integer polynomials, polylog degree, polynomial range on all counts), one working per cube.

**Lower bound.** For each $a$, $\mathrm E^{\mathrm{NP}}$ escapes this model with real bottom thresholds, one map per circuit, and cap $n^{1/8}$ through dimension $n^{a/30}$ (covering mixed SYM of THR and MOD 6, and THR of SYM of THR under the side condition).

### Cells

Clear denominators. Batch $p$ bits $b$, leaving $z$. At each $z$ partition batches into cells with representatives $b^*$ from a fixed $2^{o(p)}$ list, discarding total mass $\le2^{-10k}$. Cap varying main votes at $M=\lfloor n^{3-a/2}\rfloor$ per cell. Modular votes use at most half eventually. Charge $2/M$ per threshold.

For fixed batch positions $P$ consider $t\le k$ rows $v_i$, each having $L_i$ disjoint supports of size $\le p$ with directions $u$ in $\{0,\pm1\}^n$ on them satisfying
$$|v_i u|\ge1/2,\quad |v_j u|\le n^{-3}\ (j<i).$$
Joint length-two interval probability over $z$ is at most $\prod_i Cp\sqrt{t/L_i}$. Indeed use independent differences $\xi_i$ of two uniforms on $[-1/8,1/8]$. Their transform at $2\pi s$ is $(\sin(\pi s/4)/(\pi s/4))^2$, bounded below positively on $[-1,1]$ and $O(1/(1+s^2))$. Applying the product to centered scores and averaging bits gives
$C^t E_\xi\prod_{l\notin P}|\cos(\pi\xi\cdot v_{:l})|$.
Ignore indices $L_i<8(p+t)$ at constant loss. For each other row independently choose one uniform support avoiding $P$, retaining its factors to power $e_i=2\lfloor L_i/(4t)\rfloor$, adding powers on overlaps. Expected exponent per column is at most $\sum e_i/(L_i-p)\le1$, hence the mean dominates by AM-GM.

These even powers are transforms of the columns with independent centered binomial $(e_i,1/2)$ coefficients, fresh on overlaps. Integration costs at most $C^t$ times maximum unit-box mass by summing the transform bounds over unit cubes. Split each coefficient grid into lines modulo integer multiples of its direction. Line maxima total $O(p/\sqrt{e_i})$ by telescoping from zero outside, changing one coordinate at a time in the sum of absolute differences. Each coordinate costs twice the binomial peak by unimodality, and the first $\lfloor\sqrt{e_i}/8\rfloor$ neighbors are comparable to it by multiplying successive ratios $1-O(1/\sqrt{e_i})$. On fixed lines take grid origins. Parameters have magnitude $\le n$. In order later displacements affect this score by $\le tn/n^3\le1$, leaving at most seven choices for its parameter. Multiply maxima and sum over lines.

For each prefix of fewer than $k$ row choices with dyadic scales $r_j$ from one up to twice absolute row sums, normalize earlier rows $v_j=F_j/r_j$. Per row $F_i$ greedily maximize $|F_i u|$ subject to earlier inequalities and support size $\le p$, deleting used supports until zero, with fixed ties. At dyadic $L\le n$ take the union of its first $2L$ supports or all if shorter. Among rows $d_i\ge L$ of total charge $B_L=O(n^{1-a/2}/\sqrt L)$ mark columns whose union incidence charge exceeds $2Lp B_L n^{a/8}/n$. There are at most $n^{1-a/8}$ per prefix and level. Find $P$ meeting every marked set in at most $C_0k$ positions. A uniform subset violates one with probability at most $(p n^{-a/8})^{C_0k}$ by listing hits, enough for $n^{O(k)}$ sets with large fixed $C_0$. Enumeration takes $n^{O(p+k)}$.

At each prefix split cells by the marked batch bits over all levels. For each row with positive range on the resulting cell take the least dyadic scale $r_i$ covering that range. Round down to dyadic $L$ the number of greedy scores at least $r_i/2$. The extrema difference satisfies earlier inequalities by the subdivision below, so this number is positive and the difference meets the union at $L$ by maximality. Also $d_i\ge L$ since each support used a nonzero coefficient. Thus candidate charge per level is bounded by $2Lp^2 B_L n^{a/8}/n$ via unmarked incidence.

At $z$ finish if varying threshold charge $\le1$. Else pick a varying row proportionally to charge, append index and scale, and split by
$\lfloor n^3(F_i b-\min_{\rm cell}F_i b)/r_i\rfloor$.
Discard after $k$ picks. For fixed $b$, indices fix cells and scales independently of $z$. Path probability given $z$ is bounded by the product of charges times variation indicators, each putting the score at $b$ within $r_i$ of its cut. Apply the interval bound using qualifying supports. Summing choices via the level charge bound gives mean discarded mass
$\le(O(p^3\sqrt k\log(2n)n^{-3a/8}))^k\le2^{-10k}$.
Enumerate branches, extrema and representatives. Tree log size $O(k^2\log n)=o(p)$ covers marked bits. Per $z$, sum losses over splits and minimize choices in $2^{o(p)}$ time, attaining $\le$ the mean.

## 2. PROVED — deterministic totals and sparse decoding

Put $\lambda=\lceil\log_2(2n)\rceil$ (bit length), $H=p\lambda^2$, $F=H\lambda^2$. Split $N=n-p$ outside bits nearly evenly into row and column. Sort threshold row scores, rounding down to minima in $2^F$ equal buckets. Per batch and column $\le1$ bucket errs even at ties. Sum bucket indicators times column answers. Modular votes use six row classes. Off outside fraction $2^{-F/2}$ all votes for all batches and representatives are right by union.

Expand polynomials of intermediate degrees $\le d$ by bit idempotence in $n^{O(d)}$ per step. Substitution gives $2^{O(d(F+\log n))}$ separated products. Concatenate over batches per cell and multiply arrays for all outside totals. We use $dF=o(n)$. For a polynomial $Y$ giving a bit mod prime $q$ use arbitrary coefficient lifts and
$$\sum_{j=r}^{2r-1}\binom{2r-1}jY^j(1-Y)^{2r-1-j}.$$
This equals the bit mod $q^r$ by divisibility and the complementary sum. Take $r=p+1$ for exact totals.

**Thin products in $2^N\mathrm{poly}(n)$ time.** Over any commutative ring take $u=64$, $S_x=\sum_{i=1}^u x_i$ and similarly. In
$$t\sum_{i=1}^u(x_0+t x_i)(y_0+t y_i)(z_0+t z_i)
-(x_0+t^2 S_x)(y_0+t^2 S_y)(z_0+t^2 S_z)
+(1-ut)x_0y_0(z_0+t^3 z_*)$$
orders below three cancel and order three is
$x_0y_0z_*+\sum_i(x_iy_i z_0+x_i y_0z_i+x_0y_i z_i)$.
Extract coefficient $3r$ in tensor power $r$ to realize the power of this tensor. Transform one index at a time to 66 summands, multiply pointwise and transform back. Dimensions per index at most 66 and degrees $O(r)$ give $66^r\mathrm{poly}(r)$ cost.

Use least multiple $r$ of 66 with $66^r\ge2^N$, $l=r/66$. For each of $J=\binom rl\binom{r-l}l$ patterns of $l$ shared and $l$ absent positions choose two supports of size $r/2$ for nonzero input indices. Forbid intersection size $l$ between different pairs' opposite supports. Earlier pairs exclude at most
$$2J\binom{r/2}l^2\le2(66e)^{4l}<2^{r-2l}/(r+1)\le\binom{r-2l}{r/2-l}$$
splits eventually by counting intersections (integrate $\ln$). Search costs $2^{3r}\mathrm{poly}(r)$. Zero unused inputs. Shared indices match giving output zero, jointly absent give stars, exclusive copy. Zeros and stars identify the pattern and block cross terms, giving $J$ independent products of side $b=u^{r/2-l}$ and inner $u^l$. Both outer lengths exceed $b$ eventually, any $2^{o(n)}$ inner fits, and $Jb^2\ge66^r/(r+1)^2$ by multinomial expansion with weights $(1,1,u)$ (rebalancing increases terms). Stream transforms in sorted order by bit partitions on tapes. Sorted joins build the unreplicated separated arrays in $2^{N/2+o(n)}$ (charging tiling, replication, zero padding and unpacking to the $2^N\mathrm{poly}(n)$ multiplication pass). Degree and term counts give polynomial bits.

**Localization.** Write $S=S^*+w_+-w_-$ using the two lists of bits $Y(1-Y^*),(1-Y)Y^*$ from the representative. Each count is at most $M$ on selected cells. For each list first retain positions with probability $1/T$ for the least dyadic $T\ge n$, then recursively use $T=4$. For current cap $s$ starting at $M$ and count $w$, let $v$ be retained count,
$$L=4096H\lceil\sqrt{sT}\rceil,\qquad s_{\rm next}=\lfloor2s/T\rfloor.$$
Stop at $s\le2^{34}H^2$. Use $2H$-wise independent choices by testing $\log T$ coordinates for zero in a random polynomial of degree below $2H$ on distinct binary field points, field at least $T$ and list length. Interpolation gives independence by root counting. Start with trace-one $c=1$ over two, repeatedly adjoining $x^2+x=c$ and replacing $c$ by $cx$. Trace sums the first binary-dimension iterates of squaring from iterate zero. Field size power fixes elements by permuting nonzero factors, so trace kills square plus identity, proving irreducibility. Old size power exchanges roots by root counting, hence pairing trace terms proves trace one. Dimensions double with arithmetic by reduction.

For each fixed $w$, singleton indices vanish in the centered moment. At order $j\ge2$ a centered draw has absolute moment at most $2T^{j-1}$. For $l\le H$ distinct indices at most $w^l H^{2H}$ tuples occur. Thus
$$E(Tv-w)^{2H}\le(4H)^{2H}(\max(w,T)T)^H.$$
Per cell zero counts off selection. If $\|w\|_{2H}\le s$ over all $(z,b)$, seed-average penalty $(Tv-w)^{2H}/L^{2H}$ averaged over inputs is below $2^{-19H}$ by $E\max(w,T)^H\le s^H+T^H$. Fix each seed bit minimizing this conditional mean. Sum the numerator polynomial over all $2^{O(H\log n)}$ remaining completions before thin multiplication, mask totals by selection afterwards and normalize by completions, $2^n,L^{2H}$. Rounding error $\le2^{-F/2}n^{O(H)}$ costs at most twice this per choice. Final mean below $2^{-16H}$ yields
$\|v\|_{2H}\le(s+L/256)/T\le s_{\rm next}$
by the cap sizes. The norm triangle follows by pairing with the signed $(2H-1)$st power of the sum and using Hölder (normalize and apply weighted AM-GM). This inducts without conditioning on prior successes. A failed window $|Tv-w|>L$ costs at least one. Union over cells, stages and $2^p$ batches gives outside failure mass below $2^{-8H}$ including rounding.

On success pointwise caps propagate. Compute indicators of each first retained count by recursion back from the terminal level. Given retained count indicators interpolate on $[4v-L,4v+L]\cap[0,s]$, multiply by the respective indicator and sum. At termination interpolate on $[0,s]$. Use columns $\binom wj$ starting at zero, determinant one on consecutive points by Pascal and row differences. Compute by truncated $\prod_i(1+X_i z)$ for current bits $X_i$. Only the true window matters. Geometric summation gives degree $O(H\sqrt{2M/T}+H^2)$ for initial $T$.

**Reading the side vector.** Condition on both first retained counts. Then $S$ lies in a known interval of length $4L+1$ (initial $L$), centered at $S^*+T(v_+-v_-)$. Put $Q=\lfloor n^{1-a/10}\rfloor$. For primes $q\le Q$ use $1-(x-j)^{q-1}$ for residue indicators (permute nonzero elements). There are $\Omega(Q/\log Q)$ such primes since for largest even $2l\le Q$, $\binom{2l}l\ge4^l/(2l+1)$ and each prime contributes $\le2l$ via prime-power factorial counts. Discard primes with $q\lambda^2<Q$.

For every prefix of $B$ read joint histograms of $S\bmod q$ and a linear hash of this prefix mod $q$. Include every evaluation of the prefix as coefficients of a univariate polynomial at a point of a field of size $q^d$ exceeding twice vector length times $1+n^{1-a}$, with $d$ a power of two bounded by a constant. For odd $q$ repeatedly adjoin a square root of a nonsquare, found by enumeration since nonzero squares have exactly two roots. Use $d$ coordinate tests over the prime field. These are polynomially many totals, with lifted degree
$$O(p(Q\,\mathrm{polylog}(n)+H\sqrt{2M/T}+H^2))=o(n/F).$$
A constant number of extra raw votes may be fixed too by multiplying indicators.

Grow prefixes from empty by trying all polynomial-range next coordinates. Keep a candidate if the minimum bucket count over primes and hashes, summing out $S$, is positive. No occupied prefix disappears. When true support is within cap, each candidate is separated from every distinct occupied prefix for all but $O(n^{1-a}\log n)$ primes by a nonzero coordinate difference per rival. At each such prime some hash isolates it by root counting. Thus the minimum is exact. Reject this choice of $f$ upon exceeding cap. Conversely if grown to the end within cap, actual support was within cap, so all answers are exact. Try lists locally until successful.

For each recovered vector use every separating prime and an isolating hash, now keeping the $S$ bins. They uniquely determine the histogram on the interval. Indeed translate indices to start at zero. A difference polynomial vanishes at all corresponding roots of unity by grouping exponents. There are $\Omega(Q^2/\log^3 Q)>4L+1$ distinct roots since only one is shared and $L=O(Hn^{2-a/4})$. Apply linear division. Solve by rational elimination in polynomial time (Schur entries are bordered minors divided by pivot minors by block elimination, bounded in bits by determinant expansion). Restore $A$ and decode. Map inconsistent readings to zero locally and clip each total to cell size. Discards and bad outside mass cost below $2^{-k}$. All passes take $2^{n-p+o(p)}$ time, with direct enumeration for small lengths.

## 3. PROVED — one label suffices for the lower bound

Suppose every deterministic $2^{O(t)}$ language with NP oracle has the lower-bound model of §1.

**Table test.** Certify tables within degree $<N/8$ on binary subspaces of dimension $d$, size $N$, in §2 fields. For a subspace $S$, $Z_S(X)=\prod_{s\in S}(X-s)$ is additive by starting at $X$ and replacing $Z$ by $Z^2+Z(b)Z$ on adjoining basis vector $b$ (multiply cosets). Stop at $d\le12$ by interpolation. Else take first $m=2^{\lfloor d/2\rfloor}$ points as $S$, first $4m$ as $D$ in binary basis order, and $Y$ the image by $Z_S$. By successive monic division represent the desired polynomials as
$$P(X,Z_S(X)),\quad \deg_X P<m,\quad \deg_y P<|Y|/8.$$
Supply rows $P(X,y)$ on spaces of size $8m$ containing $D$ and the fiber of $y$, adjoining a fiber representative or padding by a basis vector. Test agreement on fibers. Recursively certify rows and columns at $D$ over $Y$, comparing separate copies on the grid.

Let $e$ sum the fiber and copy failure fractions and mean relative row and column distances. Input distance is $O(e)$. Indeed for sufficiently small $e$ nearest rows and columns disagree on at most $3e$ fraction of $D\times Y$. A nonzero locator $E$ of bidegrees at most $(|D|,|Y|)/16$ vanishes there by more coefficients than constraints. Multiplication by $E$ gives a common polynomial $A$ of bidegrees at most $(m-1,|Y|/8-1)+\deg E$ by interpolation on the grid and uniqueness on each axis.

Reduce $A/E$ (zero is immediate). Suppose a remaining irreducible denominator factor $G$ has bidegrees $g,h$ with $g/|D|\ge h/|Y|$, swapping axes if necessary. On all but $\deg_y E$ rows the reduced numerator specializes to a multiple of $G$ by row equality. For numerator degrees $u,v$, the determinant over $y$ of
$$(U,V)\mapsto UG+V\,\mathrm{numerator},\quad \deg_X U<u,\quad\deg_X V<g$$
into degrees below $u+g$ is nonzero by Euclid over rational functions, degree $\le uh+gv$. Factorization transfers by clearing contents since primitive products stay primitive by reduction modulo each irreducible (univariate Euclid and degree descent). On such rows retaining degree $g$ it vanishes to order at least $g$ by rank loss at least $g$ (constant elimination then factor zero rows). Thus $g(|Y|-2\deg_y E)\le uh+gv$, impossible since normalized numerator degrees sum to at most $5/16+3/16$. The quotient polynomial has the required degrees and equals nearest rows and columns except where $E$ specializes to zero. At most $1/16$ of columns are exceptional, so each differing row costs constant grid disagreement by root counting. Only $O(e)$ fraction differ. Restricting to fibers loses at most factor eight.

Sum failure fractions over recursion paths, averaging uniformly over labels on each path. Distance costs polynomial in $d$ times this sum since depth is $O(\log d)$. Polynomially many test types use $d+O(\log d)$ bits. Row steps append $\log|Y|$ label bits leaving $\log m+3$ point bits, columns append $\log(4m)$ leaving $\log|Y|$. Take images of remaining basis vectors as image basis. Grid copies swap blocks. For a fiber outside $D$ use its low-bits-zero representative as added basis vector, so its block is four. For the four labels inside, guard separately and use fixed blocks. Thus table accesses use literal projections and constants. Guards, bases and field operations need polynomial-size Boolean circuits by the displayed recurrences.

**Path test.** Encode padded accepting paths of a fixed multitape nondeterministic $T=2^t$-step machine by polynomially many arrays on $t$-bit times. Check initial state, steps, acceptance, addresses and tape events by Boolean gates with auxiliary arrays. Switch events per tape into strict (address,time) order, checking initial symbols at new addresses and reads against preceding writes. Route any permutation by pairing on one bit first and last around two recursive half networks (2-color even cycles alternately, one color per half). Switch neighbors use fixed XOR; successors use fixed XOR on trailing-ones subcubes.

Embed times as first $T$ points of a space of size $16T$. Interpolate arrays below degree $T$. Each quadratic Boolean gate equation on a translated subcube becomes a polynomial identity with right side the subcube vanishing polynomial (translate $Z_S$) times a supplied quotient of degree below $2T$. Include bitness $A^2=A$ on times and fix index bits on half cubes. Certify arrays and quotients below degree $2T$. Completeness follows by division. For soundness check identities pointwise on the ambient space. With sufficiently small inverse-polynomial total failure all tables are close to polynomials by the preceding proof. Each identity holds everywhere by degree below $4T$ and agreement on over half the points (translations permute them). Restriction gives a valid path.

**Simulation.** Guess source circuits for proof bits and internal Boolean test wires including outputs. Local constraints use at most three source bits by binary gates. On $O(t)$ input, tag and index bits the honest bits form one oracle language by NP prefix search for the first accepting path on exponentially padded instances, then building all tables and wires, defaulting on rejection.

Canonicalize keeping zero weights fixed, charging rounded-up square roots. Impose unit signed slack on truth tables by shifting ties and scaling. Minimize a variable bounding absolute coefficients. Compact truncation gives a minimum with spanning tight normals by moving along null directions until new boundaries (optimality fixes the objective). Determinant expansion gives polynomial-bit weights. After computing a source language table with NP queries, find first bounded descriptions by NP prefix queries checking truth and the image promise on all cubes by enumeration polynomial in table length. Fix sufficiently large description constants for this language.

For each constraint after projections and each possible vector $v$ of its full main counts $S_i$, guess a circuit $g_v$ claiming $S=v$. These bits for canonical sources form a second oracle language on $O(t)$ bits by the preceding algorithm. Hence honest guesses exist with possibly larger constants. Check all guessed syntactic bounds. Estimate
$$\sum_v E[g_v\|S-v\|^2],\qquad\sum_v E g_v-1.$$
Use one label and at most two raw votes. The first bounds expected wrong multiplicity, which minus the second equals missing correct mass.

Per $v$ estimate failure times $g_v$, substituting $v_i,B_i+f_i(v_i)$ in each source decoder (arbitrary Boolean convention out of range). Use just the label main counter in §2. Append source residuals to label residuals in hashes using true votes mod each prime even inside $f_i$. Joint support is $O(t^{4/8})$ per batch cube by projection and the dimension promise. Index literals are extra votes.

Flag a selected cell on prefix overflow in any bin or inconsistent data. Reject if flagged mass per estimate exceeds $2^{-k}$. Honest flags lie within bad outside mass. Elsewhere unflagged reconstruction is exact even for dishonest guesses by prefix retention. Thus zeroing flags leaves error $O(2^{-k})$. Pad indices to $n=t+O(\log t)$. Use tolerance $2^{-\lfloor k/2\rfloor}$ in absolute value on the two sums and summed estimated failures. Polynomially many polynomially weighted errors fit. Acceptance forces superpolynomially small gate error by the multiplicity bounds, hence tiny test error by union. Time is nondeterministic $o(2^t/t^{100})$.

Diagonalize against 100-tape binary-branch machines clocked at $\lfloor2^t/t^{100}\rfloor$. The simulation fits eventually by streaming tagged records using bit partitions on two tape pairs and polynomial workspace per record. Assign consecutive unary length intervals $[s,2^{3s}]$ from two to each machine infinitely often by repeating initial segments. Below endpoint simulate it on the next unary length. At endpoint complement its clocked answer at $s$ by exhausting branches. This takes $O(2^t)$ on a larger fixed machine by capped arithmetic and scanning description and clock with $O(t^{10})$ overhead per step. Absorb constant factors by constant padding. Agreement throughout a late assigned interval equates the starting answer with its complement.

## 4. PROVED — shifted IP at depth three

On two $n$-bit words and a binary shift $s$ take parity of $\sum_i x_i y_{i+s}$ (cyclic). Allow skips. Designate $m\ge1$ arbitrary real bottom thresholds (pad if needed), and let $E$ count pairs of data positions co-occurring in other bottoms. If
$$L=\log(32m),\quad k\ge L^2,\quad n\ge10^8mk,\quad E\le n^2/(100k),$$
some restriction leaves IP on $h\ge k/2$ intact pairs up to complementation, with every designated gate constant and others unary or constant. Fix a shift with at most $E/n$ matching conflicts by averaging. Without conflicts any matching works.

On $N=2n$ bits perturb affine scores $\ell$ to remove zeros preserving tests, including making weights nonzero. For each gate and
$r=2^j\lceil N/(100m)\rceil\le N$ ($j\ge0$) take $u=\lceil5000k\sqrt{r/N}+640L\rceil$. Total $D\le20000mk$ since there are at most $2L$ levels with square roots summing below 3.5. Each slot buys zero or $r$ bits, purchases disjoint, scale $b$ zero or $u/20$ times least purchased absolute weight. Maximize
$$\log\sum_x W(x)-\sum_{\rm buying}u,\qquad W=\prod(\ell^2+b^2)^u.$$
Under law proportional to $W$, switching off shows $E_x(\ell^2/(\ell^2+b^2))^u\le2^{-u}$ for buyers, hence $|\ell|\le2b$ except probability $(5/8)^u$. Switching on at any feasible scale gives the reverse ratio moment at most $2^u$, hence $|\ell|>b/2$ except probability $(2/5)^u$ there.

Tensor the realified vectors $(z^{u-j}\bar z^j)_{j=0}^u/\sqrt{u+1}$, $z=\ell+ib$. Squared norm is $W$. Uniform mean summed squared flip differences is at most $4D$ times mean $W$ since sign monomials are orthonormal and degrees at most $D$. Each difference dominates in squared norm $W$ times any factor's squared angle sine by line projection and cosine multiplication. Flipping a purchased bit changes score by $\delta\ge20b/u$ in magnitude. When $|\ell|\le2b$, the argument change $\theta$ has $1/|\sin\theta|\le5b/\delta+\sqrt5\le(u+1)/2$ by triangle area. Factor cosine is $\sin((u+1)\theta)/((u+1)\sin\theta)$ by geometric summation. Thus each purchased bit contributes at least $2/3$ after normalization, so at most $6D$ are purchased.

Remove these and per gate the top remaining absolute weights through twice its largest purchase size (initial size if none), losing at most $18D+m\lceil N/(100m)\rceil<n/4$ bits total. Fix one input satisfying all off bounds for purchases of top $r$ unsold bits when possible by union. Each surviving unsold rank in $(r,2r]$ has margin share $|w|/|\ell|<40/u$ from that off slot. Pair shares are at most $1/(8L)$ and total per gate below $140N/(5000k)$. Split intact pairs into $k$ groups of size at least $n/(2k)$, draw one independently each. Summed share $Y$ has mean below $1/4$, so $E_x2^{8LY}\le e^{2L}$ by $2^t\le1+t$ on $[0,1]$. Union gives failure probability below $1/4$. Expected conflicts at most $2kE/n^2+4k^2E/n^2$ by inclusion probabilities. With positive probability delete at most $k/2$ pairs to clear conflicts while all shares stay below one. Fix remaining positions outside the free pairs as at the chosen input.

Hence any exact circuit needs at least the minimum middle size for IP at depth two allowing skips. Unconditionally its top absolute weight sum including bias divided by minimum positive absolute slack (shift ties first) is at least $2^{h/2}/(h+1)$. Indeed each middle comparison has nested accepting row sets after column sorting. Decompose row prefixes into dyadic intervals, grouping equal intervals into rectangles. At each scale row groups and column intervals are separately disjoint. IP signs have orthogonal rows by bit cancellation, so rectangle sums are at most $2^{h/2}$ times square root of area by Cauchy, totaling at most $2^{3h/2}$ per scale. Correlate the score with the signs.

Designate fan-in above $\sqrt n$. For $W$ bottom wires, $m\le1+W/\sqrt n,E\le W\sqrt n$. Thus polynomial normalized top weight needs $\Omega(n^{3/2}/\log^2 n)$ bottom wires by choosing $k=C\log^2 n$. **Conditional** on a depth-two size bound $2^{\Omega(h^{1/12})}$, polynomial size needs $\Omega(n^{3/2}/\log^{12}n)$ wires even without margin control by taking $k=C\log^{12}n$ with sufficiently large $C$. The supplied excerpt omits its certificate construction.

This existence argument cannot cover uniform mass. On the $x$-cube (or common constant cubes freeing an intact pair; for all positive-dimensional two-word cubes replace $n$ by $2n$ and $x$ by $(x,y)$), use cuts $[|x|\ge j]$ for integers within $2n^{2/3}$ of $n/2$. Points within $n^{2/3}$ cross a cut on every edge, so positive-dimensional common constant cubes have mass $O(n^{-1/3})$ by variance $n/4$.

## 5. EXACT OBSTRUCTIONS — fixed samples and modular moments

Take $M=\lceil n^{3+\delta}\rceil$ slots ($0<\delta<1$), thinning $T=\lceil n^{1+\delta}\rceil$. Fix masks leaving $R\log^2 R$ slots untouched for $R=\lceil n^2\log^2 n\rceil$. Within $\sqrt{MT}$ of zero, all sampled bits plus separate count histograms through modulus $n$ including raw pairs per bin fail for abstract votes.

Indeed encode subsets of $[R]$ by sums of $w^j$ per residue of included weights $w$, $j=0,1,2$. There are $O(n^2\log R)<R$ bits of readings. Two distinct subsets collide. For each included weight take words with ones on the first $w$ slots of an untouched block of prime size in $[R,R\log^2 R]$ by §2, permuting by all maps $x\mapsto ax+b$, $a\ne0$ over that field. Other slots stay zero. Each ordered distinct pair maps uniquely to any other by subtraction and division. Thus raw singleton and pair sums are proportional to $w,w(w-1)$, proving equality including complements. Pad both equally with zeros to a common power of two of polynomial size. A SYM distinguishes by inverse polynomial. For arbitrary rational histograms on $0,\dots,D$ these three moment readings are injective iff $D<3U$ for $U$ distinct roots through order $n$. Indeed the difference polynomial and first two Euler derivatives vanish there exactly for a collision by residue grouping and root counting. The monic lcm of $X^j-1$ cubed attains degree $3U$ by Euclid.

## 6. PROVED and EXACT OBSTRUCTIONS — reciprocal blocks

For degree $\le d$ matrix polynomial $P$ of order $t$, rank$(I/x-P(x))\le r<t$ holds on $\le K=\lfloor t(d+1)/(t-r)\rfloor$ distinct nonzero scalars: $\det(I-xP)$ starts at 1, degree $\le t(d+1)$, multiplicity $\ge t-r$ by constant row elimination. Sharp over any field with $\ge K$ nonzero scalars (in general $\min(K,\#\mathbb F-1)$) via $t-r$ cyclic diagonal slots per point, interpolated on $\le d+1$ assignments.

Over reals a polynomial reading a bit $b$ from $bI+E$, rank $E\le r$, exists iff $t>2r$, with optimal degree $2r+1$. Diagonal Boolean balls overlap otherwise. Average over diagonals of weight $w$. Degree cannot increase since monomials average to binomial ratios. Values zero on $0,\ldots,r$ and one on $t-r,\ldots,t$ force first difference to have $2r$ roots without vanishing identically. Conversely take a principal block $A$ of order $2r+1$. Split $\det(I-zA)$ uniquely into degree $\le r$ plus $(1-z)^{r+1}$ times degree $\le r$ by division. For zero only the first occurs by rank, for one only the second by multiplicity. Read the second summand at zero.

For $r\ge1$ no single real polynomial keeps absolute numerical error $<1/2$ on both noisy classes under arbitrarily directed noise of fixed positive radius. Boundedness along every single-entry line through an open ball forces all partial derivatives to vanish there and identically by root counting. Thus tiny residual plus rank-$\le r$ errors of unbounded entry magnitudes do not justify scalar counting via Schwarz rounding.

**OPEN.** Adaptive masks past $7/2$, two unrestricted heads past cubic, unrestricted depth-3 gate bounds, and general weight elimination.

