# 95W | Row budgets, restrictions and hidden cycles

**PROVED** statements use binary logs, real threshold gates (ties accept), polynomial size $n^s$ unless parameterized, sufficiently large lengths, and constants that may depend on fixed depth and $s$. IP means binary inner product mod 2. Wires count multiplicity. The sole external input is the staged 93W certificate below. The comparison and circuit lower bounds use it.

## 1. PROVED | A triangular filtration gives exponent 1/4

A threshold of s comparisons $[a_i(x)\ge b_i(y)]$ of arbitrary local functions achieving fixed advantage $\eta>0$ over half on uniform $\mathrm{IP}_h$ needs
$$s\ge 2^{\Omega_\eta(h^{1/4})}.$$
Orient the sign to $H_{xy}=(-1)^{x\cdot y}$. Reduce odd h by fixing the last pair favorably and correcting the sign. We take $s\ge1$ since a constant has advantage at most $2^{-h-1}$.

**PROVED input (93W II, Certificate, through V as in 94W §3).** For large even h, $\epsilon=2^{-260}$, polynomially bounded positive search length l and t the power of two just above $4l/\epsilon$, use block diagonal complex operators with $t\times t$ blocks indexed by x,y and full dimension $d=t4^h$. A local product has blocks $A_x c_y$, with scalar $c_y$. For arbitrarily large N there is a homogeneous form G of degree 3N, integral after multiplication by $2^{gN}$ for integer $g=O(\sqrt h)$, with
$$|G(HI_t)|\ge1,\qquad |G(M)|\le64^N\|M\|^{3N}$$
in operator norm. Its Taylor terms of degree below $N/2$ vanish at any sum of at most $2^{\sqrt h/3}$ local products plus an operator of ordinary rank at most $\epsilon d$. Enlarge g to a sufficiently large fixed multiple of $\lceil\sqrt h\rceil$. 

**PROVED | Reduction.** Replace joint ordered comparison values by zero-based ranks on $h+1$ bits merging ties. Write each comparison as full equality plus a sum over first differing bits of prefix equality times the local accepting bit tests. For each equality assign independent uniform labels to distinct strings, shared across the two sides, from an alphabet of size $\lceil4s(h+2)/\eta\rceil$. Replace equality by label equality. Each term has rank at most alphabet size by grouping labels. By union and averaging some choice loses at most $\eta/4$ advantage.

Before substitution, shift the top so it is strict on the vote cube and scale to signed slack at least one. These inequalities have a solution with spanning tight normals. Otherwise move in a nonzero direction killing tight rows to a finite endpoint (one sign works since all bias-augmented patterns span), increasing tight rank. Solve there and clear the absolute determinant. Expansion bounds integral weights by $(s+1)!$. After substitution double the resulting score and add one, preserving every correct strict sign and ensuring no zero. Thus for $L=\log(2sh)$ we have a real matrix of rank at most $R=2^{O_\eta(L)}$ with log absolute values in $[0,B]$, $1\le B=2^{O_\eta(L)}$.

Translate the matrix by independent uniform XORs of the two words, correcting by row and column signs from bilinearity. For an odd constant $m>32/(\epsilon\eta^2)$ independent copies $P_i$ the majority of signs errs on at most $\epsilon/8$ fraction for some fixing, by variance at most $1/(4m)$ of the mean success per entry and averaging.

**PROVED | Search.** Assume $L\le c h^{1/4}$ for small c. Set $w=\lceil h^{1/4}\rceil$, $C=2^{12}m/\epsilon$. For each copy bisect log magnitude in an interval of length $2^q Cw$, q least positive with half-length at least B, starting at minus a uniform shift from zero to the half-length. Use $l=mq=O_\eta(L)$ successive levels. Cuts at scale $j=q-1,\ldots,0$ are shifted odd multiples of $2^j Cw$. For a fixed value the chance of distance below $w_j=w2^{j/2}$ from any such cut is at most $6\cdot2^{-j/2}/C$ by spacing (at most shift length divided by spacing plus two intervals). Summing gives offsets losing at most another $\epsilon/8$ fraction. Call the remaining majority-correct entries good.

Put $\delta_j=2^{-j/8}/(64m)$, $p_j=\lceil10g/\delta_j\rceil$,
$$D_j=\left\lceil(p_j+g+4)/(2w_j)\right\rceil,\quad
b_j=\min(t,2^{\lceil\log(128m\,2^{j/8}/\epsilon)\rceil}).$$
Over levels, $\sum\delta_j<1/4$, $\sum1/b_j\le\epsilon/8+l/t$, and
$$\sum b_j(D_j-1)=O_\eta((g/w)\sum_{j\ge0}2^{-j/4})=O_\eta(w).$$

**PROVED | Transfer.** Use $U=R+2t+4$ and a large constant A fixed below. At every node permit a separated part defined on all pairs but used only on its good entries. Give each scalar entry in zero-based row i its own matrix rank budget across x,y
$$S_i=U^{\lceil Aw\rceil+2i+\sum_{\rm remaining}(2b_j(D_j-1)+2)}$$
(round R up). Allow additional arbitrary rank $t\epsilon/4+\sum_{\rm remaining}t/b_j$ per good block and free bad blocks. The root costs at most $t^2 S_{t-1}$ local products by embedding scalar entries separately. Its log cost is $O_\eta((w+L)(L+\log(2t)))\le\sqrt h/3$ for small c, since $t=O_\eta(L)$ and $t^2$ costs just $2\log t$. Error rank including bad blocks is at most $(1/4+1/8+1/4+1/4)\epsilon d$. Thus initial order is at least $N/2$.

Parameterize a whole next depth by independent rank factorizations of the scalar matrices, rank factorizations of error blocks and free entries. This is an integer polynomial map. On unit polydiscs both resulting M and separated parts have norm at most $t(S_{t-1}+t+1)\le2^g$.

At cut $|P_k|<a$, its indicator on good entries is within $2^{-2D_jw_j}$ of $1/f$, where $f=1+(P_k/a)^{2D_j}$. On consecutive subblocks of order $b=b_j$, approximate $I_b/f$ by the rank-one matrix $((f/z)^{i-i'}/f)_{ii'}$ minus its strict lower triangle, taking positive z to zero. Above-diagonal entries vanish in the limit. Multiply the difference of low and high child separated parts on the left by this approximation and add the high part. The rank-one pieces cost at most $t/b$ rank per block. Keep the selected child's error unchanged and copy bad blocks.

Crucially the polynomial correction from row $i'<i$ at distance r has degree $2D_j(r-1)$ in $P_k$. A polynomial of degree d in a rank R scalar matrix entrywise has rank at most $(R+1)^d$ by expanding d slots including a constant choice. Products multiply rank bounds. Since
$$2D_j(r-1)\le 2r+2b(D_j-1),$$
the child row budget pays the full cost using the increment $2i-2i'$ and the one-level surcharge. The extra two exponent units cover summing at most $1+2t$ terms. There is no charge of b for degree rounding. This works even with unrelated child parameters. On the finite domain take z small enough to place a parent-class $M'$ within $2^{-p_j}$ of M by the indicator error and the norm bounds.

If previous order is Q, expand $G(M'+v2^{p_j}(M-M')+uY)$ for any block direction Y with entries in the unit disc. Coefficients are bounded by $2^{4gN}$ by averaging against phases on the two unit circles, using $\|Y\|\le t$. Total degrees start at Q. At $v=2^{-p_j}$ each u coefficient below $Q-\delta_jN$ has modulus at most $2^{4gN+1-p_j\delta_j N}<2^{-gN}$. After clearing by $2^{gN}$ it is an integer polynomial in next parameters and Y. Each coefficient has modulus below one by the same phase averaging, hence vanishes. Order therefore transfers for all parameter choices, ending above $N/4$.

**PROVED | Leaves.** Rescale each argument s by its leaf's lower magnitude endpoint so $1\le|s|\le2^{Cw}$. Put $Q(s)=\prod_{i=0}^{\lceil Cw\rceil}(s+2^i)^a$ for even a. The ratio $(Q(s)-Q(-s))/(Q(s)+Q(-s))$ approximates sign within $2\cdot3^{-a}$ by one scale within factor two and all other opposite ratios at most one. Average majority on independent signs with these means. By union the error is at most $2m3^{-a}$, below $e/2$ for $e=2^{-60}$ and a large enough. The common fraction has degree at most $ma(\lceil Cw\rceil+1)$ in all scores together. Invert its denominator by the same subblock construction with $b=4/\epsilon$, then multiply by the numerator. This fits leaf error and scalar ranks for fixed large A by expansion with $mR+1$ choices per degree (e.g. $A=10m^2ab(C+2)$). Copy bad blocks. A leaf-class M is within e of $HI_t$. Expanding toward it in the direction $(HI_t-M)/e$, unit-circle bounds give $1\le(3N+1)(64\cdot27)^Ne^{N/4}$, impossible for large N.

**EXACT OBSTRUCTION** for resetting all row budgets to a common worst-case degree at every single inversion. If $I_b/f$ on $b-1$ distinct nonzero f values ($b\ge3$) is a limit of degree d matrix polynomials plus arbitrary pointwise rank-one errors, then $d\ge b-2$, attained above. Otherwise on $d+2$ values take a linear combination killing degree d but not $1/f$. It exists since multiplying an interpolant by f and subtracting one gives too many roots. The limit would have rank at most $d+2<b$ by vanishing minors, impossible. Resetting and adding these costs forces at least $l^2/\rho-2l$ by Cauchy when $\sum1/b\le\rho$ (assuming each reset pays the generic inverse cost or has $\ge b_i-1$ distinct nonzero values). **OPEN** Optimal exponent.

## 2. PROVED | Depth three, with explicit margins

Take two n-bit words and a selector for $1\le k\le n$ (invalid defaults to one). Output IP of the block parities on k consecutive blocks of $b=\lfloor n/k\rfloor$ bits per word, ignoring tails. We allow fixed parity offsets and output complementation. Use $k=\lceil C\log^4 n\rceil$ for sufficiently large C depending on size and fixed depth. Write $N=kb$, $L=\lceil\log(4n)\rceil$ also for subinstances with reduced k,b. Assume $b>2k$. Layers are numbered from inputs, skips allowed.

**PROVED | Margin tool of 94W rederived.** On at most $2n$ bits, for strict affine scores a with integral powers $u_a\ge100L$, put $D=L\sum u_a\le n$. There is a vertex with $|w_{ai}|<40|a|/u_a$ simultaneously outside at most $20D$ coordinates. Strictness can always be achieved by a small shift on a finite cube.

For every score create slots of sizes r all powers of two up to the dimension. Each buys r nonzero positions or none, purchases disjoint. Set $b'=u_a\min|w|/20$ on a purchase, zero otherwise. Maximize over allocations
$$\log\sum_v P(v)-\sum_{\rm buying}u_a,\qquad P=\prod_{\rm slots}(a^2+b'^2)^{u_a}.$$
Under normalized P, expected new/old ratio for removing a purchase is at most $2^{-u_a}$ and for feasible additions at most $2^{u_a}$. Thus buyers have $|a|\le2b'$ except mass $(5/8)^{u_a}$ and feasible additions have $|a|>b'/2$ except mass $(2/5)^{u_a}$ by the ratios on failure.

Realify $(z^{u-j}\bar z^j)_{j=0}^u/\sqrt{u+1}$ for $z=a+ib', u=u_a$ and tensor over slots. Squared length is P. Squared flip distances summed over vertices and coordinates total at most $4D\sum P$ by orthogonality of squarefree sign monomials (each degree at most D after reduction flips on at most D positions). On buyer success a purchased flip of magnitude d changes argument by t with
$$1/|\sin t|=|z||z'|/(b'd)\le5b'/d+\sqrt5\le(u+1)/2.$$
The slot cosine is $\sin((u+1)t)/((u+1)\sin t)$ by geometric summation. Tensor cosines multiply, so projection perpendicular to the new vector costs at least $3P/4$. Each bought position thus costs at least $(2/3)\sum P$, giving at most $6D$ purchases counted by position.

Exclude bought positions and per score twice its largest purchase size in heaviest unsold nonzeros (one if none, truncate as needed). This costs at most $19D$ altogether. Use addition success simultaneously for every off slot buying its heaviest r unsold when feasible, by union over at most D slots. Every surviving nonzero of unsold rank in $(r,2r]$ has that slot off and feasible, proving the bound. Empty lists and zero dimensions are immediate.

**PROVED | Bottom wires.** Suppose $W\le 2^{-30}b^2/L^2$. Pick one uniform X position independently per left block. In each bottom of support d let T count hits and H hits among its heaviest $\min(d,b)$ positions. For touched gates enumerate the $2^H$ choices on those head hits and set other hits provisionally zero. Give each resulting score on the remaining variables power $\lceil1000(L+T+d/b)\rceil$. Independence gives $E2^H\le\exp(1)$ and at most twice this conditional on hitting a specified left position, by removing its block. Hence $E[T2^H]\le 2\exp(1)d/b$, also controlling touched indicators. Thus $ED\le 20000 L^2 W/b<b/100$. Fix such X and apply the tool. Any hit beyond the head is dominated by a surviving head position since $k+20D<b$.

Pick one uniform nonexceptional Y position independently per right block. For every touched gate its Y count Z satisfies $E2^Z\le\exp(2d/b)$, so simultaneously $Z\le10(L+d/b)$ is possible by union over at most n gates. Fix all remaining bits at the vertex. For each head assignment, varying Y and restoring other X hits spends less than $40(T+Z)/u<1$ of the margin. Thus touched gates are left functions, untouched gates right functions. Every next threshold is a comparison, and local skips are comparisons too. The remaining target is IP up to local complements and an output sign, contradicting §1. This gives $\Omega(n^2/\log^{10}n)$ bottom wires. Also the 94W parity projection now gives $\Omega(n^2/\log^4 n)$ wires into parities for THR of THR of PARITY on cyclic shifted IP $\sum_i x_i y_{i+s}\bmod 2$ (binary s, cyclic indices). Indeed select k left positions touching at most $kW/n$ parities by averaging. If this is at most $n/4$, kill their right forms by binary elimination leaving at least $3n/4$ free coordinates. Some shift pairs at least $3k/4$ selected positions to free coordinates. Zero all other left and free right bits and fix the shift. All parities become local and §1 applies.

## 3. PROVED | Repeated collapse before comparison

For depth $3+r$, fixed $r\ge0$, count wires entering the first $1+r$ layers together (initial longest-path layer labels, keeping original $n,L$ across restrictions). On the selector family they number at least
$$\Omega_{r,s}(n^{1+1/e_r}/\log^{(8+f_r)/e_r} n).$$
Starting from $(a,b',c,d)=(1,1,0,0)$ iterate
$$(a,b',c,d)\mapsto(a+b',2a+b',c+d+2,2c+d+2)$$
r times and take $e_r=a+b'-1$, $f_r=c+d+2$. In particular depth four gives $n^{5/4}/\log^{7/2} n$ and depth five $n^{12/11}/\log^{24/11} n$ up to constants. Keep original layer labels through restriction, shifting them down by one after each eliminated layer.

**PROVED | One step.** Let first-layer cost be at most AN and total counted cost at most BN, $B\ge A$, $A\ge1$, $r\ge1$. Use
$$d_0=2^{30}AL^2,\quad p=2^{-12}/(A d_0).$$
Apply the margin tool before any sampling to all first-layer gates of support $d>d_0$ with $u=\lceil1000(L+pd)\rceil$. Then
$$D\le1001 L AN(L/d_0+p)<N/10^4.$$
Fix exceptional bits at its vertex. Sample each other bit with probability p independently. For each designated gate the sample count J has $E2^J\le\exp(pd)$, so except with probability at most $n2^{-10L}$ all have $J\le10(L+pd)$ and freeze when unsampled bits are fixed at the vertex.

For smaller gates delete all sampled support bits if at least two occur. Expected deletions are bounded by ordered pairs, at most $p^2 d_0 AN=pN/4096$. A smaller gate can give a literal only if touched, probability at most $pd_0$. Charge wires into remaining counted layers from direct inputs or small first gates on a hit, expectation at most $pd_0 BN$. Designated gates cost zero on success. Deeper intergate wires can still cost BN. With probability above $3/4$ deletions cost at most $pN/32$ and hit charges at most $16pd_0 BN$ by Markov. Couple with sampling all positions first. Except with probability $8k/(pb)$ every block starts with at least $pb/2$ bits by variance. Sampled exceptions have mean at most $20pD$ and cost at most $pN/32$ except with probability below $1/10$. Thus for $pb\ge 128k$ all guarantees coexist. At least half the block pairs keep $\lfloor pb/4\rfloor$ bits on each side since spoiling half costs at least $pN/8$. Trim to this size and $\lceil k/2\rceil$ pairs, fixing discarded bits at the vertex. First gates become constants or literals even on skips.

**PROVED | Bookkeeping.** New $N'\ge pN/16$. All wires entering the new first layer are hit charges, and the new total is at most BN by direct substitution. Thus we can take
$$A'=2^{38}ABL^2,\qquad B'=2^{46}A^2BL^2,\qquad N'B'\ge NB.$$
Starting at $A=B=X\ge1$ yields bounds $A_i=C_i X^{a_i}L^{c_i}$, $B_i=F_i X^{b'_i}L^{d_i}$ with constants given by these same updates starting at one and setting $L=1$. For initial $N_0\ge 2^{30} C_r F_r X^{e_r}L^{f_r} k_0^2$, at every stage
$$N_i\ge N_0 X/B_i\ge 2^{30} A_i L^2 k_0^2,$$
and before every step $p_i N_i=16 N_i B_i/B_{i+1}\ge16N_0X/B_{i+1}\ge128k_0^2$. Hence §2 applies at the end. The selector constant C can cover the factor $2^r$ in lost pairs. Taking $X$ a sufficiently small constant times $n^{1/e_r}/\log^{(8+f_r)/e_r} n$ proves the result since $N_0\ge n/2$. **OPEN** Optimal exponents.

## 4. PROVED | Dense gates with a common part

Add a mask word per side to §2, ANDing each bit with its own mask before parity. Consider depth-three circuits whose bottom data normals, on each side separately, are combinations of r common integral rows of entries bounded by H plus arbitrary real exceptions. All mask and selector weights are free. Let t be a positive integer with $2^t>(2tH+1)^r$ and $t\le n/(4k^2)$, using the same k. If each bottom has at most d exceptions in total, $d\ge1$, the number of bottoms is
$$\Omega(n^2/(dt^2\log^{10} n)).$$
E.g. $H\le n^3$, $r=\lfloor n^{1/8}\rfloor$, $t=\lceil 16r\log n\rceil$, $d=\lfloor n^{1/4}\rfloor$ give $\Omega(n^{3/2}/\log^{12} n)$ gates with no sparsity requirement on the actual normals.

Partition each block into disjoint t-tuples, discarding tails. Two distinct Boolean assignments on each tuple have identical vectors of common sums by counting. Encode one bit by choosing between them. Every original coordinate becomes a constant or a literal. Set the mask to keep one differing coordinate per tuple, zero elsewhere. Now the target has the old parities up to offsets, block length $\lfloor b/t\rfloor>2k$, while all common contributions are constant. Each exception supplies at most one wire. Apply §2. For parity bottoms use binary rows and $t=r+1$ by kernel dimension. Defer mask choices. Select one representative in each new left block hitting at most $W/\lfloor b/t\rfloor$ residual parity rows by averaging, W total exceptions. If this is below $\lfloor b/t\rfloor/2$, annihilate their right parts by elimination. Each right block retains a free position but pivot assignments may change block parity. To avoid this, choose the right input masks only after elimination. The parity rows' data coefficients are unchanged by mask fixing. Keep one differing coordinate only in a free tuple in each right block and zero all other masks. Keep a differing coordinate per selected left tuple. Set all remaining free right and unselected left variables to zero. The surviving IP contradicts §1. This gives $\Omega(n^2/(dt^2\log^8 n))$ for parity bottoms.

**EXACT OBSTRUCTION | Arbitrary parities.** Even allowing arbitrary independent affine projections on each word, $5n$ parity gates can forbid making every gate local while retaining k dimensions on each side. Choose their two data normals independently uniformly. For fixed k-spaces on either side, a gate is local with probability $2^{1-k}-2^{-2k}$. There are at most $2^{2kn}$ pairs by listing bases. The union bound is below one for $k\ge2$. Conversely $2(n-k)$ gates always allow such spaces by splitting into two lists of at most $n-k$ and killing one side in each by elimination. This is a linear-scale obstruction for the projection strategy only.

**EXACT OBSTRUCTION | Fixed k.** For the unmasked §2 family take every positive count cut on each block and each matched union. Alternating sums reconstruct each parity. Half the sum of separate parities minus half the union parity is the product. Test the sum of products at all k positive levels and alternate again at the top. This uses $4kb+k+1$ gates and $6kb^2$ bottom wires. **OPEN** Superlinear gates with unrestricted data normals.


## 5. EXACT OBSTRUCTION | Realizable hidden cycles

On uniform n-bit inputs let $M=\lceil n^{3+\delta}\rceil$, fixed $0<\delta<1$. A deterministic reader may expose positions adaptively, seeing initially and after every step all joint histograms of exposed votes with any three further votes and total weight modulo any one $j\le n$. For some absolute $c>0$, even $cM/n$ total exposures in arbitrarily many rounds admit two indistinguishable lists of M actual halfspaces, weight $O(n^2)$ and SYM gap at least $2^{-n}$. The constant below is very small.

**PROVED | Cycle.** At g vertices ($g\ge3$) take independent pairs of fair signs $s_i,t_i$. Put $h_i=s_it_i$, $U_i=s_i+t_i$, $V_i=s_i-t_i$. Given h all U and V are independent since at each vertex one is zero and one is uniform on $\{\pm2\}$. With fresh independent signs $z_i$ on cyclic edges let
$$T_i=1+2z_i+U_i+V_{i+1},\qquad S_i=[T_i>0].$$
The conditional success probability is $1/2$ when zero or two inputs besides $2z_i$ are active and $3/4$ when exactly one is active, by counting sign sums. Thus it is $5/8+h_i h_{i+1}/8$.

In general, conditionally independent edge outputs with probability laws $\mu_i+h_i h_{i+1}\nu_i$ have joint law
$$\bigotimes_i\mu_i+\bigotimes_i\nu_i.$$
Indeed a subset of cycle edges has even incidence everywhere only if empty or full. Thus every proper subset has independent reference law when $\nu_i$ have mass zero.

**PROVED | A flexible pair.** On one edge generate independent integer sums K,J of six fair bits each with weights
$$(1,1,2,8,10,11),\quad (1,1,3,4,4,6).$$
For K the counts below 10, at 10, at 11 are $(11,3,5)$, for J below 5, at 5, at 6 they are $(9,5,3)$ by multiplying $\prod(1+x^w)$. With a fresh fair bit r use two votes
$$[16(K-10-r)+T_i>0],\qquad [16(J-5-r)-T_i>0].$$
Both are halfspaces. Relative to independent baseline $[K\ge11],[J\ge6]$ with common mean $p=50/64$, when $S_i=1$ the first gains $3/64$ at $r=0$, the second loses $3/64$ at $r=1$. When $S_i=0$ the first loses $5/64$ at $r=1$, the second gains $5/64$ at $r=0$. Only one probability changes for each setting. Thus the joint 11 probability averaged over r is always $p^2$, while the first mean changes by $(8S_i-5)/128$ and the second oppositely. Conditional on h the pair has product baseline plus
$$h_i h_{i+1}(\mathbf1_{10}-\mathbf1_{01})/128$$
where the bold symbols are point masses. Copies of the two outputs with multiplicities a,b therefore contribute $(x^a-x^b)/128$ to the difference factor. This permits pairing previously independent groups after masks are known.

**PROVED | Lengths.** Set $q=64$, $K_0=2^{22}$, $R=2^{2K_0}$, $P=(K_0 R)!$. Use the list of integers $1\le d\le n$ with $d\le n/K_0$ or coprime to $R!$. Every $j\le n$ divides Pd for some listed d. Take $d=j/\gcd(j,P)$. If the gcd is below $K_0$, a prime at most R dividing d would multiply that gcd to a larger common divisor. The list length is at most $3n/K_0$ for large n. Indeed the coprime proportion in complete periods is $\prod_{p\le R}(1-1/p)$ over primes by inclusion-exclusion. Its reciprocal dominates the harmonic sum through R by expanding geometric series, hence is at least $K_0$ by dyadic grouping. The last period costs at most $R!$.

In each band provide separate groups indexed by
* left labels $1\le u\le2n$ divisible by q,
* right labels $1\le v\le n$ with residue below q modulo $q^2$.

A group of label i has Pi identical votes. There are at most $4n/q$ groups, hence at most $Pn^2$ votes per band. Use B bands, B the largest power of two at most $M/(Pn^2)$, and zero padding. A common uniform binary address chooses one band. Outside it votes vanish (subtract 2048 per mismatching bit, exceeding every possible positive score). Inside, use independent baseline bits of mean p per group, e.g. $[K\ge11]$, reusing input coordinates across bands.

Run the reader on this reference with at most $M/(16Pq^2 n)$ exposures. Some band has fewer than $n/(4q^2)$ touched groups by averaging. For each listed d, choose four disjoint pairs $u-v=d$ avoiding them and all previously chosen groups. Indeed each full $q^2$ interval of right labels starting at a multiple of $q^2$ supplies one v with $v\equiv-d\bmod q$, for at least $n/q^2-2$ candidates. They form a matching. Previously chosen endpoints cost at most $24n/K_0$, leaving room. Use these g pairs as one cycle in that band, unchanged elsewhere. At most $6(4n/q)+16g+\log B<n$ bits suffice, since $g\le12n/K_0$. Each edge needs twelve local bits, r, z and two vertex signs.

Conditional on the changed band being active, exposures outside it vanish, while exposures inside it lie in unchanged unpaired groups independent of the cycle. Fix all exposed and ($\le3$) probe outcomes; unchanged groups contribute their common restricted polynomials, while for each $j$ some assigned edge is unprobed, contributing $(x^{Pu}-x^{Pv})/128\equiv0\pmod{x^j-1}$. Other bands match identically, so readings agree inductively. Without probes the difference polynomial is $1/B$ times all difference factors and unchanged groups' probability polynomials in that band, nonzero by distinct paired labels. Accept a differing weight; counting cube points gives the gap.

**PROVED | Larger gap option.** For $g=4\lceil\sqrt n\rceil$ take $2g$ groups per band, each of D sites, D the next power of two at least $128 n^{3/2}\log n$. Choose B as above replacing $Pn^2$ by $2gD$. With fewer than Bg exposures one band has g untouched groups. Each group has an independent uniform binary address a below D and votes at sites u for $a>u$ or equality with a tie bit. Reference tie bits have independent mean p per group (use the sign of $2K-21$). Use $2048(a-u)$ plus the tie score and subtract $4096D$ per band mismatch.

Split $1,\ldots,n$ into $g/4$ lists of size at most $\lceil\sqrt n\rceil$, assigning four untouched groups per list. For each list choose a nonzero vector $\sigma_a\in\{-1,0,1\}$ with all residue sums zero for each listed modulus. Subset histograms use at most $\lceil\sqrt n\rceil n\log(D+1)<D$ bits of log cardinality, so subtract two colliding subsets. Use one flexible pair per untouched group in a g-cycle. At sites of positive or negative coefficient use respectively its first or second score for the tie. Zero sites retain independent reference ties.

Condition on addresses. Unless all ties switch the law is unchanged. Otherwise the difference factors after averaging addresses in unprobed groups are
$$(x-1)\sum_a\sigma_a x^a/(128D).$$
The same argument gives equality of readings and a nonzero gap at least $2^{-O(\sqrt n\log n)}$ since only $O(g\log n)$ bits are used, for $\Omega(M/(n^{3/2}\log n))$ exposures.

**PROVED | Matching scale for known support.** If a common allowed support of at most $2^{2n}$ vote strings is known, $O(M/n)$ exposures suffice for exact weight recovery in distribution. Sample $\lceil 100M/n\rceil$ positions with replacement. Each pair at distance at least $n^2/10$ survives with probability at most $\exp(-10n)$, so a separating sample exists by union and can be found by exhaustive search. Within each fiber weight span is below $n^2/10$. After shifting to its minimum, the histogram polynomial is unique from residues since any difference vanishes at all roots of unity of orders through n. There are at least $n^2/8$ distinct roots by reduced fractions in the triangle of $[n]^2$ (noncoprime fraction in the square at most $\sum_{i\ge2}i^{-2}\le1/4+1/2$). **OPEN** Unknown support at the full $\sqrt n$ rounds of $M/n$ each.

## 6. PROVED | Counting with multiscale residuals

Here is a polynomial-time regime allowing residuals crossing every balanced split. Supply polynomially many rational halfspaces, common forms, and residual decompositions of polynomial bit length under SYM or a threshold with polynomially bounded integer weights; common forms have bounded count and polynomially bounded integer coefficients. Supply a bit order. Guessing final common totals as fixed offsets, at each cut test liveness over the full remaining Boolean suffix cube uniformly across guesses/cuts; assume polynomially many live index sets per cut and polynomially many joint live prefix-sum tuples per set.

Enumerate common totals in their polynomial boxes. Process bits in order, keeping multiplicities by current common totals, total of already decided positive votes (weighted if needed), and live indices with their exact partial residual sums. Initialize at the empty prefix. On each bit extend both ways, deciding newly forced votes by suffix extrema (sum negative or positive coefficients, including the guessed offset once). Forced votes remain forced. Merge identical records by adding counts. At the end keep only guesses matching actual totals and apply the top. This counts each input exactly once. These hypotheses give polynomially many records. Sorting suffices, with polynomial bit lengths by common denominator products and counts at most $2^n$.

For example use arbitrarily many signed lexicographic comparisons in the same order with positive positional magnitudes each exceeding the whole later absolute sum, comparing to fixed words, plus sparse tests with at most a constant number crossing any cut and polynomially bounded integer coefficients. A lexicographic vote stays live only along the corresponding word prefix. Without offsets on these votes, possible nonempty lexicographic live sets number at most the number of words and each determines the prefix. Sparse crossing tests add polynomially many possibilities even for empty lexicographic sets. This permits common offsets on sparse tests. For even n take lexicographic normals $((3i)^{n-j})_{j=1}^n$ for $i=1,\ldots,n$. Even on the consecutive split, decomposing these given rows as in 94W §5 forces common rank $\ge n/2$. At least half use the same residual side. On the other half the square minor is invertible by factoring row powers and univariate root counting.

**OPEN** Unrestricted counting, general top weights in this polynomial regime and improvements of the unrestricted frontiers.
