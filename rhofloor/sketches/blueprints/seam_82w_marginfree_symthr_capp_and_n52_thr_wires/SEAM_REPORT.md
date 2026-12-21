# Seam 82W · Batch counts, zero prefixes and damped evolution

Logs binary except ln; results unconditional under stated hypotheses. Thresholds accept ties (encoded as bias plus $\le1$ rational weight/input; small $n$ evaluated directly). $n$ counts bits; $b$ bounds rational entry length.

## 1. Count only the gates touching a batch

**Theorem.** For fixed rational $0<\alpha<1$, any two SYM of rational threshold circuits of total wires $\le n^{3-\alpha}$, or total bottom count $\le n^{2-\alpha}$, admit deterministic Pair-CAPP to additive $2^{-k}$ in
$$2^{n-k}\operatorname{poly}(n,b),\qquad k=\lfloor n^{\alpha/16}\rfloor.$$
Estimate the mean of any Boolean function of the two outputs on fair independent bits, including disagreement or a single MAJ. Count repeated head inputs as separate copies with all incident wires.

Choose the $p=k\lceil\log(2n)\rceil^4$ least incident variables. At most $M=\lceil p n^{2-\alpha}\rceil$ gates touch them by averaging. For each outside assignment compute unaffected counts directly. Precompute batch answers for every pair of shifts of the SYM tables (extend by zero). Select by unaffected counts after summation. Split outside bits into nearly equal halves indexing a matrix.

A bottom gate at fixed batch value is a comparison $[a(x)\ge b(y)]$ on rows and columns. Divide sorted indexed rows into at most $2^h$ equal consecutive buckets, using singletons if fewer rows, $h=3k+\lceil\log(8M)\rceil$. Replace each value by its bucket minimum. Per column at most one bucket errs, with no error for singletons. Rank over $\mathbb F_2$ is $\le 2^h$ by row indicators. The exceptional fraction by union bound is $\le 2^{-3k}/8$, independent of the shifts. Sorting and constructing factors costs $2^{\lceil n/2\rceil+O(h)}\operatorname{poly}(n,b)$ per batch value.

**Recovering a count.** On any fixed binary vector of length $s\le M$ we give polynomials over $\mathbb F_2$ for all count indicators simultaneously, of degree $O(h\sqrt M)$, with error probability at most $2^{-2k-3}$ for the whole answer. At length $s\le(16h)^2$ use the exact multilinear table (sum the appropriate point indicators). Otherwise include each position with a fair $2h$-wise independent bit, independently seeded at each recursion level. Recurse on the selected positions, aborting with zeros if more than $3s/4$ are selected. For either the whole length or its ones, twice the selected count minus the true count is a sum of at most $s$ such signs. Its $2h$-th moment is at most $(2h)^{2h}s^h$ since surviving index tuples pair up. Hence magnitude $>8h\sqrt s$ has probability $\le 16^{-h}$. Off these exceptions the recursion proceeds and twice the recursive answer locates the true count within $8h\sqrt s$.

Resolve the count modulo the least power of two $B>16h\sqrt s$. Its bit at $2^j<B$ is the elementary symmetric polynomial of order $2^j$, by extracting coefficients in $(1+z)^w=\prod_{j:w_j=1}(1+z^{2^j})$ for Hamming weight $w$. Multiply bit tests for each residue at total degree $<B$. To output indicator $w=a$, multiply the corresponding residue test by the sum of recursive indicators at $u$ with $|2u-a|\le8h\sqrt s$. Degrees add along a geometrically shrinking sequence, proving the bound. Union over $O(\log M)$ levels gives the stated error for large $n$. For seeds, greedily choose $M$ binary vectors of dimension $O(h\log(2M))$, avoiding all sums of fewer than $2h$ predecessors (fewer than $(2M)^{2h}$ choices). Dotting with one uniform vector gives the bits by linear independence. Enumerate all seeds in $2^{O(h\log^2(2M))}$ time including construction up to polynomial factors.

Sum products of indicators for accepting pairs, degree $d=O(h\sqrt M)$. Average absolute error over seeds and inputs is $\le2^{-k}$ even for the selected shifts, by simultaneous correctness and the comparison bound per batch slice. Idempotence leaves $(2M+1)^{O(d)}$ gate monomials by ordinary polynomial multiplication and elementary symmetric updates. Substituting comparison factors yields $(2M2^h)^{O(d)}$ binary row-column products.

## 2. Recover integers and sum batches

For integer sum $u$ of those products recover parity modulo $2^{p+1}$ by
$$\sum_{j=1}^{p+1}(-2)^{j-1}\binom uj,$$
expanding $(1-2)^u$. Use all $j$-subsets of terms, still products of local factors. Concatenate for all $2^p$ batch values. The accepting count fits this ring, and is a matrix product with inner dimension $R$ where
$$\log R=O(p d(h+\log(2M))+p)=o(n)$$
since $7\alpha/32<\alpha/2$. Building factors takes $2^{n/2+o(n)}\operatorname{poly}(b)$ bit time. Apply the next lemma at $L=n-p$ per seed and shift pair and average exactly. Seeds cost $2^{o(p)}$, proving the theorem.

**Rectangular product lemma.** Matrices with outer dimensions $2^{\lfloor L/2\rfloor},2^{\lceil L/2\rceil}$ and inner dimension $2^{o(L)}$ multiply in $2^L\operatorname{poly}(L)$ operations over this ring. 
Use $q=64$, inputs indexed $0,\dots,q$, outputs additionally $*$. Use $q+2$ products of linear forms ($S_x=\sum_{i=1}^q x_i$ etc.)
$$
t\sum_{i=1}^q(x_0+t x_i)(y_0+t y_i)(z_0+t z_i)
-(x_0+t^2 S_x)(y_0+t^2 S_y)(z_0+t^2 S_z)
+(1-qt)x_0y_0(z_0+t^3z_*).
$$
By expansion all orders below three vanish, and order three is
$$T=x_0y_0z_*+\sum_i(x_i y_i z_0+x_i y_0 z_i+x_0 y_i z_i).$$
Use the coefficient of $t^{3r}$ in the $r$-fold tensor product (independent coordinate indices), obtaining $T^{\otimes r}$. It computes all output coefficients in $\operatorname{poly}(r)(q+2)^r$ operations. Transform input arrays one coordinate at a time by the maps to product labels, multiply corresponding entries, then apply the output maps likewise. Each intermediate array has at most $(q+2)^r$ entries of degree $O(r)$, and each line transformation has constant size.

Take $r$ the least multiple of 66 with $66^r\ge2^L$, $a=r/66$. Keep input supports (positions with nonzero index) of size $r/2$. Choose one ordered pair of supports per pattern of $a$ common positions and $a$ jointly absent positions, splitting the rest equally. Demand that no cross pair has intersection size $a$. This is possible greedily. If
$$J=\binom ra\binom{r-a}a,$$
then each previously chosen support rules out at most $\binom{r/2}a^2$ candidate splits by intersection counting, whereas there are $\binom{r-2a}{r/2-a}$ splits. Indeed $2J\binom{r/2}a^2\le 2(66e)^{4a}<2^{r-2a}/(r+1)$ eventually by $(1+u)^r\le e^{ur}$ at $u=a/r$ and the central binomial bound by averaging. Exhaustive greedy construction takes at most $\operatorname{poly}(r)2^{3r}$ operations.

Zero other input blocks and read only the chosen patterns of output zeros and stars. At common positions the indices contract, at absent ones the output is a star, and elsewhere a single input index passes to the output. Hence this gives $J$ independent products of dimensions $D\times q^a$ by $q^a\times D$, $D=q^{r/2-a}$. Further $JD^2\ge66^r/(r+1)^2$ since the multinomial term for counts $(a,a,r-2a)$ with weights $(1,1,q)$ is maximal (moving a unit from above these counts to below them increases the term by the factorial ratio). Both outer dimensions exceed $D$ eventually, since $2\log D=(64/66)6r<L$ by a linear gap. Tile the output with padded squares of side $D$ and pad the inner dimension to $q^a$. Polynomially many groups of $J$ tiles suffice. This proves the lemma over the ring without division.

## 3. A real-weight wire lower bound by random restriction

**Explicit P function, exact computation.** Let $u=2^t$. Give a table of $u$ bits, and $t$ disjoint blocks each of $b=\lceil u/t\rceil$ fresh bits. Output the entry indexed by their block parities. Every THR of THR computing this needs
$$\Omega(u^{5/2}/t^3)\ \text{wires},\qquad \Omega(u^{3/2}/t^3)\ \text{bottom gates}.$$
Weights are arbitrary real, even at the top. This includes MAJ. Padding with ignored bits gives the same orders for every input length using the largest fitting power of two.

On $t$ bits all thresholds have at most $2^{O(t^2)}$ distinct tables. Indeed on $u$ points in $d$ features including bias, at most $(2u)^{O(d)}$ threshold sign patterns occur. Perturb bias for strict signs, scale each signed constraint to $\ge1$, and keep an independent set of feature columns spanning the old columns. Until tight rows span, move in a direction annihilating them with sign chosen to decrease some slack constraint (full column rank), stopping at the first new equality. The resulting coefficients are determined by at most $d$ selected rows and signs. This proves both counts.

Fix a table outside all thresholds of $\le L=\lfloor c u/t^2\rfloor$ arbitrary thresholds and all monomials of degrees $\le h=\lfloor t/16\rfloor$ together. Such a table exists for small constant $c$ and large $t$ since there are $\le(16e)^{t/16}$ monomials by binomial expansion at $1/16$ with the exponential bound, hence the log count including bottom choices is $\le O(Lt^2)+o(u)<u$. Existence suffices since the table is an input. The class is closed under complementing any input coordinates by multilinear expansion.

After fixing table bits accordingly, independently leave one uniformly chosen bit per block live and give all others independent fair values. Every outcome computes a complemented-coordinate version of the chosen table. Thus more than $L$ gates must be nonconstant and touch more than $h$ live positions. Otherwise expand all other gates as sums of point indicators on their live inputs.

For a gate on $f$ distinct block bits (merge duplicate edges), complement coordinates to make it monotone. Nonconstancy equals the difference between evaluations at all-one and all-zero live settings. Averaged over the live choices these two input laws have likelihood ratios $\prod_j(1\pm S_j/b)$ against uniform, where $S_j$ sums all $b$ input signs in block $j$ after complementation. Indeed one chosen index is forced. Each ratio has variance $(1+1/b)^t-1=O(t/b)$, so by Cauchy the probability is $O(t/\sqrt u)$, giving the gate bound. If $f\le c_0u$ for a sufficiently small absolute $c_0$, the probability of touching $h+1$ live bits is at most
$$(f/b)^{h+1}/(h+1)!\le(16e c_0)^{h+1}\le u^{-3}$$
by summing products of block hit probabilities (the factorial bound follows by integrating ln). Otherwise charge $O(t/u^{3/2})$ per wire. Summing expectations proves the wire bound. Dense majority attains this survival order. The fixed sign sum has $\Theta(t)$ central values straddled by the live range, each of mass $\Theta(1/\sqrt u)$ since within two standard deviations the mass totals at least $3/4$ and consecutive binomial ratios are $1+O(1/\sqrt u)$.

This wire bound for IP or SYM and §1 counting for arbitrary threshold heads remain **open here**.

## 4. Distributional sparsity for zero prefixes

**Lemma.** On a finite product of row and column laws take $l$ real matrices of rank $\le r$, factored into row and column vectors of dimension $r$. A hit means nonzero. Given $t,H\ge1$, $0<\gamma<1/2$, a deterministic protocol keeps an ordered sublist of length $\le H\lceil\log(2l)\rceil$ containing the first hit if any, except with probability
$$\lceil\log(2l)\rceil(2\gamma+lr/((t+1)H)).$$
Cost is $O((t\log(2t/\gamma)+H\log(2l))\log(2l))$ bits.

Test the left half. For each row let $Y$ be columns with no left hit. Signal failure if its probability is below $\gamma$. Otherwise send indices of the first $t$ samples in $Y$ among $\lceil4t/\gamma^2\rceil$ shared independent column draws. Signal failure if insufficient (probability $\le\gamma$ by Chebyshev since the count has variance at most its mean $\ge4t/\gamma$). Given enough, these are independent conditional samples. For each left matrix take the span of its sampled column vectors. A fresh draw on $Y$ escapes with probability at most $r/(t+1)$ on average since at most $r$ among $t+1$ exchangeable vectors are indispensable. The column player reports which spans the actual column escapes or signals failure if more than $H$. Every row sending those indices annihilates the spans. Thus only reported positions could hit. By Markov, failure on a zero half has joint mass $\le2\gamma+lr/((t+1)H)$, so fix draws attaining this.

On success keep reported indices and continue on the right. On failure continue only on the left, safe if it contains a hit. Keep the final singleton. Every transcript restricts to a rectangle (each message restricts one side), preserving independence and rank bounds. Repeat with conditional laws, ignoring null parts. Union along the path proves the lemma.

## 5. Near-linear mass for separated low-rank digits

**Proved subclass.** Use $n$ bits per side. Take integer digits $D_i$ in $[-m,m]$, $l=O(n)$, and sign of their positional sum in descending radix $B$, a power of two $>m+1$. Thus the first nonzero digit decides, including default plus for all zeros. Let $r$ bound real digit ranks. For sums of $m$ signed comparisons consider $r\le m\,\mathrm{polylog}(n)$. This includes arbitrary overlaps of ANDs $x_a y_b$, signed copies, and thresholds having polylogarithmically many partial sums on one side. In the dyadic model use $l\log B=O(n)$, placing one digit per block. For $m=o(n/\log n)$ and $r\le n/\log^{10} n$ this gives **$2^{o(n)}$ approximate rank under any row-column product law**, hence $o(1)$ uniform correlation with IP. In particular $m=o(n/\log^{10+c} n)$ suffices for $r=O(m\log^c n)$ with fixed $c\ge0$. Rank error here is expected squared error.

**Iteration.** For current length $s>\log^2 n$ use $t=\lceil n/\log^4 n\rceil$, $\gamma=1/\log^4 n$, $H=\lceil s/\log^3 n\rceil$ in §4. Length at least halves eventually. Each round costs $O((t+H)\log^2 n)$ and fails with probability $O(1/\log^2 n)$ since $r/t\le1/\log^6 n$. Even $O(\log n)$ rounds cost $o(n)$ by summing geometrically in $s$. For $s\le\log^2 n$ scan the remaining list, testing each singleton by §4's span test with cap **zero**. Requiring no escape gives failure on zero of probability $\le2\gamma+r/(t+1)$ by the same proof. On success skip this zero. On failure use that digit, with default plus on exhaustion. The scan costs $O(t\log^3 n)=o(n)$. Conditional errors sum to $o(1)$ throughout.

Each terminal sign is an exact polynomial of degree $\le2m$ on that digit by interpolation on the integer grid (products of linear factors at the other nodes, normalized at the chosen node). Its rank is at most $(2+r)^{2m+1}$ by expanding into products of local factors. Sum over $2^{o(n)}$ rectangles, multiplying by their rank-one indicators. This gives bounded values everywhere and squared error $o(1)$. IP has orthogonal columns of squared length $2^n$ by cancellation. Projecting to $R$ dimensions captures fraction $R/2^n$ of its energy, so Cauchy proves the correlation claim.

**Barrier for an unsparsified scalar test.** For unrestricted digit vectors even with disjoint AND inputs, a uniform $1/8$-approximant of the all-zero test **in the single statistic** $\sum D_i^2$ needs degree $\Omega(m\sqrt l)$ when $l\ge12\log(2m)$. All integers up to $\lfloor l/2\rfloor m^2$ occur by using copies of $m^2$ and expanding the remainder in base four using at most $3\lceil\log m\rceil$ squares. Write $a=\lfloor m\sqrt{\lfloor l/2\rfloor}/4\rfloor$. A polynomial of degree $\le a$ is determined at zero by its values on $1,16,16\cdot2^2,\ldots,16a^2$. The absolute interpolation weights sum to less than three since the first is at most $\exp(\sum_{i=1}^a1/(16i^2-1))\le e^{2/15}$, the others at most $2/(16i^2-1)$ since $\prod_{j\ne i}j^2/|j^2-i^2|=2(a!)^2/((a-i)!(a+i)!)$. This contradicts value at least $7/8$.

**Open in general.** The scalar argument allows larger inputs. For $D=[x\ge y]-[x>y]$ on uniform $n$-bit integers the column vectors are independent (identity matrix). Even given $D=0$, the singleton test escapes with probability at least $1-t/(2^n-1)$ for $t$ samples. Overlapping digits can cancel indefinitely ($1,-2$ on successive descending bits, repeated). The unrestricted improvement over $o(\sqrt n)$ and an exponential final-sign example near that mass remain open.

## 6. TRY 81F.pureread2 to 82W.thrread2 · PORT

**Both rank and deterministic counting**, using a first moment via damping. Throughout this section $n$ counts all independent bits of biases $p_i$ (omit deterministic bits; evaluate directly if none remain). Use De Morgan trees with negations pushed to leaves and binary AND/OR. Size $S$ counts literal occurrences. All child size fractions are in $[\lambda,1-\lambda]$ for fixed $\lambda>0$. Write
$$v(x)=x(1-x),\quad W_f(x)=\sum_i\Pr[X_i\ne x_i]|f(x)-f(x^{\oplus i})|,\quad I(f)=EW_f/2.$$
For bit outputs $E[W_f[f=e]]=I(f)$ for either output by conditioning on the other coordinates. Put $\varphi=(1+\sqrt5)/2$, $\beta=1-\log\varphi$, $\eta=\varphi/\sqrt5$, $q=1/(1-\beta)$, $a=q\eta,b=q(1-\eta),s=a-b$. Then $1/2<\eta<3/4$, $s/b=\varphi$.

### Influence bounds used

For an AND of children on disjoint live variables with means $x,y$ and $0<xy<1$, put
$(U,V)=(yv(x)^\eta,xv(y)^\eta)/v(xy)^\eta$. We have $U^q+V^q\le1$. Indeed divide
$y^b(1-x)^a+x^b(1-y)^a\le(1-xy)^a$
by its right side. Setting $u=(1-x)/(1-xy),w=(1-y)/(1-xy)$ reduces it to
$F=u^s(1-w)^b+w^s(1-u)^b\le1$.
On the square boundary this holds. At interior stationary points multiplying derivative equations gives odds product $\varphi^2$. Parametrize the odds as $\varphi e^{\pm t}$, $t\ge0$ by symmetry. On that curve the positive-to-negative derivative-term ratios for the two partials are reciprocal, so the derivative along it has sign of the first log ratio
$$(2s-1)t-(s-b)\ln((1+\varphi e^t)/(1+\varphi e^{-t})).$$
After division by positive $t$ this increases strictly, since the logarithm vanishes at zero with derivative $u+w$ decreasing by $(u-w)(1-u-w)<0$. Hence no positive $t$ maximizes. At zero $F=2\varphi^{-q}=1$.

Let $H$ bound height, $r$ bound along any occurrence the number of ancestors splitting that variable between children. For constants $C,D$ depending only on balance,
$$EW_f^j\le(j!)^D B^j v(Ef)^\eta,\quad B=C^{r+1}(H+1)^r S^\beta,\qquad j\ge1. \tag{1}$$
Fixed leaves retain slots. At gates on disjoint live variables a common coefficient before $S^\beta$ propagates. For AND, $W_{AB}=BW_A+AW_B$ (here letters denote bits). Pure terms normalized cost $Ut^{j\beta}+V(1-t)^{j\beta}$ for size fraction $t$, at most one by Hölder, and at most $(t^2+(1-t)^2)^\beta$ for $j\ge2$, leaving fixed slack. Mixed costs at most $\sum_{i=1}^{j-1}\binom ji^{1-D}\le j^{2-D}$ by dropping indicators and $v(x)v(y)\le v(xy)$, absorbed for large $D$. Deterministic outputs contribute zero. Complement for OR. Literals have moments $\le2v(p_i)$, proving read once.

Group variables by first separating depth, singletons separately. Fix all outside one group. At the separating nodes both children have parameter at most $r-1$. By induction and triangle inequality (a changed parent has a changed child), the parent has
$\|W\|_{4j}\le M=2 C^r(H+1)^{r-1} S_{\rm parent}^\beta ((4j)!)^{D/(4j)}$.
At rarer output probability $p$ the directed identity gives $EW\le2M p^{1-1/(4j)}$. Interpolate moments one and $4j$ with powers $3j/(4j-1),(j-1)/(4j-1)$ to get $EW^j\le2M^j p^{3/4}$. Since $p\le2v$ and $(4j)!\le4^{4j}(j!)^4$ by multinomial expansion, the parent satisfies (1) with coefficient $8\cdot4^D C^r(H+1)^{r-1}$. These parents are independent for the group. Propagate upward, average by concavity of $v^\eta$, then sum group norms by triangle inequality, choosing $C\ge8\cdot4^D$. This proves (1). If each separating split sends at most a fixed fraction $1-\xi<1$ of current copies to either child, then $r=O(\log k)$ for read $k$, so even $k=\Theta(\log S)$ gives $B=S^\beta 2^{O((\log\log(4S))^2)}$.

**Read two.** Take a skeleton with read-once blocks of sizes $[B_0,LB_0]$. Orient skeleton gates as AND by complementing at OR. Require child means in $[1/2,1-c]$ and actual parent mean in $[c,1-c]$. At each block $A$ require $\sigma_A^2=\mathrm{Var}(E[A\mid E_A])\le(1-\epsilon_0)v(EA)$ where $E_A$ are variables shared with the exterior. All $L,c,\epsilon_0$ fixed positive. Then $I(f)=O(S^\beta)$.

Indeed define $\sigma$ likewise at every node. At siblings the external sets are $U,Z$ and $V,Z$ with disjoint groups, and $Z$ disappears at their parent by read two. Given these groups the child means $a(U,Z),b(V,Z)$ multiply by conditional independence. Let their $Z$-averages be $a_0,b_0$ with variances $t_A^2,t_B^2$. Write $r_A^2=\sigma_A^2-t_A^2$ and likewise for $B$. The parent conditional mean is $a_0 b_0+C$ where $C=E_Z[(a-a_0)(b-b_0)]$, $E C^2\le r_A^2 r_B^2=R^2$ by Cauchy and independence. Put $d=EC=z-xy$ for actual mean $z$ and child means $x,y$. Define
$$F^2=(x^2+t_A^2)(y^2+t_B^2)-x^2y^2,$$
$G^2$ likewise with $\sigma$ replacing $t$, and $w=G^2/v(xy)\le1$. Then $\sigma_{AB}\le F+\sqrt{R^2-d^2}$ and
$$G^2-F^2\ge2R\sqrt{F^2+x^2y^2}+R^2\ge2F\sqrt{R^2-d^2}+w|1-2xy||d|+R^2$$
by AM-GM, Cauchy and $|1-2xy|\le2xy$. Squaring the first bound gives $\sigma_{AB}^2\le w v(z)$ by $v(z)=v(xy)+(1-2xy)d-d^2$. For child variance ratios $\sigma^2/v\le u\le1-\epsilon_0$, expansion gives $w\le u-u(1-u)v(x)v(y)/v(xy)\le(1-\epsilon_0 c^2)u$. Thus $\sigma$ decays as $\theta^h$, $\theta=\sqrt{1-\epsilon_0c^2}$, $h$ minimum distance to a block.

At AND, charge pivotal flips on output one to either child. Conditioning on the first child's variables gives the second's mean given $Z$, of deviation norm at most $\sigma_B$. Hence
$$I(AB)\le yI(A)+xI(B)+\sigma_B\|W_A\|_2+\sigma_A\|W_B\|_2.$$
The norms cost $O((1+H')S^\beta)$ by (1) with $r=1$, using only skeleton height $H'$ in the group count because all pairs cross blocks. Since $|z-xy|\le\sigma_A\sigma_B$, the ratio $v(xy)^\eta/v(z)^\eta$ differs from one by $O(\sigma_A\sigma_B)$ by bounded biases. For $J=I/(S^\beta v(Ef)^\eta)$, Hölder and the binary inequality now give
$$1+J_{\rm parent}\le(1+\max J_{\rm child})(1+O((1+H')\theta^{h-1})).$$
Blocks have bounded $J$ by read once. With $P=S_{\rm parent}/B_0$, size balance gives $H'\le\ln P/(-\ln(1-\lambda))$, $h\ge\ln(P/L)/\ln(1/\lambda)$. The errors are summable down any path since $P$ decreases geometrically, with boundedly many nodes per dyadic range and error $O((1+\ln P)P^{-\Omega(1)})$. This proves pure power. Internal block repeats also work if (1) holds with $B=O(S^\beta)$ per block after every fixing of external variables. For the norm estimate add a group for block-private variables, giving independent conditioned blocks. Cross-block singletons and split groups are read once inside each block. The same grouping at a block bounds its $J$.

### Transfer

Use $0<\delta,\zeta<1$. For $N$ such bottom bits $h_i$ of size at most $S$ write $Z=(w_0+\sum w_i h_i)/(2W)$, $W=\sum|w_i|>0$, $|w_0|\le W$ (else trivial). Put $J=1+\sum|w_i| I(h_i)/W$, so $EW_Z\le J$. In the orthogonal basis of products of centered bits, independent refresh with probability $u$ acts by $(1-u)^j$ in degree $j$. Sequential refreshing gives $E|Z(X)-Z(Y)|\le uJ$. For $F=\mathrm{sgn}(Z)$, $u=1/(d+1)$, squared mass above degree $d$ is at most
$$E[F(X)(F(X)-F(Y))]/(1-e^{-1})\le4(\Pr(|Z|\le\delta/2)+2uJ/\delta)$$
by Markov. Thus $d=\lceil16J/(\delta\zeta)\rceil$ suffices for squared error $\zeta$ if small-ball mass is $\le\zeta/32$. Rank across every split is at most $V_d=\sum_{j\le d}\binom nj$ by factoring monomials.

**Counting, rational inputs.** For accuracy $0<\varepsilon<1$ set $e_0=\varepsilon/64$, $r=\lceil\log(128/\varepsilon)\rceil$, $k$ least odd $\ge64/\delta$, $K=2r(k-1)+1$. Define $T_0=1,T_1=x,T_{j+1}=2xT_j-T_{j-1}$, so $T_j(\cos u)=\cos(ju)$. Normalize the integral from zero to $x$ of $(T_k(v)/v)^{2r}$ to value one at one, calling it $L(x)$. It is monotone odd, and $1-L(x)\le 2/(kx)^{2r-1}$ on $(0,1]$ since the denominator is at least $k^{2r-1}/(2\sqrt r)$ by $v=\sin t$, $0\le t\le1/(k\sqrt{2r})$, using $|\sin kt|/\sin t\ge k(1-1/(12r))$, $\cos t\ge35/36$ and Bernoulli. Integrate $v^{-2r}$ above $x$. For $G=(Z\pm\delta/4)/2$ estimate $E L(\sin G)$ within $e_0$, obtaining $u_\pm$. Return $[u_--2e_0,u_++2e_0]$. It contains $EF$, radius $\le4e_0+\Pr(|Z|\le\delta/2)$ since on the adverse side of each one-sided test and for both away from the small ball, $|\sin G|\ge\delta/16$ by $|\sin G|\ge |G|/2$. Expansion gives rational complex harmonics through $K$ of coefficients $\le1/|t|$ for $t\ne0$ by parts (periodic variation four).

Let $T$ denote refresh at rational $u$, $P$ project through degree $d$, and
$$R(x)=\sum_i |w_i| E[|h_i(x)-h_i(Y)|\mid x]/(4W).$$
Then $ER\le uJ$, $0\le R\le1$, $|[T,G]f|\le R$ for $|f|\le1$. Approximate the positive harmonic mean at time $t$ by the mean of the evolution from one with generator $A=P(\mathrm iG-R)P$, using conjugation for negatives. For $v=PT\exp(\mathrm itG)$, the residual $v'-Av$ is a projection of a function bounded by $2R$ plus norm error $\le2\exp(-ud)$ by commuting refresh and discarding the tail of $T$ before multiplication. Both norms are at most one by orthogonality or $\mathrm{Re}\langle f,Af\rangle=-E R|Pf|^2$. For their difference $z$,
$$(\|z\|_2^2)'\le E R(-2|z|^2+4|z|)+8\exp(-ud)\le2uJ+8\exp(-ud).$$
Means survive projection and refresh. Use $J'\in[J,3J]$, $u=e_0^2/(4096KJ')$, $d=\lceil\lceil\log(4096K/e_0^2)\rceil/u\rceil$. Summing mean errors with harmonic weights costs $<e_0/2$ by $\sum_{t=1}^K t^{-1/2}\le2\sqrt K$.


**Implementation.** Construct rational $[0,1]$ polynomial approximants to each formula with uniform error $\tau=e_0/(1024Kn)$ and degree $l=O(\sqrt S\log(2/\tau))$. Make literal edges open on truth, AND series, OR parallel, starting with unit resistance and scaling child resistances at series by leaf fractions. True inputs have an open path of resistance $\le1$, false ones a closed cut of conductance $\le S$ since series adds paths and uses one false cut divided in conductance by its fraction, parallel uses one path and adds cuts.

Add an always-open unit edge between terminals with unit vector $v$. In the resistance inner product project by $\Pi$ onto open edges and $\Lambda$ onto zero-divergence flows. Take $U=(2\Pi-I)(2\Lambda-I)$ and squared norm of $m^{-1}\sum_{j<m}U^j v$, $m=\lceil16\sqrt{S+1}\rceil$. It is at most one by isometry. A true path closes a fixed circulation pairing to one with $v$ of norm $\le\sqrt2$, giving value $\ge1/2$. On false inputs the oriented cut vector divided by resistances, positive on the external edge, satisfies $\Pi w=v,\Lambda w=0$ by conservation, $\|w\|^2\le S+1$. Thus $(I-U)w=2v$ and telescoping gives value $\le1/256$. Amplify by the probability of at least $a/4$ successes in $a$ trials at this value. False acceptance $\le2^a256^{-a/4}$, true rejection $\le(2^{1/4}3/4)^a$ by Markov on two to minus successes. Take $a=O(\log(2/\tau))$. Only $\Pi$ varies, affinely.

Use approximants throughout, replacing bit disagreements by $x+y-2xy$, changing each by $\le2\tau$. Compute $J'$ by adding one to the resulting estimate of $J$ (error before addition $\le n\tau$). The generator changes by $\le2\tau$ in operator norm and remains dissipative, costing $\le2t\tau$ by integrating the derivative of the product of evolutions at complementary times. Taylor through $O(K+\log(1/\tau))$ terms adds $\le\tau$ per harmonic, by norm $\le2$ and $j!\ge(j/e)^j$. These errors fit the remaining allowance.

Multiply using $(x-p)^2=(1-2p)(x-p)+v(p)$, drop degrees for projection, apply refresh diagonally and read means at the constant. This takes bit time polynomial in input length, $K,V_{d+2l+2}$. Projection matrices in the network use rational linear solves in polynomial bits by clearing denominators and bounding minors by factorial times maximum entry to matrix order. Clear common denominators of inputs and fixed matrices. Products per expanded term including centered reductions, Taylor factorials, integral denominators and refresh powers have polynomial length with polynomial log term counts by the displayed constructions.

**Gains.** Write $B=S^\beta$ for the read-two class and use (1)'s $B$ for balanced growing reads. By $V_d\le(en/d)^d$ for $1\le d\le n$ by binomial expansion, sufficient for subexponential rank is $B=o(n\delta\zeta)$, for counting with subexponential input and small-ball mass $\le\varepsilon/8$ it is
$$KB\log(2K/\varepsilon)/\varepsilon^2+\sqrt S\log(2Kn/\varepsilon)=o(n).$$
For $B=o(T)$, this replaces $S=o(T^{1/\beta}/\log^{(1-\beta)/\beta}T)$ by $S=o(T^{1/\beta})$, cutting margin scale by $\log^{1-\beta}S$. Separate degree and $S\le kn$ remain; balanced log-read allows $o(T^{1/\beta}2^{-C_1(\log\log(4T))^2})$ (large $C_1$). Damping costs $\varepsilon^{-2}$.

For two heads under the same promises, approximate disagreement via $(1-F_1F_2)/2$ using $H_i=L(\sin(Z_i/2))$ (smoothing costs $\le2e_0+4\varepsilon/8$). Keep each single-head degree-$d_i$ vector $g_i$ (same $e_0$, $\rho=e_0^2/(4096K)$): line 136 gives $\|PTf_t-e^{tA}1\|_2\le\sqrt{10t\rho}$, $\|f_t-Tf_t\|_2^2\le t\rho$, $\|(I-P)Tf_t\|_2\le\rho$, so $\|g_i-H_i\|_2<e_0$ and $|E[g_1g_2]-E[H_1H_2]|\le2e_0+e_0^2$. Compute $E[g_1g_2]$ by matching centered monomials (weight $\prod_{j\in A}v(p_j)$), keeping line 149's budget.

**Obstruction.** Parity on $k$ fair bits ($k$ a power of two) by recursive XOR $(A\land\neg B)\lor(\neg A\land B)$ has $k^2$ leaves, read $k$, separating splits halving copies. OR with a balanced OR of $k^2$ private literals of common bias tuned to give private OR probability $2p-1$, $p=1/\varphi$. The block has mean $p$ and influence $\ge k(2-2p)/4$. Use $M$ independent copies in perfect NAND levels. Mean persists and influence multiplies by $2p=2^\beta$ per level by independence. For powers of two $M$ with $k\asymp\log M$, this gives $\Omega(S^\beta k^{1-2\beta})$. The single gate score $Z=(h-1/2)/2$ has constant gap and inherits this resampling obstruction. It refutes pure-power influence at balanced logarithmic read, without implying rank or counting hardness. Rational biases arbitrarily close preserve the lower bound by continuity.

