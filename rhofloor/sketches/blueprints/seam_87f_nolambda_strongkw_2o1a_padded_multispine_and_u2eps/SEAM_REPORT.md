# Seam 87F · Common transcripts, residual budgets and repeated reads

All logs are binary except ln. Count occurrences in trees. Restrictions to flats are over the binary field and use nonempty affine spaces. Iterating two-point convexity gives Jensen. Applying this to $-\ln$ gives weighted AM-GM, hence Hölder by applying weighted AM-GM pointwise to powers normalized to have mean one and averaging. This includes Cauchy. The triangle inequality for $L_p$ follows by pairing each summand with the $(p-1)$st power of the absolute sum and applying Hölder. Probability bounds by expectations use $[Z\ge a]\le Z/a$ for $Z\ge0,a>0$.

## 1 · One transcript for a whole outer rectangle

Let $g$ test equality of two length-$n$ binary arrays after a cyclic shift specified by $\log n$ further bits, $n$ a large power of two. Alice has $m$ such blocks with odd parity of their answers (her profile), Bob even. In a deterministic binary protocol each node queries one party. A strong leaf names a block differing in answer and a differing input bit there. A frontier partitions the leaves into subtrees each committed to one block. We count leaves including repeated labels.

Before commitment allow profile questions and binary polynomial queries mixing any blocks' arrays, with coefficients depending on profile and transcript. No direct shift access. Sum degrees in each block separately along each simulated path over both parties, requiring
$$
 d\le n/32,\qquad d_2\log(2n+1)\le n/32,
$$
where $d$ is total degree charged, $d_2$ just the part from questions of degree at least two. Later messages are unrestricted subject to the cut condition below.

Run the prefix on profiles alone, answering all measurements at zero arrays even for a negative block. Each path is feasible. For each party the product of all its reply indicators is one at zero and has degree at most $d$ separately in each block. A nonzero binary polynomial function of degree at most $a$ in $b$ variables has at least $2^{b-a}$ ones. Reduce powers to first powers, then take a largest monomial. Summing over its variables leaves one for each setting of the rest, proving the claim and uniqueness of squarefree expansion. Keep positive blocks zero. Fill negative blocks successively with shift zero. With all remaining arrays zero the indicator product is still one at the current origin, hence one on at least $2^{2n-d}>2^n$ choices. Choose a nonmatch preserving one. Messages cut one side, so frontier profile sets are rectangles.

Consider profiles differing in a single position $i$. Their simulated frontier must name $i$. Fill all other blocks as above with $i$ held at zero on both sides, postponing its answer constraint. On the varying arrays take $P$ the product of both parties’ reply indicators with these fillings and the stated profiles. It is one at zero. For every shift the continuation must separate all matching inputs satisfying $P$ from all nonmatching inputs satisfying $P$, in the appropriate orientation. Indeed the prescribed profile on that side is then correct. Both sets are nonempty by the same count.

Interpolate a formula from this restricted continuation, suppressing unreachable and unary branches. At a leaf a literal separates the two remaining sections since they form a rectangle differing throughout in that bit. At Alice nodes use OR, at Bob nodes AND. One side splits while the other is unchanged, so induction gives one on Alice's set and zero on Bob's. Complement if needed. The resulting formula $T$ agrees with $g$ wherever $P=1$.

**Cut condition.** For each adjacent profile pair suppose some such choice yields a tree admitting the following certificate, possibly on a different cut each time. Split the array bits $n$ versus $n$, placing shift bits arbitrarily. Let $R$ be binary truth matrix rank with the all-ones row adjoined. Use leaf size $L$. A tree local to one side has width one and charge zero. Signs cost nothing. At products with a local operand inherit the other pair, choosing either if both local. At two mixed operands add widths and charges, or retain one pair and add $\log R$ of the discarded operand to its charge. OR uses signs. One can also use XOR in a certified formula, taking componentwise maxima. Require final width $w\le n/(4\log n)$ and charge $e\le n/16$.

We prove
$$
 R\le 2^e(4L/w)^w .
$$
Local rank is at most two. Sign changes preserve augmented rank. XOR adds row spaces and products use pointwise products of row bases. A local multiplier selects rows or multiplies all by one vector, costing at most one extra dimension after augmentation. The displayed expression increases with $w\le L$ by differentiation, has slope at least one in $L$, and per leaf is nondecreasing in $L$ at fixed $w,e$. Thus it pays local increments, XOR sums by raising each width after enlarging the size in the per-leaf estimate, and discarded ranks directly. Added widths use weighted AM-GM with weights proportional to the widths.

If $b$ first-array bits lie on the left, the average number of split matches over shifts is $(b^2+(n-b)^2)/n\ge n/2$. Fix a maximizing shift. Set nonsplit pairs to zero. On the remaining $s\ge n/2$ pairs the equality matrix is an identity up to permutation. On its diagonal $P$ is one at zero and has degree at most $d$. Thus $PT$ has ordinary rank at least $2^{s-d}$. Each affine reply indicator has ordinary rank at most two by separating left and right sums. A degree-$j$ indicator has rank at most $(2n+1)^j$ by listing monomials padded to length $j$, each a rectangle product. Hence $P$ has rank at most $2^{n/16}$ by multiplying decompositions. Ordinary rank of $PT$ is at most this times $R(T)$ by the same argument. Consequently
$$
 w\log(4L/w)\ge n/2-n/32-n/16-n/16=11n/32 .
$$
In particular $L\ge L_* = n^{19/8}/(16\log n)$ by minimizing $(w/4)2^{11n/(32w)}$ at the allowed upper endpoint by differentiation.

The simulated rectangles partition all profile pairs. Under independent uniform profiles let their side masses be $a,b$. For a uniform odd profile and uniform flipped coordinate the chance of landing in this rectangle is at most $\min(a,b)/m$, since only its named coordinate works and that flip is a bijection. Summing over rectangles containing an edge gives $m\le\sum\sqrt{ab}\le\sqrt{\#\text{such rectangles}}$ since $\sum ab=1$. Their continuations are disjoint. This proves **$m^2 L_*$ leaves**, or $\rho^2 m^2L_*$ if only fraction $\rho$ of edges have certificates. For $m=n$ and fixed positive $\rho$ this gives $\Omega(N^{35/16}/\log N)$ on $N=m(2n+\log n)$ input bits. Taking total log rank of masks plus degree at most $n/16$ instead gives $w\log(4L/w)\ge3n/8$, hence the exponent $9/4$.

## 2 · What the projection statistic misses

For affine measurements alone the mask log rank plus degree is at most $2d$, giving the stronger exponent even for joint measurements. The per-block budget allows $\lfloor n/32\rfloor$ dense joint parities or that many separate parities per block, adaptively interleaved with arbitrary profile questions.

Direct shift access changes this argument. On a single opposite-answer pair reveal both shifts for $n^2$ transcript pairs. Different shifts need one leaf each. For each equal shift the negative player names a mismatched pair and its orientation. The positive player sends the common bit there, determining a differing position. This costs $O(n^2)$ leaves overall. After shift disclosure even the linear-size continuations have width one on cuts keeping matched pairs together (group the two orientations under the named index, whose local formula tests equality up to sign, then combine the tests). Thus a certificate only after unrestricted shift revelation need not give the inner bound.

For comparison put independent uniform inputs within profile fibers on each side. At each frontier enlarge each side by allowing arbitrary replacement in the named block within its answer fiber. Let $\Lambda$ sum the products of enlarged masses. Even at the **earliest** committed frontier, $h$ initial first-array bits from each player can give $\Lambda=\Theta(4^h)$ for $m=2$. Ask these bits in block one before asking Alice's first profile bit, then Bob's. They determine whether block one differs, and otherwise block two differs. Use any strong continuation, for example revealing the named inputs. Until Bob replies both directions remain possible since every first-array string occurs in both fibers. For block one each of the $4^h$ transcript pairs has two profile pairs each contributing $1/4$ after enlargement. For block two nothing enlarges and the sum is $1/2$. This is sharp in exponential rate for $h$ such observed bits per party in a fixed block followed by profile questions, since each nonempty section for that block has relative mass at least $2^{-h}$ by uniform first arrays. Other commitments lose nothing.

The profile counting works for any outer function with a regular bipartite graph on opposite profiles, edges flipping one bit, uniform marginals and degree $D$ on both sides. Replace $m$ by $D$ since edges of a given label are a matching. For example use the two middle layers of odd $m$ for majority, each of degree $(m+1)/2$ by flipping a majority bit. General formulas need not give strong leaves or certified cuts. Indeed shifted equality alone has $O(n^2)$ literal size by OR over shifts of the shift check and all pair equalities. Outer XOR over the full binary basis can just sum these trees. These are conditional bounds, with no unrestricted formula separation.

## 3 · Interrupting padded products

Count products over the binary field, allowing free affine operations. This covers binary Boolean gates since $xy+ax+by+c=(x+b)(y+a)+ab+c$. Use **semantic** budgets. A function of budget $p$ admits a straight-line computation with at most $p$ products, arbitrary reuse allowed. Budgets add at sums and add plus one at products, and survive affine substitutions. We can make the function affine through any point for codimension at most $p$, fixing one now-affine operand to its value there in computation order. One more equation forces any attained value by choosing a suitable point. Costs add on successive flats.

Bottom functions have budget $N_0\ge64$. At level $j+1$ multiply two level-$j$ functions each modified by adding an arbitrary function of budget $p_j$. Allow free output complement and affine additions. All inputs may overlap arbitrarily. Set
$$
 K=256,\quad a_j=K/(K+j),\quad A_j=a_jN_j,\quad
 N_{j+1}=2(N_j+p_j)+1,\qquad p_j\le A_j/16 .
$$
Use integer budgets. Define $B_0=0$, $B_{j+1}=B_j+p_j$. Then $A_{j+1}\ge(7/4)A_j$ and $B_j\le A_j/8$ by induction.

**Claim.** On every starting flat we can leave budget at most integer $0\le t\le N_j$ at cost at most
$$
 A_j-a_jt/8+(B_j-t)_+ .
$$
At the bottom process just the first $N_0-t$ products or all if fewer. Write $A,a,N,p,B$ at the current child level, $\delta=a/8$, $l=N+p$. A modified child can be left at residual $t\le l$ for
$$
 Q(t)=A+\delta p-\delta t+(B+p-t)_+ .
$$
For $t\ge p$ reserve the entire modification and interrupt the child at $t-p$. Below $p$ make the child affine and process at most $p-t$ products of the modification.

For a parent request $t\le l$ interrupt the first modified child at $r=\lfloor A/2\rfloor$. If nonconstant, force zero for at most $r+1$ further equations. If constant one, interrupt the second at $t$. Constant zero needs nothing. Since $B+p\le r$ and $Q(t)\ge A-\delta N\ge r+1$, total cost is at most
$$
 2A-\delta(r-2p)-\delta t+(B+p-t)_+ .
$$
Here $r-2p\ge A/4$, so the saving is at least $a^2N/32$, whereas $2A-A_{j+1}\le2a^2N/K$. For $t>l$ leave the second intact, retain the product and pay $Q(t-l-1)\le A+\delta p+B+p$. This fits since $A_{j+1}-a_{j+1}t/8\ge7A_{j+1}/8\ge49A/32$. This proves the claim.

In particular height $j$ costs at most $9A_j/8$ to make affine. For sums of these trees of total budget $S$ with bounded bottom and modification **degrees** $\le D_0$, cost $\alpha S$ suffices for degree $\le D_0 2^{O(1/\alpha)}$ for $0<\alpha\le1$. Process trees of height at least $2K/\alpha$ sequentially to affine and use degree doubling on the rest, taking $D_0\ge1$. The budget comparison transfers to tree product count whenever the displayed budgets fit it. For quadratic modifications one can use half the rank of the alternating polar $Q(x+y)+Q(x)+Q(y)+Q(0)$. Split off a pair with pairing one, subtract multiples of this pair from remaining basis vectors to make them orthogonal to it, and repeat until the remaining form vanishes. One product of dual coordinates per split has the prescribed polar in sum, leaving an affine difference as seen on coordinate pairs.

In particular start with XOR of $M=b^2$ products, $b$ a large integer, and use $p_j=\lceil8N_j/b^2\rceil$ quadratic products per modification up to height $\lfloor b^2/32\rfloor$. Then $p_j/N_j\le9/b^2\le a_j/16$ throughout. Even on this scale the affine cost fraction is $O(1/b^2)$. Thus the large loss from allocating a proportional residual to each XOR operand is avoidable on that family. The proof uses neither independent variables nor a cheap prescribed zero for the original operands. It does require control of the added budgets and balanced recursive capacities. Arbitrary sums inside products remain open.

## 4 · Reusable influence estimates under independent joins

Let independent bits have means $p_i$. For a De Morgan tree $f$ with $S$ literal leaves including constants put
$$
 v(x)=x(1-x),\quad I=\sum_i v(p_i)\Pr_{-i}[f(0)\ne f(1)],\quad
 W_f(X)=\sum_i\Pr[X_i'\ne X_i\mid X][f(X)\ne f(X\oplus e_i)]
$$
where the two evaluations in $I$ set bit $i$, and $X'$ is an independent copy. Each changing edge contributes the same mass from either endpoint, so $E(W_f[f=b])=I$ for either bit $b$.

Put $\varphi=(1+\sqrt5)/2$, $\beta=1-\log\varphi$, $q=1/(1-\beta)$, $\eta=\varphi/\sqrt5$, $F=v^\eta$. We have $1/4<\beta<1/2$ by $\varphi^4<8,\varphi^2>2$, and $\eta<3/4$. We claim
$$
 (yF(x))^q+(xF(y))^q\le F(xy)^q,\qquad 0\le x,y\le1 .
$$
For $0<xy<1$ divide by the right side and set $u=(1-x)/(1-xy),w=(1-y)/(1-xy)$, $b=q(1-\eta),s=\varphi b=q(2\eta-1)$. The ratio is $H=u^s(1-w)^b+w^s(1-u)^b$. On the square boundary it is at most one. At an interior stationary point multiply the two partial derivative equalities to get odds product $\varphi^2$. Parametrize the odds by $\varphi\exp(l),\varphi\exp(-l)$, $l\ge0$ by symmetry. The ratios of positive to absolute negative terms of the partials multiply to one on this curve. Since $u$ increases and $w$ decreases, the curve derivative has sign of the first log ratio
$$
 (2s-1)l-(s-b)\ln\frac{1+\varphi\exp(l)}{1+\varphi\exp(-l)} .
$$
Dividing by $l>0$ gives a strictly increasing function since the logarithm starts at zero with derivative $u+w$ decreasing by $(u-w)(1-u-w)<0$ for $l>0$. Thus a stationary point there cannot maximize. At zero $u=w=1/\varphi$ gives $2\varphi^{-q}=1$. The excluded products are immediate.

Consequently $I\le K F(Ef)S^\beta$ propagates through independent AND by Hölder since each child's changing edges require the opposite child true. OR follows by complement. A literal satisfies it with $K=1$.

**Independent closure lemma.** Use arbitrary atoms on mutually disjoint inputs, each of positive size with $\|W\|_8\le K S^\beta$. Any De Morgan tree combining them once each has $\|W\|_8\le C K S^\beta$ for absolute $C$, adding sizes. Indeed the endpoint identity and Hölder at rarer probability $u$ give $I\le K S^\beta u^{7/8}\le 2K S^\beta F(Ef)$ at atoms and this last bound propagates.

Mark vertices from below whenever accumulated atom size reaches $S/M$, resetting at a mark, for a large fixed integer $M$. Include root and close under least common ancestors. There are at most $M$ paid marks by disjoint consumption and at most $2M+2$ included vertices since extra branch vertices in the compressed tree have at least two children. Removal leaves at most $6M$ components each with at most one lower hole by closure and with remaining mass below $S/M$ by marking. Included atoms contribute at most $(2M+2)^{1-\beta}KS^\beta$ in norm by Hölder. For each nonempty remaining component sum its $W$ over both hole values (once without hole), simplifying constants. These variables $Y_j$ are independent and together with included atom charges dominate $W$ pointwise by following the flipped bit to its own component. Their sizes satisfy $\sum s_j\le S$. By the influence bound and induction on total size,
$$
 E Y_j\le8K s_j^\beta,\qquad \|Y_j\|_8\le2CK s_j^\beta .
$$
With $U=\|\sum Y_j\|_8$, telescope eighth powers using $(x+y)^8\le x^8+256(x^7y+y^8)$ for nonnegative arguments by expansion. Independence yields
$$
 U^8\le256(8K(6M)^{1-\beta}S^\beta U^7+
 (2CK)^8 S^{8\beta}M^{1-8\beta}).
$$
One term pays half. Choose $M$ so the second case gives $U\le CKS^\beta/4$, then $C$ large enough for the first and the included bound each to fit half. This also covers single atoms.

## 5 · Incompatible paths with the same moment at every level

Along a spine from root to leaf call side expressions chips. Each can stop at the absorbing value of its gate. Count the terminal expression as a chip of stop probability one with its own output, including it in the size, norm and incidence bounds. Assume $\|W_j\|_8\le K s_j^\beta$ for every chip and each bit occurs in at most $d$ distinct chips, regardless of multiplicity inside. Then
$$
 \boxed{\ \|W_f\|_8\le C_1 K d^{1-\beta} S^\beta\ } .
$$

For nonnegative chip functions $Z_j$,
$E\prod Z_j\le\prod(E Z_j^d)^{1/d}$ by integrating one bit at a time using Hölder on at most $d$ incident functions padded by ones. The new functions are their conditional $d$-norms, so the iteration gives the formula. Thus a prefix passes with probability at most $\exp(-\sum p_j/d)$, where $p_j$ now denotes unconditional chip stop probability. Group consecutive chips until their probabilities sum to at least $d$, restarting and allowing a short last group. Each group has sum at most $2d$ and group $h$ from zero is reached with probability at most $\exp(-h)$.

Write $T=K(S/d)^\beta$ with $K>0$. Big chips with $s_j>S/d$ cost at most $dT$ in total norm by Hölder. On all remaining chips
$$
 \sum E(W_j/T)^8\le\sum (ds_j/S)^{8\beta}\le d .
$$
For the truncated parts $Y_j=\min(W_j,T)$ each group has $\sum E Y_j=O(dT)$ by $E W_j\le2K s_j^\beta p_j^{7/8}$ from the endpoint identity and Hölder, then $7/8>1-\beta$. Its sum has exponential moment at argument $1/(dT)$ at most
$$
 \prod(E\exp(Y_j/T))^{1/d}
 \le\exp((\exp(1)-1)\sum E Y_j/(dT))=O(1)
$$
by the chord on $[0,1]$. Thus its sixteenth norm is $O(dT)$ by the exponential series. Gating by reaching the group costs a factor at most $\exp(-h/16)$ in eighth norm by Cauchy. Sum geometrically.

For excesses use **one global ordering**. The largest $4d$ small-chip values together have eighth norm at most $(4d)^{7/8}d^{1/8}T$ by pointwise Hölder and the moment sum. Let $N_x$ count small-chip values above $xT$, $x\ge1$. Its mean is at most $d x^{-8}$. The same product inequality applied to indicators gives for $z\ge0$ $E\exp(zN_x/d)\le\exp((\exp z-1)x^{-8})$. Taking $z=\ln(hx^8)$ shows
$$
 \Pr(N_x\ge hd)\le(\exp(1)/(hx^8))^h,\qquad h\ge4 .
$$
Ranks $hd+1$ through $(h+1)d$ contribute at most $dT$ times the excess above one of the normalized first value (absent ranks zero). Its excess eighth moment is bounded by integrating $8(x-1)^7$ times this tail from one to infinity, hence at most $(\exp(1)/h)^h/(h-1)$. This integral identity follows by integrating up to the value before averaging. The eighth roots sum since eventually $\exp(1)/h\le1/2$. A changing flip changes a reached chip by first divergence, so the estimates together prove the box.

Start with literals under independent closure. A round forms spines from previous trees, with arbitrary interchip reuse subject to the incidence bound, then takes independent closure again. Shorter constructions can be passed unchanged. With bounds $d_j\ge2$ by round, both $\|W\|_8$ and $I/F(Ef)$ at interior means are
$$
 O\left((C C_1)^r(\prod_{j=1}^r d_j)^{1-\beta} S^\beta\right)
$$
after $r$ rounds, enlarging constants to at least one. Thus $\prod d_j\le(2k)^c$ gives a polynomial read cost for fixed $c$ and read bound $k$. This includes logarithmically many binary overlap rounds with unbounded independent depth between them. It also includes a long top spine of arbitrary read-$k$ spines sharing bits across paths, with both incidence bounds at most $k$ for $k\ge2$. For example put two combs repeating the same bit many times below opposite children. Neither child can be a read-once side tree and they cannot be independently joined. The estimate still applies. By conditioning off other labels the estimate for a label class applies to its part of $I$ in isolation, since its edge contributions average exactly. Thus polynomially many such classes after restriction also suffice, using total size as upper bound each time.

The product hypothesis does not follow from read just by multiplying worst local incidences. Even attaching one extra occurrence of a bit at each step can cost $2^r$ this way at read $r+1$ in that decomposition. Regrouping into one spine works there. General read remains open.

## 6 · A multiscale Fourier test for threshold addressing

Let $u=2^t,m=\lceil u/t\rceil,H=\log m$. Address $u$ independent fair data bits by $t$ blocks each of $m$ independent fair triples, independent also of data. Each address bit is $\bigoplus_i x_i y_i z_i$ in its block. Allow common signals with no data access, affine in all $x$ given all pairs $(y,z)$, arbitrary offsets. In a fixed exposure order each coefficient column is affine in its own pair given earlier pairs and has no later dependence. Predict by XOR of terms, each an arbitrary table selected by common signals on at most $1\le a\le t/8$ parity or real threshold occurrences with fixed slopes on original inputs. Charge $W$ total support sizes with multiplicity. Fold constants into tables and combine empty terms.

In each block append the target coefficient row $y_i z_i$ to the signal matrix. Let $L$ be row count including this row. Take any integer $1\le r\le m^{1/3}$. For every realization in every block allow any invertible binary row transformation and any integer lifts $c_i$ of the resulting columns modulo two. Choose orthonormal real axes $v_j$, $1\le j\le D$, writing $P$ for projection onto their span. Define
$$
 E_j=m^{-1}\sum_i\langle c_i,v_j\rangle^2,\qquad
 B=m^{-1}\sum_i\|(1-P)c_i\|^2 .
$$
For some $0<\lambda\le1$ require
$$
 \sum_{j=1}^D\log(256(1+\sqrt{D E_j}))
 + 3(2+1024B)r\log(1/\lambda)+2\lambda L+4 < rH/2. \tag{1}
$$
Empty axis lists are allowed. Then fixed positive absolute sign correlation implies
$$
 W=\Omega\left(u^{5/2}/(\sqrt a\,t^2 r^{3/2})\right).
$$

**Fourier step.** No $n\ge m/32$ columns have distinct binary sums on all $r$-subsets. Otherwise take $X,X'$ independent uniform lifted sums of this kind. For integer differences use the damped order-two Fejér kernel
$$
 K(z)=\prod_{\ell=1}^L\left(\lambda+(1-\lambda)
 |1+\exp(i\pi z_\ell)|^2/4\right).
$$
This is a simultaneous character test, the expectation of $(-1)^{h\cdot z}$ for independent frequency bits of mean $(1-\lambda)/2$. It equals $\lambda$ to the Hamming weight modulo two. Thus
$$
 E K(X-X')\le(1+\lambda)^L/\binom nr
$$
by summing over all residues for fixed $X'$. But on real arguments AM-GM gives $K(z)\ge\lambda^{3\|z\|^2}$ since $\sin^2(\pi x/2)\le3x^2$.

Write $Y=X-EX$. In any projection the mean squared length of projected $Y$ is at most $r$ times the population mean squared projected column length. Indeed center columns on the chosen population, then two distinct draws have expected inner product equal to minus the mean square divided by $n-1$ by summing over partners. Thus $E\|(1-P)Y\|^2\le32rB$ and each axis variance is at most $32rE_j$. With probability at least half the tail square is at most $256rB$ and
$$
 \sum_j \langle Y,v_j\rangle^2/(r E_j)\le128D
$$
by expectation bounds, omitting zero denominators with identically zero coordinates.

For $D>0$ round the axis coordinates in units $\sqrt{r/D}$ to nearest integers $k_j$. Put $b_j=1+\sqrt{DE_j}$. Then $\sum(k_j/b_j)^2\le257D$ by squaring the rounding error with factor two. The number of such cells is at most
$$
 \exp(D)\prod_j\sum_{k\in\mathbb Z}\exp(-k^2/(257b_j^2))
 \le\prod_j 256b_j .
$$
Indeed compare each positive half sum with the integral from zero, using $\int_0^\infty\exp(-x^2)dx<2$ by splitting at one and bounding the tail by $x\exp(-x^2)$. This pays separately for every dyadic size of the axes without a union loss. For $D=0$ use one cell. By Cauchy the two samples are good in the same cell with probability at least $1/(4\prod 256b_j)$. There $\|X-X'\|^2\le r+1024rB$. The estimates contradict (1), since $\log\binom nr\ge r\log(n/r)>rH/2$ for large $m$ by the product formula.

**From collisions to restrictions.** Work in original binary coordinates. The four options per column XOR to the last unit $e$. For any fixed deletion of at most $m/1024$ columns expose retained pairs in order, fixing all others first. Mark a column if it has no representation by at most $2r$ earlier retained columns. Fewer than $m/32$ marks are possible since a collision of marked subset sums would represent its last uncancelled column. Until $e$ has a representation of length at most $8r$, at least one option must be marked, else add four representations. Count automatic successes after representation. The conditional chance of success is at least $1/4$, so iterating expectations of two to minus the success count bounds failure by $2^{m/32}(7/8)^{m-m/1024}$. Union over blocks and at most $2^{10m/1024}(1+2^{-10})^m$ deletions per block by binomial expansion still gives $2^{-\Omega(m)}$. Repeated deletion supplies $b=\lfloor m/(8192r)\rfloor$ disjoint directions summing individually to $e$ per block.

Fix good pairs and a uniform coset in $x$ of all these directions. Direction coordinates are independent fair bits by disjointness, each original $x$ constant or a signed literal. Signals are fixed, addresses shifted block parities. Keep one independent uniform position per block live, fixing the rest fairly. Given data a threshold touching $F$ direction coordinates survives nonconstant with probability $O(\sqrt F/b)$. Orient to monotonicity and compare all-high and all-low live endpoints. Their densities on touched bits relative to uniform are $\prod_j(1\pm S_j/b)$ by averaging the position, where $S_j$ sums $F_j$ touched oriented fair signs in block $j$. Each variance is $\prod_j(1+F_j/b^2)-1=O(F/b^2)$ since $F\le tb$. Cauchy bounds the difference of threshold means as claimed.

A heavy term has surviving thresholds jointly touching more than $h=\lfloor t/8\rfloor$ live bits. Now let $F$ sum threshold direction supports in the term. For $F<ctb$ heaviness costs at most $(F/b)^{h+1}/(h+1)!\le u^{-4}$ by summing products of block hit probabilities for small absolute $c$ (integrate ln to bound factorial). Otherwise expected survivors are $O(\sqrt{aF}/b)=O(\sqrt a F/(b\sqrt{tb}))$ by Cauchy. Assume $W\le u^3$ or done. Expected survivors in heavy terms thus total $O(1+\sqrt a W/(b\sqrt{tb}))$ by disjointness.

Given restriction except data, encode all light terms together as one binary polynomial of degree at most $h+a$ on live bits, since thresholds use at most $h$ variables together and parities are affine. This takes $o(u)$ bits by $\sum_{j\le t/4}\binom tj\le(4/3)^t3^{t/4}$. Each heavy term needs $O(t)$ bits for index, statuses and parity offsets plus $O(t)$ per survivor as fixed slopes admit at most $u+1$ cuts. Use fixed fields and a count. The target table is uniform by address permutation. Each decoded table achieves absolute correlation above fixed $\gamma>0$ with probability at most $2\exp(-u\gamma^2/2)$ by exponential Markov on fair signs with argument $\gamma$ and $\cosh x\le\exp(x^2/2)$ by series. Union over lengths below $c_\gamma u$ makes this negligible. Restrictions average to the original law before exponentially rare failures, so taking $\gamma$ half the required correlation forces expected length $\Omega(u)$. Substitution gives the theorem.

**Gain and limit.** Take $L-1=\lfloor m^{1/3}\sqrt H\rfloor$, each signal touching at most $m^{2/3}$ positions per block. If lifts of polynomial magnitude have $B=O(1)$ off $D\le m^{1/3-\delta}$ axes for fixed $0<\delta<1/3$, use $r=\lceil m^{1/3-\epsilon}\rceil,\lambda=r/L$. The first sum is $o(rH)$ and $\log(1/\lambda)=(\epsilon+o(1))H$, so sufficiently small fixed $\epsilon<\delta$ gives $W\ge u^{2+\epsilon}$ eventually. This includes full signal rank, e.g. one distinct singleton per row plus a shared disjoint support of size $\lfloor m^{2/3}/2\rfloor$ on every row, using the common axis and leaving the target in the tail.

Footprints alone cannot give polynomially shorter directions. Independently per column choose $d=\lfloor\sqrt H/4\rfloor$ distinct uniform signal rows among $l=L-1$. Each row count exceeds $m^{2/3}$ with probability $\le2^{-m^{2/3}}\exp(md/l)$ by the moment of two to the count. A zero sum on $s$ columns uses at most $ds/2$ rows. Its probability is at most $(\exp(1)ds/(2l))^{ds/2}$ by union over row sets of size $\lfloor ds/2\rfloor$, using $\binom lj\le(\exp(1)l/j)^j$ and containment probability $\le(j/l)^{ds}$. For $s\le m^{1/3}2^{-64\sqrt H}$ this beats $m^{-2s}$ eventually. Union gives simultaneous existence. Use these constant coefficients in each block. Within each block, even before appending its target row, there are no such short nonempty dependencies. This blocks that restriction method, leaving the unrestricted footprint improvement open.

