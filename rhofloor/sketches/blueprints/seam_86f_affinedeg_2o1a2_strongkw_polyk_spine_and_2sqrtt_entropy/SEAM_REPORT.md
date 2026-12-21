# Seam 86F · Degree budgets, block protocols and first stops

Logs are binary unless written ln. Standard elementary calculus and inequalities (Hölder, Cauchy, convexity) are used throughout. Trees count every occurrence.

## 1 · An interruptible reduction and an entropy integral

Work over the two-element field. The squarefree expansion is unique since evaluation at subset indicators gives subset sums of coefficients, invertible in order of cardinality. Affine substitution cannot increase degree. Give constants degree zero. In a binary tree allow arbitrary affine leaves and count only products, writing $S$ for their number. XOR and constants are free. This covers all two-input Boolean gates since a nonlinear table has polynomial $xy+ax+by+c=(x+b)(y+a)+c+ab$ and all other tables are affine. Restrictions always use nonempty affine spaces, with codimensions adding along a chain.

**Theorem.** For $0<\alpha\le1$ every such tree becomes degree at most $2^{O(1/\alpha^2)}$ at codimension at most $\alpha S$.

On any starting flat one can make a size-$s$ formula affine for cost at most $s$, even retaining a specified point. Process products from below, fixing one now-affine input to its value there. One further equation fixes the answer. This last version permits prescribing any attained answer.

Fix $0<\delta\le1/4$. Define a syntactic account $A$ equal to zero at leaves and additive at XOR. At a product denote the child sizes by $s,l$ in order of **accounts** $A_s\le A_l$ (no size order required). Write $N=s+l+1$ and set
$$ r=\lfloor\min(s,A_l/2)\rfloor,\qquad
 A=\max(2\delta N,A_s+A_l+2-\delta r). $$
Then $2\delta N\le A\le2N$ for size $N$, by induction.

**Interruption lemma.** For integer $0\le t\le N$, on every starting flat one can leave an expression with at most $t$ products at cost at most $A-\delta t$. Allocate any feasible split of $t$ at XOR and work sequentially. At a product with $t>l$ leave the second operand alone and interrupt the first at $t-l-1$. The price fits since $A_l+2-\delta r\ge\delta(l+1)$. For $t\le l$ interrupt the first at $r$. If still nonconstant force it to zero for at most $r+1$ more, which fits since $r\le A_l/2\le A_l-\delta t$. If constant one, interrupt the second at $t$. Constant zero already finishes.

For real $x\ge1$ let $C(x)$ be the supremum over starting flats of the least further cost to reach degree $\le x$. It is nonincreasing, eventually zero, and $C(1)\le A$. Write
$$ J=\int_1^\infty (C(x)-2\delta N)_+\,d\log x . $$
It is subadditive at XOR by sequential restriction. At a product if $A=2\delta N$ there is nothing to charge. Otherwise put $B_i=A_i+1$. Below degree one extend each child's curve by $B_i$ since we can make it affine and then constant. Split the degree in proportions $p=B_s/(B_s+B_l),1-p$. Costs add at the two allotted degrees, even for fractional budgets because actual degrees are integral. Changing variables gives
$$ J\le J_s+J_l+(B_s+B_l)H(p),\quad
 H(p)=p\log(1/p)+(1-p)\log(1/(1-p)). $$
The entropy bill is at most $2B_l$ by differentiation. When $r<s$ this is at most $4r+6$.

When $r=s$ use a capped split instead. Write $U_i(x)=(C_i(x)-2\delta i)_+$ for $i=s,l$. A constant operand allows the other curve unchanged. Otherwise we can force the first to zero for $s+1$, or use the equal split. Thus the parent integrand is bounded by
$$ \sum_i\big[ U_i(x)+\min(s+1,U_i(x/2))-\min(s+1,U_i(x))\big]. $$
Indeed each bracket dominates both $U_i(x)$ and the capped shifted term by monotonicity. The two integrated increments total at most $2(s+1)$ by translation.

Now $\sum (A_s+A_l+2-A)=2S-A_{root}\le2S$ by cancellation over products. Every summand is nonnegative and equals $\delta r$ at charged gates. Hence $J\le(8/\delta+6)S$. Taking $\delta=\alpha/4$, any $D$ with $C(D)>\alpha S$ satisfies $\log D\le 2(8/\delta+6)/\alpha$ for $S>0$.

## 2 · An explicit target, a stronger regime and a minimax test

Let $e_d$ be the XOR of all squarefree degree-$d$ monomials on $n$ bits, $d$ even and positive. On every flat of codimension $c$ with $n-1-2c\ge d$ its degree remains $d$. Indeed sum the polynomial over all translates of a point by subset sums of $d$ directions. Each slot must appear to survive, so only degree $d$ contributes, with all bijections to slots. The result is the sum over perfect pairings of slots of products of
$$ B(v,w)=\sum_{i\ne j}v_iw_j . $$
To check this Pfaffian identity, expand the pair products for a fixed coordinate assignment to slots. Distinct labels allow an odd number $(d-1)(d-3)\cdots1$ of pairings. For a repeated label swap two equal slots, a fixed-point-free involution on allowed pairings since they cannot be paired together. The alternating matrix of $B$ is identity plus all ones, with kernel dimension at most one. Restriction to the direction space loses at most $2c$ rank by deleting rows and columns in an adapted basis. Choose a pair with pairing one and pass to its orthogonal complement within that space. Subtracting multiples of the pair makes every vector orthogonal to both, splitting off rank two. Iteration gives $d/2$ mutually orthogonal pairs and Pfaffian one. The translate sum rules out degree below $d$.

Take $d$ a power of two in $[n/4,n/2]$. With $\alpha=\min(1,n/(8S))$ Loop 1 gives $S=\Omega(n\sqrt{\log n})$ for this explicit family. A sharing circuit costs $O(n)$ products. Combine triples of equal-weight bits into their XOR and a carry $ab+ac+bc$ of double weight, decreasing bit count each time. Add the remaining two rows by the same full adders, padding zeros, in $O(\log n)$ positions since actual nonzero weights cannot exceed $n$ (discard higher bits). For weight $w$ the coefficient of $z^d$ in $(1+z)^w$ is precisely the requested output. Repeated squaring factors this into $1+z^{2^j}$ for set bits of $w$, proving the claim by unique binary expansion.

**Prescribing zero.** Write $a_i=C_i(1)$. At each product choose the child with smaller $a_i$ and let $b$ be the worst minimum cost to force its zero on a starting flat where both operands are nonconstant (zero for an empty range). Put $E=\sum(b-1-\min a_i)_+$ over products. Then
$$ C(D)\log D\le 4(S+E). $$
Indeed the capped equal split above works with no baseline subtraction and cap $b$. Also $a_{parent}\le\max(\max a_i,b)$ by the constant cases, so $\sum\min a_i\le S+E$ by cancellation. This proves the estimate by integrating. Thus $E=O(S)$ gives $\Omega(n\log n)$ on the same family. The hypothesis holds for example when the chosen operands are quadratic on every flat. A quadratic with polar rank $2j$ can be written as $j$ disjoint pair products plus an affine term by the pair splitting above (subtract matching polars). Making it affine requires codimension at least $j$ by rank loss, and costs $j$ through any point by fixing one coordinate per pair. One more equation suffices. There is no general pointwise rule $b\le a_i+1$. Paired with a disjoint single product, the OR of $m$ bits costs one to make affine on any flat at worst, by forcing a nonconstant bit high, but its zero can cost $m$.

**Precisely scoped game.** These numerical rules certify costs for all trees. Costs are minimized over listed choices. $P_t$ leaves at most $t$ products, $D_j$ degree at most integer $j\ge0$.
* Affine leaves are free except that fixing to a constant may cost one. Allow direct size cost $N$ to affine and $N+1$ to constant, free retention at residual budget $N$ or degree $N+1$ (ordinary degree induction). Allow $P_0$ to pay for positive degree and $P_0+1$ for zero. At XOR send the degree budget to both. For residual budget $t$ give the right child $\lfloor tN_R/N\rfloor$ and the left the rest ($N_R$ is right size, skip zero total). Sum costs.
* At product retain the gate and split $t-1$ additively, or split degree $j$ additively. Alternatively test either child at residual $r$ and pay
$$ P_r(\text{first})+\max\{r+1,\ \text{other's cost at original budget}\}. $$
This covers forcing zero and passing. Cap residual indices at size. The preceding interruptible proof works within these rules except for the semantic capped split on constant operands. For the game the same cap argument works with the test $r=s$, yielding $\max(s+1,D_j(\text{other}))$ as another bound. For the integral use $D_{\lfloor x\rfloor}$, which is nonincreasing by allowing unused budget. Thus the game upper exponent is quadratic too.

Here is a matching obstruction **with that proportional residual rule**. Let $a=1/m$, integer $m\ge32$, $M=m^2$. Start $T_0$ as XOR of $M$ individual products of two affine leaves. Given $T_h$ of size $N$, pad each of two copies by XOR on the right with $p=\lceil 8a^2N\rceil$ more such products and multiply the padded copies to get $T_{h+1}$. With $N_h=|T_h|$ we claim
$$ P_t(T_h)\ge a(N_h-t),\qquad
 D_j(T_h)\ge a(2^h M-Mj). $$
At the base, retaining fewer individual products costs at least one per removed product, and degree zero costs at least $M$. The individual product bound follows directly from the rules. For a padded operand of size $s=N+p$, a residual $r$ costs at least $a(s-r)$, plus $(1-a)(p-\lfloor rp/s\rfloor)$ from the extra products priced at one per removal. Thus for $r\le 2as+a$ it costs at least $a(s+1)$ since $s\le(1+9a^2)N$ and $(1-a)p/2\ge a(2as+a+1)$ and $r\le s/2$. Larger tests pay $r+1\ge a(2s+1)$ outright. Small tests plus the other operand's bound give both claimed inequalities, using $s\ge2^hM$. Retention or degree splitting gives them by addition, and all direct options respect them. This proves the induction.

For $h=\lfloor m^2/32\rfloor$, $N_h\le 2^h M(1+10a^2)^h\le2^{h+1}M$ by $1+x\le\exp x$. Hence degree $2^{h-1}$ still costs at least $aN_h/4$. Taking $m=\lfloor1/(8\alpha)\rfloor$ for small $\alpha$ disproves a linear log-degree exponent for these proof rules. With arbitrary XOR allocations the same proof gives $2^{\Omega(1/\alpha)}$ instead. Use $p=\lceil8aN\rceil$, $h=\lfloor m/32\rfloor$. At least $p-r\ge p/2$ extras remain to remove in small tests, and the growth estimate uses $1+10a$. Neither game rules out better semantic restrictions. The sharp universal exponent remains open here.

## 3 · Strong XOR composition with a projection loss

Let $g$ be shifted equality on two $n$-bit arrays and $\log n$ shift bits, $n$ a power of two. Test equality of the arrays after the indicated cyclic shift. For a cut of the variables use binary truth-matrix row rank augmented by the all-ones row, called $R$. Complement preserves it, XOR gives $R\le R_1+R_2-1$, and product gives $R\le R_1R_2$ by entrywise multiplication of bases. A local factor on the row side selects rows, and on the column side multiplies all rows by one fixed vector. Either increases rank by at most one after augmentation. Signs handle OR.

Here size $L$ counts literal leaves including placeholders. Call a subtree local if all its variables lie on one side. Give local trees width one and charge zero. At mixed XOR take componentwise maxima. At mixed products with a local operand inherit the other pair (either if both local). At products of two mixed trees add widths and charges, or keep one pair and add $\log R$ of the discarded tree to its charge. For width $w$ and charge $e$,
$$ R\le 2^e(4L/w)^w . $$
Indeed $1\le w\le L$ and $(4L/w)^w$ increases on this range by differentiation. At XOR the uncharged bound per leaf for each child increases weakly on raising its size first to $L$ then width to $w$, paying for addition. Local multiplication fits the size increment since the slope in $L$ is at least one. Added widths use weighted geometric versus arithmetic means, and the paid discard follows from the product rule.

Balance only the array bits, placing $n$ on each side. If $b$ first-array bits lie on the left, the average number of separated pairs over all shifts is $(b^2+(n-b)^2)/n\ge n/2$. Fix a maximizing shift and all unseparated pairs consistently. The remaining matrix is an identity up to permutation. Thus any such cut certifying $w\le n/(4\log n)$ and $e\le n/8$ forces
$$ L\ge (w/4)2^{3n/(8w)}\ge L_0=n^{5/2}/(16\log n) $$
for large $n$, by differentiation. Cuts may differ between certificates.

**Protocol theorem.** Alice has $m$ blocks with odd XOR of $g$-answers and Bob even. A strong leaf names a block with unequal answers and an input coordinate differing there. Use deterministic binary protocols, each player branching on their own input at their nodes. Suppress unreachable branches. Transcripts define rectangles by successive intersections on just one side. Choose a frontier partitioning leaves into subtrees, each committed to a single block $i$ for all its leaves. Individual leaves always suffice.

Use the uniform law on outer profiles on each side and independent uniform inputs in each specified fiber of $g$. For a frontier rectangle $A\times B$ let $a,b$ be its two marginal masses. Let $a^*,b^*$ be their enlarged masses after allowing arbitrary replacement of block $i$ **within its fiber** before testing membership. Define
$$ \Lambda=\sum_{frontier} a^* b^*\ge1 . $$
Commitment before inspecting that block gives one. More generally if every nonempty section in it has relative density at least $2^{-h}$, then $\Lambda\le2^{2h}$ since $\sum ab=1$.

For every outer edge (profiles differing just at $i$), fix all other blocks separately on each side within their fibers. The remaining protocol separates the two $g$-fibers, returning coordinates in $i$. Suppress unary nodes. Its interpolating tree has OR at Alice nodes, AND at Bob nodes, and the literal true on Alice's section and false on Bob's at each leaf. The literal exists since the product rectangle differs throughout at the named bit. Induction gives one on Alice's inputs and zero on Bob's, since at an Alice node her side splits and Bob's is unchanged, and conversely. This computes $g$ up to complement.

Assume each such tree admits the inner certificate above. Then the full protocol has at least
$$ \boxed{m^2 L_0/\Lambda} $$
leaves. In fact it suffices that the certificate holds on a fraction $\rho$ of uniform edges with independent conditional fillings, at cost of a factor $\rho^2$.

To prove it, for a frontier subtree with $s$ leaves put $v=\min(s,L_0)$. On a good filled edge the sum of $v$ over reached frontier subtrees is at least $L_0$ since there are at least that many surviving leaves. All reached subtrees name the edge direction. For a fixed direction, match odd profiles to even by flipping that bit. The probability of reaching this rectangle when both varying blocks are allowed their whole fibers is the average of the two section-existence probabilities multiplied, using independent fillings. It is at most $\sqrt{a^* b^*}$ by Cauchy and probabilities bounded by one. Averaging the direction contributes $1/m$. Hence
$$ \rho m L_0\le\sum v\sqrt{a^*b^*}
 \le (L_0\sum s)^{1/2}\sqrt{\Lambda}. $$
For $m=n$, $\rho$ constant and $\Lambda=O(1)$ this is $\Omega(N^{9/4}/\log N)$ on $N=m(2n+\log n)$ bits.

Full XOR gates in the **formula** model do not automatically give this strong protocol. For an actual full-basis formula for XOR of the blocks, plug constants for all but one and simplify away constant operands and unary gates. If for each block some such simplification meets the certificate, disjoint leaf labels give $mL_0$. This too is superquadratic e.g. for $m\asymp n^{1/4}$. Unrestricted shifted equality itself has $O(n^2)$ leaves by XOR of shift tests gated by their mutually exclusive controls. The outer XOR can simply add these costs. Nor does the protocol theorem bound $\Lambda$ for arbitrary early probes. For comparison, for any nonzero real matrix on opposite inputs of an $N$-bit function the squared operator norm divided by the largest squared norm masked to a differing coordinate is at most $N^2$. Partition by first difference, a direct sum over agreeing prefixes of submatrices of that mask, then use the triangle inequality.

## 4 · First-stop charging on a long comb

Use arbitrary independent bits of means $p_i$. Write $v(x)=x(1-x)$,
$d_i=v(p_i)\Pr_{-i}[f(0)\ne f(1)]$ for change in bit $i$, and $I=\sum d_i$. Put
$$ \varphi=(1+\sqrt5)/2,\quad \beta=1-\log\varphi,\quad
 q=1/(1-\beta),\quad \eta=\varphi/\sqrt5,\quad F=v^\eta . $$
We use $1/4<\beta<1/2$, $\eta<3/4$, $q\eta>1$ by $\varphi^7<32$, $\varphi^2>2$ and $\eta>5/7$. Here trees are De Morgan, with signs pushed to literals. Free XOR would contradict a read-one power bound by fair parity.

**Independent join.** For $x,y\in[0,1]$,
$$ (yF(x))^q+(xF(y))^q\le F(xy)^q . $$
For $0<xy<1$ set $u=(1-x)/(1-xy)$, $w=(1-y)/(1-xy)$, $b=q(1-\eta)$, $s=\varphi b=q(2\eta-1)$. Dividing by the right side gives
$H=u^s(1-w)^b+w^s(1-u)^b$.
On the square boundary this is at most one. Multiplying the two interior stationarity equations gives odds product $\varphi^2$. On that curve use odds $\varphi\exp(l),\varphi\exp(-l)$ with $l\ge0$ by symmetry. The ratios of positive to absolute negative terms in the two partial derivatives multiply to one. Since $u$ increases and $w$ decreases the derivative along the curve has sign of the first log ratio
$$ (2s-1)l-(s-b)\ln\frac{1+\varphi\exp(l)}{1+\varphi\exp(-l)} . $$
Divided by $l>0$ this strictly increases, since the displayed logarithm starts at zero and its derivative $u+w$ decreases with derivative $(u-w)(1-u-w)<0$. No positive stationary point can maximize. At zero $u=w=1/\varphi$ and $H=2\varphi^{-q}=1$. Deterministic products are immediate.

Consequently disjoint-input AND and OR combine bounds $I_j\le K F(E f_j) S_j^\beta$ with the same $K$ and added sizes, by Hölder with conjugates $q,1/\beta$ and independence of pivotal events from the opposite child. Complement uses symmetry. This proves the read-once bound with $K=1$ by $v\le F$. Sizes can count constant placeholders.

Define the directed sensitivity
$$ W_f(X)=\sum_i \Pr[X'_i\ne X_i\mid X]\,[f(X)\ne f(X\mathbin{\oplus} e_i)] $$
with independent copy $X'$. Then $E[W_f [f=c]]=I$ for either output $c$, by counting each changing edge from that endpoint. For read-once trees and fixed integer $R>1/\beta$,
$$ \|W_f\|_R\le K_R S^\beta . $$
Here is an elementary moment induction.

Fix a large integer $M$. For $S\ge M$ mark bottom up whenever the unmarked accumulated leaf count reaches $S/M$, resetting at each mark. Include the root and close under least common ancestors. There are at most $2M+2$ included vertices, since at most $M$ marks consume disjoint mass and extra branching vertices have at least two children in the compressed tree. Isolate included vertices. The remaining at most $4M+4$ connected components have fewer than $S/M$ original leaves and at most one hole below each by the closure. For each take the sum of sensitivities with that hole fixed both ways (one term without a hole), dropping constants when counting size. Components without original leaves contribute zero. Count included leaves singly too. The resulting variables $Y_j$ are independent since labels do not repeat. Their sum dominates $W_f$ pointwise by following the unique flipped leaf, using the actual hole value. With $s_j$ the original leaf counts, $\sum s_j=S$, $s_j\le S/M$ and there are at most $10M$ terms. Thus $E Y_j\le4s_j^\beta$ and by induction $\|Y_j\|_R\le2K_R s_j^\beta$.

For $U=\|\sum Y_j\|_R$, telescope powers of partial sums using
$(x+y)^R\le x^R+2^R(x^{R-1}y+y^R)$ for nonnegative arguments by the binomial expansion. Independence gives
$$ U^R\le 2^R\{4(10M)^{1-\beta}S^\beta U^{R-1}
 +(2K_R)^R S^{R\beta}M^{1-R\beta}\}. $$
Choose $M$ so the second coefficient including $2^R$ is at most $K_R^R/4$, then $K_R$ large enough to exclude $U>K_R S^\beta$ and handle $S<M$ by $W\le S$.

**Spine theorem.** Follow any root-to-leaf path. Each side expression is a chip which may stop evaluation by returning the absorbing value for its gate. Include the final leaf as a permanently stopping chip returning its own bit. Suppose each chip separately is read-once. Reuse between chips is arbitrary. Then
$$ I\le K_8 S^\beta $$
independent even of the number of chips. For every changing edge orient toward the endpoint stopping earlier, breaking ties arbitrarily. At that endpoint its first stopping chip changes, since a common earlier stop would give equal outputs. In a tie only the final leaf can give unequal outputs. Each oriented endpoint has exactly its edge mass in the directed expectation. With $P_j$ the first-stop probabilities,
$$ I\le\sum_j E[W_j[\text{first}=j]]
 \le K_8\sum_j s_j^\beta P_j^{7/8}\le K_8 S^\beta $$
by Hölder and $7/8\ge1-\beta$. In particular the induced repetition tree of any label is a comb after suppressing unary nodes. Simultaneous alignment along the path is a genuine restriction. For $k$ growing, no such comb beats $S^\beta k^{1-2\beta}$ even up to a growing factor. The power of size is necessary already for a read-once complete NAND tree on bits of mean $1/\varphi$. One level preserves this mean and multiplies influence by $2/\varphi=2^\beta$.

## 5 · Biased stops and a polynomial read cost

To insert many independent spine modules into a tree one needs the output factor back. With read at most $k\ge1$ in a module we prove
$$ \|W_f\|_4=O(k^{1-\beta} S^\beta),\qquad
 I=O(k^{1-\beta} S^\beta F(Ef)). $$
Use chips as above and let $p_j$ now denote the unconditional probability of a stopping value in chip $j$, one at the final leaf. For nonnegative functions $Z_j$ of chip inputs,
$$ E\prod Z_j\le\prod(E Z_j^k)^{1/k}. $$
Integrate one bit at a time using Hölder on its at most $k$ incident functions, padding with ones. Replacing each incident function by its conditional $k$-norm removes that bit and iterating proves the inequality. Thus a prefix passes with probability at most $\exp(-\sum p_j/k)$.

Group consecutive chips until the sum of $p_j$ reaches $k$, then restart, allowing a short final group. In each group $\sum p_j\le2k$. Write $T=(S/k)^\beta$. We claim
$$ \left\|\sum_{group}W_j\right\|_8=O(kT). $$
First $E W_j\le 2K_{64}s_j^\beta p_j^{63/64}$ by the directed identity and Hölder, so their total expectation is $O(kT)$ by $63/64>1-\beta$. Truncate to $Y_j=\min(W_j,T)$. At argument $1/(kT)$ the exponential moment of the sum is bounded by
$$ \prod_j (E\exp(Y_j/T))^{1/k}
 \le \exp((\exp(1)-1)\sum E Y_j/(kT))=O(1) $$
by the chord on $[0,1]$. This gives the claimed eighth norm for truncated terms by the exponential series. Each tail has eighth norm at most
$$ \min(K_{64}s_j^\beta,K_{64}^8 s_j^{8\beta}/T^7)
 \le O(T)\,ks_j/S $$
using the first estimate for $ks_j/S\ge1$ and the second otherwise, since $8\beta>1$. Summing proves the claim.

Pointwise a changing flip changes some reached chip, by comparing the two evaluations until first divergence. Thus $W_f$ is bounded by the sum of group totals gated by reaching the group. Group $h$ counting from zero is reached with probability at most $\exp(-h)$, so its fourth norm contribution is $O(kT\exp(-h/8))$ by Hölder. Sum and apply the directed identity at the rarer output of probability $u$, using $u^{3/4}\le 2^\eta F(Ef)$. This proves both assertions. Loop 4's independent join now handles any disjoint-input De Morgan tree over such modules. In particular logarithmic read costs only a power of log even with linear branching depth in each module.

**A stopping-rule barrier.** Suppose a top-down proof assigns a per-variable mass $V(j)>0$ for $j$ copies, and whenever a fragment sees an already exposed label requires its internal mass to be at most a fixed $\lambda<1$ times the original allocation to its leaves. Allocations are nonnegative and sum to $V(j)$. Isolate an upper singleton occurrence in a comb, leaving the other $j-1$ copies below in one fragment. The identical rule for every $j$ requires $V(j-1)\le\lambda V(j)$, hence exponential growth. Even requiring the loss only for sufficiently large $j$ has the same consequence. A polynomial mass cannot justify that uniform old-bit step. This does not obstruct the first-stop argument. Arbitrary read patterns, including combs requiring incompatible paths, remain unsettled here.

## 6 · Footprint entropy for threshold addressing

Let $u=2^t$, $m=\lceil u/t\rceil$. All inputs are independent fair bits. Address $u$ data bits by $t$ blocks each with $m$ triples and address bit $\bigoplus_i x_i y_i z_i$. Allow free common signals, affine in all $x$ given the pairs $(y_i,z_i)$, with arbitrary pair-dependent offsets and no data access. In a fixed order each coefficient column is affine in its own pair given earlier pairs, with no later dependence. Signal $i$ has at most $b_i$ nonzero coefficients per block for every realization. Predict by XOR of terms each an arbitrary table selected by common signals on at most $1\le a\le t/8$ parity or real threshold occurrences with fixed slopes on original inputs. Charge $W$ summed support sizes per occurrence. Constants can be folded into tables, combining empty terms into one.

Set $H=\log m$, $f(0)=0$, $f(v)=v\log(\exp(1)/v)$ for $0<v<1/2$, and $f(v)=2$ above or at half. For integer $1\le r\le m^{1/3}$ assume in each block
$$ 2+\sum_i f(32rb_i/m)<rH/2. $$
At any fixed positive absolute sign correlation we obtain
$$ W=\Omega\left(u^{5/2}/(\sqrt a\, t^2 r^{3/2})\right). $$

Append to the block coefficient matrix a row of $y_i z_i$. The four options per column sum to the last unit $e$. For any fixed deletion of at most $m/1024$ columns freeze all omitted and outside pairs first. Expose retained pairs in order. A column is new if no sum of at most $2r$ earlier retained columns represents it. If $n\ge m/32$ are new, their $r$-subset sums are distinct by the last index of a collision after cancelling overlaps. A uniform such sum has entropy $\log\binom nr\ge r\log(n/r)>rH/2$ for large $m$ by the product formula. Each signal bit has probability at most $rb_i/n$ of being one by expected touches. Its entropy is at most the corresponding nondecreasing $f$ by $-(1-p)\ln(1-p)\le p$ and the one-bit bound. Joint entropy is at most the sum since the expected log ratio of product marginals to joint law is nonpositive by concavity of log on the joint support. The extra bit costs at most one, contradicting the hypothesis.

Until $e$ has a representation of length at most $8r$, at least one option must be new, since four short representations would sum to it. Conditional success probability is thus at least $1/4$ by triangular dependence and independence, counting automatic successes after representation. Iterating conditional expectations of two to the negative success count gives failure probability at most $2^{m/32}(7/8)^{m-m/1024}$. Union over all blocks and at most $2^{10m/1024}(1+2^{-10})^m$ deletions per block by binomial expansion still costs $2^{-\Omega(m)}$. This simultaneous event allows adaptive removal. Repeatedly delete supports to obtain $b=\lfloor m/(8192r)\rfloor$ disjoint representations per block.

Condition on good pairs and a uniform coset of these directions in $x$. The direction coordinates are independent fair bits. Common signals are frozen, addresses are shifted block parities and each original input in $x$ is constant or a signed literal, preserving thresholds. Leave one uniform direction per block live independently and fix the rest fairly. Given data, a threshold touching $F$ direction coordinates survives (is nonconstant) with probability $O(\sqrt F/b)$. Orient its inputs to monotonicity. Compare all-high and all-low live endpoints. Their densities relative to uniform on touched coordinates are $\prod_j(1\pm S_j/b)$ by averaging the live position, where $S_j$ sums the $F_j$ touched oriented fair signs in block $j$. Each variance is $\prod_j(1+F_j/b^2)-1=O(F/b^2)$ since $F\le tb$ and $t/b=o(1)$. Cauchy bounds the difference of threshold means as claimed.

Call a term heavy if surviving thresholds jointly touch more than $h=\lfloor t/8\rfloor$ live bits. Now let $F$ sum threshold direction supports per term. For $F<ctb$ this event costs at most $(F/b)^{h+1}/(h+1)!\le u^{-4}$ by summing block hit products, with small absolute $c$ (integrate ln to bound factorial). Otherwise expected survivors are $O(\sqrt{aF}/b)=O(\sqrt a F/(b\sqrt{tb}))$ by Cauchy. Assume $W\le u^3$ or done. Expected survivors in heavy terms thus total $O(1+\sqrt a W/(b\sqrt{tb}))$ since disjointness bounds summed supports by $W$.

Given the restriction except data, light terms together need $o(u)$ bits as one polynomial of degree $\le h+a$ in live bits (all thresholds use at most $h$ variables together and parities are affine). Indeed $\sum_{j\le t/4}\binom tj\le(4/3)^t3^{t/4}$. Each heavy term needs $O(t)$ bits for index, statuses and parity shifts plus $O(t)$ per survivor as fixed slopes give at most $u+1$ cuts. Fixed fields and a count suffice. Target tables are uniform by address permutation. Each decoded table attains absolute correlation above fixed $\gamma>0$ with probability at most $2\exp(-u\gamma^2/2)$ by exponential Markov on independent signs and $\cosh x\le\exp(x^2/2)$ by series. Union over lengths below $c_\gamma u$ makes this negligible. Restrictions average to the original law before discarding exponentially rare failures, so taking $\gamma$ half the required correlation forces expected length $\Omega(u)$. Substitution gives the bound.

For $\lfloor m^{1/3}\sqrt H\rfloor$ signals with $b_i\le m^{2/3}$, $r=\lceil m^{1/3}/H^3\rceil$ gives sum $O(r\sqrt H\log H)$ and $W=\Omega(u^2 t^{5/2})$ even at maximal arity. Better, take $r=\lceil m^{1/3}2^{-\sqrt H/128}\rceil$. The sum divided by $rH$ is at most $32(1/128+O(1/\sqrt H))$, giving $W\ge u^2 2^{\Omega(\sqrt t)}$.
