# Seam 79F · Small formulas, cubic restrictions and read-two influence

$\log=\log_2$. Formula size counts variable leaves with multiplicity. Constants and negations are free. $B_2$ allows every binary Boolean gate. De Morgan allows AND, OR and literal negation. A read bound counts occurrences after expanding all sharing. Payloads $P$ are in $\mathbb F_2^N$. Degree refers to the squarefree polynomial over $\mathbb F_2$ unless specified. Uniqueness follows by evaluating in increasing support size and subtracting proper-subset coefficients. $\mathrm{RM}(d,N)$ means degree at most $d$.

**Results.** Linear-size $B_2$ formulas have linear-dimensional constant flats. Shell collisions handle shared cubic tags with De Morgan cores. The sharp read-two influence exponent is $1-\log\varphi$, $\varphi=(1+\sqrt5)/2$.

### Tree cut used in both arguments

After constant propagation count ordinary leaves, excluding a possible hole (a formal child input). In a binary piece with $s\ge2$ ordinary leaves descend into a heavier child while the current size exceeds $2s/3$. The first subtree at or below this threshold has size in $[s/3,2s/3]$. Remove it leaving a hole. If two holes remain, separate the gate at their least common ancestor as a bare connector, leaving its two child pieces and the part above with one hole. Discard empty identities, retaining necessary unary operations. This gives at most four nonempty pieces of size at most $2s/3$, each with at most one hole, assembled by substitution and bare gates. The remainder itself has size at most $2s/3$.

Recursing until size $\le K$ gives at most $1+9L/K$ pieces for $L$ initial leaves. Charge each split $1/s$ per leaf. Along any leaf path the charges sum to at most $3/K$ by geometric decrease of sizes, and a split adds at most three pieces. For $K=1,L\ge1$ the depth is at most $\lceil\log_{3/2}L\rceil$.

## Loop 1 · A flat for every small $B_2$ formula

**Theorem 1.** For $N\ge1$, $L\ge0$, put $K=\max(2,\lceil80L/N\rceil)$ and $J=\max(1,\lceil48L/N\rceil)$. Every $L$-leaf $B_2$ formula on $N$ bits has a constant affine flat of dimension at least
$$
                 \tfrac12 N K^{-(J-1)}-2. \tag{1}
$$
In particular the dimension is linear for $L=O(N)$ and $N^{1-o(1)}$ for $L=o(N\log N/\log\log N)$. No degree restriction is needed.

**Proof.** Normalize nonconstant formulas by propagating constants and suppressing projections. Every essential binary gate is XOR up to negations or AND up to input/output negations. Indeed truth tables with one or three ones are of the second kind, and a balanced essential gate is XOR or its complement.

Cut into size-$\le K$ pieces as above. For each piece $T$, each distinct ordinary variable $i$ occurring in it, let $b_i$ be the probability over fair independent other variables that **some** hole value makes $i$ pivotal (flipping it changes $T$). Write $m_i$ for the multiplicity and $D=\sum_{T,i}(m_i-b_i)$. Two facts use the same deficit.

1. On $n$ currently free variables and $R$ pieces there is a constant flat of dimension at least $n-3D-2R$. Sample one fair global assignment. Within each piece temporarily fix its locally repeated variables accordingly. Mark them and each remaining local variable whose new pivotal probability (still allowing either hole value) is at most $2/3$. The expected number of marks with piece multiplicity is at most $3D$, since each repeat costs at least one deficit unit and for singletons the mean new probability is $b_i$. Choose a realization with at most $3D$ marks and globally fix their union accordingly.

   Before the latter union fixing, in each piece the unmarked variables occur once. No nonlinear gate can have an unmarked variable on each side. Indeed take the side without the hole. For an unmarked variable on the other side to be pivotal with probability $>2/3$, the hole-free side must attain its propagating value with probability $>2/3$. The pivotal probability of any variable inside that side for its own output is then $<2/3$, by pairing the two endpoints of each flipping edge and charging the minority endpoint. A flip preserving that side's value cannot affect the piece for either hole value, a contradiction.

   Thus after the union fixing, for each fixed hole value the piece is affine in the remaining variables. This follows gate by gate since every nonlinear gate has a constant side for that hole value. Kill the linear parts for both hole values by at most two homogeneous equations per piece. Every transfer and hence the whole output is fixed.

2. Thin each variable independently with retention probability $p=1/K$, assigning every other variable an independent fair bit. There is a restricted formula with expected size at most $pL-pD/4$. With $u$ local variables the event that just variable $i$ survives has probability $p(1-p)^{u-1}\ge p/4$, since $(1-1/K)^{K-1}\ge e^{-1}$. On this event the local formula becomes a binary function of $i$ and the hole, so uses at most one $i$ and at most one hole, and needs $i$ with probability $b_i$. Relative to keeping all surviving occurrences this saves $m_i-b_i$ in expectation there. These events are disjoint within a piece. Across pieces savings add by linearity, since simplification never duplicates a hole.

Iterate thinning, recutting the resulting formula each time. At stage $j$ write $L_j,n_j,D_j$ for the random size, number of free coordinates (including unused ones) and deficit. Then $\mathbb E n_j=p^j N$, $B_j=p^{-j}\mathbb E L_j$ satisfies $B_j-B_{j+1}\ge p^{-j}\mathbb E D_j/4$ by fact 2, so $\sum_{j<J}p^{-j}\mathbb E D_j\le4L$. Choose $j<J$ with $p^{-j}\mathbb E D_j\le4L/J$. By fact 1 the expected available dimension is at least
$$
       p^j(N-12L/J-18L/K)-2\ \ge\ p^jN/2-2.
$$
Some realization suffices. Constant formulas require no pieces. This proves (1).

As a finite check, on all essential read-once five-input tables with last input a hole, counts by number of variables above the $2/3$ threshold are $(17528,27584,11040,672,122)$. Every mixed second difference between such variables vanishes for both hole values. Identifying and fixing the first two inputs gives 152 distinct tables, with counts $(52,72,28)$.

**Cubic consequence.** For degree $\le3$ the cubic part in fixed basis coordinates on $a+V$ is independent of $a$, by expansion. Thus the direction in (1) reduces the degree to at most two on **every** coset, also for its homogeneous cubic part alone. Given any prescribed base in $N$-space, a further restriction through it retains at least $\lceil\dim V/2\rceil-1$ dimensions and freezes the output. In fact, for $m\ge1$ quadratics on $d$ dimensions, $q(u+v)+q(u)+q(v)+q(0)$ is alternating bilinear by expansion. After $j$ directions, mutual orthogonality with these directions for all forms costs at most $mj$ linear equations. Extend outside their span while $d-mj>j$. On the resulting $\lceil d/(m+1)\rceil$ dimensions the quadratics are affine, so at most $m$ further equations freeze them. One can also freeze formulas simultaneously by taking the union of the local constraints in the proof of (1), replacing $-2$ by $-2m$ for $m$ formulas and using their total size.

For $C=Q+\sum_{i=1}^s\ell_i Q_i$ with quadratic-or-lower $Q,Q_i$ and affine $\ell_i$, let $r$ be the rank of the linear parts of the $\ell_i$. Killing those parts first gives a constant flat through any prescribed point of dimension at least $\lceil(N-r)/2\rceil-1$, including $s=O(N^{1-\epsilon})$ for fixed $\epsilon>0$. A single difference $\Delta_a C(P)=C(P+a)+C(P)$ always has degree at most two for a cubic, but freezing it need not reduce the degree of $C$ on that flat. For $C=x_1x_2x_3+x_4x_5x_6$, $a=e_1$, take $x_2=0$. Even the identically zero difference leaves the second product intact.

## Loop 2 · Dense cubic size and trace flats

**Theorem 2.** Put $M=\binom N3$. Both the maximum minimum leaf size in $\mathrm{RM}(3,N)$ and the minimum size for a uniformly random member with probability $1-o(1)$ are
$$
                    (1+o(1))M/\log N. \tag{2}
$$
For $N\ge3$ multiplying parities on three balanced parts gives $\Theta(N^3)$ terms at exact size $N$, since each variable must be read.

**Proof.** There are at most $(128N)^l$ normalized formulas with $l\ge1$ leaves by encoding a binary tree with fewer than $2l$ shape bits, 16 choices per internal gate and $2N$ per leaf. Include two constants separately. Dividing the sum up to $(1-1/\sqrt{\log N})M/\log N$ by at least $2^M$ gives $o(1)$.

For the upper bound group the **least** index of each ordered triple $i<j<k$ into consecutive blocks of width $b=\lfloor2\log N-3\log\log N\rfloor$ for large $N$. For each block and pair $j<k$ record the subset $U$ of block indices $i<j$ with coefficient one. Combine all pairs with identical nonempty $U$ into
$$
                  (\bigoplus_{i\in U}P_i)\cdot
                  (\bigoplus_{(j,k)\ {\rm recorded\ for}\ U}P_jP_k).
$$
All first factors together cost $\le\lceil N/b\rceil b2^b=o(M/\log N)$. Each pair can meet at most $(j-1)/b+1$ blocks (indices start at one), so second factors cost $\le2M/b+2\binom N2$. Lower degrees cost $O(N^2)$. No subexpression is shared.

**Flat obstruction.** On a fixed $t$-space the cubic coefficient vector is uniform, by extending a basis and substituting inverse linear coordinates. Translations do not affect it. Thus the probability of **any** affine $t$-flat of degree $\le2$ is at most $2^{Nt-\binom t3}$ by counting ordered bases crudely. This tends to zero at $t=\lceil3\sqrt N\rceil$.

**Trace family.** In any binary field of dimension $n$, $C_n(x)=\operatorname{Tr}(x^7)$, where $\operatorname{Tr}(u)=\sum_{i=0}^{n-1}u^{2^i}$, has degree $\le3$ since $x^7=x x^2 x^4$ and squaring and the trace are linear. Take an element $\alpha$ of degree $n$. Such an element exists since elements of smaller degree lie in subfields of dimensions $j\mid n$, $j\le n/2$ (by the tower law), hence among roots of $X^{2^j}-X$, numbering in total less than $2^n$. Put $U=\langle1,\alpha,\ldots,\alpha^{d-1}\rangle$, $1\le d\le n$. Every seventh power from $U$ is spanned by powers through $7(d-1)$. Solve
$$
      \operatorname{Tr}(\gamma^7\alpha^j)=0,\quad 0\le j\le7(d-1).
$$
If $3(7d-6)<n$, a nonzero $\gamma$ exists. The product of one plus each left side is one at zero and has degree $<n$, so has even weight by summing each monomial. If $3\nmid n$, already $7d-6<n$ suffices by solving linearly in $\gamma^7$, since $2$ has order three mod seven and raising to seven permutes the nonzero elements (invert the exponent modulo $2^n-1$). Thus $\gamma U$ is a linear zero space of dimension $\Omega(n)$ asymptotically, in every basis.

For an exact finite minimum, let $A_0$ be the two constant tables, $A_1$ the literals and obtain $A_s$ for $s\ge2$ by combining $A_j,A_{s-j}$ ($1\le j\le s/2$) with AND, OR, XOR and their complements, deleting all earlier tables. This is exact by an optimal root split and closure under complement. In polynomial basis modulo $X^4+X+1$ (no linear or irreducible quadratic divisor), bit $x$ of the $C_4$ table is its value on the integer-coded coefficients of $x$, constant term first. Table $38204$ first occurs at six leaves, with $|A_1|,\ldots,|A_6|=(8,60,456,2474,10624,24184)$. For bits $a,b,c,d$ in increasing order a witness is
$(\neg c\wedge(\neg d\vee b))\oplus b\oplus(\neg d\vee\neg a)$.
Neither an exact general trace minimum nor an $O(n\log n)$ formula follows from a multiplication circuit. Fan-out must be paid for on unfolding.

## Loop 3 · Shared payload information without flat restrictions

**Theorem 3 (shell collision).** Let $X$ have any law, $P\in\mathbb F_2^N$, and $F_v(X,P;y)$, $1\le v\le Q$, $y\in\{0,1\}^2$, obey for all distinct $P,P'$
$$
  \sum_{v,y}\Pr_X[F_v(X,P;y)\ne F_v(X,P';y)]\ \ge\ \lambda>0. \tag{3}
$$
Each $F_v$ may be any function of $X,y$, a common tag $H(P)$ with at most $2^b$ values, and De Morgan cores $G_{vu}(X,P;y)$ with, for each fixed $X,y,v$, $\sum_u\sqrt{L_P(G_{vu})}\le\sqrt{AN}$. Here $A\ge0$ and only payload leaves are charged. For every integer $1\le r\le N$,
$$
        \binom Nr>2^{b+1}\quad\Longrightarrow\quad
                   16Qr\sqrt{A/N}>\lambda. \tag{4}
$$
This includes different tags per piece by concatenation. Tags may include a whole response table indexed by $X,y$ if its **joint** image size is charged.

**Proof.** For a bit $g$ on fair payloads let $J(g)$ sum the flip probabilities. A De Morgan formula of size $l$ satisfies $J(g)\le\sqrt l$. Indeed partition ordered zero/one input pairs by descending the formula, choosing at AND a zero child using only the zero endpoint and at OR a one child using only the one endpoint (fixed tie order). Each leaf rectangle has adjacent pairs forming a matching in its literal coordinate, hence at most the square root of its area. Cauchy gives $2^{N-1}J(g)\le\sqrt{l|g^{-1}(0)||g^{-1}(1)|}$. For uniform $P$ and independent uniform weight-$r$ mask $D$, flip in random order. At each step the current point is uniform conditional on the ordered mask. The probability of a change between endpoints is at most $rJ(g)/N$.

Define $\rho(P,P')$ by summing core disagreement probabilities over $v,u,y$, averaging over $X$. It satisfies the triangle inequality. The mean of $\rho(P,P+D)$ is at most $4Qr\sqrt{A/N}$. If (4) fails with the stated shell size, some center has at least half its shell at distance strictly below $\lambda/2$, by Markov. Two such points have equal tags, giving left side of (3) at most their distance $<\lambda$, impossible.

**Exact scope for addressing.** Let $N=2^k$ with $k$ large, $c(X)\in[N]$ with positive fiber probabilities, and a tree computing $P_{c(X)}$ cut into $Q$ pieces with at most two holes each. Pad unused holes. Put
$$
 S=N2^{-h},\quad \lceil22\log k\rceil\le h\le k-1,\quad
 Q\le\max(1,12L_f/(wS)),\quad w\ge c_w N/k^2,\quad
 Q_0=c_0 2^{2h}/k^{42}
$$
with fixed $c_w,c_0>0$. For every $P,P'$ and $v$ suppose $B_v=\{X:\exists y,\ F_v(X,P;y)\ne F_v(X,P';y)\}$ obeys
$$
        \Pr(B_v\mid c(X)=i)\le3\Pr(B_v)+1/(2Q_0) \qquad(i\in[N]). \tag{5}
$$
When $Q\le Q_0$ this implies (3) with $\lambda=1/6$. Choose a differing coordinate $i$. On its fiber a deepest changing piece has unchanged hole inputs, so the $B_v$ cover that fiber. Summing (5) proves the claim.

For uniform $X\in[N]^k$ and a uniform balanced labeling into $N$ equal fibers, fix a dictionary of $\le2^{Sk^{14}}$ sets per **integer** $h$ before sampling; w.h.p. (5) holds simultaneously for all sets, fibers and integer scales. *(v2: P3 fixed.)* For a set of density $u$ and fiber size $m=N^{k-1}$ the count $Z$ obeys $\mathbb E 2^Z\le(1+u)^m$ by expanding $\prod(1+\mathbf1_j)$ (joint hits $\le u^j$ without replacement). Markov gives failure probability $\le 2^{-m/(2Q_0)}$ since $1+u\le 2^{3u}$. Union bound over sets, fibers and scales suffices. This only verifies (5). The cut budget and mixing for other generators require separate verification.

For $A>0$ take $T=\sqrt{N/A}/(96r)\ge 4c_0 k^2$ and
$h=\min(k-1,\lfloor\log(k^{21}\sqrt{T/c_0})\rfloor)$.
Require the cut budget at this scale. In the branch $Q\le Q_0$ require (5), the core bound and $\binom Nr>2^{b+1}$. Here $h\ge\lceil22\log k\rceil$ since $k^{21}\sqrt{T/c_0}\ge2k^{22}$. Then $Q\le Q_0\le T$ contradicts (4), forcing $Q>Q_0\gg1$. Consequently
$$
 L_f=\Omega\!\left(\min\left\{\frac{N^3}{k^{44}},
            \frac{N^{9/4}}{A^{1/4}\sqrt r\,k^{23}}\right\}\right), \tag{6}
$$
by $L_f\ge wS Q/12$ and $2^h=\Theta(\min(N,k^{21}\sqrt T))$. For $A=0$, two payloads with equal tags already rule out exact addressing at any size.

The following bounds assume the cut and mixing hypotheses, with uniform tag and core budgets at the chosen scales.

* For $A=\Theta(1)$, $O(k)$ common bits (arbitrary cubics or constantly many weight counts included) give $\Omega(N^{9/4}/k^{23})$ by a sufficiently large constant $r$.
* For $A=\Theta(1)$, $O(1)$ arbitrary additional bits **per piece** still give $\Omega(N^{17/8}/k^{91/4})$. Take $r=\lceil C N^{1/4}/\sqrt k\rceil$. Under $Q\le Q_0\le T$ the tag length is $O(k)+O(N^{1/4}\sqrt k/C)$, whereas $\log\binom Nr\ge r\log(N/r)$ by the product formula. Choose $C$ sufficiently large.
* A general formula cut only gives average payload size $\le L_f/Q$, potentially $O(N^2/Q)$ at quadratic size. Even one small payload formula for **each fixed address** need not give one short common tag. For example the joint response of $P_{c(X)}$ has $2^N$ possibilities although each slice uses one leaf. Thus neither (1) nor (6) settles unrestricted addressing.

## Loop 4 · Read-once moments and independent transfers

For independent bits of biases $p_i\in[0,1]$ write $v(p)=p(1-p)$,
$$
 W_f(x)=\sum_i \Pr[X_i\ne x_i]\,\mathbf1[f(x)\ne f(x+e_i)],\qquad
 I(f)=\sum_i v(p_i)\Pr[f(X_{-i},0)\ne f(X_{-i},1)].
$$
Conditioning on the other bits shows $I(f)=\mathbb E[W_f\mathbf1_{f=c}]$ for either $c=0,1$. In particular $\mathbb E W_f=2I(f)$.

Set $\beta=1-\log\varphi$, $q=1/(1-\beta)$, $\eta=\varphi/\sqrt5$, $a=q\eta$, $b=q(1-\eta)$, $s=a-b=q/\sqrt5$. Then $0<\beta<1/2$, $1/2<\eta<3/4$, $0<b<1<a$, $\eta+\beta>1$. Indeed $\sqrt5/\varphi<7/5$ and $\varphi^7=8+13\varphi<32$, hence $q>\sqrt5/\varphi$.

**Binary inequality.** For $x,y\in[0,1]$,
$$
           y^b(1-x)^a+x^b(1-y)^a\le(1-xy)^a. \tag{7}
$$
When $xy<1$ substitute $u=(1-x)/(1-xy)$, $v=(1-y)/(1-xy)$. It suffices to bound $H=u^s(1-v)^b+v^s(1-u)^b$ by one on the whole square. This holds on its boundary. At an interior maximum multiply the two critical equations to get
$uv/((1-u)(1-v))=(s/b)^2=\varphi^2$.
Parametrize this curve by $u/(1-u)=\varphi e^w$, $v/(1-v)=\varphi e^{-w}$, taking $w\ge0$ by symmetry. Along it the ratios of positive to negative derivative terms for $H_u,H_v$ multiply to one, so $dH/dw$ has the sign of the log ratio for $H_u$, namely
$$
 (2s-1)w-(s-b)\ln\!\left(\frac{1+\varphi e^w}{1+\varphi e^{-w}}\right).
$$
For $w>0$ this expression divided by $w$ is strictly increasing. Indeed the derivative of the logarithm is $u+v$, strictly decreasing since its derivative is $(u-v)(1-u-v)<0$. Hence no positive $w$ is a local maximum. At zero $u=v=\varphi^{-1}$ and $H=2\varphi^{-(s+2b)}=1$. The case $xy=1$ is immediate.

**Lemma 4.** For every read-once De Morgan tree $T$ on $m\ge1$ leaves and $1\le j\le4$ integer,
$$
              \mathbb E W_T^j\le C_j m^{j\beta}v(\mathbb E T)^\eta. \tag{8}
$$
The $C_j$ are absolute. Constants have zero moments.

**Proof.** A literal has moments $\le2v(p)$. Complementing both children and output handles OR by AND. At AND of independent children $A,B$ with means $x,y$, $W_T=B W_A+A W_B$. Assume $v(xy)>0$ (otherwise $W_T=0$ almost surely), and let $t\le1/2$ be $A$'s leaf fraction. Write
$u=yv(x)^\eta/v(xy)^\eta$, $w=xv(y)^\eta/v(xy)^\eta$.
By (7), $u^q+w^q\le1$. The two pure terms cost, relative to the proposed bound,
$u t^{j\beta}+w(1-t)^{j\beta}$, at most one by Hölder. This proves $j=1$.

For $j\ge2$ the unused fraction is at least $c(t+1-w)$ for an absolute $c>0$. If $w\ge1/2$, Young's inequality gives
$$
 u t^{2\beta}\le 2^{-\beta}(u^q/q+\beta t)
 \le2^{-\beta}(1-w+\beta t),\qquad
 w(1-t)^{2\beta}\le w-\beta t.
$$
For $w\le1/2$ use compactness including $t=0$. At zero the pure sum is $\le1/2$, and for $t>0$ it is at most $(t^2+(1-t)^2)^\beta<1$.

Induct first on $j$, then on tree size. Each mixed expectation factors as $\mathbb E[A W_A^i]\mathbb E[B W_B^{j-i}]$ for $0<i<j$. Drop the indicators and apply lower moments. After dividing by $m^{j\beta}v(xy)^\eta$ the result is at most a constant times
$$
 t^\beta\left(\frac{(1-x)(1-y)}{1-xy}\right)^\eta
 \le t^\beta(1-x)^\eta\le t+1-x.
$$
The last step uses $\beta+\eta>1$. Since $w\le x^{1-\eta}$, $1-x\le(1-w)/(1-\eta)$. Choosing $C_j$ large enough absorbs all mixed terms. This proves (8).

**Lemma 5 (independent pieces).** Assemble De Morgan pieces with zero or one positive hole using substitution and bare AND/OR gates, each piece used once, with independent private variable sets. Suppose both fixed-hole versions of piece $i$ obey $I\le K_i v(\mathbb E T)^\eta$, also for hole-free pieces. Then the whole tree satisfies
$$
               I(f)\le v(\mathbb E f)^\eta
                        b^{-1/q}\left(\sum_i K_i^{1/\beta}\right)^\beta. \tag{9}
$$
**Proof.** At a bare AND, $I(AB)=yI(A)+xI(B)$ by independence. Apply (7) and Hölder as in (8), and complement for OR. For a unary transfer $T(Y)$ let $p=\mathbb E Y$, $\alpha=\mathbb E T(0)$, $\delta=\mathbb E T(1)-\alpha\ge0$, $z=\alpha+p\delta$. The exact influence is
$$
 (1-p)I(T(0))+pI(T(1))+\delta I(Y).
$$
This uses $T(0)\le T(1)$ pointwise. For $v(z)>0$ put $h=\delta^2 v(p)/v(z)$. Then $h\le\delta$ since $v(z)\ge\delta v(p)$ by concavity (write $z$ as a mixture of $p$ and $\alpha/(1-\delta)$ when $\delta<1$). Normalize the private and child coefficients by $v(z)^\eta$. They satisfy
$$
 A=\frac{(1-p)v(\alpha)^\eta+p v(\alpha+\delta)^\eta}{v(z)^\eta}
       \le(1-h)^\eta,\qquad
 B=\frac{\delta v(p)^\eta}{v(z)^\eta}\le h^{1-\eta}.
$$
The first inequality is Jensen and total variance, the second follows from $\delta^{1-2\eta}h^\eta$ for $\delta>0$ and is trivial otherwise. Thus $b A^q+B^q\le b(1-h)+h^b\le1$ by concavity at one. Hölder with conjugate exponents $q,1/\beta$ applied to $(b^{1/q}A,B)$ charges $(b^{-1/q}K_i)^{1/\beta}$ for this piece and the child's existing cost in full. No factor accumulates down a spine. Hole-free and deterministic cases follow directly.

## Loop 5 · Sharp power exponent for unrestricted read-two

**Theorem 6.** Over all product laws and all read-two De Morgan trees of at most $S\ge1$ leaves the maximum satisfies
$$
  \Omega(S^\beta)\ \le\ \max I(f)\ \le\
                O\!\left(S^\beta(1+\log S)^{1-\beta}\right). \tag{10}
$$
In particular the limit of $\log(\max I)/\log S$ equals $\beta$ and every fixed exponent in $(\beta,1/2)$ gives a pure power upper bound. The logarithmic loss is open here.

**Proof.** Recursively split by the opening tree cut to size one, treating any existing hole as weight zero. Group variables of multiplicity two by the depth of the first split placing their occurrences in distinct child pieces. This happens by termination. Give singletons their own group. There are at most $2+\lceil\log_{3/2}S\rceil$ groups.

Fix a group of $n$ twice-read variables and condition on **all other variables**. Stop the decomposition just before its separating depth's splits. Every group variable is private to one parent piece, and these parents recombine by bare gates and unary substitutions. Earlier terminal pieces with no group variables carry zero cost. Within each parent with $m$ group variables, perform its next split. Each of at most four children now has at most one occurrence per group variable, so either fixed-hole version is read-once on at most $m$ variables after constant simplification.

For either fixed parent hole value and resulting function $T$,
$$
                 W_T\le\sum_{\rm children}\sum_{e=0,1} W_{T_{\rm child}(e)}.
$$
For each flipping bit descend to a changing piece whose substituted inputs did not change. A bare gate cannot be the last change. No independence among children is needed. By (8) and the $L^4$ triangle inequality $\|W_T\|_4\le C m^\beta$. Apply Hölder to the rarer output event to get
$I(T)\le C m^\beta\min(\Pr[T=0],\Pr[T=1])^{3/4}\le C' m^\beta v(\mathbb E T)^\eta$.
Now (9) on the independent parents gives $O(n^\beta)$ since $\sum (m^\beta)^{1/\beta}=\sum m=n$.

The conditional estimate is uniform, and averaging recovers exactly the group's contribution to $I(f)$ by the flip definition. The singleton group after conditioning is read-once and uses (8). Summing by concavity gives (10).

For the lower bound iterate $(x_1\wedge x_2)\vee(x_3\wedge x_4)$ on disjoint copies with input bias $p=1/\varphi$. Since $1-p^2=p$, the bias stays $p$ and influence multiplies by $4p^2=4^\beta$ each level. Take the largest power of four at most $S$. XOR of two disjoint such trees via $(A\wedge\neg B)\vee(\neg A\wedge B)$ also gives the exponent with exact read two. In contrast parity on $n$ inputs requires at least $n^2$ De Morgan leaves by the rectangle bound in Loop 3, excluding read two for $n\ge3$.

**Approximation.** Discard deterministic coordinates. Products of centered variance-one bits over subsets form an orthonormal basis by independence and dimension. Summing squared coefficients over subsets containing $i$ gives the expected variance conditional on all other bits, by orthogonality. Thus $I=\sum_j j W_j$ for squared level masses $W_j$. Projection through degree $d$ has squared $L^2$ error $\le I/(d+1)$ and $L^1$ error at most its square root. Thus $d=\lceil I/\varepsilon^2\rceil$ achieves both errors $\le\varepsilon$ and is $o(\sqrt S)$ for fixed $\varepsilon>0$.

In particular take any simple 3-regular graph with $m$ vertices, private bits $z,w$ per vertex and one bit per edge. Feed
$(z\wedge w)\vee((e_1\vee e_2\vee e_3)\wedge(z\vee w))$
at each vertex to a read-once De Morgan top using all $m$ blocks. This is read two with $S=7m$, regardless of expansion. On $K_4$ with top $(B_1 B_2)\vee(B_3 B_4)$ and fair bits, summing over $2^{14}$ inputs gives $I=1005/2048$ and $W_{>3}=94497/2097152$.

**Exact finite extrema.** With $n$ available variables and exactly $S=1,\ldots,2n$ literal leaves (no constants), these rows give the maxima of $2^{n+1} I$ at uniform bias, i.e. undirected boundary edges.
~~~
1    1 1
2    2 2 2 4
3    4 4 5 8 7 8
4    8 8 10 16 14 16 16 18
~~~
Start from each literal with unit usage vector, combine all smaller pairs of total size $S$ by AND and OR, add usages rejecting any entry $>2$, deduplicate (table,usage). This enumerates exactly by the root decomposition. For $n=3$ there are $6,32,96,126,200,238$ distinct tables per size and $238$ in union.

Over arbitrary product biases the maxima with at most $2n$ leaves for $n=1,2,3$ are $1/4,1/2,59/108$. The first two follow from $I\le n/4$ and literal or XOR. For three bits, 24 tables are $x\oplus yz$ up to permutations and input/output complements. Their maximum is $1/4+\max_{u,v\in[0,1]}uv(2-u-v)=1/4+8/27$ by fixing $u+v$ then optimizing at equality. For completeness the following finite upper certificate covers the other tables. For each coordinate take all pairs
$$
 (P,V)=(4(2i+j),\,4(2i+j)-2(i+\lfloor j/2\rfloor)(i+\lceil j/2\rceil)),
 \quad i=0,\ldots,3,\quad j=0,1,2.
$$
Dividing by 32 gives degree-two Bernstein coefficients of $p,v(p)$ on $[i/4,(i+1)/4]$ by expansion in $(1-t)^2,2t(1-t),t^2$. For each table and triple of pairs, sum over changing edges in direction $l$ the integer $V_l$ times the other two factors ($P_i$ for endpoint bit one, $32-P_i$ for zero). Maximum over the 107 distinct edge patterns and $12^3$ triples is $16704$, giving $261/512<59/108$ since the product basis is nonnegative and sums to one.

## Loop 6 · TRY 78X.dicksonf3 → 79F.cubicb2 · SPLIT PORT

**PORT.** Write $g=(-1)^f$, $S_f=\{\xi:\widehat g(\xi)\ne0\}$ using $\widehat g(\xi)=2^{-N}\sum_x g(x)(-1)^{\xi\cdot x}$ in $\mathbb F_3$. Characters are orthonormal by pairing, so inversion holds. For quadratics of polar rank $2r$, $|S_f|=4^r$. Indeed split off a pair of directions pairing to one, pass to their orthogonal complement (subtract the two pairings in reverse order times the pair), and repeat. This leaves $r$ independent two-bit products plus an affine part. Each product sign has four nonzero coefficients $\pm1/2$, affine addition translates support, and invertible linear changes permute frequencies.

For any Boolean $f$,
$$
           S_f+S_f=\bigcup_h S_{\Delta_h f}.
$$
The coefficient at $u$ of $g(x)g(x+h)$ as a function of $x$ is $\sum_t\widehat g(t)\widehat g(u+t)(-1)^{t\cdot h}$, nonzero for some $h$ exactly when some summand has nonzero coefficient. Thus cubic derivatives give a union of quadratic supports of known sizes, with union size at most $1+\binom{|S_f|}2$.

Every $B_2$ formula with $l$ nonlinear gates satisfies $|S_f|\le4^l$. XOR adds supports by convolution (containment), and a nonlinear gate's sign expands into four character terms in its two child bits, costing at most four times the product of child support sizes. A literal or constant has support size one, and negation preserves support. On $f=x\sum_{i=1}^r y_i z_i$ ($r\ge1$), slicing at $x=0,1$ gives $|S_f|=2^{2r+1}-1$. Each nonzero frequency on the paired variables contributes twice, and exactly one constant-frequency combination survives since the quadratic DC coefficient $2^{-r}$ is $\pm1$ modulo three. This forces exactly $r+1$ nonlinear gates, attained directly. For $C_7$ modulo $X^7+X+1$ the probe gives support 85 and derivative support counts $(1,63,64)$ at sizes $(1,16,64)$.

**STOP.** On six bits $\sum_{i=1}^3 x_i y_i+x_1x_2x_3$ has full support 64 by summing over $y$ first. In contrast the two-address-bit selector of four payloads has support 16, four address characters for each payload singleton. Both have eight derivatives of support size one and 56 of size four. Each cubic part is a product of three independent linear forms (for the selector the third is parity of the four payloads). A direction zero on all three gives an affine derivative. Otherwise a basis change on the three forms makes that direction the first unit vector, preserving the cubic part up to lower degrees, hence derivative rank two. The support unions have sizes 64 and $4(1+\binom42)=28$ respectively, by the sumset identity. Even full support occurs at linear size in every even dimension $\ge6$ by appending independent pairs. Conversely at fixed address the desired selector has singleton payload support. Support cardinality alone gives no general separation of small pieces from addressed payloads.

### Replay

`probe_seam79f.py` uses integers and fractions. On core 6 the normal and optimized baselines agree, with empty stderr. Both modes passed all 142 data mutations and all eight sampled source mutations (seed 79).

