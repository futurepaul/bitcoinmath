# Seam 19A · Periods on most cosets and pinning down to the output

## 0 · Decisions and scope

These are paper arguments. The asymptotic probability arguments, particularly §§2–5, merit independent checking. The finite probe checks identities and small cases.

* **KILL** universal coverage by the separate affine summaries of [18B §4.2](/home/futurepaul/dev/bitcoinmath-wt-seam18b/rhofloor/sketches/blueprints/seam_18b_influence_3n_slicerank/SEAM_REPORT.md). My infimum for failure on a constant fraction of fibers of **every** quotient is $c^{**}=1/2$. I get arbitrarily close from above. I do not settle the exact integer bill $\lfloor n/2\rfloor$. The result survives $2^{n-w^2}$ edits, $w=\lceil\log_2 n\rceil$. Above constant fiber dimension it even allows adding an arbitrary local quadratic for free. The extra product $t f(y)$ transfers the example to a designated derivative even when computing the XOR directly.
* **ESCALATE for checking** the growth argument below. With $(1+\epsilon)n$ ANDs one can make the **output** have degree $>\Theta(\log n)$ on every sufficiently large logarithmic-dimensional flat. This is stronger than failure to linearize a transcript. **KILL** arbitrary affine partition into quadratic or logarithmic-MC leaves as a universal Williams algorithm for every fixed $c>1$. **MUTATE** paired pinning to one query per original gate. For the explicit-leaf model the leading exponent for both tasks is $\min(c,1)$. At $c=1$ a sublinear saving larger than $\log n$ remains open.
* **KILL** polynomial group counts on explicit fixed tables even well below $3N$. **MUTATE** the claim of a full tariff obstruction. I give deterministic constructions, including a single-exponential construction of the half-exponent obstruction. They leave the $2^m/\operatorname{poly}(m)$ hereditary question open. No inference from an exponential count alone to that obstruction is valid.

The first two constructions have polynomial-time randomized samplers with success probability tending to one. I specify deterministic families by finite search in $2^{O(n^2)}$ time. This is a weaker uniformity bound than 18B's E construction. The negative coverage statements themselves need only existence. No estimator for general $3N$ influence, unconditional new circuit lower bound against a larger complexity class, or separation of P and NP is claimed.

### Contract

Use free affine forms of inputs and all earlier binary products over $\mathbb F_2$. Logs are binary unless indicated. Dimension and rank are over that field. A random affine combination always has fresh independent coefficients, including a constant. A linear combination is uniform in the spanned space even with redundant generators. All sufficiently-large-length assertions are for fixed positive slack. One can take all slack parameters rational.

[17B §§1–2](/home/futurepaul/dev/bitcoinmath-wt-seam17b/rhofloor/sketches/blueprints/seam_17b_williams_6n_codesign/SEAM_REPORT.md) requires one guessed word at $N=m+O(\log m)$, $3N$ ANDs under the containment hypothesis, polynomially many signed projections and estimates on the original seed distribution. Bit error $1/(8B)$ suffices for coefficient mass $B$, threshold $1/4$ between honest zero and no-case mean at least $1/2$. All costs together must be $2^{N-\omega(\log N)}$. The hierarchy and PCP implications here are conditional on 17B's upstream inputs. No external lower bound is used in the constructions below.

For a fiber $x+W$ put $P_x=\{v\in W:\Delta_v f=0\text{ on }x+W\}$. For two full-fiber lookups the best stacked rank on direction $U\le W$ is
$\dim U-\dim(U\cap P_x\cap P_{x+d})$. Indeed the kernels must lie in the two period spaces, and quotienting by them attains the bound simultaneously. Already $P_x=0$ on fraction $\Omega(1)$ forces $\Omega(2^n)$ entries at full width, for *every* shift $d$. The same obstruction holds for the table-reading bill alone. Allowing an affine summary and a separately counted quadratic on a fiber requires $\Delta_v f$ affine for each kernel vector. This necessary condition will also fail. Arbitrary tables indexed by quadratic functions have a different kernel condition.

## 1 · Two counting tools for products

The first argument will be used both for an all-flats obstruction and inside the most-cosets obstruction. Variables on an $r$-flat are denoted $z_1,\ldots,z_r$. Work with squarefree monomials ordered first by total degree, then lexicographically, largest first. For a space $E$ of functions, use the set of leading monomials of all nonzero functions in $E$, equivalently the pivot columns of an echelon basis. Adding vectors never loses a pivot. Disjoint leading sets multiply to their union as leading set. Terms with a repeated variable lose degree, and equal-degree comparisons of disjoint products respect lexicographic order.

### 1.1 · Seeding quadratic pivots

For a subspace $U$ of the alternating pair coordinates of dimension $\le\kappa r^2$ and independent uniform $a,b\in\mathbb F_2^r$,
\[
 \Pr[a\wedge b\in U]\le 2^{-r+O(\sqrt\kappa r)+O(1)}. \tag{1}
\]
Indeed let $t=\lceil 3\sqrt\kappa r\rceil+2$. If $t$ independent $a$ each have $\dim((a\wedge\mathbb F_2^r)\cap U)\ge t$, their contributions span at least $t^2-\binom t2$ by using those $a$ as the first basis vectors. This exceeds the budget. The exceptional $a$ therefore span dimension $<t$. For each other nonzero $a$, the kernel of $a\wedge-$ has dimension one. This proves (1). The quadratic coefficients of a product of two affine forms are exactly that wedge.

Take $r=\lceil C\log n\rceil$ with a fixed large $C$. With $(1+\eta)n$ independent input-only products, on **every** affine $r$-flat the span has $\ge\kappa r^2$ quadratic pivots, with high probability for sufficiently small fixed $\kappa>0$. Indeed there are at most $2^{n(r+1)}$ parametrizations, $2^{O(r^4)}$ candidate $U$ and (1) applies to each independent gate. Integer rounding is harmless. This proof also works with $s$ gates observed on $l$ flats if the $l$ slope vectors per operand are jointly uniform and $ls\ge(1+\eta)n$, provided one pays for the extra anchor choices. We will use $l$ constant, parallel flats, and hence at most $2^{n(r+l)}$ choices.

### 1.2 · Growth from a dense set of quadratic pivots

Suppose a supplied list spans $E_1$ of degree $\le2$ on the flat and has $\ge\kappa r^2$ quadratic pivots. For any fixed $\lambda>0$ append at most $\lambda n$ products as follows. For $j=1,\dots,J-1$, take $\lfloor\lambda n/J\rfloor$ independent products of a random combination from $E_j$ and one from $E_1$, and adjoin them to $E_j$ to get $E_{j+1}$. The global lists need no knowledge of a flat. The names $E_j$ refer to their restrictions. Choose
\[
 J=\lfloor\delta r\rfloor,\qquad C=0.4/(\delta\log(1/\delta)),
\]
with $\delta>0$ sufficiently small in terms of $\kappa,\lambda$ and the desired constant in the union bound. Thus $2J=(0.8/\log(1/\delta)+o(1))\log n$. The dimension of degree $\le 2J$ is $\le\sum_{i\le 2J}\binom ri\le n^{0.85}$ eventually by the binomial bound. Take $\delta$ small enough also that $4J<0.05\log n$.

Here and in the sequel $D$ can be any **fixed** integer independent of $n$. With failure probability $\le 2^{-A nr}$ for any preassigned constant $A$, simultaneously for every forbidden set $Z$ of $\le 2J+D$ variables, $E_J$ has at least $n^{0.74}$ distinct degree-$2J$ pivots avoiding $Z$. These constants have slack. Here are the details.

At a stage let $P$ be the degree-$2j$ pivots of $E_j$, $Q$ the quadratic pivots of $E_1$, and $U$ the evolving span after some new products. Call $p\in P$ deficient if at least $2t$ disjoint $q\in Q$ give $p\cup q$ missing from the pivots of $U$, where $t=\lceil K r J/\lambda\rceil$ and $K$ is a sufficiently large constant depending on $A$. If there are at least $2t$ deficient $p$, take the span of $2t$ corresponding echelon rows. Every nonzero $L$ in this span has
\[
 \operatorname{rank}(M\mapsto LM\bmod U,\ M\in E_1)\ge 2t.
\]
The disjoint products witnessing this have distinct missing leading monomials. In any coset of this span in $E_j$ at most one element gives rank $<t$, by subtraction and subadditivity of rank. The next random product fails to increase the dimension of $U$ with probability at most $2^{-2t}+2^{-t}$. This reasoning uses the evolving span, so there is no union over choices of $U$.

Deficiencies only disappear. Put $s=\lfloor\lambda n/J\rfloor$. If the stage ends with at least $2t$ deficient pivots, at least $s-n^{0.85}$ trials failed to increase dimension while the bound applied. Union over subsets of failures gives $2^s(2^{-2t}+2^{-t})^{s-n^{0.85}}\le2^{-(K-o(1))nr}$. Sum over stages. Taking $\delta$ small after $K$ ensures $2t\le \kappa r^2/8$ and $(4J+D)r\le\kappa r^2/8$ eventually.

Write $M_j$ for the number of degree-$2j$ pivots avoiding a specified $Z$. Initially $M_1\ge\kappa r^2/2$. Each nondeficient such pivot extends by at least $\kappa r^2/2$ choices avoiding $Z$ and itself. A union is counted at most $\binom{2j+2}2$ times. Thus, while $M_j\ge\kappa r^2/2$,
\[
 M_{j+1}\ge \frac{M_j\kappa r^2}{4\binom{2j+2}2}
 \ge M_j\,\frac{\kappa}{8\delta^2}.
\]
The last factor exceeds one. Its logarithm times $J-1$ is $(0.8-o_{\delta\to0}(1)-o_n(1))\log n$. The same successful stages handle every $Z$.

A consequence needed below is
\[
 \dim\langle L M: L,M\in E_J\rangle\big|_{\{S=1\}}\ \ge n^{1.4}
 \qquad(0\ne S,\ \deg S\le D). \tag{2}
\]
Multiply by $S$. Choose one pivot avoiding its leading set, then a second avoiding both. The number of ordered choices per union is at most $2^{4J}$. Distinct leading monomials of $SLM$ prove (2). This argument permits a selector defined **after** the flat and the products are known.

### 1.3 · Random readout

Write $h=\dim E_J$ and let $X(z)$ be its basis evaluation column. For a uniformly random binary functional $\xi$ on a truth table, the matrix
$\sum_z \xi_z X(z)X(z)^\mathsf T$ is uniform in a linear image of dimension at least $n^{1.4}$ by (2) with $S=1$. Matrices of rank $\le t_0$ of shape $h$ by $h$ number at most $2^{2h t_0}$ by factoring. For a fixed functional the bias of a random product under it is $2^{-\mathrm{rank}}$, by averaging one operand first. Fourier inversion on the table therefore gives, for an XOR of $\lfloor\lambda n\rfloor$ independent random products and **any** prescribed target table, point probability at most
\[
 2^{-n^{1.4}+2ht_0}+2^{-t_0\lfloor\lambda n\rfloor}. \tag{3}
\]
Take $t_0=\lceil K' r\rceil$ with $\lambda K'$ a large constant. This pays for every $r$-flat and all functions of degree $\le 2J$ there, since their description length is at most $n^{0.85}$. Fourier inversion here and below uses a normalized average over the dual, with no truth-table length factor.

Consequently, allocating the three budgets of §§1.1–1.3 within $(1+\epsilon)n$ gives a circuit whose output has degree $>2J$ on **every** $r$-flat. Each finer claim about the output holds regardless of alternative circuit descriptions. The global degree in this construction is bounded by $4J$. The first-layer bill is needed for the all-flats quantifier. We next reduce it for the different, most-cosets quantifier.

One can impose a second condition in the same construction. On every $r$-flat forbid an arbitrary binary lookup on at most $\lfloor\log n\rfloor$ quadratic functions, even with an added quadratic. The number of bits to describe one such restricted target is at most $n+O(r^2\log n)$, still $o(nr)$ in (3). Even an adaptive tree of quadratic tests of depth $\lfloor\log n-2\log\log n\rfloor$ has description length $O(n)$ on this flat, including the labels on its leaves. Taking ceilings or floors at the finite small widths is immaterial. This rules out large affine leaves with these local representations. It does not cover unrestricted depth or as many indices as the full fiber dimension minus a small saving.

## 2 · A near-half-price history with two kinds of mixing

Fix $0<\epsilon<1/10$. The target bill is $(1/2+\epsilon)n$. Take even $n$ for now. Partition $x$ into $b$ nearly equal even blocks. Each block of operand **values** is
\[
 y_i=x_i+M_i p_{<i},\qquad
 p_{ij}=y_{i,2j}y_{i,2j+1}.
\]
Take all $M_i$ independent uniform. Thus $y$ is uniform by triangular inversion. This costs $n/2$ products. Add a bank of $\lfloor a n\rfloor$ products, each with two fresh random linear masks on $(y,p)$, for a small fixed $a>0$. Call this the check bank and its $l=2\lfloor an\rfloor$ mask matrix $L$.

Take $a\le\epsilon/20$. Reserve another $an$ ANDs each for the two final readouts in §§3 and 5. Split at most $\epsilon n/2$ among the $b$ growth lists of §4. Rounding down or reserving a few products preserves slack. The block count will be a large constant. Let $H$ be the list of inputs, systematic products and products in the check bank, with a constant available. The $y_i$ are free in its span. All its functions have degree bounded by a constant $D_0$ depending on $b$.

### 2.1 · Difference entropy and late changes

Write $u=\Delta_v y$, $q=\Delta_v p$. These are vectors at the anchor $x$. In block $i$, $u_i=v_i+M_iq_{<i}$. A nonzero operand pair difference makes $q_{ij}$ a fair bit conditional on preceding blocks, with fresh independent bits for distinct such pairs. Inactive pairs give zero. In particular for fixed $v$, a specified pattern of $q$ through any prefix with $s$ active pairs has probability at most $2^{-s}$. This is a bound on individual patterns, valid even though activity depends on earlier bits.

There are constants $\rho,\tau>0$, independent of $b$, with the following properties, with high probability over $L$ conditional on any $M_i$.

1. Every atom of $H(x+v)+H(x)$, for uniform $x$ and any $v\ne0$, has probability $\le2^{-\tau n}$.
2. For every block boundary $i$ and every fixed raw prefix $v_{\le i}$, except on a set of anchors of probability $\le2^{-\tau n}$, **every** nonzero completion $v$ changes at least $\rho n$ operand pairs in the systematic blocks after $i$ and the check bank together. This allows the completion to depend on the anchor.

Here is a proof with parameter order. Choose a small constant $\theta>0$ so the set of nonzero $(u,q)$ with $\le 2\theta n$ active $u$ pairs and $q$ supported on them has size $\le 2^{an/4}$ by the binomial bound. Every such vector changes at least $\theta n$ check pairs with high probability, by shrinking $\theta$ so the check patterns of weight $\le \theta n$ pairs number $\le 2^{an/4}$. Also every nonzero combination of check rows has at least $n/8$ nonzero coefficients on $p$ with high probability, by the binomial tail on $n/2$ coefficients and $l\le .01 n$. Fix these events. For any specified independent combinations of rows, their joint values on $(y,p(y))$ have point mass at most $2^{-\mathrm{number\ of\ combinations}}+2^{-n/8}$. This follows by character expansion since each selected pair contributes bias magnitude $1/2$ even with affine twists.

For claim 1, the pattern fixes $q$ and hence $u$. If at least $\theta n$ pairs were active, use the prefix pattern bound. Otherwise $(u,q)\ne0$ by invertibility, and at least $\theta n$ check pairs change. Each specified check-product difference prescribes one nonzero combination of the two corresponding mask values, up to a fixed constant. These combinations use disjoint row indices. Drop the conditioning on $q$ when upper-bounding the probability of their joint values. This proves 1 at any sufficiently small $\tau$.

For claim 2 choose $\rho\ll\theta$. A failure with fewer than $\rho n$ late changes must have $\ge\theta n$ active pairs through $i$, by the sparse-vector property. Fix the raw prefix, the boundary, and a possible sparse tail $(u_{>i},q_{>i})$. For the prefix draw retain only the subdistribution having $\ge\theta n$ active pairs. The resulting vector $(u,q)$ has atoms $\le2^{-\theta n}$ independently of $L$. We bound its mass sent by random $L$ to the ball of at most $\rho n$ active check pairs.

In detail, choose an integer $k$ large and constant. In $k$ independent draws from this subdistribution, a draw in the span of earlier draws costs at most $2^{k-\theta n}$. For the independent draws the check images are independent uniform and the ball costs at most $2^{-an}$ per independent draw. Dropping all ball conditions on dependent draws, the $k$th moment of the mass is at most
$(2^{k-\theta n}+2^{-an})^k$. Markov gives mass $\le2^{-2\tau n}$ except with probability $2^{-4n}$ by first fixing $0<\tau<\min(a,\theta)/10$ then choosing $k$ sufficiently large. Take $\rho$ so small that the sparse tails number at most $2^{\tau n/2}$. Union over at most $(b+1)2^n$ raw prefixes and all tails, then sum their mass bounds for each prefix. The actual completion picks one such tail. This proves 2 without assuming that the tail or shift was fixed before seeing the anchor.

## 3 · Small fibers by bounded translation moments

We need a separate readout for dimensions up to $\gamma n$, with $\gamma>0$ constant. Here is why very little overhead suffices. For $K=16$ add the XOR $G$ of $\lfloor an/(K-1)\rfloor$ independent products of $K$ fresh random affine masks of $H$. For **any fixed other word** $F_0$ independent of these masks, with high probability $f=F_0+G$ satisfies
\[
 \left|\mathbb E_x(-1)^{\sum_{v\in V} f(x+v)}\right|\le 2^{-\sigma n}
 \quad (1\le |V|\le K), \tag{4}
\]
for all subsets of distinct translations, with $\sigma>0$ depending only on $a,\tau,K$. Here $V$ need not be a subspace. The single-point entropy bound holds because $x$ is included in $H$.

### 3.1 · Moment proof of (4)

Fix $V$ of size $k\le K$. Write $X_j(x)= (1,H(x+v_j))$. For a binary vector $c$ define $X_c=\sum c_jX_j$. Partition the distribution of $x$ as follows. At each node some independent combinations of the columns have been fixed. If a combination outside their span has a conditional atom of mass $>2^{-\beta n}$, split off that atom, adding the combination to the fixed span on its child. Continue on the remainder with the previous fixed span. Discard a remainder when its **absolute** mass is $<2^{-(K+2)\beta n}$. Stop when all combinations outside the span have atoms $\le2^{-\beta n}$. Use $\beta<\tau/(2K+10)$.

At a fixed span depth the repeated removals in one chain have length $O(n2^{\beta n})$ by multiplicative decay. The depth of strict span increases is $\le K$. Thus there are $\le2^{K\beta n+o(n)}$ heads of chains, and the total mass discarded, including tiny atom children, is $\le2^{-2\beta n+o(n)}$. On a retained cell no singleton or pair belongs to the fixed span, by §2.1 and the mass floor. Make the same deterministic choices for all random readouts, for example lexicographic tie breaking.

On one retained cell sample $p$ independent anchors, where $p$ is a large even **constant**. Start with the subspace of fixed values of the fixed combinations. Call a draw bad if some combination outside the fixed span lands in the vector space generated by these values and all earlier columns. Conditional probability is $\le2^{K(p+2)-\beta n}$ per draw. On a good draw the columns modulo the initial subspace are distinct and nonzero, and the spans of all good draws there form a direct sum. This holds even when bad draws intervene.

For one random $K$-fold product, condition on its $K$ masks on the fixed values. On each good block their remaining bits are independent uniform on a space of dimension at most $K$ per mask. The phase given by summing the products there is a degree-$K$ polynomial of the mask bits with nonzero top part. In fact for any chosen column one can pick one linear functional taking value one on it, and for each other column one taking value one on the chosen column and zero on that other column. Distinct nonzero binary vectors are independent in pairs. Repeat the first functional to fill the $K$ slots. This contracts the top multilinear tensor to one. Hence the bias, even with **any linear twist** of the mask bits, is at most $1-2^{1-K^2}$ by nonconstancy. Good blocks multiply independently.

Each bad block contributes a sign depending on at most $K^2$ linear measurements. Its character expansion has absolute coefficient sum at most $2^{K^2}$. Thus with $d$ bad draws the absolute joint bias for one product is at most
$\min(1,2^{K^2d}(1-2^{1-K^2})^{p-d})$.
For $d\le c_0 p$ this is $2^{-\Omega_K(p)}$ with sufficiently small $c_0>0$. The probability of more bad draws is $2^{-\Omega_{K,\beta}(pn)}$ by the conditional bound. Raise the good estimate to the number of independent products. The fixed other word only multiplies by signs. Expanding the even moment on the cell gives a bound $2^{-c_1pn}$ for a fixed $c_1>0$ independent of $p$ at sufficiently large $n$. Choose $\sigma$ small compared with $c_1,\beta$ and then $p$ large enough for Markov and a union over all cells and $2^{Kn+O(1)}$ lists. Adding the discarded mass proves (4).

### 3.2 · Convert to period resistance

For fixed $W$ of dimension $d$, $v\in W\setminus0$, take one representative per pair modulo $v$, so $M=2^{d-1}$. Average the $M$ signs of $\Delta_v f$ on $x+W$ against any specified affine sign on the representatives, chosen as a complement of $\langle v\rangle$. Call this normalized correlation $Z$. By (4),
\[
 \mathbb E_x Z^8\le 105 M^{-4}+2^{-\sigma n}.
\]
Only even multiplicities survive without a distinct-point translation test, and pairing eight indices gives the factor 105. If an affine function fits the derivative with error at most $1/8$ then some such $|Z|\ge3/4$. Indeed the derivative is invariant under $v$, so a close affine fit is too. Union over $<2^d$ directions and $2^d$ affine signs. For $d_0\le d\le\gamma n$, a large constant $d_0$ and sufficiently small $\gamma<\sigma/4$, fewer than $1/10$ of cosets have any such fit. Edits of relative weight below $1/16$ on a coset cannot create an affine derivative there.

For smaller positive dimensions we only need ordinary periods. For $d\le4$, (4) makes all $2^d$ values jointly uniform up to $o(1)$ total variation by Fourier inversion. A truth table with a single one has no nonzero period. For $5\le d<d_0$, use the fourth moment for the untwisted derivative, giving a union bound $2^d(3/M^2+2^{-\sigma n})<1/2$ eventually. At these bounded dimensions a vanishing fraction of cosets can be touched by the edit budget. Dimension zero is automatic.

## 4 · Large fibers supply a quadratic starting space and a changed history

We now fix $b$ so large that two whole blocks have combined raw width $<\min(\tau,\gamma)n/4$, then choose a constant $\zeta>0$ with $b\zeta<\min(\gamma,\tau)/4$. On **each** $W$ of dimension $>\gamma n$, let $j$ be the first block adding at least $\zeta n$ to the rank of the raw projection of $W$ onto consecutive initial blocks. By summation it exists and $j\le b-2$, since even the last two blocks together cannot supply the shortfall. Directions $W'$ in $W$ vanishing on all earlier blocks project to a space of dimension at least $\zeta n$ in block $j$. The raw prefix through block $i=j+1$ has rank $<\tau n/2$ on $W$.

We will choose one ordered $r$-space $A\le W'$ per $W$, independently of the anchor. On $x+A$, all earlier products are constant, and the block-$j$ operands have slopes given by the raw coordinates. There are two cases.

* If $\binom r2$ pairs of block-$j$ coordinates have all their $2\binom r2$ restrictions independent on $W'$, prescribe those pairs as $(z_s,z_t)$ for all $s<t$ by a linear lifting. This gives every quadratic pivot through block $j$ for every $x$.
* Otherwise take a maximal such independent collection. Kill the coordinates in it, losing $O(r^2)$ dimensions of projection. Every remaining pair now has dependent slopes, since otherwise it could have been added. On the resulting space all block-$j$ products are affine on every translate. Choose an $r$-space $A$ inside it such that every nonzero direction hits at least $\nu n$ block-$j$ pairs for some $\nu>0$. Indeed keep $\lfloor\zeta n/2\rfloor$ independent coordinates, choose random linear images of the $r$ parameters there and use the binomial tail over $2^r-1$ combinations, then lift. This case needs the successor block.

For the second case, let $B_x$ be the matrix of the block-$j$ product slopes on $x+A$. Each row on parameter vector $z$ has the form
$y_{j,2s} b_s(z)+y_{j,2s+1}a_s(z)+a_s(z)b_s(z)$
where the two slopes $a_s,b_s$ are dependent. For independent uniform anchors $x_1,\ldots,x_l$ the matrix stacking the differences $B_{x_u}+B_{x_1}$ for $2\le u\le l$ **horizontally**, with common pair-row index, has column rank $(l-1)r$ except with probability $\le2^{(l-1)r-\nu n}$. For any candidate relation, condition on all but an anchor with nonzero parameter coefficient. At least $\nu n$ independent fair bits remain. The same argument without differences gives rank $lr$ for the horizontal stack of the $B_{x_u}$ themselves. Here $l$ denotes a fresh constant, unrelated to the row count in §2.

Use the **undifferenced** stack. Conditional on the prefix, for any tuple with this full rank the successor operands have jointly uniform slopes on all $l$ flats, independently for each row of the successor masks. Raw next-block coordinates only add fixed offsets. All these operands are affine on the chosen flats. Choose $l$ so the successor gate count times $l$ exceeds $2n$, and $\kappa$ small in (1). Union over at most $2^{n(r+l)}$ choices of the parameter directions and anchors, and $2^{O(lr^4)}$ spaces of quadratic coefficients. With high probability no such full-rank tuple can be deficient on all $l$ flats. This union is conditional only on the prefix, for all eligible directions, so choosing $W$ afterwards costs nothing. If even $1/100$ of anchors were deficient for a chosen $A$, sampling $l$ from that event would have unconditional probability at least $(1/100)^l$, larger than the stack failure probability. Thus the list through the successor has $\kappa r^2$ quadratic pivots on at least $99/100$ of anchors. Its degree there is at most two. The unused difference-stack observation is another way to check independence when a common extra affine mask is present.

Run §1.2 on the lists through each possible stopping block. Use fresh randomness per list. A union over $2^{n(r+1)}$ parametrizations per list suffices. For each $W$, a fraction at least $99/100$ of anchors now have (2) on the selected $A$, using the appropriate list. Separately, §2.1(2) and the prefix rank bound imply that at all but $2^{-\tau n/2}$ of anchors, every nonzero $v\in W$ changes at least $\rho n$ operand pairs **after** block $i$, including the check bank.

### 4.1 · Why the changed masks matter

Here $H$ still means the bounded-degree history, **excluding** all the growth lists. On $x+A$ let $\mathcal D_v$ be the span of the differences of the wires in $H$ as functions of $z$. For any prescribed constant $T$ the following holds with high probability for all parametrized $r$-flats, $v$ and cutoffs $i$ simultaneously.

If a list through some block at or before $i$ has degree at most two with $\kappa r^2$ quadratic pivots on $x+A$, and $\rho n$ operand pairs change at $x$ after $i$ including the check bank, then
\[
 \dim\mathcal D_v>Tr. \tag{5}
\]

To see this, expose the later gates in order. Stop on reaching dimension $>Tr$. While below this threshold, condition each pair of operands $L,R$ on their entire two difference functions $l,h$ on $x+A$. The two masks remain independent uniform in their respective affine solution spaces. The available variation of either operand on the first flat contains a space of degree at most two with at least $\kappa r^2-Tr$ quadratic pivots. Indeed one can vary just the coefficients of the earlier products through the good cutoff, imposing zero difference, at cost at most $Tr$ independent equations. Those earlier products alone already supply all the quadratic pivots since the raw inputs are affine. For the check bank their coefficients are also free, independently of the coefficients on $y$. The systematic gates in a single block use fresh masks of all **previous** blocks, which is sufficient.

At an active pair one of $l,h$ is one at the anchor. If $l(0)=1$, fix $L$ and vary $R$. The new difference is $lR+hL+lh$. Multiplying by $l$ keeps at least $\kappa r^2-Tr-D_0 r$ independent pivots by avoiding its leading monomial. The probability the new difference lies in the current difference span is at most $2^{-\kappa r^2+2Tr+D_0r}$. Interchange operands for the other case. This bound applies conditional on the differences, hence bounds the probability of an active failure at the next trial without conditioning on future activations. A failure of (5) requires at least $\rho n-Tr$ such failures. Union over subsets of trials, flats, shifts and cutoffs costs $2^{O(nr)}$, absorbed by $2^{-\Omega(nr^2)}$. All probability estimates about the same random circuit are combined by union bounds, never by assuming independence after imposing a global success event.

## 5 · Triple products turn difference dimension into a period obstruction

For the other readout $F_0$ take $\lfloor an/2\rfloor$ independent products of **three** fresh affine masks of all wires of $H$ and the growth lists, XORed. Charge two binary products per triple. We want the difference of $F_0$ to avoid any one prescribed table on a pair of parallel flats, even conditional on $G$ from §3.

Fix $A,x,v$ such that (5) holds and some successful growth list on **each** of $x+A,x+v+A$ has (2) with $D=2D_0$. The lists need not coincide. On the joint evaluations of a mask write $U=(U_0,U_1)$ for its two functions. For a dual vector $\xi$ on the parameter cube define the bilinear form
\[
 B_{\xi,U}(V,W)=\sum_z \xi_z\big(U_0V_0W_0+U_1V_1W_1\big)(z)
\]
on the two remaining mask coefficient vectors. Conditional on $U$, the character bias for one triple difference is $2^{-\operatorname{rank}B_{\xi,U}}$. Put $t=\lceil K' r\rceil$, choose $T>2K'+3$ in (5).

If the bias averaged over $U$ is $>2^{1-t}$, a fraction $>2^{-t}$ of $U$ have rank $<t$. Take a $(t+1)$-dimensional subspace of mask coefficient vectors from $H$ on which the map $U\mapsto U_0+U_1$ is injective. Two low-rank masks lie in the same coset of this subspace. Their difference $L$ is in it, $L_0+L_1\ne0$, and $B_{\xi,L}$ has rank $<2t$. This step is why only **linear in $r$** difference dimension is required.

For any of the fewer than $2^{t+1}$ candidate nonzero $L$, one of $S=L_0(1+L_1)$ and $S=L_1(1+L_0)$ is nonzero. It has degree at most $2D_0$. On its support just one endpoint contributes. Consequently the linear map $\xi\mapsto B_{\xi,L}$ has image dimension $\ge n^{1.4}$, already by restricting $\xi$ to that support and $V,W$ to the successful list at that endpoint, using (2). All coefficient vectors have length $O_\epsilon(n)$, so the fraction of $\xi$ that can give such a small rank for any candidate is at most $2^{t+1+O_\epsilon(nt)-n^{1.4}}$. Just as in (3), the point probability of the whole readout difference is at most
\[
 2^{t+1+O_\epsilon(nt)-n^{1.4}}+
 2^{(1-t)\lfloor an/2\rfloor}. \tag{6}
\]
Choose $K'$ sufficiently large. Union over $2^{n(r+2)}$ choices of ordered directions, anchor and shift, and $2^{r+1}$ affine targets **after adding the fixed difference of $G$**. Conversely (4) is proved conditional on $F_0$. Since the two final banks are independent conditional on the preceding lists, these failure probabilities can be added. This does not require a simultaneous assertion for all possible other words.

### 5.1 · Count fibers, including edits

For each large $W$, fix the $A$ of §4. At least $0.98$ of all anchors have a successful first list and the late-change property for every nonzero $v\in W$. At least $0.8$ of cosets have more than $0.8$ of their anchors good, by averaging. Fix one such coset and **any** nonzero $v$ in $W$. For more than $0.6$ of its anchors both $x,x+v$ are good. By (5) and (6) $\Delta_v f$ is not affine on any of their $A$-flats. Those flats have size $2^r$ and partition the coset. Making that derivative affine on the coset requires changing at least $0.6\cdot 2^{-r}$ of its derivative bits and hence at least $0.3\cdot 2^{-r}$ of its word bits. This lower bound holds separately for every $v$, so it permits a different choice of period and a different quadratic on every edited coset.

Together with §3 this proves the claimed uniform lower bound on the fraction of full-rank fibers. Even the large-fiber loss from edits is just $O(2^{r-w^2})$. All the high-probability events are simultaneous, including those for $W$ chosen after seeing the circuit. The constants in the proof can be selected in the following order.

1. Fix the slack and bank sizes, then the check constants and (4), then $\gamma,b,\zeta,\nu$.
2. Choose the constant number of parallel anchors in §4 and $\kappa$. Choose the per-list budget and the constants of §1.2, thus $C$ and $r$. The absolute failure exponent there can be taken larger than 5.
3. Choose $K'$ for (6) and $T$ for (5). The degree bound $D_0$ is constant even if huge. Take $n$ sufficiently large for all these choices.

For odd widths one can construct at the next even width with smaller slack and restrict the last bit to zero. At dimensions $\ge5$ the pre-edit bad fractions above are strictly below $1/2$ with constant slack (for $d=5$ the fourth-moment bound is $3/8$), so restricting to the half containing the desired cosets suffices. For $d\le4$ include (4) with a twist by the last input bit as well. The moment proof permits this fixed sign per anchor and the same union bound. Fourier expansion of the pin gives the same small-table conclusion. Edits on the retained half still have negligible density at each proved scale.

An unambiguous deterministic rule is to enumerate binary descriptions in the indicated budget, taking the first meeting the following truth-table tests for all direction spaces. Require a fixed sufficiently small positive fraction of cosets at each width to have no period, at distance at least $2^{-r-4}$ from gaining one. For $d\ge d_0$ require the same fraction at this distance from gaining an affine first difference in any nonzero direction. Distances here are relative to that coset. For a fixed $v$, compare the derivative on representatives to the possible invariant affine targets. Each mismatching pair costs exactly one word edit. This gives the tests directly in $2^{O(n^2)}$ time including enumeration of descriptions and spaces. Use zero at finite failures. Alternatively sample the circuit without running any tests for a high-probability construction.

### 5.2 · Infimum, shifts and what was defeated

Below $s=(1/2-\epsilon)n$ the $2s$ raw masks have common kernel of dimension at least $2\epsilon n$. Intersect with the output affine mask. Every direction there is a global period by induction, simultaneously for the word and every difference. The resulting quotient can be built by elimination and its tables by direct evaluation. This proves the other side of the infimum. At equality this kernel argument can give nothing.

For the upper-side examples no choice of the partner shift helps the **joint** summary because the first period is already zero on a constant fraction. To test direct XOR summaries use $F(y,t)=t f(y)$ with one extra product, so its influence function on the live inputs is exactly the word just constructed. Edits to $F$ affect at most twice their relative mass on the derivative. The rank obstruction for $f$ then applies on all outer quotients of the live inputs. Even for tilted quotients of this augmented word, if the fiber direction fixes $t$, one member of the $t$-pair is the $t=1$ copy. Otherwise the intersection with $t=1$ has codimension one inside the fiber. A period preserving $t$ restricts to a period of that copy. A period changing $t$ requires agreement of the two halves, which before edits means that copy is zero. On good positive-dimensional intersections the proved distance to a period also bounds distance to zero. For dimension-zero intersections it suffices that $f$ has constant positive density. This follows even for the deterministic selection from the dimension-one test, since each full-rank line has one one. These observations concern the designated edge and include the factor of two in edit density. They give no all-directions assertion for the computed XORs of a single word.

A **table of arbitrary quadratic summaries** is a separate possibility. Even $q=\sum x_{2i}x_{2i+1}$ needs full affine rank on the even cube and just one quadratic summary. With a supplied list of $k$ quadratic bits for a pair one can enumerate $2^k$ characters, use quadratic sign sums for their twists, then invert the Walsh transform to obtain the exact joint distribution. This costs $O^*(2^k)$ including table access at the appropriate rank. Unlike affine maps, an image need not have equal multiplicities. The lower bound above handles a quadratic **added** to a lookup of linear forms. It does not establish coverage or failure for such nonlinear indices, or for an unlimited adaptive choice of nonlinear queries.

## 6 · White-box pinning

### 6.1 · One affine test for both copies

Run on $n$ live variables, with two translations of the same DAG. Pinned $t=0,1$ and signed projections with the same linear part have precisely this form. Maintain, on the current affine leaf, that both values of every processed wire are affine and that their difference is **constant**. For operands $A,B$ in the first copy and $A+\alpha,B+\beta$ in the second, the next product difference is
\[
 \beta A+\alpha B+\alpha\beta .
\]
If $(\alpha,\beta)\ne(0,0)$, pin the affine form $\beta A+\alpha B$. If only one bit changes, one operand is then constant. If both change, $A+B$ is then constant, so $AB$ equals $A$ or zero. In all cases both products are affine and their difference is constant. If neither changes, pin either operand, or skip if the product is already affine. Never branch on an already fixed form. This handles arbitrary fan-out. It also lets one process an entire suffix of products whose operands are already affine without branching at all, because the requested readout is then quadratic. In the paired case a final XOR of such product differences is even affine under the invariant.

For a quadratic sign, eliminate a cross term via
$\sum_{a,b}(-1)^{ab+aU+bV+C}=2(-1)^{C+UV}$
with $U,V$ affine in the remaining variables. Sum any final affine sign directly. Counting true bits uses $(2^n-\text{sign sum})/2$. Leaves have their actual affine masses. The exponent upper bound is $\min(s,n)$ bits of work up to polynomial factors for either statistic. In intrinsic coordinates $n=N-1$ for a full designated influence and can be smaller for a projected call. Using the live width prevents counting padding bits as a saving. One may likewise finish $O(\log n)$ remaining gates by the same branching or solve a certified bounded-width constraint decomposition with the usual bag tables, provided it includes all linear constraints and shared wires.

### 6.2 · Exact exponent in a specified model

Here $\alpha(c)$ means the worst-case leading log number of **explicitly visited** affine leaves divided by input width, allowing arbitrary affine partitions, with quadratic output or at most $d(n)=O(\log n)$ residual products for a fixed cap. Count a joint leaf if using two separate translated trees. For the upper bound use the single common tree just given. The lower bound also applies if the *XOR itself* may qualify. There is no restriction on how a valid leaf is found. The lower bound is on this partition charge, even if search were free.

One detail for a general $d(n)\le D_1\log n$ is that the constant hidden in $2J$ in §1 may be small. Instead of comparing degree with $D_1\log n$ on the whole flat, use the following argument. A residual $d$-gate circuit admits a subflat of codimension $\le d$ on which all products are affine by pinning. Therefore any leaf of dimension $\ge r+d$ for the §1 example is impossible, as it would contain a forbidden $r$-flat. Quadratic leaves are already excluded at dimension $r$. For separate residuals use $2d$ in this bound. A partition covering even a fixed positive fraction of the cube costs $2^{n-O(\log n)}$ leaves. The same argument bounds the possible successful mass if a method discards unprocessed leaves. Sparse errors of density $2^{-w^2}$ also do not help. Refine a qualifying large leaf by the indicated parity tests, then tile the resulting flats by $r$-flats. Each tile needs a disagreement. For $d=0$ in the quadratic case use the original leaf directly.

For fixed $c>1$ use §1 with slack below $c-1$. For $0<c\le1$ apply it to $\lfloor(cn-O(1))/(1+\epsilon)\rfloor$ inputs and ignore the others. The restriction to any fixed setting of dummy bits gives a partition of that smaller cube into at most the original number of leaves. Take $\epsilon$ arbitrarily small. For influence, multiply by $t$ and reserve one gate and bit. This proves the leading exponent
\[
 \alpha_{\rm single}(c)=\alpha_{\rm influence}(c)=\min(c,1).
\]
The zero-budget case is affine. The infimum argument at $1$ does not give a $2^{n-O(\log n)}$-leaf lower bound there.

| Gate ratio | Single exponent | Influence exponent | Consequence for explicit quadratic or logarithmic-MC leaves |
|---|---:|---:|---|
| $c<1$ | $c$ | $c$ | Fixed exponent saving by paired pinning |
| $1$ | 1 | 1 | No fixed exponent saving. Williams-scale saving unresolved |
| $1.5$ | 1 | 1 | Worst case at least $2^{n-O(\log n)}$ leaves |
| $2$ | 1 | 1 | Same |
| $3$ | 1 | 1 | Same |

The obstruction uses free dense mixing and repeated multiplication. A single layer of arbitrary dense quadratics, with arbitrary linear fan-out into the output, is easy by elimination. The §1 circuit has no need for a depth-$n$ chain. Conversely arbitrary depth alone is benign for a conjunction, which has a tiny parity decision tree. The lower bound covers semantic simplification to the indicated final functions, even beyond [17B §4](/home/futurepaul/dev/bitcoinmath-wt-seam17b/rhofloor/sketches/blueprints/seam_17b_williams_6n_codesign/SEAM_REPORT.md)'s transcript test. It does not cover all polynomial-time leaves. For example the AND of many independent bits has a tree implementation and high degree. No exponent is asserted for arbitrary treewidth-based re-encodings, arbitrary tractable leaf languages, cancellation across leaves, or direct approximation of a signed mean. A large number of leaves is no obstacle to randomized sampling. Even deterministic algorithms with a certified rule for charging many leaves together would fall outside this model.

For context, [Braulov et al., Theorem 1.1 and Lemma 3.4](https://arxiv.org/pdf/2612.22834) derive a $3n/2-k$ lower bound from nonconstant directional derivatives on **every** eligible flat. Their pinning preserves a specified pair on a single flat. Section 1 here only forces high degree of the output on every large flat, and §§2–5 allow exceptional cosets separately for each direction space. Neither result claims that stronger directional property at low cost.

### 6.3 · Honest words and permitted rejection

Under 17B's contract a guess on a no length can be an arbitrary $3N$ description. In particular a numerical edge on a large affine image with a freely flippable pinned bit can be made to see $t f(y)$ by using free affine coordinates on that image. This embeds hard inputs to the **specified partition test**, with one gate of slack, whenever the image and bill have that room. It does not force a simulator to accept or even estimate every such guess. A verifier may reject unsupported descriptions, and may also reject a guess as soon as it proves enough actual penalty. It must not infer low penalty merely from a failure to find structure.

A sufficient asymmetric version is a cheap syntactic description or checked certificate defining one word for all tags, with exact or certified-error counts on its actual edge list. Reject unsupported guesses. On yes lengths one such description must exist for a perfect filling (or with total true penalty strictly below $1/8$ if using the full error allowance). On no lengths the pointwise lower bound survives all supported guesses. With $B=3L+2J_{\rm path}(3L+K_{\rm route})$ in the notation of 17B, charged bit errors $\le 1/(8B)$ sum to at most $1/8$. Keep the original image weights, affine constants, branch probabilities, and common proof. Include construction, guessing, reading and verification in the same clock. A certificate for an alternative word need not prove that it implements the originally proposed circuit if the new word itself supplies every query.

Near-optimality gives no syntactic DAG guarantee. One can add unused computations when there is slack, and the reference formulation decodes by XOR, so that even simultaneous global complementation preserves all scores. More substantially, any addresses unused on both reference layers are semantically unconstrained. If the layout reserves an unused tag subcube, one can put an arbitrary function there with a tag test and a multiplexer, **charging** its actual gate bill in addition to the checked filling. This does not show that a hard checked subfunction fits beside a particular optimal $3N$ filling. Nor does it rule out normalizing unused positions to zero. A promise specifically on the canonical lexicographic filling could be enough. No such structural promise follows here from small penalty alone, and the arbitrary-guess examples do not refute that possible co-design.

## 7 · Arbitrary affine grouping of one vector table

Use the actual fixed-table cost of [17D §5.3](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md). For $Q:\mathbb F_2^m\to\mathbb F_2^m$, $\alpha$ is its largest agreement with an affine predictor and $g$ the minimum cover by such agreements. Write $\alpha_S$ for restriction to nonempty $S$ and $P_*=\max |S|/\alpha_S$. For **every quadratic** $Q$,
\[
 P_* = 2^m/\alpha,\qquad P_*\le g\le 1+(\ln 2^m) P_* . \tag{7}
\]
Indeed translates of a maximum agreement are agreements because every first difference is affine, and their average intersection with $S$ has size $\alpha |S|/2^m$. Use the whole cube for equality. The cover bounds follow by restriction and repeatedly removing a set of at least the average size. This is a combinatorial upper bound, with no algorithm for finding the optimum assumed. On these examples passing to a hereditary subset cannot strengthen the obstruction.

### 7.1 · A deterministic construction with constant loss in the exponent

Use $s=\lceil 3m/2\rceil$ products, each feeding a binary output column,
\[
 Q(x)=\sum_{i=1}^s c_i(a_i\cdot x)(b_i\cdot x).
\]
For $z\ne0$ let $R_z$ be the polar matrix of $z\cdot Q$. Define the potential $D=\sum_{z\ne0}(2^{\operatorname{nullity}R_z}-1)$, the number of pairs $z,d\ne0$ with $R_zd=0$. For independent uniform rows and columns, a single update to $R_zd$ is zero with the inactive probability $5/8$, otherwise uniform in $d^\perp$ (including zero). Indeed $z\cdot c_i$ must be one and the two operand bits on $d$ must not both vanish. Conditional on either one changing the opposite row is uniform with its prescribed bit. If both change their sum is uniform on $d^\perp$. Thus
\[
 \mathbb E D=(2^m-1)^2\left(2^{1-m}+(1-2^{1-m})(5/8)^s\right)<3\cdot2^m
\]
for large $m$. Here $(3/2)\log(8/5)>1$. After any prefix of products with $u$ remaining, the conditional contribution of a pair is
$2^{1-m}+([R_zd=0]-2^{1-m})(5/8)^u$.
Choose the next triple minimizing the updated $D$, breaking ties lexicographically. The conditional expectation cannot increase. Enumerating triples and pairs gives deterministic $2^{O(m)}$ construction and polynomial space.

For any affine predictor, expand its match indicator in output characters. The quadratic bias bound $2^{-\operatorname{rank}R_z/2}$ follows by squaring and averaging differences. Cauchy–Schwarz gives
\[
 \alpha \le 1+\sum_{z\ne0}2^{-\operatorname{rank}R_z/2}
 \le 1+\sqrt{(2^m-1)2^{-m}(D+2^m-1)}
 <1+2\cdot 2^{m/2}. \tag{8}
\]
This improves the $O(\sqrt m)$ exponent loss in [18B §6.2](/home/futurepaul/dev/bitcoinmath-wt-seam18b/rhofloor/sketches/blueprints/seam_18b_influence_3n_slicerank/SEAM_REPORT.md) for the **group-count** objective. It does not give its simultaneous derivative or four-flat properties. The scalar phase $Q(a)\cdot b$ costs $s+m\le 2.5m+1$ products on $N=2m$ bits. Equations (7)–(8) force $2^{m/2-O(1)}$ groups even for overlapping predictors, arbitrary subsets and singletons. The scalar construction is inside $3N$.

### 7.2 · Polynomial-time uniform version, including cross-block predictors

Partition $m$ into blocks of lengths near $\log m$, use §7.1 independently on each block and concatenate. The construction is polynomial-time in $m$. For **any** global affine predictor, including dense cross-block dependencies, the character bound factors:
\[
 \alpha\le \sum_z 2^{-\operatorname{rank}R_z/2}
 =\prod_i\left(\sum_{z_i}2^{-\operatorname{rank}R^{(i)}_{z_i}/2}\right)
 \le 2^{m/2+O(m/\log m)}.
\]
The predictor changes only affine twists. Product count including the dot is $\le 2.5m+O(m/\log m)$. In this version there is a rigorous ceiling on the obstruction too. Each block has an affine predictor through a basis and the origin. Their direct product gives $\alpha\ge(\Omega(\log m))^{\Omega(m/\log m)}$. By (7) the hereditary tariff obstruction is impossible for this block family.

In fact this version has a fast grouping. Use the agreement on the origin and coordinate unit vectors in each block, then translate it by a binary radius-one covering code. For block length $h$ take $r=\lfloor\log(h+1)\rfloor$ and a parity-check matrix with every nonzero $r$-column present, padding with zeros. The kernel has $2^{h-r}$ elements. Every syndrome is corrected by zero or a designated single coordinate, assigning every row to one center. Product groups therefore number $2^{m-\Omega(m\log\log m/\log m)}$, and can be listed in $O^*(2^m)$ by decoding and sorting. This includes a predictor per group, by affine interpolation and translating the quadratic. The 17D charge for a term with this supplied table beats the clock despite the exponential lower bound.

### 7.3 · Remaining scale

For the nonblocked version (8) is an upper bound on agreement, not a matching lower bound. In particular the square-root character estimate cannot certify $\alpha=\operatorname{poly}(m)$ since even full-rank summands alone already give order $2^{m/2}$ in the triangle bound. A stronger argument would need cancellations or a different construction. I leave open whether $3N$, or even $N\log N$, permits the full hereditary obstruction. The requested explicit exponential obstruction is attained in both uniformities. Its existence is compatible with successful grouping on the block family and with the ungrouped inner-product count of 17B for all supplied tables of this phase type. It gives no barrier to new splits, new terms, or a certified approximation in mean.

## 8 · Reproduction and limits

Run [probe_seam19a.py](probe_seam19a.py) from this directory.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B probe_seam19a.py)
~~~

A full Linux run exited zero with no warnings, 14,436 KiB peak RSS and 1.94 user seconds. The probe checks its CPU affinity, niceness and address limit. There are no generated inputs. The deterministic seed is 190601.

**All quotients on six bits.** The toy word is truth mask `0x1e44e8482877f45c`, selected for degree and minimum derivative support from 80 random triangular descriptions using at most 18 products. For each direction space, all cosets are visited. The last three columns are separately minimized over all direction spaces, with the one edit chosen adversarially. Full means trivial period. The last column excludes even affine derivatives in nonzero directions.

| Dimension | Direction spaces | Cosets per space | Full | Full after one edit | No affine derivative |
|---:|---:|---:|---:|---:|---:|
| 1 | 63 | 32 | 11 | 10 | 0 |
| 2 | 651 | 16 | 1 | 0 | 0 |
| 3 | 1,395 | 8 | 2 | 1 | 1 |
| 4 | 651 | 4 | 2 | 1 | 1 |
| 5 | 63 | 2 | 2 | 2 | 1 |
| 6 | 1 | 1 | 1 | 1 | 1 |

The test visits 26,323 fibers and cross-checks 512 distances on all three-bit tables against brute force. One edit kills the last good coset of a two-dimensional quotient in this example. This is a finite stress test. The asymptotic bound is on a different construction at the specified edit rate.

**Products and translations.** The four-variable wedge has 46 zero outcomes and 35 nonzero outcomes of multiplicity six each. The probe checks 576 ranks in the deficient-pivot argument, disjoint leading products and selector restrictions. For a joint list of five masks on two three-bit flats it evaluates all 32,768 triples, checks all 256 Fourier biases by matrix ranks, and inverts the squared biases against the exact two-triple XOR distribution. It tests 2,400 realized triangular shift patterns on eight bits. The largest observed joint difference atom has mass $128/256$, so this toy has weak mixing. The top-tensor contraction test covers 294 chosen columns in all nonempty sets of up to four distinct nonzero three-bit columns. These checks do not simulate the asymptotic constants or certify the probabilistic arguments.

**Pinning.** Sixty independent Gauss sums and 120 exact DAG sign sums agree with brute force. The DAGs have eight live bits plus a fixed or flipped bit, 12 draws at each budget, two terminal gates, and dense affine combinations. Total explicit leaves across the 12 draws were as follows.

| Products | Single | Paired |
|---:|---:|---:|
| 4 | 48 | 48 |
| 8 | 561 | 645 |
| 12 | 1,337 | 2,379 |
| 16 | 1,506 | 2,970 |
| 24 | 1,536 | 3,067 |

The solver always processes the helper list even if some wires turn out to be unused. The figures are costs of that particular implementation. They are not optimal counts.

**Grouping.** The greedy potential takes values $25,13,7,7,7$ on three bits and $129,69,33,15,15,15$ on four. Exhaustive affine predictions give maximum agreements 4 and 6. The probe verifies the translated agreements and the average over all nonempty restricted sets on three bits, then checks 4,094 rows of the explicit syndrome partition through width 11.

### Exit ledger

| Item | What follows | What remains |
|---|---|---|
| One word and the estimator | The rank obstruction tests all affine quotients, arbitrary local linear summaries, arbitrary shifts of the second lookup and the prescribed sparse edits. The separate $t f$ test handles the live derivative. | It does not exclude estimates by other means, general nonlinear summaries, or a promise on a canonical proof. |
| White-box cost | One shared adaptive test per gate, exact leading exponent in the explicit affine leaf model, output obstruction for every fixed $c>1$. | No general lower bound on deterministic CAPP time. In particular the $3N$ hinge remains open. |
| Group cost | Explicit exponential fixed-table examples, including polynomial-time uniform circuits. For quadratics the hereditary ratio is exactly the whole-table ratio. | The near-full ratio in linear or quasilinear MC and unrestricted 17D compilation remain open. |
| Transfer | Correct estimates or sound one-sided certificates within 17B's gap and clock would suffice for the fixed-ratio conditional. | The counterexamples supply no such algorithm and imply no superlinear or superpolynomial lower bound for general circuits. |
