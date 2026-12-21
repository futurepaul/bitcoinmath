# Seam 82F · Polynomial flats, repeated reads and ternary rank

All theorems below are unconditional within their stated classes. Logs are binary except ln. A formula is a tree, size counts variable leaves with multiplicity, and constants and unary gates are free. $B_2$ permits all binary Boolean tables. Bits use $\mathbb F_2$ unless specified. Squarefree polynomials represent all tables by point indicators and are unique by evaluating successively on subsets. A flat is an affine subspace.

## 1 · A stronger deletion inequality

**Theorem.** For every fixed $c<(53/79)\ln 2$, every $L\le cN\log N$ unrestricted formula has a polynomial-dimensional constant flat. The gain over $(2/3)\ln 2$ is strict. The main upper example in §3 rules out extension to $O(N\log^3 N\log\log N)$.

Clean constants and projections. Essential tables are XOR or AND up to flips, by inspecting weights. Call AND types nonlinear. Every literal child of a nonlinear gate allows substitution of its propagating value throughout the sibling, since the other value blocks. Collapse single-variable subtrees and replace any subtree of size at least four on just two variables by its table. If XOR combines a nonlinear two-literal gate with a literal on one of its variables, reduce to two leaves. When a nonlinear two-literal gate has a nonlinear parent, in its sibling replace every two-literal test of the **same exceptional pattern** on those two variables by a constant. Indeed the first gate indicates one assignment up to complement. Only when its output propagates through the parent does the sibling matter, and on that event the other test is fixed. Repeat strict reductions until stable.

Let $\ell,m,H,T$ count leaves, nonlinear gates, nonlinear gates with exactly one literal child, and nonlinear gates with two literal children. For each current coordinate delete it with either value at half weight. Rates sum these weights over coordinates, including unused ones. We prove for $P=158\ell-53m-8H\ge0$ that
$$
 \text{rate of loss of }P\ \ge P+53m-1. \tag{1}
$$

For each deletion first form the tree induced by the other leaves, suppressing unary vertices without yet exploiting blocking. All nonliteral subtrees survive this stage. Next erase each remaining partner literal of a blocked $T$ gate. These two stages together are called provisional. They describe the tree shape, with blocking constants allowed to ignore a surviving input until propagation. The second stage costs exactly $T$ leaves in rate. Write $X$ for the rate of XOR vertices lost in this second stage. Write $E$ for all further leaf loss in rate. Immediately erase opposite subtrees of blocked $H$ literals. These contain no occurrence of the deleted variable and are disjoint for that variable, hence untouched provisionally. Their rate $E_0$ is at least $H$.

The total leaf loss rate is $\ell+T+E$. Nonlinear loss rate is at most
$$ H+2T+T-X+E_0+2(E-E_0)\le 3T-X+2E . \tag{2}
$$
Indeed only literal incidences can suppress a gate initially. Induced-tree pruning thereafter loses at most one binary gate per extra leaf, by the full binary tree identity. A semantic replacement on two variables of size $s\ge4$ by two leaves can lose at most $s-1\le2(s-2)$ nonlinear gates. The size-three XOR rule loses at most one. Other reductions use ordinary pruning and flips. In this accounting one can implement a blocked gate by erasing all leaves in its ignored side and propagating the constant, then suppress all resulting unary paths. No semantic test is needed until propagation ends.

Call a $T$ gate good if its parent is nonlinear with two nonliteral children and for at least one deletion of its own literal at the propagating value the sibling retains at least two provisional leaves. Write $G$ for their count. Then the rate of loss of $H$ is at most
$$ 5H-G/2+2E. \tag{3} $$
An original $H$ can vanish provisionally by deletion of its literal or by its other side shrinking below two. Choose two leaves there. Each can vanish only for its own coordinate or that of a partner at a $T$ gate. This gives at most five coordinates in all. Each good gate earns a new $H$ with weight at least a half. These credits are distinct per deletion since exactly one side becomes a literal. Each further single-leaf pruning loses at most two $H$'s, the suppressed vertex and possibly the parent when a child becomes literal. Whole-subtree deletions can be serialized for this shape count. For a two-variable reduction to two leaves, the old subtree has at most $s-2$ such gates since it contains a cherry, and the parent keeps a nonliteral child. Reduction to one or zero leaves obeys the same two-per-loss bound, including suppression above it.

Here is the packing used with (3).
$$ T\le 1+4(G+H+2X). \tag{4} $$
A $T$ at the root costs one. Those with XOR parent number at most $2X$, since when blocked that parent disappears in stage two, having survived stage one by the size-three rule. At most two children charge it per event. Those with an $H$ parent number at most $H$. Call the remaining nongood ones bad. For each bad gate consider the two propagating deletions. Its sibling has at most two surviving leaves summed across these events. It must contain another $T$. Otherwise every leaf survives at least once, forcing size two on the same two variables, excluded by cleanup. Of all $T$'s in this sibling at most two contribute any surviving leaf. Every zero contributor must test the same two variables with the exceptional pattern opposite in both positions to the original pattern, since either deletion must erase both leaves. On a nested chain of bad gates (each next gate inside the preceding sibling) at most one later bad gate can be such a zero contributor relative to the first, by the repeated-pattern rule. Thus any such chain has length at most four including its first member.

More precisely, assign each bad gate to a nonbad $T$ below it by continuing inside siblings until a nonbad gate is reached. For a given recipient the charging parents lie on its ancestor path. Two bad children cannot share a parent, since two cherries there either have the same variable pair, excluded by cleanup, or each can delete an unshared variable and is good. Thus chargers form a chain. If four charge, the first sees three later bad gates and the recipient. At least two of these four would be zero contributors, impossible since the earlier of those two is bad. There are at most three chargers per recipient, proving (4).

Combining the rates gives loss minus $P$ at least
$53m-T-32H+36E+53X+4G\ge53m-1$.

## 2 · Adaptive choice and affine cleanup

With $n>1$ coordinates choose the coordinate and bit maximizing the actual loss after cleanup. This includes all effects of frequency and blocking. By (1)
$$
 {P_n\over n}-{P_{n-1}\over n-1}\ge {53m_n-1\over n(n-1)}.
$$
For $0<a<1$, summing down to $\lceil N^{1-a}\rceil$ gives some stage with
$m_n/n\le (158L/N+o(1))/(53(a\ln N+o(1)))$
by harmonic averaging. For the stated $c$ choose $a<1$ close enough to one that this is below two by a fixed margin.

On any current affine space a subtree with $r$ nonlinear gates can be held at an attainable value by at most $r+1$ equations. At a witness point fix one now affine input of each nonlinear gate bottom up, then the affine output. Suppress constant inputs before each operation below. For a nonlinear gate without nonlinear ancestor and with $r>D$ nonlinear gates in its subtree, force the child of smaller nonlinear count to block, costing at most $(r+1)/2$. Nonconstant children attain both bits. The killed trees are disjoint, so total codimension is at most $(1+1/(D+1))m_n/2$. For fixed sufficiently large $D$ a linear fraction of $n$ dimensions remains, at degree at most $D+1$ by addition and multiplication.

A polynomial of degree at most $b$ for fixed $b\ge2$ on $l$ bits has a constant flat through zero of dimension $\Omega_b(l^{1/(b-1)})$. Given $j$ directions spanning such a flat, require all new coefficients to vanish. For each subset of $i<b$ old directions take their successive differences at zero followed by the difference in the new vector. These are the coefficients by subset expansion, of degree at most $b-i$ since differences lower degree. On a complement of dimension greater than $\sum_{i<b}(b-i)\binom ji$ a nonzero solution exists. The product of one plus each test has even sum since every monomial misses a coordinate, and zero contributes one. This proves the theorem.

**Limits.** Frequency alone need not distinguish any inputs. For even $h$ on $N=2^h$ bits XOR the products of child parities at every dyadic block of even height $2,4,\ldots,h$. Every bit occurs $h/2$ times, and half the dimensions remain by setting the left bit of every bottom pair equal to its right bit (height-two and higher factors all vanish). Nor can one demand two nonlinear eliminations per affine equation for arbitrary lists. The polar of a quadratic $Q$ is $Q(x+y)+Q(x)+Q(y)+Q(0)$, bilinear by expansion. The sum of $r$ disjoint bit products has polar rank $2r$ by its swap blocks. A codimension-$b$ restriction loses at most $2b$ rank by deleting basis rows and columns. Any formula with $m$ nonlinear gates becomes affine at cost at most $m$ by the witness procedure without its last step. Thus at least $r-b$ gates are still necessary, attained by zeroing one factor per killed product for $b\le r$.

## 3 · A semantic upper example near linear size

**Theorem (probabilistic).** There exist XORs of products of parities of size $O(N\log^3 N\log\log N)$ whose degree on **every** flat of dimension at least $32d(\lceil\log N\rceil+2)$ equals their original degree $d=\lceil 4\log N\rceil$. In particular this gives size $O(N^{1+\epsilon})$ for every fixed $\epsilon>0$ with subpolynomial maximum constant dimension. The unrestricted question for every constant times $N\log N$ remains open.

Use sufficiently large $N$, $k=8d$, $b=4k$, $R=N^2$. A direction is parametrized by a matrix with $N$ rows. We will test even noninjective $b$-parameter maps. For a dyadic $s\le N$, call a matrix eligible if it has at most $2s$ nonzero rows and at least $s/32$ rows outside every subspace of dimension less than $k$ in the row space ambient $\mathbb F_2^b$.

**Compression.** Every direction of dimension at least $b(\lceil\log N\rceil+2)$ contains the image of an eligible map at some scale. In the original parametrization let $m$ count nonzero rows. If more than half of them are contained in a subspace of dimension less than $b$, restrict parameters to its annihilator and take new coordinates. This costs less than $b$ dimensions and more than halves the support. Within $\lceil\log N\rceil+1$ steps we must stop, since the map stays injective on a positive dimension. Take $s\le m<2s$ dyadic.

Project the remaining rows by a random linear map to $b$ coordinates, equivalently precompose the parametrization with its transpose. To see that a good projection exists, sample $8k$ independent uniform nonzero rows by index before projection. Until rank $3k$ each step increases rank with probability at least a half. Thus failure to reach $3k$ has probability at most $2/k$ by coupling to $8k$ fair coins and using variance. The first $3k$ independent rows stay independent with probability at least $1-2^{-k}$ by a union bound on nonzero combinations. Hence some projection gives probability greater than a half of rank at least $3k$ in the sampling experiment. If fewer than $m/32$ projected rows lay outside a subspace of dimension less than $k$, the expected number of sampled outsiders would be below $k/4$, and reaching $3k$ would have probability at most $1/8$. This proves eligibility.

**Escape calculation.** Write $\bigwedge^j V$ for the space with basis the $j$-subsets of the $b$ indices, $V=\mathbb F_2^b$. Multiply basis sets by disjoint union, giving zero on intersections. The product of $d$ affine forms has degree-$d$ coefficients equal to the wedge of their linear parts, by expansion. In particular translations need no union bound.

At scale $s$ generate each parity by taking $4B$ batches, with $B=\lceil\log(32d)\rceil$, each of $\lceil 64 N/s\rceil$ uniform independent coordinate samples with replacement, independently including each occurrence with probability a half. For any eligible map its linear part $v$ lands in any fixed space $D$ of dimension at most $4d$ with probability at most $1/(8d)$ for large $N$. Indeed in each batch try to extend the span modulo $D$ by one sampled row, stopping at $B$ extensions. The dimension tested is below $k$, so conditional failure has probability at most $e^{-2}$. The chance of at least $3B$ failures is at most $2^{4B}e^{-6B}\le2^{-B}$. Otherwise fair inclusion yields a uniform vector in a sampled span of quotient dimension at least $B$, costing at most $2^{-B}$ more.

Fix any degree-$d$ space $W$ of dimension at most $R$. For independently sampled factors $v_1,\ldots,v_d$ maintain the part $U$ of $W$ divisible by the wedge of all previous factors, starting at $W$. If a dependent step occurs put $U=0$ permanently. For an independent prefix of length $i$, change basis to put these vectors first. Divisibility means all terms contain those $i$ coordinates. Removing them identifies $U$ with a space of degree $j=d-i$ in the quotient. This change of basis is valid since linear substitution in the square-zero algebra respects the relations (every linear form squares to zero) and the inverse substitution undoes it.

For any independent list of quotient vectors $w_l$, the sum of dimensions of the parts of $U$ divisible by $w_l$ is at most $j\dim U$. Indeed put that list first in a common basis. In row echelon form every leading position of a vector of $U$ is one of its pivot sets. The subspace divisible by coordinate $l$ can only use leading sets containing $l$, and each pivot has just $j$ indices. Thus if $U\ne0$ the vectors preserving more than half its dimension lie in a space of dimension at most $2j$ (take a maximal independent list). Its inverse image has dimension $\le i+2j\le 4d$. With $U=0$ no exceptional set is needed. Hence the expected remaining dimension per step is at most $(1/2+1/(8d))\dim U$. Iteration gives
$$ R(1/2+1/(8d))^d\le e^{1/4}N^{-2}. $$
The chance of dependence is at most $1/8$ by the same subspace bound per step. A nonzero wedge in $W$ forces final dimension at least one. Thus each trial escapes any such $W$ with probability at least a half.

**Simultaneous rank and signs.** At every scale take $M=128sb$ independent products. For a fixed eligible matrix their degree-$d$ vectors reach rank $r=8sb$ except with probability $\le 2^r(3/4)^M$. Indeed until this rank (below $R$ for large $N$) each success probability is at least a half. Continue with artificial successes thereafter and apply Markov to two to the negative number of successes. XOR products with independent fair inclusion bits, across all scales. Given rank at least $r$, even after fixing all other scales the chance the entire top part vanishes is at most $2^{-r}$ by linear algebra. There are at most $(2s+1)(N2^b)^{2s}$ matrices to check at scale $s$ by listing indices and rows. The sum over dyadic scales of these counts times the two failure bounds tends to zero. Thus some formula works simultaneously. A flat meeting the stated dimension threshold of smaller degree would contradict compression since affine substitution never increases degree. Size per scale is $O(sb\,d B N/s)$, proving the claimed total.

This is a semantic obstruction even to constant-degree reduction. In particular no fixed positive power of $N$ is guaranteed at that size. It does not contradict bounded product depth at $CN\log N$.

## 4 · A pure power with arbitrary path lengths

**Theorem.** Use independent bits of arbitrary biases $p_i$, either sign at each literal, binary AND/OR gates, and at most two occurrences per variable. Define level zero to consist of read-once formulas. At the next level assemble any number of preceding-level tests along one path, with either gate at every step (the last test is the terminal subtree). At each level also allow arbitrary AND/OR trees joining independent pieces of this level on disjoint variable sets. For any fixed number $h$ of path levels, size $S$, and weights $w_i\ge0$,
$$
 I_w(f)=\sum_i w_i v(p_i)\Pr_{X_{-i}}[f(0)\ne f(1)]
 \le C^{h+1} v(Ef)^\eta \left(\sum_{\rm occurrences} w_i^{1/\beta}\right)^\beta ,
 \qquad v(x)=x(1-x).
$$
The arguments fix bit $i$. Here $\varphi=(1+\sqrt5)/2$, $\beta=1-\log\varphi$, $\eta=\varphi/\sqrt5$. Unit weights give pure $S^\beta$ without any size balance, variance gap or bias restrictions. Pairings across tests are arbitrary. In particular the result covers arbitrary read-two DNFs and CNFs (remove duplicate literals or constant terms). It also allows arbitrary read-once trees as tests, including all-paired inputs. This does not bound the path levels by a constant for general formulas.

Put
$W_f=\sum_i w_i\Pr[X'_i\ne X_i\mid X][f(X)\ne f(X+e_i)]$
for an independent copy $X'$. Conditioning off bit $i$ gives $E W_f[f=e]=I_w(f)$ for each bit $e$. Write $M$ for the occurrence sum in the theorem. We prove simultaneously for positive integers $j$
$$ E W_f^j\le (j!)^D(K M^\beta)^j v(Ef)^\eta \tag{5} $$
for absolute integer $D$, starting with $K=2$ and multiplying by an absolute constant per path level. Zero mass is trivial.

**Independent joins.** Put $q=1/(1-\beta)$, $a=q\eta$, $b=q(1-\eta)$, $s=a-b$. We use $s/b=\varphi$, $s>b>0$, $\eta<3/4$, $\beta+\eta>1$ (the last follows from $\varphi^7<32$ and $\eta>5/7$). For means $x,y$ at AND, define
$$ (U,V)=(y v(x)^\eta,x v(y)^\eta)/v(xy)^\eta . $$
Ignoring deterministic outputs which have zero moments, $U^q+V^q\le1$. Indeed this says $y^b(1-x)^a+x^b(1-y)^a\le(1-xy)^a$. Substitute $u=(1-x)/(1-xy),z=(1-y)/(1-xy)$. It suffices to bound $u^s(1-z)^b+z^s(1-u)^b$ by one on the square. The boundary works. Multiplying the two interior critical equations gives odds product $\varphi^2$. Parametrize the two odds by $\varphi e^t,\varphi e^{-t}$ with $t\ge0$ by symmetry. On the curve the positive to negative term ratios in the two partials are reciprocal, so the derivative along it has the sign of the first log ratio
$$ (2s-1)t-(s-b)\ln((1+\varphi e^t)/(1+\varphi e^{-t})). $$
Dividing by $t>0$ gives a strictly increasing function since the logarithm starts at zero and its derivative $u+z$ decreases with derivative $(u-z)(1-u-z)<0$. There is no positive local maximum. At zero the value is $2\varphi^{-q}=1$.

At independent AND, $W=BW_A+AW_B$. With smaller mass fraction $t$ first, pure terms in (5) cost at most $Ut^{j\beta}+V(1-t)^{j\beta}$ after normalization. Hölder gives at most one for $j=1$. For $j\ge2$ the slack is at least $c(t+1-V)$ for absolute $c>0$. When $V\ge1/2$, Young's inequality gives
$Ut^{2\beta}\le2^{-\beta}(U^q/q+\beta t)\le2^{-\beta}(1-V+\beta t)$
and $V(1-t)^{2\beta}\le V-\beta t$. Otherwise use compactness since the sum at exponent $2\beta$ is at most $(t^2+(1-t)^2)^\beta<1$ for $t>0$ and at most a half at zero. Dropping indicators and using independence, mixed terms of orders $i,j-i$ cost at most
$$ \binom ji^{1-D}t^\beta ((1-x)(1-y)/(1-xy))^\eta
 \le \binom ji^{1-D}(t+1-x). $$
Here $V\le x^{1-\eta}$, so $1-x\le (1-V)/(1-\eta)$. The binomial powers sum to at most $j^{2-D}$, absorbed for large $D$. OR follows by complementing, and literals satisfy (5) since $EW^j\le 2w_i^j v(p_i)$.

## 5 · Survival and moments with overlapping tests

The following argument handles the dependence along one path. For nonnegative functions $g_i$ of independent bits with each bit used by at most two functions,
$$ E\prod_i g_i\le\prod_i(Eg_i^2)^{1/2}. \tag{6} $$
Integrate one bit at a time by Cauchy on its at most two factors (use a unit partner if necessary). The successive conditional square norms compose by averaging.

Let $A_i$ be the path tests ordered from the root, $p_i^*$ their probabilities of blocking the remaining path, treating the terminal as always blocking. Put $W_i=W_{A_i}$. A changing bit changes at least one test up to and including the first blocker in the original input. Thus
$$ W_f\le\sum_i W_i [\text{all earlier tests propagate}]. $$
Group by $l=\lfloor\sum_{a<i}p_a^*\rfloor$. Each group has sum of blocking probabilities at most two. The event of reaching its first test has probability at most $e^{-l/2}$ by (6) and $1-x\le e^{-x}$.

Normalize $Y_i=W_i/(KM^\beta)$, $c_i=(M_i/M)^\beta$, with $M_i$ test mass. Write $v_i=v(EA_i)$. Within a group $\sum v_i\le 9/4$ allowing the terminal separately, $\sum c_i^{1/\beta}\le1$, so
$$ \sum E Y_i\le\sum c_i v_i^\eta\le (9/4)^{1/q},\qquad \sum c_i^4\le1 $$
by Hölder, $\eta q>1$ and $\beta>1/4$ (use $\varphi^4<8$).

We claim $\|\sum_{\rm group}Y_i\|_j\le C_D j^D$. For $P_i=Y_i[Y_i\le1]$, $E e^{2P_i}\le1+(e^2-1)EY_i$ by convexity. Hence (6) bounds $E\exp(\sum P_i)$ by a constant. For $Q_i=Y_i^{1/D}[Y_i>1]$ and small fixed $\lambda>0$,
$$ E e^{2\lambda Q_i}\le 1+C_D c_i^4 . $$
Indeed the order $m\ge1$ term uses $E[Y_i^{m/D}[Y_i>1]]\le (r!)^D c_i^4$ with $r=\max(4,\lceil m/D\rceil)$ by (5). The resulting series converges for small $\lambda$ since $(r!)^D/m!\le C_D^m$ by $r!\le r^r$, $m!\ge(m/e)^m$ (integrate $\ln x$), and $Dr\le m+4D$. Thus $E\exp(\lambda\sum Q_i)$ is bounded by (6). A bounded exponential moment gives norm of order $j$ at most a constant times $j$ by the exponential series. Since $\sum Y_i\le\sum P_i+(\sum Q_i)^D$, the claim follows.

Using Hölder with the reach event at order $2j$ and summing norms across groups would cost $\sum_l e^{-l/(4j)}=O(j)$. To keep the same $D$ use the following refinement. Let $L$ be the group index of the actual first blocker. No integer group up to the last is skipped since each probability is at most one. For $t\ge1$ the probability $L\ge\lceil t\rceil$ is at most $e^{-t/2}$ by (6). In the first $\lceil t\rceil$ groups together the bounds above still give $E\exp(\lambda\sum Q_i)\le C_D$ since the fourth powers sum to at most one globally. For small terms, $E\exp(\sum P_i)\le\exp(C_D\lceil t\rceil)$ by multiplying the individual bounds in (6). By Markov, except with probability $O_D(e^{-t/2})$, the path stops within these groups, their small sum is $O_D(t)$ and their large sum is $O_D(t^D)$. Thus $W_f/(KM^\beta)$ has $j$-norm $\le C_D j^D$ (integrate the tail of its $D$-th root, or sum over integer $t$ to bound an exponential moment).

To restore the output variance put $p=\min(Ef,1-Ef)$ and $R=C_D(4j)^D KM^\beta$. The directed identity gives $EW_f\le 2R p^{1-1/(4j)}$. Interpolate the first and $4j$-th moments by Hölder with powers $3j/(4j-1),(j-1)/(4j-1)$ on the expectations. This yields $EW_f^j\le2R^j p^{3/4}$. Since $p\le2v(Ef)$, $\eta<3/4$ and $j^j\le e^j j!$, this proves (5) with an absolute multiplier on $K$.

**Sharpness and limitation.** Perfect NAND levels on independent inputs of mean $p=1/\varphi$ preserve that mean and multiply influence by $2p=2^\beta$ per level. Negations push to the leaves. Even two identical copies joined by AND give a read-two example up to a constant. On the other hand, use a perfect binary tree of depth $h$ with each bottom sibling pair sharing its own bit and each higher sibling split sharing a new pair of occurrences, one in each side (append the extra literals within bottom positions). Every original split is dependent. A single path misses one entire depth-$(h-1)$ subtree, so the displayed syntactic decomposition can require arbitrarily many levels even with unrestricted independent joins. This witnesses a limitation of that decomposition. The pure power for all read-two trees even under fair inputs, and any example with unbounded $I/S^\beta$, remain open here.

## 6 · TRY 81X.hadamardrig to 82F.b2size · SPLIT PORT

**PORT (unconditional structured bound).** Split the $N=2n$ bits into $x,y$ and take inner product modulo two. In a $B_2$ tree call a subtree mixed if its leaves touch both sides. Only at gates with **two mixed children** $A,B$ impose the following structure. The intersection indicator $AB$ agrees, outside a set of uniform measure $\epsilon_g$, with a ternary matrix of rank at most $r_g$. For example a union of $r_g$ disjoint row-column rectangles suffices there, and empty intersections off the error set cost zero. For $n\ge16$, formula error $\epsilon$ and $\epsilon+\sum\epsilon_g\le1/100$ we have
$$ 1+2L+\sum_g r_g> n^2/80 . $$
This gives $\Omega(N^2)$ even with bounded **average** rank charge and arbitrary one-sided computations. The class with zero intersection cost can compute every table by OR of disjoint accepting point rectangles (combine local indicators by AND). The result concerns size and permits approximation.

To prove it, interpolate each bit gate on its four entries as $a+bA+cB+dAB$ over $\mathbb F_3$ by taking differences. At a two-mixed merge use the prescribed matrix in the last term and add the child approximations, costing their summed ranks plus $1+r_g$. At a gate with one local child, evaluate that child exactly. The other approximation is scaled on rows or columns and added to a local matrix, costing at most one more rank. Entirely local subtrees have rank at most one. This gives rank at most $2L+\sum r_g$ by tree counting after removing constants and unary chains (flips can be absorbed in adjacent tables, or one can retain literal signs and compose the output flip with the gate). Here structural charges apply to the resulting binary tree with flips absorbed. Errors lie in the union of exceptional sets. Turning the bit into its sign adds at most one rank.

**Ternary rigidity proof.** Write $M=2^n$, $\chi_y(x)=(-1)^{x\cdot y}$. Suppose a ternary rank-$r$ approximation to this sign table is $a_x\cdot b_y$ (choose a column basis). Keep rows $X$ with error at most $1/50$, at least half by averaging. Put $\omega=e^{2\pi i/3}$, $\phi_\nu(x)=\omega^{\nu\cdot a_x}$,
$F_y=E_X\chi_y\phi_\nu$, $F=F_0$, $T_j=E_\nu |F|^{2j}$ with uniform ternary frequencies. Thus $T_0=1$, $T_j\ge3^{-r}$ from zero frequency. Orthogonality by summing characters gives $\sum_y |F_y|^2=M/|X|$. Also $T_1=1/|X|$ by orthogonality since distinct retained rows cannot have equal labels (true rows disagree on half the columns).

For $j\ge2$ weight frequencies by $|F|^{2j}/T_j$ and sample a uniform column. For any errors with $E_y|e_y(x)|^2\le v$ on each retained row,
$$ E_{\rm sampled}|E_X(e_y\phi_\nu)/F|^2\le v. $$
Indeed average $|F|^{2j-2}|E_X(e_y\phi_\nu)|^2$ over uniform frequencies. Expansion retains only row tuples with the two halves of $j$ labels having equal sum. Their fraction is $T_j$ by the same expansion, and the two error factors cost at most $v$ by Cauchy over columns. For $R=T_j/T_{j-1}$ orthogonality also gives $E_{\rm sampled}|F_y/F|^2\le 2/(MR)$.

Set $h_y=\omega^{a_x\cdot b_y}$, $e_y=h_y+1/2-i\sqrt3\,\chi_y/2$. Both $e_y$ and $\chi_y e_y$ have $v=3/50$ since squared distances of distinct cube roots are three. If $R>2^{15}/M$, with probability at least $1/8$ the ratio $|F_y/F|$ is at most $1/32$ and the two error ratios at most $5/16,5/8$. The union bound costs at most $1/16+(3/50)((16/5)^2+(8/5)^2)$. On this event both $|F(\nu+b_y)|,|F_y(\nu+b_y)|$ are at least $|F(\nu)|/8$ by expanding $h_y,\chi_y h_y$ (lower ratios $1/2-\sqrt3/64-5/16$ and $\sqrt3/2-1/64-5/8$). Integrate over this event with uniform measures, bounding $|F|^{2j}$ by $8^{2j}|F(\nu+b_y)|^{2j-2}|F_y(\nu+b_y)|^2$. Translation and the square sum give $T_j/8\le 8^{2j}(2/M)T_{j-1}$. Either way $R\le 2^{6j+4}/M$. Multiplication yields $r\log 3\ge t(n-7)-3t^2$ for every positive integer $t$. Round $(n-7)/6$ to nearest, losing at most $3/4$. Then $(n-7)^2/12-3/4>n^2/50$ for $n\ge16$, and $\log 3<8/5$.

**STOP for unrestricted linear charges.** The same inner product uses $2n$ leaves by XOR of pair products. Its sign has full rank by orthogonality ($M$ invertible modulo three). Thus even approximate ternary rank cannot be charged linearly to unrestricted leaves. For fixed rank-$b$ ($b\ge1$) affine lifts with varying translations, including any rigidity-selected subset, log table count $\log T_A$ is at most $\min(N,2^b)$. Each test uses at least $b$ nonzero coordinate rows. With nonnegative weights totaling at most one on each active row, summed log counts are $O(N^2/\log N)$ since $\min(N,2^b)/b=O(N/\log N)$ by splitting at half log. In a fixed formula, a test with $L_A$ charged leaves has $(\log T_A-1)_+\le 4L_A$ (for $L_A>0$, the induced tree has $2L_A-1$ unary path slots, each a four-way choice absorbing shifts, giving $\log T_A\le 4L_A-2$; for $L_A=0$, $\log T_A\le 1$, so the weighted total is $\le 4L+N$). The ceiling is attained in order. Use $m$ selector bits and $\lfloor m/b\rfloor$ blocks of $b=\lceil\log(m+1)\rceil$ bits. XOR over blocks the same sum of $m$ distinct nonconstant squarefree monomials multiplied by the corresponding selectors. With other blocks zero each block has $2^m$ distinct tables. This proves sharpness for that counting rule. A stronger unrestricted lower bound remains open here.

## Finite replay and status

The exact probe enumerates ordered read-once AND/OR/XOR trees through six leaves, plus a repeated-pair check. It compares cubic wedges with truth-table coefficients and enumerates all 1,395 three-dimensional spaces of quadratic coefficients in four variables. For each, taking independent vectors in decreasing order of divisor dimension maximizes the sum because at every threshold the greedy list spans all vectors above it. It checks the dyadic bounds, cyclic overlapping paths under biased bits, ternary ranks and numerical error bounds. These are finite diagnostics. The proofs above are independent of them.

No conditional theorem is needed. The open gaps concern size between the two logarithmic regimes, arbitrary nesting in the read-two problem, and unrestricted lower bounds beyond the counting ceiling.
