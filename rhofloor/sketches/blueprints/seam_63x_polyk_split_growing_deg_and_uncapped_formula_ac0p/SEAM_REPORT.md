# Seam 63X · Diagonal punctures, formula masks and packed private selection

Stage 1, Lane X, base `1ced93af6d237200a430736350bf553d65c71356`. [Exact finite replay](probe_seam63x.py). Binary logs. These are paper proofs. No claim of Lean closure or priority.

* **A.** The field recurrence admits a polynomial split by freezing *whole* groups. The singular Boolean analogue needs a new diagonal measure. The resulting bound for the sum of absolute puncture gaps at block length $d+1$ is $2^{O(d^2+(p-1)d+\log p)}$ for all primes and $2^{O(d)}$ for $p=2$. In particular fixed odd primes reach $d=o(\sqrt{\log n})$, and characteristic two reaches $d=o(\log n)$ at subpower loss. The simultaneous-halving experiment alone would not establish either Boolean claim.
* **B.** I get unrestricted counts for a formula syntax with arbitrary local computation and low address degree after cancellations, and exponent $1/(2+2\alpha+\beta)$ with **private exceptional coordinates** in addition to 60X's modular directions. The full private rank can be linear in the word budget up to subpowers. I give failures of both suggested transfers to unrestricted syntax. The unrestricted superquadratic / superlinear and depth-two $>1/3$ questions remain open here.
* **C.** A self-contained selector costs $O(M\log(M+2)(1+\log\log(M+2))^4+G)$ for $M$ bit pairs and verifier work $G$. The key distinction is distance **relative to the data**. Off-diagonal products can have short words. No multiplicative-code theorem is needed. This improves the elementary cubic logarithm but leaves the linear and single iterated-log targets open.

## Loop 1 · Square the field sum with all coincidences accounted for

Use the phase and disjoint groups of [55X, Loops 1–3](../seam_55x_witness_hidden_3cnf_deg4_phase_and_ac0p_isolation/SEAM_REPORT.md). All weight vectors are complex, entrywise bounded by one and multiplied across groups. Empty groups in a positive-order sum give zero. At order zero take the mean. On independent uniform field scalars put $F=e_p(P)$, $e_p(u)=\exp(2\pi i u/p)$, $\deg P\le r$. Write
\[
 L=\sum_{i_j\in G_j}\prod_j c_{j,i_j}\ \widehat F(\textstyle\sum_j h_j e_{i_j}),
 \quad\widehat F(a)=\mathbb E_z F(z)e_p(-a\cdot z),\quad h_j\ne0 .
 \tag{1}
\]
The groups are pairwise disjoint. I claim $|L|\le H_{r,k}=(4\cdot3^r)^k\sqrt{k!}$, uniformly in the ambient dimension.

**Polynomial split.** Induct in $(r,k)$ lexicographically. A constant phase has no nonzero frequencies. For $S\subseteq[k]$ leave its indices unsummed in (1), including their weights, and write $D_S$ for the sum of squared moduli of this array. Freeze *all variables in the groups of* $S$. The remaining sum, as a function of those variables, is bounded by $H_{r,k-|S|}$ for $S\ne\varnothing$. Its coefficients on the distinct product characters indexed by the unsummed tuple give exactly the required array before its own weights. Orthogonality gives
\[
 D_S\le H_{r,k-|S|}^2,\qquad
 \sum_{S\ne\varnothing}D_S\le H_{r,k}^2\sum_{s=1}^k
                  \frac{(4\cdot3^r)^{-2s}}{s!}< H_{r,k}^2/15 .
 \tag{2}
\]
For independent fair index signs, $2^k L_{\rm left}$ has mean $L$ and variance exactly the sum in (2), by expanding the selectors and orthogonality of all nonempty sign products. The right half has the same variance. Thus for $|L|>H_{r,k}$ both renormalized halves exceed $|L|/2$ in modulus with positive probability by a union bound. More generally, with majorants $H_j$ on frozen sums satisfying $H_j/H_{j-1}\ge 4\sqrt j$, this works above $H_k$ by the same calculation. That is a polynomial threshold relative to the preceding envelope when taking equality. A one-slice estimate alone does not give (2).

**Sharper product closure.** In $|L|^2$ every pair of tuples coinciding on at least the coordinates of $S$ contributes to $D_S$. Inclusion-exclusion bounds the cost of removing all coincidences by (2). The remaining sum equals $4^k$ times the expectation of the left sum times the conjugate right sum. For disjoint boxes the identity
\[
 \widehat F(a)\overline{\widehat F(b)}
   =\mathbb E_h e_p(-a\cdot h)
           \widehat{F(\cdot+h)\overline{F(\cdot)}}(a-b)
 \tag{3}
\]
follows by taking the two independent inputs to be $z+h,z$. The difference has degree $\le r-1$, and the prefactor separates into individual weights. Hence the disjoint contribution divided by $H_{r,k}^2$ is at most
$4^k H_{r-1,2k}/H_{r,k}^2\le(8/9)^k$ by $\binom{2k}k\le4^k$. This plus $1/15$ is below one for $k\ge1$. This closes the induction without a numeric surrogate for the [62L-B recurrence](../../lean_round62l/REPORT_62L_B_LANE_55X.md).

**Attack.** Even with small slices one cannot infer the multi-index Bessel bound for arbitrary arrays. A $2^a$ by $2^a$ Walsh matrix has entries of modulus one, yet the all-unsummed squared sum is $2^{2a}$. More importantly the Boolean alternating measure below charges a null point, and evaluation there is unbounded on $L^2(\mu)$. Transferring (2) by treating that functional as a density would be invalid.

## Loop 2 · A diagonal for the singular measure

Put $b=d+1$, $U_b=\{0,1\}^b\setminus\{0\}$, $\mu=\mu_b$ uniform on $U_b$, and $\nu=\nu_b=\sum_x(-1)^{|x|}\delta_x$ on the full cube. Take $F=e_p(P)$ on independent $\mu$-blocks, with total bit degree $\le d$. In the analogue of (1) replace each chosen site's law by $\nu$. For a designated $s$ of the $k$ groups keep indices unsummed and take the **Euclidean norm** over those tuples after summing the others. Denote this quantity by $V$. All sites outside the groups are also averaged. I will prove
\[
 V\le B_{d,k}\eta_{d,k}^s,\quad
 B_{d,k}=(2^{a_d}(k+1)^8)^k,\quad
 \eta_{d,k}=\frac{2^{-16b}}{k+1},\qquad
 a_0=0,\quad a_d-a_{d-1}=
 \begin{cases}128&p=2,\\128b&p\ne2.\end{cases}
 \tag{4}
\]
A designated group becomes a **forced coincidence** in the square. It is essential to save a factor for *each* such group.

On a pair of copies write $O=\nu\otimes\mu$, $D=\nu\otimes\nu$, and use transpose for the other orientation. Write $l_u=\delta_{u0}-\delta_{u1}$, with $u$ of length $d$. For $d\ge1$ take
\[
 G=\sum_u(-1)^{|u|} l_u\otimes\delta_{u1},\qquad
 J=\sum_u(-1)^{|u|} l_u\otimes l_u .
 \tag{5}
\]
In characteristic two only, **average $G$ over a uniform binary shift $h$** replacing $u1$ in the second slot by $(u\oplus h)1$. Keep $J$ unchanged. The errors $E=G-O$, $E_*=J-D$ have both marginals zero. The first vanishes on $y=0$ and the second vanishes at $(0,0)$, since $J(0,0)=1$. Replacing $J$ by zero would lose precisely this last property.

Call a centered measure supported on $U_b$ ordinary. Each error is a linear combination of products with each factor either $\nu$ or ordinary of density norm $\le1$ in $L^2(\mu)$. In $E$ only the first factor can be singular. In $E_*$ at most **one** factor can be singular. The absolute coefficient sum is at most $K=2^{8b}$ in either case. Indeed choose $v\in U_b$ and expand a zero-marginal array $A$ as $\sum A(x,y)(\delta_x-\delta_v)\otimes(\delta_y-\delta_v)$. At zero subtract $\nu$ from $\delta_0-\delta_v$ to obtain its ordinary remainder. Each ordinary remainder has density norm at most $(2+2^b)\sqrt{|U_b|}$ by variation. The original array has variation at most $2^{2b}+2^{b+1}$, proving the stated allowance for $b\ge2$.

**Live pair experiment.** With probability at least $2^{-b-2}$ apiece one may include in the unmarked law $\mu^2$ the four distributions $(u a,u c)$ for $a,c\in\{0,1\}$, $u\sim\mu_d$. Indeed they are disjoint and each can have mass $(2^d-1)/(2^b-1)^2$. Use precisely $2^{-b-2}$ for each. On a designated site these four choices, replacing the live law by $\nu_d$ and multiplying by the reciprocal probability and the two signs, give $J$. On ordinary group sites use separate mixtures according to orientation. For $G$ only the choices $c=1$ are needed. In characteristic two use instead $(u a,(u\oplus h)1)$ at mass $1/16$ each for $a=0,1$, drawing $h$ uniformly. These components have disjoint supports, each of size $(2^d-1)2^d$, and fit by direct comparison with $\mu^2$. Reverse for $G^\top$. Freeze residual mass to individual pairs. Mixtures may depend on the preassigned group and side of a split, never on the selected index.

Thus a $G$ costs $2^{c_b}$ with $c_b=4$ for $p=2$ and $c_b=b+2$ otherwise. A $J$ costs $2^{b+2}$. Conditional on the choices, every live bit has the **same linear part** in both copies. This holds for the shift only over the binary field. Top degree cancels in $P(x)-P(y)$, leaving degree at most $d-1$ in live bits. Ineligible indices get weight zero. If no live site remains in a required group the term is zero. The missing value $u=0$ is used only on marked sites in the signed sum.

## Loop 3 · Closing the Boolean square and returning to isolation

Fix a finite block cutoff $N$ and induct on $d$ for all group counts. At $d=0$ a mark annihilates the constant. Zero groups always cost at most one. For the current $d$ take $M$ to be the maximum of one and all ratios in (4) through $N$ sites. Nonempty groups give $k\le N$. There are finitely many phase functions and group choices at this cutoff, and the weights range over compact polydisks. For a putative maximizer with $M>1$ abbreviate $B=B_{d,k}$ and $\eta=\eta_{d,k}$. On a side with $k-l$ singular groups, of which $u$ remain unsummed, we can charge
\[
 M B_{d,k-l}\eta_{d,k-l}^u
       \le M B\eta^{u+3l}.
 \tag{6}
\]
Indeed the ratio of the two $\eta$'s to power $u$ costs at most $((k+1)/(k-l+1))^{k-l}$, absorbed by the eighth powers in $B$. Also $a_d\ge48b$. Remaining ordinary marks on *unsummed* indices cost one each by Bessel as in (2), freezing all their groups first and summing the singular squared norm after freezing. Their product densities are orthogonal by centering. The bound applies to every frozen polynomial, including when some other bits have become constants.

**Group expansion.** In $V^2$ the original operator of a designated group sums $D_i$ with weight $|c_i|^2$. Its good version uses $J_i$. In every other group the original contains the diagonal $D_i$ and all distinct pairs $O_i O_j^\top$ with weights $c_i\bar c_j$. The good version keeps only distinct pairs and uses $G_i G_j^\top$. In this notation each untouched site always carries $\mu^2$. Expand the product of good groups as the product of (original plus correction) and solve for the original. All unaffected groups in each correction term stay **original**, including their unrestricted double sums. The corrections per group are
\[
 \begin{array}{c|c}
 \text{designated}&E_*\\
 \text{other}&-D\text{ on the diagonal},\quad
        EO^\top,\ OE^\top,\ EE^\top\text{ on distinct pairs}.
 \end{array}
 \tag{7}
\]
There is no positivity assumption on the summands. Remove the distinctness constraint of each touched off-diagonal group by independently coloring its indices left/right and charging four. The resulting two subgroups are disjoint. Only these touched groups pay this price in the correction terms.

After expanding errors into products, sum all unshared original indices on their respective sides. Shared indices are the unchanged designated indices, the added diagonal indices, and every index bearing an error product. Cauchy–Schwarz over exactly these indices gives the product of two Euclidean bounds (6), including the ordinary Bessel step. The weights can be put on either participating side as appropriate. In particular an unchanged designated group uses one singular index on each side, already paid by $\eta^2$. A new diagonal costs $\eta^2$. A single off-diagonal error either makes its own index unsummed singular, costing $\eta$, or loses a singular group, costing $\eta^3$. The opposite ordinary mark lives on a separate subgroup and costs one. A designated error loses at least one singular group, so even discarding its other savings it costs at most $\eta^3/\eta^2$. This gives total correction factors per group, relative to $(MB\eta^s)^2$,
\[
 \rho_* \le K\eta,\qquad
 \rho\le\eta^2+8K\eta+4K^2\eta^2 .
 \tag{8}
\]
Here powers of $\eta$ multiply by (6), even for many simultaneous losses. Both bounds are below $1/(8k)$. The sum over all nonempty sets of corrections is therefore below $e^{1/8}-1<1/4$. For example the older single-index $M^{3/2}$ estimate has no analogous gain per error. Absorbing that estimate once per group with an exponential coefficient would reintroduce a quadratic cost in $k$.

**Good term.** Color each of the $k-s$ distinct pairs, then apply (5)'s live experiment at every site. Each forced coincidence gives **one** lower-degree group, all now summed. The total is at most
\[
  A=4^{k-s} 2^{2c_b(k-s)+(b+2)s} B_{d-1,2k-s}
                \ \le\ \tfrac14 (B\eta^s)^2 .
 \tag{9}
\]
Indeed the log ratio is at most
$(18+2c_b-2(a_d-a_{d-1}))k+(33b+2-a_{d-1})s-6s\log(k+1)$
using $2k+1\le2(k+1)$. For binary shifts $a_{d-1}=128(d-1)$ absorbs the growing diagonal price after the first degree. For odd primes use the larger increment. Consequently $M^2\le1/4+M^2/4$, impossible at $M>1$. This is the square-root branch of sharp closure, with the mixed terms absorbed **before** taking the root. The cutoff was arbitrary. In particular (4) gives the renormalized fair-split variance bound $\sum_{s>0}\binom ks B^2\eta^{2s}$ without ever postulating a multi-index density at the puncture.

**Back to the actual contrast.** Write $E_i$ for replacing block $i$ by zero. Then
\[
 \sum_i|E_i F-\mathbb E F|
 \le B_{d,1}+(2+2^b)|U_b|\,2(p-1) H_{(p-1)d,1}=:C_{p,d}.
 \tag{10}
\]
Here (4) and aligning weights pay for $\nu$. The remainder $\delta_0-\mu-\nu$ is ordinary of variation $\le2+2^b$, hence a combination of differences $\delta_v-\delta_w$ on $U_b$ at that cost. At each site mix into $\mu$ with probability $1/|U_b|$ a uniform field scalar mapped to $w$ at 1 and $v$ elsewhere. Freeze residual mass. On eligible sites use $\delta_0-\delta_1$ on the scalar with reciprocal mixture weight. Its character coefficients have modulus $\le2$ and zero constant. Each substituted bit interpolates with degree $\le p-1$. Apply (1) frequency by frequency. The interpolation penalty applies **only** to this additive term. At degree $b$, $\sum_i\prod_a(1-x_{ia})$ gives $N|1-e_p(1)|$ in (10), ruling out uniformity. The remaining odd-prime bottleneck in (9) is genuine for this mixture. An aligned live prefix has mass $O(2^{-d})$ under two independent punctured words. Flipping one prefix bit changes its linear coefficient to $-1$, which fails top cancellation for a squarefree monomial using it once.

**Reader model for all loops.** On a satisfiable width-three CNF $C$ count every variable in $n$ and every clause, padding by repetition. A tape independent of the instance supplies a separate reader $R_x(C)$ for each full assignment. Retain exactly $C(x)\land R_x(C)$ with verification free. Bounds apply at every candidate and tape, with unrelated wiring. Value is supremum over tapes' laws of the worst-input probability of exactly one retention on the specified family. Each of $t$ tags has two labeled words. At level $j$ the first $j$ in the chosen order have both labels active, the rest a fair independent forced label. Words are independently drawn given statuses. A legal tag has a unique complete trace. Replacing the next inactive word by a fresh active word preserves every old trace. Conditional on the upgraded instance generation and the position, either child was equally likely to be old (forget the previous label and discarded word). For nonempty and singleton probabilities $q_j,s_j$, and $q'_j$ for nonemptiness on the old child evaluated after upgrading, $s_{j+1}\le2(q_{j+1}-q'_j)$ and $s_0=q_0$. Therefore
\[
 2s_0+\sum_{j=1}^h s_j\le 2+2\sum_{j<h}(q_j-q'_j).
 \tag{11}
\]
Average over levels with these weights. At fixed order and $h=t$ a uniform pattern on the first $i$ tags with length mass $1/(t+2)$ for $0\le i<t$ and twice that at $t$ achieves $2/(t+2)$ on every face by summing $[i\ge j]2^{j-i}$. With random order choose a uniform binary affine hash length from $1,\ldots,t+1$. At length $j+1$ the first factorial moment is $1/2$ and the second at most $1/4$, giving $\Omega(1/t)$.

For (10) use active zero, inactive $\mu_b$, random order, $h=\lfloor t/2\rfloor$. With a pinned true variable put one clause per bit forbidding its label if that bit is one, varying only the pin sign. Pad to $n=\Theta(bt)$ with pinned zeros. For any finite list over the same prime,
\[
 [\exists i:P_i\ne0]=\frac p{p-1}\mathbb E_\lambda
      [\textstyle\sum_i\lambda_i P_i\ne0]
 \tag{12}
\]
by uniform independent coefficients. Combine **all** old candidates' degree-$d$ rejection lists before choosing the next position. Old witnesses stay fixed across the inactive words. Character expansion of the zero indicator and (10) bound loss by $p C_{p,d}/((p-1)(t-j))$. Thus value is $O((1+C_{p,d})/t)$, giving $n^{-1+o(1)}$ in the ranges above, more generally when $d^2+(p-1)d+\log p=o(\log t)$, or $d=o(\log t)$ at two. Small enough constant multiples at these scales still give polynomial decay. The same bound plus $2\epsilon$ works if the **whole face OR** has such a randomized list simulation with error $\epsilon$ on each side. Per-reader errors may add across $2^j$ readers. No automatic unrestricted circuit consequence follows.

## Loop 4 · Which formula masks really lose their address dependence?

For Loops 4–5 use fixed order and independent words conditioned on a balanced bit $f$ (active zero). Copy chosen words through guarded implications and compute each local status with unique binary gate outputs, at most four forbidden-tuple clauses per gate. Each varying sign is a signed projection. Full traces are unchanged on old tags and the solution set is affine since it is a product of one- or two-point sets. With only the changing word unfixed, each of the $2^j$ old full assignments is fixed. For their OR $T$ the absolute fiber gap equals $|\mathbb E(-1)^{T+f}|$ on the uniform word.

**Donor test.** [60F (24)](../seam_60f_past_two_threshold_06212_and_dense_parity_b2/SEAM_REPORT.md) uses $r+1$ XOR differences in address directions, with arbitrary coefficients depending on a fixed payload. On the Boolean cube the test vanishes identically iff the address ANF has degree $\le r$. One direction is degree drop. Conversely take $r+1$ coordinate directions inside a largest monomial. Its surviving coefficient cannot cancel by uniqueness of multilinear expansion. A single conjunction of $r+1$ bits defeats the inference from leaf count, even multiplied by a single toggled payload bit and then differenced on that bit. On the 58X linear address $Az$ a reader can even compute the conjunction of **all** address bits using $O(rm)$ binary-basis or $O(rm^2)$ De Morgan leaves for $r$ parities of length $m$ (balanced XOR trees in the latter). This fits strictly superlinear or superquadratic budgets with suitable small address exponent. Any surjective surviving address map admits a right inverse, so the full derivative survives on a section. This refutes the proposed degree deduction. It leaves the isolation problem open.

**An affirmative syntax test beyond counts.** Here is a version that permits different private formulas on nearly linear-sized sets, even inside XORs. Fix constants $a\ge0,\ c\ge1$. Let $W=\lceil t^a\rceil$, $R=\lceil t^c\rceil$. A reader may be an OR of terms $G\land M$. Each $G$ is an arbitrary formula on at most $tW$ distinct raw bits. To generate a mask $M$ over the binary field use raw bits and arbitrary subformulas on sets $S$ of at most $W$ distinct bits apiece as atoms. Charge each atom one, a constant zero units, XOR or complementation the maximum input charge, and multiplication the sum. More generally one may give a polynomial-length list of products (XORed), charging **one local set per product** for an arbitrary subformula there, plus one unit per raw factor outside that set. Require charge $\le R$ in either syntax. In the first syntax the expanded list need not be short. The number of *written* local atoms and terms per reader is polynomial in $n$. Binary gates can always be expanded into their two-input ANF for the charge calculation. A De Morgan tree implementing the indicated operations is allowed, counting its actual leaves. Parameters and sets can all be private. This is a sufficient syntax test on the varying word under each fixing. In particular one can impose it on the description itself by counting distinct varying source bits. There is no promise on induced graphs, counts, intersections or agreement across candidates.

Here is a self-contained choice of status. Put
\[
 \rho=1/(tW),\quad D=4tR+\lceil\log^2(t+2)\rceil,\quad
 b'=\lceil tW\log^3(t+2)\rceil,\quad
 \ell=2\lceil t^4D^2\rceil+1 .
 \tag{13}
\]
Use majority of $\ell$ votes, each a parity on its own $b'$ raw bits. There are $O(\ell b')$ gates by XOR and a binary addition tree ($O(i\ell/2^i)$ gates on level $i$). A uniform word and independent $\rho$-stars leave a star in every bundle except with probability $\le\ell e^{-\rho b'}$. Retain one per bundle by locations only and fix all other bits fairly. These retained bits are the addresses, the fixed values the payload. Each vote is a signed address literal. The event some written local atom in any reader has more than $4t$ stars has probability at most $2^t\mathrm{poly}(n)(e/(4t^2))^{4t}$ by the binomial subset bound. On good restrictions every mask now has address degree $\le4tR$ by the stated syntax, including arbitrary cancellation at XOR gates. Thus its next XOR difference vanishes even on a payload flip with the same star locations.

There is a separate issue for guards. Expand each into its accepted assignments. Drop terms whose guard support has more than $L=\lceil\log^2(t+2)\rceil$ stars. On a positive complete input choose the first firing term **before sampling stars**. The joint probability of losing this particular term is at most $(e/(L+1))^{L+1}$. No false positives arise. Bounding all guards by a union bound would fail. Every remaining guard multiplies the mask at address cost $\le L$. Apply (12) at two with the whole list on each final cube. This leaves a factor two on sign correlation against the balanced target and Boolean degree at most $D$.

For completeness, on odd $\ell=2m+1$ bits any binary degree-$D$ polynomial disagrees with majority in at least $\sum_{i\le m-D}\binom{\ell}i$ places. Otherwise a nonzero multilinear polynomial $Q$ of degree $\le m-D$ vanishes on the errors by dimension. Its product with the approximant vanishes throughout the lower half, hence identically by triangular evaluation on subsets of size $\le m$. On the upper half $Q$ then vanishes too, forcing $Q=0$ by complementing inputs. Apply this also to the complemented approximant. The resulting absolute sign bound is $O(D/\sqrt\ell)$ by comparing the central binomial coefficient with its $\lfloor\sqrt\ell\rfloor$ neighbors (their ratios are bounded below by an absolute constant by the product formula). Complements of input coordinates preserve degree. Charge twice the joint deletion error and at most one for bad restrictions. This proves $o(1/t)$ loss and
\[
 n=t^{8+a+2c+o(1)},\qquad \mathrm{value}=(2+o(1))/t .
 \tag{14}
\]
This includes readers at $n^{3-\epsilon}$ De Morgan or $n^{2-\epsilon}$ binary-basis leaves subject to the syntax, for $0<\epsilon<1$. With $a$ large the individual local sets have exponent arbitrarily close to one in $n$. Long ANDs can defeat an exact initial degree test even in this class. For example XOR together unrelated conjunctions on disjoint $W$-sets and take $a>c+2$. The old degree is $W$ while the charge is one. The certificate of small residual degree uses the syntax **and** the sampled restriction. It does not follow from the [60X planar relaxation](../seam_60x_syntax_past_table_log_and_uncapped_depth2_ac0p/SEAM_REPORT.md). Nothing here turns arbitrary planar tables into formulas.

## Loop 5 · Complementary Walsh levels, private deletions and the bulk test

For a binary equality system $Az=y$ with independent rows, its indicator has the exact expansion
\[
 2^{-q}\sum_{u\in\mathbb F_2^q}(-1)^{u\cdot y}\chi_{uA}(z),
 \qquad q=\operatorname{rank} A .
 \tag{15}
\]
Here $\chi_v(z)=(-1)^{v\cdot z}$. On a block partition the weight to peel is the sum of the smaller of support and cosupport on each block. Complementing multiplies by the block parity. [60W (3)–(4)](../seam_60w_arbitrary_cutoffs_and_depth2_l2_rank_tc0/SEAM_REPORT.md) needs a common magnitude and coherent signs **within a level** for each signed-sum function. A parity on one proper nonempty support has a single nonzero coefficient there. It cannot have that form on a level containing another support. Moreover (15) requires inspecting combinations even when generators are separated. On $2^h$ coordinates indexed by binary strings choose $h$ independent coordinate functions as rows and perturb one copy of their XOR by a point at the all-zero string. For $h\ge3$ all generator weights and pair distances are within one of half, yet the sum of all rows is a singleton. If the right-hand side changes one bit, the singleton sign flips. At $y=0$ all signs agree. On that coset all the terms in (15) add, and retaining only $L$ of them gives $L/2^q$ there. Small mean square error on a rare coset gives no first-acceptance guarantee after taking an exponential OR.

**What can be removed.** Use the [60X, Loop 4](../seam_60x_syntax_past_table_log_and_uncapped_depth2_ac0p/SEAM_REPORT.md) setting of polynomial-size depth-two $\mathsf{AC}^0[p]$ (fixed prime, repeated inputs, free negations normalized) with **unrestricted outputs**. OR and MOD roots have no extra condition. At each AND root allow a private set $E$ of at most $tW$ coordinates with entirely arbitrary modular coefficients there. Outside $E$ each modular row is in a candidate-private span of $r$ directions plus an individual perturbation on at most $W$ bits. The analogous polynomial variant is a conjunction of predicates of $r$ private degree-$D_0$ polynomials, the exceptional bits and $\le W$ other bits per predicate, with an optional extra nonzero list of degree $D_0$. The lengths of those lists and conjunctions can be arbitrary. The exceptional coordinates are **common only within this candidate**. Take
\[
 r=t^{\alpha+o(1)}\ge1,\quad W=t^{\beta+o(1)}\ge\lceil\log^2(t+2)\rceil,
 \quad D_0=t^{o(1)}\ge1,\quad 2\alpha+\beta<1 .
 \tag{16}
\]
For binary rows the test holds, for instance, after discarding $E$ if the low and complementary supports have total peeled weight $\le W$ per row around arbitrary block parities in the private span. The signs of (15) need never be discarded. Pin the values of the private directions, including any such block parities, exactly. The dimension cost in degree is $O_p(rD_0)=r\,t^{o(1)}$, polylog times $r$ only for polylogarithmic $D_0$.

**Independent exposure on the complement.** I use the two restriction estimates and the stated XOR-of-majorities correlation input of 60X Loops 3–4. For clarity the latter is the Chattopadhyay–Hatami–Lee–Lovett–Tal–Viola theorem as quoted there, $|\mathbb E(-1)^{f+P}|\le(4D/\sqrt\ell)^k$ for a Boolean-valued degree-$D$ polynomial over a field and XOR of $k$ independent odd-$\ell$ majorities. This is an external lower-bound input for this loop only. The privacy result below uses none.

1. Apply the 60X density-$1/8$ bottom thinning across all candidates. For a given circuit of size $S$, failure to leave only width $\le L=\lceil\log^2(t+2)\rceil$ literal gates after $O(t)$ exceptional queries costs at most $(S(2/9)^L)^{\lceil10t/L\rceil}$. This is negligible even after union over $2^t$ candidates. Enumerate assignments of these queries as literal guards. OR outputs are lists and MOD outputs are exact polynomials of degree at most $(p-1)\max(L,p-1)$ on each branch. Skip this step's simplifications for the polynomial variant.
2. Use a common fresh restriction at density $\rho_1=1/(1000W)$. For a **single** candidate expose first only its symbols on $E$. The probability of $\ge t$ exceptional stars is at most $(e/1000)^t$. Enumerate assignments to the survivors, at most $2^t$, and the $p^r$ possible private values. Their indicators cost literals and degree $(p-1)rD_0$, respectively. Treat all these pins as constants in the local predicates. On the *unconditioned complement* this gives width-$W$ CNFs by forbidding failing local assignments, including the ordinary bottom gates. The remaining restriction symbols outside $E$ are still independent. The single-CNF switching tail from 60X is $\sum_{i\ge A}(8W\rho_1/(1-\rho_1))^i$ for decision depth $\ge A$. Thus $A=C_p t$ suffices after union over all $2^{O_p(t)}$ branches and candidates. The exposure order is for bounding each failure probability separately, so overlap between different candidates' exceptional sets is harmless. Enumerating the $2^{tW}$ original exceptional assignments first would lose this estimate. Pins computed on the live input are imposed by their exact factors, with no assertion of randomness conditional on their values.
3. List accepting paths with all recorded literal guards, of width $O_p(t)$. Multiply the private pin factors into the individual payloads (use a constant one if absent). At fresh density $1/t$ delete guards retaining more than $L$ stars. The first-acceptance argument of Loop 4 gives joint error $\le(O_p(1)/(L+1))^{L+1}$. Absorb the others, then apply (12) and power by $p-1$. The degree budget is
\[
 D=(p-1)\big[L+\max\{(p-1)\max(L,p-1),((p-1)r+1)D_0\}\big].
 \tag{17}
\]
Use $k=\lceil8\log(t+2)\rceil$, $\ell=64D^2+1$, bundle length $\lceil tW\log^4(t+2)\rceil$. The combined density is $1/(8000Wt)$, so with error $o(t^{-4})$ each bundle has a survivor. Keep one per bundle by locations, fixing others fairly. As before the conditional target is balanced and its gap costs at most $p2^{-k}/(p-1)$. Average earlier errors on the joint experiment. Equation (11) gives
\[
 n=t^{2+2\alpha+\beta+o(1)},\qquad
 \mathrm{value}=(2+o(1))/t=n^{-1/(2+2\alpha+\beta)+o(1)} .
 \tag{18}
\]

**Separation and boundary.** At $p=2$ take $m=\lfloor tW\rfloor$ and a random rank-$\lfloor m/2\rfloor$ row system within $E$. With positive probability every nonzero row combination has weight $>m/16$, since the union bound is $2^{\lfloor m/2\rfloor-m}\sum_{i\le m/16}\binom mi<1$ eventually. Even allowing a different generating basis, there exist such spaces admitting no generating list of the previous small-span plus width form with $r=o(m),W'=o(m)$. Indeed restrict the directions to $E$, enumerate $2^{rm}$ choices of a spanning list, then choose $\lfloor m/2\rfloor$ independent rows at cost at most $(2^r\sum_{i\le W'}\binom mi)^{\lfloor m/2\rfloor}=2^{o(m^2)}$. The number of spaces passing the distance test is $2^{m^2/4-O(m)}$ or larger by counting good matrices and dividing by the number of bases. The separation concerns presentations. Other circuits might compute the same predicates more cheaply. With $W=\lceil\log^2(t+2)\rceil$ and $r=D_0=1$ this gives exponent $1/2$ with rank $\Theta(tW)$.

In contrast one may impose arbitrary parity equations on entire vote bundles. Each conditioned vote vector has the same number of preimages. A direct parity equation guesses a vote at unit cost irrespective of bundle length. Thus the [59X bulk sampler](../seam_59x_uncapped_poly_formula_and_depth2_ac0p_isolation/SEAM_REPORT.md) applies unchanged to unrestricted readers here whenever $\ell\le t^{2-\xi}$ for fixed $\xi>0$. In its sampling window, repeated vote tests on the same suffix use the same proposals. Conditional on a fraction $a/\ell$ of votes of the requested sign the probability of passing $u$ independent draws with replacement is $(a/\ell)^u$, with no raw-bundle factor. The earlier inverse-polylogarithmic bulk obstruction survives. Equation (18) does not cross the unrestricted $1/3$ or higher-depth frontiers.

## Loop 6 · Packed selectors with distance required only on data

Here is an elementary replacement at a smaller overhead than the elementary version of [60X (17)–(18)](../seam_60x_syntax_past_table_log_and_uncapped_depth2_ac0p/SEAM_REPORT.md). No results on good multiplicative codes or fast multiplication are assumed. The instance maker may search finite spaces.

**Relative criterion.** Let $M$ be the number of bit pairs across all tags, one selector per pair (copies of the same tag allowed). Use binary $L_0$ by $M$ matrices $A,B$ with the first $M$ rows the identity, and write $J$ for zero extension from those positions. Put
\[
 \mathcal C=\operatorname{span}\{(Ax)*(By):x,y\in\mathbb F_2^M\},\qquad
 d_I=\min\{|w|:w\in\mathcal C,\ J^\top w\ne0\}.
 \tag{19}
\]
The product is coordinatewise. We require $d_I=\Omega(L_0)$. For any set $Q$ of fewer than $d_I$ positions the projection of $\mathcal C^\perp$ contains **every** projection of $JD$. Indeed a functional on $Q$ annihilating the former extends by zero to a word of $\mathcal C$ and vanishes on the data by definition. The converse follows by taking the support of a minimizing word. In particular slope observations need not be independent uniform bits. Repeating the two systematic row pairs three times each and adding the single pair $(e_1,e_2)$ gives ordinary minimum distance one but $d_I=3$.

For the data arrays $d_0,d_1$ set $D=d_0+d_1$. Choose independently uniform $h\in\mathcal C^\perp$ and $a\in\ker B^\top$. For the repeated tag vector $x$ print two bits per position and compute
\[
 z_c=a+c h+Jd_c,\qquad X=Ax,\qquad v_i=z_{i,X_i},\qquad
 y=B^\top v=d_0+D*x .
 \tag{20}
\]
Indeed $B^\top(h*X)=0$ by (19). Compute only the indicated linear maps and chosen products. In particular never expose the unchosen bits as witness wires. Given $x$, the vector $v$ is uniform on $B^\top v=y$ independently of $h$ by translation. Conditional on it the vector of opposite records equals $v+h+JD$. Equation (19) proves equality of joint laws of the full trace and any fewer than $d_I$ record probes for data agreeing on the selected bits. For a fixed adaptive transcript and fixed coins the likelihood is just that of its prescribed answers on its queried set, including repeats. This proves the adaptive assertion even if the full trace is supplied first. The tag is supplied independently of the masks. This does not hide the selected data, cover two simultaneous witnesses or allow comparing descriptions. Integrating over the common independent active-word laws hides the face for each compatible fixed tag.

**Packing argument.** Use $r$ binary dimensions per outer symbol. For large $M$ take $u=\lceil\log(4M)\rceil$, $e=\lceil\log(4u)\rceil$, $h_0=\lceil u/e\rceil$, $r=e h_0$, $g=\lfloor(h_0+1)/2\rfloor$. Put $K=\mathbb F_{2^e}$ and $F/K$ of degree $h_0$. Such fields follow by taking roots of $Z^{2^r}-Z$ in a splitting field (distinct by derivative, closed under field operations), with $K$ the roots for $e\mid r$. An element outside all proper subfields exists since $\sum_{j\le r/2}2^j<2^r$ for $r>2$ and a subfield of size $2^j$ consists of roots of $Z^{2^j}-Z$. Hence both binary and relative polynomial bases exist. Use a fixed power-of-two outer dimension $s$ least with $sg\ge M$, and length $N=4s$. We have $N\le 2^r$ for large $M$ since $g\to\infty$. Bounded smaller sizes can use separate disjoint identity rows, decreasing the universal privacy fraction if necessary.

Pack $g$ binary entries (zero padding) as the values at $g$ distinct elements of $K$ of a polynomial of degree $<g$ over $K$. Evaluate that polynomial at the relative basis generator to get an element of $F$. This is binary linear. Products of packed symbols have polynomial degree $\le2g-2<h_0$ before reduction, so evaluating their relative representatives back at the $g$ points recovers coordinatewise binary products. The same is true after adding any number of products. Encode the $s$ packed symbols by full degree-$<s$ interpolation on the first $s$ points of a length-$N$ additive subspace, evaluating throughout that subspace. Choose the first $s$ points to form a subspace also. Write $P_x$ for the polynomial of $x$.

Use a binary matrix $U$ of $m=64r$ rows and $r$ columns taking each nonzero vector to weight at least $m/8$. Random independent rows work since for each nonzero vector the chance of smaller weight is at most $2^{m/8}(3/4)^m$ by averaging $2^{-\mathrm{weight}}$, then union bound. Besides the systematic binary rows include at each outer site $z$ **all** ordered pairs $i,j\in[m]$. The corresponding bit of $Ax$ is $(U[P_x(z)])_i$, and of $By$ is $(U[P_y(z)])_j$ in a fixed binary basis. Thus $L_0=M+Nm^2$.

For $w=\sum_l(Ax_l)*(By_l)$ the block at $z$ is $U T_z U^\top$ where
\[
 T_z=\sum_l[P_{x_l}(z)][P_{y_l}(z)]^\top,\qquad
 Q(Z)=\sum_l P_{x_l}(Z)P_{y_l}(Z).
 \tag{21}
\]
Field multiplication extends to a binary linear map of matrices, taking $T_z$ to $Q(z)$. A nonzero systematic bit of $w$ implies $Q$ is nonzero by the packing property. Hence at least $N-2s+2$ matrices $T_z$ are nonzero by the root bound. For a nonzero $T$, at least $m/8$ rows of $UT$ are nonzero by a nonzero column, and each then gives at least $m/8$ ones after multiplication by $U^\top$. Thus $d_I\ge(N-2s+2)m^2/64$. There is no need to protect a short word whose products all cancel in the field. Nor is there a requirement that the full multiplication map of a changed field symbol leave the other packed selectors unchanged. Only the separate binary systematic records in (20) depend on the data.

**Binary cost.** The following details keep the calculation self-contained.

* For a subspace basis $\beta_i$, let $S_i$ be the product of $Z-a$ on the span of the first $i$ basis vectors. Then $S_0=Z$ and $S_{i+1}=S_i^2+S_i(\beta_i) S_i$ by splitting the two cosets. These are additive with $\le i+1$ monomials for $S_i$. The products of $S_i$ indexed by binary digits form a monic graded basis. For degree $<2^{i+1}$ split $f=f_0+S_i f_1$ in that basis. On the two child cosets send $f_0+c f_1$ for their distinct constants $c$. Subtraction and division by a fixed nonzero difference invert the pair. Thus interpolation on the first subspace followed by evaluation on four cosets costs $O(N\log N)$ additions and fixed multiplications. Transposing a binary linear circuit sums outgoing contributions at each node in reverse order, costing linear size in its wires and outputs.
* To multiply a binary polynomial of length $\le 2r$ by a fixed one of that length, put $v=\lceil\log(16r)\rceil$. Chunk both into blocks of $\lfloor v/2\rfloor$ consecutive coefficients, representing each block in a polynomial basis of a binary field of dimension $v$. Multiply the resulting polynomials in the block variable by evaluation and interpolation on the least power-of-two subspace covering twice the block count, of size $q=O(r/\log(2r))$ for large $r$. Products within a coefficient do not reduce modulo the small-field polynomial, since their degrees are $<v$. Reassemble by shifted XOR, allowing overlap. Conversion **from monomials** to the graded basis just used proceeds recursively by monic long division by each $S_i$, and back by multiplication and addition. Sparsity gives $O(q\log^2(2q))$ small-field operations total across levels, including evaluation and interpolation. The second factor's evaluations are fixed. These operations are all binary linear and cost $O(v^2)$ XOR gates each by direct matrices.
* To reduce a product of length $\le2r-1$ modulo the fixed degree-$r$ binary defining polynomial, reverse at padded degree $2r-2$ and multiply by the precomputed inverse of the reversed monic divisor modulo $Z^{r-1}$. Its constant term is one. This recovers the reversed quotient through degree $r-2$ since the reversed remainder begins at $r-1$. Reverse back, multiply by the divisor and subtract. Thus outer fixed multiplications cost $O(r\log^3(2r))$ bit gates each. The outer circuit uses a binary polynomial basis throughout, paying arbitrary basis conversion only in the local packing maps. Those maps and $U$ cost $O(Nr^2)$, including copies and the pair grid. The two outer transforms cost $O(Nr^2\log^3(2r))$ since $\log N\le r$.

**Compilation and upgrades.** For a deterministic verifier of cost $G$ fed only selected data, take $R=\lceil\log^3(2r)+G/L_0\rceil$. Split each printed logical bit uniformly into $R$ shares of prescribed XOR using an independent uniform zero-sum tuple plus the logical bit in the first share. Gate each share separately by its selector literal, forcing its product wire to the printed value when selected and zero otherwise. For example enforce the active implication to the required product literal using a pinned true variable whose sign encodes the value, and the inactive implication to zero. Equivalently use the two guarded equality clauses against the signed pin plus the zero implication. Sum only after gating. All other binary gates have one forced output and at most four clauses. Thus the whole trace is determined by the tag and the selected shares. Selected splits are uniform given their sums. Any partial hidden split is uniform independently of its sum, so a fixed set of fewer than $Rd_I$ clause records can complete hidden splits at fewer than $d_I$ positions. Apply (19) and then the fixed-transcript argument also for repeats and public clauses.

Keep all coins during an upgrade. A changed bit toggles exactly its unselected systematic record in the first share (both pin signs if using the equality pair). All old gated products, partial sums and outputs stay fixed bit for bit. Every sibling formerly rejected at that label now computes the replacement word and passes when the other selected labels were legal. This is true simultaneously for all old tags. Linear operations through the selector are affine in the tags at fixed description. The local status traces are affine on the legal one- or two-point sets. The fair-child rule survives conditioning on the independent masks. Since $g=\Theta(r/\log(2r))$ and $r=\Theta(\log M)$, total variables and clauses are
\[
 O(RL_0)=O(M\log(M+2)(1+\log\log(M+2))^4+G),
 \qquad Rd_I=\Omega(RL_0).
 \tag{22}
\]
Each varying description bit is still a signed projection of a single source bit or constant under these fixings. For constant word length this gives (22) with $M=\Theta(t)$, $G=O(t)$. For growing words it preserves power exponents including (18) and (14) at subpower overhead. The honest dimension accounting in (16) is unaffected. In particular this packing improvement does **not** make $D_0$ polylogarithmic.

**Attack on further compression.** Replacing the pair grid by just the matched positions $i=j$ can kill the local certificate. For $T=e_1e_2^\top+e_2e_1^\top$ every diagonal of $UTU^\top$ is zero. This particular tensor also maps to zero under field multiplication, so this alone does not rule out a relative-distance shortcut. For the identity inner encoder even $e_1e_2^\top$ is missed and maps to a nonzero field product. A linear-cost proof would need to control data-bearing words and the entire verifier together.


### Replay and mutation audit

Run from the project root.

```sh
p=rhofloor/sketches/blueprints/seam_63x_polyk_split_growing_deg_and_uncapped_formula_ac0p/probe_seam63x.py
taskset -c 4 python3 "$p"
taskset -c 4 python3 -O "$p"
taskset -c 4 ./tools/mutate "$p" --seed 63 --limit 10 --check-opt --data-checks
taskset -c 4 ./tools/mutate "$p" --seed 63 --limit 10 --check-opt
```

Both modes exited zero with empty stderr and identical 248-byte stdout, SHA-256 `89b2fa9e4257d8449332ed44bc0320ef9e394a1affcce66be5712bb0e03eb048`. Probe SHA-256 `d36bfcbca6137a734cb36427770c68cccbd696210a4cc2d10952077d8867e795`. All checks use explicit errors or the auditor's Boolean obligations.

* Over four ternary scalars the exact derivative and renormalized split give the four coincidence energies $(27,54,54,108)$ in unnormalized Fourier units. The envelope checks use integer squares or fractions. Both orientations of the prefix experiment, shifted and unshifted, are checked through $b=5$. The four-site paired contraction checks all four patterns of forced groups and all correction terms. Its test function need not satisfy a degree bound because the expansion is a measure identity.
* All 256 three-variable masks and all triples of directions on the top monomial are tested, together with the joint guard histogram, signed Walsh inversion on all $16\cdot256$ syndrome/input pairs, restriction ranks and repeated vote draws.
* In the packed fixture $F=\mathbb F_8$, two binary entries per symbol, $s=2,N=8$, and the seven nonzero binary three-vectors give the inner grid. Of 65,536 formal tensors, 61,440 carry data. For 6, 7 and 8 nonzero field values the observed counts are 22,272, 13,824 and 25,344 and the minimum grid weights are 96, 112 and 128. A separate relative-distance fixture checks every observation set, including the two first leaking triples.
* In a nine-position binary selector all 64 tag/data laws are compared key by key against a separate coset and lazy-coin oracle. Each full trace includes both gated vectors and the running syndrome. Each adaptive record includes its index and answer, with its side determined by the trace. Each law gives 512 keys of multiplicity four and 256 of multiplicity eight, totaling 49,152 keys across laws. All 32,768 legal upgrades check the exact toggle, complete old trace, and sibling's old rejection, new acceptance and certificate. A separate three-share fixture exhausts all partial two-share observations.
* `--data-checks` invokes the probe hook **instead of** sampling source edits. All **12/12** damages hit their named first obligation in each mode. The separate final source audit killed **10/10** by exception in both modes from 1,646 candidates. Initially two edits survived. Changing OR to XOR on disjoint bit fields was equivalent. Changing $u+3l$ to $u-3l$ only weakened an inequality and was missed. The packing now uses arithmetic and separate unpacking, and the loss exponent is checked by an independent exact identity at $u=k-l$. A temporary missing import during revision failed the baseline and was restored before the final runs. Twelve additional in-memory source changes raised explicit validation errors in both modes, including that weakened exponent, dropping all upgrades, a no-op upgrade, stale sibling, collapsed answers, wrong repeated index, diagonal/shift changes and a broken field reduction. These are finite regressions and sampled mutations. The asymptotic claims rely on the arguments above.
