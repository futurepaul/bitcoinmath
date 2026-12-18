# Seam 45P · Single-exponential storage for grouped Boolean levels

Stage 1. Base `ada3e3921c45f0387b31e65196559c6e8053cf0d`. [Exact probe](probe_seam45p.py). Arguments for review, with no priority claim.

## Result and boundary

Put $B_s=\sqrt{s\log s}$, $u_s=\log\log s$ and $v_s=\log\log\log s$ for sufficiently large $s$. On **every** fan-in-two Boolean circuit of size at most $s$ and ordinary depth $D$, deterministic evaluation takes

\[
 O\left(\sqrt{s}(\log s)^{1/4}\sqrt{u_s}
           +1+D\,v_s/u_s+\operatorname{polylog}(s+2)\right)                 \tag{1}
\]

ordinary work bits, with **zero catalytic tape**. In particular the space is $o(B_s)$ throughout

\[
                        D=o(B_s\,u_s/v_s).                                 \tag{2}
\]

At $D=O(B_s)$ this gives $O(B_s v_s/u_s)$. At $D=\lfloor B_s\sqrt{u_s}\rfloor$ it gives $O(B_s v_s/\sqrt{u_s})$. This latter scale exceeds the $B_s v_s$ scale of Seam 44P Theorem 1 by a diverging factor. The ratio of the two depth scales in the little-oh guarantees is $u_s/v_s^2$. The unrestricted size-only bound of Sibgatullin–Williams is $O(B_s)$ on a basis that even allows unbounded AND, OR and XOR. The improvement here uses the binary depth condition. The full $o(B_s u_s)$ range and a general $o(\sqrt{T\log T})$ multitape simulation remain open in this report.

Two constructions explain the gain. The first evaluates a matrix word without a truth table. The second works even for **arbitrary** functions on $r=2^j$ pins. It uses $2+2r+L(1+r+\binom r2)$ bits of shared banks per batch position and $16L$ calls per earlier contributing batch, where $L=\Theta(j+1)$. Thus $C=O(j4^j)$ and $\log K=O(\log(j+2))$. The local work between calls may be very long. It never stores a truth table across a call. A lower bound in §4 explains the residual $\log j$ for a family of decoders allowing dense nonlinear shifts. §5 gives simultaneous prediction lower bounds including size $\lfloor n^2/4^j\rfloor$ and depth $\lfloor nj/\lceil\log(j+2)\rceil\rfloor$ for a whole range of $j$.

### Sources and what is used

* [Williams, *Simulating Time With Square-Root Space*, Theorem 1.1](https://arxiv.org/pdf/2502.17779#page=2) treats deterministic multitape time $T\ge n$. [Shalunov, CCC 2026, Theorems 2 and 19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.3/LIPIcs.CCC.2026.3.html) treats bounded fan-in. [Sibgatullin–Williams, TR26-223, application 2](https://eccc.weizmann.ac.il/report/2026/223/) gives the unbounded-gate baseline above. §5 proves the simulations used for the corresponding lower-bound rows.
* [Henzinger–Pyne–Ragavan v3, §§4–5, especially Corollaries 5.2–5.5](https://arxiv.org/pdf/2602.14320v3#page=31) separates free and restored bits. For example their $O(\sqrt T)$ free-space simulation allows $2^{O(T^\epsilon)}$ restored bits for each fixed $\epsilon>0$. [Ghasemi–Kopparty, ITCS 2026](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2026.68) studies Fourier sparsity for delta functions in the matching-vector approach. Our dense-shift result concerns a different model and does not rely on a matching-vector conjecture.
* The two central algebraic ingredients are recent preprint arguments. [Ragavan, *Doubly-Efficient 2-Server PIR with Quasi-Polylogarithmic Communication*, v2, §4.3 and §7.3, especially Lemmas 7.12–7.16 and Theorem 7.17](https://hexagonmath.org/pdf/2612.01006v2#page=73) gives the odd-cycle idea and the one-sided quadratic lookup. [R. Williams, *NC² is in Almost Catalytic Logspace*, Dec 13, 2026, §§2–5](https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf#page=4) gives the joint matrix tables, pivot identity and flat sweep in a catalytic tradeoff. The note carries an explicit author caution. We give proofs here. In particular we do not infer an ordinary-space saving by counting just the clean part of that tradeoff.
* The additional steps here include four-interval closure, width-three words, the transformation of the quadratic query into four argument translations, global bank reuse with the decreasing-group schedule of Seam 44P §1, and a degree obstruction to triangular readouts. The proof below is independent of the earlier seam files.

All logs are binary. Bounded parameters can be handled directly. Use a fixed-alphabet deterministic multitape machine, read-only input, indexed access by scans, and count every work bit including addresses. Circuits have polynomial description length in $s+2$, polynomially many input positions and an indexed description accessible in polylogarithmic space. For a separate provider requiring $P$ bits add $O(P)$ to the bounds. A size cap may exceed the number of sites. Depth counts gates, sources have depth zero and fan-out is unrestricted. A dirty bank is an ordinary allocated array for which the subroutine works from **every** initial bit pattern. The final evaluator can initialize all of them to zero.

## 1. A single set of banks for all suspended groups

**Theorem 1.** Let $j\ge1$, $r=2^j$ be polylogarithmic in $s+2$, $M\in[1,s]$ an integer, and $R=\lceil D/j\rceil$. Write $L=L(r)$ for the number of steps from $r$ to zero by
\[
                 t\ \longmapsto\ t-\max(1,\lfloor t/8\rfloor).
\]
For the quadratic construction put
\[
 N_r=1+r+\binom r2,\qquad C=2+2r+L N_r,\qquad K=16L.
\]
Space is
\[
 O\left(P+\operatorname{polylog}(s+2)+MC+
          R\left[\log K+\log\left(2+\frac{s}{MR}\right)\right]\right).       \tag{3}
\]
Omit the last term at $R=0$. The matrix construction in §2 gives (3) with $d=2j+1$, $K=8d-8$ and $C=2+r+(d-1)3^8(2^d)^7$. The quadratic version also holds for any publicly described acyclic system of at most $s$ Boolean sites in $R$ ordered groups where a site is a locally evaluable function of at most $r$ affine forms in primary and strictly earlier bits. Include any additional local evaluation scratch in $P$.

**Reduction to a batch.** Compute longest-path ranks and group ranks $1,\ldots,j$, then $j+1,\ldots,2j$, and so on. Rank access uses only polylog space. To test a path of prescribed length, split it in half and try all middle vertices recursively, with equality and adjacency as the two base cases. Attach a common source to gate-free leaves or start paths at leaves, and count exactly one edge per gate entered. Directly supplied constants of positive gate rank can have a dummy leaf. Trying lengths up to $s$ and all starts yields the rank. Each split stores a constant number of indices, with logarithmically many levels. The same method gives a topological order by rank and index. Empty circuits can be handled as primary outputs.

Within its group unfold each requested gate into a binary tree down to primary or earlier-group pins. Its height is at most $j$, so it has at most $r$ leaves even with repetitions. Use ignored pins for padding. All gates in a group are sites, including gates used inside other expansions. Order them by index and split into consecutive batches of at most $M$. For general affine pins the coefficients are part of the local access assumption.

A batch call XORs its true $M$-bit vector, padded by zeros, into a designated one of two raw banks. Every other bit must be restored. Below, an argument translation XORs the whole $Mr$-bit vector $x$ of external pins into a chosen argument bank, preserving everything else. It handles constants and primary terms directly. For each contributing strictly earlier batch with vector $Y$ and contribution matrix $F$, XOR $F(U)$ into that argument bank, recursively toggle the other raw bank $U$ by $Y$, XOR $F(U)$ again and repeat the recursive toggle. The two additions sum to $F(Y)$. This costs **two calls per contributing batch**. This operation is valid for arbitrary dirty $U$. In particular, during a recursive call the child's own other raw bank may be the parent's destination. The child restores it. All work, including the argument arrays and any tables of pending calls, can be overwritten temporarily under this same contract by induction on group number. With no earlier pins one may do a direct local XOR. Only genuine sites are updated. Inactive pin positions have increment zero, and all operations on padded output lanes are skipped.

§§2–3 supply two local translators using these argument additions. The outer algorithm calls the batch containing the output on a zero raw target and reads its designated bit. A primary output needs no recursion.

**Suspended control.** A source call is identified by its place in a fixed sequence of at most $K$ phases and its earlier batch. All loops over lanes, word positions, coefficients, rows and table entries finish before the next descent. Store the group decreases as unary gaps, starting at a virtual group $R+1$. Their total is at most $R+1$. For a nonempty group $i$ of size $a_i$ the selected batch takes $\lceil\log\lceil a_i/M\rceil\rceil$ bits. Store a phase in $\lceil\log K\rceil$ bits and a constant number of role and direction bits per frame. A return can replay the path from the root by scans, use the just-completed child's group and batch to find the next source, and then discard its descriptor. Frame lengths can be regenerated from the decoded groups. There is no saved tape address per frame. A single set of tape positions and local computation counters can be recomputed between calls. Along a path the groups decrease strictly. Summing $\log(2+a_i/M)$ over all groups and using concavity gives at most $R\log(2+s/(MR))$. This proves (3) once the translators are proved.

**Optimization.** For $t\ge8$ the new value is at most $7(t+1)/8$, so its excess over 7 contracts by at least a factor $7/8$. Eight such contractions more than halve the excess. Thus $L\le 8\lceil\log(r+1)\rceil+7$. A step from $t\ge2$ leaves at least $t/2$, so $L=\Theta(1+j)$. For $1\le C\le s$ take $M=\lceil\sqrt{s/C}\rceil$. The batch-count sum is at most $R+s/M$, hence the last two terms of (3) cost $O(\sqrt{sC}+1+(D/j)\log(j+2))$ for the quadratic construction, absorbing even a partial group into $\sqrt{sC}$. With $j=\max(1,\lfloor u_s/4\rfloor)$ we have $C=O(u_s\sqrt{\log s})$. This proves (1) and (2). Binary lengths, integer roots and iterated floor logs suffice to choose parameters. When $D^2/s\to\infty$ one can also use $j=\max(1,\lfloor\frac14\log(\min(D^2/s,\log s))\rfloor)$, up to rounding of the inner quantity. If $Z=\min(D^2/s,\log s)$ then $\sqrt{sC}/D=O(\sqrt{\log Z}/Z^{1/4})$, giving $O(D\log\log Z/\log Z)$ apart from access, for growing $Z$.

## 2. Matrix products without truth-table expansion

We first prove the matrix version of Theorem 1. All sums and products are over $\mathbb F_2$.

**Words.** For $a\ne b$ in $\{0,1,2\}$ let $U_{ab}(x)=I+xE_{ab}$. A height-$j$ binary formula of value $f$ has a word of length at most $4^j$ with product $U_{ab}(f)$, each matrix affine in at most one pin. Leaves are immediate. Every binary function has the form $c+ux+ty+vxy$, by its four values. If $v=0$ concatenate the selected child words with the same indices, using an identity if both are absent. For $v=1$ use $(x+t)(y+u)+c+tu$. For the third index $h$, the product of $U_{ah}(p),U_{hb}(q),U_{ah}(p),U_{hb}(q)$ in this order is $U_{ab}(pq)$ by matrix multiplication. A constant flip is absorbed by multiplying the first factor on the left by a fixed shear. This works also for flipped children. The length multiplies by at most four at each level. Extract entry $(0,1)$ and pad with identities to length $w=2^d-1$, $d=2j+1$. Repetitions of a pin cause no independence assumption.

**Four intervals suffice.** A nonempty set $X$ of $2k+1$ physical positions forming at most four maximal intervals has a cyclic order in which each arc of $k$ positions meets at most four contiguous pieces, each within one physical interval. We need only $k\ge1$. If every interval has length at most $k+1$, concatenate them. An arc cannot cut a chunk into two nonempty pieces since that would require skipping the complementary $k+1$ positions inside the chunk. If a longer interval exists and there are at most three intervals, split it after $k+1$ elements. This gives at most four chunks of the required length. In the remaining case let the other lengths be $u\ge v\ge z\ge1$, so $u+v+z\le k-1$. Split the longest into lengths $a=k+1-u$ and $b=k-v-z$. Use cyclic lengths $a,u,v,b,z$. All are positive and every adjacent pair sums to at most $k+1$. Every consecutive triple thus has length at least $k$. An arc meeting five chunks would contain three full chunks and two additional elements, which is impossible. Fix ties by physical order. These rules are uniform and do not require retaining the parent's cyclic order.

**Tables.** For a subset $X$ with $p$ maximal physical intervals, $T_X$ is indexed by a pair of states per interval. Its entry is the product of the $p$ selected entries of the ordered matrix products on those intervals. A dirty table is any $3^{2p}$ bits, with no factorization requirement. On disjoint sets glue tables by multiplying entries and summing over states at common interval endpoints, retaining the unpaired endpoints in physical order. Denote this by $\star$. Direct expansion is one product summed over all internal junctions. Thus gluing is bilinear, independent of the order of merging disjoint sets, and $T_U\star T_V=T_{U\cup V}$ by the matrix product rule. Matrix factors are always interpreted in physical order.

For the cyclic list $(p_i)_{i\bmod (2k+1)}$ of $X$, put $B_i=\{p_{i+1},\ldots,p_{i+k}\}$. With one common mask $Y_B$ for each child set define
\[
 A_X(Y,x)=\sum_i Y_{B_i}\star M_{p_i}(x)\star Y_{B_{i+k}}.
\]
The partition consists of the pivot and the two arcs. Then
\[
                    A_X(Y,x)+A_X(Y+T,x)=T_X.                             \tag{4}
\]
The two-mask terms cancel. Each arc occurs twice, and its two one-mask terms both equal $Y_B\star T_{X\setminus B}$. All true terms give $T_X$ an odd number of times. This is the cycle cancellation from the sources above.

**Sweep.** At level $e$ use every set of $2^e-1$ positions in at most four intervals, or just the reachable ones. There are at most $(w+1)^7$ sets per level. Encode runs by half-open endpoints. Pad on the **left** by $(0,0)$ pairs so the eighth endpoint is the last real right endpoint. The first seven and the total length determine the eighth. Use this left-padding convention throughout. Each table has at most $3^8$ bits. Levels $1,\ldots,d-1$ get dirty tables, shared across all requesting parents of the same site. The full set at level $d$ uses only the selected raw output bit.

For fixed masks the update $A_X$ is affine in $x$, as is the singleton update $M_p(x)$. To XOR all same-level updates $A$ into their targets, add $A(0)+A(V)$, toggle the shared argument bank $V$ by $x$, and add $A(V)$ using its new value. The sum is $A(x)$, and $V$ remains toggled. The masks used as coefficients are on the lower level and are restored over the toggle. The vectorized update uses one argument translation regardless of the number of sets.

A pass with top $m$ visits $m,m-1,\ldots,2,1,2,\ldots,m$, with the singleton visited once. Level 1 gains its true vector. At each higher level the child masks differ between visits by precisely their true tables by induction, so (4) gives the desired increment. Each visited level gains its true vector and $V$ gains $x$. Run passes with tops $d$ and $d-1$. Every interior table and $V$ are restored, and the output gains the correct bit. This uses $(2d-1)+(2d-3)=4d-4$ argument translations, hence $8d-8$ source calls per contributing batch. The only banks are the two raw banks, $Mr$ argument bits and the tables counted in Theorem 1. The program, sets and constant-size gluing operations are regenerated with polylog scratch. No sequence of $4^j$ recursive return positions appears.

## 3. A smaller bank via one-sided degree reduction

Here $x\in\mathbb F_2^r$. The vector $\mu(x)$ consists of $1$, all singles $x_i$ and all $x_ix_j$ for $i<j$. For any Boolean function $g$ write its unique square-free polynomial as $\sum_S c_S x_S$, where $x_S=\prod_{i\in S}x_i$. Indeed $c_S=\sum_{U\subseteq S}g(1_U)$, as summing this formula over $S\subseteq V$ leaves just $g(1_V)$ by parity. Degree means degree in this representation.

**One step.** We prove Ragavan's one-sided reduction in the form needed here. For $1\le t\le r$ and $\deg g\le t$ there is a readout $H_g$ such that for every dirty $Y$ the polynomial
\[
                  g_Y(x)=g(x)+H_g(Y+\mu(x))                               \tag{5}
\]
has degree at most $t-\max(1,\lfloor t/8\rfloor)$. It suffices to treat the full monomial on $t$ variables $\lambda$. For a shorter monomial place its variables in distinct slots and fill the rest with ones. Map each queried single or pair to the corresponding entry of the actual dictionary, possibly a single or the constant. Pull the mask back by this same map. Repetitions are allowed since the identity holds for all mask values. Sum the resulting readouts with weights $c_S$. Substitution cannot raise degree. When $t<8$ use the product of the $t$ masked single entries. Its unique top term cancels the full monomial.

Suppose $t\ge8$, $h=\lfloor t/8\rfloor$. For each centre $C_0\subseteq[t]$ containing 1 with $|C_0|\le h$, let $O=[t]\setminus C_0$, $m=|O|\ge7h$. Choose an affine matrix family $B(v)$ with rows indexed by $O$, columns by $C_0$, and $v\in\mathbb F_2^h$. Require all rows of $B(0)$ to be $e_1^\top$, each perturbation row to have even weight, and
\[
           |B(v)z|\ge h \quad(v\ne0,\ z\in\mathbb F_2^{C_0}\setminus\{0\}).
\]
Here bars denote Hamming weight. We give a linear-scratch variant of the matrix search. For a singleton centre use $B(0)$ throughout. Otherwise index the rows by $i=0,\ldots,m-1$. Regard $v$ and the list $z'=(z_p+z_1)_{p\in C_0\setminus\{1\}}$ as coefficient vectors of binary polynomials in a formal variable $Z$, constant coefficient first, using increasing centre order. For a seed $s$ of $m+2h$ bits set
\[
                (B(v)z)_i=z_1+\sum_{a=0}^{2h-2}s_{i+a}[Z^a](v(Z)z'(Z)).
\]
This is linear in $z$ and affine in $v$, with even perturbation rows since $z'=0$ on all ones. For nonzero $v$ and nonconstant $z$ the product polynomial is nonzero, by its leading coefficient. The $m$ seed forms are independent since their last nonzero positions increase strictly. A uniform seed therefore gives a uniform word for each such pair. The all-ones input always gives all ones. The failure probability per tested nonconstant pair is at most
$2^{-m}\sum_{i<h}\binom mi\le 4^{h-1}(5/8)^m$ by weighting terms by $4^{-i}$. There are at most $4^h$ pairs and $16(5/8)^7<1$. Exhaustively find the first successful seed using $O(t)$ bits. A row entry is recovered by a unit-vector test.

Define on the pair entries $y$,
\[
 H_{C_0}(y)=\sum_{v\ne0}\prod_{q\in O}
                \left(\sum_{p\in C_0} B(v)_{qp}y_{\{q,p\}}\right).
\]
After shifting by the pairs of $\lambda$, expand by the set $U\subseteq O$ of rows using the mask term. The remaining factors are $\lambda_q(B(v)\lambda_{C_0})_q$. If $|U|\ge h$ these miss $U$ entirely and the degree is at most $t-h$. Otherwise their product equals $\lambda_{[t]\setminus U}$. Indeed to make it one the vector $B(v)(\lambda_{C_0}+\mathbf1)$ must be supported on $U$, forcing $\lambda_{C_0}=\mathbf1$. The converse then follows from odd rows. For these small $U$ the product of mask factors has degree below $h$ in $v$, so its sum over all $v$ is zero (every monomial misses a bit). The sum over $v\ne0$ equals the value at zero, namely $\prod_{q\in U} y_{\{q,1\}}$.

Finally, with $E=[t]\setminus\{1\}$ take the sum of $H_{\{1\}\cup V}$ over $V\subseteq W\subseteq E$, $|W|<h$. For a given small $U\subseteq E$, each $W$ contributes $2^{|W\setminus U|}$ copies of its term by requiring $V\cap U=\varnothing$. Only $W\subseteq U$ survive, leaving $2^{|U|}$ copies modulo two. Thus just $U=\varnothing$ survives, proving (5).

**Readout schedule.** Allocate $L$ disjoint $N_r$-bit tables per site. Starting at $g_0=g$, define $g_e=(g_{e-1})_{Y_e}$ with the prescribed degree caps, using the original masks. For $e=1,\ldots,L$ toggle table $e$ by $\mu(x)$, XOR $H_{g_{e-1}}$ of that table into the target bit, then toggle it back. Earlier tables are in their original states. Finally XOR the constant $g_L(0)$. Equation (5) telescopes to $g(x)$. All sites use the same sequence in parallel in the sense that each toggle covers every site in the batch.

No coefficients are saved over toggles. Recompute a coefficient of $g_e$ by the subset formula, evaluating (5) at one trial point at a time. Each call to an earlier coefficient routine decreases $e$. No external argument translation occurs in this recomputation. This is where a potentially exponential enumeration costs only local space. The simultaneous dirty storage has no factor $2^r$.

In fact $O(r)$ local bits suffice beyond indexing, evaluating the original function and the shared tables. Let $t_e$ be the degree cap after $e$ steps. For coefficient $S$ of $g_e$ only compute $|S|\le t_e$, using trial supports $U\subseteq S$. At $e>0$, enumerate monomials $V$ of $g_{e-1}$ of size at most $t_{e-1}$. Fetch that one coefficient recursively, then evaluate its contribution to both terms of (5) on $1_U$, with the centre and seed search done **after** the return. A suspended frame holds a constant number of subsets of size at most $t_{e-1}$, counters of $O(\log(r+2))$ bits and parity bits. Encode a size-$a$ subset of $[r]$ by its size and positive successive gaps in sorted order, each with a unary bit length and binary payload. The gap sum is at most $r$, so the cost for $a\le t$ is $O(\log(r+2)+t\log(2+r/t))$ by concavity. Regenerate the next subset by scanning all $r$-bit vectors in transient storage. For $t\ge16$ the next cap is at most $15t/16$, so each dyadic size band $r/2^{i+1}<t\le r/2^i$ has a bounded number of steps, with at most 15 small exceptions overall. The total is $O(\log^2(r+2)+r\sum_{i\ge0}(1+i)2^{-i})=O(r)$. Global site and table offsets can be recovered from the single outer site index and the stage. The same argument handles the final constant and the initial readout enumeration. A call to the supplied local function is only at the bottom.

**Implementing the shifts.** Use two arbitrary $Mr$-bit banks $V,W$. For the quadratic entries let $B(V,W)_{i,j}=V_i W_j$ at each site for $i<j$. XOR this vector into the table at the four corners of the walk
\[
       (V,W)\to(V+x,W)\to(V+x,W+x)\to(V,W+x)\to(V,W).
\]
Use each corner once, omitting the repeated endpoint. The XOR is $B(x,x)$ by bilinearity. Add the singles from $V$ at two corners differing in the first bank, and add one to the constant coordinate once. The walk restores both banks with four argument translations. Two walks per stage and two source calls per translation give $16L$ source calls per contributing batch. Only $2M+2Mr+MLN_r$ persistent bits are needed apart from the control stack. This completes Theorem 1.

## 4. Two obstructions with no raw-probe assumption

### Theorem 2 · triangular readouts, even adaptive dense shifts

Suppose for every choice of independent binary masks $Y_1,\ldots,Y_k$ of arbitrary widths,
\[
 F(x)=H_0(Y_1,\ldots,Y_k)+
       \sum_{i=1}^k H_i(Y_{<i},Y_i+Q_i(x,Y_{<i})).                         \tag{6}
\]
For each fixed prefix let all coordinates of the shift have Boolean degree at most $d\ge1$ in $x$. The readouts are arbitrary binary functions, possibly nonlinear jointly in the entire prefix and the displayed shifted mask. Then for $k\ge1$
\[
                   \deg F\le d\, 2^{d(k-1)}.                              \tag{7}
\]
In particular an $r$-pin full product with quadratic shifts requires $k\ge 1+(\log r-1)/2$ for $r\ge2$. Thus §3 has optimal order of the number of shifted readouts in this model. Even a dense degree-two coordinate may probe every bit. No limit on the number of monomials or the lengths of the masks is being used.

**Proof.** First suppose $P(x)=H(y+Q(x))+G_y(x)$ for every $y$, with $\deg G_y\le T$ and $\deg Q\le d$ coordinatewise. At $T=0$, $P(x)+P(0)$ is the constant difference of $H$ under translation by $Q(x)+Q(0)$, independent of the initial point. These differences extend additively to the span of the shifts by telescoping. Every relation gives zero since it returns to the starting point. Extend this linear functional to the whole space by a basis completion. Thus $\deg P\le d$.

For $T\ge1$ we claim $\deg P\le 2^d T$. Otherwise take a monomial of degree $m>2^d T$, set all variables outside its support to zero and partition the support into $d+1$ nonempty blocks. For $J\subseteq[d+1]$ let $x^J$ keep precisely the blocks in $J$. We have $\sum_J Q(x^J)=0$ since every monomial misses a block. Divide the subsets into two lists of length $2^d$. Starting at the same mask in both lists, successively add the indicated $Q(x^J)$ in each. The endpoints agree.

For a list $J_1,\ldots,J_b$, first regard its arguments $u_1,\ldots,u_b$ as independent. Consider
\[
       H(y_0+\textstyle\sum_{i=1}^b Q(u_i))+\sum_{i=1}^b P(u_i).
\]
Holding all arguments other than $u_i$ fixed gives degree at most $T$ in $u_i$ by the hypothesis with offset $y_0+\sum_{a\ne i}Q(u_a)$. Uniqueness of the multilinear representation implies block degree at most $T$ simultaneously in every block (a nonzero coefficient in the other variables could be made one). Hence total degree is at most $bT$. Substituting $u_i=x^{J_i}$ does not increase it. XOR the two list expressions, canceling their equal endpoint values. The sum of the $P(x^J)$ has the chosen degree-$m$ monomial exactly once, a contradiction. This proves the claim.

In (6) fix all masks before the last. The difference of $F$ and all earlier readouts is independent of the last mask, so the case $T=0$ bounds its degree by $d$. Remove that readout and allow this difference as an arbitrary degree-$d$ error depending on the remaining masks. Repeat from the end with the positive-$T$ claim. After $k-1$ further removals one obtains (7). For $d=1$ with nonadaptive shifts, each shifted term can ignore later masks and use a shift supported only on its own bank, and the offset term is unshifted. On any $k+1$ axes assign one axis per term and choose the full mask to cancel each assigned axis in that term by adding the corresponding shift increment times the axis bit. Summing over the cube cancels each term in pairs, so the degree is at most $k$, the stronger additive bound of 44P. Here the logarithmic conclusion for $d=2$ applies even when no large additive subcube is exhibited.

The theorem controls a prefix schedule. A general sum using several different shifts of the **same** surviving mask need not have form (6). Nor does (7) cover the changing intermediate tables of the matrix sweep. The lower bound is on distinct stages in this representation. An algorithm need not keep a separate fixed-width index for every stage at every recursion level.

### Theorem 3 · scalar prime-field scores with arbitrary encoders

Let $u_x,v_y\in\mathbb F_p^m$ encode $2^\ell$ labels, with $p$ prime. The inner product is zero exactly for $x=y$. Let $S$ comprise the distinct nonzero inner products. Suppose there are scalar multipliers $b_i$ and arbitrary $\phi_i:\mathbb F_p\to\mathbb F_p$ with
\[
 \sum_{i=1}^k\phi_i(z+b_i a)=0\quad(a\in S,\ z\in\mathbb F_p),\qquad
 \sum_i\phi_i(0)\ne0.
\]
Then
\[
            k>|S|,\qquad 2^\ell\le\binom{m+|S|}{|S|}\le(m+1)^{|S|}.          \tag{8}
\]
The same obstruction holds when the annihilation set contains $S$, for example by fixing a second child on its diagonal. The code can be dense and of unconstrained algebraic degree.

**Proof.** Merge repeated multipliers. Write each readout as a univariate polynomial of degree below $p$ by Lagrange interpolation. If there are $q\le |S|$ distinct multipliers, let $D'$ be the largest polynomial degree and $c_i$ the coefficients at that degree. If $D'\ge q-1$, for $h=0,\ldots,q-1$ the coefficient of $z^{D'-h}$ is a polynomial of degree at most $h$ in $a$ vanishing on $S$. Indeed the polynomial in $z$ vanishes everywhere and has degree below $p$. The leading coefficient in $a$ is $\binom{D'}h\sum_i c_i b_i^h$. The binomial is nonzero since $D'<p$. Thus the sums vanish. Taking linear combinations corresponding to the Lagrange polynomials of degree below $q$ isolating each $b_i$ forces all $c_i=0$, impossible. If $D'<q-1$, already at $z=0$ the polynomial in $a$ vanishes identically, contradicting normalization. This proves the first inequality. The polynomials $\prod_{a\in S}(1-\langle X,v_y\rangle/a)$ evaluate to the identity matrix on the $u_x$. They are linearly independent and have degree at most $|S|$. Their monomials are indexed by multisets of $|S|$ choices from $m$ variables and a padding symbol, proving both remaining inequalities.

The scalar term bound itself is sharp. For $q=|S|+1$ distinct multipliers write $P(a)=\prod_{t\in S}(1-a/t)=\sum_{h=0}^{q-1}p_h a^h$. Let $c_{ih}$ be the coefficient of $X^h$ in the Lagrange basis polynomial for $b_i$ among these multipliers. Interpolating $(z+Xa)^h$ at the $b_i$ gives $\sum_i c_{ih}(z+b_i a)^h=a^h$. Thus $\phi_i(Z)=\sum_h p_h c_{ih} Z^h$ realizes $P(a)$ for every offset. This does not assert existence of the matching vectors for every set.

In particular $k>\ell/\log(m+1)$ for this prime-field method, even allowing an arbitrary prime depending on $\ell$. In the explicit block-tree budget with $\ell=\Theta(b)$, $m\le b^{O(1)}$, height $\Theta(N/b)$, and an index for a common $k$-term gadget per descent, the charge is $\Omega(\sqrt{N\log N})$. For $b<N^{1/4}$ the path alone suffices. Otherwise $\log k=\Omega(\log N)$ and $b+(N/b)\log k$ has the asserted order as a lower bound. This argument does not extend the field root or binomial calculations to composite rings, arbitrary extension fields or arbitrary joint nonlinear decoding. Neither obstruction gives a lower bound on unrestricted space.

## 5. A simultaneous uniform lower bound

**Theorem 4.** Fix rational $c\ge1$, rational $0<\epsilon<1/2$ and an integer $p_0\ge1$. For sufficiently large input length $n$ set
\[
 \begin{aligned}
 l&=\lceil\log(n+2)\rceil,& U&=\lfloor n^2/l\rfloor,& h&=\lfloor n/l\rfloor,\\
 1&\le j\le\lfloor\log l\rfloor,& J&=\lceil\log(j+2)\rceil,&
 s_j&=\lfloor n^2/4^j\rfloor,\qquad D_j=\lfloor nj/J\rfloor .
 \end{aligned}
\]
There is one deterministic ordinary $O(n)$-space language $F$ such that for each fixed description below, at every sufficiently large length, for **every** advice string of length at most $\lfloor cn\rfloor$ and every admissible $j$, a predictor $G$ meeting its caps satisfies
\[
      \left|\Pr_{x\text{ uniform in }\{0,1\}^n}[F(x)=G(x)]-\tfrac12\right|
                   \le 2^{-(1/2-\epsilon)n}.                              \tag{9}
\]

| Predictor | Exact upper limits at length $n$ |
|---|---|
| Uniform binary Boolean circuit | $s_j$ gates, ordinary depth $D_j$ |
| Uniform binary circuit in consecutive topological pieces | $h$ pieces, each with at most $s_j$ gates, internal ordinary depth at most $D_j$ and at most $n$ distinct incident earlier gate outputs used as external inputs |
| Uniform binary circuit in $p$ nested partitions, $1\le p\le p_0$ | At most $h$ children of each partitioned piece, at most $n$ distinct outputs from earlier siblings entering each child, terminal pieces of size at most $s_j$ and internal ordinary depth at most $D_j$ |
| Uniform unbounded AND, OR, XOR and unary NOT circuit | $U$ gates, no depth cap |
| Deterministic multitape machine $M$, timeout giving zero | $\lfloor n^2/(a^2 l)\rfloor$ steps for any fixed integer $a\ge a_M$ |

Uniform access is by a fixed polylog-space indexed generator on length, advice and the public parameter, with polynomial description length in $n$. It has no access to the data. It supplies all partitions into consecutive pieces of a common topological order. At every nested level count just the earlier sources inside the same parent. Internal depth counts only gates within that piece, with incoming edges treated as sources. All rows can also take an OR over $n$ read-only guess bits with caps on every branch, by treating the guesses as additional primary bits or a separate machine tape. One may additionally average over independent $n$-bit coins, since the construction handles all fixed coin strings simultaneously. A uniform circuit generator allowed the guess and coin bits also works if it obeys the caps for each setting.

For fixed $0<\delta<1$, use $j=\lfloor(\delta/2)\log l\rfloor$ eventually. This includes $\lfloor n^2/l^\delta\rfloor$ gates and depth $\Theta_\delta(n\log\log n/\log\log\log n)$. At the same order of gate cap 44P gave depth $n\lfloor\log\log\log n\rfloor$. The row with a partition permits exactly $h s_j$ gates, of order $n^3/l^{1+\delta}$ for this choice, under its interface and internal depth restrictions. The parameter $j$ can also grow arbitrarily slowly within its range. A correct advised multitape decider takes $\Omega_M(n^2/\log n)$ worst-case steps on **each** sufficiently large length. This last threshold has not increased.

**Cap feasibility.** Uniformly over the displayed $j$, $4^j\le l^2$, $D_j\le n\log l$, and $D_j\ge\lfloor n/2\rfloor$ since $J\le2j$. Hence $\lceil\log(s_j+1)\rceil\le D_j\le s_j$ eventually. Starting with a spine of $D_j$ gates, add children in unused slots up to depth $D_j$ until there are exactly $s_j$ gates. The complete binary tree has $2^{D_j}-1$ slots. Every gate can be live, for example with AND and a common primary bit on unfilled leaves. Repeat this shape $h$ times, using the preceding output on a deepest leaf of the next spine. This uses just one earlier input per later piece and gives $h s_j$ live gates of depth $hD_j$. The spine and the remaining slots in breadth-first order can be indexed by depth and within-level position with counts saturated at $s_j+1$, since the first $s_j$ added slots lie on $O(\log s_j)$ levels. Reverse depth gives a topological listing. The unbounded row can use a chain of $U$ gates. For each fixed $a$, the machine clock eventually exceeds $n$ and admits ordinary input scans. The conclusions do not depend on impossible combinations of size and depth.

The nested row can attain $h^p s_j$ live gates and depth $h^p D_j$ by the same chain of terminal pieces, partitioning into $h$ consecutive equal sublists at each of $p$ levels. Across each sibling boundary only one earlier result is needed. Its gate cap at the indicated $\delta$ is of order $n^{p+2}/l^{p+\delta}$. This does not imply the same size bound for circuits with unrestricted interfaces.

**Binary budget.** Use $M=\lceil n/C\rceil$ in (3), using the cap $s_j$ even for smaller circuits. Here $C=O(j4^j)=O(l^2\log l)=o(n)$, $K=O(j)$, $M\le s_j$ eventually and $MC\le n+C$. The actual group count is at most $R_*=\lceil D_j/j\rceil=\Theta(n/J)$ uniformly. Padding the address sum by empty groups up to $R_*$,
\[
     s_j/(MR_*)=O(jJ),\qquad
     R_*[\log K+\log(2+s_j/(MR_*))]=O(n).
\]
Local scratch, including search for the matrices of §3, is polylogarithmic in $n$. All leading constants here are independent of the generator and $j$.

### Ordinary simulation used for the other rows

We include the details of the packed interpolation procedure (the Cook–Mertz approach to [Tree Evaluation](https://iuuk.mff.cuni.cz/~iwmertz/papers/cm25.tree_evaluation_is_in_space_lognloglogn.pdf)). Consider a computation tree of height $H$ with at most $a_0$ children per node for fixed $a_0$, labels of at most $b$ bits, and locally evaluable total tables including defaults on invalid codes. Its nodes, child requests and tables must be recoverable by path replay independently of dirty storage. If recovery and evaluation take $P'$ scratch, the total space is
\[
                          O_{a_0}(P'+b+H\log(b+2)).                       \tag{10}
\]
We can also use one argument formed by XORing responses from many earlier numbered nodes, when their indices strictly decrease in $[H]$ on each path.

Here is the field construction for (10) and the selection proof. Starting at $\mathbb F_2$, double the binary dimension by adjoining a root of $X^2+X+c'$ with $c'$ outside the image of $z^2+z$. The latter map is additive with kernel $\{0,1\}$, hence has half-size image. A rootless quadratic is irreducible, and division with remainder gives a field since the Euclidean algorithm inverts all nonzero residues. Enumerate candidates and possible roots. The defining elements through dimension $e$ take less than $e$ bits in total. Multiply by sequential half-size products and quadratic reduction. A constant number of half-size words per active level give $W(e)\le O(e)+W(e/2)$ and thus $O(e)$ space, also for enumerations and exhaustive inversion.

Split each label into $m=\lceil b/w\rceil$ digits of $w=\lceil\log(b+2)\rceil$ bits, padding with zeros. Use the first power-of-two dimension $e\ge w$ such that $2^e>1+E$ for $E=a_0m(2^w-1)$. Then $e=O_{a_0}(\log(b+2))$. Include each digit by zero extension and project back by its first coordinates, both additive maps. For each output digit extend the node table to a polynomial on the $a_0m$ field arguments. Sum over digit tuples the output value times the product of the corresponding univariate Lagrange factors $\prod_{v\ne u}(X-v)/(u-v)$ on the digit alphabet. Its total degree is at most $E$, and the tuple, denominators and evaluation accumulator take $O_{a_0}(b)$ bits plus local work.

Use $a_0+1$ interchangeable dirty vector banks of $m$ field entries. The contract XORs an embedded label into one, preserving all other bits. For each of $E+1$ distinct nonzero field elements $z$, scale the other banks by $z$ and recursively add the true child labels, obtaining $x+z\eta$ for true tuple $x$ and initial masks $\eta$. Evaluate the extension there, multiply by $\prod_{y\ne z}(-y)/(z-y)$ over the interpolation points, and add its projected digits to the target, ignoring padding. Repeat the child toggles and undo the scaling. The sum is the projected constant term by interpolation on the line, since the difference of two interpolants has more roots than its degree. Leaves add directly. A single global set of banks suffices by the same restoration induction as in §1. Each frame saves a point index of $O(\log(b+2))$ bits, constant-size roles and child phases. For XOR input call all sources into the same bank before readout and again for restoration. Their decreasing indices cost $O(H)$ by unary gaps. The table computations use only transient scratch. This proves (10).

**Pieces.** Each piece requests a vector of at most $n$ distinct earlier gate outputs in canonical order. Request from each earlier piece its contribution in those positions, elsewhere zero. A piece can respond to any such request by evaluating its specified output bits separately with the binary budget, treating its own incoming vector as extra primary bits. The request is determined by the caller's index, and the piece's own input request does not depend on it. A final root requests the answer bit. Equation (10) with $b=n$, height at most $h+1$, and local scratch $O(n)$ gives $O(n)$ overall. There is no recursion to the outer sources while running the local evaluator. Earlier indices and input positions are regenerated by scans.

For nesting, run this argument recursively inside the local table for a child, once per requested output bit. Ancestor inputs are now fixed read-only vectors for that evaluation. Only the earlier siblings in the new parent supply unknown results, as required by the promise. Each level adds one copy of (10) with height at most $h+1$ and label bound $n$ while retaining the preceding local input. Induction from the terminal binary budget gives $O_{p_0}(n)$ space. All descriptions have polynomial length for fixed $p_0$.

**Unbounded gates.** Topologically group the $U$ gates into $p=\lceil U/b\rceil$ blocks of at most $b=n$ gates. A finished block returns all its gate bits. To assemble block $i$, accumulate one partial value per gate, first from primary wires and the gate's neutral element, then by incorporating prior finished blocks $1,\ldots,i-1$ one at a time. Combine by that gate's AND, OR or XOR. For NOT gather its single bit by XOR and complement at finalization. Finally resolve internal wires in topological order. The partial incorporating block $t$ has two parents, the preceding partial and completed block $t$. By induction finished block $t$ has height at most $2t$ and the partial through $t$ at most $2t+1$, starting from a primary leaf. Hence height is at most $2p$ and local tables cost $O(n)$ by scans. Equation (10) applies as $p=O(1+n/l)$. This also covers any fixed binary gate by tracking its two pins separately with a constant factor in label width.

**Multitape clock.** For fixed $M$ and $a$ put $T=\lfloor n^2/(a^2 l)\rfloor$, $b=\lfloor n/a\rfloor$, $B=\lceil T/b\rceil$. Eventually $\lceil\log(T+2)\rceil\le b\le T$. Cut time into $B$ intervals of at most $b$ steps and space on each tape into blocks of $b$ cells. Include input, advice, guesses and coins as read-only tapes with known initial positions. Enumerate the changes $-1,0,1$ in each head's starting block from interval to interval. Initial blocks are known. Pad a halt by a stationary state. Each proposed sequence takes $O_M(B)$ bits. For a proposal touch the triple centred at each proposed starting block. A correct head stays in that triple during its interval. A label returns all final triples, head positions, state and failure flag. Parents are the preceding interval for control and the most recent earlier interval touching each block, or direct initial data for untouched blocks. Constantly many choices per step and scans of the proposal recover the path and the requested block. The table checks starting blocks against incoming positions, propagates every failure, and otherwise simulates the steps in the triples. Use total defaults for invalid labels. Blocks merely touched without a write are returned unchanged. The preceding-control edge propagates the first inconsistency, and induction gives the true record for every consistent prefix. Thus the true sequence survives and any successful proposal yields the same verdict, with zero if still running at the deadline.

Labels and local work take $O_M(b+\log(T+2))=O_M(b)$ bits, and height is at most $B$ up to an initial leaf. Equation (10) gives $O_M(b+B\log(b+2))=O_M(n/a)+O_M(\log n)$ with leading constant independent of fixed $a$. In a universal implementation the finite tape, alphabet and state lists can be scanned from the code and the packed symbol widths and tuple layouts calculated by counters. The simulation costs a finite machine-dependent factor for these, with $O_M(\operatorname{polylog}n)$ additional bookkeeping. Choosing $a_M$ large enough therefore fits a common linear workspace eventually. This argument shrinks the clock constant. It does not exclude **all** fixed multiples of $n^2/\log n$ by space hierarchy alone.

### One language and all advice

Use descriptions of length at most $n$ including the row and any clock constant, all allowed advice, the $n$-bit coin string, and all public $j$ in range. OR over guesses by a single $n$-bit counter within a predictor. This is at most $2^{(c+4)n}$ predictors for large $n$. To handle malformed programs uniformly, give every indexed access an $n$-bit encoded configuration limit and $2^{n+1}$ steps, and cap the generated length at $2^{l^2}$. Fixed total polylog-space providers with polynomial descriptions fit eventually by counting configurations, including the query and head positions. Run the whole predictor interpreter within a fixed sufficiently large $Kn$ work bound and $2^{K'n}$ steps, returning zero on any failure, timeout or overflow. Here $K,K'$ are fixed interpreter constants unrelated to (3). Choose $K'$ larger than the exponential configuration-count constant for this fixed interpreter with its buffers, before adding the outer timer. Deterministic halting runs within the space bound cannot repeat configurations. The preceding budgets ensure faithful evaluation on every fixed valid description eventually, uniformly over valid advice, coins, guesses and parameters. No restoration is needed after aborting an invalid computation.

Choose an integer $k$ with $2k\epsilon>c+4$. Let $e$ be the first power of two at least $n$. Embed $n$-bit inputs injectively in the binary field of dimension $e$ by padding. For every tuple of $2k$ field coefficients, take one fixed binary coordinate of the evaluation of its polynomial of degree below $2k$. Uniform coefficients give unbiased independent bits on any at most $2k$ distinct inputs by Lagrange interpolation and equal fibers. For fixed predictor $G$ write $Z=\sum_x(-1)^{F(x)+G(x)}$ for a random candidate $F$. Tuples with a singleton index have zero contribution to the $2k$-th moment. All other tuples use at most $k$ indices, so
\[
                   \mathbb E Z^{2k}\le (2k)^{2k}2^{kn}.
\]
Indeed one may list $k$ input strings and assign positions to them. The probability of $|Z|>2^{\lceil(1/2+\epsilon)n\rceil}$ is at most $(2k)^{2k}2^{-2k\epsilon n}$. The union bound is below one eventually. Enumerate tuples in fixed order and take the first passing all tests using fresh simulated input counters, with default zero at exceptional lengths. This selects by length before evaluating on the real input. Coefficients, field arithmetic, counters, predictor buffers and timers fit $O(n)$ ordinary bits. Dividing by $2^{n+1}$ gives (9) including the rounding. Averaging over fixed coins preserves (9). A correct decider cannot agree everywhere under the indicated clock, yielding the claimed eventual time lower bound.

This is a uniform statement with a specified advice allowance. The selected coefficient tuple itself uses linear advice with another constant. There is no inference of a nonuniform quadratic lower bound, a new SAT time bound, or a separation of P and NP.

## 6. What changing the parameters cannot do

Consider the numerical charge in (3) for the two explicit constructions, without access and polylog terms. At
\[
                       D_*=\lceil B_s u_s/v_s\rceil
\]
that charge is $\Omega(B_s)$ for **every** $j,M$. Indeed for $1\le j\le u_s$, the phase term is at least a constant times $D_*\log(j+2)/j=\Omega(B_s)$, since $\log(j+2)/j$ decreases. For $j>u_s$ both implementations have $C\ge4^j/2$. If $MC\ge B_s$ we are done. Otherwise $j=O(\log s)<D_*$ and $R\le 2D_*/j$. Thus
\[
         \frac{s}{MR}\ \ge\ \frac{s C j}{2 B_s D_*}
                  =\Omega\left(\frac{4^j j v_s}{2^{u_s}u_s}\right)
                  =\Omega(2^j).
\]
The address term alone in the charge is then $\Omega(Rj)=\Omega(D_*)$. The same numerical charge is nondecreasing in $R$ for fixed $s,M,C,K$ (each $R\log(2+c/R)$ is increasing). This is a limit of the worst-case estimate, with no lower bound claimed for an individual circuit or a different control scheme. In (6), constant degree and a full product already force $\Omega(j)$ stages. The linear number of phases in $j$ cannot simply be replaced by a constant within that representation.

For time or unrestricted circuit evaluation by ordinary label blocking, a block of $b$ bits is a **whole** label. With constant arity one can even apply §3 to the concatenation of the child labels, translating the concatenation by calling each child on its designated $b$ positions. To spell out the accounting, keep two argument arrays with one $b$-bit slot per child, plus one extra slot for the target, and use the remaining slots by a canonical permutation when descending into one of them. Equivalently keep $2a_0+1$ interchangeable slots. Use the same dirty table family at every node and perform each readout bit separately between translations of the common masks. This costs $O(\log(b+2))$ child calls per child and $O(\log\log(b+4))$ bits of phase control per level. In fact for a constant-arity tree with height $H$ this gives $O_{a_0}(P'+b^2\log(b+2)+H\log\log(b+4))$ ordinary space by the local scratch bound in §3, where $P'$ denotes the same local access cost as in (10). But the explicit tables alone occupy $\Theta(b^2\log(b+2))$ bits, even before the transient lookup work. At height $\Theta(N/b)$ even the smaller charge $b^2+N/b$ is $\Omega(N^{2/3})$ by splitting at $b=N^{1/3}$. In contrast (10) uses linear bank space and pays $\Theta(\log b)$ bits per level. The new circuit argument uses many small functions in a batch and the **ordinary depth** to limit the number of groups. It cannot treat a general time block as a collection of independent small functions.

A sufficient replacement for the blocking approach would supply an arbitrary-label translator with total bank **and local** bits $O(b A(b))$, phase cost $O(H(b))$ bits including navigation, and choices of $b$ for which
\[
                   b A(b)+(N/b) H(b)=o(\sqrt{N\log N}).
\]
This includes the movement string when $H\ge1$. For example linear banks and scratch with $H(b)=O(\log\log(b+4))$ would give $O(\sqrt{N\log\log(N+4)})$ by taking $b$ of that order. Neither §3 nor the matrix algorithm provides such a translator. Dense encodings with more general shared-mask operations, nonlinear combinations of several shifted responses, and different control or blocking strategies remain possibilities.

## Reproduction

From the worktree root run

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -W error -B rhofloor/sketches/blueprints/seam_45p_breaking_2_2j_blowup_ordinary_space/probe_seam45p.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -O -W error -B rhofloor/sketches/blueprints/seam_45p_breaking_2_2j_blowup_ordinary_space/probe_seam45p.py)
```

Both runs exited zero with byte-identical standard output.

```text
interval compositions and five-chunk cases 24904 7280
width-three words and joint identities 4096 16
seed rank pairs and 16-pin quadratic evaluations 42933 458752
restored calls matrix and polynomial 8720 66568
dense shifts, invariant tests and strict reductions 16384 16388 240
prime score systems impossible and sharp 1851 1838
exact uniform schedules and finite passing seeds 61 224
45P exact checks passed
```

The probe uses integers and finite fields with explicit failing checks under both modes. It checks the interval construction on compositions through odd size 33, width-three words at height two, joint pivots on arbitrary dirty tables, the linear-seed rank test, and all $2^{16}$ arguments for each of seven masks in a genuine $h=2$ degree reduction. The nested tests use full and partial batches, long edges, nonlinear functions and inverses. They check every return against a snapshot, including the root. The small recursive polynomial examples use $r=4$, and the 16-pin test separately exercises the large-step formula. The score systems use every nonempty slope set and every multiplier set of the two threshold sizes for primes 2, 3, 5 and 7. The parameter checks use nonempty integral regimes and the small selection check uses its own exact second-moment union bound. Reference tables, snapshots, cached wirings and exhaustive bit vectors are fixtures for the tests. The asymptotic and uniform claims rest on the proofs.
