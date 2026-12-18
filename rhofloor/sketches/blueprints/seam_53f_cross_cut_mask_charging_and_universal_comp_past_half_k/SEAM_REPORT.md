# Seam 53F · Repeated masks and universal composition at every outer length

Stage 1 on `a280bac`. [Exact replay](probe_seam53f.py) ·
[52F](../seam_52f_true_lf_multiplier_and_non_subadditive_b2_formulas/SEAM_REPORT.md) ·
[50F](../seam_50f_unrestricted_krw_entropy_and_b2_formulas_past_neciporuk/SEAM_REPORT.md).

## Results

Write $N=2^k$, use binary logs and count variable leaves, with constants
free. Each row of $X$ is one $k$-bit word. Apply the **same** Boolean
table $g$ to each row. A selector returns the independent payload bit
$P_{g^m(X)}$. All formula cuts below allow arbitrary depth and imbalance.

**Universal game.** With probability $1-o(1)$ over a uniform $g$,
simultaneously for **all** positive integers $m$, every deterministic
protocol for $U_m\diamond\mathrm{KW}_g$ has raw-disagreement leaf count
$T$ satisfying
$$
 \log T\ \ge\ m+\max\{k-\log m,\ k/2\}-O(\sqrt k).                 \tag{1}
$$
In particular the communication has the same lower bound. At and beyond
$m=2^{k/2}$ the gain is at least $k/2-\sqrt{2k}-O(1)$, even if $m$
grows faster than any exponential. The proof erases the names of both
rows and payload bits. A table-dependent choice of a different answer
on every cell costs just a factor two **in the moment**. A piece with
$s$ address leaves only observes $s$ rows. Together these eliminate the
two separate losses in 52F for large $m$. For example the probe
checks a gain of **282 bits** from (13) at $k=648$ for the all-$m$
estimate (e.g. $m=2^{500}$) and **322 bits** at $k=625$,
$m=2^{240}$ for tables satisfying the corresponding test. In each
case it checks the next integer as well.

For a grouped outer address made of $m$ ANDs of $t$ bits each, there
is a further factor $t$ in raw leaves. For the associated mixed Boolean
outer $f(P,z)$, the multiplier is its actual formula size
$L(f)=\Theta(t2^m)$ in either basis, which can greatly exceed arity.
See Loop 6 for the game and the positive-payload condition for formulas.

**Explicit selector.** As in 52F take $m=k$, both $g,P$ on input, and
replace each address bit by a separate width $w=\lfloor N/k^2\rfloor$
parity. The uniform algorithm computes these parities, looks up the
$k$ resulting words in $g$ and the resulting address in $P$.
Thus $n=2N+k^2w$. Write $T_0,T_P$ for address and payload
leaves and $L$ for *all* leaves. At a live restriction and partition
specified below, remove disjoint payload-only subtrees, called masks.
Fix their joint outputs on a largest fiber. Let $R$ be the log inverse
density of that fiber. The masks can be arbitrary Boolean computations.
If the remaining clipped pieces each need at most $d\ge1$ payload bits
to certify their value, then
$$
                 T_0(1+R)d=\Omega(N^3/k^5).                    \tag{2}
$$
In particular one repeated mask, of any complexity and overlap, costs
at most one bit here. No assumption of affine behavior is needed.

There is a stronger **total-size** test on a coarser partition.
Assume certificates of size at most $d$, with $1\le d\le k/8$, suffice on
the **whole payload cube** at each fixed address and hole filling.
Positions can depend on address and payload. If $L\le N^{2+1/8}$, then
$$
      R=\Omega\!\left(\frac{N^3}{k^3 T_0 d}\right),\qquad
      T_0 T_P=\Omega\!\left(\frac{N^3 B}{k^3 d}\right)            \tag{3}
$$
when the removed subtrees cost on average at least $B$ payload leaves
**per distinct mask function**, counting all copies. In particular
$$
 L=\Omega\left(\min\left\{N^{2+1/8},
               \sqrt{N^3 B/(k^3 d)}\right\}\right).
$$
Thus $B=\omega(N k d)$ forces $\omega(n^2/\log n)$ total leaves.
For example this handles masks depending on $\Omega(N)$ payload
variables each recomputed in $\omega(k d)$ disjoint places, even at
full edge overlap $b=N$. It also handles distinct expensive masks
with the same average cost. For fixed $d$ it suffices to have the
certificates at points on the fiber, with constants depending on $d$.
The two factors of $k$ over the basic charge come from a larger piece
budget and many disjoint ways of recovering a bit from other bits.

These are class bounds. The hypotheses concern the residual computation
after removing the specified masks. An arbitrary tree need not admit a
useful removal. The explicit unrestricted $B_2$ record, general scalar
KRW and the vector XOR conjecture remain open here. No priority claim.

For comparison, [Chukhin, Kulikov, Mihajlin and Smal, TR26-348,
§6](https://arxiv.org/html/2611.36230v1#S6) give the selector reduction
in Lemma 6.1, the repeated-row estimate in Lemma 6.4 and a gain
$(1-3\epsilon)k-O(\log\log k)$ through $2^{\epsilon k}$ for fixed
$0<\epsilon<1/3$ in Corollary 6.8. Keep their polynomial-range bound
when stronger. [52F, Loops 3–4](../seam_52f_true_lf_multiplier_and_non_subadditive_b2_formulas/SEAM_REPORT.md)
reach $k-2\log m-O(\sqrt k)$ through $2^{k/2-8}$ and prove the
two-table inequality used below. The game estimates charge only leaves
reporting a differing input bit. The universal game allows rejection
on equal label vectors and accepts any raw difference.

## Loop 1 · Auditing the two suggested shortcuts

**Add both kinds of leaves.** In 52F (9) the conflicting labels of a
piece occur inside it, hence $\sum b_u\le T_P$. The cut count is
$Q\le12T/s$ for live address cost $T>s$. With $M$ payload bits, live
hit bound $2/M$, and independent parity lifts $w,w_P$, averaging gives
$$
          M/32\ \le\ 12 T_0/(ws)+T_P/w_P .
$$
This only implies $\Omega(M\min(ws,w_P))$ total leaves. Since
$Mw_P\le n$ this particular conclusion is at most linear. In exponents
of $n$, let $a,e,h,u$ denote $M,w_P,w,s$. Maximize $z$ subject to
$z\le a+e,\ z\le a+h+u,\ a+e\le1,\ h,u\le1$. Rows one and three
give $z\le1$, attained at $(a,e,h,u)=(1,0,1,1)$ up to logarithms.
Summing separate banks with disjoint payload inputs has the same input
budget. This audit concerns the displayed inequality alone.

**Replace $m$ by $\sqrt m$ in the balanced moment.** Work on a domain
of even size $D$. Fix the signs of $b$ points, half each way, and
balance the other $D-b$ points uniformly. This family has deficiency
$R'\in[b,b+\log(D+1)]$. For two independent tables their normalized
inner product $V$ has mean $b/D$. For a fixed constant label, the
normalized likelihood $Z$ of 52F (3) satisfies
$$
             \mathbb E Z^2=\mathbb E(1+V)^m\ge (1+b/D)^m .
$$
Take $D=2^{4h}$ with $m=D^{1/2}$ and $b=D^{3/4}$.
This diverges even
though $m^2/D$ and $R'\sqrt m/D$ stay bounded. The proposed uniform
square-root improvement already fails at moment two. We change what
gets counted in Loops 5–6.

## Loop 2 · What a common affine restriction can and cannot buy

A test on $r$ payload bits looks for a signed copy of the requested
coordinate in one of two outputs $H,P_c\oplus H$. Use one common affine
restriction $P=a+Uz$ with $U$ injective, independent of all queries.
Count a nonconstant signed coordinate only if identifiable up to sign
on this subspace. Equivalently for the upper bound, preassign at most
one index per nonzero linear part, the same dictionary for both pieces.
Allowing aliases to count for every index would make a one-bit diagonal
pass every selector.

For $H=\bigoplus_j P_j$, the even subspace works for every $c$ at
$r\ge3$. At $r=2$ the two coordinates coincide there. Even a
nondegenerate quadratic $Q(x,y)=x\cdot y$ on $2h$ bits can be frozen
while keeping all coordinates identifiable, for $h\ge3$. Take
$y=(I+\mathbf1\mathbf1^\top)x$ over $\mathbb F_2$. This symmetric
matrix has zero diagonal and the $2h$ linear parts are distinct and
nonzero. Dimension $h$ is optimal for making $Q$ affine. Its polar
form is nondegenerate so the direction space must lie in its own
orthogonal complement. Large codimension alone gives no coverage bound.

**Hostile varying mask.** Give both pieces the same auxiliary query
$(A,B,C)$ of three independent uniform $r$-bit rows, also independent
of uniform $c$. Use
$$
       H(P)=A\cdot P\ \oplus\ (B\cdot P)(C\cdot P).
$$
This costs $O(r)$ leaves per copy over $B_2$ in addition to the selector.
On a common dimension-$t$ restriction the last two linear parts are
independent uniform vectors in $\mathbb F_2^t$ in the probabilistic
sense. Their product is affine precisely when the vectors are linearly
dependent, by the two-by-two minors. For $t\ge1$ this has probability
$\rho_t=(3\cdot2^t-2)/2^{2t}$. Given that event the first term still
makes the linear part uniform, including for translated flats. For each
identifiable $c$, success requires linear part zero or that of $P_c$.
Hence the success probability is at most
$$
      \frac{\min(r,2^t-1)}{r}\,\rho_t\,2^{1-t}\ \le\ 1/r .       \tag{4}
$$
At $t=1$ equality is possible, at two the coefficient is $15/16$,
and at $t\ge3$ it is below $6/2^t$. Dimension zero never succeeds.
A coordinate line attains $1/r$. Randomizing the common flat cannot
help. With the linear term alone one gets $<2/r$. This barrier needs
the varying query and the specified observation rule. A fixed mask
can be treated on its entire largest fiber in Loop 3. It would be
incorrect to count the varying mask as one fixed advice bit.

The older decoder obstruction also survives on unpinned outputs.
The $r-1$ rows $e_i+e_r$ span the even subspace, and adding the row
$e_c+\sum_{i<r}(e_i+e_r)$ makes a basis. The inverse expression for
$P_c$ uses every output. The replay covers every $c$ and every omitted
coordinate starting at $r=2$.

## Loop 3 · Fix the masks once, then charge certificates across the tree

**Uniform small-piece lemma.** Set $s=\lfloor N/(2048k^3)\rfloor$.
For all sufficiently large $k$ a uniform balanced $g$ has, with
probability $1-o(1)$, the following property. For $m\le k$, let $\Pr_z$ draw rows independently,
row $i$ uniform in $g^{-1}(z_i)$. For any piece $C(X,P)$ with at most
$s$ address leaves, let $E_j$ mean that its **whole** payload function
at $X$ equals $P_j$ or its complement. Then
$$
                 \sum_j\max_z\Pr_z(E_j)\le 2 .                  \tag{5}
$$
This allows different maximizing labels for every index, including
collisions. It also holds for any payload length. Only $m=k$ is needed
for (2)–(3).

Here are the coding details used again in Loop 5. Contract the tree as
in 52F Loop 1. For $T>0$ address occurrences retain the leaves and
binary branch points between them. Each of the $2T-1$ nodes gets a
unary chain above it, through the root at the top. Each chain has
two endpoint bits depending only on $P$. All possible payload outputs
factor through the same $4T-2$ bits. Distinct realized literal indices
have joint range of size two to their number, so at most $4T-2$ occur.
Zero address cost allows one. Encode realized indices injectively in
$q=\lceil\log(4s+1)\rceil$ bits. Evaluate at payload zero and the $q$
payloads giving these codes by columns, filling unused positions
arbitrarily. XOR the first answer into each of the others. This
partitions $X$ into at most $2^q$ cells, with each $E_j$ contained
in its own cell. False positives do not hurt.

Rename the $r\le T$ observed rows by first occurrence. A prefix tree
description uses $\lceil\log(2sk+16)\rceil$ bits per node for gate
or signed variable, plus $2(q+1)$ endpoint bits per node. For
$1\le s\le N$, $k$ sufficiently large, the number of templates is
at most $2^{64ks}$, even including a constant template and, if needed,
an $m\le k$ bit answer for every cell. Indeed $q\le k+3$,
$2^q\le 10s$, the node code excluding endpoints takes at most $2k$,
and fewer than $2s$ nodes plus a flag and the length suffice. In (5)
one can retain original row names using $2k$ bits per node instead.
The constant template has a single relevant cell.

To prove (5), attach the maximizing $z$ to each occupied cell as its
answer. For balanced tables, $2^m$ times the chance of predicting
$g^m(X)$ on uniform $X$ dominates the left side. For a fixed predictor
and unrestricted uniform $g$ its $t$-th moment **after scaling** is at
most $\exp((mt)^2/(2N))$. Indeed, sample $t$ matrices. Inconsistent
prescriptions contribute zero, and each repeated word saves at most
a factor two with conditional repeat probability at most the number
already sampled divided by $N$. Multiply these upper bounds as in
[TR26-348 Lemma 6.4](https://arxiv.org/html/2611.36230v1#S6).
For $t=\lfloor N/(4k^2)\rfloor$ the chance of exceeding two is at most
$2^{-t/2}$. Even after multiplying by $k2^{64ks}(N+1)$ this tends to
zero. The last factor conditions on balance. This proves (5) before
choosing any restriction, mask or partition.

**Cut and freeze.** Fix such a $g$ on input and choose one surviving
position per parity with all others zero, minimizing live address cost
$T$. Thus $T\le T_0/w$ by averaging including multiplicities. The whole
selector would violate (5) at $T\le s$ since the sum would be $N$.
Choose *any* disjoint subtrees
with no live address leaves and write $H(P)$ for their joint output.
Repeated functions may be merged in this list. Choose a largest fiber
$F$ and write $|F|=2^{N-R}$. Replace all these subtrees by their
constants there. The remaining tree $C$ computes $P_c$ for every
$P\in F$, $c=g^k(X)$. It is defined on the entire cube, with no
correctness guarantee off $F$. In particular $R$ is at most the
number of distinct functions removed. Choices can be made after
seeing $g$ and the live restriction, before sampling $X$.

Partition this tree into $Q\le12T/s$ connected pieces with at most
$s$ address leaves and at most two downward holes each. Recall the
52F Loop 4 construction. Nodes with subtree cost $>s$ form a tree
with fewer than $T/s$ terminals and fewer forks. Isolate terminals
and forks, detach the light children of terminals, and on each unary
chain group nodes with their light fringes greedily up to capacity.
At most twice as many chains as terminals occur, and a chain of cost
$v$ uses at most $1+2v/s$ groups by consecutive-pair sums. This also
handles combs with long zero-cost fringes. The at most four constant
hole fillings at each piece give ordinary clipped functions.

**Attack.** Flip $P_c$ on $F$ and follow a differing bit. This can
leave $F$ on every trial, even for one common XOR. Instead sample
uniform $c$, then $X$ by $\Pr_c$, and independently uniform $P\in F$.
Compare $C(X,P)$ and $C(X,P^{\oplus c})$ with the masks still frozen.

Let $d_u\ge1$ bound the minimum size of a certificate for piece $u$
at every $X$, hole filling and payload (it suffices to include $F$ and
its one-bit neighbors). A certificate specifies actual bits forcing
the value for all completions on the full cube. Put $D_*=\sum_u d_u$.

* If the root changes, a deepest changed piece has identical hole
  values in both runs. In that filling, certificates for both runs
  use at most $2d_u$ positions besides $c$ in total. For each fixed
  base $P$, independently retain each local coordinate with probability
  $1/(2d_u+1)$ and pin the rest to $P$. Keeping $c$ and pinning the
  specified others gives a signed projection with probability at least
  $1/(12d_u)$, since $(1+1/j)^j\le e<4$ for $j\ge1$. Each fixed
  restriction and filling hits the requested index with probability
  at most $2/N$ by (5). Assign one witness per change. Thus the
  probability of change is at most $96 D_*/N$.
* If the root stays the same, take certificates at all actual piece
  evaluations in **both** runs. Within each run induction from the
  bottom forces its root value. Outside $c$ their union uses at most
  $2D_*$ positions. Fixing those positions forces that same root
  value for either choice of $c$, using the appropriate run. Hence on
  $F$ the other positions determine $P_c$ locally at this $P$.

To price the second event, expose the coordinates of uniform $P\in F$
in an independent random order. At each position, if its value is
forced by the prefix on $F$, the conditional entropy there is zero,
otherwise at most one. The chain rule bounds the expected number
forced by $R$. For each $c$ one may sample a separate $X$ by $\Pr_c$.
On the second event all certificate positions other than $c$ precede
it with probability at least $1/(2D_*+1)$. Forcing is a property of
the prefix on $F$ regardless of which witness established it. Thus
$$
         N\le 96D_*+(2D_*+1)R.                                  \tag{6}
$$
Taking $D_*\le Qd$ gives (2). At $R=0$ this also prices large
syntactic overlaps with short certificates and no mask identification.

## Loop 4 · Larger pieces and many disjoint repairs

**Change of scale for (3).** Use Loop 5 below with $D=N$, $p=16$,
$J=2^{16}-17$, at most $r=k$ rows, deficiency budget
$R_0=\lfloor N/(Jk)\rfloor$ and $s=\lfloor R_0/(256k)\rfloor$.
This $R_0$ concerns the table family, separate from payload deficiency
$R$. The moment conditions hold for large $k$. Require the good
balanced $g$ to have both properties (5) and (10), which hold with
probability $1-o(1)$ each. Keep the same live restriction rule and
mask removal, but partition anew at this larger $s=\Theta(N/k^2)$.
We can now afford a right side $K_*=(32\cdot2^q)^{1/16}=O(N^{1/16})$
in (10). The point is to bound how many indices occur frequently,
without paying $K_*$ in the final charge.

**Attack.** One short repair per index only forces redundancy of order
$N/(Qd)$. Disjoint groups of length $Qd+1$ with a parity check per
group attain this for abstract recovery. We now exploit variation of
the address inputs *inside* each label. Fix $1\le d\le k/8$. Assume a
certificate of size at most $d$ exists for every clipped piece at
every $X$, hole filling and payload, including off $F$. Write $S(X)$ for the union
of all essential payload indices over all pieces and fillings at that
$X$, $a=4Qd$, and
$$
      p_j=\max_c\Pr_c[j\in S(X)],\qquad W=\sum_j p_j .
$$
A short certificate need not be the whole support. For example a
two-way selector depends on three bits but two suffice to certify
either value. The key is that **some** pair of neighboring payloads
witnesses each essential $j$. Their two certificates both contain
$j$ and involve at most $2d-2$ other bits in total. Independently
retain each bit at rate $1/(2d+1)$, pinning the rest to independent
fair values. As in Loop 3, keeping $j$ and pinning those other bits
to the required values has probability at least
$1/(12d\,2^{2d-2})$. This gives a signed projection at index $j$.

For fixed $X$ these projection events are disjoint across indices
in a single filling. To bound $W$, fix for each $j$ its own maximizing
label, average (10) over the restrictions and sum over all four
fillings per piece. In both bounds a union bound over pieces suffices.
This proves
$$
          |S(X)|\le 3a\,2^{2d},\qquad W\le 3a K_*\,2^{2d}.       \tag{7}
$$
A bound only on average over $c$ would permit the always correct list
$\{c\}$ of size one. The maxima in (7) exclude that list.

Suppose $L\le N^{2+1/8}$. Then $Q=O(N^{1/8} k^4)$,
$a=O(N^{1/8} k^5)$. Declare $j$ heavy if $p_j\ge N^{-1/2}$.
There are at most $\sqrt N W=O(N^{15/16} k^5)=o(N)$ heavy indices.
Reveal them first. For **each** light $c$, choose
$b=\lfloor N^{1/16}\rfloor$ matrices with label $c$ so their light
supports avoid $c$ and are pairwise disjoint. Indeed the forbidden
set at each step contains at most $1+3ba\,2^{2d}$ light indices, with
total conditional hit probability at most
$(1+3ba\,2^{2d})/\sqrt N=O(k^5 N^{-1/16})<1$ for large $k$.
Empty supports may repeat.

Now fix $P\in F$. At each chosen matrix take a certificate at each
actual piece evaluation. Remove inessential coordinates from these
certificates, which preserves forcing by independence of the function
from such coordinates on the full cube. By bottom-up evaluation the
union fixes the root. Given the heavy coordinates, this leaves at most
$Qd\le a$ light bits determining $P_c$ locally on $F$. These smaller
sets remain disjoint and avoid $c$. **Select the matrices using full
supports, then shorten the witnesses separately at each payload.**
We need no common short certificate throughout the fiber.

Order the light indices by independent uniform priorities in $[0,1]$,
smallest first. Put $\eta=\min(1/2,k/(64a))$. Keep $P$ and the witnesses
fixed. For each exact priority of $c$ at least $1-\eta$, each repair
set lies before $c$ with probability at least
$(1-\eta)^a\ge 2^{-2\eta a}\ge N^{-1/32}$ by concavity of
$\log(1-x)$ on $[0,1/2]$. The events are independent given the exact
priority by disjointness. The chance at least one works is at least
$1-(1-N^{-1/32})^b\ge1/2$ for large $k$. The same prefix argument gives
$$
                     R\ge (N-o(N))\eta/2 .                      \tag{8}
$$
Here $Q\ge T/s\ge N/(4s)$ because before freezing masks the
whole selector realizes $N$ independent indices, and removal does
not delete any live address leaf. Thus $a\ge k$ for large $k$.
Using $Q\le12T_0/(ws)$ now gives the first inequality of (3).

If $M_0$ distinct masks cost $B M_0$ payload leaves in the selected
subtrees, disjointness in the **tree** gives $T_P\ge B M_0\ge BR$.
Use this only for nonempty removals. An empty removal has $R=0$,
already impossible under the near-quadratic assumption here.
This proves (3). Copies in different branches or hanging off
different levels of a chain count separately. Nested descriptions
that include the same leaf twice cannot both be charged. In a circuit
a single shared gate could invalidate the cost comparison.

**Fixed $d$ extension, certificates needed only at $P\in F$.**
Certificates still force the output against arbitrary completions
on the whole cube. For this variant choose the constant in
$s=\Theta_d(N/k^2)$ smaller if needed. Fix $q'=C_d k$ test payloads
realizing every pattern on up to $2d$ positions. They exist since
there are at most $(2N)^{2d+1}$ such patterns and independent test
points miss one with probability at most $\exp(-q'/2^{2d})$.
For example take $C_d=2^{2d+3}(2d+1)$.

Given just the tests' output column for one clipped piece at fixed
$X$, call a partial assignment of at most $d$ bits a candidate for
value $v$ if every test extending it has output $v$. All true
certificates of that size qualify. Opposite candidates conflict on
at least one position by the covering property. There is a fixed
decision rule for this column of depth at most $d^2$ agreeing with
every input covered by a candidate. While both values still have
candidates compatible with the answers so far, take the first
compatible positive candidate in a fixed order and query all of its
as yet unseen positions. Every surviving negative candidate loses
at least one unseen position in the round, since the conflict was
on an unseen position. After at most $d$ rounds both signs cannot
survive. Answer the surviving sign or zero if neither survives.
On $F$ a true candidate survives. Thus at fixed $X$ the entire tree
of queries for one filling uses at most $2^{d^2}$ different positions.
Its path at each $P\in F$ certifies the output relative to $F$.

To see that these lists suffice in (7), sort each list with null
padding. Each slot is a fixed decoder of the test column, with at
most $N+1$ possible answers. The template count of Loop 3 with $q'$
tests is at most $2^{64(1+C_d)ks}$ by the same unary encoding.
Use $s=\lfloor R_0/(256(1+C_d)k)\rfloor$. The cell argument in Loop 5
applies to the partition by **one decoded slot** with
$\ell\le N+1$, regardless of the number of test columns. Union over
the constant number of slots. For the union of lists in place of
$S(X)$ we therefore have $|S(X)|=O_d(Q)$ and
$W=O_d(Q N^{1/16})$. Repeat the greedy and priority proofs with
$a=4Qd^2$ and the actual query paths instead of shortened certificates.
These paths suffice by induction on the tree for alternative payloads
in $F$. This proves (3) for each fixed $d$ under the weaker hypothesis.
The smaller piece budget and any extra good-table requirements are
chosen for that fixed $d$ before applying the live restriction.

**Comparisons and hostile controls.**

* A payload-read-once mux at the top, using the programmed table
  at each address test, can be wrapped in two XORs with identical
  copies of a dense function. This creates $b=N$. Removing both
  copies leaves a mux with one active path at fixed address before
  clipping. Implement each mux with two guarded branches and OR.
  If a cut passes through a guard, constant holes can enable both
  branches. More conservatively, a connected piece with two holes
  can reach at most three payload leaves at once, as each extra live
  fork needs a hole in one of its disjoint guard tests. Thus (2)
  certifies the near-cubic rate with constant $d,R$ even for a dense
  nonlinear mask. A second example wraps each payload leaf $P_j$
  individually in $(P_j\oplus H_j)\oplus H_j$ with distinct dense
  $H_j$. Here the count of mask functions can be $N$ and average
  cost only $\Theta(N)$. Two copies do not meet the recomputation
  threshold of (3). Neither example is a cheap formula for the target.
* With $B=N k^\lambda$ and $d=k^\beta$ the log-power of $k$ in the
  product lower bound for $L/N^2$ after taking a square root is
  $(\lambda-\beta-3)/2$, versus $(\lambda-\beta-5)/2$ from (6)
  at the original cut size. In the LP for the weaker of two charges
  maximize $z$ subject to $z\le x,\ z\le\lambda-\beta-5+j-x$,
  $j=0,1,2$ for the basic, one-factor and two-factor estimates.
  Equal prices $1/2$ and equal charges certify the optima. For
  $d=O(1)$ and $\lambda=2$ the rate moves from $-3/2$ to $-1/2$.
  The cap $N^{2+1/8}$ is larger than $N^2$ times any fixed power
  of $k$. This compares rates under their respective cut hypotheses.
* A single helper set per coordinate, or even low mean list length,
  does not justify the priority calculation. For a finite control
  the replay uses the seven nonzero binary triples and a three-bit
  message whose coordinates are the seven inner products. Each
  coordinate has three disjoint repairs by pairs. Their before-events
  are correlated without conditioning on priority. The probe counts
  all orders and all choices of the missing coordinate.

## Loop 5 · Remove the label dictionary from the balanced moment

**Attack.** Simply use short names in the 52F union bound. Even a
constant payload projection has $2^m$ possible names. A code for
the actual answer must still pay $m$ bits. Instead fix just a partition
into cells as in Loop 3. No answer is included. Prove a bound uniform
over the best label **after** the table is known.

Fix a domain of even size $D$ and a family $\mathcal B$ of at least
$2^{D-R}$ balanced sign tables. The rows below are $r$ independent
uniform words on the domain under the reference measure. Let
$c(g)\in\{\pm1\}^r$ be completely arbitrary, and set
$$
 Z(X)=\mathbb E_{g\in\mathcal B}\prod_{i=1}^r(1+c_i(g)g(X_i)).
$$
This is the density of the mixture of conditional product laws.
A single table is drawn for the whole matrix. For integer $p\ge2$,
$J=2^p-p-1$, $A=Jr$, we claim
$$
          \mathbb E_X Z^p\le
          2\exp\left(A^2/(2D)+2RA/D\right).                    \tag{9}
$$

Use the two-table inequality of
[52F (4)](../seam_52f_true_lf_multiplier_and_non_subadditive_b2_formulas/SEAM_REPORT.md).
For independent $g,h$ in the family, fixed signs $v$, and $a\ge0$,
$$
  \mathbb E\exp\left((a/D)\sum_x v_xg(x)h(x)\right)
           \le \exp\left(a^2/(2D)+2Ra/D\right).
$$
To recall its derivation, expand each exponential as $\cosh(a/D)$
times $1+\rho v_xg(x)h(x)$, $\rho=\tanh(a/D)$. With
$\mu=|\mathcal B|/2^D$ the normalized product average is at most
$\mu^{2/(1+\rho)-2}$ by Cauchy–Schwarz and the two-point noise
inequality $\|T_{\sqrt\rho}f\|_2\le\|f\|_{1+\rho}$ proved there.
Use $\ln\cosh y\le y^2/2$ and $\rho\le a/D$.

Expand $Z^p$ with independent replicas $g_j$. Put
$V_I=D^{-1}\sum_x\prod_{j\in I}g_j(x)$. Conditional on the replicas
the row factors are nonnegative and equal
$$
       1+\sum_{|I|\ge2} V_I\prod_{j\in I} c_i(g_j),
$$
since each singleton vanishes by balance. Their product is bounded by
$\exp(r\sum_I|V_I|)$ and hence by the average of
$\exp(A|V_I|)$ over the $J$ subsets. For each term condition on all
but two of its tables and use $e^{|z|}\le e^z+e^{-z}$. Both choices
of sign are now fixed flips in the two-table inequality. This proves
(9). In particular we never condition on the chosen labels and then
assume the tables are still uniform. That maneuver would be invalid.

For a fixed template let $E_i$ be its disjoint cells, $\ell\le2^q$.
For each balanced $g$ define
$$
                K(g)=\sum_i\max_{z\in\{\pm1\}^r}\Pr_z(E_i).
$$
Here and below $\Pr_z$ uses the current table on the fixed domain.
If $A^2\le D$ and $RA\le D$, the right side of (9) is below 32.
For any family of the stated size choose the maximizing vector for
each cell and table. Hölder on each cell using its own $Z_i$ gives
$$
 \mathbb E_{\mathcal B} K(g)
    \le 32^{1/p}\sum_i\Pr(E_i)^{1-1/p}\le (32\ell)^{1/p}.
$$
Thus fewer than $2^{D-R}$ balanced tables exceed this threshold
for a fixed template. With $64ks\le R/2$ the chance over a uniform
balanced table of any failing template is at most
$(D+1)2^{-R/2}$. Templates with no observed rows have $K=1$.

The **row erasure** is exact. A piece touching $r$ rows has precisely
the same conditional behavior after renaming them by first occurrence
and restricting the label to those rows. Conditional on a full label,
unobserved rows integrate to one. The bound is simultaneous over all
placements of all $r$ rows in any number of positions. Consequently
for every such piece
$$
         \sum_j\max_z\Pr_z(E_j^{\rm literal})\le
         K_*=(32\cdot 2^q)^{1/p},                               \tag{10}
$$
where $z$ may now range over full labels and $E_j^{\rm literal}$
is the actual signed projection event. This follows by the injective
coding in Loop 3, even if the payload length and code depend on $g$.

**Two choices of parameters.** Take $D=N/2$.

1. For all $m$ at once put $p=\lfloor\sqrt{k/2}\rfloor$,
   $s=\lfloor\sqrt D/J\rfloor$, $R=\lfloor D/(Js)\rfloor$.
   Then $r\le s$, $A^2\le D$, $RA\le D$, and $64ks\le R/2$ for
   sufficiently large $k$ since $J/k\to\infty$. Thus
   $$
         \log(s/K_*)\ge k/2-\sqrt{2k}-O(1).                    \tag{11}
   $$
2. For $k\le m\le\sqrt D/J$ with $p=\lfloor\sqrt k\rfloor$
   and its own $J$, put $R=\lfloor D/(Jm)\rfloor$,
   $s=\lfloor R/(256k)\rfloor$. Use $r\le m$. Then
   $$
         \log(s/K_*)\ge k-\log m-2\sqrt k-\log k-O(1).          \tag{12}
   $$
   Above this range $k-\log m\le k/2+O(\sqrt k)$.

In both cases use $q\le\log s+4$ and $J=\Theta(2^p)$.
All failure probabilities sum to $o(1)$ since $R\ge\lfloor\sqrt D\rfloor$
and only the second option needs a finite union over $m$. For $m<k$
use (5) on this domain with $s=\lfloor D/(2048k^3)\rfloor$ and
$D$ replacing $N$ in its repeated-word proof. This incurs only
$O(\log k)$ loss. To handle a uniform unrestricted $g$, with high
probability both fibers contain $D/2$ points by the variance bound.
Choose $D/2$ uniformly from each. Conditional on the retained union,
the table there is uniform balanced by symmetry. Thus with high
probability some common domain works. All coding counted formulas on
the original $k$-bit inputs for each fixed domain.

## Loop 6 · Raw leaves, grouping and the surviving exponent wall

**Attack.** Restrict a long game to a few active rows and multiply its
raw leaf count by every choice of the remaining labels. A raw
rectangle can survive many such restrictions. Instead count small
pieces of a single tree on the original game.

More generally assign any common output name $\pi(z)$ to label
vectors $z\in\{0,1\}^m$. Require a raw disagreement or allow rejection
if the names agree. On nonempty transcript rectangles a raw leaf has
fixed orientation, so use the corresponding literal true on Alice's
side. A reject rectangle has one common name $j$, so use $P_j$.
Use OR for Alice and AND for Bob. Induction on rectangles gives a
formula at least $P_{\pi(g^m(X))}$ on Alice's side and at most the
analogous value on Bob's. At the root these agree on equal inputs.
This is the [TR26-348 Lemma 6.1](https://arxiv.org/html/2611.36230v1#S6)
reduction with the positive convention. Empty branches can be pruned.
Only raw leaves cost address leaves.

Take $M$ different names and one representative vector per name,
draw the name uniformly then draw $X$ conditionally on its vector.
A clipped piece hits the requested literal with probability at most
$K_*/M$ by (10), or $2/M$ by (5). For $M>K_*$ the whole tree must
have $T>s$. At fixed $X$, split payload copies by piece, keeping the
requested bit tied. Monotonicity in all copies sandwiches the result
between the two coherent settings of all other bits at zero and one.
Both give the requested bit. Take a deepest piece whose possible
output sets for the two bit values are disjoint. Each child has a
common feasible value. They can be filled simultaneously because
the subtrees are independent given the bit. The clipped piece is a
signed projection. This is the 52F Loop 4 argument and requires no
shape restriction. The cut bound gives
$$
                      T\ge M s/(48K_*).                         \tag{13}
$$
For $M=2^m$, $m\ge k$, (11) and (12) give (1). For $2\le m<k$ use
(5). At $m=1$, all raw inputs on opposite fibers must be separated.
Fix the two payload bits to realize $g$ itself. Counting signed
binary trees on $k$ variables with $s$ leaves gives at most
$2^{O(s\log k)}$ functions after constant simplification, so with
high probability $T=\Omega(N/\log k)$. This additional event is
on the original uniform table. Log leaf count lower-bounds depth.

**Outer size beyond arity.** Let $z$ have $t$ banks of $m$ bits,
$\pi_i(z)=\bigwedge_{a=1}^t z_{a,i}$ and $f(P,z)=P_{\pi(z)}$.
A mux tree costs $O(t2^m)$ leaves. For each bank, set all other
banks to ones. The endpoint range argument forces at least $2^m/4$
occurrences in the bank even with arbitrary payload computation.
Hence $L(f)=\Theta(t2^m)$, over either basis, versus arity
$2^m+tm$. Now give the two parties $tm$ rows and require a raw
difference unless $\pi(g^{tm})$ agrees. For each bank set all
outside rows on both sides to a common word with $g=1$. Surviving
raw leaves must report that bank. Summing disjoint charges yields
$$
 T\ge \Omega(L(f))\,2^{\max(k-\log m,k/2)-O(\sqrt k)} .
$$
For the ordinary universal game on $tm$ rows (1) itself is stronger.
The point here is the coarser rejection rule. The same bank argument
works for mixed selector formulas with positive payload copies and
arbitrary binary computation elsewhere. For $m=1$ in this last
formulation set the payload to realize $g$. This is a genuine
outer-size factor for the specified family. It does not convert
an ordinary signed KW protocol for an arbitrary scalar outer into a
positive-payload formula.

**Rate audit.** Write $m=2^{\alpha k}$, $u$ for the deficiency
exponent, $v$ for piece size, $z$ for surplus, dropping
subexponential terms. With named labels the 52F constraints were
$z\le v,\ v+\alpha\le u,\ u\le1-\alpha$. A hypothetical square-root
deficiency would replace the last bound by $1-\alpha/2$, giving
$1-3\alpha/2$, positive through $\alpha<2/3$. Loop 1 invalidates
that shortcut. With unnamed labels use $v\le u$ instead. For
$\alpha<1/2$ the small-row choice gives $1-\alpha$ by adding the
three rows with unit prices. With $r\le s$ the rows become
$z\le v,\ v\le u,\ u+v\le1$, with prices $(1,1/2,1/2)$ giving
$1/2$. Equality throughout attains each optimum. The additional
second-moment condition $2\log_N r\le1+o(1)$ is satisfied in the
stated regimes. This ceiling applies to the estimate. It gives no protocol
upper bound.

## Round 54 and reproduction

On the formula side extend the fiber-only certificate result to
growing $d$ without the $2^{O(d)}$ cost of covering all patterns or
the $2^{d^2}$ query tree. Also try to replace $B=\omega(Nkd)$ by
$B=\Theta(N)$ for dense masks with few copies.
A more general test must also handle query-dependent masks such as
(4) without booking the same leaf repeatedly. On the game side the
next target is a gain above $k/2$ for arbitrarily long inputs. Exploit
how often each observed row is read, since (9) prices a single
observed bit as a whole observed row.

Discovery used all three requested `gauge` hunts, `recall`, the 50F
`join`, an XOR marginal control with `margins`, binary ranks with
`echelon` and exact `peak` certificates. The replay uses only integers
and fractions. Finite checks exercise identities and failure modes.
The asymptotic claims rely on the arguments above.

The probe keeps the list of fault injections separate from the
fault-to-check oracle. The baseline must visit every fixed check ID
exactly once. A mutant must trip its assigned predicate. A different
failure, a duplicate or an omission fails the replay.

```text
taskset -c 6 python3 probe_seam53f.py
taskset -c 6 python3 -O probe_seam53f.py

budgets (72, [3, 2, 2, 0], '15/4') rejected 6
affine (35, 203, 1736, '15/16') rejected 8
certificates (12, 384, 192, 96) rejected 7
repairs (['1', '1/8', '1/27'], [0, 0, 0, 1008, 4032, 0, 0, 0], (15, 16)) rejected 15
adaptive ('4/3', ['2', '44/9'], 3024, 1008) rejected 8
game ([282, 322], 84, 256, 256) rejected 10
unique checks 54 named mutant rejections 54
```

Both modes exited zero with empty stderr and byte-identical 360-byte
stdout. SHA-256
`12839fda3431c80b3d7f07241af8ea642936e9f8ab83c113e1c1b9465194f1ca`.
