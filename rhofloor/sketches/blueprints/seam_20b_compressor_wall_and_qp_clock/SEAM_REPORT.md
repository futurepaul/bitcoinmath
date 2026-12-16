# Seam 20B · How much parity does compression need?

## Verdict and dependencies

**Escalate for proof review.** The joined 18A language already belongs to
$\oplus\mathrm P\cap\mathrm{QP}$. More substantially, §5 gives a different
proof with a quantitative clock. Write $w=\lceil\log_2 n\rceil$ and fix a
compressor block in the ports case. Suppose the block divides the number
of positions by $\kappa=2^k$ and saves a rational $\nu>0$ bits in log
square-root energy with $2^{2\nu}<\kappa$, up to the additive
rounding term of (9) below. The printed
block allows $\nu=1$. For a fixed rational $\lambda>0$, put $p=k/\nu$.

| Processor on $n$ bits | Sufficient per-job budget, up to a constant | Eventual ports volume for every $1\le t\le n^A$ |
|---|---:|---:|
| Ordinary independent jobs of [18A §2.1](/home/futurepaul/dev/bitcoinmath-wt-seam18a/rhofloor/sketches/blueprints/seam_18a_ports_clockgap_and_matrices/SEAM_REPORT.md#L97) | $w^{\lambda(p+2)}\log(2w)$ | $\Omega_A(tn w^\lambda)$ |
| Tree of local checks, budget per node | $w^{\lambda p}\log(2w)$ | $\Omega_A(tn w^\lambda)$ |

In both rows deterministic time is $n^{O(1)}2^{O(\text{budget})}$
and the language is in $\oplus\mathrm P$. Any fixed larger rational power
of $w$ absorbs constants and the last logarithm. Joining the Fourier graph
gives the same charged and trivalent bounds **without a ports assumption**
for $0<\lambda\le1/2$. There is one language for all fixed $A$.
In particular take $\lambda=1/2$. For a **polynomial** clock the second
row works for every fixed $\lambda<1/p$ with $\lambda\le1/2$.
§5.6 reaches $(w/\log(2w))^{1/p}$ overhead in P with a deterministic
universal checker and a Fourier mode, with no parity mode in the language.
This last smaller-power result overlaps the polynomial-time many-list
route in [17D §3](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md#L151). I do not compare its unknown
constant with theirs.

**Mutate.** The best universal six-party squared-metric constant with
the printed demand masses and group totals is $1+\sqrt{13}/4$, below
$31/16$. A rational retuning excludes the broad witness of 18A on
equal-width wires. Pairwise independent marks reduce the packing factor
from $d2^{2d+1}$ to $4d^2$. There is an exact small-cost test for
realizability by selectors of **one** conversion. The sharper gain is
a proved energy guarantee. The optimized local exponent is still a
ceiling for a specified ledger. Attainability of that ratio remains open.

**Kill.** Selector feasibility alone neither validates nor invalidates
the old candidate in unspecified base tables. There are actual
nonvanishing balanced terms forced by rank, and a separate multi-level
rank obstruction for symbolic kernels after exact pruning. Neither
supplies 18A's precise exponent against arbitrary white-box solvers.
With the additional Euclidean price theorem, §4.2a forces more than
97% retention in a nonzero term for **every** demand ratio of a tight
retuned conversion before regrouping, including the equal-wire case.
A polynomial ceiling on $r_*$ as a function of $G$ would by itself
still *allow* $r_*=\sqrt{\log n}$ at $G=\Theta(\log n)$ if its exponent
were large enough. Conversely an enormous ratio alone would not pay
for long job strings or solve parity. No superpolynomial circuit lower
bound, NP membership for the QP evaluator, or separation of P and NP is claimed.

### Scope

The conclusions use the November papers at OpenAI/math revision
`d8a83e95f2784780115951f4e26343f0de305676`. I use the [wire conversion and block proof](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L32-L144),
[packing](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor-appendix.tex#L9-L106),
[clock construction](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/gap.tex#L13-L92),
[batch argument](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/batch.tex#L1-L90) and
[uniform destinations](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/list.tex#L55-L126).
§5 also uses the **original** ports batch hardness with some
$\delta_0,\xi_0>0$ and the elementary sort lifting argument in
[exact descent](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/exact.tex#L32-L101). It changes the implementation
of descent. The original statement about tagged calls alone does not
give §5. No rectangular multiplication result, lower bound on $\omega$,
or algorithm for deciding ports is needed. See also
[17D §§4–5](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md#L226) and [18A §§4.1–4.5](/home/futurepaul/dev/bitcoinmath-wt-seam18a/rhofloor/sketches/blueprints/seam_18a_ports_clockgap_and_matrices/SEAM_REPORT.md#L241).
These are paper proofs with finite checks. I take the cited upstream
results as inputs.

All logs are binary. An exact trivalent network over $\mathbb F_2$ sums
internal bit assignments of products of local entries. Volume charges
vertices and wires, including named exterior bits. A batch is the product
of independent predicate values, allowing arbitrary sharing. A charged
binary Boolean circuit of size $S$ gives volume $O(S+tn)$ by truth
relations, copy trees, acceptance pins and unary factors for ignored
bits. Unique evaluation proves the identity on every input. Thus a
superlinear volume bound implies the charged bound even if only the
conjunction is requested. No corresponding implication for free affine
gates is used.

## 1. The parity question

Let $V$ be 18A with any polynomially computable cap $G\le n$,
including $G=\lfloor\sqrt{w^K}\rfloor$ for a fixed positive integer $K$.
Use constant-one, deterministic program, and job-list modes, fixed length
fields, a bounded program area, and reject malformed records. A valid
job runs a fresh copy of the same binary-branching program with at most
$G$ guessed bits and $n^{20}$ steps. If job $i$ has $a_i$ successes,
one polynomial-time machine simulates the jobs **in order**, continuing
on success and rejecting on failure. It has exactly $\prod_i a_i$
successes, including one on the empty list. There are at most $n$ jobs.
Even $nG$ guess bits are polynomial. Short paths use zero unused suffixes
if fixed tapes are required. The deterministic modes have zero or one
success. A Fourier graph check is deterministic polynomial time, so the
joined $F$ has the same parity upper bound. No spectral choice occurs in it.

The deterministic algorithm enumerates $2^G$ possible tapes per job
and multiplies the resulting parity bits. Guessing **one address** costs
$G$ bits. A deterministic enumeration examines up to $2^G$ addresses.
There is no simulation here of an arbitrary QP-time computation by parity.
At $K=2$ the enumeration is polynomial, since $2^w<2n$ for $n>1$.
The failed implication is hardness at that cap using the 18A proof.

A single job with a variable program can count paths of any polynomial-time
verifier on an $n$-dependent input hardwired into that program subject to
the format, time and guess bounds. For a precise class calibration, let
$\mathcal B_{\rm polylog}$ consist of parity languages of polynomial-time
machines using at most $(\log(m+2))^{O(1)}$ guesses on length $m$.
For a **fixed** cap $\Theta(\log^q n)$, $q>0$, every verifier with
$O(\log^q(m+2))$ guesses reduces by polynomial padding to one job of $V$.
Unroll the loading of the input in the code and use a constant job.
Increase the polynomial padding degree to absorb the leading constant
and time. Conversely the job-list predicate is a polynomial-time
nonadaptive conjunction of such single-job answers. This does not put
the whole list in the single-tape subclass. The same reductions apply
to the joined language by pinning the mode. With $n=m^{O(1)}$,
$(\log n)^q=o(m^\epsilon)$ for every $\epsilon>0$, so the general
polynomial-guess padding proof of completeness no longer applies.
Completeness is not disproved. Two accepting paths kill replacement
by existence. For $G=\omega(\log n)$ the table argument of
[18A §4.5](/home/futurepaul/dev/bitcoinmath-wt-seam18a/rhofloor/sketches/blueprints/seam_18a_ports_clockgap_and_matrices/SEAM_REPORT.md#L313) still excludes a black-box polynomial
decision with an NP oracle on an arbitrary $2^G$-cell table. It does not
exclude a white-box algorithm or prove a separation from any class here.

## 2. Exact elimination of the 18A schedule inequalities

Here “exact” refers to a specified sufficient system. The publications
give upper bounds with unspecified constants. No numeric minimum
deterministic time of the language can be
inferred from them.

### 2.1 Symmetric clocks

Use $N=w^K$, $B=2^{\lfloor a\log N\rfloor}$, $\ell=\lceil z\log N\rceil$,
$C\ge2$, $c=\log C$, $G=\lfloor N^\gamma\rfloor$.
Let $p_W,p_E,p_D,p_G,p_T$ be fixed nonnegative exponents on the word
size as in [18A (5)](/home/futurepaul/dev/bitcoinmath-wt-seam18a/rhofloor/sketches/blueprints/seam_18a_ports_clockgap_and_matrices/SEAM_REPORT.md#L241), enlarged as needed before tuning.
Let $T_\pm=RnN^{\pm b}$ with integer rounding.
The public ratio is $\Theta(N^{2b})$. Use $R=t2^{\lceil N^\rho\rceil}$.
The strict system, including the conservative source record target, is
\[
\begin{gathered}
 0<\sigma<\rho<b,\quad 0<b<1/20,\quad 0<\gamma\le1/2,\quad
 a,z,\delta>0,\quad K\sigma>1,\quad K\rho>1,\quad K\delta>1/2,\\
 p_W\rho<b,\qquad \delta+p_E\rho<b,\\
 2b+p_D\rho<\min(a-cz,z,1+b),\\
 a+2cz+p_G\rho<\min(\gamma,1/4),\qquad
 2a+5cz+p_T\rho<2 . \tag{1}
\end{gathered}
\]
The $1+b$ comparison is the *original-scale* cost of the $R$ term.
After rescaling it is $N^{2b+p_D\rho}<nN^b$ eventually, automatic
for fixed exponents. Likewise $n^{20}$ private steps easily allow
any fixed polylogarithmic private work. Keeping both comparisons
is conservative. The $1/4$ target bounds records. Enumeration uses
its own cap and the processor itself needs only $o(G)$ there.
The sample choices $cz<a/4$, $4b<\min(a/2,z)$ and $\delta<b/2$
are stronger sufficient choices, treated separately below.

For a fixed $K$, write $X_x=Kx$ for each exponent $x$.
Let
\[
 H=\max(1,p_W,p_E+1/2),\quad D=2H+p_D,\quad
 J=(1+3c)D+p_G,\qquad I=(2+7c)D+p_T .
\]
The infima of $X_\rho,X_\delta,X_b,X_z,X_a$ are jointly
$1,1/2,H,D,(1+c)D$. Indeed $X_z>2X_b+p_D X_\rho$,
$X_a>2X_b+p_D X_\rho+cX_z$. Choose the variables in this order
with arbitrarily small strict slack and $1<X_\sigma<X_\rho$.
All other left sides increase with those variables, except the
$1+b$ comparison which reduces to $X_b+p_D X_\rho<K$.
Consequently (1) is feasible **iff**
\[
 K>\max(20H,H+p_D,4J,I/2),\qquad K\gamma>J,\qquad 0<\gamma\le1/2 .
 \tag{2}
\]
For $\gamma=1/2$ the least permitted integer $K$ is the floor of
the displayed maximum plus one. Drop precisely the corresponding
thresholds when dropping auxiliary conditions. For freely chosen
$\gamma,K$ the open infimum of $K\gamma$ is $J$. Equivalently
\[
 \inf\frac{\gamma}{\min(\sigma,\rho,2\delta)}=J .
\]
For the latter, normalize by the denominator and repeat the lower-bound
calculation, then shrink all exponents together to satisfy nonhomogeneous
upper bounds. Rational approximations preserve all strict inequalities.

With the sample choices included, replace $H$ by
$H'=\max(1,p_W,p_E+1)$, put $D'=2H'+p_D$,
$Z=\max(D',4H')$ and $A_0=\max(D'+cZ,4cZ,8H')$.
Use $A_0+2cZ+p_G$ in place of $J$ and $2A_0+5cZ+p_T$
in place of $I$, with $H'$ throughout. An additional bound $a\le1/20$
requires $K>20A_0$ because the infimum is open. If also imposing
$a\le\gamma/2$, use $K\gamma>\max(J_{\rm sample},2A_0)$.
If $a$ is fixed exactly at $1/20$, use $K/20$ in the two upper-cost
tests for $X_a$ and require $K/20>A_0$. These variants explain why
a sample choice is not the optimum of (1).

### 2.2 Which inequality excludes a polynomial clock?

Even deleting the word costs and $\rho<b$, the symmetric system
requires $2b>2\delta$ and
$\gamma>(1+3c)2b$. Thus $K\gamma>1+3c\ge4$.
Keeping $\rho<b$ makes $J\ge2(1+3c)$.
For $t=1$, omit $\sigma$ and keep the same infimum.
Even if one replaces $R$ by $tn^3$, enough to store
$O(tnN^\delta)$ words, the physical word size is at least $\log n$.
For any fixed polynomial batch it is now $\Theta_A(w)$.
This allows the endpoint $X_\rho=1$ as a word **cost** without
any strict batch condition. It cannot reduce that cost below one.
A smaller $K\rho$ in the original exponential choice would also fail
to store the advice. At $K=2$ the record and gain inequalities already
conflict before those issues arise.

With asymmetric clocks $RnN^{-v},RnN^u$ the rescaled proof charges
$X_v>p_W X_\rho$, $X_u>X_\delta+p_E X_\rho$ and
$X_z,X_a-cX_z>X_u+X_v+p_D X_\rho$.
The $R$ term and private polylog time are automatic. Dropping sample
order conventions and using word cost one gives
\[
 J_{\rm asym}=(1+3c)(p_W+p_E+p_D+1/2)+p_G .
\]
It is again an open infimum by the same substitution. If retaining
$\rho<v,u$, replace $p_W,p_E+1/2$ by their maxima with one.
Even the optimistic word-free value is at least two.
Separately, for the **literal** history and guesses, 18A (8) requires
$2b\le\gamma\beta/(11+\beta)$ where $\beta=\tfrac12\log(32/31)$,
so $K\gamma>(11+\beta)/\beta$ in the symmetric target.
This is only a necessary condition.
The bitonic lower bound in [18A §4.4](/home/futurepaul/dev/bitcoinmath-wt-seam18a/rhofloor/sketches/blueprints/seam_18a_ports_clockgap_and_matrices/SEAM_REPORT.md#L311)
is independent of the balanced-history issue for the full-guess code.

### 2.3 A real saving even inside the RAM proof

Unfolded descriptor lists cost **$O(P_0)$ records in aggregate**.
At each substep the preimages of the new positions form a partition,
with a fixed number of local map and interval records per position.
Each such record travels to one final tree. References across a
conversion carry fixed-size metadata for a given motif, never another
copy of the neighboring subtree. At block $i$ there are $P_0/\kappa^i$
positions and a fixed number of substeps. Sum the geometric series.
Implement by a depth-first listing with per-job local identifiers and
field intervals, as in the [descriptor procedure](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L553-L665).
The cost per record remains polynomial in the word length. This
removes $C^\ell$ from the first term of the public dump.

For the specific packing, every new position has **exactly** its
packing factor many preimages. Half are thick. The thin sources
are permuted by tag in layout one, and in layout two each of $d$
incoming slots delivers $K_{\rm pack}/(2d)$ of them. Refresh has one.
At block $i$ a final tree therefore has $\kappa^{\ell-i}$ ancestors
counting sites at that level. Every immediate record has
$O(C^i(B+1)\operatorname{poly}(w_0))$ bits including hidden fields,
by the per-level field bound with fixed within-block constants.
Increase $C$ to at least $\kappa$ if needed. Summation gives
$O((1+\ell) C^\ell B\operatorname{poly}(w_0))$ per job,
including moved bucket guesses. Use slack for $1+\ell$.
This changes the rescaled loss factor $1+3c$ to **$1+c$**
with the appropriate fixed word exponents, since now $a,z$ both
need only exceed the public gap plus descriptor losses and the
record test uses $a+cz$. A private polynomial in that larger local
record still fits. This improvement does not require pruning.

## 3. Sharp six-party energy and a smaller packing

### 3.1 The metric optimum

Use the [same parties and layouts](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L146-L165).
Write $XY$ for distance. Fix $r=1/3$, $m=1+r$. The groups are
$AC,AM,CM,DN$ and $BC,BN,CN,DM$. For $0<u<1$ let
\[
 l=\frac{2}{3-u^2},\quad
 (a_1,a_2,a_3,a_4)=(l(1-u),lu,1-lu(1-u),1),\qquad
 H(u)=\frac{2+l(1-u+u^2)}m .
\]
Give the respective group members coefficients $a_i$ and masses
$q_i=a_i/H(u)$, so that each group has mass $m$. For every
$\mathrm{CAT}(0)$ configuration,
\[
 r AB^2+CD^2\le H(u)\sum_e q_e d_e^2. \tag{3}
\]
Indeed take $U=[C,M]_u,V=[C,N]_u$. Strong convexity of squared
distance gives $a_1 AC^2+a_2 AM^2\ge l AU^2+lu(1-u)CM^2$,
and the reflected inequality. The four remaining squares
$CM^2+CN^2+DM^2+DN^2$ dominate $CD^2+MN^2$ by taking the midpoint
of $MN$. Finally $AB\le AU+BV+uMN$, and
$2/l+u^2=3$. Weighted Cauchy proves (3).

The minimum has $u=4-\sqrt{13}$ by differentiation (the sign is
that of $-3+8u-u^2$), giving
\[
 H_* =1+\sqrt{13}/4. \tag{4}
\]
No choice of masses with these group totals can do better, even on
the line. To see this, first use a plane with
$M=(-s,0),N=(s,0),C=(0,h),D=(0,-h)$, $s^2+h^2=1$, $s,h>0$.
Put $A=(-s/2-\sqrt3 h/2,h/2+\sqrt3s/2)$ and reflect it to $B$.
All eight supply lengths are one. The demand energy is
$(s+\sqrt3 h)^2/3+4h^2$, whose maximum is the largest eigenvalue
of the matrix with diagonal $1/3,5$ and off-diagonal $1/\sqrt3$,
namely $(8+2\sqrt{13})/3$. A positive unit eigenvector attains it.
Divide by $2m$. Any inequality valid on the line applies to both
coordinates and sums to the plane inequality, proving the assertion.
The nontrivial segment from a rank cut and the spectral geodesic
extension already suffice for the line test by rescaling. This does
not assume a plane is spectral in the ports case. See the
[geodesic extension and price conventions](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/prices.tex#L20-L59)
and [space extension](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/prices.tex#L116-L143).

A rational choice is $u=2/5$, $H=135/71$ and
$(q_i)=(30,20,59,71)/135$. Use a fresh conversion with
$H<H'<31/16$, then small regularization loss. This actually excludes
18A's old broad two-group payload at leading order for $x=y/3$,
$y\to\infty$. Any widths of total at least
$\sqrt{31/32}(x+y)-O(1)$ **in each group** cost at least
$(31/16)(x+y)^2/m-O(x+y)=(31/16)(x^2/r+y^2)-O(x+y)$
by Cauchy. Even the selectors are covered by the new upper bound.
Equal old widths divisible by three give exactly these demand ratios
in the first shrink. This is a change of the finite templates and
admission ball. Tightening an old test alone could discard necessary
terms. As in the upstream conversion the templates
exist, with no useful numerical bound on their size.

### 3.2 Lane bits

The [slot proof](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor-appendix.tex#L25-L106) uses only
pairwise independence of marks conditional on the slot, tag and
remaining lane. For the $2d+1$ greedy colors choose distinct nonzero
vectors $v_j$ of dimension $f=\lceil\log(2d+2)\rceil$ over
$\mathbb F_2$. A position of color $j$ is thick when $v_j\cdot U=0$.
For every arc the two forms are independent, even with the displacement
added to the second argument. Thus all four pairs occur equally often
for every fixed outgoing-slot coordinate and all other fixed coordinates.
Replace the old $2d+1$-bit field by this $f$-bit field. For dyadic
$d\ge4$ the new factor is
\[
                 K_d=d\,2^f=4d^2,\qquad Q_d=3K_d/4. \tag{5}
\]
The thick bundle count is $K_d/4$. The thin sources assigned to a
bundle contribute $K_d/2$ outgoing and $K_d/4$ additional incoming
incidences. Destination counts for the thin-thin direction are uniform
over slot labels by exactly the same independence at the other end.
Tags, forbidden offsets, sorting of relative identifiers, and the
two possible destinations are unchanged. Thus the three roles remain
distinct with $dQ_d$ occurrences per new site. In particular this is
a replacement in the iterated construction with the same normalized
masses and exact counts for every slot.

For the restricted design using one independent slot field and
pairwise independent fair color marks on a common seed, the constant
and $2d+1$ centered sign functions are nonzero orthogonal vectors on
the seed space. It needs at least $2d+2$ atoms. A binary seed therefore
requires at least $f$ bits. This proves optimality **in that design**.
It does not preclude correlated slot labels, special base graphs, or
other placement rules.

### 3.3 Precisely which exponent improves?

Within the two-group quadratic proof the best leading per-shrink
saving in log square-root energy is the supremum
\[
 \beta_*=\tfrac12\log(2/H_*).
\]
There is free strict slack in the conversion radius, splitting and
rounding thresholds, so any smaller positive saving is available before
refresh. The old value was $\beta_0=\tfrac12\log(32/31)$.
Conversely the literal ball adversary works with
$\mu_*=\sqrt{H_*/2}$ using the new masses, by the same Cauchy check
as [18A (7)](/home/futurepaul/dev/bitcoinmath-wt-seam18a/rhofloor/sketches/blueprints/seam_18a_ports_clockgap_and_matrices/SEAM_REPORT.md#L257). The nonzero-demand radius is strictly
larger than $\sqrt{H_*}$ times the demand norm. Round down
$\mu_*(x+y)q_e/m$ on each edge. Each group retains at least
$\mu_*(x+y)-4$, independently of the common layout.
Over $L$ shrinks the lost constants sum after rescaling to $O(P_0)$,
since $K_d\mu_*>1$. Refresh preserves at least the external width.

With $P_0=O(T_-)$, $W_0=\Omega(U)$, literal full guessing,
and a fixed degree sequence, the resulting ceiling on $U/T_-$ is
\[
 O\!\left(\min\{2^{L\beta_*},G\,2^{-\sum_i\log K_{d_i}}\}\right).
 \tag{6}
\]
For fixed repeated blocks put $\bar k=L^{-1}\sum_i\log K_{d_i}$.
Balancing gives exponent $\beta_*/(\bar k+\beta_*)$.
In the *single-layer relaxation* with $d\ge4$ and (5), the exact
supremum of this objective is $\beta_* /(6+\beta_*)$, about $0.00604$
versus about $0.00208$ before. This is a strict improvement in the
relaxed objective and in both local estimates. It is **not** a proof
that the clock reaches the old ceiling. Successive degrees grow,
the port order may be enormous, and the
[refresh estimate](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L447-L529) costs a factor
$\sqrt{C_*}$ once per block. For $s_0$ shrinks at leading energy
ratio $\theta<1$ one can use
$\nu\le(s_0\log(1/\theta)-\log C_*)/2$ if positive, with
$k=\sum_i\log K_{d_i}$. Keeping a working degree sequence and
regularization loss, one can reduce $k$ by (5) and increase $\nu$
by choosing a smaller $\theta$ when there is slack. More precisely
one can first fix the new loss and choose the degrees sufficiently
large for **both** schemes. There is no known global optimum over all
motifs in this computation.

## 4. What survives exact pruning?

### 4.1 Selector consistency is cheap locally

For one fixed demand grid cell the finite base terms have payloads
$v_j$ and augmented columns $g_j=(1,v_j)$. The question posed by the
[selector construction](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L83-L143) is exactly
whether $(u,v)=\sum m_jg_j$ for nonnegative integers $m_j$.
Here $u$ counts base copies. A word of selectors exists iff such
multiplicities exist. For a partially prescribed common prefix,
subtract its count and total after checking equality of the copies.

This fixed-dimensional test costs $\operatorname{poly}(\log(M+2))$
on widths of order $M$. Here is an elementary implementation.
For each dependent subset of columns fix a nonzero integer relation
$h$, having both signs by the first coordinate. Given any nonnegative
solution on this subset, subtract the largest integral nonnegative
multiple of $h$ preserving nonnegativity. Some $j$ with $h_j>0$
now has multiplicity $<h_j$. Enumerate the finitely many possible
$j$ and these bounded residual values, then recurse without $j$.
At independent columns use exact rational elimination, testing all
equations, integrality and signs. Base data and recursion depth are
constant. A canonical yes/no test, without branching publicly over
witnesses, preserves parity. The old map still sums over actual selectors.

A selector word is not a certificate of nonzero after contracting maps.
In later steps an old selector wire has become a pair of half-indices
linked by another **sum of images**. Enforcing its original equality
inside every expanded term is generally invalid. Even over $\mathbb F_2$,
$I=(I+E_{12})+E_{12}$ decomposes a wire with off-diagonal support
in both terms. Testing the final *maps* is valid. Pruning one summand
because it disagrees with the unexpanded wire on some arguments can
remove necessary cancellation. Nor does the finite test tell us the
actual support of base maps whose existence was proved by compactness.
Testing and eliminating the full dense tensor of a width-$M$ wire by
ordinary explicit Gaussian elimination faces $2^M$ rows. An edge can
have full rank despite being specified by a single equality. This
does not rule out structured algorithms.

### 4.2 A forced nonzero balanced term, without a spectral assumption

Write any exact conversion of the **open** demands of widths $x,y$
as a sum of $J$ terms, each admitting either of the two original
regroupings. Include any scalar weights in the terms. Flatten the
target at $D$ against the other three parties. Its rank is $2^y$.
By subadditivity some nonzero term has rank at least $2^y/J$.
After every permitted regrouping $D$ is still separate from $A,B,C$.
Thus **that same term** needs at least $y-\log J$ total surviving
bits in **both** layouts. Local auxiliary parties at $D$ have no
other exterior indices. This holds for the full mapped tensor, so
any exact refactorization at the same sites has to pay it. For the
$AB$ demand pin both $CD$ indices to zero. Rank between $A$ and
$B$ similarly forces $x-\log J$ bits in both layouts in some term.
Taking the larger demand proves
\[
       \max_{\rm nonzero\ terms}\min_{\rm layouts} W_{\rm kept}
          \ \ge\ \max(x,y)-\log J . \tag{7}
\]
This also holds if each term is represented in only its selected
layout, reading the conclusion for those selected representations.
For a sum of independent motifs with tagged exterior legs before
merging across motifs, pin the smaller demand of each and take the
product cut. Each retained demand has separated ends, so the
corresponding bound is the sum of the maxima minus the log term count.

In particular for $x=m', y=100m'$ with polynomially many terms the
retained fraction is at least $100/101-o(1)>\sqrt{31/32}$.
For the printed conversion the term has an actual nonzero entry,
hence an assignment of incident strings and a **realizing selector
sequence**, since otherwise every summand of that entry would vanish.
This is an existence proof for every sufficiently large width,
independent of which valid finite templates were chosen. Exact
elimination to independent nonzero terms does not help, provided
the surviving representations have the stated sites and term count.
The argument even applies to a sum after regrouping when the cut
is respected. It does not require the selected *payload vector*
to equal 18A's vector.

This is a wide **two-layout** example. It is not an equal-energy
adversary for every layer. For $x=y/3$ equation (7) forces only
$3/4-o(1)$, and under iteration a single old position can carry
several different roles. Multiplying (7) on successive layers would
lose the common cut and the nonzero-extension requirement.

### 4.2a Near saturation forces both supply groups to be wide

Here is a stronger selector-realizing obstruction for the rational
retuning of §3.1. For this argument alone import
[Euclidean prices over every field and the ordinary sum inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L39-L78)
and [the finite-flat theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L119-L176).
It does not require using any matrix multiplication lower bound.

Let $u=2/5$, $H=135/71$, $S=3x^2+y^2$, and suppose an exact sum
of $J$ terms on the open demands is realized by the original supply
graph with widths $v$ in each term, including selector fields, and
\[
          \sum v_e^2/q_e\le(H+\epsilon)S+O(1),\qquad
          \log J=o(x+y).
\]
Such sums exist by conversion for every fixed $\epsilon>0$.
Set $X=3x,Y=y$. In the plane put
\[
 C=(0,0),\quad D=(Y,0),\quad
 M,N=(Y/2,\ \pm uX/6),\quad A,B=(uY/2,\ \pm X/2),
\]
using the upper signs for $M,A$. The four supply lengths in either
group are
\[
 d_i=\tfrac12\sqrt{b_iX^2+c_iY^2},\qquad
 b=(1,(1-u/3)^2,(u/3)^2,(u/3)^2),\quad
 c=(u^2,(1-u)^2,1,1).
\]
Direct substitution gives $2\sum a_i d_i^2=S$. Equivalently all
inequalities in (3) are tight. Coincident sites may be grouped.
The output wire price is $xX+yY=S$. Price of a sum is bounded by
the largest summand price plus the cost of sharing its label. A
spanning tree on these six sites bounds the latter by
$O((x+y)\log J)$. Thus a **nonzero** term has
$\sum_e v_e d_e\ge S-O((x+y)\log J)$ by monotonicity under its
local maps. Complete the square about $v_e^*=Hq_ed_e=a_i d_i$.
Since $\sum q_ed_e^2=S/H$,
\[
     \sum_e (v_e-v_e^*)^2/q_e
        \le \epsilon S+O(1+(x+y)\log J).
\]
Each group in this same term consequently has width at least
\[
       L(x,y)-(2\sqrt\epsilon+o(1))(x+y),
       \qquad L(x,y)=\sum_{i=1}^4 a_i d_i ,
\]
using $m=4/3$ and $S\le3(x+y)^2$.
For $x=y/3$ the ratio $L/(x+y)$ is about $0.97470055$.
Uniformly $L\ge0.9725(x+y)$. Indeed $L$ is convex homogeneous,
so use its tangent at $(x,y)=(2/5,1)$. The coefficients are
$\sum a_i 9b_i(2/5)/(4d_i)$ and $\sum a_i c_i/(4d_i)$ there.
Substituting upper bounds $(63246,60034,50636,50636)/10^5$
for those $d_i$ gives both coefficients greater than $0.9725$
by rational arithmetic. Thus even $\epsilon=10^{-8}$ forces
more than $0.972(x+y)$ for all sufficiently large demands.

For the selector construction the number of outer terms is polynomial
and every nonzero term has a realizing selector. Minimal spanning
subsets keeping an exact expansion inherit the same obstruction,
as do replacements still satisfying the supply and energy contract.
This is an obstruction on **actual supply widths before regrouping**.
The price used six separate parties. A refactorization after collapsing
parties may erase those distances. Nor is the high-price term proved
to survive an arbitrary later contraction. Equation (8) below uses
a weaker cut to avoid exactly those problems.

### 4.3 One cut that really does survive all layers

Here is a different semantic obstruction. Use a base of two vertices
with $d_0$ parallel arcs each way, zero displacements and $P_0/2$
lanes. Put width $b$ on all arcs, total $W_0=P_0d_0 b$.
Keep every original half-index as a symbolic variable. The target
is the product of all wire equalities. In the initial lane reserve
the fields consumed at **each** prescribed substep. Select all lanes
whose mark fields at every shrink are all ones for the old marking
or all zeros for (5). Leave slot, tag, refresh and unused fields free.
Let $a_i$ be the number of mark bits at shrink $i$, $a_*=\sum_i a_i$.

Each selected position stays thick under **every** layout history.
Inductively its packed base is its old base with a tag appended, and
its remaining lane is the untouched suffix. Refresh appends its
port number without moving the old factor. Therefore the original
two bases still distinguish the selected terminals, even when the
greedy colors and displacements used elsewhere change. Every selected
arc has both ends selected since the original displacements vanish.
Pin both ends of all other arcs to zero. The flattening by original
base is the identity of rank $2^{W_0 2^{-a_*}}$ up to permutations.

Suppose the symbolic kernel has $J$ histories, each with at most $Z$
remaining shared bits and local functions of the old half-indices
sent to each final position. For a fixed history and assignment of
these bits its rank on this cut is at most one. Arbitrary local
symbolic summation is free in this argument. Consequently
\[
               \log J+Z\ge W_0 2^{-a_*}. \tag{8}
\]
Use only nonzero restricted histories in $J$ if desired. In particular
some surviving history has residual rank at least
$2^{W_0 2^{-a_*}}/J$. The conclusion holds for exact selector pruning
and Gaussian changes that preserve the factor locations, even if the
surviving histories are linearly independent. It is a single
multi-level calculation on the full product of wires.
It permits nonlinear kernels. A merged term spanning both sides
without paying for its rank would leave the model.

### 4.4 Capacity with arbitrary symbolic simplification

For an alternative to the literal full-guess premise, consider a
universal contraction algorithm with entry-query access to an arbitrary
factor at each of the $P_0$ positions. There are no free tables of
responses. On each path allow $T$ public binary guesses and at most
$P_f$ jobs of $G$ guesses each. Suppose each path makes at most $Q$
queries in total. Adaptivity and deterministic simplifications are
allowed. For every assignment of the $W_0$ wires give each factor a
single spike at its incident string, multiplied by an independent bit
$s_i$. The true scalar is $\prod_i s_i$. There are $2^{W_0}$ distinct
consistent choices of spike locations.

Fix all guess tapes with zero unused suffixes and view the residual
algorithm as a decision tree. On a root-to-leaf path, an answer
is zero off the spike and $s_i$ on it. If no path inspects the spike
at every site, every leaf indicator is independent of at least one
$s_i$ and the full multilinear coefficient of the sum is zero.
So for every consistent instance some tape and path visit every spike.
Encode it by the guess bits and, for each site, the ordinal of the
first query there hitting its spike, plus the switch bit. Simulation
answers zero before that ordinal, remembers the queried location at
it, and answers according to the switch and equality thereafter.
This recovers every spike and hence the wire assignment. In particular
\[
 W_0\le T+P_fG+P_0(1+\lceil\log(Q+1)\rceil).
\]
An algorithm with polynomial queries on tables of exponentially large
dimension can have $P_0\log Q=o(W_0)$, for example when
$b/\log(P_0 b)\to\infty$. For $T=o(W_0)$ this forces
$P_fG=\Omega(W_0)$. For any implementation where $P_f\le T$, this
already gives $W_0/T=O(G)$ without preserving the packing.

For the example of §4.3 assume also a factor-independent symbolic
expansion, public history plus shared-bit cost $O(T)$, initial scan
$P_0=O(T)$ and $P_f=P_0 2^{-k_*}$ with
$k_*=\sum_i\log K_{d_i}$. Combining the two bounds yields
$W_0/T=O(\min(2^{a_*},G2^{-k_*}))$, hence a ceiling
$O(G^{a_* /(a_*+k_*)})$ for positive block count, below $G^{1/2}$
for a fixed repeated block since $a_i<\log K_{d_i}$.
With no shrink (8) directly gives $O(1)$.

This last theorem covers arbitrary local entry algorithms on a
universal symbolic kernel. The RAM factors of the diagonal are
code with structure, and their oracle-query lower bound has not
been proved. A solver specialized to that scalar might use neither
a symbolic kernel nor the oracle interface. Conversely an unrestricted
simplifier given a **closed** network and unlimited time could return
its scalar and no histories at all. There is no rank witness against
that interpretation. These distinctions are essential to the ceiling.

## 5. A different clock via exact descent with local parity

This section proves the two rows at the beginning. It uses the
compressor on copies of a trivalent network directly. There is no
large universal RAM trace to route inside the new processor. The
original clock is used once as a source of hardness for a much smaller
processor length. This removes the word exponents and the private
time reserve of (1) from the new clock.

### 5.1 Two total processors

Use $V_{n,G}$ of §1. In a second version $V^{\rm tree}_{n,G}$ retain
the constant-one and deterministic predicate modes. Replace the
job mode by the following universal calculation.

* Parse a bounded, self-delimiting description of a forest, a common
  deterministic local program, and node data. A node has an ordered
  list of children, a string shared with its parent (empty at roots),
  strings shared with its children and a private string. Each edge
  string occurs exactly once at each end. The sum of the incident and
  private lengths at a node is at most $G$. Reject malformed or
  noncanonical data, fake edges, cycles, and lists longer than $n$.
  Public constants and programs are input data, outside the length
  bound on guessed strings. A local Boolean relation receives its
  node data and those strings. Use the same explicit deterministic
  interpreter conventions and cap each call at $n^{20}$ steps, with
  timeouts returning zero.
* Return the sum over all edge and private strings of the product
  of the local bits, over $\mathbb F_2$. The empty forest returns one.
  One parity machine guesses all strings once, verifies all the
  relations and accepts on their conjunction. It uses polynomial time
  for $G\le n$ on all inputs.
* In postorder, tabulate each subtree's sum as a function of its
  parent string. Enumerate the incident and private strings in at
  most $2^G$ tuples per node and multiply the already computed
  child entries. Distributivity gives the desired sum. Even scanning
  entire tables on a tape for each lookup costs $n^{O(1)}2^{O(G)}$.
  No arbitrary recursive program runs outside these caps.

Fix positive rational $\lambda,\nu$ and a positive integer $k$
as above, with $2^{2\nu}<\kappa=2^k$. The printed block satisfies
this, as do the retunings here. Define $q=w^\lambda$,
$\ell=\lceil(\lambda/\nu)\log w\rceil$, $B=\lceil q\log(2w)\rceil$,
$L=2^{b_0\ell}$, and a power of two $R=w^{O(1)}$ to be chosen
large enough for fixed replication overhead. Here $b_0$ is the
number of consumed lane bits per block. One may round $q$ and the
logarithm in $B$ separately upward by integer comparison and bit
length. Let $d=BLR$, $p=k/\nu$. Thus
$\kappa^\ell=\Theta(q^p)$ and $2^{\nu\ell}=\Theta(q)$.
Choose the ordinary cap at least $C_1 B\kappa^\ell q$ and the tree
cap at least $C_1 B\kappa^\ell/q$ for a sufficiently large fixed
constant $C_1$. A cap can be truncated at $n$ on small lengths.
These give the two stated budgets. The constant need only cover
fixed local template and field conventions, independent of the
polynomial batch exponent. Larger caps are allowed. All exponents
can be fixed rational numbers. If a block has a real-valued rate,
choose a positive rational rate below it.

### 5.2 Descent lemma

**Claim.** Fix $J\ge2$. For $n\le m\le n^J$, a normalized trivalent
binary tensor network of size $m$ with $e$ exterior bits has an exact
network for $d$ copies, containing trivalent gates and calls of one
of the two preceding processors of length $n$. Its total cost, charging
all wires and **$n$ per call**, is
\[
                        O_J\bigl(d(m/q+e)\bigr).
\]
The same claim holds if $m$ is an upper bound after normalization,
padding the graph with unit factors as necessary. The constants do not
depend on $m$ or the tensor. Unbounded nonuniform preprocessing of the
topology is allowed, since the lemma only supplies the existence of
a network. Variable assignments and terms
cannot be precomputed this way.

**Stack.** Use [the exact-descent initiation](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/exact.tex#L102-L154).
Subdivide self-loops and give open legs their own equality leaves.
Orient each internal edge in both directions, with positive width on
one direction only. A duplicate with zero widths, unit factors and
no exterior legs, together with paired dummy arcs, regularizes to
the fixed $d_0$. Keep exterior legs attached to their
vertices. There are $\Theta(m)$ base positions, including padding.
Use $LR$ lanes with zero initial displacement, each starting with a
stack of $B$ copies on corresponding arcs and at vertices.
Thus $P_0=\Theta(mLR)$ and each initial width is at most $B$.
Apply $\ell$ blocks with the $R$ replication coordinates untouched.
In a common layout sequence the unweighted slots and factor locations
are $R$ identical replicas. Initial displacements vanish in those
coordinates, and packing only uses previously available translations
and consumed fields. This proves the assertion inductively including
refresh. **Term choices and widths may vary among replicas.**
The common layout is selected by the total energies across all replicas.

**Count the bits, including an uneven private workload.** Let $P_i$
be the number of positions after $i$ blocks, and $\mathcal L_i$
the sum of squared widths divided by uniform arc mass $1/(P_i d_0)$.
The [block estimate](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L511-L550) gives
\[
 P_i=P_0\kappa^{-i},\qquad
 \mathcal L_{i+1}\le2^{-2\nu}\mathcal L_i+O(P_i^2),\qquad
 \mathcal L_i=O(P_0^2 B^2\,2^{-2\nu i}). \tag{9}
\]
The last inequality follows by summing the geometric series.
Total final arc width is $O(P_0 B/q)=O(dm/q)$ by Cauchy.
The $de$ exterior legs are charged separately.

For a fixed admitted history take the forest of local contractions.
A position after a block is the parent of the positions that moved
there. Whole factors move exactly once. Within a block combine its
fixed number of substeps at one node. A child gives its tensor on
its old incident half-strings. The parent multiplies these child
values by the local kernels and sums over child arguments and other
local indices. In this tree distinct child half-strings remain
distinct until the prescribed tests and sums. The only indices passed
between nodes are the arguments of child tensors. Exteriors are
fixed input data of the relevant leaves. Field slices and repeated
reads use local identifiers, so copies of a bit do not introduce
new free variables.

Let $f_v$ count incident and local summed bits at node $v$, counting
both ends of tree edges in the respective node loads. Include the
final arguments at roots in this upper bound, but no ordinary exterior
bits. For an initial leaf use $O(B)$ bits. For a node at height
$i+1$, all its incident, local and child strings have lengths bounded
by a constant times one plus a sum of a bounded number of nearby
height-$i$ widths. This follows directly from the conversion norm
bound with fixed masses, concatenation of bounded lists, subdivision,
and the fixed-size port step. Each old width enters only boundedly
many such lists, since all degrees, group sizes and the number of
substeps per block are fixed. Use both endpoints in these lists.
Therefore for height $i$ (including 0 after adjusting constants)
\[
              \sum_{v\text{ at }i} f_v^2
        \le O\bigl(P_0 B^2(\kappa\,2^{-2\nu})^i\bigr). \tag{10}
\]
Indeed the bound at $i+1$ before simplification is
$O(P_i+\mathcal L_i/P_i)$, and (9) suffices. This is uniform
over the term history. The condition $\kappa>2^{2\nu}$ makes
the RHS geometrically increasing.

For the **tree** mode call a node heavy when $f_v$ exceeds a fixed
small fraction of $G$. Expose its entire assignment by external
summation in the surrounding network, verify its local relation
deterministically, and pin those edge arguments where they enter
the residual forest. Repeated exposures of a shared bit require
agreement and give exactly one pair of copies. By (10) the total
number of exposed bits, counting repetitions, is
\[
 O\left(\frac{P_0 B^2\kappa^\ell}{q^2G}\right)
                         = O(P_0 B/q). \tag{11}
\]
Every residual node now fits the cap. Conditional on the exposed
values, the remaining sum is the product of the forest sums.
This changes only the organization of exact summation.

For the **ordinary** mode take $F_h=\sum_{v\text{ in tree }h} f_v$
for each final root $h$. There are $\kappa^{\ell-i}$ nodes of
height $i$ per root. Cauchy inside each root and then the triangle
inequality on the vector of root loads give
\[
 \Big(\sum_h F_h^2\Big)^{1/2}
 \le \sum_{i=0}^{\ell}
 \left(\kappa^{\ell-i}\sum_{v\text{ at } i} f_v^2\right)^{1/2}
 = O\bigl(\sqrt{P_0\kappa^\ell}\, B\bigr).
\]
Expose and check the entire assignment of every tree with
$F_h>c_1G$ for a sufficiently small constant $c_1$.
The external charge is $O(P_0\kappa^\ell B^2/G)=O(P_0 B/q)$.
For the remaining trees issue one job per tree. Its guesses are
bounded by $F_h$. The input includes root assignments, exterior
arguments, local widths and map data. In a single tree these cost
$O(F_h+\kappa^\ell(B+\log(2w)))$ bits, since each leaf has at most
three exterior legs per stack member and every descriptor uses
$O(\log(2w))$ bits in **local** names. Its format and headers fit $G$
by the choice of constants. The test on a fixed assignment is
deterministic and uses polynomial time in $w$ with template-dependent
constants by [the map-entry algorithm](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L111-L143).
It fits $n^{20}$ eventually. Count each free bit exactly once.
All scalar factors over the prime field are bits, so any zero entry
rejects and no exponent claims are required.

### 5.3 Implementing the variable lengths at the claimed price

An energy estimate by itself would not prove the claim. In particular,
reserving one slot of the maximum size at every position, guessing
how to pack a stream without checking uniqueness, or writing a
global $\Theta(w)$-bit address per short descriptor can spoil it.
Here are details of a fixed topology. Put $S_0=d(m/q+e)$.

**Unweighted data.** A pattern is one layout bit per shrink,
$O(\ell)$ bits in total. For each pattern hardwire the forest of
unweighted positions, slot identifiers, bundle order, motif roles,
port wiring, and the association to original and exterior legs for
one replica. These data are independent of widths and selectors
by [the three scans](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L603-L659). A final site
in this single replica is called a host. Group its $R$ copies
consecutively. Use a fixed order and count of hosts, the same for
all patterns. Each host's single-replica tree has $O(\kappa^\ell)$
nodes, including substeps up to a fixed factor. Order the nodes
locally. All topology instructions, table labels and global names
for one skeleton have size $w^{O(1)}$ per host. The implied powers
are fixed before choosing $R$ and independent of $J$ (a global
address needs $O_J(w)$ bits). Also $2^{O(\ell)}=w^{O(1)}$.

Select one pattern and multiplex these fixed lists with ordinary
binary gates, padding the lists to the same size. Their total
including all patterns, fan-out and identifier fields costs
$(P_0/R)w^{O(1)}=O_J(S_0)$ by choosing $R$ a sufficiently large
power of $w$ rounded to a power of two. Repeating the chosen skeleton
in every variable-length record for each replica would not be covered.
We store it **once per host**. The circuit generates a rigid sequence
of expected skeletons with host numbers. Below, the guessed skeleton
inside a packed host is matched to this one by sorted equality.

**Local numerical data.** For each replica of each site at each
substep store the term indices, incident widths, slices and the
bounded list of numerical records in the descriptor proof. Each
integer is bounded by $w^{O(1)}$ since $\ell=O(\log w)$ and
the per-block growth factor is constant. The cost is
$O(P_0\log(2w))=O(S_0)$, by summing $P_i$. Each record depends
on boundedly many other records, possibly in remote trees.
Concretely, a bundle reads the old thick widths and paired thin
widths, verifies its terms and determines its two energy contributions
and the split lengths. Endpoint records use those results to describe
their slices and map entries. A port block does the same for its
external concatenations and internal terms. The old positions and
the owners of the bundle, slot and port calculations can be fixed
in the skeleton, for example at the corresponding source or first
port. Store each test once and require its remote inputs to equal
their producers by a directed link with two named ends. There are
$O(P_0/R)$ such links before replication, of bounded multiplicity
per site. Each has a predetermined name for this pattern. Deterministic
length calculations, including division remainders and canonical
tie order, are checked exactly. For the global energy choices accumulate
two integer sums per shrink after clearing fixed denominators and
compare at the end with the prescribed tie rule. Totals fit $O_J(w)$
bits each. Thus, for each history, the numerical records are forced.
One must also reject a guessed pattern that does not win those comparisons.

**Streams.** Across all $R$ replicas concatenate the data for a
metadata link in replica order. Use the same convention for each
final arc and for the $B$ stacked bits at each original exterior
port. Require the width at both ends of each final arc to agree
*per replica* by a metadata link, even when the total is zero.
Original independent exterior bits enter in rigid order at the
other end of their streams. For matching, break each stream into
$O_J(w)$-bit words (use $w$ payload bits), with a name, side,
ordinal and final length, uniquely padding the last word.
The total size is linear in the bit total plus $O_J(w)$ per stream,
including the skeleton streams, since a header is $O_J(w)$ bits.
The number of streams is $O(P_0/R)$ up to polynomial factors in
$w$ independent of $R$, so increasing $R$ as above covers rounding.
The final arcs charge twice their total width. Exterior bits cost
$O(de)$, including their fixed counterparts. Exposed heavy-node
or heavy-tree strings are local to a host and sum to $O(S_0)$ by
(11) or the ordinary estimate. Exact equality, padding and order
prevent a second extension for a given bit assignment.

**Bins and gates.** Guess host records in order in fixed-capacity
bins of a small constant fraction of $n$ bits. A record contains
the skeleton, numerical records, operands, and heavy choices.
Include the matched word rows it emits in its packing charge, plus
the deterministic data it supplies to the appropriate parity mode.
One can charge the sum of these lengths rounded to whole words per
host, with a fixed header. Use the deterministic checker to verify
all copies. Program text and fixed templates are constants.
The skeleton is needed just once by a bin checker. Any copies of
local topology information needed inside parity jobs use local
indices and cost $O(\log(2w))$ per occurrence. Public arguments
of fixed heavy neighbors are supplied as constants. Across all
bins the charge is $O_J(S_0)$. Each host record even with its $R$
replicas uses $w^{O(1)}=o(n)$ bits, including the worst possible
local widths, hence less than half a bin eventually.

Require next-fit packing in increasing host order. Start another
bin exactly when the next record would not fit. A bin header carries
first host, count, first record size and used charge. Neighbor
comparisons enforce consecutive numbering and the overflow test.
Use a nonempty prefix, canonical zero padding and a forced empty tail.
The pattern and running energy sums pass between consecutive bins
with fixed initial and final tests. Header and running-state cost
$O_J(w\log(2w))$ per bin is negligible. Every nonlast occupied
bin exceeds half capacity. Allocate $O_J(1+S_0/n)$ bins in advance.
Noncanonical encodings, failed admission checks and overflows reject.
The valid records have the exact bound above and their binning is unique.

A constant number of length-$n$ processors per bin suffice.
A deterministic one checks the bin data and its claimed emitted
words and parity inputs, including all forced empty padding.
Wire those inputs by equality to one job-list or forest processor.
Use a small enough packing fraction for the data areas, all headers,
and the emitted rows in fixed output slots. A forest is encoded in
preorder with child counts, self-delimiting lengths, and **local**
indices, avoiding an absolute address per node. Each ordinary
job uses the $O(w)$ length field of §1. When $\lambda p\ge1$,
$P_0w/\kappa^\ell=O(P_0)$ pays for all of them.
When $\lambda p<1$, use the **tree** construction instead for the
ordinary row. Its required node cap is $O(w^{\lambda p}\log(2w))=o(w)$.
The deterministic program of the ordinary processor can evaluate
the whole bin forest directly in this range. There are at most $n$
nodes, $2^{o(w)}=n^{o(1)}$ local tuples per node, and the fixed
template tests on valid arguments cost $\operatorname{poly}(w)$
time each. A bounded fixed program with even repeated table and
list scans fits $n^{100}$. This avoids the large ordinary headers
and uses no additional guesses. At $\lambda=1/2$ the ordinary
header bound already applies.

For deterministic bin checking, use scans with rescanning for local
indexing, and fixed arithmetic on $O_J(w)$-bit numbers. The numerical
work per record is polynomial in $w$ after locating its fields.
Even quadratic scans and tape interpretation fit the deterministic
clock. Host and input parameters, including $w$, can be supplied
as pins. Fixed code, templates and sizes need no encoding of a
host-specific answer. Reject malformed bin claims before the local
mode is used in a successful contraction. Spare slots are pinned.

**Global comparison.** To match all emitted rows with one another or
with the rigid skeleton and exterior rows, sort the padded fixed
array on stream name, ordinal and side, placing unused records last.
Require adjacent pairs with equal name, ordinal, length and payload,
one on each side, and no repeated pair key. Use aligned pairs and
force unused records to their unique dummy. For an odd capacity
add a dummy. The per-pair and neighbor tests have linear bit cost,
as do comparison of headers and equality trees. The order inside a
stream is enforced by ordinals generated and checked within the host.
Only the rows emitted by validated records, fixed exterior inputs
and the expected skeleton can enter this sort.

For clarity about the cost of this sort, use the
[length-lifting lemma](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/exact.tex#L32-L84) with a power-of-two
base $b=\Theta_J(n/w)$ small enough for a length-$n$ deterministic
processor to check the full input and output of one base sort.
A stable sort of such a block is a deterministic polynomial-time
relation with unique output, including flags, global position for
breaking ties, and padding. Larger sorts have length at most
$n^{J+O(1)}$. The ratio of logarithms is bounded, so a length-$l$
sort uses $O_J(1+l/b)$ base calls and linear row wiring at each
of $O_J(1)$ layers. For $l<b$ pad once. Thus the sort costs
$O_J(n+lw)=O_J(S_0)$, since $m\ge n$ and $d/q\ge1$.
No gate computing a sort on $n$ **words** is charged as $n$ bits.

**Exactness.** Conditional on the original exterior values, each
admitted history, final bit assignment and assignment of exposed heavy
variables has a unique consistent pattern, skeleton, checked metadata,
stream, packing and deterministic trace. The remaining parity factors
sum precisely the remaining local assignments, including assignments
giving zero. Conversely every passing certificate fixes those choices
by the local descriptor tests, matching of links, comparisons of energy
sums and canonical ordering. The processor calls need only give their
truth tensors on all independent exterior legs. Summing this identity
over the conditioned variables and using the compressor expansion
gives exactly the desired product of $d$ copies. If an implementation
tests local zero coefficients early it may omit the resulting zero
contributions. This proves the claim.

### 5.4 Closing the descent, including polynomial batches

Assume ports. The [original processor batch lower bound](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/batch.tex#L1-L90)
gives constants $\delta_0,\xi_0>0$ such that the original signed
processor reduced modulo two at length $a$ has trivalent volume
$>j a^{1+\delta_0}$ for $j\le2^{a^{\xi_0}}$ eventually.
Its fixed polynomial verifier gives a polynomial-size trivalent
network by summing guesses with canonical unused bits. This is the
same starting point as [the list descent](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/list.tex#L128-L205).
No bound for the modified processor is assumed.

Fix $A\ge0$. Take integral $b$ with $b\xi_0>1$ and
$b\delta_0>\lambda$, $a=\lceil w^b\rceil$ and initially
$j=n^{\lceil A\rceil+2}$. Let $x=m/(ja)$ be normalized volume
per exterior bit of the current product of $j$ small processors.
Initially $x\le w^{O(1)}$. Suppose a network for some
$t\le n^A$ copies of the **new** length-$n$ processor has volume
at most $\epsilon tnq$.

Apply the descent lemma with $e=ja$ to the current network.
Group all its length-$n$ calls into batches of $t$, padding only
the last with constant-one instances. Their modes may differ.
Exact equality of the full product on all inputs permits arbitrary
connections within a batch. No invocation order or factorization
of the proposed network is needed. Including renormalization and
the ordinary trivalent wiring, the next $dj$ copies satisfy
\[
 x'\le C_J\left((q^{-1}+\epsilon)x +1+\epsilon q
                 +\frac{(1+\epsilon q)tn}{dja}\right). \tag{12}
\]
Indeed the original trivalent cost is at most $C_J d(m/q+ja)$.
There are at most this quantity divided by $n$ calls before padding.
This proves (12) even with no calls. The final fraction tends to
zero since $j\ge n^{\lceil A\rceil+2}$. Choose
$J=\lceil A\rceil+6$ and $\epsilon>0$ so small that the coefficient
of $x$ is at most $1/2$ eventually. Iterate $O(\log w)$ times, with
a sufficiently large constant to reduce the starting polynomial in
$w$ to $O(q)$. The intermediate $x$ stay polynomial in $w$ and
$j=n^{\lceil A\rceil+2}2^{O((\log w)^2)}=n^{\lceil A\rceil+2+o(1)}$.
This verifies the lemma's entire size range by induction and gives
$j\le2^{a^{\xi_0}}$ throughout. Now $O(q)=o(a^{\delta_0})$,
contradicting original hardness. All constants in this contradiction
are fixed before the bad length is chosen. This proves the stated
almost-everywhere lower bound including $t=1$.

### 5.5 Compatibility ledger and comparison

| Source and model | Required output | Paid resources | Adversary and result |
|---|---|---|---|
| Block identity with variable widths | Exact stack with independent open legs | $BLR$ copies, common patterns, (9)–(10) | A concentrated host defeats mean-size budgeting. Expose heavy assignments by (11). |
| Local factors in the prime field | Product of parities conditional on all shared bits | Ordinary cap on full assignment or tree cap on each relation | Hidden indices may be correlated along a tree. Tabulate conditional sums, never multiply unconditioned marginals. |
| Numerical descriptors and remote links | One validated record per genuine history | $O(P_0\log(2w))$ plus rigid skeleton amortized over $R$ | Arbitrary term-dependent widths, repeated names and dummy multiplicity are checked. |
| Fixed topology of bit tensors | Match stream words and external arguments | $O_J(S_0)$ including short sort calls and bin headers | A branch with many large hosts still fits the shared pool. Worst-size reservation at each host would fail. |
| One alleged network for $t$ new processors | Product of $dj$ original hard tensors | (12), including a partly filled group | Cross-call wiring and cancellation allowed. The final contradiction uses the whole product. |

For $\lambda=1/2$ the new sufficient deterministic exponents, allowing
arbitrarily small positive slack, are $1+k/(2\nu)$ with the original
job type and $k/(2\nu)$ on a forest. For the printed block
$\nu=1$, and $C$ bounding the number of original occurrences per
final site is at least $\kappa$ in exponential rate. Thus $k\le c$,
and both exponents are strictly below the infimum of the original
symmetric ledger, even with word costs suppressed. This compares
sufficient proofs. Minimal times of the functions remain unknown.
One may take integer $K$ with $K/2>1+k/(2\nu)$ in the precise
$V_{n,\lfloor\sqrt{w^K}\rfloor}$ format of 18A, since enlarging its
cap preserves the valid programs and every used instance.

With the same two-group guarantee $\nu\le s_0\beta_*$ and
$k\ge6s_0$ after (5), the forest ledger has $k/(2\nu)\ge3/\beta_*$.
Even allowing free refresh this is far above one. Meeting the
polynomial threshold in this proof would require a saving comparable
to half the log loss in position count. The geometric estimate in
(10) changes at $2^{2\nu}=\kappa$, where the sum incurs another
factor $\ell$. One cannot assert the exact endpoint there by
continuity. Conversely this calculation is no universal lower
bound on the exponent of a better algorithm.

### 5.6 A fixed deterministic checker on the polynomial boundary

There is a useful endpoint with a log-log loss. Let $s\ge1$ be
fixed rational and take $q=(w^s/\log(2w))^{1/p}$ in §5.1, rounding
down to a positive integer, with $\ell=\lceil\log(q)/\nu\rceil$
and $B=\lceil q\log(2w)\rceil$. The logarithm in these size choices
may be rounded up first. All replication and template sizes remain
polynomial in $w$. The tree proof only needs $q\to\infty$,
$\kappa^\ell=\Theta(q^p)$, $2^{\nu\ell}=\Theta(q)$,
$B/q=\Theta(\log(2w))$ and $q=o(a^{\delta_0})$ in (12).
The last condition follows on taking $b\delta_0>s/p$.
The node threshold in (11) may be exactly $\lfloor w^s\rfloor$
up to a fixed factor, since any constant in that tail estimate
affects only the fixed bin count factor. Thus a tree processor with
cap $\lfloor w^s\rfloor$ gives $\Omega_A(tnq)$ under ports.

At $s=1$ choose the threshold at most $w$ and perform the postorder
calculation inside the deterministic bin checker itself. Every local
table now takes at most $2^w\le2n$ tuples to fill, each requiring
only the fixed template tests and polynomial scans. On valid records
even scanning all stored tables per tuple, checking the bin, and
using tape simulation fit $n^{100}$. A malformed record cannot
produce a new accepting certificate because all structural checks
are required, with timeout rejecting. Only deterministic checker
instances and fillers occur in this proof, including for short sorts.
Take as the single predicate a universal deterministic checker with
the bounded program and data format of 18A and a constant-one mode.
Joining §6 gives an explicit **P** predicate with
\[
       \Omega_A\!\left(tn
          \left(\frac{\log n}{\log(2\log n)}\right)^{\nu/k}\right)
\]
charged gates. The language need not encode the port parameters.
The programs in its pinned instances supply all template-dependent
algorithms. If there is strict slack in (9) one may also use any
slightly larger certified rational $\nu'$ there to absorb the
log-log loss at the smaller exponent. This is still a small positive
power, well short of $1/2$ for these blocks.

## 6. No ports and the square root

When characteristic two has no ports, the
[uniform-destinations lemma](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/list.tex#L55-L126) applies to
bit permutations obtained by varying tables of a fixed trivalent
topology. Let $M=9^h$ be maximal with $4M\le n$. Over $\mathbb F_4$
take the Fourier transform $L$ of $\mathbb F_3^{2h}$ on two bits per
symbol. If $S_a x(u)=x(u-a)$ and $D_a$ multiplies frequency $f$ by
$\omega^{f\cdot a}$ for a primitive cube root $\omega$, then
$LS_a=D_aL$. Character orthogonality makes $L$ invertible because
$M$ is odd. Contract the product of two copies of $[y=Lx]$ via
$y'=D_a y$. For exposed $x,z$ this gives $[z=S_a x]$ by uniqueness.
The phases use constant-size gadgets per symbol with fixed wiring.
At $t$ copies uniform shifts give $r=2tM$ input bits each with $M$
uniform destinations. Thus $2V+O(tM)=\Omega(tM\sqrt{\log M})$
for the graph volume $V$, even with sharing. Direct graph evaluation
is in P. One additional mode bit selects the processor or graph with
unused bits ignored. Pin the same mode across all copies. Since
$4M\le n<36M$, this proves the joined assertions at all sufficiently
large lengths, adjusting for the mode bit by a bounded ratio.

### 6.1 A boundary of the entropy calculation

In the source proof an ordered input–destination law $\mu$ supports
a minimax over reweightings $\nu'\le2\mu$. The graph-entropy estimate
is $H_{\nu'}(Y\mid X)\le C(1+\beta_{\nu'})$ for an optimized mean
**squared** distance with normalized mean edge square. The destination
entropy is at most $\log r$ for *every* reweighting. Inverting just
that inequality, then extracting distances by the median argument,
can supply at most order $\sqrt{\log r}$ per bit through this chain.
This is a ceiling on the guaranteed expression. It does not upper
bound the true optimized spectral separation.

More formally, if $D$ uses of an alleged batch at cost $S$ and
auxiliaries of total cost $H$ are tested only by the conclusion
$DS+H\gtrsim r\sqrt{\log q'}$, then $q'\le r$.
For $r=O(Dtn)$ and $D,t\le n^{O(1)}$, division by $D$ cannot
certify more than order $tn\sqrt{\log n}$. Parallel disjoint tests
obey the same bound by summing their terminal budgets. For overlapping
tests a valid price sum must also bound repeated charges to each
edge. Summing inequalities that reuse the whole circuit multiplies
its price too. The argument does not cover a new orthogonality
theorem that bounds repeat charges independently.

* Iterated translations in the same group still give one translation.
  A higher-dimensional product regular action multiplies the number
  of addresses, but uses that many symbols, with
  $\log\prod_i M_i=\sum_i\log M_i$ before taking the square root.
* For an actual serial cascade of $l$ local permutation layers with
  at most $q_i$ possible next positions, a fixed input has at most
  $\prod q_i$ final destinations even with correlations. If
  $q_i\le n^{O(1)}$, the lemma contributes at most
  $O(\sqrt{l\log n})$ per bit against $l$ paid layers. This also
  handles such a cascade on a huge replicated board at full rate.
  It assumes literal intermediate permutations. A general cancellation
  network on superpolynomially many replicas falls outside this case.
* The two-distinctness-to-tag reduction in
  [the list paper](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/list.tex#L11-L44) has $r=t2^h h$,
  $q'=2^h$ and input order $t2^h h$. It reaches the same expression.
  A matrix test that only specializes to such permutations with
  polynomial terminal count has the same limitation. A formal
  bilinear rank lower bound for variable matrices is not a lower
  bound on a charged Boolean circuit with nonlinear intermediates.

No proof here rules out a stronger no-ports test with another
invariant. To beat this exponent by the same normalization needs
a stronger spectral inequality, more effective terminals per
charged bit, or a different way of combining demands.

### 6.2 The Fourier graph itself has a matching exponent ceiling

Independently of the entropy argument, take just the upper bound of
[the finite Fourier theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/build/intro.tex#L16-L42).
Our group has exponent three, the field contains a primitive cube
root and $M$ is odd. Each linear gate over this fixed field costs
constantly many binary gates. Append $O(M)$ equality tests, replicate
the graph check and conjoin. This costs
$O_\tau(tn(\log n)^{1/2+\tau})$ for each fixed $\tau>0$.
Thus a fixed positive improvement in the logarithmic **power** on
this graph would contradict an upper bound, even by methods unrelated
to uniform destinations. This does not exclude a smaller unbounded
multiplier such as $\log\log n$, or constrain a different predicate.

## 7. Quantitative roadmap

| Goal | What is proved from the stated inputs | Exact remaining issue for this approach |
|---|---|---|
| $\oplus\mathrm P$ and $\Omega(tn\sqrt{\log n})$ | Already follows for the joined 18A processor at all its QP choices. §5 adds the smaller sufficient clocks. | **Zero membership gap.** No completeness assertion for these caps. |
| Deterministic $2^{(\log n)^{1+\epsilon}}$ with that bound | §5 covers $1+\epsilon>k/(2\nu)$ with a tree, or $>1+k/(2\nu)$ with ordinary jobs. | Arbitrarily small $\epsilon$ would need substantially different savings or a faster decision algorithm. At fixed clock exponent $s$ the tree result allows $\lambda<\min(1/2,s\nu/k)$, and also $1/2$ if $s\nu/k>1/2$. |
| P and $\Omega(n\sqrt{\log n})$ | No ports gives it directly. In the ports case $K=2$ gives P membership, with no corresponding hardness from (1). | (1) needs $K\gamma>J$. Even idealizing away word costs leaves the symmetric factor $1+3c$. The new tree budget would need $q^{k/\nu}\log(2w)=O(w)$ at $q=\sqrt w$, outside the proved range. Single-copy does not fix either loss. |
| NP, MA, $\Sigma_2^p$, $\mathrm S_2^p$ at the QP gain | No transfer supplied by parity. These upper classes are not ruled out. | A certificate or protocol must decide the parity of a general permitted job, and the list product. Guessing one successful path fails. In a polynomial-clock specialization P membership suffices for all of these. |
| NP with superpolynomial circuits | No such conclusion in either spectral branch. | Need **one** NP language excluding every fixed polynomial size. Any fixed polynomial-time parity verifier has a polynomial trivalent upper bound by unrolling and summing guesses. This blocks superpolynomial volume for these processors, even though it does not give polynomial deterministic circuits. The Fourier alternative also has polynomial circuits. A new measure or language and an NP transfer would be needed. |

The two improvements operate at different interfaces. Local energy and
packing improve the block parameters, while descent avoids the RAM
word losses and separates local check width from the total number of
hidden bits. None uses an inference from uncharged affine operations
to charged gates or the converse.

## 8. Reproduction and limits

Run [probe_seam20b.py](/home/futurepaul/dev/bitcoinmath-wt-seam20b/rhofloor/sketches/blueprints/seam_20b_compressor_wall_and_qp_clock/probe_seam20b.py) from this directory.

```bash
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B probe_seam20b.py)
```

| Check | Observed result on Core 7 |
|---|---|
| Rational clock ledger | 576 strict witnesses and 864 boundary failures |
| Six-party geometry | 16,807 integer configurations, the unit-edge plane, 4,225 rounded widths and three excluded scales |
| Saturation | 1,600 exact energy identities, rational tangent lower bounds and equal-wire fraction 0.9747005536 |
| Marking and selectors | 9,856 shifted color pairs, 36 bundles, 968 feasibility comparisons including 476 unattainable totals inside the boxes |
| Rank | A rank-64 cut split into four independent rank-16 pieces, a protected rank-256 identity and mark checks |
| Tree parity | 65,536 truth-table triples, 18,432 errors from independent marginals, and 625 job lists |
| Transport | 256 replica streams, 576 rejected boundary changes, and 4,096 uniquely packed lists |
| Uneven loads | 384 layer and root tail checks, including 236 with exposed nodes |

The selector test uses a known four-column relation. The rank test uses
artificial decompositions. The stream and tree tests cover small exact
relations, with no enormous compactness-derived base maps. They check
bookkeeping and negative controls. They do not verify spectral geometry,
the full compressor, the nonuniform descent, or an asymptotic separation.
