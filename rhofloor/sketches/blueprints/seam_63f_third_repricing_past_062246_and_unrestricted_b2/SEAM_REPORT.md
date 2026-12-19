# Seam 63F · Two bounds on one empirical sum and a binary code on rows

Stage 1, base `1ced93a`. Proof proposal for independent review.
[Standalone finite checks](probe_seam63f.py). Logs are binary unless
written $\ln$. Put $N=2^k$. The claims are asymptotic.

* **Universal composition.** With probability $1-o(1)$ over a uniform
  Boolean table $g$ on $k$ bits, simultaneously for every $m\ge1$,
  every deterministic $U_m\diamond\mathrm{KW}_g$ protocol with $T$
  raw disagreement leaves satisfies
  $$
       \log T\ \ge\ m+0.62258970 k-O(\sqrt{k}).                  \tag{1}
  $$
  There is no row-read restriction. With the full degree allowance
  $\epsilon=1/50000$ of [60F](../seam_60f_past_two_threshold_06212_and_dense_parity_b2/SEAM_REPORT.md)
  the coefficient is **0.62258000**. The respective ceilings of the
  augmented price tests are at most **0.62258973** and **0.62258016**.
* **Addresses.** At the second coefficient, each fixed payload test
  may switch among arbitrary small residual trees using up to
  $\lfloor N^{13/200}\rfloor$ overlapping affine forms. No occurrence
  disjointness or subtree placement is required. A signed scalar
  application allows nonlinear information shared across pieces.
* **Explicit full binary basis.** On the selector of 60F, the structural
  lower bound is still $\Omega(N^{9/4}/k^5)$. Each clipping can now
  have a dense additive mask consisting of arbitrary functions of
  **any sets of up to $k/10$ entire rows**, plus arbitrary functions
  on $O(\log k)$ specified blocks of up to half the rows each, plus
  the short-description masks of Loop 5. All these terms may occur
  together. The first two families have unrestricted joint dependence
  on the payload. The proof tolerates mean error $N^{-1/2}$ and a
  separate, address-dependent junta in a common recoding.

The changes are in (5), (7) and (20) below. No assertion is made of
$2k/3$, general scalar KRW, or an unrestricted explicit
$\omega(n^2/\log n)$ formula lower bound. The new arguments are on
paper with rational replay. The earlier Lean checks concern the
earlier prices.

## Loop 1 · A second bound before discarding the samples

[62L-A](../../lean_round62l/REPORT_62L_A_SHARED_DUALITY.md) identifies
the unique binding split coordinate **for a particular law**.
[62L-D](../../lean_round62l/REPORT_62L_D_LANE_60F.md) also gives a
dual against *all* laws for 60F (13). The latter uses regular,
singleton and split. Its mixed multiplier is zero. We first checked
the proposed direct bound below against that dual. At $v=0.622474$,
$\epsilon=0$, put $\gamma=2v-1$, $A=2-v+2\epsilon$,
$T_0=0.22855$, $l=0.02826$, $K=1+l$. The density is
$w(d)=K(A+T_0)/(A+d)^2$ on $[0,T_0]$. For the direct choice $x=0$
in (9), the combined price $R+lU+\int Cw$ is
$$
  6v+4\epsilon-4+l(2v+4\epsilon)+2KT_0+(4v-4)KT_0/A
       =-\frac{75690883298761}{4304768750000000}.              \tag{2}
$$
The old lower bound is positive there. At $x=y=0$ and $d>0$
the split and regular charges agree with the old ones. The new
direct singleton costs $2v+4\epsilon$ in place of $3v+2\epsilon$.
This explains why this direction survives the integral test even
though the split bottleneck of the fixed 60F law was a right limit.

### Setup and inputs from 60F

Fix either pair $(v,\epsilon)$ from the first bullet. As in 60F take
$$
 p=\lfloor\sqrt k\rfloor,\quad D=N/2,\quad
 s=2^{\lfloor vk\rfloor-32p},\quad H=2^{\lfloor\gamma k\rfloor},
 \quad q_*=64(p+1)k.                                            \tag{3}
$$
A clipping is a piece of an address tree with its child holes fixed.
At most $s$ raw address occurrences are charged. Initially use De
Morgan gates. Here are the precise inputs we use from 60F Loops 1–3,
[58F Loops 1–3](../seam_58f_beyond_three_fifths_universal_comp_and_unrestricted_b2/SEAM_REPORT.md)
and [56F (4)](../seam_56f_beyond_halfk_universal_comp_and_unrestricted_b2_formulas/SEAM_REPORT.md).

1. On a fixed domain of $D$ words, use a uniform balanced sign table
   and independent rows of density $1+z_i g$ relative to uniform $U$,
   with prescribed labels $z_i\in\{-1,1\}$. Test a clipping on $q_*$
   payloads. The disjoint cells $f_j$ test equality to the columns of
   its realized payload projections, including opposite columns for
   signed projections. A projection is an identity on the entire
   payload cube at the given address. Contracting the tree onto $w$
   address leaves uses two endpoint bits on each of $2w-1$ chains.
   Realized projected indices are independent and factor jointly
   through these bits, so there are at most $4s$ indices, or one
   with no leaves. The at most $8s$ cells cover all projections.
   The columns can be chosen so every slice on at most $p$ rows of
   weight $w$ meets at most $k^{O(1)}\max(1,w)$ cells. Loop 4 below
   supplies a version for varying test trees.
2. Write $h_i$ for the occurrence count on row $i$. Pick maximizing
   labels $z(j)$ separately in $\mathcal K=\sum_j\max_z\Pr_z(f_j)$.
   Replace heavy rows $h_i>H$ by uniform rows first. For a fixed
   event on $n_0$ rows, the relative transfer factor multiplying
   $\Pr_U(E)^{1-1/p}$ is
   $[2\exp(a_0^2/(2D)+2R_0 a_0/D)]^{1/p}$, where
   $a_0=(2^p-p-1)n_0$, $R_0=\lfloor D/a_0\rfloor$.
   Fewer than $2^{D-R_0}$ balanced tables violate it per event.
   Zero rows need no transfer. For $n_0\le k^{O(1)}s/H$,
   $a_0^2=o(D)$ and $R_0\gg sk^C$ for every fixed $C$ by (3).
   Thus the bound holds on all fixed light sections of all cells
   by their $sk^{O(1)}$-bit descriptions. Split at uniform probability
   $N^{-4}$ and integrate with each cell's light law. With $P_j(t)$
   using uniform heavy rows and light densities $1+t z_i(j)g$,
   $\mathcal K\le 2^{O(\sqrt k)}\sum_jP_j(1)+8sN^{-3}$.
3. Condition on common uniform heavy values. Taylor expand the sum
   at zero, with integral remainder of order $p$. The constant
   term is at most one. Order $1\le a\le p$ sums over ordered
   distinct light positions $I$, with product bases $X$ at the
   current $t$, independent uniform alternatives $Y$, and kernel
   $$
     \mathbb E_{X,Y}\prod_{i\in I}g(Y_i)\,\Delta_I
          \left(\sum_j f_j\prod_{i\in I} z_i(j)\right).         \tag{4}
   $$
   $\Delta$ means replacement minus base. Balance kills all missing
   replacements. At zero combine cells before taking absolute values.
   For the remainder work cellwise with the corresponding bases.
   Group alternatives by exact word equality into $u$ singleton
   positions $J$, $\ell$ pairs and $b$ positions in $e_0$ larger
   blocks. Pay $D^{-\ell-b+e_0}$, where $a=u+2\ell+b$ and
   $3e_0\le b$, and draw one uniform word per block with exclusions.

### Take the minimum on each expanded corner

Suppress $k^{O(a)}$ factors by $\lesssim$. Expand all larger positions
and one anchor per pair **before** contracting singleton signs. Fix
their corner values and all pair alternatives. A larger position costs
at most $s$ choices. Write $L$ for the singleton and copy positions,
$B_L=\sum_j|\Delta_L f_j|\le 2^{|L|}$, $C=B_L^2$,
$S=\mathbf1\{\exists Y_J:B_L>0\}$ and $E=\mathbb E_{Y_J}$ with no
exclusions. For this fixed corner the absolute singleton contraction,
including the exclusions in (4), is bounded by
$$
 \lesssim \Phi_\rho(S,EC)+N^{-10p},\qquad
 \Phi_\rho(s_0,c)=\min\{\rho\sqrt{s_0 c},\,c\},\qquad
 \rho=2^{au/2}D^{-u/2}\prod_{i\in J}\sqrt{h_i}.                 \tag{5}
$$
Indeed the RMS bound is 58F (3). The same dictionary applies on each
expanded corner. Color words independently into $u$ classes, enforce
one per singleton, exclude fixed words, and contract in increasing
$h_i$ order. Through row $i$, at most $p h_i$ leaves per test and
$2^a$ later corners, active columns, arbitrary signs, bases and
exclusions use $2^a k^{O(1)}h_i$ bits. Conditional on earlier sign
classes, the subgaussian estimate costs
$2^{a/2}k^C\sqrt{h_i/D}$ times uniform RMS. The simultaneous failure
bound $\exp(-k^4)$ before balance, Markov on the bad color fraction
and the $u^u$ coloring factor give the stated negligible error.
With no singletons use the absolute value. For the other bound,
drop signs and exclusions and use $B_L\le B_L^2$ by integrality.
A zero support gives zero exactly. The two estimates are on the
same signed quantity. No $h_i$ or coloring factor multiplies the
direct bound.

If the anchor is at base it gives at most $sU$ on the copy
alternative. Otherwise use its new word as its base at cost
$(1-t)^{-1}$ and discard the old base. The positive bound (5)
has lost all anchor signs. Thus the replaced-anchor sums enlarge
to products of the counting measure $M$ of the available light
bases outside fixed larger blocks. The copy and singleton positions
are still summed later. There are $\lesssim s$ samples.

**Attack.** Taking a minimum of two *final* Taylor estimates would
allow different expansions into exceptional branches. Also, after
RMS alone, $\sqrt{EC}\le D^{u/2}EC$ would leave a factor
$\prod_J\sqrt{h_i}$ on the direct side. Both errors are avoided
by taking (5) on the original signed sum at each anchor corner.

## Loop 2 · Keep the minimum through every exceptional slot

Bin copies at $w_i=2^{\lfloor\log h_i\rfloor}=N^{d_i}$ with
$0\le d_i\le\gamma$. Process empirical slots by increasing $w_i$,
inside out. Write $T_n$ for the mean of the top $n$ **distinct**
words. Use unnormalized transforms of $S,C$ throughout, including
their scalar multipliers. Two elementary inequalities are key.
For fixed $\rho\ge0$ and nonnegative entries,
$$
 \begin{split}
 \sum_i\Phi_\rho(S_i,c_i)&\le
              \Phi_\rho(\sum_i S_i,\sum_i c_i),\\
 \Phi_\rho(S,c_1+c_2)&\le\Phi_\rho(S,c_1)+\Phi_\rho(S,c_2).
 \end{split}                                                    \tag{6}
$$
The first follows by Cauchy and by summing the linear bounds.
For the second, $\Phi_\rho(S,c)/c$ decreases weakly for $c>0$.
Also $\Phi$ is coordinatewise increasing and homogeneous jointly.

Let $F=\Phi_\rho(S,EC)$ at an intermediate stage. Except for
negligible base error the next slot of weight bin $w$ satisfies
$$
 \begin{split}
 MF\ \lesssim\ &s\,UF\\
   &+\Phi_\rho(H T_H S,\ E[s\,UC])\\
   &+\Phi_\rho(H T_H S,\ E[2^a w T_w C]).
 \end{split}                                                    \tag{7}
$$
Call the three terms regular, mixed and split. In the last
two terms **the energy operation is inside $E$**. Every branch
still has both estimates available.

Here are the details that let us iterate (7). For a dictionary of
one-word sections of description length $k^C L'$, all upper level sets
$V$ satisfy
$M(V)\le4k^{O(1)}s\,U(V)+k^{C+5}L'$ and $\max_x M(x)\le k^5$
except with probability $\le\exp(-k^4)$ after increasing constants.
Indeed the independent sample densities are at most two, so use
the exponential moment at one, union over descriptions and $\le D+1$
levels, and bound multiplicities by
$D(2k^{O(1)}s/D)^{k^5}$. This is for a fixed tree and base law.
No union over laws is needed.

Delete the top $k^{C+5}H$ sample **positions** of $F$, or all of
them if fewer. By the level bound with $L'=H$ the residual costs
$\lesssim s UF$. On deleted positions apply (6) first line. Their
$S$ sum costs $\lesssim H T_H S$ by the multiplicity bound and
charging all positions outside the first $H$ words by $T_H S$.
Enlarge the energy sum to $E MC$ on all original samples. At each
fixed singleton alternative apply the level bound to $C$ with
$L'=2^a w$ and delete the top $k^{C+5}2^a w$ positions. This gives
$MC\lesssim s UC+2^a w T_w C$. Now apply (6) second line.
Common polynomial factors leave by homogeneity.

The first dictionary retains all marked rows, bases, active columns,
earlier deterministic operations, signs if needed and the value
of $\rho$ using $k^{O(1)}H$ bits. $F$ has no remaining dependence
on the sign table through its integrals. For the second dictionary
fix singleton bases and alternatives and all later or ordinary
uniform alternatives. Per corner on the fixed rows we retain only
the current and earlier unfixed copies, at most $2pw$ leaves
before tests. At most $2^a$ such corners and their lists of active
columns suffice. Earlier transforms, including top means, then
act on these same descriptions. Thus the second length is
$2^a k^{O(1)}w$. A regular uniform variable moves outside remaining
empirical integrals by linearity and is held fixed. The other two
branches update both arguments deterministically as displayed.
No sample index lists survive a step. Even the crude total cost
$s^{O(p)}2^{O(p^2+p\log k)}$ times the failure probability is
negligible before the separately accounted anchor likelihoods.

**Attack.** For two singleton outcomes supported on different
words the mean of the maxima can be one while the maximum of the
mean is $1/2$. Pulling $T_w$ out of $E$ would fail. A second
mistake would be to extract the square root of the energy multiplier
from the entire minimum. The direct term pays that multiplier in
full. For instance $\Phi_1(4,4)=4>2\Phi_1(4,1)$.

## Loop 3 · Prices, certificates and a new obstruction

Use the following derivative estimate from 60F (11)–(12). Write
$G_x=(v+x)/2+\epsilon$. When up to $p$ free rows outside $I$ have
total weight at most $2pN^x$, with independent fresh copies from
any product base law and additional fixed rows allowed,
$$
 \sum_{I:\,|I|=n}^{\rm ordered,\ distinct}
 \mathbb E\sup_{\rm free}\left(\sum_j|\Delta_I f_j|\right)^2
       \lesssim (N^\epsilon\sqrt{sN^x})^n .                    \tag{8}
$$
It also bounds nonzero indicators. Briefly, record the two endpoints
of each chain in the tests contracted onto free leaves. The sum
of squared endpoint costs is $k^{O(1)}N^{2\epsilon}s$ by telescoping
the squared costs of [59F (20)](../seam_59f_universal_comp_past_0616k_and_b2_formulas/SEAM_REPORT.md).
AND/OR uses Euclidean combination, XOR addition, and literals cost
one. The bounded sign polynomial of 59F Loop 4 has degree polynomial
in $k$ times cost at error $N^{-100p}$. Hence every parity of
the $k^{O(1)}N^x$ record bits has degree
$k^{O(1)}N^\epsilon\sqrt{sN^x}$ to error $N^{-90p}$ by Cauchy
and multiplication. If any free choice works, the signed corner
multiplicities of the record are nonzero. Their sum of squares
equals the mean squared difference of a random parity by orthogonality.
For each sign the fresh-copy difference energy is $2^n$ times
the sum of squared orthogonal masses on row supports containing $I$.
Count tuples below the degree by its $n$th power and pay the
negligible tail times $\lesssim s^n$ above it. The trivial $4^n$
bound on the squared cell sum completes (8).

### One fixed branch admits both columns

Fix the counts $r,m_0,c$ of regular, mixed and split pairs and
the bins, keeping all tuples summed. Use nominal $s=N^v$ for
pricing. On the RMS side use Cauchy over tuples, bases and common
uniform alternatives. Take $y=\gamma$ in the support square.
Expand singleton differences there and sum their $h_i$ weights
at cost $s^u$. Mixed and split copies cost $N^{v+\gamma-d}$ each
including the top multiplier, the position count $s N^{-d}$ and
free alternatives. Regular copies cost $N^{v+G_\gamma}$ by (8).

In the energy square, singletons stay integrated, cost $N^{G_x}$
each. Regular and mixed copies cost $N^{v+G_x}$. For split copies
with $d\le x$, expand the difference and use a supremum on the
alternative. The count times $w$ costs $N^v$. For $d>x$ convert
$wT_w\le DU$, retain the difference and pay $N^{1+G_x}$.
Suprema may move inside averages for upper bounds. Fix low
positions, their bases and all other free positions **before**
summing retained tuples in (8). Integrate the low bases afterward.
No common maximizing setting across tuples is used.

On the direct side of (7) simply take the energy square itself
with exactly the above operations. No support factor occurs.
Write $J_x(d)=\mathbf1_{x<d}(A+x)$. Including the singleton
contraction where applicable and $D^{-1}$ per pair, the exponents
multiplied by four are
$$
\begin{array}{c|cc}
 &\text{RMS}(x)&\text{direct}(x)\\ \hline
 U&3v+x+2\epsilon-2 &2v+2x+4\epsilon\\
 R&6v+\gamma+x+4\epsilon-4 &6v+2x+4\epsilon-4\\
 M(d)&5v+2\gamma-2d+x+2\epsilon-4 &6v+2x+4\epsilon-4\\
 C(d)&4v+2\gamma-2d-4+J_x(d)&4v-4+2J_x(d)
\end{array}                                                     \tag{9}
$$
The remaining charge $4b(v-1)+4e_0$ is nonpositive. Each
$x\in[0,\gamma]$ and either column bound the same positive branch,
so average the log bounds before choosing the adversarial mixture
of bins. In particular direct is used only with a small probability.

### Integer law and full continuum replay

Put $o=10^8$, $B=10^{12}$, $V=ov$, $E_0=o\epsilon$,
$G=2V-o$, $A_0=2o-V+2E_0$. Give direct $(x=0)$ mass $Q/B$,
$$
 Q=\left\lfloor\frac{B(5V+2E_0-3o)}{A_0+G}\right\rfloor,\qquad
 b_*=B-Q .                                                       \tag{10}
$$
For the RMS mass start with $f=m=0$. Visit $t=0,h,2h,\ldots<G-1$
and finally $G-1$, stopping when full. With reserve $R_*$ put
$n/B$ at $x=t/o$ and increment $(f,m)$ by $(n,tn)$, where
$$
 n=\min\left\{b_*-f,\left\lfloor
 \frac{(4o-4V)B-2b_*(G-t)-2QA_0-A_0 f-m-R_*B}{A_0+t}
                       \right\rfloor\right\}.                  \tag{11}
$$
The reserve is subtracted at each new site from the available
slack. It does not accumulate. The exact values are

| $V,E_0,h,R_*$ | $Q$ | first RMS units | last site and units | final RMS moment |
|---|---:|---:|---:|---:|
| 62258970, 0, 100, 2 | 69610019094 | 625560263970 | 24517939, 446926 | 3634930358176152014 |
| 62258000, 2000, 500, 25 | 69603480790 | 625597627083 | 24515999, 5555775 | 3634345029640552725 |

At a side $d=t/o$ let $f,m$ be the strict RMS prefix at a tie
or left limit, closed prefix on the right. Write $a_+=1$ except
at the zero tie where it is zero. Then the scaled split price is
$$
 oB\,\overline C(d)=(4V-4o)B+2b_*(G-t)+A_0 f+m+2QA_0 a_+ .     \tag{12}
$$
The slope in $d$ off atoms is $-2b_*/B$ in unscaled units for
both varying prices. The cap tie equals $\overline U$ for split
because every atom is interior to the upper bound. Every gap
is therefore covered, including the last one. At scale $oB$ the
suprema over all sides and bins are

| case | $U$ | $R$ | $M$ | $C$ | maximizing split side |
|---|---:|---:|---:|---:|---|
| 735544 sides | −3913496621166 | −3913369394346 | −35113880094442167526 | −2000000000750 | $21311900/o$ right |
| 147100 sides | −53905460107275 | −53905407087275 | −35118800919507747275 | −25000000001000 | $18743000/o$ right |

The replay compares (12) with both square costs at each tie and
each inward limit and checks the mixed factorization there too.
To optimize the **fixed law** lift by $\delta/o$
keep all masses and sites fixed and extend the cap. The four
slopes in scaled units per tick are $3B-Q,6B+2b_*,6B+3b_*$ and
$4B+4b_*-f-2Qa_+$. The old cap can be kept as an extra fixed site.
The new interval only decreases from it. For each family use the
smallest exact ratio of slack to positive slope, by cross multiplication
on the whole scan. This reduces separation to four rows. The
`peak.py` v3 CEGIS run starts at $0\le\delta\le100$, adds regular
then split, and verifies the exact optima in ticks
$$
  \delta_*=\frac{2000003505670}{6956768814089},\qquad
            \frac{12500000727500}{3478383989689},              \tag{13}
$$
respectively, binding on the right at $800/o$ and $1000/o$.
Use $\delta<\delta_*$ for strict uniform slack. We state the
simpler unlifted exponents in (1) and Loop 4.

### Converse for arbitrary mixtures

Take $v=0.62258973$ at zero toll or $v=0.62258016$ at
$\epsilon=0.00002$. Use the density of (2) with $T_0=\gamma$,
and define
$$
 J=(A+\gamma)\ln(1+\gamma/A)-\gamma,\quad
 P=2\gamma+(4v-4)\gamma/A,\quad
 l=-\frac{6v+4\epsilon-4+P}{2v+4\epsilon+P},\qquad K=1+l.      \tag{14}
$$
Then $\int w=K\gamma/A$, $\int d\,w=KJ$ and
$(A+x)\int_x^\gamma w=K(\gamma-x)$. Thus $R+lU+\int Cw$
is independent of the chosen $x$ in each column. On direct it is
exactly zero, with positive denominator in (14). On RMS it is
$$
  6v+4\epsilon-4+\gamma+l(3v+2\epsilon-2)
     +K\left[\gamma-(4-4v-2\gamma)\gamma/A-2J\right].          \tag{15}
$$
In both rows $0.029<l<0.030$. With $z=\gamma/A$, bound
$\ln(1+z)$ by its alternating sums through orders 24 and 25.
Using the upper endpoint for $J$, the floors of $10^{10}$ times
(15) are respectively **660** and **196**. These are entirely
rational comparisons. A feasible nonpositive mixture would have
to be direct only, whose singleton is strictly positive.

In fact all the old ordered RMS pairs $(x,y)$ may be included.
The $y$-dependent term is
$y+2l\mathbf1_{y<\gamma}+
\int_y^\gamma(A-2\gamma+2d+y)w(d)\,dd$.
On $[0,\gamma)$ its derivative is
$-l+2K(A+\gamma)(\gamma-y)/(A+y)^2$, decreasing. At zero
$2l+K((1-2\gamma/A)\gamma+2J)>\gamma$ by the lower log sum.
At the left limit of the cap it equals $\gamma+2l$. At the cap
it drops to $\gamma$. This proves the same lower bound.
All integrands are bounded, so atoms at ties do not affect this
integration. For a larger exponent clip thresholds at this cap.
At every retained bin indicators stay unchanged, singleton and
regular weakly decrease, and the old split has nonnegative
coefficients of $v,\gamma$ at fixed indicators. Direct split
has coefficient $4-2\mathbf1_{x<d}$ in $v$. Thus the obstruction
persists. This brackets the price tests alone. Another change
in the empirical inequality could escape it.

### Discount, likelihoods and conclusion of the light estimate

At fixed capacities and bins the coefficients of the size
exponent in the four-times cost are at least
$3u+6r+5m_0+3c+4b$ for RMS with $y=\gamma$, and
$2u+6(r+m_0)+2c+4b$ for direct. Both are at least $a$.
Thus (3) saves $\ge8pa$ bits. RMS pays at most $a(u+c)/2$
bits in (5),(7) and direct pays $ac$. This absorbs all
$O(a\log k)$ and at $a=p$ the $8s$ remainder cells too.
Small additive errors in (5) can be summed before (7).

Each uniform replacement changed to a fresh base draw costs at
most $(1-t)^{-1}$. If $c_x$ splits are high, the total powers
including anchors are bounded by
$\ell+(2r+u+m_0+c_x)/2$ and $\ell+u+r+m_0+c_x$
respectively, each $\le a$. At $a=p$ integrate through $1-N^{-4}$
against $(1-t)^{p-1}/(p-1)!$ for cost at most $4\ln N$.
For the remaining tail the original derivatives cost at most
$8s^{p+1}2^p N^{-4p}$ after integration, up to polynomial
factors per slot if needed. All positive Taylor orders sum to
$o(1)$ and hence $\mathcal K\le2^{O(\sqrt k)}$.

**Attack.** Charging only half a fresh-copy likelihood on the
direct side would invalidate this accounting. The upper bound
$a$ can be attained. Likewise no averaging of independent price
systems with different partitions of the empirical samples is
used in (9).

## Loop 4 · Overlapping affine forms, leaf counts and scalar masks

### Address condition

At $v=0.62258000$ allow every clipping after every fixed payload
and hole filling to have the following **functional** representation.
Up to $\lfloor N^{13/200}\rfloor$ arbitrary affine forms in the
address bits give a vector $Z_0$. For each possible $z$, on the
fiber $Z_0=z$ the test agrees with a binary tree of at most $s$
address leaves and cost at most $k^{C_0}N^\epsilon\sqrt s$ as in
(8), for fixed $C_0$. Each such tree is defined on the full
cube. Its choice and syntax can depend on $z$. All original
leaves are still charged. No claims about the size of the
lookup table of residual trees are needed.

For example a left-associated XOR of a nonlinear starting bit
$x_1x_2$ with $s-2$ more independent bits has only trivial
affine subtrees. Even after substituting $N^{1/16}$ literals,
the long remaining XOR costs order $s$, including if the initial
bit is simplified. One parity suffices here. Two checks can
also share an arbitrary fraction of their supports and feed a
nonlinear decoder. This formulation contains the disjoint
subtree case by fixing their outputs.

There are two uniformity details.

* For each of the $q_*$ tests a *different* residual tree is
  allowed. At fixed residual choices put $h_i$ equal to the
  sum of occurrences across the tests. Its total is at most
  $q_*s$. The random columns can be chosen before those trees
  and still have the required slice property. Indeed for $w>0$
  a contracted slice of at most $p$ varying rows across $q_*$
  arbitrary trees uses $O(q_*kw)$ bits, including raw indices,
  local row names and constants. This even permits $w$ leaves
  **per test**. If $k^3w$ distinct indices hit, guess them, their
  polarities and witnesses in at most $(p+2)k$ bits per hit.
  The prescribed independent columns cost $q_*$ bits per hit.
  Sum over $w$ and exclude equal or opposite columns. Include
  both polarities and the constant case by disjointness.
  The count depends on neither the number of possible residual
  choices nor the outer dimension $m$.
* To peel, first take the span of all linear parts across
  the tests. Whenever a nonzero projected vector touches at
  most $L_*=\lfloor N^{312/1000}\rfloor$ rows, set its remaining
  support aside and project again. Each step drops dimension.
  The initial transfer of Loop 1 on the original cells can use
  these rows alone, since $13/200+312/1000=0.377<1-v$.
  Condition on their common uniform values. The remaining basis
  $Z$ has dimension $b_*\le q_*N^{13/200}$ and every nonzero
  combination touches more than $L_*$ rows. For width two and
  span $\{0,3,13,14\}$ the first pass removes mask 3, leaving
  projected span $\{0,12\}$. The second removes 12.

Choose a domain with $D/2$ words from each label and nonconstant
raw parity biases at most $1/2$ in each fiber, as in 60F Loop 4.
Indeed with high probability both label classes are large enough.
Choose the indicated subsets uniformly. Each is marginally a
uniform $N/4$-subset by symmetry. Independent sampling at rate
$1/4$ followed by conditioning on size (probability $\ge1/(N+1)$)
gives exponentially small failure per parity by a bounded-sum
tail. Union over both labels and all parities. Conditional on
the union domain the labels are uniform balanced. Consequently
the required domain and all earlier good-table events coexist
with probability $1-o(1)$.

For any cell's product fiber law after conditioning, each
nonzero character of $Z$ on $n>L_*$ rows has squared mass on
row degrees at most $d_0=k^{O(1)}N^\epsilon\sqrt s$ bounded by
$\sum_{i\le d_0}\binom ni4^{-(n-i)}=2^{-\Omega(n)}$ by expanding
into row means and centered factors. Here $kd_0=o(L_*)$ and
$b_*=o(L_*)$. Write $f_{j,z}$ for equality to the same column
using the residuals at $Z=z$. Approximate this equality uniformly
to $N^{-90p}$ at degree $d_0$ by products of bounded test
approximants, increasing the polynomial factor. Expand the
indicator of $Z=z$ in characters and use Cauchy to get
$$
 \left|\sum_z\mathbb E[\mathbf1_{Z=z} f_{j,z}]
            -2^{-b_*}\sum_z\mathbb E f_{j,z}\right|
       \le2N^{-90p}+2^{b_*}2^{-\Omega(L_*)}.                   \tag{16}
$$
Pay approximation error before character expansion. Indicators
sum to one, and on the event in each summand the residuals are
correct. The comparison average uses the full-cube residuals.
For each **fixed** $z$, now choose heavy rows afresh by their
summed $h_i$ and apply Loops 1–3 to the disjoint residual cells
under the original prescribed labels. The extra $q_*$ in the
size fits all polynomial factors and (3). This second transfer
is on separate small formulas, so no table of residual choices
enters its descriptions. Sum (16) over at most $8s$ cells and
average the fixed-$z$ bounds, including the first transfer factor.
This proves the extended $\mathcal K$ estimate.

### Protocol and signed selector conclusions

In the universal game reject is permitted when label vectors
agree. After pruning, every reject rectangle has one common
label vector $j$. Give it payload bit $P_j$. Raw disagreement
rectangles fix an oriented literal true on Alice's side and
false on Bob's. Assign OR to Alice splits and AND to Bob splits.
By induction for every payload the rectangle formula dominates
the named bit on Alice inputs and is dominated by it on Bob
inputs. Equal matrices at the root give $P_{g^m(X)}$ with $T$
raw leaves and positive payloads.

Use the connected cut of 56F Loop 4 with budget $s$ on raw
leaves. It gives $\le\max(1,12T/s)$ pieces with at most two
child holes. The over-budget tree has fewer than $T/s$ terminals
when nonempty and fewer forks. Isolate forks and terminals,
detach terminal children, and greedily group unary runs with
their side subtrees. Consecutive groups exceed the budget
together, with at most twice as many runs as terminals.
At fixed address tie copies of the requested bit and split
other payload bits by piece. Positivity sandwiches the answer
between the coherent extremes. Take a deepest piece for which
the output sets at requested bit zero and one are disjoint.
Each child admits a common value at both settings, simultaneously
by privacy of other variables. Fix these holes. The clipping
is a projection on the coherent payload cube. With a uniform
name and independent rows on its fibers, a fixed clipping hits
with probability at most $2^{-m}\mathcal K$ including signs.
For $m\ge k/4$, four settings per piece exclude one piece and
give $T\ge 2^m s/(48\mathcal K)$. For smaller $m$ on the
original domain program the first label and fix other rows.
At most $2^{O(w\log k)}$ simplified binary trees of $w$ leaves
on $k$ bits exist, giving $T=\Omega(N/\log k)$ with high
probability. This proves (1), also for depth via leaf count.
Only used rows are named, so no union over $m$ occurs.

A signed variant allows a common arbitrary advice string
$H(P)$ of at most $2^{m-1}$ bits. Suppose that at every address
some clipping is identically $P_j\oplus b_X(H(P))$ for the
requested $j$, where the decoder can depend on the address.
This includes cancellation by shared nonlinear masks. On the
largest advice fiber at least $2^{2^m/2}$ payloads remain.
It shatters a set of $\Omega(2^m)$ coordinates. Indeed the
number of shattered sets is at least the family size by induction
on the last coordinate, counting the union of the sections
without that coordinate and their intersection with it.
The binomial sum through $2^m/16$ is at most $2^{3\cdot2^m/8}$
by the weighted binomial bound. Choose any section of that
shattered cube. Requests there have signed projections on
independent bits. The previous test and cut count loses only a
constant. Both polarities are essential.

In particular apply this per disjoint address bank in [59F
Loop 4](../seam_59f_universal_comp_past_0616k_and_b2_formulas/SEAM_REPORT.md).
For $m$ disjoint signed read-once AND/OR trees of $t$ leaves
forming $a$, and outer function $f=Y_a\oplus Z_a$, a mux costs
$O(t2^m)$. Keep the same local leaf number in each tree,
neutralize side branches, fix $Z=0$ and encode each $Y$ word
by a pair of opposite representatives. The endpoint count forces
$\Omega(2^m)$ leaves per bank already on outer labels. Hence
$L(f)=\Theta(t2^m)$. For compositions meeting the address and
advice conditions in each bank, summing gives
$$
 L(\text{given formula})\ge
       \Omega(L(f))\,2^{0.62258000k-O(\sqrt k)} .               \tag{17}
$$

**Attack.** Two long checks can differ on one row. Ignoring the
projected span would falsify (16). Conversely for unrestricted
signed trees a shared cancellation need not have a common
short advice string. A pointwise identity of the *root* does
not yield the clipping hypothesis. This is a remaining gap to
unrestricted scalar KRW.

## Loop 5 · Color the rows before sampling requests

### Explicit selector and hypotheses

Use the same explicit uniform polynomial-time selector as 60F.
Two input tables $g,P$ each have $N$ bits. The parities of $k^2$
disjoint blocks of width $w=\lfloor N/k^2\rfloor$ form a matrix
$X$ of $k$ words. Return $P_{g^k(X)}$. Thus $n=2N+k^2w=\Theta(N)$.
Fix a good balanced $g$ on all words as specified below. Leave
the least used variable live in each block and set the rest to
zero. The live count is at most $L/w$ for a binary-basis formula
of $L$ variable occurrences. As in 60F (21), use leaf weight
$\lceil\log(2k^2+16)\rceil+2$ on the live address variables,
budget $S=\lfloor N/2^{80}\rfloor$, and count all clippings
including all child fillings. Then
$$
 J_*\le 4\max(1,12(\lceil\log(2k^2+16)\rceil+2)L/(wS))
      =O(1+Lk^2\log k/N^2).                                    \tag{18}
$$
There is no freezing of payload subtrees. It suffices that one
such cut for one good table satisfy the following conditions.
Use any one common permutation $P=\pi(Y)$ of the payload cube.
For each clipping $\nu$ with actual output $f_\nu(X,Y)$, suppose
$$
 \Pr_{X,Y}[f_\nu\ne A_\nu\oplus C_\nu\oplus b_\nu]\le N^{-1/2}
                  \quad\text{under independent uniform inputs}. \tag{19}
$$
We use the following three components.

* $b_\nu(X,\cdot)$ is a junta on at most $1\le d\le k/8$
  coordinates, allowed to change arbitrarily with $X$.
* $A_\nu$ is a binary sum of functions of $(X_I,Y)$ for
  **all** row sets $|I|\le r=\lfloor k/10\rfloor$ and up to
  $a_*=O(\log k)$ extra sets $I_1,\ldots,I_{a_*}$ of size
  at most $\lfloor k/2\rfloor$. The functions and the interactions
  inside each set can be arbitrary. No descriptions of them enter
  the good-table union. The extra sets can overlap.
* The optional $C_\nu$ has a description of at most $S$ bits as
  a function of $X$ at each fixed $Y$, in a fixed decoding scheme
  chosen before the good set. On each representative cube (24)
  below its whole table is specified by at most $\lceil\sqrt N\rceil$
  payload-dependent bits given the public representatives and the
  model. For example $C_\nu=F_\nu(U_\nu(X),Y)$ works for *arbitrary*
  $F_\nu$ if $U_\nu$ has at most $\lfloor\sqrt N\rfloor$ outputs
  and a description of at most $S/2$ bits in a fixed scheme.
  Encode the address map and the response table at fixed $Y$.
  This permits nonlinear functions involving **all** rows.

These conditions give $L=\Omega(N^{9/4}/k^5)$. They cover the
previous raw degree allowance since a degree-$k/16$ monomial uses
at most $k/16$ rows. They also cover the dense mask of 59F (31)
under every recoding. To see a strict difference at a fixed
recoding, multiply the parity of all $Y$ by the XOR of two
disjoint raw monomials in the first half of the rows, one on
$\lfloor k/16\rfloor+1$ bits and the other on all remaining bits
there. This fits an extra set and costs $O(k^2)$ address leaves.
Difference in the first monomial's bits returns the full payload
parity. Any 60F approximation in these coordinates would return
a function of at most $2^{\lfloor k/16\rfloor+1}d<N$ bits at
each address after differencing. Its error is $1/2$, whereas
the union of the corner errors has probability at most
$2^{\lfloor k/16\rfloor+1}N^{-1/2}=o(1)$. This separation fixes
the recoding. A permutation could turn a particular parity into
one coordinate.

### What transfers from the 60W box

[60W (11)](../seam_60w_arbitrary_cutoffs_and_depth2_l2_rank_tc0/SEAM_REPORT.md)
uses real squared mass on terms hitting every color. With binary
sums the useful condition is a rank test. First color the $k$ rows
by columns $v_i\in\mathbb F_2^{r+1}$. A seed $t$ gives word
$w(t)_i=t\cdot v_i$. For a fixed anchor matrix $Z$ let $E_w$
replace rows in $\operatorname{supp}w$ by their rows of $Z$.
Write $E_{\bar I}$ for replacement outside $I$. All operators
act by precomposition, commute, and compose by union of replaced
sets. Use the binary sum
$$
 \mathcal D=\left(\prod_{j=1}^{a_*}(1+E_{\bar I_j})\right)
                \sum_{t\in\mathbb F_2^{r+1}} E_{w(t)} .         \tag{20}
$$
On a function of rows $I$ alone, the seed sum vanishes whenever
the corresponding columns have rank below $r+1$. A nonzero
kernel element pairs equal evaluations. At full rank it can
survive. For example set the anchor bits to zero and origin bits
to one in a monomial with one bit in each of these rows. Only
seed zero contributes one. For ordinary basis-vector colors this
is exactly hitting all colors. With general colors three distinct
columns $1,2,3$ in three bits have rank two. The replay on all
seven nonzero triples finds 92 surviving row subsets, and seven
dependent triples despite three different colors. Every extra
block in (19) is killed by its own factor. Thus $\mathcal D A_\nu=0$.

The marker of success is the joint cost of the *other* corners.
A word replacing $j$ rows leaves at most $2^{k-j}$ distinct
evaluations across all requests in one representative array.
Choose the columns before sampling arrays. For independent uniform
columns, each nonzero seed gives independent fair replacement bits,
so
$$
 \mathbb E\sum_{t\ne0}2^{k-|w(t)|}
       =(2^{r+1}-1)(3/2)^k<2N^{7/10} .                         \tag{21}
$$
Here $3^5<2^8$. Fix a choice no worse than the mean. For large
$k$ it has no nonzero seed giving word zero, since that would
cost $N$. Extra factors only increase the replaced sets and
multiply the count by $2^{a_*}$. Their nonempty terms at seed
zero cost at most $\sqrt N$ each. Consequently (20) has just
one identity term, at most $B_0=2^{a_*+r+1}=k^{O(1)}N^{1/10}$
terms with multiplicity, and other corners with summed image
size at most $k^{O(1)}N^{7/10}$ per array. This is the reason
for coding the colors. Replacing a single small color can leave
almost all $N$ requests distinct.

### Detect the origin except for named coordinates

Fix a clipping and omit $\nu$ temporarily. Write $e(X)$ for
its conditional error in (19). Choose one anchor $Z$ for which
$e'(X)=\sum_Q e(QX)$ has mean at most $B_0 N^{-1/2}$, summing
over the terms of (20) including the identity. Such a choice
exists by averaging over uniform independent $X,Z$. Each
$QX$ is marginally uniform in that experiment. The anchor is
then fixed before the request arrays. Define
$$
 D_i(X)=\Pr_Y[\partial_i\mathcal D(f\oplus C)(X,Y)=1],
 \qquad \sum_i\mathbb E_XD_i(X)
       \le B_0(d+2N^{1/2})=:V .                                \tag{22}
$$
Here $\partial_i$ flips $Y_i$ and takes an XOR. After cancellation
the derivative is bounded by the sum of the junta changes and
two endpoint errors per corner. No independence among corners
is used.

The common good set consists of a $1-o(1)$ fraction of balanced
$g$ for which (22) implies
$$
       \sum_i\max_c\mathbb E_{X\mid c}D_i(X)
                       \le 2N^{1/32} V^{63/64}.                \tag{23}
$$
The law $X\mid c$ is independent rows on their prescribed label
fibers. To check uniformity apply 56F (4) at moment 64 to events
on $k$ rows with $A'=(2^{64}-65)k$ and
$R'=\lfloor N/(64(2^{64}-65))\rfloor$. At fixed two payloads,
simplify the clipping to its two binary address trees. Their
preorder encodings fit $64S$ bits by (18), including signed leaf
names and the 16 gates. The two optional descriptions add at
most $2S$. The generator, extra sets and anchor use $k^{O(1)}$
bits. Every term reuses the same two trees and descriptions.
Thus the union costs $2^{66S+k^{O(1)}}\ll2^{R'}/(N+1)$.
The relative factor
$[2\exp((A')^2/(2N)+2R'A'/N)]^{1/64}$ is at most $2N^{1/64}$
for large $k$. Move the maximum inside the seed average,
use concavity, then Hölder over $N$ indices. This proves (23)
even with the choices made after the table is known.

**Attack.** For a residual depending on one row the binary
difference may vanish for *every* payload flip. It would be
false to infer that all essential coordinates have been detected.
For a particular origin $X$ let the boundary coordinates be all
junta coordinates at $QX$ for nonidentity terms of (20). If
$i$ is essential at $X$ and absent from this boundary, its
influence there is at least $2^{1-d}=4\theta$, where
$\theta=2^{-d-1}$. Hence $D_i(X)\ge4\theta-2e'(X)$.
If $e'(X)<\theta$, this forces detection at threshold $\theta$.
The boundary and the exceptional origins will be paid for
separately. No bound on the influence of a junta of size
$B_0d$ is required.

## Loop 6 · Pay for every missed variable and the dense answers

Assume $L\le N^{9/4}/k^5$. Then $J_*=O(N^{1/4}\log k/k^3)$.
Let $a=J_*d$, $\tau=1/(32k)$. Before sampling representatives
let $W_X$ contain every essential coordinate of some
$b_\nu(X,\cdot)$ with $D_{\nu i}(X)\ge\theta$ for the same
clipping. Its size is at most $a$. Remove into $H$ every
coordinate with $\max_c\Pr_{X\mid c}(i\in W_X)\ge\tau$.
By (23), $|H|\le2J_*\tau^{-1}\theta^{-1} N^{1/32}V^{63/64}
\le k^{O(1)}N^{319/320}=o(N)$, using the largest $V$.

For each of $k$ independent arrays choose the representatives
$x_{tj}^0,x_{tj}^1$ independently uniformly on the two respective
fibers in every row. For all names $c$ use
$$
          X^t(c)_j=x_{tj}^{c_j}.                               \tag{24}
$$
This has the exact conditional law for every fixed name. Define
a further set $H'$ using these arrays, independent of the payload.

1. Include every boundary coordinate from Loop 5, for every array,
   clipping and name. By (21) their union has size at most
   $k^{O(1)}J_*d N^{7/10}\le k^{O(1)}N^{19/20}$.
2. Whenever $e'_\nu(X^t(c))\ge\theta$, add all junta coordinates
   at that origin for that clipping. The expected number added
   is at most $kNJ_*d\theta^{-1}B_0 N^{-1/2}
   \le k^{O(1)}N^{39/40}$. This uses Markov and the fact that
   mixing (24) over uniform names gives uniform matrices by balance.

Thus $\mathbb E|H\cup H'|=o(N)$. At **every** sampled origin all
needed junta variables are in $H\cup H'\cup W_X$. Only the original
errors of (19) remain in the prediction. Charging the enlarged
error $e'$ directly to the predictions would lose the exponent.

For each array, the table of $A_\nu(X^t(c),Y)$ as a function of
$c$ has a degree $\le r$ part and $a_*$ tables on at most half
the name bits. Indeed a term on rows $I$ sees just $c_I$,
irrespective of its raw binary degree. Send the coefficients of
the first part and the truth tables of the others, plus the
optional $C_\nu$ messages. Total length is at most
$$
 M=kJ_*\left(\sum_{j=0}^r\binom{k}{j}
                 +a_*2^{\lfloor k/2\rfloor}+\lceil\sqrt N\rceil\right)
      =O(k J_*(1+\log k)\sqrt N).                              \tag{25}
$$
Indeed the sum is at most $10^k/9^{k-r}$ and
$10^{20}<2^{10}9^{18}$. This cost is separate from (21).
Representatives, supports, anchors and the model are public and
independent of the payload. The message is used only in an entropy
bound.

Reveal $H\cup H'$ and reveal each other coordinate except with
probability $\eta=1/(8a)$ independently. For clarity generate
a preliminary independent hiding mask on **all** coordinates,
then force $H\cup H'$ visible. For each name $c$ write
$p_i=\Pr_{X\mid c}(i\in W_X)$ after the deletion of $H$.
Each $p_i\le\tau$ and $\sum p_i\le a$. Conditional on the
preliminary mask, the probability that a fresh $W_X$ is missed
is at most $\sum_{\rm hidden}p_i$. By the exponential chord on
$[0,1]$,
$$
 \Pr\!\left[\sum_{\rm hidden}p_i\ge1/2\right]
 \le\exp\!\left(\frac{-1/2+(\exp(1)-1)\eta a}{\tau}\right)
 \le\exp(-8k).                                                  \tag{26}
$$
Conditional on that preliminary mask, the arrays remain independent.
Choose the first array with $W_X$ visible in the preliminary mask.
Even if $H'$ depends on all the arrays, it can only add information.
On success the receiver predicts every clipping at that origin
and composes them bottom up in the cut tree. A union bound over
the original errors, all hole settings and all arrays gives mean
error over names and randomness
$$
   \bar e\le\exp(-8k)+2^{-k}+k J_* N^{-1/2}.                    \tag{27}
$$
Selection need not preserve the conditional law. The union bound
was taken before selection.

Let $\mathcal R$ include the arrays and the preliminary mask.
The revealed index set is a function of $\mathcal R$. The
payload is independent of $\mathcal R$ and $\pi$ is bijective.
After the visible bits and the message, encode the prediction
errors of the $N$ targets. Entropy subadditivity and concavity give
$$
 N=H(P\mid\mathcal R)
 \le N-\eta(N-\mathbb E|H\cup H'|)+M+N H_2(\bar e).             \tag{28}
$$
But $M/(N\eta)=O(k(1+\log k)d J_*^2N^{-1/2})=o(1)$, and
$H_2(\bar e)/\eta=O(k^2 d J_*^2 N^{-1/2}+kd J_*/N)=o(1)$
by (18), using binary entropy at the upper bound in (27).
This contradicts (28).

### Parameter and obstruction checks

With $J_*\le k^{O(1)}N^z$, $d\le hk$, $r\le\rho k$,
error $N^{-\beta}$, $0<\beta\le1$, put $q=\rho+1-\beta$.
With the same extra-block allowance and message bound, the
exponents for the preliminary count using just the uniform
test mass, the actual transferred heavy set, the boundary
and the exceptional origins are respectively
$$
 z+h+q,\quad z+h+1/32+(63/64)q,\quad
 z+\rho+3/5,\quad 1+z+h+\rho-\beta .                           \tag{29}
$$
The first uses uniform $D_i$ mass at the same thresholds and
does not control a maximum over label vectors. The last term
comes from $N$ requests. The error and message ratios need
$2z-\beta$ and $2z-1/2$ negative or enough polynomial slack
at equality. For (25) recheck the binomial sum if $\rho$ changes.
The replay varies $z,h$ independently. At the stated point the
transferred exponent is $319/320$, leaving little room.

**Attack.** If a dense term genuinely depends on all rows, the
columns can have full rank on its support and its binary
difference can survive. A separate obstruction is the table
$c\mapsto\pi(Y)_c$ itself, requiring $N$ bits on any one
representative cube for exact recovery without side information.
The code argument does not give a short message for arbitrary
clippings. There is no deduction that an unrestricted small
formula has a cut satisfying (19).

### Replay and mutation audit

From the repository root, with $F$ below set to the report directory,

```sh
F=rhofloor/sketches/blueprints/seam_63f_third_repricing_past_062246_and_unrestricted_b2
taskset -c 6 python3 "$F/probe_seam63f.py"
taskset -c 6 python3 -O "$F/probe_seam63f.py"
taskset -c 6 env PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="tools:$F" python3 -c 'import peak, probe_seam63f as p; p.optimize(peak)'
taskset -c 6 ./tools/mutate "$F/probe_seam63f.py" --seed 63 --limit 10 --check-opt --data-checks
taskset -c 6 ./tools/mutate "$F/probe_seam63f.py" --seed 63 --limit 10 --check-opt
```

The two standalone runs have byte-identical stdout with SHA-256
`73eab287a8dd4d72d1358f4a44c5e2d8528ceed79125b4025af60521a4aef1a8`.
The external optimizer is used only in the third command. The
integer replay independently separates all sides and verifies
its two answers. The checks include 30,996 likelihood cases,
465 generator pairs, the mandatory two-pass example, both signs,
4,096 dependent-triple tests, all conditional laws for the small
representative example, 81 unequal $(z,h)$ budgets and a
composed stencil with boundary collisions and endpoint errors.

The data mode replaces AST sampling in this tool version, so both
commands were run. Final results in each Python mode were **13/13
targeted data failures** at their named obligations and **10/10
source edits killed by exception** out of 1,845 candidates, with
no timeout. Intermediate draws exposed an unchecked individual
slope, acceptance of a zero price, an error pattern canceling
inside a box, an unexercised data predicate, interchangeable
lift minimizers, a repeated subset in the test list, weakened
dual and slope conjunctions and an untested advice truth table.
The revised checks test each directly.
A separate in-memory replay of **22/22** targeted substitutions
including those nine raised `ArithmeticError` in both modes.
These finite regressions do not mechanically establish the
asymptotic inequalities or the cut hypotheses.
