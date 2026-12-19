# Seam 60F · Separate empirical costs and cancel dense masks

Stage 1, base `3c654bfbd`. [Exact finite replay](probe_seam60f.py).
Proofs for review, using the local
[56F](../seam_56f_beyond_halfk_universal_comp_and_unrestricted_b2_formulas/SEAM_REPORT.md),
[58F](../seam_58f_beyond_three_fifths_universal_comp_and_unrestricted_b2/SEAM_REPORT.md)
and [59F](../seam_59f_universal_comp_past_0616k_and_b2_formulas/SEAM_REPORT.md).
Use binary logs, $N=2^k$, sufficiently large $k$ and variable occurrences as leaves.

## Results and scope

* **A.** With probability $1-o(1)$ over a uniform Boolean table $g$ on
  $k$ bits, simultaneously for **every** $m\ge1$, a deterministic
  $U_m\diamond\mathrm{KW}_g$ protocol with $T$ raw disagreement leaves satisfies
  $$
      \log T\ \ge\ m+\frac{3111}{5000}k-O(\sqrt k)
             \ =\ m+0.6222k-O(\sqrt k).                         \tag{1}
  $$
  There is no row-read condition. At an exceptional empirical integral
  we keep the actual samples through Cauchy. We then price the square
  containing the singleton average **again**, with a different dictionary
  for each copy row. This changes the variational inequalities of 59F.
* **Address extension.** In selector trees with the projection property
  of Loop 4, each fixed payload test of a clipping can have
  $\lfloor N^{1/16}\rfloor$ disjoint affine subtrees on arbitrary
  raw bits, including XOR paths of order the entire piece size on
  distinct rows. On substituting constants there, the remaining
  recursive cost may be as large as $k^{O(1)}N^{1/50000}\sqrt s$.
  The affine subtrees need no individual cost bound beyond the piece
  budget. This does not give general signed scalar KRW.
* **B.** For the same explicit selector as 59F, with no frozen subtrees,
  we prove the structural full-binary-basis bound
  $$
                         L=\Omega(N^{9/4}/k^5).                 \tag{2}
  $$
  On the cut in Loop 5, each clipping admits mean error $\le N^{-1/2}$
  by the XOR of an arbitrary address-dependent $d$-junta in a common
  recoding, $d\le k/8$, and an $\mathbb F_2$ polynomial of **address**
  degree $\le k/16$ with **arbitrary functions of the whole payload**
  as coefficients. This includes 59F (31) exactly, even after any
  common permutation. A random difference test finds the sparse part.
  The values of the dense part on many addresses are paid for jointly.

The restrictions in (2) are on internal pieces of the proposed formula.
The results leave open $2k/3$ in (1), arbitrary $B_2$ addresses,
unrestricted explicit $B_2$ beyond $\omega(n^2/\log n)$ and $P\ne NP$.

## Loop 1 · Keep a support factor separate from the energy

Use the parameters
$$
 v=3111/5000,\quad \gamma=2v-1=611/2500,\quad \epsilon=1/50000,
 \quad p=\lfloor\sqrt k\rfloor,\quad D=N/2,\quad
 s=2^{\lfloor vk\rfloor-32p},\quad H=2^{\lfloor\gamma k\rfloor}. \tag{3}
$$
On $D$ words take uniform balanced signs $g$. A row labeled
$z_i=\pm1$ has density $1+z_i g$ relative to the uniform law $U$.
Rows are independent given the labels. A clipping has at most $s$
address leaves and constants in its holes. For now it is De Morgan.
For each used row let $h_i$ be its original address multiplicity.
Rows of weight $>H$ are heavy. Additional rows may be declared
heavy within the budget specified below.

Here is the input from 59F Loop 1 through (7), with the exact
uniformities used later.

1. A projection means equality to a payload bit on the full payload
   cube at a fixed address. Include complemented bits for signed
   clippings. With $w>0$ address occurrences, the binary skeleton
   has $2w-1$ nodes with chains described by two endpoint bits each.
   At most $4w-2$ independent payload indices can be obtained, by
   factoring all the projections jointly through those bits. At
   $w=0$ at most one index occurs. Test the clipping on
   $q=64(p+1)k$ payload assignments. Use disjoint Boolean cells
   $f_j$ for equality of the output vector to a projected column
   (or its complement), at most $8s$ cells, covering the projections.
   The columns may be chosen so that on every slice of at most $p$
   rows of total weight $w$, at most $128\max(1,w)$ cells occur.
   Indeed for $w>0$ guess the contracted $q$ tests on those rows
   in $8qw$ bits, and $64w$ distinct indices, signs and witnesses
   in $(p+2)k\,64w$ bits. Matching the independent random columns
   costs $64qw$ bits. Sum over $w$ and exclude equal or opposite
   columns. Here the original clipping and its subset of rows fix
   the skeleton and the raw bit at each occurrence across all $q$
   tests. The subset can be named in $O(pk)$ bits absorbed by the
   displayed budget, leaving room for two endpoint bits per chain
   per test. In particular a subtree replaced by a constant can be
   kept in the skeleton with a constant map above it. The count
   includes substitutions made after the columns are chosen.
2. Let $K=\sum_j\max_z\Pr_z(f_j=1)$. Fix maximizing vectors $z(j)$.
   Replace all heavy rows by uniform rows before differentiating.
   By 56F (4), for an event on at most $n_0$ such rows the relative
   bound is $[2\exp(A^2/(2D)+2R_0A/D)]^{1/p}\Pr_U(E)^{1-1/p}$,
   $A=(2^p-p-1)n_0$, $R_0=\lfloor D/A\rfloor$, except for fewer
   than $2^{D-R_0}$ balanced tables per event. We may take
   $n_0=\lceil s/H\rceil+q\lfloor N^{1/16}\rfloor\lfloor N^{313/1000}\rfloor$.
   Indeed $1/16+313/1000<1-v$, so $A^2\le D$ and $R_0\gg sk^C$
   for each fixed $C$ by (3). The bound covers all simplified cells
   at fixed light inputs by their $s k^{O(1)}$-bit descriptions
   with local row names. Split at uniform probability $N^{-4}$,
   integrate with each cell's own light law, and obtain
   $$
         K\le 2^{O(\sqrt k)}\sum_j P_j(1)+8sN^{-3}.              \tag{4}
   $$
   Here $P_j(t)$ uses uniform heavy rows and light densities
   $1+t z_i(j)g$. One can condition on the common uniform heavy
   rows and prove the light estimate for any fixed setting.
3. Taylor expand the sum through order $p-1$ at zero. Its constant
   term is at most one. At order $a\ge1$ sum over ordered distinct
   light rows $I$, using independent uniform replacements $Y$ and
   current bases $X$. The kernel at zero is
   $$
      \mathbb E_{X,Y}\prod_{i\in I}g(Y_i)\,\Delta_I F_I(X;Y),
      \qquad F_I=\sum_j f_j\prod_{i\in I} z_i(j),               \tag{5}
   $$
   where $\Delta$ is replacement minus base. Balance kills missing
   replacements. At order $a=p$ in the integral remainder use
   individual signed cells and their own bases at $0\le t<1$.

Suppress $k^{O(a)}$ by $\lesssim$. Partition replacements by word
equality into $u$ singletons $J$, $\ell$ pairs, and $b$ positions in
$e_0$ larger blocks, $3e_0\le b$, $a=u+2\ell+b$. Pay
$D^{-\ell-b+e_0}$, drawing one independent word per block with a
distinctness indicator. By 58F (3) the singleton signed contraction
with all exclusions costs
$$
  \lesssim 2^{au/2}D^{-u/2}\prod_{i\in J}\sqrt{h_i}
                  \left(\mathbb E_{Y_J}|\Delta_I F_I|^2\right)^{1/2}
           + N^{-10p}.                                         \tag{6}
$$
For precision, color words independently into $u$ classes, prescribe
one class per singleton and average with multiplier $u^u$. Contract
in increasing $h_i$ order. For each fixed later corner the earlier
rows through $i$ have weight at most $p h_i$. The contracted tests,
active columns and arbitrary signs, bases and exclusions use at most
$2^a k^{O(1)}h_i$ bits over all corners. Conditional on earlier
classes' independent signs, a subgaussian bound at multiplier
$2^{a/2}k^C\sqrt{h_i/D}$ on uniform RMS covers this dictionary.
Iterate inside the squared norms. Failure $\le\exp(-k^4)$ for fixed
colors before balance allows (6) by Markov on the bad color fraction
and $|\Delta_I F_I|\le2^a$. With no singletons take the absolute
value. In particular the signed sum at zero is formed before (6).

Expand larger blocks at cost $\lesssim s^b$ and one anchor of each
pair. If the anchor stays at base the copy alternative is uniform,
cost $s$. Otherwise use its replacement as its base at cost
$(1-t)^{-1}$, dropping the old base. Its copy uses that same word.
After this expansion replace the signed difference by
$$
 B=\sum_j|\Delta_{J,\mathrm{copies}}f_j|\le 2^{u+\ell},
 \qquad A_0={\bf1}\{\exists Y_J:B>0\},\qquad B_0=B^2.           \tag{7}
$$
Keep just the relevant cell for a remainder. Now the integrand no
longer has anchor-dependent signs. Enlarge the replaced-anchor sums
to the counting measure $M$ of the available light base rows outside
fixed larger blocks. There are at most $s$ samples. The integrand
apart from weights is exactly $\sqrt{A_0\,\mathbb E_{Y_J} B_0}$.
All statements about empirical samples are under the base law for
a fixed tree and current $t$. No union over laws is needed.

**Attack.** Moving the absolute value through the cell sum before
(6) loses disjoint signed contraction. Keeping anchor signs during
the enlargement changes the integrand. The two operations are in
the order above. A further mistake would be to use one dictionary
of size $h_i k^{O(1)}$ for the singleton RMS. Varying all singleton
rows can require order $H$ leaves even at a unit-weight copy.


## Loop 2 · Reprice the energy on the original samples

Write $T_w$ for the mean of the $w$ largest entries at distinct words.
Bin **all** copy rows before integration, $w_i=2^{\lfloor\log h_i\rfloor}
=N^{\delta_i}$, $0\le\delta_i\le\gamma$. Process empirical integrations
in nondecreasing $w_i$ order, from inside out. This order is chosen
before integrating on the product of copies of $M$. Ordinary uniform
alternatives can be held fixed. At an intermediate stage the expression
has the form $\sqrt{A\,\mathbb E_{Y_J} C}$, with $A,C$ nonnegative
deterministic transforms of $A_0,B_0$ respectively. In particular all
earlier exceptional operations on $C$ are **inside** the singleton
expectation. Denote $F=\sqrt{A\,\mathbb E_{Y_J} C}$.

For the current slot of bin $w=w_i$ we claim, outside negligible
base error,
$$
\begin{split}
 MF\ \lesssim\ &s\,UF\\
   &+\sqrt{H T_H A\ \cdot\ s\,\mathbb E_{Y_J} U C}\\
   &+2^{a/2}\sqrt{H T_H A\ \cdot\ w\,\mathbb E_{Y_J} T_w C}.
\end{split}                                                     \tag{8}
$$
Call the three terms regular, mixed and split. A regular alternative
stays common to the two factors. A mixed one is uniform on the energy
side alone. It causes no free argument there.

**Trimming lemma.** For a dictionary of one-word nonnegative sections
describable in $k^C L$ bits, simultaneously on their upper level sets
$E$,
$$
      M(E)\le 4s\,U(E)+k^{C+5} L,\qquad
                  \max_z M(z)\le k^5.                           \tag{9}
$$
Increase $C$ if necessary. Each deterministic set has moment
$\mathbb E\exp M(E)\le\exp(2(\exp(1)-1)s\,U(E))$ by independence
and the density upper bound two. Union over descriptions and at most
$D+1$ levels. The second failure probability is at most
$D(2s/D)^{k^5}$ by choosing positions. Together these cost at most
$\exp(-k^4)$ for large $k$. A dictionary may be used on the very
samples that selected its member.

Delete the largest $k^{C+5}H$ **sample positions** of $F$, or all
positions if fewer. By (9) at $L=H$, summing the residual over levels
costs at most $4s\,UF$. On the deleted set $S_0$ use
$$
    \left(\sum_{i\in S_0}F(X_i)\right)^2
       \le \sum_{i\in S_0} A(X_i)\ \cdot\ \mathbb E_{Y_J} MC
       \ \lesssim\ H T_H A\ \cdot\ \mathbb E_{Y_J} MC.           \tag{10}
$$
Indeed the largest $H$ distinct $A$ values have multiplicity at
most $k^5$ each and each other entry costs at most $T_H A$.
In the second factor enlarge to **all original samples**. At every
fixed $Y_J$ apply (9) at $L=2^a w$ to $C$. Deleting the top
$k^{C+5}2^a w$ positions and bounding their mass by the largest $w$
distinct values as above gives $MC\lesssim s\,UC+2^a wT_w C$.
Subadditivity of the square root proves (8).

For the first dictionary retain all marked rows in the contracted
tests, at most $2pH$ occurrences before tests, with bases, active
columns, earlier operations and fixed alternatives. This specifies
$F$ in $k^{O(1)}H$ bits. For the second, fix singleton **bases and
alternatives**, and later and ordinary uniform alternatives. For each
corner on the fixed rows, retain only the current and earlier
unfixed copy rows. There are at most $2pw$ leaves per corner.
Listing up to $2^a$ corners requires the extra factor shown in (8).

Allow $2^a k^{O(1)}w$ bits for the second dictionary, using the slice
bound on each corner separately. At an individual later corner or
singleton corner the list of active columns determines the indices
for recombining the differences, and descriptions include the indices
themselves. Previously applied $T_w$ operators and ordinary averages
are deterministic. Apply (9) with additive allowance
$2^a k^{C+5}w$ for this dictionary. This accounts for $2^{a/2}$ per split.
The first dictionary can retain all rows together. No data-dependent lists of
chosen sample positions are passed to a later operation.

To iterate, apply (8) pointwise in all later alternatives. Move a
regular uniform integral outside the unprocessed empirical integrals
by linearity and fix its argument. In the two other branches update
$A\leftarrow T_H A$ and $C\leftarrow UC$ or $T_w C$ respectively,
extracting their scalar factors. This proves the claimed form by
induction. The simultaneous bounds apply to all these sections.
Even after $s^{p+1} 2^{O(p^2+p\log k)}$ crude outer costs the base
failure is negligible, apart from the separately integrated anchor
likelihood toll.

**Attack.** Replacing the deleted sum immediately by $H T_H F$
as in 59F would have discarded the empirical measure required in
(10). Moving $T_w$ outside the singleton average in the new bound
is also unsafe. Two singleton outcomes supported on different words
can give mean of maxima one and maximum of means one half. Counting
positions as distinct words would lose the conversion to uniform
measure in the next loop.


## Loop 3 · Charge the two factors and certify a common law

For ordered distinct tuples $I$ of length $n\le p$ with fresh copies
from any product base law we use
$$
 \sum_I\mathbb E\sup_{\rm free}
       \left(\sum_j|\Delta_I f_j|\right)^2
       \ \lesssim\ \big(N^\epsilon\sqrt{sW}\big)^n.             \tag{11}
$$
There are at most $p$ free rows, disjoint from $I$, of weight at
most $2pW$ in total, $W\ge1$. Arbitrary additional fixed rows are
allowed. The bound includes nonzero indicators by integrality.

Here are details for the larger address cost. Use 59F (20), with
literals of cost one, constants zero, Euclidean combination for
AND/OR and addition for XOR, allowing negations and simplifying
constants. The series/parallel witness and spectral polynomial in
59F Loop 4 give bounded sign approximants within $N^{-100p}$ at
degree $k^{O(1)}$ times that cost. In particular suppose each
simplified fixed test has cost at most $k^{C_0}N^\epsilon\sqrt s$
for fixed $C_0$. Contract it onto free leaves. Record the two
endpoint bits of each chain, or just the output with no free leaves.
There are $k^{O(1)}W$ bits over the tests, with total squared cost
at most $k^{O(1)}N^{2\epsilon}s$. Indeed the square at the top of a
chain with input cost $z$ is at least $z^2$ plus the squared cost
with input cost zero. Telescope, paying twice for the two endpoint
versions. Thus every parity sign on this record $G$ has a product
approximant of degree $k^{O(1)}N^\epsilon\sqrt{sW}$ by Cauchy, with
errors adding.

If $n_z$ is the signed multiplicity of record $z$ on the difference
cube, then for a uniform binary mask $\omega$,
$$
 \mathbb E_\omega|\Delta_I(-1)^{\omega\cdot G}|^2=\sum_z n_z^2,
 \qquad
 \mathbb E|\Delta_I f|^2=2^n\sum_{S\supseteq I}\|f_S\|_2^2.     \tag{12}
$$
The first identity is character orthogonality. The second uses the
orthogonal product decomposition by exact row support, since a
missing row kills a term and each marked centered factor doubles
its energy. Any free setting with a nonzero cell difference forces
a nonzero $n_z$. Use the first identity and the trivial $4^n$
bound on the square in (11), then the second on each sign.
Below the approximating degree count ordered tuples by its $n$th
power, above it pay at most $s^n$ times the negligible squared tail.
This proves (11), including the empty tuple directly.

### Costs of a branch

Let $r,m_0,c$ count regular, mixed and split pairs. Cauchy over
tuples, bases and common uniform alternatives gives a first square
summing the transformed support with weights $\prod_J h_i$, and a
second summing the transformed energy. Put thresholds $y$ on the
first and $x$ on the second, $0\le x\le y\le\gamma$. In either
square a top mean of capacity $L$ on a slot of bin exponent $d$
is replaced by a supremum for $d$ at or below its threshold,
and by $(D/L)U$ strictly above. Push all suprema inside averages
for upper bounds. Expand the low differences, fix their positions
and bases and count each by $s N^{-d}$. Their alternatives are free.
Retain the high differences. The resulting summed derivative cost
per retained slot is $N^\epsilon\sqrt{sN^y}$ or
$N^\epsilon\sqrt{sN^x}$ by (11), after dropping bin restrictions.

On the first side expand singleton differences and sum their weights
for $s^u$. At $y=\gamma$ leave them free. Otherwise union over $D^u$
settings for the singleton alternatives at fixed bases. On the energy
side the singleton alternatives remain integrated throughout, so
all $u$ differences are retained. In applying (11), low positions
and other free positions are fixed **before** summing retained tuples.
Fixed low bases can be integrated afterwards. This procedure uses
no common maximizer over the summed tuples.

Put $s=N^v$ temporarily, $G_1=(v+y)/2+\epsilon$ and
$G_2=(v+x)/2+\epsilon$. The following table gives **logarithms in
base $N$ of squared factors**, including their empirical multipliers
but before $D^{-1}$ per pair. In the two last rows replace the first
entry by $1+G_1$ if $d>y$. In the last row replace the second entry
by $1+G_2$ if $d>x$.

| contribution | support square | energy square |
|---|---:|---:|
| singleton | $v+{\bf1}_{y<\gamma}$ | $G_2$ |
| regular | $v+G_1$ | $v+G_2$ |
| mixed | $v+\gamma-d$ | $v+G_2$ |
| split | $v+\gamma-d$ | $v$ |

The split energy entry at low $d$ is $\log_N(w\,sN^{-d})=v$.
Thus even with a large singleton in the same term this square no
longer pays $\gamma-d$. This is the change from 59F (12).

Define $J_y(d)={\bf1}_{y<d}(2-v-2\gamma+2d+y+2\epsilon)$ and
$J_x(d)={\bf1}_{x<d}(2-v+x+2\epsilon)$. Including (6) and the
collision probabilities, the four-times exponents are
$$
\begin{aligned}
 U_1&=3v+x+2\epsilon-2+2{\bf1}_{y<\gamma},\\
 R_1&=6v+x+y+4\epsilon-4,\\
 M_1(d)&=5v+2\gamma-2d+x+2\epsilon-4+J_y(d),\\
 C_1(d)&=4v+2\gamma-2d-4+J_y(d)+J_x(d).
\end{aligned}                                                   \tag{13}
$$
Add $4b(v-1)+4e_0$ for larger blocks. This is nonpositive since
$v<2/3$. The bound for each choice of thresholds is on the same
nonnegative branch with its bins fixed. We may average the logarithms
for one common law, skipping zero branches.

### Rational witness

Here is an integer recurrence specifying the whole certificate.
Use units $10^{-5}$ for exponents, with $o=100000$, $V=62220$,
$G=24440$, $E=2$, and $B_*=10^7$ units of mass in each marginal.
Maintain masses $f_x,f_y$ and unnormalized first moments $m_x,m_y$,
initially zero. At $t=0,100,\ldots,24400$ compute
$$
\begin{aligned}
 c_x&=2o-V+2E,\qquad c_y=c_x-2G+2t,\\
 S_t&=(4o-4V-2G+2t)B_*-c_x f_x-m_x-c_y f_y-m_y.
\end{aligned}                                                   \tag{14}
$$
If $f_x<B_*$ put $\min(B_*-f_x,\lfloor S_t/(c_x+t)\rfloor)$
units on $x=t/o$. Otherwise put
$\min(530000-f_y,\lfloor S_t/(c_y+t)\rfloor)$ on $y=t/o$.
Update the corresponding mass and moment by the addition and
$t$ times the addition. At the end complete $y$ at $\gamma$.
The respective pre-completion mass and moment pairs are
$(10000000,24079134500)$ and $(530000,11155964800)$.
The first marginal ends at $0.190$, the second starts at $0.191$
and its last nonterminal atom is at $0.232$. Draw independently.

For a direct finite verification, between consecutive atoms the
averaged mixed and split prices have slope $-2+2\Pr(y<d)\le0$.
It suffices to check ties and right limits, excluding the right
limit at the cap. Equation (14) allocates exactly from the available
split slack immediately to the right. The separate factor replay
at all 467 endpoints and limits gives, in order in (13),
$$
 2o B_*\,\left(\mathbb E U_1,\mathbb E R_1,
           \max_d^*\mathbb E M_1(d),\max_d^*\mathbb E C_1(d)\right)
   =(-6561731000,-76201400,-752161731000,-744).                 \tag{15}
$$
The stars include one-sided limits. The half-step evaluation in the
replay subtracts the exact affine change back to each right limit.

**Attack.** Changing the split energy capacity back to $H$ while
keeping the law gives positive four-times price
$126070080860/(oB_*)$ already at $d=10^{-5}$.
Replacing $w$ by $H$ in the high-slot conversion alone misses the
compensating change to the low-slot price. The replay varies $w$'s
exponent independently of both $d$ and $\gamma$ in the factor identity.
No optimality is claimed for this new family.

### Remainder and discount

Let $a_1$ count high mixed and split slots on the first side,
$a_2$ high split slots on the second. The coefficient of the size
exponent in four-times units at fixed bins, $H,\epsilon$ and law is
$$
    3u+6r+5m_0+4c-a_1-a_2+4b\ \ge a.                            \tag{16}
$$
So (3) saves at least $8pa$ bits. The explicit cost from (6) and
(8) is $a(u+c)/2$ bits, at most $ap/2$. This leaves room for
$O(a\log k)$, floors, and at $a=p$ even the $8s$ individual cells.
The small errors in (6) are negligible after crude tuple and branch
counts, or may be summed directly before (8).

Each uniform alternative changed to a fresh base draw costs at most
$(1-t)^{-1}$ before the corresponding square root. Including anchors,
the total power is at most
$$
       \ell+\tfrac12(r+a_1+u+r+m_0+a_2)\le a.                   \tag{17}
$$
This includes the empirical failure term, which needs only anchors.
Integrate at $a=p$ through $1-N^{-4}$ against
$(1-t)^{p-1}/(p-1)!$ at cost $\le4\ln N$. On the remaining tail
use $8s^{p+1}2^p N^{-4p}$ before changes of measure. All positive
Taylor orders sum to $o(1)$, proving $K\le 2^{O(\sqrt k)}$ by (4).


## Loop 4 · Remove long affine subtrees and return to protocols

For every fixed payload and hole filling allow up to
$R=\lfloor N^{1/16}\rfloor$ disjoint subtrees whose functions of the
raw address bits are affine over $\mathbb F_2$. These subtrees can
depend on the filling. Require the cost bound preceding (12) on the
remaining simplified test for every constant substitution there.
We still charge **all** the original address leaves in $s$. No
separate condition is imposed on paths inside the selected subtrees.

Over the $q$ chosen tests take the binary span of the linear parts,
of dimension at most $qR$. First project away the original heavy rows.
Whenever a nonzero projected combination touches at most
$L_*=\lfloor N^{313/1000}\rfloor$ rows, declare its entire remaining
support heavy and project again. Each step drops the dimension, so
the enlarged set fits $n_0$ in Loop 1. Apply (4) to the **original**
cells using this set. Condition on the common uniform heavy values.
Take a basis of the remaining projected span and write $Z(X)$ for
its vector of $b_*\le qR$ parities. The constants from the heavy
values are known. Every nonzero combination of these basis forms
touches more than $L_*$ light rows.

We use a domain for which under either label each nontrivial raw
word parity sign has mean of magnitude $\le1/2$. For a random table
on all words choose $D/2$ words uniformly from each label, possible
with probability $1-o(1)$ by variance. Conditional on availability,
each selected fiber separately is a uniform subset of the full
cube by symmetry. For one parity the variance of its mean is at
most $2/D$ by sampling without replacement, so a variance union over
all $N-1$ parities alone would be insufficient. Instead take an
independent Bernoulli sample of rate $1/4$ and condition its size
to be $N/4$ (a mode, of probability at least $1/(N+1)$). The
exponential moment for independent bounded summands gives
$\exp(-\Omega(N))$ failure for a deviation $>N/8$ in the signed
sum. Union over the two labels and all parities. Conditional on
the union domain the selected labels are uniform balanced, as
required in Loops 1–3. Thus with high probability there exists
one domain satisfying all the requirements.

Fix the light product law for a particular cell at $t=1$. For
a nonzero character $\chi=(-1)^{\omega\cdot Z}$ on the checks let
$n>L_*$ count its nonzero rows. Expanding each row parity sign
as mean plus centered part, its squared mass in row degrees $\le d_0$
is at most
$$
          \sum_{i=0}^{d_0}\binom ni\,4^{-(n-i)}
                \le 2^{-\Omega(n)},\qquad
     d_0=k^{O(1)}N^\epsilon\sqrt s=o(L_*).                     \tag{18}
$$
Indeed $\log n\le k$ and $k d_0=o(L_*)$. This argument works at
nonuniform product laws without imposing any independence among the
checks themselves.

For each candidate value $z$ of $Z$ replace all selected subtrees
in the tests by their indicated constants. Call the new cells
$f_{j,z}$. Equality of the $q$ answers to a column has a bounded
approximant $P_{j,z}$ of degree $\le d_0$, enlarging the polynomial
factor, with uniform error at most $N^{-90p}$, by multiplying
bounded bit approximants. Fourier expansion of the event $Z=z$,
(18) and Cauchy against $P_{j,z}$ give
$$
 \left|\sum_z\mathbb E[{\bf1}_{Z=z} f_{j,z}]
                    -2^{-b_*}\sum_z\mathbb E f_{j,z}\right|
     \le 2N^{-90p}+2^{b_*}2^{-\Omega(L_*)}.                    \tag{19}
$$
Approximate **before** expanding the event. The indicators sum to
one pointwise, so uniform approximation errors are paid once on
each side. Each nonconstant Fourier term for fixed $z$ costs at
most $2^{-\Omega(L_*)}$ before normalization. For every fixed $z$
the cells are disjoint, with the same slice and row budgets by
Loop 1, and the hypothesis gives (11). The light part of Loops
1–3 therefore bounds their sum over $j$ by $1+o(1)$ for the
original fixed labels $z(j)$. Average that estimate in (19).
Since $b_*=o(L_*)$, even summing the errors over $8s$ cells is
harmless. This proves the address extension.

**Attack.** Large individual supports do not guarantee (18). For
example two parities on almost identical rows can differ by a single
bit, which their pair reveals perfectly. Peeling is on the projected
span and is repeated after every deletion. Conversely a parity on
$s$ independent row bits has recursive cost $s$ and can be a single
removed subtree here. The new allowance is strictly larger even on
distinct rows. A large number of independent parity inputs to unrelated
nonlinear gates can still violate it.

### From projections to a count of leaves

In $U_m\diamond\mathrm{KW}_g$ each side has $m$ words. A raw answer
identifies a differing bit. Rejection is legal on equal row-label
vectors. Prune empty branches. Each raw leaf fixes an oriented literal
true for Alice. Each reject rectangle has a common name $j$ and gets
a positive payload bit $P_j$. Use OR at Alice splits and AND at Bob
splits. At every rectangle the resulting formula dominates the named
bit on Alice's side and is dominated by it on Bob's by induction.
Taking the same matrix on both sides gives the selector $P_{g^m(X)}$
with $T$ raw leaves.

Use the connected cut of 56F Loop 4, charging only raw leaves.
At budget $s$ it gives at most $\max(1,12T/s)$ pieces with at most
two child holes each. Indeed the over-budget tree has fewer than
$T/s$ terminals when nonempty, and fewer forks. Isolate terminals
and forks, detach terminal children, and greedily group unary chains
with their side subtrees. Consecutive groups have combined side
weight over budget and there are at most twice as many chains as
terminals. This also covers zero-weight fringes.

Fix the address, tie copies of the requested bit and split the
other bits by piece. Positivity in payloads preserves the answer
between the two coherent extreme assignments. At a deepest piece
whose output sets at requested bit zero and one are disjoint, the
children admit common outputs, simultaneously feasible with either
value by independence of private variables. This gives a clipping
equal to the requested bit. More generally the address extension
applies whenever one of these clippings is a signed projection of
the requested bit at every address, including signed trees preserving
the answer under this split. Both polarities were included in (4).

Under a uniform name followed by independent rows on its fibers a
clipping hits with probability at most $2^{-m}K$. Four hole settings
per piece exclude the single-piece case for $m\ge k/4$ and imply
$$
                  T\ge 2^m s/(48K).                            \tag{20}
$$
For $m<k/4$ on the original domain program the payload to select
the first label and fix other rows. Counting at most
$2^{O(w\log k)}$ simplified binary trees of $w$ leaves on $k$ bits
gives $T=\Omega(N/\log k)$ with high probability. No union over
$m$ is used, since only the used rows enter the dictionaries.
This proves (1) also for binary communication depth via leaf count.
For arbitrary signed trees two outputs $H(P)$ and $H(P)\oplus P_j$
can cancel coherently and fail under splitting. Equation (19)
does not resolve that obstruction.


## Loop 5 · Cancel dense masks with translated address tests

Use the explicit 59F selector. Its inputs are two $N$-bit tables
$g,P$ and $k^2$ disjoint parity blocks of width
$w=\lfloor N/k^2\rfloor$. Their parities form $k$ words of $k$ bits
in a matrix $X$. Output $P_{g^k(X)}$. This is uniformly computable
in polynomial time on $n=2N+k^2 w=\Theta(N)$ bits.

Use a balanced $g$ on the **whole** cube from the common good set
below, of relative size $1-o(1)$ among balanced tables. Leave a
least-used variable live in each parity block, setting the rest to
zero. For any full binary basis formula of size $L$, its live address
count $T$ is at most $L/w$. Use the same connected cut, now with
$\lambda+2$ per live leaf, $\lambda=\lceil\log(2k^2+16)\rceil$, and
budget $S=\lfloor N/2^{80}\rfloor$. Count every clipping including
hole fillings. Their number $J$ satisfies
$$
  J\le 4\max(1,12(\lambda+2)T/S)
        =O(1+Lk^2\log k/N^2).                                  \tag{21}
$$
No payload subtrees are removed. It suffices for the hypothesis
below to hold for one such good table and one such cut. The common
good set can be fixed before the formula is chosen.

Write $P=\pi(Y)$ for any common bijection of the payload cube.
Let $Y$ and the matrix $X$ be independent uniform. For every clipping
$\nu$ write $f_\nu(X,Y)$ for its actual output at $\pi(Y)$. Set
$r=\lfloor k/16\rfloor$ and $1\le d\le\lfloor k/8\rfloor$.
Assume functions $A_\nu,b_\nu$ with
$$
\begin{aligned}
 A_\nu(X,Y)&=\bigoplus_{|S'|\le r}a_{\nu,S'}(Y)
                         \prod_{j\in S'}X_j,\\
 b_\nu(X,\cdot)&\text{ depends on at most }d\text{ coordinates of }Y,\\
 e_\nu(X)&=\Pr_Y[f_\nu(X,Y)\ne A_\nu(X,Y)\oplus b_\nu(X,Y)],
                    \qquad \mathbb E_X e_\nu(X)\le N^{-1/2}.
\end{aligned}                                                   \tag{22}
$$
The address bits are flattened in the monomials. The $a_{\nu,S'}$
are unrestricted Boolean functions, even unrelated across all
monomials. The sparse supports can vary arbitrarily with $X$.
The recoding is used in the analysis alone. Neither part of (22)
is required to have a small description.

### A table property for many translated evaluations

For any test on a clipping taking two fixed payloads and evaluating
at all translates of $X$ by sums of subsets of $r+1$ fixed directions
in $\mathbb F_2^{k^2}$, take the parity of the output differences.
For $i=1,\ldots,N$ allow random seeds independent of $X$ specifying
the payloads and directions. Write $D_i(X)$ for the probability of
one. A common choice of $g$ gives, whenever
$\sum_i\mathbb E_X D_i(X)\le V$,
$$
      \sum_i\max_c\mathbb E_{X\mid c}D_i(X)
                        \le 2N^{1/32} V^{63/64}.                \tag{23}
$$
Here $X\mid c$ has independent rows in the indicated fibers.

Indeed use 56F (4) at moment 64, with $k$ rows, domain size $N$,
$A=(2^{64}-65)k$ and $R_0=\lfloor N/(64(2^{64}-65))\rfloor$.
For a fixed event $E$ the bound is
$[2\exp(A^2/(2N)+2R_0 A/N)]^{1/64}\Pr_U(E)^{63/64}$.
After both payloads are fixed the two simplified binary trees,
their signs, constants and local leaf indices have descriptions of
at most $64S$ bits for large $k$. For example encode each in preorder
with node types, a gate from the 16 possibilities or a signed
variable index, and at most twice as many nodes as surviving
leaves after unary simplification, allowing a constant root.
Only $(r+1)k^2$ additional bits specify the translations. All
corners reuse these two trees. Thus the union over descriptions
costs $2^{64S+O(k^3)}$, much smaller than $2^{R_0}/(N+1)$.
Move the maximum inside the seed average, use concavity and then
Hölder over $N$ indices, adding $N^{1/64}$ to the multiplier.
This proves (23). It covers tests specified after seeing $g$.

### Which sparse variables can be seen?

Use payloads $\pi(Y),\pi(Y\oplus e_i)$, where $e_i$ here denotes a
unit vector, and independent uniform address directions $v_j$.
If $\partial_i$ denotes the XOR difference in $Y_i$, take
$$
 D_{\nu i}(X)=\Pr_{Y,v}\left[
    \bigoplus_{S'\subseteq[r+1]}
       \partial_i f_\nu\left(X+\sum_{j\in S'}v_j,Y\right)=1\right].
                                                                    \tag{24}
$$
Each address difference drops degree by at least one, so the
contribution of $A_\nu$ vanishes identically. This holds even
with repeated corners. Put $I_{\nu i}(X)=\Pr_Y[\partial_i b_\nu=1]$,
$\bar e_\nu=\mathbb E_X e_\nu(X)$, and
$u_{\nu i}=\mathbb E_X I_{\nu i}(X)+2\bar e_\nu$. With $B=2^{r+1}$,
$$
\begin{aligned}
 I_{\nu i}(X)&\le D_{\nu i}(X)+2 e_\nu(X)+(B-1)u_{\nu i},\\
 \sum_i\mathbb E_X D_{\nu i}(X)&\le B(d+2N\bar e_\nu)
                           = O(N^{9/16}).
\end{aligned}                                                     \tag{25}
$$
For the first bound, a change of $b_\nu$ at the origin forces a hit
unless an endpoint error occurs there or another corner contributes
a residual change. Each other corner is uniform for fixed $X$.
For the second, average over the origin too and union over all
corners. Joint independence of corners is unnecessary.

Let $\theta=2^{-d-1}$ and $\tau=1/(32k)$. Put in a common set $H_*$
every coordinate with $B u_{\nu i}>\theta$ for some clipping.
For each $X$ let $W_X$ consist of the coordinates outside this set
which are essential in some $b_\nu(X,\cdot)$ and satisfy
$D_{\nu i}(X)\ge\theta$ for that same clipping. Thus
$|W_X|\le a=Jd$. Add to $H_*$ every coordinate having
$\max_c\Pr_{X\mid c}(i\in W_X)\ge\tau$ and delete them from $W_X$.

Assume for contradiction $L\le N^{9/4}/k^5$, so
$J=O(N^{1/4}\log k/k^3)$. By (23) and (25) the **two** heavy counts
are at most
$$
 O\big(J\theta^{-1}N^{9/16}\big),\qquad
 O\big(\tau^{-1}\theta^{-1}J N^{1/32}(N^{9/16})^{63/64}\big).
                                                                    \tag{26}
$$
Their exponents are $15/16$ and $983/1024$. More generally for
$J\le N^z k^{O(1)}$, $d\le h k$, $r\le \rho k$ and mean error
$\le N^{-\beta}$, $0<\beta\le1$, the respective exponents up to
polynomial factors in $k$ are $z+h+\rho+1-\beta$ and
$z+h+1/32+(63/64)(\rho+1-\beta)$. These are heavy-set conditions
only. The piece exponent $z$ and junta exponent $h$ are independent.
In particular $|H_*|=o(N)$ here.

For each $\nu,X$ approximate $b_\nu$ by a function of
$H_*\cup W_X$. Any omitted essential variable has influence at least
$2^{1-d}=4\theta$ since one edge of its junta changes. By (25) its
influence is at most $2\theta+2e_\nu(X)$, hence at most $4e_\nu(X)$.
Resampling all omitted coordinates one by one under uniform $Y$
changes the answer with probability at most half the sum of their
influences. Taking the best deterministic prediction from the retained
coordinates costs no more than this randomized prediction. Thus
there exists a decoder given $Y_{H_*\cup W_X}$ and the $J$ dense
bits $A_\nu(X,Y)$ with error
$$
 E(X)\le (1+2d)\sum_\nu e_\nu(X),\qquad
                  \mathbb E_X E(X)\le(1+2d)J N^{-1/2}.          \tag{27}
$$
Indeed compose these predicted clippings in the cut tree. If all
hole fillings agree with the actual outputs then bottom-up evaluation
is correct. The target is always $\pi(Y)_{g^k(X)}$.

**Attack.** Trying to charge a changing coordinate of the original
clipping by an ordinary flip still pays for every dense parity bit.
Estimating the translated event with independent syntax for every
corner would exceed the description budget. Treating the residual
as an exact junta after cancellation would also omit the other
corners and the two origin errors in (25).


## Loop 6 · Share the dense answers across a cube of requests

A single matrix still asks for $J$ dense bits. To avoid paying this
for each of the $N$ targets, draw $k$ independent arrays of
representatives. In array $t$, independently for each row $i$, draw
$x_{ti}^0,x_{ti}^1$ uniformly from the two respective label fibers.
For every name $c\in\mathbb F_2^k$ use the matrix
$$
      X^t(c)_i=x_{ti}^0+c_i(x_{ti}^1+x_{ti}^0).
                                                                    \tag{28}
$$
Addition is over $\mathbb F_2$. Each $X^t(c)$ has exactly the law
$X\mid c$. The different names in an array are highly dependent.
For fixed $Y$ the map $c\mapsto A_\nu(X^t(c),Y)$ has binary
polynomial degree at most $r$ after multilinearization. Reveal
its coefficients for all $t,\nu$, a message of length at most
$$
       M=kJ\sum_{j=0}^r\binom{k}{j}\ \le\ kJ N^{3/8}.            \tag{29}
$$
Indeed the sum is bounded by $16^k/15^{k-r}$ by the weighted
binomial expansion, and $16^{16}<2^6 15^{15}$. The receiver knows
the representatives. The message is only for an entropy inequality,
with no requirement that it be computed efficiently or by any
subtree. It can depend arbitrarily on $Y$.

### A mask with small missing load

Independently reveal the coordinates in $H_*$ and hide each other
coordinate of $Y$ independently with probability $\eta=1/(8a)$.
Write $U$ for the revealed set. For each fixed $c$ put
$p_i(c)=\Pr_{X\mid c}[i\in W_X]$, taking zero on $H_*$. We have
$p_i(c)\le\tau$ and $\sum_i p_i(c)\le a$. Conditional on the mask,
the probability a fresh representative misses at least one required
coordinate is at most $Z_c=\sum_{i\notin U}p_i(c)$. By independence
of the hidden positions and the exponential chord on $[0,1]$,
$$
 \Pr[Z_c\ge1/2]\le
 \exp\!\left(\frac{-1/2+(\exp(1)-1)\eta a}{\tau}\right)
                        \le \exp(-8k).                         \tag{30}
$$
Thus except with probability $\exp(-8k)+2^{-k}$ there is a visible
support for this name among the $k$ independent arrays. Use the
first such support, with selection depending only on the mask and
representatives. A union bound over their errors from (27) suffices
even though selection can bias the distribution of $X$.

Let $\mathcal R$ comprise the representatives and mask. From
$\mathcal R,Y_U$ and the message we have predictions for all payload
bits. Their mean error over targets and all randomness satisfies
$$
   \bar e\le \exp(-8k)+2^{-k}+k(1+2d)J N^{-1/2}.                \tag{31}
$$
Indeed the mixture over uniform $c$ of $X\mid c$ is uniform since
$g$ is balanced. The predictions use the dense answers **exactly**.
We never condition the error bound on a particular message value.

Since $\mathcal R$ is independent of the payload and $\pi$ is a
bijection, binary entropy subadditivity and concavity give
$$
 N=H(P\mid\mathcal R)
   \le N-\eta(N-|H_*|)+M+N H_2(\bar e).                         \tag{32}
$$
For example encode the error bit relative to each prediction, after
revealing the message and $Y_U$. This proves the inequality without
assuming independence among the targets. But $M/(N\eta)\le
8k d J^2 N^{-5/8}=o(1)$ and
$H_2(\bar e)/\eta=O(k^4 J^2 N^{-1/2}+k^2 J/N)=o(1)$ by (21)
under the assumed cap. For this last bound use monotonicity at the
upper bound in (31), whose inverse has log at most $k$.
This contradicts (32) and proves (2).

### The old obstruction and the new boundary

For the exact hostile clipping of 59F (31), take
$r_0=\lceil k/\log k\rceil$, $m_*=\lfloor N/k^4\rfloor$ distinct
squarefree degree-$r_0$ monomials on the $k^2$ address bits and
$$
       f(X,Y)=\bigoplus_{j=1}^{m_*}\pi(Y)_j\,m_j(X).             \tag{33}
$$
There are enough monomials by $\binom{k^2}{r_0}\ge(k^2/r_0)^{r_0}$.
Their address cost $r_0 m_*$ fits (21) for large $k$. A nonzero
difference of two prefix strings gives a polynomial with a surviving
top monomial. Fix all other variables and its full coefficient is
one, so the Hamming distance over addresses is at least $2^{-r_0}$
in relative units. For the prefix $Z$ of $\pi(Y)$, independence of
the input coordinates gives
$H(Z)\le\sum_i H(Z\mid Y_{-i})=\sum_i\Pr[Z(Y)\ne Z(Y+e_i)]$
by the chain rule. Thus ordinary flip mass is at least
$m_*2^{-r_0}=N^{1-o(1)}$ under **every** recoding.

In (22) instead take $A=f$ and $b=0$, since $r_0\le r$ eventually.
All tests (24) vanish identically and the whole table of dense
answers on (28) fits (29). Even replacing the coefficients by
arbitrary nonlinear functions of $Y$ preserves this conclusion.
The proof works with other sparse or dense pieces present and with
arbitrary gates above the cut. It also handles (33) XORed with
an address-dependent sparse part and the errors in (22).

**Attack.** A general family of dense affine forms in the payload
can have address degree $k^2$. Even a single monomial on $r+1$
address bits survives the corresponding coordinate differences in
(24). On the representative cube, a table of $N$ independent bits
indexed by $c$ needs $N$ bits to reveal exactly. For example
$c\mapsto \pi(Y)_c$ itself is such a table under uniform $Y$.
Thus neither step makes arbitrary address-dependent affine juntas
free. This is a limitation of the argument. It is not a construction
of a cheap formula for the selector. The result concerns low address
degree of an additive mask, with no bound on its payload degree.


## Replay and adversarial audit

The discovery checks used `gauge`, `recall` and `join`, the parity
and marginal examples in `spectre` and `margins`, binary rank from
`echelon`, and an exact `peak` certificate for the leading disclosure
constraints. All replay code is standalone standard-library Python.
From the report directory run

```sh
taskset -c 6 python3 probe_seam60f.py
taskset -c 6 python3 -O probe_seam60f.py
```

Both runs exit zero with empty stderr and byte-identical 723-byte
stdout of SHA-256
`f0e9a2230d5528d556baaab67f0cbdb8e025543ed763ff05b724b960454b65b1`.
The probe SHA-256 is
`e55fed0b69ca051b941603b1cc08007a48c46733ffc7514e386e01a962b4fd68`.

* The empirical checks cover 36,855 finite trims and 1,024 nested
  checks, with 84 strict changes under pooling before the energy
  maximum. The price grid compares independent factorizations for
  1,020 low, 1,104 intermediate and 504 high choices, allowing
  independent local capacities. The certificate checks every
  breakpoint of the common law. Discount minima in doubled bits at
  terminal orders 19 and 20 are 5,692 and 5,648 before suppressed
  factors, including the cost of retaining all later corners.
* The energy checks include each individual parity and exactly
  eight two-bit record examples missed by both single bits. Biased
  row projection is checked independently against weighted orthogonal
  coefficients. A rank-two span on five rows is tested for every
  choice of two distinct nonzero generators.
* All 4,096 ordered distances for the small quadratic evaluation
  code are checked individually. The three-bit permutation swaps
  6 and 7 and changes the low target bit. The tests check recoded
  edges, translated planes with repeated vertices, the conditional
  matrix law at every name, all three quadratic coefficients on
  representative cubes, and individual posterior pairs given a
  nonlinear message. There are 108 unequal choices of piece and
  junta exponents with the degree and error budgets varied too.

From the repository root the sampled audits are reproducible with

```sh
probe=rhofloor/sketches/blueprints/seam_60f_past_two_threshold_06212_and_dense_parity_b2/probe_seam60f.py
for seed in 60 160 260
do
  taskset -c 6 ./tools/mutate "$probe" --seed "$seed"
  taskset -c 6 ./tools/mutate "$probe" --seed "$seed" --check-opt
done
```

Each seed killed 4/4 sampled edits by exceptions in each mode.
There are 12 draws and 11 distinct edits per mode. The repeated
edit removes a negation in peeling. Some exception diagnostics
differ between modes. There were no surviving draws or timeouts.

The first targeted run exposed a silent replacement of the cubic
coefficient check by a quadratic coefficient that was always zero
in the original fixture. The revised family exercises all three
quadratic coefficients and compares them separately with products
of slopes. The final **48/48** targeted source substitutions raised
`ArithmeticError` in **both** modes, including the original survivor.
These covered both empirical heads and ordering, both strict thresholds,
independently changed costs, the final atom, right limits, half-bit
rounding, corner cost and likelihood powers, exact energy identities,
peeling, an individual distance edit, nonlinear target changes,
translated cancellation, representative coefficients, posterior
weights, hidden load, unequal exponents and the enlarged transfer
budget. These are finite regression checks. They do not certify
arbitrary changes or mechanically prove the asymptotic statements.
