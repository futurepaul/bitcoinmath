# Seam 59F · Keeping the exceptional differences

Stage 1 on `3fd5abf6a`. [Exact finite replay](probe_seam59f.py).
This is a proof proposal for independent review. Local inputs are
[58F](../seam_58f_beyond_three_fifths_universal_comp_and_unrestricted_b2/SEAM_REPORT.md)
and [56F](../seam_56f_beyond_halfk_universal_comp_and_unrestricted_b2_formulas/SEAM_REPORT.md).
Use binary logs, $N=2^k$, sufficiently large $k$, and variable occurrences
as leaves. All estimates on powers of $N$ have absolute constants unless
a fixed model parameter is indicated.

## Results

* **A.** With probability $1-o(1)$ over a uniform Boolean table $g$ on
  $k$ bits, simultaneously at **every** $m\ge1$, any deterministic
  $U_m\diamond\mathrm{KW}_g$ protocol with $T$ raw disagreement leaves has
  $$
              \log T\ \ge\ m+\frac{1553}{2500}k-O(\sqrt k).
                                                               \tag{1}
  $$
  The surplus coefficient is **0.6212**. A second difference estimate
  pays for a high exceptional position as a derivative. A separate
  threshold allows the first square to do this too. The exact optimum
  of the two-threshold inequalities below lies in $[0.62120,0.62121)$.
  That interval concerns these inequalities alone.
* **Address and scalar scope.** A recursive cost allows long XOR paths,
  even polynomial in the piece size. We give a signed scalar bank
  application with a bound on conflicting payload names or a splitting
  hypothesis. The universal result itself has no row-read restriction.
* **B.** On the explicit full-basis selector of 58F we replace pointwise
  fiber certificates by a test on **average approximation**, allowing
  an arbitrary common permutation of the payload cube. If the
  clippings on the specified cut have $d$-junta approximants in these
  coordinates with mean error $\le N^{-1/2}$ under each of two laws,
  $1\le d\le k/8$, then
  $$
       L=\Omega\left(\min\{N^{2+1/8},BN,
                    \sqrt{BN^3/(kd\log k)}\}\right).             \tag{2}
  $$
  Here $B$ prices frozen information. With **no freezing** there is
  just the uniform approximation condition and $L=\Omega(N^{2+1/8})$.
  Neither the approximants nor the permutation need small formulas.
  Loop 5 gives a more general criterion involving pairs of evaluations.
  Loop 6 gives an explicit parity obstruction to deriving the sparse
  tests by changing coordinates, even on one small address tree.

Equation (2) is structural. The proof leaves open unrestricted explicit
$B_2$ past $\omega(n^2/\log n)$, general scalar KRW, and $P\ne NP$.

## Loop 1 · Reduce to a common positive quantity

In the universal game each party has $m$ rows of $k$ bits. A raw answer
gives a differing bit. Rejection is also legal on equal vectors of
row labels. After pruning, any raw leaf rectangle fixes an oriented
literal true for Alice. Each reject rectangle has one common label
vector $j$, so put a fresh payload name $P_j$ there, reusing names for
equal vectors. Put OR at Alice splits and AND at Bob splits. Induction
shows that for every payload the formula at a rectangle dominates the
named bit on Alice's side and is dominated by it on Bob's. At the root
use the same matrix on both sides. This gives the selector
$P_{g^m(X)}$ using $T$ address leaves and positive payloads.

Set
$$
 v=1553/2500,\quad \gamma=2v-1=303/1250,\quad
 p=\lfloor\sqrt k\rfloor,\quad D=N/2,\quad
 s=2^{\lfloor vk\rfloor-32p},\quad H=2^{\lfloor\gamma k\rfloor}.
                                                               \tag{3}
$$
On a fixed domain of $D$ words take uniform balanced signs $g$. Write
$U$ for uniform on that domain. Given a label vector $z$ the rows are
independent with densities $1+z_i g$ relative to $U$. A clipping is
a tree with at most $s$ address occurrences and constants in its holes.
For now it is De Morgan. Use local names for used rows and write $h_i$
for row multiplicities, heavy if $h_i>H$.

Here is the precise reduction imported from 58F Loops 1–3. We detail
the dependence on parameters and the order of operations since the
changed estimates need the actual differences, even inside averages.

1. Look for identities on the whole payload cube of the form $P_j$
   (also $1-P_j$ for signed trees). For $w>0$ live address leaves the
   binary skeleton with its unary chains has $2w-1$ nodes. Two endpoint
   bits for each chain determine all outputs. The number of distinct
   projected **indices** is at most $4w-2$ by independence, or one at
   $w=0$. Use $q_0=64(p+1)k$ random payload tests, giving the indices
   independent columns. Include complements when required. The disjoint
   cells $f_j$ test equality of the output vector to the columns,
   with polarity included in $j$. These cells cover projections.
   There are at most $8s$ cells. On every slice varying at most $p$
   rows of total weight $w$, at most $128\max(1,w)$ cells occur for
   a suitable choice of tests. Indeed $128w$ hits give $64w$ distinct
   indices. Guess the contracted tests in $8q_0w$ bits and those
   indices, polarities and witnesses in at most $(p+2)k\,64w$ bits.
   Each column guess costs $q_0$ independent bits. The sum of failure
   bounds over $w\ge1$ plus $O(s^2)2^{-q_0}$ for equal or opposite
   columns is below one. At weight zero use disjointness.
2. Pick a maximizing $z(j)$ for each cell. Apply 56F (4) to each cell
   at **fixed light inputs**, with $r=\lfloor s/H\rfloor$,
   $A=(2^p-p-1)r$, $R_0=\lfloor D/A\rfloor$. This relative event bound
   is $[2\exp(A^2/(2D)+2R_0 A/D)]^{1/p}\Pr_U(E)^{1-1/p}$
   except on fewer than $2^{D-R_0}$ balanced tables per event.
   We have $A^2\le D$ and $R_0\gg sk^C$ for every fixed $C$ by
   $2v-\gamma=1$ and the discount in (3). Thus all simplified
   test descriptions, of length $s k^{O(1)}$, are covered with
   probability $1-o(1)$ under balance. Split at uniform probability
   $N^{-4}$, then integrate with the cell's light law. With heavy
   rows now uniform, let $P_j(t)$ denote cell probability with light
   densities $1+t z_i(j)g$. Then
   $$
     K=\sum_j\max_z\Pr_z(f_j=1)
        \le 2^{O(\sqrt k)}\sum_j P_j(1)+8sN^{-3}.               \tag{4}
   $$
3. Taylor expand the sum at zero through order $p-1$ with integral
   remainder. The constant term is at most one. At each positive
   order $a$ sum over ordered distinct light row tuples $I$. The
   kernel, with $\Delta$ replacement minus base in each indicated row,
   is
   $$
     \mathbb E_{X,Y}\prod_{i\in I}g(Y_i)\,\Delta_I F_I(X;Y),
     \qquad F_I=\sum_j f_j\prod_{i\in I} z_i(j).                 \tag{5}
   $$
   The $Y_i$ are independent uniform words and missing replacements
   vanish by balance. At zero the bases are common. In the remainder
   $a=p$, take one signed cell at a time with its own base law at
   $0\le t<1$.

Suppress $k^{O(a)}$ by $\lesssim$. Group the $Y$'s by exact equality
with $u$ singleton slots $J$, $l$ pairs and $b$ slots in $e$ larger
blocks. Thus $a=u+2l+b$ and $3e\le b$. Pay $D^{-l-b+e}$ and give
blocks independent uniform words subject to a distinctness indicator.
For singleton replacements with their exclusions, 58F (3) bounds the
absolute signed expectation by
$$
 \lesssim 2^{au/2}D^{-u/2}\prod_{i\in J}\sqrt{h_i}\,
       \left(\mathbb E_{Y_J}|\Delta_I F_I|^2\right)^{1/2}
       +N^{-10p}.                                               \tag{6}
$$
Here and below the no-singleton case uses the absolute value. For
clarity, coloring words independently into $u$ colors enforces the
exclusions between singleton slots after averaging and multiplying by
$u^u$. Exclude the other fixed words separately. Contract in increasing
$h_i$ order. Conditional on earlier colors' signs, each signed sum has
a subgaussian bound with multiplier $2^{a/2}k^C\sqrt{h_i/D}$ on its
uniform RMS. The descriptions for the first slots through $i$ cost
$2^a k^{O(1)}h_i$ bits, retaining all later corners and all active
columns with their signs by item 1. This absorbs the dictionary union
by increasing $C$. As in 58F, failure $\le\exp(-k^4)$ before conditioning
on balance allows the additive term by Markov over colorings. Neither
label selection nor the choice of columns is conditioned on in the
sign bound.

Expand the larger blocks at cost $\lesssim s^b$ and one anchor of
each pair. A replaced anchor's new word becomes its base at cost
$(1-t)^{-1}$ and its copy uses that word. An unreplaced anchor costs
at most $s$ choices and supplies a uniform copy alternative. After
these expansions use the positive majorant
$$
    B_L=\sum_j|\Delta_L f_j|\le 2^{|L|},
    \qquad L=J\cup\{\text{copy positions}\}.                    \tag{7}
$$
For the remainder take just its one cell. This removes the anchor
coefficients before enlarging sums. Replaced anchors integrate against
the empirical counting measure $M$ of the available light bases,
enlarging by positivity. For one alternative at a time, 58F (4) gives
$$
     MB\le 4s\,UB+k^{O(1)}H A_H B,\qquad B\ge0,                 \tag{8}
$$
where $A_H$ averages the $H$ largest entries at **distinct words**.
For a fixed section remove those entries. On the residual an exponential
moment at the reciprocal maximum gives the first term plus
$k^C H$ times the residual maximum except with probability $e^{-k^C H}$.
The maximum multiplicity is at most $k^5$ except with probability
$\le D(2s/D)^{k^5}$. Descriptions with all singleton and copy rows
retained use $k^{O(1)}H$ bits, including previously applied deterministic
averages and the singleton norm. This is simultaneous on sections for
the current tree and law. Even $s^{p+1}2^{O(p\log p)}$ times the
failure terms is negligible. No independence of $M$ and the section
was used.

In each branch let $r$ pairs take the regular uniform term and $c=l-r$
take the exceptional term. Apart from the charges already listed,
we pay $s^r H^c$. We sum $\prod_{i\in J}\sqrt{h_i}$ times nested
$A_H$ applied to the singleton RMS of (7), integrated over bases and
regular alternatives. Uniform averaging can be moved out through
$A_H$ by convexity. Bin each exceptional position by
$2^{j_i}\le h_i<2^{j_i+1}$ and put $\delta_i=j_i/k\le\gamma$.

**Attack.** A cellwise absolute value before (6) can cost the number
of cells. Enlarging the anchor sum before (7) can change the integrand.
Neither operation is needed. The branch just obtained, with bins fixed
but **positions still summed**, is common to all subsequent thresholds.

## Loop 2 · Charge a large bin as a derivative in either square

Use the following two estimates for ordered tuples $I$ of length $n\le p$
and fresh copies from the base laws. With $\le p$ other free rows of
total weight $\le 2p W$, $W\ge1$, we have
$$
 \sum_I\mathbb E B_I^2\lesssim s^{n/2},\qquad
 \sum_I\mathbb E\sup_{\rm free} B_I^2\lesssim(sW)^{n/2}.          \tag{9}
$$
The second estimate also bounds the sum of probabilities that the
supremum is positive, since the differences are integers. Arbitrary
fixed rows are allowed. To recall the proof of 58F (5)–(6), orthogonal
row decomposition gives
$\mathbb E|\Delta_I f|^2=2^n\sum_{S\supseteq I}\|f_S\|_2^2$.
Bounded polynomial approximants of error $N^{-100p}$ and degree
$k^{O(1)}\sqrt s$ for the cell equalities suffice for the first bound.
Sum squared masses using disjointness and at most $2^n$ active cells
per difference cube. The tails cost at most $8s\,2^{O(n)}s^n N^{-200p}$.
For free rows, contract the tests onto their leaves. The record of
chain endpoints has $O(q_0(1+pW))$ bits of total formula size
$O(q_0s)$. A nonzero difference for any setting implies nonzero
signed corner counts for this record. The mean squared difference
of a random parity sign on the record is the sum of those counts
squared. Products of the bounded endpoint sign approximants have
degree $k^{O(1)}\sqrt{sW}$ by Cauchy, and their errors add. Apply
the same row identity and use $B_I^2\le4^n$. Loop 4 details the
address cost needed for both bounds.

Choose **two** cutoffs $0\le x\le y\le\gamma$. Write $L_0,M_0,H_0$
for exceptional slots with $\delta\le x$, $x<\delta\le y$, and
$y<\delta$, respectively. Let their counts be $l_0,m_0,h_0$.
Use $n_i=sN^{-\delta_i}$ as an upper bound on choices at slot $i$.
Keep the remaining derivative indices unsummed for the next steps.

* Expand just the $L_0$ differences by triangle inequality. Sum their
  positions at cost $\prod_{L_0}n_i$ and condition on their bases.
  Take suprema over their alternatives. A missing alternative is a
  constant section.
* For each $H_0$ use $A_H B\le(D/H)UB$ **outside both squares**.
  These are uniform alternatives, with the differences retained.
  Move uniform averages out by convexity, also through any remaining
  top averages or suprema.
* On the $M_0$ slots bound a squared average by
  $(A_H B)^2\le(D/H)U B^2$. Thus only the second square pays this
  cost. Suprema can always be pushed inside averages for an upper
  bound. Keep these differences too.

For precision let $G$ be the nonnegative expression after taking the
$H_0$ uniforms outside and before squaring the remaining top averages,
with low differences expanded as above. More explicitly, for each
low corner one may take the remaining medium top averages of
$\sup_{L_0}(\mathbb E_{Y_J} B_{J,\mathrm{reg},M_0,H_0}^2)^{1/2}$
where the low corner values are the free arguments. This dominates
any original ordering by monotonicity. The $2^{l_0}$ corners fit
the suppressed factors. Apply Cauchy over the singleton,
regular, medium and high tuples, all remaining bases and the regular
and high alternatives. The first factor uses the indicator $G>0$
and the weights $\prod_J h_i$. The second uses $G^2$.

**First square.** Fix $J$ and $M_0$ positions and their bases.
A hit requires a regular-and-high difference after expanding all
singleton and medium rows. Leave medium and low rows free. When
$y=\gamma$ also leave all singleton rows free. Otherwise take a union
over at most $D^u$ choices for singleton alternatives, fixing the
selected corner values. In both cases the free weight is at most
$2pN^y$. Apply (9) to the $r+h_0$ remaining differences. Summing
$\prod_J h_i$ costs at most $s^u$. The bound for the first square is
$$
    s^u D^{u{\bf1}_{y<\gamma}}
       \prod_{i\in M_0}n_i\ (sN^y)^{(r+h_0)/2}.                 \tag{10}
$$
Here and in (11) the likelihood toll for fresh copies is listed
separately below.

**Second square.** Only low rows are free. Apply (9) on $u+r+m_0+h_0$
differences after the squared top-average inequality. This gives
$$
     (D/H)^{m_0}(sN^x)^{(u+r+m_0+h_0)/2}.                       \tag{11}
$$
In particular the same medium row is a free argument for the first
square and a derivative for the second. The same high row is a
derivative for both. In (10) the tuple constraints avoid the fixed
positions. In (11) one drops any bin restrictions on the summed
derivatives by positivity. No maximizer is moved out of a sum.

**Attack.** Paying $D/H$ just once *inside* a square while using a
high derivative in both squares would omit a square root of $D/H$.
In (10) the alternatives for those derivatives must already be
integrated. Also one cannot simply set $y=x$ and still leave large
singleton alternatives free at weight $N^x$. The union in (10) is
a real cost. These two mistakes both overstate the gain.

Use nominal $s=N^v$ in exponents for now. Put $C=2-v-2\gamma$.
Combining (6)–(11), the exponent of the branch in base $N$,
**multiplied by four**, is at most
$$
\begin{split}
 4E(x,y)={}&4b(v-1)+4e\\
 &+u(3v+x-2+2{\bf1}_{y<\gamma})+r(6v+x+y-4)\\
 &+\sum_{i=1}^c\left[4(v+\gamma-1-\delta_i)
    +{\bf1}_{x<\delta_i}(C+2\delta_i+x)
    +{\bf1}_{y<\delta_i}(C+2\delta_i+y)\right].
\end{split}                                                     \tag{12}
$$
Indeed an exceptional pair pays $H/D$ and initially $n_i$. In
either square changing a counted slot to a derivative costs
$2(1-\gamma)-2(v-\delta_i)+v+z$ in these units at threshold $z$.
This gives exactly the jump in (12). All floors and bin choices fit
in $k^{O(a)}$. Coloring still costs $2^{au/2}$ and only the remainder
pays up to $8s$ for the cells.

At time $t<1$ every uniform alternative used in (9) can be replaced
by a fresh base draw for a factor $(1-t)^{-1}$. Including anchors,
the total power lost is at most
$l+r+h_0+(m_0+u)/2\le p$.
This suffices also for the empirical failure terms. Integrate up to
$1-N^{-4}$ against $(1-t)^{p-1}/(p-1)!$ at cost at most $4\ln N$.
On the omitted tail use the original derivative bound
$8s^{p+1}2^p$ times integrated weight at most $N^{-4p}$.

## Loop 3 · Joint threshold law and its sharp limit

Every estimate (12) bounds the **same** branch. Average the logs
of those bounds, skipping zero branches. If $\mu$ is the sum of
the marginal laws of $x,y$, define $F(d)=\mu([0,d))$ and
$M(d)=\int_{[0,d)}z\,d\mu(z)$. The exceptional condition at $d>0$ is
$$
   (C+2d)F(d)+M(d)\le4(1-v-\gamma+d).
                                                               \tag{13}
$$
At zero the cost is strictly negative. The extremal cumulative mass
for $0<d\le\gamma$ before truncation is
$$
     F_*(d)=2-\frac{2v}{C^{1/3}(C+3d)^{2/3}}.
                                                               \tag{14}
$$
Its atom at zero is $4(1-v-\gamma)/C$. Equality at the right
limit of zero and $(C+3d)F_*'=4-2F_*$ give equality in (13).
There is no atom at a positive interior point of (14).

Choose $q=13/250$. Let $t_0,t_q$ be where $F_*$ reaches $1,1+q$,
respectively. Explicitly,
$$
   (1-j)^3 C(C+3t_j)^2=(2v)^3,\qquad j=0,q.
                                                               \tag{15}
$$
Give $x$ the first unit of this measure, including the atom, and
$y$ the next $q$ units followed by an atom of mass $1-q$ at
$\gamma$. They can be sampled independently since $x\le t_0\le y$.
Use the same pair for every bin of the branch. For $d>t_q$ up to and
including $\gamma$, the left side of (13) grows at rate $2(1+q)<4$.
The final atom is excluded by the strict comparison. Hence (13) holds
for all bins. Evaluation at the two stopping points gives
$$
\begin{split}
 \mathbb E x&=2t_0-3v-2\gamma+2,\\
 \mathbb E(x+y)&=2t_q-3v-2\gamma+2-q(C+2t_q)+(1-q)\gamma .
\end{split}                                                     \tag{16}
$$
Integer comparisons in (15) give
$190204<10^6 t_0<190205$ and $230919<10^6 t_q<230920$.
Consequently the margins in the singleton and regular inequalities
are respectively
$$
  2-3v-\mathbb E x-2q>39/100000,\qquad
  4-6v-\mathbb E(x+y)>107/1562500.                              \tag{17}
$$
The larger blocks are safe since $v<2/3$. Holding the law and
$\gamma$ fixed, the slope of (12) as a function of the size exponent
is $4b+3u+6r+4l_0+3m_0+2h_0\ge a$. Thus (3) saves at least $8ap$
bits. This absorbs $au/2$, $O(a\log k)$ and at $a=p$ even the
additional $vk+3$ bits. The likelihood integral is uniform in
$x,y$, so this averaging can be performed before integrating. The Taylor
sum is at most $1+o(1)$ and (4) proves $K\le 2^{O(\sqrt k)}$.

### A converse for these prices

Consider exactly the requirement that one threshold law make the
average of every individual coefficient in (12) nonpositive. This
converse is for the common law. It does not assume an optimizer
exists for a game with infinitely many actions.

By integration by parts, (13) is
$(C+3d)F(d)-\int_0^d F(z)\,dz\le4(1-v-\gamma+d)$.
Subtract the equality for (14). The integral of the positive part
of $F-F_*$ has almost-everywhere derivative at most itself divided by $C$, and starts
at zero. Hence $F\le F_*$ pointwise, including left limits. In
particular the smallest possible $\mathbb E x$ is given by the
first unit in (16). The singleton inequality therefore implies
$$
     \Pr[y<\gamma]\le\gamma-t_0,\qquad
     F(d)\le\min(F_*(d),1+\gamma-t_0)\quad(0<d\le\gamma).        \tag{18}
$$
For fixed allowed mass $q$ below the cap for $y$, the least possible
$\mathbb E(x+y)=\int_0^\gamma(2-F(d))\,dd$ is (16) whenever
$t_q<\gamma$. Thus on the indicated interval the exact ceiling is
the largest $v$ with $6v+\mathbb E(x+y)\le4$ in (16) at
$q=\gamma-t_0$. The construction achieves both bounds. Throughout
$[0.62120,0.62121]$, (15) gives $0.190<t_0<0.191$ and
$0.230<t_{\gamma-t_0}<0.232$ by substitution of the interval
endpoints (or direct interval arithmetic).

At $v=62121/100000$ one has $190247<10^6t_0<190248$. Even allowing
$q=52173/10^6$ gives $231108<10^6t_q<231109$, and
$6v+\mathbb E(x+y)-4>11486311/500000000000$. Larger $v$ or
$\gamma\ge 2v-1$ cannot restore feasibility. To pass from larger
parameters to smaller ones, clip both thresholds at the smaller
$\gamma$ and keep only bins in its range. The strict jumps for these
bins do not change, the singleton union can only get cheaper, and
the slopes in $v,\gamma$ are nonnegative for each type. This proves
the claimed interval for the ceiling.

**Attack.** Holding $y=\gamma$ forces $q=0$ and loses the second
line of (17) at the proposed $v$. Maximizing separately by bin would
also fail to give a law for mixed branches. For comparison, 58F's
unchanged single-threshold price forces
$\Pr[x<d]\le2(1-v-\gamma+d)/(1-\gamma)$, hence
$\mathbb E x\ge\gamma^2/(1-\gamma)$ at $\gamma=2v-1$ by integration.
The 58F law attains it. Its regular inequality gives exactly
$(11-\sqrt{13})/12$. The new ceiling likewise concerns the displayed
estimates. It does not limit other interpolation arguments.

## Loop 4 · Protocols, long XOR paths and signed scalar banks

For the uniform unrestricted table on all $N$ words, with high
probability both fibers have at least $D/2$ words by variance.
Choose $D/2$ uniformly from each. Conditional on the union the signs
are uniform balanced by symmetry. Thus with high probability there is
one domain giving (4) for all the required trees at once. Only used
rows are named and no union over $m$ is taken.

Use the connected cut of 56F Loop 4 with budget $s$ on address leaves.
There are at most $\max(1,12T/s)$ pieces, each with at most two child
holes. Indeed the nodes over budget have fewer than $T/s$ terminals
and fewer forks. Isolate terminals and forks, detach terminal children,
and greedily group unary chains with their side subtrees. Consecutive
groups have combined weight over budget, giving at most $1+2w/s$
groups on side weight $w$ and at most twice as many chains as terminals.

At fixed address tie just the requested payload across pieces and
split all other variables by piece. Positivity sandwiches the answer
between the two coherent extremes, both the requested bit. At a
deepest piece whose two achievable output sets are disjoint for
the two bit values, each child has a common achievable output. These
are jointly feasible given either value, independently of the private
variables of that piece. Filling the holes gives a projection. For
signed trees satisfying the same splitting property this can also be
a complemented projection. We used both columns in item 1. Equivalently
one may apply a one-polarity estimate twice, paying **two** for signs.

Choose a uniform name followed by independent rows in the named fibers.
A clipping hits with probability $\le 2^{-m}K$ by summing over cells
of the requested index. With the conservative factor two for signs
and four hole settings, $m\ge k/4$ excludes one piece and gives
$$
                      T\ge 2^m s/(96K).                         \tag{19}
$$
For $m<k/4$ program the payload to select the first label and fix the
other rows on the original domain. There are $2^{O(w\log k)}$
simplified trees on $k$ bits of at most $w$ leaves in the finite
binary basis. Thus $T=\Omega(N/\log k)$ with high probability.
This proves (1), also for binary communication depth by leaf count.

### A sufficient address condition with no path length bound

On each clipping after fixing a payload test, simplify constants,
absorbing negations. Give literals cost one and constants zero. Use
the following recursion for essential binary gates on child costs
$a,b$, including input and output negations:
$$
   W_{\rm AND/OR}=\sqrt{a^2+b^2},\qquad W_{\rm XOR}=a+b.
                                                               \tag{20}
$$
Require $W\le k^{C_0}\sqrt s$ for some fixed $C_0$ on the simplified
clipping for **every** constant payload and hole filling. This
suffices for (4) and (9) without a separate chain-endpoint assumption.

Here is a verification for arbitrary nesting. As in 56F Loop 1 use
series/parallel networks of available literal edges with conductances.
Construct networks for both signs of each subtree. The true case
admits unit flow of energy at most its cost, the false case unit
terminal drop constant across available edges of energy at most its
cost. For AND in series multiply conductances by $W/a,W/b$, so flow
energies add to $(a^2+b^2)/W$ and a false child alone can carry the
drop for cost $W$. For OR in parallel use $a/W,b/W$, routing the
flow through one true child or combining false drops. XOR uses
$(A\land\neg B)\lor(\neg A\land B)$ without scaling. On a true
input one path suffices. On a false input each path has one false
operand and those operands come one from **each** child. The two
drop energies therefore add to at most $a+b$. Flipping one operand
handles XNOR. The network need only be finite.

For completeness let $W\ge1$. Add an available terminal edge with
conductance $\alpha=1/(4W)$ and coordinate vector $e$. For incidence
matrix $B$ with columns scaled by the square roots of conductances,
availability projection $A$ and projection $\Pi$ onto $\ker B$,
put $M=A\Pi A$. In the true case a closed flow normalized to entry
one on the extra edge gives a one-eigenvector of squared norm
$\le1+\alpha W$. In the false case $u=B^\top\phi/\sqrt\alpha$
for the potential witness has $Au=e$, $\Pi u=0$ and
$\|u\|^2\le1+4W^2$. Hence
$|\langle e,z\rangle|^2\le(1+4W^2)\langle z,(1-M)z\rangle$
by Cauchy on $(1-\Pi)Az$. The spectral mass of $e$ at one is
at least $4/5$ in the true case. In the false case it is zero
and $\sum_{\lambda<1}\|e_\lambda\|^2/(1-\lambda)\le1+4W^2$
by testing $z_\lambda=e_\lambda/(1-\lambda)$.
With $n=\lceil8\sqrt{1+4W^2}\rceil$, the bounded polynomial
$(1-T_n(2z-1))/(2n^2(1-z))$ equals one at one and lies in $[0,1]$
on $[0,1]$ by the sine multiple-angle bound. Its expectation at $e$
is at most $1/64$ in the false case. Binomial majority amplification
on $O(pk)$ trials gives the bounded approximant at degree
$k^{O(1)}W$ because each entry of $M$ has degree at most two.

Cell equality combines the $q_0$ tests with signs and AND. For (9)
fix each test first, contract its simplified tree onto the free rows,
and keep two versions of every unary chain with the input fixed.
The sum of squared costs of the disjoint side subtrees can be
smaller than the squared cost of an XOR chain. Instead, give the **whole
chain with its side subtrees** its cost with the chain input of cost
zero. The squared cost of the original chain with lower input of
cost $z$ is at least this square plus $z^2$, inductively by (20).
Telescope on the contracted tree. The sum of squared endpoint costs
is thus at most $2W^2$ per test. This proves the degree bound for
the parity of the record by Cauchy. Simplifying fixed rows can
only decrease the costs. Descriptions in (6) and (8) still use
the original binary trees.

An XOR spine with $\lfloor\sqrt s/2\rfloor$ literal siblings above
a De Morgan subtree of $\lfloor s/2\rfloor$ leaves satisfies (20)
and has far more than logarithmically many XOR ancestors. Conversely
parity of $s$ independent bits has cost $s$ and sign orthogonal to
all polynomials of degree below $s$. The condition is substantive.

### Signed scalar scope

Use $m$ disjoint read-once signed AND/OR trees on $t$ distinct labels
each, with outputs $a$. Take the outer $f(z,Y,Z)=Y_a\oplus Z_a$
on two extra arrays of $2^m$ labels, composing **all** inputs with
the same $g$. A mux gives $L(f)=O(t2^m)$. Number the leaves locally.
In bank $i$ keep leaf $i$ in each tree and neutralize all side
subtrees by constant labels. With $Z=0$ the resulting selector
forces $2^m/4$ address occurrences by the endpoint count per
disjoint bank. Thus $L(f)=\Theta(t2^m)$.

Make the same restrictions by raw representatives in a formula
for the composition, coding each $Y$ word by two preimages of
opposite labels, with one independent bit per word. Charge only
raw bank leaves and impose (20) on the cut clippings. It suffices
in each bank that after fixing a set of at most $2^{m-1}$ payload
names to zero, splitting the nonrequested variables preserves the
output at addresses requesting one of the remaining names. For
example one can remove all names shared across pieces without a
consistent monotone orientation if their number is at most this
bound. Single-piece variables can have arbitrary signs. Conditional
on a remaining request the hit bound loses at most two. This gives
$$
          L(\text{given formula})\ge
                    \Omega(L(f))\,2^{vk-O(\sqrt k)}.            \tag{21}
$$
For the small-$m$ counting argument one can use the original
unfixed payload and program the first label. Alternatively a bound
of $2^{O(\sqrt k)}$ conflicting names **per piece** suffices without
a global limit. Either the union covers half the indices, already
forcing $\Omega(2^{m-O(\sqrt k)})$ pieces for $m\ge k/4$, or use the
previous argument.

**Attack.** Two pieces giving $H(P)$ and $P_j\oplus H(P)$ can XOR
to the requested bit, yet splitting the common mask destroys the
identity. The cost (20) controls address approximation alone. It
does not supply the projection in (19) for arbitrary signed formulas.

## Loop 5 · Recover from random coordinates in a common encoding

Use the explicit selector of 58F. Its inputs are two $N$-bit tables
$g,P$ and $k^2$ disjoint parity blocks of width $w=\lfloor N/k^2\rfloor$.
Their parities form $k$ words $X$, each of length $k$. Output
$P_{g^k(X)}$. This gives a uniform function on $n=\Theta(N)$ bits.
Write $T_0$ for the number of block leaves and $T_P$ for the number of
payload leaves in a full binary basis formula of size $L$. Choose a good
balanced table on **all** $N$ words as below. Leave one least-used bit live per block, fixing
the rest to zero. The live address cost satisfies $T\le T_0/w$.

Allow disjoint subtrees frozen at price $B>0$ as in 58F Loop 6.
Their joint output vector over **all** matrices has log range at
most $T_P/B$. Choose a largest message fiber $\mathcal F$, substitute
payload leaves of the frozen subtrees from one common representative,
and keep address leaves in place. The tree remains correct on
$\mathcal F$ for every $X$. Write
$$
  R=N-\log|\mathcal F|\le T_P/B,\quad
  \lambda=\lceil\log(2k^2+16)\rceil,\quad
  S=\left\lfloor\frac{\lfloor N/(64(2^{32}-33))\rfloor}{128}\right\rfloor,
  \quad Q\le\max(1,12(\lambda+2)T/S).                          \tag{22}
$$
Here $Q$ is the number of pieces in the connected cut at price
$\lambda+2$ per address leaf and budget $S$. There are $J\le4Q$
clippings including all hole fillings. No freezing means
$\mathcal F$ is the full cube and $R=0$.

Use the following table property from 58F (14). For one clipping and
up to $N$ tests indexed by $i$, take $D_i(X)$ to be the probability
of disagreement on a pair of payloads drawn by an arbitrary joint
seed independent of $X$, possibly different per $i$. If
$\sum_i\mathbb E_X D_i(X)\le V$ for uniform rows, then
$$
      \sum_i\max_c\mathbb E_{X\mid c}D_i(X)
                             \le 2N^{1/16}V^{31/32}.            \tag{23}
$$
Here $X\mid c$ uses independent rows on the indicated fibers.
For each oriented answer pair, the relative event estimate
in 56F (4) uses moment 32, $r=k$, domain size $N$ and
$R_0=\lfloor N/(64(2^{32}-33))\rfloor$. The bracket is at most
$4N^{1/16}$ and the two fixed tests after contraction use at most
$64S$ description bits since each node needs syntax and two pairs
of endpoint bits. The union bound including conditioning on balance
is $o(1)$. Move the maximum inside the seed average, then use
concavity and Hölder over indices. The factor
$(4N^{1+1/16})^{1/32}$ is at most $N^{1/16}$. Sum the two orientations
to obtain (23). This event covers every choice of payload pair, so
an encoding can be chosen after the formula and $g$ are known.

### A criterion without forcing sets

Take any bijection $\pi$ of the entire $N$-bit cube. Write
$P=\pi(Y)$ and put $Y$ uniform on $\mathcal E=\pi^{-1}(\mathcal F)$
unless explicitly taking the uniform cube. A decoding coordinate
always means a coordinate of $Y$, while the **target** is still
the bit of $P$. No permutation is inserted into the actual tree.
Assume $L\le N^{2+1/8}$, so $Q\le N^{1/8}k^{O(1)}$ by (22).

For each clipping $\nu$ and each encoding coordinate $i$ choose a
two-test disagreement statistic $D_{\nu i}$ as in (23). The following
conditions suffice for a lower bound. They involve no pointwise
certificate on $\mathcal F$.

1. For each $\nu$, $\sum_i\mathbb E_X D_{\nu i}\le 4N^{1/2}$.
2. Except on uniform matrix mass at most $N^{-3/16}k^{O(1)}$ there
   is a set $W_X$ of size at most $a$, $1\le a\le N^{1/8} k^{O(1)}$,
   each of whose members has $D_{\nu i}(X)\ge N^{-1/8}$ for at
   least one $\nu$. There is a Boolean decoder of $Y_{W_X}$ with
   error at most $N^{-3/16}$ on uniform $\mathcal E$ for
   $P_{g^k(X)}$. The decoder and the set can depend on $X$.
   Neither can depend on the point being decoded.

We claim
$$
                  R=\Omega\big(N\min(1,k/a)\big).               \tag{24}
$$
Fix deterministic witness choices, using the empty set on excluded
matrices. Call $i$ heavy if $\max_c\Pr_{X\mid c}(i\in W_X)\ge
\tau=N^{-3/16}$. Equations (22)–(23) and Markov bound their number by
$$
   |H_*|\le \tau^{-1}N^{1/8}\,2J N^{1/16}
                   (4N^{1/2})^{31/32}\le N^{63/64}k^{O(1)}.
                                                               \tag{25}
$$
The powers are $3/16+1/8+1/8+1/16+31/64=63/64$.
The set $H_*$ is fixed independently of $Y$.

Since the table is balanced, all but $N^{1-3/16}k^{O(1)}$ target
labels have conditional excluded mass at most $1/2$. For each such
label choose $b_*=\lfloor N^{1/32}\rfloor$ good matrices in sequence
so that $W_X\setminus H_*$ are disjoint. Indeed the probability of
touching any earlier light position is at most $b_*a\tau=o(1)$.
Empty supports may repeat. Fix the matrices and decoders **before**
the next experiment. This is the benefit of a support condition
that holds across the distribution of points.

Reveal $Y$ on $H_*$ and independently reveal every other coordinate
with probability $1-\eta$, where
$\eta=\min(1/2,k/(128a))$. Conditional on a fixed good label,
each of its $b_*$ supports is visible with probability at least
$(1-\eta)^a\ge2^{-2\eta a}\ge N^{-1/64}$.
The events are independent by disjointness. Failure to see any
has probability at most $\exp(-b_*N^{-1/64})$. Choose the first
visible decoder by the **mask alone**. Its average error is still
at most $N^{-3/16}$ since visibility is independent of $Y$.

One can express the entropy step using a second draw. Given the
mask $U$ of all revealed positions and $Y_U$, take $Y'$ independently
from the same conditional law. For a fixed mask and a class
$A$ agreeing on the revealed values the joint law within that class is $1/|A|^2$ per ordered pair.
Before conditioning on the revealed values the mass of each such
pair is $1/(|\mathcal E|\,|A|)$. A visible decoder makes one
prediction for both. Thus for a good target $c$,
$$
 \Pr[\pi(Y)_c\ne\pi(Y')_c]\le
       2N^{-3/16}+\exp(-b_*N^{-1/64}).                          \tag{26}
$$
At posterior probability $z$ of one, disagreement is
$2z(1-z)\ge\min(z,1-z)$. Concavity of binary entropy and its
monotonicity up to $1/2$ give $H(P_c\mid U,Y_U)=O(kN^{-3/16})$
for good labels. Pay a full bit per excluded label. Since $\pi$
is injective, entropy subadditivity now gives
$$
 \begin{split}
  N-R=H(P)&\le\mathbb E|U|+\sum_c H(P_c\mid U,Y_U)\\
          &\le N-\eta(N-|H_*|)+N^{1-3/16}k^{O(1)}.
 \end{split}                                                    \tag{27}
$$
Here $U$ is independent of the payload. The error is $o(N\eta)$,
proving (24). A common random mask permits a completely unrelated
choice of target and decoding coordinates.

**Attack.** Computing $Y'$ by reusing unrevealed bits of $Y$ preserves
its marginal and can give disagreement zero. Also a decoder selected
after seeing $Y_U$ can bias its own error. Fixing the decoder by the
mask and using the full conditional product distribution avoids both
issues. The proof needs only independent visibility in one fixed
family of disjoint supports per label, with no independence between
labels.

## Loop 6 · Approximation, dense readings and a parity obstruction

Let $f_{\nu,X}(y)$ be the clipping after the substitution $P=\pi(y)$.
For each $\nu,X$ allow a completely arbitrary function $g_{\nu,X}$
depending on at most $d$ coordinates of $y$, $1\le d\le k/8$.
Assume for each $\nu$ that
$$
  \mathbb E_{X}\Pr_{y\sim\mathcal L}
       [f_{\nu,X}(y)\ne g_{\nu,X}(y)]\le N^{-1/2}
   \quad\text{for }\mathcal L=\text{uniform cube and uniform }\mathcal E .
                                                               \tag{28}
$$
Matrices are uniform and independent. The same approximant works for
both laws. No worst-case read or mean read of the syntactic formula
is assumed. In particular (28) allows errors **at fiber points**.

Use $D_{\nu i}(X)$ equal to the probability over uniform cube $y$
that $f_{\nu,X}(y)$ differs from $f_{\nu,X}(y\oplus e_i)$. These are
two evaluations of the original clipping at $\pi(y),\pi(y\oplus e_i)$.
If its uniform approximation error at $X$ is $e_\nu(X)$, then
$$
 \sum_i D_{\nu i}(X)\le d+2N e_\nu(X),\qquad
 D_{\nu i}(X)\ge 2^{1-d}-2e_\nu(X)
      \quad\text{on every essential approximant coordinate}.    \tag{29}
$$
Each essential coordinate has at least one changing edge on at most
$d$ bits. Each endpoint can pay the error once. Thus the first
condition of Loop 5 holds. Discard matrices with any
$e_\nu(X)>2^{-d-2}$, of mass $\le 4J2^d N^{-1/2}$.
Also discard matrices whose sum of errors on $\mathcal E$ exceeds
$N^{-3/16}$, of mass $\le J N^{-1/2+3/16}$. These total at most
$N^{-3/16}k^{O(1)}$. Every retained essential coordinate meets
the test threshold in Loop 5. Compose the approximants in the cut
tree with their appropriate hole values. Whenever all clippings
agree at a point, bottom-up induction gives the correct answer.
The union of their essential coordinates works as $W_X$, of
size at most $a=4Qd$. This proves the second condition.

By (22) and (24),
$$
 R=\Omega\left(N\min\{1,kN/(d(\lambda+2)T)\}\right).
                                                               \tag{30}
$$
Indeed $k/d\ge8$, so the one-piece case is saturated, including
$T=0$. In the saturated regime $T_P\ge BR=\Omega(BN)$.
Otherwise $T_0T_P=\Omega(BN^3/(kd\log k))$ by $T\le T_0/w$.
Including the initial cap proves (2). At $B=\Theta(N)$ and
$d=O(1)$ this gives $\Omega(N^2/\sqrt{k\log k})$.
For the full cube $R=0$ contradicts (24) throughout the initial
cap. This last case requires only (28) under the uniform law.

Condition (28) and 58F's forcing assumption give different tests.
For example an invertible change to successive prefix parities lets
a whole basis of dense linear forms become single bits. Independently,
on a cube of $N=2^k$ bits, test membership in a linear code with
$N$ distinct nonzero check columns of length $k+1$ spanning that
space. Density is $1/(2N)$ and every one-bit flip at any member
exits. The constant zero approximant meets (28) on the full cube,
yet every member needs all $N$ bits to certify membership.
These examples concern clipping hypotheses only. Conversely, a
function constant on a small fiber can have arbitrary behavior
away from it. The two laws in (28) cannot simply be conflated.

### An explicit obstruction even to permutation of all coordinates

Take $r=\lceil k/\log k\rceil$, $M=\lfloor N/k^4\rfloor$ and choose
the first $M$ distinct squarefree degree-$r$ monomials $m_j$ on the
$k^2$ address bits in lexicographic order. There are enough since
$\binom{k^2}r\ge(k^2/r)^r\ge 2^k$ for large $k$. Consider the one
clipping
$$
           f_X(P)=\bigoplus_{j=1}^M P_j m_j(X).                  \tag{31}
$$
Its $rM$ live address leaves fit the coarse cut for large $k$.
For any two distinct $M$-bit prefixes the word of answers over $X$
differs on mass at least $2^{-r}$. In their difference choose a
monomial with nonzero coefficient and fix all other variables. Its
full coefficient on the remaining $r$ bits is still one. The parity
of all values on that subcube is therefore one.

Let $Z$ be the $M$-bit prefix of $\pi(Y)$ for uniform cube $Y$
and **any** bijection. Since $H(Z)=M$,
$$
  M\le\sum_i H(Z\mid Y_{-i})
    =\sum_i\Pr[Z(Y)\ne Z(Y\oplus e_i)] .                        \tag{32}
$$
Indeed $I(Z;Y_i\mid Y_{<i})\le I(Z;Y_i\mid Y_{-i})$ by independence
of the inputs and decreasing conditional entropy. Given the other
bits the two equiprobable values are equal or distinct. Combining
(31) and (32) gives
$$
             \sum_i\mathbb E_X D_i(X)\ge M2^{-r}=N^{1-o(1)}.    \tag{33}
$$
Thus every common permutation fails the first test for these flip
statistics and, by (29), fails the uniform approximation requirement.
This is a statement about one affordable clipping and the chosen
statistics. It does not rule out different tests, regrouping pieces,
or freezing a low-range message.

For a specifically **off-fiber** example gate (31) by inequality
of two extra payload guards. The clipping is constant on the fiber
of equal guards. In the original coordinates the uniform flip sum
on the tail alone is $M2^{-r}/2$, although on that fiber every
tail flip preserves the output. This version illustrates the cost
of the uniform test. The permutation-invariant lower bound (33)
was for the unguarded version. None of these constructions is
claimed to be a small formula for the whole selector.


## Replay, adversarial checks and limits

The reductions use the local 56F and 58F proofs identified above.
Discovery used `gauge`, `recall`, `join`, the referee ledger, the
`spectre` parity restriction and `margins` two-view examples,
`echelon.rank` on the triangular coordinate change and `peak` with
dual verification on the disclosure budget. For example with
$d\le k/8$ and the fixed trial and risk exponents the heavy-set
constraint on the excess size exponent is $2z\le17/64$. We used
$z=1/8$. The replay is independent of these tools.

Run inside this directory with

```sh
taskset -c 6 python3 probe_seam59f.py
taskset -c 6 python3 -O probe_seam59f.py
```

Both runs exited zero with empty stderr and byte-identical 707-byte
stdout, SHA-256
`4486fc28fdb736db11a3940cd8107f7935ddeb08ff3026adb9b8556cea42aa0d`.
Source SHA-256 is
`cd8afae3cde433b8bbbde5dffef3d1e6bddaf40cd2e5f4cd5cf56736ae7f7d16`.
All real checks raise exceptions on disagreement, with no reliance
on `assert` or floating point.

* For the signed sum, light integration uses a Cartesian fiber
  reference and an independent full enumeration. The exact counts
  are 144 heavy-fiber hits and 203 after making heavy inputs uniform,
  before dividing by their respective sample sizes. Color exclusions
  use permutations of the complement for reference.
* There are 9,216 nested-average checks including both orders and
  all nine slot assignments. The independent support computation
  groups by fixed coordinate keys. The grid varies both thresholds
  and the price normally equal to $1-\gamma$ independently, covering
  680 low, 832 medium and 336 high cases. On 250 rational intervals
  in $r=((C+3d)/C)^{1/3}$ the integrated density, first moment and
  jump integral are compared with separate primitives. The endpoint
  and converse comparisons use integer powers. The minimum doubled
  explicit terminal margins at $p=31,32$ are 15,063 and 15,030
  before suppressed factors, with 286,458 and 347,619 block shapes.
* The projection test includes a complemented answer and unequal
  polarity counts. All 256 three-bit clippings are compared against
  all 38 functions of at most two of the bits. The disclosure panel
  checks all 255 nonempty three-bit families on every mask, including
  the exact mass of **each ordered pair**. There are 17,920 supported
  pairs and 4,608 opposite pairs. The sum of mask-averaged disagreement
  probabilities over families at visibility $2/3$ is $950459/39690$.
  The distance panel checks all 40,320 permutations of the three-bit
  cube for a small affine evaluation code, a finite example of the
  distance argument.

Run the mutation audit from the repository root, repeating with
`--check-opt` for both-mode mutant execution.

```sh
probe=rhofloor/sketches/blueprints/seam_59f_universal_comp_past_0616k_and_b2_formulas/probe_seam59f.py
for seed in 59 159 259
do
  taskset -c 6 ./tools/mutate "$probe" --seed "$seed"
done
```

Initial audits exposed a weakened ordering at a threshold tie,
an OR replacing the trial-window conjunction and an OR replacing
the replica-budget conjunction. The final checks exercise tied
endpoints, trials at both strict boundaries and small replica
budgets with just one inequality satisfied. All three original
edits were killed on individual replay. The final samples killed
**4/4 per seed** in each mode by exceptions, with no timeout.
One draw is repeated between seeds, so these are 12 sampled runs
and 11 distinct edits per mode.

Separately, **37/37** targeted source substitutions raised
`ArithmeticError` in **both** modes. They covered reversed light
or heavy fibers, missing color or exclusion tests, repeated maxima,
first-square support and price omissions, both strict threshold
ties, independently corrupted high-slot prices, lost atom and moment,
the converse bound, half-bit rounding, likelihood loss, XOR and both
projection signs, a coupled second point and incorrect class weights,
wrong conditional support and posterior, mask law and disclosure,
the three earlier survivors, missing or reversed detectors and the
evaluation-code distance. These are finite regression tests. They
neither verify the asymptotic arguments mechanically nor certify
resistance to arbitrary edits.
