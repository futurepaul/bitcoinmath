# Seam 35B · Forcing large disagreements after conditioning on a common record

Stage 1. [Exact finite checks](probe_seam35b.py). The reference for
“34B” is Seam 34B, *What a shell can remember and what a pair of traces
must join*, §§3–8. The arguments needed here are included below.

## Results

* **Physical obstruction.** Even the minimum over all positive expansions
  can charge *every* data bit of a linear-volume SAT restriction. This
  persists at code rate tending to one and for components of diverging
  minimum size. A nonlinear example also works. On the colored XOR test
  a different obstruction saturates the **local** statistic on every complementary YES
  pair at additive linear cost. Only the former proves minimality.
* **Larger components on the original test.** Strengthen the simultaneous
  choice of the colors in 34B. Write $B_t$ for the number of data ends
  in components with **more than** $t$ data ends, after the local split,
  and $k=bw$ for the size of one bank. For $2\le t\le
  \lfloor\log w/(200\log\log w)\rfloor$,
  $$
             \mathbb E B_t+tV/\ell\ \ge\ (1-o(1))k.                 \tag{1}
  $$
  Here $\ell=\lfloor w/2\rfloor$. In particular a linear candidate needs
  $(1-o(1))k$ actual tripods in expectation, even counting only those in
  components with a growing number of ends. The Euler loss of three
  disappears.
* **New SAT test.** Take a threshold across independent groups of
  colored blocks. With both banks complemented the right side of (1)
  becomes $(2-o(1))k$. More generally change **any** mask of $m$ paired
  offsets at both banks. At a typical program, all but $o(k)$ of those
  $2m$ terminals must be in large components at linear volume. The
  exceptional probability is exponentially small in a power of $b$,
  uniformly in the mask. The law on first inputs is the same for every
  mask. This also holds in the more general expansion model in §3.
* **Local algebra.** For every fixed $0<\delta\le 1/2$ a linear
  candidate needs at least $2m-o(k)$ ternary vertices on the **sampled
  traces** whose optimal local tripod probability exceeds $1-\delta$.
  The same exponential tail holds for a fixed fractional shortfall.
  This counts vertices before the splitting coins are drawn. It
  discounts unlimited numbers of weak residuals even if together they
  have very large expected weight.
* **Superlinear volume for a class with arbitrary topology.** Fix
  $\xi,\sigma>0$. Allow an arbitrary record of $b^{1-\xi}$ bits of a
  trace and input. The record can even choose a binary linear sketch
  of the first bank of rank $(1-\sigma)k$. Suppose on a common record,
  common sketch and common XOR words, just one port at each
  potentially branching vertex is determined, except at sufficiently
  few vertices (§7). Then $V=\Omega(N\log N)$, allowing even a
  linear exceptional budget. If this applies only to the nearly
  forced tripods, the bound is $\Omega(N\log\log N)$. A version permits
  arbitrary numbers of tripods in bounded components. There is no
  depth, genus, cycle, weight-height or ambiguity bound.

**Unrestricted superlinear volume is unresolved.** Neither the examples
nor the theorems settle the proposed upper bound on the minimum for a
join computing the full SAT vector. No complexity class separation
follows. In particular the minimum in 34B is a count of fixed bits in
an abstract identity. On the sparse graphs in question that minimum
is already large for *every graph*, irrespective of what it computes.
An upper bound on it for exact SAT joins would itself rule out such
joins.

Throughout, a wire is binary. Volume counts tables of arity at most
three and wires including exterior wires. The contraction sums products
of nonnegative real entries over internal assignments. It is exactly
zero or one. On a YES input the products give the trace law. SAT uses
three signed fixed-width slots, fixed counts at each length, and
repetitions allowed. Fixed fields can go to unary sinks. All growth
claims use the displayed packed lengths, with binary logs.

## 1. First attack · Make the upper bound fail physically

### 1.1 An irreducible example, including nonlinear computation

Let $b$ address words have width $w$, with $M=2^w\le b$ and
$w=\Theta(\log b)$. Pin dictionary $D_a$ at index $M+a$ by fixed
triples to membership of $a$ in a complement-closed binary code $K$.
Pin $T$ at index one true. For each word include exactly one clause

$$
                  (D_{X_i},\neg T,\neg T).
$$

Only the low $w$ bits of the **first** index are data. The SAT answer
is the product of the word memberships. The length is $\Theta(bw)$.
Take uniform allowed words and their complements. Every data bit
flips. If $K$ has minimum distance $d$, changing any nonempty set
of fewer than $d$ bits of an accepted input makes the answer zero.
In any positive full-cube expansion, every term meeting this input
avoids every zero. An orientation used by fewer than $d$ data ends
could be reversed alone, which is impossible. This proof works even
if the term has no physical routing requirement.

For $d\ge3$ the 34B minimum $\beta$ is therefore **exactly $bw$**
on every graph, by fixing all bits for the reverse inequality. With
$2k$ data ends this is $2k$. Leaving half the words unchecked gives
exactly $k$ instead (use clauses with a positive true filler for
the free words, which then have independent singleton orientations).
For $K$ a product of repetition triples, use
one ternary equality per triple. This attains one tripod per three
ends with unit weights and one completion. For a nonlinear example
use a product of ten-bit blocks

$$
              (u,u,u,v,v,v,s,s,s,\operatorname{maj}(u,v,s)).
$$

The three equalities and the test of $(uv)\vee((u\vee v)s)$ use
ordinary bounded fan-in gates and equality trees for reads. Each
gate has the indicator table of its graph. Pin the comparison true.
The distance is three and complement symmetry follows from majority.
These are linear-volume exact physical realizations, including all
zeros. The complement of a ternary even-parity row has odd parity.
A parity check cannot make a tripod. Equality has one complementary
class. So does an AND graph, from $000$ and $111$. The two inputs
of an AND can also change without a changed output.

### 1.2 High rate, large components and cyclic parity checks

Take widths $w=2^j$ and $r=2^{\lfloor\log j\rfloor}$, with $b=2^w$.
Use $w/r$ checks with $6r$ sockets each, pairing uniformly with six
sockets per variable. The binary parity equations include the all-ones
word and have rate at least $1-1/r$. A word of weight $u$ in the
kernel uses at most $3u$ checks. For $3u\le w/r$ its existence has
probability at most

$$
 {w\choose u}{w/r\choose 3u}(3ur/w)^{6u}
 \le [27 e^4 r^3 u^2/w^2]^u .
$$

Sampling sockets without replacement only decreases the probability
of staying in the chosen set. Through $u=\lfloor w/r^2\rfloor$ the
series is bounded by a geometric sum of ratio $27e^4/r=o(1)$.
Fix a successful pairing. Use six distinct reads per input, retaining
repetitions at checks. Compute each parity by an XOR tree with a
zero pin. All internal values are forced, and the total volume over
all words including ignored fields is $O(bw)$. The support argument
forces every terminal into a component with more than $w/r^2$
ends, up to integer rounding. In particular even the stronger
large-component target alone is physically attainable. Arbitrarily
high rate does not give independent full data on a fiber.

The probe also replaces one leg of each of two repetition tests by
a cyclic weighted channel. On the transmitted bit $a$ its table is
$[a=b]p_{a\oplus r}$ with $p_0=\sqrt2/2$ and $p_1=1-p_0$. Close
$r$ by equalities $(r,c,d),(c,e),(e,d)$. Every choice of $r$ has
one extension, so the sum is exactly one and $j$ independent copies
give $2^j$ traces per YES. The two positive antipodal products in
the channel are $p_0^2,p_1^2$, with excess $\sqrt2-1$. The transmitted
pair is still joined in the pair part. The distance proof is
independent of this calculation.

### 1.3 Even the colored test can saturate the local split

For a word $x$ use the involution

$$
          E(x)=(x_0,x_0+x_1,\ldots,x_0+x_{w-1})
$$

over the binary field. Encode each bank before matching. XOR matched
encoded words and apply $E$ to the result. Only then compute the
colored tests. When both inputs complement, only the first encoded
coordinate changes. The equality tree distributing $x_0$ branches
on every read. At each encoding XOR both changed inputs meet and its
output stays fixed. Thus every word's ends join the root, and paired roots
meet. With fixed routing the component has $2w$ ends and $2w-2$
tripods. Ordinary selected swaps can leave additional dead branches
on the paths. The local split in §3 keeps all these connections.
The encoding is used in the computation.

For a linear-size growing example take fixed matching or a choice of
identity and one fixed shift, and two sparse balanced tests, a last
bit plus zero or a matching of disjoint quadratic monomials on the
other bits. Word multiplexers, controls, decoders and tests cost
$O(bw)$ including read trees. Use the packed clauses of §2 with
one label. This is a weaker color and program family. For **any**
hypothetical exact implementation on the full robust restriction one
can also insert $E$ twice at each word at additive $O(k)$ cost.
The first copy alone joins all ends in the word under complementation.
This latter observation needs no inefficient implementation of the
robust forms.

The local saturation does **not** give a lower bound on $\beta$.
For example the direct selected routes still give disjoint paired
paths through the star implementation, using a separate arm for
each nonroot coordinate. Equivalently take the encoded XORs back
to the ordinary matched XORs and expand according to their values.
A single common reversal is especially weak against such a basis
change. With a mask zero at the root the other changed bits need
not touch the root at all. The next test keeps *all* paired masks
available.

## 2. Second attack · Pack a threshold without copying any data literal

Use $L$ labels of $n$ blocks each, $b=Ln$, $w$ offsets, $M=2^w$,
$k=bw$. Within each label choose a uniform cyclic block shift,
writing the combined permutation as $\pi$. Choose an independent
uniform color $\gamma_i$ from $M$ colors per block. Set

$$
 z_i=X_i+Y_{\pi(i)},\qquad q_i=Q_{\gamma_i}(z_i),\qquad
 Q_c(z)=z_{w-1}+\sum_{i<j<w-1}A^c_{ij}z_i z_j .
$$

The matrices are alternating with the last axis zero. Each test is
balanced. The answer is one exactly when **at least $a$ distinct
labels** have some $q_i=1$. For the new family choose a fixed integer
$d\ge5$ and

$$
 b=2^{dw},\quad n=2^{4w},\quad L=2^{(d-4)w},\quad a=\lfloor L/w\rfloor .
$$

For the original case use $L=a=1$, $n=b$ and $w=\lfloor\log b/3\rfloor$.
Only the choice of matrices is strengthened there.

In each label allocate disjoint index ranges, e.g. with base a
multiple of $M$, for left and right dictionaries at offsets $M+x$,
$2M+y$, colors at $8M+c$ and guards at $9M+i$ with local block
indices. Space bases to clear the guards. Require one-hot left,
right and color, and a one-hot list of triples $(c,x,y)$ having
$Q_c(x+y)=1$. Each triple implies its three entries. Use **at most**
one guard per label, with its final prefix flag equal to the OR.
For any register start with a false prefix, impose each next prefix
equivalent to the previous OR the entry and exclude the previous
prefix together with the entry. Pin the final prefix for one-hot.
Include per label the clauses

$$
 (\neg g_i,C_{\gamma_i},C_{\gamma_i}),\qquad
 (\neg g_i,\neg g_i,D^X_{X_i}),\qquad
 (\neg g_{\pi^{-1}(j)},\neg g_{\pi^{-1}(j)},D^Y_{Y_j}).
$$

Both copies of any repeated program field move together. Data occupy
one slot apiece. Test the threshold on final guard flags by ordinary
binary addition and comparison with auxiliary bits and equivalence
clauses, padding short clauses by a repeated literal. A label with
flag one has a real hit, and any hit supplies a guard and triple.
With no guard any legal triple works. Thus this is an exact SAT
restriction. It costs $O(b+LM^3+L\log(2L))=O(b)$ clauses and
$N=\Theta(b\log b)=\Theta(k)$ bits for fixed $d$.

Call a profile *minimal* if it has one hit in each of exactly $a$
labels and none elsewhere. At a fixed program choose a uniform such
profile, uniform $z$ conditional on it, and **independent uniform**
$X$. Set $Y$ by $z$. This is uniform data conditioned on minimality.
For *any fixed* mask $h$ of $m$ offsets out of $k$, use the second
input $X+h,Y+\pi h$, where $\pi$ transports offsets with their
blocks. It has the same $z$. Draw the two traces independently given
the inputs. The mask may depend on the program and hardware. It must
be fixed before drawing these data and traces. Section 7 handles a
record-dependent sketch without assuming a record-dependent mask
has the unconditioned law.


## 3. Third attack · Retain entire small components as variables

### 3.1 Local expansion and the precise quantity charged

For fixed program and mask the product of the two contractions is
the original Boolean function on the entire first-input cube. Keep
the unordered pair on each edge. A differing edge has one orientation
bit, its first value. At zero or one differing ports the two-row
product is constant. At two ports separate the two XORs. At three
ports let $u_j$ denote the product on complementary rows of class
$j$, one class per antipodal pair. Put

$$
 H=\sum_j u_j,\quad D=(2\max_j u_j-H)_+,\qquad
 d_v=\begin{cases}D/u_j&\text{on the unique largest observed class if }D>0,\\
                    0&\text{otherwise}.\end{cases}
$$

Set $d_v=0$ also at all other vertices. A pair constraint joining
two ports has the same weight on exactly two classes, and any two
classes define such a constraint. Subtract $D$ at the largest
class. Lay the remaining lengths consecutively on a circle and
match opposite points. Each length is at most half the circumference,
so this writes the remainder as a positive sum of pair constraints.
Zero remainder needs no matching. No smaller residual could cover
the excess. The residual fixes both relative bits, joining all
three ports in a tripod. Given the traces draw compatible terms
independently proportional to their entries. Thus $d_v$ is the
conditional probability of a tripod. A nontripod outcome of probability
at least $(1-d_v)/3$ exists whenever $d_v<1$.

Pair terms leave the unused port free. Every consistent connected
component of the resulting constraints has one fair reversal under
uniform input before profile conditioning. This follows by propagating
relative XORs, also on cycles. The sampling rule is precisely the
positive expansion by multiplying the local sums. A reversal can
occur on any number of ends, which use the same fair variable with
possible inversions. Components have edge-disjoint physical witnesses.
Expose the variables of components having more than $t$ ends, fixing
$B_t$ changed positions. Unchanged data are already pinned by the
unordered pairs and are **never charged**.

More generally use any positive identity on the entire data cube
with unchanged data fixed in each term, $B_t$ changed positions
pinned, and the rest partitioned into groups of at most $t$ using
independent fair orientation bits as above. Require edge-disjoint
connected witnesses per group in that term, with singletons free.
Coefficients multiply the indicators and are sampled by contribution
at an accepted input. The proof through §5 only uses this identity.
A refinement splitting an indicator into cases keeps its coefficient
on each case.

Two words are near if some of their leaves are at distance less than
$\ell=\lfloor w/2\rfloor$. Each has at most $D_0=O(w2^\ell)$ near
neighbors. Spoil a matched block if its words are near or if a
different matched block near either word has its color. The spoiled
set $J$ satisfies
$$
             \mathbb E |J|/b \le D_0/n+2D_0/M .
$$
Use uniform mates in the label and then independent colors. With
probability $1-o(1)$ a program has $|J|\le b\,2^{-w/4}$, called
good below. This event depends on the graph but on no mask or data.

Expose any variable whose witness uses at least $\ell$ wires, and
any touching a spoiled block. The number $F$ of changed positions
fixed so far satisfies

$$
                  F\le B_t+tV/\ell+2wt|J|.                          \tag{2}
$$

A remaining variable at a block uses slots in just one physical
word of that block and has nonzero coefficient vector of weight
at most $t$ in its XOR word. All distinct blocks it touches have
distinct colors. Across variables each offset at a block occurs
at most twice.

Let $H_0=\lceil w^{9/10}\rceil$. Repeatedly remove a block with
fewer than $H_0$ remaining free slots and expose all variables at
it, including their occurrences elsewhere. Break ties by index.
Each removal costs at most $tH_0$ changed positions. Denoting the
survivors by $G$ gives

$$
            2m\le F+btH_0+2w|G| .                                  \tag{3}
$$

For the original all-complement experiment $m=k$. The next step
must handle the case when many variables reach the *same three
or more blocks*. Treating only pairs would permit cancellation.

### 3.2 A list of colors for shared groups

Let $t_*$ be the upper limit in (1) and $p=\lfloor w^{3/4}\rfloor$.
Choose the forms so the following property holds. Take between one
and $t_*$ distinct colors. For each take a row list and a column
list of $3p$ vectors of weights from one through $t_*$, with disjoint
supports within each list. The lists may differ between colors.
Sum the corresponding $3p$ by $3p$ matrices of polar pairings
over the binary field. Its rank is at least $p/2$.

Indeed choose independent uniform alternating forms off the last
axis. In the first color discard at most one row and one column
meeting that axis. Take $p$ independent rows and extend with $p$
columns from their list to $2p$ independent vectors. On these
indices the cross matrix is uniform by a change of basis. Condition
on the other colors, which contribute a fixed matrix. Rank below
$p/2$ implies a left kernel containing a specified-size subspace
of dimension $s=\lfloor p/2\rfloor$. Counting ordered bases gives
at most $2^{s(p-s)+s}$ such subspaces and probability $2^{-sp}$
for each. The logarithm of the number of choices of colors and
lists is $O(t_*w+p t_*^2\log w)=o(p^2)$. The union bound succeeds.
One may impose 34B §3.2 too by the same estimate with its smaller
constant in $p$ and only two colors. This is a simultaneous existence
argument. We do not assert that every list satisfying the old
two-color property works here.

## 4. Fourth attack · Rank when many neighbors overlap

For every nonempty $S\subseteq G$ the polar matrix of $\sum_{i\in S}q_i$
in the free variables has rank at least

$$
                            \sqrt w\,|S|                            \tag{4}
$$

for sufficiently large $w$. Pins, inversions and the last linear
axis affect only the affine part. We prove the estimate with slack.

At each $i\in S$ start with the distinct variables there, at least
$H_0/t$, and core $K_i=\{i\}$. A variable's incidence set is its
set of blocks. If an outside block occurs in at least a fraction
$1/(8t)$ of the retained variables, add it to the core and restrict
to those variables meeting it. Every retained variable contains the
core. There are at most $t-1$ additions. At termination the list
length satisfies

$$
               L_i\ge (H_0/t)(8t)^{-t}\ge w^{0.87}.
$$

Each retained variable has fewer than $L_i/8$ competitors intersecting
it outside the core, by summing the outside frequencies (zero if
it has no outside blocks). Thus at least $L_i^2/2$ **ordered distinct**
pairs intersect exactly in the core.

Color every block green, red or blue independently with equal
probability. Give each variable an independent fair red or blue
coin as well. A core is eligible if entirely green. At an eligible
core take as rows retained variables with red coin and all outside
blocks red, and as columns the blue counterpart. For each of the
ordered pairs just counted the probability of appearing as a row
and column with eligible core is at least $3^{-2t}/4$. Consequently
the product of the two list lengths, set to zero for ineligible
cores and divided by $L_i^2$, has mean at least
$\lambda_0=3^{-2t}/8$. Since it is bounded by one, with probability
at least $\lambda_0/2$ both lengths are at least $\lambda_0 L_i/2$.
Some coloring succeeds at $\ge\lambda_0|S|/2$ centers.

Greedily retain successful centers with disjoint cores. Any one
block belongs to at most $2wt/w^{0.87}$ candidate cores counted
by centers. Each center requires at least $w^{0.87}$ variables
through the block, which has at most $2w$ variables. The same
variable can be counted at up to $t$ centers. One selection eliminates
at most $2t^2 w^{0.13}$ candidates including itself. We retain
at least $w^{-0.17}|S|$ centers for large $w$.

At each retained core, thin rows and columns separately to have
disjoint offset supports within each list simultaneously at all
core blocks. A selected variable has at most $t$ slots in total,
and each slot's offset has at most one competitor there. Each
selection deletes at most $t+1$ candidates, leaving at least $3p$
on each side since $\lambda_0=w^{-o(1)}$. Rows and columns at one
center meet exactly on the core. Distinct retained centers have
no cross row-column intersection, because the cores are disjoint
green sets and the outside colors are opposite. A row cannot be
reused at another retained center since it would have to touch
another green core. The same holds for columns.

The resulting minor is block diagonal. In a diagonal block only
the colors of $K_i\cap S$ contribute. They are distinct because
one retained variable touches all these blocks on a short witness.
The set includes $i$, so §3.2 contributes at least $p/2$ rank.
This gives (4). In particular the argument takes a minor **after**
adding the forms. Adding individual ranks would be invalid.

### 4.1 Relative profile comparison

Here is the conditioning estimate used below. In any refined term
put $\mu_S=\mathbb E(-1)^{\sum_{i\in S}q_i}$ for uniform free
orientations. Squaring a quadratic bias by a uniform translate leaves
a vanishing inner character average unless the direction is in
the polar kernel. Thus $|\mu_S|\le\lambda^{|S|}$ with
$\lambda=2^{-\sqrt w/2}$. Moments factor on components of the
block graph sharing free variables, of degree at most $\Delta=2wt$.

For prescriptions $v$ put
$$
 Z(S)=2^{|S|}\Pr(q_S=v_S)
     =\sum_{T\subseteq S}(-1)^{\sum_{i\in T}v_i}\mu_T .
$$
Inductively $Z(S)>0$ and $|Z(S)/Z(S\setminus i)-1|\le4\lambda$
for $i\in S$, starting at $Z(\varnothing)=1$. Group the difference
by the connected component $C$ of $i$ in $T$. Each term equals
its signed moment on $C$ times $Z(S\setminus N[C])$. By induction
the last factor divided by $Z(S\setminus i)$ is at most
$(1-4\lambda)^{-(\Delta+1)|C|}\le 2^{|C|}$. Traverse a spanning
tree and back to bound the number of connected choices of size
$j$ by $\Delta^{2(j-1)}$. The total relative error is at most
$2\lambda/(1-2\Delta^2\lambda)\le4\lambda$, proving the induction.
Thus changing one survivor with **every other bit held fixed**
retains a fraction at least $\rho=(1-4\lambda)/(1+4\lambda)$
of the mass. The bound is uniform over refined terms.


## 5. Fifth attack · Spend normalization at many extra hits

At fixed program and mask let a refined term $j$ have coefficient
$c_j$ and indicator $I_j$. Its contribution at a profile $p$ is
$$
               W_j(p)=2^b c_j\Pr_{\rm uniform}(I_j=1,q=p).
$$
Every full profile has unconditioned probability $2^{-b}$.
The sum over terms equals the answer at $p$. Thus on YES profiles
these are normalized probabilities, with (4) and §4.1 available
inside each term. In a term meeting a minimal profile **all hits
are removed**. A surviving hit could be switched off, producing a
NO profile with positive weight since its label loses its only hit.

For $L=a=1$, changing any survivor to a hit retains at least
$\rho$ of the original term mass. At the resulting double hit
the term identifies its contributing singleton as the only removed
hit. Summing gives $\rho b\,\mathbb E|G|\le {b\choose2}$.
Equations (2) and (3), with $m=k$, prove (1) after averaging.
In a component with $j$ data ends and $u$ tripods, $u\ge j-2$
by degree sum, allowing hidden leaves and cycles. Hence tripods
in components with more than $t$ ends number at least
$(1-2/t)B_t$. At $V=O(k)$ take $t=t_*$ tending to infinity.
This proves the first tripod conclusion.

For the new family put
$$
             \eta=w^{-1/16},\qquad R=\lfloor\eta a/16\rfloor .
$$
A term with at least $\eta b$ survivors in inactive labels can
add hits in $R$ distinct such labels in at least
$(\eta b/2)^R/R!$ ways. At each choice at most $Rn$ blocks have
been excluded by earlier labels and $Rn\le\eta b/2$. Each extension
has weight at least $\rho^R$ times the starting weight. At the
result the **set of removed hits** recovers the original minimal
profile, so a given term at the new profile is charged at most
once. There are $P_j={L\choose j}n^j$ profiles with single hits
in $j$ labels. Consequently

$$
 \Pr(|G\text{ in inactive labels}|\ge\eta b)
 \le \frac{P_{a+R}}{P_a}\frac{R!}{(\rho\eta b/2)^R}
 \le \left(\frac{2R}{\rho\eta(a+1)}\right)^R \le 2^{-R}.             \tag{5}
$$

The last inequality holds for large $w$. Active labels account for
at most $an\le b/w$ blocks. On a good program, (2) and (3) now give

$$
      \boxed{\Pr[B_t+tV/\ell<2m-5\eta k]\le2^{-R}.}                 \tag{6}
$$

Indeed $btH_0=o(\eta k)$, $2wt|J|=o(\eta k)$, and $2w|G|$
is at most $2k(\eta+1/w)$ off the event of (5). This bound is
uniform in the mask, in the sense of one inequality per fixed
mask. It makes no simultaneous assertion over samples for
exponentially many masks. In particular for full complements the
mean is at least $2k-o(k)-tV/\ell$ after averaging over programs.
This reaches the trivial ceiling of $2k$ at linear volume.

The unit budget is essential. With unnormalized guesses of an
$a$-subset of hits one could use the same endpoint several times.
Conversely, fixing whole labels through the $a$-th active one in a
fixed order gives an exact positive partition. On minimal profiles
the expected remaining fraction of labels is $(L-a)/(L(a+1))$,
by the uniform gaps between ordered active labels. For this example
the exact extension sums at every order use all available mass.
No claim about a small physical implementation of that partition
is needed.

## 6. Sixth attack · Force nearly unit residuals before splitting

Fix constants $0<\epsilon<1$, $0<\delta\le1/2$. For a sampled
trace pair put
$$
                      U_\delta=\#\{v:d_v>1-\delta\}.
$$
For any good program, any mask, and $V\le c_{\epsilon,\delta} k\log w$
with sufficiently small positive constant,
$$
                 \Pr[U_\delta<2m-\epsilon k]\le 2^{1-R}.             \tag{7}
$$

A direct bound by the sum of residuals could lose a factor as large
as $V/k$. Here is a local change of the splitting choices that avoids
it. Given the traces, at each vertex counted by $U_\delta$ prescribe
a tripod. Else prescribe a most likely nontripod. At zero or one
differing ports use the free term. Each prescription has conditional
probability at least $p=\delta/3$ individually. All are compatible
with the observed orientations. We never assume a substantial
probability of realizing the entire prescription.

Take the fixed integer $t=\lceil 16/\epsilon\rceil$. On the event
in (7), in the prescribed graph at least $\epsilon k/2$ ends are
in components of at most $t$ ends. Otherwise the degree sum gives
more than $(1-2/t)(2m-\epsilon k/2)\ge 2m-\epsilon k$ tripods.
There are at least $\epsilon k/(2t)$ such nonempty data components.
With
$$
                 D_*=\left\lceil 12t V/(\epsilon k)\right\rceil
$$
at most $3V/D_*$ components touch more than $D_*$ tables, because
a table touches at most three components. Among the short ones
choose greedily a subfamily with disjoint table sets. Each choice
eliminates at most $3D_*+1$ candidates. Thus there are at least
$\epsilon k/[4t(3D_*+1)]$ selected components. When all prescriptions
on the tables of one component occur, that component persists
unchanged. No unused port can reconnect it from outside these tables.

These events are independent **conditional on the traces**, each
with probability at least $p^{D_*}$. This is why disjointness of
table sets matters even though component wires were already
disjoint. Choose $c_{\epsilon,\delta}$ small enough that
$D_*\log(1/p)\le(\log w)/32$ for large $w$. The expected number
of successes is $\Omega_{\epsilon,\delta}(k w^{-1/32}/\log w)$,
which dominates $\eta k$. Variance is at most the mean. With
conditional probability at least $1/2$ there are more than
$6\eta k$ successes for large $w$. Each supplies a distinct small
data end. Since $tV/\ell=o(\eta k)$, this implies the bad event
in (6). Integrating proves (7).

**Stronger form with pruning.** After seeing both traces one may
choose *any* compatible prescription with local probabilities at least
$p$ and use the following smaller count in place of $U_\delta$.
Minimize
$$
                   \sum_C (j_C-2)_+
$$
over such prescriptions, where $j_C$ counts data ends. In each
component with at least two ends take a spanning tree and prune
nondata leaves. The result has exactly $j_C-2$ degree-three
vertices by the degree sum. They are actual tripods of the
prescription. In particular the displayed minimum is at most
$U_\delta$ by the original prescription. If this minimum is small,
choose a minimizing prescription in the proof above. The same
small-component count follows from $j_C-2\ge(1-2/t)j_C$ for
$j_C>t$. Nothing depends on choosing the prescription before
seeing the traces, since the transfer conditions on them first.
Likewise (8) holds counting only these tree vertices in the
*sampled* prescription, without any minimization.

Consequences include $\mathbb E U_\delta\ge 2k-o(k)$ for full
complements at linear volume, for every fixed $\delta$. The same
proof works at $V\le Ck$ with $\delta=w^{-o(1)}$ tending to zero,
as then $D_*$ stays bounded for each fixed $\epsilon$. For a fixed
finite table alphabet one may choose a fixed gap excluding all
$d_v<1$. Only tables with exactly one positive complementary
class then count. This includes unit networks. There is no such
uniform gap for general real weights.

A useful form of (6) itself is the following. For fixed $\epsilon$
take $t\ge16/\epsilon$ constant. If $V\le c_\epsilon kw$ then
$$
            \Pr[\#\text{ sampled tripods}<2m-\epsilon k]\le 2^{-R}.  \tag{8}
$$
Take $c_\epsilon$ small enough that $tV/\ell\le\epsilon k/4$.
Use the degree sum on (6) and $2m\le 2k$. These constants may be
decreased throughout. Neither (7) nor (8) uses an upper bound on
the total number of exposed internal orientations.

## 7. Seventh attack · Condition on computationally shared values

A two-trace expansion cannot in general be conditioned on arbitrary
matching private values. The resulting input-dependent coefficients
need not sum to one. Instead we use the tail *before* conditioning
and an independent collision argument. This gives the following
class theorem even with a nonlinear record and cyclic hardware.

Fix $0<\sigma\le1$, $\xi>0$, choose $d\ge5$ with $4/d<\xi$,
and choose $0<\alpha<1/2$ with binary entropy $H_2(\alpha)<\sigma/2$.
At a good program allow the following descriptions, with no bound
on the cost of computing them.

1. A record $j$ of at most $s\le b^{1-\xi}$ bits (a range of
   size at most $2^s$), any function of a minimal-profile input
   and a positive trace.
2. For each $j$, a binary matrix $A_j$ with $k$ columns and rank
   at most $(1-\sigma)k$. The matrix can depend on the program.
   Its index is included in the record. It cannot be selected
   afresh from $z$ without paying for that index.
3. The common information is $(z,j,A_jX)$, with unrestricted
   dependence of local readouts on this entire tuple.

Suppose for **every** two positive traces in a common fiber at
least one specified port at each ternary table that could have a
positive residual is the same, outside at most $\alpha k$ exceptions.
The exceptions may depend on the pair. More generally
it is enough that at most $\alpha k$ sites of
the pair have $d_v>0$. For example the specified port at each
such gate can be a function of the common information, without
any requirement on the other two. Then

$$
                              V=\Omega_{\sigma,\xi}(N\log N).       \tag{9}
$$

It suffices to have the description on a positive constant fraction
of programs, since almost all programs are good for any graph.
If instead only sites with $d_v>1-\delta$ are bounded by $\alpha k$
on common fibers, for any fixed $\delta>0$ at most $1/2$, then

$$
                         V=\Omega_{\sigma,\xi,\delta}(N\log\log N). \tag{10}
$$

Both counts can also use the pruning in §6. For (10) it suffices
to exhibit one allowed prescription with pruned count at most
$\alpha k$ on each common pair. For (9) it suffices to bound the
pruned count almost surely under the actual splitting law.

For another variant of (9), allow unlimited tripods on common
fibers provided that after the canonical split at most $\alpha k$
ends lie in components with more than some fixed $t$ ends, almost
surely there. The constant can depend on $t$. For $t$ growing
through $t_*$ the corresponding bound is $\Omega(N\log N/t)$.
These are restrictions on **the computation at the sampled
profiles**. Counts of gates on other inputs can be arbitrary.
The port condition can be checked just by functions on a single
trace. A simple specialization for a circuit with AND, OR, XOR,
NOT and binary copies asks that each copy signal and one signal
of each AND or OR, except at $\alpha k$ gates, be functions of
the common information. XOR constraints never have three flips.
There is no bound on the number of controlled copies or gates.

**Proof.** From the law of the first input and trace choose a
most frequent record $j_0$, of mass at least $2^{-s}$. Draw $h$
uniformly from $\ker A_{j_0}$ independently of everything else.
This mixture of fixed masks is legal in (6)–(8). Given $z$ and
the coset $A_{j_0}X$, $X$ and $X+h$ are independent uniform
members of that coset, and the two traces are independent given
their inputs. Thus
$$
 \Pr[j_1=j_2=j_0]
  =\mathbb E\left[\Pr(j=j_0\mid z,A_{j_0}X)^2\right]\ge2^{-2s}.
$$
This event automatically matches the selected sketch, without
conditioning the expansion. The kernel has dimension at least
$\sigma k$. A Hamming ball bound gives
$\Pr[|h|<\alpha k]\le 2^{(H_2(\alpha)-\sigma)k}$, by weighting
binomial coefficients with a Bernoulli parameter $\alpha$.
Hence common fibers with $m\ge\alpha k$ have probability at least
$2^{-2s}-2^{-\sigma k/2}$. This dominates $2^{1-R}$ since
$R=\Theta(b^{1-4/d}/w^{17/16})$ and $4/d<\xi$.

On these fibers the tripod count is at most $\alpha k$ under
the first hypothesis and the near-unit count is at most $\alpha k$
under the second. Both are below $2m-(\alpha/2)k$. Apply (8)
or (7), respectively, to exclude the corresponding small-volume
regimes. The bounded component variant follows directly from (6)
with $tV/\ell\le\alpha k/2$. This proves the claims.

Thus even when a small nonlinear control can select a different
linear measurement system from a very large menu, branching cannot
all be supplied by those measurements and the invariant words.
For example a common bank parity broadcast in a million copies
still has rank one. This argument charges the measurement rank
once. It does not charge each occurrence as a fresh bit.


### 7.1 A consequence for individual classes of traces

In fact take just one event $E$ in the first input and trace,
of probability $\nu$, and one sketch of the stated rank. Suppose
the bound on branching holds between members of $E$ agreeing on
the sketch and $z$. In the corresponding small-volume regime,
the very same proof gives
$$
                   \nu^2\le 2^{1-R}+2^{-\sigma k/2}.
$$
Thus a cover by such events, even overlapping and with different
sketches, needs exponentially many members in $R$. No counting of
possible matrices or trace descriptions is involved.

### 7.2 What the stronger test kills

For the recoding of §1.3 choose the $b$ left root bits as the
sketch. On a common fiber both banks agree on root bits. Changed
nonroot bits pass through separate XORs, through their selected
routes and meet only their mates. The unused reads stop at disabled
gates, and equal matched XOR outputs separate the downstream
computation. Thus all changed components have two data ends.
This works for any permutation network of controlled swaps with
separate ANDs for selected and unselected reads and controls
determined by program alone. For instance one can sort programmed
guard indices within labels by a fixed list of adjacent comparisons.
All subsequent color and threshold computation is unrestricted
behind the invariant outputs. Equation (9) in its component form
excludes a linear implementation of this kind for the new test,
despite saturation on the complementary pair. It also excludes
a generalization with an arbitrary small shared record selecting
the root measurements and arbitrary bounded component sizes on
the resulting fibers. This is a class theorem with actual
implementations at larger volume.

The distance example in §1.2 uses a different escape. Nonempty
small flips are forbidden by the *external* support. At fixed $z$
in §2 every $X$ is allowed whenever the profile accepts. A
per-word code restricting that bank directly would therefore
erase required ones. A hidden code with systematic inputs can
still have large distance on internal wires. The external argument
does not force large components for such a code. If it contributes
a factor identically one, it can be summed away, with paths lifted
through the input forks. Essential interaction with the rest of the
join is the unresolved case.

## 8. Adversarial checks and scope

* A positive tripod excess is a statement about a *two-row
  product*. A missing single row need not rule out a different
  antipodal pair. Even if one can reconnect three arms at a
  table, their far ends may meet on a cycle. Eight independent
  boundary choices do not follow. The only local modifications
  used in (7) are sampled outcomes of actual positive terms.
* Uniform masks or several traces cannot be assumed to kill
  full-rank linear readouts. If a separate copy reads each $X_i$
  bit, the sketch determining all copy signals can require rank
  $k$ even for fixed $z$. The kernel argument then has only
  $h=0$. Also a sketch chosen privately after seeing $X$ need not
  be shared by $X+h$. Picking a popular **fixed** index before
  the draw is essential.
* The high-probability estimate is for the new threshold. For
  the original singleton experiment, an abstract priority order
  can expose only a few blocks on many samples. Its mean charge
  is $k+w$. It would be invalid to transplant (6) there.
* A trace quartet in the probe uses left masks $0,1,6,7$ in each
  three-bit word with matching right masks. Every pair with
  difference seven has six ends together per block. All other
  pairs have only two-end components. This falsifies extrapolation
  from the complementary pair alone. No mutual independence of
  the six comparisons is used.
* In (6)–(10) the color list is fixed before the graph is given.
  A good program can depend on the graph. The analysis works
  with arbitrary positive real trace products. Neither compactness
  of the weights nor a lower bound on the probability of a
  particular *global* trace was used.

The remaining gap can now also be phrased as follows. A linear
candidate on the threshold test must, for typical programs and
each fixed mask, retain nearly one pruned branching site per
changed end, even under the allowed adversarial local choices of
§6. On any event of appreciable mass this branching must escape
every fixed linear sketch with a constant fractional rank deficit,
even conditional on $z$. We have no argument that an arbitrary
linear join must admit such a sketch or any other simplification
contradicting this conclusion. In particular a linear upper bound
on the number of ternary sites with a large unspecified constant
does not suffice.

## 9. Exact finite reproduction

From the worktree root run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_35b_essential_tripods_and_unconditional_superlinear_vplus/probe_seam35b.py)
~~~

The probe starts with an assertion guard. All calculations use
integers and fractions. Quadratic irrational entries use pairs
of rational coefficients with exact sign comparison by squaring.
The physical circuit compiler gives a fresh port per read, expands
each fanout into ternary equality, terminates unused exterior bits
individually, and checks the incidences. Forced gate outputs remove
the need to enumerate invalid completions of deterministic tables.
The cyclic weighted example enumerates all internal assignments.
Volumes below omit fixed headers.

* The repetition, eight-bit linear and majority dictionaries give
  respectively 2, 16 and 8 ones and 6, 240 and 1,016 zeros, at
  volumes 298, 15,683 and 73,889. The half-free example has 16
  ones and 48 zeros. The eight-bit instance uses the all-ones
  parity row and the three coordinate rows on binary indices,
  adds their sum and pads by repeated pairs to six reads per bit.
  It has distance four. This is a finite even-check example,
  without the regular random right degrees of the existence proof.
  The two cyclic weighted repetitions give four YES inputs with
  four positive traces each and 60 NO inputs.
* In the colored layouts $w=3$, $Q_0=z_2+z_0z_1$, $Q_1=z_2$.
  The probe constructs the signed slots, checks prefix equations
  and the guard-flag threshold, and projects the formula by
  enumerating legal triple implications and matching guards.
  The three-label threshold two uses the three pairwise positive
  clauses on flags. Color registers have two entries and label
  bases are spaced by $16M$. Each data slot varies once. Both
  copies of the guard and color fields are checked against the
  program changes. Only the first low bit of each needed control
  is read. These small forms test the layout, not the random
  rank property.
* Two blocks in one label over all shifts and colors give
  24,576 YES and 8,192 NO. Direct and recoded volumes are 32,745
  and 32,805. Three one-block labels with colors $(0,1,0)$ give
  131,072 of each at volumes 106,362 and 106,452. Both circuits
  are evaluated on every input. Every complementary YES pair
  is checked for its exact component and tripod counts. The
  additional quartet checks cover 640 and 4,096 starting words
  respectively, with all six comparisons each.
* The splitting checks exhaust all 256 supports and $7^4$ small
  integer antipodal lists, giving 108 and 504 with excess.
  A six-table ring of local product lists $(5,1,1,1)$ checks all
  4,096 splitting outcomes. This is a conditional splitting
  experiment, with no Boolean normalization claim for the ring.
  All six ends are isolated with probability $139/15625$.
* Core tests include shared triples, diffuse outside neighbors,
  private coins and repeated slots. In two trios of blocks the
  free variables are each used three times. On each trio use
  $x^T S^j y$ for $j=0,1,2$ with a nilpotent shift on 48 bits
  and pinned balancing axis. Nonempty polar ranks range from
  92 to 192. The 2,916 relative comparisons have maximum error
  $2/70368744177665$. Four-bit versions are checked by summing
  all inputs.
* Threshold priority is evaluated on all 4,096 six-label,
  two-block profiles at threshold three. The three extension
  totals are 240, 192 and 64. A larger binomial tail test uses
  16 extra hits. The record experiment checks 24 exact coset
  collisions with trace-dependent records and different sketches.
  Separate numerical checks compare the transfer bounds per $k$ using
  integer exponents, and the collision and Hamming-ball probabilities
  for $k=512$. These are arithmetic examples for the inequalities,
  without a claim of a join realizing the test budgets.

These tests check the stated finite examples and proof mechanisms.
The asymptotic union bound, rank guarantee, transfer and class
lower bounds rest on the arguments above.
