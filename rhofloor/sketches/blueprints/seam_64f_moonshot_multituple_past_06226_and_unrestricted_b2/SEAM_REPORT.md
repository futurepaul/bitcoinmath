# Seam 64F · Center the anchor tuples before contracting the cells

Stage 1 on `9c8cef8`. [Standalone rational replay](probe_seam64f.py).
These are proof proposals for independent review. Logs are binary unless
marked otherwise, $N=2^k$, and size counts variable occurrences.

* **Universal composition.** For a uniformly random Boolean table $g$ on
  $k$ bits, with probability $1-o(1)$ simultaneously for all $m\ge1$,
  every deterministic $U_m\diamond\mathrm{KW}_g$ protocol with $T$ raw
  disagreement leaves satisfies
  $$
      \log T\ge m+v_* k-O(\sqrt k),\qquad
      (4-5v_*)(1+v_*)^2=8v_*^3,\qquad
      0.64262964<v_*<0.64262965.                              \tag{1}
  $$
  There is no condition on row reads. The new ingredient is a signed sum
  over **all injective anchor tuples**. Each coordinate becomes a centered
  empirical process. Randomly separating the anchor indices lets us apply
  a vector Bernstein bound successively even to a section selected by the
  same samples. The regular term pays for a second moment directly. This
  removes the support square of [63F (9)](../seam_63f_third_repricing_past_062246_and_unrestricted_b2/SEAM_REPORT.md).
  Loop 4 also gives a converse for the new estimates.
* **Explicit full binary basis.** I give a family of masks of combined
  formula size $O(N^2/k^2)$ escaping 63F (19) in **every** common payload
  recoding, and a coded selector that defeats this family. Any formula of
  size $\le N^2 2^{\sqrt k}$ for the new selector must implement the
  following simultaneous recovery and privacy property. A cut into
  $2^{(2+o(1))\sqrt k}$ or fewer binary answers recovers the selected bit
  exactly. Even with $\sqrt N$ bits of shared payload information, public
  adaptive access to a constant fraction of the raw address blocks, and
  the entire address made available for choosing and decoding the answers,
  **any** $\lfloor\sqrt k/8\rfloor$ adaptive answer probes have success
  $\le 1/2+o(1)$ under the law below. Shared information may depend on the
  initial address queries. At $N^{9/4}/k^5$ there is a three-probe version
  with $N^{1/8}$ advice bits. No decomposition of the clippings is assumed.

The second result is a structural dichotomy. I have no exclusion of the
required joint correlations for unrestricted formulas, hence no
unrestricted $\omega(n^2/\log n)$ lower bound. I do not claim $2k/3$,
scalar KRW, a Lean verification or priority.

## Loop 1 · Keep all the choices of repeated positions alive

### Protocol reduction and probabilistic inputs

Use the cut and the following local inputs from
[56F, Loops 1–4](../seam_56f_beyond_halfk_universal_comp_and_unrestricted_b2_formulas/SEAM_REPORT.md),
[58F, Loops 1–3](../seam_58f_beyond_three_fifths_universal_comp_and_unrestricted_b2/SEAM_REPORT.md)
and 63F, Loops 1–4. I specify the uniformities because they matter for
the new cancellation. Put $v=v_*$ or $v=321/500$ and take
$$
 \gamma=2v-1,\quad p=\lfloor\sqrt k\rfloor,\quad
 s=2^{\lfloor vk\rfloor-32p},\quad H=2^{\lfloor\gamma k\rfloor},
 \quad D=N/2,\qquad q=64(p+1)k .                              \tag{2}
$$
Prune empty rectangles. A raw disagreement leaf fixes an oriented
literal true for Alice and false for Bob. Every reject rectangle has
a single common label vector $j$, so assign it the positive variable
$P_j$. Use OR at Alice splits and AND at Bob splits. For each payload
the formula at a rectangle dominates the named bit on Alice inputs
and is dominated by it on Bob inputs, inductively. Equal inputs at
the root give $P_{g^m(X)}$ with $T$ address occurrences.

Cut into at most $\max(1,12T/s)$ connected pieces with at most two
child holes each and address cost $\le s$, as in 56F. At fixed $X$,
tie the requested coordinate across pieces and privatize all others
by piece. Monotonicity sandwiches the result between the coherent
extremes, hence it remains the requested bit. At a deepest piece with
disjoint possible output sets at requested values zero and one, the
children have common attainable outputs at both values, jointly by
privacy. Fix those holes. The resulting clipping projects to the
requested coordinate on the whole payload cube.

For each clipping use the disjoint Boolean cells $f_j$ of 58F. Contract
onto live leaves, recording a unary map on each chain by its two image
bits. All realized projections factor jointly through at most $4s$
bits of payload information, so at most $4s$ distinct indices occur
(one is possible without any live leaves). Give those indices distinct
$q$-bit columns. A cell tests equality of the $q$ clipping responses
to the indicated column. It covers the corresponding projection.
On every slice varying at most $p$ rows of total occurrence weight $w$,
at most $64\max(1,w)$ cells occur for a suitable choice of columns.
Indeed the contracted tests cost at most $8qw$ bits for $w>0$ and
guessing $64w$ witnesses and indices costs at most $(p+1)k$ bits per
hit. Independent fair columns pay $q$ bits per hit. Sum over $w$ and
exclude aliases. This slice statement includes cells hit only on
counterfactual inputs.

Take uniform $U$ on a fixed domain of $D$ words and a uniformly balanced
sign table there. Rows of prescribed labels $z_i$ have independent
densities $1+z_i g$ relative to $U$. For a full random table one can
first sample $D/2$ representatives of each sign without replacement.
The two classes have enough words with high probability, and conditional
on their union the labels are uniformly balanced by symmetry.

Write $h_i$ for the address occurrences of used row $i$, and let
$z(j)$ maximize the probability of cell $j$. Replace rows with
$h_i>H$ by uniform rows before any differentiation. The transfer
of 56F (4) on $n$ such rows, at moment $p$, has relative multiplier
$[2\exp(A^2/(2D)+2RA/D)]^{1/p}$ on $\Pr_U(E)^{1-1/p}$, with
$A=(2^p-p-1)n$, $R=\lfloor D/A\rfloor$. Fewer than $2^{D-R}$
balanced tables fail per event. Skip empty transfers. Here $n\le s/H$,
$A^2=o(D)$ and $R\gg sk^C$ for every fixed $C$. This covers all
simplified tests on fixed light sections by description, naming only
used rows locally. Split at uniform probability $N^{-4}$ and integrate
against the cell's own light law. With $P_j(t)$ the probability using
uniform heavy rows and light densities $\rho_i=1+t z_i(j)g$,
$$
 \mathcal K=\sum_j\max_z\Pr_z(f_j)
 \le 2^{O(\sqrt k)}\sum_j P_j(1)+4sN^{-3}.                   \tag{3}
$$

### Taylor expansion

Condition on the uniform heavy values. Expand the sum through order
$p-1$ at zero with order-$p$ integral remainder. The constant term
is at most one. For an ordered distinct tuple $I$ of $a$ light rows,
a term of the derivative is
$$
   \mathbb E_{X,Y}\prod_{i\in I}g(Y_i)
       \sum_j\left(\prod_{i\in I} z_i(j)\right)
                            \Delta_I f_j(X;Y).                 \tag{4}
$$
Here $Y$ are independent uniform replacements and $\Delta$ takes
replacement minus base. Balance kills all missing replacements.
At zero there is one common product base $X$. In the remainder use
one cell at a time with its own product base at $0\le t<1$.

Partition the $Y$ by exact word equality. There are $u$ singleton
positions $J$, $\ell$ pairs and $b$ positions in $e$ larger blocks,
$a=u+2\ell+b$, $3e\le b$. Pay $D^{-\ell-b+e}$, use independent
uniform words per block and impose mutual distinctness. Expand the
larger differences, fixing their positions and corner values at cost
$\le 2^b s^b$. Retain their word exclusions. Orient each pair by
position in the tuple into anchor and copy. Fix the singleton and copy
indices for now. **Sum the anchor indices before taking an absolute
value.** None of the other indices can serve as an anchor.

**Attack.** At positive $t$ pooling the cells in (4) would mix different
base laws. Even at zero the maximizing vectors need not agree. For
one row and complementary cells testing its two labels the sum of
maxima is two and every common law gives sum one. The finite orders
below preserve the different coefficients under the common base.
The remainder pays the number of cells.

## Loop 2 · An exact identity for the injective sum

Let $L_0$ consist of the singletons and copies. With $y$ the $\ell$
copy alternatives define a vector
$$
 F_j(X;y)=\Big(\prod_{i\in L_0}z_i(j)\Big)\sigma_j
   \mathbb E_{Y_J}\!\left[
   {\bf1}_{\rm distinct}\prod_{i\in J}g(Y_i)
                    \Delta_{L_0} f_j(X;Y_J,y)\right].          \tag{5}
$$
Here $\sigma_j$ collects the fixed larger-block signs, labels and corner
signs. The indicator includes the exclusions among all block words,
including the coordinates of $y$ themselves. Pair signs square to one.
The vector has one component in the remainder. All unused light rows
are available for the anchor sum, indexed by a set $A_0$. For such a
row put
$$
       M_i=\frac{\delta_{X_i}}{\rho_i(X_i)}-U,\qquad
       Z_i=\operatorname{diag}_j z_i(j).                       \tag{6}
$$
At zero use $\rho_i=1$ for every cell. The full signed sum over the
anchor tuple in (4), after extracting the partition weight, is
$$
  \mathbb E_X{\bf1}^{\mathsf T}
   \sum_{i_1,\ldots,i_\ell\in A_0}^{\rm distinct}
                 \left(\prod_{h=1}^\ell Z_{i_h}M_{i_h}^{(h)}\right)F(X;\cdot).
                                                                    \tag{7}
$$
The superscript integrates argument $h$. To verify, expand each
anchor difference. At a replaced anchor delete the old base and
integrate the common uniform alternative as the new base divided by
its density. The copy now takes that base word as its alternative.
At an unchanged anchor integrate the uniform copy alternative with
a minus sign. Distinct anchor indices permit all these substitutions
simultaneously. After substitution the vector (5) is **the same
function of $X,y$ for every anchor assignment**. The factors $Z_i$
are outside, even when a label is chosen using the whole table.

Color the available **row indices** independently in $[\ell]$.
For a fixed coloring put
$$
   \mathcal T_h=\sum_{i\text{ of color }h} Z_i M_i^{(h)} .
   \qquad
   \sum_{\rm distinct}\prod_h Z_{i_h}M_{i_h}^{(h)}
       =\ell^\ell\mathbb E_{\rm colors}\prod_h\mathcal T_h .     \tag{8}
$$
For $\ell=0$ use the identity. Each injective assignment survives
with probability $\ell^{-\ell}$ and every repetition is excluded.
In particular conditioning on the samples of colors $<h$ leaves the
samples for $\mathcal T_h$ independent. This coloring is independent
of the word coloring used for the singleton signs.

**Attack.** Centering applies to deterministic sections. There is
generally no zero mean in (7) because $F$ itself uses $X$. For example,
with $U$ fair and $F(X;y)={\bf1}_{y=X_1}$, the operator
$(\delta_{X_1}-U)F$ is always $1/2$. In the three-anchor test on
four available rows each ordered injection survives exactly three
of 81 colorings. At $t=1/3$ the first test has original and centered
values $-32/9$ versus $-7/3$ after dropping the subtraction.
That test uses general two-word kernels to isolate centering.
A second replay imposes the genuine distinct-word restriction for
three pairs and a singleton over four words. It holds the three
copy bases and the singleton base fixed, sums over all 24 block-word
assignments and all six injections into three available anchors,
and tests two disjoint cells at $t=0,1/3$. Clearing the factor
$12^3 4^4$ in the anchor and block averages gives matching integers
$8586,31374,-8784,36864$, before the separate partition weight.
Using the same samples in all slots without excluding equal indices
would also include illegal assignments.

## Loop 3 · Vector concentration with the section still adaptive

Write $T_H b$ for the mean of the $H$ largest values of a nonnegative
function on **distinct** words. Use $\lesssim$ for a $k^{O(1)}$
factor per position. For every fixed tree, law, partition and row
coloring, the following estimate holds outside a base event of
probability at most $\exp(-k^4)$, increasing polynomial factors as
needed. At stage $h$ let $B(y)$ be any current vector section in the
dictionary below and $b(y)=\|B(y)\|_1$. Then
$$
 \|\mathcal T_h B\|_1\ \lesssim\
   (1-t)^{-1}\left[\sqrt{sH}\,(Ub^2)^{1/2}+H T_H b\right].     \tag{9}
$$

For the proof, condition on earlier colors' bases and first take a
deterministic section. Delete the largest $H$ words of $b$ using fixed
ties. The largest sample multiplicity is at most $k^5$ except with
probability $\le D(2s/D)^{k^5}$ by choosing the sample positions.
On the deleted words this bounds the total sample contribution by
$k^5(1-t)^{-1}H T_H b$, and the subtracted uniform contribution by
$(s/D)H T_H b$. For the residual $B'$ test any sign vector $\eta$
on the active components. The independent summands in
$\eta^{\mathsf T}\mathcal T_h B'$ have mean zero, absolute value
$\le 2(1-t)^{-1} T_H b$ and total variance $\le s(1-t)^{-1}Ub^2$.
This uses $|\eta^{\mathsf T} Z_i B'|\le b$ and one cancellation
of the density in the second moment. Bernstein with tail parameter
$k^{C+6}H$ gives (9) for all the required signs and sections. For
example for independent centered variables bounded by $K$ and total
variance $V_0$, expanding the exponential at $\lambda K\le1/2$
gives log moment $\le\lambda^2 V_0$. Taking the smaller of
$\sqrt{q'/V_0}$ and $1/(2K)$ gives two-sided tail $\le2e^{-q'}$
at $2\sqrt{q'V_0}+4Kq'$. Zero bounds follow directly.

**Which dictionary?** Fix the sign table, the tree and the entire
array of label coefficients before drawing any bases. There is no
union over this array in (9). As $X$ varies, (5) as a function of
*all* the pair alternatives belongs to a deterministic list of size
$\le 2^{k^C H}$. Retain the $u+\ell$ marked rows in the $q$ tests
after fixing all other inputs. Their combined occurrence weight before
testing is $\le pH$. The contracted tests, marked base words, exclusions,
the active column list with indices and signs, and positions fit in
$k^{O(1)}H$ bits by Loop 1. The singleton integral can use the fixed
$g$. All components outside the list vanish for all alternatives.
After applying the previous operators to **every list member**, the
conditional list has the same cardinality. Fix later alternatives in
all possible ways, costing $\le pk$ more bits. Earlier operators are
diagonal in the cell indices, so the number of active components stays
$\le k^{O(1)}H$. Include all their sign choices to recover the vector
norm. With $C$ large enough the union in Bernstein is valid. It covers
the actual section selected using even the current or future samples.
The probability estimate is integrated for each fixed coloring, tree
and $t$. It requires no simultaneous success over the trees.

Iterate (9) pointwise, from the last output back through its input
norms. The two positive scalar operations are monotone and subadditive
by Minkowski and the maximum over $H$-sets. Thus each of the
$2^\ell$ branches chooses a regular RMS or exceptional top mean at
each slot. At the innermost stage the signed singleton contraction of
58F (3) gives
$$
 \|F(X;y)\|_1\lesssim
     2^{au/2}D^{-u/2}\prod_{i\in J}\sqrt{h_i}
             \left(\mathbb E_{Y_J} B_{L_0}^2\right)^{1/2}
             +N^{-10p},\qquad B_I=\sum_j|\Delta_I f_j| .       \tag{10}
$$
Indeed maximize over one sign per active component **at fixed $y$**.
The signed dictionary allows all such choices. Briefly, color words
into $u$ classes and contract in increasing $h_i$ order. With earlier
sign classes fixed, the first rows through $i$ and all later corners
use at most $2^a k^{O(1)}h_i$ bits. Apply the independent-sign
exponential bound at $2^{a/2} k^C\sqrt{h_i/D}$ times uniform RMS,
then iterate inside the square. Conditioning on balance costs at
most $D+1$. The bad coloring fraction after Markov and the coloring
multiplier $u^u$ give the stated negligible error, as in 58F.
With no singletons just use $B_{L_0}$. This is the only step after
(3) needing simultaneous sign-table success over all trees.

**Attack.** Summing scalar Bernstein bounds over cells can lose the
full slice length. Applying the singleton bound before subtracting
the anchor means can destroy centering. Conditioning on all of $X$
to choose the dictionary member also destroys the tail estimate.
The vector list and conditional order above avoid all three losses.
On failed base events a crude bound $s^{O(p)}2^{O(p^2+p\log k)}$
times $(1-t)^{-\ell}$ suffices even after summation. The additive error
of (10) sees at most $k^{O(a)}s^\ell(1-t)^{-\ell}$ from the
positive operations before tuple summation.

## Loop 4 · A root above 0.64 and a converse for this calculation

Use the following derivative input of 63F (8) at zero degree toll.
With at most $p$ free rows of total weight $O(pN^x)$ outside $I$,
independent fresh copies from the product base and any additional
fixed rows,
$$
 \sum_{I:\,|I|=n}^{\rm ordered,\ distinct}
      \mathbb E \sup_{\rm free} B_I^2
       \lesssim (\sqrt{sN^x})^n .                              \tag{11}
$$
To recall why, the vector of chain endpoints on contracting onto the
free rows has length $k^{O(1)}N^x$ and total De Morgan cost in leaves
$O(qs)$, using both endpoint choices. A nonzero difference for any
free setting implies nonzero signed corner counts of this record.
The mean squared difference of a random parity sign on the record is
the sum of squares of those integer counts. Each parity has a bounded
polynomial approximant to error $N^{-90p}$ of degree
$k^{O(1)}\sqrt{sN^x}$ by multiplying the individual 56F sign
approximants and using Cauchy on their degrees. For fresh copies the
difference energy is $2^n$ times the squared orthogonal mass on row
supports containing $I$. Count tuples below the degree by its $n$th
power, use the negligible squared approximation tail above it and
$B_I^2\le 4^n$ on each cube. With no free rows take test outputs as
the record. This proof allows different maximizing choices for
different tuples.

### Count the retained differences just once

Bin exceptional copies by $w_i=2^{\lfloor\log h_i\rfloor}=N^{d_i}$,
$0\le d_i\le\gamma$. For any $0\le x\le\gamma$ call an exception
high if $d_i>x$, low otherwise. Keep the same branch from (9) before
this designation. At a high exception use
$T_H f\le (T_H f^2)^{1/2}\le(D\,Uf^2/H)^{1/2}$.
At a low one use a supremum. All remaining RMS operations, including
(10), can be combined under one square root, pushing suprema inside
for upper bounds. Expand the low differences, fix those positions
and their bases first, and retain their arbitrary alternatives as
free arguments. The count per low position is $\le s N^{-d}$.
Cauchy over the remaining tuples and bases gives the square root of
the product of two sums. In the count sum, the weights for each
singleton sum to at most $s$, regular copies cost $s$ choices and
high ones $sN^{-d}$. The energy sum is (11) for the singletons and
regular and high copies. Now integrate the low bases.

In particular a regular pair costs
$D^{-1}\sqrt{sH}\sqrt{s}\,(sN^x)^{1/4}$. At nominal $s=N^v$,
put $C=2-v-2\gamma=4-5v$ and $B_0=4(1-v-\gamma)=8-12v$.
The exponents multiplied by four are
$$
\begin{array}{c|l}
 U &3v+x-2\\
 R &5v+2\gamma+x-4\\
 E(d)&-B_0-4d+{\bf1}_{x<d}(C+2d+x).
\end{array}                                                     \tag{12}
$$
A low exception pays $D^{-1}H sN^{-d}$. A high one pays
$D^{-1}H\sqrt{D/H}\sqrt{sN^{-d}}(sN^x)^{1/4}$.
Larger blocks contribute $4b(v-1)+4e\le0$. A regular pair used to
pay $6v+\gamma+x-4$ in the RMS column of 63F. The saving $v-\gamma$
comes from the centered sum (7), which that column had already
replaced by an absolute measure.

### Continuous certificate

Average the logarithms of the bounds on a fixed positive branch.
Let $F_*(x)$ be the following candidate cumulative mass, including
an atom at zero, up to the first point $t_*$ where it reaches one.
Keep it at one thereafter.
$$
 F_*(x)=2-\frac{2v}{C^{1/3}(C+3x)^{2/3}},\qquad
 C(C+3t_*)^2=8v^3 .                                            \tag{13}
$$
For $321/500\le v\le v_*$ the atom is $B_0/C\in(0,1)$ and
$t_*\le\gamma$, since $C+3\gamma=1+v$ and
$4+3v-6v^2-13v^3$ decreases through zero. For a law with cumulative
$F$ the exceptional test on a right limit is
$$
 (C+2d)F(d)+\int_{[0,d]}x\,dF(x)
    =(C+3d)F(d)-\int_0^d F(x)\,dx\ \le B_0+4d.                 \tag{14}
$$
Equality holds for (13) up to $t_*$ by the zero atom and
$2F_*+(C+3d)F_*'=4$. Afterward the left side has slope two.
Ties omit the atom at the test point, including the zero tie.
At $t_*$ equality yields
$\mathbb E x=B_0+2t_*-C\le B_0+2\gamma-C=2-3v$.
Thus $U$ passes and $R$ has another $2-2v-2\gamma=4-6v$
of slack relative to $U$. This proves nonpositive nominal costs
even at the root.

Conversely if $v_*<v\le2/3$, the untruncated (13) has
$F_*(\gamma)<1$. For any passing law use (14) at every $d<\gamma$
by right limits. With $G(d)=\int_0^d(F-F_*)$, one gets
$(C+3d)G'\le G$ almost everywhere. Multiplying $G$ by
$(C+3d)^{-1/3}$ shows $G\le0$ since $G(0)=0$. Even allowing a cap
atom, the mean is at least
$\gamma-\int_0^\gamma F_*=B_0+5\gamma-(C+3\gamma)F_*(\gamma)
>2-3v$. Above $2/3$ the singleton alone fails. This converse is
only for mixtures of (12). In particular the proof does not make
the empirical exception vanish.

### Rational alternative and CEGIS

The numerator of the cubic at the two endpoints of (1), over
$10^{24}$, is respectively $38590132567534528$ and
$-169584840479267625$. Here is a separate finite certificate at
$0.642$. Put $o=2000$, $V=1284$, $G=568$, $C_0=1580$,
$L=592$, $B=10^{10}$. Use sites $i/o$, $i=0,\ldots,G-1$.
Starting with prefix units $f=0$ and first moment $j=0$, take
$$
 n_i=\min\left(B-f,\left\lfloor
  \frac{(L+4i-2)B-(C_0+2i)f-j}{C_0+3i}\right\rfloor\right),
 \qquad (f,j)\gets(f+n_i,j+i n_i).                            \tag{15}
$$
The first and last units are $3734177215$ and $512639$, final
$f=B$, $j=1421680941247$. In units $oB$ the exceptional slack is
$(L+4i)B-(C_0+2i)f-j$ with the strict prefix at ties and left
limits, closed on the right. It increases between sites by slope
$4B-2f$ per tick. The zero tie uses the empty prefix and the cap
has no outward side. The replay checks all 1,705 sides against a
separate sum of squared costs. For a lift $\delta/o$ holding the
law fixed, the loss rates are $3B,9B,12B-5f$ for $U,R,E$.
The extra interval beyond the old cap has increasing slack.
The respective minimum slack-to-rate ratios are
$$
 \frac{19439686251}{10^{10}},\qquad
 \frac{3018319058753}{9\cdot10^{10}},\qquad
 \frac{800000012}{4053164557}.                                \tag{16}
$$
The last ratio binds at zero from the right. Gen-3 `peak.py`
CEGIS starts with $0\le\delta\le10$ and adds just
$101329113925\delta\le20000000300$. Its dual multiplier is the
reciprocal of that coefficient. This replay uses no numerical
logarithms or numerical offsets to decide ties.

### Finish the interpolation

For $u,r,h,l,b$ singletons, regular pairs, high and low exceptions
and larger positions, the coefficient of $\log_N s$ in the fourfold
cost at fixed capacities is $3u+5r+3h+4l+4b\ge a$. The discount
in (2) therefore saves at least $8pa$ bits. The singleton loss
$au/2$, coloring, binning, partitions and polynomial factors
$O(a\log k)$ fit, as do $4s$ remainder cells when $a=p$.
Every uniform retained replacement can be converted to its fresh
base law at cost $(1-t)^{-1}$ inside the square. Including (9),
the total likelihood power is
$$
             \ell+(u+r+h)/2\le a .                            \tag{17}
$$
Up to $1-N^{-4}$ the integral against $(1-t)^{p-1}/(p-1)!$
therefore loses at most $4\ln N$ for the remainder. Beyond that
point use the original derivatives at cost at most
$4s^{p+1}2^p N^{-4p}$ after integration. All positive orders are
$o(1)$, giving $\mathcal K\le 2^{O(\sqrt k)}$ by (3).

For a uniform name and independent row draws on its fibers a fixed
clipping hits with probability at most $2^{-m}\mathcal K$.
For $m\ge k/4$ the four hole assignments and the cut count give
$T\ge 2^m s/(48\mathcal K)$, excluding the single-piece case.
For smaller $m$ set the payload to return the first label and fix
other rows on the original domain. There are $2^{O(w\log k)}$
simplified formulas with $w$ leaves on $k$ bits, giving
$T=\Omega(N/\log k)$ with high probability. This proves (1),
also for depth since the protocol has at least $T$ leaves.
Only local names were used, so there is no union over $m$.

## Loop 5 · Small masks outside every recoding, and a selector that removes them

The right test for the next example involves simultaneous prediction
of many payload functions. A single parity can be made one coordinate
by a permutation.

### An elementary code for both constructions

For $d$ message bits take $r=\lceil\log(2d)\rceil$ and
$m_0=\lceil d/r\rceil$. Pad to $m_0$ field elements in
$\mathbb F_{2^r}$. Evaluate their polynomial of degree $<m_0$ at
$2m_0$ distinct field points. Encode each symbol by a binary linear
map of length $8r$ and distance at least $r$. To construct the inner
basis, avoid the union of radius-$(r-1)$ balls around the previous
span. This union has size at most
$2^r 2^{8rH_2(1/8)}<2^{6r}$, since $8^8<2^5 7^7$.
The new coset has the required minimum weight. Lexicographic search
works in polynomial time in $d$, including finding a field polynomial
by trial division. The root bound on nonzero polynomials gives a
linear injection $E_d$ with
$$
  16d\le R_d=16m_0r\le32d,\qquad
              \operatorname{dist}(E_d)\ge R_d/16.             \tag{18}
$$
Use large $d$ throughout. Padding the length to the next power of
two still gives relative distance at least $1/32$.

### Attack on the old structural hypothesis

Use the selector of 63F (18)–(19), with $k$ rows of $k$ bits formed
by block parities, table $g$ and payload $P$ each of length $N$.
Put $b=2^{2\lceil\sqrt k\rceil}$ and $d=N/b$. Partition the payload
into $b$ disjoint messages $P^{(j)}$ of length $d$. Let $2^h$ be
the padded length in (18), so $h\le k$. For each group put
$$
       f_j(X,P)=\big(E_d(P^{(j)})_{\rm padded}\big)
                       [X_{1,1},\ldots,X_{h,1}].              \tag{19}
$$
Use a binary multiplexer over the padded code symbols. Each symbol
uses at most $d$ payload leaves by linearity. The combined address
count after leaving one variable per block is $O(N)$ and per mask
$O(d)$, fitting even the smaller cut in Loop 6 for large $k$.
Before restriction the total formula cost is
$O(N^2/k^2+Nd)=O(N^2/k^2)$, including the repeated parity trees.
These are explicit candidate clippings. They may also be connected
by XOR at $O(1)$ additional leaves. They do not compute the selector.

Take $g$ balanced separately within the two first-bit halves and
good for the old transfer. Such tables exist because the failure
bound in 63F (23) is exponentially small and the extra balances
cost only a polynomial factor. Choose an independent orientation
bit $\sigma_i$ per row and a representative of each label $c_i$
uniformly in the quadrant of first bit $c_i\oplus\sigma_i$ and
label $c_i$. At a uniform name the matrix is marginally uniform
after averaging over orientations and representatives. In each
fixed representative cube the first $h$ name bits permute the
code positions. Take one uniform suffix of the other $k-h$ name
bits. Across all prefixes this lists each padded code exactly once.

Suppose 63F (19) held for every (19) here, with the same arbitrary
permutation $P=\pi(Y)$, its own masks and error $N^{-1/2}$
per clipping. On the public cube send the mask messages of
63F (25), including the optional short descriptions on the cube.
The part on up to $\lfloor k/10\rfloor$ rows has binary degree at
most that number in the name bits, so its coefficients suffice.
The $O(\log k)$ extra half-row tables each cost $\le\sqrt N$.
Using $\sum_{i\le k/10}\binom ki\le 10^k/9^{9k/10}<\sqrt N$,
the total is $O(b\sqrt N(1+\log k))=o(N/k^2)$ bits.
The remaining predictions depend on at most $k/8$ specified
$Y$ coordinates per symbol. Across all requested code symbols
there are $O(Nk)$ incidences.

Force visible every coordinate with more than $k^5$ incidences,
at most $O(N/k^4)$ such coordinates. Hide every other coordinate
independently with probability $k^{-2}$. In one padded block of
length $D_0=2^h$ the number of symbols touched is at most
$\sum_i w_i H_i$ for incidence counts $w_i\le k^5$ of the
remaining coordinates and independent hiding indicators $H_i$.
The exponential chord on $[0,1]$ gives
$$
  \Pr\left[\sum_i w_i H_i\ge D_0/256\right]
   \le \exp\left[\frac{D_0}{k^5}
                     \left(-\frac1{256}+\frac{\exp(1)-1}{8k}\right)\right].
                                                                    \tag{20}
$$
The expected fraction of original errors per block is at most
$N^{-1/2}$ over the public experiment and the payload. By Markov
and a union bound, with failure $o(k^{-2})$ every block has
fewer than $D_0/256$ such errors and fewer than $D_0/256$ touched
symbols. Fill unavailable predictions arbitrarily. Nearest-codeword
decoding recovers all of $P$ because $2/256<1/64$.

Condition on the public experiment including the hiding mask. The
expected number of hidden independent bits is $(1-o(1))N/k^2$.
The messages plus a failure bit and a full payload on failure cost
$o(N/k^2)$ in expectation. This contradicts entropy, since $P$ is
bijective in $Y$. Thus even the combined 63F allowance including
its approximation and arbitrary common recoding misses this family.

### Replace the address by a linear map with distance

Use $R=R_{k^2}$ raw parity blocks of width $w=\lfloor N/R\rfloor$,
giving $Z\in\mathbb F_2^R$. With $M$ the $k^2$ by $R$ generator
matrix of (18), reshape $X=MZ$ into $k$ rows of $k$ bits.
Our new explicit selector returns
$$
           \operatorname{Sel}(g,P,Z)=P_{g^k(MZ)} .             \tag{21}
$$
It has $\Theta(N)$ raw inputs and is uniformly polynomial-time.
Fix any fewer than $R/16$ parity coordinates to any values.
The remaining columns still have rank $k^2$, since otherwise a
nonzero codeword is supported inside the fixed set. Thus uniform
remaining bits induce uniform $X$. More precisely, given the fixed
positions and values, a uniform completion can be sampled by
uniform $X$ followed by an independent uniform kernel coordinate,
using a public affine right inverse and kernel basis.

This works on each leaf of an adaptive decision tree reading fewer
than $R/16$ parity coordinates, as long as its branching is payload
independent and uses only the answers so far and public constants.
After such queries the $b$ masks in (19), applied to the corresponding
raw parity coordinates, cost only $b$ bits of payload advice in
total. Even if the code-symbol masks are replaced by arbitrary
functions of the payload and all the queried bits, their answers
still cost $b$ bits. Loop 6 allows this advice along with arbitrary
other computation in the clippings. At the distance itself fixing
the support of a minimum word loses a dimension. This explains
the strict erasure condition. No assertion is made that every
mask depending on the **encoded** rows can be frozen this way.

## Loop 6 · A necessary multiparty correlation for every small formula

Fix a good balanced table as below. Leave the least used variable in
each parity block and set the rest to zero. For a binary-basis formula
of size $L_f$ the live address count is at most $L_f/w$. Write
$s_0=\lceil\sqrt k\rceil$ and use a cut at
$S=\lfloor N2^{-s_0}\rfloor$ **live occurrences**. Include the
four or fewer constant child fillings of every piece. There are
$$
 J\le 4\max(1,12 L_f/(wS))
            =O(1+ k^2 2^{s_0} L_f/N^2)                        \tag{22}
$$
clipped binary answers $W_1(Z,P),\ldots,W_J(Z,P)$. A fixed payload
simplifies each to a tree described by $O(S\log k+1)$ bits over the
$R$ variables. Full knowledge of the answers recovers (21) by
composing the pieces bottom up. The cut uses only the tree and
occurrence counts, independently of $P$.

Here are the parameters for two versions. Integer budgets are rounded
down. In both versions let $\delta=2^{-\lfloor s_0/4\rfloor}$.
The quantity $j_t$ bounds $\log((1+J)^t)/k$ up to $o(1)$.
$$
\begin{array}{c|c|c|c}
 L_f\text{ at most}& t\text{ probes}&
         A\text{ advice bits}& j_t\\ \hline
 N^2 2^{\sqrt k}&\lfloor\sqrt k/8\rfloor& N^{1/2}&1/4\\
 N^{9/4}/k^5&3& N^{1/8}&3/4
\end{array}                                                     \tag{23}
$$

Draw uniform $Z,P$ independently. First allow the public coordinate
queries of Loop 5, then disclose **any** $A$-bit function of $P$
depending on that public transcript. The decoder now sees all of $Z$,
its name $c=g^k(MZ)$ and the advice. It may adaptively probe $t$
answers. Write $\alpha=\log_N A$, or use the exponent before rounding.
Its probability of predicting $P_c$ is at most
$$
 \frac12 + 2^{t-1}\delta+
 N^{j_t+1/64-(63/64)(1-\alpha)+o(1)}
                  =\frac12+o(1).                              \tag{24}
$$
The exponents are $-29/128$ and $-49/512$. This holds simultaneously
for every such formula and every choice of advice and probes. It
also applies to a decoder with its own independent random coins by
fixing them. In particular even a decoder given predictions of **all**
but $t$ pieces as functions of the public data and advice, with the
other $t$ indices chosen using those data, must incur probability
at least $1/2-o(1)$ of some prediction error if it uses the true
remaining entries and the actual composition. Otherwise it would
predict the target too often. Here one counts individual filled
answers, or charges up to four probes for an entire piece.

### Why an advice fiber may be arbitrary

Fix the public queries and a leaf. Fix also the independent kernel
coordinate of Loop 5. Then $Z$ is an affine function of uniform
$X$ and $P$ is still independent. The name $c$ is uniform by
balance, with $X$ given $c$ a product of its label fibers. Let
$a$ denote the value of the advice, with its true probability.
Fix a probe set $T$, $|T|\le t$, and for every payload index $i$
and fixed $X$ put
$$
 B_{i,T,a}(X)=
    \sum_{u\in\{0,1\}^{|T|}}
       \left|\mathbb E_{P\mid a}
        (-1)^{P_i}{\bf1}_{W_T(Z,P)=u}\right|.
 \qquad
 \sum_i\mathbb E_a B_{i,T,a}(X)^2\le 2\ln(2)(A+t).             \tag{25}
$$
Indeed Cauchy bounds the squared bias by the mean squared posterior
sign mean. For $|x|\le1$, $1-H_2((1+x)/2)\ge x^2/(2\ln 2)$ by
two derivatives and symmetry. Thus the expectation in (25) is
bounded by $2\ln(2)$ times $I(P_i;a,W_T)$ at this fixed $X$.
Sum using independence of the $P_i$ before disclosure and entropy
subadditivity after disclosure. Conditioning on one particular
advice value without averaging can invalidate this argument.

### Transfer a sampled test instead of the decoder

At fixed $i,T,a$, sample payloads independently on the advice fiber.
Estimate the signed masses of the $2^{|T|}$ atoms by empirical
averages and take their absolute sum. For $q$ trials the expected
sum of squared estimation errors is at most $1/q$ since a trial has
one signed unit entry. The expected absolute error of the estimated
bias is at most $\sqrt{2^t/q}$. Take
$q=\lceil 2^{t+10}\delta^{-2}\rceil$. With probability at least
$7/8$ the error is less than $\delta/4$. Use the median of $16k+1$
independent batches. The chance at least half fail is at most
$2^{16k+1}8^{-(16k+1)/2}<N^{-4}$. For the event $E$ that the
median exceeds $3\delta/4$,
$$
 (1-N^{-4}){\bf1}_{B_{i,T,a}>\delta}
 \ \le\ \Pr_{\rm samples}(E)\
 \le {\bf1}_{B_{i,T,a}>\delta/2}+N^{-4}.                       \tag{26}
$$
An important point is that the **sampled** event has a short
description at fixed samples. Give the simplified trees at every
sample, the signs $(-1)^{P_i}$ and the affine map from $X$.
The length is bounded by
$$
 k^{O(1)}+O(kq(t+1)(1+S\log k))
      \le N\,2^{-3\sqrt k/8+O(\log k)}=o(N).                  \tag{27}
$$
Neither advice fibers, payload strings, arbitrary decoder tables nor
the table $g$ need encoding. In particular the good set can be chosen
before all of them. At moment 64 on $k$ rows, use 56F (4) with domain
size $N$, $A'=(2^{64}-65)k$ and
$R'=\lfloor N/(64(2^{64}-65))\rfloor$. Its multiplier is
$\le 2N^{1/64}$ for large $k$ and its failure count per event is
less than $2^{N-R'}$. The union over (27) leaves a $1-o(1)$ fraction
of balanced tables good. The affine maps and the sample descriptions
can therefore be selected after the table.

Apply this transfer at fixed samples to $X\mid c=i$ and then average
the samples, uniform $i$ and the true advice law, using concavity.
By (25), (26) and Markov,
$$
 \Pr_{c,X\mid c,a}[B_{c,T,a}(X)>\delta]
 \le 4N^{1/64}
       \left(\frac{8(A+t)}{N\delta^2}+N^{-4}\right)^{63/64}.
                                                                    \tag{28}
$$
In (28) the name and advice are independent given the public leaf
and fixed kernel coordinate. The notation means to draw $X$ on the
name fibers and $a$ independently from the advice law. Only now
union over the at most $(1+J)^t$ probe sets. On the good event each
leaf of any adaptive decision tree specifies one atom on one such
set (or an inconsistent transcript). Its signed mass has modulus
at most $\delta$. Summing over at most $2^t$ leaves proves (24),
including after averaging the public data. Arbitrary choice of the
set from $X,c,a$ is covered. Choosing the **advice function** after
seeing the entire remaining address would disclose the target
in one bit and is excluded.

### A polynomial version of the obstruction

On the good triples $(c,X,a)$ of (28) after the union, let
$V_j=(-1)^{W_j}$. For every multilinear polynomial
$Q(V)=\sum_{|T|\le t}q_T\prod_{j\in T}V_j$ chosen using the public
information and advice, one has
$$
 \mathbb E_{P\mid a}\left|(-1)^{P_c}-Q(V)\right|
                 \ge 1-\delta\sum_T |q_T| .                   \tag{29}
$$
Indeed each monomial has correlation at most $\delta$ by (25),
including the empty monomial. Multiply the error by the target
sign and average. Thus at typical public inputs even a real linear
combination of arbitrarily many interactions of order at most $t$
needs coefficient sum at least $1/(2\delta)$ to get conditional
mean absolute error $\le1/2$. There is no restriction on how the
coefficients depend on the public address. In particular, an
exact low-degree representation on the actual transcript support
must pay at least $1/\delta$ there.

**Attack and scope.** The transcript, with no restrictions on its
internal masks, must be perfectly decodable jointly and approximately
private even against the stated side information and local probes.
This forbids replacing the full computation by a few residual answers
after compressing the rest to public functions and short advice.
The family (19) in the raw parity bits can be given away in its
entirety under (24). A local-to-global inference from low correlations
alone would be false. With independent fair bits $p_0,p_1,p_2,p_3$,
the four shares $p_1,p_2,p_3,p_0\oplus p_1\oplus p_2\oplus p_3$
give zero bias about $p_0$ on every proper subset and full bias on
the joint transcript. This toy example addresses the probe threshold
without advice. It does not implement the required address dependence
or prove resistance to side information. The missing lower bound is
against this joint computation by small formulas.

### Replay

From the repository root with `F` set to this directory,

```sh
taskset -c 6 python3 "$F/probe_seam64f.py"
taskset -c 6 python3 -O "$F/probe_seam64f.py"
taskset -c 6 env PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="tools:$F" python3 -c 'import peak, probe_seam64f as p; p.optimize(peak)'
taskset -c 6 ./tools/mutate "$F/probe_seam64f.py" --seed 64 --limit 10 --check-opt --data-checks
taskset -c 6 ./tools/mutate "$F/probe_seam64f.py" --seed 64 --limit 10 --check-opt
```

Normal and optimized stdout have the same SHA-256
`ad93e1d88a599474d651e25d75228ff51b40807d3a03a9a1b61dd21063a18bdb`.
The finite tests include both anchor replays, 4,096 vector truncation
cases, 3,124 branch budgets, all 128 erasure sets for the small code,
512 conditional bias tests and 81 signed-mass sampling laws. The check
of $\ln 2$ encloses an independent interval for
$\ln(3/2)+\ln(4/3)$ strictly between the two endpoints, using exact
rational sums. The cubic and threshold certificates are independent
of that auxiliary logarithm test.

The tool uses separate data and source modes. The final audit gives
**17/17** corruptions rejected at their intended obligations and
**10/10** sampled source edits killed by exception out of 1,306
candidates in each mode. Earlier draws exposed a repeated truth-table
column, imprecisely specified negative controls for side count and
slope, incomplete vector and width coverage and an unnecessarily loose
logarithm check. The revised checks enforce the enumeration, control
values, both vector coordinates, every width, and both endpoint
floors. These finite tests do not establish the asymptotic probability
bounds or the nonexistence of a formula satisfying the dichotomy.

