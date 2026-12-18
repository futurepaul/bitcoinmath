# Seam 48P · Short matching histories, three actions and tape dependencies

Stage 1, base `eb09d003f27f4c4ce7af54f71755b7420e56284f`. [Exact checks](probe_seam48p.py). These are arguments for review, without a priority claim. All logs are binary. Space is deterministic ordinary work space on fixed-alphabet multitape machines with scanned read-only inputs. Count every bank, index and scratch bit. There is **zero catalytic tape**.

## Findings

Write $B_N=\sqrt{N\log N}$, $u=\log\log s$ and $v=\log\log\log s$ at large arguments.

* A height-$j$ product of OR pairs needs $\Omega(j)$ shifted readouts even from a menu of $2^{O(j)}$ **selected products of sparse affine forms of arbitrary degree** in the triangular model below. The bound holds with arbitrary prefix-dependent linear compression of the menu. For nested calls, counting boundary configurations charges the full sum of log call counts even with a single global phase controller and reversible encodings into the banks. No independent frame layout is assumed.
* At **modulus 30**, every additive history interface of §2 costs $\Omega_{30}(b\log b)$ bits already for some **polylogarithmic** history length. The analogous bound holds for every fixed modulus and arbitrary nonzero off-diagonal scores. The proof iterates bounded-torsion covering in successive quotients. A second bound covers a fixed core with any number of large prime factors having small score alphabets. There is also a finite two-projection Peng–Wu inequality. We do not obtain a $b^{1+\epsilon}$ bound for arbitrary mod 30.
* For the full permutation identity off a point, **three additive actions** cannot handle $b\ge3$ at any width. At $b=2$ exactly eight states suffice and are necessary. For any number of stages a five-state sweep needs $\Omega(b)$ stages, including with endpoint readout. For a tree of expanded commutators on linear tests we give the exact optimum, of order $b^2$. Thus the full phase cost on five states is sharply $\Theta(\log b)$ for the product.
* **New machine simulation.** Theorem 5 charges the sizes of recent imports and a path count of distant imports separately. A mandatory control edge need not pay the price of a large data edge. The bound includes the old-window estimate of 44P and also gives $O(\sqrt T)$ for long returning sweeps and families with many old blocks, many actual reversals and input-dependent local work. We give a strict separation of the sufficient schedule conditions, including a run where changing the 44P window parameters cannot give little-oh by that estimate.

The general depth guarantee from the previous work remains $D=o(B_s u/v)$ for $o(B_s)$ space. The new bounds do **not** prove a lower bound on circuit evaluation, a general $o(B_T)$ simulation or a separation of complexity classes.

### Inputs to the arguments

The read-only anchors are Seam 47P, *Short additive histories, dense masks and distance-sensitive circuit evaluation* (`16e0661`), and Seam 46P, *Linear banks for binary formulas and limits on compressed matching vectors* (`d1ef8da`). We also compare with Seam 44P §3 and Seam 45P §§1–4. Results below specify their models afresh.

[Ragavan v2, §7.3](https://hexagonmath.org/pdf/2612.01006v2#page=73) uses one-sided quadratic shifts. [Williams, December 13, §§3–5](https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf) uses matrix products, a shared call schedule and polynomial catalytic storage in the near-logspace regime, with an explicit author caution. Its intermediate banks change during the pass. The triangular restriction below is substantive. [Peng–Wu, Theorems 1.1 and 3.3](https://hexagonmath.org/pdf/2612.00564v1) concern two incompatible supports. For general fixed moduli we use [Bhowmick–Dvir–Lovett, Theorems 2 and 6.4](https://arxiv.org/pdf/1204.1367#page=4) and [Gowers–Green–Manners–Tao, Theorem 1.1](https://arxiv.org/pdf/2404.02244#page=1). The underlying dimension bound itself was already noted in 46P and [Henzinger–Pyne–Ragavan, after Corollary 4.10](https://arxiv.org/pdf/2602.14320v3#page=29). The comparisons for ordinary space are [Williams 2025, Theorem 1.1](https://arxiv.org/pdf/2502.17779#page=2), [Cook–Mertz, §5](https://iuuk.mff.cuni.cz/~iwmertz/papers/cm25.tree_evaluation_is_in_space_lognloglogn.pdf) and [Sibgatullin–Williams, application 2](https://eccc.weizmann.ac.il/report/2026/223/).

## 1. Compressed dictionaries and shared phases

### Theorem 1 · A restriction surviving every entry of a sparse affine menu

Let $n=2^{j-1}$, $x$ consist of $n$ pairs of bits and
\[
                  F(x)=\prod_{i=1}^n(x_{i,0}\lor x_{i,1}).
\]
Its binary depth is $j$. Consider a fixed menu of at most $n^C$ products, each of arbitrarily many affine binary forms, each **form** involving at most $n^\rho$ pins for fixed $C>0$, $0\le\rho<1$. Include arbitrary affine terms separately for free. Use arbitrary finite mask vectors $Y_l$ and an identity over $\mathbb F_2$
\[
 F(x)=H_0(Y)+\sum_{l=1}^k H_l(Y_{<l},Y_l+Q_l(x,Y_{<l})) .                 \tag{1}
\]
For every fixed prefix, every component of the shift belongs to the linear span of the menu and the affine terms. The coefficients may depend arbitrarily on the prefix. Readouts are arbitrary. Correctness is required on **all** masks and inputs. Then $k=\Omega_{C,\rho}(j)$. In particular the full phase index has $\Omega(\log j)$ bits even granting free production of these shifts. Ordinary monomial dictionaries are the case of single-pin factors. The menu bounds the union over all prefixes and stages. It can be supplied implicitly.

**Restriction.** Choose $0<\alpha<1-\rho$, $r=\lfloor n^\alpha\rfloor$ active pairs uniformly without replacement and retain both bits of each. Independently set the other pairs uniformly in $\{01,10,11\}$. The restriction of $F$ has degree $2r$, since each surviving OR is $x+y+xy$ and the pairs are disjoint.

A menu product is the indicator of simultaneous affine equations (each factor equals one). Discard inconsistent systems. Choose independent original equations up to a cap $h=\lceil A\log n\rceil$. If the rank is below $h$ this is a basis. For each product at most $h n^\rho$ pairs occur in the selected equations. The chance at least $d$ of those pairs are active is at most
\[
                       \binom{\lfloor h n^\rho\rfloor}{d}(r/n)^d .
\]
Take a fixed positive integer $d$ with $d(1-\rho-\alpha)>C$. The union bound over the menu tends to zero. Below rank $h$, on the complementary event the entire restricted product has degree at most $2d$.

At rank at least $h$, take $h$ pivot columns in the selected system. At least $h/2$ different pairs contain pivots. Condition on the active set with fewer than $d$ active pairs meeting the system. Select one pivot from each of $p\ge h/2-d$ inactive pivot pairs. Fix every other inactive pair and try every assignment to the active bits used, at most $2^{2d}$ possibilities. For fixed partner bits of the selected pivots there is at most one assignment to these pivots, by column independence. Of the $3^p$ possible inactive pair assignments at most $2^p$ work per trial. Thus the additional failure probability per product is at most $2^{2d}(2/3)^{h/2-d}$. Taking $A$ large enough makes the sum of both union bounds less than one. A single restriction now gives degree at most $D_0=2d$ simultaneously for **every** shift at **every** prefix. This argument never enumerates the masks.

**Removal.** We detail the triangular step from 45P/47P. For fixed auxiliary parameters let $P(x)+H(y+Q(x))$ have degree at most $T$ in $x$ for every $y$, with $\deg Q\le D_0$. At $T=0$, translation by $Q(x)+Q(0)$ changes $H$ by the constant $P(x)+P(0)$. Composing translations extends these changes to a linear functional on their span. Extending it by a basis gives $\deg P\le D_0$.

For $T\ge1$, suppose a maximum monomial has degree $m>2^{D_0}T$. Zero outside its support, partition that support into $D_0+1$ nonempty blocks, and take the restrictions $x^J$ keeping just blocks in $J$. The sum of all $Q(x^J)$ vanishes since each monomial misses a block. Split the list into two equal halves. In each half first give the arguments independent inputs $u_i$. The expression
\[
                 H(y+\sum_i Q(u_i))+\sum_i P(u_i)
\]
has degree at most $T$ in each input block separately, hence total degree at most $2^{D_0}T$ by uniqueness of the square-free representation (its coefficient at $S$ is the parity of values at $1_U$, $U\subseteq S$). Substitute the corresponding restrictions for the independent inputs. Adding the halves cancels the equal endpoints of $H$, yet leaves the degree-$m$ monomial once. This contradiction bounds the degree of $P$. In (1) absorb $H_0$ into the degree-zero error and remove terms last first with all earlier masks fixed. We get
\[
                         2r\le D_0\,2^{D_0(k-1)} .                        \tag{2}
\]
This proves the claim. The argument also applies to a row of a vector service after other pins are fixed, if the restricted menu satisfies the stated hypothesis.

**Why this witness.** The plain full product can itself be one selected monomial. For ordinary positive monomials an even simpler witness is the product of **XNOR** pairs $1+x_{i,0}+x_{i,1}$. Pick $r$ pairs and one random bit of each. Set all other pins to zero. This keeps degree $r$ and a degree-$a$ menu monomial survives with probability at most $(r/(2n))^a$, zero if it contains both partners. A union bound again gives a constant degree cap. Arbitrary dense affine preconditioning, nonlinearly computed features such as the ORs themselves, or unrestricted joint changes of old masks need different arguments.

### Theorem 2 · A shared controller for genuinely nested calls

Consider any halting deterministic invocation on fixed public input with $2^W$ choices of initial dirty data. Assume the final configuration determines these data, for example because they are restored, or changed by one fixed XOR. Mark actual machine configurations at distinct times at a common deepest call boundary. Suppose their total possible number, including bank contents, control, head positions, live scratch and any clock, is at most $2^{W+P}$. If the mean number of such visits over uniform initial data is $L$, then
\[
                              P\ge\log L.                                 \tag{3}
\]
Indeed a configuration cannot occur twice on a halting run, and any shared configuration on different runs would force identical final configurations. Thus all $2^W L$ visits are distinct. No local bijectivity or fixed frame layout is needed. With only $2^{W-\Delta}$ legal starts replace the right side by $\log L-\Delta$. A free external counter or uncharged head position invalidates the count.

For a nested schedule of $g$ groups suppose **each invocation in layer $i$** makes at least $k_i$ separate complete child invocations in the next layer, each obeying the same recursive requirement, down to the marked calls. Then $L\ge\prod_i k_i$. In particular a single rotating phase, even encoded into arbitrary dirty banks, cannot reduce the amortized $\Omega(\log j)$ bits across such groups if every invocation implements a fixed schedule for (1) as in Theorem 1 with a separate child service per shifted readout. The lower bound on $k$ alone does not force this last service rule. Reusing one shifted argument many times or fusing several layers may violate it. For a lower bound on actual work bits in addition to $W$, include the finite control and the logarithms of the position ranges of the fixed number of heads in $P$, or subtract their cost from (3).

The usual rank cuts can have high degree at every boundary. At each rank keep $2^j$ lanes numbered by binary strings. In the first layer of each group OR pairs differing in the low bit and duplicate the result on both lanes. Then at successive ranks AND partners differing in the next bit, duplicating again. Each boundary lane as a function of the previous formal boundary computes the displayed $F$ on distinct pins. One can also use separate lower-layer gates carrying equal values. Every group has a path of one-group jumps down the cuts. With one batch per group, fixed separate invocations, and a row menu as above this realizes the product of call counts for the specified interface. In the actual circuit repeated outputs are equal, and storing a live layer or simplifying it is cheap. Neither (1) nor (3) forces an unrestricted simulator to use this interface. In particular (3) alone gives no additive bank penalty when the algorithm starts all banks clean.

For an explicit scale take a large size cap $s$, $j=\lfloor u/4\rfloor$, $g=\lfloor B_s u/(jv)\rfloor$. Make $g$ such groups over a separate initial layer of formal inputs (or gates at a group boundary). The chain of width $2^j$ uses $O(2^j gj)=o(s)$ sites. To saturate the order of the size cap one may combine its answer at the end with a disjoint balanced binary tree of $\lfloor s/2\rfloor$ gates. The depth is $\Theta(B_s u/v)=o(B_s u)$. Under the specified nesting and menu rules the chain alone charges $\Omega(g\log j)=\Omega(B_s)$ in (3). Even from one clean start, $L$ actual visits on that run give a lower bound $\log L$ on total configuration bits. Neither claim survives a rewrite eliminating these nested calls.

## 2. Additive histories with three or more prime factors

### Theorem 3 · Short sumsets force a large fixed-modulus register

Let $A=\{w_i:1\le i\le 2^b\}\subseteq(\mathbb Z/m)^{2^b}$ be the score rows, with $w_i(j)=0$ exactly when $i=j$. No symmetry, canonical projection, linear encoder or explicit dimension is required. Charge $W$ persistent bits at a prefix cut. Allow every list of length $\ell\le L$ from one common start, then the negative of any other length-$\ell$ list and any coordinate zero test. Public length is allowed. Repeating a row $m-1$ times implements its negative if positive-only histories of total length $mL$ are allowed. The cut must retain everything affecting the continuation except common public data, in particular no free rereading of that prefix.

For each fixed $m\ge2$, some $\delta_m>0$ gives, for $b\ge2$ and $L\ge1$,
\[
                W=\Omega_m\!\left(b\min\{L^{\delta_m},\log b\}\right).       \tag{4}
\]
In particular **all** off-diagonal residues $1,\ldots,29$ are allowed for $m=30$. This reaches $\Omega_m(b\log b)$ already at $L=\lceil(\log b)^{1/\delta_m}\rceil$. The required power of $\log b$ can be large. No sharp dimension exponent is claimed.

**State counting.** Different sums of equal length are distinguished by cancelling the first and testing a coordinate on which they differ. Thus $|\ell A|\le 2^W$ for every $\ell\le L$, where $\ell A$ denotes repeated sumset with repetition, and $W\ge b$. In fact for (4) just the length $L$ bound suffices, since adding copies of one fixed row embeds every shorter sumset.

**Successive quotients.** We give the iteration explicitly. In any finite abelian group killed by $m$, a nonempty set $B$ with $|2B|/|B|=K$ can be covered by $(2K)^{c_m}$ cosets of a subgroup of size at most $|B|$, by [bounded-torsion PFR, Theorem 1.1](https://arxiv.org/pdf/2404.02244#page=1). One can take torsion parameter $2m$ also for $m=2$. Increase $c_m$ to at least one. Set $s_0=\lceil4c_m\rceil$.

Suppose the current image $A_i$ has all sumset logs through $L_i$ at most $W_i$, starting with $A,L,W$. While $L_i\ge2^{s_0}$ and $W_i\ge4c_m$, use the $s_0$ dyadic doublings ending at $2^{\lfloor\log L_i\rfloor}$. Some $B=tA_i$ among the smaller endpoints has $\log K\le W_i/s_0$ by telescoping. Quotient the **current group** by the covering subgroup $H_i$. Its log size is at most $W_i$. In the quotient the image of $tA_i$ has log size at most $c_m(1+W_i/s_0)\le W_i/2$. Translation embeds the shorter sumsets there too. Set $L_{i+1}=t$ and $W_{i+1}=W_i/2$. No matching property in this quotient was used.

The kernel $H$ of the composite quotient has $\log |H|=\sum_i\log|H_i|\le2W$ by pullback. Either the final row image has log size at most $4c_m$, or the number of iterations is at least $\lfloor\lfloor\log L\rfloor/s_0\rfloor$, since the floor log decreases by at most $s_0$ each time. Thus some original coset of $H$ contains at least
\[
                         2^{\,b-O_m(1+W/L^{1/s_0})}
\]
rows. Applying the covering theorem only once and charging losses at that stage would miss this power of $L$.

**Return to a matching subfamily.** Keep the same labels for columns as for those original rows. A subgroup of size at most $2^{2W}$ is generated by at most $2W$ elements, since adjoining an element outside the span at least doubles the size. Append the coset representative. Write each retained row as a linear combination of this list over $\mathbb Z/m$ and use the vector of entries of the list at a column as its matching partner. These dot products retain the exact original diagonal and off-diagonal properties. Pad the dimension to $\lceil2W\rceil+1$. [BDL Theorem 2](https://arxiv.org/pdf/1204.1367#page=4) bounds the log family size by $O_m(W/\log(W+2))$. Here is the precise constant convention used for that implication. If $|B-B|\le K|B|$, then $|B+B|\le K^2|B|$. For completeness choose nonempty $X\subseteq B$ minimizing $|X-B|/|X|=k\le K$. Then $|X-B+C|\le k|X+C|$ for any nonempty finite $C$. Add translates by successive $c\in C$, letting $X_c\subseteq X$ be the elements whose translate has already appeared. The new contribution on the left is at most $|X-B|-|X_c-B|\le k(|X|-|X_c|)$, including the empty case. Taking $C=-B$ proves $|B+B|\le |X-B-B|\le K^2|B|$. Thus the number of cosets in the difference-set version is at most $(2K^2)^{c_m}$. The multiplicative constant matters if one reads the conjecture in BDL literally as $K^{O_m(1)}$ even at $K$ arbitrarily close to one. The [actual use in BDL §7, base case on page 29](https://arxiv.org/pdf/1204.1367#page=29) only asks for a subset of inverse-polynomial relative size with polynomial span ratio after their Theorem 7.11. Taking the largest coset intersection gives exactly this, since the difference ratio there is polynomial in their $rK/\epsilon_{\ell+1}$ and adjoining the representative increases span size by at most $m$. The fixed constant is absorbed in those polynomial bounds.

Consequently $b\le O_m(1+W/L^{1/s_0}+W/\log(W+2))$. Use $W\ge b$ and absorb bounded sizes, giving (4) with $\delta_m=1/s_0$.

### 2.1. What the two-field collision proof still gives

Consider arbitrary scores modulo 30 with unrestricted signed histories. For $p=3,5$ let $d_p$ be the dimension of the span of **differences** of the projected rows over $\mathbb F_p$, and let $c_p$ be the log number of distinct projected rows. Since a fixed sufficiently long sumset contains a translate of the entire difference subgroup (pad nonnegative combinations of the differences from one fixed row with zero differences), CRT gives
\[
        W\ge\sum_{p=2,3,5} d_p\log p \ \ge\sum_{p=2,3,5} c_p,             \tag{5}
\]
with the analogous definitions at 2. Multiplication by CRT idempotents separates the projections of the subgroup. If only length $L$ is allowed, (5) still holds whenever $L\ge(m-1)$ times the number of generators chosen from the row differences with a fixed base row.

Fix a projected row at 5. Within that class all entries on its principal submatrix are zero mod 5 by the diagonal. On it $Z=1-w\bmod 2$ and $U=1-w^2\bmod 3$ have complementary off-diagonal supports in the sense that they cannot both be nonzero. Interchanging 3 and 5 uses $1-w^4\bmod 5$. In general for the remaining odd prime $p$, $\operatorname{rank} U\le h_p=(2+d_p)^{p-1}$ by expanding products of $1-w/\alpha$ over nonzero $\alpha$ (the score matrix has rank at most $1+d_p$). If $W\ge3$, $2+d_p\le 1+W$ by (5). At any dyadic $t$, define
\[
                   f_p=W/t+(2t-1)\log h_p+2\log(2t).
\]
On a class of size $J$, binary row $t$-sums of $Z$ take at most $2^W$ values. Cauchy–Schwarz gives at least $J^{2t}2^{-W}$ equal-sum pairs. [Peng–Wu, Theorem 1.1(i)](https://hexagonmath.org/pdf/2612.00564v1#page=2) gives at most $h_p^{\binom{2t}2}(2t)^{2t}J^t$ such pairs. Hence $\log J\le f_p$. The class counts give
\[
                c_5\ge b-f_3,\quad c_3\ge b-f_5,\quad W\ge2b-f_3-f_5.     \tag{6}
\]
This finite numerical check can reject budgets strictly larger than $b$. More generally projecting away an arbitrary complement of two factors forces at least $2^{b-f_p}$ distinct complement rows whenever the remaining pair is $2,p$. For canonical scores the same reasoning works for any remaining two primes with affine zero indicators.

The direct merge on the entire mod-30 matrix lacks the two-field hypothesis. An entry of 6 survives both the binary and ternary zero tests. Multiplying the ternary and quinary tests as Boolean indicators restores disjointness but the two separate field ranks do not give a common-field product-rank bound. We use (4), independently of that proposed rank inference.

### 2.2. A uniform bound with arbitrarily many large primes

Let $m=m_0\prod_{p\in P}p$, with a fixed core $m_0$ (possibly 1) and distinct further primes coprime to it. Take $2\le t\le L$ with $p\ge t$ throughout $P$. Suppose each individual external scalar coordinate (a prime and a column) takes at most $a\ge2$ values across the rows. These sets need not coincide or consist of small integers. Then
\[
 W=\Omega_{m_0}\!\left(b\min\left\{ L^{\delta_{m_0}},\log b,
                           \frac{\log(t+1)}{\log(2a)}\right\}\right).       \tag{7}
\]
At $m_0=1$ only the last entry of the minimum is needed. Thus for a fixed core and an arbitrary growing number of external primes at least $b^\epsilon$, constant-size external alphabets and $L\ge\lceil b^\epsilon\rceil$ give $\Omega_{m_0,\epsilon}(b\log b)$. All projections of the fixed core can be unrestricted. Constants are independent of the number and magnitudes of external primes. In a positive-only implementation padding by $m$ may now be expensive.

Here are details of the entropy estimate, using base-two Shannon entropy. For independent scalar variables $X_i$ ($1\le i\le t$) on $\mathbb F_p$ with at most $a$ values each,
\[
 H(\sum_i X_i)\ \ge\ c\frac{\log(t+1)}{t\log(2a)}\sum_i H(X_i).             \tag{8}
\]
Write $q_i=1-\max_x\Pr[X_i=x]$ and $v_0=\sum_i q_i$. A first bound is $H(\sum_i X_i)\ge c_0\log(1+v_0)$. Generate two independent samples per variable and select one by an independent fair bit. Condition on the samples. The number $k$ of unequal pairs is a sum of independent indicators with mean $\mu$ between $v_0$ and $2v_0$, by bounding the sum of squared probabilities by the maximum probability and below by its square. For $k\ge1$ the conditional sum has entropy at least one bit, since fixing the other coins leaves one fair choice. Its largest atom is $O(1/\sqrt k)$ as well. Indeed Fourier inversion (sum of all additive characters vanishes off zero) and Hölder bound any atom by
\[
      \frac1p\sum_{\xi=0}^{p-1}|\cos(\pi \xi/p)|^k .
\]
Each nonzero difference permutes the frequency residues and the absolute value removes the sign. For $l=\lfloor k/2\rfloor$, replacing the power by $2l$ bounds this by $\binom{2l}{l}/4^l$, by the binomial expansion and $l<p$. This is at most $1/\sqrt{l+1}$ by multiplying the ratios $1-1/(2i)$, or induction. Thus conditional entropy is $\Omega(\log(k+1))$. For $\mu\ge8$, variance at most $\mu$ gives $k\ge\mu/2$ with probability at least half. Otherwise $\Pr[k>0]\ge1-e^{-\mu}$. Conditioning cannot raise mean entropy, proving the first bound.

If $v_0\ge\sqrt t$, this suffices since $\sum H(X_i)\le t\log a$. If $1/4\le v_0<\sqrt t$, then
\[
                   \sum H(X_i)\le v_0\log(eat/v_0).
\]
This follows by exposing the nonmodal indicators, using binary entropy at most $q\log(e/q)$ and concavity. After multiplication by $\log(t+1)/(t\log(2a))$ the right side is bounded by an absolute constant since $\log^2(t+1)/\sqrt t$ is bounded. If $0<v_0<1/4$, the probability of a sum different from the modal sum is between $v_0(1-v_0)$ and $v_0$, by counting exactly one change and by the union bound. Its indicator gives entropy at least $(3/4)v_0\log(1/v_0)$. This and the same upper bound prove (8), using boundedness of $\log^2(t+1)/t$. The zero case is immediate.

Take one representative of each distinct external row, with log count $c_*$, and draw $t$ such rows independently and uniformly. Apply the chain rule to their vector sum in a common coordinate order. At a coordinate, conditioning on **all previous individual entries** can only lower the entropy compared with conditioning on their sums. The individual rows remain independent under this finer conditioning, so (8) applies to their conditional laws. Summing gives $W\ge c\,c_*\log(t+1)/\log(2a)$. If $c_*\ge b/2$ this suffices. Otherwise a common external row class has log size at least $b/2$. All external entries on that class vanish by the diagonal, so (4) applies to the core on those labels, using the projected sumset bound. At core 1 each class has one member. This proves (7).

**Space consequence and limits.** In each regime giving $W=\Omega(b\log b)$, even $W+N/b=\Omega(B_N)$ by splitting at $b=N^{1/4}$ and taking the geometric mean above it. This rules out the corresponding ordinary-space strategy even with one control bit per block. It says nothing about a catalytic model that excludes these bits from the free-space charge. With unrestricted growing moduli full of intermediate-size primes, (4) is not uniform and (7) may be weak. A history interface reached only on specially constrained prefixes with no arbitrary comparison suffixes also escapes. Matching-vector dimension upper bounds give no automatic register implementation under such constraints.

## 3. More than two actions

### Theorem 4 · Exact three-stage threshold and bounds for longer sweeps

Let $X=\mathbb F_2^b$. A stage is a homomorphism $A:X\to\operatorname{Sym}(\Omega)$ evaluated at the same input $x$ each time. Write products in composition order, rightmost first. Different stages need not commute. Fixed intervening permutations may be moved to one end by conjugating the stages. We distinguish two requirements.

1. In a **full word** the product equals the identity except at one point, where it is a fixed nonidentity permutation $D$. More generally it may have a common ordinary value and one distinct exceptional value, by normalization.
2. With **endpoint readout** only a bit $H(W_x\omega)+G(\omega)$ must equal the point indicator for every state $\omega$. The lower bound by orbit size below even permits a single fixed start for this test. A full word need not directly give a binary XOR from an arbitrary initial state.

A change $x\mapsto x+t$ gives fixed intervening permutations too, since $A_{x+t}=A_xA_t$. If the chosen new origin is ordinary, multiplying by the inverse ordinary value removes the remaining constant. Thus the full-word question for $b\ge1$ can always be posed at exceptional point $\mathbf1$ with ordinary value identity. These normalizations preserve widths and stage counts.

**Three stages.** For $A_x B_x C_x$ the exact minimum number of states for a full word is 2 at $b=1$, 8 at $b=2$, and no finite width suffices at $b\ge3$. Here one can choose the exceptional permutation. At $b=2$ every nontrivial such permutation is an involution moving at least eight states.

Let $t$ be exceptional. Outside $t$, $A_xB_x=C_x$ since each action is involutive. If $y\notin\{0,t\}$ and $x\notin\{t,t+y\}$, comparing at $x,y,x+y$ gives $B_x A_y=A_y B_x$. For $b\ge3$ the allowed $x$ span $X$ by cardinality, and the allowed $y$ do too. Thus the first two actions commute across all inputs, so $A_x B_x$ is itself an action agreeing with $C_x$ on a spanning set. This contradicts the exception.

For $b=2$ write $A_i,B_i,C_i$ at the basis vectors. At each $i$ the three commute and $C_i=B_i A_i$. The subgroups generated by $(A_1,B_2)$ and $(A_2,B_1)$ commute elementwise. Substituting $C_1C_2$ at the exception gives
\[
                   D=(A_1 B_2)^2=(A_2 B_1)^2,
\]
where the second equality uses the other order for the basis vectors. In particular $D$ commutes with both subgroups. Conjugating by $A_1$ inverts it, hence $D^2=1$.

Choose a state moved by $D$. On its orbit under the four generators, $D$ acts freely by centrality. Index the canonical words $A_1^{u_1}A_2^{u_2}B_1^{v_1}B_2^{v_2}$ by $z=(u,v)\in\mathbb F_2^4$. Products add indices up to a power of $D$. The commutator of two such words equals $D$ to the power
\[
                  u_1v'_2+u_2v'_1+u'_1v_2+u'_2v_1.
\]
The indices preserving the chosen two-element $D$-orbit form a subspace. They are mutually orthogonal for this form, since the permutations of a two-element set commute. The form is nondegenerate by testing basis vectors. The subspace therefore has dimension at most two by the orthogonal complement formula. At least four distinct two-element orbits are reached.

For equality use $(y,z)\in\mathbb F_2^2\times\mathbb F_2$, let $A_x$ add $x$ to $y$, $B_x$ add $x_1 y_2+x_2 y_1$ to $z$, and $D$ flip $z$. Set $C_x=B_x A_x D^{x_1 x_2}$. This is additive because the cross term from commuting $A_x$ through $B_{x'}$ is the polar form of $x_1x_2$. Then $A_xB_xC_x=D^{x_1x_2}$. At one bit use a transposition and two trivial actions.

**General width and number of stages.** For stage $i$ let $s_i$ be the largest log orbit size and $r_i$ the binary rank of its image as an elementary abelian group. Then
\[
       b\le\sum_i s_i\le k\lfloor\log|\Omega|\rfloor,\qquad
       s_i\le r_i\le\lfloor|\Omega|/2\rfloor.                              \tag{9}
\]
For the first inequality follow one initial state through the exceptional input, choosing a moved state for a normalized full word. At each step a coset of the stabilizer gives exactly the same next state. The intersection of these cosets contains the exceptional input and has codimension at most the sum of the log orbit sizes on this path. It must be a singleton. This also works for an endpoint test. For the last inequality sum the log orbit sizes over disjoint orbits of one action. The kernels on those orbits intersect trivially in the image since an abelian transitive action has the same stabilizer at every point. Each orbit of size $2^h$ contributes $h\le 2^h/2$.

For any three chosen stages $I$ of a full word there is the further bound
\[
                  b\le\sum_{i\notin I} r_i+
                    \begin{cases}1&|\Omega|<8,\\2&|\Omega|\ge8.\end{cases} \tag{10}
\]
Restrict to the coset through the exception of the common kernel of all omitted actions. Those stages become constants, so normalization and the three-stage theorem apply whenever the remaining dimension is positive. In particular at five states $k\ge3$ forces $b\le2(k-3)+1$. No shorter word can handle two bits either, by padding. A four-stage commutator below is optimal for two bits there. For the **parallel XOR** variant $F(x)=\sum_i H_i(A^{(i)}_x\omega)$, any fixed $\omega$ makes a summand factor through at most $s_i$ linear bits. Its square-free degree is at most $s_i$, so even $\max_i s_i\ge b$ is needed. This last bound does not apply to a sequential product.

### 3.1. Sharp count for an expanded commutator tree

In this model a leaf selects either identity or a double transposition in $A_5$ by one binary linear test. Each internal node writes $[U,V]=UVU^{-1}V^{-1}$ literally, counting all repeated stages. For $b\ge2$ the exact minimum number of leaf-stage occurrences in a full word for AND with exceptional 5-cycle is
\[
             2^d(3b-2^{d+1}),\qquad d=\lfloor\log b\rfloor.              \tag{11}
\]
Indeed at least $b$ leaves before expansion are necessary by the common kernel. Each leaf at depth $a$ costs $2^a$. At fixed leaf count an optimal tree has depths differing by at most one. Otherwise collapse a deepest sibling pair and split a shallowest leaf, decreasing the cost since the changes are $-3\cdot2^{a_{\max}-1}$ and $3\cdot2^{a_{\min}}$. The optimum increases with leaf count by collapsing any deepest pair. At $b$ leaves the numbers at depths $d,d+1$ are $2^{d+1}-b,2b-2^{d+1}$, giving (11). With arbitrary additive five-state actions at the leaves, the same lower calculation uses at least $\lceil b/2\rceil$ leaves by (9)'s image bound, still giving $\Omega(b^2)$ expanded occurrences.

Here are templates for **every** binary tree shape using one input per leaf. Permutations list images of $0,\ldots,4$. Each pair has commutator `12340`. Entries of order two are double transpositions.

| Orders | $U$ | $V$ |
|---|---|---|
| 2, 2 | `04321` | `21043` |
| 2, 5 | `04321` | `23401` |
| 5, 2 | `20413` | `10432` |
| 5, 5 | `20413` | `24310` |

These identities follow by composition. Relabel by any permutation to achieve the requested 5-cycle, preserving evenness. Recursively request the two indicated permutations, choosing order two exactly at leaves. A false child gives identity in the commutator. This proves attainability and (11). Sharing subwords, cancellation across boundaries and general words are outside the exact count.

**Control.** For an explicit stage index, a five-state AND sweep has optimal order $\Theta(\log b)$ bits by (9) and (11). Even if the five-state group acts on a larger set via one homomorphism per stage, the image rank bound two persists when the stage factors through an additive map into $S_5$. The conclusion also applies to the average phase count of a nested all-state controller under (3) when it incurs the full number of descents. With an XOR oracle for $x$, use a distinct dirty vector $V$, apply $A_V$, toggle $V$ by $x$, apply $A_{V+x}$ using the live vector, and toggle back. This implements one stage by two calls. For a binary output from arbitrary masks, take the regular action on $A_5$. Use two conjugate words whose exceptional values multiply to a double transposition, for instance `12340` times `42301` equals `03412`. Its regular action pairs the states. Color each pair by 0 and 1 in a fixed order. XOR the color before and after into the output, then undo the word. This uses a six-bit state register initialized once to a valid one of 60 codes. Every step permutes the valid codes, and reentry must respect that invariant. No promise of this bit extraction on the four unused codes is made. This distinguishes the permutation target from extracting a bit on arbitrary masks. No small-stage construction for all label functions follows. Equations (9)–(10) do not settle $k\ge4$ with general permutations on $2^{O(b)}$ states.

## 4. Machines with many old blocks

### Theorem 5 · Charge small data and large data on different edges

Consider a fixed deterministic machine, one head per linear tape, bounded alphabet, unit head speed, clock $T\ge n$, padding a halt with a stationary halted state. A *proposal* specifies the following structural information, independent of the temporary contents of the evaluation banks.

* There are $h$ consecutive nonempty windows of at most $N$ transitions. For each window specify a superset of the writable cells accessed on each tape. Read-only symbols are always primary data. A proposal may also impose local checks of head positions at specified times. A visited cell must be covered even when only read. A proposed cell never visited is passed through unchanged.
* A cell in a window with an earlier proposed occurrence is imported from its most recent earlier occurrence. Initial symbols supply all others. Import the finite control, head positions and failure flag from the immediately preceding window, starting from the known initial configuration at the first. If boundary positions are prescribed by the proposal they can be omitted from the records by checking equality at the corresponding times. More generally a common indexed list of allowed boundary positions permits a checked index. Always check the initial positions too. Failed or invalid records have total defaults with a failure flag.
* Partition the imported bits of each window $i$ into two lists of lengths $u_i,v_i$, called small and large. This classification is by **receiving** window and can include either kind of information. Keep the mandatory control and failure link in the small list. Let $u_i+v_i\le b$, with $b\ge1$. A link $(i,j,e)$ goes from $i$ to a supplying $j<i$ for each nonempty class $e$ of bits from that supplier. An earlier window need only produce the bits requested by this link. At the last window ask for the verdict and failure flag, increasing $b$ to at least two if necessary.
* Use polynomial-length positions, lists and indices in $T+2$, with ordinary tape coordinates of $O(\log(T+2))$ bits. The family of proposals is finitely enumerable in $P$ bits, including storing the active proposal or regenerating it and answering structural queries by scans. For the estimates take $b$ polynomially bounded in $T+2$. A successful true run must have at least one covering proposal passing the supplied budgets. No advice about the true head path is required.

Write $\lambda(w)=1+\lceil\log(w+1)\rceil$. Define the path charge
\[
   \Lambda=\max_{\pi}\sum_{(i,j,e)\in\pi}
      \big[\lambda(u_i)+{\bf1}_{e=\mathrm{large}}\lambda(v_i)\big],          \tag{12}
\]
where paths start at the last window, including the empty path. In particular the small cost is charged on **both** types of exits from $i$. If $\Lambda\le Q$ on a covering proposal, deterministic ordinary space is
\[
          O_M\!\left(P+\operatorname{polylog}(T+2)+b+h+Q+
                              \sqrt{N\log(N+2)}\right).                  \tag{13}
\]
Use supplied or length-computable upper bounds for $h,N,b,Q,P$ and skip proposals violating them. Alternatively an entire class may meet these bounds by design. A proposal may overestimate access. Insisting on exact access is unnecessary.

For example if $u_i\le w$ and every large exit jumps at least $g$ windows, $Q$ can be $O(h(\lambda(w)+\lambda(b)/g))$. More generally one may replace $h/g$ in the large contribution by the maximum number of large exits on a path. This distinction matters even when most **windows** have a large import.

#### 4.1. One interpolated translation

We give the ordinary-space details, since evaluating even a single external request in the wrong loop would spoil (12). The local problem is to XOR a vector function $f(x)$ into a target, with $d$ argument bits and at most $b$ output bits. A pin service XORs the embedded true $x$ into a dirty array and restores all else. For $d=0$ make one local addition. Otherwise put
\[
 w=\lceil\log(d+2)\rceil,\quad l=\lceil d/w\rceil,\quad E=l(2^w-1).
\]
Pack bits into $l$ digits with zero padding. Take a characteristic-two field of binary dimension the first power of two $e\ge w$ with $2^e>E+1$, so $e=O(w)$. Use a tower of quadratic extensions, choosing a missing value $c$ of $x^2+x$ by exhaustive search in the preceding field (kernel of size two), then reducing by the irreducible $X^2+X+c$. Searches for inverses and tower arithmetic by sequential subproducts need only polylogarithmic scratch in $T+2$. Embed digits by zero extension in the vector basis, and extract the coefficient of the unit for a bit.

Extend each output bit to a polynomial over the field by tensor Lagrange interpolation on all digit tuples, using defaults or ignoring padding at invalid tuples. At point $z'$ of one coordinate the grid indicator for $a$ is $\prod_{y\ne a}(z'-y)/(a-y)$ over the digit alphabet. The total degree is at most $E$. Enumerating tuples and processing one output bit at a time costs $O(d+b)$ bits plus access and local evaluation. Choose $E+1$ distinct nonzero field points $z$. At each point scale the digit bank by $z$, use the pin service, evaluate the extension at the visible $x+z\eta$ with $\eta$ its original mask, multiply by
\[
                          \prod_{y\ne z}\frac{-y}{z-y}
\]
over the chosen points and XOR the unit projection into the target. Repeat the pin service and undo the scale. Interpolation of the line polynomial at zero proves the net increment by linearity of projection. Every operation between pin calls has a deterministic finite enumeration. The array uses $O(d)$ bits and the interrupted point, direction and constant flags use $O(\lambda(d))$ bits. No field tuple, coefficient, or local table traversal is saved across a pin service.

#### 4.2. Two services, one set of global arrays

For each requested response the local table has the form $f_i(S,L)$ on the two lists. Apply §4.1 on $S$ first. For **each output-vector addition** in that procedure, invoke §4.1 on $L$ with the current small array fixed. Its local table on a trial $L'$ recomputes that entire weighted small addition using the live small array and the trial $L'$ in the original local table. It never invokes the small pin service there. Even for zero small dimension, the single addition is handled this way. In particular the loop over trial tuples when extending the small table occurs inside local work with $L'$ supplied. It causes no recursive window calls. A large call restores the entire small array in its currently scaled and shifted state. A small call never has to retain an interrupted large interpolation index. A large call retains both indices. This proves the asymmetric charge in (12), including when the same supplier has links of both types.

Allocate two raw $b$-bit banks and one digit array per class, each padded for the maximum layout, once globally. Enlarge constants for any fixed padding bits. Each invocation XORs the requested vector, with zeros at unrequested positions, into one raw bank and restores every nontarget. A pin service handles its suppliers in increasing index order. For a supplier let $X$ be the requested response, $U$ the raw bank other than the current destination, and $R$ the binary placement of this supplier's bits in the digit array. Add $R(U)$, recursively toggle $U$ by $X$, add $R(U)$ again using its **current** contents, and repeat the recursive toggle. The effect is $R(X)$ with both raw banks restored. Earlier invocations may use **both** digit arrays and the caller's raw destination as dirty storage. By induction on window number they restore all these partially changed values on return. At the root use a zero raw destination. Invalid scratch data do not represent trusted control or positions when trial local tables are evaluated.

A root-to-call descriptor gives decreasing window numbers by unary gaps costing $O(h)$ total, the link classes, point numbers, directions and which of the two raw toggles is outstanding. Retain the completed child's number until finding the next supplier. Replay the descriptors from the root to recover lengths, roles and requested positions. These are functions of the proposal and links alone. Reuse active scratch between descents. No output-bit index, assignment to a trial tuple or large digit string is kept on the path. This accounts for every suspension by $O(h+\Lambda)$.

The filter on $\Lambda$ can be implemented by a reachability test with states consisting of a window index and accumulated integer charge saturated at $Q+1$. Test whether any overflow state can be reached in at most $h$ steps, using self-loops and recursively bisecting the length while enumerating middle states. Depth and counter widths are logarithmic after capping the relevant charge at $O(h\log(T+2))$. Querying the graph by scans also permits recomputing cell lists and last occurrences without storing the graph. This is $P+\operatorname{polylog}(T+2)$ scratch up to constants. Filtering must cover rejected proposals too.

#### 4.3. A local table of length $N$ with few incoming bits

The preceding construction already proves (13) with the last term replaced by any valid bound on local work beyond the supplied arguments, output and access. In particular we need not materialize all touched cells of a long window. For a window of $n'\le N$ transitions use inner time intervals and spatial blocks of length $c=\lceil\sqrt{n'\log(n'+2)}\rceil$, allowing a truncated last interval. Work relative to the supplied starting head positions. Store an inner proposal of $O_M(1+n'/c)$ bits by guessing successive changes of starting blocks in $\{-1,0,1\}$ from known starts. Each inner interval takes the three blocks around each proposed start. Ceilings of logarithms in parameter choices can always replace the logarithms, affecting bounds by a constant factor. Get the latest version of each block from the last earlier triple on that tape containing it or from the window's initial-data oracle. For that oracle consult the supplied old bits or actual initial symbols, never an outer recursion. Outside the proposed window use fixed defaults for filler cells. Check actual accesses against the outer cover and all required outer tests, including any intermediate position tests. Compare inner starts with the incoming control, simulate locally and pass through untouched cells. Failure is absorbing.

This inner computation uses just the one-list construction of §§4.1–4.2 with $O_M(c)$-bit records and $O(1+n'/c)$ levels. Relative coordinates take $O(\log(n'+2))$ bits, with absolute origins kept in active scratch once. The inner local simulation on triples takes $O_M(c)$ bits plus scans. Thus the inner total is $O_M(c+(1+n'/c)\log(c+2))$ beyond the stated public access and outer data. Ask for control at the final inner interval, then for each requested cell at its last inner triple or from its initial value, all on the **same** successful proposal. A cell passed through without a visit has the proper unchanged value. Use separate inner storage locally, discarded before any outer descent.

Every consistent inner prefix gives the true execution for the trial arguments by induction. A first discrepancy is detected and propagated on the control chain. Use the failure default if no inner proposal succeeds. The identical induction for outer windows shows that every successful proposal gives the true verdict and that a covering proposal succeeds. A timeout can be assigned zero. This establishes (13) even on input-dependent runs, with no simultaneous outer and inner call stacks beyond the budgets counted above.

### 4.4. Consequences and a strict comparison of schedules

**Old windows as a special case.** In 44P use microintervals of $b_0\ge\lceil\log(T+2)\rceil$ transitions and triples of $b_0$-cell blocks. Enumerate starting-block changes in $O_M(\lceil T/b_0\rceil)$ bits. Form greedy windows of at most $g$ microintervals containing at most $3a$ blocks also touched by prior windows, where $a$ is the number of tapes. Use the union of triples as the cover and check the guessed starting blocks at every microinterval. Put all imports in the small list. Then $b=O_M(b_0)$, $N\le g b_0$, $Q=O_M(h\log(b_0+2))$. This recovers the 44P estimate, including its true-run promise. With $g=1$ it includes the general ordinary bound used in 45P.

**Short windows with distant reuse.** Set $L_T=1+\lceil\log\log(T+4)\rceil$, $b_0=\lceil\sqrt{T L_T}\rceil$. Suppose $O_M(T/b_0+1)$ windows of length $O_M(b_0)$ have covers of $O_M(b_0)$ cells per window, enumerable with $P=O_M(b_0)$ bits. If at most $(\log(T+2))^{O(1)}$ bits per receiving window are imported from fewer than $g=\lceil\log(T+2)\rceil$ windows back, this includes arbitrary remaining imports from older windows. Use the recent bits and the $O_M(\log(T+2))$ control record as the small list. The gap bound gives $Q=O_M((1+T/b_0)L_T)$. Thus space is $O_M(\sqrt{T L_T})=o(B_T)$. Bounded times are handled directly. More generally $w=T^{o(1)}$ and $g\to\infty$ suffice with $b_0$ adjusted to balance $b_0$ against $(T/b_0)(\lambda(w)+\lambda(b_0)/g)$ when the proposal and cover assumptions hold at that scale.

**Passes with arbitrary local work.** Take $b_0=\lceil\sqrt T\rceil$, $O_M(b_0)$ windows of length $O_M(b_0)$, covers of $O_M(b_0)$ cells each, and $P=O_M(b_0)$. Suppose the boundaries have checked prescribed positions, or constant-size lists of possible position tuples. Split the windows into $p$ contiguous passes. At most a constant number of old cell bits per window come from **earlier windows of its own pass**. Within a window arbitrary local movement and update logic are allowed. Use these bits and the constant control record in the small list. Every other data exit strictly decreases the pass number. Consequently
\[
                          O_M(\sqrt T+p\log(T+2))                         \tag{14}
\]
space suffices, in particular $O_M(\sqrt T)$ at $p=O(\sqrt T/\log(T+2))$. The path may take many control edges, but only $p-1$ large edges. Entire passes may read and overwrite previously written data. Knowing only the pass count is insufficient without the stated local and proposal budgets. For example, a head may perform data-dependent oscillations within each block for a public number of steps, then exit at a checked position. The local checks can reject trajectories leaving the proposed cover. A constant number of direction or layout bits per window fits $P$. Paths inside a block need not be listed.

**Strict witness.** Walk right over $n$ writable cells, copying input symbols, then back left over them and use the stored symbols in the verdict. An endmarker test and endpoint steps cost $O(1)$ extra time. Use a read-only input head to synchronize the two scans. The clock is $T=2n+O(1)$. Endpoints, a possible turnaround singleton and all positions are known by counting. Split each pass into consecutive $\lceil\sqrt T\rceil$-step windows. The accessed cell sets inside a pass are disjoint up to constant endpoint conventions, giving (14). Yet almost every window on the return imports an entire old range. All those large edges cross the turn. One can make $\Theta(T)$ **actual head reversals** as well by replacing each outward displacement by right, left, right, and each return displacement by left, right, left, synchronizing the input head, ignoring intermediate input reads and retaining the intended copy or check on the first of each triple of steps. Split at triple boundaries. Each pair of adjacent windows inside a pass now shares at most a constant number of cells, so the same bound holds.

For either example assume the 44P numerical estimate
\[
 \lceil T/b'\rceil+b'+h'\log(b'+2)+\sqrt{g'b'\log(g'b'+2)}
\]
were $o(B_T)$ at some choices. It would force $b'=\omega(\sqrt{T/\log T})$, $b'=o(B_T)$ and $g'b'=o(T)$ (otherwise the last term alone fails along a subsequence). In the middle third of the return scan the triples on **all tapes** are old, because the corresponding outward visits were $\Omega(T)$ steps ago and every window is shorter than this. For the outward scan every interior spatial block is included in some triple since successive sampled centers change by at most one. On an extra stationary tape the same triple is old too. Once in this bulk part a window cannot include two different tuples of centers, since even one changed triple gives more than $3a$ old blocks in the union. Over consecutive microinterval starts the net progress is one cell per step or one per three steps up to a bounded error. Hence only $O(1)$ consecutive starts can keep the same center tuple. Discarding at most two boundary windows still leaves $\Omega(T/b')$ windows. Now $\log(b'+2)=\Theta(\log T)$, contradicting the assumed little-oh. This is a separation from the **estimate** for that run. A simple copying machine can of course have other small-space algorithms.

**Adversarial schedules.** By alternating forward and reverse traversals of one already populated region, one may import $\Theta(b_0)$ bits from the immediately previous window on a chain of $\Theta(T/b_0)$ windows. Exposing all those imports as large makes (12) expensive. Moving them to the small list does too. A tape containing just that region might be stored directly. The example diagnoses this path accounting. A public oblivious schedule alone places no small bound on (12), and guessing full positions at every boundary without a short description can itself cost $\Theta((T/b_0)\log T)$.

## 5. Six adversarial checks and remaining boundary

1. **Compressed shifts.** Giving away the full product as a menu entry defeats a single-product witness. The OR restriction keeps a maximal monomial and simultaneously controls every allowed compressed coordinate, even after conditioning on a prefix. A row-specific nonlinear preprocessor is outside the proof.
2. **Phase sharing.** Different dirty starts might merge on a common instruction. Injectivity of the final configuration and halting prevent this at marked boundaries. The conclusion loses the entropy deficit of restricted starts and does not apply to a computation that eliminates the calls.
3. **Three-prime support.** A pure quinary discrepancy defeats a naive two-field test. The successive quotient argument uses no disjoint-support assumption, and matching is applied only after returning to original rows in one coset. The column labels must be restricted along with the rows.
4. **Growing moduli.** Arbitrarily many prime projections may each carry little information. Conditional entropy of the joint external rows avoids charging a separate fixed loss for every prime. The proof needs both the external alphabet bound and the allowed lengths. The positive-only inverse cost is modulus dependent.
5. **Actions.** Reading a bit of the final permutation at one starting state does not imply the whole permutation is identity on ordinary inputs. Only the orbit argument is used for that readout lower bound. Three stages attain a genuine transparent two-bit XOR at width eight. A fixed five-state target cannot do this as a full word.
6. **Machine reentry.** The large interpolation occurs once per small **vector addition**. Calling suppliers during trial-tuple enumeration would leave a large suspended counter. Tests include changed raw roles, shifted live masks, rejection of inconsistent records and a case with a large import at almost every return window but only one such edge possible on a descending path.

The unrestricted circuit challenge is a genuinely fused construction or an implementation escaping the restricted menus and call contracts. The unrestricted machine challenge is to control long chains of large immediate transfers without holding large buffers at each suspension. A whole-label service with storage $O(bA(b))$ **including local scratch** and $H(b)$ bits per suspension still needs $bA(b)+(T/b)H(b)=o(B_T)$ in that accounting. In particular $A(b)H(b)=o(\log T)$ is necessary and does not by itself balance the terms. Neither the fixed-modulus history proof nor the five-state stage count rules out general permutations with linear-bit state. There is no new unrestricted predictor row.

## 6. Reproduction

Run at the checkout root.

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -W error -B rhofloor/sketches/blueprints/seam_48p_unrestricted_logloglog_3crt_noncommuting_ordinary_space/probe_seam48p.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -O -W error -B rhofloor/sketches/blueprints/seam_48p_unrestricted_logloglog_3crt_noncommuting_ordinary_space/probe_seam48p.py)
```

Both runs exited zero with empty standard error. Their standard output was byte-identical, 545 bytes with SHA-256 `1c0d70abb39fcd2e38d5ac7b4aea9c0177c7f05867f99e28e1c0a7f5c2ed99b6`.

```text
affine pivot fibres and tight case 4096 1
restriction cases, surviving degrees, boundary states 891 [11, 1] 4096
CRT suffixes, quotient sizes, strict contradictions, grid 1122 [(8, 34), (4, 9), (2, 2), (1, 1)] 6 625
coset pullbacks, fair sums, tight sums [(30, 6), (6, 2), (2, 1)] 1380 45
S5 triples, eight-state runs, AND words, cost at 128 4576 128 1020 16384
sensitive tuples, recursive calls, pins, points, far, near 8 123424 61696 30848 26752 8736
accepted and rejected path descriptions 78 930
sweep comparisons 18
48P exact checks passed
```

The first tests check the inactive pivot bound including equality, a strict affine union bound, ordinary monomial survival, a bad and a good restriction, and a rotating digit collision. The mod-30 rows are asymmetric with essential witnesses at all three primes. The six contradictions in (6) use $b=4096,8192,16384$ and $W=b+1,5b/4$. The coset checks are finite examples of pullback and sumset projection. The field tests count subset sums with arbitrary nonzero steps through $k=p$ at $p=2,3,5$. The census covers every valid pair of generator triples satisfying the two singleton identities on five states. Checks also exercise the eight-state construction with every dirty argument, both color outcomes on all 60 regular states, all four commutator templates, words through nine bits, and optimal costs by independent minimization through 128 leaves.

The recursive record fixture uses four window access lists $(0),(1),(1,0),(0)$. A visit XORs the old data bit into a control bit and complements that cell. At the third window the incoming control, recent cell and distant cell range over **all eight** tuples. Flipping any one changes its outgoing control. Both final outcomes occur. A separate local rejection at the second window must propagate through the last. The fixture returns a fixed padded record and routes selected slots. It uses a binary digit grid in $\mathbb F_{16}$, checks all line moments with weights that are not all one and recomputes additions from the live buffers. Snapshots compare all banks at every recursive return, pin fill, interpolation point, small and large service, and after repeating the top toggle. The path test independently maximizes over edge subsets, accepting 78 and rejecting 930 descriptions. The sweep comparison uses both unit and oscillating scans and exempts windows crossing the turn from the single-center tail check. Snapshots, expected records, direct enumeration and counters are test instrumentation. The proofs supply the asymptotic claims.
