# Seam 50W · Counting a large integer score in a short interval

Stage 1 research manuscript for independent audit. The predecessor is 49W at `36eeca8`. [Exact probe](probe_seam50w.py). Logs are binary. All estimates below are asymptotic at fixed rational parameters. These are proposed proofs, with no priority or formal verification claim.

## Results and scope

The main idea is to **choose a thinning deterministically at a larger grouping size**. A weighted moment penalizes mistakes at every population scale. Computing that moment through small prime histograms avoids multiplying the degree by the bit length of its coefficients. At the smaller grouping size we can afford to repair exceptional columns in exact counting. In approximate counting we can instead bound their mass. We use Nag's modular reconstruction for the remaining uncertainty.

Here are consequences for arbitrary bottom LTFs. Every algorithm below is deterministic and takes $2^{n-\Omega(n^a)}$ bit time for some fixed $a>0$. A score of mass $M$ is $\sum c_j h_j$ with integer coefficients and $\sum |c_j|\le M$. A lookup of the score is unrestricted on its finite range.

| Job | Allowed mass per score |
|---|---|
| Exact #SAT for one lookup | $n^{3-\epsilon}$ |
| Exact joint counts for two lookups | $n^{5/2-\epsilon}$ |
| Additive $o(1)$ CAPP for any Boolean combination of two lookups, in particular XOR | $n^{3-\epsilon}$ |

These include ordinary `SYM∘THR` with that many gates. In each row a threshold output may instead use **the large score with an arbitrary common multiplier plus another $n^{2-\epsilon}$ terms of completely arbitrary weights**. Those extra inputs can be different LTFs. There is a more general digit condition below. For instance $n^{2.7}$ dense LTFs with arbitrary signed integer top weights of magnitude at most $n^{0.2}$ fit the CAPP theorem with slack. Unrestricted magnitudes on every term with a separate coefficient still present a problem.

At depth three take $0\le\alpha\le1/2$, $Q=n^{1-\alpha}$ and $0<\epsilon<1/10$. Replace each $h_j$ by **any** threshold of at most $n^{2\alpha}$ bottom LTFs. Bottom fan-in is free. The following hold with no activity promise.

* Exact counts allow $Q^3 n^{-\epsilon}$ mass for one score and $Q^{5/2} n^{-\epsilon}$ each for two.
* Pair CAPP allows
\[
 M\le Q^{5/2}n^{1/2-\epsilon},\qquad
 \sum |c_j| I(h_j)\le Q^{5/2} n^{1-\epsilon},                     \tag{1}
\]
where $I$ is total uniform influence. A purely syntactic sufficient bound is $M\le Q^{5/2}n^{1/2-2\alpha-\epsilon}$. For instance $\alpha=1/20$ allows $n^{2.7}$ middle gates of fan-in $\lfloor n^{0.1}\rfloor$ with unit coefficients for small enough $\epsilon$. This is a depth-three result with arbitrary bottom and middle weights. A second construction permits arbitrary weights at **all** layers and even quasipolynomial middle fan-in. It uses a shared set of measurements and the residual wiring, described in Loop 5.
* In the above replace the extra arbitrary-weight bank size by $Q^2 n^{-\epsilon}$. For a single score, CAPP alone also works with $5/2$ replaced by $3$ in (1), hence up to $n^{7/2-\epsilon}$ gates at depth two. The pair theorem is the one used for the lower bound.

One advice-free language in $\mathrm E^{\mathrm{NP}}$ has constant uniform error hardness infinitely often against the **pair-capable** models below, for fixed parameters. This includes the depth-three example and the hybrid integer and arbitrary weights. The single-score $7/2$ CAPP and single-score cubic exact bound alone do not supply two-query guarantees. We obtain neither a general $n^{5/2+\delta}$ lower bound for `THR∘THR` with arbitrary top weights nor a separation from polynomial-size unrestricted $\mathrm{TC}^0$. These results do not settle $\mathrm P$ versus $\mathrm{NP}$.

### Comparison to primary sources

* [Williams, ToC 2018, Theorems 1.1–1.3, 1.5](https://theoryofcomputing.org/articles/v014a017/v014a017.pdf) prints `SYM∘ACC∘THR` truth tables, with the faster counting and quasipolynomial NEXP separation for `ACC∘THR`. The depth-two evaluation theorem also prints. When using his Lemma 2.1 with supplied $B$-bit integers, complement inputs with negative coefficients and shift the bias, treating constants and out-of-range biases separately. Pad to $W=B+\lceil\log(f+2)\rceil+3$ for fan-in $f$. Take $D_1=2(f+W+2)$. Feed $D_1$ words of $D_1$ bits (the $f$ masked words in the low $W$ bits and zeros there on the other words, each word tagged by its distinct index above bit $W-1$, so the low $W$ sum bits are unchanged) to the polynomial-size constant-depth $\mathrm{AC}^0\circ\mathrm{SYM}$ iterated adder of Theorem 2.2 and compare by the leading differing bit. Its size is $\operatorname{poly}(f,W)$, absorbed by the explicit description size. One must increase the size parameter throughout the conversion. The existential small-weight theorem does not algorithmically shorten supplied weights. Our direct split uses the actual width.
* [Kane–Williams, 2015 manuscript, Theorems 1.1 and 1.3](https://arxiv.org/pdf/1511.07860) exclude $o(n^{3/2}/\log^3 n)$ gates and $o(n^{5/2}/\log^{7/2}n)$ wires for their explicit $B_n$ against `MAJ∘LTF∘LTF`. Repetition at a majority top costs wires. [Alman–Chan–Williams, 2016, Theorems 1.8–1.9 and Corollary 1.1](https://tmc.web.engr.illinois.edu/thr8_16.pdf) give deterministic SAT and $\mathrm E^{\mathrm{NP}}$ lower bounds for fixed-modulus AC above two threshold layers with subquadratic bottom size and small subexponential upper sizes. Their randomized SAT for majority above two threshold layers with intervening AC has top and middle fan-in $O(n^{6/5-\epsilon})$.
* [Chen–Tell–Williams, FOCS 2023](https://eccc.weizmann.ac.il/report/2023/105/) connect refuting sublinear constant-depth circuits to derandomizing polynomial-size threshold circuits. [Chen–Tell, STOC 2019](https://eccc.weizmann.ac.il/report/2018/199/) concern bootstrapping. Distinguish [Chen–Tal–Wang, TR26-039, March 2026, Lemma 4.1, Theorem 4.4, Sections 5–6](https://eccc.weizmann.ac.il/report/2026/039/download/). Their Theorem 6.1 gives deterministic $o(1)$-error XOR-CAPP for $O(n^{2.5-2\epsilon})$ unrestricted depth-two gates in $O(2^{n-n^{\epsilon/100}})$ time. Rescale $\epsilon$ for Corollary 6.2 and the $5/2-\epsilon$ gate lower bound in $\mathrm E^{\mathrm{NP}}$.
* [Nag's wire report](https://eccc.weizmann.ac.il/report/2026/167/) and [subsequent manuscript, Sections 1, 7–8 and appendices](https://github.com/devnag/wire4_gate3/blob/main/paper/paper.tex) matter here. The latter states almost-everywhere constant-error near-quartic wires and near-cubic gates for symmetric tops, including charging integer weights by magnitude. It also distinguishes the earlier $7/2$ wire result for both top types. **The symmetric gate exponent by itself is already in that preprint.** We borrow localization and two-dimensional tomography, and give a different deterministic implementation, exact count and hybrid/depth-three consequences. Our transfer is i.o. We do not invoke the preprint's certified sampler, formalization or lower bound.

## Loop 1 · Try to shrink away the changes

Write $h(x)=[w\cdot x\ge t]$ on bits. After orienting coordinates, its sign output $H$ is monotone, so $\mathbf E[H\xi_i]=I_i(h)$ on independent uniform signs by conditioning. Cauchy–Schwarz against $\sum\xi_i$ gives $I\le\sqrt n$. Central majority attains $\Theta(\sqrt n)$ by the central binomial estimate. A middle gate of fan-in $d$ has $I\le\min(n,d\sqrt n)$ by a union bound. For an intersection of $s$ halfspaces the sharper $O(\sqrt{n\log(2s)})$ follows from [Kane](https://arxiv.org/abs/1309.2987). Such intersections also qualify as cheap features in Loop 2.

A uniform set of $b$ live coordinates leaves expected residual total influence exactly $(b/n) I(h)$, by averaging each edge. For independent retention with probability $p$ this is $pI(h)$. With a uniform anchor on the live set, the mean probability of a change is at most $bI(h)/(2n)$ by sequential resampling. This explains 49W B's $n^{3-\epsilon}$ influence bill. Chen–Tal–Wang instead bound the probability of **nonconstancy** by $O(b/\sqrt n)$ and use a population below quadratic. For majority with $1\le b=o(\sqrt n)$ this is sharp. The fixed sum must lie in a band of $b$ consecutive binomial levels near the center, each of mass $\Theta(1/\sqrt n)$ by central binomial estimates and consecutive ratios. Every nonconstant residual majority depends on all $b$ inputs, with a constant fraction of the band having cutoffs between $b/4$ and $3b/4$ for growing $b$. With $pn\to\infty$ and $pn=o(\sqrt n)$, concentration of the live count gives the same order $\Theta(p\sqrt n)$ (the upper bound also follows by averaging the linear bound).

### An obstruction uniform even over pairs

Let $N$ be the next power of two at least $n+1$. Choose distinct nonzero $t_i$ in $\mathbb F_N$ and take the sign patterns
\[
 \sigma_i=(-1)^{\ell(a t_i+b t_i^3)}
\]
for uniform $a,b$ and a fixed nonzero binary linear functional $\ell$. These are four-wise independent. A nonempty sum of up to four columns $(t_i,t_i^3)$ cannot vanish. For three or four, vanishing first sum makes the cubic sum $(x+y)(x+z)(y+z)\ne0$ on three distinct elements (use zero as a fourth for three). The two- and one-column cases are immediate. Use the distinct patterns once each, since a linear map is uniform on its image. There are $\Theta(n^2)$ patterns by orthogonality of the pair products and the upper bound $N^2$.

For each pattern include every threshold on $\sigma\cdot x$ for **sign inputs** $x$, at attainable levels spaced by two in $[-10\sqrt n,10\sqrt n]$. For any two inputs at distance $d>0$, half the score difference $Z$ satisfies $\mathbf E Z^2=d$ and $\mathbf E Z^4=3d^2-2d$. Cauchy–Schwarz gives $\Pr[Z^2\ge d/2]\ge1/12$. Either endpoint leaves the band with probability at most $2/100$ in total. Hence at least a constant fraction of patterns contribute at least $\sqrt{d/2}$ changed gates. Conversely the mean is at most $\mathbf E|Z|\le\sqrt d$. Thus the number changing is
\[
                       \Theta(n^2\sqrt d)                            \tag{2}
\]
**for every pair**. At large $n$ all gates are different, as they depend on every input with the indicated orientation, and consecutive attainable cuts differ. To gain another factor $\lfloor n^\delta\rfloor$ take that many distinct sign cosets of the linear image, by ordinary binary elimination. Multiplication by fixed signs preserves the proof.

Even arbitrary cells of size $2^b$ with one representative lose every point except possibly the representative at a subquadratic change cap. Uniform independent points of a $b$-dimensional binary affine subspace differ on a binomial number of its $b$ pivot coordinates, giving mean at least $\Omega(n^2\sqrt b)$ by concentration. Every $b$-coordinate restriction leaves at least $\Omega(n^2\sqrt b)$ nonconstant gates by using opposite corners. For independent retention the analogous lower bound holds with high probability when $pn\to\infty$. The weights are fully regular, with empty heavy head, and single-edge crossing probability already has Littlewood–Offord order $1/\sqrt n$ on average over patterns. No choice of seed for a restriction generator fixes (2).

This tests the applicability of [Chen–Santhanam–Srinivasan](https://theoryofcomputing.org/articles/v014a009/v014a009.pdf), [Tell](https://eccc.weizmann.ac.il/report/2017/145/), [Meka–Zuckerman](https://arxiv.org/abs/0910.4122), [Gopalan–Kane–Meka](https://arxiv.org/abs/1506.04350) and [Hatami–Hoza–Tal–Tell](https://eccc.weizmann.ac.il/report/2021/002/). Fooling individual tests need not fool an arbitrary threshold of their outputs. The last paper's general depth PRG has a slightly superlinear wire budget. The example obstructs paying separately for varying gates, even with perfect randomness. It leaves room for cancellation or information about the score. We exploit the latter.


## Loop 2 · Can the printer work in every characteristic?

Set $\lambda=\lceil\log(n+2)\rceil$ and $S(n)=2^{\lambda^{\lceil\log\lambda\rceil}}$. Allow explicit descriptions of length $S(O(n))^{O(1)}$ in the algorithms. They include incidences, supplied binary integers and any tables, with no repetition macros required. Rational coefficients can first be cleared. For nonuniform lower bounds real LTFs have integer realizations of polynomial bit length in fan-in. Move the bias to a strict gap on the finite cube, scale to unit margins and solve the inequalities with signed unknowns split into nonnegative parts. A basic solution of this pointed feasible system, cleared by the basis determinant, has $O((f+1)\log(f+2))$ bits per entry by Hadamard's bound. Constants are immediate. The same proof handles an arbitrary common multiplier and extra arbitrary weights by using the integer score as one input, increasing the entry bound to $O((f+1)\log((f+2)(M+2)))$. Digit-specific conditions always refer to the supplied representation.

In any split into a grouped string $y$ and column $z=(u,v)$ with the latter halves balanced, call an LTF, a linear fixed-modulus test or a fixed-depth AND/OR/NOT circuit on them a basic feature. With $y$ fixed the leaves compare two local sums or combine two residues. Their output bits therefore have constant-depth Boolean circuits in row-local and column-local variables, including signed comparison and sufficient leading bits. A parity of input variables is allowed. Copies with any coordinates set to constants are allowed. A middle $h_j$ may compare a signed integer sum of basic features. It suffices that each signed binary position has at most $n^{2\alpha}$ occurrences. This includes the fan-in hypothesis above.

**Clipped counts over the integers.** For Boolean inputs of length $m$ and cap $D\ge1$, make one-hot outputs $0,\ldots,D,\bot$ with $\bot$ denoting strictly larger. Use $L=\lceil\log(m+1)\rceil$ successive fresh fair masks of even independence $R$. Take one bit of a random polynomial of degree below $R$ evaluated at distinct elements of a binary field of size at least $2m$. Vandermonde interpolation proves independence. Conditional on the preceding set, parent count $s$ and child count $t$ satisfy
\[
     |s-2t|\le 2R\sqrt s
\]
except with probability $\le 2^{-R}$ by the $R$-th moment of a sum of signs (at most $R^R s^{R/2}$ by pairing). At the bottom $\Pr[s_L\ge R]\le {m\choose R}2^{-LR}\le1/R!$, including the empty event for $m<R$. This uses independence across levels.

Work at $D'=\max(D,R^2)$ until the end. The last count is decoded on $[0,R]$. If the child overflowed the parent overflows. Otherwise $\sqrt s\le R+\sqrt{R^2+2D'}\le3\sqrt{D'}$, so use the interval of integers within $\lceil6R\sqrt{D'}\rceil$ of $2t$, intersected with $[0,m]$. **Include the overflow part of the interval.** On any such interval $[l,h]$ the indicators of the desired transitions are integer linear combinations of
\[
 \binom{s-l}{i}=\sum_{j=0}^i\binom{-l}{i-j}\binom{s}{j},\quad 0\le i\le h-l .
\]
The coefficients in the shifted basis are successive forward differences at $l$, by triangular binomial inversion. The last factor is elementary symmetric order $j$ of the surviving bits. Empty intervals can default to overflow. Multiply each transition by the child indicator and sum over states. Degree adds over levels, giving $O((L+1)R^2\sqrt D)$ and $O(R(L+1)^2)$ random bits. Merge counts above $D$ into $\bot$. Outside the good mask event these polynomials may be arbitrary. On it the answers are simultaneous and exact over $\mathbb Z$, hence modulo every prime. In particular there is no division by a factorial in a small field. Empty counts are constants. This replaces the characteristic-two residue step of 49W.

An OR uses cap one, AND follows by complementation. From exact counts per signed digit, constant-depth Boolean circuits of size $2^{n^{o(1)}}$ do signed addition and comparison. In detail choose a block radix $2^w$ exceeding the largest per-digit count plus one, with $w=O(\log(S(O(n))+n))$. Tabulate a block's contribution on $O(w^2)$ bits. It occupies at most two radix digits, giving two shifted ordinary numbers per sign. Use carry generate and propagate (some earlier generate followed by all propagates) and a leading-difference comparison, adding bias on the appropriate side. Translating one-hot bits to binary uses OR. An extra threshold with at most $Q^2 n^{-\epsilon}$ terms **per signed digit** on $h_j$ thus costs at most $\sqrt{Q^2 n^{-\epsilon}}\, n^\alpha$ times overhead. Such comparisons can use any fixed additional bias depending on an enumerated integer score. There is no joint distribution to recover for the extra bank.

### Exact conditional counts

For clarity take $H\ge100$ larger than the total number of shallow Boolean and clipped-count layers on any path including auxiliary tests, fixed before choosing
\[
 a=\epsilon/(10^5 H),\qquad b=\lfloor n^a\rfloor,\quad k=\lfloor n^{4a}\rfloor .
\]
For $g=b$ or $k$ grouped bits take $R$ even of order $k$, large enough for pointwise error below $2^{-k-5}$ after a union bound. Reuse masks across all occurrences, evaluating each potential failure on its true inputs. The log of the size before expansion is $n^{o(1)}$ for the Boolean primitives. Products of constantly many such stages cost at most $n^{(8H+o(1))a}$ overhead on the base degrees, and $r_0\le n^{4a+o(1)}$ seed bits, using fields of adequate common size. Field construction by exhaustive polynomial search fits. A test that a linear form on $h_j$ has a specified residue modulo prime $p$ costs degree $p-1$ in those bits via $1-(X-c)^{p-1}$ over $\mathbb F_p$. Multiply a constant number of tests directly.

For fixed $y,\sigma$ (mask seed), expand the event polynomial in local bits over $\mathbb F_p$ and lift coefficients to $[0,p)$. For its value $V$ form
\[
 L_t(V)=\sum_{i=t}^{2t-1}\binom{2t-1}i V^i(1-V)^{2t-1-i},
 \qquad t=g+r_0+3 .
\]
If $V$ is zero or one modulo $p$, this gives the same bit modulo $p^t$, by powers of $V$ or by the omitted powers of $1-V$. At $p=2$ **every seed** gives a bit. Sum these lifted expressions inside one product over all $y,\sigma$. The least residue of the sum is the ordinary count of accepting pairs, since $2^{g+r_0}<2^t$. Divide by $2^{r_0}$ and round. Total discrepancy is $<2^g 2^{-k-5}<1/2$. This gives exact counts per column for the binary case.

**An odd-prime trap and its repair.** On bad seeds an interpolation polynomial can return $2\bmod p$ for $p>2$. The previous rounding is then unsound, and raising an entire event to power $p-1$ again can cost too much degree. We instead fix the interpolation masks, using a second, larger binary print.

1. At each count primitive mark failure if its last true count exceeds $R$, or if, with true child $t'\le D'$, the true parent lies outside its decoding interval. This is a Boolean test on the *true* input wires. A parent count clipped at $2D'+\lceil6R\sqrt{D'}\rceil+1$ and a clipped child suffice, including overflow. Use tables and an OR of failures across all primitives. The inputs to this test include the true clipped counts, comparisons and shallow Boolean gates but **no large-prime test**. We use Fermat indicators only as final multiplicative factors. The tests add at most a constant number of count and shallow layers, with the same base degree up to $n^{O(a)}$ factors. For example a parent test on the inputs to a clipped count replaces that count on a path, it does not count the outputs of that same count a second time.
2. Choose $R$ large enough that the marked fraction averaged over masks is $\le2^{-8k}$. Enumerate the $2^{n^{4a+o(1)}}$ seeds. Find the least marked fraction by exact **binary** counts using $\lfloor n^{8a}\rfloor$ grouped bits and fresh binary printer masks with independence of order $n^{8a}$. For each seed this larger grouping extends the old one by taking equal numbers from each column half up to rounding. Original local variables remain local once the extended grouped word is fixed. In particular local addition bits need no new threshold representation. The binary argument uses $t$ and error set for the new grouping size. It has no recursive need for fault tests. The search still saves $\Omega(n^{8a})$ bits in the exponent.
3. With the chosen masks, print the marked counts once more in binary at the original grouping size. At most a fraction $2^{g-8k}$ of columns see any mark. Evaluate those columns directly over all $2^g$ rows. For every unmarked column the integer computations are exact simultaneously on its entire group. Use the prime expression with this **one** seed and $t=g+3$, summing only over $y$, reading the least residue without averaging. This works for each requested event or table entry separately. There is no assumption that distinct primes have the same exceptional columns. Repaired counts are exact for all of them.

**Cost check.** Taking $H$ large enough for the failure circuits, a bound $n^{40Ha}$ covers all mask, shallow-layer, lift and logarithmic factors even in the larger search (a clipped layer there costs $n^{16a+o(1)}$ times its base square root). We will use base degrees bounded by
\[
 n^\alpha\max(1,\sqrt D,p),\qquad
 D\le Q^2 n^{-\epsilon/4},\quad p\le Q n^{-\epsilon/10}
\]
or $n^{1-\epsilon/2}$ for certain binary products in Loop 5. The displayed cap on $D$ is for outer counts on $h_j$ only. Thus even after overhead the degree is $\le n^{1-\epsilon/20}$ eventually. The recurrences can truncate elementary symmetric orders at the interval length, and state updates multiply by a fresh polynomial at each level. Syntactic degrees obey the bounds. Expand into lists with at most $2^{o(n)}$ entries using coefficient arrays with like terms combined at every gate, reducing modulo the relevant modulus. Log list length is at most degree times $n^{o(1)}$ plus the grouped and seed lengths. Even polynomial time in the list bound costs $2^{o(n)}$. Fixed parameters and gates can be replicated inside the product below provided the combined log list length stays $o(n)$.

Each lifted term factors into a row and column function. Absorb the coefficient in the row. Form a rectangular product of outer dimension $N=2^{\lceil(n-g)/2\rceil}$ with padding and inner dimension $J=2^{o(n)}\le N^{1/10}$. Use [Williams, Corollary 4.4](https://people.csail.mit.edu/rrw/acc-lbs-journal-final.pdf#page=17) for **integer products of zero-one matrices** in $N^2\operatorname{polylog}N$ time. Split the row coefficients below $p^t$ into $O(t\log p)$ bit planes, multiply each separately and recombine with powers of two before reducing modulo $p^t$. Dot products have at most $1+\log J$ bits before recombination. Equivalently use [Williams, ToC Lemma 2.5](https://theoryofcomputing.org/articles/v014a017/v014a017.pdf#page=10) over small fields and CRT above $Jp^t$ ($1/10<0.172$). The primes through $n^3$ suffice by the prime number theorem. This avoids field operations over a nonfield. Preparing the matrices costs $2^{n/2+o(n)}$, and output time is $2^{n-g}\operatorname{poly}(n)$ per print apart from $2^{n^{o(1)}}$ local processing per entry. We use the uniform integer product time bound as in the cited truth-table algorithm. Table joins can be sorted by column and summation can be by ordered scans with polynomial logarithmic overhead. An unspecified $N^{2+o(1)}$ running time would not suffice.

## Loop 3 · Thinning without a witness

Let $\rho=3$ for one score and $5/2$ for two. Put
\[
 U=\lfloor Q^\rho n^{-\epsilon/2}\rfloor,\quad
 D=\lfloor Q^2 n^{-\epsilon/4}\rfloor,\quad
 s=2^{\lceil\log(U/D)\rceil},\quad r=b .
\]
Rewrite coefficients as signed unit copies. For each score let $a_i(x)\in\{-1,0,1\}$ be the signed bit in exact counting and the signed difference from an anchor in CAPP. Write
\[
 A=\sum |a_i|,\quad Y=\sum a_i,\quad
 Z=\sum B_i |a_i|,\quad X=\sum B_i a_i ,
\]
with $B_i$ a common sample of copies of marginal $1/s$ and $2r$-wise independence. Use $2r$ coefficients over a large binary field and require $\log s$ chosen bits to vanish. A single sample works across all inputs. Put $M_0=\max(M,U)$, padding with zero terms if necessary. We have $M_0/U=O(1+n^{1/2-\epsilon/2})$ in all uses.

**Attack.** Selecting a sample after seeing the column can cost the entire saving. An unweighted high moment can be dominated by inputs of population $M\gg U$. Normalizing by $A$ pointwise is not a low-degree operation. For $L=U,2U,4U,\ldots$ up to and including the first $L\ge M_0$, minimize the following sum over scales, scores and the two choices $(V,W)=(Z,A),(X,Y)$, averaged over all $x$.
\[
  \Psi_{L,V,W}(x)=
 \left(1-\frac{A}{2M_0}\right)^{r\lceil M_0/L\rceil}
             \frac{(sV-W)^{2r}}{(sL)^r}.                            \tag{3}
\]
The two choices are both needed to control clipping and score error.

Here is the bound. In a $2r$-th moment of centered variables $(s B_i-1)$ times signs, each surviving index occurs at least twice, and its absolute $j$-th moment is $\le2s^{j-1}$ for $j\ge2$. Group by the $h\le r$ distinct indices, overcounting patterns by $(2r)^{2r}$. The normalized moment is at most
\[
 (2r)^{2r}\sum_{h=1}^r 2^h (A/L)^h (s/L)^{r-h}.
\]
Since $s\le U\le L$, multiplication by the first factor of (3), bounded by $\exp(-rA/(2L))$, gives at most $(C r)^{2r}$ for an absolute $C$ (maximize $t^h e^{-rt/2}$). A minimizing seed is at least this good in the aggregate, with an $O(\log n)$ factor for all tests. For each point choose the first $L\ge\max(A,U)$. The damping factor is at least $\exp(-3r)$ by $\log_e(1-z)\ge-2z$ for $0\le z\le1/2$ and $A\le\min(M_0,L)$. Markov applied to the sum shows that except on a fraction $\le2^{-8b}$,
\[
 |sZ-A|,\ |sX-Y|\le r^3\sqrt{2s\max(A,U)}                            \tag{4}
\]
simultaneously, since $O(\log n)e^{3r}(Cr)^{2r}/r^{6r}\le2^{-8b}$ eventually.

**How to minimize (3).** Enumerate $2^{O(b\log n)}$ seeds, computing each sum exactly at grouping size $k$. The numerator after clearing the denominator of an individual term has $O((r\lceil M_0/L\rceil+r)\log n)$ bits. Include $k$ more bits for a group sum. For each of sufficiently many small primes print the joint histogram of $(A,V,W)\bmod p$ at each column, with the true bits and disagreements of Loop 2. Compute the numerator sum modulo that prime from the histogram, then CRT the nonnegative integer group sum. No inverse of the denominator modulo $p$ is needed. Primes up to $n^{1/2-\epsilon/3}$ suffice by the prime number theorem, since the log bound is $O(k+b(1+n^{1/2-\epsilon/2})\log n)$, and lie below $Qn^{-\epsilon/10}$. Sum over columns and compare rational objectives exactly. This avoids a separate exponential call per expanded monomial of (3). All seed searches and polynomially many histograms fit $2^{n-\Omega(k)}$ including the larger binary preprocessing in Loop 2.

Keep points with $Z\le\lfloor2U/s\rfloor$, computed by clipping the sampled positive and negative counts separately and testing their sum. On kept points this gives $X$ exactly. Use cap $\lfloor2U/s\rfloor\le2D$ in Loop 2 (an immaterial constant in the base degree). Under (4) every $A\le U$ passes and every $A>4U$ fails because $r^3\sqrt{2s/U}=o(1)$. On a kept point
\[
                  |Y-sX|\le R_*=\lceil 3r^3\sqrt{sU}\rceil .        \tag{5}
\]
A group of $2^b$ rows meeting the exceptions to (4) is exceptional, so its column fraction is at most $2^{-7b}$. In **exact** counting $M\le U$. Locate suspect columns by printing the two sums $\sum_y(sV-W)^{2r}$ for each score, at grouping size $b$, by the same small-prime method. Flag if any exceeds $(4r^3\sqrt{sU})^{2r}$. To justify the number flagged, (4) alone with its factor $2^b$ inside a column would be too weak if the threshold ratio were near one. Here $2^b(\sqrt2/4)^{2r}<1$ since $r=b$. Unflagged columns have every deviation at most $4r^3\sqrt{sU}$, so all pass and we use (5) there with **4 in place of 3**. Brute force flagged columns, in total $2^{n-7b+n^{o(1)}}$ time. In CAPP simply bound the effect of exceptional columns after clamping each returned probability to $[0,1]$ (default zero for inconsistent reconstruction).


## Loop 4 · Recovering simultaneous scores and testing the rank limit

Use $P=\lfloor Qn^{-\epsilon/10}\rfloor$ and primes $P/2<p\le P$. For each column, keep a **common mask** for both scores. For each possible tuple of sampled $X$'s on the mask, print the histogram of $Y$ residues modulo $p$ on precisely that slice. The tests are products of one or two Fermat tests and Boolean membership in the slice, as in Loop 2. All tables have polynomially many entries per column. No joint event over *different* primes is requested.

Take the interval centered at $sX$ with radius $\lceil4r^3\sqrt{sU}\rceil$. Its length is
\[
 B=O(r^3 U/\sqrt D)=O(Q^{\rho-1}n^{-3\epsilon/8+3a}).
\]
Thus $B=o(P^2/\log P)$ or $o(P^{3/2}/(\log P)^{3/4})$ respectively. We recall and prove the needed reconstruction argument from [Nag, modular discrete tomography theorem](https://github.com/devnag/wire4_gate3/blob/main/paper/paper.tex).

* In dimension one, translate to $[0,B)$, adjusting residues. The generating polynomial of a rational kernel vector vanishes modulo $z^p-1$ for each $p$. The union of their complex roots has size $D_0=1+\sum(p-1)=\Theta(P^2/\log P)$. A polynomial of degree below $D_0$ vanishing there is zero.
* In dimension two translate to $[0,B)^2$. For positive coprime $i,j\le T=\lfloor(D_0-1)/(2B)\rfloor$, project onto $ix+jy$. The histogram modulo $p$ follows by adding joint bins, and the projected width is $\le D_0$. Thus a kernel polynomial $F$ satisfies $F(t^i,t^j)=0$. In the Laurent ring over $\mathbb Q$ the kernel of this substitution is generated by $X^j-Y^i$, up to units, by extending the primitive vector $(j,-i)$ to a unimodular basis. The factors for different primitive pairs are distinct primes and none divides $XY$, so their product divides $F$ in the polynomial ring too. Its $X$ degree is $\Omega(T^3)$. Indeed at least $(1-\sum_{k\ge2}k^{-2})T^2$ pairs are coprime by the union bound, and removing $j<T/5$ leaves a constant fraction. Here $T^3/B\to\infty$, a contradiction for nonzero $F$.
* Solve the rational zero-one residue system by elimination and check consistency, integrality, nonnegativity and mass bounds. Dimensions are polynomial and minors have polynomial bit lengths by Hadamard's inequality. The results are exact on good columns even for **signed** entries if one omits the nonnegativity check.

For ordinary lookups add back the whole anchor score in each column and use the decoded counts. For a hybrid threshold, enumerate possible **full** bounded integer scores $z_i$ and desired output bits. Include in each slice the additional Boolean condition that comparing the extra bank with adjusted bias $\theta_i-\mu_i z_i$ yields that bit, with $\mu_i$ the common multiplier. Decode that filtered distribution, then use only the entry giving actual full score $z_i$. The column-dependent anchor offset is used only in this selection. This costs polynomially many prints. Input parity predicates can also filter any slice. This explains why the extra bank can have arbitrarily long coefficients. It is never rounded.

**Choosing the anchor.** For CAPP let $J$ be $b$ coordinates and $p_0$ their anchor string. Replace $h_j(x)$ by $h_j(x)-h_j(p_0,x_{-J})$ in $Y$. The expected sum of the populations of both circuits is at most $b/(2n)$ times their combined charge in (1). Enumerate $\binom nb2^b=2^{o(k)}$ candidates, minimizing the mean population by exact counts of the individual disagreements at grouping size $k$. The fixed-coordinate substitutions do not affect the printer. Under (1) the selected anchor loses at most $O(b n^{-\epsilon/2})$ mass by Markov at $U$, plus $2^{-7b}$ for the exceptional columns. The same argument applies to $\rho=3$ with the stated higher budget. Compute the true anchor scores directly per column. Count the requested predicate only on the common mask, even for negated outputs. This proves the stated bounds, including error $\le n^{-\epsilon/3}$ eventually. The construction uses no certificate supplied by an existential prover.

### Attempts to remove the integer budget

For $d$ coordinates in a box of side $B$, histograms at the same primes have rank at most $1+\sum(p^d-1)$ by their common mass. Beyond that many unknowns there are two different nonnegative integer distributions with the same data, by clearing and splitting a rational kernel vector. For $d=1,2$ this matches the **power** of the window above. Encoding an unrestricted top by many signed digit counts can already fail when $B=P^{1+\delta}$ and $d>1/\delta$. With $d$ fixed the matrix and its kernel can be produced explicitly by elimination. Even a threshold can distinguish some ambiguous pair by packing coordinates in base $B$ and taking a differing cumulative sum. This addresses arbitrary histograms, without proving that either histogram occurs in a particular small circuit or column with bounded mass.

There is also a direct LTF obstruction to the scalar modular shortcut with arbitrary weights. For the prime set used by a printer let $L=\prod p$. Replace one weight on $h(x)=[x_1\ge1]$ by $L$. The score is identically zero modulo every such prime, but threshold $L$ tests $x_1$ exactly. Even retaining the **sampled** score does not fix a missing copy of weight $L$. This is a counterexample to identifying a score via these data alone, not to algorithms reading the omitted bit. Equally weighted nonnegative pairs $g,1-g$ for any number of distinct LTFs give a point mass with normalized maximum weight tending to zero. Adding an independent arbitrarily small deciding term defeats grid rounding at bias halfway through that term. Anti-concentration for independent signs does not extend to the top features.

## Loop 5 · Removing the actual middle fan-in and activity caps

Here is one common structural extension for all the printers. Supply a list of measurements of total encoded range width at most $n^{1-\epsilon}$ bits. Each is a basic feature bit or an integer linear form in original bits with a declared encompassing interval (check extrema by signs). Endpoints can be very large. An exempt bottom gate can read these measurements through any explicitly given threshold. All remaining inputs to a middle gate are private for accounting, with arbitrary sharing in the original circuit. Thus for a plain threshold network a dense bottom LTF can be exempt by giving its form as a linear combination of the integer measurements. Also any selected bottom tests can be measured directly. Basic features of fixed-depth Boolean form give an extended model. All descriptions and checks are explicit, including the measurement map. One can simply define the class by the expanded formulas, without deciding whether an arbitrary circuit admits a factorization.

For each $y$, sum **inside** the matrix over every possible measurement tuple. Verify each guess by equality of the two local partial sums to its value, or by testing its basic feature. Guess separately for a constant number of anchors and copies. Exactly one joint tuple passes. Given it, sum the exempt part of each middle threshold into its bias, retaining pins and constants. Crucially, the number of choices is only a factor $2^{O(n^{1-\epsilon})}$ in the **inner dimension** and in local preparation. There is no such factor multiplying $2^{n-g}$.

**Attack on this extension.** A faulty measurement equality can introduce exponentially many ghost tuples. In binary prints a union bound over guesses as well as gates could require independence of order $n^{1-\epsilon}$, which would be too expensive. Instead perform measurement verification **once per true input**, computing the binary words of the measurements by two-number addition and comparison of local words. Tests for equality to guessed values must also be exact simultaneously. Use the following implementation.

Form the product of the individual bit indicators (or complements) **exactly**, adding $O(n^{1-\epsilon})$ times the shallow overhead to the degree. For every guessed tuple use the *same* bit polynomials. When those bits are correct every wrong summand is killed, whatever its internals do. Only the true summand needs correct internals. Hence a union bound over the bit computations and the one true branch suffices, both in binary printing and for the integer mask search. The failure test in Loop 2 counts a fault in the common measurement computations or on the unique true branch, using the same exact product with fresh binary bit approximants. This is a one-level expansion. In the larger grouping original partial-word computations remain local or split as before. The extra additive degree fits the slack. Guesses, bias adjustments and occurrences are retained in the lifted monomial lists, never output as separate matrices. This proves the extension with **no simultaneous firing restriction**. Even a full row of $S(n)^{\Omega(1)}$ middle inputs can be exempt.

### Arbitrary top weights

Here are further binary versions to make the relation to 49W precise. Let $d_j$ be the maximum of one and the largest **private** signed digit width in middle gate $j$. Take $K=\lfloor n^{2-\epsilon}\rfloor$. Retaining the old notation for a top signed digit column $P'$ gives the following sufficient conditions.

1. For exact #SAT, on each input and each $P'$ require $\sum_{j\in P'} h_j(x)c_j(x)\le K$ for $c_j(x)$ the maximum of one and the true private counts per signed digit in gate $j$. A useful purely syntactic version is $\sum_{j\in P'} d_j\le K$. One may forgo digits at both layers and charge all private incidences and all nonzero top coefficients, which permits arbitrary real weights under normalization.
2. For CAPP, allow $d_j\le K$ and $\sum d_j I(h_j)\le n^{3-\epsilon}$. This permits arbitrary top weights. Exempt wires and the measured bits remain in the true function when computing influence. With no exempt wires or bit sparsity this recovers 49W B. For arbitrary real weights take $d_j$ to be the full private fan-in, floored at one.

For (1) in this list use powers of two $D_j$ through the first above or equal to $K$. At scale $D_j$ admit a gate if all private counts fit and some exceeds $D_j/2$ (automatic lower test at one). Compute only that scale and its predecessor on this path. Drop an unassigned gate. Count assigned firing gates per top digit and scale at cap $\lfloor2K/D_j\rfloor$. If a bucket overflows output zero, otherwise combine the $O(\log n)$ counts per digit by tables, and add and compare as before. These conventions give a total function even on an invalid guess. Under the promise no dropped gate fires and no bucket overflows. The degree costs multiply to $O(\sqrt K)$ before overhead on each path, even for invalid guesses. Thus count any constant combination exactly in binary.

For (2), choose a common anchor as in Loop 4 by minimizing the expected weighted change using individual binary counts. Assign each gate statically to the next power of two $D_j$ above or equal to $d_j$. Count changes per bucket at the same caps. Any overflow implies weighted change $>K$. The exceptional fraction is $O(b n^{-\epsilon})$. Compute all bits of
\[
 U_0=\sum w_j(h_j(x)-h_j(x')),\qquad
 B_0=\theta-\sum w_j h_j(x'),\qquad x'=(p_0,x_{-J}),
\]
on the two respective sides of the comparison. The first uses changes split by direction, weight sign and digit, with the same caps. The second is evaluated in full per column. Add a common offset exceeding $2\sum|w_j|+|\theta|$ and use sufficient width $l$. For most significant bit first use
\[
 [u\ge v]=[u=v]+\sum_i u_i(1-v_i)[u_{<i}=v_{<i}].
\]
Fingerprint each prefix by its bit polynomial at a common uniform point of a binary field of order $F$. Unequal prefixes collide at rate $\le l/F$, and true equalities always pass. For $j\le 2$ comparisons expand the fixed Boolean function multilinearly over the integers (for XOR use $u+v-2uv$). If $C$ bounds the absolute coefficient sum, the mean absolute error is $\le C(l+1)^j l/F$ by bounding each false product separately. Use $F$ the next power of two above $4C(l+1)^{j+1}n^2$. Enumerate all points, terms and target fingerprint tuples. Print the $U_0$ predicate with the **common** nonoverflow mask even on constant terms. Fingerprint bits are linear in the word bits over $\mathbb F_2$. Select the $B_0$ targets and required bits per column before integer combination and averaging. This costs $2^{n^{o(1)}}$ prints, far below $2^b$ asymptotically. The total error is $\le n^{-\epsilon/3}$ eventually. This binary step is separate from the odd-prime tomography. It is not used to combine arbitrary dynamic corrections with the integer scores.

### Strict witnesses

Use $t=\lfloor\sqrt n\rfloor$ disjoint pairs of bits and $g$ on the remaining $N=n-2t$ bits. Measure the $t$ ANDs of the pairs. For each of $m=\lfloor n^{27/10}\rfloor$ different sign patterns on those $N$ bits, let $g_j$ be majority of the corresponding literals, with ties accepted. Define
\[
 h_j=\left[\,2t g_j +\sum_{i=1}^t (x_{2i-1}\land x_{2i})\ \ge 2t+1\,\right].
\]
Thus $h_j=g_j$ AND the disjunction of the measured tests. Every wire is relevant. Orientations distinguish these functions. Taking the patterns with at most three negations suffices for large $n$. With unit top coefficients all gates fire on all ones. Even the strongest 49W A charges at least $m$ in one column and B charges $\Omega(mt\sqrt n)$ because the disjunction succeeds with probability $1-(3/4)^t$. These both exceed the old budgets simultaneously. Even after treating each entire AND as a basic feature with unit charge, $m\sqrt n$ exceeds the influence cap. Our pair model takes $\alpha=0$ and (1) holds since $I(h_j)\le\sqrt N+2t$. With, for example, $\epsilon=1/20$, single-score exact counting applies too. The majority top is nonconstant by the all-zero and all-one inputs. For a version with no shared measurements at all, use the same first family with $t=\lfloor n^{1/10}\rfloor-1$ and $\alpha=1/20$. The private fan-in is then at most $n^{1/10}$. The unit-weight pair theorem and single-score exact theorem both apply at $\epsilon=1/20$.

For a weight-unrestricted example let $m=\lfloor n^{12/5}\rfloor$, retain odd arbitrary nonzero top coefficients of the same sign, and keep the same disjunction. The binary CAPP theorem charges only $O(m\sqrt n)$ with $d_j=1$, whereas both old bounds still fail in this representation. For a separate exact-count witness take $t=\lfloor n^{4/5}\rfloor$, $m=\lfloor n^{9/5}\rfloor$, unit top and change the middle to
\[
             [\,2t g_j+\textstyle\sum_i (x_{2i-1}\land x_{2i})\ge 2t+\lceil t/4\rceil\,].
\]
On all ones old A charges at least $mt$ by the low digit. For a finite bound let $Z$ be the centered binomial selector count, with variance $v=3t/16$. Its fourth moment is $3v^2+v(1-6\cdot3/16)\le3v^2$. Interpolating first and fourth moments gives $\mathbf E|Z|\ge\sqrt{v/3}$, so $\mathbf E Z_+\ge\sqrt{v/3}/2$ and Cauchy–Schwarz gives $\Pr[Z>0]\ge1/12$. Similarly the majority influence is $\mathbf E|\sum \xi_i|\ge\sqrt{N/3}$ by the same fourth moment bound. Now old A charges $\Omega(n^{2.6})$ and B $\Omega(n^{3.1})$, while binary exact counting needs only $m$. These are strict representation separations. They do not claim that a different circuit for the same function must violate 49W.

### Where unrestricted depth three escapes

Alternating central Hamming cutoffs on a band of width $\Theta(\sqrt n)$ give a middle threshold agreeing with parity on an inner band of constant mass (use alternating coefficients $+1,-1$ starting with $+1$ and threshold one). By Chebyshev take the inner half-width $2\sqrt n$, with a margin of two more levels outside. Every incident edge there changes the output, so $I=\Theta(n)$. A $\sqrt n$ bound for arbitrary middle outputs would fail. Further, $n$ independent identity bottom tests already require $n$ bits for a joint measurement determining them all, by cardinality. All $n$ independent linear forms can even have dense coefficients, e.g. sums of all input bits plus $n+1$ times a distinguished bit, threshold $n+1$. These facts exclude two shortcuts, not every possible compression. Neither the measurement method nor a bound on the total number of wires alone makes arbitrary depth-three circuits satisfy our hypotheses.


## Loop 6 · No advice through a blind coordinate

Use the two-score CAPP class of (1) including hybrids, the two-score exact class, and the two binary classes of Loop 5, including their shared measurements. Fix any finite list of parameters and basic feature depth bounds. For descriptions of length at most $S(m)$ there exist one $F\in\mathrm E^{\mathrm{NP}}$ and one $\eta>0$ such that for infinitely many $m$ every circuit in this union errs on more than $\eta$ of the inputs. The statement covers arbitrary fixed quasipolynomial families, since $S$ eventually dominates them and the normalization above costs only polynomial overhead.

**Which restriction property is used?** Duplicate $x_i\land[x_{-i}\ne z]$ many times. This is a threshold by requiring $n x_i+\operatorname{dist}(x_{-i},z)\ge n+1$. On any ignored anchor coordinate (one outside these variables), measured overflow is zero. Pinning that coordinate can expose an anchor on $i$ with overflow approaching $1/2$. Even choosing a different surviving coordinate gives positive overflow on edges at the missing word. Here $x_{-i}$ denotes the data block excluding $i$, and the ignored coordinate is a separate dummy bit. No measured-tail promise enters the theorem.

All structural data admit constant pins. Keep the measurement intervals, formulas, signed columns and incidences, including constants, so widths only decrease or stay equal in absolute units. The binary exact condition holds on every cofactor. The syntactic specializations, including the depth-two gate theorem and bounded fan-in example without exemptions with ordinary LTF bottoms, hold under every pinning with slack at comparable lengths. For semantic charges we prove the precise averaging property needed in addition. For *every* choice of free coordinates $J$ and uniform assignment $\nu$ of the rest,
\[
 \mathbf E_\nu\sum_j w'_j I((h_j)_\nu)
     =\sum_j w'_j\sum_{i\in J} I_i(h_j)
     \le\sum_j w'_j I(h_j),                                        \tag{6}
\]
where $w'_j=|c_j|$ or $d_j$ is retained, and $I_i$ is the probability of disagreement on the corresponding edge. This holds also in the presence of shared measurements. For literal worst-cofactor invariance one can impose the same absolute charge bound on all pinnings, or use the syntactic corollaries. We prove the stronger averaged result by **discarding** individual cofactors. The least measured overflow for one grouping has no identity (6).

### Verification task and pair predicates

Use the [unary nondeterministic hierarchy as in Williams, Corollary 4.2 proof](https://people.csail.mit.edu/rrw/natural-journal.pdf#page=18) to fix a unary $L\in\mathrm{NTIME}[2^u]\setminus\mathrm{NTIME}[2^u/u^{10}]$. The [short oracle PCP stated by Murray–Williams, manuscript p. 15](https://people.csail.mit.edu/rrw/easy-witness-nqp.pdf#page=16) for the clock $2^u\operatorname{poly}(u)$ yields a polynomial-time constructible polynomial-size circuit with $q=u+O(\log u)$ coin bits and $q$-bit oracle addresses. Invert the rejection bit. On YES some oracle makes every seed accept, and on NO every oracle rejects on at least half the seeds for large $u$. Pad to common computable widths, with $q\ge u$.

Set $m=4u$ and $G=S(m)^{100}$. Guess one ordinary fan-in-two proof circuit of size at most $G$ and substitute it in the verifier, producing an ordinary circuit $D$ of size $\operatorname{poly}(G,u)$ on the seed. No such substitution is asserted to preserve threshold structure. Encode the seed systematically and append the binary Hadamard codes of evaluations of its coefficient polynomial on a binary field of size in $[4q,8q)$. Each encoded bit is a parity. Distinct seeds disagree on over $3/4$ of the field, hence on at least $1/4$ of all code bits for large $u$ even with the prefix. Use the circuit checking legality and $D$ on the prefix. Apply [Chen–Williams, Lemma 24](https://drops.dagstuhl.de/storage/00lipics/lipics-vol137-ccc2019/LIPIcs.CCC.2019.19/LIPIcs.CCC.2019.19.pdf#page=15) at proximity $1/8$. Listing the coins gives a power of two $M_c=\operatorname{poly}(G,u)$ clauses of three signed occurrences of parities or auxiliary names. When $D(x)=1$ the polynomial-time honest filling satisfies every clause. When $D(x)=0$ every filling violates a fraction at least $\gamma$, a fixed positive rational below the rejection gap, since this codeword is far from any legal accepting word.

For signed truth bits $a_1,a_2,a_3$ of a clause add a fresh name $t$ unique to the clause. Use the ten unit or binary clauses
\[
 (a_i)_{i=1}^3,\quad(t),\quad
 (\neg a_i\vee\neg a_j)_{i<j},\quad(a_i\vee\neg t)_{i=1}^3 .
\]
This is the classical MAX-2SAT gadget used in [Nag's transfer](https://github.com/devnag/wire4_gate3/blob/main/paper/paper.tex). For $s=\sum a_i$ the number satisfied is $s+t+3-\binom{s}2+(1-t)3+ts$. Its maximum over $t$ is six at zero, seven otherwise. Choose the least maximizing bit for honest filling. We estimate **violations per original clause**, with no division by ten. There are 16 occurrences per gadget. Use 16 slots including repeated occurrences, and record unsigned values before applying the signs.

### Faster nondeterministic machine

Guess the proof circuit, one of the allowed models for the whole filling and one $q$-bit target circuit per distinct auxiliary name, including the new names. Reuse that circuit on every occurrence. Compute parities exactly. Permit length $S(m)^3$ per description, bounded by $S(4q)^3=2^{q^{o(1)}}$. In all algorithmic caps replace $n$ by $q$, $\epsilon$ by $\epsilon/2$ and allow $8q^{2\alpha}$ instead of $q^{2\alpha}$ for private digit width in the score models. All constants are absorbed by the proof's power slack. In particular the measurement cap is $q^{1-\epsilon/2}$, the mass cap for pair CAPP is $q^{(1-\alpha)5/2+1/2-\epsilon/2}$ and the charge cap has $1$ in place of $1/2$ in its last additive power. For pair exact omit the $1/2$. Binary caps are $q^{2-\epsilon/2}$ and $q^{3-\epsilon/2}$. Verify syntax and all static caps. For each semantic influence cap count the individual edge disagreements exactly by Loop 2 in binary, including both measurement copies, and reject if the sum is too large. Comparing rational powers is by raising nonnegative integers to a fixed common denominator power. For binary exact always interpret the clipped total function. No unverified semantic hypothesis is needed for soundness.

Count violations of each gadget predicate with at most two target outputs and optional parity tests. Sum and average over original clauses. Reject unless the estimate is below $3+\gamma/4$. The accumulated additive error is eventually below $\gamma/32$, since there are ten terms per clause. On NO each guess supplies a genuine oracle and one consistent filling per seed. At least half the seeds have rejection, so true violations average at least $3+\gamma/2$. All guesses reject. Number of calls, guesses' combined length and preprocessing overhead are $2^{q^{o(1)}}$, times $2^{q-\Omega(q^{a'})}$ for a common fixed $a'>0$ in counting. This fits $2^u/u^{10}$ eventually. Thus there are infinitely many YES lengths where **every** branch rejects, or finite exceptions could be hardwired in contradiction to the hierarchy.

### A single uniform language

Output zero off lengths $m=4u$, on NO and on a fixed finite initial segment. A padded NP query decides YES. On YES find the first accepting oracle truth table by lexicographic prefix search. Checking a guessed completion on all $2^q$ seeds takes $2^{O(u)}$ time with the table supplied. Similarly find the first ordinary circuit of size at most $G$ computing that particular table, if one exists. The queries are padded or expanded to SAT at exponential length. Even $2^{O(u)}$ adaptive queries of that size fit $\mathrm E^{\mathrm{NP}}$.

If the small proof circuit exists, build its $D$ and clauses. The function takes a seed, clause address, four-bit occurrence slot and ignores the remaining bits. This fits since $q+\log M_c+4<4u$. Return the honest unsigned name value, including exact parity names. Values for a shared name depend only on the name and seed. Suppose a circuit approximates this table with error $e$. For each address and padding fix every bit except the seed. Static bounds fit eventually because $m/q\le4$ and each variable power budget has slack or the stated factor eight. Formula (6) and Markov give at most $O(u^{-\epsilon/2})$ of cofactors violating the enlarged charge. Replace those by constants. The mean error over occurrences and padding is now $\le e+o(1)$. For each name pick a least-error candidate over *all* its occurrences and padding. This can only improve the occurrence average. These choices prove existence of a nondeterministic guess. They never have to be computed by the hard language. Each changed occurrence spoils at most one clause, so the true violations per original gadget average at most $3+16(e+o(1))$. For $e\le\gamma/128$ a branch accepts eventually, impossible at a failing YES length.

If the small proof circuit does not exist, encode the hard oracle table itself. Let $h=2^{\lceil\log u\rceil}$, $l=\lceil q/\log h\rceil$ and let a binary field have size $Q_0$ the least power of two at least $100lh$. Use blocks of $\log h$ bits for addresses in an $h$-element grid in each coordinate, zero filling unused addresses. Interpolate individual degrees $<h$ and return a Hadamard bit of the value at a specified field point. This uses $(l+1)\log Q_0=(2+o(1))u<4u$ bits, ignoring padding. Direct interpolation fits $2^{O(u)}$.

Fix the padding of a putative error-$1/1000$ approximator to achieve at most that error. Nearest Hadamard decoding by enumeration makes symbol errors on at most $4/1000$ of the cube since relative distance is $1/2$. Through any requested grid point $x$ take uniform direction $v$ and query all $x+tv$ at nonzero parameters. Each is uniform, so probability of at least a quarter errors is at most $16/1000$ by Markov. For $j=\lfloor(Q_0-1)/4\rfloor$ solve $B(t)=E(t)y_t$ on those parameters, $E$ monic of degree $j$, $\deg B\le l(h-1)+j$. On a good line use error factors padded to degree $j$ to obtain a solution. Every solution equals the true line polynomial times $E$ on more points than the degree bound, hence identically. Divide and evaluate at zero, defaulting on failure. With $r'=O(q)$ independent repetitions the failure bound $2^{r'}(16/1000)^{r'/2}$ is below $2^{-q}$ for a large enough constant. Fix directions good simultaneously at all table addresses. This is nonuniformity only on the **contradicting circuit** side. Schoolbook simulation of any target of length $S(m)$ costs at most $S(m)^{10}$ ordinary gates for large $m$, including the explicitly described measurements. The decoder costs $\operatorname{poly}(u) S(m)^{10}<G$, impossible.

Thus $\eta=\min(\gamma/128,1/1000)$ works on the same infinite set of failing YES lengths. No case bit, oracle, witness, good anchor, length sequence or decoder directions are advice for $F$.

## Reproduction and audit limits

From the worktree root run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -W error -B rhofloor/sketches/blueprints/seam_50w_beyond_n52_thr_thr_and_unrestricted_depth3_tc0/probe_seam50w.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -O -W error -B rhofloor/sketches/blueprints/seam_50w_beyond_n52_thr_thr_and_unrestricted_depth3_tc0/probe_seam50w.py)
~~~

Both exited zero with empty stderr. The byte-identical stdout is **591 bytes**, SHA-256

~~~text
660ef3242a8479a74e75a5b9f8afc687d11e54a5b55d2a911f778650ae2df9f3
~~~

The [probe](probe_seam50w.py) checks all input pairs of a seven-variable 448-gate sign bank, 805 interval instances, an intentionally narrow count recursion with 5,120 cases needing fallback, CRT and bit-plane products, exact moment minimization, sampled masks, a hybrid count of 8 out of 16, and all 256 free-coordinate sets for an eight-bit influence example. The finite joint matrix on $[0,8)^2$ for primes $2,3,5,7$ has rank 62, although the elementary row-count bound alone allows 64. For primes through 13 the probe recovers a full $14\times14$ box. The small-field prefix stress test returns $257/512$ versus $13/32$, deliberately using a much smaller field than the theorem prescribes. The three large strict profiles use integer exponent comparisons at $n=10^{20}$ with the proved moment bounds, supplemented by direct small truth tables.

Checks use explicit exceptions in both modes. In addition to 20 distinct built-in negative controls, eight in-memory changes to the source were tested in each mode. Reversing the XOR or sampled sign, skipping cofactor discards, wrapping overflow, replacing the quotient decoder or the modulus lift by an identity, removing damping and replacing the evaluation map all raised the probe's check exception. These finite tests do not verify the external hierarchy, PCP, or fast matrix multiplication theorems, or prove any asymptotic statement. The key proof obligations for review are the fault circuit's degree and seed reuse in Loop 2, the weighted optimization and grouping order in Loop 3, the common histogram masks in Loop 4 and the uniform address distribution in Loop 6.
