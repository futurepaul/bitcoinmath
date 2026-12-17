# Seam 40K · Depth-two threshold circuits with real weights

Stage 1, 17 December 2026. The proofs here use no unproved hypotheses. The comparison below is with the stated theorems of the sources checked, without a claim of exhaustive priority.

## Results and limits

* **Ordinary Andreev.** With $n$ total inputs, uniform agreement $1/2+\epsilon$ costs $\Omega(\epsilon^2 n^{5/2}/\log^2 n)$ input wires for $\epsilon\ge n^{-1/6}$, including exact computation. In fact $\Omega(\epsilon^2 n^{3/2}/\log^2 n)$ distinct bottom gates must each read a constant fraction of the address inputs, provided there are at most cubically many smaller gates. Those smaller gates may be arbitrary Boolean functions. This saves $\sqrt{\log n}$ in the wire comparison with [Reitwießner, TR26-330](https://eccc.weizmann.ac.il/report/2026/330/). The gate exponent stays at $3/2$.
* **An explicit masked lookup in P.** A hierarchy of sums over the *same* bottom gates is necessary. One instance, for $N=2^k$ data bits and $q_g$ the fraction with nonzero coefficient at gate $g$, is
  $$\sum_g q_g^{b-1}=\Omega\left(\frac{N^{3/2}}{(k+b)^2}\right),\qquad 2\le b\le \sqrt N.$$
  A stronger version tests cancellation on disjoint signed pairs too. In any polynomial-size exact circuit, $\Omega(N^{3/2}/\log^4 N)$ gates must simultaneously use all but $O(N/\log N)$ data bits and have no absolute coefficient repeated more than $O(N/\sqrt{\log N})$ times on them. These are conclusions about unrestricted circuits. Uniformly imposing a repeated magnitude on a positive fraction of coordinates at every gate gives an exponential bound in that restricted class.
* **Inner product modulo two.** If every bottom gate has some absolute coefficient repeated on at least $m$ of its $2n$ inputs, then $s\ge\exp(m(m-2)/(32n))$. This is superpolynomial for $m=\omega(\sqrt{n\log n})$, even with all remaining bottom weights and the entire top unrestricted. A more general inequality below counts pairs of coefficients that agree in magnitude.
* **Barrier.** A single bank of $O(n^{3/2})$ integer threshold gates on $n$ bits simultaneously spans all labelings on every subcube of at most $n$ points, even after deletion of $n$ gates. This extends to families of parity projections. Thus any argument that releases the common top coefficients and tests each such restricted span separately has an exponent ceiling of $3/2$. For the deletion guarantee the order is tight.

**Open here.** No $n^{3/2+\delta}$ unrestricted gate bound, for any fixed $\delta>0$, follows. Neither does a superpolynomial general lower bound. The results on wires, on the necessary distribution of bottom coefficients, and on the limits of the method are separate.

### Conventions

Inputs and bottom outputs are bits. The final sign is in $\{-1,1\}$. Write the real score as
$$G(x)=a_0+\ell(x)+\sum_{g=1}^s a_g[\,w_g\cdot x\ge\theta_g\,],$$
where $\ell$ allows direct input wires. Coefficients are arbitrary real numbers of either sign. On a finite input space one can perturb the top bias to make every decision strict, respecting a fixed convention for zero. Merge repeated wires algebraically, drop unused gates and combine identical bottom functions when counting distinct gates. Each nonzero coefficient on a different variable costs at least one input wire. A lower bound on these wires also applies if output wires are included.

$\log$ denotes base two and $\ln$ the natural logarithm. The lower bounds are asymptotic for large $k$. Padding gives every sufficiently large input length by using the largest fitting member and ignoring the remaining bits. Success on average is preserved for some fixing of those bits. Consecutive lengths have bounded ratio. One can use the same proofs for advantages at least a constant times $n^{-1/6}$.

### Baselines checked

* [Kane–Williams, Theorems 1.1 and 1.3](https://arxiv.org/pdf/1511.07860) give the Andreev scales $\epsilon^3 n^{3/2}/\log^3 n$ gates and $\epsilon^3 n^{5/2}/\log^{7/2} n$ wires in their advantage range. The depth-three result uses a majority output and a different function. [TR26-330](https://eccc.weizmann.ac.il/report/2026/330/) gives the improved $\epsilon^2 n^{3/2}/\log^2 n$ gate scale, the exact $n^{5/2}/\log^{5/2} n$ wire scale, and a near-quadratic result for blockwise sign-coherent gates. The [independent formal statement](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Boolean/WeightedThreshold/AndreevLowerBound.html) also records the $\epsilon^2$ wire version. We use the public statement of TR26-330, whose PDF endpoint was inaccessible, and prove the needed counting and restriction facts below.
* [Chen–Tell, STOC 2019](https://eccc.weizmann.ac.il/report/2018/199/) concerns bootstrapping threshold-circuit results across depths. [Tamaki](https://eccc.weizmann.ac.il/report/2016/100/), [Chen–Tal–Wang](https://eccc.weizmann.ac.il/report/2026/039/) and [Nag, revision 1](https://eccc.weizmann.ac.il/report/2026/167/) use much larger uniform time classes with NP queries. The last two report $n^{5/2-\delta}$ gates and near-cubic wires respectively for languages in $\mathrm E^{\mathrm{NP}}$. A gate count and a wire count are different resources.
* The two proposed weaker targets already have exponential lower bounds. See [Hajnal–Maass–Pudlák–Szegedy–Turán](https://www.sciencedirect.com/science/article/pii/002200009390001D), [Forster](https://www.sciencedirect.com/science/article/pii/S0022000002000193), [Razborov–Sherstov](https://people.cs.uchicago.edu/~razborov/files/sign.pdf) and the [historical comparison on changing the bottom weights](https://eccc.weizmann.ac.il/report/2017/083/). In particular $\mathrm{THR}\circ\mathrm{MAJ}$ admits the ordinary rank accounting below, and $\mathrm{MAJ}\circ\mathrm{THR}$ admits the correlation argument below. Majority size here charges multiplicities, or equivalently allows polynomial total integer weight at polynomial size.
* [Tomar v5](https://arxiv.org/pdf/2612.00720v5), Theorem M and Section 7, treats modular tops under explicit bottom hypotheses. The arbitrary-weight exact-output and prime-modular results of Section 6 invoke Hypothesis F. Remark 6.9 explicitly identifies the missing threshold-output case. A sign constraint on $G$ need not give an exact identity or a useful congruence. No tensor hypothesis enters below.

Local starting points were [HISTORY](../../../../HISTORY.md), [Track 4](../../../RhoFloor/Frontier/Track4.lean) (oblivious directions, fixed rounding and the triangular example), [Track 7](../../../RhoFloor/Frontier/Track7.lean) (incidence and multiplicity), [Track 9](../../../RhoFloor/Frontier/Track9.lean) (adaptive directions) and [Track 119](../../../RhoFloor/Frontier/Track119Margins.lean) (joint counts given marginals). The transferable lessons are to retain one index per gate, keep the signed score until summing and specify what can depend on a restriction. None is used as a circuit lemma.

## Loop 1 · Sign rank, approximation and intersection

**Attempt.** Split the inputs between Alice and Bob. A bottom gate is a sorted comparison $[u_i\ge v_j]$. Its sign version has sign rank at most two, by using the real differences with a strict shift. Could one add these dimensions?

**Counterexample.** For $m\ge2$ the $m$ by $m$ matrix of bits $[i\ge j]$ has determinant one. Its sign version has determinant of magnitude $2^{m-1}$ by successive row differences and exact sign rank two, witnessed by $2i-2j+1$ and two nonproportional sign rows. Comparing two binary integers realizes this with $m=2^d$ on $2d$ inputs. A sign witness can have wildly varying magnitudes. Substituting that witness before summing need not preserve a decision. For example, on the sign pattern $(1,-1)$ the score $h_1+h_2-1/2$ is negative. Replacing the first sign by the sign-compatible value two makes it positive.

**Repair and limit.** If the Alice-side linear form has $r_g$ different values, its bit matrix has at most $r_g$ different rows and rank at most $r_g$. Direct wires and bias contribute at most two in total. Hence
$$\mathrm{signrank}(F)\le 2+\sum_g r_g.$$
For integer Alice weights of absolute sum $W_g$, $r_g\le W_g+1$. This supports the classical bounded-bottom argument with arbitrary real top weights. Unrestricted $r_g$ can be exponential.

[Bindua–Hatami–Karimi–Robere v2](https://arxiv.org/pdf/2605.01038), Definition 1.1 and Theorems 1.3 and 1.6, require one embedding of the columns and permit a separate row normal for each row and each distribution on the columns. They prove a rectangle theorem and, at fixed error in $(0,1/2)$, bounds from $\Omega_\epsilon(d)$ to $d^{O_\epsilon(\sqrt d)}$ for the order-$2^d$ Hadamard matrix. The approximation is on labels. If actual *bits* were simultaneously recovered except on a set of small probability, the exact top could be retained there. Separate small-dimensional sign witnesses supply no common bit-valued matrix of small ordinary rank. A union bound over $s$ erroneous gates would also cost the sum of their errors.

[Bun–Juvekar](https://arxiv.org/pdf/2610.37634) exhibit a matrix of sign rank $\Theta(d)$ with disjoint-copy conjunction of sign rank $2^{\Theta(d)}$. So even a polynomial-in-rank rule for that top operation on general sign matrices fails. Their integer-vector inner-product tests use both players' inputs multiplicatively. No identification with a single additive bottom threshold is justified.

**Small check.** The order-four Walsh matrix has sign rank three. Multiply coordinatewise by $(1,1,1,-1)$ on each row, and weight each entry of the original row by the number of opposite signs in that multiplied row. Both signs occur, and the resulting rows annihilate $(1,1,1,-1)$. Rank two would let us normalize columns against the all-positive first row, placing them on a line. Every other row would be a prefix or suffix cut, impossible for three different balanced bipartitions. Yet in the natural column order each row is covered by a mixture of three affine cuts with at most one error per column among the three. The probe enumerates the cuts. For any column distribution one such cut has error at most $1/3$.

## Loop 2 · A multipartite test of the top margin

**Attempt.** For $t\ge 2$ parties each holding $d$ bits, use
$$F=(-1)^{\sum_i x_{1i}\cdots x_{ti}}.$$
Put $L=2^d$, $M=2^{(t-1)d}$, $r=(2^{t-1}-1)^d$. For the flattening with party one against the rest, columns are Walsh characters indexed by the coordinatewise AND of the other inputs. Each occurs at most $r$ times. Distinct characters are orthogonal by pairing inputs that differ in a coordinate where their indices differ. Thus the operator norm is at most $\sqrt{Lr}$, by Cauchy–Schwarz within each group of copies.

For any bottom gate, sort the columns by their contribution. Each row accepts a suffix. Decompose it from the right using the binary expansion of its length in decreasing powers of two. At a fixed length the aligned intervals are disjoint or identical, and each row uses at most one. Group identical intervals into rectangles $I_j\times J_j$. At that length the sum of absolute rectangle sums is at most
$$\sqrt{Lr}\sum_j\sqrt{|I_j||J_j|}\le\sqrt{Lr}\sqrt{LM}.$$
Dividing by $LM$ and summing levels bounds $|\mathbb E F h|$ by
$$\eta=(1+\log M)\sqrt{r/M}=(1+(t-1)d)(1-2^{1-t})^{d/2}.$$
A constant and each direct bit are also thresholds. This is a flattening argument for the multipartite function, with no communication assumption on a number-on-forehead protocol.

**Valid conclusion.** Write $W$ for the absolute sum of *all* top coefficients, including bias and direct wires, and $\gamma=\min_x F(x)G(x)/W$ for a correct strict score. Then $\gamma\le\mathbb E FG/W\le\eta$. For majority of $s$ bits the score $2\sum h_i-2\lceil s/2\rceil+1$ has gap at least one and $W\le 4s+1$, proving an exponential bound for fixed $t$. With large unrestricted coefficients this is a margin bound only.

**Adversarial check.** $[2x+y\ge2]-[2x-y\ge2]-\delta$ realizes AND for $0<\delta<1$ with normalized gap at most $\delta/(2+\delta)$. Even optimizing the top need not rescue a given bank. For strict greater-than on two $m$-bit integers using the coordinate bank, let $c_i$ be the difference of the two weights in position $i$, least significant first. Compare a positive instance with bit $i$ in the first integer and all lower bits in the second to its swap. If the unnormalized gap is $g$, then $c_i\ge2g+\sum_{j<i}c_j$, so $W\ge2g(2^m-1)$. The [Håstad weight lower bound](https://epubs.siam.org/doi/abs/10.1137/S0895480192235878) gives examples on the full bit cube with optimal normalized margin $2^{-\Omega(m\log m)}$ along powers of two. Indeed scale a unit-mass score by $(m+1)/\gamma$ and round each coefficient to the nearest integer. Total error is at most $(m+1)/2$, so the signs survive, giving integer weights $O(m/\gamma)$. These are fixed-bank examples. An alternative bottom bank might compute the function much more cheaply.

**Repair.** The remaining arguments use exact cuts or sums of strictly same-sign scores. No lower bound on $\gamma$ is needed.


## Loop 3 · What a single restriction costs

**Attempt.** Keep one uniformly chosen coordinate in each of $k$ blocks of $m=\lfloor 2^k/k\rfloor$ address bits, independently. Write $N=2^k$, $a=km$, so $a\asymp N$. Fix all other address bits independently and uniformly. Andreev's function on the $N$ table bits $T$ and these $a$ address bits reads $T$ at the vector of block parities. Conditional on the restriction, the $N$ outputs on the live cube are a fixed permutation of the table. A uniform independent table therefore gives independent uniform labels. A fresh uniform assignment on the live cube restores the original uniform distribution.

Two elementary tools will be used twice.

**Path bound.** In a threshold on $a$ data bits order the nonzero data coefficients by decreasing absolute value with fixed tie breaking. Some set $L$ of at most $u$ of the bits is live. The other data bits are independent fair bits, and the bias can depend on external inputs and $L$ but is fixed before the frozen bits are drawn. If the gate is nonconstant even on a subset of the live cube, the path from the minimum to the maximum of the form on the *whole* live cube crosses the threshold. Take the path flipping live coordinates once in a fixed order, orienting each step to increase the form. For a step of rank $i$, crossing confines the frozen sum to a half-open interval of length $|w_i|$. At least $(i-u)_+$ frozen weights have magnitude at least this large.

After fixing all other frozen bits and complementing negative coordinates, the subsets hitting that interval form an antichain on $h=(i-u)_+$ positions. Each size-$j$ set is a prefix set of a random permutation with probability $1/\binom hj$. At most one such prefix occurs, so the antichain has size at most $\binom h{\lfloor h/2\rfloor}$. Its probability is at most $2/\sqrt{h+1}$. For $h=2p$ this follows by bounding $\prod_{j=1}^p(1-1/(2j))\le \exp(-\sum_{j=1}^p1/(2j))\le1/\sqrt{p+1}$, and the odd case has no larger central probability than the preceding even case. Thus for an event $E$ determined before freezing,
$$
 \Pr(E,\ g\text{ nonconstant})\le
 \sum_{i=1}^{f_g}\Pr(E,\ i\text{ live})\min\{1,2/\sqrt{(i-u)_++1}\},
 \tag{1}
$$
where $f_g$ counts nonzero data coefficients. The sum of the last factors is at most $u+4\sqrt a$. Here $u=k$, each inclusion probability is $k/a$, and a gate survives with probability $O(k/\sqrt a)$ uniformly in the table. This argument permits arbitrary mixed signs and large weight gaps.

**Counting bound.** A fixed data-weight vector and varying bias induce at most $N+1$ cuts of the live cube, since the order of its $N$ values is fixed. This is the fixed-weight saving used in the [2026 Andreev comparison](https://eccc.weizmann.ac.il/report/2026/330/). If $h$ indexed gates are charged and at most $j$ survive, at most $(1+h(N+1))^j$ ordered descriptions suffice, using a blank symbol and padding. Constants may be absorbed into the top bias. The weights at the top stay fixed. If an arbitrary element of a fixed $D$-dimensional vector space of scores, containing constants, can also be added, each description gives at most $(N+1)^D$ strict sign patterns. Indeed the $N$ output coordinates cut parameter space by affine hyperplanes. Adding the last hyperplane splits at most the number of regions of the previous arrangement on that hyperplane. Induction with the zero-dimensional and empty cases gives $\sum_{i=0}^D\binom Ni\le(N+1)^D$. Constant coordinates or repeated hyperplanes only reduce that count.

**Failure of a direct wire charge.** A majority on a single block is nonconstant with probability of order $1/\sqrt m$, too large for a universal bound $O(mk/a^{3/2})$. To see the lower estimate, the frozen binomial has variance $(m-1)/4$ and at least $3/4$ of its mass within $\sqrt m$ of its mean by the second-moment inequality. Its central atom is maximal and therefore $\Omega(1/\sqrt m)$. A suitable integer threshold crosses at that atom. The gate contributes just a literal in this example. Ignoring literals alone still leaves gates meeting a few live variables.

## Loop 4 · Charge the whole low-degree space once

**Theorem A.** Call gates with more than $\delta a$ address inputs large, where $\delta=2^{-48}$. Suppose there are $h$ large threshold gates and at most $N^3$ other gates. The other gates can compute arbitrary Boolean functions of their own address inputs and the entire table. If the circuit has agreement $1/2+\epsilon$ with Andreev under uniform inputs and $\epsilon\ge cN^{-1/6}$ for any fixed $c>0$, then
$$
 h=\Omega(\epsilon^2 N^{3/2}/k^2).
 \tag{2}
$$

**Proof.** We may suppose $h\le N^2$. For a small gate with $f$ address inputs let $X$ count its live inputs. This is a sum of independent indicators of mean $\mu=kf/a$. With $r=\lceil k/8\rceil$,
$$
 \Pr(X\ge r)\le \mathbb E\binom Xr
 \le \frac{\mu^r}{r!}\le (8e\delta)^r\le N^{-5}.
$$
The middle inequality follows by expanding $\mu^r$ and keeping the distinct tuples. The factorial estimate follows by integrating $\ln x$ from $1$ to $r$. Hence except on a set of selections of probability at most $N^{-2}$, *all* small gates depend on fewer than $r$ live bits, for every table and freezing. Their entire weighted sum, direct terms and bias lie in the same degree-$<r$ multilinear space for large $k$. Indeed each Boolean point indicator is a product of the appropriate literals. The coefficients can vary with the table with no restriction. The dimension satisfies
$$
 D=\sum_{i<r}\binom ki\le (8/7)^k\,7^{k/8}\le N^{3/5},
$$
by evaluating the binomial expansion at $1/7$ and using $8^{40}<2^{24}7^{35}$. Thus cancellation among arbitrarily weighted small gates incurs just one dimension charge.

Fix a good choice and freezing $\rho$. Let $K=K(T,\rho)$ count nonconstant large gates, and let $Z$ be the excess of the restricted agreement over $1/2$. For a fixed prediction vector $v$ the excess $Z_v$ against the random table satisfies
$$\mathbb E_T e^{\lambda Z_v}=(\cosh(\lambda/(2N)))^N\le e^{\lambda^2/(8N)}.$$
The inequality follows from the power series since $(2j)!\ge 2^j j!$. For $j=0,\dots,h$ set
$$B_j=\ln(h+1)+D\ln(N+1)+j\ln(1+h(N+1)).$$
By the counting bound, summing the last exponential estimate over all prediction vectors at each $j$ gives
$$\mathbb E_T \exp(\lambda Z-B_K)\le \exp(\lambda^2/(8N)).$$
Indeed the selected vector is included in the sum for its realized $K$, and the count at that $j$ times $e^{-B_j}$ is at most $1/(h+1)$. There is no conditioning of a uniform table on a favorable survival count.

Average this inequality over good $\rho$ and use convexity of the exponential. For each $\lambda>0$ the resulting conditional mean of $Z$ is at most $\mathbb E[B_K\mid\mathrm{good}]/\lambda+\lambda/(8N)$. By (1), $\mathbb E[K\mid\mathrm{good}]\le O(hk/\sqrt a)/(1-N^{-2})$. Optimizing $\lambda$ and adding the bad-selection probability gives
$$
 \epsilon\le N^{-2}+O\left(\sqrt{\frac{k(1+D)}{N}+
                                      \frac{hk^2}{N^{3/2}}}\right).
$$
The first term under the root is $O(kN^{-2/5})=o(N^{-1/3})$. This proves (2). $\square$

**Wire consequence.** If the original circuit has more than $N^3$ small gates with nonempty inputs, the wire bound already holds. Remove constants first. Otherwise (2) charges more than $\delta a$ address wires per large gate. This gives the claimed $\Omega(\epsilon^2 n^{5/2}/\log^2 n)$ bound for $n=N+a$. The improvement comes from discarding the entire low-degree contribution in the count at small cost. No gate is individually approximated, and the literal example causes no loss. The small numerical cutoff is for convenience, with no finite-size efficiency claim.

## Loop 5 · Require many coefficients to survive cancellation together

**Attack.** The cutoff in Theorem A is small and treats every weight pattern above it identically. A parity multiplier makes every gate pass a list of exact equality tests before it can contribute anything. We need the tests and nonconstancy to hold for the same gate.

For the masked lookup take $N=2^k$. Define a total Boolean function on a table $T\in\{-1,1\}^N$, data $x\in\{0,1\}^N$, a list $A$ of $k$ distinct data indices encoded with $k$ bits each, and a mask $R\in\{0,1\}^N$. Its sign is
$$F(T,x,A,R)=T[x_A]\,(-1)^{R\cdot x}.$$
Use output $+1$ for a repeated index. Table signs are encoded by bits. The $3N+k^2$ input bits suffice and the function is computable in polynomial time. The circuit must work with fixed weights for all input masks.

Choose $b$ disjoint probes of prescribed types, where $2\le b$ and $u=k+\sum_{j=1}^b d_j\le N/2$. A singleton has $d_j=1$ and sets $x_i=y_j$. A pair has $d_j=2$ and sets $(x_i,x_l)=(y_j,y_j\oplus o_j)$ with an independent fair orientation $o_j$. Sample all these slots and the $k$ ordered address slots uniformly without replacement from the $N$ coordinates. Use $R$ marking the first index of every probe only. The $k$ address variables $z$ and $b$ probe variables $y$ are free. All remaining data are independent fair frozen bits. On this section the target equals $T[z](-1)^{\sum_j y_j}$.

For gate $g$ let $E_g$ mean that every effective probe coefficient is nonzero. The tests are $w_i\ne0$ and $w_i+(-1)^{o_j}w_l\ne0$ respectively, with $w$ its data vector. Put
$$p_g=\max_{1\le j\le b}\Pr(\text{all tests except }j\text{ pass}),\qquad P=\sum_g p_g.$$

**Theorem B.** Every exact circuit obeys
$$
 P=\Omega\left(\frac{N}{(k+b)\min\{1,(k+b)/\sqrt N\}}\right).
 \tag{3}
$$
The implicit constant is absolute. The statement holds for every prescribed list of types and the same original circuit. No upper bound on its size is assumed.

**Proof.** For fixed probes, address list and freezing, project the *score* by the integer sum
$$D(z)=\sum_{y\in\{0,1\}^b}(-1)^{\sum y_j}G(T,x(z,y),A,R).$$
All summands after the multiplication have strict sign $T[z]$. This eliminates the bias and direct wires because $b\ge2$. Failure of even one test makes that gate independent of the corresponding $y_j$, hence its contribution vanishes in pairs. Constant gates vanish too. Write $J$ for the number passing all tests and $K$ for the number passing and nonconstant on the section. $J$ is independent of $T$.

We claim $\mathbb E K\le C\min(1,u/\sqrt N)P$ when the table is also uniform. For each coordinate $i$, charge its occupancy by a probe slot to the event that every *other* probe passes. Expose the other probes first. The designated slot is uniform on at least $N-u$ remaining positions. For an address slot one may expose all probes first. Thus
$$
 \Pr(E_g,\ i\text{ among the }u\text{ slots})\le u p_g/(N-u).
$$
This avoids conditioning on a rare favorable cancellation pattern. Apply (1) with $a=N$ on the whole cube of those $u$ positions. The actual section with tied pairs is a subset. The parameters $A,R$ may affect the bias, but are determined before freezing, and $T$ is independent of the frozen bits. For $u\le\sqrt N$ the claim follows since the sum in (1) is at most $u+4\sqrt N$. For larger $u$ use $\Pr(E_g)\le p_g$.

If $P>N^2$ there is nothing to prove. Otherwise $\mathbb E J\le P$. Choose a single section with $J\le4N^2$ and $\mathbb E_T K\le4C\min(1,u/\sqrt N)P$, using the two mean bounds and Markov's inequality. At least half the tables have $K\le j=\lfloor8C\min(1,u/\sqrt N)P\rfloor$ on it, including the zero-mean case. Given an eligible gate, varying the table changes only a scalar shift on the $2^{k+b}$ points. Thus at most $2^{k+b}+1$ bit patterns and at most that many projected vectors occur. Top coefficients are fixed. The resulting sign vectors include at least $2^{N-1}$ distinct tables, forcing
$$
 2^{N-1}\le(1+4N^2(2^{k+b}+1))^j.
$$
Taking logarithms gives (3), since $k+b\le u\le 2(k+b)$. $\square$


### Consequences and adversarial checks

1. For singletons only, with $f_g$ nonzero data weights, $p_g=\binom{f_g}{b-1}/\binom{N}{b-1}\le(f_g/N)^{b-1}$. This gives the stated moment bound and, for $b=2$, a second $N^{5/2}/k^2$ wire lower bound on this function. More generally any fixed positive missing fraction costs exponentially many gates if it applies to all gates, by taking $b=\lfloor N/4\rfloor$.
2. Suppose a gate has an absolute data weight of multiplicity at least $\tau N$, possibly zero. For a list of pairs only, if $2b\le\tau N/2$ and $\tau N\ge4$, then even after exposing the preceding pairs at least $\tau N/2$ members of this class remain. The next ordered pair falls inside it with probability at least $\tau^2/8$. At least one orientation cancels, even for mixed signs. Exposing all but any one test gives $p_g\le(1-\tau^2/16)^{b-1}$. With a common fixed $\tau>0$ take $b=\lfloor\tau N/8\rfloor$. Equation (3) forces $2^{\Omega_\tau(N)}$ gates. The repeated value and its locations can differ by gate. There is no bound on the other coefficients.
3. For a circuit of at most $N^C$ gates choose $b=2\lceil k^2/2\rceil$ probes, half of each type. If $f_g/N<1-L/k$, retaining just the singletons bounds $p_g$ by $(1-L/k)^{b/2-1}$. If some absolute magnitude repeats at least $LN/\sqrt k$ times, retaining just the pairs bounds $p_g$ by $(1-L^2/(16k))^{b/2-1}$ for large $k$. Each retained sublist is still uniform without replacement. Choose the constant $L=L(C)$ so both expressions are at most $N^{-C-2}$. Even their total contribution over all exceptional gates is negligible. Equation (3) and $p_g\le1$ require $\Omega(N^{3/2}/k^4)$ gates satisfying *both* conclusions. Using just $b=\Theta(k)$ instead, any fixed desired missing fraction and multiplicity fraction can be excluded on $\Omega(N^{3/2}/k^2)$ gates, by choosing a sufficiently large constant in $b$ depending on the fractions and $C$.
4. **Limitation.** These are necessary properties of a given realization. Generic tiny perturbations after making a bottom gate strict can destroy every equality among magnitudes, and even turn zero coefficients into nonzero ones at extra wire cost. One can apply the bounds after choosing convenient equivalent realizations separately at each gate. No conclusion about bit complexity or about the general gate exponent follows solely from these tests. In particular, nonzero effective coefficients are necessary and far from sufficient for a nonzero projected score.

### A matching bound on inner product itself

**Theorem B′.** For a depth-two threshold circuit computing $(-1)^{\sum_{i=1}^n x_i y_i}$ exactly, $n\ge4$, let $Q_g$ count unordered pairs of equal absolute input coefficients at gate $g$, counted within the $x$ side and within the $y$ side and then added. Missing inputs have coefficient zero. Then
$$
 1\le\sum_{g=1}^s \exp(-Q_g/(8n)).
 \tag{4}
$$
In particular, suppose each bottom gate has some magnitude on at least $m$ of the $2n$ positions, with $m\ge2$. If $a$ of the chosen $m$ positions are on the first side then $Q_g\ge\binom a2+\binom{m-a}2\ge m(m-2)/4$. Thus $s\ge \exp(m(m-2)/(32n))$. One can also read (4) as a necessary collision bound on at least one gate of an unrestricted circuit. Equal values, signs and positions need not be shared between gates.

**Proof.** Take a uniform perfect matching of the $n$ coordinate indices, adding one dummy index if necessary. For each real pair $i<j$ independently choose a fair side and a fair bit $o$. On the chosen side put $(z,z\oplus o)$ in positions $i,j$, with a fresh variable for that pair. On the opposite side put $(1,0)$. A coordinate matched to the dummy is set to zero on both sides. The target is parity on $\lfloor n/2\rfloor$ independent variables. A gate is killed if, in any pair, its effective coefficient $w_i+(-1)^o w_j$ on the chosen side is zero. If every gate is killed, the signed parity sum of the score vanishes, since each summand misses a variable and there are at least two variables. Yet every term of this sum is strictly positive. So at least one gate survives every such restriction.

Fix one gate. On the index set make a multigraph with an edge for each equal-magnitude pair per side, of multiplicity at most two in total. Initially it has $Q_g$ edges. To analyze a uniform matching, expose the partner of a maximum-degree vertex among the remaining vertices, using fixed tie breaking. The partner is uniform on the other vertices and the residual matching is uniform. This exposure order may depend on the gate because we are bounding its marginal probability under the same uniform law. If the maximum degree is $\Delta$, the probability of being killed in this step is at least $\Delta/(4n)$. Each incident edge gives the requisite partner with probability at least $1/n$, the requisite side with probability $1/2$, and cancellation on at least one of the two orientations. Different sides for a double edge give disjoint events.

Induct on the number of remaining vertices. With $Q$ edges the chance to survive all remaining steps is at most $e^{-Q/(8n)}$, trivially true for $Q=0$. Removing the chosen vertex and its partner deletes at most $2\Delta$ edges. By induction the probability is at most
$$
 (1-\Delta/(4n))\,\exp(-(Q-2\Delta)/(8n))\le \exp(-Q/(8n)).
$$
Summing the survival probabilities proves (4). $\square$

For example $m=\lceil n^{2/3}\rceil$ gives $\exp(\Omega(n^{1/3}))$ gates with no restrictions on the other $2n-m$ positions. The interval $m=o(n)$ allows nearly all coefficients to be distinct. This bound uses exact equalities in some realization of each gate. For a gate one can take the realization maximizing $Q_g$ independently of every other gate, since the circuit uses only its output bit. Conversely, arbitrary real vectors can have $Q_g=0$. In that case (4) alone charges one gate. This is the precise remaining restriction.

## Loop 6 · A simultaneous obstruction to separate span tests

**Attempt.** After restriction or projection, could one produce a linear functional annihilating all surviving bottom columns and thereby rule out a required labeling, even allowing the top weights to be chosen afresh for each test?

[Becchetti–Russo–Skorupinski, Theorem 3.1](https://arxiv.org/pdf/2609.39855) already gives a real full-rank result for Gaussian features with width of order $\theta^{-1}\max(m,\log(1/\delta))$ at angular separation $\theta$ on $m$ points. In particular the ordinary real-rank subcube phenomenon also follows by augmenting sign inputs by a common coordinate of length $\sqrt n$ to avoid antipodes, and taking a union bound. Here is a discrete argument giving binary rank, deletion resistance, and sums over potentially much larger fibers.

**Theorem C.** On $\{0,1\}^n$ for $n\ge1$ specify in advance a finite family $\mathcal F$ of tests. Each test has at most $m$ integer-valued row vectors on that cube that are independent modulo two. Think of a row as a linear functional applied to the truth table of a gate. Put $M$ equal to an integer upper bound, at least one, on the support size modulo two of any row combination within any one test. For any integer $d\ge0$ there is a single list of
$$
 O\left(\sqrt n\left(m+\ln(1+|\mathcal F|)+d+1\right)\right)
$$
integer threshold gates with the following property. Apply any test to the columns of gate outputs, then delete any $d$ columns. The resulting matrix still has full row rank modulo two, hence over the reals. Individual input weights have magnitude at most $8M$ and biases at most $32M\lceil\sqrt n\rceil$.

**Isolation lemma.** Let $D=8M$, $H=4D\lceil\sqrt n\rceil$. Choose each input weight independently and uniformly from the integers in $[-D,D]$, and the threshold uniformly from the integers in $[-H,H]$. For any fixed nonempty set $S$ of $r\le M$ cube points,
$$
 \Pr\left(\sum_{x\in S}[w\cdot x\ge\theta]\text{ odd}\right)\ \ge\ 1/(544\sqrt n).
 \tag{5}
$$

For each point put $v_x=w\cdot x$ and $l=\lfloor D/(4r)\rfloor\ge D/(8r)$. Call $x$ isolated when $|v_x|\le H/2$ and $|v_x-v_{x'}|\ge2l$ for every other point. The variance of $v_x$ is at most $nD^2$, so the first condition fails with probability at most $1/4$. For another point, condition on all coordinates except one where they differ. The difference changes by a unit step, so the probability of distance less than $2l$ is at most $(4l-1)/(2D+1)\le 1/(2r)$. The union bound gives isolation probability at least $1/4$ for each point.

On either side of an isolated jump take the two consecutive threshold intervals $[v_x-l+1,v_x]$ and $[v_x+1,v_x+l]$. The parity is constant within each and opposite across them. These pairs of intervals are disjoint for different isolated points and lie within the threshold range. Thus the expected number of odd thresholds is at least $rl/4\ge D/32$. Since $2H+1\le 17D\sqrt n$, division gives (5).

**Proof of Theorem C.** Each nonzero binary combination of test rows yields the indicator of a nonempty set $S$ modulo two. A fresh column has odd sum there with probability at least $p=1/(544\sqrt n)$. With $s$ independent columns let $X$ count odd sums. By independence,
$$\Pr(X\le d)\le e^d\mathbb E e^{-X}\le\exp(d-(1-e^{-1})ps).$$
There are at most $|\mathcal F|2^m$ such events. Taking $s$ large enough as stated makes their union probability less than one. In a successful list every nontrivial binary row sum has at least $d+1$ nonzero entries. Deletions leave independence. A full-size minor with odd determinant is nonzero over the reals. Thus for each test and deletion, any desired real score vector, including any vector of signs, can be fitted by real top coefficients on the remaining columns. $\square$

**Applications.**

* All coordinate subcubes with at most $n$ points give at most $3^n$ tests with point rows. Take $m=M=d=n$. The list has $O(n^{3/2})$ gates and $O(n^{5/2})$ input wires.
* A parity projection on $b$ extra bits replaces each point row by a signed sum over its fiber. For disjoint nonempty fibers the rows are still independent modulo two, since both signs reduce to one. Take $M\le m2^b$. The number of ordinary restrictions with extra singleton masks is at most $4^n$ when live coordinates are put in canonical order. For the ordered tests in Loop 5 with $k=O(\log n)$ and $b=O(n/\log n)$ there are at most $2^{O(n)}$ choices, by recording $O(k+b)$ indices and orientations and the frozen bits. For $m\le n$ and $d=n$ the same gate count works, including on the full input if the external table, mask and index bits are fixed in each test. With $b=O(\log n)$ even the integer weights are polynomially bounded. This is interpolation of the projected vectors only.
* For literal substitutions of the original bits by constants or signed live literals on $k$ variables, keep injective maps so that point rows are distinct. There are at most $(2k+2)^n$ maps. With $2^k\le n$ the upper bound becomes $O(n^{3/2}\log(k+1))$ for $k\ge1$.

**Sharpness under deletions.** Even on the two-point subcubes, resistance to $d$ deletions requires every edge to be cut by at least $d+1$ columns. A threshold cuts at most a $1/\sqrt n$ fraction of edges. To prove it, complement coordinates to make the gate monotone and give it sign output $h$ on independent uniform signs $X_i$. The probability of changing on coordinate $i$ equals $\mathbb E X_i h$ by conditioning on the remaining signs. Summing and using Cauchy–Schwarz gives at most $\|\sum_iX_i\|_2=\sqrt n$. Double-counting edges gives $s\ge(d+1)\sqrt n$, matching the order at $d=n$. We do not claim this matching lower bound for zero deletions.

**Where the quantifiers diverge.** The bank gives $\exists H\,\forall\rho\,\forall v\,\exists a_{\rho,v}$ with the projected score exactly $v$. A circuit for a fixed function needs $\exists H\,\exists a\,\forall\rho$ with the required signs, including on the original unprojected points. For example, on two rows a single column $(1,1)$ realizes either nonzero sign locally on each singleton but cannot give opposite signs jointly, even with a common bias. A method forcing a larger exponent must keep more information than feasibility of separate span tests of the sizes above. Theorem C does not give a small circuit for the hard function.

## Reproduction and scope of the finite checks

Run [the probe](probe_seam40k.py) from this directory.

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B probe_seam40k.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B -O probe_seam40k.py)
```

The script uses integers, rational elimination and explicit exception checks. It verifies the comparison and Walsh witnesses, cut mixtures, tiny gaps and dyadic sums, small-block paths and polynomial spans, disjoint-mask cancellation and recovery by an explicit threshold circuit. It checks the inner-product target on all matching sections for four and five positions and enumerates all $3^8$ ternary bottom vectors at four positions. For this last finite case it checks the stronger rational bound $1-Q_g/(8n)$ on survival directly.

For the isolation calculation on the two-dimensional cube it enumerates all $65^2$ weight vectors and counts integer thresholds by intervals. The smallest probability among all 15 nonzero binary functionals is $352/11115$. A separate fixed bank of 512 integer gates on six bits has minimum binary distance 44 over all 780 tested four-row matrices. These consist of all choices of two address positions with the other four fixed, two of the four used as singleton masks, or all four paired with all orientations. Thus any 43 columns can be erased in that finite experiment. The experiment tests the mechanism. The asymptotic statements rely on the proofs above.
