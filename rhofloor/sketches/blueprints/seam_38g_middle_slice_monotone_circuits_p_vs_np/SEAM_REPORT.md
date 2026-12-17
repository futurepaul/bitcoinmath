# Seam 38G · How much Hamming weight does monotone hardness need?

Stage 1, base `8e930a5776e0155a9e57bab58bb0bee205bf45de`. The [probe](probe_seam38g.py) tests finite instances. The asymptotic arguments below are mathematical proofs, with imported results identified by author and theorem. No priority claim.

**Verdict.** The unrestricted single-layer problem stays open. The strongest positive result here for monotone Boolean DAGs is an explicit **P** family needing $2^{\Omega(\sqrt w)}$ monotone size even to get just the two endpoint layers right. A matching obstruction for a specified short-DNF approximation method depends on $w$ even in high ambient dimension. On the **exact** layer we obtain an exponential tradeoff between size and the number of input labels shared across a cut in an accepting computation. It applies to every monotone DAG, but a small DAG can pay for it with repetition. We exhibit the evasion too.

Write $|x|$ for weight, $T_j=[|x|\ge j]$, and
\[
 W_{a,b}(g)=T_{b+1}\vee(T_a\wedge g),\qquad w=b-a.
\]
A width-$w$ function of this form is assumed monotone unless stated otherwise. It has $w+1$ free layers. The centered window starts at $a=\lfloor(n-w)/2\rfloor$. A single layer allows an arbitrary core $g$. Logs are binary. Boolean circuits have free constants, fan-out and wire reuse. Gate counts are binary AND/OR, with unary NOTs also counted when allowed. $B_2$ instead permits any binary truth table for one gate.

| Test | Quantitative result | Boundary |
|---|---|---|
| I · balanced sign rank and pseudo-negation | Full rank $2^{n/4}$ with at most $6C(n)+2n+2$ monotone gates for a sorter of $C(n)$ comparators | Even one negative literal has a unique global monotone extension on the whole layer |
| II · splicing accepting computations | Systematic $q$-ary code with $q^m$ words, length $L$, distance $>2L/3$. With overlap at most $d$, size at least $q^m/\sum_{i\le d}\binom Li q^i$ | Upper bound $q^{m-d}\operatorname{poly}(n)$ for the codes here. Fixed alphabet gives $2^{\Omega(n)}$ even for some linear $d$ |
| III · $D$ NOTs | Exact minimum residual width $\lfloor w/2^D\rfloor$ for injective preprocessing. One residual circuit suffices | Constant residual width is polynomial for P/poly cores. Injectivity is essential to this optimality statement |
| IV · trimming short DNFs | Under explicit local cylinder assumptions and the stated error budgets, width cutoff $t$ needs $w>t^2$ | Applies to the specified interface, including when the ambient active dimension greatly exceeds $t^2$ |
| V · genuine DAG hardness | One centered P family has size $>2^{2^{-47}\sqrt{w/2^D}}$ with at most $D$ NOTs, for sufficiently large $w/2^D$ and $n\ge8w$ | Uses Sheshadri's directed gap. The two-layer claim is for $D=0$ |
| VI · other exact models | Almost cubic formula lower bound, $\Omega(n^{3/2}/\log n)$ labeled branching-program edges or binary span rows, $\Omega(n^{3/2}/\log^{3/2}n)$ rational span rows | Public-coin monotone KW costs $O(w+\log n)$, unrestricted monotone real formulas cost at most $2n-1$ gates at $w=0$ |

For $w/\log^2 n\to\infty$ this gives superpolynomial monotone size. A sufficiently large **constant** times $\log^2 n$ already gives any prescribed fixed polynomial floor by changing the constant. These arguments leave open whether a growing width $w=O(\log^2 n)$ permits superpolynomial monotone size for a P family. No sharp threshold for general circuits is inferred from the DNF obstruction.

Two qualifications about the motivating implication are important.

* A superpolynomial monotone lower bound on an NP slice implies $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ and hence $\mathrm P\ne\mathrm{NP}$. A bound of $\omega(n\log n)$ alone transfers to an unrestricted bound of that order. It can still be polynomial.
* Simulation has a **multiplicative** constant on the original circuit as well as additive overhead. For an explicit P slice, superpolynomial monotone size is ruled out by simulation. The interesting unrestricted P target is superlinear size. The [repository formalization](../../../RhoFloor/MonotoneCircuitFloor.lean) uses a De Morgan circuit and a different polynomial threshold cost.

## I. Can rank survive a simultaneous inverter?

### The whole layer forces every punctured threshold

For $1\le a<n$, let a monotone function $h_i$ agree with $\neg x_i$ on **all** of layer $a$. Then
\[
                       h_i(x)=T_a(x_{-i})
\]
on the entire cube, even if allowed to read $x_i$. With $a$ other ones there is a true $a$-subset omitting $i$. With fewer, the input extends to an $a$-set containing $i$ and hence labeled false. This also proves that no monotone literal replacement is simultaneously exact on two distinct complete layers. Take comparable words that acquire $i$. A replacement tailored only to a particular core can have more freedom.

Here is an explicit shared implementation. Sort in decreasing order by a comparator network. At weight $a$ the complements of all sorted outputs are constants. At a comparator $u,v\mapsto H=u\vee v,L=u\wedge v$, propagate those complements backwards by
\[
 \bar u=\bar H\vee(v\wedge\bar L),\qquad
 \bar v=\bar H\vee(u\wedge\bar L).
\]
These are positive gates reading the saved forward wires. Induction backwards gives correct complements at the promised weight. The uniqueness proof then gives the full punctured thresholds. Both boundary guards already occur on the forward pass.

For a $B_2$ core of size $s$ with $p$ XOR/XNOR gates, propagate pairs of rails. A gate with one exceptional truth-table entry needs at most one AND and its dual OR. Parity needs at most two 2-term DNFs of three gates each. Projections, negated projections and constants cost nothing. Thus
\[
       M(W_{a,a}(g))\le 2s+4p+6C(n)+2.                         \tag{1}
\]
This is the Berkowitz/Wegener simulation with explicit accounting. Batcher suffices for $O(n\log^2 n)$, AKS for $O(n\log n)$. We do not improve the order of the latter overhead. The unique vector also computes $T_a$ and $T_{a+1}$ by one OR and one AND over the vector, respectively. This gives a simple obstruction to making the general vector much cheaper than majority.

### Counterexample to a balanced matrix invariant

Use $4m$ inputs in $2m$ ordered pairs. The core is the mod-two inner product of the first rails of the two halves. Restrict each pair to one-hot codewords. All $2^{2m}$ points have weight $2m$. The sign matrix is $H_{xy}=(-1)^{x\cdot y}$ with $HH^\top=2^m I$ by cancellation. All its positive-function inputs are minterms and all its negative-function inputs are maximal zeros of the slice. Its rank is $2^m$, while the compiler uses at most $6C(4m)+8m+2$ gates. This kills a polynomial upper bound on raw matrix rank in terms of DAG size. It says nothing against rank measures which also normalize by the ranks on legal output rectangles.

The same simulation localizes the issue for Razborov-style gate approximations. Suppose a gate-by-gate approximator includes the inputs and constants, loses at most $\epsilon_+$ on the positive distribution and gains at most $\epsilon_-$ on the negative distribution per gate. If every final approximant has directed advantage at most $\eta$, then on distributions correctly separated by (1),
\[
                 1-\eta\le (2s+4p+6C(n)+2)(\epsilon_++\epsilon_-).
\]
At the first local error charge the gate, once per input, and use monotonicity for the remaining induction. This bound requires the local promises for the intermediate approximants actually used. It applies equally if switching, sunflowers or a different compression lemma supplies the promises. It rules out good parameters for easy cores. It gives no independent upper bound for general hard NP cores.

## II. Charge repetitions in an accepting proof instead of counting minterms

### A single-layer code predicate

Let $\mathcal C\subseteq[q]^L$ be a systematic code of dimension $m$ in the sense that its first $m$ symbols run over all $q^m$ messages, once each. Require minimum Hamming distance $\Delta>2L/3$ and $L\ge4$. Encode each position by $q$ one-hot variables. Add $(q-2)L$ more variables. On exactly half of the $n=2(q-1)L$ variables set to one, accept precisely the encoded words with all additional variables one. Use the slice defaults elsewhere. This function is in P for the codes below. Fixing the extra variables to one leaves the slice at weight $L$ on the active labels. All arguments about overlap count only these active labels.

A proof of acceptance of an AND/OR circuit is a tree obtained by unfolding from the output, taking one true child at an OR and both children at an AND. Keep separate occurrences of shared gates. At a codeword the support of every accepting proof is exactly its one-hot set. Otherwise that proof would accept a proper subset. The same holds for a path in a monotone Boolean branching program, meaning a source-to-sink DAG with edges labeled by a variable or constant and acceptance by a path of true edges.

For a proof occurrence write $P$ for the set of active labels below it and $Q$ for those in the rest of the proof. For a path use a vertex and its prefix and suffix. Call the cut balanced if
\[
                      L/3\le |P|<2L/3.
\]
Such a cut always exists. Descend through the larger-support child while the current support has size at least $2L/3$. Since child supports cover the parent, the first smaller support is large enough. On a path stop after $\lceil L/3\rceil$ distinct labels. The overlap is $R=P\cap Q$. Internal repetitions confined to one side cost zero.

**Splicing bound.** In any correct circuit with $S$ gates, at most
\[
                     S V_d,\qquad V_d=\sum_{i=0}^d\binom Li q^i                 \tag{2}
\]
codewords have **even one** proof and balanced cut with $|R|\le d$. For branching programs take $S$ to be the number of vertices. For circuits a balanced occurrence is internal since $L/3>1$. In particular a bound on total distinct repeated labels per witness suffices, as does a length bound $L+d$ in the restricted branching program.

**Proof.** Choose one such cut for each qualifying word. Record the gate or vertex and $R$, including the symbols of its positions. Suppose two words $x,y$ have the same record, with $|P_x|\le |P_y|$. Splice the subtree or prefix for $x$ into the context for $y$. This accepts $P_x\cup Q_y$, of size at most
\[
 |P_x|+|Q_y|-|R|\le |P_y|+|Q_y|-|R|=L.
\]
Hence the union is another codeword. It contains $Q_y$, which has more than $L/3$ labels, so distance forces that word to be $y$. But now $P_x\subseteq y$ and $|P_x|\ge L/3$, so $x=y$. The record is injective. A subset of a one-hot word has only $\binom Li q^i$ possibilities at size $i$. No factor for guessing the cut size is needed. The same proof works for a formula. It uses the value forced **below** the exact layer, and loses the contradiction the moment a splice overshoots it.

### Both sides of the tradeoff

For either code below and $0\le d\le m$, size $q^{m-d}\operatorname{poly}(n)$ suffices in both models with at most $d$ distinct repeated active labels on codeword witnesses.

Branch on the first $m-d$ message symbols and require their labels once. Require every remaining message position to contain a symbol. For each check position independently compute its predicted symbol from the $d$ free message symbols and the hardwired prefix, and test the corresponding input label. On malformed inputs these local predictions need no consistency guarantee. Implement a signed bit query by an OR over symbols with that bit value. Use a De Morgan formula with negations at the leaves. Every successful computation still requires at least one label from **each** position and all padding ones. At middle weight this forces valid one-hot inputs, so the predictions are exact. Put $T_{n/2+1}$ in parallel for the upper default. It cannot witness a codeword. Only the $d$ free message positions can be read repeatedly. Translate the formulas to paths by series for AND and parallel for OR. The upper threshold has a polynomial-size acyclic counter program that can skip each position or take its true edge. For DAGs just use a sorter.

* For growing alphabet take $q$ a power of two, $L=q$, $m=\lfloor L/3\rfloor$, and use evaluations of a degree-$<m$ polynomial at all field points, with the first $m$ evaluations specifying the polynomial. Interpolation and the root bound give the requisite distance $L-m+1$. Each output bit is a parity of a subset of the binary message bits, so it admits a quadratic-size De Morgan formula by balanced XOR. Since $V_d\le 2^L q^d$, (2) and the construction locate the base-$q$ logarithm of the optimum between $m-d-L/\log q$ and $m-d+O(\log_q n)$. In particular with polynomial size almost every word forces $(1-o(1))m$ repeated labels at **every** balanced cut of **every** witness.
* For a constant alphabet take $q=256$, $Q=q^u$, $u\ge1$. Evaluate a polynomial over $\mathbb F_Q$ of degree $<Q/32$ at all $Q$ points. Prepend the $m=uQ/32$ base-$q$ digits specifying its coefficients. Replace each evaluation by an inner word of length $8u$ over $[q]$, of distance at least $6u$. Choose the first $Q$ words greedily in lexicographic order, skipping conflicts. Each selected word excludes at most $2^{8u}q^{6u}$ candidates and $Q2^{8u}q^{6u}=q^{8u}$. The search space $Q^8$ is polynomial. Represent fields via the first irreducible polynomial of degree $8u$ over the binary field, found even by trial division in polynomial time. Each evaluation bit is linear in the input bits. The inner lookup has $Q$ entries, so expanding it over parities still gives polynomial formulas for the predictors.

  Here $L=257m$ and $\Delta\ge(31Q/32)6u=186m>2L/3$. For $d=\lfloor m/4\rfloor$, use $z=1/(4\cdot257q)$ in $V_d\le z^{-d}(1+qz)^L$ to get
  \[
            V_d\le (4e\cdot257q)^{m/4}<2^{5m}.
  \]
  Thus covering all words needs $S>2^{3m}=2^{\Omega(n)}$. Indeed the exceptional fraction in an unrestricted circuit is at most $S2^{-3m}$. At $d=m$ the construction has polynomial size. One may extend to all sufficiently large even lengths by adding equal numbers of forced ones and zeros at the middle layer, requiring the ones in the verifier. Success at middle weight forces the zeros. Consecutive displayed lengths grow by a bounded factor.

The restriction is semantic and quite permissive in one respect. A circuit may have any number of bad proofs if each word also has one cheap cut. Conversely even a formula may repeat a set of labels linearly often across cuts. Small ordinary circuits for the predicates, run through (1), must pay the overlap price. Counting all distinct minterms or looking for a disjoint multiplication at one balanced gate cannot charge that price to many distinct gates.

The finite test uses the $25$ affine words at five positions over $\mathbb F_5$. It enumerates all overlaps and both cut sizes. It also unfolds the proofs chosen by the first true OR after compiling the full equality DNF with pseudo-negations. For each of the $25$ words the minimum overlap over balanced cuts of that proof is two. This observation is about that proof choice only.

## III. How many layers can $D$ negations collapse?

The single-layer compiler breaks immediately if its input complements are kept unchanged. At weights $1,2$ on four inputs use $g=x_0\vee(x_1\wedge\neg x_1)$. On support $\{1,2\}$, replacing the negative literal by $T_1(x_{-1})$ makes the answer one instead of zero. The following construction uses the monotonicity of the **function**, without relying on a syntactically monotone implementation.

### Exact compression by appending bits

Let $0\le a\le b\le n$, $w=b-a$, $D\ge0$, and set
\[
                 r=\left\lfloor w/2^D\right\rfloor,\qquad A=b-r.
\]
There is a preprocessing circuit with at most $D$ NOTs appending exactly $w-r$ bits to $x$. The new weight lies in $[A,b]$ for every old weight in $[a,b]$, below $A$ below that interval, and above $b$ above it. Two optimality statements hold.

1. Even allowing arbitrary length and changing the original coordinates, an encoding **injective on the window** computed with $D$ NOTs cannot have a smaller output weight range.
2. If it retains $x$, at least $w-r$ additional bits are necessary at this range.

**Construction.** Start at $a$ and advance by $r+1$ until reaching $A$, shortening the last step if needed. Write the distinct starts as $s_0=a,\ldots,s_{B-1}=A$. They give $B=\lceil(w+1)/(r+1)\rceil\le2^D$ intervals of length $r+1$ whose last two may overlap. Append $s_i-s_{i-1}$ copies of $\neg T_{s_i}$ for each $i>0$. At a weight in the window let $s_j$ be the last start reached. The shift is $A-s_j$, as required. Below the window all appended bits are one, above it all are zero.

Obtain the thresholds by sorting once. For $B>1$ pad their decreasing list with zeroes to length $M=2^{\lceil\log B\rceil}-1$. Invert a sorted list of length $2h+1$ by writing it $(U,c,V)$, $|U|=|V|=h$. With $p=\neg c$, recursively invert the $h$ bits $Z_i=V_i\vee(U_i\wedge p)$. Return $(p\wedge\bar Z,p,p\vee\bar Z)$ componentwise. If $c=0$, $V$ is zero and $Z=U$. Otherwise $U$ is all ones and $Z=V$. This uses $\log(M+1)$ NOTs and $4M-3\log(M+1)$ gates including NOTs. The $B=1$ case costs nothing.

**Lower bound.** Record the inputs of the NOT gates in topological order, most significant bit first. Along a chain their binary integer is nondecreasing. At the first difference all previous NOT outputs are fixed, so only a rise is possible. Thus among the $w+1$ points of a saturated chain in the window, a consecutive run of at least $\lceil(w+1)/2^D\rceil=r+1$ has a common transcript. There the encoding is coordinatewise nondecreasing. Injectivity forces a strict weight increase at each step. For an append-only map compare the weights at the endpoints. To reduce their difference from $w$ to at most $r$ the extra bits must lose at least $w-r$ ones. This proof bounds the preprocessing task. A decision circuit need not encode its input injectively.

### One shared residual circuit

Let $g$ be a globally monotone function computed by a general circuit of size $s$. For any monotone window target one can take $g$ equal to that target itself. After the preceding transformation, compute $W_{A,b}(g(x))$ on $(x,y)$, counting the appended bits $y$ in the guards but ignoring them in $g$. On actual encoded inputs this is exactly $W_{a,b}(g)$.

Expose the negative literals of a De Morgan implementation of $g$ of size $s'$ by dual rails, with $s'\le 6s$ for $B_2$. Let $J$ be the indices needed negatively, $h=|J|$. For each $S\subseteq J$ of size at most $r$, define
\[
                F_S=W_{A,b-|S|}(g|_{x_S=0})
\]
on the remaining inputs including $y$. At $|S|=r$ use (1) in its De Morgan version. At a smaller $S$ use $F_{S\cup\{i\}}$ as the replacement for each remaining $\neg x_i$. Indeed on the other variables
\[
         F_S|_{x_i=0}\ \le\ F_{S\cup\{i\}}\ \le\ F_S|_{x_i=1}.
\]
For the first inequality the upper default starts earlier. For the second use monotonicity of $g$ and that $x_i=1$ contributes one to the upper guard. On a true input, every needed negative literal with $x_i=0$ is preserved or increased. On a false input, every negative literal with $x_i=1$ stays zero. Monotonicity in the literal wires proves equality after substitution, including the guards. This is Dunne's pseudo-complement argument. If no negative literal remains, there are no further children.

Each zero set $S$ is computed only once. With $N=n+w-r$, using a sorter padded to $N$ if needed, the resulting cost is at most
\[
 2C(n)+4M+\big(s'+6C(N)+2\big)
                 \sum_{j=0}^{\min(h,r)}\binom hj .                         \tag{3}
\]
Take $M=0$ when $B=1$. Trivial thresholds outside a subproblem's range are constants. The shift is common to all the cofactors. There is **no factor $B$** on the residual circuit, and the padded literals never need negating in the core.

This refines the bookkeeping of Kardeş, Lemma 5.1 and Theorem 5.2, and is related to the slice-gate peeling of Beimel and Nir. With $D=0$ and constant width, small ordinary circuits give polynomial monotone size. With $D=\lceil\log(w+1)\rceil$ one gets $6s+O(n\log n)$ on any window. For two specified distinct weights alone, a single negated boundary test can already choose between two exact slice simulations. In particular a genuinely growing NOT lower bound has to use more than those two promise layers.

## IV. A width obstruction for local DNF approximation

Sheshadri, Proposition 19, uses block thresholds to rule out a particular approximation on $o(t^2)$ **variables**. Here is a version controlling the **weight gap** by first shrinking the coordinate set on which we ask for a profile. It also allows dependent or constant-weight negative tests. The local probability assumption matters.

On $M$ active coordinates let $Y$ be a positive distribution with $|Y|\ge a\ge t$, $Z$ a negative distribution with $|Z|\le a+w$. Suppose for any disjoint $T,E$ of sizes at most $t-1$ and $l$, respectively,
\[
                    \Pr[T\subseteq Z,\ E\cap Z=\varnothing]\ge\gamma>0.    \tag{4}
\]
For genuine monotone separation, positive supports of size below $t$ are already impossible by (4) with $E$ empty. Define
\[
               u=\min(M,\lceil 2tM/a\rceil),\qquad b_0=\lceil u/l\rceil.
\]
There exists a monotone circuit $H$ of size $O(ut)$ such that **every** monotone DNF $D'$ of width $<t$ satisfies at least one of the inequalities below.
\[
 \Pr[H(Y)>D'(Y)]\ge\frac{1}{2\binom{t+b_0-1}{t}},\qquad
 \Pr[D'(Z)>H(Z)]\ge\gamma .                                              \tag{5}
\]
This is a statement about approximating the gates that a proof must handle, even if the target function is different from $H$.

**Proof.** Some $u$-subset of coordinates sees at least $t$ ones with probability at least $1/2$ on $Y$. This is immediate when $u=M$. Otherwise fix a realization of $Y$ and take a uniform $u$-subset. The intersection count has mean $\mu\ge2t$ and variance at most $\mu$ by nonpositive pairwise covariance. Its probability of being at most $t-1$ is at most $\mu/(\mu-t+1)^2\le2t/(t+1)^2\le1/2$. Average and fix the subset. Divide it into $b_0$ blocks of size at most $l$. On success mark the first $t$ ones there. Fix a most frequent vector of their block counts, including the success probability. Stars and bars gives the first bound in (5) for its mass. Let $H$ require at least the specified count in every block. The elementary threshold recurrence $T_j(x,z)=T_j(x)\vee(z\wedge T_{j-1}(x))$ gives the size bound.

If the DNF is empty, it loses at least that mass. Otherwise take one term $T$. Some block has fewer labels in $T$ than required. Force $T$ present and the rest of that block absent. This costs probability at least $\gamma$ by (4) and forces a gain. This also covers the constant-one term.

**Concrete boundary.** Assume $t\ge2$, $l=t$, $\gamma\ge2^{-2t}$ and $\mathbb E|Z|\ge M/2$. Unbiased $2t$-wise independence suffices. Then $M\le2(a+w)$. If $w\le t^2$,
\[
 b_0-1\le 2M/a\le4+4t,\qquad
 \frac1{2\binom{t+b_0-1}t}\ge 2^{-5t-5}>2^{-8t}.
\]
So a method demanding losses and gains at most $2^{-8t}$ for all such small circuits, with final width $<t$, requires $w>t^2$. For its application the tested budget must include $H$, automatic for an attempted superpolynomial bound. The proof also works with $\mathbb E|Z|\ge cM$ and any fixed $c>0$ for the asymptotic exclusion $w=o(t^2)$, since then $b_0=o(t)$ and the binomial is $2^{o(t)}$. In this case require $\gamma>2^{-8t}$.

The parameters are on the coordinates the approximation **actually sees**. A computation may first pin constant coordinates. For the upper endpoint test in §V one may also drop the extra ones on its negative inputs by monotonicity. Neither independence nor (4) is asserted of the padded distributions. Without (4) there might be a short term that never occurs on the negative tests. Nothing here excludes correlated clique tests with forbidden small patterns, another error budget, a larger approximator class, or a proof acting only on a special circuit topology.

In the finite instance the positive inputs are triples of consecutive points of an eight-cycle. Negative inputs are four-sets avoiding all such triples. Use the upward closure of the triples in the centered window $[3,4]$. With $t=l=2$ the minimum cylinder mass is $3/38>1/16$. Every one of the $257$ distinct width-$<2$ monotone DNFs is checked. The full predicate nevertheless compiles by (3).

## V. Centered P windows with hardness at the endpoints

### Imported gap and why it fits the preceding calculation

Use Karthik Sheshadri, *Derandomized sunflowers with sharp independence and a square-root exponent for monotone circuits*, arXiv 2608.07611v2, Lemmas 15 and 16, parameters (27). This is an imported preprint result. We have not reverified its hitting theorem or its formalization. For $\ell\ge60$ put
\[
 s=2^\ell,\quad M=s^2,\quad R=s\ell,\quad t=s/2^{44},\quad p=2s.
\]
There exists a binary $R\times M$ Toeplitz matrix $A$ and nonzero target $v$ for the predicate $g(X)=[v\in\operatorname{span}_{\mathbb F_2}\{A_i:i\in X\}]$. There are accepting $Y$ of weight $p$ and rejecting $Z$ with unbiased $404t$-wise independent coordinates, distributed so that every monotone circuit $h$ of at most $2^t$ gates satisfies
\[
                      \mathbb E h(Y)-\mathbb E h(Z)\le2^{-6t}.             \tag{6}
\]
The proof compresses intermediate DNFs to width $<t$ with aggregate errors at most $2^{-8t}$ in each direction for the full circuit. The support of $Y$ is sparse and spread, whereas $Z$ arises from hyperplanes missing the target. In particular $Z$ meets (4) on active bits. Here the gap upper allowance $M-p$ is $\Theta(t^2)$, exactly the power of $t$ required by §IV. Both the exponent and this comparison are about the stated approximation parameters.

### One uniform family for all budgets

Take any polynomial-time computable integer $w=w(n)$ with $0\le w\le n/8$. A construction with $w$ as a public parameter works as well. Use the centered window $[a,a+w]$. Inside use the OR of the following branches over all $\ell\ge60$ with $4^\ell\le w/8$. An empty OR is false.

* Reserve $\lfloor w/2\rfloor$ data coordinates and $\lfloor w/2\rfloor$ code coordinates, reused across branches. Give each branch one separate selector bit. The OR uses fewer than $2w$ variables for $w>0$.
* In the selected branch use $2(M+2R)$ code bits, which fit since $2R\le M$. Read $M+R$ seed bits for $A$ and $R$ target bits, each in one-hot pairs. For zero-based $i,j$ let $A_{ij}$ equal seed bit $M-1+i-j$. One unused seed bit is harmless. If any pair is $11$ return one, otherwise if any is $00$ return zero. For valid codes return the OR of the span tests on $\lfloor w/(2M)\rfloor$ disjoint full data blocks of length $M$, ignoring a remainder. AND this entire answer with the branch selector.
* Clamp by the two global thresholds. Remaining coordinates enter only those thresholds.

This is polynomial time by Gaussian elimination. Monotonicity follows because a strict increase of a valid code makes an $11$ pair, and at a fixed code adding columns can only help. No search for a hard matrix is part of the algorithm. In the lower bound fix one selector high, the others low, and fix the **shared** code to a good instance supplied by (6). The same family works for every $D$. The unused coordinates suffice for all padding below. In detail, even after reserving $2w$ bits, $n-2w\ge a+w$ for $n\ge8w$.

**Two specified layers, no NOT gates.** Choose $M$ largest of the specified form with $M\le w/8$, assuming it exists. Leave one block live, pin other data zero, and set exactly $a-p$ ones outside that block, including the valid code and selector. This fits since $a\ge 7w/2-1$ and the prescribed ones are $1+M+2R$. Every $Y$ now gives weight $a$. On $Z$ add $w+p-|Z|$ ones on unused guard-only coordinates. This nonnegative number is at most $w+p$ and enough coordinates remain. All these inputs have weight $a+w$ and are false. Consequently they are maximal zeros and the lower endpoint positives are minterms.

For any separator of just those two layers restrict the guard-only coordinates to their **lower** settings. On $Y$ this preserves acceptance, on $Z$ monotonicity preserves rejection. With worst-case error at most $1/3$ the same restriction gives directed advantage at least $1/3$ after averaging the coins, contradicting (6) for size $\le2^t$. This proves the claimed endpoint bound even for distributions of monotone circuits with that size cap. Padding the negative test upwards was essential. Erasing ones on positive inputs would have the wrong direction.

**Many layers, $D$ NOT gates.** Choose $M$ largest of the specified form with $M\le w/(8\cdot2^D)$. Assume $w/2^D\ge8\cdot4^{60}$. Now leave $B=\lfloor w/(2M)\rfloor\ge4\cdot2^D$ blocks live. Fix exactly $a$ ones elsewhere, including the code and selector. The entire $BM$-cube lies in the window. Its function is the OR of $B$ disjoint copies of $g$. The following argument is Sheshadri's Theorem 17, included to specify exactly what can be transferred through this restriction.

Draw independent $Y_i,Z_i$ from the two laws. Let $X_0=0$ and let $X_i$ contain the prefix $Z_1,\ldots,Z_i$ followed by zero blocks. Write $U_i$ for $X_{i-1}$ with block $i$ replaced by $Y_i$. Then the OR accepts $U_i$ and rejects $X_i$.

For a deterministic circuit of size $\le2^t$ let $u(x)$ be its NOT-input integer from §III. At baseline $z=X_{i-1}$ replace each NOT output by its value at $z$. OR the resulting output with all frozen NOT **inputs** whose baseline bit was zero. Removing the NOTs pays for these ORs, so the monotone test $H_z$ still fits the budget. On every $x\ge z$,
\[
                    H_z(x)=C(x)\vee[u(x)>u(z)].
\]
If a bit changes, the first change is correctly computed by the frozen circuit and is a rise. Otherwise evaluation is exact. Conditional on the prefix, apply (6) to the one free block of $H_z$. Since $U_i,X_i\ge z$, this yields
\[
 \mathbb E[C(U_i)-C(X_i)]\le2^{-6t}+\mathbb E[u(X_i)-u(X_{i-1})].
\]
Sum, telescope and then average over any input-independent coins. Error at most $1/3$ forces
\[
              2^D\ge 1+B(1/3-2^{-6t})>1+B/4,
\]
a contradiction. Maximality of $M$ gives $M>w/(32\cdot2^D)$, hence $t>2^{-47}\sqrt{w/2^D}$. This also gives the displayed constant in the endpoint result.

For a fixed polynomial size budget $n^c$ this forces at least $\log w-2\log\log n-O_c(1)$ NOTs when the bound is nonvacuous. By (3), $\lceil\log(w+1)\rceil$ NOTs always suffice in polynomial size here. Equivalently, $w/2^D=\omega(\log^2 n)$ suffices for a superpolynomial floor while $w/2^D=O(1)$ admits polynomial simulation. This is a width-dependent consequence of the imported gap, not an improved exponent for the underlying span test.

**What the padding does and does not prove.** These are genuine centered windows and two exact endpoint test layers. The construction uses a hard smaller block and guard coordinates. It does not show that a typical restriction of a dense natural graph predicate has this hardness. For a completely live cube of $m$ independent input bits encoded by an injective monotone map into the window, the chain argument of §III already forces $m\le w$. Thus a proof using such a restriction cannot save weight range by a clever redistribution of the padding. The two-layer promise argument is different since it only embeds two test distributions.

The small Toeplitz example in the probe is separate from (6). Its columns are $1,2,5,11,6,12$ as four-bit vectors, target $7$. Uniform accepting pairs and the uniform hyperplane test have exact maximum directed advantage $1/3$ for at most one monotone gate. They embed at weights $28,36$ on $64$ inputs. The probe also checks the frozen-test identity on comparable inputs for circuits with two dependent NOT gates. None of these finite tests purports to certify (6).

## VI. Exact-layer communication, formulas, paths and linear algebra

### The direction of communication matters

In the monotone Karchmer–Wigderson game Alice has $x$ with value one and Bob has $y$ with value zero. They seek $i$ with $x_i>y_i$. On one free layer a small De Morgan formula for the core gives a deterministic monotone protocol after a logarithmic depth surcharge if the formula already has small depth. Follow the compiled circuit backwards. Alice picks a true predecessor at OR and Bob a false predecessor at AND. A depth-$O(\log n)$ sorter in §I adds $O(\log n)$ depth including the reverse pass. This works equally for a circuit of depth $d$ at total depth $O(d+\log n)$. Conversely a protocol tree produces a formula by putting OR at Alice nodes and AND at Bob nodes. Counts of leaves of that tree need not lower-bound the number of gates after sharing.

There is also a core-independent **public-coin** protocol with communication $O(w+\log(n+1))$ for every width-$w$ function. The following proof uses bucket sums and a signed difference vector. It only requires $x\setminus y\ne\varnothing$ and $|y|-|x|\le w$. These hold even outside the window. The output can be verified, so failure can always be reported explicitly.

For any chosen subset $S$ the parties can check $|x\cap S|>|y\cap S|$ and, if true, find a correct output there in $O(\log(n+1))$ bits. Exchange counts and descend the depth-$O(\log n)$ sorting circuit for the separating output position, with coordinates outside $S$ zero. Run both of the following procedures if needed, since the distance $d=|x\triangle y|$ is unknown. Put $u=\max(1,w)$.

* **Small distance, $d\le 2u$.** Publicly hash coordinates independently into $8u$ buckets. Let $a,b$ be the vectors of bucket counts. There are at most $\binom{18u}{2u}\le 2^{18u}$ possible integer vectors $z$ of $\ell_1$ norm at most $2u$, by recording nonnegative positive and negative parts and a slack variable. Alice sends a public random fingerprint of $a$ of $18u+4$ bits, using independent uniform images on the finite domain. Bob searches for a unique $b+z$ matching it among possible count vectors. The true one is present and the collision probability is at most $1/16$. A fixed positive difference is alone among the differences in its bucket except with probability at most $(d-1)/(8u)<1/4$. Thus except with probability below $5/16$ there is a positive bucket and Bob can send its index for verification and descent. Computation and public randomness are free in this protocol.
* **Large distance, $d>2u$.** At least $d/4$ differences have the desired orientation. For each $j=0,\dots,\lceil\log(4n)\rceil$ independently include each coordinate in $S_j$ with probability $2^{-j}$. Alice sends all the count parities. Bob takes the largest $j$ where his parity differs and sends the index for verification. For $j_*=\lceil\log(4d)\rceil$ and $p=2^{-j_*}$ we have $1/8<dp\le1/4$. The probability that $S_{j_*}$ sees exactly one difference, positive, and every larger-index sample sees none is at least
\[
               (d/4)p(1-p)^{d-1}(1-dp)\ge 9/512 .
\]
  The events concern independent samples, and a union bound controls the tail. Repeat $128$ times. Failure is at most $(1-9/512)^{128}<1/3$.

This rules out superlogarithmic **randomized** KW bounds throughout $w=O(\log n)$, regardless of the complexity of the core. At $w=0$ the logarithm is necessary, for example when Bob is fixed just below a majority threshold and Alice adds one of $\Theta(n)$ possible bits. With the coins fixed a $c$-bit protocol can answer at most $2^c$ such choices correctly for Bob. Neither this protocol nor KW tree counting gives a small ordinary monotone DAG for arbitrary NP slices.

### Formula bounds on balanced minterms and maximal zeros

For a Boolean function $f$ of $m$ bits use the slice on $2m$ bits with core $f$ on the first rail of each pair. Substituting $(z_i,1-z_i)$ turns a monotone formula into a De Morgan formula of the same leaf count on $f$. The same substitution takes a monotone path program to a signed path program, and a monotone span program to a signed span program. The substitution is used for a **lower** bound in these signed models. It is not a monotone projection of the full cube.

For parity the promised KW instances have odd versus even words on these rails. There are $m2^{m-1}$ unit edges of the original cube, each with a unique legal rail output. In each protocol leaf rectangle $A\times B$ such edges form a matching, of size at most $\sqrt{|A||B|}$. The rectangles partition the entire odd-even product, even if we count only unit edges inside them. Cauchy–Schwarz gives at least $m^2$ leaves. This is the Khrapchenko argument with balanced witnesses. A balanced XOR tree on the signed input realizes $m^2$ leaves for powers of two on the promise.

More strongly take Andreev's table lookup on $2p$ bits. Use $p=2^j$ data bits and $j$ disjoint parity blocks of $\lfloor p/j\rfloor$ bits as their address, ignoring any remainder. Tal, ECCC TR14-048 revision 1, §7, gives the De Morgan leaf floor
\[
                      \Omega\left(\frac{p^3}{\log^2 p\,\log\log p}\right).
\]
Rounding is harmless by the parity composition lemma there, or by restricting to parameters with $j\mid p$. Hence this order holds for monotone formulas on the exact middle slice, already on the paired promise. The core uses $O(p)$ ordinary gates by parity chains and a multiplexer tree. Equation (1) gives a monotone DAG of size $O(p\log p)$. Thus even an almost cubic leaf floor here survives alongside near-linear sharing.

### An elementary superlinear floor for unrestricted path programs and span rows

Let $q=2^h$, $B=\lfloor q/h\rfloor$. Use $B$ disjoint $h$-bit pointer blocks, a main address of $\lceil\log B\rceil$ bits and a $q$-bit table. Select the addressed pointer (default to the first for an invalid address) and return the table bit it selects. This indirect storage access predicate is in P, with a linear-size Boolean DAG by multiplexing. Lift it to paired inputs as above, so the new length $n=\Theta(q)$. For each pointer block, fixing all other pairs to complementary values can realize **every** one of $2^q$ functions of that block, by selecting it and varying the table.

Use the following form of Nechiporuk counting. Let $e$ be the number of edges or rows labeled by the two rails of that block, before substitution. Their signed labels are fixed once and for all. The unrestricted locations and multiplicity of reads do not enter the count.

* In an acyclic monotone path program, after fixing other bits, record reachability by enabled non-block edges between the at most $2e+2$ endpoints of block edges, source and sink included. This relation determines the induced function by reintroducing enabled block edges and taking reachability. Hence $q\le(2e+2)^2$. Summing over blocks gives $\Omega(n^{3/2}/\log n)$ labeled edges. This is a bound on edges for arbitrary outdegree and also on vertices with bounded outdegree.
* A span program accepts if the target vector belongs to the span of the available labeled rows. Quotient by the span of the fixed available rows. The $e$ block rows and the target now fit in dimension $e+1$, by restricting to their own span and padding. Over $\mathbb F_2$ their coordinate arrays give at most $2^{(e+1)^2}$ choices, so $q\le(e+1)^2$. The same total row bound follows, with a constant loss for any fixed finite field.
* Over $\mathbb Q$ record for each of the $q$ assignments the ranks of the available block rows with and without the target. For each matrix and each possible positive minor size use the **sum of squares** of the corresponding minors. The zero pattern of at most $2q(e+1)$ polynomials of degree at most $2(e+1)$ in $v=(e+1)^2$ variables suffices. There is no cancellation of nonzero squares over the rationals. For each realized nonzero pattern take the product of the polynomials nonzero on that pattern. These products are linearly independent. Evaluate on a realizing point for each pattern ordered by increasing cardinality. The evaluation matrix is triangular with a nonzero diagonal, since the product for $S$ is nonzero at $T$ exactly when $S\subseteq T$. The degree bound $4qv$ therefore gives
\[
                 2^q\le \binom{4qv+v}{v}.
\]
  If $v\le q$ and $h\ge3$, the logarithm of the right side is at most $4hv$. Thus $v\ge q/(4h)$, also true when $v>q$. This yields $\Omega(n^{3/2}/\log^{3/2} n)$ total rows. The argument also works over the reals.

There is a converse barrier over the rationals. A signed span program for an $a$-slice core with $e_+$ positive and $e_-$ negative rows gives a monotone one of at most
\[
                           e_+ +(n-1)e_- +2n
\]
rows for the whole slice, $1\le a<n$. A threshold of $r$ available out of $m$ uses $m$ Vandermonde rows $(1,i,\dots,i^{r-1})$ at distinct positive integers, with the row at zero as target. For strict composition replace an outer row by a private copy of the inner program, mapping its target basis vector to the outer row and all remaining basis vectors to fresh private coordinates. A combination vanishing on these coordinates can contribute a nonzero multiple of the outer row only if the inner target is available in the span. This also handles a zero outer row. Use $T_a(x_{-i})$ for each negative row. Combine by the two guards, using that a two-input AND or OR is itself a two-row threshold program and composing in the same way. Thus a superpolynomial monotone span bound on this slice would already exclude polynomial signed span size for its core.

### A common easy DAG, and a stronger gate model

The near-cubic formula and superlinear path and span floors may be imposed on **one** P slice with a near-linear monotone DAG. Take $2m$ data rails and four control bits, impose the exact central slice on all $2m+4$ bits and use three distinct weight-two control settings for the constant-one, Andreev and indirect-address cores. Use the largest fitting power-of-two table sizes with their respective input lengths at most $m$, leaving unused data bits in the layer count. On each branch the control restriction leaves the center unchanged. Spare data pairs can be fixed to $10$. The sizes of the tables are $\Theta(m)$. The first branch gives $T_m$ on $2m$ bits, hence also the classical $(7/2)n-O(1)$ monotone gate floor from Dunne's majority bound, where $n=2m+4$ (one further restriction gives odd majority). This is an imported linear floor. No improvement of its leading coefficient is claimed. The core is still linear-size over $B_2$.

At the opposite extreme, arbitrary coordinatewise nondecreasing real gates of fan-in two compute **any** $a$-slice by a read-twice formula. Here is Rosenbloom's construction in integer coordinates. Write $U(x)=\sum_i2^ix_i$ with zero-based indices and $V(x)=2^n|x|-U(x)$. Both are positive weighted sums. On a layer, the pairs $(U,V)$ form an antichain. Across layers, dominance implies the appropriate weight ordering, by adding the coordinates. A final gate tests membership in the upward closure of the pairs associated with positive inputs. This is well defined on the entire real plane and agrees on the grid. For $n\ge2$ the two sums use $n-1$ gates each by folding weights into the first additions, then one final gate. The final gate has unrestricted description complexity. Rank or lifting intended to separate these real circuits at one layer has no room for even a superlinear gate bound.

## Audit and next problem

The lower bound in §V uses a hard smaller block. A direct route to a smaller window would be a directed gap as in (6) with positive weight $a$ and negative weight at most $a+o(t^2)$, for a predicate still efficiently evaluable from its code. A polynomial-length code provided in one-hot pairs costs a fixed number of ones on both tests, so it need not count against that gap. Section IV makes a specific prediction for such an attempt. Keeping the unbiased negative cylinders and the same short-DNF error budgets cannot work. At width zero the harder issue is already present on balanced minterms and maximal zeros. Section II shows that a proposed amplification by counting splices would need to control which repeated-label sets can occur at the same gate. Simply prohibiting large ones excludes efficient verifiers even for a systematic code.

### Finite checks

From this directory run

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B probe_seam38g.py)
```

The probe uses integer-packed truth columns, exact fractions and exhaustive small sets. It checks the following items independently of the asymptotic sources.

| Loop | Observed check |
|---|---|
| I | 16,388 input/layer pairs, all 16 binary tables. At $m=6$ the rank is 64 with 1,196 compiled gates |
| II | 1,184,000 obstructed ordered splices, 25 compiled proof trees, three verifier budgets, and integer values of the bound at $(q,L,m)=(257,255,85)$ for $d=0,10,40$ with bit lengths 681, 543, 205 |
| III | All 168 monotone functions on four bits through 5,376 core/window/budget combinations. Every nondecreasing short transcript sequence and sorted-list inversion up to 127 bits |
| IV | All 257 short DNFs, exact cylinder mass, full eight-variable compiled truth table |
| V | All one-gate monotone tests on the six-bit instance, both weight embeddings, dependent NOT transcripts and integer end cases for the rounding of scales |
| VI | Small bucket maps and exact sampling inequalities, 80 unique-answer parity edges, 1,048,576 dominance pairs, 65,536 inputs for table lookup, all 16 pointer subtables per block, and Vandermonde replacement |

The full run ended with `Seam 38G PASS`, exit zero and zero bytes on standard error. The finite checks do not constitute proof verification of imported theorems.

### Sources and scope

Bibliographic identifiers are given as text to keep all file links repository-relative.

* S. J. Berkowitz, *On some relationships between monotone and non-monotone circuit complexity*, Toronto manuscript (cited by Valiant). L. G. Valiant, *Negation is Powerless for Boolean Slice Functions*, SIAM Journal on Computing, 1986, DOI 10.1137/0215037. I. Wegener, *On the complexity of slice functions*, Theoretical Computer Science 38 (1985), 55–68. M. Ajtai, J. Komlós and E. Szemerédi, *An O(n log n) sorting network*, STOC 1983.
* P. E. Dunne, *Techniques for the analysis of monotone Boolean networks*, Warwick thesis, 1984, chapter 4. A. Tal, *Shrinkage of De Morgan Formulae by Spectral Techniques*, ECCC TR14-048 revision 1, §7.
* A. Beimel and O. Nir, *The Power of Multislices in Monotone Computation*, ECCC TR26-213, especially the definition of width, the randomized KW comparison and the slice-gate recursion. Their paper also attributes the read-twice real construction to Rosenbloom.
* G. Kardeş, *Nearly Optimal Negation Bounds for Monotone Boolean Functions*, arXiv 2612.00464v1, §5. K. Sheshadri, *Derandomized sunflowers with sharp independence and a square-root exponent for monotone circuits*, arXiv 2608.07611v2, §§7–10 and 12. The specific imports from the latter are the hard instance and directed gap. The transcript proof is reproduced mathematically in §V.
* For the approximation background, B. P. Cavalar, M. Kumar and B. Rossman, *Monotone Circuit Lower Bounds from Robust Sunflowers*, arXiv 2012.03883. The obstruction here is limited to the explicitly stated approximation guarantees.
