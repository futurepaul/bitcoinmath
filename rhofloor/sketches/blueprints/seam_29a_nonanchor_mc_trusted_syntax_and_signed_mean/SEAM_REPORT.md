# Seam 29A · Affine joins, dependent gate pairs and signed sums

Stage 1 arguments for review. [Exact finite probe](probe_seam29a.py). Starting points are the separate Seam 27A §3, 28A §§1–5 and 28B §1 reports and the [26A counting and routing arguments](../seam_26a_wide_bypass_mc_propagation_paired_and_global_signed_pcp/SEAM_REPORT.md). PDF page numbers below count the first page as one.

| Test | Result and scope |
|---|---|
| Transfer of the sumset argument | There is a linear interface theorem, with a transition bound nearly $N$. But already $(1+\epsilon)N$ random products exclude every sufficiently large additive grid in the entire trace. Some exponentially large corner varieties have vanishing mass under **every** sum of independent sources of logarithmic entropy. The leading threshold for the grid guarantee is one. |
| Weaker control of suffix operands | A code on **pairs of gates**, with charges determined by the actual changes, gives $s\ge 1.65714N-o(N)$ or $1.75317N-o(N)$ for a P bit under different hypotheses. Only the first gate of each pair needs two prefix operands. There is also a test using no prescribed basepoint. These do not improve the unrestricted $3N/2$ bound. |
| Trusted verifier | A description with precisely the same labelled circuit cannot cheat. With just the graph and tag coefficients, even the full joint law of product outputs in each run can be insufficient. There is an exact compiler and a sharp obstruction for predicting one endpoint from the other, including adaptive affine pieces and arbitrary additional product gates. No general Williams transfer follows. |
| Signed summation | At $s/N\to21/20$ there are full raw rank programs with an indecomposable common-error array after dropping the irrelevant last error. Every balanced coordinate split has nearly maximum possible rank. Even signed sums of exponentially many nonzero terms can retain nearly maximum rank in a linear quotient. A subset transform nevertheless evaluates the scalar for this family in $O^*(2^{s/2})$. This distinction limits the obstruction. |

Write $z_i=A_iB_i$ in order over the Boolean ring over $\mathbb F_2$. Each operand and the final readout are affine in the raw inputs and available products. The cost $s$ counts products in the description. No minimality is implicit. For a map $U$, put $D_v U(x)=U(x)+U(x+v)$. Ranks are binary except for real matrices of signed weights. A log is binary, and $O^*$ suppresses polynomial costs.

## 1. Which linear cuts are available?

### 1.1. A cut after arbitrary regrouping

The sumset property needed here comes from [Li, Theorem 7.13, PDF p. 38](https://arxiv.org/pdf/2303.06802#page=38). Use constant error below $1/4$ and entropy $k=O(\log N)$. If a bit equals an affine function on $A+B$ with both sizes at least $2^{k+1}$, keep the more frequent value of its linear part on each side. The bit is now constant on a sum of independent uniform sources of entropy at least $k$. This works even when the summation map has collisions.

The subcubic layout step in 28B cannot be used on a gate having arbitrarily many free linear inputs. There is nevertheless a linear version of the **transition** step. Use the affine space of all wires with only the linear relations imposed. Place the three coordinates $(A_i,B_i,z_i)$ of each gate together. For the moment assume these triples determine the raw word, even before checking the products. This holds when the raw operand rows have rank $N$, because the $z_i$ are available. Otherwise include singleton raw coordinates completing the rank. One can also impose the affine accepting test. Write $L$ for the homogeneous space of the resulting affine code, and $L|_S$ for its projection. At a cut $S,\bar S$ use
\[
                 w(S)=\dim L|_S+\dim L|_{\bar S}-\dim L.                 \tag{1}
\]
Equivalently quotient $L$ by its two subspaces supported on opposite shores. This quotient has dimension (1) by rank-nullity. Use a fixed translate for affine words. In each quotient class the two shores can be chosen independently. In a class with one legal word, all pairs of legal shore restrictions give legal words, since each product predicate is local. The raw decoding, and the entire trace, are sums of contributions of the two shores plus a constant. Within such a product each raw contribution is injective in the local word. Otherwise fixing the opposite word would give two different traces of the same input.

Assume no such join has both sides of size at least $K$. In any order of $l$ blocks of size at most three, let $w$ be the maximum (1). Along each legal trace take the first gap at which its left class has at least $K$ legal left words. Here and below suppose the total number $M$ of legal words is at least $K>1$. Encode the trace by this step, its previous quotient label, the at most three new coordinates, and indices below $K$ in the old left and new right fibers. Indeed the old label and the new coordinates determine the new label, since differences with these data zero are sums of vectors supported on the new shores. Thus
\[
                              M\le l\,2^{w+3}K^2.                     \tag{2}
\]
For the sumset bit with acceptance imposed take $M\ge 2^{N-2}$ and $K=2^k$. In the stronger **trace** obstruction below take every input and omit the accepting test. At full raw rank without acceptance $l=s$, $\dim L=N+s$ and $w\le 2s-N$. This only forces $s\ge N-O(\log N)$ by (2). A layout theorem with much smaller widths would need a further hypothesis.

### 1.2. Stress test on all grids and all corner paths

An additive trace grid consists of a basepoint $x$, two sets of offsets $U,V$ containing zero and the identities
\[
       z(x+u+v)+z(x+u)+z(x+v)+z(x)=0
                                 \quad(u\in U,\ v\in V).              \tag{3}
\]
We allow overlapping spans, dependent offset lists and coincident sums. Every product join above gives such a grid. So does any sumset inside any set on which the full trace is affine.

**Grid threshold.** Fix $\epsilon>0$. At $s=O(N)$, suppose at least $m\ge(1+\epsilon)N$ positions have independent fair raw coefficients in both operands conditional on earlier data and their other masks. Other positions can be arbitrary functions of the past in the circuit model. With probability tending to one (3) never holds when both offset sets span at least $d$ dimensions, for a sufficiently large **constant** $d=d(\epsilon)$. For $s<N$ every program admits (3) with both sides of dimension at least $N-s$, by pinning one now-affine operand at each step. This proves sharpness in the coefficient of $N$.

For the upper bound take just $d$ independent directions on each side. Let $r$ be their joint rank, $d\le r\le 2d$. Given previous success, both operands are additive in the two indices. Let $u',v'$ be the respective two-bit increments at a gate. The cross term is $\det(u',v')$. It vanishes for every pair precisely when all increments on one side are zero or both sets lie in one common line. A zero side has probability at most $2^{-2d}$. Each of the three line events has probability at most $2^{-r}$ since a nonzero combination of the fresh masks must have prescribed evaluations on the directions. These bounds hold with arbitrary previous offsets in the equations. List a basepoint, $r$ spanning vectors and $2d$ coordinate strings on them. Failure is bounded by
\[
             \sum_{r=d}^{2d} 2^{N+rN+2dr}\,(5\,2^{-r})^m.              \tag{3a}
\]
Choose $d>\log 5$ with $\epsilon d>1+(1+\epsilon)\log 5$. The exponents are then negative linear in $N$. This argument does not union bound over orders, affine bases of the gate interfaces or choices of cuts. All of them must produce (3). It also rules out large join fibers **after** restricting to an arbitrary subset of the trace.

For the 27A §3 sampler the raw bank is present even in the compressed stage. Condition on that compression before drawing its product masks. All but the possible exceptional last multiplications in the terminal triples qualify. At density tending to $3/2$ with $o(N)$ exceptions we can use any fixed $\epsilon<1/2$ eventually. For example $d=12$ works at $\epsilon=2/5$. Conditioning a predecessor coefficient in the trace part does not change the raw randomness. Further ordinary gates or a fixed positive excess over $3N/2$ do not restore a grid. This is a property of the trace, independently of which final bit is read.

For the nonlinear test, at each step exclude a least common corner of the two **actual** bits on the surviving inputs. With indicator $(A+p)(B+q)$ of the excluded corner, the new value of $AB$ is $qA+pB+pq$. Induction makes each exclusion a raw product equation and leaves a set of size at least
\[
                              2^N(3/4)^s.                             \tag{4}
\]
At $s=3N/2+o(N)$ this exceeds $2^{.37N}$ eventually. At **every** choice of corners, including choices made after inspecting the entire program, the resulting trace is affine there. A one pin may instead require two affine equations. Either type of restriction, even with additional affine tests, is subject to (3a) once the entire trace is affine. Requiring all corner paths to have a large size would be false.

### 1.3. Even a quantitative sumset extractor property is insufficient

Let $S$ be any such affine-trace set for a program passing (3a)'s grid test. Put $D=2^{d-1}+1$. For any two sets of $K\ge D$ distinct inputs on the two sides, draw an edge when the sum lies in $S$. A complete $D$ by $D$ subgraph would give (3), since after translation each side spans at least $d$ dimensions. With right degrees $r_b$, double counting gives
\[
       \sum_b \binom{r_b}{D}\le (D-1)\binom KD.
\]
If the edge density is $\alpha$, convexity of $(t-D+1)_+^D$ gives
\[
                  \alpha\le (D-1)/K+((D-1)/K)^{1/D}.
\]
For distributions with atom bound $1/K$ the same estimate holds by taking the $K$ best points of one distribution at a time. Hence the probability of landing in $S$ is $o(1)$ uniformly at any logarithmic entropy with positive fixed multiplier. In particular one can overwrite Li's bit on the whole set (4) by an arbitrary affine function and still have a sumset extractor with any fixed slightly larger error eventually. The overwritten family has polynomial-size advice for the equations. This proves a limitation of the extractor **property**. It supplies neither a uniform P construction of the overwritten family nor a small circuit for the original Li bit.

If a P family could exclude all affine agreements on intersections of $s$ forbidden corners down to (4), it would require more than $s$ products. At a fixed linear budget the list of descriptions of these agreements has at most $2^{(2s+1)(N+1)}$ members. Allowing $O(N)$ general degree-two equations instead raises the description length to $O(N^3)$. A random truth table avoids all such agreements on exponentially many points by a union bound. Cardinality, number of equations and algebraic codimension are different parameters. In particular a codimension cap of $1.5N$ without a lower size bound would include points. I have no explicit P variety disperser at the needed size. The threshold just proved concerns extraction via additive grids in an affine trace, and does not invalidate tests of the final bit alone.

## 2. A cut with no fixed center, then a code for dependent pairs

Use the explicit P family from [Braulov et al., Theorem 2.1, PDF p. 5](https://arxiv.org/pdf/2612.22834#page=5), crediting Li and Zhong. On every flat of dimension at least $k=O(\log N)$ and for every nonzero internal direction the output difference is nonconstant. The unrestricted $3N/2-k$ argument is on [PDF pp. 5–7](https://arxiv.org/pdf/2612.22834#page=5).

### 2.1. Moving the basepoint

Suppose the prefix is affine on a flat $P$ of dimension $d$. Follow it with a bank of products of affine functions there. The raw, prefix and bank contributions to the operand slots of an arbitrary remaining suffix give a map $W$ of degree at most two on $P$. For each nonzero direction $v$ in $P$ form
\[
                   D_v W(x_0+u)=b_v+R_v u .
\]
If $b_v$ lies in the image and $\operatorname{rank}R_v\le d-k-1$, the description is impossible for this bit. Indeed the solution flat is invariant under $v$ and has dimension at least $k+1$. The suffix evaluations coincide by induction. The other readout terms have affine difference, invariant under $v$. Pin it at any solution for cost at most one. The resulting flat need contain neither of the original test points. For a readout with no bank terms the last pin is unnecessary.

This gives an exact feasibility test for the indicated affine system. For example on four bits take $W=x_1x_2+x_1$ and $v=e_1$. Solutions have $x_2=1$, missing the origin. Appending the component $x_1$ destroys all solutions despite the small polar rank. Also an injective $W$ defeats this criterion for every direction, as can happen with $N$ or more raw slots. In the 27A coding stage a high-complexity compressed input need not be affine on a sufficiently large $P$. Sequential corner restrictions do not fix this problem, since the resulting large sets need not contain even the grids of §1. This motivates obtaining consistency from actual evaluations while relaxing the required wiring.

### 2.2. The charge for two successive products

Cut after $t$ products, leaving $j=s-t$. In the suffix select $l$ single gates with both operands affine in raw and prefix values, and $p$ disjoint ordered pairs of gates. The first (parent) in a pair has the same property as a single gate. At its child allow the parent output as one additional variable, in one or both operands. There are no other suffix inputs to selected gates. All other gates and all downstream uses are unrestricted. The selected gates can be interleaved with the others. By a swap or the identity $AB=(A+B+1)B$, put the parent coefficient in the first child operand only when it occurs. The child's two operands may thus be written $L+\eta z_{\rm parent},M$ with $\eta=0,1$ and $L,M$ affine in raw and prefix data.

Evaluate every suffix operand at every input. Record as a label the $2(j-l-2p)$ actual bits at unselected positions. Count the differences of selected operand pairs in $\mathbb F_2^2$. For a single use ordinary nonzero cost. For a parent difference $a$ and child difference $b=(b_1,b_2)$ charge
\[
                  c(a,b)=[b\ne0]+[a\ne0\ \text{or}\ b_2=1].          \tag{5}
\]
This gives cost zero once, one four times and two eleven times. With $\eta=0$ the cost may overcharge.

For two distinct inputs of one label let $v$ be their difference. Make the prefix affine on a flat through the two inputs, pinning at most one equal operand or equal operand sum per gate. For a changed affine pair with difference $(\alpha,\beta)$ pin the common value of $\beta A+\alpha B$. This makes the product affine and its difference constant by
\[
                       D_v(AB)=\beta A+\alpha B+\alpha\beta.
\]
Treat singles and changed parents this way. When the parent is unchanged and $b_2=1$, also make that parent affine by one common pin. On a child change with $b_2=0$ only $M$ needs pinning. Even a nonlinear unchanged parent has zero difference everywhere on the current flat. For $b_2=1$ the entire child pair is affine by the earlier step. Thus (5) suffices in every case. Proceeding through unselected gates, their operand differences agree with the actual differences at the two inputs by induction. They vanish by the label. All product differences and the readout difference are now constant on the flat.

The extra parent charge can be necessary. For $z=AB$ and child $(z+D)C$ on four raw bits, take the shift in $C$. The child difference $AB+D$ is nonconstant on every invariant hyperplane. A hyperplane involving $D$ leaves a genuine cross term, and otherwise $D$ is free. Two pins suffice. Interchanging which child coordinate changes can save the entire extra pin.

Consequently, with $t+b_0+k\le N$, the selected words in each label class form a code of minimum total cost $>b_0$, including injectivity. Writing $A(l,p,b_0)$ for the largest possible size,
\[
                    N\le 2j-2l-4p+\log A(l,p,b_0).                   \tag{6}
\]
The proof only needs that on a suitable flat through each pair of inputs the indicated combinations can be pinned for the stated charge and that the earlier differences propagate. Additional common preparation costing $a_0$ is permitted by adding it to $t$ in the dimension budget. A large number of controls sharing a single paid ancestor outside the prefix is one example.


### 2.3. Spectral estimate for the new cost

Take
\[
 b_0=\lfloor (33/50)l+(1507/1000)p\rfloor,\qquad
                         t=N-k-b_0 .
\]
All hypotheses refer to **this** cut. For $l+p=O(N)$,
\[
 \log A(l,p,b_0)\le (1/10)l+(113/1000)p+o(N),\qquad
 s\ge 3N/2+(29/100)l+(873/2000)p-o(N).                              \tag{7}
\]

Here is a proof. On one site use $h=1-[a\ne0]$ or $h=2-c(a,b)$. Convolve in the frequency space with its normalized Walsh transform $K$. For the four-letter site $K$ is identically $1/4$. For a pair,
\[
 h(a,b)=[b=0]+[a=0,b_2=0],\qquad
 K(u,v)=\tfrac14[u=0]+\tfrac18[v_1=0].
\]
In particular $K(0)=3/8$ and there are nine positive off-origin moves, of squared norm sum $23/64$. Let $T$ add these local convolution operators over all sites, with the other coordinates fixed. Its character eigenvalue at a word is $l+2p$ minus that word's total cost.

For a type with $e$ sites keep the ball of radius $\lfloor e/100\rfloor$ using only positive moves away from zero. On weight $i$ use the vector with coordinate equal to the product of the nonzero letter weights $K(v)$, then normalize. With $S=\sum_{v\ne0}K(v)^2$ the squared norm before normalization is $\binom ei S^i$. The matrix entry to the next layer is $\sqrt{(i+1)(e-i)S}$ by inserting a new letter. The diagonal is at least $eK(0)$. For singles there is an additional $2i/4$ from changing a nonzero letter. All other entries are nonnegative. Take equal coefficients on the last $\lfloor\sqrt e\rfloor$ layers for large $e$. Divided by $e$, the limiting lower bounds on the Rayleigh quotients, with $\rho=1/100$, are
\[
 \tfrac14+\rho/2+2\sqrt{(3/16)\rho(1-\rho)}>1-33/50,\qquad
 \tfrac38+2\sqrt{(23/64)\rho(1-\rho)}>2-1507/1000 .
\]
Use the product of the two balls. A bounded number of sites can be held at zero. For $l+p\to\infty$ the induced top eigenvalue $\lambda$ exceeds $\theta=l+2p-b_0-1$ by $\Omega(l+p)$. If $l+p$ is bounded (7) follows with an $o(N)$ loss directly. The log ball volumes per site are bounded by $H_2(\rho)+\rho\log a+o(1)$ at $a=3,9$, respectively below $.100,.113$ before the vanishing term. For the exact comparison exponentiate 100 times the rate, obtaining $100^{100}a/99^{99}$.

Choose a nonnegative maximizing eigenvector $g$ of the induced matrix by entrywise absolute values and extend by zero. Then $(T-\theta I)g\ge0$ everywhere. With unnormalized transform, the inverse transform of
\[
             (l+2p-\operatorname{cost}(w)-\theta)\widehat g(w)^2
\]
is $((T-\theta I)g)*g$, nonnegative with zero-coordinate value at least $(\lambda-\theta)\|g\|_2^2$. Sum the displayed function on all ordered codeword differences. The zero coefficient times the squared code size is a lower bound by character squares. Off-diagonal terms are nonpositive. Cauchy–Schwarz bounds the size by the product ball volume times $(l+2p-\theta)/(\lambda-\theta)$. This proves (7) using (6). No metric triangle inequality is needed.

In particular at $l=0$, $p=\lfloor .36N\rfloor$ or $\lfloor .58N\rfloor$, the coefficients are respectively $1.65714$ and $1.75317$ up to $o(1)$. For the second row $b_0/N\to .87406$, so the prefix length is positive. The required number of slots fits at the claimed bounds. For comparison, a child with $\eta=1$ has only one prefix-only operand direction. One cannot count it as a four-letter position in 28A at this cut. Moving every parent into the prefix can cost $p$, whether it needs pinning or not. With the same marked positions and cut, the pair criterion strictly relaxes requiring **both** gates to have both operands prefix-only. With sufficiently many marked gates it gives bounds above the two indicated targets. It does **not** subsume the numerical hypothesis of just $N/2$ independent positions at the old $.67N-O(\log N)$ cut. Using $l=\lfloor N/2\rfloor,p=0$ still gives only the older single-site estimate.

### 2.4. Strict relaxation with the old cut held fixed

One can also compare at exactly the **same** number $e=l+2p$ of designated positions and $t=N-k-\lfloor .66e\rfloor$ as in the four-letter prescription of 28A §2.2. On the single sites use radius fraction $1/80$ instead. The same Rayleigh lower bound exceeds $1-.65$ and the volume rate is below $.12$, since $(3\cdot80^{80})^5<2^{48}79^{395}$. On pairs keep the previous test. It suffices that $.65l+1.507p<.66e$ by a fixed linear margin. The resulting coefficient is at least
\[
                   1.5+(.34e-.060l-.0565p)/N-o(1).
\]

| $e/N$ | $l/N$ | $p/N$ | $(N-k-t)/N$ | lower coefficient before $o(1)$ |
|---|---|---|---|---|
| $.60$ | $.55$ | $.025$ | $.396$ | $1.6695875$ |
| $.90$ | $.82$ | $.040$ | $.594$ | $1.75454$ |

Round $e,p$ down and set $l=e-2p$. Any $e$ prefix-only positions work by pairing arbitrary positions in order. For strict inclusion use the marked positions first after the cut, each designated child reading its own parent in just one slot with a fresh other operand. Give every remaining unmarked gate a nonzero suffix input. Exactly $e-p$ gates at the cut can now have both operands prefix-only, yet all $e$ pass the new rule. This is strict inclusion of descriptions at the stated cut and count, without asserting anything about other cuts, optimal presentations or a universal improvement.

Here is a stress test on applicability. In a dense ordered program a gate $i>t$ has both slots prefix-only with probability $4^{-(i-t-1)}$ when both earlier-product masks are uniform. Requiring the immediate predecessor makes all but the first impossible. At the early cuts in the two numerical examples, a random compression of a dense bank of length $>N$ to $\eta N$ rows is also unlikely to help. Its projection on the post-cut dense coordinates has rank $\eta N$ with probability $1-o(1)$ for sufficiently small fixed $\eta>0$, by union over nonzero combinations. Each new independent mask on that bank then projects to zero with probability at most $2^{-\eta N}$. Further independent rows in an enlarged bank do not lower this rank. A final deterministic multiplication using the previous product cannot be a parent there. This checks the essential failure of the test on 27A with fixed slack, and one can take a slowly vanishing slack diagonal. The high rank measured here is on formal columns. A special semantic simplification would have to be proved separately.

## 3. Trusted use of one common program

### 3.1. Interface, compiler and soundness

Use the hierarchy on [Williams, PDF p. 8, Theorems 2.1–2.2](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=8) and the projection theorem of [Ben-Sasson and Viola, PDF p. 3, Theorem 1.1](https://eccc.weizmann.ac.il/report/2014/017/download/#page=3). As in 26A §3.3 use a unary computation of time $2^m$ outside nondeterministic time $2^{m-\lceil\log m\rceil}$. The projected verifier has seed length and proof address width $m+O(\log m)$, polynomially many reads, perfect completeness and soundness at most $1/2$ eventually. Use a single tagged word of width $N=m+O(\log m)$. Route each projection from the seed by single-coordinate overwrites. A permutation can be done by swaps through a scratch bit, followed by repetitions, constants and complements. Tag the intermediate tables separately. Charge disagreement on each transition. Condition on at most two seed bits per transition to make its two addresses translates of a common affine map. Honest intermediate values read the proof after all remaining overwrites, so collisions are consistent.

For clause falsities $u,v,w$ and an auxiliary bit $z$ use
\[
                 uv-2uz-2vz+3z+zw\ge uvw ,
\]
with equality for $z=uv$. Here the penalties use ordinary integer arithmetic. The part before $zw$ is $3z,z,1-z$ according to $u+v=0,1,2$. Use $2ab=a+b-(a\oplus b)$ to obtain single and translated signed means. On NO inputs every proposed word pays at least $1/2$ in expectation, and an honest YES word pays zero. A certified upper bound strictly below $1/4$ suffices. Each seed rejected by the terminal proof either pays for a broken route or pays at least one at the clauses. One can take the lexicographically first perfect proof with honest tags on YES and zero elsewhere, on recognizable increasing padded widths. Expansion over all seeds and NP prefix queries put the word in $\mathsf E^{\mathsf{NP}}$. A fast nondeterministic simulation cannot use that oracle.

The internal counting input is the single-program bound $O^*(2^{\gamma s})$, $\gamma=23210/28371$, derived in 26A §3.1. Here are two concrete ways to use trusted syntax.

1. Substitute the two affine maps, and do joint elimination in gate order. In a dictionary of actual free input bits and already computed products, strip constants from both operands, putting the resulting affine correction in the wire value. Zero or equal homogeneous operands need no product. For independent operands $a,b$, use the first two distinct members $p,q$ of the sorted triple $a,b,a+b$. The product is $pq$ plus zero or one of $p,q$, since $p(p+q)=p+pq$. Intern the common plane once, including matches at different indices. Induction proves each substituted wire formula. Count the desired affine readout on this single DAG. A simpler bound is $s+D$ where $D$ is the number of product gates reached from changed raw or tag offsets, marking any use of a marked output. This bound works without plane matching.
2. Allow an affine decision tree on the common seed. At a leaf choose either endpoint as the actual reference and append $h$ arbitrary product gates. Supply any other endpoint wires as affine masks of this extended trace. Check the specific guessed circuit's raw substitutions and **each** proposed gate relation by counting a violation bit, using one extra product. A zero count is equivalent to a pointwise identity on that leaf. Gate induction certifies the other run. The same method checks the output link. Alternatively prove only a final prediction by a separately verified identity. A prediction by a small independent seed program can be compared against its own target in a single count, with its error charged by the triangle inequality. Arbitrary unverified predictions cannot be used. With exact links, count the paired sign by the affine readout and weight by the leaf probabilities. All gates, leaf descriptions, domain tests and guesses must fit the clock.

The first compiler works whenever $\gamma(s+D)<(1-\epsilon)m$ for fixed positive slack and likewise for its smaller actual gate count. In particular $D\le .17m$ suffices at $s\le 21N/20$ for large $m$. The second method with the separate full-reference bill uses $\sum_i 2^{\gamma(s+h_i)}$ up to polynomial factors for the leaves of one pair. The simpler sublinear overhead regime covers every fixed $s/N<1/\gamma$, including $6/5$. Reject on failed identities or exhausted budget. For approximate links use the absolute coefficients of the score in the error bound. These are sound tests on every guess. To obtain a hierarchy contradiction one needs, under the assumed containment, **some** honest guess covered on every sufficiently large YES length. A short tag by itself gives no such bound on $D$. Even the first input $t$ of a chain of products with fresh raw bits can affect every gate in the chain.

**A direct test of the difference, without a second trace certificate.** Treat the raw bits and all product values of the first run as formal coordinates $W$. An affine sign of these coordinates can be counted with just the first program. At each node keep linear equations on $W$ and the currently needed differences as affine forms on the node. Start with the raw constant flips. If the next two operand differences are $\alpha,\beta$ and the known first operands are $U,V$, its difference on the node is the explicit quadratic
\[
                         \alpha V+\beta U+\alpha\beta .
\]
When its polar rank is $2r$, change coordinates on the node to split off $r$ disjoint cross terms, and partition by one linear bit of each pair. The remainder is affine. Gaussian elimination suffices, including at rank zero. These are formal-coordinate cells, so some may contain no true trace, which is harmless. One may process a layer before splitting, retaining only combinations of differences entering later operands or the final output. In this case use a subspace on which all their polars vanish, obtainable for instance by processing the forms in order and restricting the current space. Check the claimed subspace by direct matrix multiplication. This can exploit cancellation inside the propagation equations.

At a leaf of codimension $h$ the output difference is affine. Its sign times the leaf indicator sums by $2^h$ single-program counts, expanding $[L=c]=(1+(-1)^{L+c})/2$ for independent tests. This handles empty real fibers with their exact multiplicities. The total bill is $O^*(2^{\gamma s}\sum_{\rm leaves}2^h)$, at most $O^*(2^{\gamma s+2H})$ at maximum depth $H$ in independent bits. At $21N/20$, $H\le .07m$ fits with fixed slack. This verifier uses the full tag coefficients throughout propagation, including affine constants. For $z_1=tx$ and $z_i=(z_1+a_i)b_i$ with raw $a_i,b_i$ and a tag flip, every gate is reached. The differences are $x,xb_i$, so one common pin suffices for all of them.

This last construction has a useful boundary. Even an arbitrary affine partition in the coordinates of one run, with a free prediction at each cell affine in those coordinates, is subject to the next representation bound in §3.3. Its hypotheses there extend to such partitions because fixing the reference's private inputs turns its entire trace into constants in the opposite private variables.

### 3.2. An actual graph-preserving cheat, and its limit

The strongest indistinguishability request is impossible literally. Ordered mask lists including all affine constants and the readout determine every output by induction. A linear scan distinguishes any two different lists. Even without the syntax, two different output functions disagree on some point, itself a possible one-run test. The cost of finding such a test uniformly is a separate question. Even the complete joint law of **all operands** in one run suffices as information for a translated pair when the trace coefficients, constant changes and readout are known. Given the operand vector, start with no differences and compute each $d_i$ from the preceding $d$ by the product difference formula of §2. The readout difference is then fixed. Materializing this law can be expensive. Information sufficiency alone gives no fast algorithm.

Here is a boundary example with identical graph, raw homogeneous masks, tag coefficients, readout and even **all product outputs jointly in law** per tag. Let $X$ be $a$ seed bits, $Y$ be $b$ more, and let $R$ be a full row rank $b$ by $a$ code generator of row-space minimum distance $d$. At tag $t$ use $3b$ gates
\[
        P_i=(1+t)(RX)_i,\qquad Q_i=t((RX)_i+c_i),\qquad
        Z_i=(P_i+Q_i)Y_i,\qquad C=\sum_i Z_i .
\]
Use $c=0$ honestly and $c=e_1$ to cheat. A consistency edge between tags 0 and 1 now fails on exactly half the seeds, since the difference is $Y_1$. An alternating equality cycle has the same average penalty. Only one affine **constant** changed. For any fewer than $d$ named $X$ coordinates, the vector $RX$ is uniform independently of those coordinates, by independence of the row spaces. At each tag the inactive bank vanishes and the active one is uniform, so every statistic of all product outputs, $Y$, the final bit and those coordinates is identical. This holds query by query even for adaptive exact statistics of this kind. On the support of the changed row one can detect the flip by comparison to its parity. The seven-row instance in the probe has row weight four on that row, distance four and $s/N=21/20$. Asymptotically take $a+b+1\sim20b/7$. A uniform generator has linear distance with high probability by the union bound $2^{b-a}\sum_{i<d}\binom ai$ for sufficiently small positive relative distance.

The first compiler detects this cheat directly, simplifying the restricted product inputs and reusing the homogeneous planes. An unrestricted raw parity probe also distinguishes it. In particular the example is not an obstruction to a verifier that trusts the constants. It identifies a loss in discarding them while retaining the DAG and the single-run distributions just specified.

### 3.3. Attack the compiler even with the entire syntax available

Here is a worst-case **representation** obstruction to the second test. The verifier can inspect all masks and constants, choose pieces after inspection and change reference orientation on each piece. More generally allow any partition whose cell $i$ is specified by affine equations in the seed and the chosen reference trace for that cell. On each leaf $i$ it must express the opposite endpoint, or equivalently the paired XOR, by an affine readout of the reference, raw input and $h_i$ further arbitrary products. We even grant the identities for free. There is a perfectly satisfiable routed clause, with two tag bits and $s/N\to21/20$, for which constant predictive advantage requires
\[
                      \sum_i 2^{\gamma(s+h_i)}
                              \ \ge\ \Omega(2^{\gamma(s+B)}) ,
                         \qquad B/N\longrightarrow 1/4 .             \tag{8}
\]
Thus the full-reference pricing fails its clock. With $h_i=0$ the stronger inequality before interpolation in the proof requires $\Omega(2^B)$ leaves, already too costly with a full-reference count per leaf. In particular this applies to the direct difference calculation. This is a statement about a specified bill. In particular, pruning gates **before** pricing, changing the reference to a third tag, or evaluating a signed aggregate without predicting this endpoint are outside (8).

Use four private $B$-bit blocks $x,y,u,v$, one common bit $r$ and tag bits $a,b$. Let $\pi$ apply $D=\lfloor B/10\rfloor$ triangular operations, in order, adding the product of current coordinates $i,i+1$ to coordinate $i+2$ for $i=1,\ldots,D$. This is an invertible map fixing zero. Set
\[
 P=\pi(ax)\cdot(y+r{\bf1}),\quad Q=\pi(bu)\cdot(v+r{\bf1}),\quad
 C=(1+b)P+(1+a)Q+PQ .
\]
The cost is $4B+2D+3$ on $4B+3$ bits. At tags $(1,0),(0,1),(1,1)$ the answers are $U,V,UV$ for the two full channel bits $U,V$. Take clause falsities $U,V,1+UV$ and honest auxiliary $UV$. All four $(U,V)$ patterns occur and the charge is always zero. There is a paired $UV$ term between the first two addresses in the prescribed expansion. The example tests that per-term procedure. It is not a hard unary PCP.

On the first tag every gate value is independent of $u,v$, even though the raw bits remain available. Fix the other seed bits. The other endpoint on the $2B$ free bits has normalized Walsh magnitudes exactly $2^{-B}$, by summing first over $v$ and using bijectivity. The same proof applies with sides exchanged. On any affine subset, the contribution of any affine prediction, normalized on the **whole** private cube, has absolute value at most $2^{-B}$ by expanding the affine indicator in characters with coefficient absolute sum one. For the $h_i$ extra products, split on one now-affine operand of each. At most $2^{h_i}$ further flats result, with an affine prediction on each. Average over the fixed seed bits. Thus regardless of the actual selected leaf or direction its absolute contribution is bounded by $\min(1,2^{h_i-B})\le2^{\gamma(h_i-B)}$. Constant correlation gives (8). This argument permits unequal leaf dimensions, zero-measure sections and a verifier that knows the full common DAG. The private bound is tight for ordinary inner product with identity permutation by predicting just the first $h_i\le B$ terms on the whole cube. With the indicated triangular updates, $\gamma(21/20+1/4)>1$.

The third tag in this very construction exposes both channels. A verifier allowed to use it as an intermediate program can check the restrictions by the explicit identities and count the interactions there. This demonstrates why even (8) cannot close the door for arbitrary trusted compilers. There is no indistinguishable alternative to a fully specified program, and no coverage theorem here at $1.01N$.


## 4. Signed sums over mask classes

### 4.1. What an entire affine class computes

Use the common-error experiment of 28A §4. Add $e_i$ to the result of product $i$ in both runs. Define
\[
 H(e)=\mathbb E_x(-1)^{C_e(x)+C_e(x+\delta)},\qquad
 G_\kappa=\mathbb E_e H(e)(-1)^{\kappa\cdot e}.
\]
These are exactly the groups obtained by multiplying the two error Fourier expansions and collecting masks of XOR $\kappa$. In particular $H(0)=\sum_\kappa G_\kappa$. For an arbitrary linear subspace $V$ of the mask space, and arbitrary masks $k,t$,
\[
 \sum_{\kappa\in k+V} (-1)^{t\cdot\kappa}G_\kappa
       =\mathbb E_{u\in V^\perp}(-1)^{k\cdot u}H(t+u).                \tag{9}
\]
Indeed the character sum over $V$ selects $e+t\in V^\perp$. One charged approach to the right side uses the dimension of the **image** of the variable errors: if the responses depend only on a linear image $Me$, cancel when $k$ is nonzero on $V^\perp\cap\ker M$, otherwise sum on $M V^\perp$ with the induced character. The expense of computing a response on that image remains. The two disjoint blocks in 28A §5.3 can be summed separately at zero, but a common linear mixing can destroy the product.

Here is a test of a stronger idea, summing by low real matrix rank along a split of the mask coordinates. It gives a nearly extremal lower bound for the **rank**, including classes where many terms actually contribute. It will be important that the conclusion does not give the same bound for the cost of a scalar sum.

### 4.2. One coupled program with two genuinely active evaluations

Take even $n$, $m=\lfloor19n/21\rfloor$ for the infinite family, $n/2<m<n$. Partition $[n]$ into $m$ groups, $n-m$ doubles and $2m-n$ singletons, with map $j(i)$ listing the doubles first. Inputs are $x\in\mathbb F_2^m$, $y\in\mathbb F_2^n$ and bits $t,a$. Shift **only** $t$. The following description has $s=2n+1$ on $N=n+m+2$ inputs. Its raw rank is $N$ from the first bank and the product $at$. The density tends to $21/20$.

Use one-based numbering below. First form the $n$ products $z_i=(x_{j(i)}+t)y_i$. Take an invertible $n$ by $n$ binary matrix $L$ and the vector $b=L^T z$. Define a function $f$ of $b$ by
\[
 \begin{split}
 w_1=b_1,\quad w_2=b_2,\qquad
 w_i&=b_i+w_{i-1}B_i(w_1,\ldots,w_{i-2})\quad(3\le i\le n),\\
 g&=w_n B_{n+1}(w_1,\ldots,w_{n-1}),\qquad f(b)=(-1)^g .
 \end{split}                                                        \tag{10}
\]
Every $B_i$ is a linear form of odd weight. Use $C=(1+at)g$ with the last two products $at$ and the final multiplication. These gates realize exactly $n+(n-2)+1+2$ products. All choices can be specified deterministically by finite search for the properties proved below. The finite examples use actual listed or reproducibly generated matrices.

Let $E$ be the first $n$ errors and $F$ the next $n-2$ errors, and let $J$ delete the first two coordinates. Let the next two errors be $e_g,e_h$, at $g,at$ respectively. The last error always cancels. All $E,F$ affect the rest solely by the displacement
\[
                           u=L^T E+J^T F .
\]
Write $z_i=x_{j(i)}y_i$ for the first bank at tag zero and $z'=z+y$ for the other. Put
\[
 A(u)=\mathbb E f(u+L^T z),\qquad
 B(u)=\mathbb E f(u+L^T z)f(u+L^T z').
\]
The two banks have identical marginal laws. For $a=1$ exactly one copy of $g$ is selected, including its error, and for $a=0$ both are selected when $e_h=0$, neither when $e_h=1$. Hence
\[
       H(e)=\tfrac12(-1)^{e_g}A(u)
                   +\tfrac12\big([e_h=0] B(u)+[e_h=1]\big).          \tag{11}
\]
In particular the clean response includes a true paired term. In fact $B(0)<1$ whenever $f$ is nonconstant, since $x=0$ allows every $z'$ with $z=0$.

All nonzero frequencies on the first $2n-2$ error coordinates are in the linear code
\[
                         \mathcal D=\{(Ld,Jd):d\in\mathbb F_2^n\}.     \tag{12}
\]
For each $d$ the flag slices $(\kappa_g,\kappa_h)=(1,0),(0,0),(0,1),(1,1)$ are respectively
\[
 \tfrac12\widehat f(d) 2^{-\nu(Ld)},\qquad
 \tfrac14(\widehat B(d)+[d=0]),\qquad
 \tfrac14(\widehat B(d)-[d=0]),\qquad 0 ,                             \tag{13}
\]
where $\nu$ counts groups meeting the support. For the first formula, averaging $(-1)^{(Ld)\cdot z}$ over $y$ forces exactly those $x$ bits to zero. The other formulas follow by transforming the two flags. Hats here are normalized. Formula (13) is a signed calculation. Both the code support and its by-now summed coefficients matter.

### 4.3. Many coefficients at the smallest nonzero quadratic scale

A useful set $S$ of $d$ has size $2^{n-O(\log n)}$ with
\[
             |\widehat f(d)|=2^{-n/2}\quad(d\in S),\qquad
             2^{n/2}\widehat f(d)\in\mathbb Z\quad\text{for every }d. \tag{14}
\]
Here is a proof adapted to the coupled construction, with no unused raw bank. Change the uniform variable $b$ to $w$ using the triangular bijection in (10). The sign polynomial in $\widehat f(d)$ is affine plus
\[
                  \sum_{i\in I} w_{i-1} B_i,\qquad
                  I=\{i:3\le i\le n,\ d_i=1\}\cup\{n+1\}.
\]
Any quadratic sign has mean zero or $\pm2^{-r/2}$ for even polar rank $r\le n$. This follows by splitting off nonzero polar pairs in a linear basis until the remainder is affine, and summing each cross term. This proves integrality. Suppose $|I|=n/2$ and project the active $B_i$ onto the complementary variables outside $\{w_{i-1}:i\in I\}$. If these rows have rank $n/2$, summing on the complementary variables forces a unique active string. This gives equality in (14) for every choice of $d_1,d_2$.

Choose the odd rows independently and uniformly. Start the height at one for $w_1$. An inactive position adds one, an active removes one. The height immediately before an active step is the number of available complementary variables minus the number of earlier active rows. The first active row is odd, so nonzero. Thereafter at least one earlier active variable is outside the projection, making the projected row uniform. Given previous independence the success probability is $1-2^{-h}$ at height $h>0$. All previous rows are supported in the available variables.

Take $k_0=\lceil\log n\rceil+2$ inactive steps, a balanced walk of length $n-2k_0-2$ never going below its starting height, and $k_0+1$ active steps including the required final one. The balanced portion has success probability at least $1-n2^{-k_0-1}$. The final product is at least $\prod_{i=1}^{k_0+1}(1-2^{-i})\ge1/4$ by separating the first factor and summing the remaining losses. At semilength $r$ there are $\binom{2r}r/(r+1)$ such balanced walks, subtracting the bad walks by reflection at the first negative step. This gives $2^{n-O(\log n)}$ candidates. Average to choose the rows and let $S$ consist of the successful frequencies, omitting zero if necessary.

We also need **variation** of the frequency bits. The function $f$ takes negative sign on one quarter of the cube by uniformity of $w$ and the nonzero final linear form. Hence zero is in its Fourier support. Every $b_j$ is essential. For a given $j\ge2$, choose one trajectory with all $w_i=1$, and flip just $b_j$. The new $w_j$ and all later $w$ are zero since the later $b_i$ in the original trajectory were zero. The final product changes. For $j=1$ the change starts at $w_3$ since $B_3=w_1$, with the same result. Thus every coordinate occurs somewhere in the support. This also verifies that the indispensable right mask coordinates in (12) vary in (13).

### 4.4. No coordinate factorization and nearly maximum balanced rank

The following estimates hold simultaneously for some invertible $L$, in fact with probability tending to one for uniform invertible $L$ given (14).

* The minimum nonzero weight of $\mathcal D$ is greater than $n/8$ eventually. For fixed $d\ne0$ the image $Ld$ is uniform off zero. By listing words on the $2n-2$ coordinates and allowing four lifts of $Jd$, the failure probability is at most $4\sum_{i\le n/8}\binom{2n}i/(2^n-1)$. Use $H_2(1/16)<3/8$.
* For **every** subset $P$ of the $2n-2$ main coordinates, the rank $r_P$ of the projection in (12) is at least $\min(n,|P|)-O(\sqrt n)$. To see this take independent random entries in $L$ before conditioning. If $P$ contains $b$ right coordinates and $a$ left ones, the right coordinates pivot, leaving an $a$ by $n-b$ independent matrix. Deficiency $\ge h$ below the smaller dimension costs at most $4\,2^{-h^2}$, by counting $h$-dimensional subspaces of the smaller side killed by the matrix. The count in dimension $u$ is at most $4\,2^{h(u-h)}$ by counting bases and using the product bound of §4.3. Take $h=\lceil 2\sqrt n\rceil$ and union bound. Conditioning on invertibility costs at most a factor four.
* Every left coordinate varies on the support of (13)'s first slice. Indeed $S$ spans dimension at least $n-O(\log n)$ by its cardinality. A uniform nonzero row annihilates this space with probability $2^{-n+O(\log n)}$. Use the zero frequency and union bound.

Fix the flags at $(1,0)$ and flatten the array across $P\mid Q$. A row has at most $2^{n-r_P}$ nonzero entries, a column at most $2^{n-r_Q}$. Greedily choose a nonzero entry and remove all rows incident to its column and columns incident to its row. This removes at most $2\cdot2^{2n-r_P-r_Q}$ entries each time and gives a diagonal submatrix up to permutations. Consequently the **real** rank is at least
\[
               2^{r_P+r_Q-n-O(\log n)}
                  \ \ge\ 2^{\min(|P|,|Q|)-O(\sqrt n)} .               \tag{15}
\]
The difference of two in the total coordinate count is absorbed. This includes balanced splits in any ordering, and fixing the two flags can only lower the rank relative to a full flattening. Since a balanced side has $n+O(1)$ bits, this is sharp up to $o(n)$ in the exponent.

For a smaller side of size between one and $n/8$ in the main coordinates, a product factorization of this slice would force a Cartesian support. Two distinct entries agreeing off that side would violate the distance bound. Variation rules out a singleton projection. Together with (15) this rules out any split separating main coordinates. The flags cannot lie on opposite sides either. Their joint support includes $(1,0),(0,1),(0,0)$ and omits $(1,1)$. Indeed $\widehat B(0)<1$ by $B(0)<1$ and $\widehat B(0)>-1$ since $y=0$ gives equality. Nor can they together factor from the main coordinates. Subtracting their $(0,1)$ slice from $(0,0)$ gives a nonzero point mass at zero, whereas $(1,0)$ has large support. This proves indecomposability after discarding just the unavoidable last zero mask. It is coordinate indecomposability. Equation (12) itself gives a change of linear coordinates.

### 4.5. Summing large classes before taking rank

Consider $q=\lfloor n/4\rfloor$ of the singleton positions, last in the left list. Split $p=Ld=(a',v)$ with $q$ high bits $v$ and denote the space of these high directions by $V$. Keep the $(1,0)$ flag slice. On the left group masks by $a'$. On the right group by the cosets modulo $J L^{-1}V$. Sum **all** entries in each resulting cell, optionally multiplying by any signs on the original entries. Every row of this compressed matrix has at most one occupied column by (12), and any column can receive at most four rows by $\dim\ker J=2$.

With high probability over the same $L$, at least $2^{n-q-O(\log n)}$ rows have both of the following properties.

1. The word $(a',\mathbf1)$ belongs to $LS$.
2. At least $2^{q-O(\log n)}$ words $(a',v)$ belong to $LS$.

Indeed let $\alpha=|S|/(2^n-1)$, inverse polynomial or larger. For uniform invertible $L$, indicators of membership in $LS$ for distinct nonzero vectors have the law of two draws without replacement by linear independence over the binary field. Thus the count in any fixed set of nonzero positions has variance at most its mean. The first property holds on at least $\alpha 2^{n-q}/2$ rows with high probability. For a row the expected count in the second test is at least $\alpha(2^q-1)$ and the probability of falling below half this is $O(1/(\alpha 2^q))$. By Markov the number failing the second is $o(\alpha 2^{n-q})$ with high probability. The previous estimates all survive this selection.

In each such row the entry at $v=\mathbf1$ is **nonzero**, with magnitude $2^{-1-n/2-\nu(a',\mathbf1)}$. Every other entry is an even integer multiple of that magnitude by (14), since omitting even one of these singleton bits decreases $\nu$. Hence every signed sum in this row is nonzero by parity. This argument is simultaneous over sign choices, including all characters and the actual all-plus summation. We have a compressed real rank of at least
\[
                              2^{n-q-O(\log n)},                      \tag{16}
\]
within a polynomial factor of the row bound, after combining exponentially many **nonzero** contributions in the certified cells. The same proof works with any fixed linear $q$ bounded away from zero and with $q$ no larger than the number of singleton groups, provided $n-q=\Omega(n)$. This tests a family of linear quotients. It does not quantify over all possible changes of basis or adaptive contractions. Parity at a small scale is an exact obstruction and gives no constant additive lower bound.

### 4.6. A scalar algorithm that defeats the rank obstruction

Even at the clean setting this array does not require an explicit rank factorization. For a subset $I$ of the $m$ groups, define $\mu(I)$ as the average of $f(L^T z)$ with coordinates outside the groups of $I$ zero and the others uniform. Given the selector $x$ of support $I$, the vectors $z,z'$ depend on disjoint portions of $y$. Equation (11) gives
\[
                    H(0)=2^{-m-1}\sum_{I\subseteq[m]}
                                    \mu(I)(1+\mu(\bar I)).           \tag{17}
\]
Build an array indexed by the exact group support by adding $f(L^T z)$ over $2^n$ words $z$. Accumulate subset sums by adding the entry lacking group $i$ into each entry containing it, successively for every $i$. Divide by the number of strings on the selected coordinates. This obtains all $\mu$ in $O^*(2^n+2^m)$ time and $O^*(2^m)$ space with polynomial bit lengths. This also applies to arbitrary suffix functions with this selector interface, and to two distinct suffix functions by computing two arrays. The proof uses conditional independence and need not inspect the matrices in (15)–(16).

For the present description $n=(s-1)/2$. Thus high signed ranks survive in a coupled, full raw rank circuit that admits a fast aggregate algorithm. This is an obstruction to low-rank representations of the indicated arrays, **not** to the scalar clock, and cannot establish a $2^{.99s}$ lower bound. Conversely general programs need not present the selector interface, and no general algorithm beating that clock is obtained here.


## 5. Finite checks and scope

Run in the worktree root with

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_29a_nonanchor_mc_trusted_syntax_and_signed_mean/probe_seam29a.py)
~~~

The standalone script uses integers and exact fractions. It checks assertions, warnings, bytecode mode, CPU affinity, niceness and the memory limit. The generators have separate fixed seeds in the source. Truth tables and exhaustive small matrix checks are audit costs. The final captured run exited zero with empty standard error.

* **Affine joins.** There are 1,275 ordered pairs of planes for the local determinant estimate and 18,520 nonempty four-by-four incidence graphs without an all-one two-by-two for the double count. On six bits the two triangular samples at 9 and 10 gates have exact minimum maximum widths 8 and 9 by subset dynamic programming. Two with a compressed bank at 9 and 11 gates have widths 6 and 9. The greedy retained sizes are respectively 12, 10, 11 and 12. The join check also exercises actual splicing of traces with disjoint triple changes.
* **All layer types.** On eight bits use triangular prefixes of lengths 5, 6, 9, one growth product, two compression rows, banks of 3, 4, 6 products, then 1, 1, 2 pattern products and one terminal triple. These are small tests of the operations only. The first two cannot meet the asymptotic distance premise of 27A's coding argument. The search selects nonconstant wires, full raw rank, at least one nonconstant derivative system, and no trace grid with three independent directions on each shore. The successful trial numbers were 29, 1 and 1, so these are selected examples, not frequency estimates. The grid check exhausts every basepoint and triple of independent offsets on one side, testing the span of all compatible offsets on the other.

| Gates | Greedy size | Prefix-only positions at cut 3 | Disjoint dependent pairs there | Nonconstant derivative systems on prefix-affine planes through zero | Feasible |
|---|---|---|---|---|---|
| 12 | 20 | 2 | 1 | 1278 | 54 |
| 14 | 13 | 4 | 0 | 972 | 109 |
| 20 | 6 | 2 | 1 | 261 | 4 |

* **Changes and costs.** Separate six-bit systems of positive derivative rank give 7,398 feasible, including 5,097 missing the basepoint, and 1,758 infeasible. There are 7,400 label collisions with actual selected changes in the pin test, 1,732 extra parent charges and 915 saved charges. These count rule applications, without assuming each pin costs a dimension. The script verifies the hyperplane counterexample, local transforms, weighted layer identities, small nonnegative convolution certificates and all stated asymptotic rate margins by integer comparisons.
* **Trusted syntax.** The shortened binary code on 12 positions has dimension seven and distance four. There are 298 nonempty sets of up to three observed positions. Entire product traces with all $Y$ values match in law on each tag. The disagreement rate is $1/2$. The script checks 599 nonconstant translated readouts for the plane compiler. The direct difference test checks 238 nonconstant readouts, of which 237 branch. It independently evaluates all leaf counts by characters. A small triangular permutation with $B=4,D=2$ exercises 65,536 honest clause seeds with $r$ chosen from the two private halves, all four answer pairs, and both fixed-$r$ Walsh spectra. The affine bound also gets 4,656 tests on 291 positive-dimensional four-bit flats.
* **Signed masks.** The odd-row calculation checks 6,160 row and active-set combinations at dimensions 4 and 6, with 1,672 full ranks, each tested at all four low-bit choices. On nine products and nine raw bits the 512 error responses, each averaged over all 512 inputs, agree with (11)–(13), with 12 nonzero groups. Among the sampled coset identities 84 have at least two nonzero summands. At $n=10,m=8$ the description has exactly 21 gates on 20 inputs. All 24,310 unordered balanced main splits have $r_P+r_Q-n\ge4$, and the binary span of support differences is connected by row reduction. The clean paired mean is $33217/65536$, checked by direct averaging over $x,y$ and by the subset transform. The code also compares the actual gate recursion with the displaced core on 500 faulty evaluations.

The 21-gate example can be reconstructed with one-based variable indices represented by bits starting at the least significant. The masks $B_3,\ldots,B_{11}$ are $(1,2,1,8,2,13,88,127,241)$ and the rows of $L$ are $(304,922,310,888,11,205,680,960,795,218)$. In the last table, support is for $\widehat f$, full means the sufficient projected-rank certificate, certified rows use the all-ones pivot, multiple counts certified rows containing at least two full-rank terms and cancellation counts certified rows with strictly smaller absolute signed total than the sum of magnitudes. There may be additional terms without that certificate.

| $n,m,q$ | Support | Full | Distance of (12) | Certified | Multiple | Cancellation |
|---|---|---|---|---|---|---|
| 10, 8, 3 | 256 | 32 | 3 | 4 | 1 | 2 |
| 16, 14, 6 | 10435 | 536 | 4 | 11 | 8 | 11 |

All characters are checked on every certified row and all sign patterns on the eight-term rows. Neither finite row is used to infer asymptotic rank. The mathematical claims above rely on the proofs and the indicated external inputs. The outstanding steps are an explicit avoidance result or a gate-independent source of enough controlled changes, coverage for a trusted hierarchy verifier, and a fast scalar algorithm without the selector hypothesis. No separation of P and NP is obtained.
