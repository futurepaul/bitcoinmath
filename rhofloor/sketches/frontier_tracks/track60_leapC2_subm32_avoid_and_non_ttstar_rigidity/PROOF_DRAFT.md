# Finite rigidity transfer, Walsh bounds and range avoidance

## Scope and notation

All binary arithmetic takes place in $\mathbb F_2$. Write $R_A(r)$ for the minimum Hamming distance between $A$ and a matrix of rank at most $r$, and $|S|$ for the number of nonzero entries of $S$. A binary depth-two linear circuit is the existing triple $(U,V,S)$ with matrix $UV+S$. A printer $G$ avoids $y$ when $G(x)\ne y$ for every input. The statements of the three components appear with their original hypotheses in [track60_master_capstone](../../../RhoFloor/Frontier/Track60.lean#L11).

The formal results are finite inequalities and witness theorems. Complexity interpretations below count operations given explicit matrices, bases and gate descriptions. No asymptotic complexity comparison with earlier literature is required for any proof.

## 1. Wire cost across a rigidity interval

### 1.1 A telescoping transfer

Let $A$ have $n$ rows, any finite number of columns and a representation $UV+S$. Suppose $C>0$, $K\ge1$, $1\le l<u$ and
$$
R_A(r)\ge Cn^2/r\quad(l\le r\le u),\qquad
d_0\ge1,\qquad 2x/u\le d_0,\qquad 2^K d_0\le x/l,
\quad x=\sqrt C\,n.
$$
In particular $x>0$. We prove [dyadic_rigidity_to_depth2_wire_lb](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L154).

For gate $j$, let $a_j,b_j$ count the nonzeros in column $j$ of $U$ and row $j$ of $V$, and put $w_j=a_j+b_j$. At $d=d_0 2^t$, $0\le t<K$, retain the set $H=\{j:2d\le w_j\}$. Write $r=|H|$ and $s=|S|+\sum_{j\notin H}a_j b_j$. The retained product has rank at most $r$. Any discrepancy lies in the support of $S$ or the Cartesian rectangle of a discarded gate. Consequently $R_A(j)\le s$ for every $j\ge r$, including when one side of a rectangle is empty.

Each scale satisfies $2x\le dr+s/d$. For $r>u$ this follows from $du\ge2x$. For $r<l$, use $s\ge x^2/l$ and $2dl\le x$. Otherwise $rs\ge x^2$ and the result follows from $(x-dr)^2\ge0$.

Define
$$
P(w,d)=
\begin{cases}
2w-d & 2d\le w,\\
w^2/(2d)&w<2d,
\end{cases}
\qquad F(d)=2|S|/d+\sum_j P(w_j,d).
$$
If $w\ge4d$ the drop $P(w,d)-P(w,2d)$ is $d$. For $w<2d$ it is $w^2/(4d)\ge ab/d$. In the crossing case $2d\le w<4d$ the excess over $d$ equals $2w-2d-w^2/(4d)$, which is nonnegative by $(w-2d)(4d-w)\ge0$. The direct-wire term drops by $|S|/d$. Thus
$$
2Kx\le F(d_0)-F(2^Kd_0)<2\left(|S|+\sum_j w_j\right).
$$
Indeed $0\le P(w,d)\le 2w$, and it vanishes only at $w=0$. If the final potential vanished, every gate cost and $|S|$ would vanish, contradicting the positive total drop. This is where strictness and $d_0\ge1$ enter. The argument uses no logarithm or integral.

### 1.2 Explicit Legendre matrices

Take $B\ge256$, $p$ prime, $p\ge 2^B$. Oddness follows. Put
$$
K=\lfloor B/4\rfloor,\quad l=B^2,\quad u=2^{K+1}l,\quad
h=\lfloor B/3\rfloor-3,\quad C=(B/92)^2,\quad d_0=2\sqrt C\,p/u.
$$
Track 57's `legendre_entire_spectrum` at $M=2$ supplies both matrices with
$$
R_A(r)>\frac{B^2}{8192}\frac{p^2}{r}
\quad\text{if}\quad B^2\le512r,\quad16r+2B\le2^hB.
$$
This imported interpolation rounds to $k=2(\lfloor8r/B\rfloor+1)$, ensuring $16r\le kB\le32r$. Its denominator $8192$ is smaller than $92^2$. We use a narrower interval than the largest admissible one.

The integer estimate $B\le2^{\lfloor B/64\rfloor+6}$ follows from $n<2^n$. Also $4+(K+1)+(\lfloor B/64\rfloor+6)+1\le h$. Hence $16u+2B\le2^h B$. Since $64\cdot 2^h\le2^B\le p$, this implies $46u\le Bp$, giving $d_0\ge1$. The last endpoint inequality is equality by construction. Applying Section 1.1 gives
$$
|U|+|V|+|S|>\frac{\lfloor B/4\rfloor B}{92}p.
$$
The floor matters for nonmultiples of four. Choosing $B=\lfloor\log_2 p\rfloor$ yields order $p\log^2 p$. See [legendreHankelF2_depth2_wire_lb_logSq](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L270) and [circulantLegendreToeplitzF2_depth2_wire_lb_logSq](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L275).

## 2. Binary subspace probes

### 2.1 Row law and systematic coordinates

Take $V\in\mathbb F_2^{N\times m}$ and let $P$ be the law of $x^T V$ for independent Bernoulli-$\delta$ bits $x$. For a character $a\in\mathbb F_2^m$, put $\rho=1-2\delta$. Moving $V$ through the dot product and factoring the sum over the input bits gives
$$
\widehat P(a)=\prod_i\left((1-\delta)+\delta(-1)^{(Va)_i}\right)=\rho^{\mathrm{wt}(Va)}.
$$
In particular $\widehat P(0)=1$. For a probability law $p$ on a finite set $F$, $\chi^2(p\|U)=|F|\sum_x p(x)^2-1$. Character orthogonality makes the double sum in Parseval diagonal. Writing $W=\sum_{a\ne0}\widehat P(a)^2$, one obtains
$$
1+\chi^2(P\|U)=1+W,\qquad
1+\chi^2(P^{\otimes N}\|U^{\otimes N})=(1+W)^N.
$$
The last equality follows by expanding the product of squared row probabilities. [rowLaw_walsh](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L304) and [subspace_noise_chi2_eq_weightEnum](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L348) are algebraic identities. For dependent columns the enumerator counts messages with multiplicity. Independence identifies it with the ordinary code enumerator.

Assume $0\le\delta\le1/2$ and $V$ injective. There are $m$ coordinates on which projection of its image is injective. For $0\le a\le1$ the factors contributed by the other coordinates are at most one. Summing the projected weights over all binary strings on the $m$ coordinates gives $\sum_x a^{\mathrm{wt}(Vx)}\le(1+a)^m$. Walsh inversion at zero with $a=\rho$ gives $P(0)\le(1-\delta)^m$. Taking $a=\rho^2$ gives $1+W\le(1+\rho^2)^m$ in [subspace_systematic_basis_bounds](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L394).

For pairwise disjoint supports of size $k$, the support after addition is a disjoint union of exactly $\mathrm{wt}(x)$ sets. Hence $\mathrm{wt}(Vx)=k\,\mathrm{wt}(x)$ and
$$
1+W=(1+\rho^{2k})^m.
$$
This includes the actual support-to-matrix construction in [disjoint_support_weight](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L780) and the specialization in [disjoint_enumerator](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L413).

### 2.2 From small total divergence to a moment bound

Let $N\ge2$. Let $\mu$ be any finite probability law on indices $a$ with probe matrices $V_a$ and outputs $v_a\in H=(\mathbb F_2^m)^N$. The output map is arbitrary, so it may in particular be the rows of $AV_a$. Let $f(0)=1$ with $f(x+y)$ real positive semidefinite. A Hermitian shift-invariant Gram kernel on this group is real by symmetry. For any finite complex feature dimension the real quadratic form equals the squared norm of the weighted sum of features, as in [feature_shiftPSD](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L757).

Use the characters $\chi_S$ indexed by $S\in H$. Row orthogonality multiplied over the rows gives the inversion formula $f(x)=\sum_S w_S\chi_S(x)$. Testing positivity on the character $\chi_S$ shows $w_S\ge0$, and $\sum_S w_S=1$. For $M_t=\mathbb E_{a,a'\sim\mu} f(v_a+v_{a'})^{2t}$, independence gives
$$
M_1=\sum_{S,T}w_Sw_T\big(\mathbb E_a\chi_S(v_a)\chi_T(v_a)\big)^2
\ge\sum_S w_S^2.
$$

Fix one supported probe. Its character biases $\beta_S$ are products of the row biases above. Suppose $(1+W)^N\le3/2$. This follows from $NW\le1/4$ since $(1+W)^N\le e^{NW}$ and $e^{1/4}<3/2$. The same argument will also apply directly to $Nm\rho^{2k}\le1/4$ in the disjoint case. We have
$$
\sum_{S\ne0}\beta_S^2\le1/2,\qquad
0\le\beta_S\le1/2\quad(S\ne0).
$$
Indeed $(1+W)^2\le3/2$ implies $W\le1/4$. One nonzero row of $S$ gives a factor whose square is at most $W$ and the other factors are at most one.

Put $a_0=w_0$ and $u=\sum_{S\ne0}w_S\beta_S$. Then $0\le u\le(1-a_0)/2$ and $2u^2\le\sum_{S\ne0} w_S^2$ by Cauchy–Schwarz. The inequalities $a_0+2u\le1$ and $2a_0+u^2\le2$ imply
$$
(a_0+u)^4\le(a_0+u^2)^2\le a_0^2+2u^2\le M_1.
$$
This avoids a stronger restriction on $N$. For any $0\le b\le\sum_a\mu(a)\mathbb E f(\Delta V_a)$ there is a supported index whose response is at least $b$. Applying the bound there and Jensen to the even moment gives $b^{4t}\le M_t$ for every natural $t$. At $t=0$ the conclusion is equality. This proves [mTuple_shiftInvariant_chi2_welch_ceiling](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L618) with $W\le1/(4N)$ throughout the support.

### 2.3 Quantitative consequences and limitations

Assume $0<\delta\le1/2$ and strict gain $M_t<b^{4t}$. If every nonzero message of each supported matrix had weight at least $(\ln(4N)+m\ln2)/(4\delta)$ after encoding, $\rho\le e^{-2\delta}$ would bound each squared bias by $1/(4N2^m)$. Summation contradicts strict gain. Thus [overlapping_light_word](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L641) forces some supported probe to have a nonzero message below this threshold. For injective probes of dimension $O(\log N)$ this gives a nonzero codeword of weight $O((\log N)/\delta)$. A single light vector does not control the other basis vectors or the support cardinality. No general overlapping rank ceiling follows here without a further reduction.

For disjoint weight-$k$ probes with $1\le m\le N$, if $k\ge\ln(4Nm)/(4\delta)$ then $Nm\rho^{2k}\le1/4$, again impossible. Thus $k<\ln(4Nm)/(4\delta)\le\ln(2N)/(2\delta)$ since $m\le N$. This argument applies the exponential estimate to the full tensor product, avoiding the inference $m\rho^{2k}\le1/(4N)\Rightarrow W\le1/(4N)$, which fails for $m>1$ and positive bias at the boundary.

For a claimed natural rank $r$ suppose in addition $2^{mr} M_t\le b^{4t}$. The diagonal gives $1\le|\Omega| M_t$ by Cauchy–Schwarz, while $b\le1$ by normalized nonnegative spectral weights. Taking $\Omega$ to be all ordered tuples of $k$-element subsets, and giving overlapping tuples zero mass, gives
$$
2^{mr}\le|\Omega|=\binom Nk^m\le N^{km}.
$$
Taking logarithms and cancelling $m$ gives $r\le k\log_2 N$. The abstract version [disjoint_mTuple_ceiling](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L667) takes the cardinality and signal bounds explicitly. [disjoint_sparse_rank_bound](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L808) derives both for the concrete sample type.

### 2.4 Additive probes

For the all-ones $8\times8$ matrix, every weight-three vector has all-ones image. The matrix has rank one and a sum of three such images remains nonzero. This proves [odd_triple_obstruction](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L717). For two lists of length $m$, let $b,b'$ be their sums. Multiplicativity of $(-1)^x$ turns the row product into the two phases of $Ab$ and $Ab'$. Also $L(b+b')=0$ iff $Lb=Lb'$. For independent lists sampled from the same law, grouping by their image gives collision probability $\sum_z p_z^2\ge2^{-r}$ because $\operatorname{rank}L\le r$ gives at most $2^r$ images. The identities are [even_convolution_collapse](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L745) and [convolution_collision](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L832). Normalizing the phase sum by the row count gives the usual two-probe statistic for the convolution law.

## 3. Three-input gates

### 3.1 Affine hull peeling

[EasyGate](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L25) includes every affine output and every function $f(Lx)$ where $L$ is a binary linear map to three coordinates and some fiber of $f$ has size at most three. This includes all unbalanced three-bit gates, with any coordinate permutation or input sign absorbed into $f$. The parser for truth tables is external to Lean. The independent verifier constructs the affine, signed majority, signed multiplexer and signed AND-plus-XOR tables, checks the four disjoint class sizes $200,8,24,24$ after adjoining unbalanced tables to the first class, and checks their union.

Represent the remaining candidate inputs by a superset $z+W$. If a nonempty finite $F$ has $|F|\le\dim P$ for a binary subspace $P\le\mathbb F_2^3$, then, for any $x\in F$, the differences $y-x$ span a space of dimension at most $|F|-1$. Some vector of $P$ lies outside that span. A dual functional annihilating the span and nonzero on that vector is constant on $F$ and nonconstant on $P$. This proves [card_le_three_subset_proper_affine_hyperplane](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L29). The same proof works for translated fibers.

Set $P=L(W)$. If its dimension is three, restrict the chosen small global fiber to the translated image. For dimensions $0,1,2$, the smaller restricted fiber has size at most $0,1,2$, respectively. An empty fiber supplies an impossible output. Otherwise the dual functional just constructed pulls back to a nonconstant equation on $W$. Choose a matching point for the new origin and intersect $W$ with its kernel. For an affine gate use its own linear part, or contradict a constant. Each nonterminal step spends one output and drops dimension by at least one. Induction on remaining outputs with $|E|>\dim W$ proves [affineHull_peeling_200_nc03_avoid](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L135). At $N=m$ the identity printer is surjective.

### 3.2 Signed majority and multiplexer

Write $K$ for coordinates constant across the feasible inputs. For majority, if one signed input is fixed to $b$, demanding $1-b$ forces both other signed inputs to $1-b$. If all are fixed choose an impossible target. For a multiplexer with fixed selector choose the data input it reads, contradicting its value if fixed or forcing it if free. When the selector is free and a data input is fixed, demanding the opposite forces the selector away from that input. These alternatives give [single_gate_coordinate_forcing](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L159) even when a branch is already empty.

For a set $E$ of output labels let $V(E)$ be the union of its input sets. Choose a nonempty subset of smallest cardinality subject to $|V(E)|\le|E|$. Such a subset exists in any pool of at least $m>0$ edges. Deleting one edge shows equality, using nonemptiness of the incident set in the singleton case. All nonempty proper subsets are strictly sparse.

Fix $v\in V(E)$ and either bit. Initially $K=\{v\}$ and $U=E$ is unused. Maintain $|U|+|K|>|E|$ and $K\subseteq V(E)$. If $V(U)$ missed $K$, then $|U|\le |V(U)|$ would violate the invariant. Apply the forcing lemma to an incident edge. Either one output kills the branch or spending the edge fixes another coordinate, preserving the invariant. Induction on $U$ proves [minimalDenseSubhypergraph_avalanche_kill](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L264).

For the second branch, maximize a used set $F$ satisfying $|F|\le|V(F)|$ and such that each covered vertex belongs to a minimal dense block contained in $F$. The empty set qualifies. At $N\ge2m$ at least $m$ edges remain. A new minimal dense block cannot miss all used vertices, since adjoining it would preserve both conditions and increase $|F|$. At a shared vertex kill the zero and one branches on the two disjoint edge sets and combine the assignments. This proves [maj3_mux_linear_2m_avoid](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L355). At $N\ge3m$ either more than $m$ gates are easy or at least $2m$ are of the signed types, proving [mixed_232_linear_3m_avoid](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L360).

For [greedy_sharpness](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L392) take two triples of repeated edges on disjoint vertex triples. After their removal five edges remain, relabelled $015,124,023,034,145$. In path order the edge numbered $i$ contains $i$ and $i+1$. For any nonempty selected set $F$, its union contains all its indices and the extra vertex $1+\max F$. No further dense block exists. This shows a possible stall at $2m-1$ for $m=6$, without asserting optimality among avoidance algorithms.

## 4. Signed AND plus XOR

### 4.1 Reduction and integer certificate

Write a gate as $\ell_a\ell_b+x_c+\gamma$ with binary signed literals. Starting from $(K,S,y)=(\emptyset,\emptyset,0)$, [CherryStep](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L433) and [CherryReachable](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L444) track satisfiable peeling states reached by spending a cherry $(i,j)$ of unlinearized gates in one bucket $c$ that share a literal $\ell$ (with polarity) and demanding adjusted outputs zero and one; any satisfiable step forces $\ell=1$, fixing a new coordinate at cost two and preserving $|S|\le 2|K|$ and a nonempty fiber $\mathrm{Fits}(G,S,y)$. Choosing a reachable state maximizing $|K|$ yields three exhaustive, mutually exclusive exits: (1) if the linearized pool $T$ touching $K$ has $|T|>m$, peeling its affine extensions on the nonempty fiber avoids $G$; (2) if $|T|\le m$ and a cherry $(i,j)$ remains in $U=S^c\setminus T$, maximality forces the two-gate update $(y_i,y_j)=(\gamma_i,\gamma_j+1)$ to be unsatisfiable, giving an explicit avoided target; (3) otherwise $|T|\le m$ and $U$ has at least $N-3m$ outputs with literal-disjoint buckets. See [cherry_forced_linearization](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L497). Moreover, [cherry_matching_reachable_of_disjoint](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L576) proves that every cherry-free instance admits only the initial state $(0,\emptyset,\emptyset,0)$ with $T=\emptyset$ and $U=\mathrm{univ}$, certifying that the matching exit is forced and non-vacuous even when $N>3m$.

For an integer rectangular matrix $M$, set $A=MM^T$ and $f_i=u^TA^iu$. Every $A^i=BB^T$ by taking $B=A^j$ for $i=2j$ and $B=A^jM$ for $i=2j+1$. Hence $f_i\ge0$. Cauchy–Schwarz on $B^Tu,B^TAu$ gives $f_{i+1}^2\le f_if_{i+2}$. Induction gives $f_1 f_i\le f_0 f_{i+1}$, handling $f_{i+1}=0$ separately and otherwise cancelling the positive $f_i$. Thus $f_1^q\le f_0^{q-1} f_q$ for $q\ge1$. Columnwise Cauchy–Schwarz gives $f_q\le f_0\operatorname{tr}(A^q)$. Applying Cauchy–Schwarz once to $M^Tu,v$ now proves [andXor_pureZ_trace_soundness](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L657) entirely over the integers,
$$
(u^TMv)^{2q}\le(u^Tu)^q(v^Tv)^q\operatorname{tr}((MM^T)^q).
$$

Use a bipartite system with sides $I,J$, bucket edge sets $B_c$, endpoints $l(e),r(e)$ and signs $\sigma_e^2=1$. [pairedMatrix](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L980) puts coefficient $\sigma_e\sigma_d$ at $((l(e),l(d)),(r(e),r(d)))$ for each ordered pair of distinct edges in a common bucket, summing coincidences. For $w_e=u_{l(e)}v_{r(e)}$ and pair products $U,V$, expansion gives [paired_identity](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L992),
$$
U^TMV=\sum_c\left((\sum_{e\in B_c}\sigma_e w_e)^2-\sum_{e\in B_c}(\sigma_e w_e)^2\right).
$$
On matchings the diagonal-pair rows and columns vanish. If a binary assignment reaches the adjusted target $(1+\sigma_e)/2$ after XOR with the bucket bit, then $2w_e-1=s_c\sigma_e$ for a common sign $s_c$. Set $d_c=|B_c|$. Multiply by $\sigma_e$, sum, square and use $(p-q)^2\le2p^2+2q^2$. Since $(\sigma_e w_e)^2\le1$, we obtain
$$
H=\sum_c\big(d_c^2-2(\sum_{e\in B_c}\sigma_e)^2-8d_c\big)\le8U^TMV.
$$
With $H>0$, the strict inequality
$$
H^{2q}>8^{2q}|I|^{2q}|J|^{2q}\operatorname{tr}((MM^T)^q)
$$
rules out all binary $u,v$ and all bucket signs, by the norm bounds on $U,V$. This is [andXor_trace_certificate](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L1042). The test retains $\sum_c d_c^2$ instead of replacing it by its Cauchy lower bound. A negative margin cannot be raised to an even power to certify avoidance.

### 4.2 Expectation by counting walks

Let the symmetric dilation of $M_\omega$ be $D_\omega=\left(\begin{smallmatrix}0&M_\omega\\M_\omega^T&0\end{smallmatrix}\right)$. Assume a finite nonempty uniform sample space. At each vertex $x$ a fixed set of at most $\Delta\ge1$ colors is live. Each color $c$ gives one prescribed step $x\mapsto T(x,c)$ and an integer weight $Y_\omega(c,x)$ of absolute value at most one, zero off the live set. Summing these transitions must give $D_\omega$. This includes signed bucket matchings on fixed supports in either orientation. For paired matchings the color is the bucket, and the next ordered pair is forced by the two original matching edges.

Require [SingletonCancellation](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L845) at length $2q$. For any positions and vertex arguments, the mixed product has zero sum over samples whenever one color occurs exactly once. [independent_centered_cancellation](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L850) derives this from the condition that each centered entry has zero average against every function of the other colors. Independent centered buckets suffice. With independent edge signs a paired entry has mean zero because its two edges are distinct. The same mixed moments are preserved by $4q$-wise independence for products of $2q$ such entries, since they involve at most $4q$ signs. Arbitrary pairwise independence of the buckets alone need not suffice.

The left diagonal of $D_\omega^{2q}$ equals that of $(M_\omega M_\omega^T)^q$. Matrix multiplication expands each diagonal entry as the sum of closed walks indexed by color words. Off-support walks have zero weight. After averaging, singleton cancellation removes every word with a singleton color. Represent a remaining word by the map sending each index to the first index of its color. The resulting idempotent maps with $p(i)\le i$ and every fiber of size at least two are exactly [partitionsGE2](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L705). They have at most $q$ blocks.

Fix the start and partition. Number the live colors locally by distinct slots in $[\Delta]$. Record only the slot at each first occurrence. Inductively previous colors determine the current vertex. At a first occurrence its slot determines the next color, and at a repeat the earlier occurrence supplies it. The encoding is injective into at most $\Delta^q$ possibilities. Each surviving weight is at most one. With at most $k_*^2$ left starts, [matching_walk_trace_expectation_le](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L947) gives, after dividing by the sample count,
$$
\mathbb E\operatorname{tr}((M_\omega M_\omega^T)^q)
\le |\mathcal P_{2q}|\,k_*^2\,\Delta^q .
$$
One may use any positive upper bound for the degree, including one for an edgeless instance. The formal statement clears the denominator. It does not construct a BCH sample space or formalize a global stretch exponent. The finite verifier independently counts $|\mathcal P_6|=41$, checks all 512 signs of a Latin matching, and triggers the certificate with a separate orthogonal-sign example.

## 5. Tiled subspaces and exact rank-one rigidity

### 5.1 A bounded search in a coset

Use $q^2$ disjoint $k\times k$ blocks on a square of side $qk$, with indices transported by the canonical product equivalence. [extractBlock](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L14) selects a block and [tile](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L17) repeats a single $B$ everywhere. Each rank-$>r$ block must contain an entry differing from any fixed rank-$\le r$ approximation because restriction cannot increase rank. Sending each differing entry to its block proves [blockRankCertifier_sound](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L30),
$$
\#\{(i,j):\operatorname{rank}X_{ij}>r\}\ge s+1\implies R_X(r)>s.
$$
This is a sufficient condition. The formal domain has side exactly $qk$. For a larger square the same counting argument on a selected submatrix ignores the unfilled border.

Let $U$ be binary linear with every nonzero element of rank at least $2r+1$. Fix $Z$. For a block $(i,j)$ at most one $B\in U$ satisfies $\operatorname{rank}(B+Z_{ij})\le r$, since two would have difference of rank at most $2r$. Every failing candidate has at least $q^2-s$ low blocks. Double counting proves [blockTiling_doubleCounting_difference_cancellation](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L70) for any finite candidate subset,
$$
\#\{\text{failures at }Z\}\le h=\left\lfloor q^2/(q^2-s)\right\rfloor,\qquad 0\le s<q^2.
$$
If $s=q^2$ every candidate fails. At $s=q^2/2$ the factor can be two, so the shortcut $h=1$ requires a strict half bound.

Put $K=\ker(X\mapsto A\,\mathrm{vec}(X))$ and $d=\dim K$. The union over $Z\in K$ has at most $h2^d$ bad candidates. If $h2^d<2^{\dim U}$, any injection of $h2^d+1$ candidate indices into $U$ contains a winner $B_*$. For $X_*=\operatorname{tile}(B_*)$ it has $R_{X_*+Z}(r)>s$ for every $Z\in K$. If $A\,\mathrm{vec}(LR+S)+b=A\,\mathrm{vec}(X_*)+b$ with $L,R$ of inner dimension $r$ and $|S|\le s$, then $LR+S-X_*\in K$, contradicting the bound. This proves [mixedRigidityGen_sPos_tiled_coset_avoid](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L105).

For $2r+1\le k$, the Track 57 Gabidulin map uses $k-2r$ coefficients in $\mathbb F_{2^k}$ and represents the binary linear maps $x\mapsto\sum_{j<k-2r} c_j x^{2^j}$. A nonzero polynomial has kernel dimension at most $k-2r-1$ by its degree. Rank-nullity gives the separation and injectivity gives dimension $k(k-2r)$. [tiled_gabidulin_space](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L57) imports these facts, and [gabidulin_tiled_avoid](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L150) returns coefficients for the winning matrix. With explicit bases, enumerate the stated number of distinct candidates and all $2^d$ kernel elements in fixed order. Each certificate costs $O(q^2 k^3)$ binary operations by elimination. After basis construction the tests cost $O((h2^d+1)2^d q^2 k^3)$, polynomial for logarithmic $d$. This is the stated regime for WL57.2(b).

### 5.2 Switching

Let $M\in\{-1,1\}^{n\times n}$. Index both sides by $[n]\times\{0,1\}$. The sign at $((i,s),(j,t))$ is $(-1)^{s+t} M_{ij}$. [X_M](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L174) is its positive-entry indicator, with $n$ ones in every row and every column. Binary matrices of rank at most one are precisely outer products $uv^T$, including zero. The formal proof reindexes the existing rank-factorization theorem.

Set $a_i=u_{i0}-u_{i1}$ and $b_j=v_{j0}-v_{j1}$ over the integers. The four entries above $(i,j)$ start with two ones. Flipping an entry changes its cost by the negative of its sign, so the four costs sum to $2-a_iM_{ij}b_j$. Thus
$$
d_H(X_M,uv^T)=2n^2-a^TMb.
$$
Each component lies in $\{-1,0,1\}$. With $b$ fixed, replace $a_i$ by the sign of $(Mb)_i$, choosing $+1$ at zero. This weakly increases the value. Repeat on the other side. Conversely every sign pair is realized by complementary binary pairs. Minimization therefore gives [galeBerlekamp_eq_rank1_f2_rigidity](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L241),
$$
R_{X_M}(1)=2n^2-\max_{a,b\in\{-1,1\}^n} a^T M b.
$$
This maps a switching threshold to an exact rank-one rigidity decision by doubling the side and subtracting the threshold from $2n^2$. Transferring a hardness result would additionally invoke the hardness of the source problem. The Lean equality is independent of that premise.

## 6. Open questions

**WL60.1 is open.** A light word does not limit an entire correlated high-dimensional probe family. Stronger rigidity methods and wire lower bounds beyond order $p\log^2 p$ remain to be found.

**WL60.2 is open.** The $m^{3/2}$ AND-plus-XOR target, improvements for Goldreich4 and universal generators, and efficient extraction for superlogarithmic kernel dimension remain unresolved.
