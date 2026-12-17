# Seam 35C · Many omitted groups, branching SAT tests and nondeterministic replay

Stage 1 at `8e930a5776e0155a9e57bab58bb0bee205bf45de`. [Integer and rational checks](probe_seam35c.py). Logs are binary unless marked $\ln$. These are research proofs for independent review. No priority claim.

## Results and limits

Let $T=N_{\rm bits}$ be the **entire** padded 3-CNF string in §1. Count one addressed bit per step. A nonuniform layered Boolean BP has a public clock, width at most $2^s$, and arbitrary addresses at the vertices. Nondeterministic edges can depend on the answer. Local choices are existential, with no tape shared secretly across cuts. Include any persistent data in the vertex. Pad stopped paths. A randomized BP samples a deterministic BP independently of the input. Throughout, $0\le\delta<1$ and $s\le T^\delta$. The following are separate conclusions.

* **Many colors, arbitrary guesses.** Every polynomial-length exact nondeterministic BP deciding **either SAT or UNSAT** has syntactic read parameter $\Omega_\delta(\log^2 T)$. Section 3 also bounds the aggregate size of the possible probe sets between cuts of accepting paths. An input-inconsistent path counts in this definition. A bound on the number of probes on real paths alone does not give this result. It yields $t=\Omega_\delta(T\log^2 T)$ for syntactically balanced reads (maximum at most a fixed multiple of $1+t/T$), and for the more general local support budgets in §3. The same bounds hold for deterministic and randomized programs with success at least $1/2+2^{-T^\gamma}$, for each fixed $0<\gamma<1-\delta$, with constants allowed to depend also on $\gamma$. The randomized hypothesis on supports is applied to each selected BP, with the disjointness specified there. There is no guess charge for exact verification.
* **Unconditional polynomial bounds for small width.** Section 8 proves $tw^2=\Omega(T^2/\log T)$ for exact nondeterministic SAT and UNSAT and $tw\log(w+1)=\Omega(\epsilon^2 T^2/\log T)$ for randomized decisions with worst-case advantage $\epsilon>0$. Thus for $s\le c\log T$ the former is polynomially superlinear for fixed $c<1/2$ and the latter for fixed $c<1$ at fixed advantage.
* **Width specialization of the many-color proof.** With one query label per vertex, no read restriction and width $w$, both exact nondeterministic problems and the randomized problems at advantage $2^{-T^\gamma}$ for fixed $0<\gamma<1$ require $tw=\Omega_\gamma(T\log^2 T)$ (§3). In particular this is past $T\log T$ when $w=o(\log T)$, with the full squared logarithm for bounded width. It does not give a useful bound at $w=2^{T^\delta}$ for positive $\delta$.
* **Branching computation.** At any fixed number of groups $p\ge2$, the same construction forces $t=\Omega_{\delta,\epsilon,p}(T^{2-\delta-\epsilon})$ for every $\epsilon>0$ if each length-$\Theta(T)$ segment of a successful computation can omit one of $p$ designated parts, chosen separately on each segment and path (§4, precise quantifiers there). The inputs use nonlinear trees over shared linear forms. The proof uses the actual trace property, with no requirement that an arbitrary algorithm evaluate a tree in a prescribed order.
* **Adaptive verification beyond disjoint local paths.** At $s\le T^\delta$, the $\Omega(T\log T/\log\log T)$ bound for UNSAT holds with completely unrestricted choices in exceptional epochs totaling $O(T/\log^2 T)$ private probes and fractional covers in the remaining epochs (§6). The latter allow exponentially many different overlapping paths per input. Section 6.1 specifies the allowed weight loss, the partition and the dependence on fixed model parameters. No bound on the total guess count occurs. This result uses a different SAT test. It requires no bound on syntactic read or on the union of local address sets.
* **A barrier for adaptive omission proofs.** For any fixed $0<\theta<1$ there are time $o(D\log D)$, space $D^\theta+O(1)$ adaptive lookups on $D=\Theta(T)$ bits defeating simultaneous omission of large fixed groups, even allowing every block to choose **which** group it avoids separately on every input. In every fiber of the smallest group only $2^{o(m)}$ good assignments remain for group size $m\ge D^{1-\theta+\epsilon}$, $0<\epsilon<\theta$. Section 5 gives a stronger entropy threshold, the transition scale in the number of passes, and a matching lower construction up to lower-order terms in the exponent in a stated range. This strengthens the constant fractional deficiency obstruction of Seam 34C §5.1. It limits a proof strategy, even with hierarchical cuts. It gives no upper bound for SAT.

**Open here.** No general $T\log T$ lower bound at every polynomially sublinear space, and no superlinear bound here for fully unrestricted nondeterministic SAT or UNSAT at that space. Section 7 exhibits an exponential error in a checkpoint-only thinning argument even on a single dense endpoint class. Nothing here separates complexity classes.

### Starting points

The epoch approach comes from [Beame, Saks, Sun and Vee](https://homes.cs.washington.edu/~beame/papers/randomts.pdf), and the many-party direction from [Beame and Vee](https://homes.cs.washington.edu/~beame/papers/multibp.pdf). The direct starting arguments are Seam 32C §§2,4 (fixed omissions), Seam 33C §§2–3 (incidence counting and missing words) and Seam 34C §§1,4–5 (binary names, profiles and adaptive lookup). The distinction from choosing the SAT wiring after seeing an oblivious schedule is material. Here a **single** small circuit simultaneously handles all choices of omitted coordinates, including those selected after fixing endpoints, public coins or local witnesses. The proof below includes the needed estimates.

## 1. Loop I · a fixed branching test for unknown groups

### 1.1 Length and syntax

Use unary $f$ ones and a zero, Elias gamma of the positive clause count $C$, then three signed $f$-bit identifiers per clause, repeating the last literal to fill short clauses. Identifiers start at zero. Ignore trailing padding. The exact core length is
\[
             f+1+2\lfloor\log C\rfloor+1+3C(f+1).                    \tag{1}
\]
Invalid syntax can be rejected. Use an even scale $a$, $N=2^a$, $D=Na$, $f=a+20$. The $D$ independent bits form $N$ words of $a$ bits. For each integer $i<N$, force variable $i$ by a public unit to the parity of its binary name. Equate a fresh variable for each word to the variable **named** by that word, using both implications. Its value is the word parity. Varying a private bit changes four identifier bits under this padding convention. Every encoded bit is constant or one raw bit. Reserve separate names for all gates. Exclude each wrong binary gate row by a clause, and require the output with a unit. Gate assignments are forced in acyclic order. Thus on these inputs SAT is exactly the Boolean output of the circuit, and UNSAT its complement.

The circuit in §§1–2 uses at most $N+o(N)$ additional gates. In particular $C\le 8N$ eventually. The second test in §6 also fits $C\le 2^{16}N$. In both cases take the largest even $a$ with $2^{20}Na\le T$. Formula (1) fits eventually and $T<2^{20}4N(a+2)$. Thus $D=\Theta(T)$ at **every** sufficiently large length. Count all copies of a raw coordinate together in a segment. Nothing grants free access to a word, a name, or a word parity.

### 1.2 A linear map with rank on every large subset

Fix a small constant $\lambda>0$, with $40\lambda<1-\max(\delta,\gamma)$ (use $\gamma=0$ for exact problems). Put
\[
 l=\lfloor\lambda a\rfloor,\quad U=2^l,\quad M=N/U^{10},\quad
 L=N/U^2,\quad r=2^{\lfloor l/2\rfloor}.
\]
Choose $p$ a power of two in $(l/2,l]$ or a fixed integer at least two. Use one map on all $N$ word parities with $P=pM$ outputs organized as $p$ vectors of $M$ bits. We want its matrix restricted to **any** $N/U$ distinct words to have rank greater than $P-r$. This is important because the program could concentrate probes on one predetermined part of the input.

First construct a binary code from $P$ to $R=O_\lambda(P)$ with relative distance $\rho=4^{-d}$, $d=\lceil 2/\lambda\rceil$. Pad the input to $b^d$ with $b$ the least power of two with $b^d\ge P$. Tensor $d$ copies of a binary linear code $b\to16b$ of distance at least $4b$. An independent fair matrix works since for each nonzero word the chance of weight $\le4b$ is at most $2^{4b}(3/4)^{16b}<2^{-b}$, by the moment of two to the negative weight. Union bound. Along each successive axis at least $4b$ nonzeros result from each nonzero line. In this argument start with one nonzero input coordinate, holding unprocessed indices fixed at that coordinate and counting the distinct processed prefixes. Thus $R=(16b)^d$ works. The map and its transpose cost $O(dRb)$ binary XOR gates by lines.

Independently generate $L$ columns on the $P$ original coordinates. To evaluate a column on an input $v$, take the XOR of $U$ samples from the encoding of $v$, each sample independently a uniform position multiplied by an independent fair bit. All sampling here chooses **fixed public wires**. For any nonzero $v$ the expected sign is at most $(1-\rho)^U$. For any fixed $r$-dimensional subspace the probability that the column vanishes on it is therefore at most
\[
        2^{-r}+(1-\rho)^U\le 2^{1-r}
\]
eventually, by averaging its character on that subspace. The union bound for some such subspace annihilating $J=N/(2U^3)$ columns is at most
\[
                     2^{Pr}\binom LJ 2^{(1-r)J}<1.               \tag{2}
\]
Indeed $\log(\mathrm e L/J)=O(l)$, $r\gg l$ and $J\gg P$. Fix successful columns. Assign the words to the $L$ columns cyclically, reusing each at most $U^2$ times. Any $N/U$ selected words touch at least $N/U^3$ distinct columns. Their common annihilator has dimension below $r$, as required.

Implement the transpose from words to forms by folding the word parities at repeated columns. More precisely there are at most $N$ folding XORs, $O(LU)$ sample accumulations and $O(dRb)$ code gates, the last two $o(N)$. Including the $3N$ dictionary clauses this gives $7N+o(N)\le8N$ clauses. We use this direct folding throughout. The number of names fits (1).

### 1.3 A genuinely branching output

For column $j$ compute the product of the $p$ forms at index $j$, one from each vector, by a binary tree, then XOR all $M$ roots by a binary tree. This costs at most $pM=o(N)$ gates. A child bit matters conditional on its sibling. The linear computation feeding the trees can share results, so naive counting of visits to unfolded leaves need not describe an algorithm. Call this function $G$. The wiring depends on the length and parameters alone.

## 2. A uniform discrepancy test on fragmented raw bits

Choose any $p$ disjoint groups of at least $D/U$ raw bits each, even allowing different bits from the same word in different groups. Freeze everything else arbitrarily. A cylinder intersection is an AND of predicates each omitting **all** free bits of at least one respective group. Under the uniform distribution on the remaining bits, every such intersection $C_0$ satisfies
\[
          |\mathbb E\,1_{C_0}(-1)^G|
                    \le 2^{pr-M/4^p}\le 2^{-\Omega(N/U^{12})}.        \tag{3}
\]
This is absolute discrepancy. There is no requirement that $C_0$ contain a product of dense legs.

Each group touches at least $N/U$ words. The linear image $H_i$ of the bits of group $i$ in $\mathbb F_2^P$ consequently has codimension below $r$, because all the bits of a word have the same column. Intersect $H_i$ with the coordinate subspace supported on the $i$-th vector. The intersection still has codimension below $r$ within that $M$-dimensional space. Lift a basis of this intersection to the raw bits of group $i$ and complete to a basis there. Fix the coefficients of the complementary basis vectors in every group. Now the unfixed coefficients are independent and uniform, and the $i$-th group varies only vector $i$, on an affine image of codimension below $r$. The change of basis was within each group, so the omissions hold also in these coordinates.

On the full space of $p$ independent uniform $M$-bit vectors, extend the predicates arbitrarily using just the vectors they previously saw, by a fixed inverse on each image. Include membership in the respective affine images as extra predicates. These are cylinders since $p\ge2$. Normalizing costs at most $2^{pr}$.

For completeness, on full vectors $z_i$ the sign is $(-1)^{\sum_j\prod_i z_{ij}}$. Group factors by one omitted vector. Average in vector one inside, pull its omitted factor outside and apply Cauchy–Schwarz over the other vectors, dropping that bounded factor. This squares the correlation bound and duplicates vector one independently. The remaining duplicated factors still omit their respective vectors. Repeat for all vectors. The $2^p$-th power of the absolute correlation is at most the expectation of the sign product on the $2^p$ corners. In each column the exponent becomes the product of $p$ bit differences, equal to one with probability $2^{-p}$. Independence across columns gives $(1-2^{1-p})^M$. Taking roots gives at most $2^{-M/4^p}$. Average back the fixed complementary coefficients. Since $pr=o(M/4^p)$, (3) follows. The bound holds also averaged over all exterior settings.

An immediate consequence is a bound on the uniform mass of **either** kind of monochromatic cylinder, with either answer convention. Exact soundness uses this consequence. For randomization we use the signed inequality itself.

## 3. Loop I continued · multiscale cuts and many colors

### 3.1 What a record is allowed to fix

Use the growing $p$ from §1. A record specifies cuts and endpoint vertices of a computation on this fixed family, and optionally local descriptions. At fixed record, each piece has a **fixed** set of raw coordinates of size at most $\Delta=D/U^4$ on which its test depends. Its test can ask for existence of any local path between the specified endpoints satisfying its local description. The tests must suffice by concatenation. One way to enforce this is to abort immediately upon trying a probe outside the declared set. This reads no forbidden bit. A witness of the description itself must be checkable locally. A list of supports need not be transmitted if already determined by program, cuts and endpoints.

The following two conclusions hold for at most $2^{N/U^{15}}$ records, if each sum of support sizes is $\le c_\lambda D\log^2 D$ for a sufficiently small fixed $c_\lambda>0$.

* A union of sound accepting records for either answer has uniform mass at most $2^{-\Omega(N/U^{12})}$.
* A disjoint union of such local intersections, without a soundness condition, has absolute correlation with the sign of $G$ at most $2^{-\Omega(N/U^{12})}$.

A sound record implies the asserted answer on every encoded input in its intersection. For the second assertion apply (3) separately to each record and sum. The absolute mean of the sign itself has the same small bound, using the full cube. Hence both answers have probability $1/2+o(1)$, and the success of a deterministic decision with this accepting partition is at most $1/2+2^{-\Omega(N/U^{12})}$ by expanding its sign as $1-2\,1_{\rm accept}$. Average over the coins. Since $T^\gamma=o(N/U^{12})$, even the specified advantage is impossible. For exact nondeterminism completeness on all positive inputs contradicts the first assertion. It suffices to cover a fixed positive fraction of them.

### 3.2 Omission lemma

At least half the raw coordinates meet at most $d=2c_\lambda\log^2 D$ pieces. Split them into $p$ disjoint pools of size at least $D/(3p)$. Color each piece independently uniformly among $p$ colors. In pool $i$ retain every coordinate missed by **all** pieces of color $i$. The expected count $\mu_i$ is at least
\[
    D(1-1/p)^d/(3p)\ge D/(3p\sqrt U)
\]
eventually by $\ln(1-1/p)\ge-2/p$ and by choosing $c_\lambda$ small. Two indicators are independent unless they share a piece. Each has at most $d\Delta$ such neighbors, with each covariance at most the first indicator's mean. The variance is at most $(1+d\Delta)\mu_i$. The chance any pool falls below half its mean is at most $4p(1+d\Delta)/\min_i\mu_i=o(1)$. Thus a choice for this record leaves $D/U$ positions in each pool. Each piece omits its assigned group. Freeze the rest and apply (3). This proves §3.1.

In particular if on consecutive pieces of length $\lfloor T/U^5\rfloor$ the union of possible probes for a fixed pair of endpoints has size at most a constant $A$ times the piece length (use the full allowance also on the last piece), then $t=\Omega_{\delta,\gamma,A}(T\log^2 T)$. Indeed for a smaller time the size bound is below $\Delta$, the sum is at most $A(t+T/U^5)$, and $O(U^5\log^2 T)$ checkpoints with $s+O(\log T)$ bits each fit the record budget. For exact programs take $\gamma=0$. Fixed endpoints can allow arbitrary reordering, data-dependent addressing, absolute disagreement on every individual read, and overlapping nondeterministic choices within the union. There is a variant with local support menus provided total record bits fit, and for randomization the selected labels must partition accepting computations.

At width $w$ each level has at most $w$ possible addresses when probes are vertex labels. If $tw$ were below a small constant times $D\log^2 D$, split into pieces of length $\lfloor\Delta/w\rfloor$ when $w\le\Delta$. This gives the budget with total support at most $tw$ and $O(1+U^4\log^2 D)$ pieces. For any $w$ with $tw=O(D\log^2 D)$ and $t\ge 1$, use the following one-query pieces when $w>\Delta$. There are then $O(U^4\log^2 D)$ levels. Fix all vertices, reducing each support to at most one and using $O(\log T)$ bits per vertex. This proves the same contradiction in both cases. A zero-query program cannot achieve positive advantage on both answers. This consequence does not assume syntactic balance.

### 3.3 Remove the need for a local support bound by charging syntactic reads

Assume every path from start to accepting terminal **in the graph**, ignoring input consistency, reads each encoded position at most $k$ times. Consider an actual accepting path. For an interval between two of its vertices, use as support the union of raw locations at all queries on any graph subpath between those vertices. Across **any** disjoint collection of intervals of this path, each raw bit is present in at most $4k$ such supports. For each interval containing that bit pick a subpath reading it, separately for this one bit. Use the original path on gaps. The resulting graph path must respect all four copy bounds. This is the only use of syntactic consistency.

Start with the full interval. Whenever the support exceeds $\Delta$, bisect at a public midpoint and specify the vertex there. Unit intervals have support at most one. At each depth at most $4kD/\Delta$ nodes split, and the total sum at leaves is at most $4kD$. Thus if $k\le c_\lambda\log^2 D/4$, a polynomial time horizon gives $O(1+kU^4\log T)$ leaves. The record of vertices and tree shape fits $N/U^{15}$. The splitting rule at an interval depends just on the interval and its endpoints. For a deterministic program this gives a **unique** record at each accepting input. Every local concatenation produces those same decisions at all ancestors, so disjointness holds. For a nondeterministic program use all records without charging multiplicities in a signed sum. This proves the claimed syntactic read lower bound. It also suffices to have the aggregate $4kD$ estimate at each partition used by the splitting procedure, even if individual labels have no bound. The time result for balanced reads follows immediately, along a putative short-time sequence.

A real-path read cap does not justify the splice above. A control probed twice can route its zero path to a query in the first interval and its one path to a query in the second. Even when the control has been forgotten at their boundary, the two graph paths requesting the query can demand inconsistent values. Similarly, logarithmically many guessed bits can select an arbitrary raw address, query it, and return to one common vertex in a short interval. A probe bound for this interval says very little about the union.

## 4. Loop II · genuinely branching DAGs and long segments

Use the map of §1 with fixed $p\ge2$ and designate $p$ disjoint parts of at least $D/U$ private bits each before the computation. The full nonlinear computation is encoded inside a 3-CNF, with every guessed gate checked. The independent directions at each child are obtained by the linear map, including after the omitted coordinates have been selected. A fixed-order computation of a table tree could simply keep one child value on a stack. Here (3) measures the **result** of the computation, independent of evaluation order, including algorithms using cancellation instead of evaluating the specified gates.

For clarity, fix $\epsilon>0$ and a constant segment fraction $c>0$. Choose $\lambda$ as above and $20\lambda<\epsilon$. Divide time into segments of length $\lceil cT\rceil$ and a possible last shorter one. Suppose for each positive instance in this family some successful path omits all private bits of at least one of the $p$ parts per segment. The omitted index need not be identical on two paths, nor do we require that each segment have a predetermined omitted part. This gives
\[
                         t=\Omega_{\delta,\epsilon,p,c}(T^{2-\delta-\epsilon}).
\]
Indeed, for a putative shorter time, record the vertices and one omitted index per segment for $O((1+t/T)(s+\log T+\log p))$ bits. If $\epsilon\ge1-\delta$, use a smaller positive $\epsilon$ in the proof. This cost is $o(N/U^{15})$. Check local reachability, aborting at the first forbidden probe. Each check is a cylinder, even if another local guess would read the forbidden part. Use (3) on the parts and a union bound. The same argument permits a predetermined menu of ways of choosing the $p$ large groups in the **joint** version, adding the log menu size to the cost. Local choices remain unlimited.

This result applies to exact decisions of either sign. For randomization with fixed groups, make the records disjoint by recording the least omitted index in each segment. Verify that at least one probe visits **each** smaller part and abort before the first probe of the declared omitted part. These conditions follow from the path that avoids the chosen part. Thus the same bound holds under the segment assumption on every accepting deterministic path of each coin choice.

The condition can fail after only $p$ probes. A black-pebbling rule imposed on the CNF gates would not prove this condition for arbitrary BPs. The following test goes further, ruling out a version where the groups themselves are optimized after inspecting the program.

## 5. Loop II escalation · simultaneous obstruction for adaptive groups

### 5.1 Parameters and conclusion

Here $D=2^n$ is an independent raw length, $b=2^{\lfloor\theta n\rfloor}$, $0<\theta<1$, $K\to\infty$, $K\le n$. Put
\[
 z=\lceil\log K\rceil,\quad \alpha=z^2/K,\quad m_0=KD/b,\qquad
 h=\left\lceil\max\{m_0 n^3,\ D(z^3/K)^K\}\right\rceil.              \tag{4}
\]
Both $\alpha$ and $h/D$ tend to zero. There are $K$ passes of $D/b$ blocks. Each block reads $b$ seed bits from a fixed pass permutation, then $\lfloor b/z\rfloor$ addresses specified by its seed. Its lookup table can be hardwired at each level with $b+O(1)$ state bits. Total probes $kD$ with $k=K(1+O(1/z))$.

There exist such programs with this property **simultaneously** for all of these choices.

1. Choose $h\le u\le D$, any set of $u$ varying coordinates, and any fixed exterior. Choose any list of between one and $D$ sets of coordinates, each of size at least $u$. They can overlap.
2. Call an assignment good if all but at most $D/b$ blocks each avoid at least one entire listed set on this assignment. The exceptional blocks and avoided indices can depend arbitrarily on the assignment.
3. There are **fewer than $2^h$** good assignments in that fiber.

In particular one can vary the smallest group. This allows $D/b$ cuts inside blocks even at arbitrary levels. A larger epoch avoiding a group requires every uncut constituent block to avoid it. The statement includes changing the assignment of epochs to colors inside a purported class. It applies to hierarchical schemes whose final replay has this property. Charging the full $b$ bits per cut, even $D/b$ cuts already cost $D$ bits. We make no claim that every proof must send full states.

### 5.2 Seed placement and lists of previously seen patterns

Fix permutations so that for every set of at most $2\alpha m_0$ blocks, fewer than $h/4$ coordinates have **all** their $K$ seed occurrences in those blocks. For independent random permutations a fixed set of $j=\lceil h/4\rceil$ coordinates has this property with probability at most $(2\alpha)^{Kj}$ for prescribed blocks. Indeed in each pass the bound is the fraction of selected blocks to the power $j$ by sampling without replacement, then use the arithmetic-geometric mean over passes. The union bound is
\[
                    2^{m_0}[(\mathrm e D/j)(2\alpha)^K]^j=o(1)
\]
by (4), since the bracket is at most $4\mathrm e(2/z)^K$ and $j\gg m_0$.

Given fewer than $L_0=D^3$ previous full assignments, put their seed patterns on a list at each block. The number of new assignments whose patterns are absent from these lists at fewer than $\alpha m_0$ blocks is at most
\[
                       2^{m_0} L_0^{m_0} 2^{h/4}<2^h .             \tag{5}
\]
Specify the exceptional blocks and one old pattern per remaining block. Every bit having at least one occurrence there is fixed. Contradictory choices contribute nothing. This is a bound even on the whole cube. Consequently any family of $\ge2^h$ assignments supplies an ordered sequence of $L_0$ members, each having a previously unseen seed in at least $\alpha m_0$ blocks. Pairwise Hamming separation alone would not give this conclusion.

### 5.3 Independent lookups and the entropy threshold

Choose the lookup addresses independently uniformly with replacement for every (block, seed) pair. For a fixed sequence as above expose its table entries in order. On every fresh pair the chance of avoiding at least one of the listed sets by the lookups alone is at most
\[
              D\exp(-bu/(2zD))\le \exp(-bu/(4zD)).
\]
The last inequality holds uniformly since $bu/D\ge K n^3$. At least $\alpha m_0/2$ fresh pairs must succeed for a good assignment, since $\alpha m_0=z^2D/b$. Conditional on the past its probability is at most
\[
                   2^{m_0}\exp(-\alpha m_0 bu/(8zD))
                    =2^{m_0}\exp(-zu/8).
\]
Thus the union bound over ordered candidate sequences, groups, varying set, exteriors and sizes is at most
\[
     2^{O(D^2)}\max_{h\le u\le D}
             [2^{u+m_0}\exp(-zu/8)]^{D^3}=o(1).
\]
This proves the obstruction. Fixing previous tables does not bias fresh entries, since the sequence in this union bound is specified before exposing the random lookup table.

For $K\gg\log D/\log\log D$, $K=o(\log D)$, (4) gives $h=D^{1-\theta+o(1)}$. The log cardinality in the smallest group fiber is then $o(u)$ for every $u\ge D^{1-\theta+\epsilon}$. In particular even a group-cylinder class with density above $2^{h-u}$ in the whole product is impossible, by averaging fibers. This is much smaller than the density needed in (3) when $u$ is at its omission scale. For $K=(c+o(1))\log D/\log\log D$ with $0<c<\theta$, $h=D^{1-c+o(1)}$. In terms of probes the second threshold in (4) is $D2^{-(1-o(1))k\log k}$. Section 6 gives the other direction at this exponent for a stated forest regime.

These can be BPs on encoded inputs by taking a power of two among the available private bit counts, discarding at most half, and addressing one designated copy per bit. For any positive space exponent take $\theta$ strictly below it. The program may always accept. The obstruction concerns compulsory replay of these particular paths. A different algorithm for the computed function can dispense with the lookups. Neither the argument nor the example proves a universal barrier to all rectangle, discrepancy or decision-forest methods.

## 6. Loop III · one-sided counting without a common guess tape

### 6.1 Certificate model

Here the raw length $D$ will be the one in §6.4. Fix any public data. A record of $H_0$ bits specifies the endpoints and any side information. Local successful probe paths are subcubes, specified by the assignments on their queried sets. Discard inconsistent paths. The conjunction of the local tests must imply acceptance by replay. For each regular epoch assign nonnegative weights to its successful paths so that the sum covering each input is at most one. For a selected successful input of this record, require the **product** of the regular epochs' covering sums to be at least $2^{-A}$. The weights are fixed for the record, before choosing the input. It is enough that one record per selected input has this property. Arbitrary exceptional epochs have no weight requirement.

Examples include disjoint local paths, small losses in fractional packings, and many genuinely different intersecting subcubes. For example a local choice of one bit in every pair, reading that bit and accepting either value, has $2^j$ compatible paths on every input for $j$ pairs, normalized by $2^{-j}$. More generally mix different exact covers, or use a fractional cover with no exact subcover as in §7. The entire path need not be described by a short string. Arbitrary nondeterminism deciding the endpoint can be included if the stated path condition holds. Unrestricted exceptional epochs can have any input-dependent choices.

For an explicit asymptotic application take a putative time $o(T\log T/\log\log T)$, $k\to\infty$ integral with $k\ge t/D+3$ and $k\log k=o(\log D)$. Prepend a fixed sweep of the raw bits. Put
\[
 z=\lceil\log k\rceil,\qquad p_0=1/(kz^4\lceil\log D\rceil^2),\qquad
 e=\lceil k^4p_0^{-k}\rceil .
\]
Split into $e$ near-equal epochs, including the sweep. The length bound is $kD/e$ after rounding. The sweep schedule is independent of all states, and its probes can be appended to a local path without affecting its covering weight. A split epoch uses the original path on the program portion. Assume $H_0+A\le D^{1-\tau}$ for some fixed $\tau>0$, and at most $O(D/\log^2 D)$ exceptional private probes on the selected paths. The exceptional indices can be in the record. Endpoints cost $O(e(s+\log T+1))$, with $e=D^{o(1)}$, so a fixed power saving suffices. It is enough for these conditions to hold on a constant fraction of the missing experiment below. The model statement concerns this partition, or any partition with the length, total, and record bounds used next. For a family specified at all times one may use $k=\max(\lceil t/D\rceil+3,\lceil\log\log D\rceil)$ on short-time sequences.

### 6.2 Select the small leg before sampling the large one

For each selected input choose a record, take independent regular paths with probability proportional to their covering weights, and take any compatible exceptional paths within budget. Color every exceptional epoch blue, and independently color each regular epoch blue with probability $p_0$, red otherwise. At fixed paths the number of bits read by no red path has mean at least $Dp_0^k$. This uses convexity on regular reader counts of average at most $k$, allowing zero counts. Its variance is at most $(k^2D/e)$ times its mean. Indeed with $M(x)=\sum_i x^{j_i}$ for the distinct regular reader counts, shared-epoch pairs give at most $(kD/e)xM'(x)$, and $xM'(x)\le kM(x)$ by opposite ordering of $j_i$ and $x^{j_i}$. Thus except with probability $4k^2/(ep_0^k)$ at least
\[
                        b_*=\lfloor Dp_0^k/2\rfloor
\]
bits are omitted by red. The expected regular blue probe total is at most $kp_0D$, so with at least constant probability, jointly with this omission, the total blue support size is at most $\beta D$ with $\beta=O(1/\log^2 D)$ by Markov. Use a fixed sufficiently large implied constant. Fix one coloring with a constant fraction of selected probability mass successful. No coloring needs to be sent.

Take the lexicographically first $b_*$ omitted coordinates as $V$, a function only of the red paths. Let $m=b_*\lceil\log D\rceil\lceil\log\log D\rceil$ and choose $U$ uniformly among all $m$-subsets outside $V$ and outside the blue reads. There are at least
\[
                       B_0=\binom{\lfloor(1-\beta)D\rfloor-b_*}{m}
\]
choices. All these operations are on successful incidences. The asymptotic inequalities $m=o(D)$, $b_*=D^{1-o(1)}$, $\beta m=o(b_*)$ follow directly. This particular $p_0$ has $k\log(1/p_0)=o(\log D)$ even when $k$ grows slowly.

### 6.3 Exact thinning bounds

Use probabilities relative to the original uniform cube, with each selected point initially of mass $2^{-D}$. Do not renormalize after the filters. For each surviving incidence use the following two legs.

* Red alternatives agree off $U$, have this record, $U,V$, and any surviving paths producing them. The red paths of any alternative avoid $V$.
* Blue alternatives agree off $V$, have this record, $U$ and exactly these red paths, and any surviving blue paths. The red paths determine $V$. The blue paths of every such alternative avoid $U$.

We count distinct bit patterns in a leg, irrespective of their multiplicity. A cross takes its $U$ values from the red alternative and its $V$ values from the blue alternative. Use the first alternative's **red** paths and the second's **blue** paths. Every answer on those paths persists by avoidance, so the guesses on each segment replay verbatim and the endpoints agree. The resulting input need not pass the sampling filters. Neither constancy of the global guesses nor uniqueness of successful paths is required.

If a red leg has fewer than $\eta_R2^m$ patterns, the sum of the masses of such incidences is bounded by
\[
        2^{H_0}\binom D{b_*}
             \frac{\binom Dm}{B_0}\eta_R .                         \tag{6}
\]
Indeed fix a record, $V,U$ and one of $2^{D-m}$ assignments off $U$. Every point contributes at most $2^{-D}/B_0$ for these labels, summing over all path choices. This step needs no stem partition at all.

Fix instead the red paths. Write $w$ for the product of their weights. Their common subcube has volume $v$ counted in points and is free on $V$. At fixed record the sum of $wv$ over compatible red tuples is at most $2^D$, by summing the pointwise product of the red covering sums. The chance of selecting this tuple at a particular point is at most $2^A w$, since deleting factors at most one can only increase the product of covering sums. There are $v/2^{b_*}$ outside assignments to consider and at most $\binom Dm$ choices of $U$. Thus for blue legs of size below $\eta_B2^{b_*}$ the total is at most
\[
            2^{H_0+A}\frac{\binom Dm}{B_0}\eta_B.                  \tag{7}
\]
In particular no term counting the exceptional guesses occurs, even if exponentially many paths overlap at an input.

Write $L_1=\log(\binom Dm/B_0)=O((\beta+(b_*+1)/D)m)=o(b_*)$ by the product formula. Take negative log densities respectively
\[
 H_0+\log\binom D{b_*}+L_1+\lceil\log D\rceil,\qquad
 H_0+A+L_1+\lceil\log D\rceil .
\]
The first is $o(m)$, the second $o(b_*)$, and the total removed mass is at most $2/D$. Hence some incidence has both legs of high rate, and **every** cross is accepted. The calculation still works with arbitrary parameters for which these two deficiencies are little-oh of the corresponding leg lengths and the initial selected mass stays bounded below.

**Matching the obstruction for one fiber.** To ask just for a large good fiber as in §5, drop the red thickness test. For a deterministic forest of fixed block lengths at most $kD/e$, total $\le kD$, take $p_0=1/(k\lceil\log k\rceil^2)$, $m=b_*$, no exceptions, $A=0$. Suppose $ep_0^k\gg k^2$, $H_0=o(b_*)$, and a constant positive fraction of inputs have successful records with deterministic local paths. Use $\beta=O(1/\log^2 k)$. The variance, Markov and (7) proofs still apply, giving $2^{(1-o(1))b_*}$ patterns in one $V$ fiber with another fixed group $U$ of the same size. Every original piece misses $U$ or $V$ on each such assignment. No sweep is necessary because we explicitly exclude $V$ in choosing $U$. In particular apply this to the blocks of §5, allowing a sufficiently large constant multiple in the length bound for rounding, $e=KD/b$, $k=(1+o(1))K$ and no endpoint tests (or actual endpoints costing $o(b_*)$). For the **unconditioned forest** these are independent fixed-start block computations as in the lookup example. When $K\sim c\log D/\log\log D$, $0<c<\theta$, we get $b_*=D^{1-c+o(1)}$ and $ep_0^k=D^{\theta-c+o(1)}$. This matches (4) in the exponent for the one-fiber guarantee. It does not give two thick legs at this improved choice of $p_0$.

### 6.4 Why the crossed input can be SAT

For this section only use the following missing-word test (Seams 33C–34C). With $N,a$ as in §1 take $u$ the largest power of two at most $a/2$, $D=Nu=2^\ell$, $Q=2^{\lfloor a/64\rfloor}$, $H=4\ell Q$. The private bits are $X$. For public $y$ of length $H$ ask whether there exist $Q$ pairs of $\ell$-bit offsets $(a_i,b_i)$ with
\[
          y_j=\bigoplus_i X[j\oplus a_i]X[j\oplus b_i],
                       \qquad 0\le j<H.                          \tag{8}
\]
Each $X$ has at most $2^{2\ell Q}$ outputs, so uniform independent $X,y$ are SAT with probability at most $2^{-H/2}$. Fix $y$ with a constant fraction of selected missing inputs if the coverage hypothesis holds on constant joint mass.

Here is the packing detail for (8). There are $B=\sqrt N$ buckets, each with $8B$ slots from eight fixed permutations of the cells uniformly split into consecutive groups of $B$. For $J=2QH\le N^{1/8}$ every set of at most $J$ cells can be matched into distinct buckets for some common wiring. For $j$ specified cells and $j$ specified buckets all their incidences land there with probability at most $(j/B)^{8j}$ by sampling without replacement. Union over sets and $1\le j\le J$ costs at most $\sum_j[NB(J/B)^8]^j=o(1)$. This rules out any deficient neighborhood, as would arise by alternating paths from an unmatched cell in a maximum matching.

Guess a word in each bucket and compute the one-hot equality dictionary on its $2^u$ possibilities by a binary prefix tree of AND gates. Reserve aligned names for its leaves. Equate a flag for each slot by two implications to the leaf whose low $u$ **identifier** bits are the private cell. Guess a slot per bucket, multiplex its flag and require it true. Output the selected cell name by public logic. For the latter use $v$ the largest power of two at most $a/8$. On the low $\log v$ slot bits create the $v$ minterms and all $2^v$ functions by ORs. Use $8B/v$ high indicators and for each of the $a$ output bits OR the high indicators AND the appropriate low functions. This takes $O(v2^v+aB/v)=O(B)$ gates per bucket. Compare each request to all selected names, demand a hit and return the named bit of the corresponding word. Compute (8) and check $y$. All selected words are true, including on repeated addresses, and matching supplies a selection for every request list. Unneeded buckets can use any slot. There is no extra freedom in the output due to the dictionary guesses.

For example the high indicators and name logic take at most $3a(8B/v)\le384B$ binary gates per bucket, the low library eventually below $B$, the flag mux at most $24B$ and the dictionary at most $2B$. Request processing costs $O(JB(a+u+\ell))=o(N)$. With four clauses per gate, $16N$ flag clauses, units and the header, the budgets in §1 hold. Now $a/4<u\le a/2$, still $D=\Theta(T)$.

Finally fix a product of the two legs of §6.3. In either uniform leg, if a pattern on $j>0$ bits has probability greater than $2^{-7j/8}$, fix it and remove those bits. Deficiency drops by more than $j/8$, so only a vanishing fraction is removed. The surviving position sets $I,J'$ both have size $D^{1-o(1)}$ and all marginal atom bounds now hold. Choose offsets independently uniformly. Each row has expected ordered hits in $I\times J'$ of $Q|I||J'|/D^2\ge128\ell$ eventually. Using the moment of two to the negative hit count, probability of fewer than $64\ell$ hits is at most $2^{64\ell}\exp(-64\ell)$. All rows succeed with positive probability even excluding any collision among requests, whose probability is at most $(2QH)^2/D$ since distinct rows with the same offset have distinct addresses.

For these offsets every nonempty subset $S$ of rows has a matching of $j\ge64\ell |S|$ crossing products, counting **all** crossing terms in either order. In the sign of its parity fold all remaining local signs into signed marginal vectors on the two endpoint lists. Each vector has absolute sum at most one and largest absolute entry at most $2^{-7j/8}$. The matrix $((-1)^{v\cdot w})$ has orthogonal rows of squared norm $2^j$, so the absolute bias is at most $2^{j/2}2^{-7j/8}\le2^{-24\ell |S|}$. Expanding the $H$ target indicators yields probability at least $2^{-H}(2-(1+2^{-24\ell})^H)>0$. Some cross is therefore SAT. Replay accepts it as UNSAT, violating soundness. This proves the stated one-sided theorem by contradiction along any sequence with vanishing time ratio.

## 7. Loop IV · hostile tests of the unlimited-guess argument

### 7.1 Exponential failure with a single endpoint record

Choose a window of $2b$ bits with $b\to\infty$ and $b\le D/\log^2 D$. On the other $D-2b$ bits let red perform a fixed sweep. In the window red guesses $b$ distinct positions in increasing order and checks ones. Blue guesses $b$ distinct positions in increasing order and checks zeros. These are two existential tests with fixed endpoints, implementable by guessing successive addresses bit by bit, checking the previous address and using $O(\log D)$ space. Blue needs just $b$ probes. The relation is exact balance in the window. It has density $\binom{2b}b/4^b\ge1/(2b+1)$. At every positive point **both witnesses are unique**, including their increasing orders.

For a red witness the omitted set $V$ consists of the complementary $b$ window bits. All $2^b$ extensions of the red subcube pass red, but only the all-zero extension passes blue. Every blue leg in precisely this direction is a singleton. There are $\binom{2b}b$ red witnesses per fixed exterior, with total red volume divided by ambient volume
\[
                      \binom{2b}b\,2^{-b}\ge 2^b/(2b+1).
\]
At the all-ones window all those witnesses overlap. Giving every selected balanced point covering weight at least $2^{-A}$ forces $A\ge\log\binom{2b}b$ if all are selected, or the logarithm of the number selected at a common exterior in general. Even an integrated volume estimate at unit weight fails exponentially.

For instance take $m=\lceil b\log D\rceil$ and $b=\lfloor D/\log^3 D\rfloor$. At $H_0=A=0$ and $\beta=b/D$ the log sample ratio is $O(b/\log^2 D)$, so (7) without the weight hypothesis would bound the total mass of all these singleton legs by $2^{-b+o(b)}$ at threshold $\eta_B=2^{1-b}$. The actual mass is at least $1/(2b+1)$. The $U$ choices do not repair this, since every blue path reads just $V$. This is a counterexample to the claimed **fixed-color** estimate. Other cuts or colorings of this verifier may work. It is a verifier for balance, with no implication that UNSAT has such an algorithm.

A second failure would be to retain only equality of endpoints when replaying two paths. A path choosing address $i$ and accepting a one is no longer valid when switching the $i$ bit to zero. Existence of a different successful path before the switch says nothing about the new input. The local avoidance checks in §§3–4 and 6 are what permit the concatenation. The balance example defeats the subsequent *count*, even when the concatenation itself is valid.

### 7.2 A fractional cover with no disjoint subcover

On four coordinates use this list of path patterns, with stars denoting unread bits, one local choice per pattern and the same endpoints.
~~~
000*  100*  010*  110*  0*10  1*1*  0**1  ***0  1*01  **11
~~~
Each string occurs twice. Weight $1/2$ per path meets the regular-epoch test with $A=0$. There is no exact disjoint subcover. Indeed an exact cover would have to assign opposite membership to any two patterns meeting at a point. The pattern `000*` intersects `***0` and `0**1`, while `0**1` intersects `**11`, which intersects `1*1*`, which intersects `***0`. This is an odd cycle. Independent copies give exponentially many genuine path choices, each point covered with total weight one. Fixing the other coordinates of a purported disjoint cover of the product would give a disjoint cover of one copy. This example distinguishes the path hypotheses for a given presentation. Its accepted function alone is trivial.

Even without any fractional cover, the syntactic proof of §3 still works if its own graph hypothesis holds. It can handle the balance verifier, with arbitrary overlap, when each label is syntactically available in few intervals. Conversely a local adaptive lookup can have large union of possible supports even for one successful deterministic policy. A family of alternatives in one interval is not in itself evidence of a small or large syntactic read parameter.

### 7.3 What remains after the attacks

* The extra colors in §3 turn survival into $(1-1/p)^j$ for $j$ incident pieces, at discrepancy cost $4^p$. This reaches a squared logarithm because the omitted **sets** are fixed after short records. Naively reselecting the groups per witness would require a new measure bound. Section 5 prevents obtaining it just by improving the entropy extractor on the same trace classes.
* In §6 only the red paths need a covering inequality. Recording $e$ states always costs just $O(es)$ bits at predetermined times, including for unrestricted guessing. Neither a cost for the entire guess tape nor an assertion of disjoint stems follows from that fact. Section 7.1 shows exactly how much one proposed inference can lose. This leaves open whether one can always find a different favorable coloring, derive a new covering theorem, or bypass omitted-group replay entirely.
* A lower bound on time with a simultaneous space restriction would not by itself separate unrestricted polynomial-time or polynomial-size classes.

## 8. Further escalation · unconditional polynomial bounds at logarithmic space

This is a width-sensitive version of the indirect storage access and Nečiporuk subfunction argument. For the classical size method and its limits see [Beame, Grosshans, McKenzie and Segoufin](https://homes.cs.washington.edu/~beame/papers/neciporuk.pdf). It uses **no** restriction on paths, syntactic reads, omissions or guess counts. It is useful for a different space range. Under the vertex-query convention let $w$ be the maximum width. For either output convention we obtain
\[
\begin{array}{ll}
 \text{exact nondeterministic} & t w^2=\Omega(T^2/\log T),\\
 \text{randomized with success }1/2+\epsilon
      & t w\log(w+1)=\Omega(\epsilon^2 T^2/\log T).
\end{array}                                                       \tag{9}
\]
Here $0<\epsilon\le1/2$ may depend on length. The second includes deterministic programs. In particular for $s\le c\log T$ the exact nondeterministic bound is $\Omega(T^{2-2c}/\log T)$ for $0\le c<1/2$. For fixed advantage and $0<c<1$ the randomized bound is $\Omega_c(T^{2-c}/\log^2 T)$, improving to $\Omega(T^2/\log T)$ at bounded width. At $s=T^\delta$ with fixed positive $\delta$, (9) alone has no superlinear consequence.

### 8.1 A linear-bit table, with many separate pointers

Keep §1's syntax and scale, let $u$ be the largest power of two at most $a$, and set $d=Nu=\Theta(T)$. The table $Z$ has $N$ words of $u$ bits. There are also $N$ independent pointers, each an $a$-bit row and a $\log u$-bit offset, and a public one-hot selector of a pointer $i$. We implement
\[
                        Z[{\rm row}_i,{\rm offset}_i].
\]
Build three prefix dictionaries as in §6.4 for guessed row, offset and data word, with $N,u,2^u$ leaves respectively. Start the aligned name blocks at $0,N,2N$. For each pointer field and each table word use two implications equating a fresh flag to the dictionary leaf **named by the field**. Condition by the public selector bits that both chosen pointer flags hold. Use a binary multiplexer tree indexed by the guessed row to require its table word flag, then use the guessed offset to select the corresponding bit of the guessed data word and require it true. Thus any satisfying assignment names the selected row, offset and true data word, and those choices always supply an assignment if the requested bit is one. All $2^d$ distinct truth tables on the chosen pointer occur. Even an all-zero table merely has no satisfying assignment. This is an ordinary encoded SAT family.

For clarity, the three prefix trees use at most $6N$ binary gates, the two muxes at most $6N$ more, and the flags and selector checks at most $9N$ clauses including the public selector units. There is ample room in the $2^{16}N$ clause budget. Layout and counts are independent of the actual selector and all field values. For each $i$, the set of **encoded bit positions** controlled by that pointer is fixed and disjoint from every other pointer's positions. The public selector does not move them. A table built instead with a separate unit clause per bit would lose a logarithm.

### 8.2 Batch the active vertices

Fix a deterministic graph or an exact existential graph, a pointer index $i$ and all other pointers at zero. Let $r_i$ count **vertices** probing any encoded position of pointer $i$, allowing repeats at different vertices and levels. In particular $\sum_i r_i\le tw$. Supply $i$ and the program to both parties. The table holder, knowing $Z$, can describe the resulting function of pointer $i$ to the pointer holder.

Greedily group consecutive levels until at least $w$ such vertices occur, then start a new batch. Count the final remainder too. There are at most $1+r_i/w$ batches and at most $2w$ active vertices per batch. The cuts, locations, queried pointer-bit indices and order are all known from $i$ and the graph alone. In a batch use one source per incoming vertex and two sources per active vertex, the latter just after specifying an answer. Destinations are active vertices and batch exits. For each source record every possible **next** destination along inactive steps, stopping at the first active vertex or exit. In particular, a source at an active entrance stops immediately there. An answer source first takes any edge enabled by that answer. Inactive answers are fixed by $Z$, public bits and the other pointers. Empty destination sets are allowed.

At most $5w$ sources and $3w$ destinations suffice. The nondeterministic table costs at most $15w^2$ bits per batch. One deterministic destination or failure costs at most $\lceil\log(3w+1)\rceil$ bits per source. The decoder starts at the public initial vertex, follows the records and at active vertices uses its own bits. It can compute the full reachable set. Every recorded piece can be concatenated at the indicated vertices, with no consistency requirement on local guesses across pieces. All inactive paths are for the **same** table, and repeated active probes have the same answers. Thus the description lengths satisfy
\[
     b_i\le C(w+r_i)w\quad\text{or}\quad
     b_i\le C(w+r_i)\log(w+1)                                      \tag{10}
\]
respectively. The cost of one whole $w$-vertex batch per pointer is retained here.

Use fixed-length records at each index, padding to the stated bounds. For exact decisions every $i$ needs $b_i\ge d$ since different tables give different functions, also after complementing. For the short batches below we can charge even less.

### 8.3 Remove the first-batch overhead, even at small advantage

If $0<r_i<w$ use a single batch with **only the initial source** at entry and just two terminal decisions as exits. No subsequent vertex needs to be recovered. The description then costs at most $(1+2r_i)(r_i+2)$ bits in the nondeterministic case or $(1+2r_i)\lceil\log(r_i+3)\rceil$ bits in the deterministic case. Together with (10) this gives $O(r_iw)$ and $O(r_i\log(w+1))$ whenever $r_i>0$. In the exact model $r_i=0$ is impossible since some table is nonconstant. Sum the costs over $N$ pointers and use $Nd=\Theta(T^2/\log T)$.

In the randomized case a deterministic coin choice with $r_i=0$ might still return a **constant depending on the table**. Use tables whose last half complements the first, with the first half uniform. A constant answer has exactly zero correlation on every such table and we can set $b_i=0$ for this correlation bound. Otherwise at fixed coins and $i$, at most $2^{b_i}$ sign strings of length $d$ can be decoded by the preceding descriptions. Their expected maximum inner product with the true sign string is at most $2\sqrt{d b_i\ln 2}$. At positive parameter $v$ a fixed inner product has exponential moment at most $\exp(dv^2)$, since each of $d/2$ independent uniform signs has coefficient of magnitude at most two and $\cosh x\le\exp(x^2/2)$. Sum the moments, apply Jensen to the maximum and minimize $b_i\ln 2/v+dv$. Complementing the output has no effect on the estimate.

Worst-case advantage implies expected inner product at least $2\epsilon d$ averaged over $i$, tables and coins, since all addresses are equally likely. Thus $\mathbb E_{i,\rm coins} b_i=\Omega(\epsilon^2d)$ by Cauchy–Schwarz. But $\sum_i b_i=O(tw\log(w+1))$ for every coin choice, proving (9). This small-space argument has no need for checkpoint transcripts of high density.

There is also a size check. Use the single batch with initial source and terminal decisions for **every** $r_i$. Exact nondeterminism gives $d\le(1+2r_i)(r_i+2)$, hence at least $\Omega(N\sqrt d)=\Omega(T^{3/2}/\log T)$ query vertices in total. This is the usual size scale. The width factor in (9) comes from batching before the quadratic destination table gets too large.

## 9. Reproduction

From the checkout root run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_35c_multiscale_bssv_past_nlogn_and_unrestricted_unsat/probe_seam35c.py)
~~~

The run exited 0 with zero bytes on standard error. The probe uses an independent exact DPLL solver with unit propagation and exhaustive binary branching. It solves the parsed bit strings, checks returned assignments against the original clauses, and compares to direct truth tables. It does not require a MiniSat installation.

| Check | Observed result |
|---|---|
| Formula and length | The branching toy used 4,534 bits including padding, with 96 SAT and 160 UNSAT inputs. Each of eight private bits had four separate identifier occurrences. The 24,272-bit missing-word toy gave 64 SAT and 64 UNSAT cases. All 512 fixed-offset tests agreed, and 64 corrupt required words were rejected. The large ledgers tested $a=131072,196608,262144$. |
| Joint map | All 3,432 seven-column restrictions spanned the three-dimensional toy output, while a six-column restriction failed. There were 1,440 group-lift tests including 52 proper images. All 4,096 one-bit three-party cylinder choices satisfied the squared-correlation iteration. |
| Colors and lookups | Of 243 colorings, 88 retained all three pools. The seed-list count was checked in 250 classes. The small trace test observed 6,718 cases of flexible omission and 26,494 requiring just one cut block. The real-path counterexample read a label once on each input and twice on a splice. |
| Witnesses | The ten-pattern fractional example had zero disjoint subcovers. The balance test reached red overlap 252 for $b=5$. A separate verifier on 512 actual signed-input CNFs accepted precisely the 168 UNSAT inputs. There were 3,696 weighted incidences and 80,032 replays, 34,696 changing both sides relative to the resulting cross. In 17,597 replays the red path changed from the anchor and the chosen blue path was unavailable at the red source. Omitting avoidance exposed 128 unsafe changes. |
| Strict inequalities | Four finite spike examples had positive bad mass in each direction, both upper bounds strictly below $1/4$ and both guaranteed cardinalities strictly above one. Equal sample sizes lost the red guarantee. Fifteen large parameter choices met the one-eighth deficiency tests and seventeen deliberately exceeded the budget or did not fit. The exact omission mean and variance were $55/49$ and $432/2401$. The separate signed-matching tests reached all 16 targets. |
| Indexed SAT and width | In the 9,918-bit toy, 20 input bits occupied 80 disjoint identifier positions. Across 2,144 SAT calls the selected pointer realized all 256 eight-bit truth tables. All 2,016 compressed batch executions matched direct execution, including nondeterministic reachable sets. Always using the zero answer changed 68 results. |

These are finite tests of components and counterexamples. The tiny formulas use smaller parameters than the asymptotic constructions. The missing-word toy directly implements a two-bucket wiring and the three-party toy uses fixed small columns. The existence statements and quantifiers rely on the proofs above.
