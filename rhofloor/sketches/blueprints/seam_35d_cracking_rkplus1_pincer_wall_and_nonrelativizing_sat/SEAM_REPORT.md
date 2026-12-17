# Seam 35D · Oracle storage, polynomial constraints and input access in SAT

Stage 1, base `8e930a5776e0155a9e57bab58bb0bee205bf45de`. [Finite checks](probe_seam35d.py).
Starting arguments are [26C §1.2](../seam_26c_mixed_oracle_past_3n_once_paid_cuts_and_rare_folded_counting/SEAM_REPORT.md),
27C §§2–3, 28C §§2–3, 31C §§1–3 and 32C §§1–3 in the specified sibling checkouts.
Numbered sections without a seam number refer to this report. No claim of priority.

## Results

| Question | Conclusion |
|---|---|
| Random oracle | Almost surely one polynomial-time direct language making one query of length $O(n\log n)$ defeats **every fixed linear arity coefficient** with subexponential gate count, even within relative error $1/4$. This also holds on a comeager set in the eventual-containment sense. |
| One chosen oracle | The direct nondeterministic construction reaches $(k+1)n-\lfloor\log n\rfloor+O_{\rm task}(1)$ simultaneously for all integer clocks. The same oracle handles arbitrarily overlapping **nonlinear** polynomial tests at rate one for polynomial total degree per row. |
| Ordinary 3-CNF SAT and CircuitSAT | Polynomially many mobile input heads and a model with adaptive access to whole input blocks admit polynomial-exponent bounds. With $T^\kappa$ heads and $T^\delta$ work bits, $\mu=\max(\delta,\kappa)$, the parallel and serial movement bounds are $T^{2-2\kappa-\mu-o(1)}$ and $T^{2-\kappa-\mu-o(1)}$ respectively in the superlinear regimes. They include nondeterministic UNSAT and, on a second family, bounded-error SAT. |
| Unrestricted input addresses, restricted computation between checkpoints | For a fixed UNSAT history, any nonempty Boolean polynomial support certifying it on the packed family has degree $\Omega(T)$. This gives an epoch tradeoff including $t=\Omega(T^{109/100})$ at space $T^{9/10}$ in §5. |
| Crafted oracle obstruction | Every oracle admitting the full intersection simulation at any finite rate and any positive clock must have $\mathrm{NP}^A\ne\mathrm{coNP}^A$. Even a restricted quantitative history verifier suffices to prevent compression. A finite consistency criterion includes machines complementary only for the eventual oracle. |

Here $T$ counts **encoded bits**, $t$ steps. The head results charge head positions. A serial move changes at most one position per step. See §2 for the exact access hypotheses and logarithmic losses.
The numerical improvements over the earlier head analysis concern growing head counts and moving sets of accessible blocks. There is **no** improvement here to the unrestricted random-access time–space frontier, no general chosen-oracle rate below $k+1$, and no resolution of P versus NP.

## 1. Loop one · what is actually quantified

Write $D_K^A,N_K^A,\overline N_K^A$ for deterministic, nondeterministic and complementary direct multitape time $O(2^{Kn})$ on $n$ bits. Charge writing each query from scratch and bound every branch. Fix the empty query convention, for example $A(\varnothing)=0$. A mixed netlist is an acyclic circuit of binary truth codes and ordered Boolean $A$ calls, with constants, repetitions and unrestricted sharing. A simulation at rate $R$ means eventual arity $\le Rn+o(n)$ and $2^{o(n)}$ **total gates** per language, with arbitrary nonuniform wiring.

The bound on the number of calls matters. If only binary gates are counted, an oracle containing NAND at arity two allows arbitrary circuits at zero binary charge. The universal seed bound below would be false.

### 1.1 A fresh slice defeats every finite coefficient

For a length $n\ge2$ let $j=2+\nu_2(n)$, with $\nu_2$ the exponent of two dividing $n$. Output
\[
                          L^A(x)=A(0^{(j-1)n}x).
\]
This single machine writes $O(n\log n)$ bits. For each fixed integer $a\ge1$, use the infinite subsequence $j=a+1$ (for $a=1$ use odd $n$). Condition only on the oracle through length $an$. The $m=2^n$ target bits are still independent and fair. Even with $G=2^{\lfloor n/3\rfloor}$ gates, the possible descriptions use $h=O_a(n^2G)$ bits by direct lists of pins. A union bound, including choices of descriptions that depend on the unseen slice, gives
\[
 \Pr[\text{some circuit makes at most }m/4\text{ errors}]
 \le 2^{h-m}\sum_{i\le m/4}{m\choose i}
 \le 2^h(2/3)^m3^{m/4}.
\]
The last inequality follows by weighting by $3^{-i}$. The fourth power of the exponential base is $16/27<1$. The sum over these lengths converges. A tail union bound and a countable intersection over $a$ prove the claim. No independence between lengths is required. For category, beyond each cutoff and each finite partial oracle take a fresh such length, complete the short slices, then choose a word outside the balls. Failure somewhere beyond that cutoff is dense open. Intersect over cutoffs and $a$. This argument for category yields infinitely many failures per cap.

Thus $R\ge k$ undersells the random-oracle obstruction. A single longer projection already defeats any fixed cap. The construction in §4 removes the independence of the fresh target from the short slices. Even for a random oracle the same projection is trivial when given its actual query length.

### 1.2 The ordinary SAT implication and its exact expense

The following is the version of 28C §2 used here. Fix $A$ once, with no algorithm for constructing it. For $d\ge1$,
\[
 N_K^A\cap\overline N_K^A\ \text{simulable at }R,\quad K>dR
 \quad\Longrightarrow\quad
 \mathrm{CircuitSAT}\notin\mathrm{DTIME}(T^d).
 \tag{1}
\]
Larger simulated classes work by inclusion. For $D_K^A$ alone the argument recalled below uses **$K>d^2R$**. A uniform direct deterministic clock and the intersection should not be interchanged in (1).

Here is the common test. Fix a syntactic cap $r$ and $G$ gates on $n$ input bits. Use a padded $h=O(G(n+1)^2)$-bit description when $r=O(n)$, big enough for all such circuits. Require $H=2h\le2^n$. Let $F_A$ give their first $H$ output bits, defaulting to zeros on malformed codes. The canonical missing word uses [Li, Algorithm 1 and Lemmas 3.7–3.8](https://arxiv.org/pdf/2310.17762#page=8).

* In a complete tree of height $h+2$, the consecutive leaf pairs are the halves of the successive $2h$-bit integers from zero. In left-first postorder label each internal node by the least seed for the concatenated child labels. Stop at the first failure. There are $2^{h+1}$ distinct bottom pairs and at most $2^h$ images.
* A history names that internal node, its two child labels, and the root of each completed left sibling at a right turn on its path. These $O(h^2)$ bits determine the whole preceding forest by expanding each known root with $F_A$ and splitting the image. A violation is bad syntax, an incorrect leaf, a smaller seed for an expanded pair, or any seed for the failed pair. A branch need trace just one downward path. Induction from the leaves proves that an unviolated history exists and fixes a unique missing result $Y(A)$ on all rows.
* A simultaneous choice matters. For images $00,11$ the missing words $01,10$ give the coordinatewise existential word $11$ in the image. Independently selecting some hole on each row is unsound.

Take $G=2^{\lfloor vn\rfloor}$, $r=\lceil R'n\rceil$ for rational $R'>R$ and sufficiently small rational $v>0$. The direct machine reads every slice through $r$. Given a history, build an **ordinary** existential violation circuit by replacing each read with a multiplexer on the actual constants. The description check, gate selection and $O(h)$ path steps use a fixed polynomial in $h+n$ operations and copies. Size and sequential generation time are $2^{R'n}\mathrm{poly}(h+n)$, including explicit wire names. Scanning the slice file once per lookup suffices. Choose $R'<B<K/d$ and then $v$ small enough to fit padded length $2^{\lceil Bn\rceil}$.

If the purported deterministic solver is correct, guess a history and require rejection of that instance. Use the requested bit of $Y(A)$, extended by zeros, to recognize either color. Small lengths may be defined separately. Both machines fit the clock. Any eventual simulation of the bit-one language is among the seeds, a contradiction. An ordinary nondeterministic certificate of UNSAT in the same time also suffices. In particular if the intersection hypothesis could be met for each $d$ (possibly with different oracles), **ordinary $\mathrm{NP}\ne\mathrm{coNP}$** would follow. Otherwise ordinary CircuitUNSAT would have a polynomial verifier and we could merge its guess with the history. This stronger conclusion uses the intersection hypothesis. No oracle is supplied to the ordinary solver. For an ordinary word RAM with logarithmic words and elementary operations of polylogarithmic bit cost, nondeterministically record its rejecting run and check by sorting address/time records, including initial data and enforcing reads from the last write. This costs quasilinear overhead on tapes, absorbed by the strict gap.

For deterministic containment alone one can test nonmembership of a proposed word by solver rejection, then ask a second SAT question about the existence of a missing prefix extension. A $u$-step fixed multitape computation has a $u\,\mathrm{polylog}(u+2)$ ordinary circuit with comparable generation time. Recursively run two half-time windows per tape, shifting to the first half's final head position before the second half and writing back, at $O(u\log u)$ gates per recursion node of size $u$. Have absorbing halts and round up to a power of two. This gives the stated cost by summing levels, with polylogarithmic pointer overhead. For two lengths with rates $B_1>R'$, $B_2>dB_1$, prefix search requires $dB_2+v<K$. This recovers the squared threshold. In 26C the common **total price** $Cn$ gives a uniform arity bound, short descriptions, and every clock, so even this two-level cost is affordable. Here one good oracle and clock per $d$ would suffice. Under P $=$ NP some fixed $d_0$ works for CircuitSAT, ruling out the intersection hypothesis whenever $K>d_0 R$, not for every pair $K,R$.

### 1.3 Where the immediate alternation trade stops

Use the ordinary instance length as unit. Suppose its solver runs in time exponent $d$ and space exponent $\delta\le1$. Guess $T^x$ checkpoints, then universally choose a segment and replay it. The list exponent is $x+\delta$, the segment exponent is $d-x$. Trying to eliminate that universal check by the same ordinary SAT slowdown, explicitly passing the original input and the list, has the following cost up to polylogarithms.
\[
  d\min_{0\le x\le d}\max(1,x+\delta,d-x)
   =d\max(1,(d+\delta)/2).
 \tag{2}
\]
The two sloping terms have fixed sum and meet at $(d-\delta)/2$. Guessing the list can merge with the history. A bad segment has a quasilinear-size existential trace check using the sorting argument, with the list and original bits as constants. The final ordinary call still retains the input term. In a sequence of trades ending in that same full-input slowdown the last payment alone is at least $d$ in this accounting. Even switching to a single full scan at rate one would leave $k<k+1$. Equation (2) concerns this particular proof, with no optimality assertion about other methods.

For comparison, [Buss and Williams, Theorems 1–2 and Figure 1](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/npProofLimits/samCCC-cr.pdf#page=3) give the $2\cos(\pi/7)$ boundary for their rules at subpolynomial space and report $1.79092$ at space exponent $1/100$, $1.34070$ at $1/2$ and $1.06011$ at $9/10$. In particular $\sqrt3$ is too low as the $1/100$ benchmark. The cosine value is the largest root of $x^3-x^2-2x+1$ by dividing $z^6-z^5+z^4-z^3+z^2-z+1=0$ by $z^3$ for $z=e^{i\pi/7}$ and putting $x=z+z^{-1}$. The other conjugate pairs give smaller real roots. The probe brackets that root by $180193/10^5$ and $180194/10^5$. The positive-space numbers are cited comparisons, not a rerun of their proof search.


## 2. Loop two · many moving blocks, with the missing blocks chosen after a run

The fixed $k+1$-party bound of 32C loses $4^{k+1}$ for $k$ heads. With polynomially many heads it is vacuous. Use $B$ blocks and choose only $p$ of them **after** the accesses. The public circuit must work for every such choice.

### 2.1 Data and ordinary encoding

Take $M=2^n$ with $n$ even and large, $B\ge p\ge2$, and $p$ fixed. Use $B$ independent blocks $X_i$ of $M$ bits. In column $j$ put
\[
 Z_j = e_p(X_{1j},\ldots,X_{Bj})
     = \bigoplus_{|U|=p}\prod_{i\in U} X_{ij}.
\]
It costs $O_p(B)$ gates per column by maintaining coefficients through degree $p$ in $\prod_i(1+X_{ij}u)$. Even $O(B)$ uniformly is possible. On weight $w$ the result is $\binom wp\bmod 2$, given by inclusion of the one bits of $p$ in $w$, by factoring $(1+u)^w$ into the $(1+u^{2^a})$ for set bits $a$. Balanced addition costs $O(B\sum_{a\ge1}a/2^a)$.

Use §1.2 at arity $n$, shorter slices zero, $G=2^{\lfloor n/1024\rfloor}$ and $H=2h$. Let $E$ have $H$ rows, $M$ columns, an identity on the first $H$ columns, and every nonzero row combination of weight at least $M/16$. Choose $16H$ independent fair further columns. For a fixed nonzero combination the weight $W$ there obeys
\[
 \Pr[W\le4H]\le 2^{4H}(3/4)^{16H}<2^{-H}.
\]
Union bound and repeat that short block as often as it fits, padding the remainder with zeros. The repetitions cover at least $M/2$ columns eventually. Fold equal positions with XOR, then apply the short matrix in $O(M+H^2)$ gates. Set the length-$n$ slice to prefix $EZ$ followed by the unchanged suffix of $Z$. This is invertible as a map from $Z$. Looking up $A(x)$ and masking to zero for $x\ge H$ costs $O(n)$ gates. In particular this decoder is **among the seeds**.

For each history put the transformation inside the ordinary violation circuit. Use the linear-size existential read check of 32C §1, justified in §2.2. Encode each private bit by the sign of a unit forcing a primary data wire. For CircuitSAT use constant-output gates. For clauses, exclude the four bad triples of each binary gate by one clause per triple. Add the output unit. Consistent internal values are unique given primary wires, though witnesses need not be unique. Both encodings have $O(BM)$ gates or clauses and $O(BM\log(BM))$ bits. The order and locations of private records may be fixed before any history. All other bits are public for a fixed history. Use fixed-width binary names, a delimited core and ignored padding. The problems are 3-CNF with clauses of length at most three and explicit CircuitSAT, without an oracle.

### 2.2 Linear-size read verification

The interpreter apart from lookup needs at most $O((h+n)^{10})$ gates and at most $L=\lfloor M^{1/8}\rfloor$ length-$n$ reads eventually. For each of $O(h)$ expansions evaluate $H$ rows with $G$ slots, scan the records, select each of $n$ pins by comparisons against $O(G+n)$ wire names, and use at most one actual length-$n$ request per slot. The same scans cover grammar, paths, alternate seed and comparisons. Shorter calls give zero. Guess read answers, compute even the adaptive addresses and check all pairs.

Let $b=\sqrt M$. In each of eight permutations split the cells into $b$ buckets of size $b$ and pool corresponding buckets, keeping repetitions. Choose permutations so every set of $\le L$ distinct requested cells can be matched injectively to neighboring buckets. For $l$ cells to have all neighbors inside $l$ specified buckets costs at most $(l/b)^{8l}$ by sampling without replacement. The union bound for a Hall failure is at most
\[
 \sum_{l=1}^L [Mb(L/b)^8]^l\le\sum_{l\ge1}M^{-3l/2}<1.
\]
Hall's criterion follows by starting from an unmatched cell in a maximum matching and tracing alternating paths. With no augmentation the reached buckets are matched to reached cells other than the start, giving a deficit.

Guess one entry per pooled bucket. Select its bit by a multiplexer. Computing its true $n$-bit name also costs only $O(b)$ per bucket. Use a low part of the index with $u$ possible values, a power of two in $[n/16,n/8]$. Precompute all $2^u$ functions on this low part in $O(u2^u)$ gates and the indicators of the $8b/u$ high prefixes in $O(nb/u)$ gates. For each output digit and prefix the low function is selected by fixed wiring. Combining with the indicators costs another $O(nb/u)$. Check every requested pair against the selected entries in $O(Lbn)=o(M)$ gates. Matching supplies honest choices, and name and bit comparisons enforce true answers even with repetitions. Topological induction gives the actual computation. These permutations and $E$ are public nonuniform **instance data**. Existence at every large length suffices for the lower bound.

### 2.3 Discrepancy after choosing the blocks

Choose **any** $p$ blocks and fix all other bits arbitrarily. A cylinder intersection $C$ is an AND of predicates each omitting at least one of those $p$ blocks, possibly a different one each time. Under uniform bits in the selected blocks, for every column set $I$,
\[
 \left|\mathbb E 1_C(-1)^{\sum_{j\in I} Z_j}\right|
 \le (1-2^{1-p})^{|I|/2^p}
 \le 2^{-|I|/4^p}.
 \tag{3}
\]

The coefficient of the product of the selected $p$ bits in each column is one, for every outside setting. Every other term omits a selected block. Group its sign with the bounded factors missing that block. Apply the [Babai–Nisan–Szegedy](https://doi.org/10.1016/0022-0000(92)90047-M) squaring argument. Average over the first selected block inside, drop the factor independent of that block by absolute value and square by Cauchy–Schwarz over the others. Two independent copies of that block appear. Each remaining doubled factor still omits its own block, so iterate. The $2^p$-th power of the absolute correlation is bounded by the expectation of the sign product over all corners. In one selected column the surviving exponent is the product of the $p$ pairwise bit differences. Thus a negative sign has probability $2^{-p}$. Columns are independent in this final average. Finally $(1-2^{1-p})^{2^p}\le e^{-2}<1/2$. The same estimate holds for arbitrary bounded signed factors with the stated omissions.

Expanding the $H$ binary equalities for $EZ=y$ by signs gives
\[
 \Pr[C,\ EZ=y]\ \ge\
 2^{-H}\left(\Pr[C]-(2^H-1)2^{-M/(16\cdot4^p)}\right).
 \tag{4}
\]
This also holds after averaging over the outside bits when the chosen group is fixed for that cylinder. If $C$ certifies UNSAT of one history, its fixed missing word $y$ cannot occur in the prefix, by the masked lookup. Thus its density is at most $(2^H-1)2^{-M/(16\cdot4^p)}$. This is the same-slice contradiction. There is no assumption that $Z$ is uniform.


### 2.4 A cover whose choice of parties depends on the computation

Suppose every positive UNSAT input has an accepting run split into $e$ epochs, each touching at most $k$ of the $B$ private blocks. Allow arbitrary random access to public data, arbitrary addressing inside and between these $k$ blocks and arbitrary local choices. All information that persists at a cut has at most $S$ bits. Time can be provided by the level. Epochs may be fixed, or record each cut at $O(\log(t+2))$ extra bits. Pad halted runs. The physical blocks can be intervals containing both public and private bits. No cheap access is allowed to uncharged copies of the private data.

If
\[
                e \binom kp < \binom Bp ,
 \tag{5}
\]
some group of $p$ blocks is never jointly touched in one epoch, by counting the covered $p$-subsets. For a fixed accepting run record this group once, then **just one missed member per epoch**, and the boundary states. Check each epoch from its specified initial state to its specified final state, existentially over its local choices, rejecting any attempted access to its missing block before seeing the answer. This is a cylinder predicate. Concatenation proves soundness even if the actual sets of touched blocks were decided adaptively. The replay need not enforce a promise about the number of touched blocks when all accepting runs are sound. A clock or tape of guesses shared across cuts must be accounted for whenever needed for soundness.

Every input has some valid history. The union over histories and accepting records covers the cube. A different record may use a different group, but (4) bounds **each** density. Taking logs, (5) implies
\[
  O(h^2) + p\lceil\log B\rceil
 + O\big(e(S+\log(p+1)+\log(t+2))\big)+H
 \ \ge\ M/(16\cdot4^p).
 \tag{6}
\]
For fixed boundaries one may drop the time term. Recording all $k$ block indices on nondeterministic paths would give an unnecessary space loss. At equality in (5), one epoch per $p$-subset with $k=p$ covers them all. If epochs have different budgets one can replace the left side by $\sum_i\binom{k_i}p$.

A strengthening permits $a$ extra arbitrary input probes along each successful run. Record their epoch, step, address and answer at cost $O(a\log(T+t+2))$ for polynomial clocks and single-bit probes. Supply them during replay, verifying every recorded answer by a separate predicate depending on at most one selected block. These are cylinders since $p\ge2$. Add that cost to (6). This allows sparse remote probes even in epochs otherwise confined to a few blocks.

### 2.5 Randomized extension on a second family

For a bounded-error solver take ordinary instances with output instead fixed to $\bigoplus_{j=1}^M Z_j$. There is a unique consistent gate evaluation. The data signs are still independent, and (3) applies to the full set of columns. Require the access bound on all runs. Fix coins so average success under uniform data is at least $2/3$ (use a level-indexed random tape or include its head). On deterministic paths record the **exact** set of blocks touched per epoch as well as the states, and select the first missed group and members by a fixed rule on these sets. Requiring the exact sets is local and omits each specified missing block. With fixed epoch boundaries the accepting records now form a disjoint partition of acceptance. Charge $O(k\log(B+1))$ extra per epoch.

If there are $q$ accepting records, correlation between the predicted sign and the true sign is at most $(1+2q)2^{-M/4^p}$ by (3), including the empty product of predicates. It must be at least $1/3$. Thus the same asymptotic transcript lower bound holds with the stated extra cost. This step uses a direct sign family because bounded error for individual histories would permit false certificates when unioning over histories. The nondeterministic assertion in §2.4 is for **UNSAT**. It gives no lower bound for guessing SAT witnesses.

### 2.6 Polynomial exponents

Fix $0\le\kappa<\beta<1$, let $B=\lfloor T^\beta\rfloor$ and choose the largest power of four $M\le T/(cB\log T)$ with sufficiently large $c$. The core fits with public gaps of length $\Omega(T/B)$ between private blocks. Thus $M=\Theta(T^{1-\beta}/\log T)$. Let $k=O(T^\kappa)$, $S=O(T^\mu\log T)$, $0\le\mu<1-\beta$. Choose a fixed integer $p\ge2$ with
\[
                     p(\beta-\kappa)>1-\beta-\mu.
 \tag{7}
\]
Either (5) fails so $e\ge(B/k)^p$ by the product formula, or (6) gives
\[
                 e=\Omega(T^{1-\beta-\mu}/\log^2 T).
 \tag{8}
\]
Here $h^2=o(M)$ and clocks larger than a fixed sufficiently large polynomial automatically exceed the claimed bounds. The extra probe version works if $a\log T=o(M)$. For the randomized extension take $\mu\ge\kappa$. This proves a bound for adaptive block access with **no movement premise** whenever the number of touched blocks per epoch is bounded on the indicated input layout.

For $q=O(T^\kappa)$ heads with one-cell simultaneous moves, an epoch of $c'T/B$ steps for small enough $c'$ can reach at most one private block per starting head. Allow separate copies or instantaneous jumps to another head's present position. Tracing any position back through copies gives a path from one starting head of displacement at most the epoch length. Each starting interval sees at most one block. For **serial** movement use epochs of $c'T^{1+\kappa}/B$ steps. The visited union has at most $q$ connected intervals in common input coordinates, and total traversed new distance at most the number of moves. Thus the number of blocks touched is at most $q+O(t_{\rm epoch} B/T)=O(T^\kappa)$, even with copying positions.

Take $S=O(s+q\log T+\log T)$, $s=O(T^\delta)$ and $\mu=\max(\delta,\kappa)$. The randomized extra charge also fits. Multiplying (8) by the respective epoch lengths and absorbing the last partial epoch gives
\[
 \boxed{\begin{aligned}
 t_{\rm parallel}&=\Omega(T^{2-2\beta-\mu}/\log^2 T),\\
 t_{\rm serial}&=\Omega(T^{2-2\beta+\kappa-\mu}/\log^2 T).
 \end{aligned}}
 \tag{9}
\]
Letting $\beta$ approach $\kappa$ from above gives the exponents in the opening table, meaning a bound with each fixed positive loss. The bounds also hold on a RAM with arbitrary work access and arbitrary **input** addresses subject only to the corresponding epoch block counts. One can choose different blocks every epoch. In particular an algorithm may visit every private block many times without any predetermined $p$-tuple working on all inputs.

| $(\delta,\kappa,\beta,p)$ | Parallel exponent | Serial exponent |
|---|---:|---:|
| $(1/2,1/32,1/16,16)$ | $11/8$ | $45/32$ |
| $(9/10,1/200,1/100,20)$ | $27/25$ | $217/200$ |

These entries retain the $\log^2 T$ denominator. The theorem assumes more about input access than the uniform small-space RAM results of §1.3, and allows nonuniform control. In an unrestricted random-access epoch even one head can visit each block successively. Dividing into epochs of just $k$ steps to guarantee at most $k$ touched blocks gives a time estimate of order at most $kM=O(T)$ from (6). That shortcut cannot supply a polynomial improvement.


## 3. Loop three · attempt to close the oracle under its own computation

### 3.1 An obstruction even before expanding the slices

Try to give $A$ a short general evaluator, for example by including a PSPACE-complete problem. First keep oracle gates **inside** the violation check. For any fixed $K>0$ and finite $R$, choose $R'>R$ rational. With the notation of §1, the violation predicate on a proposed history has an $\mathrm{NP}^A$ verification of cost $\mathrm{poly}(n+h)$ with arity $\le r$. The cost has no $2^{R'n}$ factor. Put $n$ in unary, $r,G,h$ in a checked header, and include an explicit padded history. Make malformed or oversized-parameter histories invalid. For example require $G\le h$, $r\le c n$ for fixed integer $c>R'$, and compute the record size from the header. There is one verifier independent of the small choice of $v$ in $G=2^{\lfloor vn\rfloor}$.

If $\mathrm{NP}^A=\mathrm{coNP}^A$, history validity therefore has a positive nondeterministic $A$ verifier of some fixed polynomial time. **After** fixing its exponent choose $v$ small enough to fit even that verifier and the guess in $O(2^{Kn})$. The bit machines of §1 now diagonalize with no ordinary SAT assumption. Consequently
\[
  \boxed{\text{full intersection containment for any }K>0,\ R<\infty
   \ \Longrightarrow\ \mathrm{NP}^A\ne\mathrm{coNP}^A.}
 \tag{10}
\]
This applies even to the $k+1$ construction in §4. It is a separation relative to that oracle. For $D_K^A$ containment, $\mathrm P^A=\mathrm{NP}^A$ likewise fails, using a deterministic oracle algorithm for existence of a valid history with the requested bit after collapsing the validity test.

More quantitatively take explicit padded history length $U=2^{\lceil un\rceil}$ with $0<u<K$, $2v<u$, allowing arbitrary trailing zero padding. A single nondeterministic validity test working on all histories at those lengths in $U^{a+o(1)}$ time with $au<K$ also contradicts containment. The negative test only uses arity $(R'/u+o(1))\log U$. In particular for rational $c>0$ with $cu>R'$ the ordinary encoding of the **oracle** violation circuit fits length $U$ by taking $v$ even smaller. If UNSAT for such $A$ circuits with arity at most $c\log U$ were in nondeterministic direct time $U^{a+o(1)}$, $a\ge1$, the same contradiction follows. Taking slack gives the exclusion for $aR<cK$. The verifier may make longer direct queries. The gate cap concerns its input. This distinguishes an internal proof of nonmembership from the full expansion expense in (1).

**Consequence for a single constructed oracle.** For the oracle in §4, take $R=k+1$ for arbitrarily large $K=k$. For each fixed rational $c>1$ this excludes nondeterministic direct $O(U^a)$ time for UNSAT of $A$ circuits of arity at most $c\log U$ for **every** $1\le a<c$. Indeed $k>a/(c-a)$ suffices. This is relative to that one $A$. The result cannot be read as an ordinary UNSAT lower bound.

For a PSPACE-complete $A$ under polynomial reductions, $\mathrm P^A=\mathrm{NP}^A=\mathrm{PSPACE}$. A polynomial-space simulation enumerates the polynomial length branches and reuses space to answer queries, and completeness gives the reverse inclusion. See [the Baker–Gill–Solovay oracle example](https://people.cs.umass.edu/~immerman/cs601/oracleLect.pdf#page=1). The same applies if one adds a polynomial-time recoverable PSPACE-complete track and stays in PSPACE. Merely having such a track alongside arbitrary other bits gives no simulation of the other bits in PSPACE.

### 3.2 An algebraic extension and a failed shortcut

Consider a systematic low-degree encoding of the entire truth table at length $j$. Its multilinear extension is
\[
 P_j(z)=\sum_{x\in\{0,1\}^j} A(x)
              \prod_{i:x_i=1}z_i\prod_{i:x_i=0}(1-z_i).
\]
At a Boolean point the matching evaluation weight is one and every other weight vanishes. Thus every Boolean slice is possible. Pointwise consistency by itself buys no certificate about a whole oracle computation. For a concrete counterexample use independent random base tables, one tag for systematic bits and another for evaluations over a fixed finite field, output as bits. Use a self-delimiting length and fixed-width point coordinates with addresses of length at least $j$. Set unrelated cells to zero. All addresses of length $\le an$ depend only on base tables through $an$. The fresh systematic table of §1.1 still defeats compression, with only logarithmic header overhead. This construction has exact extension consistency at every length.

At the opposite extreme suppose each Boolean length-$j$ slice, including any auxiliary tracks, itself has binary algebraic degree $b(j)=o(j)$. Its squarefree expansion has at most $\sum_{i\le b(j)}\binom ji=2^{o(j)}$ terms by $\binom ji\le(ej/i)^i$ for $i\ge1$. Hardwire those coefficients. Substituting at every gate of a rate-$R$ simulation costs $2^{o(n)}$ binary gates, since the maximum over $j=O(n)$ still has that bound. Thus even the unrelativized intersection would need subexponential circuits. Conversely if that ordinary containment held, the zero oracle would suffice. This candidate restriction is equivalent, for **existence**, to the corresponding ordinary circuit upper bound, which does not follow from the extension formula.

A proposed proof table or arithmetization giving short, sound existential certificates for *every* valid history would hit (10). A check with an additional universal challenge or nonzero error does not directly have that property. A proof that protects only a lower stratum can just store the answer at the next length. For example take increasing $r(n)=n+\lceil\log(n+2)\rceil$ for one task and forbid it from looking at any length $\ge r(n)$ on row length $n$. Seal shorter lengths, evaluate each row, and write the table at a fresh prefix on that slice. This gives rate one at every clock. The proof of (1) explicitly reads through the decoder arity, violating the restriction. Even a one-bit same-stratum rule $z=1-z$ defeats a prescribed decoder. Two strata with one return dependency, $z=1-w,\ w=z$, have the same problem. These examples test fixed choices, not the whole menu of nonuniform circuits.

### 3.3 An exact finite consistency criterion with the quantifiers in order

Fix a constructible clock (integer or positive rational $K$ suffices) and the rate. Round ceilings upward where needed. Enumerate **pairs** of clocked nondeterministic machines with multipliers. For a final $A$ each complementary pair defines an intersection language and every such language has a pair. For each pair choose once and for all one of two options.

1. Give a particular finite input where both machines have the same acceptance bit. Require that equality.
2. For each integer $j\ge1$ give a finite threshold $n_j$ (depending on the pair). For every $n\ge n_j$ require some mixed netlist of arity at most $\lceil(R+1/j)n\rceil$ and size at most $2^{\lceil n/j\rceil}$ agreeing with the first machine on **all** length-$n$ rows.

No test of complementarity is needed in option 2. A defective pair may always use option 1. Each individual requirement after the choices is a predicate on finitely many oracle bits, including all paths of both clocked machines when needed. Netlists are chosen existentially **within** their requirement. At a fixed $n$ one can take the largest activated $j\le n$ to obtain a single family with the required limits.

There exists a suitable $A$ iff there are choices as above for which **every finite conjunction** is satisfiable. Necessity follows by using that oracle. For sufficiency take solutions to successive initial segments, extend them arbitrarily, and diagonalize an infinite subsequence stabilizing each oracle coordinate. Every finite predicate then survives in the limit. The whole construction uses one set of thresholds, not a new threshold after each finite test. For $D_K$ or $N_K$ alone dispense with the defect option and use individual machines.

For a finite system write $f_i(z)$ for the required output vector, $D_{i,c}(z)$ for candidate $c$, and work in the Boolean polynomial ring over $\mathbb F_2$ with $z_l^2=z_l$. Product means AND. For the storage requirements define
\[
 B_{i,c}=\prod_x (1+f_{i,x}+D_{i,c,x}),\qquad
 P=\prod_i\left(1+\prod_c(1+B_{i,c})\right).
 \tag{11}
\]
Also multiply the defect indicators and any additional oracle axioms that are finite predicates. The system works exactly when the multilinear representative of $P$ is nonzero. This follows by evaluation on the cube and uniqueness of squarefree representation (successively split off each variable). It may be enormously expensive to even write (11). The canonical missing vector forces every $B_{i,c}$ to vanish when the required task is that vector and the interpreter includes the menu. What is missing unconditionally is its membership in the intersection clock. Equation (11) avoids assuming a separately chosen layout for each row or treating previously fixed answers as independent of the target.


## 4. Loop four · simultaneous nonlinear storage by preserving a polynomial support

The affine method of 28C §3 preserves a system of equations. Here the remaining completions can be an arbitrary **nonempty support** of a low-degree polynomial $P$ over $\mathbb F_2$. The price of one nonlinear constraint is its degree. The key is that the decoder must tolerate changes on a chosen monomial. An XOR decoder need not tolerate even one.

### 4.1 Two elementary facts

Let $P$ be nonzero and multilinear in finitely many live oracle coordinates. Write $D=\deg P$, including $D=0$ for the constant one. Let $J$ be the support of **one** monomial of degree $D$. For each assignment $b$ outside $J$,
\[
                \bigoplus_{a\in\{0,1\}^J} P(a,b)=1.
 \tag{12}
\]
Indeed a monomial missing a bit of $J$ cancels in pairs. The only term containing all of $J$ is the chosen monomial. Therefore every prescription outside $J$ extends to a point of the support, even when the constraints are not affine. In contrast the constant coefficient of $1+z$ does not survive setting $z=1$.

Intersecting with $Q=1$ replaces $P$ by $PQ$ and adds at most $\deg Q$, by multilinear reduction. Do this only when the product is nonzero. If it is zero then $Q=0$ everywhere still possible. To seal coordinates, specialize them at **any** support point. The remaining polynomial is still nonzero and degree cannot rise. In particular there is no need to multiply by the indicators of all sealed bits.

### 4.2 The decoder

Work at length $t$ with $D\le 2^t/64$. The degree counts all unsealed lengths. Only $J$'s intersection with this slice can hurt. For a target table on $n$ input bits set $q=2n+1$. Split the slice into banks by prefixes of length $t-n$. Assume at least $2q$ banks. Choose $q$ distinct uniform banks without replacement and independently translate each suffix by an $n$-bit XOR mask. Each row thus has $q$ cells and all pools for all rows are disjoint. For a fixed row the conditional probability of damage (membership in $J$) at each draw is at most $1/32$, since at least half the banks remain. Hence
\[
 \Pr[\text{some row has at least }n+1\text{ damaged cells}]
          \le 2^n 2^{2n+1}(1/32)^{n+1}<1.
 \tag{13}
\]
Choose a successful layout and prescribe every undamaged bit in each pool to its row target. Equation (12) allows simultaneous completion. Whatever happens on $J$, strict majority in every pool recovers the table. The decoder uses $q$ calls of arity exactly $t$, wiring from constants and shared literals, and $O(n)$ binary gates for complements and balanced counting with a threshold. There is no hardwired bitmap of errors.

For several tables at one stage $t$ use one common top monomial and process tables in decreasing $n$, never reusing a bank. Previously reserved banks are then unions of current banks. It suffices that $\sum (2n+1)2^n\le 2^{t-1}$, which preserves the conditional bound throughout. Choose good layouts successively. Prescribe all undamaged cells together, extend by (12), seal **the whole current slice** by specialization, and leave the tail constrained by the specialized polynomial. No decoder bits on the tail are fixed in advance.

### 4.3 How to settle a table before choosing the layout

At stage $t$ all lengths below $t$ are constants. A task may use any finite support including the current slice and arbitrarily long future slices. Quantify the following degree bounds over the possible oracles, not just over the oracle eventually obtained.

* A test of a polynomial bit $Q$ of degree $d$ on live coordinates can be answered consistently by the intersection rule. If only the zero branch remains, keep $P$ unchanged. For adaptive tests pay the sum on the chosen path. Settle the output bit too.
* More generally an accepting path may enforce $Q_1=\cdots=Q_l=1$ for polynomials of total degree $\le d$. Acceptance is a union of such supports. If **any** path intersects the current support choose one and multiply by its factors. Otherwise rejection persists. There is no factor for the number of possible paths. This works also for complements and for a whole-table cover by supports on which every output is fixed. In the cover case choose just one intersecting support for the entire table.
* For an ordinary clock-$k$ nondeterministic task with multiplier $m$, an accepting path can be fixed by its queried literals. Hardwire the answers as they were on a compatible completion. Induction recovers its adaptive execution. Every live address now costs at least $t$ to write, hence the added degree over **all** $2^n$ rows is at most $m2^{(k+1)n}/t$. A no row needs no new constraint. All previously settled rows persist.

For example a deterministic procedure can scan two disjoint arrays of $L$ bits, take the parity of all pairwise matched products, branch on that result and compute another quadratic on arbitrarily overlapping data. Each such quadratic costs only two. This distinction from parity *tests* is genuine. On any fixed parity decision path with $b$ tests the surviving points form an affine subspace of dimension at least $2L-b$. For $Q(u,v)=u\cdot v$ to be affine there, its polar form
\[
 ((u,v),(u',v'))\longmapsto u\cdot v'+u'\cdot v
\]
must vanish on pairs of direction vectors, by taking second differences. The form is nondegenerate by testing basis vectors. The direction space lies in its orthogonal complement, so has dimension at most $L$. Thus $b\ge L$ even allowing an affine final answer. Each array may be exponentially long within a suitable fixed clock. This comparison concerns the certificate mechanism, without any lower bound against other oracle constructions.

### 4.4 One oracle for all the tasks

Enumerate tasks $i\ge1$ with specified parameters. Tasks may be clocked ordinary machines with integer $k\ge1$, or have the support payments just described bounded by $m n^a 2^{\lceil\rho n\rceil}$ **per row**, $a$ a nonnegative integer, $\rho\ge0$ rational, $m\ge1$ an integer. A table payment bounded by $2^n$ times this quantity also suffices. The list need not be effective. Put $c_i=i+10+\lceil\log m\rceil$. Assign their stages respectively by
\[
 \begin{aligned}
 t_i(n)&=(k+1)n-\lfloor\log n\rfloor+c_i,\\
 t_i(n)&= n+\lceil\rho n\rceil+(a+2)\lceil\log(n+2)\rceil+c_i.
 \end{aligned}
 \tag{14}
\]
For the first formula, $2^{\lfloor\log n\rfloor}\le n\le t_i(n)$. The degree payment for either formula is at most $2^{t_i(n)-i-10}$. Each schedule increases strictly and only finitely many tasks occur at a stage. In both formulas $(2n+1)2^n\le2^{t_i(n)-i-8}$ for all sufficiently large $n$ per task, by exponential growth in the first and by $(n+2)^2$ in the second. Skip initial cases failing this reservation inequality. The probe checks the equivalent identity $\lceil\log(n+2)\rceil=\mathrm{bitlength}(n+1)$.

Start with $P=1$. Settle the entire batch at each $t$ before writing any table. Just before writing, even counting **all** past payments at their original degree, the total is bounded by
\[
                 \sum_{s=1}^t 2^s\sum_{i\ge1}2^{-i-10}
                        < 2^t/512 .
\]
Likewise the bank reservation sum at the current stage is at most $2^t/256$. Thus §4.2 applies. Specialize and continue, sealing empty stages as well. Every finite-stage condition remains true. Indeed each has finite support and eventually all those lengths are sealed, with a compatible completion at every intermediate stage. This proves (14) simultaneously, including oracle-dependent queries to later storage. The additive constant may depend on the machine and its clock multiplier. There is no universal multiplicative cap on total pin price.

The first line removes the growing additive overhead in the 28C maximum-arity schedule at the cost of task-dependent offsets. The second line gives $R=1+\rho$ even on nonlinear paths. For $\rho=0$ the rate is one independently of the time spent producing the tests. For instance the per-epoch polynomial checks in §5 are eligible with small table payments in their specified regime. Both are existential constructions of a single oracle. Neither supplies a uniform way to find its bits.

### 4.5 A matching obstruction to buying table constancy by degree

Partition $mL$ bits into $m=2^n$ disjoint blocks of odd size $L=2u-1$. Request the $m$ majorities. The **minimum degree** of a nonzero Boolean polynomial supported on any fixed vector of those answers is exactly $mu$.

For a 1 block the polynomial is zero whenever its weight is below $u$, for every outside assignment. Subset inversion shows that all its monomials use at least $u$ bits of that block. For 0 blocks first complement their variables, preserving total degree by invertibility of the substitution. Apply the statement to all blocks at once and sum. Conversely the product of $u$ prescribed matching literals per block suffices. This also proves the lower bound for any protocol whose surviving support contains a nonzero degree-bounded certificate for a fixed output vector.

At any rational $1<R<k+1$ take $t=\lceil Rn\rceil$ and $L=2^{t-n}-1$. On each row read all but one address with its own prefix. Counting and query writing cost $O(t2^{t-n})=o(2^{kn})$ per row. The lower bound on degree is $2^n (L+1)/2=2^{t-1}$, far above §4.2's small-density budget. At $R=1$ one addressed bit per row already forces full degree for fixing the table. The same example fits at $t=(k+1)n-\lfloor\log n\rfloor+O(1)$ with a suitable constant clock multiplier. Thus reducing the leading coefficient for unrestricted machines by merely asserting that tables always have cheap support certificates fails. The all-zero oracle already gives a trivial decoder for this majority task. It would be incorrect to infer that the actual simultaneous fixed-point problem has no solution.

For the stronger property of storing **arbitrary independent words after arbitrary old literal commitments**, the transition is sharp up to an additive constant. At cap $r=(k+1)n-\log n-\omega(1)$ all accessible cells can be frozen to zero within $O(2^{(k+1)n}/n)$ commitments. The possible descriptions at any fixed subexponential gate budget then number only $2^{2^{o(n)}}$, too few for all tables. At $r=(k+1)n-\log n+O(1)$ choose the constant to dominate the specified budget, and apply (13) to the frozen bits. This robust property has different quantifiers from (11).


## 5. Loop five · a degree lower bound for ordinary SAT with unrestricted input addresses

Here the polynomial constraint method returns to **the exact slice used by the interpreter**. The positive storage theorem alone, with its extra $O(\log n)$ bits of address, would not imply the collision.

### 5.1 Every nonempty certificate pays linear degree

Use $M=2^n$, $n$ even, $G,h,H$ as in §2, with the length-$n$ slice as data directly, shorter slices zero. The linear lookup check in §2.2 applies without the $e_p$ transformation. For 3-CNF encode $D=Mn$ independent bits as $M$ words of $n$ bits each. Reserve an aligned interval of $M$ variable names. Public units assign each such variable the strict majority of its low $n$ name bits (ties give zero). Equate each data wire to the variable indexed by its word using two implications with identical identifier bits. For CircuitSAT use an initial array of constant gates with those values, then copy the indexed wire through a projection. Fixed-width name bits may have a constant high prefix. These encodings substitute only constants or copies of independent raw bits into the solver's input. The lookup represented by each word is nonlinear **in the semantics of the instance**, with no nonlinear map applied to the raw input pins of the solver.

There are $O(M)$ records of $n+O(1)$ bits, using $M$ the largest power of four fitting a sufficiently large fixed multiple of $Mn$ within $T$. Thus $D=\Theta(T)$ for every sufficiently large padded length. This adapts 32C §1.3's identifier packing from parity to majority.

Fix any history. Suppose a nonzero polynomial $P$ on these $D$ raw bits is supported entirely on UNSAT for that history. Then
\[
                             \deg P > D/128.
 \tag{15}
\]
Indeed, otherwise choose the top monomial $J$ of (12). At most $2|J|/n\le M/64$ words have at least half their coordinates in $J$. Every other word can force its slice bit to either value using only coordinates outside $J$.

Put $\ell=\lceil\log H\rceil$. Use §4.2 on the slice with **$\ell$ suffix bits**, $2\ell+1$ banks and the damaged words as bad positions. There are enough banks since $2^\ell=O(h)=o(M/n)$. This selects pools for the first $H$ rows. For the fixed forbidden $y$ of this history prescribe every undamaged word in those pools to give the corresponding bit of $y$. The remaining coordinates can be completed by (12) with $P=1$. An $n$-input mixed decoder uses the low $\ell$ bits for that majority lookup and masks outside the prefix. It has arity $n$ and $O(n)$ gates, hence is among the seeds. Its image is $y$, contradicting history validity. A history with a nonempty UNSAT set exists because every raw input has a valid history. The degree scale is tight up to constants since an indicator of one point has degree $D$.

No bound on the **number** of supports in a cover is needed. This is stronger than charging the length of a guessed polynomial description. It also avoids imposing algebraic restrictions on the oracle itself. The polynomial is a condition on possible input data.

### 5.2 Time–space consequence

Consider a nonuniform leveled machine with $S$ bits of persistent state and arbitrary random access to the input. Divide time into fixed epochs of at most $L$ steps, using $e=\lceil t/L\rceil$ epochs. For each fixed start state and end state, require that the set of inputs allowing that transition be a union of supports of polynomials of degree at most $b$ over the input bits. A final accept flag can be in the state. Persistent input-independent advice can be wired in, and work reused across epochs is charged. Require this for the actual epochs, including the last partial one. Local nondeterministic choices are allowed.

On one accepted UNSAT instance choose an accepting computation, fix the states and take one supporting polynomial containing this point for each epoch. Substitute the ordinary encoding of §5.1. Their product still contains the point and has degree at most $eb$. Every point in its support admits concatenation of the certified transitions and thus must be UNSAT. By (15),
\[
                     \lceil t/L\rceil b=\Omega(T).
 \tag{16}
\]
It suffices to have the cover after restriction to the encoding, but the following model ensures it for all inputs.

For fixed initial state and local guesses let each of the $S$ output bits be computable in degree at most $d_0$ over the raw input bits. Equality to a chosen next state multiplies $S$ factors, each the bit or its complement. Additional tests along a guessed local path of total degree $b_0$ cost $b_0$. Include checks of any guessed addresses and answers. Thus $b=S d_0+b_0$ suffices. An explicit example is a length-$L$ straight-line epoch with arbitrary input addresses selected by incoming state and private guesses, unrestricted XORs, and products at binary multiplication depth at most $\lfloor\log d_0\rfloor$. An affine layer preserves the maximum degree and each multiplication layer at most doubles it. Between epochs allow arbitrary changes of the program according to the complete incoming state and level. The local work-storage limit still applies. Every epoch may read the whole input when $L=T$. With data-dependent addressing, the selected value as a function of the input or the cost of constraining the address must be included. A multiplexer with one control and two data bits already has degree two.

For $L=T$, $S=O(T^{9/10})$, $d_0=O(T^{1/100})$ and $b_0=O(T^{91/100})$, (16) gives
\[
                              t=\Omega(T^{109/100}).
\]
More generally $L=\lfloor T^\lambda\rfloor$, $b=O(T^\eta)$, $\eta<1$, gives $\Omega(T^{1+\lambda-\eta})$. This applies to deterministic SAT by negation and directly to nondeterministic UNSAT. It is independent of uniformity and locality, with a real restriction on each epoch. An ordinary stream of AND updates can reach degree $L$ with one bit of memory. Even an unrestricted one-pass machine need not meet the premise.

The structural time bound alone also has simpler hard families, for example a conjunction condition with an isolated accepting input. What (15) adds is that every nonempty support forcing a **canonical missing word** fails at small degree even with arbitrary internal correlations and many possible histories. The evaluation, the packed input and the decoder all use ordinary finite encodings. Neither (9) nor (16) proves a new exponent for unrestricted uniform RAMs by alternation trading.

## 6. What remains and how to reproduce

The distinction between cost and representation is essential. For a generic oracle a fresh long slice is independent. For the chosen oracle of §4, settling paths and storing answers jointly destroys that independence. For a PSPACE-complete candidate an internal validity test is too powerful. For an arbitrary candidate, a low-degree description of the allowed completions works only when one can preserve nonempty support and afford the degree. The majority example disallows a general small payment at the desired rate. Even a budget argument on one slice must also survive future obligations in (11).

A remaining sufficient goal for (1) would be finite consistency for suitable complementary-pair obligations at some $K>dR$ for each $d$. Neither the small-degree support class nor the moving-block class covers all such pairs. The gap at $R=k+1$ in (1) is $d(k+1)-k=(d-1)k+d$ in clock units, before requiring strict slack. Even $R=k$ would not suffice at $d=1$. No bound here rules out the existence of a different specially chosen compressible oracle, or establishes an unrestricted ordinary $\mathrm{NTIME}$ versus $\mathrm{SPACE}$ or polynomial hierarchy separation.

Run from the checkout root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_35d_cracking_rkplus1_pincer_wall_and_nonrelativizing_sat/probe_seam35d.py)
~~~

The standalone probe uses integers and rational arithmetic. It rejects optimized mode and checks the address-space limit, niceness and affinity. It tests scaled identities and obstructions, not the infinite construction or asymptotic lower bounds.


The specified run exited 0 with zero bytes on stderr. The separate optimized-mode negative control raised the intended assertion-guard error.

| Check | Finite observations |
|---|---|
| Fresh slices and histories | 1,152 hits in 2,048 small approximation tests. Exactly 20 valid histories across 20 maps. Rejections included 10,329 wrong leaves, 446 nonminimal labels and 21 false stops. |
| Simultaneous equations | 175 of 256 fixed two-bit systems feasible. With two selectable menus, 240 feasible and 16 infeasible. A control pair of menus has a common assignment permitting either answer on both tasks. |
| Algebraic identities | 7,068 extension evaluations and 4,368 polar-form checks. All 65,535 nonzero polynomials on four bits gave odd parity in the 102,528 tested projection fibers. The two-block majority check covered every nonempty subset of every output fiber. |
| Storage | 5,764 translated-pool completions, two successful nonlinear seals through both stages, and 69,280 stage charges. The two-stage test includes a quadratic reading both slices and an incompatible branch. |
| SAT encoding | 1,084 gate and dictionary cases counted, four deficient and 20 good matching graphs. Two exact small canonical history fibers excluded all 254 fiber/affine-support pairs. A degree-two support survives. |
| Communication | 20,052 symmetric derivatives, 4,096 cylinder intersections and 195,075 code moments. There were 114 adaptive records, 29,184 local replay checks, 15,304 incidence tests and 76,101 motion records. |
| Exponents | 231 ties and 378 losses in (2), with the exact optimum attained on the mesh. The clock grid had 196 cases meeting neither threshold, 64 meeting only the intersection threshold and 188 meeting both. The log-arity test had seven feasible and five excluded parameter pairs. |

The small history and decoder test uses a two-seed range with two majority data bits. The tests do not enumerate asymptotic universal netlists. The degree argument needs a **top** monomial, the block argument needs (5) on actual runs, and the internal-oracle obstruction needs a verifier correct on invalid histories as well as valid ones.
