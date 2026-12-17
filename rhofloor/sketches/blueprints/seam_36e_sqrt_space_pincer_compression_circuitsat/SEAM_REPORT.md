# Seam 36E · Square-root space and the oracle pincer

Stage 1 at `8e930a5776e0155a9e57bab58bb0bee205bf45de`. [Exact finite checks](probe_seam36e.py).
Starting points are 28C §§2–3 and 35D §§1, 3–4 in the sibling checkouts.
For the earlier price model see [26C](../seam_26c_mixed_oracle_past_3n_once_paid_cuts_and_rare_folded_counting/SEAM_REPORT.md).
All needed arguments are given below. No priority claim.

## Findings

* **One run suffices.** Even selecting one short word printed by a nondeterministic unary transducer suffices for the $K>dR$ implication. One crafted oracle attains $Kn-\lfloor\log n\rfloor+O_{\rm task}(1)$ arity for this class, saving the whole $+n$ from settling $2^n$ different rows. The class still contains the conditional diagonal procedure. There is a uniform, nondeterministic construction of the batched violation instance taking linear time in its encoded length. At $d=1$ even the dependence of the additive offset on the task matters.
* **A half-exponent result with a qualification.** Split the oracle by first bit. For short outputs, one oracle attains rate $K/2$ with $O(n)$ binary gates and $O(n)$ calls if the total communication between the two sides is $2^{(K/2)n}\operatorname{poly}(n)$, with totality on every oracle. Local computation can be arbitrary. At a given slice the required communication to produce a missing word is **linear in the entire slice**. This holds for nondeterministic covers, and is tight up to constants. It implies a pass–space bound even for restored catalytic workspace.
* **Unbounded time changes the answer.** At every positive space exponent and every finite linear arity cap, every oracle loses if the space machine can query up to that cap. One *bit* of extra address length reverses this result for the stratified class specified in §3.2.
* **Algebra and proofs.** For the actual short-word avoidance relation on a slice of $M$ bits, the minimum degree of a nonzero support certifying some fixed missing word is $(1/2+o(1))M$. The lower bound holds for every word, hence also for a fixed valid history. A verifier probing the raw table with constant soundness gap needs $\Omega(M/H)$ table probes for $H$ output bits even with a proof.

No unrestricted ordinary CircuitSAT or SAT time exponent is excluded here. The square root controls simultaneous memory. The pincer needs control of how that memory depends on the very oracle bits used by its decoder.

### Conventions and sources

All logs are binary. Use positive rational exponents where a uniform machine has to compute a schedule, taking slack where indicated. A direct multitape oracle call to a nonempty string writes the address afresh and erases it on return. Fix $A(\epsilon)=0$. The clock is $O(2^{Kn})$ on **every** branch. Write $D_K^A,N_K^A$ for the deterministic and nondeterministic direct classes and $\overline N_K^A$ for the complements of the latter. Mixed circuits have ordered arbitrary Boolean $A$ gates, binary truth gates, constants, repeated pins, sharing and unrestricted nonuniform wiring. Size counts **both** kinds of gates. Counting binary gates alone would allow unlimited NAND at arity two for a suitable oracle. Rate $R$ means arity $\le Rn+o(n)$ and $2^{o(n)}$ total gates eventually for each task. Explicit ordinary circuits use binary names, a header and ignored padding. $T$ counts encoded bits.

Paper references, by version and internal location, are given as plain bibliographic identifiers.

* Ryan Williams, *Simulating Time With Square-Root Space*, STOC 2025, arXiv 2502.17779, Theorems 1.1, 2.2 and 5.1, §3.2 and Appendix A.
* James Cook and Ian Mertz, *Tree Evaluation Is in Space $O(\log n\cdot\log\log n)$*, STOC 2024, DOI 10.1145/3618260.3649664. We use the parameters as stated in Williams, Theorem 2.2.
* Alexandra Henzinger, Edward Pyne and Seyoon Ragavan, *Catalytic Tree Evaluation From Matching Vectors*, arXiv 2602.14320v3, Corollaries 1.3 and 5.2.
* Zeyong Li, *Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified, Truly Uniform*, arXiv 2310.17762v2, Algorithm 1 and Lemmas 3.7–3.8, for the canonical alternative in §1.

## 1. First attempt · move the deterministic simulation inside the correct quantifiers

### 1.1 A smaller sufficient class

Fix $0<u<\min(1,K)$. On $1^n$ a clocked nondeterministic transducer prints, on acceptance, an array of $2^{\lfloor un\rfloor}$ bits. Identify this with the beginning of an $n$-input truth table and put zeros afterwards. One can equivalently specify a shorter array and zero-pad. A selector is a mixed circuit family whose **one whole table** agrees with one accepting output at each nonempty length. There is no requirement at empty lengths. The accepting run can vary with length, never with the requested row. One can restrict to transducers total on every oracle or further require a unique output on every oracle. Finite initial lengths may always be handled separately.

**One-run pincer.** If some $A$ has rate-$R$ selectors even just for the all-oracle total, single-valued tasks above, then for $K>dR$, $d\ge1$, ordinary CircuitUNSAT has no nondeterministic $O(T^d)$ algorithm. This excludes deterministic CircuitSAT at that exponent. The same reasoning applies separately to 3-CNF UNSAT and deterministic 3-SAT via the gate clauses below.

Choose $R<a<b<K/d$, $r=\lceil an\rceil$, $G=2^{\lfloor vn\rfloor}$ with fixed $v>0$ sufficiently small. Encode all mixed circuits of size at most $G$ and arity at most $r$ by padded seeds of $h=O(G(n+r+1)^2)$ bits. A topological list of gate types, arities, ordered source indices and output pointer works. Take $h$ of this order with a fixed generous constant. Let $H=2h$, eventually less than the array length. Write $F_A$ for the first $H$ output bits, with invalid seeds mapped to zero.

For multivalued selection just guess $y\in\{0,1\}^H$ and prove that the circuit asking for a seed mapping to $y$ is unsatisfiable. **Any** accepted $y$ defeats every seed. No canonicalization is needed here. For the single-valued variant use the following additional test.

1. Traverse a full binary tree of height $h+2$ in left-first postorder. Its successive bottom leaf pairs are the halves of consecutive $2h$-bit integers starting at zero. Label an internal node by the least seed for its child pair. Stop on the first missing pair. There must be one since there are $2^{h+1}$ distinct bottom pairs.
2. Guess the stop, its two child labels and the roots of the completed left siblings on right turns to the stop. Going down from these roots by splitting $F_A$ specifies every completed tree. The $O(h^2)$-bit history fails if malformed, if a leaf is wrong, if some completed internal node has a smaller preimage, or if the stop has a preimage. A violation needs at most one downward path plus a seed.
3. Induction from the leaves gives the correct least labels throughout the completed forest, so an unviolated guess fixes the first failure. A genuine guess exists. Print the failed pair and pad.

The violation test uses $\operatorname{poly}(h+n)$ operations and oracle calls of length at most $r$. Scan the records, compute earlier-wire selections by comparisons, and test all $H$ rows per expansion. A direct ordinary circuit replaces lookups by multiplexers on the slices through $r$. Its bit size and sequential generation time are $2^r\operatorname{poly}(h+n)$, including rereads of the data on tapes. Choose $v$ small enough to fit padding to $2^{\lceil bn\rceil}$ and the output allowance. Run the purported ordinary UNSAT verifier with its guess. Correctness on **all** instances gives totality and unique output for **every** oracle. The clock holds with slack. Any eventual selector for $A$ is among the seeds, impossible. Gate-by-gate constant-size clauses excluding incorrect truth triples plus an output unit give the 3-CNF version with comparable bit costs.

The bit language of a total single-valued transducer is in $N_K^A\cap\overline N_K^A$ by guessing a run and checking the requested color. Hence the intersection hypothesis in 28C suffices. In contrast, the direct deterministic prefix search there pays for two SAT levels and uses $K>d^2R$. A deterministic space simulation by itself supplies neither an efficient way to choose a hole nor a deterministic simulation of nondeterminism.

### 1.2 What Williams can actually simulate

For $t=2^{Kn}$ the ordinary deterministic bound is $O(2^{Kn/2}\sqrt{Kn})$ bits. Williams' **restricted oracle** Theorem 5.1 permits queries through $\sqrt t\log t$ with $O(\sqrt t\log t)$ space and bounded query length. It does not assert this for arbitrary direct queries of length $\Theta(t)$. If no query longer than $s<\lfloor t/2\rfloor$ can be submitted, the single bit $A(0^{\lfloor t/2\rfloor})$ already defeats a uniform simulation for all oracles by changing only that bit. This comparison uses an explicit query-length cap.

There is a genuine use of the better ordinary bound inside §1.1. After the history (or word) is fixed, assume a deterministic $T^d$ solver. Run the ordinary space simulation on the padded violation input. Its input tape can be supplied virtually. Regenerate the requested input symbol from the fixed history and the regular circuit template, regenerating an oracle constant by its address. Counters, loop indices and the guessed history cost $\operatorname{poly}(n+h)$ bits. Even rescanning the template for each symbol takes that much **space**, since each table occurrence is generated in order from its index. A read-only external input can also be simulated by an initial copy inside the simulated algorithm before applying the theorem. The resulting evaluator uses
\[
 O(T^{d/2}\sqrt{\log T})+\operatorname{poly}(n+h)
\]
space with queries through $r$, accepting exactly when the solver rejects. To make the entire computation deterministic one may even enumerate histories in this space. Neither operation preserves the time bound. The lower bounds below already concern just these short queries. Long oracle strings are not the decisive problem for this test.

## 2. Second attempt · save a whole exponent unit and test the logarithmic boundary

### 2.1 Store one accepting path

**Selector construction.** One oracle simultaneously admits selectors for all the §1.1 transducers, including partial multivalued ones, at arity
\[
             t_i(n)=\lceil K_i n\rceil-\lfloor\log n\rfloor+c_i,
             \qquad c_i=O_i(1).
\tag{1}
\]
There are $O(n)$ binary gates and $O(n)$ calls. For full $2^n$-bit outputs the same argument works if $K_i>1$.

Rounding or the logarithm can cause repeated stages. First split each task of exponent $K$ by residues modulo an integer $p$ with $pK>2$. Enumerate the resulting copies $i\ge1$ with a multiplier $m_i\ge1$ bounding time by $m_i 2^{K_i n}$. Take $c_i$ large so that $2m_i 2^{-c_i}/K_i\le2^{-i-12}$. On each resulting progression the schedule eventually increases strictly. Skip finitely many small lengths per copy so that $t_i(n)\ge\max(i,K_i n/2)$ and enough banks are available as detailed below. Combine copies by the row length using the largest of their finitely many offsets as a bound.

Process increasing stages $t$, sealing shorter strings. At a scheduled task length, if some compatible completion has an accepting run, choose one and fix every still-free cell it reads. If none does, that length remains empty. Each address still live costs at least $t$ steps so a run fixes at most
\[
             m_i2^{K_i n}/t\le 2^{t-i-12}
\]
new bits. Allow another $2^{t-i-12}$ for storage, since $q2^{\lfloor u_i n\rfloor}$ fits eventually for $q=2n+1$. Before each storage operation the total commitments on the current slice are thus less than $2^t/512$ by summing all past charges geometrically. Sealing shorter slices costs nothing on this one.

Split into banks with $\lfloor u_i n\rfloor$ suffix bits. Take $q$ distinct random banks and independent uniform XOR translations of the suffix. Ensure at least $2q$ banks by the initial cutoff. Each row has conditional probability at most $1/256$ of a prescribed bit at each draw. The union bound $2^n 2^q (1/256)^{n+1}<1$ permits strict free majorities on every row. Fill free cells of the disjoint pools with the chosen word and decode by majority. Prefix-zero testing masks off the remaining inputs. Shared complements and a balanced count (cost $O(q\sum_{j\ge1}j/2^j)$) give the gate bound. Finally seal the stage. Chosen paths persist, including reads of longer strings. This proves (1) by the literal mechanism of 28C/35D with **one** path payment per length.

At $t=Kn-\log n-\omega(1)$ all accessible strings together cost $o(2^{Kn})$ in address writing. Freezing them all to zero prevents storage of arbitrary independent target arrays of length $2^{\lfloor un\rfloor}$ under any fixed subexponential size bound by counting descriptions. The same budget fits even a single direct run. This is a sharp limitation for arbitrary old commitments. Actual outputs may depend on the commitments.

### 2.2 Uniform construction at linear bit cost

Could the $-\log n$ in (1) already pay for a linear SAT solver? The repeated multiplexers of §1 are too expensive for this question. We give the details of a no-sort version of the matching check of 32C §1.2. The guessing below is **outside** the SAT instance, with error witnesses **inside**. No randomized or nonuniform reduction is required.

Let $r=\Theta(n)$, and put the oracle through $r$ into an $M=2^w$-bit array, with $w$ the least even integer at least $r+1$. Map string $z$ to integer $(1z)_2$ and zero-fill unused positions. Set $b=\sqrt M$. Choose $v$ sufficiently small that the control part of the history test has size and generation time $o(M)$ and at most $L=\lfloor M^{1/8}\rfloor$ array requests. Guess the answers as SAT variables to generate even adaptive addresses and check them all.

Use $b$ buckets of $8b$ slots each. Each slot has a cell name. Some layout matches every set of at most $L$ distinct cells injectively to incident buckets. Take eight independent uniform permutations, cutting each into $b$ groups of $b$ cells. For $l$ cells to have all neighbors in some $l$ buckets costs at most $[Mb(l/b)^8]^l$ by a union bound and sampling without replacement. Summing through $L$ gives at most $\sum_{l\ge1}M^{-3l/2}<1$. A matching failure gives a smaller neighborhood by following alternating paths from an unmatched cell in a maximum matching.

The outer transducer guesses two representations **independently**, in the order needed for emitting gates.

* The primary name of each slot is a single wire reference to a contiguous array of $M$ flag signals $F_x$. The signal for that slot is $F_x$ for its named $x$. An arbitrary $w$-bit index suffices. Duplicate names and omissions are allowed.
* Each bucket has a function from its selected slot index to a claimed $w$-bit name and one data bit. Any such table has an $O(b)$-gate implementation. Take a power of two $p$ in $[w/16,w/8]$ for the number of low-index patterns. Generate all $2^p$ functions of those low bits with $O(p2^p)$ gates, packing their output wires consecutively, and the high-prefix indicators with $O(wb/p)$ gates. For each output digit and high prefix, guess the $p$-bit index of a low function as wiring, AND its output with the prefix indicator and OR the pieces. This takes $O((w+1)b/p)$ more gates. For example use a sum of minterms for each low truth table. The slot index is chosen by the inner SAT witness.

Use three modes of the ordinary instance, selected by the inner SAT witness. Gate each of the following checks by its own mode before taking the OR. Invalid modes output zero.

1. **Deficient neighborhood.** Take $F$ to be the marks on a set of $1$ through $L$ cells. Mark fewer buckets and require that every slot whose flag is one lies in a marked bucket. Count marks with balanced adders. This checks the exact Hall obstruction for the primary wiring, even for omitted cells.
2. **Wrong copy.** Take $F$ to be the one-hot expansion of an arbitrary $x$. In some bucket require the selected slot's flag to be one and its claimed pair to differ from $(x,A_{\rm array}[x])$. One global multiplexer supplies this bit. In each bucket expand the selected index to one-hot by a prefix tree and OR the selected flags. These flags use the **same references** as check 1, with a mode bit choosing the flag array. Existential selection can expose any incorrect slot.
3. **Violation.** Compare every requested pair with the selected claimed pairs and require a match somewhere for each, at cost $O(Lbw)=o(M)$. Also require the original violation. Duplicates can share a selected slot. Correctness for adaptive runs follows in topological order.

An UNSAT verdict forces good incidence and correct copies by the first two checks. Then every real violation would be seen by the third. Conversely if there is no violation, good permutations with truthful copies make the OR unsatisfiable. In particular an outer guess never has to certify a global permutation by sorting.

The instance has $O(M)$ gates. Generation on multitapes takes $O(Mw)$ steps. Store the array in order by incrementing and rewriting addresses in $O(w)$ steps each. Emit arrays in layers with fixed-width, consecutive record positions, reserving consecutive wires for flag outputs and the low-function outputs by identity copies. A guessed index becomes a reference by one $O(w)$-bit addition to a base. Prefix trees, paired sums and multiplexers use regular consecutive child ranges with counters updated by addition. For the low-function library even polynomial-in-$w$ overhead per truth-table bit is $o(b)$ per bucket. Emit the high-prefix combinations in digit order using running ORs and fixed strides. Save or recompute the $O(bw)$ selected result positions for the $L$ scans. All smaller control loops can afford polynomial overhead in $w$. No emission requires looking up a guessed permutation backwards or transposing a table. The number of records is independent of the guessed indices and the modes. Each binary gate has a constant number of $O(w)$-bit fields. The same holds for its truth clauses. Thus both encodings and their construction cost $O(r2^r)$ bits or steps, with an outer nondeterministic guess. Padding and fixed field widths can be computed in advance.

### 2.3 Endpoint audit

At $r=\lceil Kn\rceil-\lfloor\log n\rfloor+c$ for **fixed** integer $c$, $r2^r=\Theta_K(2^c2^{Kn})$ asymptotically. If all the §1.1 single-valued total tasks for this fixed $K,u$ had one common eventual arity bound of this form (thresholds may vary), a linear ordinary UNSAT verifier would contradict §2.2 at exactly this $r$. The clock multiplier may depend on $c$. Even task-specific bounds $\lceil Kn\rceil-\lfloor\log n\rfloor-\omega(1)$ would suffice by taking $c=0$.

In (1) the offset depends on the very transducer being covered. Choosing the interpreter cap first produces a machine whose multiplier already pays for writing every address through that cap. Increasing the cap changes that machine. There is no common bound in the proof. For $d>1$ the leading gap at $R=K$ is $(d-1)K$. For $d=1$ the strict gap is zero, and (1) does not satisfy the common-offset test. This explains exactly where the shorter output helps.

## 3. Third attempt · turn a compressed configuration into an oracle call

### 3.1 Literal Cook–Mertz expansion

For the block reduction the node value has $\Theta(b)$ bits, fan-in is constant and height is $O(t/b)$. Space is $O(b+(t/b)\log b)$, balanced at $b=\Theta(\sqrt{t\log t})$. An address for a cell of a $b$-bit register has about $(K/2)n$ bits. An arbitrary register **value** needs $b$ bits. A lossless one-shot key for all $2^b$ values needs at least $b$ pins by counting. A key naming just a path, input and index presupposes a way to recover the corresponding content on this same oracle.

For a scalar Boolean node on $m$ bits the multilinear interpolation at $z$ is
\[
       \sum_{a\in\{0,1\}^m} f(a)
             \prod_{i:a_i=1}z_i\prod_{i:a_i=0}(1-z_i).
\]
If $k$ coordinates lie outside $\{0,1\}$, precisely $2^k$ weights are nonzero. For an arbitrary black-box table **every** deterministic exact evaluator must read all those entries on every run. Flipping one unread entry changes the field result without changing the run. This also holds for computing the full result by an exact oracle circuit valid on all tables. Reading the supported entries suffices. A single requested output bit of the field element need not have that sensitivity.

In particular a direct block function may just query $A$ at $m=\Theta(b)$ input bits (choose the constant to fit one block). Its unrestricted off-grid multilinear evaluation can require $2^{\Theta(b)}$ reads of arity $\Theta(b)$. Even the short-query function $f(a)=A(a_{1:r})$ with $r=\Theta(n)$ requires $2^r$ calls at an all-off-grid point in those positions. Summing the weights in the other variables gives one. This second example respects the arity and still fails the total gate test. It concerns a reusable interpolation subroutine for arbitrary points. It does not force every execution at the root to request that point. Grouped low-degree interpolation uses the analogous nonzero Lagrange weights off the interpolation grid. Structured functions, a different extension, or auxiliary oracle information need separate arguments.

A configuration-graph compilation with $s$ bits gives a generic $2^{O(s)}$ scale. At $s=2^{Kn/2}\operatorname{poly}(n)$ this bound is doubly exponential in $n$. The Henzinger–Pyne–Ragavan catalytic variant provides $O(\sqrt t)$ free bits, $2^{O(t^\epsilon)}$ catalytic bits and $2^{O(\sqrt t)}$ time for fixed $\epsilon>0$. These are upper bounds. None gives a $2^{o(n)}$ gate count by unrolling. A catalyst initially arbitrary and finally restored can carry information **during** a computation. A private read-only oracle has no operation that overwrites and restores a cell.

### 3.2 An exact shared-slice obstruction

Let $r(n)=O(n)$ be efficiently computable, and $s(n)=2^{\sigma n}$ for any fixed $\sigma>0$. There is one deterministic direct machine, space $O(s)$ including its query tape and queries of length at most $r(n)$, whose output language **for every $A$** defeats all mixed circuits of size at most $G$ and arity at most $r(n)$ on every sufficiently large length. Choose $0<v<\min(\sigma,1)$, use the §1 seeds, and enumerate $H$-bit words in order, testing all seeds per word by direct queries. Store the word, seed, current circuit evaluation and counters in $O(h+n)$ bits. Print the requested row of the first missing word with a zero tail. Time is at most $2^{O(h)}$ and is not charged as a $2^{Kn}$ clock. This construction also prints a short word on unary input. A full positive-exponent space class allowing all linear caps therefore has no finite-rate simulation, taking a fixed cap with slack above a proposed rate.

Conversely fix a strictly increasing integer $r(n)=O(n)$ with $r(n)-n\to\infty$. Allow the machine to read only through $r(n)$, and allow the decoder **one more pin**. For any countable list of tasks whose output tables depend only on those shorter strings, there is one $A$ storing all their answers eventually by a single projection. At length $r(n)+1$ give each of the first $2^{r(n)+1-n}$ tasks a distinct prefix and write its table, having sealed all shorter strings. Use any default on undefined outputs. There is no conflict since the stages increase. This works even with no time bound. The negative theorem needs the actual cap. At rate $R$ with language-dependent $o(n)$ slack, a diagonal needs a machine allowed to see the entire slack as well.

Closing the oracle under an efficient general verifier fails separately. Before expansion the history violation has an $\mathrm{NP}^A$ test polynomial in $n+h$ with the padded header and the history present. If $\mathrm{NP}^A=\mathrm{coNP}^A$, a nondeterministic validity verifier of some fixed polynomial cost exists on this same oracle. Use a variable-size header with $G\le h$, $r\le Cn$, checked lengths and explicit padding, so the verifier is fixed **before** shrinking $v$. Guess the history, verify it, and recognize either color in time $O(2^{Kn})$ for any $K>0$ by taking $v$ small. This rules out full intersection compression at every finite rate. It also rules out selectors requiring correctness only for tasks total and single-valued **relative to this $A$**. It does not automatically rule out the narrower promise of totality and uniqueness on **all** oracles. A verifier furnished by a collapse only at $A$ need not satisfy that promise. An efficient evaluator on just a lower stratum avoids this argument and also loses the diagonal.

## 4. Fourth attempt · charge what crosses between the two halves

Here is a different conversion of space to arity. It uses the information passed between two parts of the oracle. We first prove the decoding fact behind both the simulation and its converse.

### 4.1 Two large sets can realize every short word

Let the length-$r$ oracle slice be $X,Y$ according to its first bit, each side of length $N=2^{r-1}$. Fix any two sets $\mathcal X,\mathcal Y\subseteq\{0,1\}^N$ with
\[
       \log|\mathcal X|,\log|\mathcal Y|\ \ge (1-1/4096)N.
\tag{2}
\]
Use $B=2^\ell\le 2^n$, with $B\gg r$, $nB=o(N)$ and $r=O(n)$. Here $B\gg r$ means $B/r\to\infty$. For **each** $B$-bit target there exist a pair in $\mathcal X\times\mathcal Y$ and an $n$-input decoder using $2q$ calls of arity $r$ and $O(n)$ binary gates, $q=2n+1$, giving the target on the first $B$ rows and zero elsewhere. Furthermore it suffices to fix $q$ banks of $B$ bits on each side, each fixing losing at most $2B$ bits of log cardinality on that side. The layout can depend on the target and the sets.

**Choice of a bank.** Partition each side into consecutive aligned banks of size $B$. Keep all coordinates in the ambient cube, including previously fixed banks. At each step on a side with current set $S$, discard temporarily the points whose label in **any** bank has fewer than $|S|2^{-2B}$ preimages in $S$. This loses a fraction at most $(N/B)2^{-B}<1/2$. The remaining points lie in a product of their bank projections. Thus some projection of these points has log size at least
\[
                 (B/N)(\log|S|-1)\ \ge (1-1/1024)B.
\tag{3}
\]
The inequality holds throughout by (2) and the accumulated loss $\le2qB=o(N)$. A fixed bank cannot qualify. Every label in that projection leaves at least $|S|2^{-2B}$ choices in the original $S$. Pick one qualifying bank on each side. We have yet to choose its label.

**Couple the two labels.** For a uniform label on a qualifying projection, write $p_j$ for its conditional probability of bit one at position $j$ given all earlier bits. The entropy chain rule gives
\[
   \sum_j \mathbb E (p_j-1/2)^2\le B/2048 .
\tag{4}
\]
Indeed the sum of the expected binary entropies equals the log size (expand the log probability of the whole string by the conditional probabilities). For binary entropy $h_2$, $1-h_2(p)\ge2(p-1/2)^2$ by the second derivative and continuity. The average of $\mathbb E|p_j-1/2|$ is at most $1/\sqrt{2048}$ by Cauchy–Schwarz.

Draw a uniform $\ell$-bit translation $a$ shared by the sides. At physical position $j$, the desired XOR is target bit $y_{j\oplus a}$. Couple the two conditional bits so the probability of a wrong XOR is $|p_j-p'_j|$ for target zero or $|p_j+p'_j-1|$ for target one. Use the same uniform threshold draw for equality and reflect the second draw for inequality. Either cost is at most the sum of the two absolute biases. For **each fixed translation** both marginal label laws remain uniform on their own projections, since their conditional kernels have not changed. Thus the expected bias at a given physical position on a side is independent of the translation, even though the joint law depends on it. Averaging over the translation makes the conditional error for **each logical row** at most $2/\sqrt{2048}<1/16$.

Restrict each side to its chosen label and repeat. This random experiment need not sample uniformly from the final product. Its conditional bounds hold after every realized past. A fixed row has probability at most $2^q(1/16)^{n+1}$ of a wrong majority by union over sets of $n+1$ rounds and successive conditioning. Even after multiplying by $2^n$ this is less than one. Choose a successful outcome. The circuit takes a majority of the $q$ XORs of paired bank reads at translated indices. Share complements and use the mask and adder construction from §2.1. The proof only conditions on a label with many completions, a property needed when the chosen tables must coexist across lengths.

A single large **joint** set cannot replace the product. For the fixed interpreter $F_A$ and a varying table, averaging over $y$ shows some $H$-bit word is missing on a fraction at least $1-2^{-h}$ of the tables. That joint set can have almost full entropy. This is why a split and a communication charge appear.

### 4.2 One oracle for bounded communication

Split **all** nonempty oracle strings by first bit. For a unary length let an output relation have a cover by at most $2^{C(n)}$ products of finite-coordinate sets on the two sides, each labeled by one legal word throughout that product. Require their union to cover all oracles. This is the usual transcript property for a total deterministic or nondeterministic two-party computation with bounded communication and a common output. Local private guesses are free. Given a transcript, the two parties' local consistencies are independent. Include shared guessed information, timing if observable, and any privately produced word in the cost so the word is fixed. A clocked direct transducer supplies finite-coordinate predicates. We also allow arbitrary relations with this finite cover property.

**Communication-to-arity theorem.** Suppose $B_i=2^{\lfloor u_i n\rfloor}$ output bits, $0<u_i<\min(1,\rho_i)$ and
\[
          C_i(n)\le m_i (n+2)^{a_i}2^{\lceil\rho_i n\rceil}
\]
for fixed positive rational $\rho_i$, integer $a_i\ge0$ and $m_i\ge1$. One oracle works for any countable list of such tasks, giving selectors at
\[
         t_i(n)=\lceil\rho_i n\rceil+a_i\lceil\log(n+2)\rceil+c_i
\tag{5}
\]
with $2(2n+1)$ calls and $O(n)$ binary gates. Fractional powers of $(n+2)$ may instead be rounded up in the log term by using $\lceil a_i\log(n+2)\rceil$. If $C_i(n)=o(2^{\rho_i n})$, the exact cap $\lceil\rho_i n\rceil$ suffices with no offset for that task after a cutoff.

As in §2 split progressions to make the schedules strictly increasing and skip initial lengths to ensure $t_i(n)\ge i$. Choose offsets or cutoffs so
\[
                C_i(n)+2(2n+1)B_i\le2^{t_i(n)-i-18}.
\tag{6}
\]
Maintain a nonempty product on finitely many unsealed coordinates. Adding free coordinates does not change deficiency, defined on each side as ambient bit count minus log cardinality. Intersect this product with a transcript product retaining at least a $2^{-C_i(n)}$ fraction. Such a transcript exists by the cover. Each side has lost at most $C_i(n)$ bits of log cardinality, and this word remains legal. Process all tasks at the current stage in succession, immediately storing each chosen word.

Indeed, total deficiency per side before a storage operation is less than $2^{t-17}$ by (6) and geometric summation. Projecting onto the current slice cannot increase deficiency. For the **retention** conclusion of §4.1 use the full current side set $S$, including any constrained future coordinates. In the temporary pruning argument include only current-slice banks. If there are $f$ other coordinates, the product bound is $|S|/2\le 2^f\prod_j|\mathrm{projection}_j|$. Thus (3) holds with $\log|S|-f$ in place of $\log|S|$, and each bank fixing retains the same fraction of the full side set. This costs at most $2qB_i$ deficiency. The hypotheses $B_i/t\to\infty$ and $nB_i=o(2^{t-1})$ hold task by task. Increase cutoffs as needed.

Seal the whole slice separately on each side by choosing a fiber of at least average size. Removing the fixed coordinates then cannot increase deficiency. Earlier finite-coordinate conditions survive because every stage admits a completion and eventually seals all their coordinates. The chosen pairs of banks, translations and masks give the asserted circuits.

For a concrete example take $K=4$, a word of $2^{\lfloor n/8\rfloor}$ bits and clock $O(2^{4n})$. Allow $O(2^{n/4})$ changes of side with at most $O(2^{3n/2})$ bits of state, including positions and any query information, and require totality for every oracle. One exact arity $2n$ works eventually for each task since $7/4<2$. More generally $2^{Kn/2}\operatorname{poly}(n)$ bits and polynomially many changes give rate $K/2$ for the indicated short outputs. Calls inside a side may be long, adaptive and numerous. The restriction concerns **movement of information**. It applies regardless of how the machine was obtained.

### 4.3 Matching obstruction and simultaneous time–space consequence

Fix all other lengths, and vary just the $M=2^r$ cells at the maximum arity. Use §1 with $v<\min(1,a)$, and $B$ the next power of two at least $H$, so $nB=o(M)$. For a fixed $y$ pad arbitrarily to $B$ bits. If a product on the two halves satisfies (2), §4.1 gives an oracle in the product with a size-$O(n)$ circuit realizing $y$ on the first $H$ rows. That circuit occurs among the seeds. Thus **every** product certifying this same $y$ missing has fraction at most $2^{-M/8192}$ in the whole slice. This holds also for certifying a fixed history.

A cover selecting any missing word on every slice therefore has log size at least $M/8192$. Sending one half and returning a word costs $M/2+H+O(1)$ bits with unrestricted local time. This proves the linear scale on the exact relation. In particular the all-oracle transducer furnished by a correct solver in §1 cannot have the small communication used in (5) at a strictly smaller rate than its own accessible cap.

Suppose a sound total procedure for the word changes sides at most $p$ times and needs $S$ bits to convey the entire visible configuration at a change. Then
\[
                (p+1)(S+O(1))+H=\Omega(M).
\tag{7}
\]
Include clocks or head indices in $S$ when needed. One may charge the printed word once by announcing it in advance and checking local pieces against a position counter. A fixed history check with a nondeterministic accepting run for every table's true history gives the same conclusion after adding the $O(h^2)$-bit history to the transcript, choosing $2v<a$. For a restored catalyst fix a legal initial filling, for example zeros. Charge its transferable contents or a sufficient summary at every change. Restoration at the end alone gives no bound on intermediate messages. If the two sides have private memories that are never conveyed, those memories may be retained locally for free.

**Substitution of the actual square root.** Take $1\le d<2$ and the proposed $R=K/2$. Choose $K/2<a<b<K/d$ as in §1 with $bd/2<a$, and shrink $v$ so the virtual-input overhead fits below the space exponent $bd/2$. A correct deterministic solver followed by Williams' simulation gives an all-oracle word procedure using at most $2^{(bd/2+o(1))n}$ state bits. After the history guess its only oracle access is regenerating input constants. Applying (7) to the length-$r$ reads, even with every other slice public, forces
\[
             p+1\ \ge\ 2^{(a-bd/2-o(1))n}
\]
in the worst case. At $d=1$ and $a,b$ close to $K/2$ the switch exponent can be taken close to $K/4$. The bound is on the product of communication per switch and the number of switches. Using a more succinct state message would increase the required number. Thus polynomially many transfers of the compressed space cannot implement the needed all-table task.

A direct sequential snapshot version illustrates the expense. Read the two halves on one tape, separated by $M$ public dummy cells. A head moving one cell per step needs $\Omega(M)$ time per change of side, even with unrestricted local work tapes. Hence $S=o(M)$ implies time $\Omega(M^2/S)$, including for nondeterministic output. At $S=M^{d/2+o(1)}$ this is $M^{2-d/2-o(1)}$, exceeding $M^{d+o(1)}$ for $d<4/3$. This rules out retaining both bounds by that kind of scan.

An ordinary sequential SAT version follows by fixing good lookup wiring in §2.2 and dropping checks 1 and 2. Use the fixed low-function library for **names only**. Compute the selected data bit in each bucket with a separate $O(b)$-gate multiplexer wired to the true input constants, where $b$ is the bucket parameter in §2.2. This keeps all layout wires public. Put the length-$r$ data constants in two separate contiguous regions with $\Theta(M)$ intervening public records. The padded array size in §2.2 is within a factor four of the present $M$. All references and history-dependent records are public once the history is guessed. For 3-CNF use unit signs for the data and gate clauses. Here $T=\Theta(M\log M)$ and the gap is $\Theta(T)$ encoded bits. If the solver is a one-input-head UNSAT verifier, guess the history publicly and simulate its accepting run. With $S$ including positions and the state needed at a crossing, $(1+t/T)S+O(h^2)=\Omega(M)$. This gives $tS=\Omega(T^2/\log T)$ for $S=o(M)$ on these lengths. An ordinary deterministic SAT algorithm also qualifies by complementing. The layout uses a nonuniform choice of **instances**, sufficient for this bound. Arbitrary input addresses, two independently resident heads, or direct queries switching between halves cheaply invalidate this movement estimate. This consequence uses the sequential access restriction.

## 5. Fifth attempt · replace the computation by an algebraic or probabilistic certificate

### 5.1 Sharp leading degree for avoidance

Again fix shorter slices and vary one $M=2^r$ bit slice. A certificate here is a nonzero multilinear $\mathbb F_2$ polynomial $P$ in the $M$ bits such that $P=1$ implies $y$ is absent. Represent polynomials modulo $z_i^2=z_i$. With the parameters of §4.3,
\[
       \min_{y,P}\deg P=(1/2+o(1))M.
\tag{8}
\]
The lower bound is uniform in $y$. It applies to every nonempty support certifying any one history. The upper bound is for **some absent word**, with no claim that its history is fixed.

Let $J$ be the variables of a top monomial of $P$. For every prescription off $J$, summing $P$ over $J$ modulo two yields one. All other monomials miss a variable of $J$ and cancel. Hence every prescription off $J$ extends into the support. Suppose $|J|\le(1/2-\eta)M$ for fixed $0<\eta<1/2$. Select $q$ distinct banks of size $B$ and independent XOR translations as in §2, now with odd $q=O_\eta(n)$ sufficiently large. For a row the conditional damage probability is $\le p=1/2-\eta/2$ since $qB=o(M)$. If $W$ counts hits in $J$, for $\lambda=(1-p)/p$,
\[
   \Pr[W\ge q/2]\le\lambda^{-q/2}(1-p+p\lambda)^q
                   =(4p(1-p))^{q/2}.
\]
The moment bound follows by conditioning, without independence. The union bound over rows succeeds. Prescribe the undamaged positions to the padded target. Any completion on $J$ has a majority decoder in the seed menu, contradicting the certificate. This proves the leading lower bound.

For the reverse bound some $y$ is hit on at most $2^{M-h}$ assignments by averaging. The space of degree at most $M/2$ has dimension $\sum_{j\le M/2}\binom Mj\ge2^{M-1}$ by the independent squarefree monomials (triangular evaluation on subsets). Vanishing at all hit points leaves a nonzero polynomial for large $h$. This proves (8). Multiple alternative certificates cannot evade the lower bound on **each** nonempty one.

A literal accepting path has an even stronger property. Fixing at most $(1-\eta)M$ cells leaves density $\eta$ free. With distinct translated banks as above the conditional free probability is at least $\eta/2$. In $O_\eta(n)$ banks every row can get at least one free position by a union bound. Set the other free cells first, then use one free bit per row to get the desired XOR. Thus a sound direct all-table path printing a missing word must fix $(1-o(1))M$ distinct raw cells on this slice, costing $(1-o(1))rM$ in erased-address writes. This holds on every accepting run and every table. Apply the argument also at each of the top $j$ lengths for any fixed $j$, since the seed menu includes their projections too. Dividing by $r2^r$, summing and then letting $j$ grow gives a write cost at least $(2-o(1))r2^r$, matching the full-scan address cost $\sum_{i=1}^r i2^i=(r-1)2^{r+1}+2$ to leading order. This measures written address bits, without a claim about the leading constant in total Turing machine steps.

### 5.2 PCP access and the quantifier over the oracle

Consider a verifier for a word or history that probes raw table bits. It may have arbitrary proof access. Fix the same proof and all auxiliary data independent of the varying raw table when comparing two runs. Require acceptance at least $c$ on the given valid pair with this proof and at most $s<c$ on each invalid pair for **every** proof. For each of $M/B$ disjoint banks replace its contents by the padded target. The length-$r$ projection on that bank now produces $y$, making the claim false. Couple coins. Until a probe enters this bank, the two runs coincide. Therefore the original run probes each bank with probability at least $c-s$. The expected number of distinct table probes is at least
\[
                      (c-s)M/B\ \ge (c-s)M/(2H).
\tag{9}
\]
The same argument works against auxiliary proof strategies held fixed under the change if soundness quantifies over them. A constant gap and arbitrarily small fixed $v$ leave a query exponent arbitrarily near $a$. For a sound deterministic existential check the literal conclusion above is stronger. A preprocessed trusted table or extension oracle changing with the raw table breaks the coupling. A single specially constructed $A$ may enforce exactly such correlations. Perfect verification only for that $A$ must still respect §3.2's internal-verifier obstruction for the full intersection.

## 6. What remains

A specific sufficient target is to select one legal short output for every all-oracle total single-valued clock-$K$ unary task of §1 at $R<K/d$, on **one** chosen oracle. The common-offset test of §2.3 suffices at $d=1$ if achieved at the stated cap. For $d<2$ a rate $K/2$ would give strict slack. At $d=2$ it gives equality. Rates with $R/K\to0$ would exclude every polynomial ordinary UNSAT verifier and hence give $\mathrm{NP}\ne\mathrm{coNP}$.

The construction in §4 is genuinely at half rate for a communication restriction. The diagonal word has linear communication in the accessible slice, even though it is very short and, with unlimited time, computable in far less space. Likewise the interpolation bound treats arbitrary tables, and (8) charges constancy of a fixed answer over a support. Neither is a lower bound against the correlated fixed point for a single oracle. An improvement would have to exploit the fast **ordinary** verifier's structure while maintaining consistent choices on that oracle. The ability to select a word by brute force in small space alone is excluded by §3.2. No universal impossibility of faster nonrelativizing methods follows.

## 7. Reproduction

Run from the checkout root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B rhofloor/sketches/blueprints/seam_36e_sqrt_space_pincer_compression_circuitsat/probe_seam36e.py)
~~~

The probe uses exact integers and fractions. Its finite examples check the constructions and negative controls, not the asymptotic theorems.

The specified run exited 0 with zero bytes on stderr. With `-O` added it exited 1 at the assertion guard as intended.

| Finite test | Observed result |
|---|---|
| Canonical and multivalued output | 22 valid histories across 22 maps. Rejected 8,775 wrong leaves, 3,839 nonminimal labels and 3,172 false stops. |
| Exact cap | All 16,384 short oracles in a three-input one-gate menu lost a word. The largest menu realized 44 of 256 words. A fresh fourth pin sufficed for its selected word. |
| Lookup | 144 of 256 layouts passed the matching criterion. Tested 262,144 slot-copy cases, 36,864 adaptive requests and 3,072 digit decodings. |
| Interpolation | 16,656 evaluations over the four-element field and 132,128 individual flips. |
| Products | 576 conditional joint laws and 2,304 translated per-row bounds. Three rounds on banks with a dependent future bit gave 16 completions after 32 rare-point removals. In the one-XOR example 200 avoiding products had maximum area four versus joint area twelve. |
| Certificates | All 16 target words in the eight-bit example had minimum support degree two. Checked 102,528 fibers of top monomials and 73,728 comparisons for adaptive probes. |
| Costs | 5,760 path charges, 20,880 communication charges, 10,584 endpoint identities and 54 tail estimates. |

The nested-product example uses four-bit labels. It breaks equal-error ties in favor of larger fibers because even a singleton can pass the fractional cutoff after conditioning at this scale. The proof of §4.1 instead uses $B/r\to\infty$ and $qB=o(N)$ and allows every label retained by its argument. The tiny degree menu tests the support calculation only. It is too small for the asymptotic majority construction.
