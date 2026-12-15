# Seam 18A · Rectangular multiplication closes the fixed-matrix step

## Verdict

**Accept [17D §4.3](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md#L249) as a proof-level specialization of the cited compressor construction. Accept [§3.1](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md#L151) in its stated range. Resolve [§5.2, object A](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md#L326) affirmatively, over every binary matrix, without ports.** The consequences differ sharply between the two spectral cases.

* Fix the total processor $V$ of 17D. **If characteristic two admits ports**, there are $\delta,\sigma>0$ such that at every sufficiently large $n$ its exact trivalent volume over $\mathbb F_2$ exceeds $tn^{1+\delta}$ on the product of any $1\le t\le 2^{n^\sigma}$ copies. Consequently **for every fixed $0<\lambda<\delta$, $\mathrm{MC}(V_n)>n^{1+\lambda}$ eventually**. The MC conclusion even scales linearly through any fixed polynomial batch, with a length threshold depending on that polynomial. $V$ runs in deterministic time $2^{O(\sqrt n)}$ on all strings.
* **Without ports** the full Fourier graph gives $\Omega(tn\sqrt{\log n})$ charged size. It has linear MC. Selecting between it and $V$ gives that charged bound unconditionally at all sufficiently large lengths in the same deterministic time, including the above batch range up to shrinking $\sigma$. There is no unconditional power MC conclusion from this split.
* **The missing exponent is $1/(4k)$** for the rectangular upper bound with $t=q^k$. Pick a large **constant** $k$ after the desired slack. This settles the power question even though $k=2$ alone only certifies an arbitrarily small loss above $1/8$ per-copy overhead exponent. The infimum overhead exponent over allowed batches is zero. A linear bound at the endpoint is a different claim.
* **Kill the extrapolation to all powers or NP.** The printed schedule has a small fixed clock ratio. §4 gives both its exponent budget and a family of admitted wide layouts obstructing a much larger ratio even after retuning. Further, the universal $V$ is $\oplus\mathrm P$-complete by padding and has polynomial trivalent volume. Neither a superpolynomial Boolean lower bound nor $\mathrm P\ne\mathrm{NP}$ follows.

I used [17D](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md) at `3417d87` and inspected [its probe](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/probe_seam17d.py). External inputs below are paper results, with the OpenAI links pinned to `d8a83e95`. I checked the interfaces and the reductions here. I did not independently prove the upstream spectral geometry or run any proof assistant. The [finite probe](probe_seam18a.py) tests identities, edge cases and costs in small instances.

**Convention.** A bit tensor is an array indexed by bits. Compose by multiplying entries and summing over paired indices. Trivalent means at most three incident bits per table. Volume counts tables and wires, including named exterior legs. Self-connections, cross-copy wires, nonlinear entries and cancellation are allowed. See the [exact model](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/model.tex#L63-L88). A batch of predicates denotes their product on disjoint inputs. A batch of matrix graphs means $\prod_i[y_i=Bx_i]$, equivalently the graph of $I_t\otimes B$ with the coordinates arranged by column. It does **not** mean multiplying a vector of length $q^t$ by the Kronecker matrix $B^{\otimes t}$. MC counts binary products with all affine combinations free. Charged size counts all binary gates. Logs are base two.

## 1. The matrix bridge

### Four-part compatibility ledger

| 1 · Source and model | 2 · Required output | 3 · Full cost | 4 · Adversary and verdict |
|---|---|---|---|
| Rectangular bilinear rank over $\mathbb F_2$ | $q\times q$ times $q\times q^k$, all columns independent | Fixed base, power its three linear maps, $O(jr^j)$ gates at level $j$ | Charging only products would fail. Charged conversion works. |
| Fixed $B$, affine allowed | Full graph with $2tq$ named legs | $O(tq^{1+1/(4k)+\tau})$ for each fixed $k\ge1$ integral, $\tau>0$ | Even arbitrary $B$ works with the same batch. An upper bound may use causal circuits. |
| One MC history, including shared products | Full product of answers after feedback | One matrix call plus $O(tq)$, irrespective of multiplicative depth | Nontriangular feedback can cancel. True histories are triangular. |
| No-ports Fourier graphs | Uniform bound for all matrices at all large sizes | $\Omega(tq\sqrt{\log q})$ on a sequence, for every $t$ | Rules out an attained zero-loss linear bound in this case. Compatible with exponent infimum zero. |

### 1.1 Use the long side in the right place

[Amanov, van den Berg and Zuiddam, Theorem 1.2, pp. 2 and 30–31](https://arxiv.org/pdf/2610.30054#page=2) bound **ordinary rank exponents over every field**. For sorted dimensions with weights $x\ge y\ge z>0$ the upper bound is $x+y$ if $z(x+y)\le xy$, and $(xy+yz+zx)^2/(4xyz)$ otherwise. For $k\ge1$, $(x,y,z)=(k,1,1)$ misses the first condition by **one**. Thus
\[
 \omega_{\mathbb F_2}(1,1,k)\ \le\ \frac{(2k+1)^2}{4k}
      =k+1+\frac1{4k}.
 \tag{1}
\]
The tensor $\sum_{i,j,l}e_{ij}\otimes e_{jl}\otimes e_{li}$ permutes its dimensions by cycling factors and transposing indices. This justifies putting the long side last. The same specialization appears in [Uznański](https://arxiv.org/abs/2610.10494). The [arithmetic scope](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/107.md#L8-L13) and [rectangular result](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean#L48-L67) give equality for formal division-free multiplication with both inputs variable. Only the independent upper bound is needed here.

The dual exponent addresses two large dimensions and one small one. Transposition cannot turn $(k,1,1)$ into $(k,k,1)$. Splitting into square products would instead charge $q^{1/4+o(1)}$ above $tq$ using the [November square exponent](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/intro.tex#L12-L32). Equation (1) gives overhead exponents $1/4,1/8,1/16$ at $k=1,2,4$ respectively. Thus $t=q^2$ gives $O(q^{3+1/8+\tau})$ via this algorithm. Neither the variable-input lower bound nor dimension symmetry proves impossibility of $q^{3+o(1)}$ for fixed $B$ at that specific $t$.

### 1.2 Pay for all linear work and bit wires

For fixed integer $k\ge1$ write $\theta=k+1+1/(4k)$. Given $\tau>0$, choose a sufficiently large **fixed** integer base $m$ for which the exact tensor $\langle m,m,m^k\rangle$ has a decomposition of rank $r\le m^{\theta+\tau/2}$ over $\mathbb F_2$. The definition of rank exponent allows this by spending part of the slack on the big-O constant. Flattening gives $r\ge m^{k+1}$ since each output coordinate has a disjoint nonempty support as a bilinear form. A direct dense application of a growing rank decomposition would leave the linear-work bill unpaid.

Use this one decomposition $j=\lceil\log_m q\rceil$ times in tensor product. The two encoders and decoder are tensor powers of **fixed** linear maps, with dimensions among $m^2,m^{k+1},r$. Apply each map one axis at a time to each fiber. Every intermediate array has at most $r^j$ entries, and one fixed map on one fiber costs a constant depending on the base. Thus $O_{m,k}(jr^j)$ binary additions and $r^j$ binary multiplications suffice. Zero-pad both dimensions and the column count to $m^j,m^{kj}$ and discard extra outputs. The padding ratio in each dimension is fixed. Absorb the logarithm into the remaining slack. This argument uses exact rank and no division, interpolation gate or growing extension field.

Now hardwire $B$. Each scalar product in the middle layer has a constant argument, so even a linear circuit suffices. Attach $tq$ output equality checks to the named $y$ bits. Implement gates by their truth relations. Pay for one copy-tree leaf per use, unary tables on ignored exterior bits, and all pins. There are $O(\#\mathrm{gates}+tq+q^2)$ uses including constants, and internal wires are bounded by total arity. The trace is unique for each satisfying exterior assignment. Consequently
\[
 v_{q^k}(B)\le O_{k,\tau}(q^{k+1+1/(4k)+\tau}).
 \tag{2}
\]
The matrices can all use the same topology before specialization. Arbitrary affine offsets just flip named bits.

For any fixed $\epsilon,\xi>0$, choose $k>1/(4\epsilon)$ integral and $0<\tau<\epsilon-1/(4k)$. Eventually $k\log q\le q^\xi$ and (2) is at most $tq^{1+\epsilon}$ **with coefficient one**. No uniformity as $k$ grows with $q$ is used. At the largest permitted batch one can also group complete $q^k$-blocks and pad the last with zero columns. For the precise extremal quantity
\[
 \limsup_{q\to\infty}\max_B \min_{1\le t\le 2^{q^\xi}}
    \frac{\log(v_t(B)/(tq))}{\log q}=0
\]
the upper bound follows for every $\epsilon$ and the lower bound follows from $2tq$ exterior legs. This exact exponent statement gives no prescribed subpower rate.

**Other proposals.** The adaptive counting argument has at most $T\,2^{O(V\log(2V))}$ descriptions through volume $V=Tq^{1+\epsilon}$, since trivalent tables have constant size and every endpoint can be indexed. Distinct matrices are distinguished by a single nonzero test column and zero padding. Hence $Tq^{1+\epsilon}\log(2Tq)=\Omega(q^2)$ is necessary. At $T=q^2$ this obstruction is gone. It supplies no algorithm. Precomputing all sums on blocks of $\lfloor\log q\rfloor$ input bits, then gathering one sum per block per row, pays $O(q^2/\log q)$ per column. A full $2^q$-entry lookup cannot be amortized at the proposed budgets when $\xi<1$. Kronecker factoring a particular $B$ presupposes structure, whereas the power above is of the multiplication algorithm. The ports compressor itself reduces *shared width* of a sum of contractions. It does not turn all the private sums into constant-size truth tables. None of these alternatives is required.

### 1.3 Close the graph once, including jointly computed answers

Let an MC history on $n$ inputs use $s$ products. With product variables $p_1,\ldots,p_s$ exposed there is one affine map
\[
 (x,p)\longmapsto (L_1,R_1,\ldots,L_s,R_s,f).
\]
Each operand pair at $i$ depends only on $(x,p_{<i})$. Pad to a square of side $q$ with zero rows and pinned zero inputs. Attach $[p_i=L_iR_i]$ for every $i$, and pin acceptance. For every $x$ there is exactly one vector $p$ satisfying the product constraints before the output test. Summing over the graph and product legs therefore recovers $f$, including on rejecting inputs. This uses equality of tensors on **all** independent legs before closing them. It does not assume a chronological execution of the graph or a decomposition of its internal sums. Allow $p=p\cdot1$ instead and even a constant accepting trace counts twice, hence zero. That is the precise role of triangularity.

Under ports use §2 below. Suppose more generally that a circuit for the conjunction of $u$ independent $V_n$ answers has $s\le u n^{1+\lambda}$, $1\le u\le n^A$, for any fixed $A\ge0$. Put $q=\lceil4u n^{1+\lambda}\rceil$. Fix $0<\lambda<\delta$ and choose
\[
 0<\epsilon<\frac{\delta-\lambda}{A+1+\lambda},\qquad
 0<\xi<\frac{\sigma}{A+1+\lambda}.
\]
For $u=1$ take $A=0$. This gives the required slack $(1+\lambda)(1+\epsilon)<1+\delta$. For general $u$, replicate the **whole** proposed history $t=q^k$ times using (2). Eventually $ut\le u2^{q^\xi}\le 2^{n^\sigma}$. The charge is
\[
 v_t(B)+O(tq)\le O(tq^{1+\epsilon})
   \le O(tu\,n^{1+\lambda+(A+1+\lambda)\epsilon})
   =o(tu\,n^{1+\delta}).
\]
This contradicts §2 for the batch $ut$. Multiple output bits may simply all be pinned, with $O(tu)$ extra cost. The same proof applies to the [original signed processor reduced modulo two](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/model.tex#L81-L88) under ports even if the short-job modification is set aside. That fallback alone does not give the desired deterministic clock.


## 2. Audit of the two clocks

The relevant hypothesis is the [uniform squared-distance Poincaré inequality on an unbounded bounded-degree family](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/prices.tex#L129-L149) for characteristic two. In this section assume it holds. Use the prime-field version of the compressor. Its finitely many template entries can be fixed as bits in programs in the **contradiction**. The language itself needs neither these entries nor a decision procedure for ports.

### Four-part compatibility ledger

| 1 · Source and model | 2 · Required output | 3 · Full cost | 4 · Adversary and verdict |
|---|---|---|---|
| [17D lines 253–259](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md#L253), arbitrary processor input | One bit even for invalid code | $\mathrm{poly}(n)2^{\lfloor\sqrt n\rfloor}$ | Counting arbitrary padded tails can erase a valid path. Force zeros. |
| [Line 263](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md#L263), public trace with capped jobs | Exact parity with fixed pairs and description-dependent pins | $O(1+T_-w_0^{O(1)}/n)<R$ processors, $Rn w_0^{O(1)}$ listing | A nondeterministic delimiter or unused paired bit doubles a count. Use the canonical stream. |
| [Lines 264–270](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md#L264), long RAM trace and admitted terms | Independent private sums conditional on **all** shared values | $O(C^{2l}(D+1)+C^lB w_0^{O(1)})$ local guesses, public cost (4) | Includes failed local assignments and terms with no valid selector. Map tests are deterministic. |
| [Lines 272–280](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md#L272), genuine vs substituted contraction | Same closed scalar for the actual stored description | $O(Rn^{1+\delta}w_0^{O(1)})<T_+$ per evaluator path | Pairings inside one batch and program literals are allowed. No execution of the printed code by the evaluator. |
| [§§4.2 and 4.4](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md#L233), combined family | Unconditional charged bound for the product language | $O(S+tn)$ compilation and bounded-ratio padding | The no-ports graph checks a linear map, so there is no comparable MC transfer there. |

### 2.1 What the evaluator of the language actually computes

Set $G=\lfloor\sqrt n\rfloor$, $J=\lfloor n/8\rfloor$, $L=\lceil\log(n+1)\rceil$. Use fixed mode bits, a length and a bounded code area, and a $J$-bit data area. The three modes return one, check deterministic code in $n^{100}$ steps, or multiply the job parities. Use an explicit transition table with a fixed alphabet and polynomial-time syntax checks. Reject invalid formats in a specified way and ignore spare exterior input bits. On every job give the same program only $n$ and that job, fresh workspace, and at most $n^{20}$ simulated steps and $G$ guesses per path. Exceeding either cap fails that path. These choices specify the benign parsing freedoms in 17D.

For each job enumerate $G$-bit tapes and count a halting accepting path just on the tape with zero unused suffix. For example, accepting on a first guess of zero gives one accepting path but two accepting length-two extensions. There are at most $n$ jobs. Enumerating **separately** and multiplying the resulting bits takes $2^G n^{O(1)}$ deterministic time, even on adversarial program strings. The product for zero jobs is one. No public summation occurs in this decision algorithm. The [original processor](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/model.tex#L20-L46) permits $n^{100}$ steps with fresh guesses throughout. Merely citing its batch hardness would not justify this change.

### 2.2 Trace and chunk bookkeeping

Use the [RAM convention and row construction](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/gap.tex#L13-L129). Throughout this audit
\[
 n^\rho\le\log R\le3n^\rho,\quad
 w_0=\lceil20\log(nR)\rceil,\quad
 T_-=\lfloor Rn^{1-b}\rfloor,\quad U=T_+=\lceil Rn^{1+b}\rceil.
\]
The public cap charges each job and every issued bit. Initialization, probe order including instruction fetches, and designated final reads have fixed rows. Pad halts uniquely and pin unused guesses to zero. Sort probes with deterministic tie breaking by address and time. A read is forced by the preceding write or zero default. Given the actual path, all comparator, propagation, slot and equality bits are forced. Conversely any satisfying tableau gives the actual path by induction on time. Guessing a read in the representation introduces no extra multiplicity. The sorted data depend on the path, while the links of a bitonic network depend only on indices.

The [source stream construction](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/gap.tex#L131-L182) already pays for the length field. The longest record has $H=1+L+G<J/2$ eventually. Use a one start bit, the length (allow zero), then that many bits. Interpret an all-zero tail **or exact end of chunk** as end, and reject a truncated field, an excessive length or a nonzero tail after a zero marker. Alternatively reserve one additional bit in every chunk. Open a new chunk *before* a job whenever fewer than $H$ bits remain. Every closed nonfinal chunk has more than $J/2$ occupied bits. For $m$ jobs and $p$ data bits, the chunk count is at most
\[
 1+2((1+L)m+p)/J.
\]
This handles even a stream of empty jobs. Reject malformed issuing instructions, zero-fill all reserved unused space, and read the entire reserved stream on halt in its separate address space. Writing fields, checking the actual cap, padding and final reads fit a trace of $O(T_-w_0^{O(1)})$ ticks. The stream cannot be forged by program writes.

Pack $\Theta(n)$ bits of constant-size trivalent records per deterministic checker with room for its header. A single record contains a table, arity and incident values. Wiring supplies addresses without per-record address fields. Equality vertices distribute repeated inputs. Pair both ends of each link even within one checker, attach each chunk bit exactly once, pin all literals, and **pin every unused slot**, including those of filler processors. One loose paired bit on a constant-one component would contribute $1+1=0$. The combined count is $O(1+T_-w_0^{O(1)}/n)<R$ with the slack below. Generating every pin and pair costs $O(Rn w_0^{O(1)})$. Invalid traces have zero checking product. For each valid trace the forced chunks multiply exactly the parities of the independent jobs. Thus contracting $R$ copies of $V_n$ recovers the completed public count modulo two for the capped private machine. No claim for every $n^{20}$-time private machine is needed.

### 2.3 Uniform private guess audit

Use the [exact expansion](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/compress.tex#L14-L75) and [long trace construction](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/gap.tex#L184-L295). Set $a=1/20$, $B=2^{\lfloor a\log n\rfloor}$, $l=\lceil z\log n\rceil$. The compressor has a fixed $C\ge2$ and consumes $b_0$ lane coordinates per block. Choose $z>0$ rational with $z\log C<a/4$, so $C^l\le B^{1/4}$ eventually even after rounding.

1. **Routing.** Group the power-of-two row array into buckets of $B$ rows. Link masks are fixed XOR differences, including suffixes of ones for adjacent rows. Route each high-bit mask around the cyclic butterfly. Each partial XOR is a permutation. Number slots by mask, type, low source index and bit number. One can reserve the full Cartesian ranges and pin surplus slots. This gives unique relay extensions and lets one generate capacities without scanning $B$ rows at public cost. There are $P_0=O((U/B)w_0^{O(1)})$ positions, maximum width $D=O(Bw_0^{O(1)})$, and $\log(U/B)+O(1)=\Theta(n^\rho)$ lane bits, eventually more than $b_0 l$.
2. **History and arguments.** The [descriptor procedure](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L561-L664) gives one public path per admitted history. It chooses the layout by the prescribed tie rule and rejects nonadmission *before* issuing jobs. Admitted terms may later contribute zero. Guess each final arc string once publicly, copying to both endpoints. Also condition on exponent claims when used. Initial description words intersecting a moved bucket travel as literals. All of this data is fixed when bounding or evaluating a private sum.
3. **Hidden indices.** The [iterated bound](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L314-L340) holds for **every admitted sequence**, before inspecting private values. There are at most $C^l$ occurrences per final position, each field of length at most $C^l(D+1)$. Guess one bit per distinct summed coordinate, reusing its local identifier at all slices and reads. Distinct old half-edges separated by a conversion really are distinct indices. Do not prematurely identify them. Ties are tests. A relay checks occupancies, equalities and pins. For each moved initial bucket, guess its full internal trivalent assignment of $O(Bw_0^{O(1)})$ bits, even allowing failed row checks. This charges the factors hidden behind the word “occurrence.”
4. **No extra selector guesses.** In the [motif construction](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L102-L143), selector strings are part of the supplied fields. Test agreement, range and total payload, split the fields, then read constant-size entries. An outer payload with no realizing selector fails. There is no search for a compatible selector. This step and exponent tallying are deterministic once the strings have been specified.

Consequently the maximum guess count **on any path** satisfies
\[
 G_{\rm used}\le O\big(C^{2l}(D+1)+C^l B w_0^{O(1)}\big)
       \le n^{3a/2+O(\rho)}.
 \tag{3}
\]
Choose $\rho$ small so even the enlarged record bound $C^{2l}(D+B+1)w_0^{O(1)}$ is $o(n^{1/4})$. This leaves strict room below $\lfloor\sqrt n\rfloor$ for both job length and guesses. No dependence on the public bit *values* enters these bounds. Malformed standalone words can fail early or hit the explicit caps. No genuine term loses a path. With enlarged record bound $M_0$, private RAM time is at most $C^l(M_0^2+B)w_0^{O(1)}\le n^{13a/4+O(\rho)}<n^2$. A list scan simulation on tapes and the fixed interpreter fit $n^{20}$. There is no $U$-step machine run in any one job.

### 2.4 Scalar weights and public cost

Fix the history and final arc assignment $(h,z')$. Write $N_i(e)$ for the number of private successes at site $i$ with canonical exponent vector $e$. The public-weight method in [the clock proof](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/gap.tex#L249-L318) gives, in the prime field,
\[
 \sum_{(e_i)}\boldsymbol\alpha^{\sum_i e_i}
        \prod_i (N_i(e_i)\bmod 2)
   =\prod_i\left(\sum_e \boldsymbol\alpha^e N_i(e)\right).
\]
Use $0^0=1$. Each private assignment passing the tests agrees with exactly one local exponent vector. There are a fixed number of scalars. Local exponents are polynomial in $C^l,D,w_0$, and global sums are at most $P_0$ times such a polynomial, hence $O(w_0)$ bits each. Choose canonical bounded claims and sufficiently wide counters, rejecting out-of-range values without modular wraparound. Keep the branch precisely for weight one. **Simplification in $\mathbb F_2$** — instead reject locally on any selected scalar zero, omit all exponent guesses, and use unit public weight. Both versions give the same parity.

Only now sum over $(h,z')$ by contraction. If two checks require $z'=0$ and $z'=1$ respectively, multiplying their separate marginal sums gives one, while a single shared sum gives zero. This is why putting an incident shared bit on a fresh private tape without its public pin would break the proof.

The public cost including rejected paths is bounded by
\[
 O\big((C^l P_0 + R + U n^{-z}) w_0^{O(1)}\big).
 \tag{4}
\]
The first term covers descriptors and claims per final position. Pass intervals and sizes for fields, never their hidden contents. The second visits the actual initialization words once since every original factor moves intact to a single site. The third pays both appearances of the surviving strings by the $2^{-l}O(P_0(D+1))$ width estimate. Canonical lengths, job issue and admission tests are included. The cost of expanding all rows in public would ruin (4).

### 2.5 The diagonal has finite execution

Take $2b<\min(a/2,z)/2$, $0<\delta<b/2$ and then $\rho$ sufficiently small for all the fixed word polynomials, with $0<\sigma<\rho$. Equation (4) is $o(T_-)$ since $T_-/U=\Theta(n^{-2b})$. Suppose some sufficiently large $n$ and $1\le t\le 2^{n^\sigma}$ have a network $\mathcal B$ of volume at most $tn^{1+\delta}$ for $V_n^{\otimes t}$. Put $R=t2^{\lceil n^\rho\rceil}$. It is divisible by $t$ and $\log R\in[n^\rho,3n^\rho]$. With bounded arity and binary tables, $O(tn^{1+\delta})$ indexed words, code and parameters fit below $R/10$. This is **public advice in the contradictory computation**, absent from the definition of $V$.

Use [the two distinct programs in the batch argument](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/batch.tex#L15-L90).

* $W(D)$ is the pin-and-pair generator for the universal public RAM with the designated capped private machine. Its topology depends on size parameters. Its input words, including all stored instructions, become literals. Write $Z(D)$ for the genuine scalar of $W(D)$.
* The fixed public-only evaluator $E$ takes $D$ as data. Generate $W(D)$, substitute $\mathcal B$ for each whole batch, guess each internal bit once, and test the selected local entries and links. This is exact under arbitrary subsequent contractions, including pairing two slots of one batch. Over $\mathbb F_2$ the selected product is already a bit. Each path costs $O(Rn^{1+\delta}w_0^{O(1)})<T_+$, including pin generation. Thus $\#E(D)\equiv Z(D)$ whenever the advice is correct. There is no call to any processor evaluator.
* Install in $D_0$ a program $P$ that accepts once on one branch and runs the compressed simulation of $E(D_0)$ on the other. Reserve read-only access to the initial padded data. Copying active words and zero padding takes $O(R)$ ticks. The simulated **instruction stream** is the fixed evaluator's, with $D_0$ supplied as data. If code and data share the $R$-word area, reserve a disjoint constant prefix for $E$, shift the short active segment and reconstruct the virtual zero tail by length. All field offsets, trace templates and checking programs can be fixed in advance. The machine needs no quotation routine that executes $P$ to recover its text.
* Constructing this long trace *description*, releasing jobs and applying weights fits $T_-$ by (4). The public branch does not run $E$ to completion and then compress its answer. The private jobs check local pieces of an alleged $E$ path. When $E$ generates the smaller trace wiring it only prints constraints on paths of $P$.

Thus $Z(D_0)=1+\#E(D_0)=1+Z(D_0)$ in $\mathbb F_2$, impossible. The construction works at **each** sufficiently large length and for **each** bad batch, without a uniform way to find the bad networks. This proves the claimed conditional volume bound.

### 2.6 Joining the alternatives

In the other case use the [uniform-destinations lemma](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/list.tex#L55-L126). On $\mathbb F_3^{2h}$ of size $N=9^h$ take the Fourier map $L$ over $\mathbb F_4$ with positive character and two bits per symbol. For translation $S_a x(u)=x(u-a)$, $LS_a=D_aL$ with $D_a$ diagonal phases. Orthogonality gives invertibility since $N$ is odd. Two graph tensors with the middle registers connected by $y'=D_a y$ contract to $[z=S_a x]$. When consistent, $y=Lx$ and $y'=Lz$ are unique. This uses the graph function even if its internal counts cancel. All phases have constant-size bit gadgets on a fixed topology. With independent or correlated uniform shifts, each of $2tN$ bits has $N$ possible uniform destinations in its plane and list. Hence $2v+O(tN)=\Omega(tN\sqrt{\log N})$ for every batch when there are no ports.

Use length $n+1$, one mode bit and an $n$-bit body. One mode runs $V_n$, the other tests the graph for largest $9^h\le n/4$ ignoring spare bits. Then $4N\le n<36N$. Pin the mode and spares separately on every copy. A charged circuit of size $S$ compiles with volume $O(S+tn)$, so the weaker of the two alternatives gives $\Omega(tn\sqrt{\log n})$ at all large lengths. A decrease of the batch exponent absorbs the one-bit length shift. No spectral choice enters the program. The graph checks $2N$ affine equalities by conjunction, costing at most $2N-1$ products with free affine operations. This exact counterexample to transferring the no-ports charge to MC also rules out a universal $o(q\sqrt{\log q})$ matrix price in that branch.


## 3. Audit of distinctness, selectors and batch range

### Four-part compatibility ledger

| 1 · Source and model | 2 · Required output | 3 · Full cost | 4 · Adversary and verdict |
|---|---|---|---|
| [Two distinctness tests](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/list.tex#L11-L44) | Product of tagged tests with all groups independently named | Two joint networks plus $O(tQh)$ bits and gates | Repeated tags fail the first test. In characteristic two the signed comparison still works. |
| [Tagged descent](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/exact.tex#L16-L31) | Exact trivalent tensor on a larger processor batch | Full groups charged by incidences, one extra partial batch per iteration | The final incomplete group is the only new $t$-cost. The requested range fits. |
| Upward polynomial over $\mathbb F_{2^{2w}}$ | Test every multiplicity even | Check all odd indices through $s-1$ for even $s$ | The zero record has unit factor. Even $s$ resolves it, literal odd-length extension fails. |
| Selector contraction over $\mathbb F_2$ | Product of distinctness bits on disjoint lists | $O(S+tM)$ once, including masking, parity pins and all copies | Missing parity pin fails on an injective list containing zero. No independence of the circuit gates is needed. |

### 3.1 From the published range to the requested range

Put $s=2^w$, $M=2ws$, $h=w-1$, $Q=2^h$, so $M=4Q(h+1)$. The [paper statement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/obstruction.tex#L44-L55) covers $1\le t\le 2^w$. The stronger [manyList_full declaration](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean#L18-L22) reaches $2^{w^{1+\eta}}$ for a fixed $\eta>0$, eventually exceeding $w^2 2^w$ since $w+2\log w=o(w^{1+\eta})$. Here is a separate check using the paper's trivalent model.

Suppose a distinctness batch costs $\le tM w^\eta$. One use tests that $Q$ tags are a permutation by padding the list with $Q$ distinct reserve words with another prefix. A second use includes one actual payload per tag and at each address the choice of a reserve or comparison record. For a valid permutation the summed factor at an address is $1-[x_{\pi^{-1}(j)}\ne y_j]$. Over $\mathbb F_2$ this also equals equality. The first test kills all invalid permutations. Thus we have a network of size $O(tQ h^{1+\eta})$ for $t$ tagged tests. Under no ports, pinning uniform permutations gives $\Omega(tQh\sqrt h)$ at **all** $t$ by uniform destinations, contradictory for $\eta<1/2$.

Under ports follow the [published descent calculation](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/list.tex#L128-L205), using its original processor $U_\ell^*$, independent of §2. Write $\delta_0,\xi_0$ for its batch exponents and $a_0>0$ for the tagged descent saving. Choose $b_1>\max(5,2/\xi_0)$, $\ell=\lceil h^{b_1}\rceil$, and $0<\eta<\min(a_0/4,b_1\delta_0/4,1/4)$. Start with $j=Q^2$ processors. A bounded-degree polynomial-size network per processor exists by summing over verifier guesses with unique padding. Normalize by equality leaves and subdividing loops, changing size by a constant. For normalized size $m$ and $j\ell$ open bits descent gives $dj$ copies using trivalent gates and tagged calls, at cost
\[
 O\big(d(mh^{-a_0}+j\ell(\log h)^{O(1)})\big),
 \qquad \log d=O((\log h)^2).
\]
Each full group of $t$ calls already pays $3tQh$ incident bits. Substitute the joint tagged network at factor $O(h^\eta)$ and pay separately for at most one final group, padding any unused tests by the identity permutation and zero payloads. If there are no calls, no group is needed. A wire internal to a group is legal because the entire exterior tensor agrees.

For $x=m/(j\ell)$ and $1\le t\le w^2 2^w=2Q(h+1)^2$, the last group's normalized cost is at most
\[
 O\left(\frac{tQ h^{1+\eta}}{dj\ell}\right)
   =O(h^{3+\eta-b_1})=o(1).
\]
So $x'\le h^{-a_0/2}x+h^{2\eta}$ eventually. The initial $x\le h^{A_0}$ for a constant $A_0$. After a fixed number $L_0>2A_0/a_0$ of iterations, $x=O(h^{2\eta})=o(\ell^{\delta_0})$. Throughout, $j=Q^{2+o(1)}$, the exterior count alone exceeds $Q$ and the size including renormalization is below $Q^4$. Also $\log j=(2+o(1))h\le\ell^{\xi_0}$. This contradicts processor hardness. All bounds are uniform over the new $t$ range. In particular $t=M$ fits from $w=2$ on, with equality there. Hardness is eventual.

The same paper calculation covers any prescribed $t\le M^A$ with fixed $A>0$ by taking $j=Q^{\lceil A\rceil+2}$ initially and the descent proposition with fixed upper size exponent $J=\lceil A\rceil+4$. The final group now has an exponentially small normalized cost and $\log j=O_A(h)$ throughout. This argument by itself does not assert the stronger superpolynomial declaration.

### 3.2 The exact zero-record and odd-length boundary

For $A_x(T)=\prod_{i=1}^s(1+x_iT)$ the formal derivative vanishes iff the odd coefficients vanish. Every nonzero record gives a distinct linear factor by value. In characteristic two the derivative criterion is equivalent to even multiplicities of **nonzero** values, by unique factorization and perfection of the finite field. Zero contributes the unit. At even $s$ the parity of the total then forces even multiplicity of zero as well. There is no check on index zero or on the coefficient of $T^s$ for even $s$. For odd $s$ the latter index must be checked in the derivative test. For instance the product for $(1,u,1+u)$ over $\mathbb F_4$, $u^2=u+1$, has zero linear coefficient and nonzero cubic coefficient.

For fixed $x$, put $y_i=z_i x_i$ and impose $\bigoplus z_i=0$. Each nonzero value is even in $y$ iff its selected occurrences are even in $x$. Even selection then forces an even number of **selected zeros**. Conversely an even selection in each value class satisfies the parity pin and all the nonzero checks. Thus for even $s$, with $E$ the literal all-even test,
\[
 \sum_z[\bigoplus z_i=0]E((z_ix_i)_i)
   =2^{s-d}\pmod2=[d=s],\quad d=|\{x_i\}|.
\]
The one-hot column map has rank $d$, including the row for zero if present. An empty collection gives one. If the parity pin is omitted, any injective list containing zero has two surviving choices and returns zero. For an odd length the literal all-even predicate is identically zero, failing already on $(0)$. The derivative-only test still works in the masked sum with the parity pin for **any** length. Equivalently append one zero to the masked list for odd length and use the all-even test there. No odd-length repair is needed at $s=2^w$ for $w\ge1$.

Feed the masked bits and selector parity constraints to the entire proposed circuit once. Distribute selector bits with charged copy trees. On each selector setting all internal Boolean values are forced. Pin the answers or their conjunction to one. After contraction only the product of functions must factor, so the independent selector sums give the desired batch. Volume $O(S+tM)$ and the above lower bound give $S=\Omega(tM w^\eta)$. Computing odd coefficients instead incurs only a further $O(tM)$ zero-test cost. Adjacent lengths $M$ have bounded ratio for scalar padding.

**Other §3 transfers.** For the power sums, repeated squaring fills the missing positive even indices below $s$, and $p_0=s=0$ even with zero records. The Vandermonde matrix on indices $0,\ldots,d-1$ has rank $d$. For variable-coefficient evaluation the number of polynomials of degree below $s$ vanishing on the list is $|K|^{s-d}$, of odd parity precisely at $s=d$. The sum requires free coefficient legs. For [the packed profile](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md#L203), inverse Fourier in the first coordinate recovers each bucket's phase sums. The canonical profile is nonzero in each of the $s$ required buckets, forcing one record in each by counting. Reading every payload trit distinguishes the payloads. This uses binary rank inputs, $h\ge1$ and the [single tagged-test lower bound](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/MatrixExponent/Tagged/Hard.lean#L6-L14). It gives no dense-grid budget conversion.


## 4. Where the clock stops

### Four-part compatibility ledger

| 1 · Attempt | 2 · Needed guarantee | 3 · Binding cost | 4 · Failure witness or surviving variant |
|---|---|---|---|
| Increase $\delta$ | Visit the substituted tensor within the large public clock | $\delta+p_E\rho<b$ and (5) below | The source schedule cannot reach either the square $1/4$ overhead or $0.37$. Take larger fixed $k$ in (1). |
| Increase bucket size or block count | Pay every public path and every private tape | Layout saving, width saving and local growth compete | Balanced admitted payloads force (8) for the literal schedule. |
| Iterate the compression | Compose simulations without paying for all their job interfaces | Whole old factors and their hidden assignments persist | A machine issuing jobs is outside the long-clock input contract. Keeping all original guesses gives a capacity bound. |
| Shorten the evaluator | Deterministic enumeration or NP decision on every input | $2^G$ for enumeration, parity for the decision | Smaller power and quasipolynomial clocks survive. Log guesses fail in the literal trace. Existence does not test parity. |

### 4.1 Sufficient inequalities and their scope

Write $c=\log C$, $B=n^{a+o(1)}$, $C^l=n^{cz+o(1)}$, $G=n^{\gamma+o(1)}$. Let $p_W,p_E,p_D,p_G,p_T$ bound the **fixed** word exponents in wiring, evaluating, (4), the private length/guess estimate and the private RAM time respectively, increasing them to absorb all fixed polynomial factors. With strict slack for constants the checks are
\[
\begin{aligned}
 p_W\rho &< b, &\delta+p_E\rho &< b,\\
 2b+p_D\rho &< \min\{a-cz,\ z,\ 1+b\},\\
 a+2cz+p_G\rho &< \gamma, &
 2a+5cz+p_T\rho &< 2.
\end{aligned} \tag{5}
\]
For the source's stronger record target also use $a+2cz+p_G\rho<1/4$. The last inequality reserves the source's generous tape-simulation allowance. The second line is (4) divided by $U$, compared to $n^{-2b}$. The $1+b$ term comes from $R/U$. Exponents of $w_0$ are independent of $b,\rho$. Take $a=1/20$, $cz<a/4$, $2b<\min(a/2,z)/2$, then $\delta<b/2$ and $\rho$ small, as in [the source choices](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/gap.tex#L308-L318). Even ignoring all word losses this **example schedule** has $\delta<1/320$. No numerical positive universal $\delta$ is certified just from that ceiling. In particular $C$ is unknown.

There is also a clean optimization of what these **bounds certify**, as distinct from a necessary bound on an algorithm. With no word losses, if $d=\min(a-cz,z)$ then $a\ge d+cz$ and $z\ge d$. Hence
\[
 (1+3c)d\le a+2cz<\gamma.
 \tag{6}
\]
Equality in the relaxed optimization is approached by $z=d$, $a=(1+c)d$. Further source restrictions can only reduce the certified window. With symmetric clocks one needs $2b<d$ and $\delta<b$. With asymmetric clocks $T_-=Rn^{1-v}$ and $T_+=Rn^{1+u}$ one needs $u+v<d$ and $\delta<u$ before word losses. This saves a factor in the accounting but cannot yield unbounded powers. Even improving the aggregate descriptor term from $C^lP_0$ to $P_0$ would only replace $1+3c$ by $1+2c$ in this optimization. These upper estimates alone cannot disprove a more efficient implementation.

### 4.2 An actual hostile history for the published implementation

Here is a separate obstruction that does not reverse an upper bound. It concerns the explicit motif admission rule, full public scans, one job per final position, and guessing the allocated hidden fields before testing them. It allows retuning the bucket size and number of blocks. Changing the admission rule or symbolically eliminating local variables would require another analysis.

Let $L$ now be the total number of **shrinking substeps**, excluding degree refreshes. Let $W_i$ be total arc width at a stage, $P_i$ its position count, and $P_0,W_0$ the initial values. By [packing](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor-appendix.tex#L9-L27) every shrink divides the position count by $K=2^{2d+1}d\ge 2^{11}$ since $d\ge4$. Refresh preserves the count and concatenates the old wires into external arcs of the same total width, adding internal wires. The [descriptor scans](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L603-L649) actually visit the initial arcs, so $P_0=O(T_-)$ is necessary for this code.

For one [six-party motif](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L214-L241) let $x,y$ be its demand widths of relative masses $r=1/3,1$, and let each supply group have total mass $m=1+r$. Set $\mu=\sqrt{31/32}$. In **both** groups take the payload
\[
 v_e=\left\lfloor \mu (x+y) q_e/m\right\rfloor .
\]
Then
\[
 \sum_e v_e^2/q_e\le 2\mu^2(x+y)^2/m
   \le (31/16)(x^2/r+y^2).
\]
For a nonzero demand the [conversion proof](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L65-L109) takes a radius multiplier strictly above $\sqrt{31/16}$ for the printed motif estimate, rounds the demand norm **up**, and allows every nonnegative integral payload within that ball. The zero demand uses its unit term with zero payload. Thus these indices are admitted, irrespective of the existence of an actual selector sequence. The source explicitly [retains potentially zero terms](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L617-L621). If using a smaller radius multiplier in a different identity one must change this witness.

Either common layout keeps at least $\mu(x+y)-4$ bits, since there are four edges per group and selectors can only add width. Concatenation, integral division into pieces and regularization preserve payload totals. The [shrink and refresh rules](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L363-L509) therefore allow a history satisfying
\[
 W_{\rm final}\ \ge\ \mu^L(W_0-O(P_0)).
 \tag{7}
\]
Indeed each shrink loses at most a fixed constant times its current position count in rounding. Dividing by the cumulative $\mu$ factors leaves a geometric series with ratio at most $2^{-11}/\mu$. During refresh choose any admitted internal term. This is a worst-case **path**, with no claim its contribution survives the final parity sum.

For the routed bitonic trace $W_0=\Omega(U)$ already from one whole inter-bucket comparison layer. The lane supply for positive block count gives such a layer. Suppose the desired ratio $r_* = U/T_-$ grows. Then $P_0=o(U)$, and the public program guesses each final bit before checking any private assignment. On this history (7) forces $r_*=O(\mu^{-L})$. With no shrink, direct public width already costs $\Omega(U)$.

There is a second payment. In the source's hidden-field implementation, the first conversion exposes the old half-wire strings as local summed arguments, as specified in [the kernel identity](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/compressor.tex#L296-L312). Guessing them in full requires at least $W_0$ private bits in total. They move with the factors through all further steps. Equivalently, in the literal full row-assignment implementation at least one guessed coordinate per row gives $\Omega(U)$ even just from local trace assignments. Guessing all allocated strings before checking entries makes this independent of later failures. With $P_f\le P_0 2^{-11L}$ jobs and a cap $G$ per job this forces $r_* = O(G\,2^{-11L})$. Combining, with $\beta=\log(1/\mu)>0$,
\[
 \boxed{\displaystyle r_* = O\!\left(\min(2^{\beta L},G\,2^{-11L})\right)
               =O\!\left(G^{\beta/(11+\beta)}\right).}
 \tag{8}
\]
The last estimate follows by balancing the increasing and decreasing terms, or taking their weighted geometric mean. It is a ceiling for this schedule even if the word overhead were free. With $G=\lfloor\sqrt n\rfloor$ it excludes a ratio as large as $n^{1/4}$ by a wide margin. In the symmetric scheme $r_*=\Theta(n^{2b})$, whereas the evaluator wants at least $n^\delta$ growth beyond the $Rn$ scale. This explains why enlarging $B$ and increasing the number of the same blocks cannot meet the square multiplication price. The rectangular detour only needs some positive $\delta$.

### 4.3 Why iteration does not give every power

The large-clock simulation accepts a public RAM **without jobs**. Its output is a smaller public computation **with jobs**. Reapplying it to the public part must keep the ordered stream of jobs and their argument values. Summing each row independently can destroy shared-bit conditioning. Flattening the jobs as ordinary guesses restores their cost. Nesting them while retaining all old private variables also has a direct obstruction. With one issued job costing at least a tick, at most $T_-$ final jobs can store at most $GT_-$ guesses. Retaining $\Omega(U)$ original bit coordinates forces $U/T_-=O(G)$, even ignoring (7). Splitting a private sum at a shared index requires a new shared summation or an exact summary of its boundary dependence. The source gives no such free summary.

There is a model-wide obstruction for this **particular language and volume method**. A polynomial-time nondeterministic machine can run the jobs sequentially on fresh guesses, accepting exactly when every chosen path accepts, and use the deterministic mode as given. Its number of successes modulo two is $V$. Unroll the polynomial-time verifier, sum over the guess legs with forced unused suffixes, and pin its output. This gives some fixed polynomial $n^{K_0}$ upper bound on trivalent volume, and $O(t n^{K_0})$ by disjoint union. Therefore even a different exact trivalent argument cannot prove a superpolynomial **volume** bound for $V$. This says nothing comparable about converting that sum to a deterministic circuit. Changing processors for each requested power would also require a separate construction of one language with the desired simultaneous quantifiers.

### 4.4 A clock reduction that works, and the next obstruction

The square root is convenient. For **any fixed rational $0<\gamma\le1/2$**, change the per-job guess cap to $\lfloor n^\gamma\rfloor$ and keep the input cap as before. Choose rational $a\le\min(1/20,\gamma/2)$ positive, then $cz<a/4$, and the other slack as in (5). The routing proof uses a power-of-two bucket, and all its size and tape estimates remain valid with this smaller $a$. This yields time $2^{O(n^\gamma)}$, with new positive power and batch exponents under ports. The MC argument works for each such fixed choice. Sending $\gamma$ to zero inside a single bound is unjustified.

There is a useful intermediate scale for the **charged** conclusion. Fix constants satisfying (5), with $\gamma=1/2$, and choose a fixed integer $K$ so $K\sigma>1$, $K\rho>1$ and $K\delta>1/2$. Put $N=\lceil\log n\rceil^K$. Keep actual processor width $n$, change the guess and job-length caps to $\lfloor\sqrt N\rfloor$, and use
\[
 t\le2^{N^\sigma},\quad R=t2^{\lceil N^\rho\rceil},\quad
 T_\pm=RnN^{\pm b}\ \text{with the original rounding},\quad
 B=2^{\lfloor a\log N\rfloor},\quad l=\lceil z\log N\rceil .
\]
This rescaling requires reopening the **proof** of the clock theorem. Indeed $w_0=\Theta(N^\rho)$ dominates $\log n$, $\log(U/B)=\Theta(N^\rho)$, and all descriptor lengths and row overheads are still polynomial in $w_0$. The $J$-bit chunks and packed checkers have size $\Theta(n)$, giving $O(1+R N^{-b}w_0^{p_W})<R$ processors. Long-trace costs divided by $U$ are $O((N^{-a+cz}+N^{-z}+1/(nN^b))w_0^{p_D})$. Private lengths and guesses are $o(N^{1/4})$, with private time easily under $n^{20}$. A proposed volume $tnN^\delta$ fits in $o(R)$ words and evaluates in $O(RnN^\delta w_0^{p_E})<T_+$. These are precisely the steps using the original scale. All other substitutions and the literal-code diagonal are unchanged.

Thus in the port case this quasipolynomial-time processor has volume $>tn(\lceil\log n\rceil)^{K\delta}$ through a range containing all fixed polynomial batches eventually. Joining with the Fourier graph gives the **unconditional charged** $\Omega(tn\sqrt{\log n})$ in deterministic quasipolynomial time for polynomial batches. Existence of a fixed $K$ suffices. If there are no ports any large fixed $K$ works for the joined lower bound. Equation (2) with a fixed $k$ does not convert this smaller logarithmic gap to an MC bound.

For ordinary polynomial time by exhaustive enumeration, one wants $G=O(\log n)$. The literal trace fails even before attempting a power lower bound. Write $H$ for the log of the power-of-two row count, $h=H-\log B$ for the lane count in bits. Each high-coordinate comparison layer of bitonic sorting pairs all the rows across buckets. There are $h(h+1)/2$ such layers, each using at least one inter-bucket bit per comparator. If $h\ge H/2$, the first converted half-edges alone require $\Omega(U(\log U)^2)$ private guesses across all jobs, exceeding $O(T_-\log n)$ for $U\ge n$ and $T_-\le U$. If $h<H/2$, the number of initial positions is $O(2^h H)=O(\sqrt U\log U)$, already far too few to hold $\Omega(U)$ full row guesses with $G=O(\log n)$. Omitting all compression pays the whole long trace publicly. This failure is specific to the explicit schedule. Other algorithms deciding $V$ may avoid it.

### 4.5 The NP issue is exact parity

For the actual $V$ of §2, the verifier in §4.3 gives $V\in\oplus\mathrm P$. In reverse, fix any polynomially clocked parity machine on $m$ bits with binary guesses. Put its fixed code in the program area and one self-delimited copy of the input in a single job. Choose a polynomial padded length $n=n(m)$ large enough that the input, every guess tape and any fixed simulation overhead fit the three bounds on job length, guesses and time. Fill the rest canonically. This is a polynomial-time many-one reduction preserving the parity bit. Hence
\[
 V\in\mathrm{NP}\iff\oplus\mathrm P\subseteq\mathrm{NP},\qquad
 V\in\mathrm P^{\mathrm{NP}}\iff\oplus\mathrm P\subseteq\mathrm P^{\mathrm{NP}}.
\]
The same padding works for every fixed positive power cap above. It does not give completeness for the polylogarithmic cap. Two accepting paths already show why replacing parity by existence is invalid.

**Explicit black-box failure.** Give a job oracle access to an arbitrary bit table on $g=\lfloor\sqrt n\rfloor$ address bits. Guess the address and accept iff its entry is one. Consider a deterministic polynomial-time algorithm with even an NP oracle whose verifiers can query this same table. Maintain a partial table. Answer direct queries consistently. For each NP query, if any completion has an accepting path, choose one and freeze only its polynomially many inspected cells. Otherwise answer no, which remains correct under every extension. Polynomially many such queries, including adaptive ones, leave a cell unset. Two completions differing only there have opposite parities and identical transcripts. This is a query obstruction to a relativizing simulation by these resources. It makes no unrelativized separation claim, and it says nothing about access to low-degree extensions. The compressor identities themselves use substantial non-black-box structure.

The remaining gaps are independent. A power lower bound still permits larger polynomials. Even a superpolynomial deterministic circuit lower bound in E or for an unrestricted parity language would need a class transfer to yield the requested separation by this route. A superpolynomial bound for a language in $\mathrm P^{\mathrm{NP}}$ would suffice because $\mathrm P=\mathrm{NP}$ would put that language in P.


## 5. Reproduction and limits of the checks

Run from this directory.

```bash
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B probe_seam18a.py)
```

| Probe | Exhaustive or constructive coverage | Check |
|---|---|---|
| Selectors | 66,901 lists over $\mathbb F_4$ and $\mathbb F_{16}$, including lengths zero and one | Kernel cardinality, all odd coefficients, 10,969 errors without the pin and 28 with literal all-even on odd lengths |
| Streams | Empty jobs, exact fill, rollover, malformed and truncated fields, short accepting paths | Record recovery, chunk budget and unique suffix |
| Weights | 262,144 pairs-of-tables and scalar settings, with shared arc and history choices | Direct sum, claimed exponents and local zero rejection agree modulo two, including collisions |
| Rectangles | All 4,096 input pairs for $\langle2,2,4\rangle$, then all 65,536 fixed left matrices for $\langle4,4,16\rangle$ on all 64 input basis bits | Power a small two-block Strassen example, including the 948 arithmetic gates in this particular unsimplified construction |
| Coupled graphs | 1,048,576 choices of a $2\times2$ matrix and four input/output columns | Cyclic constraints on residual bits, with three accepting traces for true entries and two for false ones |
| Feedback | 32,768 one-bit input and two-product program pairs | Exactly one triangular assignment before the output test, plus a cancelling self-reference |
| Budgets and wide histories | Rational slack checks and 9,604 pairs of widths | The admissible payload and retention inequalities in both layouts, including rounding and zero |

The toy rank decomposition only tests indexing and charging. Equation (1) supplies the asymptotic saving. Finite tests cannot establish the compressor theorem, a time hierarchy, or the asymptotic lower bounds.
