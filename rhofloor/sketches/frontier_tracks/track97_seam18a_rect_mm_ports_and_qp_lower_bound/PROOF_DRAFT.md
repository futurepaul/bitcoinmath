# Proof draft · Track 97

This is a proof of the reductions and accounting in [Seam 18A](../../blueprints/seam_18a_ports_clockgap_and_matrices/SEAM_REPORT.md). The [brief](BRIEF.md) contains the verbatim Lean statements. Use base-two logarithms for lengths and exponents. The analytic estimates also use natural logs, with the factor \(1/\log 2\) displayed in the base change.

A bit network has local tables of arity at most three. Contract paired legs by multiplying entries and summing the common bit. Its volume charges tables and wires including the named legs. The Boolean cost charges all gates of fan-in at most two. MC charges binary products and allows arbitrary affine combinations for free. A family batch means conjunction on disjoint inputs. For a matrix the tensor is the graph of \(I_T\otimes B\), with independent input and output bits for every column. Contraction can pair any two legs, even in a single block.

## 1. Fixed matrices and multiplicative complexity

### The rank input

In the notation of the report §1.1, the specialization of Amanov, van den Berg and Zuiddam, arXiv:2610.30054, Theorem 1.2, has sorted weights \((k,1,1)\). The first branch misses by one. For \(k>0\), `exponent` gives
\[
    (2k+1)^2/(4k)=k+1+1/(4k).
\]
`loss_inf` indexes the positive integers by \(i+1\). Each loss is positive, and `choose_block` uses the Archimedean property to make it smaller than any prescribed ε while leaving a positive slack τ. We use no lower bound for variable-input matrix multiplication.

`Rectangular` is the precise rank hypothesis. Given positive integer \(k\) and real \(\tau>0\), there is one base \(m>1\) and an exact decomposition over \(\mathbb F_2\) of rank \(r\le m^{k+1+1/(4k)+\tau/2}\). This spends part of the exponent slack on the implied constant. `Rank` states the identity on all triples of matrix entries. For entries \(x=(i,j), y=(j',l), z=(i',l')\) the target coefficient is \([j=j'][i=i'][l=l']\). The paper theorem and the conversion from its exponent convention to this particular hypothesis remain upstream.

`rank_floor` proves \(m^{k+1}\le r\). Encode a vector on the output positions as its weighted sum of decoder rows. Decode position \((i,l)\) with the product of encoder rows indexed by \((i,0)\) and \((0,l)\). The coefficient identity makes this a left inverse. Counting binary words gives the bound, which also covers the \(m^2\) left entries for \(k\ge1\).

`tensor_power` expands a product of finite sums over the rank index into one sum over rank tuples. Factoring the three products recovers exactly the three powered maps. Local row, column and contracted-index equalities hold digit by digit, so the identities apply to dimensions \(m^j,m^j,m^{kj}\). Powering the decomposition works for an arbitrary fixed matrix B.

### The charged bill

Put \(j=\lceil\log_m q\rceil\) and \(D=r^j\). `pad_level` proves \(q\le m^j\le mq\). This pads both sides and all \(q^k\) columns by fixed factors. `axis_size` bounds the intermediate array after each axis change by D. Each map has at most \(jD\) fibers to process, allowing dummy slots. Each fixed fiber has at most r rows of support at most r. `xor_rows` pays \(d-1\) XORs on a row of positive support d and one constant when d is zero. The arithmetic and equality-test allowance is
\[
       g\le 3jD r^2+2D.
\]
Here D covers middle products and D covers the terminal comparisons. Hardwiring B can only simplify the middle layer.

For a source with u uses, a binary copy tree has \(u-1\) splitters when u is positive. `tree_account` joins the two nonempty child trees. With zero uses charge a unary table. The sum of uses for the gate arguments is at most \(2g\). The source count is at most \(g+3D\) including the constant and boundary arrays. The separate \(4D\) reserve pays for fixed left entries, zero padding and terminal pins. Duplicating the reserve for ignored bits is a safe overestimate.

`Wired` specifies the implementation interface to the price function v. For a group of padded blocks one supplies the row supports, number of gates and sources, and use counts with the local bounds just given. The graph price is bounded by the number of blocks times the table-and-wire bill of such a block. This hypothesis carries the semantic connection to a network minimization model. It contains no asymptotic price estimate. `copy_count` and `bill_bound` prove that the total tables are covered by \(g+2g+4D+(g+3D)\). The wire allowance is three times the tables plus \(2D\) named legs. `charged` bounds the resulting `ledger` by
\[
       (48r^2+62)(j+1)r^j.
\]
This is \(O_{m,r}(jr^j)\) for \(j\ge1\). In `pay_level`, \(r^j\le (mq)^{k+1+1/(4k)+\tau/2}\). The remaining \(\tau/2\) absorbs the fixed factor and \(j+1=O(\log q)\).

**P3 correction.** The probe's 948 is the number of arithmetic gates in a particular unspecialized two-axis example. The three one-fiber XOR costs are 10, 10, 16. The axis counts are 18, 22, 22. Thus \(196+18\cdot10+22\cdot10+22\cdot16=948\). This subtotal omits the charged copy-tree and pin graph. The independent verifier checks the rank-seven coefficient identity and recomputes the subtotal. It separately builds a complete 4-by-4 zero-padded graph for each binary 3-by-3 matrix. A fourth input is pinned to zero, sixteen left entries are pinned, and four input trees each have three binary splitters and four leaves. The rows use 16 product gates and 12 XOR gates in total. Three equalities test the named outputs and one unary table consumes the spare row. Every wire is produced and consumed exactly once, every table has arity at most three, and evaluation is in topological order. The 61 tables, 69 internal wires and six named legs cost 136. Bit-parallel evaluation covers every \(x,y\) and compares the accepted assignments to ordinary binary matrix multiplication. This small dense example tests the physical accounting independently of the rectangular exponent.

### Uniform batches and graph substitution

For **every** \(T\ge q^k\), \(\lceil T/q^k\rceil\le2T/q^k\). Fill the last group with zero columns and pin their outputs. `blocking` multiplies the exact power bound by this ceiling. `graph_price` chooses \(k,\tau\) before q and B, proving \(v_T(B)\le 2Tq^{1+\epsilon}\) eventually. `unit_price` instead starts with half the requested ε to absorb 2. It also proves \(q^k\le2^{q^\xi}\) eventually for every fixed \(\xi>0\). There is no assertion of uniform constants for growing k.

Fix x and expose the product bits. `Operand` allows the operands at i to read only entries \(j<i\). `triangular` uses well-founded recursion on i for existence, and compares two assignments by induction on i for uniqueness. `close_history` sums the output test over consistent assignments. A rejecting history contributes zero. In `self_loop` allowing a bit to equal its own product with one produces two extensions and cancels. `substitution` first sums a network's hidden variables conditional on the entire boundary and then multiplies by the arbitrary context. This also allows constraints identifying legs of different columns. Equality only on independently sampled outputs would be insufficient.

`HistoryBridge` supplies the attachment bound for an MC circuit computing all u answers jointly. It takes \(q\ge4\max(un,\mathrm{MC})\) and supplies one B with \(v_t(B)+Ctq\) covering the volume of \(ut\) answers for every t. The other input to `mc_power` is `VolumeGap` with fixed positive \(\delta,\sigma\) chosen before the batch polynomial.

Under ports, the November 2026 [exact-batches theorem, model.tex lines 73–79](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/model.tex#L73-L79) concerns the signed processor \(U_n^*\). Reducing it modulo two gives the MC argument for that processor. For the capped processor \(V_n\), `VolumeGap` requires the additional clock argument in [Seam 18A §2](../../blueprints/seam_18a_ports_clockgap_and_matrices/SEAM_REPORT.md#2-audit-of-the-two-clocks). The simulation must fit each private job into \(n^{20}\) steps and \(\lfloor\sqrt n\rfloor\) guesses while preserving the exact contraction and the advice diagonal. The guess cap permits separate deterministic enumeration in \(2^{O(\sqrt n)}\) time. The original batch theorem alone gives no such clock for \(V_n\).

Fix \(A\ge0\), \(0<\lambda<\delta\), put \(D_0=A+1+\lambda\), then take \(\epsilon=(\delta-\lambda)/(2D_0)\). A cheap circuit at u would allow \(q=\lceil4un^{1+\lambda}\rceil\). We have \(n\le q\le5un^{1+\lambda}\le5n^{D_0}\). Choose k from `graph_price` and put \(t=q^k\), replicating the whole history. Now \(ut\le5^k n^{A+D_0k}\le 2^{n^\sigma}\) eventually by `poly_batch`. This direct polynomial estimate avoids any choice of k depending on n. The upper bound becomes
\[
   (2+C)5^{1+\epsilon}ut\, n^{1+\lambda+D_0\epsilon} < ut\,n^{1+\delta}
\]
eventually. The contradiction is simultaneous for all u at that length. `single_mc` takes \(A=0,u=1\).

## 2. Processor and parity

A job with a halting prefix and r unused guesses has exactly one zero extension in the \(2^r\) possible tails. `forced_suffix` proves the weighted sum over these extensions equals the original sum for every prefix set and residual capacity. It assumes that the interpreter recognizes genuine prefixes. `pin_filler` proves preservation for pinned spare slots and annihilation for a loose paired bit in characteristic two.

Encode a record with start bit, length of width L, then data. Let \(H=1+L+G<J/2\). Before issuing a record, roll over if fewer than H positions remain. Accept exact end or an all-zero suffix. Reject truncated fields, excessive lengths and a nonzero suffix after an end marker. This gives a record even for the empty job. `chunk_fill` uses the occupied lengths of c nonfinal chunks. Each occupies more than half the chunk, so \((c+1)J\le J+2((1+L)m+p)\) with m jobs and p payload bits. The parser and canonical trace encoding are part of the operational model.

For a fixed public history and all shared arc bits, independent private sums distribute by `contraction`. `weight_claims` expands the product of scalar polynomials with multiplicities cast to \(\mathbb F_2\). A zero scalar to exponent zero contributes one. With binary scalars a nonzero selected exponent on a zero scalar kills that term locally. One must condition before distributing. Two checks requiring opposite values of one public bit each have a nonzero marginal but have zero joint contraction. `diagonal` rules out the two equalities \(Z=1+\#E,\ \#E=Z\). Producing these equalities from simulation and advice is the clock theorem's job.

For every permitted history, including failed selector tests, the local bound counts \(C^{2l}(D+1)\) hidden bits plus \(C^lB w_0^{O(1)}\) trace bits. The word exponents cover the fixed polynomial factors. With \(c=\log_2 C\), \(cz<a/4\), the enlarged record exponent before word loss is below \(3a/2\). Squaring and scanning \(C^l\) times gives \(2a+5cz<13a/4\). `private_growth` converts strict inequalities into limits. `public_saving` proves that
\[
 (n^{-a+cz}+n^{-z}+n^{-(1+b)}) n^{p_D\rho}/n^{-2b}\longrightarrow0
\]
from the minimum constraint. The three terms charge the descriptor scans, surviving width and initialization. They cover rejected paths too.

Deterministic evaluation enumerates each job separately. Products of parities require no public search. `enumeration_time` absorbs the polynomial overhead into \(2^{2\sqrt n}\). `parity_paths` counts one tuple of successful paths by a product of sums. `joint_verifier` bounds the sequential verifier by \(n^{21}+n^{100}\). `processor_member` combines the parity semantics of the processor and of a clocked path counter. These are the membership calculations for \(\mathrm{DTIME}(2^{O(\sqrt n)})\cap\oplus\mathrm P\). Syntax checks, malformed input behavior and a code for the verifier are represented through the supplied operational equations.

## 3. Selectors, moments and descent

`odd_coeff` uses the formal derivative coefficient at \(i-1\), equal to i times coefficient i. For \(A=\prod_x(1+xT)^{m_x}\), `derivative_counts` proves that \(A'=0\) iff each **nonzero** x has even multiplicity. For necessity, remove one factor class, cancel the power \(m_x-1\) in the polynomial domain and evaluate at \(-x^{-1}\). Every other factor is nonzero there. For sufficiency each powered factor has derivative zero, including the unit at zero. All odd indices are considered, including the leading index when the length is odd.

Represent the d distinct values by an injection x and the s positions by an onto tag map. `masked_row` shows that the row for a nonzero value counts precisely the selected positions of that value. `parity_pin` sums all rows to recover the selector parity. Injectivity leaves at most one zero row to infer. `zero_repair` gives the masked histogram identity with an added zero of weight s modulo two. Thus even length permits the literal all-even test. At odd length one can append a zero or use just the derivative and the selector pin. Without the pin an injective list containing zero has a free bit. At odd length the unchanged literal test fails already on the singleton zero.

`bucket_onto` selects one representative per value. Rank-nullity in `kernel_size` and `selector_size` gives dimension \(s-d\) and cardinality \(2^{s-d}\). `selector_sum` proves that the actual finite indicator sum with the parity pin equals \([s=d]\) modulo two. This handles the empty list. For a batch, mask once, distribute the selector bits, test parity and pin acceptance. Distribution of the selector sums uses the factored exterior predicate after evaluation, with no assumption that the original circuit's internal gates decompose by copy.

`even_power_sums` and `fill_moments` recover positive even moments by repeated squaring. The zeroth moment is zero for even s. `vandermonde_moments` uses the transpose determinant to force all multiplicities even. In the variable-coefficient formulation, `eval_onto` uses the first d coefficients and zero-extends. `eval_parity` counts the kernel of this evaluation map, giving \(|K|^{s-d}\) solutions of odd cardinality exactly for \(d=s\). This sum needs free coefficient legs.

`fourier_invert` expands the two transforms and uses the stated orthogonality of their columns. In `profile` a nonzero canonical phase in every bucket forces every address to occur. Equal finite source and target cardinalities imply a permutation. Separation by the full set of phase reads then identifies the payloads. The character implementation and the tagged-test input to the descent are outside these algebraic reductions.

For \(Q=2^h,\ M=4Q(h+1)\), choose \(j_0=Q^{\lceil A\rceil+2}\) for each fixed \(A\ge0\). `batch_range` absorbs \((8h)^A\) into Q to give \(tQ\le j_0\) for all \(t\le M^A\) eventually. Each complete group bills the tagged calls to incidences. One final incomplete group may require padding with true tests. When there are no calls its cost is zero. For \(d\ge1,\ j\ge j_0,\ \ell\ge h^{b_1}\), `last_group` gives
\[
   \frac{tQ h^{1+\eta}}{dj\ell}\le h^{3+\eta-b_1}=o(1).
\]
The proof even has two spare powers of h. `descent_window` absorbs \(j\le Q^{\lceil A\rceil+4}\) into \(2^{\ell^\xi}\) for \(b_1\xi>1\). The upstream descent must keep the instance within this window and furnish \(x'\le h^{-a_0/2}x+h^{2\eta}\). `descend` bounds the iterates by \(h^{A_0-La_0/2}+2h^{2\eta}\) once the factor is at most 1/2. `fixed_rounds` chooses L before h and obtains \(x_L<\ell^\delta\) for \(2\eta<b_1\delta\). No growing polynomial exponent is allowed.

## 4. Rescaled charged lower bound

Let \(H=\lceil\log_2 n\rceil,\ N=H^K\). The width of an actual processor input remains n. All five word exponents are fixed before choosing parameters. The full `Schedule` requires
\[
\begin{aligned}
 0&<\sigma<\rho,\quad 0<\delta,\quad
 K\sigma>1,\quad K\rho>1,\quad K\delta>1/2,\\
 p_W\rho&< b,\qquad \delta+p_E\rho<b,\\
 2b+p_D\rho&<\min(a-cz,z,1+b),\\
 a+2cz+p_G\rho&<1/4,\qquad 2a+5cz+p_T\rho<2 .
\end{aligned}
\]
It also demands \(K\ge1\), positive a and z, \(c\ge1\), and nonnegative losses. `schedule_exists` takes \(a=1/20,\ z=1/(160c),\ b=z/8,\ \delta=z/32\). Set \(M=1+p_W+p_E+p_D+p_G+p_T,\ \rho=z/(64M),\ \sigma=\rho/2\). Every word loss is at most \(z/64\). `choose_scale` chooses K above \(1/\sigma\) and \(1/(2\delta)\) before choosing the batch power. This proves feasibility for any fixed values of the stated constants.

**P2 correction.** The stricter private estimate requires \(0<\sigma<\rho\) in the schedule and \(a+2cz+p_G\rho<1/4\). `record_slack` proves the record ratio tends to zero. `both_caps` independently uses \(a+2cz+p_G\rho<1/2\), absorbs any constant and applies the floor rule to both natural counts. For example, exponent \(3/8\) fits both caps and misses the quarter-power target. The two estimates are deliberately distinct.

`bits_top` and `scale_top` let the estimates at a real variable tending to infinity be applied along the sequence N. `absorb_batches` shows \(n^A\le 2^{N^\sigma}\) eventually because \(A H\le H^{K\sigma}\). `word_budget` takes \(R=t2^{\lceil N^\rho\rceil}\) and proves
\[
 N^\rho\le\log_2 R\le3N^\rho,\qquad
 20N^\rho\le\lceil20\log_2(nR)\rceil\le81N^\rho .
\]
Here \(\log_2 n\le N^\rho\) eventually and \(t\le2^{N^\sigma}\). The upper bound uses the strict ordering of the two scales. `storage` cancels t exactly in \(tnN^\delta/R\), uses \(N\le n\) eventually and absorbs \(n^{2+\delta}\) into \(2^{N^\rho}\). Thus the description occupies o(R) words for every positive batch sequence. `eval_ratio` bounds \(N^{\delta-b}w_0^{p_E}\) by a constant times the power ratio with exponents \(\delta+p_E\rho,b\). It tends to zero. The same comparison with zero δ gives the wiring allowance.

The machine proof must supply the modified November 2026 clock implication, including the rescaled trace, the chunk packing at width n and the exact advice diagonal. Its output `ModifiedClock` is strict volume greater than \(tnN^\delta\) through \(2^{N^\sigma}\). No unchanged invocation of the original clock theorem is presumed. The actual deterministic clock is supplied as \(n^p2^{\sqrt N}\). `qp_clock` bounds it by \(2^{H^{K+1}}\) eventually, which is quasipolynomial for fixed K.

`phase_shift` proves the sum for the composition of two Fourier graphs with a diagonal phase, using injectivity and translation equivariance. The unique intermediate registers are \(Lx\) and its phase image. The result is the exact shift predicate. The no-ports input `Destinations` is the November 2026 uniform-destinations volume bound for that permutation construction, including its uniform distribution of destinations within each plane. The Fourier side length in that construction is the largest \(9^h\) fitting \(4\cdot9^h\le n\). The padding proof only needs \(n\le36\cdot9^h\). `pad_fourier` uses \(n\le(9^h)^2\) eventually and loses at most a factor of 72.

Let S denote the charged size of the product of the joined family. The compiler inequality bounds both the pinned processor volume and the phase-connected double graph volume by \(C(S+tn)\) for one constant. It includes per-copy mode and spare pins, the second graph and phase wiring. The formulation uses the total length as the index of both cost functions. Any one-bit shift or constant-ratio change in the body lengths must already be included in these branch hypotheses and constants.

In the ports case \(N^\delta=H^{K\delta}\ge\sqrt{\log_2 n}\) eventually. In the other case use the padded destination lower bound. In either case `mode_overhead` absorbs \(Ctn\) uniformly once the square root exceeds \(2C/c\), leaving the constant \(c/(2C)\). `charged_split` proves `ChargedOmega`, and `qp_dichotomy` applies it to `batchFunction`, the Boolean decision of \(\forall i,\ F_n(x_i)\). One positive lower-bound constant works for all polynomial exponents. For each A there is a length threshold, then the conclusion holds at every length and each \(1\le t\le n^A\).

The case split requires no proof of ports or its negation. Neither `Rectangular` nor any claim about \(\omega\ge9/4\) enters the proof. In particular the Fourier branch allows a linear-MC implementation by affine equality tests and a final conjunction. This branch cannot furnish the MC conclusion of §1.

## 5. The balanced history and limits of transfer

For demands \(x,y\ge0\) of masses \(1/3,1\), `demand_cs` follows from \((3x-y)^2\ge0\). Put \(\mu=\sqrt{31/32}\). In each four-edge group of positive masses \(q_i\) totaling \(4/3\), use
\[
 v_i=\left\lfloor\mu(x+y)q_i/(4/3)\right\rfloor .
\]
Summing \(v_i+1\) pays for rounding. Squaring the nonnegative upper bounds, dividing by the masses and summing gives \(\sum v_i^2/q_i\le(31/32)(3x^2+y^2)\). `both_layouts` proves total charge at most \(31/16\) times the demand norm squared, with at least \(\mu(x+y)-4\) payload in the smaller group. For zero demand the payload is zero. The history needs the source admission rule retaining terms inside the rounded ball even if no selector later contributes. It makes no claim about cancellation of that history.

`packing_factor` proves \(2^{2d+1}d\ge2^{11}\) at degree \(d\ge4\). At each shrink let \(P_{i+1}\le P_i/2048\) and \(W_{i+1}\ge\mu W_i-DP_i\) with \(D\ge0\). Refresh steps can be absorbed provided they preserve position count and never decrease total width. Rounding after division by \(\mu^L\) accumulates with ratio at most \(1/(2048\mu)\). `geometric_loss` bounds the series by an inductive invariant,
\[
     W_L-4DP_L\ge\mu^L(W_0-4DP_0),\qquad 2048^L P_L\le P_0.
\]
This avoids a division by a potentially small initial difference.

Normalize constants so \(P_0\le T\) from descriptor scans, \(W_L\le T\) from final public guesses, \(U\le W_0\) from a comparison layer and \(U\le GP_L\) from full hidden assignments. `hostile_ceiling` proves
\[
 U/T\le (1+4D)\min(2^{\beta L},G2^{-11L})\le(1+4D)G^{\beta/(11+\beta)}.
\]
Here `beta_factor` proves \(2^\beta=\mu^{-1}\). `minimax` compares \((11+\beta)L\) with \(\log_2G\) and chooses the smaller term. L can be zero. `certified_beta` uses three terms of the logarithm series at \(1/63\) for \(\log(32/31)\), with an explicit remainder and Mathlib's rational bounds for \(\log 2\). The results are
\[
 0.02290184<\beta<0.02290185,\quad 0.0020776<e<0.0020777,\quad
 0.0010388<e/2<0.00103885 .
\]
`sqrt_ceiling` proves \((\sqrt n)^e=n^{e/2}\). The floor in the cap only decreases this estimate. `budget_window` instead describes an upper estimate on what the sufficient inequalities certify. `flat_capacity` applies when the implementation retains all old private variables. Neither argument reverses an upper bound to infer a universal algorithmic impossibility.

## 6. Padding and the adaptive oracle

`volume_upper` uses a polynomial unrolling bound on gates plus pins. Each gate can require two more copies and the arity bound multiplies tables by at most four including internal wires. Absorb the constant into one extra power of n for all batches. The model hypothesis for the disjoint union must already pay the named legs and all verification inputs. The theorem bounds trivalent volume, where hidden guesses can be summed. Eliminating the sum to obtain a deterministic circuit is a separate problem.

For a parity code on m bits let \((m+2)^p\) dominate time, guesses, input and header requirements, including any interpreter overhead. For a fixed \(\gamma>0\), `power_padding` takes an integer K above p and \(p/\gamma\), and \(n=(m+2)^K\). Then the requirements fit n, \(n^{20}\) and \(\lfloor n^\gamma\rfloor\) even for small m. `parity_complete` reuses the same code and the printer with this fixed K. Its `fast` premise charges the entire reduction, including the padding. `simulate` is the one-job semantic contract. `ParityClass` is relative to the specified path-count enumeration and work bound. For the standard clocked parity-machine interpretation, membership and this reduction yield \(\oplus\mathrm P\)-completeness. Work must include the resources just listed. This argument does not apply to a polylogarithmic guess cap.

For a finite oracle table let each positive query have a certificate fixing at most k cells. A direct bit uses one cell. An NP verifier path supplies just the inspected cells, since fixing these preserves that path. In `stable_step` answer yes if some current completion answers yes, and freeze its certificate. Otherwise all current completions answer no. `stable_transcript` proves by induction that n adaptive answers are fixed by at most nk cells, even when the next query depends on the entire transcript. If \(nk<|I|\), `oracle_obstruction` flips an unqueried coordinate, keeping the transcript and reversing the table sum in characteristic two. Polynomially many polynomial-length paths leave space on \(2^{\lfloor\sqrt n\rfloor}\) addresses by the polynomial absorption estimate. This is a restriction on such black-box access only.

## 7. Reproduction and trust

The standalone audit checks the direct conjunction against all public source theorems. It walks both definitions and opaque bodies, imports private dependencies at trust level zero, and also checks the code of the audit itself. During elaboration both ordinary and fully explicit rendering are available. The fresh runtime import checks the pinned ordinary text and kernel expression without relying on elaborator notation extensions. Both invocations execute the elaborator guard. The independent Python program reads exact input bytes, performs lexical and control-flow regression tests, and computes small examples without calling Lean or loading the probe. The scanner controls cover the stated language constructs. They are finite tests of a source analysis, with the kernel inventory and exact file seals providing independent checks.

See [the recorded commands and outputs](TRACK97_LEAN_STATUS.md) for the resource limits and all verification results.
