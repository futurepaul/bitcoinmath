# What to formalize after Round 60

**Start with a reusable rational bound, then take 55X as the first research theorem.** The bound is already running in Lean on two genuinely different problems. In 55X a failed induction would identify exactly which variables retain top degree or which coefficients cease to factor. Those are useful outcomes even before a complete proof.

This is a prioritization audit of [HISTORY §8](../../../../HISTORY.md#L963), the [review ledger](../round51_a_frontier_memory_query/referee_ledger.tsv) and the corresponding manuscripts. The inventory is **40 research reports and five Meta 57 tool audits**, covering 45 entries. There were no five lane papers in Round 57. The 40 history rows record zero P0/P1 and 69 P2 plus 116 P3 findings. Those are historical review counts. This pass identifies proof dependencies and checks a few finite claims independently. It does not repeat 40 full peer reviews.

The [six live modules](README.md#reproduction-record) check two LPs, two finite identities and two closed proofs. None establishes an asymptotic separation. The estimates below are hand-written Lean lines, excluding generated tables, with a range for the named first milestone and a separate estimate for the larger result where applicable. Import names are starting points in the pinned Mathlib tree. Ranking weighs reuse, how precisely the hypotheses can be stated and how likely the first milestone is to settle a disputed step.

| Rank | Target | First deliverable | Estimated LOC |
|---:|---|---|---:|
| 1 | Shared F/N/S | Sparse rational weak duality, strict slack and scalar extension | 180–350 |
| 2 | X | Signed paired measures, their marginals and simultaneous degree drop | 600–1,100 |
| 3 | N | Stored scalar merge with exact coefficient provenance and arrangement count | 900–1,700 |
| 4 | F | Common-law certificate covering every bin, including one-sided limits | 700–1,300 |
| 5 | W | Sparse Fourier matrix projection bound and depth-preserving twist | 800–1,500 |
| 6 | S | Three-layer defect transport, score folding and one-star locality | 1,100–2,100 |

## 1. Shared lemma for exact nonnegative combinations

**Statement.** For any finite row and column sets, $A,b,c,B$ rational, and a sparse list of distinct row indices with positive rational weights, let $y$ extend the list by zero. If $A^T y\ge c$ and $b^T y\mathrel{\triangleleft} B$, where $\triangleleft$ is either $<$ or $\le$, then for every $x\ge0$ with $Ax\le b$, $c^T x\mathrel{\triangleleft} B$. Prove the same conclusion for real $x$ after mapping all rational data into $\mathbb R$. For unrestricted coordinates require equality of their dual columns or prove the positive-minus-negative reduction. The case $c=B=0$ with strict comparison yields a contradiction. An assumption $b^T y\le0$ alone cannot do this.

**Why first.** [60N (2)](../../blueprints/seam_60n_lp_branch_cost_and_collision_closure_rcp/SEAM_REPORT.md#L22) is exact cancellation with a negative constant. [60F (15)](../../blueprints/seam_60f_past_two_threshold_06212_and_dense_parity_b2/SEAM_REPORT.md#L370) has nonzero column surpluses. The same summation rule applies to finite nonnegative combinations of the 55S budget inequalities. The existing emitter proves the dense rational theorem, including both comparisons. Its two real instances exercise both kinds of column condition.

**Split.** Python generates sorted pairs. Lean should validate sparse decoding, prove that a sparse fold equals the dense sum, interchange two finite sums, and transport inequalities through the rational embedding. Keep the statement indexed by the original rows so no search-produced linear combination is silently promoted to a hypothesis. Start with `Mathlib.Algebra.Order.BigOperators.Group.Finset`, `Mathlib.Algebra.BigOperators.Ring.Finset`, `Mathlib.Algebra.Order.Field.Rat` and `Mathlib.Data.Real.Basic`.

**Round 62 question.** Which inequalities actually need strict slack, and which variables are free? Return a zero surplus column and its original row labels. Before tightening a price, check whether a feasible perturbation changes that column or only changes an already slack constraint. In N the same exercise forces the distinction between a scalar identity and its expansion in the stored rows.

## 2. X · All-prime paired punctures

**Statement.** In [55X, Loops 1–3](../../blueprints/seam_55x_witness_hidden_3cnf_deg4_phase_and_ac0p_isolation/SEAM_REPORT.md#L12), fix a prime $p$ and $d\ge0$, put $b=d+1$, and let $\mu$ be uniform on $\{0,1\}^b\setminus\{0\}$. There is a finite $C(p,d)$ such that for **all** $N$ and all $\mathbb F_p$ polynomials $P$ of total degree at most $d$ on the $Nb$ bits, with $F=\exp(2\pi i P/p)$,

$$
\sum_{i=1}^N \left|\mathbb E_{\mu^{\otimes N}}F(x_{i\gets0})-
                          \mathbb E_{\mu^{\otimes N}}F(x)\right|\le C(p,d).
$$

Start with (3) as equality of finite signed measures. Prove that $G$ has marginals $(\nu_b,0)$ and $E$ has zero marginals. After substituting the same live variables into both copies and constants everywhere else, the degree of $P(x)-P(y)$ drops by one for $d>0$. This step requires that **every** unmarked site also be paired or frozen.

**Split.** The `55x` example proves the scaled 32-by-32 identity. Python also checks marginals. Lean should generalize to all $b$, formalize the ordinary centered contrast by scalar Fourier expansion, then prove the grouped bound (2) by induction on $(d,k)$ with factorized complex weights of modulus at most one on disjoint groups. Freeze one index for the $k-1$ step. For the disjoint-box product use $(d-1,2k)$ and Bessel on centered products in (4). Work at finite $N$ before taking a uniform bound. Estimated full proof 3,500–7,000 LOC. Start with `Mathlib.Algebra.MvPolynomial.Degrees`, `Mathlib.Data.ZMod.Basic`, `Mathlib.Analysis.Complex.Exponential`, `Mathlib.Analysis.InnerProductSpace.Orthonormal` and `Mathlib.Data.Fintype.BigOperators`.

**Round 62 question.** Track the two exponents in $M^2\lesssim1+M^{3/2}$ and the constant charged per erroneous group. A proof that takes absolute values before contracting the unsummed indices loses factorization. Extract a recurrence for $C(p,d,k)$ to test the growing-degree regime of 56X. Keep the degree-$b$ counterexample $\sum_i\prod_a(1-x_{ia})$, whose loss is $N|1-e_p(1)|$. The privacy construction, including the referee's transpose correction, is a separate theorem.

## 3. N · Stored stabbing planes and the rank of queried tests

**Statement.** On the current finite domain let a normalized pivot have slacks $t,-1-t$ and child forms $e_0=F_0+t$, $e_1=F_1-1-t$. The inherited parent $E=F_0+F_1=1+e_0+e_1$ covers its nonnegative slice by the two child slices exactly when there is no point with $e_0,e_1<0$ and $e_0+e_1\ge-1$. This includes the equality boundary. Prove that the fractional-part or sign test [60N (7)](../../blueprints/seam_60n_lp_branch_cost_and_collision_closure_rcp/SEAM_REPORT.md#L90) suffices for integral splits. Treat constant answers, dropped terms and zero coefficients separately. In a deterministic tree querying $M$ distinct tests of affine rank $d$ modulo constants on the **whole** finite domain, the number of nonempty leaves is at most $\sum_{j\le\min(d,M)}\binom Mj$ by a common finite tie perturbation and hyperplane induction.

Then instantiate the pointer–color crossing of [58N](../../blueprints/seam_58n_global_closure_past_branch_count_and_width3_replay_rcp/SEAM_REPORT.md#L16) with the parameters and fixed-map pool estimate of [60N (5)–(8)](../../blueprints/seam_60n_lp_branch_cost_and_collision_closure_rcp/SEAM_REPORT.md#L70). For column rank $e$, $B=\lceil8(e+1)A\rceil$, $r=2^{30}qH(A+B)<m$ and successful scalar-slot budget $S$, target $2NS\ge(m/r)^k$. State the spread estimate separately until proved. The full lift may take 4,000–8,000 LOC beyond the local result.

**Split.** Use 50N for the two-path baseline and 59N for cancellation semantics. Python supplies `60n-leaf` as an exact dual and `52n`/`60n` as finite controls for the distinct semantic replay problem. Lean needs a typed store with origins, positive rescaling, and an invariant that the actual coefficient vector is inherited. It must also justify projected masks against raw private inputs before using the stall certificates in a general proof-system theorem. Start with `Mathlib.LinearAlgebra.AffineSpace.AffineMap`, `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.Data.Nat.Choose.Sum` and `Mathlib.Data.Finset.Powerset`.

**Round 62 question.** On the $12n-1$ vertex example the inherited procedure costs $2^n$ leaves, a proactive test gives two cases, and the [referee](../round51_a_frontier_memory_query/referee_ledger.tsv#L38) reports four leaves with internal re-expression. Width is at most four, attained from $n=3$. Give those policies distinct types. Which changes of coefficients preserve the covering invariant **and** reduce the rank of the union of queried forms across recomputations? A common fractional residue does not control this rank. Keep the ten-sign existence result separate from the open minimum in $[7,10]$.

## 4. F · A common law for universal composition

**Statement.** First prove that the integer recurrence [60F (14)](../../blueprints/seam_60f_past_two_threshold_06212_and_dense_parity_b2/SEAM_REPORT.md#L370) defines two probability laws with $0\le x\le y\le\gamma$ on their product. With $v=3111/5000$, $\gamma=24440/100000$, $\epsilon=2/100000$, $o=10^5$ and $B_*=10^7$, prove for every real $0\le d\le\gamma$ that the vector of averaged prices (13), scaled by $2oB_*$, is componentwise at most
$(-6561731000,-76201400,-752161731000,-744)$.
Show the maxima as one-sided suprema when necessary. The full target is that with probability $1-o(1)$ over **one** uniform $k$-bit-input Boolean table $g$, simultaneously for every $m\ge1$, every deterministic $U_m\diamond\mathrm{KW}_g$ protocol with $T$ raw disagreement leaves satisfies $\log_2 T\ge m+(3111/5000)k-O(\sqrt k)$.

**Split.** Python constructs the supports and first moments. The current `60f-prices` LP proves a bound on arbitrary mixtures of the four supplied maxima. Next bind the actual atoms and recompute the step indicators in Lean. Prove slope $-2+2\Pr(y<d)\le0$ between breakpoints, visit all 467 ties and right limits and omit the right limit at the cap. The full theorem additionally needs the 55F span-program degree estimate, 56F both-sign cancellation, 58F trimming, 59F derivative charging, 60F separate empirical samples and the Taylor remainder. Budget 10,000–20,000+ LOC for that chain. Start with `Mathlib.Data.Fintype.BigOperators`, `Mathlib.Algebra.Order.BigOperators.Group.Finset`, `Mathlib.Probability.ProbabilityMassFunction.Constructions` and `Mathlib.Analysis.SpecialFunctions.Log.Basic`.

**Round 62 question.** The split price's slack is only $744/(2oB_*)$. Identify which side of each jump pays it. Quantify the law outside the bin choice, and the choice of a low basis before summing retained tuples. Moving a supremum or using a different law for each price would falsely improve the bound. Restore the old capacity as a failing control. [59F's converse](../../blueprints/seam_59f_universal_comp_past_0616k_and_b2_formulas/SEAM_REPORT.md#L368) limits its own price system. A third repricing needs an independently proved factor inequality before rerunning an optimizer.

## 5. W · Depth-two rank on every balanced split

**Statement.** For real matrices $A=D+R$ with $\|D\|_F\le\delta$, at most $s$ nonzeros per row and column of $R$ and $\max |R_{ij}|\le\tau$, every rank-$r$ orthogonal projection satisfies
$\|PA\|_F\le\delta+\sqrt r\,s\tau$.
Prove this via the row and column sum bound on operator norm and Bessel on the range. In [58W, Loop 5](../../blueprints/seam_58w_walsh_peeled_correlated_ltf_and_depth2_l2_rank_tc0/SEAM_REPORT.md#L168), normalize Frobenius norm by the square root of the number of entries before converting to RMS error. For each fixed $0<\eta\le1/2$ and $0<\epsilon<1$, the constructed sign requires rank $2^{\Omega_{\eta,\epsilon}(\log^2 n/\log\log n)}$ for squared error at most $1-\epsilon$ on **every** split with sides of size at least $\eta n$. The construction uses fewer than $n^2$ signed, full-support, unit-magnitude comparisons and one top comparison for sufficiently large $n$.

**Split.** Formalize the even-mask twist (11) and its rank-four cost first. Validate small lifted character outer products with `finite_identity` over an appropriate supported prime only as discrete regression data. The real spectral estimate belongs in Lean. A future signed integer Walsh-table certificate would be useful here. Prove the majority tie-slice formula (9), qualifying level mass, bias bound, simultaneous bounded row and column loads and final projection estimate before stating the lower bound. Estimate 4,000–8,000 LOC for the full result. Start with `Mathlib.Analysis.InnerProductSpace.Projection.Basic`, `Mathlib.Analysis.InnerProductSpace.PiL2`, `Mathlib.LinearAlgebra.Matrix.Rank` and `Mathlib.Data.Nat.Choose.Sum`.

**Round 62 question.** Track maximum row and column loads versus actual operator norm. Can additional cancellation help when the pointwise load bound fails? Check score equality before thresholding to catch a wrong homogeneous jump normalization. [60W (1)](../../blueprints/seam_60w_arbitrary_cutoffs_and_depth2_l2_rank_tc0/SEAM_REPORT.md#L5) assumes common large blocks, coherence and a cutoff bound. Its positive approximation theorem has different hypotheses. The explicit 58W example has a matching quasipolynomial upper bound and cannot alone decide the unrestricted rank question.

## 6. S · Three-layer flow transport and freezing

**Statement.** On $G=H\square K_3$ in the 47S family, take $\alpha\in\mathbb F_5^3$ of sum one and edge shifts $d_{ei}$ of sum zero over $i$. Given any base flow $x$, set horizontal labels $y_{ei}=\alpha_i x_e+d_{ei}$. Prove that vertical labels independent of $x$ exist with
$\partial_G y(v,i)-\beta(v,i)=\alpha_i(\partial_H x(v)-\beta_H(v))$, where $\beta_H(v)=\sum_i\beta(v,i)$.
Then prove that after fixing the purchased **inner score** basis at primes 2 and 3, residual marks on a star make the corresponding residue test local and preserve literal append increments with multiplicities.

For depth three use [60S (2)–(4)](../../blueprints/seam_60s_third_dense_layer_frege_and_nonunit_res_mod6/SEAM_REPORT.md#L26). Put $L=\lceil\ln(2n)\rceil$, $T=n^2/((n+M)L^2)$, with $M$ distinct residual co-marked pairs and $r$ summed purchased dimension. Under $r\le c_3T/L$, the target is $\min(P,G_{\rm gate})=\Omega((T/L^2)^{3/2})$ for the specified closed Frege rules. For $M=O(n)$ this is $\Omega((n/L^4)^{3/2})$. It still has a rank premise.

**Split.** Use 52S for subtotal freezing and [58S](../../blueprints/seam_58s_unrestricted_pure_frege_lines_and_companion_multiplicity_res_mod6/SEAM_REPORT.md#L33) through 59S for the disjoint-path and star conditions. The `60s` certificate tests the separate affine-side distinction between rank and support. Lean needs transport, triangle elimination, signed local readings, the routing probability bound and scan budgets. Keep expansion and local extension as explicit hypotheses until discharged. Estimate 8,000–16,000+ LOC including the game argument. Start with `Mathlib.Combinatorics.SimpleGraph.Basic`, `Mathlib.Combinatorics.SimpleGraph.Walk.Basic`, `Mathlib.Data.ZMod.Basic`, `Mathlib.LinearAlgebra.Dimension.Finrank` and `Mathlib.Probability.Martingale.Basic`.

**Round 62 question.** Can several long routes share an inner-space payment while preserving each incremental score? A low rank of outer truth values cannot pay for inner residue updates. Require the same representatives for repeated gates, record the two prime supports separately, and test against the linear-size obstruction in 60S Loop 2. Dropping the short-routing assumption requires a new argument. Keep $h\ge3$ explicit in any all-depth extension since the recurrence reads $J_{h-3}$.

## Inventory and disposition

Each cell below identifies a result to reuse or a reason to defer it. Parenthesized counts are P2/P3 from the recorded verdict. Related results grouped in one row still have independent hypotheses. The historical record is [§§8.1–8.5](../../../../HISTORY.md#L967) and [§§8.7–8.10](../../../../HISTORY.md#L1031).

| Seam | Reuse | Boundary for formalization |
|---|---|---|
| 52F (2/5) | Raw-leaf accounting in the exponential range | Keep the old outer-length restriction until 53F. |
| 53F (1/2) | Erasure and the simultaneous half-gain | Reuse the all-$m$ quantifier order. |
| 54F (1/3) | Walsh tilting with restricted reads | A mixed-read $2/3$ gain needs its observation cap. |
| 55F (2/2) | Span-program degree and 0.502 gain | Verify both projections and each Cauchy factor. |
| 56F (3/5) | Two signs, random parity, $3/5$ gain | Check the supremum inside each charge. |
| 58F (5/3) | Distinct-word trimming, continuum law | Track when the heavy set is chosen. |
| 59F (1/3) | Second differences and old common-law ceiling | Preserve tie conventions and asymmetric exponents. |
| 60F (2/1) | Separate prices, 0.6222 gain | Prioritize (13)–(15). Keep the address-degree premise separate. |
| 52N (2/2) | Closed cycle and saturated erasure | No failed-seed learning in this binary example. |
| 53N (2/4) | Equivalence replay and private trials | Substitution changes the 52N verdict. |
| 54N (3/2) | Separator replay and six-sign minimum | Preserve the repeated-backbone schedule. |
| 55N (1/5) | VC bound for unions of entrances | Control unions, rather than individual entrances alone. |
| 56N (1/5) | Partial shattering and fixed-map estimate | Optional decisions remain undefined. |
| 58N (3/3) | Common decisions and ternary replay | Distinguish support-only from all-name exports. |
| 59N (1/2) | Arbitrary-width LP cancellation | Auxiliary inputs defeat unqualified vertex charging. |
| 60N (1/3) | Pivot ranks and a ten-sign proof | Track coefficient origins and simultaneous domains. |
| 52S (2/2) | Subtotal freezing at fixed depth | Written tree size counts repetitions. |
| 53S (0/1) | Shared gate and wire accounting | Wire charges cannot be discarded for pure lines. |
| 54S (3/1) | Cluster bins and residue recovery | Check extensions at both primes. |
| 55S (2/2) | Quotas and randomized OR scans | Track remaining edit charges. |
| 56S (1/2) | Matched local changes and retraction cost | Single-pass retraction has a linear obstruction. |
| 58S (2/5) | Routing on overlapping edit sites | Require separation on nonincident links. |
| 59S (2/3) | Star routing and two dense layers | Common erasures can dominate affine preparation. |
| 60S (2/3) | Three-layer split and nonunit rows | Separate residual pair budget from sparse-distance dictionaries. |
| 52W (2/3) | Local prediction and even flips | Keep the predictor hypothesis. |
| 53W (1/2) | Common-fiber partial sums | Preserve syntactic load under conditioning. |
| 54W (1/1) | Signed-digit verification and raw-rank barrier | Rank before thresholding cannot settle decision error. |
| 55W (2/2) | Walsh truncation for decisions | Separate score approximation and sign rank. |
| 56W (2/4) | Correlated central votes and depth-three obstruction | Keep the weight-subspace restriction. |
| 58W (2/2) | All-split depth-two lower bound | Verify twist and exact jump scores. |
| 59W (3/3) | Deterministic frames below the cubic scale | Retain the Gram conditions. |
| 60W (1/2) | Larger coherent banks and common approximant | Distinguish existence from constructive coefficient output. |
| 52X (1/4) | Isolation experiment and formal IPS transfer | Preserve the local-rank restriction. |
| 53X (1/3) | Quadratic punctures and survival charging | Short independent blocks admit a sampling counterexample. |
| 54X (1/4) | Cubic punctures in small characteristic | Retain as regression cases for 55X. |
| 55X (1/4) | General paired descent | Isolate the signed-measure theorem from witness encoding. |
| 56X (1/5) | Quantitative constants and disjoint bases | Growing degree requires explicit dependence on $d$. |
| 58X (1/4) | Hidden slopes and survivor counts | Carry the count budget into the theorem. |
| 59X (3/2) | Linear privacy and table obstruction | Name the external code hypothesis explicitly. |
| 60X (1/2) | Treewidth and private modular directions | Planar tables already allow logarithmic success. |

[Meta 57](../../../../HISTORY.md#L1019) is a separate five-entry audit.

| Entry | What to keep | Remaining obligation |
|---|---|---|
| 57A | Passage retrieval and referee ledger | Check the original quantified statement before reusing it. |
| 57B | Binary peeling, rational margins and spectra | Record the actual oracle and normalization in every problem. |
| 57C | Mutation audit and exact linear algebra | The 217 surviving source mutations motivate rebinding damaged data and checking the precise failure. |
| 57D | Evidence board with model and stop labels | Keep model restrictions in Lean hypotheses. |
| 57E | Typed cross-track transfers and coverage | Show that a transfer preserves its domain and cost measure. |

**Promotion rule.** Inspect the expanded claim, run it from raw data, require a targeted failed perturbation and record the axioms of the actual final theorem. Label every imported estimate still used as a hypothesis. A finite regression stays finite even when the paper argument alongside it is persuasive.
