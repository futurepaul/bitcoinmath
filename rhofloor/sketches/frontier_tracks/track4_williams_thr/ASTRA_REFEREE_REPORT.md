# Referee report — Track 4

**Verdict for Paul: Reject the draft in its current form. Salvage the geometry. Withdraw the claimed algorithmic advance.**

The geometric constructions contain worthwhile mathematics. I found a modification that raises the **adaptive** camera counterexample above 50% while retaining a simple, positive spectrum and trapping MWU. Theorem 3A, however, has multiple independent counterexamples, and its advertised running-time frontier was already surpassed by earlier work.

I reran both verification scripts, independently checked the finite-field matrix identities, and performed additional experiments. No project files were modified.

## 1. Scorecard

| Result | Verdict | Novelty assessment |
|---|---|---|
| Lemma 1 — real MUBs | **VALID** | Classical construction and elementary counting. |
| Lemma 2 — spherical caps | **VALID** | Standard concentration inequality. |
| Theorem 1 — adaptive cameras | **NEEDS FIX** | Potentially interesting application of known geometry. Stronger construction below. |
| Theorem 2 — oblivious banks | **NEEDS FIX** | Repairable proof. Potentially interesting restricted-model result. |
| Cantelli sharpness remark | **BROKEN** | The claimed necessity of nonzero means is false. |
| Theorem 3A — deterministic peeling | **BROKEN** | False approximation guarantees. Advertised complexity already subsumed by prior work. |
| Theorem 3B — rounding erasure | **BROKEN as stated** | Salvageable illustration of a specific rounding failure. |
| Morning brief | **MAJOR REVISION** | Substantially overstates both mathematical and experimental results. |

## 2. Lemmas and geometric theorems

### Lemma 1 — VALID

[Proof, lines 38–65](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/PROOF_DRAFT.md:38)

All three conclusions check out.

* Character orthogonality gives \(B_\alpha^\top B_\alpha=I\).
* For distinct parameters, summation over \(y\) leaves the unique \(x=(\alpha-\beta)^{-1}(b'-b)\). The sign and normalization are correct.
* The negative count for \(B_\alpha^\top(-B_\beta)\) is exactly
  \[
  q+(q-1)q/2=(d+q)/2.
  \]
  Every normalized row and column sums to \(-1\).

I independently checked every orthogonality and cross-Gram entry for the four \(q=8\) bases and the two \(q=32\) bases using integer arithmetic.

The script's bitwise parity pairing differs syntactically from the draft's field-functional pairing. They agree after an invertible relabeling of columns, which I also checked.

Real MUBs from bent functions and regular unbiased Hadamard matrices have substantial prior literature. See [Guruswami, Lee and Razborov](https://people.cs.uchicago.edu/~razborov/files/sections.pdf) and [Kodalen, §7](https://www.numdam.org/article/ALCO_2019__2_1_119_0.pdf). Claim novelty only for the camera application.

### Lemma 2 — VALID

[Proof, lines 150–157](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/PROOF_DRAFT.md:150)

The density, substitution, Jacobian estimate, and exponential bound are correct. Interpret the substitution at \(t=u=0\) by continuity.

The stronger first inequality is useful for repairing Theorem 2.

### Theorem 1 — NEEDS FIX

[Construction and proof, lines 71–142](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/PROOF_DRAFT.md:71)

**What survives**

Every safety calculation checks out. In particular, the limiting safe–guilty product is positive because \(\sqrt{1.08}>1\).

The negative fraction is exactly

\[
p_-=\frac12\left(\frac{2dM}{2d+4+2dM}\right)^2.
\]

This establishes the stated \(1/2-O(R/N)\) asymptotic estimate. It is **strictly below \(1/2\) for every finite instance**.

The Gram decomposition is correct, including both auxiliary eigenvalues. The horizontal eigenvalues are strictly decreasing, their minimum exceeds \(3.51\), and the leading eigenvalue exceeds \(12.9M\). Both matrices have full rank and simple spectrum.

The horizontal tilt crossover estimate is valid. MWU preserves symmetry exactly for arbitrary positive step sizes when its probe selects a minimum-score vector.

**Two defects in the stated theorem**

1. **The zero direction.** At line 134, choosing the positive \(e_0\) axis and \(\theta=\pi/4\) gives
   \[
   -\sin\theta\,e_0+\cos\theta\,e_0=0.
   \]
   Every vector maximizes this functional, including guilty ones. The strict guarantee fails literally. Exclude zero directions.

2. **Zero ties is false.** Both north-pole vectors tie along \(+e_0\), both low vectors tie along \(-e_0\), and the crossover creates additional ties. Indeed, universal uniqueness along continuous paths connecting opposite axes through a common direction is generally impossible for finite clouds.

Replace the claim with **every maximizer is strictly safe for every nonzero probe**. This is the meaningful and repairable assertion.

### Theorem 2 — NEEDS FIX

[Proof, lines 159–209](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/PROOF_DRAFT.md:159)

The proof has a genuine quantifier error.

Lines 170–172 bound

\[
\mathcal W_U \times QM_3,\qquad \mathcal W_V \times QM_4.
\]

Line 186 needs

\[
\mathcal W_U \times QM_4,\qquad \mathcal W_V \times QM_3.
\]

Those are different events. The experiment uses identical banks, concealing the problem.

**Repair preserving the advertised \(K\).** Use threshold \(t_0=3/(4\sqrt q)\) for the same-side tilt events and \(t_1=1/\sqrt q\) for opposite-side safety events.

The latter suffices because

\[
\frac{c_sc_g}{r_sr_g}
=\frac{3\sqrt{0.9}}{\sqrt7\sqrt q}
>\frac1{\sqrt q}.
\]

Apply Lemma 2's stronger bound to the first \(2Kd\) events and its exponential bound to the remaining \(2Kd\). Using \(\log(1-x)\le-x-x^2/2\), the total failure probability under the draft's \(K\) bound is at most

\[
\exp\left(-\frac{81(d-2)}{1024d}\right)
+\exp\left(-\frac{7(d-2)}{32q}\right)<1.
\]

At \(q=32\) the sum is approximately \(0.9251\), and it decreases thereafter.

The negative-fraction bound and the MeanCam comparison are correct once safety is established.

Other small corrections:

* Line 198 needs a sufficient condition in place of the asserted equivalence.
* Line 201's rounded constants multiply to \(0.752884848\), which is below \(0.7529\). The exact expression is approximately \(0.752994\). Use \(0.7528\).
* The theorem concerns fixed horizontal banks and their specified planes. It provides no guarantee about arbitrary data-dependent directions.
* The explicit cutoff has order \(2^{\Theta(\sqrt R)}\). It does not cover every subexponential bank.

## 3. A stronger adaptive counterexample

**The draft's Cantelli interpretation misses a simple construction.** This section is my proposed replacement, independent of the submitted proof.

Take the two signed MUBs \(B_\alpha,-B_\beta\). Zero their common constant row and renormalize all columns. Call the resulting matrices \(A,B\), retaining \(d\) ambient horizontal coordinates.

Their columns are unit vectors with zero horizontal mean, and

\[
AA^\top=BB^\top=\frac d{d-1}(I-ee^\top),
\]

where \(e\) is the deleted coordinate axis.

Their cross-inner-products are exactly

\[
(A^\top B)_{ij}\in
\left\{-\frac1{q+1},\frac1{q-1}\right\}.
\]

The negative fraction remains \((q+1)/(2q)\). This follows directly from subtracting the common signed row product \(-1\) from the original unnormalized cross-Gram.

Use Theorem 1's auxiliary north and low pairs, but choose

\[
c_g^2=\frac{0.8}{q+0.8},\qquad
c_{\rm low}=c_g/4,\qquad
\varepsilon_{\rm np}=c_g/8.
\]

Use ordinary coordinate-axis safe pairs on both sides, at distinct heights

\[
c_{s,k}=0.75+0.05k/d,\quad 0\le k<d.
\]

Use \(2M\) copies of each guilty column of \(A,B\), respectively, at height \(c_g\).

**Why it works**

* Negative guilty pairs survive because \(0.8/q<1/(q+1)\).
* Safe–safe products are positive because \(c_s\ge0.75\).
* Every nonzero horizontal guilty coordinate has magnitude \(1/\sqrt{d-1}\). This is small enough for both safe–guilty positivity and the tilt crossover.
* The horizontal Gram block is diagonal. Its eigenvalues are \(2r_{s,k}^2+2Mr_g^2d/(d-1)\), except for the deleted axis, which has only its safe contribution. The distinct heights separate all these eigenvalues. The auxiliary and leading eigenvalues remain separated.
* Horizontal means vanish. All guilty columns receive identical MWU scores at each iteration, preserving their zero mean forever.
* For \(M\ge9q\), the negative fraction exceeds \(1/2\).

I checked the integer core identities and the lifted numerical spectra independently.

| \(q\) | \(R\) | \(N\) | Negative pairs |
|---:|---:|---:|---:|
| 8 | 67 | 9,348 | **54.6726%** |
| 16 | 259 | 74,244 | **52.3891%** |
| 32 | 1,027 | 591,876 | **51.2056%** |

At \(q=8\), the minimum safe product was \(0.0056818\), minimum eigenvalue \(0.0028409\), and minimum spectral gap \(0.0023474\).

The same nonzero-direction qualification applies. One can also avoid cancellation by slightly rotating one cloud in the height/auxiliary coordinate plane, preserving the strict product inequalities.

**This is the most promising salvage from Track 4.** It defeats the stated adaptive probes above the actual gap threshold. Its novelty requires further literature review.

### Consequence for the Cantelli remark

[Lines 213–220](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/PROOF_DRAFT.md:213)

The variance inequality itself is correct. Its application assumes \(t\ge\mu\). Theorem 1's guilty sign threshold is actually \(0.9/q<1/q\).

The construction above provides a zero-mean, isotropic-on-its-span counterexample to the claimed necessity of nonzero means. Its asymmetric two-point distribution permits more than half negative pairs.

The brief's claim that equality uniquely forces four MUBs is also unsupported.

## 4. Theorem 3A — BROKEN

[Statement and entire proof, lines 227–249](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/PROOF_DRAFT.md:227)

### Fatal error A — unconditional branch probabilities

The hypothesis bounds each event

\[
\Pr[|S_{\rm tail}-\Theta_h|\le\delta\sigma]\le\varepsilon/4.
\]

The algorithm needs the probability for the **input-dependent** head pattern \(h=H(x)\). The draft silently drops a possible \(2^{k^*}\) factor.

Here is an explicit counterexample.

Take five independent bits representing \(j\in\{0,\ldots,31\}\). Use five head weights \(31(16,8,4,2,1)\). For each head bit of value \(2^i\), add \(31\cdot2^i\) unit-weight copies of its complement as bottom gates.

Then

\[
s=966,\quad S_{\rm head}=31j,\quad
S_{\rm tail}=31(31-j),\quad\Theta=961.
\]

Set \(\tau=0.1,\ K=5,\ \varepsilon=\delta=1/8\).

* \(k^*=5\), and \(\sigma_5=31\).
* Every fixed shifted threshold has boundary probability exactly \(1/32=\varepsilon/4\).
* The actual circuit accepts every input.
* The specified deterministic rounding gives \(\eta=31/7728\), and every unit weight rounds down because \(7728/31=249.2903\ldots\).
* The rounded circuit accepts only \(j=31\).

**Actual disagreement is \(31/32\)**, against the claimed upper bound \(1/16\).

The example can use arbitrarily many dummy input variables and bottom gates depending only on the right half, making quantile bucketing exact.

A valid replacement requires joint boundary control, conditional anti-concentration for each realized head, or an explicit union-bound allowance.

### Fatal error B — the long-head case

The condition

\[
\Pr[|S_{\rm tail}-\mu_{\rm tail}|\ge w_K/2]\le\varepsilon/4
\]

does not justify replacing the tail with its mean. The shifted threshold can sit exactly at that mean.

Choose \(K=1,\tau=1/4\), weights \(20,2\), followed by sixteen weights \(1/16\). Let the first gate be constant one, the second equal \(x_1\), and the remaining gates constant zero. Set \(\Theta=21\).

Then \(k^*=2>K\), the tail concentration condition holds with probability of violation zero, and the true acceptance probability is \(1/2\). The mean-truncated surrogate accepts everything.

More seriously, arbitrarily heavy constant-one head gates can be prepended to an arbitrary circuit and absorbed into its threshold. They can force the long-head regime and its concentration promise while leaving the original computational problem in the tail.

This makes the proposed promise particularly weak.

### Fatal error C — RMS rounding

No independence or cancellation hypothesis controls deterministic rounding errors.

For example, take 100 unit-weight constant-one gates, \(\Theta=98\), \(\delta=4/33\), and \(\tau=0.1\).

The anti-concentration event is empty. RMS rounding uses \(\eta=4/33\), so each weight becomes \(32/33\). The sum drops from \(100\) to \(96.97\ldots\), reversing every output.

The advertised near-quadratic RMS extension fails.

### Fatal error D — rank and FMM do not establish the running time

The deterministic rounding calculation legitimately gives

\[
W_{\rm round}=O(s^{3/2}/\delta).
\]

The precise bound in the statement omits an additive rounding term. Quantile bucketing is essentially sound after addressing integer bucket sizes.

The remaining argument is incomplete.

1. [Alman–Williams](https://arxiv.org/abs/1507.05106) gives probabilistic polynomials. Deterministic CAPP needs an explicit treatment of randomness and erroneous outputs. Small-seed constructions exist, but the draft does not implement the reduction.
2. A balanced \(2^{n/2}\times2^{n/2}\) product has \(2^n\) outputs. Explicit evaluation already exhausts the desired time budget.
3. A genuine batching argument must aggregate assignments, control modular lifting or polynomial amplification, bound the resulting degree and rank, and account for seed enumeration and bit complexity.
4. The exponent \(\alpha=1/2\) yields an arithmetic exponent bound of \(2+o(1)\) for suitable shapes. It supplies no automatic \(2^{n^{\Omega(1)}}\) saving.
5. The draft's little-\(o\) assumption leaves no guaranteed polynomial exponent slack for omitted amplification costs.

The algebraic substitution producing \(s=o(n^{4/3}/\log^{4/3}n)\) is formally correct at constant \(\delta\) for the displayed rank estimate. The algorithmic conclusion does not follow.

The advertised \(2.42\times\) factor is also misapplied. Under the displayed deterministic scaling, the nominal gate factor would be

\[
(0.5/0.3213)^{4/3}\approx1.80.
\]

The \(2.42\) figure corresponds to squaring that exponent ratio in a different weight regime. Neither is an established algorithmic speedup.

### Is anti-concentration natural? Is it a superclass?

A quantitative small-ball promise is a legitimate distributional hypothesis. The draft gives no general theorem connecting its promise to weak correlation, regular top weights, or full-rank covariance.

Even ordinary majority representations can concentrate their entire distribution at the threshold using paired complementary gates. The claimed strict superclass inclusion is unproved.

The definition also leaves unspecified the sentinel critical index, the interpretation of an empty tail, how \(\delta\) is supplied, and the computational representation of arbitrary real weights.

## 5. Lower-bound transfer — no NEXP separation follows

**There is no valid Williams-style circuit lower-bound consequence from Theorem 3A.**

There are three independent obstacles.

* The claimed size range has a fixed polynomial exponent. Superpolynomial lower bounds require substantially stronger size coverage.
* The approximation promise is representation-dependent and can fail under variable restrictions.
* The requisite composed verifier circuits have no established anti-concentration guarantee.

For a direct closure counterexample, take 25 copies of the AND of five variables as bottom LTFs, with unit top weights and threshold 25. With \(\varepsilon=1/8,\delta=1/8,\tau=1/4\), the boundary mass is \(1/32\). Restrict one variable to one, and the mass doubles to \(1/16\), violating the promise.

This refutes preservation of the stated representation promise. An alternative representation would require a separate constructive argument.

[Chen–Williams, Theorem 5 and §2.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol137-ccc2019/LIPIcs.CCC.2019.19/LIPIcs.CCC.2019.19.pdf) imposes precise projection and composition requirements. Its CAPP route uses OR, AND, or XOR combinations of circuit instances. The Gap-UNSAT route uses an additional three-input AND.

[Chen–Tal–Wang, Lemma 3.8](https://eccc.weizmann.ac.il/report/2026/039/download/) explicitly requires vanishing-error CAPP for XORs of two unrestricted circuits of the appropriate size in its quantitative transfer.

The draft establishes none of these conditions for the promised class.

## 6. Theorem 3B — BROKEN as stated, repairable in narrower form

[Construction, lines 239–262](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/PROOF_DRAFT.md:239)

### Valid components

The staircase macro identity is exact. The positive micro weights round to zero when \(\eta>2U\). The regularity estimate for G5 is correct. Equal rounded thresholds combined with equal rounded weights genuinely imply pointwise equality.

### Defect 1 — the claimed independence construction

An injective \(\ell(x)\) determines every input bit. A nonconstant micro gate cannot be probabilistically independent of it.

Additionally, \(n\ge4\log_2(2r)\) does not guarantee \(r\) disjoint nonempty variable sets.

**Easy repair.** Choose the micro LTFs as \(r\) additional distinct threshold cuts of the same injective \(\ell\), away from the macro cuts. The \(3r\) cuts and constant one are linearly independent by consecutive differencing. This proves positive-definite covariance constructively.

The slab endpoints can likewise be chosen to cover exactly \(2^{n-1}\) assignments, giving a genuine exact-gap G5 construction.

### Defect 2 — the weight-only erasure criterion is false

The proof checks the rounded lower plateau and forgets to check the upper plateau.

Take

\[
r=4,\quad U=4,\quad M=10^6,\quad\eta=800000.
\]

Then \(\widetilde M=800000\), and \(|r\delta_M|=800000>U+1\). But the upper rounded plateau is

\[
(r+1)\widetilde M=4000000,
\]

which lies between the two thresholds \(3999999\) and \(4000005\).

The rounded circuits still disagree on every slab.

The correct necessary and sufficient condition for weight-only collapse is

\[
\{r\widetilde M,(r+1)\widetilde M\}
\cap[\Theta_{\rm YES},\Theta_{\rm NO})=\varnothing.
\]

### Defect 3 — this is a rounding-specific example

Choosing \(\eta=M/j>2U\) for suitable integer \(j\) preserves the macro weights exactly. With exact thresholds, the two instances remain distinguishable.

The measure claim about exceptional step sizes has no specified distribution or parameter domain. The assumed polynomial ratio also does not imply exponentially small error.

The moment estimate is recoverable for fixed \(k\). An exponentially small relative difference requires an additional exponential weight-ratio hypothesis, and exact arithmetic can distinguish the first moments immediately.

### Defect 4 — G4 has singular covariance

The G4 construction repeats \(x_0\) and satisfies exact affine relationships between its paired gates.

I independently obtained rank 6 for its augmented constant-plus-gate matrix. G5 has rank 13. Thus G4's 12-dimensional covariance has rank 5, while G5's is full rank.

The G4 example is still a genuine failure of the particular rounding rule tested.

## 7. Computational audit

### [Eraser 5](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/eraser5_top_servedio_gap_unsat.py)

All printed numbers reproduced. The verification claims materially exceed what the code tests.

* Lines 111–128 implement RMS rounding plus threshold rounding. The deterministic rounding theorem is not tested there.
* Lines 133–139 compute the tail mean by exhaustively evaluating inputs.
* The script implements neither bottom bucketing nor probabilistic-polynomial batching nor FMM.
* The regular example's actual boundary mass at \(\delta=0.025\) is **8.4595%**, versus the hypothesis's permitted **1.25%**. The flagship experiment does not satisfy the advertised promise at that rounding scale.
* G5 accepts \(8426/16384=51.4282\%\). It lies outside the exact NO promise.

**The SVD claim is directly falsified.** Lines 304–311 check six selected ranks. My additional rank-12 test found 3,347 negative entries for YES and 3,349 for NO. There were also discrepancies at ranks 24, 30, 37, 41, 48, 51, 54, 56, 57 and 58.

Moreover, equality of negative counts would establish only equality of that statistic. The matrices themselves have distinguishable means, singular values and entries.

### [Eraser 6](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/eraser6_mub_camera_barrier.py)

The printed 49.488% and 50.9203% examples reproduce.

The experiments use different parameters from the theorems. At \(d=1024\), the draft's bank-size cutoff is approximately **3.8876**. Its example uses \(K=256\). The stated size condition requires \(N\ge131840\), while the example uses \(82435\). Its observed overlap \(0.1533\) also exceeds the theorem's \(t_0=0.13258\).

This is a successful separate numerical example with alternate parameters.

Other discrepancies include floating-point QR and eigendecomposition, finite angle grids, the absence of an MWU simulation, and the lack of an actual Cantelli verification section.

**I also tested adaptive SVD on the script's 50.9203% cloud. It succeeds.** Three signed simple-eigenvalue directions on each side select guilty vectors. One has eigenvalue approximately \(8.058281\), with spectral separation greater than 6.

That directly refutes the brief's conflation of the two examples.

## 8. December 2026 literature check

The claimed algorithmic novelty fails against primary sources.

* **Tamaki, 2016.** [Theorem 1.1](https://eccc.weizmann.ac.il/report/2016/100/download/) gives deterministic exact counting for unrestricted depth-two symmetric and threshold circuits in
  \[
  2^{n-\Omega((n/(\sqrt m\,\mathrm{polylog}\,n))^c)}
  \]
  for some \(c>0\). This already gives polynomial-exponent savings throughout the draft's \(n^{4/3}\) regime, without anti-concentration.
* **Alman–Chan–Williams, FOCS 2016.** The relevant coauthor is Timothy Chan. [Theorem I.8](https://ieee-focs.org/FOCS-2016-Papers/3933a467.pdf) gives deterministic nontrivial SAT for a stronger architecture with \(n^{2-\delta}\) bottom LTFs. Their small-randomness polynomial construction also addresses a missing ingredient in the draft.
* **Chen–Tal–Wang, STOC 2026.** [Theorems 1.1–1.2](https://eccc.weizmann.ac.il/report/2026/039/download/) establish deterministic vanishing-error CAPP for XORs of two unrestricted \(n^{2.5-\gamma}\)-size threshold-of-threshold circuits in \(2^{n-n^{\Omega(\gamma)}}\) time. Their quantitative lower bound is for \(\mathsf E^{\mathsf{NP}}\). This is CAPP, distinct from exact counting. [STOC listing](https://acm-stoc.org/stoc2026/accepted-papers.html).
* **Matrix multiplication.** The [November OpenAI preprint](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/README.md) gives the square-exponent result. [Amanov–van den Berg–Zuiddam](https://arxiv.org/abs/2610.30054) establish the rectangular upper bounds, and [Vassilevska Williams's subsequent manuscript](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf) claims matching rectangular exponents, including \(\alpha=1/2\). The old \(0.321334\) bound comes from [Vassilevska Williams–Xu–Xu–Zhou](https://arxiv.org/pdf/2307.07970).
* **Later work.** [Lee, December 4](https://arxiv.org/abs/2612.07975) obtains optimal bilinear rank for thinner rectangular products. [Nag](https://eccc.weizmann.ac.il/report/2026/167/) concerns wire lower bounds, and [Reitwießner](https://eccc.weizmann.ac.il/report/2026/330/) concerns Andreev's function. These do not establish the missing reduction.

I found no late-2026 paper establishing the particular proposed \(9/4\)-based peeling algorithm. That search result cannot establish novelty, especially given the stronger pre-existing counting and CAPP guarantees.

## 9. Morning brief — zero-hype audit

[Lines 15–29](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/MORNING_BRIEF.md:15) need rewriting. Remove the zero-tie assertion, the four-MUB uniqueness claim, and the claim that the submitted greater-than-half example defeats adaptive SVD and MWU.

[Lines 35–40](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/MORNING_BRIEF.md:35) should withdraw the new-superclass claim, the \(2.42\times\) improvement, the G5 exact-gap characterization, and the SVD indistinguishability statement.

[Lines 46–51](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/MORNING_BRIEF.md:46) should remove the claims of complete proofs, five provably dead approaches, and an exhaustive characterization of remaining research directions.

These clouds contain repeated vectors. A simple multiplicity-aware search can exploit that structure. Every distinct unit vector also exposes itself as the unique geometric point maximizing its own direction. Consequently, restricted camera counterexamples do not establish a general subquadratic geometric lower bound.

## Final recommendation

**Keep the MUB camera project as a narrowly formulated geometric result.** Develop the centered-simplex modification above, which reaches 54.67% while preserving the adaptive obstruction.

Retain G4/G5 as examples demonstrating the fragility of particular rounding procedures. Remove Theorem 3A's novelty and correctness claims.

There is no established new `THR ∘ THR` deterministic algorithm or circuit lower bound in the submitted draft.
