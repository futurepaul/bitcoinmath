# Referee verdict — **FIXABLE GAP**

**The main mathematical result survives the adversarial audit.** I found no fatal flaw in the multi-shift geometry, the Gowers exponent, or the arbitrary-extension circuit lower bounds. The [Phase 2 sketch](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/phase2_gowers_ud_and_ptfd/PHASE2_SKETCH.md) needs several proof repairs, numerical corrections, and an important prior-art qualification before it is publication-ready.

The strongest novelty candidate is the combination of **explicit uniform multi-shift cancellation, canonical elliptic discrete-log parity, and fixed-generator Boolean circuit lower bounds**. The abstract Gowers estimate has a powerful existing precedent.

I made no changes to the repository.

## 1. Geometry and conductors — PASS

Write \(r=2^{m-1}\).

### Geometric irreducibility

Odd group order excludes rational two-torsion, so the cubic \(f\) has no rational root and is irreducible. If two translated cubics share a geometric root, irreducibility and monicity force them to coincide. Comparing their quadratic coefficients gives \(3(s_i-s_j)=0\), impossible for distinct shifts when \(p\ge5\).

Every nonempty product of translated cubics consequently has a simple zero. Their squareclasses are independent in \(\overline{\mathbb F}_p(x)^\times/(\overline{\mathbb F}_p(x)^\times)^2\).

The Kummer extension has degree \(2^m\), and the affine Jacobian has full rank because at most one \(y_i\) vanishes at any point.

### Infinity and genus

At infinity, all ratios \(f(x+s_i)/f(x+s_1)\) have constant term \(1\) in the local units and therefore admit square roots over \(\mathbb F_p[[x^{-1}]]\). The normalization has exactly \(r\) rational points above infinity, each with ramification index two.

Riemann–Hurwitz gives

\[
2g-2=-2^{m+1}+(3m+1)2^{m-1}
     =3(m-1)2^{m-1}.
\]

Thus

\[
\boxed{g=1+3(m-1)2^{m-2}}.
\]

Both requested values are correct.

| \(m\) | Infinity points | Genus |
|---:|---:|---:|
| 2 | 2 | 4 |
| 4 | 8 | 37 |
| 8 | 128 | 1,345 |

### Lang-sheaf obstruction

The sign-involution argument is sound, including \(n=p\).

If the tensor product is geometrically trivial, dividing it by its pullback under \(\sigma_j\) makes \(\pi_j^*\mathcal L_{2\alpha_j}\) geometrically trivial. For a nonzero \(\alpha_j\), the character is faithful because \(n\) is odd prime.

The pulled-back Lang torsor then has trivial geometric monodromy and admits a section over the geometric curve. This produces a factorization of \(\pi_j\) through the Lang isogeny, forcing

\[
n\mid\deg\pi_j=2^{m-1},
\]

a contradiction. The Lang isogeny remains étale when \(n=p\). See the [Lang torsor construction of Forey–Fresán–Kowalski](https://javier.fresan.perso.math.cnrs.fr/convolution-equidistribution.pdf#page=30).

### Swan conductors — two minor proof corrections

The expansion at [lines 44–47](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/phase2_gowers_ud_and_ptfd/PHASE2_SKETCH.md:44) omits the regular constant term \(-\xi s_1\). The correct expression is

\[
h=-A_\varepsilon z^{-3}+\xi z^{-2}
-\tfrac32 B_\varepsilon z^{-1}-\xi s_1+O(z),
\]

where

\[
A_\varepsilon=\sum_i\varepsilon_i\eta_i,\qquad
B_\varepsilon=\sum_i\varepsilon_i(s_i-s_1)\eta_i.
\]

The actual Swan conductor is respectively \(3,2,1,0\), according to the first nonzero principal-part coefficient. All possible positive pole orders are coprime to \(p\).

**Cancellation genuinely occurs.** For \(S=(0,a,b,a+b)\), take \(\eta=(1,-1,-1,1)\) and \(\xi=0\). At the all-positive infinity point, both \(A_\varepsilon\) and \(B_\varepsilon\) vanish. The twist is regular there.

This causes no problem. For the half-of-infinity argument, work first on the full sign cube, pair vectors by flipping a coordinate with nonzero \(\eta_i\), then quotient by simultaneous sign reversal. This fixes the sketch’s attempt to flip \(\varepsilon_1\) while using representatives with \(\varepsilon_1=1\).

Consequently at least half the infinity points retain order three, and

\[
\sum_\varepsilon\mathrm{Sw}_\varepsilon\le3r.
\]

The unramified Lang factor cannot remove wild ramification.

### Exact GOS estimates

For the affine curve, \(H_c^0=H_c^2=0\) in every geometrically nontrivial case. The [Grothendieck–Ogg–Shafarevich formula](https://www.math.uchicago.edu/~ngo/PCMI.pdf#page=6) gives

\[
\dim H_c^1=(3m-2)r+\sum_\varepsilon\mathrm{Sw}_\varepsilon.
\]

Weight at most one suffices even when the twist is regular at some removed points.

| Case | Correct bound | \(m=4\) |
|---|---|---|
| A, nontrivial Lang only | \(3(m-1)r\sqrt p+r\) | \(72\sqrt p+8\) |
| B, nonzero \(x\)-twist | \(3mr\sqrt p\) | \(96\sqrt p\) |
| C, nonzero \(y\)-twist vector | \((3m+1)r\sqrt p\) | \(104\sqrt p\) |

Case A follows by summing on the projective curve and removing the \(r\) infinity points. Cases B and C already account for all removed points through compactly supported cohomology.

**No missing correction term.**

Finally, each valid abscissa tuple has exactly \(2^m\) affine lifts. Both canonical parity lifts are invariant under independent sign changes, including the even-\(y\) lift through the product of the two odd-parity functions.

The division by \(2^m\) is exact. The resulting prefactors \(3m/2\) and \((3m+1)/2\) are correct. The all-zero minimum-representative Fourier mode contributes at most

\[
2^{-m}(2/n)^m\,2^{m-1}(n-1)
\le (2/n)^{m-1}.
\]

## 2. Gowers norms — PASS

**There is no \(U^2/U^3\) confusion.**

For a real-valued zero-extended \(g\), put

\[
D_{\mathbf h}(x)=
\prod_{\omega\in\{0,1\}^{d-1}}g(x+\omega\cdot\mathbf h).
\]

Then

\[
\begin{aligned}
\|g\|_{U^d}^{2^d}
&=\mathbb E_{\mathbf h,x,h_d}
D_{\mathbf h}(x)D_{\mathbf h}(x+h_d)\\
&=\mathbb E_{\mathbf h}
\left|\mathbb E_xD_{\mathbf h}(x)\right|^2.
\end{aligned}
\]

The change of variables \((x,h_d)\mapsto(x,x+h_d)\) is bijective.

The original cube has eight vertices for \(U^3\). Its factored expression uses the square of a four-shift sum. All eight factors remain present.

### Exact collision counting

For \(k\) increments, collision occurs precisely when a nonzero vector in \(\{-1,0,1\}^k\) annihilates the increment vector.

There are \((3^k-1)/2\) distinct hyperplanes. Their union has exact density

\[
\sum_{\varnothing\ne J\subseteq\mathcal H_k}
(-1)^{|J|+1}p^{-\operatorname{rank}_{\mathbb F_p}(J)},
\]

and therefore density at most \((3^k-1)/(2p)\).

For the first dimensions, the exact collision probabilities are

| Increments | Collision probability |
|---:|---|
| 1 | \(1/p\) |
| 2 | \(1-(p-1)(p-3)/p^2\) |
| 3 | \(1-(p-1)(p-5)(p-7)/p^3\) |

I independently checked these counts by enumeration for \(p=5,7,11,13,17,19\).

The proof needs \(k=d-1\). All collisions between the two faces are already incorporated by the exact factorization.

### Logarithms and optimality

For \(m=2^{d-1}\), put \(a=1\) for minimum parity and \(a=2\) for even-\(y\) parity. The normalized distinct-shift estimate is

\[
O_d(p^{-1/2}\log^{am}p).
\]

Squaring, including the collision contribution, and taking the \(2^d\)-th root gives

\[
\boxed{\|g\|_{U^d}=O_d(p^{-1/2^d}\log^a p)}.
\]

The logarithmic power is genuinely independent of \(d\).

The optimal exponent also has a direct proof. Restrict the Gowers recursion to the zero increment. With \(\rho=|V|/p\),

\[
\|g\|_{U^d}^{2^d}
\ge p^{-1}\|\mathbf1_V\|_{U^{d-1}}^{2^{d-1}}
\ge p^{-1}\rho^{2^{d-1}}.
\]

Since \(\rho\to1/2\), this proves the matching exponent unconditionally.

## 3. Box norms and circuit transfer — PASS after repair

The mixed-radix construction works. For fixed paired choices of the last \(d-1\) chunks, all selected shifts are distinct whenever every pair differs. This follows from uniqueness of the digit representation and \(2^N<p\).

The exact diagonal probability is

\[
1-\prod_{j=2}^{d}(1-X_j^{-1}).
\]

Taking equal \(X_2=\cdots=X_d=Y\) yields

\[
\|M_V\|_{\square^d}^{2^d}
\le \frac{d-1}{Y}
+O_d\left(\frac{p\log^{2\kappa_m}p}{X_1^2}\right),
\]

where \(\kappa_m=m+1\) or \(2m+1\). Balancing gives the claimed exponent

\[
\boxed{\|M_V\|_{\square^d}
=O_d\left(p^{-1/((2d-1)2^d)}
\log^{2\kappa_m/((2d-1)2^d)}p\right)}.
\]

This uses the incomplete multi-shift estimates directly. The abstract complete-field Gowers bound alone would not justify this restricted box estimate.

### The arbitrary-extension concern

**The mask is harmless.** Apply the cylinder correlation inequality directly to the signed tensor \(M_V=g\mathbf1_V\).

For arbitrary bounded complex cylinder functions \(u_j\),

\[
\left|\mathbb E M_V(x)\prod_{j=1}^{d}u_j(x_{-j})\right|
\le \|M_V\|_{\square^d}.
\]

This is repeated Cauchy–Schwarz, as in [Viola–Wigderson, Lemma 3.4](https://theoryofcomputing.org/articles/v004a007/v004a007.pdf).

There is no requirement that \(\mathbf1_V\) be a polynomial threshold function. No higher-dimensional Forster theorem is needed.

One notation warning is essential. The claimed small norm for \(\chi_V\) holds for the signed character \(\chi_p(f(x))=2\mathbf1_V-1\). It is false for the ordinary indicator, whose box norm is at least its density.

### The actual missing proof step — majority bias

The sketch skips the signed-margin argument needed for majority circuits with arbitrary integer thresholds, which is explicitly present in the existing [Lean transfer theorem](/home/futurepaul/.t3/projects/rhofloor/RhoFloor/SecpU3Ptf2Floor.lean:7636).

Write \(B=\|M_V\|_{\square^d}\), \(\delta=|\mathbb E M_V|\), and \(\rho_N=|V_N|/2^N\). If each bottom gate has correlation at most \(KB\), then the correct general inequality is

\[
\boxed{\rho_N\le sKB+(s+1)\delta.}
\]

Indeed, encoding Boolean gates as signs, the signed integer margin is at least one on every valid input. The threshold contributes a constant of absolute value at most \(s+1\). Constant top gates are excluded once \(\rho_N>\delta\).

The [Phase 1 single-shift estimates](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md:39) give \(\delta=O(p^{-1/2}\log^3p)\), which is negligible here.

Therefore

\[
s\ge\frac{\rho_N-\delta}{KB+\delta}.
\]

All requested consequences follow.

| Model | Valid inequality |
|---|---|
| Deterministic \(d\)-NOF | \(\rho_N\le2^cB\) |
| \(\mathrm{MAJ}\circ\mathrm{Poly}_{d-1}(\mathbb F_2)\) | \(K=1\) |
| \(\mathrm{MAJ}\circ\mathrm{IntPTF}_{d-1}^W\) | \(K=(2/\pi)\ln(4W+1)+3/2\) |
| \(\mathrm{MAJ}\circ\mathrm{RealPTF}_{d-1}\) | \(K=O_d(N^{d-1}\log N)\) |
| \(\mathrm{SYM}\circ\mathrm{AND}_{d-1}\) | \(\rho_N\le\sqrt{s+1}B\) |

For integer PTFs, expand the threshold step periodically with period \(4W+2\). Each Fourier mode factors into cylinders because every monomial misses a chunk. The existing [odd-harmonic estimate](/home/futurepaul/.t3/projects/rhofloor/RhoFloor/SecpU3Ptf2Floor.lean:6321) is independent of the number of chunks.

Real PTFs reduce to integer PTFs by Muroga–Hadamard on the Boolean monomial feature vector.

For symmetric functions, Fourier expansion on \(\mathbb Z/(s+1)\) and Parseval give the \(\sqrt{s+1}\) factor.

Two scope corrections apply.

- The NOF bound is **linear communication complexity**, with exponentially many required transcript leaves, for the specified mixed-radix partition.
- The result concerns the two canonical raw-\(x\) parity functions. Raw scalar parity is ambiguous without a lift convention. No general ECDLP or unrestricted Boolean circuit lower bound follows.

## 4. Numerical audit — several real defects

I executed the requested [verification script](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/phase2_gowers_ud_and_ptfd/exp8_single_key_u3_lang_sheaf.py) with `python3 -B`. It completed in approximately \(0.08\) seconds.

### Test 8A

The reported 1,728,030 modes are reproducible. However:

- The \((p,n)=(13,7)\) and \((19,13)\) cases have **zero affine points for every admissible shift pair**.
- Only **1,542,260** modes concern nonempty affine curves.
- The six grids test selected additive twists and all Lang frequencies at one selected shift pair per curve.
- No tested FFT curve has \(a=-3\), despite the docstring.
- Every original FFT conductor test is vacuous by the triangle inequality. The largest affine point count is 48.

I independently reproduced the 4,156 Hasse–Weil checks and maximum deviation \(14.1716555\).

I also ran **2,160 additional nonvacuous modes** on

\[
p=65537,\quad E:y^2=x^3-3x+4,\quad
n=65851,\quad G=(0,2).
\]

Three shift configurations had 68,256, 66,240 and 66,256 affine points. The twists included complete cancellation of both odd principal-part coefficients at some infinity points. The largest observed normalized sum was \(6.8246\), with zero violations.

### Test 8B

There is a genuine bug at [lines 230–235](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/phase2_gowers_ud_and_ptfd/exp8_single_key_u3_lang_sheaf.py:230). The distinct-shift mask excludes \(b=0,-a\) and forgets \(b=a\).

Add `mask[a] = False`.

Independent exact integer enumeration gives the following corrections at \(p=67,n=79\).

| Function | Script maximum | Correct distinct maximum |
|---|---:|---:|
| Minimum | 1.222 | 0.855 |
| Even-\(y\) | 1.344 | 1.222 |

The actual \(U^3\) computations remain correct. Across all six tested curves, the corrected largest distinct four-shift ratio is \(10/\sqrt{67}\approx1.22169\).

### Test 8C

The script silently substitutes density \(1/2\), omits the majority bias term, uses nearest-rounded decimal exponents, and labels field bit length as \(N\) despite taking \(N=\text{bits}-1\).

I independently recomputed the bounds with rational enclosures for the logarithms and \(\pi\), exact directed dyadic roots, Hasse-safe Fourier constants, the density correction, and the majority bias correction. For the tested bit lengths, both the density error and absolute bias are below \(2^{-100}\).

The following are rigorous conservative results using the script’s original splits and completion constants. Integer lower bounds use ceilings.

| Field bits | Actual \(N\) | Minimum box upper bound | 3-NOF | MAJ Poly₂ | MAJ IntPTF₂ | MAJ RealPTF₂ |
|---:|---:|---:|---:|---:|---:|---:|
| 256 | 255 | \(2^{-4.31}\) | 4 | 10 | 2 | — |
| 384 | 383 | \(2^{-7.36}\) | 7 | 83 | 9 | — |
| 521 | 520 | \(2^{-10.68}\) | 10 | 826 | 80 | — |
| 768 | 767 | \(2^{-16.72}\) | 16 | 54,149 | 4,996 | — |
| 1024 | 1023 | \(2^{-22.99}\) | 22 | 4,173,042 | 372,370 | **2** |
| 1536 | 1535 | \(2^{-35.66}\) | 35 | \(2^{34.66}\) | \(2^{31.11}\) | **5,197** |
| 2048 | 2047 | \(2^{-48.36}\) | 48 | \(2^{47.36}\) | \(2^{43.76}\) | **18,609,241** |

The dash indicates that this estimate gives no nontrivial real-weight lower bound.

| Field bits | Even-\(y\) MAJ Poly₂ | Even-\(y\) MAJ RealPTF₂ | Minimum 4-NOF | Minimum MAJ Poly₃ |
|---:|---:|---:|---:|---:|
| 256 | 4 | — | 0 | — |
| 521 | 276 | — | 3 | 5 |
| 1024 | 1,236,166 | — | 7 | 92 |
| 1536 | \(2^{32.76}\) | 1,393 | — | — |
| 2048 | \(2^{45.36}\) | 4,677,853 | 16 | 46,360 |

The original integer claims largely survive as weaker statements. Several displayed exponents round in the unsafe direction. For example, the original 256-bit expression evaluates to \(2^{-4.3192899\ldots}\), which does not establish the printed \(2^{-4.32}\) upper bound. The Phase 1 frequency-split completion improves it to a certified \(2^{-4.34}\).

The stated 1024/1536-bit real-weight crossover points are merely the first sampled rows. The same formula already gives ratios exceeding one at **980 bits for minimum parity and 1063 bits for even-\(y\)**.

## 5. December 2026 literature audit — important qualification

I searched the live web, arXiv literature index, and Hexagon. I found no exact published match for the combined fixed-generator, canonical raw-\(x\) parity and circuit theorem.

**The most important missing citation is [Fouvry–Kowalski–Michel, *An inverse theorem for Gowers norms of trace functions over prime fields*](https://arxiv.org/pdf/1211.3282), especially Corollary 1.4 and Theorem 4.1.**

Their result supplies a short independent route to the asserted Gowers estimates.

For each nontrivial Fourier mode consider the rank-two middle-extension sheaf

\[
x_*\bigl(\mathcal L_\alpha\otimes
\mathcal L_{\psi(\eta y)}\bigr)
\]

on the abscissa line.

The deck involution sends the underlying rank-one character to its inverse. They are geometrically distinct for \(\alpha\ne0,\eta=0\) by odd order and for \(\eta\ne0\) by wild ramification. The induced representation is geometrically irreducible of rank two, and its conductor is uniformly bounded. It cannot be a rank-one polynomial Artin–Schreier exception.

Fouvry–Kowalski–Michel consequently gives the desired \(O_d(p^{-1/2^d})\) estimate per mode when \(p>d\). Fourier triangle inequality supplies the logarithmic factors, with the minimum-representative zero mode handled separately. The finitely many smaller primes are harmless for fixed \(d\).

This considerably narrows what should be claimed as novel.

Other relevant references include:

- [Farashahi et al., *Indifferentiable Deterministic Hashing to Elliptic and Hyperelliptic Curves*](https://www.di.ens.fr/~fouque/pub/mathcomp11.pdf), for character-sum machinery on morphisms of curves.
- [Viola–Wigderson](https://theoryofcomputing.org/articles/v004a007/), for the multiparty norm and cylinder correlation framework.
- [Bulgaru, Hexagon 2612.01188](https://hexagonmath.org/pdf/2612.01188v1), for parity constraints and sign-rank bounds on filtered elliptic addition tables.
- [RIST’s December 2026 ECDLP complexity audit, §7.2](https://rist.edu.rs/papers/ecdlp/), which studies Gowers behavior on the scalar orbit and proves a random-sign degeneracy law. Its domain and observable differ substantially.
- [Sulmone, Hexagon 2612.00647](https://hexagonmath.org/2612.00647v1), for elliptic interval additive energies across reduction primes.

Absence of a matching search result does not establish priority.

## Final assessment

| Component | Verdict |
|---|---|
| Kummer independence and smoothness | PASS |
| Exact infinity structure and genus | PASS |
| Lang nontriviality, including anomalous curves | PASS |
| Swan and GOS constants | PASS with two local wording repairs |
| \(2^{m-1}\) cancellation | PASS |
| \(U^d\) exponent and logarithm powers | PASS |
| Mixed-radix box estimate | PASS |
| Arbitrary-extension transfer | PASS after adding margin and bias argument |
| Concrete numerical claims | Correctable |
| Originality assessment | Requires Fouvry–Kowalski–Michel discussion |

**Recommendation: promote the result to a full proof draft after these repairs.** The exponential fixed-degree circuit bounds survive. I would withhold the unconditional “breakthrough” label until the existing trace-function theorem is properly acknowledged and the precise novelty of the explicit shifted estimates and Boolean transfer is established.
