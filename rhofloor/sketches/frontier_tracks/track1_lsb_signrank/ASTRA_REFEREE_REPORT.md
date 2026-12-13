# Referee verdict — **FIXABLE GAP**

**The two main asymptotic results survive my audit. The draft does not survive as written.** I found incorrect geometric statements, two false Fourier constants, an experimentally refuted claim about the exceptional-set constant, and a false obstruction to using character sheaves.

The most important finding is that **a substantially stronger result follows from classical character sums on the original genus-four curve**. There is a route to

\[
\boxed{|C_2(c;I)|\ll \sqrt p\,\log^3p}
\]

for minimum-representative parity, and

\[
\boxed{|C_2(c;I)|\ll \sqrt p\,\log^5p}
\]

for literal even-\(y\) parity. These imply fixed-generator sign-rank bounds of order \(p^{1/8}/\operatorname{polylog}p\), exceeding both the draft's \(1/24\) exponent and its proposed higher-dimensional targets.

This is a mathematical referee assessment. I have not formalized the replacement argument in Lean.

I made no changes to the project.

---

# 1. The stronger argument the draft overlooks

This should be investigated before spending further effort on the threefold fibers.

The claim in [PROOF_DRAFT.md:277](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md:277) that the discrete-log character cannot be the trace function of a bounded-conductor lisse sheaf is **false**.

Every group character of \(E(\mathbb F_p)\) is realized by a rank-one unramified character sheaf via the Lang isogeny

\[
L=F_p-\operatorname{id}:E\longrightarrow E.
\]

Its kernel is \(E(\mathbb F_p)\). Its derivative is \(-1\), so it is étale, including when \(n=p\).

This construction is explicitly documented in [Farashahi–Fouque–Shparlinski–Tibouchi–Voloch, §4, Lemma 1](https://www.normalesup.org/~tibouchi/papers/welldistributed.pdf#page=8) and [Ngô, §§1.1–1.3](https://www.math.uchicago.edu/~ngo/PCMI.pdf).

## 1.1 The crucial geometric nontriviality check

Write \(H=\widetilde C_c\), and let \(\pi_1,\pi_2:H\to E\) be the two degree-two projections. For the draft's Fourier characters, consider

\[
\mathcal L_{\alpha,\beta}
=\pi_1^*\mathcal L_\alpha\otimes
\pi_2^*\mathcal L_\beta.
\]

I claim this sheaf is geometrically nontrivial whenever \((\alpha,\beta)\ne(0,0)\).

Suppose it were geometrically trivial. Apply the automorphism of \(H\) induced by

\[
(P,Q)\longmapsto(-P,Q).
\]

The pulled-back sheaf is then geometrically trivial as well. Dividing the two sheaves gives

\[
\pi_1^*\mathcal L_{2\alpha}\simeq\mathbf1
\quad\text{geometrically}.
\]

If \(\alpha\ne0\), the character \(2\alpha\) has order \(n\), since \(n\) is odd prime. Its Lang character is faithful. Geometric triviality would therefore lift the degree-two morphism \(\pi_1\) through the connected degree-\(n\) Lang cover.

That would imply \(n\mid2\), an impossibility.

The second sign involution similarly forces \(\beta=0\).

**This settles the potential cancellation of the two unramified characters, including on CM curves and anomalous curves.**

## 1.2 Adding the additive twist

On the original genus-four curve, put

\[
h=\xi x(P)+\eta_1y(P)+\eta_2y(Q).
\]

The draft's own expansions at \(\infty_\pm\) establish that every nonzero additive twist has a pole of order two or three at some infinity.

The associated Artin–Schreier sheaf consequently has nontrivial wild inertia. Tensoring it with the unramified Lang sheaves cannot cancel this inertia.

On the open curve \(H\setminus\{\infty_+,\infty_-\}\), the resulting rank-one sheaf has total Swan conductor at most six. The curve character-sum bound therefore gives

\[
\boxed{
|B_{\alpha,\beta}(c;\xi,\eta_1,\eta_2)|
\le (2\cdot4-2+2+6)\sqrt p
=14\sqrt p
}
\]

except for the completely trivial character and twist.

This uses the ordinary one-dimensional Weil bound for finite-order Artin characters. The relevant conductor calculation follows from [Grothendieck–Ogg–Shafarevich as presented by Ngô](https://www.math.uchicago.edu/~ngo/PCMI.pdf#page=7).

No threefold geometry is needed.

## 1.3 Consequences

The ordinary Fourier \(\ell^1\) norms of the two parity signals are \(O(\log n)\). For even-\(y\) parity, the additional two coordinate-parity factors each cost \(O(\log p)\). Interval completion costs one further logarithm.

The resulting bounds are

| Quantity | Minimum-representative parity | Even-\(y\) parity |
|---|---:|---:|
| Complete twisted correlation | \(O(\sqrt p\log^2p)\) | \(O(\sqrt p\log^4p)\) |
| Incomplete correlation | \(O(\sqrt p\log^3p)\) | \(O(\sqrt p\log^5p)\) |
| Sign-rank | \(\Omega(p^{1/8}\log^{-3/4}p)\) | \(\Omega(p^{1/8}\log^{-5/4}p)\) |
| Integer top-weight sum | \(\Omega(p^{1/8}\log^{-7/4}p)\) | \(\Omega(p^{1/8}\log^{-9/4}p)\) |

The unrestricted threshold-of-threshold conclusion remains \(\Omega(\log p/\log\log p)\).

The direct estimate also implies \(M_6=O(p^5)\) immediately, since there are \(O(p^2)\) Fourier pairs.

**Recommendation:** Make this argument the primary theorem. Retain the threefold construction as an independent geometric result if its geometry is of separate interest.

---

# 2. Algebraic geometry audit of the submitted argument

## 2.1 Shifted curve — PASS

[§1, lines 46–74](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md:46)

The following steps are correct.

- Odd order excludes rational two-torsion, making the cubic irreducible.
- A common root of \(f(x)\) and \(f(x+c)\) would give \(3c=0\) by summing Frobenius conjugates.
- The two squareclasses are independent.
- The affine Jacobian has full rank.
- The compactification has precisely the stated split ordinary node.
- Riemann–Hurwitz gives genus four.
- Adjunction gives \(C_c^2=8\).
- The unique singular point forces trivial translation stabilizer.

There is no hidden \(j=0\) exception in these arguments.

A \(j=1728\) short Weierstrass curve necessarily has \(b=0\), hence rational two-torsion at \((0,0)\). Such a curve cannot satisfy the main theorem's odd-order hypothesis.

## 2.2 Addition morphisms — PASS with a missing argument

[§2, lines 86–99](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md:86)

The generic differential calculation correctly establishes separability and dominance of both addition morphisms.

There is a discrepancy between Lemma 2.1's claimed eight-point cap and the proof's twelve-point cap on normalized fibers over \(C_c\setminus\{0\}\).

The stronger eight-point statement is correct. Over \(A\setminus\{0\}\), where \(A=E^2\), the morphism \(\Sigma_2\) is finite between smooth surfaces. [Miracle flatness](https://stacks.math.columbia.edu/tag/00R4) makes it finite flat of degree eight there.

Every such scheme-theoretic fiber has length eight.

The threefold equidimensionality argument works. Its fibers are local complete intersections, because two local target parameters cut out a codimension-two subscheme of a smooth threefold.

## 2.3 Generic smoothness — **REAL GAP, FIXABLE**

[Line 112](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md:112)

Hartshorne III.10.7 cannot justify the claimed conclusion in positive characteristic. Separability gives smoothness on a dense open subset of the source. It does not generally give smoothness of the entire geometric generic fiber.

For example, in characteristic \(p>2\), the map

\[
(x,y)\longmapsto x^p+y^2
\]

is generically separable, yet every geometric fiber is singular.

See [Vakil's discussion of generic smoothness in characteristic zero](https://math.stanford.edu/~vakil/0506-216/216class5152.pdf#page=7).

**The repair here is particularly clean.**

The normalization map \(H\to A\) is immersive, including at both branches of the node. Its Gauss map

\[
\gamma:H\longrightarrow\mathbb P^1
\]

is nonconstant. The two invariant differentials have no common zero and generate the canonical bundle, so

\[
\deg\gamma=\deg K_H=6.
\]

Consequently,

\[
\operatorname{Crit}(\Sigma_3)
=H\times_{\gamma}H\times_{\gamma}H.
\]

This is a curve, finite of degree 36 over each factor. Its image in the abelian surface has dimension at most one.

Therefore the geometric generic fiber is smooth. This proof works in the required positive characteristics.

## 2.4 Stein factorization, purity and \(6d\le8\) — PASS

[Lines 110–127](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md:110)

I specifically tried to break this chain. It holds after the generic-smoothness correction.

- The Stein surface is normal and integral because the source is normal and integral.
- The finite extension of function fields is separable.
- The target \(A\) is regular, so [Zariski–Nagata purity](https://stacks.math.columbia.edu/tag/0BJE) applies.
- Each fixed-\(z_3\) slice surjects onto the Stein surface.
- Over the generic point of any purported branch divisor, the translated twofold morphism is finite.
- Ramification of the intermediate DVR extension survives in the composite, including inseparability of the residue extension.
- The translation sweep forces the branch curve to be invariant under all of \(C_c+C_c=A\).

There is an even shorter argument using the critical locus above. A branch divisor on the normal Stein surface would have a two-dimensional inverse image in \(H^3\), generically contained in \(\operatorname{Crit}(\Sigma_3)\). That contradicts its dimension one.

The finite connected étale cover is then an isogeny after choosing an origin. This is the classical result referenced in [Mumford §18 and Milne's abelian-variety notes](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=62).

The lifted curve maps birationally onto \(C_c\). Its distinct kernel translates account for the entire pullback divisor. Thus

\[
8d=d^2(C')^2,
\qquad (C')^2=2p_a(C')-2\ge6.
\]

Hence \(6d\le8\), forcing \(d=1\).

**The core irreducibility argument is sound.** In fact, [Stein factorization](https://stacks.math.columbia.edu/tag/03H0) gives geometric connectedness of every fiber once \(d=1\).

## 2.5 Genus — **FALSE STATEMENT, CORRECT BOUND**

[Theorem 2.2(2)](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md:106)

The draft conflates two different curves.

Let

\[
D_t=\Sigma_2^*(t-C_c)\subset H^2,\qquad t\notin C_c.
\]

The intersection calculations are correct:

\[
D_t^2=64,\qquad D_tK_{H^2}=96,
\qquad p_a(D_t)=81.
\]

But \(\mathcal F_t\) is the pullback of the **normalization** of \(t-C_c\). It is generally not isomorphic to \(D_t\).

There is a stronger exact calculation. Pull back the normalization sequence of the nodal curve along the finite flat degree-eight map. This gives

\[
0\longrightarrow\mathcal O_{D_t}
\longrightarrow q_*\mathcal O_{\mathcal F_t}
\longrightarrow\mathcal O_{\Sigma_2^{-1}(t)}
\longrightarrow0.
\]

The last sheaf has length eight. Therefore

\[
\boxed{p_a(\mathcal F_t)=81-8=73.}
\]

In particular, the draft's claim that \(\mathcal F_t\) itself has arithmetic genus 81 is false.

Its weaker normalization bound \(g\le81\) survives, including for irreducible nonreduced fibers. The argument with \(D_t=mZ\) and adjunction on the reduced integral divisor \(Z\) works. The finite birational comparison of the reduced curves should be made explicit.

---

# 3. Uniform exceptional fibers

## 3.1 The EGA argument is repairable

[Proposition 3.1](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md:139)

There are four problems.

1. Normalizing the smooth affine family does not produce a projective family. Construct its projective closure and blow up the relative nodal section. The split tangent cone gives the simultaneous smooth resolution.
2. [EGA IV₃, Théorème 9.7.7](https://www.numdam.org/item/PMIHES_1966__28__5_0.pdf) uses **(i)** for geometric irreducibility. Part (iv) concerns geometric integrality.
3. EGA IV₃ 13.1.3 is upper semicontinuity of local fiber dimension. It is not the flattening-stratification theorem cited.
4. [Lachaud–Rolland, Theorem 2.1](https://arxiv.org/pdf/1405.3027#page=3) requires cumulative degree for arbitrary mixed-dimensional algebraic sets. Ordinary top-dimensional degree can miss isolated points.

The underlying finite-type reasoning is valid. The explicit parameter scheme over \(\mathbb Z[1/6]\) suffices. There is no moduli-stack difficulty and no need to impose primality of the group order within the parameter scheme.

Using \(\mathbb Z[1/2310]\) would exclude \(p=11\), so the draft's \(\mathbb Z[1/6]\) is preferable.

## 3.2 An explicit absolute constant is available immediately

The Gauss-map repair gives an elementary alternative to the entire constructibility argument.

Let \(T=\operatorname{Crit}(\Sigma_3)\), and let \(T_i\) be its reduced geometric irreducible components. On the normalization of \(T_i\), each of the three projections to \(H\) has the same degree \(r_i\), since their composites with \(\gamma\) coincide. Moreover,

\[
\sum_i r_i\le36.
\]

Each elliptic-coordinate map of a single summand then has degree \(2r_i\).

The parallelogram identity for degrees of maps into an elliptic curve implies

\[
\deg(f_1+f_2+f_3)
\le3\sum_{j=1}^3\deg f_j
=18r_i.
\]

If the image of \(T_i\) is a curve, choose a nonconstant elliptic coordinate of its image. There are at most \(18r_i n\) rational image points, by counting the fibers over \(E(\mathbb F_p)\). A constant image contributes at most one point.

Summing gives at most \(648n\) critical values. Every smooth fiber is geometrically connected, hence geometrically irreducible. Adding the at most \(2n\) points of \(C_c\) gives

\[
\boxed{\#\mathcal E_s(\mathbb F_p)\le650n\le1300(p+1).}
\]

Thus **\(C_{\rm exc}=1300\) is a valid conservative explicit constant** by this argument.

No resultant elimination is required.

---

# 4. Artin–Schreier and the analytic chain

## 4.1 Pole argument — PASS

[Lines 162–170](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md:162)

The key observation is correct. Outside \(C_c\), two coordinates cannot simultaneously lie at infinity. Therefore a pole contributed by the third coordinate cannot be canceled by another summand.

The degree-eight projection bound controls \(e_w\). At least one of \(\eta_1+\eta_2,\eta_1-\eta_2\) is nonzero whenever the \(y\)-twist is nontrivial.

The chosen pole has order \(2e_w\) or \(3e_w\), with \(e_w\le8\). No prime \(p\ge11\) divides such an order.

The Bombieri constant

\[
160+48+144=352
\]

is justified by the standard [Bombieri estimate](https://www.mdpi.com/2227-7390/4/2/32). The normalization and boundary errors are conservative, subject to the curve distinction corrected above.

## 4.2 Sixth moment — PASS

The Parseval identity in [Proposition 4.1](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md:176) is correct.

The good fibers contribute

\[
O(p^2)\,O(p)=O(p^3),
\]

and the exceptional fibers contribute

\[
O(p)\,O(p^2)=O(p^3).
\]

The external Parseval factor \(n^2\) gives \(O(p^5)\).

I checked the quoted numerical inequalities for \(p\ge100\). They are sufficient.

## 4.3 Fourier coefficients — PASS for the bounds, FAIL for the claimed limits

The tangent identity is correct:

\[
c_\alpha=\frac{i}{n}\tan(\pi\alpha/n).
\]

The integral estimate gives

\[
\|c\|_{6/5}\le 7^{5/6}\frac2\pi
=3.2220219\ldots<3.25.
\]

The weaker \(\|d\|_{6/5}\le11\) estimate also works.

However, the two reported asymptotic limits are wrong. Writing \(M=(n-1)/2\), the exact second coefficient formula is

\[
d_\alpha=
\frac{(-1)^{M+\alpha}\sec(\pi\alpha/n)-1}{n}.
\]

Both coefficient sequences have the same limiting norm:

\[
\boxed{
\lim_{n\to\infty}\|c\|_{6/5}
=\lim_{n\to\infty}\|d\|_{6/5}
=\frac2\pi
\left[2(1-2^{-6/5})\zeta(6/5)\right]^{5/6}
=2.9572047444\ldots
}
\]

Its square is \(8.7450599006\ldots\).

The script evaluates finite samples at \(n=100003\) and \(n=10007\), respectively. It mistakes very slow convergence for an exact limit.

This invalidates the claimed concrete numerical derivation using \(7.1564\).

## 4.4 Hölder and completion — PASS with minor hypotheses missing

The exponent calculation is correct:

\[
\|d\otimes d\|_{6/5}=\|d\|_{6/5}^2,
\qquad
M_6^{1/6}=O(p^{5/6}).
\]

There is genuinely no logarithm in the complete minimum-representative bound via this approach.

The literal even-\(y\) calculation is also correct. It can be simplified substantially by using

\[
w(0)=0,\qquad w(y)=(-1)^y\quad(y\ne0).
\]

Its Fourier coefficients are the same tangent formula with modulus \(p\), giving \(\ell^1\)-norm \(O(\log p)\). This removes the ramp and truncation argument completely for asymptotic purposes.

Two cited Lean lemmas have omitted hypotheses:

- [The ramp lemma](/home/futurepaul/.t3/projects/rhofloor/RhoFloor/SecpU3Ptf2Floor.lean:3925) requires \(8L\le p\).
- [The sharp interval lemma](/home/futurepaul/.t3/projects/rhofloor/RhoFloor/FixedGenWeilTransferFloor.lean:1767) requires \(|I|\le p/2\).

The latter is repaired by complementing long intervals and adding the complete sum. The former disappears with the simplified parity expansion.

---

# 5. Sign-rank and the meaning of `lsb(k)`

## 5.1 The BIP-340 terminology is incorrect

[Definitions at lines 16–18](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md:16)

The literal parity of the original secret scalar is **not a function of its \(x\)-coordinate**.

For odd \(n\),

\[
x(kG)=x((n-k)G),\qquad
(-1)^{n-k}=-(-1)^k.
\]

There are two legitimate functions under consideration:

- Parity of the smaller scalar representative, \(\min(k,n-k)\).
- Parity of the scalar corresponding to the point with even \(y\).

[BIP-340 explicitly chooses the even-\(y\) lift and acknowledges that each public key has two secret-key representatives](https://github.com/bitcoin/bips/blob/master/bip-0340.mediawiki#public-key-generation).

The second function matches that canonicalization. The first is a different mathematical convention.

An explicit counterexample is \(E:y^2=x^3+5x+1\) over \(\mathbb F_{11}\), with \(n=11\) and \(G=(0,1)\). At \(x=0\),

\[
k_{\rm ev}=10,\qquad \min(k_{\rm ev},n-k_{\rm ev})=1.
\]

The two signs are opposite.

The draft's mathematical definitions are meaningful. The BIP-340 label must be changed.

## 5.2 Partial-to-total Forster transfer — PASS

I inspected the actual [Lean transfer theorem](/home/futurepaul/.t3/projects/rhofloor/RhoFloor/BezoutSchatten4LsbFloor.lean:2586).

It handles arbitrary outputs on invalid inputs correctly using the validity mask

\[
D=2\mathbf1_V-1=\chi(f(x)).
\]

The key inequality is

\[
\operatorname{signRank}(S_F)
\ge\frac{\sqrt{XY}}{2\|M_V\|+\|D\|}.
\]

This follows from the isotropic Forster realization, applying the mask identity to squared inner products and bounding the mask contribution using tensor squares.

The argument does not assume a small operator norm for the arbitrary total extension.

The Gram computation and shifted-cubic character estimates are legitimate. The validity-mask estimates are also explicitly present in [FixedGenWeilTransferFloor.lean:5073](/home/futurepaul/.t3/projects/rhofloor/RhoFloor/FixedGenWeilTransferFloor.lean:5073).

With the proposed

\[
Y\asymp p^{1/12}(\log p)^{-\kappa/2},
\]

the Gershgorin requirement is exactly

\[
Y^2p^{5/6}(\log p)^\kappa\ll p.
\]

Thus the \(1/24\) exponent follows correctly.

## 5.3 Threshold-circuit conclusions — PASS asymptotically

The [actual partial threshold theorem](/home/futurepaul/.t3/projects/rhofloor/RhoFloor/MurogaThrThrFloor.lean:1977) includes a bias term and requires both signs to occur. Those conditions follow asymptotically from the same operator-norm estimate and positive density of valid points.

The staircase loss is \(O(\log Y)\), as claimed.

One finite inequality is false. The repository's [definition of `murogaWeightBound`](/home/futurepaul/.t3/projects/rhofloor/RhoFloor/MurogaThrThrFloor.lean:333) gives

\[
\operatorname{murogaWeightBound}(3)=6>3^{3/2}.
\]

Use the actual bound \(s(s+1)^{(s+1)/2}/2^s\), or simply \(s^{O(s)}\). The asymptotic unrestricted-gate conclusion survives.

## 5.4 Anomalous curves — theorem PASS, explanation FAIL

Nothing in the corrected argument requires \(n\ne p\).

But [line 40](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md:40) and [MORNING_BRIEF.md:48](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/MORNING_BRIEF.md:48) give an invalid explanation.

- An \(O(\log p)\)-depth implementation does not prove a depth-two impossibility.
- The circuit result concerns the specified \(x\)-bit input. It does not prove the same lower bound when all \(y\)-bits are supplied.
- A changed coordinate system changes the shifted-pair problem. The original algebraic curve \(C_c\) does not literally become a coset line.
- The distinction between canonical and noncanonical lifts matters, as [Robert's notes explain](https://www.math.u-bordeaux.fr/~damienrobert/pro/publications/slides/2024-01-PQTLS-infinitesimal_pairings.pdf#page=19).

Even the blanket assertion that the linear-coordinate correlation is \(\Theta(p)\) needs qualification. For representative parity and shift \(h\), excluding zero endpoints, the exact sum is

\[
(-1)^h(p-2h).
\]

At \(h=(p-1)/2\), its absolute value is one.

---

# 6. Independent verification-script audit

I ran [exp6_adversarial_FUV_audit.py](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/exp6_adversarial_FUV_audit.py) with bytecode generation disabled.

I additionally reconstructed the threefold counts with integer convolutions, independently of FFT rounding, on all seven selected curves at \(c=7\).

| Check | Result |
|---|---:|
| Generic affine fiber counts independently verified | 671,480 |
| Disagreements with FFT counts | 0 |
| Largest normalized deviation at \(c=7\) | 13.14 |
| Generic counts checked in additional all-shifts scan | 6,256,416 |
| Largest normalized deviation in that scan | 14.41 |
| Small prime-order curves checked for parity-lift identities | 145 |
| Anomalous curves among those | 46 |

The computations are reproducible. The conclusions drawn from them are overstated.

### Definite counterexample to \(C_{\rm exc}=1\)

On the script's own \(p=67\), \(a=0\), \(b=7\), \(c=7\) example,

\[
|S_c|=96,\qquad
|C_c(\mathbb F_{67})|=97.
\]

The exceptional set contains \(C_c\) by definition. Therefore

\[
97>68=p+1.
\]

**The claimed empirical \(C_{\rm exc}=1\) is mathematically impossible even on the reported data.**

Additional issues:

- Point-count deviations do not determine geometric irreducibility.
- The script's \(1.8p\) candidate threshold actually produces thousands of candidates on some small curves.
- Its all-shifts loop checks unsigned sixth moments and QR-weighted convolution, rather than performing geometric decomposition.
- Its numerical sign-rank table uses incorrect asymptotic Fourier constants and approximate numerical margins.
- The earlier [weighted Lean theorem](/home/futurepaul/.t3/projects/rhofloor/RhoFloor/FixedGenWeilTransferFloor.lean:8016) already concludes lower bounds for ordinary Boolean extensions. The weights occur inside the proof, so the claim of a first lower bound for the underlying Boolean function is misleading.

The concrete table should be withdrawn and recomputed.

---

# 7. Secondary frontier — two independently fatal errors

These errors affect §6, independently of the primary theorem.

### Missing factor in the filtered second moment

[Line 272](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md:272) is missing a factor \(1/L\) in its off-diagonal contribution.

The coefficient must be

\[
\frac{2}{nL}\left(1-\frac dL\right).
\]

The companion [exp5 implementation already uses the correct coefficient](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/exp5_coarse_to_fine_tuner.py:128).

I reproduced an explicit numerical counterexample to the printed inequality on \(p=139\), \(E:y^2=x^3+2\), \(G=(3,53)\), \(n=163\), \(c=7\), \(L=32\), with its QR weight.

The printed right-hand side is approximately \(-0.1733711\). The left-hand side is approximately \(0.0078550\).

### False character-sheaf obstruction

As shown in §1 of this report, the exact character \(e_n(\alpha d)\) has a bounded-conductor Lang sheaf.

Furthermore, the brief incorrectly identifies \((-1)^d\) with that character. For the script's \(\alpha_*=(n-1)/2\), the actual phase is

\[
e_n(\alpha_*d)=(-1)^d e^{-\pi i d/n}.
\]

The distinction matters in a complete sum.

**Delete the asserted impossibility of further progress with one-dimensional geometry.**

---

# 8. December 2026 literature assessment

I searched the live web, arXiv, Hexagon and relevant GitHub materials.

| Source | Relevance |
|---|---|
| [Shparlinski–Voloch, Generators of elliptic curves over finite fields, Theorem 1](https://www.math.canterbury.ac.nz/~f.voloch/Pdfs/EC-Generators.pdf#page=3) | Very close geometric precedent. Uses simultaneous shifted cubic square roots and character sums on an abelian variety. |
| [Farashahi et al., Indifferentiable Deterministic Hashing](https://www.normalesup.org/~tibouchi/papers/welldistributed.pdf#page=8) | Explicit unramified Artin-character construction and curve character-sum bounds underlying the stronger argument. |
| [Kohel–Shparlinski](https://www.i2m.univ-amu.fr/perso/david.kohel/pub/character.pdf) | Classical mixed exponential sums involving elliptic group characters. |
| [Bulgaru, Hexagon 2612.01188](https://hexagonmath.org/pdf/2612.01188v1) | Parity constraints and sign-rank for filtered addition tables. Different input matrices and quantifiers. |
| [Sulmone's ECDLP barriers](https://raw.githubusercontent.com/sulmone/ai-research/main/ecdlp-barriers/README.md) and [every-curve results](https://raw.githubusercontent.com/sulmone/ai-research/main/ecdlp-every-curve/README.md) | Counting reductions and model-specific parity obstructions. No matching fixed-generator bit-split theorem located. |
| [Bourgain–Glibichuk–Konyagin](https://www.cambridge.org/core/journals/journal-of-the-london-mathematical-society/article/abs/estimates-for-the-number-of-sums-and-products-and-for-exponential-sums-in-fields-of-prime-order/8241A5A73C7EBEB2B43CE669C54F75F9) | Sum-product and exponential-sum techniques in prime fields. |
| [Lange–Winterhof's interpolation publications](https://dblp.org/pid/71/2490.html) | Related computational representations, with different lower-bound models. |

An important bibliographic correction: Bulgaru's paper is **Hexagon 2612.01188**. [arXiv:2612.01188](https://arxiv.org/abs/2612.01188) is an unrelated condensed-matter paper.

I found no exact published match for the stated fixed-generator, shifted-abscissa parity correlation together with the arbitrary-extension bit-split sign-rank theorem.

That is evidence for possible novelty of the application. It does not establish priority. The classical character-sum precedents substantially weaken any claim that the analytic cancellation itself required a new sixth-moment breakthrough.

---

# 9. Final assessment of the morning brief

[MORNING_BRIEF.md](/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/MORNING_BRIEF.md) needs substantial revision before circulation.

| Claim | Referee finding |
|---|---|
| Main asymptotic cancellation | **Survives** |
| Main sign-rank and threshold consequences | **Survive** |
| Complete, self-contained proof | **False as written** |
| Generic geometric irreducibility | **Correct after repair** |
| Arithmetic genus 81 for the actual fiber | **False** |
| Uniform exceptional constant exists | **Correct** |
| Empirical \(C_{\rm exc}=1\) | **Refuted** |
| Exact Fourier constants | **Refuted** |
| Concrete numerical table | **Uncertified** |
| BIP-340 identification | **Incorrect** |
| Anomalous-curve explanation | **Unsupported** |
| Character-sheaf obstruction | **False** |
| One-dimensional exponent ceiling | **False** |
| Established novelty | **Unverified** |

## Bottom line

**FIXABLE GAP for the submitted primary proof.**

The Stein-factorization and intersection-theoretic argument is genuinely promising. Its main defect has a short repair through the Gauss map, which simultaneously supplies an explicit exceptional-fiber bound.

The more consequential finding is the direct Lang-character argument. It appears to establish **square-root cancellation up to logarithms and fixed-generator sign-rank \(\Omega(p^{1/8}/\operatorname{polylog}p)\)** using the original one-dimensional curve.

I recommend prioritizing an independent review of that stronger argument before pursuing either of the two research paths proposed in the morning brief.
