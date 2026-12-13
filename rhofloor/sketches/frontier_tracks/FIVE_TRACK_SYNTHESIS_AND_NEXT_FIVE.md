# Five tracks, one rim, five fences

**For Paul Miller · 13 December 2026 · Research decision memo**

**My first bet is Track 8.** Try to erase every cubic wire in a Boolean matrix multiplier while saving a large, exact copy of matrix multiplication. There is a short proof candidate below. **My first Bitcoin bet is Track 6.** Weight the scalar bit by how far it sits from a sign change. The resulting calculation projects a conditional sign-rank floor above 37 million for the even-$y$ convention. The needed curve estimate is still an explicit hypothesis.

The unifying question is **what has to stay the same when we change our view?** Think of inspecting a bridge from photographs. Each photograph can show something that looks like a sound joint. The rivets have to line up across photographs. Here the rivet can be a scalar label, a reused wire, a margin, or a common proof line. The most useful counterexamples are cheap objects that pass every test in the proposed view. A good next experiment forces two views to share something the cheap object cannot freely replace.

**Quick vocabulary.** Sign-rank is the smallest real matrix rank that gets the signs right. A threshold gate compares a weighted sum with a cutoff. A branch is a formula selected by a routing rule. Tensor rank here counts products of a left linear form and a right linear form needed to produce all outputs together.

**Scope.** For a prime-order group of size $n$, the motivating classical Pollard rho time scale is $\sqrt n$, roughly $2^{128}$ on secp256k1. Sign-rank, number of rational branches, circuit gates, and length of a proof have different units. Even a branch bound above $2^{128}$ needs a separate simulation and cost theorem before it says anything about running time. None of these results establishes a general ECDLP time lower bound, security of a curve, or $P\ne NP$.

**Evidence key.** “Lean” refers to the declarations and the recorded Lean 4.36.0 audits in the [first](../../RhoFloor/Frontier/TRACK1_LEAN_STATUS.md), [second](../../RhoFloor/Frontier/TRACK2_LEAN_STATUS.md), [third](../../RhoFloor/Frontier/TRACK3_LEAN_STATUS.md), [fourth](../../RhoFloor/Frontier/TRACK4_LEAN_STATUS.md) and [fifth](../../RhoFloor/Frontier/TRACK5_LEAN_STATUS.md) status reports. They report 27,870 lines combined, no proof holes, custom axioms or `native_decide`. I checked statements against source and ran the five appendix tests. I did not rebuild Lean. A checked implication still needs its hypotheses. “Sketch,” “candidate” and “experiment” below flag separate evidence. The literature checks identify close results and differences in scope through this date. They cannot certify priority.

## 1 · The sealed rim

### 1. Which bit, and which split?

**Lean.** On a graph $y=f(x)$, the score $1/2-(y-f(x))^2$ uses only three separable terms. On the curve replace $y$ with $y^2$ and $f$ with the cubic, using canonical field residues before real comparison. Thus even the whole validity test has sign-rank at most three across $x\mid y$. Worse, the sign of the low scalar bit on valid uncompressed points factors as the even-lift sign of $x$ times the parity sign of $y$. This gives a **rank-one total extension**. A sparse validity mask also defeats the direct unweighted Forster route. See [`partialFunction_graph_signRank_le_three` through `uncompressed_xy_lsb_total_extension_signRank_eq_one`](../../RhoFloor/Frontier/Track1.lean#L7500).

The opposite failure occurs in the Teichmüller lift to arithmetic modulo $p^2$. Interpolating $(t^p-t)/p\bmod p$ on canonical representatives costs degree at least $p-1$ [`fermatQuotient_poly_degree_ge`](../../RhoFloor/Frontier/Track1.lean#L7861). Even a single-point indicator costs $p-1$ by `zmod_kronecker_indicator_degree_ge`. A character-sum complexity factor (the conductor) as large as $\sqrt p$ already makes a conductor-times-$\sqrt p$ estimate trivial. [The anomalous case](../../RhoFloor/Frontier/Track1.lean#L8116) illustrates the danger when a linear observable exposes the scalar. On a good curve we still have to prove what extra information distinguishes that case. This rules out a specific low-degree shortcut. It leaves other representations open.

**What survives.** Split the *bits of $x$*. [`secp256k1_langSheaf_floors`](../../RhoFloor/Frontier/Track1.lean#L4727) checks the following conditional reductions. Each row gives the low/high bit split for sign-rank, then the one for the threshold bounds. The last column counts bottom gates under a real top threshold.

| Scalar representative | Splits | Sign-rank ≥ | Integer top weight sum ≥ | Gates ≥ |
|---|---|---:|---:|---:|
| Smaller of $k,n-k$ | 202/53, 203/52 | 23,903,366 | 1,450,805 | 15 |
| Even-$y$ lift, as in BIP-340 | 209/46, 210/45 | 2,145,761 | 148,995 | 13 |

[`compressedKey_inherits_gEv_floors`](../../RhoFloor/Frontier/Track1.lean#L7317) fixes the extra parity bit on either side. The old bounds use explicit character-sum estimates. Section 3 separates what can be improved now from what still needs proving.

### 2. The right curve with the wrong labels

**Lean.** On $y^2=x^3+7$ over $\mathbb F_{211}$, $G=(3,33)$ has order 199. The single fractional-linear function $(t+190)/(7t+147)$ sends $x(kG)$ to $k$ for $21,55,108,127,136,147,154,158$. This kills a universal $7D$ cap on a single degree-$D$ bucket. All 15 formal constraints are independent, yet evaluation drops the relevant rank to 2 out of 3. A control gives 3 out of 3. [Eight-point witness and rank drop](../../RhoFloor/Frontier/Track2.lean#L3206).

On the same curve ten lines pass all 21 doubling tests between three left and seven right buckets, with 42 distinct endpoints and distinct outputs. The first label is 94 where the true scalar is 71. Doubling has rank 18 of 20. Adding forward and reverse $+G$ edges on fresh points gives **full rank 20 of 20 and a unique fake answer**. See [`wall2_curve_only_K37_witness`](../../RhoFloor/Frontier/Track2.lean#L3433) and [`wall2_coupled_red_blue_full_rank_20`](../../RhoFloor/Frontier/Track2.lean#L3658).

**What survives.** With an $x$-only router and exact recovery on all nonzero scalars, the [routed rational and polynomial bank theorems](../../RhoFloor/Frontier/Track2.lean#L793) give $n-1\le6BD$ and $n-1\le3BD$ respectively, with nonzero trace polynomial on used buckets. Here $B$ counts branches and $D$ bounds degree. On a shared polynomial wire $A(x)+yC(x)$ with $\deg A\ge1$, `shared_poly_wire_trace_ne_zero_auto` supplies the exclusion. At $B=2^{160}$ the corresponding secp256k1 degree floors exceed $2^{93}$ and $2^{94}$. The [transition counts](track2_hybrid_plucker/phase2_coupled_orbits_and_k37/PHASE2_SKETCH.md) force patterns under their multiplicity assumptions. The affine doubling and shift thresholds near 151.28 and 151.88 bits **force** a biclique. Turning this into a bound on $B$ still requires **excluding** the truly labelled pattern.

### 3. A single quadratic is cheap. Reuse changes the question.

**Lean.** With XOR free, the cost measure MC counts ANDs. Pair off variables in the polar form, the part measuring how two input changes interact. [`dickson_single_output_mc_le_half` and its converse in the degree-two model](../../RhoFloor/Frontier/Track3Bridge.lean#L4067) give exact cost half the polar rank there, at most $\lfloor n/2\rfloor$ for one quadratic on $n$ bits. The construction is also an unrestricted upper bound.

Even two quadratics can produce a new rank-two direction [`idempotence_deg2_times_deg2_new_quad_witness`](../../RhoFloor/Frontier/Track3Bridge.lean#L4248). One shared variable already makes $(x_0x_1)(x_1x_2)$ cubic. More seriously, two cubic operands can multiply back to $x_0x_1+x_2x_3$, a rank-four quadratic outside their span plus affine functions. The ability to use $x^2=x$ breaks the quadratic gate argument. And $(x_0+x_2)(x_1+x_3)$ shows that a mixed AND can pay for **two** cross terms. [`cubic_idempotence_breaks_deg2_annihilator_wall` and `single_and_cross_rank_two_witness`](../../RhoFloor/Frontier/Track3Bridge.lean#L4320). This last obstruction is local. Global cancellation may impose extra costs.

**What survives.** Charge all outputs to the same list of gates, with semantic degree at most two at every wire. The tensor-rank transfer in §2 is then exact as an inequality, at arbitrary depth.

### 4. The camera can miss a majority

Call a point safe if it has positive dot product with every point opposite it. A camera returns an extreme point along its direction. The task is to find an endpoint of a negative pair.

| Lean obstruction | What fails |
|---|---|
| [Centered simplex and mutually unbiased bases](../../RhoFloor/Frontier/Track4.lean#L2097) | Over 54.67% negative at $q=8,M=72$. Every singular axis and its stated height tilts pick safe points. Class-symmetric mean and specified multiplicative-weight updates stay trapped (`thm1_meancam_and_mwu_trapped`). Adaptive algorithms outside these rules remain open. |
| [`thm2_oblivious_bank_exp_lower_bound`](../../RhoFloor/Frontier/Track4.lean#L3789) | For the stated dimensions, a fixed bank needs at least $\exp(9\sqrt{R-3}/32)/(8(R-3))$ directions. The expression is $2^{\Theta(\sqrt R)}$. The theorem supplies a lower bound only. |
| [`prop3_exact_gap_separation` through `prop3_concrete_g5_witnesses`](../../RhoFloor/Frontier/Track4.lean#L4129) | Acceptance 100% versus 50%, regular top weights and positive-definite covariance. Step 350,000 erases the gap. Both 250,000 and 800,000 preserve it. The position of the threshold matters. |
| [`wall4_concrete_d64_mvee_barriers`](../../RhoFloor/Frontier/Track4.lean#L4993) | Even with over 59.6% or 81.1% negatives, hidden points sit strictly inside both the origin-centered and lifted affine minimum-volume enclosing ellipsoids (MVEE). Contacts alone miss them. |
| [`wall5_frobenius_sign_rank_real_wall`](../../RhoFloor/Frontier/Track4.lean#L5603) | $j-i+1/2$ gets all signs of a $4\times4$ triangular sign matrix right in rank two. Every real rank-at-most-two approximation has squared error at least 2 against squared norm 16. Thus $\epsilon\ge1/\sqrt8>1/3$ and the Act II exponent $1-\log_2(1+3\epsilon)$ is negative. |

This last example blocks a direct conversion from sign agreement to the required numerical accuracy. The [Act II arithmetic tensor paper](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2579) also has a cosine comparison with its own loss. The example leaves that separate question open.

### 5. Cheap circuits can look tangled

**Lean.** The acyclic binary inner product $IP_h$ uses $h$ ANDs. Its bit matrix has rational rank $2^h-1$ and binary rank $h$. The Walsh sign matrix has rational rank $2^h$. [`acyclic_ip_raw_rank_wall`](../../RhoFloor/Frontier/Track5.lean#L4749) kills raw rank gaps. The Boolean degree moment at a one counts downward flips, and [its minimum on inner product is two](../../RhoFloor/Frontier/Track5.lean#L5178). A tree with the same bit shadow as $x_0$ can have integer-lift moment $1-2^d$ [`acyclic_dipole_tree_wall`](../../RhoFloor/Frontier/Track5.lean#L5343). Neither statistic prices reuse.

**Read the quantifier in [`seam_conservation_cover`](../../RhoFloor/Frontier/Track5.lean#L954) carefully.** A sheet is where a linear clause fails. If the axioms avoid all solutions over the larger field $K$, each such solution must first appear in a leak at an inference, outside both parent sheets. The cover here is by inference leaks. Dropping $K$-soundness lets contradictory Boolean units $x_1=0,1$ absorb $(\omega,0)$ for $x_0^2+x_0+1=0$ in $\mathbb F_4$. A tiny proof can split eight solutions across three disjoint leaks of sizes 2, 2 and 4. Here the Lean statements correct the status table’s description of axiom sheets. See [`non_ksound_breaks_seam_conservation` and the inference counterexample](../../RhoFloor/Frontier/Track5.lean#L4778).

**A fixed microscope also fails.** Write $u_i=X_i^2+X_i$. For $f=X_0X_1$, $f^2+u_0u_1$ has mixed Hasse derivative one but zero $u_0u_1$ coefficient in the canonical expansion. For any fixed cutoff $k$, $f^2+u_0^{2k+1}$ looks like the square through all orders below $k$ at Boolean points and is a nonsquare. [`thm6_q12_cancellation_wall` and `thm6_jet_cutoff_blindness_wall`](../../RhoFloor/Frontier/Track5.lean#L5401).

**Different evidence in Phase 2.** [Exhaustive small controls](track5_ghosts_resxor_tensor/phase2_ac02_frege_and_multicut/PHASE2_SKETCH.md) show a cheap two-round $\chi$ blender at 12 bits scoring 32 and 15 on minimum balanced two- and three-way ranks, against 17 and 10 for the Hamiltonian-cycle example. This is a natural-proofs warning about easy functions passing the test. It establishes neither an asymptotic barrier nor a pseudorandomness assumption. Separately, [`universal_expander_ceiling_at_cong_le_one`](../../RhoFloor/Cat0TrivalentTransfers.lean#L413) formalizes a comparison given routing and star bounds. A one-bit expander routes the static demand at $O(N\log N)$ total cost in that setup. One fixed placement cannot charge again for later incompatible uses. The ceiling depends on the normalization and routing hypotheses.

## 2 · Where the mathematics actually joins

### 1 ↔ 2 · Can a global randomness test rule out a truly labelled $K_{3,7}$?

**No direct implication.** Track 1 averages over $x,x+c,\ldots$ in $\mathbb F_p$. Track 2 fixes $P,P+sG$ or $P,2P$ and lets a router choose branches. Field addition in $x$, scalar addition modulo $n$, and XOR on the encoding give three different cubes. Even the right bit everywhere supplies only one of the 256 scalar bits.

There is a quantitative mismatch. Changing $t$ values of a function bounded by one changes $U^3$ to the eighth power by at most $16t/p$, by expanding the difference at eight corners. This sensitivity calculation explains why a small norm tolerates local exceptions. It makes no assertion that one can edit a genuine curve. Even with full scalar characters, inserting
$$
{\bf1}_{k_2-k_1=s}=n^{-1}\sum_\alpha e_n(\alpha(k_2-k_1-s))
$$
and bounding frequencies separately spends order $\sqrt p$ on the nonzero frequencies. For a fixed nonzero $x$ difference, [`abel_jacobi_shift_x_mobius_cap_le_four`](../../RhoFloor/Frontier/Track2.lean#L2170) already gives **four** via the Semaev addition polynomial. This is the type of cap packaged as `shift_fiber_le_four` in Track 1 once coordinates are identified. The [Gowers scout](track1_lsb_signrank/phase2_gowers_ud_and_ptfd/PHASE2_MORNING_SUMMARY.md) and [Fouvry–Kowalski–Michel](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/an-inverse-theorem-for-gowers-norms-of-trace-functions-over-fp/F7DED493ECE088D3AF98002AE789C3FE) motivate global tests. Track 7 instead counts how often one **common scalar sequence** creates a collision.

### 1 ↔ 4 · Same threshold, two different jobs

Track 1 asks how strongly one gate can agree with a weighted target. After a bit split, a linear threshold is a staircase after sorting. [`partial_thrOfLTF_weightSum_biasAware`](../../RhoFloor/Frontier/Track1.lean#L3589) charges the staircase norm and the witness bias. For $d$ blocks, [`majOfRealPTFD_lower_of_boxDNorm`](../../RhoFloor/Frontier/Track1.lean#L6187) pays for discretizing the bottom real polynomial threshold, with a logarithmic cost in the integer weight bound for the $D$ features. A small box norm alone does not yield a large bound for arbitrary real quadratic thresholds at 256 bits.

Track 4 asks if an algorithm can expose a bad pair quickly enough to distinguish or count satisfying inputs. For two zero-mean clouds with second moment $P/k$ on the same $k$-plane, the normalized horizontal dot product has variance $1/k$. More than half negative after lifting to height $c_g$ and radius $r_g$ forces $c_g^2/r_g^2<1/\sqrt k$ by Cantelli. Parseval gives a peak at least $r_g/\sqrt k$ in absolute value. Against safe projections bounded by $r_s/\sqrt d$, hiding forces $d<k+\sqrt k$. Under the flat-shell condition $(c_s/r_s)(c_g/r_g)\ge1/\sqrt k$, the safe radius is smaller. [`svd_mvee_parseval_cantelli_duality`](../../RhoFloor/Frontier/Track4.lean#L5255) spells out the assumptions.

A Gaussian direction tests yet another thing. Mean width averages the largest projection. Exposure asks which set won. The [same simulation](track4_williams_thr/phase3_john_ellipsoid_barrier/PHASE3_SKETCH.md) found 80.35% exposure on one construction and 2.38% on another. An average width gap needs a tail argument to become an algorithm. The common lesson is to keep the **mass close to threshold** in the calculation. Track 6 discounts it. Track 9 deliberately moves the threshold past the decoys.

### 1 ↔ evtrapper · Two independent opportunities

The [audit](evtrapper_secp256k1notes_audit/AUDIT.md) and [cubic note, §2.2](https://evtrapper.com/secp256k1notes/secp256k1_cubic_exclusion.pdf) suggest an elementary route to [`HasLangSheafGenus4Bound`](../../RhoFloor/Frontier/Track1.lean#L2148). On secp256k1 put $D(Y)=Y^p-Y$, $H(Y)=Y^3+7$ and use
$$
U_z(Y)=H(Y)(H(Y)^{(p-1)/2}+1)^2-(z+Y^p+Y)D(Y)^2,\qquad
B_z(S)=D(S)^2-H(z).
$$
$U_z$ clears the denominator in $x(\mathrm{Frob}(P)-P)=z$. $B_z$ records an additive cover of the ordinate. **Use separate root variables.** The existence checks in the [audit code](evtrapper_secp256k1notes_audit/audit_evtrapper.py#L360) explain why equating the two variables would be a mistake. A cleared polynomial alone has extra roots, including twist artifacts.

A possible Lean order of work is as follows.

1. Specialize [`PrimeWeierstrassFixedGen`](../../RhoFloor/FixedGenWeilTransferFloor.lean#L5260) to an actual group enumeration $P=kG$. Its abstract symmetry and fiber data alone do not identify Lang characters with scalar labels. Prove the cleared identities away from poles, strip fixed factors, restore signs, count ramification and infinity.
2. Use $z_i=r^p-r+s_i$ for arbitrary shifts $\{0,c\}$, $c\ne0$. Build the signed fibers, including scalar and coordinate twists. Prove nontriviality by separating the two sign changes and checking pole orders for the additive characters. Eight consecutive shifts alone would leave a quantifier gap.
3. Establish Bombieri–Stepanov counts on the twists over sufficiently large extension multiples. Derive the trace/power-sum identity with all main terms and punctures accounted for. A bound on the sum controls individual roots by simultaneous alignment of their phases only after proving the surviving dominant contributions have positive multiplicities, with no canceling poles.
4. Prove the actual degree budget. The two-lifted-point estimate needs $14\sqrt p$, $12\sqrt p$, or $6\sqrt p+2$ according to the twist. The one-point estimate needs $4$ or $3$ times $\sqrt p$. [Four shifts](../../RhoFloor/Frontier/Track1.lean#L6807) require a separate $104,96,72$ analysis and the last case has $+8$. The polynomial identities are a first deliverable. The descent and sharp constants are the long job. Published hashes do not enable a local replay of the external Lean proof.

Independently, the [monograph, §§58.2–3 and 64.4](https://evtrapper.com/secp256k1) uses a modulated Jackson kernel $R_q$. At width 256 the audit finds Fourier absolute sum about 4.496 versus roughly 113 for raw parity, with mean square about 0.99766. Those costs multiply at every shift. For opposite lifts, first take $(R_q(t)-R_q(-t))/2$ and recheck its mass and pointwise minorant, especially at zero. For a **literal** $U^d(g)$ estimate, a replacement $T$ bounded by one costs at most $2^d\mathbb E|g-T|$ in the $2^d$-th power by telescoping. Box averages need their own marginals. For a sign lower bound we can choose the witness directly. That distinction makes Track 6 much simpler.

### 3 ↔ 5 ↔ Acts I and II · Which information survives a change of arithmetic?

In [Track 3](../../RhoFloor/Frontier/Track3Bridge.lean#L3318), `deg2_product_dichotomy` and `deg2_program_polarForm_span` let one replace each new quadratic direction by an affine product modulo earlier signals. The two mixed terms per AND are shared across every output. Thus `deg2_mc_f2mm_ge_half_tensor_rank` gives
$$
R_{\mathbb F_2}(\mathrm{MM}_n)\le 2m.
$$
[Act I, November 24](https://github.com/openai/math/blob/main/lean/docs/379.md) supplies the external exponent $9/4$ over every field. A rank-$r$ decomposition tensored $j$ times has rank at most $r^j$ at side $n^j$, hence $r\ge n^{9/4}$ for $n\ge2$ by the exponent definition. See [Corollary 1.2](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/consequences.tex#L338). This gives $\lceil n^{9/4}/2\rceil$ ANDs in this restricted Boolean model. The local `deg2_mc_f2mm_of_tensor_rank_lb` accepts a rank lower bound as input. A Lean import identifying the two rank definitions remains to be made.

[Act II, December 11–12](https://github.com/openai/math/blob/main/history.md) and the [local bridge report](openai_euclidean_tensors/BRIDGE_REPORT.md) explain a stronger comparison for shared-label tensors. In Act I a shared bit at sites $S$ costs the normalized mean width $\sqrt{2\pi}\,\mathbb E_g\max_{s\in S}\langle g,s\rangle$ for standard Gaussian $g$. The placement is Euclidean even when the entries are binary. In Act II the pure mod-two specialization for these targets preserves this price floor for every integer lift. A camera samples the same support function, but needs to identify a winner. [`even_4d_ghost_rank_rigidity`](../../RhoFloor/Frontier/Track5.lean#L4436) proves a particularly transparent case. A nonzero binary minor stays odd in every integer lift $Y+2G$, so rational rank cannot fall below binary rank. This is one matrix cut. It neither equates tensor ranks nor prices a Boolean computation. Track 4 shows precisely why a real sign replacement loses even that guarantee.

Track 5 can also see where Track 3 loses information. In the unique expansion $C=\sum g_\gamma u^\gamma$ with multilinear coefficients, [`hasse_2mm_mixed_curvature_curl`](../../RhoFloor/Frontier/Track5.lean#L3923) gives $\Delta_{ij}g_0+\Delta_jg_i+\Delta_i g_j+g_{ij}$ at a Boolean point. Different histories can cancel one term. Track 8 works with the dimension of **all** cubic Boolean parts of the shared wires. This quantity is independent of the chosen formal lift.

### 2 ↔ 3 ↔ 5 · Find what survives restriction

[`crossRatioMatrix_rank_and_nullity`](../../RhoFloor/Frontier/Track2.lean#L1681) gives rank $\binom{M-2}{2}$ and nullity $2M-3$ on formal products. Evaluation can collapse them. [`affine_square_sum_polar_rank_and_radical`](../../RhoFloor/Frontier/Track3Bridge.lean#L3769) bounds the polar rank of $ad+bc$ by four. At four, the radical, meaning directions invisible to all pairings, is the common kernel of the four linear parts. [`symplectic_ip_lifting_sharp`](../../RhoFloor/Frontier/Track5.lean#L1662) runs this reasoning in reverse. Rank below $b$ on $2b$ variables leaves more than $b$ free directions, so some pair still interacts. A whole killed half shows sharpness. The common operation is to restrict the pairing **before** claiming its rank. The odd-field cross-ratio matrix has no automatic binary symplectic interpretation.

**Sibling check.** [MORNING](file:///home/futurepaul/dev/cave-math/MORNING.md) found that 2,046 individual views missed a simultaneous collapse. [GRID](file:///home/futurepaul/dev/cave-math/GRID.md) tries all $3^3$ ways of turning off three successive extra products. In one branch independent choices fail the product-rank test. In the other, nine distinct planes would have to pass where only three do. This builds on large earlier ledgers with coverage and sample checks. **The proposed $MC(\mathrm{Mul}_5)=13$ remains preliminary, under independent Astra stress-test and without Lean certification.** Use the [12–13 interval](file:///home/futurepaul/dev/math/mul-mc-finite-ladder/README.md#L14). This is ordinary multiplication of two five-coefficient binary polynomials with nine outputs. Matrix multiplication is a separate target. The local [five nested gates lemma](../../RhoFloor/Frontier/Track3Bridge.lean#L3679) needs its label hypotheses. The [sibling tensor analysis](file:///home/futurepaul/dev/cave-math/tensors.md) also explains why nine evaluation sites over an extension cap that particular spectral approach at nine. None of the recommendations relies on 13.

## 3 · Exactly five fences

Paul's test for a fence is “nobody's gone past here, but we see a potential crack or lack of formalization of a reason why (no 'wall' yet).” Each proposal names the narrow claim still worth testing, a cheaper version that could fail, and the evidence needed to move on. The runnable appendix gives all five erasers. A finite failure can refute a universal claim. A finite pass earns work on a proof.

### Track 6 · Dim the ambiguous pixels

**Picture.** A photographic mask can dim the edges of a stripe while preserving which side is bright. Keep every correct sign, spend less Fourier mass describing the edges.

**Fence and payoff.** Certify the following **conditional pencil-and-paper projection** for the actual even-$y$ scalar bit on secp256k1. The [single sine identity](../../RhoFloor/FixedGenWeilTransferFloor.lean#L1208) is already in the project and December's Jackson construction already smooths parity. The step to check is the paired mask, its centered square, and the resulting bounds on a single 255-bit interval. This avoids the Track 1 graph split and asks for exactly the sign agreement that survived Track 4.

For odd $q$ let $s_q(t)=-\sin(2\pi((q-1)/2)t/q)=(-1)^t\sin(\pi t/q)$ on representatives. At $P=kG=(x,y)$ set $T(x)=s_n(k)s_p(y)$, zero off the curve. Opposite lifts flip both factors. Hence its sign is $g_{\rm ev}$ on valid inputs. Write $C_k=\cos(2\pi k/n)$ and $C_y=\cos(2\pi y/p)$. On valid points let $D=(-C_k-C_y+C_k C_y)/4$, zero elsewhere. Then
$$
|T|\ge T^2={\bf1}_V/4+D=1/8+E,\qquad E=D+\chi/8,\quad \chi=2{\bf1}_V-1.
$$
As functions of the lifted pair, $T,D$ have Fourier absolute sums $1,\le3/4$ and neither has a constant frequency. This is why centering the square matters.

**Calculation to audit.** Use $L=2^{255}$ inputs, $2^{196}$ low-bit rows and $2^{59}$ high-bit columns. Normalize operator norms by $\sqrt L$. For two distinct columns there are four lifts per valid pair. The genus-four hypothesis, [interval completion](../../RhoFloor/Frontier/Track1.lean#L1712) costing less than 116 including frequency zero, and division by four bound the off-diagonal Gram entries for $T$ by $406\sqrt p$. For $D$ multiply this by $(3/4)^2$. Bound the diagonals by the row count times the same respective squared budgets. The maximum absolute row sum and [`chiMat_hasOpNormLe_freqSplit`](../../RhoFloor/Frontier/Track1.lean#L3491) give
$$
\begin{aligned}
\|T\|_{\rm norm}^2&\le2^{-59}+406\,2^{-68}<u^2,\qquad u=1.77\cdot10^{-9},\\
\|\chi\|_{\rm norm}^2&\le2^{-59}+696\,2^{-68}<v^2,\qquad v=2.10\cdot10^{-9},\\
\|E\|_{\rm norm}&\le e=3u/4+v/8.
\end{aligned}
$$
For every agreeing total sign matrix $S$, $ST$ entrywise is $|T|$. [`weighted_partial_to_total_signRank_lower`](../../RhoFloor/FixedGenWeilTransferFloor.lean#L3629) now yields **sign-rank $>37,000,000$** from $(1/8)/(u+e)$. Testing on constant vectors gives bias at most $u$ and mean absolute mass at least $1/8-e$. Since [one plus the staircase constant](../../RhoFloor/Frontier/Track1.lean#L521) is below 29, `partial_thrOfLTF_weightSum_biasAware` gives **integer top weight $>2,400,000$** from $(1/8-e)/(29u)$. The [15-gate conversion ceiling](../../RhoFloor/FixedGenWeilTransferFloor.lean#L4743) is at most 1,966,080, hence **at least 16 bottom gates** for a real top threshold. The two-point estimate suffices for these projections.

With the **additional** four-shift hypothesis, 16 lifts give $104/16=6.5$. [`gowersUdPow_distinct_shifts_bound`](../../RhoFloor/Frontier/Track1.lean#L5075) yields $U^3(T)^8\le(4+6.5^2)/p$. [`mixedRadixD_boxDNormPow_le`](../../RhoFloor/Frontier/Track1.lean#L6647) with blocks $(47,47,161)$, last block low, yields box norm to the eighth power at most $2\cdot2^{-47}+(754\cdot2^{-33})^2<(1/50)^8$. Thus [`majOfPolyD_lower_of_boxDNorm`](../../RhoFloor/Frontier/Track1.lean#L5762) excludes six bottom binary quadratic polynomials under majority, since $6/50+7u<1/8-e$. These are norms of the **witness**. The distinction from raw parity is essential.

**Day 1 · Test 6.** Enumerate all 198 lifts on the Track 2 curve, check both signs and invariance, then check the rational inequalities. A sign reversal or a failed inequality kills this certificate. All 99 valid $x$ passed, with whole-field mean square 0.119423. Next prove the Gram lemma for the paired sine in Lean and isolate the first $U_z$ identity as a separate milestone. The analytic hypothesis is the main remaining dependency.

**For Paul.** If you could make some pixels almost transparent without ever reversing a sign, where would you spend the remaining light?

### Track 7 · Count three-bead echoes

**Picture.** Slide beads along a numbered wire wrapped around the curve. Two groups of three can balance. How often can the same wire do that?

**Fence.** For a prime-order curve with $n\le p$, let $S$ be lower-half scalars satisfying $x(kG)=ck+d$, $c\ne0$, and $M=|S|$. Count ordered pairs of ordered triples in $S$ with the same **integer** sum, allowing repetitions. Seek
$$
E_3(S)\ll M^{4-2\epsilon}\quad\text{for some fixed }0<\epsilon\le1/2.
$$
[`elliptic_almost_sidon_sum_rep_le_two` and `elliptic_almost_sidon_card_le`](../../RhoFloor/Frontier/Track2.lean#L2429) give the pair bound and $M\le2\sqrt n+1$. Pair counting alone gives order $M^4$ for this energy. Cauchy gives $M^6/(3n)\le E_3$. A saving would imply $M\ll n^{1/(2+2\epsilon)}$ and $B\gg n^{1-1/(2+2\epsilon)}$ for any bank of affine functions of $x$ covering the lower half. Constant branches hit at most one. For example $\epsilon=1/6$ gives exponent $4/7$ for branches. This targets full scalar labels even when routing is free. It has no automatic time interpretation.

**Workable intermediate target.** In $\mathbb F_p\times E(\mathbb F_p)$ take $A=\{(x(kG),kG):k\in S\}$, $C=\{(x(P),P):P\ne O\}$ and $T=A+A$. Pair sums do not wrap and have at most five ordered descriptions, including a double. For $a\in A$ count
$$
J_a=\#\{(s,t)\in T^2:a+s-t\in C\}.
$$
Every true collision gives such an incidence. Once $a,s,t$ are fixed, the sixth point is determined, so $E_3\le25\sum_a J_a$. Seek average $J_a\ll M^{3-2\epsilon}$. Group repeated differences $t-a$ by multiplicity and handle $t-a\in A$ first using the pair bound and the shift cap. Retain the common scalar parameter in the remaining translates. Generic bounded-intersection counting on $|T|\asymp M^2$ stalls at $M^3$ per $a$.

[Kopparty, Kothary and Shankar](https://arxiv.org/abs/2610.33452) exploit lines for multiplicative discrete logs. [Lewko's prime-field result](https://arxiv.org/abs/2609.27023) also concerns lines. Here even the direct chord and Semaev lifts use 7 and 9 coordinates in the [Phase 2 calculation](track2_hybrid_plucker/phase2_coupled_orbits_and_k37/PHASE2_SKETCH.md). This blocks that short point-plane reduction. The averaged translate problem preserves information lost by both the fake $K_{3,7}$ and Track 1's one-bit averages.

**Day 1 · Test 7.** Scan every lower-half line with at least four hits for one generator on each of six curves. The strongest guess already fails. Over $p=433$, $n=397$, $G=(1,21)$, the line $x=331k+427$ contains disjoint triples $(15,129,140)$ and $(26,119,139)$, both summing to 284. This six-hit line gives $E_3=1512$ and $\sum J_a=350$. The code checks both inequalities for each scanned line. No tested sum had more than two distinct unordered triples of distinct entries. Seal the explicit exception. Pursue frequency, never absolute exclusion. A family with $E_3\gtrsim M^4$ and unbounded $M$ would kill the saving.

**For Paul.** If two triangles balance on the same hook, what would have to line up for a whole rack of them to balance there?

### Track 8 · Erase cubic wires and keep a smaller multiplier

**Picture.** Switch off several breakers in a factory. Some assembly lines will stop. Can a complete smaller factory keep running behind them?

**Fence.** Let $m$ be the AND count of an arbitrary-depth Boolean circuit for $\mathrm{MM}_n$ over $\mathbb F_2$. Assume every wire, after Boolean simplification, has degree at most three. Let $t$ be the dimension of the span of all its cubic parts. Repeated copies cost one direction. Here is a **proof candidate for independent checking**, with $k>0$.
$$
k=n-2\lceil\sqrt{2t}\rceil,\qquad R_{\mathbb F_2}(\mathrm{MM}_k)\le2m.
$$
If correct, Act I gives $m\ge k^{9/4}/2$ for $k\ge2$. In particular $t\le n^2/32$ leaves $k\ge n/2-2$. Any $O(n^2)$ family in this degree-three model would need $\Omega(n^2)$ independent cubic directions. The unrestricted circuit question survives.

**Step A · Two parity constraints per independent cubic.** At the first still-cubic AND, both operands $u,v$ have degree at most two. Call their quadratic parts $A,B$. In the top degree the product is exterior multiplication, denoted $\wedge$. A repeated variable lowers degree because $x^2=x$. Absence of degree four says $A\wedge B=0$. Use Dickson coordinates $A=x_1x_2+x_3x_4+\cdots$.

* At rank zero or two, set one member of the possible pair to zero and set the remaining linear part of $u$ to zero. Now $u$ is constant.
* At rank at least six, for any non-paired term of $B$, choose a disjoint third pair of $A$. That four-variable coefficient in $A\wedge B$ isolates the term, forcing zero. Comparing two paired terms makes all their coefficients equal. Hence $B=0$ or $A$. Fix the linear part of $v$ or $u+v$. In the second case $uv=u(u+\text{constant})$ becomes quadratic.
* At rank four the same disjoint-pair argument removes every term of $B$ using an outside coordinate. The cubic is $\alpha\wedge B+\beta\wedge A+\gamma$, with $\alpha,\beta$ the two linear parts. The overlap contribution $\gamma$ lives on those four coordinates. On that four-space $\ell\mapsto\ell\wedge A$ sends a basis to a basis of the four cubics. Absorb $\gamma$ into $\beta\wedge A$. Set $\alpha$ and the adjusted $\beta$ to zero.

Every cut is homogeneous. Restriction is linear on functions modulo degree two, so the selected nonzero cubic disappears and the dimension drops by at least one. Repeat. The resulting subspace has codimension $h\le2t$ and **all wires simultaneously** have degree at most two.

**Step B · Save a full multiplication after $h$ arbitrary linear constraints.** The central issue is that a parity can mix both matrices and touch every entry. Impose its left and right parts separately as zero, at most $h$ constraints per matrix. For $h=0$ keep everything. Otherwise set $\ell=\lceil\sqrt h\rceil$.

1. For the left matrix let $H$ be the span of its constraint matrices under the entrywise dot product. Reserve $\ell$ random output-row directions $u$ for corrections $uv^\top$ with arbitrary $v$. A constraint $M$ is immune to all corrections precisely when $u^\top M=0$ for every reserved $u$. Each matrix of rank above $\ell$ survives with probability at most $2^{-\ell(\ell+1)}$. There are at most $2^h$ matrices. Some choice leaves a subspace $H'$ of maximum rank $r\le\ell$.
2. Take $M_*\in H'$ of rank $r$ and reserve another $r$ directions whose contractions with $M_*$ span its row space $W$. Every still-immune $N$ vanishes on these new directions. Thus $M_*+N\in H'$ has those same $r$ independent rows after a basis choice. Its rank is at most $r$, so every row of $N$ belongs to $W$.
3. Any data matrix with all rows in $W^\perp$ annihilates the immune constraints. It can be corrected into $H^\perp$ using the reserved directions $U$. Indeed $(H\cap (U\otimes\mathbb F_2^n)^\perp)^\perp=H^\perp+U\otimes\mathbb F_2^n$. Choose corrections linearly on a basis. Project away $U$ at the output. This costs at most $2\ell$ outer dimensions and $\ell$ inner dimensions.
4. Transpose the argument for the right factor, reserving output columns. The two allowed inner spaces have codimension at most $\ell$ each, so their dot pairing has rank at least $n-2\ell$. Choose dual lists of that length. Put arbitrary smaller factors on them, using surviving outer coordinates. Project the product on both sides. All corrections vanish, including their cross product, leaving exactly the desired smaller multiplication.

Linear input substitutions and output projections are free XORs. Apply `deg2_mc_f2mm_ge_half_tensor_rank` to this restricted circuit and trim to the displayed $k$. This uses Track 5's surviving-pair idea while bypassing the false claim that one cubic gate can always be flattened in place.

**Prior work and stop rule.** [Obuchi's quadratic flattening](https://github.com/ObuchiYuki/math/blob/b298c5c82086c7da3c31fc5e06173662b3b83a9e/research/mul5/seven-input-lifts/local-cover/Flatten.lean#L245), [the unrestricted matrix project](https://github.com/ObuchiYuki/f2-matmul-and-complexity) and the [sibling accounting identity](file:///home/futurepaul/dev/cave-math/tensors.md#L70) have different hypotheses. In the sibling argument $b$ counts gates with no operand-value fiber that is quadratic of weight at most a quarter, and $t$ counts directions modulo quadratics. For input lengths $p,q$ and $s$ outputs,
$$R\le2(m-b)+\min(b-t,s)\min(p,q).$$
This charges *returns* to the quadratic span, forcing $b-t\ge n^{1/4}-O(1)$ for a quadratic-size multiplier under Act I. The proposed restriction instead charges how far a cubic computation can depart. Audit Step B first as a standalone linear-algebra lemma. If Step A fails, Step B remains useful. Arbitrary quartic products need a new argument.

**Day 1 · Test 8.** Check all $2^{15}$ possible six-bit quadratic parts $B$ against rank-four and rank-six $A$. Kernel sizes are 32 and 2 as predicted. For $u=x_0x_1+x_2x_3+x_4$, $v=x_0x_2+x_1x_3+x_5$, check all parity cuts. In coordinates starting with the cut forms, the surviving cubic terms are exactly those avoiding them. Equivalently, wedge the cubic with all cut forms and test for zero. **Zero** single cuts kill the cubic and **35** two-dimensional spaces of cuts do. This is a small sharpness witness for Step A. A surviving off-support coefficient or zero successful double cuts would invalidate the proposed route.

**For Paul.** If every alarm touches every wire, can a few sacrificial rows absorb all the alarms while the useful rows keep computing?

### Track 9 · Two layers of decoys, then tilt

**Picture.** One fence hides the yard from overhead. A second set of tall posts hides it from every street. Tilt the camera down one step.

**Fence.** On affinely spanning unit-vector multisets $U=V$ with more than half the ordered pairs negative and nonzero mean, try the following finite list. Return both sets of MVEE contacts, then extremizers along both mean directions and along
$$
w=\pm e+\lambda v,\qquad \lambda\in\{-1,0,1\},\quad v\in\{\widehat\mu\}\cup\{\text{origin or affine contacts}\},
$$
for every unit principal axis $e$ in an eigenbasis of the **uncentered** Gram matrix, skipping zero directions. Is a point with a negative partner guaranteed for every eigenbasis? Count every tied maximizer as returned. The old tilt trap has exposed ellipsoid contacts. The old ellipsoid traps have exposed axes. Track 4's flat-shell theorem limits a single shell. Track 1 warns that moving a threshold can change the answer. Here the new move is to let the contacts choose the tilt.

**Day 1 · Test 9. Two candidate walls and an escape.** Write $P(c,z)=(c,\sqrt{1-c^2}z)$ in 65 dimensions. Use zero-sum orthonormal Walsh rows $h_1,h_2,h_3,z$ with indices $1,2,4,8$ and entries $\pm1/8$. Both examples have the same 66-point shell, the 64 points $P(.38,e_i)$, $P(.38,-{\bf1}/8)$ and the pole $(1,0)$. Hide a tetrahedron at height $g$ using $P(g,(a h_1+b h_2+ab h_3)/\sqrt3)$ for $a,b\in\{-1,1\}$.

* **First construction.** Take $g=.49$, 120 copies per vertex and six guards $P(c_j,\pm h_j)$ with $c_j=.78,.80,.82$. Negative pairs occupy $(480/552)^2(3/4)=56.71\%$. Axes, mean and contacts all miss. But $(0,h_1)-\widehat\mu$ gives a best safe score of $-0.15399$ against a hidden $+0.01343$.
* **Stronger construction.** Take $g=.495$, 1,000 copies per vertex. Add 800 copies of the safe point $D=P(.70,z)$ and six guards
$$
A_j^\pm=(.61,\ \pm p_jh_j-\sqrt{1-.61^2-p_j^2}\ z),\qquad p_j=.55,.56,.57.
$$
Now 50.555% of pairs are negative. Every dot involving a safe point is at least 0.01409. Even allowing **all real mean tilts** misses the hidden points. Yet subtracting the pole, an affine contact, gives $w=(-1,h_1)$, with safe maximum $-.06$ against hidden $+.00666$.

**Why the stronger trap works.** The shell without pole is a basis. Compute inverse-coordinate squared norms, then append a one and include the pole for the affine test. Hidden scores are at most 0.92430 and 0.93318, respectively. Guards and $D$ are below 0.80 and 0.89. The pole has origin score below 0.18. Apply [`mvee_basis_exact_optimality`](../../RhoFloor/Frontier/Track4.lean#L4573) and the simplex contact criterion in barycentric coordinates.

The three Walsh axes have distinct eigenvalues $.8556+4000(1-g^2)/3+2p_j^2$ between 1008.09 and 1008.14. No delicate eigenvalue computation is needed. On the orthogonal complement of these axes the height diagonal alone exceeds 1,300. Deleting height leaves operator norm below 420, since the remaining horizontal block is diagonal in the ones, $z$ and residual directions. Interlacing puts the three Walsh eigenvalues strictly between the largest and second-largest eigenvalues of that complement. The mean is perpendicular to the three axes. In their orthogonal complement all hidden points project to the height-$g$ point on the pole axis, strictly inside the shell simplex. This handles every other eigenbasis choice and its mean tilts.

In the plane of $h_j$ and the unit mean, the guard's mean coordinate $a_j$ is between .472 and .477, the hidden coordinate $b$ is .48333, and $D$ has coordinate $d=.83764$. Interpolate between each guard and $D$ to height $b$. The resulting horizontal magnitudes $p_j(d-b)/(d-a_j)$ beat the hidden $\sqrt{(1-g^2)/3}$ by at least .032. Both signs are available. **This tests a continuum of tilts with three inequalities.** It also explains why the pole works. Multiplicities rotate the mean, while the contact stays put.

A nonpositive safety margin, an exterior hidden point, spectral coincidence or failed interpolation would invalidate this certificate. The Python block uses floating point. Next certify the separated intervals using rational bounds, then try to block the contact tilt too. A universal theorem would still need a way to limit or price the number of contacts.

**Why spend time here?** This could close a specific geometric shortcut or justify one more step in a threshold-counting algorithm. [Chen, Tal and Wang's 2026 work](https://eccc.weizmann.ac.il/report/2026/039/) uses acceptance-probability estimation for the XOR of two threshold circuits to reach $n^{2.5-\epsilon}$ gates for a function in $E^{NP}$. Even a positive camera theorem needs a costed reduction to counting and a sufficient speedup before a Williams-style consequence follows.

**For Paul.** Can a post be tall enough to block a sloping view and still short enough to stay inside the surveyor's ellipsoid?

### Track 10 · Can overlapping inner products share slack?

**Picture.** Each left strip of a loom crosses every right strip. Pulling a thread to fix one crossing moves the whole row. How much spare width lets us weave any pattern?

**Fence.** Over $K=\mathbb F_q$ with $q=2$ or $4$, let $X,Y$ have $m$ rows of length $b$. Take any nonempty affine system on their entries with coefficient block rank at most $r$ on each individual row. Is $XY^\top$ onto all $m\times m$ targets whenever $b\ge m+2r$? The choice of $X$ may depend on the target. For a binary proof application use equations defined over $\mathbb F_2$, then extend scalars to $\mathbb F_4$. Even the homogeneous version is worth isolating.

**What can already be proved on paper.** From a particular solution, vary each row independently in the kernel of its column block. This stays inside the system and gives affine spaces of dimension at least $b-r$. At $b=m+2r-1$ kill the same first $r$ coordinates on every left row and the same last $r$ on every right row. Only $m-1$ common coordinates remain, so the identity is impossible.

Conversely, $b\ge m+2r+\lceil\log_q m\rceil$ suffices. Choose left rows in order so they remain independent modulo each right direction space's annihilator. At step $i$, each forbidden space has at most $q^{r+i-1}$ points. Their union has size at most $m q^{r+i-1}<q^{b-r}$. Now solve each right row separately for the requested column, including its affine offset. At the proposed sharp boundary this works even for $m\le q$. At equality the forbidden spaces would have to fit entirely in the candidate affine space and be disjoint. They all contain zero. The gap is at most a logarithm. [Work on subspace covers](https://arxiv.org/abs/2610.07051) addresses the obstruction to a common choice. The question here permits the left factor to change with the target.

**Day 1 · Test 10.** Over $\mathbb F_2$, $m=3,r=1,b=5$, put each left row in the first four coordinates. Constrain the right rows by normals $e_1,e_2,e_1+e_2$ with arbitrary offsets. Any three-space inside four dimensions meets the forbidden two-plane. **Zero** fixed left triples work uniformly, yet all $8\cdot512=4096$ offset/target combinations are attained. With $b=4$ and normal $e_1$ repeated, only 3,928 are. A missing boundary target would seal a counterexample immediately. The surviving question is adaptive choice. Next classify triples of normals and nonzero offsets up to simultaneous basis change.

**Why it matters.** [`symplectic_ip_lifting_sharp` and `symplectic_ip_ksound_axiom_rank_and_card`](../../RhoFloor/Frontier/Track5.lean#L1662) handle independent pairs. Track 3 explains why overlapping products require shared-wire accounting. If surjectivity holds, a nonempty binary affine sheet avoiding a specified matrix fiber over $K$ needs some row rank at least $r+1$. Its Boolean density is at most $2^{-(r+1)}$. If such sheets cover the Boolean cube, possibly avoiding different specified fibers, summing these densities requires at least $2^{r+1}$ sheets. For a single fiber with Boolean points such a cover is impossible. This is an **encoding** statement. A proof-length bound also needs a hard unsatisfiable outer system and control of how often proof lines can be reused.

This distinction matters after [Braun](https://arxiv.org/abs/2609.23015) and [Pang](https://arxiv.org/abs/2610.00837). The local [`goldreich4_clause_pc_degree_omega_m`](../../RhoFloor/Frontier/Track5.lean#L2524) gives linear polynomial-calculus degree. The subsequent DAG bridge takes Pang's theorem as a hypothesis. [Alekseev and collaborators](https://weresorry.cs.mcgill.ca/~robere/papers/progress-on-ac02-frege-lower-bounds.html) reach the specified depth-3.5 regime with $b=o(\sqrt{\log n})$ in their notation. Their $b$ is a degree parameter. [The separate depth hierarchy](https://eccc.weizmann.ac.il/report/2026/316/) uses depth-dependent formulas. A quasi-polynomial normalization would require a lower bound strong enough to survive that loss. The proposed matrix lemma by itself proves no Frege separation.

**For Paul.** If one rigid loom cannot weave every cloth, how many threads must move when you change the pattern?

## 4 · Ranked recommendation

Ranks are judgments about the specific deliverables above. **1 is best** in each column, so risk rank 1 means least likely to repeat a known failure. “Paper” estimates the chance of a genuine result worth writing up in one to two weeks. It makes no prediction of acceptance. The three indirect tracks have very little direct ECC relevance.

| Track | Paper | Near Bitcoin | Low risk | First decision |
|---|---:|---:|---:|---|
| 8 · Cubic wires | 1 | 4 | 2 | Check matrix extraction independently, then the rank-four case. A proof yields an asymptotic circuit theorem. |
| 6 · Paired mask | 2 | 1 | 1 | Prove the weighted Gram estimate. The short target is conditional. Full analytic formalization takes longer. |
| 9 · Two layers | 3 | 3 | 4 | Certify the joint obstruction for all mean tilts. The next test uses contacts to choose a tilt. |
| 10 · Shared rows | 4 | 5 | 3 | Close the logarithmic gap or find a missing target. The main risk is how far it sits from proof length. |
| 7 · Triple collisions | 5 | 2 | 5 | Work only on the averaged translate saving. Generic incidence counting reproduces the square-root ceiling. |

**Decision.** Start with 8 and keep 6 as the direct curve project. If only one week is available and Bitcoin relevance dominates, reverse them. Preserve 9 as a compact counterexample project. Give 10 one exhaustive small classification before investing in proof machinery. For 7 require a concrete gain on popular translates before expanding the search. In every case the first useful result is a statement whose assumptions survive the cheap control.

## Reproducible erasers

Each block runs independently from the repository root with `OPENBLAS_NUM_THREADS=1 python3 -B -` and the block on standard input. Tests 6 and 7 load the existing curve arithmetic from the audit. Test 9 uses NumPy. All five ran in under five seconds each locally. Exact integer or rational checks are distinguished above from floating-point diagnostics.

### Test 6

```python
from math import sin, cos, pi, log
from fractions import Fraction as F
from runpy import run_path
ec=run_path('sketches/frontier_tracks/evtrapper_secp256k1notes_audit/audit_evtrapper.py')
p,n,G=211,199,(3,33)
P=None
T={}
for k in range(1,n):
    P=ec['ec_add'](P,G,p)
    x,y=P
    s=lambda q,t: -sin(2*pi*((q-1)//2)*t/q)
    t=s(n,k)*s(p,y)
    assert t*(-1)**(k+y)>0 and abs(t-T.get(x,t))<1e-11
    a,b=cos(2*pi*k/n),cos(2*pi*y/p)
    assert abs(t*t-(1-a-b+a*b)/4)<1e-11
    T[x]=t
print(len(T), sum(t*t for t in T.values())/p)
u,v=F(177,10**11),F(21,10**10)
assert u*u > F(1,2**59)+F(406,2**68)
assert v*v > F(1,2**59)+F(696,2**68)
assert 1.7+2*256*log(2)/pi < 116
assert 1+(4/pi)*(1+29*log(2))+pi/14 < 29
e=3*u/4+v/8
assert 37000000*(e+u)<F(1,8)
assert 2400000*29*u<F(1,8)-e
assert 2*F(1,2**47)+F(754,2**33)**2 < F(1,50)**8
assert 6*F(1,50)+7*u < F(1,8)-e
print('conditional arithmetic passed')
```

### Test 7

```python
from collections import defaultdict,Counter
from itertools import combinations,product
from runpy import run_path
ec=run_path('sketches/frontier_tracks/evtrapper_secp256k1notes_audit/audit_evtrapper.py')
for p in (43,79,97,211,349,433):
    pts=ec['ec_points'](p)
    n,G=len(pts),pts[1]
    x=[None]
    P=None
    for k in range(1,n):
        P=ec['ec_add'](P,G,p)
        x.append(P[0])
    lines=defaultdict(set)
    for i,j in combinations(range(1,(n+1)//2),2):
        c=(x[i]-x[j])*pow(i-j,-1,p)%p
        lines[c,(x[i]-c*i)%p].update((i,j))
    best=0; max3=0
    disjoint=0
    witness=None
    for L,S in lines.items():
        if len(S)<4: continue
        max3=max(max3,max(Counter(map(sum,combinations(S,3))).values()))
        r=Counter(map(sum,product(S,repeat=3)))
        E=sum(t*t for t in r.values())
        best=max(best,E/len(S)**4)
        pairs=set(map(sum,product(S,repeat=2)))
        J=sum(x[(a+s-t)%n]==(L[0]*(a+s-t)+L[1])%p
              for a,s,t in product(S,pairs,pairs))
        assert E<=25*J and len(S)**6<=3*n*E
        if p==433 and L==(331,427):
            print('S, E3, sum J',sorted(S),E,J)
        for a,b in combinations(combinations(sorted(S),3),2):
            if sum(a)==sum(b) and set(a).isdisjoint(b):
                disjoint+=1
                witness=L,a,b
    print(p,n,G,max(map(len,lines.values())),max3,round(best,4),disjoint,witness)
```

### Test 8

```python
from itertools import combinations
def wedge(a,b):
    z=set()
    for i in a:
        for j in b:
            if not i&j: z ^= {i|j}
    return z
def subsets(v):
    s=[set()]
    for x in v: s += [y|{x} for y in s]
    return s
pairs=[(1<<i)|(1<<j) for i,j in combinations(range(6),2)]
for A in [{3,12},{3,12,48}]:
    ker=[B for B in subsets(pairs) if not wedge(A,B)]
    print('kernel',len(ker), 'outside support',sum(any(i>15 for i in B) for B in ker))
    if 48 in A: assert ker==[set(),A]
    else: assert not any(i>15 for B in ker for i in B)
a,b={3,12,16},{5,10,32}
def prod(a,b):
    z=set()
    for i in a:
        for j in b: z ^= {i|j}
    return z
C={i for i in prod(a,b) if i.bit_count()==3}
ls=[s for s in subsets([1,2,4,8,16,32]) if s]
print('degree', max(i.bit_count() for i in prod(a,b)),'C',C, 'one cut',sum(not wedge(s,C) for s in ls), 'two cuts',sum(not wedge(t,wedge(s,C)) for s,t in combinations(ls,2))//3)
```

### Test 9

```python
import numpy as np
from math import sqrt
def row(j):
    return np.array([(-1)**((i&j).bit_count())/8 for i in range(64)])
H=np.array(list(map(row,(1,2,4))))
z=row(8)
def P(c,v): return np.r_[c,sqrt(1-c*c)*v]
S=np.array([P(.38,v) for v in np.eye(64)]+[P(.38,-np.ones(64)/8),P(1,np.zeros(64))])
ps=np.array([.55,.56,.57])
D=P(.7,z)
for g,m,n in [(.49,120,0),(.495,1000,800)]:
    G=np.array([P(g,(a*H[0]+b*H[1]+a*b*H[2])/sqrt(3)) for a in [-1,1] for b in [-1,1]])
    if n:
        A=np.array([np.r_[.61,t*p*h-sqrt(1-.61**2-p*p)*z] for h,p in zip(H,ps) for t in [-1,1]])
        B=np.vstack([S,A,D])
    else:
        A=np.array([P(c,t*h) for h,c in zip(H,(.78,.80,.82)) for t in [-1,1]])
        B=np.vstack([S,A])
    U=np.vstack([B,G])
    counts=np.r_[np.ones(72),[n] if n else [],np.full(4,m)]
    L,Q=np.linalg.eigh((U.T*counts)@U)
    mu=counts@U/np.linalg.norm(counts@U)
    print('min safe',np.min(B@U.T),'negative',counts@(U@U.T<0)@counts/counts.sum()**2)
    W=np.column_stack((Q,-Q,mu,-mu))
    print('spectrum',L[:2],L[-6:],'axis margin',np.min((B@W).max(0)-(G@W).max(0)))
    for V in [G,B[66:],S[-1:]]:
        x=np.linalg.solve(S[:65].T,V.T)
        y=np.linalg.solve(np.column_stack((S,np.ones(66))).T,np.column_stack((V,np.ones(len(V)))).T)
        print('origin and affine',np.sum(x*x,axis=0).max(),np.sum(y*y,axis=0).max())
    if n:
        print('mean heights',A[::2]@mu,G@mu,D@mu)
        print('margin at equal height',ps*(D@mu-G[0]@mu)/(D@mu-A[::2]@mu)-sqrt((1-g*g)/3))
    for w in [np.r_[0,H[0]]-mu,np.r_[-1,H[0]]]:
        print('tilt',np.max(B@w),np.max(G@w))
```

### Test 10

```python
from itertools import product
def cover(b,ns):
    H=range(1<<(b-1))
    L=[[[y for y in range(1<<b) if (y&t).bit_count()%2==e] for e in (0,1)] for t in ns]
    targets,anchors=set(),0
    for X in product(H,repeat=3):
        def col(y): return sum(((x&y).bit_count()%2)<<i for i,x in enumerate(X))
        tables=[{(e,col(y)) for e in (0,1) for y in A[e]} for A in L]
        anchors+=all(len(T)==16 for T in tables)
        targets.update(product(*tables))
    return len(targets),anchors
print(cover(5,(1,2,3)))
print(cover(4,(1,1,1)))
```
