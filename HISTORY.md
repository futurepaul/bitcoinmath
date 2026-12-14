# Project History, Milestones, & Cross-Era Audit (`futurepaul/bitcoinmath`)

> **Scope & Verification Standard:** Chronological record and cross-era technical audit from Day 1 (`2026-12-03`) through HEAD (`2026-12-13`, spanning **22-for-22** consecutive Astra-approved frontier tracks, **7-for-7** Astra-approved standalone Palomar packages, **7 merged collaborator PRs** by Ben Carman, and unanimous dual-referee-approved Lean 4 `MC(Mul₅) = 13` plus Colab Lean `xy mod 31 ≥ 11` in our sibling Track 3 repo).
>
> Every formal theorem referenced below is machine-checked in Lean 4 with **zero `sorry`**, **zero `admit`**, **zero custom `axiom`**, **zero `native_decide`**, and axioms strictly within `[propext, Classical.choice, Quot.sound]`. Any sibling-repo or paper+compute result not yet kernel-certified in Lean is explicitly labeled as such. **Nothing in this repository establishes a break of deployed cryptography.**

---

## Part 1: Era-by-Era Project History (10 Eras, Dec 3–13, 2026)

### Era 1 (Dec 3–4): The Outer Fence & Zero-Axiom Discipline
- **Starting Question:** *What unconditional mathematical lower bounds can be machine-checked from scratch in Lean 4 for Bitcoin's elliptic curve `secp256k1`?*
- **Core Modules Built** (under [`rhofloor/RhoFloor/`](rhofloor/RhoFloor/)):
  - Curve arithmetic & Bitcoin protocol semantics: [`Secp256k1.lean`](rhofloor/RhoFloor/Secp256k1.lean), [`Primality.lean`](rhofloor/RhoFloor/Primality.lean) (Pocklington certification of `p` and `n`), [`HasseProof.lean`](rhofloor/RhoFloor/HasseProof.lean), [`ProtocolBIP340.lean`](rhofloor/RhoFloor/ProtocolBIP340.lean), [`MultiSigTaproot.lean`](rhofloor/RhoFloor/MultiSigTaproot.lean), [`TaprootTweakAndFrost.lean`](rhofloor/RhoFloor/TaprootTweakAndFrost.lean), [`CDHFloor.lean`](rhofloor/RhoFloor/CDHFloor.lean).
  - Generic-group & algebraic fences: [`GenericFloor.lean`](rhofloor/RhoFloor/GenericFloor.lean) ($\Omega(\sqrt{n})$ Shoup/Pollard-rho lower bound), [`GLVGenericVise.lean`](rhofloor/RhoFloor/GLVGenericVise.lean), [`AIGenericFloor.lean`](rhofloor/RhoFloor/AIGenericFloor.lean), [`Compression.lean`](rhofloor/RhoFloor/Compression.lean), [`RationalHalfFloor.lean`](rhofloor/RhoFloor/RationalHalfFloor.lean), [`InnerProdAlgFloor.lean`](rhofloor/RhoFloor/InnerProdAlgFloor.lean).
  - Proof-complexity & complexity-theoretic outer fences: [`ProofComplexityFloor.lean`](rhofloor/RhoFloor/ProofComplexityFloor.lean) (Boolean-lattice $\mathfrak{sl}_2$ Hard Lefschetz for unweighted binary knapsack over $\mathbb{F}_p$), [`DerandomizationBPPFloor.lean`](rhofloor/RhoFloor/DerandomizationBPPFloor.lean), [`InteractivePCPFloor.lean`](rhofloor/RhoFloor/InteractivePCPFloor.lean), and classical complexity barriers ([`NaturalProofs.lean`](rhofloor/RhoFloor/NaturalProofs.lean), [`AlgebrizationBarrier.lean`](rhofloor/RhoFloor/AlgebrizationBarrier.lean)).
- **Takeaway:** Established strict zero-`sorry`, zero-axiom Lean discipline and cleared the entire generic-group perimeter, isolating the real challenge: **non-generic** concrete Boolean and algebraic circuit lower bounds.

### Era 2 (Dec 4–6): Concrete Gate-Counting Grind & Early Shields
- **Concrete Push:** Waves 4–16 pushed concrete `secp256k1` Boolean circuit lower bounds (`516`–`518` $B_2$, `784`–`786` $U_2$, depth $\ge 5$), backed by a Rust certificate miner and large finite-enumeration shards.
- **Early Algebraic Shields:** [`SemaevIndexCalculusFloor.lean`](rhofloor/RhoFloor/SemaevIndexCalculusFloor.lean) ("Shield #7") formalized free-genie sumset counting and Macaulay column-count proxies for Semaev $S_3$/$S_4$, before genuine Polynomial Calculus degree/size lower bounds were proved in Era 10.
- **Pivot:** Recognizing that giant finite lookup shards are not a short symbolic law (and carry heavy build costs), the project pivoted permanently toward structural, harmonic-analytic, and algebraic-geometry proofs.

### Era 3 (Dec 6–7): Blueprints, the `secp384k1` Cheon Catch, & the Wave 23A Weil Breakthrough
- **Sketchbook & Dream Paper Blueprints:** [`rhofloor/sketches/README.md`](rhofloor/sketches/README.md) (`01-` through `18-`) distilled the non-generic `secp256k1` program into four explicit Blueprints with 11 named `bounty_*` `sorry` leaves ([`rhofloor/sketches/blueprints/README.md`](rhofloor/sketches/blueprints/README.md): `Blueprint1`–`Blueprint4`).
- **Real-World Cryptographic Audit:** [`Secp384k1CurveFloor.lean`](rhofloor/RhoFloor/Secp384k1CurveFloor.lean) audited `callebtc/secp384k1` and formally proved its **125.72-bit Cheon $n - 1$ cliff**, contrasting it with `roasbeefTwistOptB11` and assembling the `SevenShieldFortress` (originally parameterized by 384-bit primality facts `[Fact c.p.Prime]`, `[Fact c.n.Prime]`, now being discharged via ECPP in Track 29).
- **Wave 23A Breakthrough:** Built a zero-axiom elementary Stepanov–Weil character-sum engine ([`WeilCharSumEngine.lean`](rhofloor/RhoFloor/WeilCharSumEngine.lean)) that discharged Blueprint Bounties `#2A` and `#2B` in [`SingleKeyExpMajTC0Floor.lean`](rhofloor/RhoFloor/SingleKeyExpMajTC0Floor.lean): **unconditional** single-key `isValidSecpX` floors (`MAJ ∘ RealLTF > 13.5M`, `THR ∘ THR ≥ 17`) and `secp384k1` floors (`> 549B` neurons, `THR ∘ THR ≥ 25`).
- **Waves 25C/25D & `x`-Only / GLV Bridges:** [`PooledStripBridgeFloor.lean`](rhofloor/RhoFloor/PooledStripBridgeFloor.lean) ($B = 2^{160}$), [`GradedQuotientMCFloor.lean`](rhofloor/RhoFloor/GradedQuotientMCFloor.lean) & [`SecpBeyond256MCFloor.lean`](rhofloor/RhoFloor/SecpBeyond256MCFloor.lean) ($\mathrm{MC}(x \mapsto x^3 + 7 \bmod p) \ge 272$), [`XOnlyAndLsbBridgeFloor.lean`](rhofloor/RhoFloor/XOnlyAndLsbBridgeFloor.lean), and [`GLVX3ErasureAndPluckerFloor.lean`](rhofloor/RhoFloor/GLVX3ErasureAndPluckerFloor.lean).

### Era 4 (Dec 7–8): Elliptic Fourier Averages, Crossing Width, & Complexity Synthesis
- **Elliptic Fourier & Generator-Averaging Engine:**
  - [`BezoutSchatten4LsbFloor.lean`](rhofloor/RhoFloor/BezoutSchatten4LsbFloor.lean): cubic Bézout collision $\le 4$ + Schatten-4 generator-averaging proving unconditional `lsb(k)` floors for $\ge 50\%$ of generators on `secp256k1`, `secp384k1`, and `NIST P-521` (with `P-521` originally conditional on primality and generator order, now being upgraded unconditionally in Track 26).
  - [`FixedGenWeilTransferFloor.lean`](rhofloor/RhoFloor/FixedGenWeilTransferFloor.lean), [`FixedGenInverseU3AndU4Floor.lean`](rhofloor/RhoFloor/FixedGenInverseU3AndU4Floor.lean), [`InverseU3ClosureAndQac0Floor.lean`](rhofloor/RhoFloor/InverseU3ClosureAndQac0Floor.lean): conditional fixed-generator $U^2/U^3/U^4/U^5$ and $\mathrm{QAC}^0$ floors.
  - [`Cat0TrivalentTransfers.lean`](rhofloor/RhoFloor/Cat0TrivalentTransfers.lean): crossing-width and balanced tensor-network geometry bridges.

### Era 5 (Dec 8): Standalone Package Split
Carved out self-contained, zero-`sorry` standalone Lean 4 packages for independent verification and external publication:
- [`releases/mul-mc-all-n/`](releases/mul-mc-all-n/): all-$n$ multiplicative complexity lower bounds for binary polynomial multiplication ($\mathrm{MC}(\mathrm{Mul}_n) \ge 2n + \frac{2}{\sqrt{3}}\sqrt{n}$, Hankel bounds, and `mc_f2mm2_deg2_ge_7` — at the time still degree-2 restricted).
- [`releases/mul-mc-finite-ladder/`](releases/mul-mc-finite-ladder/): kernel-certified finite ladder ($\mathrm{Mul}_{4,5}$ through $\mathrm{Mul}_7$) via 136 brute-force shard files.
- [`gf2n-aes-gcm-mc/`](gf2n-aes-gcm-mc/): $\mathrm{MC}(\mathrm{GF}(2^n)) \ge 2n - 1$ for all $n$, $\ge 2n$ for $3 \le n \le 9$ (AES $\in [16, 24]$, GCM $\ge 255$, NIST B-233 $\ge 465$, B-283 $\ge 565$ — upgraded unconditionally to $\ge 2n + 1$ for all $n \ge 5$ in Track 25!).
- [`b2-4n-floor-full/`](b2-4n-floor-full/) & [`packages/b2-4n-floor/`](packages/b2-4n-floor/): explicit $4n - 8d$ affine dispersers, Farkas local-potential $4n$ barrier, and curve pullbacks.
- [`bitcoin-3338-pq-suite/`](bitcoin-3338-pq-suite/): Bitcoin Core `#3338` quantum & post-quantum migration audit (`secp256k1` vs. `NIST P-521` vs. `SHRINCS`, BBBV, Zhandry compressed oracle, ML-DSA/Falcon SIS, hybrid AND/OR, Schnorr/MuSig2/FROST).
- [`packages/algebraic-rigidity-and-ips/`](packages/algebraic-rigidity-and-ips/), [`packages/crossing-width-free-fermion/`](packages/crossing-width-free-fermion/), [`packages/razborov-smolensky-ac0p/`](packages/razborov-smolensky-ac0p/), and [`releases/apsp-seth-tropical-n3/`](releases/apsp-seth-tropical-n3/).

### Era 6 (Dec 8–12): Adversarial Refereeing & Literature Calibration
- Built [`packages/b2-superlinear-distinctness/`](packages/b2-superlinear-distinctness/) and ran rigorous Comparator / Nanoda / Astra audits across every standalone package.
- Calibrated literature attribution cleanly (crediting Obuchi–Tulsyan $> 2n^2$ on $\mathrm{F2MM}_n$, CircuitBreaker $5.13n$, Find–Golovnev–Hirsch–Kulikov, etc.).
- Submitted `mul-mc-all-n` to Palomar (`ph2qnsu7ocl2`, mechanical + editorial review passed) accompanied by the 33-page [`releases/paper/paper.pdf`](releases/paper/paper.pdf).

### Era 7 (Dec 12–13 Morning): The Five Frontier Tracks & Rim-Sealing Methodology (`Tracks 1–5`)
Launched five parallel frontier tracks (`27,870` LOC across [`Track1.lean`](rhofloor/RhoFloor/Frontier/Track1.lean)–[`Track5.lean`](rhofloor/RhoFloor/Frontier/Track5.lean)), establishing the **`[ADVANCE]` + `[WALL]` rim-sealing** discipline (synthesized in [`FIVE_TRACK_SYNTHESIS_AND_NEXT_FIVE.md`](rhofloor/sketches/frontier_tracks/FIVE_TRACK_SYNTHESIS_AND_NEXT_FIVE.md)):
- **Track 1** ([`Track1.lean`](rhofloor/RhoFloor/Frontier/Track1.lean)): multi-shift genus $g(m) = 1 + 3(m-1)2^{m-2}$, Lang-sheaf single-key `lsb(k)` floors (`23.9M` SR / `1.45M` MAJ / `15` THR on `secp256k1`; $1.31 \times 10^{17}$ / $3.67 \times 10^{15}$ / `31` on `P-521`), $U^d$ box-norm machinery, compressed-key `(x, y_parity)` bijection, and Rim Walls 1–2 (uncompressed `signRank ≤ 3` parabola wall; Teichmüller $\mathbb{Z}/p^2\mathbb{Z}$ degree-$p$ wall).
- **Track 2** ([`Track2.lean`](rhofloor/RhoFloor/Frontier/Track2.lean)): `x`-only non-antisymmetric rational-bank floor ($n - 1 \le 6BD$) and shared-wire Möbius floor for general short Weierstrass curves, instantiated on `secp256k1` ($B = 2^{160}$), plus fake full-rank $K_{3,7}$ and rational-circuit walls.
- **Track 3** ([`Track3.lean`](rhofloor/RhoFloor/Frontier/Track3.lean)): quadratic-to-tensor bridge ($\mathrm{MC}_{\deg \le 2}(\mathrm{MM}_n) \ge R_{\mathbb{F}_2}(\mathrm{MM}_n)/2$), cubic breakdown of quadratic invariants, and launched the sibling Track 3 effort on $\mathrm{MC}(\mathrm{Mul}_5) = 13$.
- **Track 4** ([`Track4.lean`](rhofloor/RhoFloor/Frontier/Track4.lean)): MUB / MVEE / Frobenius spectral walls on sign-rank and real-LTF barriers.
- **Track 5** ([`Track5.lean`](rhofloor/RhoFloor/Frontier/Track5.lean)): $I_{\mathrm{bool}}$-adic curvature and $\mathrm{Res}(\oplus)$ seam conservation (`seam_conservation_cover`, `symplectic_ip_ksound_cover_card_ge_two_pow` over $\mathbb{F}_4$).

### Era 8 (Dec 13 Mid-Day): The Five Fences & Spa Day (`Tracks 6–10` + `SpaDay`)
- **Track 6** ([`Track6.lean`](rhofloor/RhoFloor/Frontier/Track6.lean)): paired-sine & Raph-Levien ($c = 1/10$) witnesses boosting conditional `(G4, E1)` single-key `secp256k1` floors to `85.8M` SR (`132.3M` cosine), `THR ∘ THR ≥ 17`, `MAJ ∘ Poly₂ ≥ 13`, `SYM ∘ AND₂ ≥ 166`; Walls 6A/6B; and Step 1 `(U_z, B_z)` Lang-isogeny twist-killing polynomials.
- **Track 7** ([`Track7.lean`](rhofloor/RhoFloor/Frontier/Track7.lean)): oriented-parabola determinant geometry and 3 Rim Walls on `signRank`.
- **Track 8** ([`Track8.lean`](rhofloor/RhoFloor/Frontier/Track8.lean)): first degree-3 and unbounded affine-stepped $\mathrm{MM}_n$ cubic-wire erasure ($1/8$ constant) + exact three-way Degree-4 Wall.
- **Track 9** ([`Track9.lean`](rhofloor/RhoFloor/Frontier/Track9.lean)): true Affine-MVEE volume optimality on $\mathbb{R}^{65}$ and 18-guard $\mathbb{R}^{258}$ walls.
- **Track 10** ([`Track10.lean`](rhofloor/RhoFloor/Frontier/Track10.lean)): sharp $b = m + 2r$ adaptive bilinear surjectivity over every field $K$.
- **Spa Day** ([`SpaDay.lean`](rhofloor/RhoFloor/Frontier/SpaDay.lean)): Fourier/Weyl-squaring rigidity (crediting Yoshimuta & Obuchi), exact $\mathrm{MC}(\mathrm{TruncMul}_3) = \mathrm{MC}(\mathrm{Cross}_3) = 5$, and **unrestricted arbitrary-depth $\mathrm{MC}(\mathrm{F2MM}_2) = 7$** (crediting Obuchi–Tulsyan).

### Era 9 (Dec 13 Afternoon): The Four-Lane Explosion (`Tracks 11–20` & Palomar Packaging)
Four parallel research lanes delivered new formal theorems:
1. **Elliptic / Weil Arc (`Tracks 11 → 16 → 18`):**
   - **Track 11** ([`Track11.lean`](rhofloor/RhoFloor/Frontier/Track11.lean)): concrete elliptic-group wiring (`weierstrassGroupToFixedGen`, `secp256k1FixedGen`, unconditional Hasse theorem `shortWeierstrass_hasse_bound`) and arbitrary-genus Bombieri (1973) Stepanov engine.
   - **Track 16** ([`Track16.lean`](rhofloor/RhoFloor/Frontier/Track16.lean)): Artin–Schreier Bombieri–Stepanov Fence 2 + all-$m$ Lang exact sequence resolving both $n \mid m$ and $p \mid m$.
   - **Track 18** ([`Track18.lean`](rhofloor/RhoFloor/Frontier/Track18.lean)): **100% unconditional sharp Weil additive character-sum bounds** ($\le 4\sqrt{p}$ for $\eta \ne 0$, $\le 3\sqrt{p}$ for $\eta = 0$, $\alpha = 0$ slice) on all smooth elliptic curves over $\mathbb{F}_p$ ($p \ge 5$) and literal `secp256k1` — zero étale cohomology.
2. **Matrix Multiplication & Hyperbolic Sheet-Cover Arc (`Tracks 12 → 14 → 17 → 19 → 20`):**
   - **Track 12** ([`Track12.lean`](rhofloor/RhoFloor/Frontier/Track12.lean)): polarized $1/4$ degree-3 erasure and bounded-rank degree-4 peeling.
   - **Track 14** ([`Track14.lean`](rhofloor/RhoFloor/Frontier/Track14.lean)) & **Track 17** ([`Track17.lean`](rhofloor/RhoFloor/Frontier/Track17.lean)): hyperbolic sheet-cover theory ($6 - 4\sqrt{2}$, square $X Y^T$ classification, odd-$b$ lower bound $\ge q^{2k} + 2$).
   - **Track 19** ([`Track19.lean`](rhofloor/RhoFloor/Frontier/Track19.lean)): **exact pointwise-sharp $c^*(n, h, K) = n - \lfloor\sqrt{h}\rfloor$ over every field $K$** (including $\mathbb{F}_2$) with matching $D \times D$ block obstruction, removing Strassen's large-field restriction.
   - **Track 20** ([`Track20.lean`](rhofloor/RhoFloor/Frontier/Track20.lean)): **complete rectangular $X Y^T$ codim-$(b - m + 1)$ surjectivity** (strictly coupled included!) over every field $K$, exact $\mathrm{minAvoidCodim}(2, b, K) = b$, exact $\mathrm{cover}(Q_3^{-1}(0), \mathbb{F}_q) = q^2 + q$, and asymptotically optimal $(1 + O(2^{-k})) 2^{2k}$ odd-$b$ covers over $\mathbb{F}_2$.
3. **Exact Unrestricted Multiplicative Complexity Arc (`Tracks 13 → 15` + Sibling Track 3):**
   - **Track 13** ([`Track13.lean`](rhofloor/RhoFloor/Frontier/Track13.lean)): **exact unrestricted $\mathrm{MC}(\mathrm{TruncMul}_4) = \mathrm{MC}(\mathrm{CycMul}_4) = 8$** inside the Lean 4 kernel, featuring an analytic Pfaffian proof (`a2_pf4_linear_eq`) that eliminated 512-case enumeration.
   - **Track 15** ([`Track15.lean`](rhofloor/RhoFloor/Frontier/Track15.lean)): **unrestricted $7 \le \mathrm{MC}(\det_3) \le 8$**, exact $\mathrm{MC}(\det_3|_{a=0}) = 6$, and $\mathrm{MC}(\mathrm{TruncMul}_{n+1}) \ge \mathrm{MC}(\mathrm{TruncMul}_n) + 2$ (lifting Track 13 to $\mathrm{MC}(\mathrm{TruncMul}_n) \ge 2n$ and $10 \le \mathrm{MC}(\mathrm{TruncMul}_5) \le 11$).

### Era 10 (Dec 13 Evening): Unconditional Full `E1`, Zero-Hypothesis Taproot, Ben Carman PRs #1–#5, Track 23 (`1/2 → 1`), Track 25 (`GF(2^n) ≥ 2n+1`), & Dual-Approved `MC(Mul₅) = 13` (20-for-20 & 6-for-6!)
- **Track 21** ([`Track21.lean`](rhofloor/RhoFloor/Frontier/Track21.lean)): **100% unconditional full `E1` Lang-twisted sharp Weil bounds** ($\alpha \ne 0$ AND $\alpha = 0$, $\le 4\sqrt{p}$ / $\le 3\sqrt{p}$) via Multi-Pole Bombieri–Stepanov (zero étale cohomology) on all smooth elliptic curves ($p \ge 5$), NIST $a = -3$ curves, and literal `secp256k1`.
- **Track 22** ([`Track22.lean`](rhofloor/RhoFloor/Frontier/Track22.lean)): exponential `E1`-only (zero `G4`!) forward Bitcoin Taproot / BIP-32 key-tweak parity circuit floors (`signRank > 2^{124}/2^{125}`, `UPP ≥ 125/126`, `THR_W ∘ RealLTF > 2^{117}`, **`THR_s ∘ THR ≥ 57`** on `secp256k1`; `> 2^{257}`, **`≥ 102/103`** on `P-521`), exact 50/50 BIP-340 `y_parity` balance & `LSB(x)` equidistribution, unconditional $\le 12\sqrt{p}$ additive `G4`, global `secp256k1` $C_c$ smoothness, and `E1 → G4` Parseval RMS ($\le 9\sqrt{p}$).
- **Ben Carman's 7 Merged Collaborator PRs** (all 0-`sorry`, 0-`native_decide`, standard axioms):
  - **PR #1** ([`BitcoinPQShrincsVsP521Floor.lean`](rhofloor/RhoFloor/BitcoinPQShrincsVsP521Floor.lean)): `P-521` MOV $> 2^{128}$ / twist $> 2^{93}$, 1997 `srand48(871002724)` block `#1,136` seed provenance, canonical $(p+1)/4$ square roots, RFC 9380 SSWU $Z = -4$ unique minimality, exact CM discriminant factorization.
  - **PR #2** ([`ECPP.lean`](rhofloor/RhoFloor/ECPP.lean), [`P521UnconditionalECPP.lean`](rhofloor/RhoFloor/P521UnconditionalECPP.lean)): general Goldwasser–Kilian ECPP verifier + 76-step Lean-kernel certification of all five giant `P-521` primes (`p521_n`, `p521_q_twist`, `p521_nm1_p391`, `p521_qtw_m1_q365`, `p521_cm_q277`), exact 519-bit MOV and 458-bit twist MOV orders, and squarefree CM conductor $f = 1$.
  - **PR #3** ([`SemaevS3S4Identities.lean`](rhofloor/RhoFloor/SemaevS3S4Identities.lean), [`MersenneSwapAndMV8x.lean`](rhofloor/RhoFloor/MersenneSwapAndMV8x.lean)): universal $S_3$ cubic trace, `P-521` Waring rank-5, $S_4$ Ferrari resolvent & square discriminant; exact functional-indicator EAC swap ranks, `M-V8x` Mersenne BTN folding, and $\rho \ge 1/\sqrt{2}$ Euclidean split-cut tightening.
  - **PR #4** ([`P521UnconditionalWeil.lean`](rhofloor/RhoFloor/P521UnconditionalWeil.lean), [`P521UnconditionalLang.lean`](rhofloor/RhoFloor/P521UnconditionalLang.lean)): 100% unconditional `p521_addOrderOf_G`, cofactor-1 `#E_{P-521}(𝔽_p) = p521_n`, sharp Weil bounds, and all-$m$ Lang exact sequence on literal `NIST P-521`.
  - **PR #5** ([`SemaevPCGroebnerFloor.lean`](rhofloor/RhoFloor/SemaevPCGroebnerFloor.lean)): **closes Open Problem #8** — char-$p$ mixed-radix Hard Lefschetz + Schur-concave sparse dynamic Polynomial Calculus (Buchberger / F4 / F5 / XL / Macaulay-matrix, zero Fröberg conjectures) degree & exponential monomial-size lower bounds directly on literal `semaevS3`/`semaevS4`:
    - `secp256k1` $S_3$: $D_{\mathrm{PC}} \ge 46$ (locked at $45$), Macaulay width $> 2^{139}$, sparse size $\ge 1.98 \times 10^9$;
    - `secp256k1` $S_4$: $D_{\mathrm{PC}} \ge 42$ (locked at $41$), Macaulay width $> 2^{141}$, sparse size $\ge 1.23 \times 10^{17}$;
    - `NIST P-521` $S_3$: $D_{\mathrm{PC}} \ge 90$ (locked at $89$), Macaulay width $> 2^{282}$, sparse size $\ge 4.82 \times 10^{17}$;
    - `NIST P-521` $S_4$: $D_{\mathrm{PC}} \ge 75$ (locked at $74$), Macaulay width $> 2^{271}$, sparse size $\ge 1.48 \times 10^{21}$.
  - **PR #6** ([`SemaevRoABPIPSAndSplitFloor.lean`](rhofloor/RhoFloor/SemaevRoABPIPSAndSplitFloor.lean), [`SemaevTensorIPSBridge.lean`](rhofloor/RhoFloor/SemaevTensorIPSBridge.lean)): unconditional exponential any-order `roABP-IPS` & Split-Semaev width floors across arbitrary injective non-affine encodings (`P-521` $S_3$ `> 2^{172}` / `> 2^{85}`, $S_4$ `> 2^{126}` / `> 2^{61}`, Split `> 2^{63}`; `secp256k1` $S_3$ `> 2^{83}` / `> 2^{41}`, $S_4$ `> 2^{60}` / `> 2^{28}`, Split `> 2^{30}`), exact algebraic border-rank collapse over every field $K$, 3-way border CP tensor rank (`> 2^{126}` / `> 2^{60}`), BTN piece subadditivity, bounded-mix $\Sigma\Pi\Sigma$ `IPS_lin`, and unrestricted formula `IPS_lin` transfer (`> 172` / `> 83`).
  - **PR #7** ([`XedniLiftingAndERHRigidity.lean`](rhofloor/RhoFloor/XedniLiftingAndERHRigidity.lean)): elementary `ExplicitABC → Szpiro`, unconditional nontrivial integral Weierstrass lift height barriers (`> 2^{1044}` / `> 2^{1562}` on `P-521`; `> 2^{515}` / `> 2^{769}` on `secp256k1`) with conditional `ABC` radical explosion, unconditional CM discriminant rigidity (`|D_secp| = 3 · f_secp²` vs. `2^{246} < D_K` on `P-521`), and Littlewood–Bach ERH class-number bounds (`> 2^{116}` crater, `> 2^{254}` full).
- **Track 23 Shatters `1/2 → 1` (`7dff376`):** [`Track23.lean`](rhofloor/RhoFloor/Frontier/Track23.lean) (`5,933` LOC, 22 public theorems, pure Mathlib4) proves optimality of the universal $2t$ cubic-to-quadratic affine-erasure coefficient and then **bypasses degree-2 erasure altogether** via a self-contained `RM(3, N)` quarter-weight dichotomy + shared two-argument polar-form separable span:
  $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{\mathrm{cubicSpanDim}(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C),$$
  doubling Track 19's $\liminf t / n^2 = 1/2 \to 1$ (and quadrupling Track 12's $1/4 \to 1$ under external $\omega \ge 9/4$) for arbitrary-depth degree-3 and unbounded-degree `IsAffineSteppedAbove 3` circuits, plus factor-2 `IsAffineSteppedAbove 2`, bounded-rank degree-4 ($d_2 + r \cdot d_3$), $\mathrm{MM}_{\lfloor\sqrt{n}\rfloor}$ beating Track 19's sandwich wall via general linear output projection, and exact $\mathrm{MM}_{n/2}$ on codim-$n^2$ graphs $\{(A, A)\}$ and $\{(A, A^T)\}$.
- **Track 25 Unconditional Analytic Bias-Sharing (`9a260a6`, 20-for-20 Astra Sweep!):** [`Track25.lean`](rhofloor/RhoFloor/Frontier/Track25.lean) (`8,158` LOC, 60 public theorems, pure Mathlib4, sparked by Upgrade B6) delivers a 100% analytic arbitrary-depth Lean 4 proof (zero finite replay, formal sharpness witnesses at $m = 2, 4$) showing that any $d \ge 2$ outputs linearly independent modulo affine functions with max Walsh bias $\le 2^{-m}$ require $\ge d + m$ ANDs ($m \ge 3$) and $\ge d + m + 1$ ANDs ($m \ge 5$), giving basis-/modulus-independent corollaries $\mathrm{MC}(\mathrm{GF}(2^n)) \ge 2n$ ($n \ge 3$) and $\mathrm{MC}(\mathrm{GF}(2^n)) \ge 2n + 1$ ($n \ge 5$: **AES $\mathrm{GF}(2^8) \ge 17$**, **GCM $\mathrm{GF}(2^{128}) \ge 257$**, **NIST B-233 $\ge 467$**, **NIST B-283 $\ge 567$**), independent of Mirwald–Schnorr.
- **Sibling Track 3 Milestones (Unanimous Dual-Referee `MC(Mul₅) = 13` + Audited Modular Multiplication Floors):**
  - **Unconditional Lean 4 $\mathrm{MC}(\mathrm{Mul}_5) = 13$:** Discharged all 45/45 orbit views, 606 line shards, and 106 residual enlarged planes inside Lean 4 (`Mul5Grid.mul5_exact`, strictly `[propext, Classical.choice, Quot.sound]`), passing **unanimous dual independent referee audits** (`Astra xhigh` + `Gemini-4-Carbon high`, zero P0–P2).
  - **Audited Modular Multiplication Paper + Compute Results:** Degree-filtration ($D + r - 2$) lower bounds proving unrestricted arbitrary-depth binary AND lower bounds (even on canonical valid pairs $0 \le x, y < p$) **`MC(x * y mod Secp256k1.p) ≥ 515`** and **`MC(x * y mod (2^521 - 1)) ≥ 1,052`** passed independent adversarial audit (`SOUND`, zero P0/P1) and are now being formally verified in Lean 4 as **Track 28**.
- **Palomar Queue Reaches 7-for-7:**
  1. [`releases/palomar-queue/truncmul4-mc-8/`](releases/palomar-queue/truncmul4-mc-8/) (Track 13),
  2. [`releases/palomar-queue/polarized-mm-sharp-sqrt/`](releases/palomar-queue/polarized-mm-sharp-sqrt/) (Track 19),
  3. [`releases/palomar-queue/elliptic-weil-unconditional/`](releases/palomar-queue/elliptic-weil-unconditional/) (Track 18 + P-521 ECPP),
  4. [`releases/palomar-queue/det3-mc-7/`](releases/palomar-queue/det3-mc-7/) (Track 15),
  5. [`releases/palomar-queue/bitcoin-taproot-full-e1/`](releases/palomar-queue/bitcoin-taproot-full-e1/) (Track 21 + Track 22 + P-521 ECPP: **zero-hypothesis** unconditional full `E1` + literal `secp256k1` & `NIST P-521` Taproot key-tweak circuit floors, `14/14` theorems `Audit OK`!),
  6. [`releases/palomar-queue/mm-beyond-half-rm3/`](releases/palomar-queue/mm-beyond-half-rm3/) (Track 23: `RM(3, N)` quarter-weight dichotomy & `1/2 → 1` `MM_n` ceiling, `13/13` theorems `Audit OK`!),
  7. [`releases/palomar-queue/bias-sharing-gf2n-mc/`](releases/palomar-queue/bias-sharing-gf2n-mc/) (Track 25: 100% analytic non-quadratic `d + m + 1` bias-sharing & `MC(GF(2^n)) ≥ 2n + 1`, `30/30` headline theorems & `60/60` alignment declarations `Audit OK`!).

---

### Master Scorecard of Verified Assets

| Lane / Collection | Assets | Formalization Status | Headline Result |
| :--- | :--- | :--- | :--- |
| **Palomar Queue (7/7 Astra-Approved)** | `truncmul4-mc-8`, `polarized-mm-sharp-sqrt`, `elliptic-weil-unconditional`, `det3-mc-7`, `bitcoin-taproot-full-e1`, `mm-beyond-half-rm3`, `bias-sharing-gf2n-mc` (+ submitted `mul-mc-all-n`) | 100% `0 sorry`, standalone `Challenge`/`Solution`/`Audit` | Zero-hypothesis Taproot `THR_s ∘ THR ≥ 57`/`103` & full `E1`; Track 23 `1/2 → 1` `MM_n`; Track 25 analytic `d + m + 1` & `GF(2^n) ≥ 2n + 1`; `MC(TruncMul₄) = 8`; `c* = n - ⌊√h⌋`; `7 ≤ MC(det₃) ≤ 8` |
| **Frontier Tracks 1–27, 29, 30, 32 + SpaDay** | [`rhofloor/RhoFloor/Frontier/`](rhofloor/RhoFloor/Frontier/) | **25-for-25** consecutive Astra-approved, `0 sorry` | Track 32 multi-child BIP-32 `r`-pole `E1` & 24 concrete floor tuples; Track 30 `MM_n` beyond `h = n²` (`5/4 n²`), Coset Dickson `d_mix`, & tight deg-4; Track 26 literal `NIST P-521` sweep; Track 27 Projective/Jacobian Jacobi & 2-party shared BIP-340; Track 29 18-prime `secp384k1` ECPP & Semaev PC; Track 25 analytic `d + m + 1`; Track 23 `1/2 → 1`; Track 21 unconditional full `E1` |
| **Ben Carman PRs #1–#7** | `ECPP`, `P521Unconditional{ECPP,Weil,Lang}`, `SemaevS3S4Identities`, `MersenneSwapAndMV8x`, `SemaevPCGroebnerFloor`, `SemaevRoABPIPSAndSplitFloor`, `SemaevTensorIPSBridge`, `XedniLiftingAndERHRigidity` | 7/7 merged, `0 sorry` | 76-step ECPP for all 5 P-521 primes; Semaev $S_3$/$S_4$ dynamic PC, any-order `roABP-IPS`, border CP tensor rank, & formula `IPS_lin`; `ABC → Szpiro` Xedni lift & CM/ERH rigidity |
| **Era 5 Standalone Packages** | `bitcoin-3338-pq-suite`, `gf2n-aes-gcm-mc`, `b2-4n-floor-full`, `mul-mc-finite-ladder`, `packages/*` | All `0 sorry` | AES/GCM/B-233/B-283 MC; `4n` dispersers; PQ migration; BTN crossing width; Razborov–Smolensky |
| **Sibling Track 3 (`cave-math`)** | `mul5-grid`, `stability/{rank,sharing}`, `geometry/{product,degree,sign}` | **`MC(Mul₅) = 13` 45/45 Lean-proved & dual-referee APPROVED!** `geometry/product` audited `SOUND` (Lean port in Track 28); `stability/*` & `geometry/{degree,sign}` paper+compute | Unconditional Lean 4 `MC(Mul₅) = 13`; `MC(x*y mod secp_p) ≥ 515` & `P-521 ≥ 1,052`; `xy mod 31 ≥ 11`; $r \le 4.83\,\delta$ rank stability |

---

## Part 2: Blueprint Bounty Scorecard (`Blueprint1`–`Blueprint4`)

Status of every original Era 3 `bounty_*` leaf from [`rhofloor/sketches/blueprints/README.md`](rhofloor/sketches/blueprints/README.md):

| Blueprint & Leaf Bounty | Original Dec 6–7 Status | Current Status | Resolution / Current Frontier |
| :--- | :--- | :--- | :--- |
| **BP1 `#1B`** `bounty_cross_strip_eliminant_nonvanishing_of_n_ne_p` | `0 sorry` | **SOLVED** | Proved via `CrossStripEliminant.curve_vanishing_implies_anomalous`. |
| **BP1 `#1A`** `bounty_shared_wire_cross_strip_eliminant` | `sorry` | **PARTIALLY BYPASSED / OPEN IN FULL** | [`Track2.lean`](rhofloor/RhoFloor/Frontier/Track2.lean) solved non-antisymmetric rational banks & shared-wire Möbius routers ($n - 1 \le 6BD$) and sealed the fake full-rank $K_{3,7}$ wall; arbitrary-fan-out cross-strip elimination past $k = 128$ remains open. |
| **BP2 `#2A`** `bounty_weil_hyperelliptic_char_sum` | `sorry` | **100% SOLVED** | Discharged unconditionally in [`WeilCharSumEngine.lean`](rhofloor/RhoFloor/WeilCharSumEngine.lean) and superseded by Tracks 18 & 21. |
| **BP2 `#2B`** `bounty_polya_vinogradov_from_weil` | `sorry` | **100% SOLVED** | Discharged unconditionally in [`SingleKeyExpMajTC0Floor.lean`](rhofloor/RhoFloor/SingleKeyExpMajTC0Floor.lean) (`isValidSecpX`: `MAJ ∘ RealLTF > 13.5M`, `THR ∘ THR ≥ 17`). |
| **BP2 `#2C`** `bounty_lsb_xlo_xhi_opNorm` (single-key `lsb(k)` opNorm) | `sorry` | **HALF-SOLVED (`E1` DONE; `G4` ACTIVE IN TRACK 24) + EXPONENTIAL COUSIN SOLVED** | **Flagship Win:** [`bitcoin-taproot-full-e1`](releases/palomar-queue/bitcoin-taproot-full-e1/) proved zero-hypothesis exponential Taproot key-tweak floors (`THR_s ∘ THR ≥ 57` on `secp256k1`, `≥ 103` on `P-521`) from `E1` alone! For literal single-key $(x_{\mathrm{lo}}, x_{\mathrm{hi}}) \mapsto \mathrm{lsb}(k)$, Track 21 discharged `E1` and Track 22 proved additive `G4`, smoothness, and $\eta_2 = 0$ splitting — leaving non-trivial $(\alpha, \beta, \eta)$ on genus-4 $C_c$ (active Track 24). |
| **BP3 `#3A`** `bounty_multioutput_coupled_and_peeling` & `..._residual_core_gt_256` | `sorry` ($\mathrm{MC}(\mathrm{secp}) > 512$) | **MAJOR PROGRESS (`x*y mod p ≥ 515` AUDITED, PORTING IN TRACK 28)** | [`SecpBeyond256MCFloor.lean`](rhofloor/RhoFloor/SecpBeyond256MCFloor.lean) proved unary $\mathrm{MC}(x \mapsto x^3 + 7) \ge 272$; sibling Track 3's Astra-`SOUND` degree-filtration proof gives two-input **`MC(x * y mod Secp256k1.p) ≥ 515`** and **`P-521 ≥ 1,052`** (now porting to Lean 4 in Track 28); full unary/multi-output curve-map peeling $> 512$ remains open. |
| **BP3 `#3B`** `bounty_isValidSecpX_hasse_jet_gt_256` | `sorry` ($\mathrm{MC} > 256$) | **OPEN (BARRIER CONFIRMED)** | Single-output $\mathrm{MC} > n$ remains open across complexity theory (see False Lead #8). |
| **BP4 `#4A`** `bounty_subquad_nc04_avoid_poly_time` | `sorry` | **OPEN** | Range Avoidance $\to$ circuit lower bounds frontier. |
| **BP4 `#4B`** `bounty_goldreich4_dual_pseudoExp` | `sorry` ($\mathbb{F}_2$ syzygy $\Omega(m)$) | **OPEN OVER $\mathbb{F}_2$ (SOLVED FOR SEMAEV OVER $\mathbb{F}_p$)** | Ben Carman PR #5 ([`SemaevPCGroebnerFloor.lean`](rhofloor/RhoFloor/SemaevPCGroebnerFloor.lean)) proved unconditional $\Omega(k)$ PC degree & exponential size for Semaev $S_3$/$S_4$ over $\mathbb{F}_p$, while Hard Lefschetz fails over $\mathbb{F}_2$ (False Lead #3). |

---

## Part 3: Cross-Era Retroactive Upgrades (with Live Status)

Because the repository grew rapidly across parallel tracks, newer engines repeatedly unlocked major upgrades to older modules. Below is the complete ledger of hypothesis-verified upgrades and their live status:

### Tier A — High-Leverage Drop-In Upgrades
1. **Upgrade A1 — Wire `Track21` + `P521UnconditionalECPP` + `Track11` into `Track22` (Zero-Hypothesis Taproot Floors):**
   - **Status: DONE & ASTRA-APPROVED!** Shipped as standalone Palomar package [`releases/palomar-queue/bitcoin-taproot-full-e1/`](releases/palomar-queue/bitcoin-taproot-full-e1/) (`14/14` headline theorems `Audit OK`), proving zero-hypothesis literal `secp256k1` (`signRank > 2^{124}/2^{125}`, `THR_s ∘ THR ≥ 57`) and literal `NIST P-521` (`signRank > 2^{257}`, `THR_s ∘ THR ≥ 102/103`) Taproot key-tweak floors.
2. **Upgrade A2 — Unconditional Generator-Averaged `lsb(k)` on Literal `NIST P-521`:**
   - **Status: IN FLIGHT (Track 26, bundled with B9).** Combines Ben Carman's `p521_n_prime`, `p521_p_prime`, and `p521_addOrderOf_G` with cubic Bézout collision + Schatten-4 generator-averaging (built cleanly with zero Era-2 heavy-shard imports) for 100% unconditional generator-averaged `lsb(k)` on literal `NIST P-521`.
3. **Upgrade A3 — Plug `Track19` ($c^* = n - \lfloor\sqrt{h}\rfloor$) into `Track12` (`1/4 → 1/2` Across Deg-3 & Deg-4):**
   - **Status: SUPERSEDED & SURPASSED BY TRACK 23 (`1/2 → 1`)!** [`Track23.lean`](rhofloor/RhoFloor/Frontier/Track23.lean) (and Palomar package [`releases/palomar-queue/mm-beyond-half-rm3/`](releases/palomar-queue/mm-beyond-half-rm3/)) delivers a single-module end-to-end bound doubling `1/2 → 1` for arbitrary-depth degree-3 and `IsAffineSteppedAbove 3` circuits, AND improving bounded-rank degree-4 to $d_2 + r \cdot d_3$.
4. **Upgrade A4 — Unrestricted-MC Namespace Bridges (`Track13 → Track15` inside `rhofloor`, & `SpaDay → mul-mc-all-n` v2):**
   - **Status: PARTIALLY DONE (`det3-mc-7` packaged) / QUEUED.** (`det3-mc-7` already packaged the Track 13/15 bridge standalone; bridging `SpaDay.mc_f2mm2_ge_7` into [`releases/mul-mc-all-n/MulMCAllN/MatrixBounds.lean`](releases/mul-mc-all-n/MulMCAllN/MatrixBounds.lean) removes the obsolete degree-2 restriction for v2.)
5. **Upgrade A5 — Discharge Abstract `E` & `hE1` Inside `Track1` & `Track6`:**
   - **Status: QUEUED.** Instantiating `secp256k1FixedGen` and `Track21.secp256k1_full_E1_sharp_weil` in [`Track1.lean`](rhofloor/RhoFloor/Frontier/Track1.lean) and [`Track6.lean`](rhofloor/RhoFloor/Frontier/Track6.lean) isolates `G4` as the sole remaining analytic hypothesis for `132.3M`-sign-rank single-key `lsb(k)`.

### Tier B — Medium Generalizations & De-Grinds
6. **Upgrade B6 — Formalize Analytic Bias-Sharing $\to$ Unrestricted $\mathrm{MC}(\mathrm{GF}(2^n)) \ge 2n + 1$ for ALL $n \ge 5$:**
   - **Status: DONE & ASTRA-APPROVED (Track 25, `9a260a6`) + PACKAGING AS PALOMAR #7!** [`Track25.lean`](rhofloor/RhoFloor/Frontier/Track25.lean) upgrades [`gf2n-aes-gcm-mc/`](gf2n-aes-gcm-mc/) to arbitrary depth across all $n \ge 5$: **AES $\mathrm{GF}(2^8): 16 \to 17$**, **GCM $\mathrm{GF}(2^{128}): 255 \to 257$**, **NIST B-233: $465 \to 467$**, **NIST B-283: $565 \to 567$**.
7. **Upgrade B7 — Apply `ECPP.lean` to Certify All 384-Bit `secp384k1` Primes Unconditionally:**
   - **Status: DONE & ASTRA-APPROVED (Track 29, 21-for-21)!** [`Track29.lean`](rhofloor/RhoFloor/Frontier/Track29.lean) certified all 18 giant `279–384`-bit primes across all 5 `secp384k1` candidates (`91` ECPP + `34` Pocklington steps), closed cofactor-1 `n < p` & `#E = c.n`, discharged Cheon & exact 383-bit MOV orders, and proved unconditional sharp Weil bounds (`≤ 4√p` / `≤ 3√p`) on all 5 curves.
8. **Upgrade B8 — Instantiate `SemaevPCGroebnerFloor` on `secp384k1` & Unified Zero-Hypothesis `NIST P-521` Seven-Shield Fortress:**
   - **Status: DONE & ASTRA-APPROVED (Track 29, 21-for-21)!** [`Track29.lean`](rhofloor/RhoFloor/Frontier/Track29.lean) instantiated radix-2 Semaev `S₃`/`S₄` direct dynamic PC lockout across all 5 `secp384k1` curves and built both zero-hypothesis Seven-Shield Fortresses (`roasbeefTwistOptB11` & `NIST P-521`) plus the cross-curve numeric ladder.
9. **Upgrade B9 — Unconditional Single-Key `isValidP521X` (`> 3.6×10^{16}` Neurons, `THR_s ∘ THR ≥ 34`) & Literal `P-521` `Track2` `x`-Only Routers:**
   - **Status: IN FLIGHT (Track 26, bundled with A2).** Closes the literal `NIST P-521` gap without importing Era-2 heavy shards.
10. **Upgrade B10 — De-Grind `releases/mul-mc-finite-ladder` (>100 MB, 136 Shards) & Lift $\mathrm{Mul}_{5,6} \dots \mathrm{Mul}_7$:**
    - **Status: UNBLOCKED BY DUAL-APPROVED `MC(Mul₅) = 13`!** Sibling Track 3 completed full 45/45 kernel certification of `MC(Mul₅) = 13` (`Astra xhigh` + `Gemini-4-Carbon high` approved); step induction can now lift $\mathrm{Mul}_{5,6} \ge 14$, $\mathrm{Mul}_6 \ge 15$, $\mathrm{Mul}_7 \ge 17$, retiring Era 5's giant brute-force shards.

### Tier C — Deep Cross-Lane Moonshots
11. **Upgrade C11 — Multi-Pole Bombieri–Stepanov on Genus-4 $C_c$ $\to$ Unconditional `G4`:**
    - **Status: IN FLIGHT (Track 24).** Lifts Track 21's multi-pole Stepanov engine to the genus-4 2-shift cover $C_c$ (building on Track 22's additive `G4`, global smoothness, and $\eta_2 = 0$ splitting) to make Track 6's `85.8M`/`132.3M` single-key `lsb(k)` floors 100% unconditional.
12. **Upgrade C12 — Wire `Track20`'s Sharp $\mathbb{F}_q$ Sheet-Cover Engine into `Track5` ($\mathrm{Res}(\oplus)$ over $\mathbb{F}_4$):**
    - **Status: IN FLIGHT (Track 31).** Specializes Track 20's field-universal $\mathrm{cover}(Q_3^{-1}(0), \mathbb{F}_4) = 20$ and $\ge 4^{b - m + 2}$ rectangular $X Y^T$ cover bounds directly into $\mathbb{F}_4$-sound seam conservation alongside attacking exact $\mathrm{cover}(Q_5^{-1}(0), \mathbb{F}_2) \in [18, 20]$ and $\mathrm{minAvoidCodim}(3, 4, K) \in [3, 4]$.
13. **Upgrade C13 — Combine `cave-math/stability/rank` ($r \le 4.83\,\delta$, $L \le r + 1$) with `Track25` & `MulMCAllN` Depth-Size Tradeoffs:**
    - **Status: EXPLORATORY.** Tests whether $\delta = 1$ slack at $k = 2n + 1$ can push $\mathrm{MC}(\mathrm{GF}(2^n)) \ge 2n + 2$ for large $n$ and sharpens size–multiplicative-depth tradeoffs for $\mathrm{Mul}_n$.
14. **Upgrade C14 — Fold `MersenneSwapAndMV8x` into `crossing-width-free-fermion` v2:**
    - **Status: QUEUED.** Merges Ben Carman's exact functional-indicator swap rank, $\rho \ge 1/\sqrt{2}$ Euclidean split-cut tightening, and `P-521` Mersenne BTN folding with [`packages/crossing-width-free-fermion/`](packages/crossing-width-free-fermion/).

---

## Part 4: Eight Verified False Leads (and Why Each Fails)

Auditing exact theorem hypotheses, field characteristics, and asymptotic inequalities eliminated eight tempting but **provably invalid** shortcuts:

1. **"Track 21's unconditional `E1` makes Track 6's `85.8M`/`132.3M` single-key `lsb(k)` floors unconditional."**
   - *Why it fails:* Track 6's single-key bit-split floors require **both** `E1` (now proved!) **and** `G4` on the genus-4 2-shift curve $C_c$ (still active in Track 24). Moreover, Track 22's unconditional `E1 → G4` Parseval RMS bound ($\sum_c \|B_c\|^2 \le 256 p^2$) cannot rescue a $2^b$-column bit split: by Cauchy–Schwarz, $\sum_{v_2 < 2^b} |B_c| \le 16 p \cdot 2^{b/2} > p$, strictly worse than the trivial bound $p$ for every $b \ge 0$.
2. **"Track 21's full `E1` discharges Gowers $U^3$ (`MAJ ∘ Poly₂`) or $U^4$/$U^5$ floors."**
   - *Why it fails:* `E1` bounds linear scalar phases $e_n(\alpha k)$ ($U^2$), not quadratic phases $e_n(\alpha k^2)$ ($U^3$, which requires an 8-point cube sum on a higher-genus fiber product) or $U^4$/$U^5$.
3. **"Ben Carman's mixed-radix Hard Lefschetz upgrades `Goldreich4` PC/PCR/`Res(⊕)` over $\mathbb{F}_2$."**
   - *Why it fails:* `mixedRadix_hardLefschetz_injective` strictly requires $\mathrm{char}\,K = 0$ or $\mathrm{char}\,K > M = \sum(B_i - 1)$, because the $\mathfrak{sl}_2$ identity divides by $r! \prod (M - 2r - j)$. Over $\mathbb{F}_2$, Hard Lefschetz collapses completely for every $M \ge 2$.
4. **"Non-quadratic bias sharing ($d + m + 1$) upgrades `SecpBeyond256MCFloor` ($x \mapsto x^3 + 7 \bmod p$), $\mathrm{Mul}_n$, $\mathrm{F2MM}_n$, or $\det_3$."**
   - *Why it fails on all four:*
     - $x \mapsto x^3 + 7 \bmod p$: translating an arbitrary Boolean mask $(-1)^{\alpha \cdot x}$ on $\mathbb{F}_2^{256}$ into the $\mathbb{Z}/p\mathbb{Z}$ additive Fourier basis incurs $L^1$ norm up to $\sqrt{p} = 2^{128}$ (Parseval), wiping out Weil's $\sqrt{p}$ saving.
     - $\mathrm{Mul}_n$: output $c_0 = a_0 b_0$ has polar rank $2$ ($m = 1$), and taking $d$ middle outputs yields $d + (n - d + 1) + 1 = n + 2 < 2n + \Omega(\sqrt{n})$.
     - $\mathrm{F2MM}_n$: minimum nonzero combination polar rank is $2n$ ($m = n, d = n^2$), giving $n^2 + n + 1 < 2n^2 - n$ for all $n \ge 3$.
     - $\det_3$: single output ($d = 1 < 2$) violates $d \ge 2$, and $\mathrm{wt}(\det_3) = 168/512$ forces zero-mask bias $B \ge 11/32$ (vacuous slack $\delta \approx 5.46$).
5. **"`Track15.mc_truncMul_step` ($\mathrm{MC}(\mathrm{TruncMul}_{n+1}) \ge \mathrm{MC}(\mathrm{TruncMul}_n) + 2$) directly proves $\mathrm{MC}(\mathrm{Mul}_{n+1}) \ge \mathrm{MC}(\mathrm{Mul}_n) + 2$."**
   - *Why it fails:* Eliminating $(a_n, b_n)$ by nonlinear substitutions leaves $\mathrm{TruncMul}_n$'s outputs $c_0, \dots, c_{n-1}$ untouched, whereas full $\mathrm{Mul}_n$'s high outputs $c_n, \dots, c_{2n-2}$ depend on $(a_n, b_n)$ and are corrupted by any nonzero nonlinear substitution.
6. **"`Track19`'s sharp polarized extraction ($c^* = n - \lfloor\sqrt{h}\rfloor$) alone breaks $\liminf t/n^2 = 1/2$ for degree-3 $\mathrm{MM}_n$."**
   - *Why it fails (and how Track 23 solved it):* Track 19 proved $c^*(n, h, K) = n - \lfloor\sqrt{h}\rfloor$ is pointwise exact, and Track 23 proved the universal cubic-to-quadratic affine-erasure coefficient $c_{3\to 2} = 2$ is also exact — so pure degree-2 erasure caps strictly at $h = 2t = n^2 \iff t = n^2/2$. Shattering $1/2 \to 1$ in **Track 23** required abandoning degree-2 erasure via the `RM(3, N)` quarter-weight dichotomy + shared separable polar-form span.
7. **"`Track21`'s unconditional `E1` automatically plugs into abstract `PrimeWeierstrassFixedGen` records in `Track1`/`Track6`."**
   - *Why it fails:* `PrimeWeierstrassFixedGen p n` is an abstract record whose `ptX, ptY` are not constrained to be a group homomorphism $k \mapsto k \cdot G$; one must first instantiate `E` through [`Track11.lean`](rhofloor/RhoFloor/Frontier/Track11.lean) (`weierstrassGroupToFixedGen` / `secp256k1FixedGen`).
8. **"`stability/rank` cracks Blueprint `#3B` ($\mathrm{MC}(\mathrm{isValidSecpX}) > 256$)."**
   - *Why it fails:* By Parseval on 256 bits, every single Boolean function has Walsh bias $B \ge 2^{-128}$ ($m \le 128$). Even at maximal ANF degree $255$ ($L \ge 8$), $r + 1 \ge 8 \implies \delta \ge 7/4.83 \approx 1.45$ yields at most $\mathrm{MC} \ge 130 \ll 256$, and still hits the $\mathbb{Z}/p\mathbb{Z} \leftrightarrow \mathbb{F}_2^{256}$ $L^1$ barrier.
