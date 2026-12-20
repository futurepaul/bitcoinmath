# Wave 44A (Sketch 73) — Complete Proofs, Live `secp256k1`/`NIST P-521` `FROST`/`MuSig2`/Hybrid/Commit-Reveal Telemetry, & Verbatim Lean 4 Audit Logs (`RhoFloor/BitcoinHybridAndThresholdSchnorrFloor.lean`)

- **Executive Summary:** [`73-bitcoin-3338-hybrid-commit-reveal-and-frost.md`](73-bitcoin-3338-hybrid-commit-reveal-and-frost.md)
- **Lean 4 Module:** [`RhoFloor/BitcoinHybridAndThresholdSchnorrFloor.lean`](../RhoFloor/BitcoinHybridAndThresholdSchnorrFloor.lean) (`2,083` lines, `445` kernel-checked declarations, `bad=0`, `banned_token_hits=0`, `0` errors, `0` warnings, `0` `RhoFloor.*` imports — 100% self-contained on Mathlib)
- **Reproducible Workbench:** [`colab-bitcoin-hybrid-frost/`](colab-bitcoin-hybrid-frost/) (`exp1`: `3.1054s`, `exp2`: `2.6600s`, `exp3`: `0.0002s`, compact [`results.json`](colab-bitcoin-hybrid-frost/results.json) `32,588 B = 31.82 KB < 500 KB`, pure-stdlib zero-float [`verify_exact_witnesses.py`](colab-bitcoin-hybrid-frost/verify_exact_witnesses.py): **`4/4` exact suites `100% PASS` in `47 ms`**).

---

## 1. Part 1 — Complete Proofs & Telemetry for Dual-Signature Hybrid AND vs. OR Combiners

### 1.1 Formal Adaptive EUF-CMA Reduction & Zero-Loss Finite-Space Advantage Ceiling

We model any deterministic-signing signature scheme `SigScheme PK SK Msg Sig` by `(Seed, keygen, sign, verify, correct)` and any fully adaptive chosen-message adversary as an interactive finite decision tree `OracleAdv Msg Sig (Msg × Sig)` receiving `pk : PK` (`EUFCMAAdv PK Msg Sig := PK → OracleAdv Msg Sig (Msg × Sig)`). Executing `adv pk` against oracle `O = S.sign sk` deterministically yields both:
- Final candidate forgery `(m*, σ*) := (adv pk).runOut (S.sign sk)`, and
- Exact chronological query transcript `log := (adv pk).runLog (S.sign sk)`.

`IsEUFCMAForgery S pk sk adv` holds iff `S.verify pk m* σ* = true ∧ m* ∉ log`.

For the **AND-combiner** `hybridAndScheme S₁ S₂`:
$$\mathrm{verify}((pk_1, pk_2), m, (\sigma_1, \sigma_2)) \;:=\; S_1.\mathrm{verify}(pk_1, m, \sigma_1) \;\wedge\; S_2.\mathrm{verify}(pk_2, m, \sigma_2).$$

1. **Exact Black-Box Wrappers (`reduceAndToLeft`, `reduceAndToRight`):**
   - Given fixed `(pk₂, sk₂)`, `reduceAndToLeft S₂ pk₂ sk₂ adv` maps each adaptive query `m` of `adv (pk₁, pk₂)` to a query `m` to `S₁`'s oracle returning `σ₁`, internally computes `σ₂ := S₂.sign sk₂ m`, feeds `(σ₁, σ₂)` back to `adv`, and upon termination `.done (m*, (σ₁*, σ₂*))` outputs `(m*, σ₁*)`.
   - Structural induction on `OracleAdv` (`reduceAdvLeft_runOut`, `reduceAdvLeft_runLog`, `reduceAdvRight_runOut`, `reduceAdvRight_runLog`) proves:
     $$\mathrm{runLog}_{\mathcal{R}_1} = \mathrm{runLog}_{\mathcal{A}}, \qquad \mathrm{runLog}_{\mathcal{R}_2} = \mathrm{runLog}_{\mathcal{A}}, \qquad \mathrm{runOut}_{\mathcal{R}_1} = (m^*, \sigma_1^*), \qquad \mathrm{runOut}_{\mathcal{R}_2} = (m^*, \sigma_2^*).$$
   - Because `Bool.and_eq_true` splits `S₁.verify pk₁ m* σ₁* && S₂.verify pk₂ m* σ₂* = true` into BOTH conjuncts, **`hybrid_and_combiner_reduces_to_both`** extracts simultaneous valid EUF-CMA forgeries against `S₁` AND `S₂` with identical message and identical query log.
2. **Exact Finite-Space Advantage Bound (`hybrid_and_eufcma_advantage_le_min`):**
   Let $N_1 = |\mathrm{Seed}_1| > 0$, $N_2 = |\mathrm{Seed}_2| > 0$. By Fubini summation over `S₁.Seed × S₂.Seed`:
   $$\frac{1}{N_1 N_2}\sum_{(s_1, s_2)} \mathbf{1}\bigl[\text{Win}_{\mathrm{AND}}(s_1, s_2)\bigr] \;\le\; \frac{1}{N_2}\sum_{s_2}\left(\frac{1}{N_1}\sum_{s_1} \mathbf{1}\bigl[\text{Win}_{S_1}(s_1; s_2)\bigr]\right) \;\le\; \varepsilon_1,$$
   and symmetrically $\le \varepsilon_2$, giving $\mathrm{Adv}_{\mathrm{AND}}(\mathcal{A}) \le \min(\varepsilon_1, \varepsilon_2)$ with **zero security loss**.
3. **Zero-Cost Shor / PQ-Break Survival (`hybrid_and_survives_quantum_shor_and_pq_bug`):**
   Even if `adv` takes an explicit `UniversalForgerOracle EC` (a 0-cost Shor oracle satisfying `∀ pk m, EC.verify pk m (forge pk m) = true`), `reduceAndToRight` still simulates `EC` using its own `(pk_ec, sk_ec)` and extracts a valid `EUFCMAForger PQ pk_pq sk_pq` with zero loss; symmetrically a `UniversalForgerOracle PQ` still leaves a zero-loss `EUFCMAForger EC pk_ec sk_ec`.
4. **OR-Combiner Failure Counterexamples (`hybrid_or_broken_by_single_break`, `hybrid_tagged_or_broken_by_single_break`):**
   For BOTH `hybridOrScheme` (`||`) and `hybridTaggedOrScheme` (`Sum Sig₁ Sig₂`), given ANY `break₁ : UniversalForgerOracle S₁` and target `mStar`, the `0`-query adversary `fun pk => .done (mStar, (break₁.forge pk.1 mStar, σ₂Dummy))` (or `Sum.inl (break₁.forge pk.1 mStar)`) satisfies `runLog = []` (hence `mStar ∉ []`) and `verify = true` on EVERY `(pk, sk)`!

### 1.2 Exp 1A Live Simulation Tables (`exp1_hybrid_combiners_and_commit_reveal.py`, `3.1054s`)

#### Table 1A — Real `secp256k1` BIP-340 Schnorr + Real `SHA-256` `WOTS+` (`w = 16`, `67` Chains) Combiner Trials (`25` Fresh Keypairs)

| Scenario | `hybridAndScheme` (`EC && PQ`) | `hybridOrScheme` (`EC \|\| PQ`) | `hybridTaggedOrScheme` (`inl EC \| inr PQ`) | Signing Queries Used |
|---|---:|---:|---:|---:|
| Honest signing & verification | **`25 / 25` (`100%`)** | `25 / 25` (`100%`) | `25 / 25` (`100%`) | — |
| **Attack 1:** 0-cost Shor oracle on `secp256k1` (`EC` broken, `PQ` intact) | **`0 / 25` (`0%` bypass!)** | **`25 / 25` (`100%` BROKEN!)** | **`25 / 25` (`100%` BROKEN!)** | **`0`** |
| **Attack 2:** 0-cost Classical break oracle on `WOTS+` (`PQ` broken, `EC` intact) | **`0 / 25` (`0%` bypass!)** | **`25 / 25` (`100%` BROKEN!)** | **`25 / 25` (`100%` BROKEN!)** | **`0`** |

#### Table 1B — Exact `Fraction` Finite-Space Advantage Matrix Audit (`|Seed₁| = 8, |Seed₂| = 8`, `64` Combined Keypairs)

| Adversary Profile | Exact $\mathrm{Adv}_{\mathrm{AND}}$ | $\max_{s_2} \mathrm{Adv}_{S_1}$ | $\max_{s_1} \mathrm{Adv}_{S_2}$ | Ceiling $\min(\max \mathrm{Adv}_{S_1}, \max \mathrm{Adv}_{S_2})$ | Verified $\mathrm{Adv}_{\mathrm{AND}} \le \min$ |
|---|---:|---:|---:|---:|---|
| `quantum_shor_ec_broken_pq_safe` | `1/8` | `1/1` | `1/8` | `1/8` | **TRUE (exact tight)** |
| `classical_pq_broken_ec_safe` | `1/8` | `1/8` | `1/1` | `1/8` | **TRUE (exact tight)** |
| `correlated_partial_break` | `11/64` | `3/8` | `1/2` | `3/8` | **TRUE (`11/64 ≤ 24/64`)** |
| `independent_quarter_eighth` | `1/32` | `1/4` | `1/8` | `1/8` | **TRUE (`1/32 ≤ 4/32`)** |

---

## 2. Part 2 — Complete Proofs & Telemetry for 2-Phase Quantum-Safe Commit-Reveal (`BIP-360` / `#3338`)

### 2.1 Exhaustive Case Analysis of `commit_reveal_frontrun_implies_hash_break`

Let a UTXO be locked to `pkHash = H_pk(pk)` (with `pk` never published on-chain), and let consensus enforce confirmation maturity `confirmDelay = k ≥ 1`:
$$\mathrm{ValidCommitRevealSpend}(P, \mathrm{pkHash}, c_1, r_2) \;\iff\; c_1.\mathrm{commitHeight} + k \le r_2.\mathrm{revealHeight} \;\wedge\; H_{\mathrm{pk}}(r_2.\mathrm{pk}) = \mathrm{pkHash} \;\wedge\; H_{\mathrm{commit}}(r_2.\mathrm{txBody}, r_2.\mathrm{salt}, r_2.\mathrm{pk}) = c_1.\mathrm{digest}.$$

Suppose an adversary equipped with an **instantaneous Shor oracle** `shor : InstantShorOracle S` (`∀ pk, S.pkOf (shor.recoverSK pk) = pk`) attempts a conflicting spend `rAdv` (`rAdv.txBody ≠ rHonest.txBody`) confirming at height `rAdv.revealHeight ≤ rHonest.revealHeight` via some Phase-1 commitment `cAdv`:
1. **Case A (`reuseHonest`: `cAdv = cHonest`):** Both `(rAdv.txBody, rAdv.salt, rAdv.pk)` and `(rHonest.txBody, rHonest.salt, rHonest.pk)` hash under `H_commit` to `cHonest.digest`, yet their first coordinates differ (`rAdv.txBody ≠ rHonest.txBody`) $\implies$ **exact `H_commit` collision** (`commit_reuse_implies_commit_collision`).
2. **Case B (`preRevealCommit`: `cAdv` created from pre-reveal `(txPre, saltPre, pkPre)` before Phase 2 reveals `pk`):**
   - If `H_pk(pkPre) = pkHash`, the adversary already found an **exact pre-reveal `H_pk` preimage** before `pk` was ever revealed!
   - Otherwise `H_pk(pkPre) ≠ pkHash = H_pk(rAdv.pk)`, so `rAdv.pk ≠ pkPre`, hence `(rAdv.txBody, rAdv.salt, rAdv.pk) ≠ (txPre, saltPre, pkPre)` while both hash to `cAdv.digest` $\implies$ **exact `H_commit` collision** (`pre_reveal_commit_implies_pkhash_preimage_or_commit_collision`).
3. **Case C (`postRevealCommit`: `rHonest.revealHeight ≤ cAdv.commitHeight`):**
   Since `k = P.confirmDelay ≥ 1` and `cAdv.commitHeight + k ≤ rAdv.revealHeight`, we obtain `rHonest.revealHeight < rAdv.revealHeight` (`post_reveal_new_commit_blocked_by_maturity`), contradicting `rAdv.revealHeight ≤ rHonest.revealHeight`!
4. **Classical Defense-in-Depth (`commit_reveal_with_sig_complete`, `commit_reveal_with_sig_dual_defense`):**
   Requiring `S.verify r2.pk r2.txBody σ = true` alongside the commit-reveal checks preserves honest completeness AND adds classical unforgeability even if a hash collision occurred classically, while remaining immune to instantaneous Shor front-running.
5. **Exposed-Pubkey Contrast (`exposed_pk_mempool_shor_vulnerability`):**
   When `pk` is exposed on-chain (`P2PK`, reused `P2PKH`, key-path `P2TR`) or in a single-phase mempool tx, `skRec := shor.recoverSK pk` satisfies `S.pkOf skRec = pk` and `S.verify pk txTheft (S.sign skRec txTheft) = true` for ANY `txTheft ≠ txHonest` with **0 hash inversions and 0 hash collisions**.

### 2.2 Exp 1B Live Commit-Reveal Telemetry & Quantum Hash Floor Table

| Metric / Attack Scenario (`25` `secp256k1` UTXOs, `k ∈ {6, 12, 100, 144}`) | Observed Outcome | Formal Guarantee |
|---|---|---|
| Exposed-pubkey UTXO (`P2PK` / key-path `P2TR` / single-phase mempool) + Instant Shor | **`25 / 25` (`100%` STOLEN, `0` hash ops)** | `exposed_pk_mempool_shor_vulnerability` |
| Honest 2-phase Commit-Reveal (`h₂ = h₁ + k`, `HASH160` + `SHA-256` + `BIP-340` sig) | **`25 / 25` (`100%` VALID)** | `commit_reveal_with_sig_complete` |
| **Attack A** (Mempool Shor + reuse confirmed `C_honest`) | **`25 / 25` (`100%` BLOCKED)** | `commit_reuse_implies_commit_collision` (`SHA-256` `> 2^{85}`) |
| **Attack B** (Pre-reveal competing commit `C_pre` before `pk` revealed) | **`25 / 25` (`100%` BLOCKED)** | `pre_reveal_commit_implies_pkhash_preimage_or_commit_collision` |
| **Attack C** (Post-reveal fresh commit `C_adv` at `h_adv ≥ h₂`) | **`25 / 25` (`100%` BLOCKED BY MATURITY)** | `post_reveal_new_commit_blocked_by_maturity` (`h_adv + k > h₂`) |

- **Sample Trial `0` Exact Witness:** `h₁ = 900000`, `k = 6`, `h₂ = 900006`, `pk = 03d34172045d25f5b245955616da438c0678a9f1120d1d021122409f8e03797b6b`, `C_honest = 9334d0000be0c5d2...`, `C_theft = e46b393eaaab5aee...` (`matches = False`), Attack C earliest valid reveal `900012 > 900006`.
- **Kernel-Verified Hash Floors (`commit_reveal_bitcoin_hash_floors`):**
  - **`HASH160` (`160`-bit `P2PKH`/`P2WPKH`):** $8 \cdot (2^{78})^2 < 2^{160}$ (single-target BBBV `~2^{79}`), $8 \cdot 2^{32} \cdot (2^{62})^2 < 2^{160}$ (`M = 2^{32}` UTXOs `~2^{63}`), $16 \cdot (2^{53})^3 < 9 \cdot 2^{160}$ (sharp Zhandry collision `> 2^{53}`), $8 \cdot (2^{52})^3 < 2^{160}$ (true-oracle collision `> 2^{52}`).
  - **`SHA-256` (`256`-bit `P2WSH`/`P2TR`/`P2MR`/`H_commit`):** $8 \cdot (2^{126})^2 < 2^{256}$ (single-target BBBV `~2^{127}`), $8 \cdot 2^{32} \cdot (2^{110})^2 < 2^{256}$ (`M = 2^{32}` UTXOs `~2^{111}`), $16 \cdot (2^{85})^3 < 9 \cdot 2^{256}$ (sharp Zhandry collision `> 2^{85}`), $8 \cdot (2^{84})^3 < 2^{256}$ (true-oracle collision `> 2^{84}`).

---

## 3. Part 3 — Complete Proofs & Live Finite-Field Telemetry for `BIP-340`, `MuSig2`, `FROST`, Nonce-Reuse, & `(t-1)`-Share Perfect Secrecy

### 3.1 Algebraic Proofs over Any Prime-Order Cyclic Group (`secp256k1` Unconditionally + `NIST P-521`)

Let `n` be prime (`[Fact (Nat.Prime n)]`, proved unconditionally for `secp256k1_n` via 6-factor Pocklington certificate `secp256k1_n_prime`, and instantiated on `NIST P-521` with `p521_n` + kernel-verified 12-base Fermat witness `curve_order_bit_bounds_and_p521_fermat`), and let `[AddCommGroup G] [Module (ZMod n) G]` with `g ≠ 0`:

1. **Injectivity (`smul_gen_injective`):** If `x • g = y • g` with `x ≠ y`, then `g = (x - y)⁻¹ • ((x - y) • g) = 0`, contradicting `g ≠ 0`.
2. **Schnorr Completeness & Special Soundness / Nonce-Reuse Extraction (`schnorr_completeness`, `schnorr_special_soundness`, `schnorr_nonce_reuse_key_recovery`):**
   - $(k + e d) \cdot g = k \cdot g + e \cdot (d \cdot g)$ by `add_smul` and `mul_smul`.
   - Given `s₁ • g = R + e₁ • P` and `s₂ • g = R + e₂ • P` with `e₁ ≠ e₂`, subtracting cancels `R` identically: `(s₁ - s₂) • g = (e₁ - e₂) • P`, whence `((s₁ - s₂)(e₁ - e₂)⁻¹) • g = P`. When `P = d • g`, `smul_gen_injective` yields `d = (s₁ - s₂)(e₁ - e₂)⁻¹` and `k = s₁ - e₁ d`.
3. **Stateful `WOTS+` / `SHRINCS` OTS-Reuse Contrast (`wots_state_reuse_enables_zero_inversion_forgery`):**
   From `σ₁(j) = f^{c₁(j)}(sk_j)` and `σ₂(j) = f^{c₂(j)}(sk_j)`, for EVERY target `c₃` with `min(c₁(j), c₂(j)) ≤ c₃(j) ≤ w - 1`, advancing whichever of `σ₁(j), σ₂(j)` is lower by `c₃(j) - min(c₁(j), c₂(j))` forward hash steps produces a signature `σ₃` verifying `f^{(w-1) - c₃(j)}(σ₃(j)) = f^{w-1}(sk_j) = pk_j` via `hashChainIter_add` with **zero hash inversions**.
4. **Rogue-Key Forgery vs. Two-Nonce `MuSig2` (`naive_multisig_rogue_key_forgery`, `musig2_agg_verification_exact`, `musig2_two_nonce_agg_verification_exact`, `musig2_nonce_reuse_extracts_agg_secret`):**
   - Setting `P₂ := d* • g - P₁` gives `P₁ + P₂ = d* • g` by `abel`, so `(k* • g, k* + e d*)` verifies for `P₁ + P₂` on EVERY `e` without knowing `d₁`.
   - With `MuSig2` weights $a_i$ (`Q = ∑ a_i • (d_i • g)`) and two-nonce binding $R_{\mathrm{agg}} = (\sum k_{i,1} \cdot g) + b \cdot (\sum k_{i,2} \cdot g)$, summing partial signatures $s_i = (k_{i,1} + b k_{i,2}) + e a_i d_i$ gives $(\sum s_i) \cdot g = R_{\mathrm{agg}} + e \cdot Q$ identically; aggregate nonce reuse extracts $\sum a_i d_i$.
5. **`t`-of-`n` `FROST` Shamir–Lagrange Interpolation, Feldman VSS, & `(t - 1)`-Share Shannon Secrecy:**
   - Bridging `lagrangeCoeffZero S x i = ∏_{j ∈ S \ {i}} (-x_j)/(x_i - x_j)` to `(Lagrange.basis S x i).eval 0` (`lagrangeCoeffZero_eq_eval_basis_zero`), evaluating `Lagrange.eq_interpolate` at `0` proves **`frost_lagrange_interpolation_zero`**: $\sum_{i \in S} \lambda_{i, S}(0) f(x_i) = f(0)$ for EVERY `f` of degree `< t` and EVERY `t`-subset `S` with distinct nodes.
   - This directly implies **`feldman_vss_share_verification`**, **`frost_public_key_reconstruction`**, **`frost_threshold_schnorr_exact`**, **`frost_two_nonce_threshold_schnorr_exact`**, and **`frost_partial_nonce_reuse_extracts_share`** (`λ_{i, S}(0) ≠ 0` by `lagrangeCoeffZero_ne_zero`).
   - For **`shamir_t_minus_1_perfect_secrecy`**, augmenting `T` (`|T| = t - 1`, distinct nonzero nodes `x i ≠ 0`) with node `0 ↦ d'` on `S' := insert none (T.image some)` (`|S'| = t`) gives a **unique** degree-$< t$ polynomial matching `y` on `T` and `f(0) = d'`. Mapping `Fin t → K` bijectively onto `{f : f.degree < t}` via `polyOfCoeffs` proves **`shamir_t_minus_1_uniform_count`**: for EVERY `d' ∈ K`, the exact count of consistent polynomials is **`1`**, and the total across all secrets is **`|K|`**, establishing exact Shannon posterior `1 / |K|`.

### 3.2 Exp 2 Live Real-Curve (`secp256k1` & `NIST P-521`) & Finite-Field Telemetry (`2.6600s`)

#### Table 3A — Live Real Elliptic-Curve Verification (`secp256k1` `256`-bit & `NIST P-521` `521`-bit Affine Curve Points!)

| Protocol / Attack Test | `secp256k1` (`256`-bit prime `n`) | `NIST P-521` (`521`-bit prime `n`) | On-Chain Sig Size (`secp` / `P-521`) |
|---|---|---|---|
| `BIP-340` Schnorr completeness (`s G = R + e P`) | **PASS (`2/2`)** | **PASS (`2/2`)** | `64 B` / `132 B` |
| Nonce-reuse 1-inversion extraction (`d` & `k` bit-exact) | **PASS (`100%` exact)** | **PASS (`100%` exact)** | — |
| Naive 2-of-2 additive multi-sig rogue-key forgery (`0` knowledge of `d₁`) | **FORGED (`100%`)** | **FORGED (`100%`)** | — |
| `MuSig2` 2-nonce `3`-of-`3` & `5`-of-`5` aggregate verify | **PASS (`3/3` & `5/5`)** | **PASS (`3/3` & `5/5`)** | **`64 B` / `132 B`** |
| `FROST` `2`-of-`3` (Feldman VSS, ALL `3/3` subsets, 2-nonce sig, partial reuse) | **PASS (`3/3` subsets)** | **PASS (`3/3` subsets)** | **`64 B` / `132 B`** |
| `FROST` `3`-of-`5` (Feldman VSS, ALL `10/10` subsets, 2-nonce sig, partial reuse) | **PASS (`10/10` subsets)** | **PASS (`10/10` subsets)** | **`64 B` / `132 B`** |
| `FROST` `5`-of-`9` (Feldman VSS, ALL `126/126` subsets, 2-nonce sig, partial reuse) | **PASS (`126/126` subsets)** | **PASS (`126/126` subsets)** | **`64 B` / `132 B`** |

#### Table 3B — Exhaustive `(t - 1)`-Share Shannon Perfect Secrecy Audit (`shamir_t_minus_1_uniform_count`)

| Prime Field $\mathbb{F}_p$ | Threshold $t$ | Participants $n$ | Total Degree-$< t$ Polynomials ($p^t$) | $(t - 1)$-Subsets $\binom{n}{t-1}$ | Total `(y, d')` Pairs Audited | Count per `(y, d')` |
|---:|---:|---:|---:|---:|---:|---:|
| $\mathbb{F}_5$ | `2` | `4` | `25` | `4` | `100` | **EXACTLY `1` (100% uniform)** |
| $\mathbb{F}_7$ | `2` | `5` | `49` | `5` | `245` | **EXACTLY `1` (100% uniform)** |
| $\mathbb{F}_7$ | `3` | `5` | `343` | `10` | `3,430` | **EXACTLY `1` (100% uniform)** |
| $\mathbb{F}_{11}$ | `3` | `6` | `1,331` | `15` | `19,965` | **EXACTLY `1` (100% uniform)** |

#### Table 3C — `WOTS+` (`w = 16`, `18` Chains) One-Time-Key Reuse Escalation Contrast

- **Explicit 2-Message Reuse Forgery:** Reusing 1 OTS key on two messages (`d1`, `d2`) immediately produced an explicit distinct target vector `d_forge = max(d1, d2)` verifying against `pk_tips` with **0 hash inversions** (`explicit_dominated_forgery_verified = True`).
- **Reuse Escalation (`r = 2, 4, 8` reuses of the same OTS key):**
  - `r = 2`: `2` chains exposed all the way to root `0` (`sk_j` leaked directly!), `~2^{63}` dominated chain tuples;
  - `r = 4`: `4` chains exposed to root `0`, `~2^{65}` dominated chain tuples;
  - `r = 8`: `6` chains exposed to root `0`, `~2^{69}` dominated chain tuples!

---

## 4. Part 4 — Historical Block-Weight (`4,000,000 WU`) & Migration Throughput Tables (`exp3`, `0.0002s`)

> **Historical estimates.** Sketch 73 counts only keys and signatures above the assumed base size.
> Its SHRINCS rows use a 32-byte key and fixed 324-byte or 7,856-byte signatures.
> The latter is an SLH-DSA-SHA2-128s proxy. The ranking and migration times depend on these inputs.
> See the [two SHRINCS drafts and revised estimates](../../bitcoin-3338-pq-suite/PROOF.md#shrincs-weight-and-capacity)
> for the 48-byte key, variable stateful sizes and 5,777-byte stateless signature.

### Table 4A — Complete `1-in-1-out` Migration Tx (`94 B` Base = `376 WU` Base) Exact Integer Breakdown

| Scheme | `pk` (`B`) | `sig` (`B`) | `wit` (`B`) | `txWeight` (`WU`) | `vBytes` ($\lceil \mathrm{WU}/4 \rceil$) | `tx/blk` (`4M WU`) | Exact TPS (`tx/blk / 600`) | SegWit `4×` Ratio ($\mathrm{WU}_{\mathrm{noDisc}} / \mathrm{WU}$) | `100M` (`100%` / `50%` / `25%` blk) | `180M` (`100%` / `50%` / `25%` blk) | `100M` / `180M` (No SegWit `4×`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`BIP-340` (`secp256k1`)** | `32` | `64` | `96` | `472` | `118` | `8,474` | `4237/300` (`14.12`) | `95/59` (`1.61×`) | `82 / 164 / 328 d` | `148 / 296 / 591 d` | `132 / 238 d` |
| **`NIST P-521`** | `66` | `132` | `198` | `574` | `144` | `6,968` | `871/75` (`11.61`) | `584/287` (`2.03×`) | `100 / 200 / 399 d` | `180 / 359 / 718 d` | `203 / 366 d` |
| **`SHRINCS-stateful`** | `32` | `324` | `356` | `732` | `183` | `5,464` | `683/75` (`9.11`) | `150/61` (`2.46×`) | `128 / 255 / 509 d` | `229 / 458 / 916 d` | `313 / 563 d` |
| **`Hybrid BIP-340 + SHRINCS-stful`** | `64` | `388` | `452` | `828` | `207` | `4,830` | `161/20` (`8.05`) | `182/69` (`2.64×`) | `144 / 288 / 576 d` | `259 / 518 / 1,036 d` | `380 / 683 d` |
| **`Falcon-512`** | `897` | `666` | `1,563` | `1,939` | `485` | `2,062` | `1031/300` (`3.44`) | `6628/1939` (`3.42×`) | `337 / 674 / 1,349 d` | `607 / 1,213 / 2,428 d` | `1,152 / 2,073 d` |
| **`ML-DSA-44`** | `1,312` | `2,420` | `3,732` | `4,108` | `1,027` | `973` | `973/600` (`1.62`) | `3826/1027` (`3.73×`) | `714 / 1,429 / 2,858 d` | `1,285 / 2,573 / 5,145 d` | `2,661 / 4,790 d` |
| **`Hybrid BIP-340 + ML-DSA-44`** | `1,344` | `2,484` | `3,828` | `4,204` | `1,051` | `951` | `317/200` (`1.58`) | `3922/1051` (`3.73×`) | `731 / 1,462 / 2,931 d` | `1,315 / 2,632 / 5,275 d` | `2,735 / 4,922 d` |
| **`SHRINCS-stateless`** | `32` | `7,856` | `7,888` | `8,264` | `2,066` | `484` | `121/150` (`0.81`) | `3991/1033` (`3.86×`) | `1,435 / 2,870 / 5,740 d` | `2,583 / 5,166 / 10,331 d` | `5,556 / 10,000 d` |

### Table 4B — Batched-Input Consolidation (`41 B` Base) vs. Standard `1-in-2-out` (`137 B` Base)

| Scheme | Batched `41 B` (`WU` / `in/blk` / `100M` / `180M`) | Standard `1-in-2-out` `137 B` (`WU` / `tx/blk` / `100M` / `180M`) |
|---|---|---|
| **`BIP-340` (`secp256k1`)** | `260 WU` / `15,384` / `46 d` / `82 d` | `644 WU` / `6,211` / `112 d` / `202 d` |
| **`NIST P-521`** | `362 WU` / `11,049` / `63 d` / `114 d` | `746 WU` / `5,361` / `130 d` / `234 d` |
| **`SHRINCS-stateful`** | `520 WU` / `7,692` / `91 d` / `163 d` | `904 WU` / `4,424` / `157 d` / `283 d` |
| **`Hybrid BIP-340 + SHRINCS-stful`** | `616 WU` / `6,493` / `107 d` / `193 d` | `1,000 WU` / `4,000` / `174 d` / `313 d` |
| **`Falcon-512`** | `1,727 WU` / `2,316` / `300 d` / `540 d` | `2,111 WU` / `1,894` / `367 d` / `660 d` |
| **`ML-DSA-44`** | `3,896 WU` / `1,026` / `677 d` / `1,219 d` | `4,280 WU` / `934` / `744 d` / `1,339 d` |
| **`Hybrid BIP-340 + ML-DSA-44`** | `3,992 WU` / `1,002` / `694 d` / `1,248 d` | `4,376 WU` / `914` / `760 d` / `1,368 d` |
| **`SHRINCS-stateless`** | `8,052 WU` / `496` / `1,401 d` / `2,521 d` | `8,436 WU` / `474` / `1,466 d` / `2,638 d` |

---

## 5. Verbatim Lean 4 Build, `lake exe axioms`, `#print axioms`, & Zero-Float Verifier Audit Logs

### 5.1 Verbatim Lean 4 Build & `lake exe axioms` Log

```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.BitcoinHybridAndThresholdSchnorrFloor
Build completed successfully (4077 jobs).

$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake exe axioms RhoFloor.BitcoinHybridAndThresholdSchnorrFloor
RhoFloor.BitcoinHybridAndThresholdSchnorrFloor: 445 decls checked, bad=0
TOTAL: 1 modules, 445 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### 5.2 Verbatim `#print axioms` on All 44 Headline Theorems

```text
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.secp256k1_n_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.curve_order_bit_bounds_and_p521_fermat' depends on axioms: [propext]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.hybrid_and_combiner_reduces_to_both' depends on axioms: [propext]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.hybrid_and_eufcma_advantage_le_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.hybrid_and_survives_quantum_shor_and_pq_bug' depends on axioms: [propext]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.hybrid_or_broken_by_single_break' depends on axioms: [propext]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.hybrid_tagged_or_broken_by_single_break' depends on axioms: [propext]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.commit_reveal_with_sig_complete' does not depend on any axioms
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.commit_reuse_implies_commit_collision' does not depend on any axioms
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.pre_reveal_commit_implies_pkhash_preimage_or_commit_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.post_reveal_new_commit_blocked_by_maturity' depends on axioms: [propext, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.commit_reveal_frontrun_implies_hash_break' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.commit_reveal_with_sig_dual_defense' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.exposed_pk_mempool_shor_vulnerability' does not depend on any axioms
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.commit_reveal_bitcoin_hash_floors' depends on axioms: [propext]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.smul_gen_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.schnorr_completeness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.schnorr_special_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.schnorr_nonce_reuse_key_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.wots_state_reuse_enables_zero_inversion_forgery' depends on axioms: [propext, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.naive_multisig_rogue_key_forgery' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.musig2_agg_verification_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.musig2_two_nonce_agg_verification_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.musig2_nonce_reuse_extracts_agg_secret' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.lagrangeCoeffZero_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.frost_lagrange_interpolation_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.shamir_poly_reconstruct_secret' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.feldman_vss_share_verification' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.frost_public_key_reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.frost_threshold_schnorr_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.frost_two_nonce_threshold_schnorr_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.frost_partial_nonce_reuse_extracts_share' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.shamir_t_minus_1_perfect_secrecy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.shamir_t_minus_1_uniform_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.shamir_lt_t_coalition_consistent_with_any_secret' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.secp256k1_schnorr_and_frost_instantiation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.p521_schnorr_and_frost_instantiation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.segwit_discount_strict_speedup' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.txPerBlock_anti_of_witness_le' depends on axioms: [propext, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.migrationDays_anti_of_perBlock_le' depends on axioms: [propext, Quot.sound]
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.hybrid_and_witness_additive' does not depend on any axioms
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.block_capacity_ordering_bitcoin_3338' does not depend on any axioms
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.utxo_migration_days_bounds' does not depend on any axioms
'RhoFloor.BitcoinHybridAndThresholdSchnorrFloor.segwit_discount_and_commit_reveal_rescue_bounds' does not depend on any axioms
```

### 5.3 Verbatim Pure-Stdlib Zero-Float Exact Verifier Log

```text
$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-bitcoin-hybrid-frost/verify_exact_witnesses.py
  [PASS] Suite 1: Hybrid AND/OR Combiners & Exact Fraction Advantage
  [PASS] Suite 2: 2-Phase Commit-Reveal (BIP-360) & HASH160/SHA-256 Floors
  [PASS] Suite 3: BIP-340 / MuSig2 / FROST on secp256k1 & P-521 + Perfect Secrecy
  [PASS] Suite 4: Exact Bitcoin Block-Weight (4M WU) & UTXO Migration Days

ALL 4/4 EXACT ZERO-FLOAT SUITES PASSED (results.json = 32588 B, 47 ms)
```
