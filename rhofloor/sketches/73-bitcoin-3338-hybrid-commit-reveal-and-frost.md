# Sketch 73 — Bitcoin Core `#3338` Migration Protocol Formalization: Dual-Signature Hybrid AND-Combiner, Quantum-Safe Commit-Reveal (`BIP-360`/`#3338`), `BIP-340`/`MuSig2`/`FROST` Threshold Schnorr Algebra, Nonce-Reuse Extraction, & Exact Block-Weight Throughput

- **Status:** `VERIFIED — 4TH & FINAL PROTOCOL-ENGINEERING PILLAR OF BITCOIN CORE #3338 FORMALIZED IN 0-SORRY, 0-NATIVE_DECIDE, 0-WARNING LEAN 4 (SELF-CONTAINED ON MATHLIB): DUAL-SIGNATURE HYBRID AND-COMBINER ZERO-LOSS DUAL-RESILIENCE & OR-COMBINER 0-QUERY BREAK COUNTEREXAMPLE + 2-PHASE QUANTUM-SAFE COMMIT-REVEAL FRONT-RUN-IMPLIES-HASH-BREAK THEOREM & EXPOSED-PK MEMPOOL SHOR CONTRAST + KERNEL-VERIFIED SECP256K1 ORDER PRIMALITY, BIP-340 SCHNORR / SPECIAL SOUNDNESS / NONCE-REUSE 1-INVERSION KEY RECOVERY / WOTS+ STATE-REUSE CONTRAST / NAIVE ROGUE-KEY FORGERY / TWO-NONCE MUSIG2 / t-OF-n FROST LAGRANGE INTERPOLATION, FELDMAN VSS, & EXACT (t-1)-SHARE SHANNON PERFECT SECRECY + KERNEL-VERIFIED 8-SCHEME BITCOIN 4,000,000 WU BLOCK-WEIGHT & 100M/180M UTXO MIGRATION-DAY BOUNDS` *(All 3 pure-stdlib Python suites ran natively on Linux: [`exp1_hybrid_combiners_and_commit_reveal.py`](colab-bitcoin-hybrid-frost/exp1_hybrid_combiners_and_commit_reveal.py) (`3.1054s`), [`exp2_bip340_musig2_frost_threshold.py`](colab-bitcoin-hybrid-frost/exp2_bip340_musig2_frost_threshold.py) (`2.6600s` on REAL `secp256k1` `256`-bit and REAL `NIST P-521` `521`-bit elliptic curves), [`exp3_block_weight_migration_and_merge.py`](colab-bitcoin-hybrid-frost/exp3_block_weight_migration_and_merge.py) (`0.0002s`, compact [`results.json`](colab-bitcoin-hybrid-frost/results.json) `32,588 B = 31.82 KB < 500 KB`), and pure-stdlib zero-float exact verifier [`verify_exact_witnesses.py`](colab-bitcoin-hybrid-frost/verify_exact_witnesses.py) (**`4/4` exact integer/`Fraction` suites `100% PASS` in `47 ms`**); promoted into 100% self-contained Lean 4 [`RhoFloor/BitcoinHybridAndThresholdSchnorrFloor.lean`](../RhoFloor/BitcoinHybridAndThresholdSchnorrFloor.lean) (`2,083` lines, **`445` kernel-checked declarations**, `bad=0`, `banned_token_hits=0`, axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`, `44/44` headline theorems audited via `#print axioms`)).*
- **Companion Full Proofs, Live Finite-Field Simulations & Verbatim Lean 4 Audit:** [`bitcoin-3338-hybrid-frost-results.md`](bitcoin-3338-hybrid-frost-results.md) | **Workbench:** [`colab-bitcoin-hybrid-frost/`](colab-bitcoin-hybrid-frost/)
- **Completing the 4-Pillar Bitcoin Core `#3338` Lean 4 Suite:**
  1. **Pillar 1 (Classical & `QAC⁰` Single-Fixed-$G$ Floors):** `FixedGenWeilTransferFloor`, `ShortIntervalBurgessAndPtfSharpFloor`, `FixedGenInverseU3AndU4Floor`, `InverseU3ClosureAndQac0Floor` (`secp256k1`, `secp384k1`, `NIST P-521`).
  2. **Pillar 2 (SafeCurves / `Dual_EC` / `BBBV` $\Omega(\sqrt{N})$ / `SHRINCS` / 2D Shor QFT):** [`64-bitcoin-3338-p521-vs-shrincs-pq-audit.md`](64-bitcoin-3338-p521-vs-shrincs-pq-audit.md) (`RhoFloor/BitcoinPQShrincsVsP521Floor.lean`).
  3. **Pillar 3 (Zhandry $\Omega(N^{1/3})$ Quantum Collision / Multi-Target UTXO `ADRS` Salting / Lattice `SIS` & Minkowski):** [`68-zhandry-collision-utxo-multitarget-and-lattice-pq.md`](68-zhandry-collision-utxo-multitarget-and-lattice-pq.md) (`RhoFloor/ZhandryCollisionAndLatticePQFloor.lean`).
  4. **Pillar 4 (THIS WORK — Migration Protocols, Hybrid Combiners, Commit-Reveal, `MuSig2`/`FROST`, & Block-Weight Throughput):** `RhoFloor/BitcoinHybridAndThresholdSchnorrFloor.lean`.

---

## 0. Executive Synthesis — Exact Bitcoin Core `#3338` Migration Protocol & Block-Weight Scorecard

Choosing a post-quantum signature primitive is only half of Bitcoin Core `#3338`; deploying it safely onto a live `$1T+` UTXO set without opening downgrade holes, mempool front-running windows, multi-sig rogue-key thefts, or multi-year blockspace bottlenecks requires four protocol-layer theorems. We formalize and machine-check all four in `0 sorry` Lean 4:

### Historical Migration Throughput & Security Table (`4,000,000 WU` Block, `144` Blocks/Day, `1-in-1-out` `94 B` Base = `376 WU` Base)

> **Historical estimates.** Sketch 73 counts only keys and signatures above the assumed base size.
> Its SHRINCS rows use a 32-byte key and fixed 324-byte or 7,856-byte signatures.
> The latter is an SLH-DSA-SHA2-128s proxy. The ranking and migration times depend on these inputs.
> See the [two SHRINCS drafts and revised estimates](../../bitcoin-3338-pq-suite/PROOF.md#shrincs-weight-and-capacity)
> for the 48-byte key, variable stateful sizes and 5,777-byte stateless signature.

| Scheme / Protocol | Witness (`pk + sig = total`) | Tx Weight (`WU`) | `tx/block` (`4M WU`) | TPS (`600s` blk) | **`100M` UTXOs (`100%` blk)** | **`180M` UTXOs (`100%` blk)** | `100M` (`50%` blk) | `100M` (No SegWit `4×`) | Batched-Input `41 B` (`100M` / `180M`) | Security Posture & `#3338` Engineering Verdict |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`P2TR` Key-Path `BIP-340`** *(ref)* | `0 + 64 = 64 B` | `440 WU` | `9,090` | `15.15` | `77 d` | `138 d` | `153 d` | `105 d` | — | **Exposed `pk` on-chain:** `100%` vulnerable to Shor (`0` hash ops!). |
| **`BIP-340` (`secp256k1`, explicit `pk`)** | `32 + 64 = 96 B` | `472 WU` | `8,474` | `14.12` | **`82 d`** | **`148 d`** | `164 d` | `132 d` | `46 d` / `82 d` | Governs **inbound sweep** of legacy `secp256k1` UTXOs into PQ hash-outputs; zero PQ resistance once `pk` is exposed. |
| **`NIST P-521` (`secp521r1`)** | `66 + 132 = 198 B` | `574 WU` | `6,968` | `11.61` | **`100 d`** | **`180 d`** | `200 d` | `203 d` | `63 d` / `114 d` | `260 b` classical + exact `MuSig2`/`FROST`, still **broken by Shor** (`< 2^{37}` Toffolis). |
| **`SHRINCS-stateful`** *(`ADRS`-salted)* | `32 + 324 = 356 B` | `732 WU` | `5,464` | `9.11` | **`128 d`** | **`229 d`** | `255 d` | `313 d` | `91 d` / `163 d` | **Fastest pure PQ spend (`1.55×` BIP-340)**; unconditional QROM (`≥ 2^{63}` salted); strict OTS state hygiene required. |
| **`Hybrid BIP-340 + SHRINCS-stateful` (`AND`)** | `64 + 388 = 452 B` | `828 WU` | `4,830` | `8.05` | **`144 d`** | **`259 d`** | `288 d` | `380 d` | `107 d` / `193 d` | **Best dual-resilient transition target:** only **`+96 WU` (`+16 d` on `100M` UTXOs)** over `SHRINCS-stateful`, survives BOTH Shor AND PQ bugs! |
| **`2-Phase Commit-Reveal` Rescue (`with EC sig`)** | `96 B + 128 B` *(2 txs)* | `976 WU` *(472+504)* | `4,098` | `6.83` | **`170 d`** | **`306 d`** | `340 d` | — | — | **Emergency rescue** for hidden-`pk` legacy UTXOs (`P2PKH`/`P2WPKH`/`P2MR`): immune to instantaneous mempool Shor (`159 d` hash-only `912 WU`). |
| **`Falcon-512`** *(FN-DSA)* | `897 + 666 = 1,563 B` | `1,939 WU` | `2,062` | `3.44` | **`337 d`** *(0.92 yr)* | **`607 d`** *(1.66 yr)* | `674 d` | `1,152 d` | `300 d` / `540 d` | Smallest stateless PQ witness; IEEE-754 FFT signing hazard on hardware wallets. |
| **`ML-DSA-44`** *(FIPS 204)* | `1,312 + 2,420 = 3,732 B` | `4,108 WU` | `973` | `1.62` | **`714 d`** *(1.96 yr)* | **`1,285 d`** *(3.52 yr)* | `1,429 d` | **`2,661 d`** | `677 d` / `1,219 d` | Clean integer NTT; **SegWit `4×` cuts `100M`-UTXO turnover from `2,661 d` to `714 d` (`3.73×`)**. |
| **`Hybrid BIP-340 + ML-DSA-44` (`AND`)** | `1,344 + 2,484 = 3,828 B` | `4,204 WU` | `951` | `1.58` | **`731 d`** *(2.00 yr)* | **`1,315 d`** *(3.60 yr)* | `1,462 d` | `2,735 d` | `694 d` / `1,248 d` | Adding `BIP-340` AND-layer costs **only `+2.34%` tx weight (`+17 d` on `100M`)** for zero-loss dual resilience against any lattice break! |
| **`SHRINCS-stateless`** *(`SLH-DSA-128s`)* | `32 + 7,856 = 7,888 B` | `8,264 WU` | `484` | `0.81` | **`1,435 d`** *(3.93 yr)* | **`2,583 d`** *(7.08 yr)* | `2,870 d` | **`5,556 d`** *(15.2 yr)* | `1,401 d` / `2,521 d` | Purely stateless QROM fallback; heavy blockspace tax (**`3.87×` saved by SegWit `4×`**) — practical primarily as cold-storage / fallback path alongside stateful `SHRINCS`. |

> **Crucial Bitcoin Protocol Distinction (Inbound Sweep vs. Steady-State PQ Spend):**
> - Sweeping *legacy `secp256k1` UTXOs* **into** new hash-committed PQ outputs (`P2MR` / `P2PQ`) spends a legacy `secp256k1` input (`472 WU` 1-in-1-out, `260 WU`/input batched) to a `32 B` hash output (`43 B` = `172 WU`), requiring **`46–82` days (`100M` UTXOs)** or **`82–148` days (`180M` UTXOs)** at `100%` blockspace (`159–170` days / `286–306` days under 2-phase Commit-Reveal rescue).
> - **Subsequent spending, consolidation, or re-migration of PQ-locked UTXOs** is governed by the PQ input witness weights in the table above (`128–144 d` for stateful `SHRINCS` / hybrid, `337 d` for `Falcon-512`, `714–731 d` for `ML-DSA-44` / hybrid, `1,435 d` for stateless `SHRINCS` per `100M` UTXOs at `100%` blockspace — doubling at `50%` allocation).

---

## 1. Pillar 1 — Dual-Signature Hybrid AND-Combiner vs. OR-Combiner (`Section1HybridCombiners`)

In [`RhoFloor/BitcoinHybridAndThresholdSchnorrFloor.lean`](../RhoFloor/BitcoinHybridAndThresholdSchnorrFloor.lean) (`Section1HybridCombiners`), we formalize `SigScheme PK SK Msg Sig` together with a total, fully adaptive interactive chosen-message adversary tree `OracleAdv` (`runOut`, `runLog`, `IsEUFCMAForgery`, `EUFCMAForger`, and exact finite-space rational advantage `eufCmaAdv`):

1. **Exact Dual-Resilience Reduction (`hybrid_and_combiner_reduces_to_both`):**
   For `hybridAndScheme S₁ S₂` (`verify (pk₁, pk₂) m (σ₁, σ₂) := S₁.verify pk₁ m σ₁ && S₂.verify pk₂ m σ₂`), two black-box wrappers `reduceAndToLeft` and `reduceAndToRight` simulate the opposite component internally. ANY valid adaptive EUF-CMA forgery against `hybridAndScheme S₁ S₂` simultaneously yields **BOTH** a valid EUF-CMA forgery against `S₁` **AND** a valid EUF-CMA forgery against `S₂`, preserving the **EXACT message `m*` and EXACT signing-query log** (`0` extra queries!).
2. **Exact Zero-Loss Advantage Ceiling (`hybrid_and_eufcma_advantage_le_min`):**
   Over any nonempty finite seed spaces `S₁.Seed`, `S₂.Seed`,
   $$\mathrm{Adv}^{\mathrm{EUF\text{-}CMA}}_{\mathrm{AND}(S_1, S_2)}(\mathcal{A}) \;\le\; \min(\varepsilon_1, \varepsilon_2)$$
   with **zero security loss** — confirmed to exact `Fraction` precision across 4 adversary correlation profiles in [`exp1`](colab-bitcoin-hybrid-frost/exp1_hybrid_combiners_and_commit_reveal.py).
3. **Catastrophic Failure Survival (`hybrid_and_survives_quantum_shor_and_pq_bug`):**
   - Handing the adversary a **0-cost `UniversalForgerOracle EC`** (an instantaneous Shor oracle forging `secp256k1` / `P-521` identically) still reduces forging `hybridAndScheme EC PQ` 1:1 with zero loss to forging `PQ` (`0/25` bypasses in live `secp256k1 + WOTS+` simulation!).
   - Symmetrically, handing the adversary a **0-cost `UniversalForgerOracle PQ`** (an unforeseen classical cryptanalytic break of a lattice/PQ scheme) still reduces forging `hybridAndScheme EC PQ` 1:1 with zero loss to forging `EC` (`0/25` bypasses!).
4. **Exact OR-Combiner Failure Counterexamples (`hybrid_or_broken_by_single_break`, `hybrid_tagged_or_broken_by_single_break`):**
   Both pair-OR (`||`) and tagged-OR (`Sum Sig₁ Sig₂`, modeling a Taproot output with a classical EC key-path *OR* a PQ script-path!) are broken in **`0` signing queries with probability `1`** (`25/25` forged in `exp1`) by a break of EITHER component alone — proving rigorously why `BIP-360` (`P2MR`) must disable the exposed classical key-path and why hybrid transition outputs MUST use **AND-combiners** (at only `+96 WU` overhead: `+13.1%` over `SHRINCS-stateful` and **`+2.34%`** over `ML-DSA-44`!).

---

## 2. Pillar 2 — Quantum-Safe 2-Phase Commit-Reveal Emergency Rescue (`Section2CommitRevealRescue`)

For hash-committed legacy outputs where `pk` is hidden behind `pkHash = H_pk(pk)` (`P2PKH`, `P2WPKH`, `P2SH`, `P2WSH`, script-path `P2MR`/`P2TR`), we formalize the 2-phase protocol (`CommitRevealProtocol`, `ValidCommitRevealSpend`, `ValidCommitRevealSpendWithSig`) with maturity delay `confirmDelay = k ≥ 1`:
- **Phase 1 (height $h_1$):** publish $C = H_{\mathrm{commit}}(\mathrm{txBody}, \mathrm{salt}, \mathrm{pk})$ **without revealing `pk`**.
- **Phase 2 (height $h_2 \ge h_1 + k$):** reveal `(txBody, salt, pk)` matching `H_pk(pk) = pkHash` and `H_commit(txBody, salt, pk) = C` (plus optional classical EC signature `σ`).

We prove in `0 sorry` Lean 4:
1. **`commit_reveal_frontrun_implies_hash_break` & `commit_reveal_with_sig_dual_defense`:** Even an **instantaneous Shor oracle** (`InstantShorOracle`, recovering `sk` from ANY revealed `pk` in zero time!) CANNOT front-run a confirmed Phase-1 commitment `C` to steal to `txBody' ≠ txBody` at height `≤ h₂` across ALL three exhaustive commitment origins:
   - Reusing `C` (`commit_reuse_implies_commit_collision`) $\implies$ exact **`H_commit` collision**;
   - Pre-reveal competing commitment `C'` (`pre_reveal_commit_implies_pkhash_preimage_or_commit_collision`) $\implies$ EITHER a **pre-reveal `H_pk` preimage** OR an **`H_commit` collision**;
   - Post-reveal fresh commitment at height `≥ h₂` (`post_reveal_new_commit_blocked_by_maturity`) $\implies$ earliest valid reveal is `≥ h₂ + k > h₂`, strictly blocked by consensus maturity!
   - Adding the optional classical EC signature (`ValidCommitRevealSpendWithSig`) preserves honest completeness (`commit_reveal_with_sig_complete`) and adds classical defense-in-depth without weakening quantum safety.
2. **`exposed_pk_mempool_shor_vulnerability`:** Contrast theorem for exposed-pubkey outputs (`P2PK`, reused `P2PKH`, key-path `P2TR`, or single-phase mempool broadcast): an instantaneous Shor oracle immediately recovers `sk` and signs ANY conflicting `txBody' ≠ txBody` with **ZERO hash inversions and ZERO hash collisions** (`25/25` thefts in `exp1`).
3. **`commit_reveal_bitcoin_hash_floors`:** Kernel-verified BBBV & Zhandry floors comparing `HASH160` (`160`-bit: `> 2^{78}` single-target / `> 2^{62}` at $M = 2^{32}$ UTXOs / `> 2^{53}` sharp Zhandry collision) vs. `SHA-256` (`256`-bit: `> 2^{126}` single-target / `> 2^{110}` at $M = 2^{32}$ / `> 2^{85}` sharp Zhandry collision).

---

## 3. Pillar 3 — Exact `BIP-340` / `MuSig2` / `FROST` Threshold Schnorr Algebra & Nonce-Reuse Extraction (`Section3SchnorrMuSig2FROST`)

Working over ANY prime-order cyclic group `[AddCommGroup G] [Module (ZMod n) G]` with `[Fact (Nat.Prime n)]` and `g ≠ 0` (`smul_gen_injective`), and concretely instantiated on **BOTH `secp256k1`** (unconditionally via our self-contained kernel-verified Pocklington proof **`secp256k1_n_prime`**!) **AND `NIST P-521`** (`p521_schnorr_and_frost_instantiation`):

1. **Schnorr Completeness, Special Soundness, & Nonce-Reuse Extraction (`schnorr_completeness`, `schnorr_special_soundness`, `schnorr_nonce_reuse_key_recovery`):**
   - Exact verification $(k + e d) G = k G + e (d G)$.
   - From ANY two accepting transcripts `(R, e₁, s₁)` and `(R, e₂, s₂)` with `e₁ ≠ e₂`, `((s₁ - s₂)(e₁ - e₂)⁻¹) • g = P`, recovering the EXACT secret key `d = (s₁ - s₂)(e₁ - e₂)⁻¹` and nonce `k = s₁ - e₁ d` in **1 field inversion**.
   - **State-Reuse Analogy (`wots_state_reuse_enables_zero_inversion_forgery`):** Contrasts Schnorr's 100% total private-key extraction on 1 nonce reuse with `WOTS+` / stateful `SHRINCS` one-time-key reuse, where signing two messages `(c₁, c₂)` enables **zero-inversion forgery** of EVERY message `c₃` dominated pointwise by `min(c₁(j), c₂(j)) ≤ c₃(j)` (`exp2` verified explicit dominated forgery and escalation from `2^{63} → 2^{69}` dominated tuples across `r = 2, 4, 8` reuses!).
2. **Naive Multi-Sig Rogue-Key Attack vs. Two-Nonce `MuSig2` (`naive_multisig_rogue_key_forgery`, `musig2_agg_verification_exact`, `musig2_two_nonce_agg_verification_exact`, `musig2_nonce_reuse_extracts_agg_secret`):**
   - Choosing rogue key `P₂ := d* G - P₁` forces `P₁ + P₂ = d* G` and forges valid signatures on EVERY challenge `e` with ZERO knowledge of `d₁`.
   - With `MuSig2` key-aggregation coefficients $a_i = H_{\mathrm{agg}}(L, P_i)$ and two-nonce binding $R_{\mathrm{agg}} = (\sum R_{i,1}) + b (\sum R_{i,2})$, partial signatures $s_i = (k_{i,1} + b k_{i,2}) + e a_i d_i$ satisfy $(\sum s_i) G = R_{\mathrm{agg}} + e Q$ identically (verified live for `3`-of-`3` and `5`-of-`5` on REAL `secp256k1` and REAL `NIST P-521` curves!).
3. **`t`-of-`n` `FROST` Threshold Schnorr, Feldman VSS, & Exact `(t - 1)`-Share Shannon Perfect Secrecy (`frost_lagrange_interpolation_zero`, `feldman_vss_share_verification`, `frost_public_key_reconstruction`, `frost_threshold_schnorr_exact`, `frost_two_nonce_threshold_schnorr_exact`, `frost_partial_nonce_reuse_extracts_share`, `shamir_t_minus_1_perfect_secrecy`, `shamir_t_minus_1_uniform_count`, `shamir_lt_t_coalition_consistent_with_any_secret`):**
   - Over ANY field `K` and degree-$< t$ polynomial $f$, $\sum_{i \in S} \lambda_{i, S}(0) f(x_i) = f(0) = d$ for EVERY $t$-subset $S$ (verified exhaustively across all $\binom{3}{2} = 3$, $\binom{5}{3} = 10$, and $\binom{9}{5} = 126$ subsets on BOTH real `secp256k1` and real `NIST P-521`!).
   - Full 2-nonce-binding `FROST` partial signatures $s_i = (d_i + \rho_i e_i) + c \lambda_{i, S}(0) f(x_i)$ sum directly to a standard single-key `64 B` `BIP-340` (`132 B` `P-521`) Schnorr signature $(\sum s_i) G = R_{\mathrm{agg}} + c P$!
   - **Exact `(t - 1)`-Share Information-Theoretic Secrecy:** For EVERY $(t - 1)$-subset $T$, EVERY share tuple $y$, and EVERY candidate secret $d' \in K$, there exists a **UNIQUE** degree-$< t$ polynomial matching $y$ on $T$ with $f(0) = d'$ — exact finite-field count **`1` per secret** (`|K|` total consistent polynomials, exact Shannon posterior `1 / |K|`, verified exhaustively across `23,740` `(y, d')` pairs over $\mathbb{F}_5, \mathbb{F}_7, \mathbb{F}_{11}$ in `exp2`!).

---

## 4. Verification Summary

- **Lean 4 Kernel Build:** `LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.BitcoinHybridAndThresholdSchnorrFloor` $\to$ **`Build completed successfully (4077 jobs)`**, `0` errors, `0` warnings, `0` `RhoFloor.*` imports (100% self-contained on Mathlib).
- **Whole-Module Axiom & Banned-Token Audit:** `lake exe axioms RhoFloor.BitcoinHybridAndThresholdSchnorrFloor` $\to$ **`445 declarations checked, bad=0, banned_token_hits=0`**, `PASS: all declarations use only [propext, Classical.choice, Quot.sound]`, plus **`44/44` headline theorems** individually confirmed via `#print axioms`.
- **Independent Pure-Stdlib Zero-Float Exact Verifier:** `PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-bitcoin-hybrid-frost/verify_exact_witnesses.py` $\to$ **`ALL 4/4 EXACT ZERO-FLOAT SUITES PASSED (results.json = 32588 B, 47 ms)`**.
