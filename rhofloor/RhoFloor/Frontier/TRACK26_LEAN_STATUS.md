# Track 26 Lean Status — 100% Unconditional Literal `NIST P-521` Circuit & Router Sweep (Upgrades A2, B9a, B9b)

**Status:** **COMPLETE — 100% KERNEL-VERIFIED, ZERO HYPOTHESES, ZERO WARNINGS, ZERO HEAVY SHARDS**  
**Module:** [`RhoFloor/Frontier/Track26.lean`](Track26.lean) (`3,992` lines, `20` public theorems)  
**Branch:** `track26/p521-unconditional-sweep`  
**Build Command:**
```sh
systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 \
  taskset -c 0,1 env LEAN_NUM_THREADS=1 lake build --wfail RhoFloor.Frontier.Track26
```
**Build Result:** `Build completed successfully (18942 jobs).` — exit `0`, **0 errors, 0 warnings** (`~20s`, `< 6 GiB RAM`).  
**Python Verifier:** [`verify_track26.py`](../../sketches/frontier_tracks/track26_p521_unconditional_sweep/verify_track26.py) — `python3 -W error -B`, exit `0`, **0 warnings, 0 errors**.

---

## 1. Zero-Heavy-Shard Import Architecture

`RhoFloor/Frontier/Track26.lean` imports ONLY lightweight, zero-shard `RhoFloor` modules:
- `RhoFloor.BitcoinPQShrincsVsP521Floor` (Lucas–Lehmer primality `p521_p_prime`, literal `p521_affCurve` / `p521_G`; P-521 improvements by Ben Carman, PR #1)
- `RhoFloor.P521UnconditionalECPP` (Ben Carman's PR #2 27-step Goldwasser–Kilian ECPP primality `p521_n_prime`)
- `RhoFloor.P521UnconditionalWeil` (Ben Carman's PR #4 exact base-point order `p521_addOrderOf_G` and cofactor-1 cardinality `p521_fintype_card_eq_n`)
- `RhoFloor.FixedGenWeilTransferFloor` (Stepanov–Weil character sum & Muroga weight bound engine)
- `RhoFloor.RangeAvoidance` (`TC0Circuit 521 2` definitions)
- `RhoFloor.Frontier.Track2` (`x`-only routed rational-bank & shared-polynomial-wire Möbius router theorems)
- `RhoFloor.Frontier.Track22` (`oddParitySign_fourier_L1_le` and `stairConst_two_pow_sharp`)

**Transitive `RhoFloor` Closure:** `43` modules total, **`0` Era-2 heavy shards** (zero `Push8`/`Push9`/`Low16`/`Low18`/`Low20`/`PTFDeg`, zero `BezoutSchatten4LsbFloor`, `MurogaThrThrFloor`, `SingleKeyExpMajTC0Floor`, `KaneWilliamsTC0Floor`, or `TC0FunnelFloor`).

---

## 2. Public Theorem Inventory (`20` Theorems)

| # | Theorem | Line | Upgrade / Role | Verified Unconditional Claim (Literal `NIST P-521`) |
| :-: | :--- | :-: | :--- | :--- |
| 1 | `p521_cubic_ne_zero` | [L990](Track26.lean#L990) | Core Curve | `∀ x : ZMod p521_p, x ^ 3 + (-3) * x + p521_b ≠ 0` (exact no-2-torsion from odd `p521_n`) |
| 2 | `p521_generator_avg_maj_thr_and_signRank_unconditional` | [L2152](Track26.lean#L2152) | **Upgrade A2** | Two separate `≥ (p521_n - 1) / 2` (≥ 50%) generator bounds: Pop. 1 simultaneously forces `Depth2MajCircuit 521 s` (`280,000,000,000,000 < s ∧ 2 ^ 48 < s`, ZERO Weil!) and `Depth2ThrCircuit 521 s` (`29 ≤ s`); Pop. 2 separately forces total-extension `2 ^ 34 ≤ signRank (boolSignMatrix F)` on `swValidSet 343 177` |
| 3 | `p521_generator_avg_tc0_depth2_ge_30_unconditional` | [L2552](Track26.lean#L2552) | **Upgrade A2** | `≥ (p521_n - 1) / 2` (≥ 50%) of all generators force `30 ≤ C.size` for every completely unrestricted `TC0Circuit 521 2` computing `lsb(k)` on `swValidSet 262 259` |
| 4 | `sum_norm_indicatorFourierSum_fin_truncated_le` | [L2663](Track26.lean#L2663) | **Upgrade B9a** Engine | Sharp truncated Pólya–Vinogradov `L¹` bound for arbitrary cutoff `1 ≤ K ≤ p / 2`: `≤ 2 K H + (2/π) p (log(p/2) - log K) + p (π/7)` (`> 2×` sharper than `p log p`) |
| 5 | `abs_sum_fin_shift_quadraticChar_eval_truncated_le` | [L2808](Track26.lean#L2808) | **Upgrade B9a** Engine | Truncated Weil–Pólya–Vinogradov character-sum bound on any shifted interval `s₀ + {0, ..., H - 1} ⊆ ZMod p` for monic non-square `f` |
| 6 | `murogaWeightBound_32_le_86600T` | [L3377](Track26.lean#L3377) | **Upgrade B9a** Kernel | Kernel-verified upper bound `murogaWeightBound 32 ≤ 86,600,000,000,000,000` (exact value `84,658,413,408,151,360` independently confirmed in `verify_track26.py`) |
| 7 | `p521_unconditional_singleKey_exp_floors_396_124` | [L3385](Track26.lean#L3385) | **Upgrade B9a** | Strict `< 2^520 < p521_p` split `(396, 124)`: `3.94 × 10^{18} < signRank` (`2 ^ 61 < signRank`), `62 ≤ P.depth` (`UPP`) |
| 8 | `p521_unconditional_singleKey_exp_floors_396_125` | [L3464](Track26.lean#L3464) | **Upgrade B9a** Flagship | Full Mersenne split `(396, 125)` (`|V| = 2^521 - 1 = p521_p`): `4.95 × 10^{18} < signRank` (`2 ^ 62 < signRank`), `63 ≤ P.depth` (`UPP`), `86,600,000,000,000,000 < ∑ |wTop_j|` (`> 2 ^ 56 > 2 ^ 55`) for `THR_W ∘ RealLTF`, and `86,600,000,000,000,000 < s` (`> 2 ^ 56`) for `Depth2MajCircuit 521 s` agreeing on `∀ x < p521_p` |
| 9 | `p521_isValidP521X_unbounded_majOfLTF_gt_2pow56` | [L3632](Track26.lean#L3632) | **Upgrade B9a** | Standalone `86,600,000,000,000,000 < s` (`> 2 ^ 56`) floors for `Depth2MajCircuit 521 s`, `TH_t^s ∘ RealLTF`, and `MAJ_s ∘ RealLTF` agreeing on `∀ x < p521_p` |
| 10 | `p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33` | [L3655](Track26.lean#L3655) | **Upgrade B9a** Flagship | Completely unrestricted arbitrary-real-weight `Depth2ThrCircuit 521 s` requires **`33 ≤ s`** Layer-1 gates and `TC0Circuit 521 2` requires **`34 ≤ C.size`** total gates on `∀ x < p521_p` |
| 11 | `p521_n_sub_one_gt_router_cutoffs` | [L3696](Track26.lean#L3696) | **Upgrade B9b** Kernel | `6 * 2^320 * 2^198 < p521_n - 1`, `3 * 2^320 * 2^199 < p521_n - 1`, `6 * 2^256 * 2^262 < p521_n - 1`, `3 * 2^256 * 2^263 < p521_n - 1` |
| 12 | `p521_xonly_non_antisym_rat_bank_floor` | [L3705](Track26.lean#L3705) | **Upgrade B9b** | Universal `p521_n - 1 ≤ 6 * B * D` on literal `p521_G` (`Track2.RoutedRatBank`) |
| 13 | `p521_xonly_non_antisym_poly_bank_floor` | [L3720](Track26.lean#L3720) | **Upgrade B9b** | Universal `p521_n - 1 ≤ 3 * B * D` for polynomial branches (`den j = 1`) on literal `p521_G` |
| 14 | `p521_xonly_shared_poly_wire_mobius_floor` | [L3739](Track26.lean#L3739) | **Upgrade B9b** | Universal `p521_n - 1 ≤ 6 * B * C.wire.totalDegree` (`deg A ≥ 1`, ZERO trace-exclusion!) |
| 15 | `p521_xonly_shared_poly_wire_affine_floor` | [L3752](Track26.lean#L3752) | **Upgrade B9b** | Universal `p521_n - 1 ≤ 2 * B * deg A` and `p521_n - 1 ≤ 3 * B * C.wire.totalDegree` for affine combiners (`deg A ≥ 1`, ZERO trace-exclusion!) |
| 16 | `p521_xonly_mobius_floor_2pow320` | [L3770](Track26.lean#L3770) | **Upgrade B9b** | Concrete `B = 2^320` rational bank: **`2 ^ 198 < D`** (`∀ depth, D ≤ 2^depth → 199 ≤ depth`) |
| 17 | `p521_xonly_poly_floor_2pow320` | [L3796](Track26.lean#L3796) | **Upgrade B9b** | Concrete `B = 2^320` polynomial bank: **`2 ^ 199 < D`** (`∀ depth, D ≤ 2^depth → 200 ≤ depth`) |
| 18 | `p521_shared_poly_wire_floors_2pow320` | [L3826](Track26.lean#L3826) | **Upgrade B9b** | Concrete `B = 2^320` shared polynomial wire (`deg A ≥ 1`, ZERO trace-exclusion): Möbius **`2 ^ 198 < D_w`** (`D_w ≤ 2^depth → 199 ≤ depth`), affine **`2 ^ 199 < D_w`** (`D_w ≤ 2^depth → 200 ≤ depth`) |
| 19 | `p521_xonly_router_floors_2pow256` | [L3860](Track26.lean#L3860) | **Upgrade B9b** | Concrete `B = 2^256`: Möbius/rational **`2 ^ 262 < D`** (`D ≤ 2^depth → 263 ≤ depth`), affine **`2 ^ 263 < D`** (`D ≤ 2^depth → 264 ≤ depth`) |
| 20 | `track26_p521_unconditional_sweep_master` | [L3932](Track26.lean#L3932) | **Master Capstone** | Unified zero-hypothesis bundle of core A2 + B9a + B9b theorems on literal `NIST P-521` (with A2 `TC0 ≥ 30`, B9a `(396,124)` `UPP ≥ 62`, and `4.95×10^{18}` in companion theorems #3, #7, #8) |

---

## 3. Honest Scope Matrix

| Upgrade | Target Function | Model Class | Scaling Regime (`n = 521` Instance) | Exact Lower Bound | What It Does NOT Claim |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **A2** | Discrete-log LSB `swLsbAtGen` (Pop. 1: `≥ 50%` of generators) | `Depth2MajCircuit 521 s` (`MAJ ∘ RealLTF`) | Exponential regime | `s > 2^48` (`> 2.81 × 10^{14}`, ZERO Weil) | Does not isolate a single fixed generator (such as literal `p521_G` alone) |
| **A2** | Discrete-log LSB `swLsbAtGen` (Pop. 1: `≥ 50%` of generators) | Unrestricted `Depth2ThrCircuit 521 s` / `TC0Circuit 521 2` | Sublinear (`Ω(n / log n)`) regime | `29 ≤ s` / `30 ≤ C.size` | Not an exponential gate count for arbitrary-real-weight `THR ∘ THR` |
| **A2** | Discrete-log LSB `swLsbAtGen` (Pop. 2: separate `≥ 50%` bound) | Total Boolean extension `signRank` on `swValidSet 343 177` | Exponential regime | `2^34 ≤ signRank` (`> 1.71 × 10^{10}`) | Separate `≥ 50%` population from Pop. 1; applies to total sign-matrix extensions on `Fin (2^343) × Fin (2^177)` |
| **B9a** | Single-key valid-`x` curve membership `isValidP521XBool` (`x < p521_p`) | `signRank` / `UPP` on `(396, 124)` & `(396, 125)` | Exponential / Linear regime | `signRank > 2^61` (`UPP ≥ 62`) on `(396, 124)`; `signRank > 2^62` (`> 4.95 × 10^{18}`, `UPP ≥ 63`) on `(396, 125)` | Curve membership (`∃ y, y² = x³ - 3x + b`), NOT ECDLP inversion |
| **B9a** | Single-key valid-`x` curve membership `isValidP521XBool` (`x < p521_p`) | `THR_W ∘ RealLTF`, `Depth2MajCircuit 521 s`, `TH_t^s ∘ RealLTF`, `MAJ_s ∘ RealLTF` | Exponential regime | `> 8.66 × 10^{16}` (`> 2^56 > 2^55`) arbitrary-real-weight neurons / top-weight sum | Top gate is majority / bounded-`ℓ₁` integer threshold (bottom layer has arbitrary real weights) |
| **B9a** | Single-key valid-`x` curve membership `isValidP521XBool` (`x < p521_p`) | Completely unrestricted `Depth2ThrCircuit 521 s` / `TC0Circuit 521 2` | Sublinear (`Ω(n / log n)`) regime | **`33 ≤ s`** / **`34 ≤ C.size`** (sharp Muroga limit since `M(32) ≈ 8.466 × 10^{16} < 8.66 × 10^{16} < M(33) ≈ 4.165 × 10^{17}`) | Not an exponential gate count for unrestricted arbitrary-real-weight `THR ∘ THR` |
| **B9b** | Exact algebraic ECDLP on literal `p521_G` | `Track2.RoutedRatBank` (non-`n`-antisymmetric used branches) & `Track2.SharedPolyWireCircuit` (`deg A ≥ 1`, ZERO trace-exclusion) | Exponential degree / Linear depth regime | At `B = 2^320`: Möbius `D > 2^198` (`D ≤ 2^{depth} → depth ≥ 199`), affine `D > 2^199` (`D ≤ 2^{depth} → depth ≥ 200`); at `B = 2^256`: Möbius `D > 2^262` (`D ≤ 2^{depth} → depth ≥ 263`), affine `D > 2^263` (`D ≤ 2^{depth} → depth ≥ 264`) | Applies to exact `x`-only routed rational/Möbius algebraic banks with non-antisymmetric branches or shared wire with `deg A ≥ 1` |

---

## 4. Hygiene & Axiom Audit

### Raw-File Hygiene Check (Code AND Comments)
- `sorry`, `admit`, `axiom` (substring), `native_decide`, `unsafe`, `implemented_by`, `extern`, `maxHeartbeats`, `maxRecDepth`: **0 matches across entire raw file**
- Compiler warnings (`--wfail`): **0**

### Verbatim `#print axioms` Output (All `20` Public Theorems)
Command:
```sh
{ echo "import RhoFloor.Frontier.Track26"; \
  grep -oE "^(theorem|lemma) [A-Za-z0-9_']+" RhoFloor/Frontier/Track26.lean \
  | awk '{print "#print axioms RhoFloor.Frontier.Track26." $2}'; } \
| systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 \
  taskset -c 0,1 env LEAN_NUM_THREADS=1 lake env lean --stdin
```
Verbatim result:
```text
'RhoFloor.Frontier.Track26.p521_cubic_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.p521_generator_avg_maj_thr_and_signRank_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.p521_generator_avg_tc0_depth2_ge_30_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.sum_norm_indicatorFourierSum_fin_truncated_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.abs_sum_fin_shift_quadraticChar_eval_truncated_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.murogaWeightBound_32_le_86600T' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.p521_unconditional_singleKey_exp_floors_396_124' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.p521_unconditional_singleKey_exp_floors_396_125' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.p521_isValidP521X_unbounded_majOfLTF_gt_2pow56' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.p521_isValidP521X_unconditional_unrestricted_thrOfThr_ge_33' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.p521_n_sub_one_gt_router_cutoffs' depends on axioms: [propext]
'RhoFloor.Frontier.Track26.p521_xonly_non_antisym_rat_bank_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.p521_xonly_non_antisym_poly_bank_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.p521_xonly_shared_poly_wire_mobius_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.p521_xonly_shared_poly_wire_affine_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.p521_xonly_mobius_floor_2pow320' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.p521_xonly_poly_floor_2pow320' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.p521_shared_poly_wire_floors_2pow320' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.p521_xonly_router_floors_2pow256' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track26.track26_p521_unconditional_sweep_master' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Every single public theorem depends strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`).
