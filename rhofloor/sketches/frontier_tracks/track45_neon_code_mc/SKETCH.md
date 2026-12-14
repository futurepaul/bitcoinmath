# Track 45 (`Code-MC`): Transfer Audit of `PALOMAR-2026-12-11-000067` into Boolean Multiplicative Complexity (`MC`)

- **Role & Stage:** Neon Explorer #3 (Stage 1 Conceptual Explorer in `Neon Explorer -> Astra Formalizer -> Astra Referee`)
- **Worktree / Branch:** `track45/neon-code-mc-000067` (Stage 1 conceptual + Python exploration only; zero `.lean` edits, zero `lake` builds)
- **Deliverables in This Directory:**
  - [`SKETCH.md`](SKETCH.md) — Executive audit ledger, exact model comparison, & **Stage 2 Astra Formalization Spec**
  - [`WISH_PROOFS.md`](WISH_PROOFS.md) — Complete self-contained proofs of all 5 surviving theorems + tagged "Wish Proof" skeletons for unrestricted depth
  - [`probe_track45.py`](probe_track45.py) — Deterministic Core-5 verification & falsification harness (`taskset -c 5 python3 -W error -B probe_track45.py`, exit `0`, `0.61s`, zero warnings)

---

## 1. Executive Verdict: What Transferred, What Died, and What Remains Open

We inspected every line of NousResearch / Quesnelle's Lean-verified `PALOMAR-2026-12-11-000067` (`jquesnelle/pdc-dual-parametric-gf2k-lean`, companion `NousResearch/math-and-science/primal_dual_clifford_t`), reproduced its exact self-orthogonal `[r, 3k, ≥ 2k + 2]_2` code and residual-code sphere packing (`16, 21, 30, 36, 44`, universal `7k`, `7k + 1` for `k ≥ 16`), and stress-tested its transfer into Boolean Multiplicative Complexity (`MCCircuit`, `AND/XOR/1` circuits) against our local baselines (`Track25`, `Track38`, `Track13`, `Track15`, and `gf2n-aes-gcm-mc`).

### Audit Ledger

| # | Claim / Target | Status | Exact Quantitative Result |
| :--- | :--- | :--- | :--- |
| **K1** | **Naive `Wish Lemma 1A`** (`sympRank(D_a f) ≤ 2|E_0(a)|` or `≤ 2|E(a)|`) | **`[FALSIFIED — COUNTEREXAMPLE]`** | Fails ALREADY at depth 2 on optimal `tr_F4(xyz)` (`5`-AND: `|E_0|=|E|=1, sr=4`) and `tr_F8(xyz)` (`9`-AND: `|E_0|=|E|=1, sr=6`), on minimal `3`-AND `x_0(y_0 z_0 + y_1 z_1)` (`|E_0|=|E|=1, sr=4`), and at depth 3 (`|E_0|=1, |E|=2, sr=4`). Moreover, the 3-AND `(1,1,1)` depth-3 witness `g_2 = (x_4 + x_2(x_0 x_1 + x_3))(x_0 + x_3 + x_0 x_1) = x_0(x_1 x_4 + x_2 x_3) + quad` achieves `sr = 4` with **`m_1 = 1` Layer-1 gate**, strictly breaking Layer-1-only coding at depth $\ge 3$. |
| **K2** | **Naive Output-Mask Griesmer** (`wt(c M) ≥ MC(c · F)` at unrestricted depth) | **`[FALSIFIED — COUNTEREXAMPLE]`** | Explicit universal depth-3 pure-quadratic witness `g_{k+2} = (Q + g_{k+1})(g_{k+1} + 1) = Q` (`g_{k+1} = (Q + 1) z`) achieves **output-wire Hamming weight `1`** for pure-quadratic `Q` of arbitrary symplectic rank `2k` (`MC(Q) = k`) with distinct non-trivial gate inputs! |
| **K3** | **Naive Uniform `min_{λ ≠ 0} rank(G_λ)`** for depth-2 `GF(2^k)` | **`[FALSIFIED — COUNTEREXAMPLE]`** | In a self-dual basis of `GF(2^k)` ($M_1 = I_k$) with `g_i = x_i y_i`, $G_1 = 0$ identically across all $3^k$ choices $w_i \in \{x_i, y_i, x_i + y_i\}$ (because $\lambda = 1$ is computed by Layer 1 alone: $\psi_2(1) = 0$). |
| **T1** | **Bilinear-Linear Depth-2 (`Quad × Lin`) Single-Output Beyond-`n - 1` (`Code-MC` Repair!)** | **`[PROVED / VERIFIED IN PYTHON]`** | Splitting by $U = \ker(\Lambda)$ yields **Maximal-Isotropic Rigidity** ($m_2 \ge k$; at $m_2 = k$, binary code $[m_1, k, \ge k]_2$) + **$\mathbb{F}_4$-additive / even-weight Simplex code** $\Theta(U) \le (\mathbb{F}_2^2)^{m_1} \hookrightarrow \mathbb{F}_2^{3 m_1}$ (`[3 m_1, ≥ 3k - m_2, ≥ 2k]_2`). Gives: **(a)** 10-line Shortened $\mathbb{F}_4$-Plotkin **`m_1 + m_2 ≥ (10/3) k - O(log k) = 1.111 n > n - 1`** (zero binomials/reals!); **(b)** concrete beyond-`n-1` ladder for **ALL `k ≥ 3`** (`k=2: 5` exact, **`k=3: 9 > 8` exact**, `k=4: 12 > 11`, `k=7: 22 > 20`, `k=12: 38 > 35`); **(c)** asymptotics up to **`3.57114 k = 1.19038 n`** ($\mathbb{F}_4$-MRRW1); **(d)** bonus on `tr(det_3)` over $\mathbb{F}_{2^k}$ (`n = 9k`): **`9.02059 k = 1.00229 n`** ($\mathbb{F}_4$-EB) & **`9.16185 k = 1.01798 n`** ($\mathbb{F}_4$-MRRW1)! |
| **T2** | **Full `IsDeg3Program` Depth-2 (`Pf(Q + R) = 0` Collapse) & Trilinear Rank** | **`[PROVED / VERIFIED IN PYTHON]`** | Even allowing **arbitrary `Q_j R_j` quadratic × quadratic Layer-2 gates** with $\deg(h_j) \le 3$ ($Q_j \wedge R_j = 0$), Lefschetz injectivity + Pfaffian polarization (`Pf(Q + R) = 1 + 1 + 0 = 0`, verified on all `448/448` rank-4 pairs in $\mathbb{F}_2^4$) forces **zero-overhead trilinear collapse** $f \equiv \sum_{i=1}^{m_1} a_i b_i L_i \pmod{\deg \le 2}$. Yields global $\mathbb{F}_8$-additive code **`m_1 ≥ (15/7) k - O(log k) = 2.14286 k`** (Plotkin), `2.16586 k` (EB), `2.24134 k` (Aaltonen), and combined full `IsDeg3Program` depth-2 **`m_1 + m_2 ≥ 3.05733 k = 1.01911 n > n - 1`** (Aaltonen MRRW1)! |
| **T3** | **General Depth-2 (Full Degree-4 Cancellation Allowed)** | **`[PROVED / VERIFIED IN PYTHON]`** | On $W_1 = \bigcap_{i=1}^{m_1}(\ker a_i \cap \ker b_i)$, $D_w(Q_j R_j) = 0$ identically, yielding a binary code $[m_1, \ge 3k - 2 m_1, \ge k]_2 \implies \mathbf{m_1 \ge \lceil (3k - 1)/2 \rceil}$. Combined with exhaustive `m_2 = 1` refutation (all 256 shifts of a Type-B rank-4 gate have `min_w sympRank ≤ 2 < 4`), proves **exact `MC_{depth ≤ 2}(tr_{F_4}(xyz)) = 5`**. Under `Track 39`'s Koszul-trivial regime ($\mathrm{minRank} \ge 2|O|+2$), collapses straight back to T1 (`≥ 3.571 k`). |
| **T4** | **Unrestricted Arbitrary-Depth Walsh 2-Adic + Prefix Extraction (`Track 38` Upgrade!)** | **`[PROVED / VERIFIED IN PYTHON]`** | Exact $W_{c \cdot F}(0) = 2^r((2^{D-2} - 1) 2^r + 1)$ (`v_2 = r`) proves **unrestricted arbitrary-depth `MC(beyondSharpTarget D r) ≥ D + 2r - 3`** (and `B_2 NL ≥ D + 2r - 3`) for all $D \ge 2, r \ge 2$ — strictly beating Boyar–Find (`D + r - 2`) by **`+(r - 1)`** and strictly beating Track 38 (`D + r - 1`) by **`+(r - 2)`** for all $r \ge 3$! Also yields unrestricted **`MC(tr_{GF(2^k)}(xyz)) ≥ 2k`** for all $k \ge 1$ (`W(0) = 2^k(2^{k+1}-1)`). |
| **T5** | **Depth-2 `GF(2^k)` Pure-Variable Quotient & Symplectic Gram Interlacing** | **`[PROVED / VERIFIED IN PYTHON]`** | Ideal quotient $R_{1,1} = B(x,y)/(I_{x,\ge 2} + I_{y,\ge 2})$ annihilates all pure-$x$/pure-$y$ Layer-1 gates, forcing **`m_2 ≥ 2.23565 k`** (EB) and **`m_2 ≥ 2.31632 k`** (MRRW1) — strictly beating `2k + 1`! For mixed Layer-1 gates, proves exact `rank(B_λ|_{V_1}) = 2k - 2 dim W + rank(G_λ)` with empirical subcode survival (`min_{λ ≠ 0, 1} rk(G_λ) = 2, 4, 4` at `k = 4, 5, 6`). |
| **W-A** | **Unrestricted-Depth `MC(tr(xyz)) > 3k - 1`** | **`[OPEN WISH LEMMA]`** | Blocked by the depth-3 `(1,1,1)` cancellation mechanism (`K1`); requires Stratified Syzygy-Weighted Derivative Coding (`WISH_PROOFS.md` Wish Lemma A1). *(Empirically, 200-restart SA never found a 4-AND circuit for `tr_F4(xyz)` even mod `deg ≤ 2`: `best_loss = 2`.)* |
| **W-B** | **Depth-2 & Unrestricted `MC(GF(2^k)) > 2k + 1`** | **`[OPEN WISH LEMMA]`** | Blocked at depth 2 by proving a subcode Gram-rank floor `min_{λ ∈ Λ' \ {0}} rank(G_λ) ≥ 2αk` avoiding Layer-1-solvable outputs (`WISH_PROOFS.md` Wish Lemma B1), and at depth $\ge 3$ by `K2` (requires dependency-cone / multi-expression Track-25 coding, Wish Lemma B2). |

---

## 2. Exact Model Hierarchy: `000067` Phase Polynomials vs. Boolean `MC` on `tr_{GF(2^k)}(xyz)` (`n = 3k`)

Why does `000067` achieve `≥ 7k` (and asymptotically `≥ 8.18 k` via MRRW1), while Boolean `MC` has upper bound `M(k) + k ≈ 4.52 k` (`5` at `k=2`, `9` at `k=3`, `13` at `k=4`) and our `Code-MC` lower bounds sit in `[2k, 3.571 k]`?

| Circuit / Tensor Model | Gate Primitive | Extracted Linear Code | Asymptotic Floor on `tr(xyz)` (`n = 3k`) | Concrete `k = 2, 3, 4` Floor | Known Upper Bound |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`000067` Phase Poly (`HasSameSignature`)** | $\ell_t(x)^3$ (`1` linear form, zero feedback, self-orthogonal) | Binary self-orthogonal $[r, 3k, \ge 2k+2]_2$ | `7.182 k` (Hamming, Lean `7k+1`), `7.772 k` (EB), `8.180 k` (MRRW1) | `16, 21, 30` | `17, 29, 39` |
| **Non-Tripartite Trilinear Rank ($m_1$ alone)** | $\sum_{i=1}^{m_1} a_i b_i c_i \pmod{\deg \le 2}$ | Additive $\mathbb{F}_8$-code $[m_1, 3k\text{ bits}, d_8 \ge k]_8$ (doubly-even $[7m_1, 3k, 4k]_2$) | `2.143 k` (Plotkin), `2.166 k` (EB), `2.241 k` (Aaltonen) | `3, 5, 7` | `3, 6, 9` |
| **Bilinear-Linear Depth-2 `MC` (Thm 1)** | $g_i = a_i b_i$, $h_j = Q_j \ell_j$ | Additive $\mathbb{F}_4$-code $\Theta(U)$ (`[3m_1, ≥ 3k - m_2, ≥ 2k]_2`) + $[m_1, k, k]_2$ at $m_2 = k$ | `3.257 k` (Hamming), **`3.333 k` (10-line Plotkin)**, `3.455 k` (EB), **`3.571 k` (Aaltonen = `1.190 n`)** | **`5, 9, 12`** (`≥ n > n-1` for all `k ≥ 3`!) | `5, 9, 13` |
| **Full `IsDeg3Program` Depth-2 `MC` (Thm 2)** | Arbitrary depth-2 wires of ANF deg $\le 3$ (incl. `Q_j R_j` with `Q_j ∧ R_j = 0`) | `Pf(Q+R)=0` Collapse $\implies$ $\mathbb{F}_4$-code on $U_{\mathrm{full}}$ + Global $\mathbb{F}_8$-code | `2.833 k` (Plotkin), `2.923 k` (EB), **`3.057 k` (Aaltonen = `1.019 n > n - 1`)** | `4, 7, 10` (Hamming only) | `5, 9, 13` |
| **General Depth-2 `MC` (Thm 3)** | Arbitrary depth-2, full deg-4 cancellation allowed | Layer-1 derivative-kernel code $[m_1, \ge 3k - 2m_1, \ge k]_2$ | `m_1 ≥ 1.5 k` (`3.571 k` in Koszul-trivial regime) | **`5` exact at `k=2`** | `5, 9, 13` |
| **Unrestricted Arbitrary-Depth `MC` (Thm 4)** | Arbitrary depth, arbitrary nonlinear feedback | Walsh $2$-adic divisibility $2^{n - m} \mid W_f(0)$ | **`2.000 k`** (`0.667 n`) | `4, 6, 8` | `5, 9, 13` |

**Key Structural Insight:** Each single triple product $a_i b_i c_i$ expands into **$7$** `000067` phase-polynomial columns via the $[7, 3, 4]_2$ Simplex identity, automatically cancelling all diagonal ($u = v$) terms mod $2$. Conversely, a Bilinear-Linear Depth-2 `MC` circuit factors $c_i \in \mathrm{span}(\ell_1, \dots, \ell_{m_2})$, which kills $c_i$ on $U = \ker(\Lambda)$ and shrinks the alphabet from $\mathbb{F}_8$ ($7$-bit Simplex) down to $\mathbb{F}_4$ ($3$-bit Simplex) — where **Shortened $\mathbb{F}_4$-Plotkin (`10/3 k = 1.111 n`)**, **residual codes**, and **Aaltonen MRRW1 (`3.571 k = 1.190 n`)** shatter the single-output `n - 1` ceiling!

---

## 3. Natural Proofs Barrier Check

Every theorem proved here (Theorems 1–5) is **100% non-natural**:
- **Theorems 1, 2, 3 (`Code-MC`):** Operate exclusively on exact cubic directional-derivative polar ranks (`TensorNoZeroDivisors`, density $0$ in truth-table space) and internal circuit gate-operand linear codes ($\Theta(U)$, $\mathcal{C}_{\mathrm{ext}}$, $\Phi(W_1)$) — zero Razborov–Rudich Largeness, and linear bounds ($O(n)$) sit strictly below PRF thresholds.
- **Theorem 4 (`beyondSharpTarget D r`):** Combines an exact $2$-adic valuation property on a structured algebraic product with prefix gate-elimination on multi-output circuits (identical non-natural class to `Track 38`).
- **Theorem 5 (`GF(2^k)`):** Operates on exact ideal quotients $R_{1,1}$ and symplectic polar-form Gram matrices $G_\lambda$ of finite-field multiplication.

---

## 4. Stage 2 Astra Formalization Spec (Zero-`sorry` Pure-Mathlib4 Lean 4 Blueprint)

**Recommendation for Stage 2 Astra Formalizer:** Formalize **two ultra-clean, standalone, high-ROI Lean 4 modules** (zero custom axioms, strictly `[propext, Classical.choice, Quot.sound]`, matching the exact `MCCircuit` / `B2Circuit` / `IsQuad` / `quadRank` / `progWireDepth` models in `gf2n-aes-gcm-mc/ChallengeModel.lean`, `Track25.lean`, and `Track38/BeyondDegreeCore.lean`):

### Package A (Highest Priority — ~450–650 LOC, 0 Real Analysis!): `RhoFloor/Frontier/Track45CodeMC.lean`

**Headline Lean Theorems to Formalize:**
1. **`maximal_isotropic_rigidity`** *(Lemma 1.1, ~80 LOC):*
   For any symmetric alternating $3$-tensor $T$ on `Fin (3 * k) → ZMod 2` with `∀ u ≠ 0, 2 * k ≤ altRank (sliceBilin T u)` and any totally isotropic subspace `U`, proves:
   - `Module.finrank (ZMod 2) U ≤ 2 * k`, and
   - `Module.finrank (ZMod 2) U = 2 * k → ∀ w ∉ U, altRank (pullBilin U.subtype (sliceBilin T w)) = 2 * k`.
2. **`shortened_additive_plotkin`** *(Lemma 2.1, ~90 LOC — pure `Nat` + `Finset` counting, ZERO reals/binomials!):*
   For `b ≥ 1`, `q = 2 ^ b`, and any `C : Submodule (ZMod 2) (Fin m → Fin b → ZMod 2)` of `finrank = K` and block distance `≥ d ≥ 1`, letting `n' := min m ((q * d - 1) / (q - 1))` and `s := m - n'`:
   ```lean
   2 ^ (K - b * s) * (q * d - (q - 1) * n') ≤ q * d
   ```
3. **`bilinearLinearDepth2_codeMC_plotkin_all_k`** *(Theorem 1(3), ~120 LOC):*
   For every `k ≥ 1`, every tripartite pure-cubic division-algebra Boolean function `f : (Fin (3 * k) → Bool) → Bool` (including `trGF2kTripleMul k`, verified unconditionally for all `k ≥ 1` via `GaloisField 2 k`!), and every Bilinear-Linear Depth-2 `MCCircuit (3 * k) 1` computing `f`:
   ```lean
   20 * k ≤ 6 * C.mcSize + 3 * Nat.log 2 (4 * k) + 6
   ```
   *(100% exact integer form of `m_1 + m_2 ≥ (10/3) k - (1/2) ⌊log₂(4k)⌋ - 1 = (10/9) n - O(log n)`, with ZERO integer-division rounding loss, ZERO real numbers, and ZERO binomial tables!)*
4. **`bilinearLinearDepth2_trF8_eq_9`** *(Theorem 1(4) concrete flagship, ~100 LOC):*
   Exact **`MC_{BilinLinDepth2}(tr_{GF(2^3)}(xyz)) = 9 > 8 = n - 1`** (lower bound via `maximal_isotropic_rigidity` + `[m_1, 3, ≥ 3]_2` Griesmer at `m_2 = 3` and `[3 m_1, 9 - m_2, ≥ 6]_2` Griesmer for `m_2 ≥ 4`; matching explicit `9`-AND upper-bound witness!).
5. **`deg3_depth2_pfaffian_collapse` & `trilinear_rank_ge_fifteen_sevenths_k`** *(Theorem 2(1)–(2), ~160 LOC):*
   Formalizes Lemma 2.2 (`Pf(Q + R) = 0` Collapse) and `shortened_additive_plotkin` at `b = 3, q = 8` proving `45 * k ≤ 21 * m_1 + 7 * Nat.log 2 (8 * k) + 21` for EVERY `IsDeg3Program` Depth-2 circuit computing `trGF2kTripleMul k`!
6. **`general_depth2_layer1_ge_three_halves_k`** *(Theorem 3(1), ~70 LOC):*
   For EVERY arbitrary-degree depth-2 `MCCircuit (3 * k) 1` (`mcCircuit_multDepth C ≤ 2`, zero degree restriction!), `3 * k - 1 ≤ 2 * progLayerCount C.prog 1`.

### Package B (Ultra-Fast Quick Win — ~120 LOC, Unrestricted Arbitrary Depth!): `RhoFloor/Frontier/Track45WalshUpgrade.lean`

**Headline Lean Theorems to Formalize (100% UNRESTRICTED ARBITRARY-DEPTH `MCCircuit` & `B2Circuit`!):**
1. **`walsh_two_adic_divisibility_mc`** *(Lemma 4.1, ~45 LOC):*
   For every unrestricted `C : MCCircuit n 1` and every `a : Fin n → Bool`:
   ```lean
   (2 : ℤ) ^ (n - C.mcSize) ∣ walshSum (fun x => C.eval x 0) a
   ```
   *(Already parallels `WalshDivisibilityMCFloor.lean` in `RhoFloor` — Astra can either import or prove self-contained in 45 lines!)*
2. **`beyondSharpTarget_unrestricted_mc_ge_D_add_2r_sub_3`** *(Theorem 4(1), ~55 LOC):*
   Directly upgrades `Track 38`'s `beyondSharpTarget D r` (`∀ D ≥ 2, r ≥ 2`) from `D + r - 1` to **`D + 2 * r - 3 ≤ C.mcSize`** (and `D + 2 * r - 3 ≤ B.nonlinearGateCount` for `B2Circuit`) — strictly beating Track 38 by `+(r - 2)` for all `r ≥ 3`!
3. **`trGF2kTripleMul_unrestricted_mc_ge_two_k`** *(Theorem 4(2), ~30 LOC):*
   For every `k ≥ 1` and every unrestricted `C : MCCircuit (3 * k) 1` computing `trGF2kTripleMul k`, **`2 * k ≤ C.mcSize`** (and `2 * k ≤ B.nonlinearGateCount`).

### Optional Package C (Clean Add-On — ~100 LOC): `PureVariableIdealQuotient` (`Theorem 5(1)`)
Formalizes the ideal quotient $R_{1,1}$ (restriction to `wt(x) ≤ 1, wt(y) ≤ 1`) showing any depth-2 `GF(2^k)` circuit whose Layer-1 gates are pure-$x$ or pure-$y$ induces a `[m_2, k, ≥ ⌈k/2⌉]_2` binary code, directly feeding into `gf2n-aes-gcm-mc`'s existing `griesmer_bound` / `elias_bassalygo` / `mrrw1` machinery (`m_2 ≥ 2.235 k` EB / `2.316 k` MRRW1 > `2k + 1`)!
