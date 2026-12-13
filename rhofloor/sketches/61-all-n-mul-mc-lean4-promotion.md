# Sketch 61 — Lean 4 Kernel Formalization of Infinite-Family Super-`2n` Multiplicative Complexity Lower Bounds for Binary Polynomial Multiplication `Mul_n`

- **Status:** `100% FORMALIZED IN LEAN 4.36.0 — 0 SORRY, 0 NATIVE_DECIDE, 0 WARNINGS, STRICTLY STANDARD AXIOMS [propext, Classical.choice, Quot.sound]`
- **Module:** [`RhoFloor/MulAllNMCFloor.lean`](../RhoFloor/MulAllNMCFloor.lean) (`16,593` LOC, `320` theorems + `156` definitions, **100% Mathlib-self-contained** — ZERO `RhoFloor.*` imports, ZERO edits to `RhoFloor.lean`, `README.md`, `MAP.md`, or any existing `.lean` file).
- **Originating Blueprint:** Wave 37D / [Sketch 55](55-mul6-mc15-and-asymptotic-drop-by-one.md) (Theorems 55.1, 55.2, 55.3A–D, and the explicit `22`-AND CRT upper bound for `Mul_7`).

---

## 0. Executive Scorecard (Formalized Headline Theorems)

Every theorem below is machine-checked in Lean 4 over **unrestricted non-bilinear** `AND`/`XOR`/`1` Boolean circuits (`MCCircuit`) AND transferred to **arbitrary full-16-gate `B₂` Boolean circuits** (`B2Circuit`) via `b2Circuit_to_mcCircuit`:

| # | Formalized Lean 4 Theorem | Mathematical Statement | Proof Mechanism (ZERO SAT, ZERO `native_decide`, ZERO Orbit Enumeration) |
|---:|---|---|---|
| 1 | `sharp_quad_prod_rigidity` (`L3278`) | `∀ d u v ∈ poly_2, u * v ∈ poly_2 → ∃ δ ∈ {0, u, v}, polarRank (u * v + δ) ≤ 2` | **100% purely symbolic** for all `d : ℕ`: symplectic normal form + Lemma E1 exterior wedge + 5-line `Fin 4 → ZMod 2` Pfaffian rigidity (ZERO `decide`). |
| 2 | `mc_ge_of_slackClosed` (`L3907`) | `SlackClosed s F → dim A(F) = d + 1 + r₁ → r₁ + s + 1 ≤ C.mcSize` | Wire-space finrank monotonicity from `MCCircuit` gate sequences (`IsGateSeq`). |
| 3 | `slackClosed1_of_rankBounded_qtrap` (`L4071`) | `R_trap ≥ max(4, R_min + 4) ∧ dim Vtrap A R_trap < dim A → SlackClosed 1 F` | Universal 1-slack closure criterion: Case 1 (`polarRank ≤ 4`), Type F (Lemma E1 `wedge22 = 0`), Type L (Lagrangian coset restriction + Theorem 55.1 + codim interlacing). |
| 4 | `slackClosed_succ_of_homomorphism_drop` (`L4450`) | Inductive `s → s + 1` Homomorphism Drop-by-1 | Restricts first escape gate `u₁ * v₁ ∉ A` to an affine coset where `u₁ * v₁ ∈ A|_H`, invoking `SlackClosed s (F|_H)`. |
| 5 | `hankel_span_dim_le_D` (`L5396`) | `∀ r < min(na, nb), finrank (hankelLowRankSpan na nb r) ≤ 2^(r+1) + r - 2` | Universal annihilator `P_r(X) = ∏_{m=1}^r (X^(2^m) + X)` (`deg = 2^(r+1) - 2`) + Frobenius–Kronecker Hankel recurrence (`D(0..6) = 0, 3, 8, 17, 34, 67, 132`). |
| 6 | `polyMulF2_mc_ge_two_n_plus_one_of_ge_18` (`L6657`) | `∀ n ≥ 18, MC(Mul_n) ≥ 2n + 1` | Exact `Q*(Mul_{na,nb}) = span{C(0), C(∞), C(1)}` (`R_min = 4`, `R_trap = 8`, `D(4) = 34 < 2n - 1`) via `slackClosed1_of_rankBounded_qtrap`. |
| 7 | `polyMulF2_mc_ge_two_n_plus_one` (`L16360`) | **Zero-gap:** `∀ n ≥ 4, MC(Mul_n) ≥ 2n + 1` *(tight: `MC(Mul_3) = 6`)* | **ALL `n ≥ 5` uniformly** via the 8-dim trap `V_8 = Vtrap A 4`, `25`-wedge Plücker rigidity, & `S_3`-conjugate `p = 0` collision closure (`polyMulZ2Asym_slackClosed1_of_ge_5`), PLUS exact **`n = 4`** via the `S_3`-invariant 6-dim trap `V_6 < A_4`, `H2(4)` dual-functional Case 1, `63`-entry Type F `decide` witness, `12`-wedge Plücker classification, and `W_{𝔽_4}` cubic Type L exclusion (`polyMulZ2Asym_4_slackClosed1`). |
| 8 | `polyMulF2_b2Circuit_ge_two_n_plus_one` (`L16380`) | **Zero-gap full `B₂`:** `∀ n ≥ 4, C_{B₂}^{nl}(Mul_n) ≥ 2n + 1` | Exact nonlinear-gate-preserving `B2Circuit → MCCircuit` transfer (`b2Circuit_to_mcCircuit`). |
| 9 | `polyMulF2_mc_ge_two_n_plus_two` (`L10056`) | **Orbit-free 2-slack:** `∀ n ≥ 69, MC(Mul_n) ≥ 2n + 2` | Direct-sum independence of the four 4D place spaces `W_0, W_∞, W_1, W_{𝔽_4}` (`π₁₆`), `R_min ≤ 6`, `R_trap = 10`, `D(6) = 132 < 2n - 2` across all three Drop-by-1 cosets (`polyMulZ2Asym_slackClosed2`). |
| 10 | `polyMulF2_b2Circuit_ge_two_n_plus_two` (`L10076`) | **Orbit-free full `B₂` 2-slack:** `∀ n ≥ 69, C_{B₂}^{nl}(Mul_n) ≥ 2n + 2` | Exact `B2Circuit → MCCircuit` transfer. |
| 11 | `polyMulF2_mc_unbounded_slack` & `polyMulF2_b2Circuit_unbounded_slack` (`L6341`, `L6372`) | **Unbounded slack (Boyar–Find):** `∀ k, ∃ N₀, ∀ n ≥ N₀, MC(Mul_n) ≥ 2n + k` (and `C_{B₂}^{nl} ≥ 2n + k`) | Explicit tower `codimTower`, constructive threshold `unboundedSlackN0 k`, and backward induction `polyMulPullback_slackClosed_tower` combining Theorems 55.2, 55.3A, and `slackClosed_succ_of_homomorphism_drop`. |
| 12 | `polyMulF2_7_mc_le_22` (`L16527`) | `∃ C : MCCircuit 14 13, C.computes (polyMulF2 7) ∧ C.mcSize = 22` | Explicit `22`-AND CRT bilinear circuit over `x(x+1)(x²+x+1)(x³+x+1)(x³+x²+1)` + top 3 coefficients, verified on ALL `2¹⁴ = 16,384` inputs algebraically via a `13 × 7 × 7 = 637`-entry kernel `decide` tensor identity (ZERO `native_decide`). |

---

## 1. Module Architecture (`RhoFloor/MulAllNMCFloor.lean`)

The formalization is completely standalone (`module`, importing ONLY Mathlib: `ZMod.Basic`, `Matrix.Rank`, `Dimension.Finrank`, `FiniteDimensional.Defs`, `Polynomial.FieldDivision`, `AdjoinRoot`, `FieldTheory.Finite.Basic`, `Tactic`):

| Section | Line Range | Size & Count | Core Contents |
|---|---:|---:|---|
| **Section 1** | `L46–L567` | `522` LOC (`21` thms, `43` defs) | Standalone `MCAffine`, `MCGate`, `MCProgram`, `MCCircuit`, full-16-gate `B2Circuit`, `b2Circuit_to_mcCircuit`, and `polyMulF2` / `polyMulF2Asym`. |
| **Section 2** | `L568–L1993` | `1,426` LOC (`50` thms, `13` defs) | `Z2Fun d`, ANF monomial basis & `polySubspace d k`, alternating `polarForm`, `polarRank`, codimension-`c` rank interlacing, and symplectic normal form over `𝔽₂`. |
| **Section 3** | `L1994–L3698` | `1,705` LOC (`26` thms, `3` defs) | Discrete derivatives `dDeriv`, `wedge12` / `wedge22`, Lemma E1 (`rk ≥ 6`, `rk = 2`, `rk = 4`), and purely symbolic **Theorem 55.1 (`sharp_quad_prod_rigidity`)** for all `d : ℕ`. |
| **Section 4** | `L3699–L4570` | `872` LOC (`17` thms, `10` defs) | `ambientSubspace`, `gateSeqSpace`, `IsMulClosedIn`, `SlackClosed s`, `mc_ge_of_slackClosed`, `Vstar` / `Vtrap`, **Theorem 55.2 (`slackClosed1_of_rankBounded_qtrap`)**, and `slackClosed_succ_of_homomorphism_drop`. |
| **Section 5** | `L4571–L5474` | `904` LOC (`22` thms, `6` defs) | Rectangular Hankel matrices `hankelMat`, universal annihilator `P_r(X)`, Frobenius–Kronecker recurrence, and **Theorem 55.3A (`hankel_span_dim_le_D`)**: `D(r) = 2^(r+1) + r - 2`. |
| **Section 6** | `L5475–L16388` | `10,914` LOC (`181` thms, `78` defs) | **6.1–6.2:** `mulQuadMask`, `polarRank = 2 * rk(H)`, master pullback bounds; **6.3:** **Theorem 55.3D (`polyMulF2_mc_unbounded_slack`)**; **6.4:** `Q*` classification & `n ≥ 18` (`D(4) = 34`); **6.5:** 4-place independence `π₁₆` & orbit-free **Theorem 55.3C (`∀ n ≥ 69, MC ≥ 2n + 2`)**; **6.6:** Zero-gap universal 1-slack for ALL `n ≥ 5` (`V_8`, 25-wedge Plücker, `S_3` collision closure) + exact `n = 4` (`V_6`, `H2(4)`, 63-entry Type F, 12-wedge Plücker, `W_{𝔽_4}` cubic Type L) → **Theorem 55.3B (`∀ n ≥ 4, MC ≥ 2n + 1`)**. |
| **Section 7** | `L16389–L16593` | `205` LOC (`3` thms, `3` defs) | Explicit `22`-AND CRT bilinear circuit `mul7Circuit22` and algebraic tensor proof **`polyMulF2_7_mc_le_22`**. |

---

## 2. Key Formalized Signatures (Verbatim)

```lean
theorem sharp_quad_prod_rigidity {d : ℕ} {u v : Z2Fun d}
    (hu : u ∈ polySubspace d 2) (hv : v ∈ polySubspace d 2)
    (huv : u * v ∈ polySubspace d 2) :
    ∃ δ : Z2Fun d, (δ = 0 ∨ δ = u ∨ δ = v) ∧ polarRank (u * v + δ) ≤ 2

theorem slackClosed1_of_rankBounded_qtrap {d r₁ : ℕ}
    (F : (Fin d → ZMod 2) → Fin r₁ → ZMod 2)
    (hQuad : ambientSubspace F ≤ polySubspace d 2)
    (R_min R_trap : ℕ)
    (hR4 : 4 ≤ R_trap)
    (hRmin4 : R_min + 4 ≤ R_trap)
    (hRmin : ∀ u ∈ Vstar (ambientSubspace F), ∀ v ∈ Vstar (ambientSubspace F),
      ∃ w : Z2Fun d, (w = u ∨ w = v ∨ w = u + v + (fun _ => 1)) ∧ polarRank w ≤ R_min)
    (hDim : Module.finrank (ZMod 2) (Vtrap (ambientSubspace F) R_trap) <
      Module.finrank (ZMod 2) (ambientSubspace F)) :
    SlackClosed 1 F

theorem slackClosed_succ_of_homomorphism_drop {d r₁ s : ℕ}
    (F : (Fin d → ZMod 2) → Fin r₁ → ZMod 2)
    (hQuad : ambientSubspace F ≤ polySubspace d 2)
    (hProper : ¬ ambientSubspace F ≤ Vstar (ambientSubspace F))
    (hDrop : ∀ u₁ ∈ Vstar (ambientSubspace F), ∀ v₁ ∈ Vstar (ambientSubspace F),
      u₁ * v₁ ∉ ambientSubspace F →
      ∃ (d' : ℕ) (L : (Fin d' → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (t : Fin d → ZMod 2),
        Function.Injective L ∧
        (fun x => (u₁ * v₁) (L x + t)) ∈ ambientSubspace (fun x j => F (L x + t) j) ∧
        SlackClosed s (fun x j => F (L x + t) j)) :
    SlackClosed (s + 1) F

theorem hankel_span_dim_le_D {na nb r : ℕ} (hra : r < na) (hrb : r < nb) :
    Module.finrank (ZMod 2) (hankelLowRankSpan na nb r) ≤ D_hankel r

theorem polyMulF2_mc_ge_two_n_plus_one {n : ℕ} (hn : 4 ≤ n)
    (C : MCCircuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n)) :
    2 * n + 1 ≤ C.mcSize

theorem polyMulF2_b2Circuit_ge_two_n_plus_one {n : ℕ} (hn : 4 ≤ n)
    (C : B2Circuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n)) :
    2 * n + 1 ≤ C.nonlinearGateCount

theorem polyMulF2_mc_ge_two_n_plus_two {n : ℕ} (hn : 69 ≤ n)
    (C : MCCircuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n)) :
    2 * n + 2 ≤ C.mcSize

theorem polyMulF2_b2Circuit_ge_two_n_plus_two {n : ℕ} (hn : 69 ≤ n)
    (C : B2Circuit (n + n) (2 * n - 1)) (hC : C.computes (polyMulF2 n)) :
    2 * n + 2 ≤ C.nonlinearGateCount

theorem polyMulF2_mc_unbounded_slack (k : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ (C : MCCircuit (n + n) (2 * n - 1)), C.computes (polyMulF2 n) →
        2 * n + k ≤ C.mcSize

theorem polyMulF2_b2Circuit_unbounded_slack (k : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ (C : B2Circuit (n + n) (2 * n - 1)), C.computes (polyMulF2 n) →
        2 * n + k ≤ C.nonlinearGateCount

theorem polyMulF2_7_mc_le_22 :
    ∃ C : MCCircuit (7 + 7) (2 * 7 - 1), C.computes (polyMulF2 7) ∧ C.mcSize = 22
```

---

## 3. Verbatim Build & Kernel Axiom Verification

All commands were executed under Linux cgroup discipline (`LEAN_NUM_THREADS=2 taskset -c 0-3`) on Lean `4.36.0` / Mathlib `v4.36.0`:

### 3.1 Clean Kernel Build (`0` Errors, `0` Warnings)

```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.MulAllNMCFloor
Build completed successfully (6371 jobs).
```

### 3.2 Whole-Module `import all` Kernel Axiom & Banned-Token Audit (`2,211` Public + Private Declarations)

```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake exe axioms RhoFloor.MulAllNMCFloor
RhoFloor.MulAllNMCFloor: 2211 decls checked, bad=0
TOTAL: 1 modules, 2211 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### 3.3 Verbatim `#print axioms` on All 17 Headline Theorems

```text
'RhoFloor.MulAllNMCFloor.sharp_quad_prod_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MulAllNMCFloor.mc_ge_of_slackClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MulAllNMCFloor.slackClosed1_of_rankBounded_qtrap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MulAllNMCFloor.slackClosed_succ_of_homomorphism_drop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.MulAllNMCFloor.hankel_span_dim_le_D' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MulAllNMCFloor.polyMulF2_mc_ge_two_n_plus_one_of_ge_18' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.MulAllNMCFloor.polyMulZ2Asym_slackClosed1_of_ge_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MulAllNMCFloor.polyMulZ2Asym_4_slackClosed1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MulAllNMCFloor.polyMulZ2Asym_slackClosed1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MulAllNMCFloor.polyMulF2_mc_ge_two_n_plus_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MulAllNMCFloor.polyMulF2_b2Circuit_ge_two_n_plus_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.MulAllNMCFloor.polyMulZ2Asym_slackClosed2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MulAllNMCFloor.polyMulF2_mc_ge_two_n_plus_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MulAllNMCFloor.polyMulF2_b2Circuit_ge_two_n_plus_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.MulAllNMCFloor.polyMulF2_mc_unbounded_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MulAllNMCFloor.polyMulF2_b2Circuit_unbounded_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.MulAllNMCFloor.polyMulF2_7_mc_le_22' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. Honest Mathematical & Engineering Boundaries

1. **Unbounded Slack Growth Rate (`Ω(log* n)` vs. `(2 + c) n`):** Because the global Hankel low-rank span has exponential dimension `D(r) = 2^(r+1) + r - 2`, iterating `slackClosed1_of_rankBounded_qtrap` + `slackClosed_succ_of_homomorphism_drop` produces tower-type threshold `unboundedSlackN0 k`, proving unconditional super-`2n` unbounded slack `MC(Mul_n) - 2n → +∞` (`Ω(log* n)`), NOT yet linear `(2 + c) n` slack. Breaking past `log* n` to linear slack requires a per-gate local trap replacing the global span `hankelLowRankSpan`.
2. **2-Slack Threshold (`n ≥ 69` vs. `n ≥ 5`):** `polyMulF2_mc_ge_two_n_plus_two` proves `MC(Mul_n) ≥ 2n + 2` completely orbit-free for all `n ≥ 69` (`D(6) = 132 < 2n - 2`). Closing the finite intermediate window `7 ≤ n ≤ 68` at 2-slack (and promoting the `2,013`-certificate `Mul_7 ≥ 16` lower bound from Sketch 55) is deferred to dedicated follow-up lanes.
3. **Standalone Hygiene:** `RhoFloor/MulAllNMCFloor.lean` intentionally defines its own structurally identical `MCCircuit` / `B2Circuit` / `polyMulF2` and imports ONLY Mathlib, leaving `RhoFloor.lean`, `README.md`, `MAP.md`, and all pre-existing `RhoFloor/*.lean` modules 100% untouched.
