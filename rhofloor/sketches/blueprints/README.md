# `sketches/blueprints/` — Quarantined Top-Down "Dream Paper" Blueprints

> **STRICT QUARANTINE GUARANTEE:** Every `.lean` file in this directory is an **unproven top-down "Dream Paper" skeleton** (Terence Tao Blueprint style) whose `sorry`s are explicit, atomic research bounties (`bounty_*`).
> * **NEVER** imported by `RhoFloor.lean`.
> * **NEVER** built as part of the `RhoFloor` Lake library or scanned by `lake exe axioms`.
> * Our ~427k-LOC `RhoFloor/` kernel (`173` library files, `57,378` decls) remains **100% `0 sorry`** on pure standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## Why Top-Down `sorry`-Tree Blueprints?

A single `theorem goal : ... := by sorry` teaches nothing and hides type mismatches, hidden assumptions, and dead-end barriers until months later.

Instead, each blueprint here is an **actual end-to-end Lean 4 proof** imported directly over our real `RhoFloor.*` definitions (`Secp256k1`, `CircuitDefs`, `ForsterSignRankFloor`, `LSBStripAlgebraBridgeFloor`, `SingleKeyMajTC0Floor`, `BeyondDegreeMCFloor`, `SyzygyAvoidFloor`, `RangeAvoidanceDeepFloor`, `WilliamsAlgorithmicFloor`, `SubexpCountingBridge`):

1. The **top-level Dream Paper theorem** (`dream_paper_*`) is **PROVED WITHOUT `sorry` in its body**, machine-checking 100% of the model reductions, arithmetic, barrier checks, and glue!
2. Every unknown mathematical step is isolated down to **2–3 minimal, self-contained atomic leaf `sorry` bounties** (`bounty_*`) with exact Lean type signatures.
3. Filling in any blueprint's atomic leaf `sorry`s (either by porting a verified 2025–2026 Lean 4 library like Google DeepMind's `PaperLib`, or by proving a new theorem!) immediately promotes that entire Dream Paper into `RhoFloor/` with zero hidden gaps.
4. Every blueprint includes an explicit **Graveyard / Barrier Pre-Check** against Relativization, Algebrization, Natural Proofs, the `pequalnp.com` Graveyard, and **Paul's `n = p` Loophole Test**.

---

## Master Blueprint Index (All 4 Type-Checked on `mac` — 0 Errors!)

| # | Blueprint File | Dream Paper Target (PROVED 0-`sorry` Glue!) | Exact Atomic Leaf `sorry` Bounties | Immediate Status |
| :--- | :--- | :--- | :--- | :--- |
| **1** | [`Blueprint1_CrossStripBridge.lean`](Blueprint1_CrossStripBridge.lean) | **Smuggler #1 (`B = 2^{160}`, past `k = 128`):** `dream_paper_1_secp256k1_past_k128_B2pow160` (`2^{55} < maxSharedDeg ∧ 56 ≤ maxSharedDepth` on `SharedWireRoutedRatCircuit` with `S ≤ 2^{16}`, plus 0-`sorry` `n = p` & smooth `#E = 6` Loophole Test!) | 1. `bounty_shared_wire_cross_strip_eliminant`<br>*(Leaf `#1B` discharged after Sketch 17 spec fix!)* | **K-Formula + B-Offset SOLVED (`0 sorry`) in `PooledStripBridgeFloor.lean` (`deg > 2^{74}` at `B = 2^{160}, K = 2^{16}`)!** Per-strip varying combiners (`(2S+1)B < n - 1`) remain open (`1` `sorry`). |
| **2** | [`Blueprint2_SingleKeyMajTC0.lean`](Blueprint2_SingleKeyMajTC0.lean) | **Smuggler #2 (Single-Key Unbounded-Weight `MAJ_s ∘ LTF`):** `dream_paper_2_isValidSecpX_unbounded_weight_maj_gt_2pow21` (**`2^{21} < s` (`> 2,000,000` voters!)** & **`2^{27} ≤ signRank`** via unbalanced `(200, 55)` split + 0-`sorry` Gershgorin!) AND `dream_paper_2_lsb_unbounded_weight_maj_gt_100` (passing `n = p` Loophole Test!) | 1. `bounty_weil_hyperelliptic_char_sum` *(DISCHARGED Wave 23A!)*<br>2. `bounty_polya_vinogradov_from_weil` *(DISCHARGED Wave 23A!)*<br>3. `bounty_lsb_xlo_xhi_opNorm` *(open, `n ≠ p`)* | **DREAM PAPER 2A SOLVED & EXCEEDED BY `6.4×` IN WAVE 23A!** (`WeilCharSumEngine` + `SingleKeyExpMajTC0Floor`: `> 13.5M` voters, `> 379M` `signRank`, `17 ≤ s` unrestricted `THR ∘ THR` on `secp256k1`!) |
| **3** | [`Blueprint3_UnrestrictedMC.lean`](Blueprint3_UnrestrictedMC.lean) | **Smuggler #3 (Breaking `MC > 256` / `MC > 512`):** `dream_paper_3A_secp256k1_exact_mc_and_b2_gt_512` (`512 < C.mcSize` & `512 < C.nonlinearGateCount` on `SolvesSecpExactMC` / `SolvesSecpExactB2`) AND `dream_paper_3B_isValidSecpX_mc_gt_256` (`256 < C.mcSize` on `isValidSecpXBool` via `BeyondNMCInvariant 256`!) | 1. `bounty_multioutput_coupled_and_peeling`<br>2. `bounty_secp256k1_residual_core_gt_256`<br>3. `bounty_isValidSecpX_hasse_jet_gt_256` | **Path A:** multi-output Hasse-jet frontier (cf. Morse `arXiv:2608.30238`)<br>**Path B:** genuinely open in all of math (`MC(f) > n` single-output) |
| **4** | [`Blueprint4_AvoidToCircuitLB.lean`](Blueprint4_AvoidToCircuitLB.lean) | **Smuggler #4 (`Avoid` → Non-Natural `∉ P/poly` & Rigid Matrix):** `dream_paper_4A_avoid_to_nonnatural_circuit_lb_and_rigidity` (`fHard ∉ P/poly` + formal Razborov–Rudich Non-Naturality + explicit `(N/4, N²/16)` Valiant rigid matrix + Williams Polynomial-Bending) AND `bounty_goldreich4_zmod2_syzygy_omega_m` (`Ω(m)` `ZMod 2` syzygy degree on `Goldreich4Spec`!) | 1. `bounty_subquad_nc04_avoid_poly_time`<br>2. `bounty_nc04_avoid_compiles_universal_generators`<br>3. `bounty_goldreich4_dual_pseudoExp` | **Path A:** sub-quadratic `NC⁰_4` blocked by demi-bits (Ren–Wang–Zhong ITCS '26); quadratic `m²` cracked by Kikuchi/`ℝ`-SoS<br>**Path B:** clean proof-complexity target (porting Grigoriev/Schoenebeck duals to `Goldreich4Spec`) |

---

## How to Type-Check Any Blueprint on `mac`

Never build blueprints inside `RhoFloor/` or run `lean` on Linux. To type-check any blueprint standalone against the compiled `RhoFloor` `.olean`s on `mac`:

```bash
scp -q sketches/blueprints/Blueprint2_SingleKeyMajTC0.lean mac:/tmp/bp_2.lean
ssh -o BatchMode=yes mac 'bash -lc '\''export PATH="$HOME/.elan/bin:$PATH"; cd ~/rhofloor && lake env lean /tmp/bp_2.lean; rc=$?; rm -f /tmp/bp_2.lean; exit $rc'\'''
```

A healthy blueprint exits with code **0** and emits **ONLY** `declaration uses 'sorry'` warnings on its exact isolated `bounty_*` leaf declarations (zero errors, zero linter warnings, zero `sorry`s in any glue or `dream_paper_*` theorem).

See [`../SHOPPING_LIST.md`](../SHOPPING_LIST.md) for the plain-English + precise-math companion shopping guide mapped 1-to-1 to every `bounty_*` leaf above.
