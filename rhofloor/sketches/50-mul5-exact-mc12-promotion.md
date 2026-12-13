# Sketch 50: Unconditional Lean 4 Promotion of `12 ≤ MC(Mul₅) ≤ 13`, `MC(Mul₅,₆) ≥ 12`, and `MC(Mul₆) ≥ 13` (100% Zero-SAT, Kernel-Checked)

> **Wave 36D — Lean 4 Promotion Summary**
> **Status:** Complete, unconditional, **100% Zero-SAT** Lean 4.36.0 formalization across **27 new modules** (`56,545` lines total, `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 partial`, `0 opaque`, `0 unsafe`), kernel-verified strictly under the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
> **Upstream Blueprints:** [Sketch 33 (`33-cracking-mc-mul5-exact.md`)](33-cracking-mc-mul5-exact.md) (Theorem 33.1 Homomorphism Drop-by-1) and [Sketch 38 (`38-mul5-zerosat-certs-and-exact13.md`)](38-mul5-zerosat-certs-and-exact13.md) (Zero-SAT 4-tier algebraic certificate hierarchy & `results.json["lean_cert_pack"]`).

---

## 1. Headline Formalized Theorems

All seven headline theorems are proved unconditionally for unrestricted-depth Boolean circuits (`MCCircuit` over `{AND, XOR, 1}` and `B2Circuit` over all 16 binary gates `B₂`), with zero SAT oracles and zero compiler trust:

| Module | Theorem | Formal Statement | Bound |
| :--- | :--- | :--- | :--- |
| [`RhoFloor/Mul6OneSlackFloor.lean`](../RhoFloor/Mul6OneSlackFloor.lean) | `polyMulF2_56_mc_ge_12` | `∀ C : MCCircuit 11 10, (∀ x, C.eval x = polyMulF2Asym 5 6 x) → 12 ≤ C.mcSize` | **`MC(Mul₅,₆) ≥ 12`** (`> 11` inputs) |
| [`RhoFloor/Mul6OneSlackFloor.lean`](../RhoFloor/Mul6OneSlackFloor.lean) | `polyMulF2_56_b2_nonlinear_ge_12` | `∀ C : B2Circuit 11 10, (∀ x, C.eval x = polyMulF2Asym 5 6 x) → 12 ≤ C.nonlinearGateCount` | **`C_{B₂}^{nl}(Mul₅,₆) ≥ 12`** |
| [`RhoFloor/Mul6OneSlackFloor.lean`](../RhoFloor/Mul6OneSlackFloor.lean) | `polyMulF2_6_mc_ge_13` | `∀ C : MCCircuit 12 11, (∀ x, C.eval x = polyMulF2 6 x) → 13 ≤ C.mcSize` | **`MC(Mul₆) ≥ 13`** (`> 12` inputs) |
| [`RhoFloor/Mul6OneSlackFloor.lean`](../RhoFloor/Mul6OneSlackFloor.lean) | `polyMulF2_6_b2_nonlinear_ge_13` | `∀ C : B2Circuit 12 11, (∀ x, C.eval x = polyMulF2 6 x) → 13 ≤ C.nonlinearGateCount` | **`C_{B₂}^{nl}(Mul₆) ≥ 13`** |
| [`RhoFloor/Mul5ExactMC12Floor.lean`](../RhoFloor/Mul5ExactMC12Floor.lean) | `polyMulF2_5_mc_ge_12` | `∀ C : MCCircuit 10 9, (∀ x, C.eval x = polyMulF2 5 x) → 12 ≤ C.mcSize` | **`MC(Mul₅) ≥ 12`** *(world record!)* |
| [`RhoFloor/Mul5ExactMC12Floor.lean`](../RhoFloor/Mul5ExactMC12Floor.lean) | `polyMulF2_5_b2_nonlinear_ge_12` | `∀ C : B2Circuit 10 9, (∀ x, C.eval x = polyMulF2 5 x) → 12 ≤ C.nonlinearGateCount` | **`C_{B₂}^{nl}(Mul₅) ≥ 12`** *(world record!)* |
| [`RhoFloor/Mul5ExactMC12Floor.lean`](../RhoFloor/Mul5ExactMC12Floor.lean) | `polyMulF2_5_mc_le_13` | `∃ C : MCCircuit 10 9, C.mcSize ≤ 13 ∧ ∀ x, C.eval x = polyMulF2 5 x` | **`MC(Mul₅) ≤ 13`** *(symmetric Montgomery)* |

Together, `polyMulF2_5_mc_ge_12` and `polyMulF2_5_mc_le_13` unconditionally bracket the multiplicative complexity of 5-bit binary polynomial multiplication to the 1-gate interval:
$$\mathbf{12 \;\le\; \mathrm{MC}(\mathrm{Mul}_5 : \mathbb{F}_2^{10} \to \mathbb{F}_2^9) \;\le\; 13}.$$

---

## 2. Architecture of the Zero-SAT Lean 4 Formalization

None of the new modules imports the monolithic legacy files `Mul5EntanglementMCFloor.lean` or `SecpBeyond256MCFloor.lean`, nor modifies any pre-existing tracked file (`RhoFloor.lean`, `README.md`, `MAP.md`, etc.).

### 2.1 Core & Engine Layers (6 Modules)

1. **[`RhoFloor/Mul5ExactMC12Core.lean`](../RhoFloor/Mul5ExactMC12Core.lean)** (`3,622` lines):
   - Standalone ANF, alternating-matrix (`altMat`), rank-2 closure (`rk2Closure`), and 1-slack sealing (`IsOneSlackSealed`) infrastructure.
   - **Theorem 33.1 (`mc_ge_of_homomorphism_drop_by_one` & `b2_nonlinear_ge_of_homomorphism_drop_by_one`):** Proves unconditionally that if every first escape gate $g_1 = u \cdot v \notin A$ ($u, v \in \mathrm{rk2Closure}(A)$) admits an affine map $\varphi : \mathbb{F}_2^{d'} \to \mathbb{F}_2^d$ with $\varphi^*(u \cdot v) \in \mathrm{rk2Closure}(A_\varphi)$ and `IsOneSlackSealed A_φ`, then `r₁ + 3 ≤ C.mcSize` (and `r₁ + 3 ≤ C.nonlinearGateCount` over `B₂`).
   - Hyperplane parameterization (`hyperplaneParam`), affine shift invariance (`ambientSubspace_hyperplane_shift`), and linear-symmetry orbit transfer (`isOneSlackSealed_hyperplane_orbit`).
2. **[`RhoFloor/Mul6OneSlackFloor.lean`](../RhoFloor/Mul6OneSlackFloor.lean)** (`5,128` lines — **Mission 1**):
   - Direct asymmetric `MulAsymOneSlackCert na nb` engine using universal Case-1 annihilator $\Lambda = 108$ (`t²(1+t)²(1+t+t²)`) and 11 separating degree-4 4-tuples (`quadsL`).
   - Certifies `Mul_{5,6} ≥ 12` and `Mul_6 ≥ 13` (both `MCCircuit` and `B2Circuit`).
3. **[`RhoFloor/Mul5ZeroSATBase.lean`](../RhoFloor/Mul5ZeroSATBase.lean)** (`3,367` lines):
   - Bitmask-encoded quadratic spaces (`quadMapOfMasks`, `qCombMask`, `ambientSubspace_hyperplane_eq_quadMapOfMasks`) and general `Case1Cert` engine covering both `universal_lambda` and exact `Ch₁` 2-plane `rk4Entries` annihilators via $4\times 4$ and $6\times 6$ Pfaffian minors.
4. **[`RhoFloor/Mul5CleanTier1Engine.lean`](../RhoFloor/Mul5CleanTier1Engine.lean)** (`3,210` lines):
   - Compact `CleanTier1Cert` verifier for all `123` clean Tier-1 orbits (`dim Q* = 3`, `deg4_pure_F = true`, single universal `Q_trap`), using explicit `typeFWits`, `quadsL` degree-4 separation, and `deg3Wits*` annihilators.
5. **[`RhoFloor/Mul5GenFastBase.lean`](../RhoFloor/Mul5GenFastBase.lean)** (`2,330` lines) & **[`RhoFloor/Mul5GenZeroSATEngine.lean`](../RhoFloor/Mul5GenZeroSATEngine.lean)** (`5,983` lines):
   - Unified `GenZeroSATCert` verifier handling ALL `38` remaining orbits (`23` non-clean Tier-1 with `kA ∈ {3,4,5}`, `13` Tier-2 `profile_qtrap` orbits including exact affine-hyperplane `deg_3` / `deg_4` Type-F witnesses, and `2` Tier-3 `l1_refined_qtrap` orbits `m4_14`, `m4_1a`).
   - Kernel-reduction optimizations (zero axioms added; pure kernel `decide +kernel`): packed-`ℕ` triples/quads, balanced binary `SigTree` + `bloomMask` degree-4 lookup, Braun-tree `TPoolTree` lookup, bitwise `pivMask`/`freeMask` RREF certification (`checkRrefWitFast`), pre-checked `noneUs` list, and CBV `withTrapBase` / `forceNat` / `resolveTIdxs` unpacking.

### 2.2 Sharded Orbit Certificates (20 Shards, 161 Sealed Orbits) + Capstone

- **`Shard0`..`Shard7`** (`Mul5ExactMC12Shard0.lean`..`Shard7.lean`, `18,087` lines total): **123 CleanTier1 orbits** (`15, 14, 15, 15, 16, 16, 16, 16` orbits per shard; includes `self_m45` in `Shard2`, `self_m44` in `Shard6`, plus `121` hyperplane representatives).
- **`Shard8`..`Shard19`** (`Mul5ExactMC12Shard8.lean`..`Shard19.lean`, `11,805` lines total): **38 GenZeroSAT orbits**:
  - `Shard8` (`678` lines): `m5_d` (`kA = 5` Tier-1 monster orbit)
  - `Shard9` (`678` lines): `m5_1ad` (`kA = 5` Tier-1 monster orbit)
  - `Shard10` (`678` lines): `m5_1b6` (`kA = 5` Tier-1 monster orbit)
  - `Shard11` (`608` lines): `m4_1a` (Tier-3 `l1_refined_qtrap`), `m45_18`
  - `Shard12` (`854` lines): `m4_14` (Tier-3 `l1_refined_qtrap`), `m45_19`, `m4_2b`
  - `Shard13`..`Shard19` (`8,309` lines): remaining `30` non-clean Tier-1 (`kA ∈ {3, 4}`) and Tier-2 (`profile_qtrap`) orbits (`5, 4, 4, 4, 5, 4, 4` per shard).
- **[`RhoFloor/Mul5ExactMC12Floor.lean`](../RhoFloor/Mul5ExactMC12Floor.lean)** (`3,013` lines — **Mission 2 Capstone**):
  - Certifies `Mul₅` self `Case1Cert` (`Q* = span{q₀, q₈, q_S}` with universal $\Lambda = 108$) and the rational hyperplane `m5_21` (`a₀ + b₀ = 0`, CleanTier1) + `m5_1` (`a₀ = 0`, isomorphic to `self_m45`).
  - Formalizes involutive Boolean-matrix linear symmetries `matP`, `matR`, `matS` for `(5,5)`, `(4,5)`, and `(4,4)`, and kernel-verifies all three exhaustive orbit covers via `decide +kernel`:
    - **Case A (Affine factor `w ∈ {u, v, u+v}`):** `1,023 / 1,023` non-zero `Mul₅` hyperplanes covered by `110` non-rational reps + `m5_1` + `m5_21`.
    - **Case B (Q-Orb 1 & 2, weight-1 factor in `{q₀, q₈, q_S}`):** `1,024 / 1,024` linear masks covered via `embedA0` / `symS` + `self_m45` + `39` `Mul₄,₅` reps.
    - **Case C (Q-Orb 3, all 3 factors weight-2):** `1,024 / 1,024` linear masks covered via `embedK1` / `symS` + `self_m44` + `10` `Mul₄` reps.
  - Exhaustive 64-case dispatch over `(u₀, u₁, u₂, v₀, v₁, v₂) ∈ Bool⁶` closes `mul5_homomorphism_drop`, yielding `polyMulF2_5_mc_ge_12` and `polyMulF2_5_b2_nonlinear_ge_12`, paired with the explicit 13-AND symmetric Montgomery circuit (`polyMulF2_5_mc_le_13`).

---

## 3. Kernel Hygiene & Axiom Audit Verification

### 3.1 Whole-Stack `lake exe axioms` Audit (`importAll := true`, 27 Modules, `13,378` Declarations)

Command:
```bash
LEAN_NUM_THREADS=2 taskset -c 0-3 lake exe axioms \
  RhoFloor.Mul5ExactMC12Core RhoFloor.Mul6OneSlackFloor \
  RhoFloor.Mul5ZeroSATBase RhoFloor.Mul5CleanTier1Engine \
  RhoFloor.Mul5GenFastBase RhoFloor.Mul5GenZeroSATEngine \
  RhoFloor.Mul5ExactMC12Shard{0..19} RhoFloor.Mul5ExactMC12Floor
```

Verbatim output (`2.335s` wall time):
```text
RhoFloor.Mul5ExactMC12Core: 290 decls checked, bad=0
RhoFloor.Mul6OneSlackFloor: 641 decls checked, bad=0
RhoFloor.Mul5ZeroSATBase: 317 decls checked, bad=0
RhoFloor.Mul5CleanTier1Engine: 360 decls checked, bad=0
RhoFloor.Mul5GenFastBase: 642 decls checked, bad=0
RhoFloor.Mul5GenZeroSATEngine: 920 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard0: 446 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard1: 418 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard2: 434 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard3: 441 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard4: 467 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard5: 466 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard6: 466 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard7: 463 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard8: 595 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard9: 595 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard10: 595 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard11: 194 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard12: 282 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard13: 674 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard14: 578 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard15: 579 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard16: 579 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard17: 668 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard18: 415 decls checked, bad=0
RhoFloor.Mul5ExactMC12Shard19: 416 decls checked, bad=0
RhoFloor.Mul5ExactMC12Floor: 437 decls checked, bad=0
TOTAL: 27 modules, 13378 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### 3.2 `#print axioms` on All Seven Headline Theorems

```text
'RhoFloor.Mul6OneSlackFloor.polyMulF2_56_mc_ge_12' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Mul6OneSlackFloor.polyMulF2_56_b2_nonlinear_ge_12' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Mul6OneSlackFloor.polyMulF2_6_mc_ge_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Mul6OneSlackFloor.polyMulF2_6_b2_nonlinear_ge_13' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Mul5ExactMC12Floor.polyMulF2_5_mc_ge_12' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Mul5ExactMC12Floor.polyMulF2_5_b2_nonlinear_ge_12' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Mul5ExactMC12Floor.polyMulF2_5_mc_le_13' depends on axioms: [propext, Classical.choice, Quot.sound]
```
