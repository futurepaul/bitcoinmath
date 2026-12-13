# Wave 43-Mac — Unconditional World Record `11 ≤ MC(Mul_{4,5} : 𝔽₂⁹ → 𝔽₂⁸) ≤ 12` & Full-`B₂` Transfer `11 ≤ C_{B₂}^{nl}(Mul_{4,5})` in Pure-Kernel Lean 4

## 1. Headline Result — Completing the Unbroken `Mul_2..Mul_7` Lean 4 World-Record Ladder

Promoted the final missing link of the unbroken `Mul_2, Mul_3, Mul_4, Mul_{4,5}, Mul_5, Mul_{5,6}, Mul_6, Mul_7` multiplicative complexity world-record ladder into **pure-kernel Lean 4** (`0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`, `0 partial`, `0 opaque`, `0 implemented_by`, `0 extern`, `0 ofReduceBool`, `0 trustCompiler`, `0` warnings, strictly `[propext, Classical.choice, Quot.sound]`), built and audited end-to-end on `mac` (Apple M4 Pro, Lean `4.36.0` / Lake `5.0.0`) with **zero edits to any pre-existing file**:

$$\mathbf{11 \;\le\; \mathrm{MC}\bigl(\mathrm{Mul}_{4,5} : \mathbb{F}_2^9 \to \mathbb{F}_2^8\bigr) \;\le\; 12}, \qquad \mathbf{11 \;\le\; C_{B_2}^{\mathrm{nl}}(\mathrm{Mul}_{4,5}) \;\le\; 12}.$$

### Exported Theorems (`RhoFloor/Mul45ExactMC11Floor.lean`)

1. **`RhoFloor.Mul45ExactMC11Floor.polyMulF2Asym_4_5_mc_ge_11`**
   ```lean
   ∀ (C : RhoFloor.LayerSliceMCFloor.MCCircuit 9 8),
     (∀ (x : Fin 9 → Bool), C.eval x = RhoFloor.Mul5EntanglementMCFloor.polyMulF2Asym 4 5 x) →
     11 ≤ C.mcSize
   ```
2. **`RhoFloor.Mul45ExactMC11Floor.polyMulF2Asym_4_5_b2_nonlinear_ge_11`**
   ```lean
   ∀ (C : RhoFloor.FullBasisGateElimFloor.B2Circuit 9 8),
     (∀ (x : Fin 9 → Bool), C.eval x = RhoFloor.Mul5EntanglementMCFloor.polyMulF2Asym 4 5 x) →
     11 ≤ C.nonlinearGateCount
   ```
3. **`RhoFloor.Mul45ExactMC11Floor.polyMulF2Asym_4_5_mc_le_12`**
   ```lean
   ∃ C : RhoFloor.LayerSliceMCFloor.MCCircuit 9 8,
     C.mcSize ≤ 12 ∧ ∀ (x : Fin 9 → Bool), C.eval x = RhoFloor.Mul5EntanglementMCFloor.polyMulF2Asym 4 5 x
   ```

### Complete Unbroken `Mul_2..Mul_7` Pure-Kernel Lean 4 World-Record Ladder

| Rung | Map | Input / Output | Pure-Kernel Lean 4 Bound | Full-`B₂` Nonlinear Bound | Lean 4 Module & Theorems |
|---|---|---:|---:|---:|---|
| `Mul_2` | $\mathrm{Mul}_2$ | $\mathbb{F}_2^4 \to \mathbb{F}_2^3$ | **`MC = 3`** *(exact)* | — | `RhoFloor/WalshDivisibilityMCFloor.lean` (`polyMulF2_2_mc_ge_3`, `polyMulF2_2_mc_upper`) |
| `Mul_3` | $\mathrm{Mul}_3$ | $\mathbb{F}_2^6 \to \mathbb{F}_2^5$ | **`MC = 6`** *(exact)* | **`C_{B₂}^{nl} ≥ 6`** | `RhoFloor/WalshDivisibilityMCFloor.lean` (`polyMulF2_3_mc_ge_6`, `polyMulF2_3_b2_nonlinear_ge_6`, `polyMulF2_3_mc_upper`) |
| `Mul_4` | $\mathrm{Mul}_4$ | $\mathbb{F}_2^8 \to \mathbb{F}_2^7$ | **`MC = 9`** *(exact)* | **`C_{B₂}^{nl} ≥ 9`** | `RhoFloor/SecpBeyond256MCFloor.lean` (`polyMulF2_4_mc_ge_9`, `polyMulF2_4_b2_nonlinear_ge_9`, `polyMulF2_4_mc_exact`) |
| **`Mul_{4,5}`** | **$\mathrm{Mul}_{4,5}$** | **$\mathbb{F}_2^9 \to \mathbb{F}_2^8$** | **`11 ≤ MC ≤ 12`** *(Wave 43-Mac!)* | **`11 ≤ C_{B₂}^{nl} ≤ 12`** | **`RhoFloor/Mul45ExactMC11Floor.lean`** (`polyMulF2Asym_4_5_mc_ge_11`, `polyMulF2Asym_4_5_b2_nonlinear_ge_11`, `polyMulF2Asym_4_5_mc_le_12`) |
| `Mul_5` | $\mathrm{Mul}_5$ | $\mathbb{F}_2^{10} \to \mathbb{F}_2^9$ | **`12 ≤ MC ≤ 13`** | **`12 ≤ C_{B₂}^{nl} ≤ 13`** | `RhoFloor/Mul5ExactMC12Floor.lean` (`polyMulF2_5_mc_ge_12`, `polyMulF2_5_b2_nonlinear_ge_12`, `polyMulF2_5_mc_le_13`) |
| `Mul_{5,6}` | $\mathrm{Mul}_{5,6}$ | $\mathbb{F}_2^{11} \to \mathbb{F}_2^{10}$ | **`13 ≤ MC ≤ 16`** | **`13 ≤ C_{B₂}^{nl} ≤ 16`** | `RhoFloor/Mul56ExactMC13Floor.lean` (`polyMulF2Asym_5_6_mc_ge_13`, `polyMulF2Asym_5_6_b2_nonlinear_ge_13`, `polyMulF2Asym_5_6_mc_le_16`) |
| `Mul_6` | $\mathrm{Mul}_6$ | $\mathbb{F}_2^{12} \to \mathbb{F}_2^{11}$ | **`14 ≤ MC ≤ 17`** | **`14 ≤ C_{B₂}^{nl} ≤ 17`** | `RhoFloor/Mul6ExactMC14Floor.lean` (`polyMulF2_6_mc_ge_14`, `polyMulF2_6_b2_nonlinear_ge_14`, `polyMulF2_6_mc_le_17`) |
| `Mul_7` | $\mathrm{Mul}_7$ | $\mathbb{F}_2^{14} \to \mathbb{F}_2^{13}$ | **`16 ≤ MC ≤ 22`** | **`16 ≤ C_{B₂}^{nl} ≤ 22`** | `RhoFloor/Mul7ExactMC16Floor.lean` (`polyMulF2_7_mc_ge_16`, `polyMulF2_7_b2_nonlinear_ge_16`, `polyMulF2_7_mc_le_22`) |

---

## 2. Proof Architecture, Cross-Mixed Symplectic Lagrangians, & 100× SWAR + `BankTree` Kernel Engine

Built strictly read-only on `RhoFloor.Mul6ExactMC14Core`, `RhoFloor.Mul56ExactMC13Core`, and `RhoFloor.Mul56ExactMC13Shard0..7` (`16` brand-new Lean 4 files, `24,244` lines, `55,722,451` bytes):

- **`RhoFloor/Mul45ExactMC11Core.lean` (`9,197` LOC, `574,370` bytes):**
  - **Section 1 — `Mul_{4,5}` Geometry, Q-Orb 1&2, Symplectic Lagrangians `Lag 12..14`, & `12`-AND Circuit:**
    - Proves `checkPascalValid_4_4`, `checkPascalValid_3_5`, the rank-2 basis `{mul45Q0, mul45QInf, mul45Q1}`, full $S_3 = \langle P_{45}, R_{45} \rangle$ pullback action, and Q-Orb 1&2 affine embeddings `embedMul45B0` ($\mathrm{Mul}_{4,5} \to \mathrm{Mul}_4$) and `embedMul45A0` ($\mathrm{Mul}_{4,5} \to \mathrm{Mul}_{3,5}$) with exact linear projections `projMul45B0` / `projMul45A0`.
    - Formalizes the Wave 33A breakthrough **Cross-Mixed Symplectic Lagrangian 2-planes `Lag 12..14` of $\mathrm{Sp}_4(\mathbb{F}_2)$** (`embedMul45Lag : Fin 3 → Bool → Bool → (Fin 7 → Bool) → (Fin 9 → Bool)`):
      - `lid = 0` (`Lag 12`: `a_3 = b_0 + c_1, b_4 = a_0 + c_2`, constraints `0x18, 0x101`),
      - `lid = 1` (`Lag 13`: `a_3 = b_0 + c_1, a_0 = b_0 + b_4 + c_2`, constraints `0x18, 0x111`),
      - `lid = 2` (`Lag 14`: `a_0 = b_4 + c_2, a_3 = b_0 + b_4 + c_1 + c_2`, constraints `0x19, 0x101`),
      proving `pullbackLin_embedMul45Lag_q0inf` (canceling $a_0 b_0 + a_3 b_4$ completely into an affine residue while preserving `r_1(L) = 7` on `d = 7`) and bit-exact alternating-matrix pullbacks `altMat_polyMulF2Asym_lag` / `altMat_polyMulF2Asym_lag_hypEmbed`.
    - Constructs the explicit `12`-AND bilinear circuit (`mul45GateU`, `mul45GateV`, `mul45OutGates`) proving `polyMulF2Asym_4_5_mc_le_12` via `decide +kernel`.
  - **Section 2 & 3 — Unified 4-Tier Pure-Kernel `GenProfileCert` Engine + `BankTree` + Branchless 128-Bit SWAR:**
    - Supports arbitrary $\dim(Q^*) \in \{2, 3, 4, 5\}$, Case-1 `.univ` and `.ch1` exact 2-plane Pfaffian witnesses, Tier-2 per-profile traps (`GenCubicT2`, `GenPlaneProf` with homogeneous v3 `hkPlaneDeg3` kills and `deg_4 = 0` Type-L branches), Tier-3 `l₁`-refined `.fixedL1` (`5,374` entries), Tier-4 pure-ANF `.splitL2 (.anf)` (`532` entries on `Mul_{3,5}` `0xa, 0xb, 0xd`), and Tier-4 exact 64-bit truth-table `.splitL2 (.tt6)` (`12` entries on `d = 6` `Lag 12..14` slices).
    - **Balanced `BankTree` Dual Matrix Banking:** deduplicates verified dual alternating matrices `(M, sig)` once per certificate (`14,770` unique banked matrices across all `84` `GenProfileCert` certs serving `637,243` witness lookups — **`43.1×` aggregate deduplication**, min `54`, max `467` in `cert_lag14_h3_4d_gen_bank`), giving $O(\log N)$ kernel lookup.
    - **Branchless 128-Bit SWAR Kernel Primitives (`d ≤ 8`):** formally proved equivalent to the naive loop definitions (`altInnerFast_eq_altInner`, `checkMatMulVecZeroFast_sound`, `isPackedAltMatFast_sound`, `natToAltMat_d2QuadMulLinSWAR`, `natToAltMat_wedgePackedSWAR`), delivering a **`~100×` kernel speedup** (`0.11 ms/iter` vs `10.7 ms/iter` benchmarked on `mac`).
    - Exports `oneSlackSealed_of_genProfileCert`, `oneSlackSealed_mul_hypEmbed_of_genProfileCert`, `oneSlackSealed_lag_hypEmbed_of_genProfileCert`, and zero-WHNF factored assembly `checkGenProfileCert_of_parts` (`checkGenCubicItem`, `checkGenPlaneItem`, `checkGenCubicItem_tier3`).
- **`RhoFloor/Mul45ExactMC11Shard0.lean` .. `RhoFloor/Mul45ExactMC11Shard13.lean` (`14` balanced shards, `142` new Zero-SAT certificates + `19` reused read-only = `161` total):**
  - **`Shard0..1` (`58` new Tier-1 certs + `19` reused read-only from `Mul56ExactMC13Shard0..7`):**
    - `3` new self-certs (`cert_self_4_4_none`, `cert_self_3_5_none`, `cert_self_lag12_none`) in `Shard0`, plus `cert_self_4_5_none` reused read-only from `Mul56ExactMC13Shard0`.
    - `52` new `Mul_{4,5}` Tier-1 hyperplane orbits (`26` in `Shard0`, `26` in `Shard1`) + `19` reused from `Mul56ExactMC13Shard0..7` = `71` Tier-1 `Mul_{4,5}` orbits.
    - `3` `Mul_4` Tier-1 hyperplane orbits in `Shard0`.
  - **`Shard2..6` (`32` new `Mul_{4,5}` Tier-2 `GenProfileCert` orbits — `9, 9, 8, 3, 3`):** completes all **`103 / 103`** `Mul_{4,5}` hyperplane orbits (`511 / 511` non-zero hyperplanes of $\mathbb{F}_2^9$).
  - **`Shard7..9` (`23` new Q-Orb 1&2 `GenProfileCert` orbits):** `10` `Mul_4` Tier-2 + `2` `Mul_{3,5}` Tier-2 in `Shard7`, `8` `Mul_4` Tier-3 in `Shard8`, and `3` `Mul_{3,5}` Tier-4 ANF (`0xa, 0xb, 0xd`) in `Shard9` — giving `21` `Mul_4` + `5` `Mul_{3,5}` hyperplane orbits (+ both self-certs), achieving `bad_q0 = 0 / 512`.
  - **`Shard10..13` (`29` new Q-Orb 3 `Lag 12..14` codim-3 `GenProfileCert` slices — `7, 7, 7, 8`):** `24` `Lag 12` slices (`Shard10..13`) + `3` `Lag 13` slices (`0x25, 0x2f, 0x66`) + `2` `Lag 14` slices (`0x4a, 0x4d`) in `Shard13` (+ `Lag 12` self-cert = `30` Lagrangian subspaces total), covering `480 / 512` single-factor vectors (`32` bad) and **`0 / 262,144` 3-factor survivors** across all distinct Weight-2 pairs!
- **`RhoFloor/Mul45ExactMC11Floor.lean` (`884` LOC, `49,772` bytes):**
  - Discharges `mul45_all_planes_covered` (`orbitMask 4 5 allM45Reps_45 = (1 <<< 512) - 2`), `mul45_q12_covered` (`bad_q0 = 0 / 512`), `ok0infMask_sound`, and `mul45_q3_covered` (`0 / 262,144` Q-Orb 3 survivors) via pure-kernel `decide +kernel`.
  - Proves `mul45_finrank` (`9 + 1 + 8 = 18`), `mul45_rk2Closure_decomp`, exhaustive 64-case `mul45_hDrop`, and applies Theorem 33.1 (`mc_ge_of_homomorphism_drop_by_one` and `b2_nonlinear_ge_of_homomorphism_drop_by_one`) to export all three headline theorems.

---

## 3. Verbatim `mac` Build Timings (Apple M4 Pro, Lean 4.36.0 / Lake 5.0.0)

Every single one of the `16` new modules compiled cleanly on `mac` with **`0` errors and `0` warnings** (`31s` Core + `14` certificate shards + `12s` capstone Floor; `Shard1` remained cached from its `241s` build since it depends only on `Mul6ExactMC14Core`):

```text
✔ [7313/7314] Built RhoFloor.Mul45ExactMC11Core (31s)
Build completed successfully (7314 jobs).
real 34.18
user 85.77
sys 4.09

✔ Built RhoFloor.Mul45ExactMC11Shard1 (241s)   # cached, depends only on Mul6ExactMC14Core
✔ [7315/7318] Built RhoFloor.Mul45ExactMC11Shard4 (170s)
✔ [7315/7326] Built RhoFloor.Mul45ExactMC11Shard0 (172s)
✔ [7325/7326] Built RhoFloor.Mul45ExactMC11Shard6 (841s)

=== Parallel Batch A (5-way: Shards 3, 5, 9, 10, 11) ===
✔ [7315/7324] Built RhoFloor.Mul45ExactMC11Shard3 (295s)
✔ [7317/7324] Built RhoFloor.Mul45ExactMC11Shard9 (754s)
✔ [7319/7324] Built RhoFloor.Mul45ExactMC11Shard5 (821s)
✔ [7321/7324] Built RhoFloor.Mul45ExactMC11Shard10 (1235s)
✔ [7323/7324] Built RhoFloor.Mul45ExactMC11Shard11 (1258s)
Build completed successfully (7324 jobs).
real 1261.61
user 4102.25
sys 626.69

=== Parallel Batch B (5-way: Shards 2, 7, 8, 12, 13) ===
✔ [7315/7324] Built RhoFloor.Mul45ExactMC11Shard8 (369s)
✔ [7317/7324] Built RhoFloor.Mul45ExactMC11Shard2 (381s)
✔ [7319/7324] Built RhoFloor.Mul45ExactMC11Shard7 (512s)
✔ [7321/7324] Built RhoFloor.Mul45ExactMC11Shard12 (1273s)
✔ [7323/7324] Built RhoFloor.Mul45ExactMC11Shard13 (1476s)
Build completed successfully (7324 jobs).
real 1480.44
user 3778.81
sys 605.96

=== Capstone Module ===
✔ [7359/7360] Built RhoFloor.Mul45ExactMC11Floor (12s)
Build completed successfully (7360 jobs).
real 15.21
user 15.51
sys 3.10
```

---

## 4. Verbatim Soundness Audit (`lake exe axioms`, `#check`/`#print axioms`, & Banned-Token Scan)

### 4.1 `lake exe axioms` (All 16 `Mul45ExactMC11*` Modules on `mac`, `real 6.77s`)

```text
RhoFloor.Mul45ExactMC11Core: 1515 decls checked, bad=0
RhoFloor.Mul45ExactMC11Shard0: 140 decls checked, bad=0
RhoFloor.Mul45ExactMC11Shard1: 109 decls checked, bad=0
RhoFloor.Mul45ExactMC11Shard2: 660 decls checked, bad=0
RhoFloor.Mul45ExactMC11Shard3: 615 decls checked, bad=0
RhoFloor.Mul45ExactMC11Shard4: 501 decls checked, bad=0
RhoFloor.Mul45ExactMC11Shard5: 1373 decls checked, bad=0
RhoFloor.Mul45ExactMC11Shard6: 1739 decls checked, bad=0
RhoFloor.Mul45ExactMC11Shard7: 1085 decls checked, bad=0
RhoFloor.Mul45ExactMC11Shard8: 1095 decls checked, bad=0
RhoFloor.Mul45ExactMC11Shard9: 1715 decls checked, bad=0
RhoFloor.Mul45ExactMC11Shard10: 1349 decls checked, bad=0
RhoFloor.Mul45ExactMC11Shard11: 1505 decls checked, bad=0
RhoFloor.Mul45ExactMC11Shard12: 1259 decls checked, bad=0
RhoFloor.Mul45ExactMC11Shard13: 1668 decls checked, bad=0
RhoFloor.Mul45ExactMC11Floor: 81 decls checked, bad=0
TOTAL: 16 modules, 16409 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### 4.2 Explicit `#check` & `#print axioms` on `mac`

```text
RhoFloor.Mul45ExactMC11Floor.polyMulF2Asym_4_5_mc_ge_11 : ∀ (C : RhoFloor.LayerSliceMCFloor.MCCircuit 9 8),
  (∀ (x : Fin 9 → Bool), C.eval x = RhoFloor.Mul5EntanglementMCFloor.polyMulF2Asym 4 5 x) → 11 ≤ C.mcSize
'RhoFloor.Mul45ExactMC11Floor.polyMulF2Asym_4_5_mc_ge_11' depends on axioms: [propext, Classical.choice, Quot.sound]
RhoFloor.Mul45ExactMC11Floor.polyMulF2Asym_4_5_b2_nonlinear_ge_11 : ∀
  (C : RhoFloor.FullBasisGateElimFloor.B2Circuit 9 8),
  (∀ (x : Fin 9 → Bool), C.eval x = RhoFloor.Mul5EntanglementMCFloor.polyMulF2Asym 4 5 x) → 11 ≤ C.nonlinearGateCount
'RhoFloor.Mul45ExactMC11Floor.polyMulF2Asym_4_5_b2_nonlinear_ge_11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
RhoFloor.Mul45ExactMC11Floor.polyMulF2Asym_4_5_mc_le_12 : ∃ C,
  C.mcSize ≤ 12 ∧ ∀ (x : Fin 9 → Bool), C.eval x = RhoFloor.Mul5EntanglementMCFloor.polyMulF2Asym 4 5 x
'RhoFloor.Mul45ExactMC11Floor.polyMulF2Asym_4_5_mc_le_12' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.3 Banned-Token Grep

```text
grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|partial|opaque|implemented_by|extern|ofReduceBool|trustCompiler)\b' RhoFloor/Mul45ExactMC11*.lean
=> banned_token_grep_hits=0
```

---

## 5. Verbatim SHA-256 Parity Log (Linux Worktree vs. `mac` `/Users/futurepaul/rhofloor`, `16 / 16` Exact Match)

```text
SHA-256 PARITY: 16/16 EXACT MATCH!
4de1d9e8eda50172a3f82a69820f7861ab177979564917976e897366470652d3  RhoFloor/Mul45ExactMC11Core.lean
461acf1fa7470e400cff485d4a391e8a6ba9adcd539df235ced4079c3877e365  RhoFloor/Mul45ExactMC11Floor.lean
0a92107e99bc182c83bf48bc3eaa8dcb3128d59fef7ccb9c4d031962dc857de4  RhoFloor/Mul45ExactMC11Shard0.lean
515f30d54215125c33e0417f144bbe20aa41f2a427d0baefacd488b14f2318d2  RhoFloor/Mul45ExactMC11Shard1.lean
28f70964b55d0b6497be97794574f865650385356bf69131fad76bbee25aa802  RhoFloor/Mul45ExactMC11Shard2.lean
98301f026d727ea2b2d9265cb2b9289e9f4618c4c97ca9483f3b51a8a0a9f57c  RhoFloor/Mul45ExactMC11Shard3.lean
0b1af4a519df07f9382bf8ea746e19b87cbf80745a0258322c34a82ebb5146e6  RhoFloor/Mul45ExactMC11Shard4.lean
b4e646a25d517a5e578bee6f347c471661fa5481ee7cd220645d6cc7d253911d  RhoFloor/Mul45ExactMC11Shard5.lean
5363d428805de486d5c44b93bd9c59cd0a6d6dacf527320c1d48bc0484a7b67a  RhoFloor/Mul45ExactMC11Shard6.lean
d44892fc748106506247698145575e4a7f8f3cbd3c241566a63fd83976e29494  RhoFloor/Mul45ExactMC11Shard7.lean
1847a95c9f702638e6b9b75c03fabe4bfbd9bcec8aa79b368959c49aa393be3a  RhoFloor/Mul45ExactMC11Shard8.lean
a4ba5564059474ff298bdb29ebe40b6577a0e267d11711397426e29b5848f8d2  RhoFloor/Mul45ExactMC11Shard9.lean
99453d7629caa10d6179beafc22cbc543e2bc97596a9fb65a7de53fde6243410  RhoFloor/Mul45ExactMC11Shard10.lean
ab6917b8ccc6af96822fd744ac503d74d19b9a597c5ddae1c36758413ca55663  RhoFloor/Mul45ExactMC11Shard11.lean
0f836b6b8ed83aa3be5865644868a6bf40bf9561cea7eee16a471e13f4febd6b  RhoFloor/Mul45ExactMC11Shard12.lean
e1a5c714b80fc0bd89c69a84a72c690422f8c9fb98630b476ee60c6c3046fe82  RhoFloor/Mul45ExactMC11Shard13.lean
```
