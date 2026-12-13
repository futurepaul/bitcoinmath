# Wave 42-Mac — Unconditional World Record `16 ≤ MC(Mul_7 : 𝔽₂¹⁴ → 𝔽₂¹³) ≤ 22` & `16 ≤ C_{B₂}^{nl}(Mul_7)` in Pure-Kernel Lean 4

## 1. Headline Result

Promoted the fourth consecutive unbeaten multiplicative complexity world record into **pure-kernel Lean 4** (`0 sorry`, `0 native_decide`, `0 ofReduceBool`, `0 trustCompiler`, `0` warnings, strictly `[propext, Classical.choice, Quot.sound]`), built and audited end-to-end on `mac` (Apple M4 Pro, Lean `4.36.0` / Lake `5.0.0`) with **zero edits to any pre-existing file**:

$$\mathbf{16 \;\le\; \mathrm{MC}\bigl(\mathrm{Mul}_7 : \mathbb{F}_2^{14} \to \mathbb{F}_2^{13}\bigr) \;\le\; 22}, \qquad \mathbf{16 \;\le\; C_{B_2}^{\mathrm{nl}}(\mathrm{Mul}_7) \;\le\; 22}.$$

### Exported Theorems (`RhoFloor/Mul7ExactMC16Floor.lean`)

1. **`RhoFloor.Mul7ExactMC16Floor.polyMulF2_7_mc_ge_16`**
   ```lean
   ∀ (C : RhoFloor.LayerSliceMCFloor.MCCircuit 14 13),
     (∀ (x : Fin 14 → Bool), C.eval x = RhoFloor.WalshDivisibilityMCFloor.polyMulF2 7 x) →
     16 ≤ C.mcSize
   ```
2. **`RhoFloor.Mul7ExactMC16Floor.polyMulF2_7_b2_nonlinear_ge_16`**
   ```lean
   ∀ (C : RhoFloor.FullBasisGateElimFloor.B2Circuit 14 13),
     (∀ (x : Fin 14 → Bool), C.eval x = RhoFloor.WalshDivisibilityMCFloor.polyMulF2 7 x) →
     16 ≤ C.nonlinearGateCount
   ```
3. **`RhoFloor.Mul7ExactMC16Floor.polyMulF2_7_mc_le_22`**
   ```lean
   ∃ C : RhoFloor.LayerSliceMCFloor.MCCircuit 14 13,
     C.mcSize ≤ 22 ∧ ∀ (x : Fin 14 → Bool), C.eval x = RhoFloor.WalshDivisibilityMCFloor.polyMulF2 7 x
   ```

---

## 2. Proof Architecture & Reuse

Built strictly read-only on `RhoFloor.Mul6ExactMC14Core` and `RhoFloor.Mul6ExactMC14Shard0..15` (`50` new Lean files, `68,920` lines, `18,618,585` bytes):

- **`RhoFloor/Mul7ExactMC16Core.lean` (`4,452` LOC):**
  - Extends `Mul6ExactMC14Core`'s bit-parallel pure-kernel Tier-1 checker from `d ≤ 12, r₁ ≤ 12` to `d ≤ 16, r₁ ≤ 16` (`checkTier1Cert16`, universal-`λ` Case 1 only — covering `100.0%` of `Mul_7` and `Mul_{6,7}` certificates, zero `Ch_1` orbits), reusing all Section 1–3.2 algebraic and bit-parallel bridge theorems from `Mul6ExactMC14Core`.
  - Proves `Mul_7` & `Mul_{6,7}` Pascal validity (`checkPascalValid_7_7`, `checkPascalValid_6_7`), the rank-2 basis `{mul7Q0, mul7QInf, mul7Q1}`, full `S_3` pullback action (`mulSymP`, `mulSymR`), and affine Q-Orb embeddings (`embedMul7A0`, `embedMul7B0`, `embedMul7K1`, `embedMul7K2`) with bit-exact pullback projections (`projMul7A0`, `projMul7B0`, `projMul7K1`, `projMul7K2`).
  - Constructs the explicit `22`-AND CRT bilinear circuit `polyMulF2_7_circuit : MCCircuit 14 13` matching exact bilinear rank $R_{\mathbb{F}_2}(\mathrm{Mul}_7) = 22$, proving `polyMulF2_7_mc_le_22` via `decide +kernel`.
- **`RhoFloor/Mul7ExactMC16Shard0.lean` .. `RhoFloor/Mul7ExactMC16Shard47.lean` (`48` LPT-balanced shards, `1,937` new Tier-1 Zero-SAT certificates):**
  - `2` new self 1-slack certificates (`cert_self_7_7_none`, `cert_self_6_7_none`) in `Shard0`.
  - ALL `1,483 / 1,483` `Mul_7` hyperplane orbits (`d = 13, r₁ ∈ {12, 13}`, `100.0%` universal-`λ` with `λ ∈ {108 (1,449), 216 (21), 700 (7), 980 (6)}`), covering all `16,383 / 16,383` non-zero `Mul_7` hyperplanes.
  - ALL `452 / 452` minimal `Mul_{6,7}` Q-Orb 1&2 hyperplane orbits (`d = 12, r₁ ∈ {11, 12}`, `100.0%` universal-`λ`), achieving `bad_q0 = 0 / 16,384` (`0 / 268,435,456` survivors).
  - Every single certificate is verified by `checkTier1Cert16 c = true ∧ checkRestrictedMulMatch ... = true` via pure kernel `decide +kernel`.
- **Zero-Cost Read-Only Q-Orb 3 Reuse (`Mul6ExactMC14Shard0..15`):**
  - Reuses `cert_self_6_6_none_sealed` and all `381` `Mul_6` hyperplane orbit representatives (`m6Reps_0..15`, covering all `4,095 / 4,095` `Mul_6` hyperplanes via `orbitMask 6 6 allM6Reps = (1 <<< 4096) - 2`), immediately discharging every Q-Orb 3 case (`mul7Q0 + mul7QInf + linForm l + c`) for all `l < 2^14` through `embedMul7K1 false false`.
- **`RhoFloor/Mul7ExactMC16Floor.lean` (`753` LOC):**
  - Discharges `mul7_all_planes_covered` (`orbitMask 7 7 allM7Reps = (1 <<< 16384) - 2`), `mul7_q12_covered` (`bad_q0 = 0 / 16,384`), and `mul6_all_planes_covered` (`orbitMask 6 6 allM6Reps = (1 <<< 4096) - 2`) via `decide +kernel`.
  - Proves `mul7_finrank` (`14 + 1 + 13 = 28`), `mul7_rk2Closure_decomp`, exhaustive 64-case `mul7_hDrop`, and applies Theorem 33.1 (`mc_ge_of_homomorphism_drop_by_one` and `b2_nonlinear_ge_of_homomorphism_drop_by_one`) to export `polyMulF2_7_mc_ge_16`, `polyMulF2_7_b2_nonlinear_ge_16`, and `polyMulF2_7_mc_le_22`.

---

## 3. Verbatim `mac` Build Timings (Apple M4 Pro, Lean 4.36.0 / Lake 5.0.0)

Total end-to-end wall time across all `50` modules (`0` errors, `0` warnings): **`1,350s` (`22m 30s`)** (`16s` Core + `151s` Shard0 + `1,133s` Shards 1..47 in six 8-way batches + `50s` Floor).

```text
✔ [7311/7312] Built RhoFloor.Mul7ExactMC16Core (16s)
Build completed successfully (7312 jobs).
~/.elan/bin/lake build RhoFloor.Mul7ExactMC16Core  34.44s user 3.58s system 205% cpu 18.508 total

✔ [7313/7314] Built RhoFloor.Mul7ExactMC16Shard0 (151s)
Build completed successfully (7314 jobs).
~/.elan/bin/lake build RhoFloor.Mul7ExactMC16Shard0  157.31s user 5.80s system 105% cpu 2:34.00 total

=== [05:06:55] Building Shards 1..8 ===
✔ [7313/7328] Built RhoFloor.Mul7ExactMC16Shard7 (183s)
✔ [7315/7328] Built RhoFloor.Mul7ExactMC16Shard8 (183s)
✔ [7317/7328] Built RhoFloor.Mul7ExactMC16Shard3 (192s)
✔ [7319/7328] Built RhoFloor.Mul7ExactMC16Shard5 (192s)
✔ [7321/7328] Built RhoFloor.Mul7ExactMC16Shard1 (192s)
✔ [7323/7328] Built RhoFloor.Mul7ExactMC16Shard4 (192s)
✔ [7325/7328] Built RhoFloor.Mul7ExactMC16Shard2 (192s)
✔ [7327/7328] Built RhoFloor.Mul7ExactMC16Shard6 (192s)
Build completed successfully (7328 jobs).
=== [05:10:10] Shards 1..8 DONE in 195s ===
=== [05:10:10] Building Shards 9..16 ===
✔ [7313/7328] Built RhoFloor.Mul7ExactMC16Shard9 (184s)
✔ [7315/7328] Built RhoFloor.Mul7ExactMC16Shard10 (184s)
✔ [7317/7328] Built RhoFloor.Mul7ExactMC16Shard11 (184s)
✔ [7319/7328] Built RhoFloor.Mul7ExactMC16Shard15 (184s)
✔ [7321/7328] Built RhoFloor.Mul7ExactMC16Shard16 (184s)
✔ [7323/7328] Built RhoFloor.Mul7ExactMC16Shard12 (188s)
✔ [7325/7328] Built RhoFloor.Mul7ExactMC16Shard13 (188s)
✔ [7327/7328] Built RhoFloor.Mul7ExactMC16Shard14 (192s)
Build completed successfully (7328 jobs).
=== [05:13:26] Shards 9..16 DONE in 196s ===
=== [05:13:26] Building Shards 17..24 ===
✔ [7313/7328] Built RhoFloor.Mul7ExactMC16Shard20 (182s)
✔ [7315/7328] Built RhoFloor.Mul7ExactMC16Shard24 (182s)
✔ [7317/7328] Built RhoFloor.Mul7ExactMC16Shard23 (182s)
✔ [7319/7328] Built RhoFloor.Mul7ExactMC16Shard18 (183s)
✔ [7321/7328] Built RhoFloor.Mul7ExactMC16Shard19 (183s)
✔ [7323/7328] Built RhoFloor.Mul7ExactMC16Shard21 (183s)
✔ [7325/7328] Built RhoFloor.Mul7ExactMC16Shard22 (183s)
✔ [7327/7328] Built RhoFloor.Mul7ExactMC16Shard17 (183s)
Build completed successfully (7328 jobs).
=== [05:16:32] Shards 17..24 DONE in 186s ===
=== [05:16:32] Building Shards 25..32 ===
✔ [7313/7328] Built RhoFloor.Mul7ExactMC16Shard28 (181s)
✔ [7315/7328] Built RhoFloor.Mul7ExactMC16Shard30 (182s)
✔ [7317/7328] Built RhoFloor.Mul7ExactMC16Shard26 (183s)
✔ [7319/7328] Built RhoFloor.Mul7ExactMC16Shard27 (183s)
✔ [7321/7328] Built RhoFloor.Mul7ExactMC16Shard31 (183s)
✔ [7323/7328] Built RhoFloor.Mul7ExactMC16Shard25 (183s)
✔ [7325/7328] Built RhoFloor.Mul7ExactMC16Shard29 (183s)
✔ [7327/7328] Built RhoFloor.Mul7ExactMC16Shard32 (186s)
Build completed successfully (7328 jobs).
=== [05:19:41] Shards 25..32 DONE in 189s ===
=== [05:19:41] Building Shards 33..40 ===
✔ [7313/7328] Built RhoFloor.Mul7ExactMC16Shard38 (183s)
✔ [7315/7328] Built RhoFloor.Mul7ExactMC16Shard39 (183s)
✔ [7317/7328] Built RhoFloor.Mul7ExactMC16Shard40 (184s)
✔ [7319/7328] Built RhoFloor.Mul7ExactMC16Shard34 (186s)
✔ [7321/7328] Built RhoFloor.Mul7ExactMC16Shard37 (187s)
✔ [7323/7328] Built RhoFloor.Mul7ExactMC16Shard36 (187s)
✔ [7325/7328] Built RhoFloor.Mul7ExactMC16Shard35 (187s)
✔ [7327/7328] Built RhoFloor.Mul7ExactMC16Shard33 (187s)
Build completed successfully (7328 jobs).
=== [05:22:51] Shards 33..40 DONE in 190s ===
=== [05:22:51] Building Shards 41..47 ===
✔ [7313/7326] Built RhoFloor.Mul7ExactMC16Shard46 (173s)
✔ [7315/7326] Built RhoFloor.Mul7ExactMC16Shard45 (173s)
✔ [7317/7326] Built RhoFloor.Mul7ExactMC16Shard47 (173s)
✔ [7319/7326] Built RhoFloor.Mul7ExactMC16Shard42 (174s)
✔ [7321/7326] Built RhoFloor.Mul7ExactMC16Shard44 (174s)
✔ [7323/7326] Built RhoFloor.Mul7ExactMC16Shard43 (174s)
✔ [7325/7326] Built RhoFloor.Mul7ExactMC16Shard41 (174s)
Build completed successfully (7326 jobs).
=== [05:25:48] Shards 41..47 DONE in 177s ===
=== ALL SHARDS 1..47 BUILT IN 1133s ===

✔ [7441/7442] Built RhoFloor.Mul7ExactMC16Floor (50s)
Build completed successfully (7442 jobs).
~/.elan/bin/lake build RhoFloor.Mul7ExactMC16Floor  52.65s user 3.70s system 106% cpu 52.955 total
```

---

## 4. Verbatim Soundness Audit (`lake exe axioms`, `#print axioms`, & Banned-Token Scan)

### 4.1 `lake exe axioms` (All 50 `Mul7ExactMC16*` Modules on `mac`)

```text
RhoFloor.Mul7ExactMC16Core: 437 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard0: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard1: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard2: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard3: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard4: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard5: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard6: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard7: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard8: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard9: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard10: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard11: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard12: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard13: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard14: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard15: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard16: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard17: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard18: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard19: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard20: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard21: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard22: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard23: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard24: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard25: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard26: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard27: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard28: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard29: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard30: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard31: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard32: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard33: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard34: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard35: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard36: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard37: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard38: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard39: 170 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard40: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard41: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard42: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard43: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard44: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard45: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard46: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Shard47: 174 decls checked, bad=0
RhoFloor.Mul7ExactMC16Floor: 64 decls checked, bad=0
TOTAL: 50 modules, 8729 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### 4.2 Explicit `#check` & `#print axioms` on `mac`

```text
RhoFloor.Mul7ExactMC16Floor.polyMulF2_7_mc_ge_16 : ∀ (C : RhoFloor.LayerSliceMCFloor.MCCircuit 14 13),
  (∀ (x : Fin 14 → Bool), C.eval x = RhoFloor.WalshDivisibilityMCFloor.polyMulF2 7 x) → 16 ≤ C.mcSize
'RhoFloor.Mul7ExactMC16Floor.polyMulF2_7_mc_ge_16' depends on axioms: [propext, Classical.choice, Quot.sound]
RhoFloor.Mul7ExactMC16Floor.polyMulF2_7_b2_nonlinear_ge_16 : ∀ (C : RhoFloor.FullBasisGateElimFloor.B2Circuit 14 13),
  (∀ (x : Fin 14 → Bool), C.eval x = RhoFloor.WalshDivisibilityMCFloor.polyMulF2 7 x) → 16 ≤ C.nonlinearGateCount
'RhoFloor.Mul7ExactMC16Floor.polyMulF2_7_b2_nonlinear_ge_16' depends on axioms: [propext, Classical.choice, Quot.sound]
RhoFloor.Mul7ExactMC16Floor.polyMulF2_7_mc_le_22 : ∃ C,
  C.mcSize ≤ 22 ∧ ∀ (x : Fin 14 → Bool), C.eval x = RhoFloor.WalshDivisibilityMCFloor.polyMulF2 7 x
'RhoFloor.Mul7ExactMC16Floor.polyMulF2_7_mc_le_22' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.3 Banned-Token Grep

```text
grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|partial|opaque|implemented_by|extern|ofReduceBool|trustCompiler)\b' RhoFloor/Mul7ExactMC16*.lean
=> banned_token_grep_hits=0
```

---

## 5. Verbatim SHA-256 Parity Log (Linux Worktree vs. `mac` `/Users/futurepaul/rhofloor`, `50 / 50` Exact Match)

```text
SHA-256 PARITY: 50/50 EXACT MATCH!
973e93dc68c4579b2f331a8e3ca9fe6d02e1aa9c6df2066e382959f7fd243960  RhoFloor/Mul7ExactMC16Core.lean
be8ff47c3e48f43f10b382d26ee69bf4d0f7711bf21bf82582a5ae11eda0b1c3  RhoFloor/Mul7ExactMC16Floor.lean
0f0147de6844902913c8ae89bc2094f86f8e7e61d7cedd5973b6cd096ac5d4e7  RhoFloor/Mul7ExactMC16Shard0.lean
ee26373313e1d993b58e883ce120b00cc0dca9cc305f05033b15ed539b0b3453  RhoFloor/Mul7ExactMC16Shard1.lean
980bef626e7778fb53c365203195a0de7aa5d0e5787d5b577bc18fe2fcddd184  RhoFloor/Mul7ExactMC16Shard2.lean
8fd4867bf7d55c009a79dc395a4e3a6ea9b092b632a974f60a63affe4f4f1e70  RhoFloor/Mul7ExactMC16Shard3.lean
ecfae3e6260482c41785109c565d29374767adbca3c9d249d5d6964deee305f1  RhoFloor/Mul7ExactMC16Shard4.lean
197608b825ddc42bc58bbb598eb2c5bfee7b95f5e6698bc06328d467c1fc41cd  RhoFloor/Mul7ExactMC16Shard5.lean
c08673ee68a470d5f247b94cce216cbdcc819b95638e679779507757e7683abb  RhoFloor/Mul7ExactMC16Shard6.lean
5ab74854a5b82e61d4e170ba7c8ad14b5ff279a830eb6da565d6642b32a006e8  RhoFloor/Mul7ExactMC16Shard7.lean
dd084c08c40182c16b43c6470dae84921d2f78653e66931073ff3deea37c4501  RhoFloor/Mul7ExactMC16Shard8.lean
ec0fbe7eb3a58af54f55a6f9026b954c722e5cbe4cbbc918e27a6b27e0b9f093  RhoFloor/Mul7ExactMC16Shard9.lean
b11ecd66d4c08a9ebed086d2e39b16e831ff89ac48e963c1bb2ad61c56a5e3e9  RhoFloor/Mul7ExactMC16Shard10.lean
9d0340d32e81cd8d9d5e5b9d2111a3bb3da9765965b3f618ed764d7d81cb8bf0  RhoFloor/Mul7ExactMC16Shard11.lean
c138aba109d6fe94050188a72231b30b10e92abf0e71b2ce5c20bb248ede2ab5  RhoFloor/Mul7ExactMC16Shard12.lean
fd9cef9f4603797bd8f461190a27a8b1a1abe68c71b0a81c0605c4db7af9cd88  RhoFloor/Mul7ExactMC16Shard13.lean
19b6b582154a2567dbbaa81d9d2bfaf93864103ea10530edceddd38a64373f97  RhoFloor/Mul7ExactMC16Shard14.lean
20cea0e04f18da84689e0fb75b89626ed9c2ac887a09403a1ea17ab06c5952ef  RhoFloor/Mul7ExactMC16Shard15.lean
4c388ae8ec902e52d43e5a204ffeaca8c0477e4f66b88b6d69d6face155627c6  RhoFloor/Mul7ExactMC16Shard16.lean
34a85922116d3a4a298a99804256a9e7dbde0f1dab118a48fd29661499fe9471  RhoFloor/Mul7ExactMC16Shard17.lean
19ca502f443fcf3504a2e7cb8dd6205d3af7d65b45e5b7ef3a8ad4c3942a7f67  RhoFloor/Mul7ExactMC16Shard18.lean
d3e515a2048fd0620026a65e6dd5b559d7ecb7c8c08dd0ee1931d11c1c0d9416  RhoFloor/Mul7ExactMC16Shard19.lean
425a01668a62058f6529094acdf0129d965b19c05c8103632562e534f58db2e6  RhoFloor/Mul7ExactMC16Shard20.lean
d605d6308b62f9f3ca7d455eee4dd4536e4c7c60f6cba982182bd3c5615f9448  RhoFloor/Mul7ExactMC16Shard21.lean
1cfdc5b2cc6302a0b8783e8d403904d906ff17385079b5c7282684014edc97f3  RhoFloor/Mul7ExactMC16Shard22.lean
128dc3b0da64a4f89f6223319ed0e0907e5a6293c5369d838e5afa987c77f547  RhoFloor/Mul7ExactMC16Shard23.lean
cc7ad0d60e35e969354b0b7a1a82c73eb970adc0eb94004444353397485e5ef2  RhoFloor/Mul7ExactMC16Shard24.lean
4f87b8b281004d3cae14197dfe5544ca563138f44240f196f08f1b3de8d65fbb  RhoFloor/Mul7ExactMC16Shard25.lean
6586e1e290bfe01346d277c6c1a1c35e036aed59cfd450af5de8877d897da69d  RhoFloor/Mul7ExactMC16Shard26.lean
ba1864390023a2cea9f99b1fcdd67c9845a9ae977578519187b7597da7ddc14b  RhoFloor/Mul7ExactMC16Shard27.lean
22d4e5c8cb02b4d3a7d567eb153da9c0ae97b36e0c8021be692a74b98611960b  RhoFloor/Mul7ExactMC16Shard28.lean
586da83142d7e24e531b13754caa32dcfa53d626f474d5b8b397646e0309aa5e  RhoFloor/Mul7ExactMC16Shard29.lean
dde44025e7246f676ce7cd5854e2e47b8232e86dbbb7c66fe16ce6d08d126e07  RhoFloor/Mul7ExactMC16Shard30.lean
41de60994b80a56e01fb8744dc6d08ea717e499d94cbdede8cb31a717920e052  RhoFloor/Mul7ExactMC16Shard31.lean
784314869bf4ae44a9cdd2d64dacc50b9db52c1337302d40d488f9b7e22d3f5c  RhoFloor/Mul7ExactMC16Shard32.lean
a487cb7e5afb4b4f96c066e47fea587f8012ce5b8eb9d1588b9246624268cf92  RhoFloor/Mul7ExactMC16Shard33.lean
3e6b80f1c0412d2037e9eaa48ffe69a10660f28cfc09fd4793250d3eda6a81ac  RhoFloor/Mul7ExactMC16Shard34.lean
3cc08e3c574a2a4dfb953f86145b46b98c2f24909fb5e8757976661323112f88  RhoFloor/Mul7ExactMC16Shard35.lean
f39c46d7a93f10efff61d8893e171ca539dd075a6da7815751ed153a6f23eaec  RhoFloor/Mul7ExactMC16Shard36.lean
11b27b0b1324dca43573cb54fa42779da50573df02923d09e43bb0f11479b420  RhoFloor/Mul7ExactMC16Shard37.lean
c3fa0c5255852e0efe1d7be2ab2a3da8d50440379108163b47a747f015afac7b  RhoFloor/Mul7ExactMC16Shard38.lean
4118dcdcf0f818b99df34e622013d3088a282dfef4f0cf6cc613fa0b34b2cd1f  RhoFloor/Mul7ExactMC16Shard39.lean
360cd418a9dbe861a078240c86b9938a384c1291648f47e8e825158dcfc9ae7a  RhoFloor/Mul7ExactMC16Shard40.lean
ed846796e373d365f6a290a61a3bdd6804d9c93d747516b208a0cd5344c05dfe  RhoFloor/Mul7ExactMC16Shard41.lean
4269813593cfd08ec3646e21e2291e3e1b82fc3c94d597e92e6daa73eac4d62f  RhoFloor/Mul7ExactMC16Shard42.lean
7824ededc9a86e7568575978f4df0da603cad86210e2d981a32cc85d83e513d3  RhoFloor/Mul7ExactMC16Shard43.lean
26b7d011fc5e1c0d974b53dd068b627fda319a467e43d9a526fb9053fe2e8dae  RhoFloor/Mul7ExactMC16Shard44.lean
cd522063ed2c1d3ab30a3714385b1c65899d35232529d3d55217a63e302964d0  RhoFloor/Mul7ExactMC16Shard45.lean
071856c42406d4ef5b07bbaad4ee4a9bda21b21459180e6f3da2f39146f5ccad  RhoFloor/Mul7ExactMC16Shard46.lean
313d3c2035ee95ef9855bb05c1fb8c6bcdcce01dd5c735c3ce03468831f9323f  RhoFloor/Mul7ExactMC16Shard47.lean
```
