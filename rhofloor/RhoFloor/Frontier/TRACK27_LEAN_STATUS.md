# Track 27 Lean 4 Status & Axiom Audit

**Module:** [`RhoFloor/Frontier/Track27.lean`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean) (3,820 lines; 28 public `theorem`s + 12 public `lemma`s = **40 public theorem/lemma declarations**)  
**Companion Docs:** [`BRIEF.md`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/sketches/frontier_tracks/track27_secp_projective_and_shared_bip340/BRIEF.md), [`PROOF_DRAFT.md`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/sketches/frontier_tracks/track27_secp_projective_and_shared_bip340/PROOF_DRAFT.md), [`verify_track27.py`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/sketches/frontier_tracks/track27_secp_projective_and_shared_bip340/verify_track27.py)  
**Imports (0 heavy Era-2 shards):** `Mathlib`, `RhoFloor.P521UnconditionalECPP`, `RhoFloor.Frontier.Track21`, `RhoFloor.Frontier.Track22`.  
**Hygiene:** `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, `0` `unsafe`/`implemented_by`/`extern`, `0` `maxHeartbeats` overrides, `0` warnings, `0` errors (`set_option autoImplicit false`, `set_option relaxedAutoImplicit false`).

**Verification Commands (ALL passed, exit code `0`, zero warnings):**
- `cd /home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor && taskset -c 3 env LEAN_NUM_THREADS=1 lake build --wfail RhoFloor.Frontier.Track27` (44 s, exit `0`, `Build completed successfully (18938 jobs)`, zero warnings)
- `cd /home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor && { echo "import RhoFloor.Frontier.Track27"; grep -oE '^(@\[[^]]*\] )?(theorem|lemma) [A-Za-z0-9_'\'']+' RhoFloor/Frontier/Track27.lean | awk '{print "#print axioms RhoFloor.Frontier.Track27." $NF}'; } | taskset -c 3 env LEAN_NUM_THREADS=1 lake env lean --stdin` (18 s, exit `0`, **40/40** strictly within `[propext, Classical.choice, Quot.sound]`)
- `cd /home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor && python3 -W error -B sketches/frontier_tracks/track27_secp_projective_and_shared_bip340/verify_track27.py` (exit `0`, zero warnings)

---

## 1. Honest Scope & Dependency Matrix

| Front / Result Class | Analytic Engine | Concrete Target | Proven Bounds (100% Unconditional, Zero Hypotheses!) | Exact Scope & Caveats |
| :--- | :--- | :--- | :--- | :--- |
| **Front A — Projective `(X : Z)` validity `isValidSecpX(X / Z)`** | **Elementary genus-0 Jacobi sums ONLY** (ZERO Stepanov, ZERO Weil, ZERO `G4`!) | Literal Bitcoin `secp256k1` (`(ZMod p)ˣ` & `Cube 255`) | `HasOpNormLe ≤ 3√p`; **`signRank > 2^{126}`** (exp), `UPP ≥ 127` (linear) on `(ZMod p)ˣ`; **`signRank > 2^{125}`** (exp), `UPP ≥ 126` (linear), **`THR_W ∘ RealLTF > 2^{118}`** (exp), **`MAJ_s ∘ RealLTF / evalLTF > 2^{118}`** (exp, 510-bit), **`THR_s ∘ THR ≥ 57`** (concrete gate floor) on `Cube 255` | 2-party projective coordinate split `(X, Z)` (`7` kernel-verified non-cube mod `p`, so exact unweighted `±1` matrix). Does **not** address 1-party bit-split `x = x_hi 2^b + x_lo`. |
| **Front A — Jacobian `(X : Z)` validity `isValidSecpX(X / Z²)`** | **Elementary genus-0 Jacobi sums ONLY** (ZERO Stepanov, ZERO Weil, ZERO `G4`!) | Literal Bitcoin `secp256k1` (`(ZMod p)ˣ` & `Cube 255`) | `HasOpNormLe ≤ 3√2 √p`; **`signRank > 2^{125}`** (exp), `UPP ≥ 126` (linear) on `(ZMod p)ˣ`; **`signRank > 2^{124}`** (exp), `UPP ≥ 125` (linear), **`THR_W ∘ RealLTF > 2^{118}`** (exp), **`MAJ_s ∘ RealLTF / evalLTF > 2^{118}`** (exp, 510-bit), **`THR_s ∘ THR ≥ 57`** (concrete gate floor) on `Cube 255` | Exact `√2` factor from 2-to-1 squaring map `Z ↦ Z²` on `(ZMod p)ˣ`. |
| **Front B — 2-Party Additively Shared BIP-340 ECDLP `lsb(k)` & `msb(k)` (`x(k•G) = u + v mod p`)** | Track 21 unconditional `E1` + Track 22 `sineMask` / `msbSinMask` (**ZERO `G4`!**) | Literal Bitcoin `secp256k1` (`ZMod p` & `Cube 255`) | For **EVERY total completion `F`** (unconstrained on invalid non-curve `u + v`): **`signRank > 2^{123}`** (exp, rigorous `log₂ ≈ 123.42`), `UPP ≥ 124` (linear) on `ZMod p`; **`signRank > 2^{122}`** (exp), `UPP ≥ 123` (linear), **`THR_W ∘ RealLTF > 3·2^{115}`** (`> 2^{116}`, exp), **`MAJ_s ∘ RealLTF / evalLTF > 3·2^{115}`** (exp, 510-bit), **`THR_s ∘ THR ≥ 57`** (concrete gate floor) on `Cube 255` | 2-party additively shared `x(kG) = u + v mod p` (distinct from 1-party single-key bit-split `x = x_hi 2^b + x_lo`, which still requires genus-4 `G4`). Smooth `sineMask n` (`L¹ = 1`) beats `oddParitySign` (`L¹ ≈ 114`) by +5 bits on `lsb(k)`; rigorous Forster-with-`E` denominator `B_M + B_E = (4 + 14 μ²)√p` gives `2^{123.42}` (vs idealized heuristic omitting `B_E`). |
| **Front B — 2-Party Additively Shared BIP-340 ECDLP `lsb(k)` & `msb(k)` on `NIST P-521`** | Track 21 `nist_type_a_neg3_full_E1_sharp_weil` + `P521UnconditionalECPP.p521_n_prime` (**ZERO `G4`!**) | Literal `NIST P-521` (`ZMod p521_p` & `Cube 520`) | For **EVERY total completion `F`**: **`signRank > 2^{255}`** (exp, rigorous `log₂ ≈ 255.92`), `UPP ≥ 256` (linear) on `ZMod p521_p`; **`signRank > 2^{254}`** (exp), `UPP ≥ 255` (linear), **`THR_W ∘ RealLTF > 2^{248}`** (exp), **`MAJ_s ∘ RealLTF / evalLTF > 2^{248}`** (exp, 1040-bit), **`THR_s ∘ THR ≥ 102`** (concrete gate floor) on `Cube 520` | 100% unconditional on literal `p521_G` (zero primality, cofactor, `E1`, or `G4` hypotheses!). |
| **Front C — Public-Key BIP-32 `xpub`, MuSig2 (BIP-327), FROST, & Schnorr Adaptor Corollaries** | Track 21 unconditional `E1` + Track 22 Taproot engine + bijection transport (**ZERO `G4`!**) | Literal `Secp256k1.affCurve.Point` & `p521_affCurve.Point` | **`secp256k1`:** `y_parity`: `signRank > 2^{124}` (`E × ZMod n` / `E × E`), `UPP ≥ 125`, `2^{123}/124/2^{117}/` **`57` gates** (`2^{255}` pubkey subset); `LSB(x)`: `2^{125}/126`, `2^{124}/125/2^{117}/` **`57` gates**. **`NIST P-521`:** `2^{257}/258` (full), `2^{256}/2^{248}/` **`102` gates** (`y_parity`) & `2^{256}/9·2^{246}/` **`103` gates** (`LSB(x)`). | Holds on literal public-key inputs `(P₀, t)` and `(P₁, P₂)` for explicit tweak `t` and fixed nonzero coefficients `c₁, c₂` (incl. adaptor `R' = R + T`). Does **not** cover hash-adaptive BIP-32/MuSig2 across SHA-256 / HMAC-SHA512 boundaries. |

---

## 2. Complete Public Theorem & Lemma Inventory (40 Declarations)

### Section 1 — Front A: Elementary Genus-0 Jacobi Sums & `libsecp256k1` Projective / Jacobian Floors

| Line | Declaration | Summary |
| :--- | :--- | :--- |
| [`Track27.lean#L89`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L89) | `quadCharC_apply` | Evaluation formula for complex-valued quadratic character `quadCharC p : MulChar (ZMod p) ℂ`. |
| [`Track27.lean#L92`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L92) | `quadCharC_ne_one` | Nontriviality `quadCharC p ≠ 1` for odd primes `p ≥ 3`. |
| [`Track27.lean#L99`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L99) | `quadCharC_inv` | Self-inverse identity `(quadCharC p)⁻¹ = quadCharC p`. |
| [`Track27.lean#L110`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L110) | `norm_mulChar_apply_le_one` | Universal unit-modulus ceiling `‖χ x‖ ≤ 1` for all `MulChar (ZMod p) ℂ`. |
| [`Track27.lean#L126`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L126) | `norm_jacobiSum_quadCharC_le` | Elementary Gauss-sum proof `‖jacobiSum α (quadCharC p)‖ ≤ √p` for ALL multiplicative characters `α`. |
| [`Track27.lean#L166`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L166) | `mulChar_cubic_quadChar_sum_eq_zero_of_apply_ne_one` | **Exact 2/3 vanishing:** `χ β ≠ 1` (with `β³ = 1`) implies `∑_{u ∈ 𝔽_pˣ} χ(u) χ₂(u³ + b) = 0`. |
| [`Track27.lean#L258`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L258) | `norm_mulChar_cubic_quadChar_sum_le` | **Genus-0 3-Jacobi-sum collapse:** `‖∑_{u ∈ 𝔽_pˣ} χ(u) χ₂(u³ + b)‖ ≤ 3 √p` for ALL `p - 1` characters `χ` (`p ≡ 1 (mod 3)`, `b ≠ 0`, ZERO Stepanov/Weil!). |
| [`Track27.lean#L617`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L617) | `mulDiv_and_mulDivSq_hasOpNormLe` | Multiplicative Parseval engine: `max_χ ‖f̂(χ)‖ ≤ B` implies `‖M_proj(X/Z)‖_op ≤ B` and `‖M_jac(X/Z²)‖_op ≤ √2 B`. |
| [`Track27.lean#L705`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L705) | `cubic_quadChar_proj_and_jac_hasOpNormLe` | Polymorphic projective (`≤ 3√p`) and Jacobian (`≤ 3√2 √p`) operator-norm bounds for `y² = x³ + b`. |
| [`Track27.lean#L736`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L736) | `secp256k1_seven_not_cube` | Kernel-verified proof that `7` is NOT a cube mod `Secp256k1.p`, hence `x³ + 7 ≠ 0` everywhere on `𝔽_p`. |
| [`Track27.lean#L787`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L787) | `secp256k1_mulChar_jacobi_vanishing_and_bound` | Literal `secp256k1` exact 2/3 vanishing (`#S_vanish = 2(p-1)/3`) and uniform `≤ 3√p` Jacobi bound. |
| [`Track27.lean#L809`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L809) | `isSquareBool_eq_true_iff` | Specification lemma for `isSquareBool a = true ↔ IsSquare a`. |
| [`Track27.lean#L833`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L833) | `cubeToZModUnit_injective` | Injectivity of `Cube b ↪ (ZMod p)ˣ` (`u ↦ decodeNat u + 1`) whenever `2^b < p`. |
| [`Track27.lean#L846`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L846) | `secp256k1_two_pow_255_lt_p` | `2 ^ 255 < Secp256k1.p`. |
| [`Track27.lean#L1025`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L1025) | `secp256k1_projective_valid_floors` | **FRONT A1 FLAGSHIP (Literal `secp256k1` Projective `X / Z`):** `≤ 3√p`, `2^126 < signRank`, `127 ≤ UPP` (`(ZMod p)ˣ`); `2^125 < signRank`, `126 ≤ UPP`, `2^118 < THR_W ∘ RealLTF`, `2^118 < MAJ_s ∘ RealLTF / evalLTF` (510-bit), **`57 ≤ THR_s ∘ THR`** (`Cube 255`). |
| [`Track27.lean#L1102`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L1102) | `secp256k1_jacobian_valid_floors` | **FRONT A2 FLAGSHIP (Literal `secp256k1` Jacobian `X / Z²`):** `≤ 3√2 √p`, `2^125 < signRank`, `126 ≤ UPP` (`(ZMod p)ˣ`); `2^124 < signRank`, `125 ≤ UPP`, `2^118 < THR_W ∘ RealLTF`, `2^118 < MAJ_s ∘ RealLTF / evalLTF` (510-bit), **`57 ≤ THR_s ∘ THR`** (`Cube 255`). |

### Section 2 — Front B: 2-Party Additively Shared BIP-340 Public-Key ECDLP (`x(k • G) = u + v mod p`, ZERO `G4`!)

| Line | Declaration | Summary |
| :--- | :--- | :--- |
| [`Track27.lean#L1218`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L1218) | `msbSinMask_zero` | `msbSinMask q 0 = 0`. |
| [`Track27.lean#L1223`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L1223) | `msbSinMask_eq_exp` | Exact 2-term exponential identity `msbSinMask q k = (-i/2) ψ_q(k) + (i/2) ψ_q(-k)` (`L¹ = 1`). |
| [`Track27.lean#L1245`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L1245) | `msbSinMask_neg` | Odd symmetry `msbSinMask q (-k) = -msbSinMask q k`. |
| [`Track27.lean#L1256`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L1256) | `msbSinMask_sign_and_abs` | Sign alignment of `msbSinMask q k` with `(-1)^{decide (q < 2 * k.val)}` and exact magnitude `|sin(2π k/q)|`. |
| [`Track27.lean#L1365`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L1365) | `cofactor_one_bip340_fiber_geom` | Exact 2-point fiber `{k_e, -k_e}` over every valid `x(k_e • G)` with canonical even `y_e ≠ 0` and `-y_e` odd. |
| [`Track27.lean#L1484`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L1484) | `shared_bip340_ecdlp_master_floors` | Master `E1`-only Hankel witness (`W(x) = 0` on non-curve `x`, `‖Ŵ(ξ)‖ ≤ 4√p`, `‖ê(ξ)‖ ≤ 14 μ² √p`) transferring to ALL total completions `F`. |
| [`Track27.lean#L2531`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L2531) | `secp256k1_shared_bip340_lsb_floors` | **FRONT B1 FLAGSHIP (Literal `secp256k1` shared `lsb(k)`):** `2^123 < signRank`, `124 ≤ UPP` (`ZMod p`); `2^122 < signRank`, `123 ≤ UPP`, `3·2^115 < THR_W / MAJ_s ∘ evalLTF`, **`57 ≤ THR_s ∘ THR`** (`Cube 255`). |
| [`Track27.lean#L2583`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L2583) | `secp256k1_shared_bip340_msb_floors` | **FRONT B2 FLAGSHIP (Literal `secp256k1` shared `msb(k)`):** `2^123 < signRank`, `124 ≤ UPP` (`ZMod p`); `2^122 < signRank`, `123 ≤ UPP`, `3·2^115 < THR_W / MAJ_s ∘ evalLTF`, **`57 ≤ THR_s ∘ THR`** (`Cube 255`). |
| [`Track27.lean#L2632`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L2632) | `p521_full_E1_sharp_weil_unconditional` | **100% Unconditional `E1` on Literal `NIST P-521`** (wires `Track21.nist_type_a_neg3_full_E1_sharp_weil` + `P521UnconditionalECPP.p521_n_prime`). |
| [`Track27.lean#L2659`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L2659) | `p521_shared_bip340_lsb_floors` | **FRONT B3 FLAGSHIP (Literal `NIST P-521` shared `lsb(k)`):** `2^255 < signRank`, `256 ≤ UPP` (`ZMod p521_p`); `2^254 < signRank`, `255 ≤ UPP`, `2^248 < THR_W / MAJ_s ∘ evalLTF`, **`102 ≤ THR_s ∘ THR`** (`Cube 520`). |
| [`Track27.lean#L2722`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L2722) | `p521_shared_bip340_msb_floors` | **FRONT B4 FLAGSHIP (Literal `NIST P-521` shared `msb(k)`):** `2^255 < signRank`, `256 ≤ UPP` (`ZMod p521_p`); `2^254 < signRank`, `255 ≤ UPP`, `2^248 < THR_W / MAJ_s ∘ evalLTF`, **`102 ≤ THR_s ∘ THR`** (`Cube 520`). |

### Section 3 — Front C: Universal Bijection Transport & Public-Key BIP-32 `xpub` / MuSig2 / FROST / Adaptor Floors

| Line | Declaration | Summary |
| :--- | :--- | :--- |
| [`Track27.lean#L2795`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L2795) | `separableLTFComap_eval` | Pullback evaluation identity for `SeparableLTF`. |
| [`Track27.lean#L2806`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L2806) | `thrOfLTFComap_eval` | Pullback evaluation identity for `ThrOfLTF`. |
| [`Track27.lean#L2810`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L2810) | `thrOfLTFComap_weightSum` | Pullback weight-sum preservation for `ThrOfLTF`. |
| [`Track27.lean#L2820`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L2820) | `majOfLTFComap_eval` | Pullback evaluation identity for `MajOfLTF`. |
| [`Track27.lean#L2830`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L2830) | `realThrOfLTFComap_eval` | Pullback evaluation identity for `RealThrOfLTF`. |
| [`Track27.lean#L2837`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L2837) | `bijection_transport_opNorm` | Exact invariance of `HasOpNormLe` under arbitrary bijections `eX : X' ≃ X`, `eY : Y' ≃ Y`. |
| [`Track27.lean#L2857`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L2857) | `bijection_transport_floors` | Exact invariance of `signRank`, `UPPProtocol.depth`, `ThrOfLTF.weightSum`, `MajOfLTF`, and `RealThrOfLTF` under arbitrary bijections (zero `[Fintype]` needed). |
| [`Track27.lean#L2896`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L2896) | `secp256k1_hasLangSheafE1_unconditional` | Unconditional discharge of `Track22.HasSecp256k1LangSheafE1` from Track 21's Bombieri–Stepanov theorem. |
| [`Track27.lean#L3048`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L3048) | `p521_taproot_unconditional_floors` | 100% unconditional Taproot key-tweak floors directly on literal `NIST P-521` (`2^257`, `258`, `102`/`103` gates). |
| [`Track27.lean#L3561`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L3561) | `secp256k1_bip32_xpub_unconditional_floors` | **FRONT C1 FLAGSHIP (Literal `secp256k1` Public-Key BIP-32 `xpub`):** `(P₀, t) ↦ y_parity / LSB(x)(P₀ + t • G)` (`2^124/2^125`, `125/126`, `2^117`, **`57` gates**). |
| [`Track27.lean#L3628`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L3628) | `secp256k1_musig2_frost_adaptor_floors` | **FRONT C2 FLAGSHIP (Literal `secp256k1` MuSig2 / FROST / Adaptor):** `(P₁, P₂) ↦ y_parity / LSB(x)(c₁•P₁ + c₂•P₂ + Q₀)` for ALL `c₁ ≠ 0, c₂ ≠ 0, Q₀` (`2^124/2^125`, `125/126`, `2^117`, **`57` gates**). |
| [`Track27.lean#L3681`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L3681) | `secp256k1_schnorr_adaptor_floors` | **FRONT C2b COROLLARY (Schnorr Adaptor / Lightning PTLC):** `R' = R + T` (`2^124 < sr`, `125 ≤ UPP` for `y_parity`; `2^125 < sr`, `126 ≤ UPP` for `LSB(x)`). |
| [`Track27.lean#L3710`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean#L3710) | `p521_bip32_xpub_and_musig2_unconditional_floors` | **FRONT C3 FLAGSHIP (Literal `NIST P-521` Public-Key BIP-32 `xpub` + MuSig2 / FROST / Adaptor):** `2^257`, `258`, **`102`/`103` gates**! |

---

## 3. Verbatim `#print axioms` Audit Output (40/40 Clean)

Captured verbatim from `taskset -c 3 env LEAN_NUM_THREADS=1 lake env lean --stdin` on [`RhoFloor/Frontier/Track27.lean`](file:///home/futurepaul/dev/bitcoinmath-wt-track27/rhofloor/RhoFloor/Frontier/Track27.lean) (exit code `0`, `0` warnings, `0` errors):

```text
'RhoFloor.Frontier.Track27.quadCharC_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.quadCharC_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.quadCharC_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.norm_mulChar_apply_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.norm_jacobiSum_quadCharC_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.mulChar_cubic_quadChar_sum_eq_zero_of_apply_ne_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track27.norm_mulChar_cubic_quadChar_sum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track27.mulDiv_and_mulDivSq_hasOpNormLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.cubic_quadChar_proj_and_jac_hasOpNormLe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track27.secp256k1_seven_not_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.secp256k1_mulChar_jacobi_vanishing_and_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track27.isSquareBool_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.cubeToZModUnit_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.secp256k1_two_pow_255_lt_p' depends on axioms: [propext]
'RhoFloor.Frontier.Track27.secp256k1_projective_valid_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.secp256k1_jacobian_valid_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.msbSinMask_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.msbSinMask_eq_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.msbSinMask_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.msbSinMask_sign_and_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.cofactor_one_bip340_fiber_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.shared_bip340_ecdlp_master_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.secp256k1_shared_bip340_lsb_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track27.secp256k1_shared_bip340_msb_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track27.p521_full_E1_sharp_weil_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track27.p521_shared_bip340_lsb_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.p521_shared_bip340_msb_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.separableLTFComap_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.thrOfLTFComap_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.thrOfLTFComap_weightSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.majOfLTFComap_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.realThrOfLTFComap_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.bijection_transport_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.bijection_transport_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.secp256k1_hasLangSheafE1_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track27.p521_taproot_unconditional_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.secp256k1_bip32_xpub_unconditional_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track27.secp256k1_musig2_frost_adaptor_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track27.secp256k1_schnorr_adaptor_floors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track27.p521_bip32_xpub_and_musig2_unconditional_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
