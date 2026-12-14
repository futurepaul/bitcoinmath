# Track 32 Lean 4 Status & Axiom Audit

**Module:** [`RhoFloor/Frontier/Track32.lean`](Track32.lean) (5,954 lines; 26 public `theorem`s + 12 public `lemma`s = **38 public theorem/lemma declarations**, plus 38 public `def`s and 81 private helper theorems/lemmas)  
**Companion Docs:** [`BRIEF.md`](../../sketches/frontier_tracks/track32_multichild_bip32_r_pole_e1/BRIEF.md), [`PROOF_DRAFT.md`](../../sketches/frontier_tracks/track32_multichild_bip32_r_pole_e1/PROOF_DRAFT.md), [`verify_track32.py`](../../sketches/frontier_tracks/track32_multichild_bip32_r_pole_e1/verify_track32.py)  
**Imports (0 heavy Era-2 shards):** `Mathlib`, `RhoFloor.P521UnconditionalECPP`, `RhoFloor.Frontier.Track21`, `RhoFloor.Frontier.Track22`, `RhoFloor.Frontier.Track27`.  
**Hygiene:** `0` forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern`, `maxHeartbeats`) in raw file (code + comments/docstrings), `0` warnings, `0` errors.

**Verification Commands (ALL passed, exit code `0`, zero warnings):**
- `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 lake build --wfail RhoFloor.Frontier.Track32` (exit `0`, `Build completed successfully (18940 jobs)`, zero warnings)
- `#print axioms` via `lake env lean --stdin` (under the same 8G memory scope) across all 38 public theorem/lemma declarations (exit `0`, **38/38** strictly `[propext, Classical.choice, Quot.sound]`)
- `python3 -W error -B sketches/frontier_tracks/track32_multichild_bip32_r_pole_e1/verify_track32.py` (exit `0`, zero warnings; small-prime exact Weil & L-polynomial checks plus numerical corroboration matching all 24 Lean-certified concrete floor tuples)

---

## 1. Honest Scope & Dependency Matrix

| Front / Result Class | Analytic Engine | Concrete Target | Proven Bounds (100% Unconditional, Zero Hypotheses!) | Exact Scope & Caveats |
| :--- | :--- | :--- | :--- | :--- |
| **Front A — `r`-Pole Genus-1 Lang-Twisted Sharp Weil Bound** | Elementary Multi-Pole Bombieri–Stepanov on `E` (extension of Track 21 to `r` distinct rational shifts `s : Fin r → ZMod n`, ZERO `G4`, ZERO étale cohomology!) | All smooth short Weierstrass curves over `𝔽_p` (`p ≥ 5`), all cofactor-1 prime-order curves, literal **`secp256k1`**, & literal **`NIST P-521`** | **Exact pole-only exclusion:** `‖S_r‖ ≤ (4 m_y + 3 m_x) √p`. **All-`r` shift exclusion:** `‖S_r‖ ≤ (4 m_y + 3 m_x) √p + (r - m_y - m_x)` (hence `≤ 4r √p` general, `≤ 3r √p` `x`-only, recovering Track 21's `4√p` / `3√p` at `r = 1`). | Requires pairwise distinct shifts (`Function.Injective s`) and at least one nonzero weight pair `(ξ j, η j) ≠ (0, 0)`. Inactive shifts with `(ξ j, η j) = (0, 0)` contribute at most `+1` each if excluded from the sum domain. |
| **Front B1 — Multi-Child BIP-32 `r`-Wise & Pairwise Independence** | Front A (`cofactor_one_rPole_E1_sharp_weil`) + Track 22 `sineMask` / Fourier inversion | Literal **`secp256k1`** & literal **`NIST P-521`**, ALL `r ≥ 1` & injective `s` | Smooth product-sine spectrum `≤ 4r √p` (`y`); direct unweighted `±1` XOR-parity `HasOpNormLe ≤ r + 4r √p ((2/π) ln p + 1)^r` (`y_parity`) and `≤ 3r + 3r √p ((2/π) ln p + 1)^r` (`LSB(x)`). Explicit pairwise (`r = 2`) smooth correlation **`< 2^(-124)`** on `secp256k1` and **`< 2^(-257)`** on `NIST P-521`. | Holds for every fixed injective tuple of public child shifts `s : Fin r → ZMod n`. Unweighted `±1` bound incurs the `(log p)^r` Dirichlet-kernel factor; smooth product-sine witness removes it (`L¹ = 1`). |
| **Front B2 — Universal `r`-Child BIP-32 XOR-Parity Circuit & Communication Floors** | Front A + Track 22 `sineMask` / `absSinMinorant` + subset-sum error budget `B_E ≤ μ^r r 2^{r-1} (C_pole √p + 1)` | General cofactor-1 symbolic theorem for ALL `r ≥ 1`, plus **24 concrete `(curve, coord, r ∈ {2,3,4,8,16,32})` flagships** on literal **`secp256k1`** and **`NIST P-521`** | **`secp256k1` (`y_parity` / `LSB(x)`):** `r = 2`: `sr > 2^122/2^123` (full), `2^121/2^122` (cube), `THR_W, MAJ > 2^115/2^116`, **`THR_s ∘ THR ≥ 56/57`**; down to `r = 32`: `sr > 2^89/2^90` (full), `2^88/2^89` (cube), `THR_W, MAJ > 2^92`, **`THR_s ∘ THR ≥ 47`**. **`NIST P-521` (`y_parity` / `LSB(x)`):** `r = 2`: `sr > 2^255`, `2^254` (cube), `THR_W, MAJ > 2^247`, **`THR_s ∘ THR ≥ 102`**; down to `r = 32`: `sr > 2^222`, `2^221` (cube), `THR_W, MAJ > 2^223`, **`THR_s ∘ THR ≥ 94`**. | `signRank`, `THR_W ∘ RealLTF`, and `MAJ_s ∘ RealLTF` are **exponential** floors; `UPPProtocol.depth` is **linear** (`sr + 1`); unrestricted `THR_s ∘ THR` (`RealThrOfLTF`) is a **concrete Muroga gate floor** (`47..57` on `secp256k1`, `94..102` on `NIST P-521`). Fixed 2-party bipartition `(a, b) ↦ ⊕_j bit((a + b + s_j) • G)` (`Cube 255` / `Cube 520`). |
| **Front B3 — Public-Key `xpub` BIP-32 & MuSig2/FROST Multi-Nonce `r`-Child Transport** | Front B2 + Track 27 `bijection_transport_floors` | Literal `Secp256k1.affCurve.Point` & `p521_affCurve.Point` (`r ∈ {2, 3, 4, 8, 16, 32}`) | Exact verbatim transport of all 24 concrete floor tuples onto **public-key `xpub` `r`-child derivation** `(P₀, t) ↦ ⊕_j bit(P₀ + (t + s_j) • G)` AND **fixed-coefficient MuSig2/FROST multi-nonce `r`-child XOR** `(P₁, P₂) ↦ ⊕_j bit(c₁ • P₁ + c₂ • P₂ + Q_j)` for ALL `c₁ ≠ 0, c₂ ≠ 0` and injective `Q : Fin r → E(𝔽_p)`. | Explicit public tweak `t` and fixed nonzero coefficients `c₁, c₂`; coordinates at infinity `0 = 0 • G` totalized to `0`. Does **not** model hash-adaptive HMAC-SHA512 / SHA-256 coupling between `P₀` and `t`. |

---

## 2. Concrete Verified Floor Summary Table (All 24 Zero-Hypothesis Flagships)

Every row below is kernel-verified in Lean 4 with zero hypotheses (`secp256k1_multichild_bip32_yParity_floors`, `secp256k1_multichild_bip32_xLsb_floors`, `p521_multichild_bip32_yParity_floors`, `p521_multichild_bip32_xLsb_floors`) and transported verbatim to public-key `xpub` and MuSig2/FROST multi-nonce domains (`secp256k1_and_p521_multichild_xpub_and_musig2_floors`):

| Curve | Coordinate | Children `r` | Full `signRank >` | Full `UPP ≥` | Cube `signRank >` | Cube `UPP ≥` | `THR_W, MAJ >` | `THR_s ∘ THR ≥` |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `secp256k1` | `y_parity` (`C = 4`) | `2` | `2^122` | `123` | `2^121` | `122` | `2^115` | `56` |
| `secp256k1` | `y_parity` (`C = 4`) | `3` | `2^121` | `122` | `2^120` | `121` | `2^114` | `56` |
| `secp256k1` | `y_parity` (`C = 4`) | `4` | `2^120` | `121` | `2^119` | `120` | `2^113` | `56` |
| `secp256k1` | `y_parity` (`C = 4`) | `8` | `2^115` | `116` | `2^114` | `115` | `2^109` | `54` |
| `secp256k1` | `y_parity` (`C = 4`) | `16` | `2^106` | `107` | `2^105` | `106` | `2^103` | `52` |
| `secp256k1` | `y_parity` (`C = 4`) | `32` | `2^89` | `90` | `2^88` | `89` | `2^92` | `47` |
| `secp256k1` | `LSB(x)` (`C = 3`) | `2` | `2^123` | `124` | `2^122` | `123` | `2^116` | `57` |
| `secp256k1` | `LSB(x)` (`C = 3`) | `3` | `2^121` | `122` | `2^120` | `121` | `2^115` | `56` |
| `secp256k1` | `LSB(x)` (`C = 3`) | `4` | `2^120` | `121` | `2^119` | `120` | `2^113` | `56` |
| `secp256k1` | `LSB(x)` (`C = 3`) | `8` | `2^116` | `117` | `2^115` | `116` | `2^110` | `54` |
| `secp256k1` | `LSB(x)` (`C = 3`) | `16` | `2^107` | `108` | `2^106` | `107` | `2^104` | `52` |
| `secp256k1` | `LSB(x)` (`C = 3`) | `32` | `2^90` | `91` | `2^89` | `90` | `2^92` | `47` |
| `NIST P-521` | `y_parity` (`C = 4`) | `2` | `2^255` | `256` | `2^254` | `255` | `2^247` | `102` |
| `NIST P-521` | `y_parity` (`C = 4`) | `3` | `2^253` | `254` | `2^252` | `253` | `2^246` | `102` |
| `NIST P-521` | `y_parity` (`C = 4`) | `4` | `2^252` | `253` | `2^251` | `252` | `2^245` | `101` |
| `NIST P-521` | `y_parity` (`C = 4`) | `8` | `2^248` | `249` | `2^247` | `248` | `2^241` | `100` |
| `NIST P-521` | `y_parity` (`C = 4`) | `16` | `2^239` | `240` | `2^238` | `239` | `2^235` | `98` |
| `NIST P-521` | `y_parity` (`C = 4`) | `32` | `2^222` | `223` | `2^221` | `222` | `2^223` | `94` |
| `NIST P-521` | `LSB(x)` (`C = 3`) | `2` | `2^255` | `256` | `2^254` | `255` | `2^247` | `102` |
| `NIST P-521` | `LSB(x)` (`C = 3`) | `3` | `2^254` | `255` | `2^253` | `254` | `2^246` | `102` |
| `NIST P-521` | `LSB(x)` (`C = 3`) | `4` | `2^253` | `254` | `2^252` | `253` | `2^245` | `101` |
| `NIST P-521` | `LSB(x)` (`C = 3`) | `8` | `2^248` | `249` | `2^247` | `248` | `2^241` | `100` |
| `NIST P-521` | `LSB(x)` (`C = 3`) | `16` | `2^239` | `240` | `2^238` | `239` | `2^235` | `98` |
| `NIST P-521` | `LSB(x)` (`C = 3`) | `32` | `2^222` | `223` | `2^221` | `222` | `2^223` | `94` |

---

## 3. Complete Public Theorem & Lemma Inventory (38 Declarations)

### Section 1 — Front A, Stage 1: Translation Automorphism, Purely Algebraic Shift-Invariance, & Fence 1 (`L`-Polynomial Engine)

| Line | Kind | Declaration | Summary |
| :--- | :--- | :--- | :--- |
| [`Track32.lean#L85`](Track32.lean#L85) | `lemma` | `ellAlgHom_ext` | Uniqueness of `L`-algebra homomorphisms out of `EllipticCoordRing L 1 a b` determined on `(X, Y)`. |
| [`Track32.lean#L154`](Track32.lean#L154) | `theorem` | `exists_translation_aut` | Translation automorphism `τField` on `FractionRing (EllipticCoordRing L 1 a b)` with exact Laurent equivariance `ιField h2 P (τField Q₀ z) = ιField h2 (P + Q₀) z`. |
| [`Track32.lean#L349`](Track32.lean#L349) | `theorem` | `shifted_divCoordSum_eq_of_val_sub_ge` | Purely algebraic shift-invariance of shifted coordinate sums `∑_{P ∈ D} (ξ x(P + S₀) + η y(P + S₀))` on divisor classes (`ord_{−S₀}(f − 1) ≥ d₀`) using only `quotTrace_X`/`quotTrace_Y`. |
| [`Track32.lean#L551`](Track32.lean#L551) | `lemma` | `rPoleDeg_eq_four_three` | Exact conductor formula `rPoleDeg ξ η = 4 m_y + 3 m_x`. |
| [`Track32.lean#L612`](Track32.lean#L612) | `lemma` | `multiPoleLangCharSum_one` | Reduction of the `m = 1` multi-pole Lang character sum to the base field `𝔽_p`. |
| [`Track32.lean#L630`](Track32.lean#L630) | `lemma` | `multiPoleLangCharSum_congr` | Field-isomorphism invariance of `multiPoleLangCharSum` across isomorphic copies of `𝔽_{p^m}`. |
| [`Track32.lean#L759`](Track32.lean#L759) | `lemma` | `multiPole_divSum_fixed` | Frobenius invariance of the multi-pole coordinate sum over Frobenius-invariant divisors. |
| [`Track32.lean#L774`](Track32.lean#L774) | `lemma` | `algebraMap_multiPoleDivTrace` | Exact lifting identity for `multiPoleDivTrace` from `𝔽_p` into `L`. |
| [`Track32.lean#L782`](Track32.lean#L782) | `lemma` | `multiPole_orbit_fixed` | Frobenius invariance of closed-point orbit multi-pole coordinate sums. |
| [`Track32.lean#L798`](Track32.lean#L798) | `lemma` | `algebraMap_multiPoleOrbitTrace` | Exact lifting identity for `multiPoleOrbitTrace` from `𝔽_p` into `L`. |
| [`Track32.lean#L812`](Track32.lean#L812) | `lemma` | `avoidsPolesL_frobAffPt` | Closure of the pole-avoiding locus `U = E \ {-S_j}` under geometric Frobenius `frobAffPt`. |
| [`Track32.lean#L839`](Track32.lean#L839) | `lemma` | `multiPoleDivCharSum_zero` | Normalization `multiPoleDivCharSum ... 0 = 1`. |
| [`Track32.lean#L857`](Track32.lean#L857) | `theorem` | `multiPoleLangSumSeq_eq_fixPt_sum` | Identification of `multiPoleLangSumSeq m` with the geometric Frobenius fixed-point sum on `U(L)`. |
| [`Track32.lean#L1333`](Track32.lean#L1333) | `theorem` | `multiPoleDivCharSum_newton_rec` | Exact closed-point Euler product & Newton power-sum recurrence linking `multiPoleDivCharSum` and `multiPoleLangSumSeq`. |
| [`Track32.lean#L1625`](Track32.lean#L1625) | `theorem` | `multiPoleDivCharSum_eq_zero_of_gt` | **FENCE 1 CORE:** Unconditional vanishing `c_d = 0` for EVERY `d > rPoleDeg ξ η = 4 m_y + 3 m_x`. |
| [`Track32.lean#L1794`](Track32.lean#L1794) | `theorem` | `exists_multiPole_Lpoly_roots` | Extraction of a finite multiset `R` of inverse `L`-polynomial roots (`R.card ≤ 4 m_y + 3 m_x`) satisfying `S_m = -∑_{ω ∈ R} ω^m` for ALL `m ≥ 1`. |

### Section 2 — Front A, Stage 2: Multi-Pole Bombieri–Stepanov Engine (Fence 2) & Sharp Weil Flagships

| Line | Kind | Declaration | Summary |
| :--- | :--- | :--- | :--- |
| [`Track32.lean#L1874`](Track32.lean#L1874) | `theorem` | `exists_rPole_langRatFn_spec` | Construction of the `r`-pole Lang–Artin–Schreier rational function `F_{R₀, c}` with `t · n` poles of orders `{2, 3}` and exact Laurent expansions at every pole and non-pole point. |
| [`Track32.lean#L3893`](Track32.lean#L3893) | `theorem` | `rPole_lang_artinSchreier_affine_le` | **FENCE 2 CORE (Multi-Pole Bombieri–Stepanov):** Elementary Riemann–Roch + Stepanov auxiliary polynomial + Galois-norm bound `N_aff(F_{R₀, c}) ≤ q + C √q`. |
| [`Track32.lean#L4048`](Track32.lean#L4048) | `theorem` | `multiPoleLangSumSeq_fence2_twists` | Uniform `O(q^{1/2})` growth bound across all twists `m ≥ 1` via double-counting over `c ∈ 𝔽_p` and `R₀`. |
| [`Track32.lean#L4135`](Track32.lean#L4135) | `theorem` | `elliptic_rPole_lang_expSum_sharp_weil_normalized` | **RH for `r`-Pole `L`-Polynomial:** Every root `ω ∈ R` satisfies `‖ω‖ ≤ √p`, giving `‖S_m‖ ≤ (4 m_y + 3 m_x) p^{m/2}` for all `m ≥ 1` (active shifts only). |
| [`Track32.lean#L4169`](Track32.lean#L4169) | `theorem` | `elliptic_rPole_lang_expSum_sharp_weil` | **FRONT A MASTER (General Smooth Curves):** Both exact active-pole bound `≤ (4 m_y + 3 m_x) √p` and all-`r` excluded bound `≤ (4 m_y + 3 m_x) √p + (r - m_y - m_x)` on EVERY smooth short Weierstrass curve (`p ≥ 5`). |
| [`Track32.lean#L4298`](Track32.lean#L4298) | `theorem` | `cofactor_one_rPole_E1_sharp_weil` | **FRONT A MASTER (Cofactor-1 Prime-Order Curves):** Sharp `r`-pole `E1` bound for scalar-twisted sums over `ZMod n` (`(4 m_y + 3 m_x) √p`, `4r √p`, `3r √p`). |
| [`Track32.lean#L4350`](Track32.lean#L4350) | `theorem` | `secp256k1_rPole_E1_sharp_weil` | **FRONT A FLAGSHIP (Literal Bitcoin `secp256k1`):** Zero-hypothesis `r`-pole sharp Weil bound on `Secp256k1.G`. |
| [`Track32.lean#L4381`](Track32.lean#L4381) | `theorem` | `p521_rPole_E1_sharp_weil` | **FRONT A FLAGSHIP (Literal `NIST P-521`):** Zero-hypothesis `r`-pole sharp Weil bound on `p521_G` via `P521UnconditionalECPP.p521_n_prime`. |

### Section 3 — Front B: Multi-Child BIP-32 Independence, Universal XOR-Parity Circuit Floors, & Public-Key / MuSig2 Transport

| Line | Kind | Declaration | Summary |
| :--- | :--- | :--- | :--- |
| [`Track32.lean#L4442`](Track32.lean#L4442) | `lemma` | `boolSign_xor_eq` | Homomorphism `boolSign (xor a b) = boolSign a * boolSign b`. |
| [`Track32.lean#L4447`](Track32.lean#L4447) | `lemma` | `boolSign_finXor` | `r`-fold product identity `boolSign (finXor f) = ∏ j : Fin r, boolSign (f j)`. |
| [`Track32.lean#L4543`](Track32.lean#L4543) | `theorem` | `cofactor_one_hasRPoleCoordBound` | Unconditional discharge of `HasRPoleCoordBound` for BOTH `y` (`C_pole = 4`) and `x` (`C_pole = 3`) from Front A. |
| [`Track32.lean#L4626`](Track32.lean#L4626) | `theorem` | `multichild_sineProd_fourier_le` | Exact `L¹ = 1` product-sine spectrum ceiling `‖zmodFourier (∏_j sineMask_p(f(k + s_j))) α‖ ≤ C_pole · r · √p` for ALL `α`. |
| [`Track32.lean#L4782`](Track32.lean#L4782) | `theorem` | `multichild_raw_xor_fourier_and_opNorm` | Direct unweighted `±1` XOR-parity Fourier bound and `HasOpNormLe ≤ r(1 + z_cnt) + C_pole · r · √p · ((2/π) ln p + 1)^r`. |
| [`Track32.lean#L4947`](Track32.lean#L4947) | `theorem` | `multichild_bip32_xor_master_floors` | **FRONT B MASTER (ALL `r ≥ 1`):** Symbolic weighted Forster / `UPP` / `THR_W` / `MAJ` / `THR_s ∘ THR` floors for ANY `r ≥ 1` via product-sine witness + subset-sum minorant `B_E = μ^r r 2^{r-1} (C_pole √p + 1)`. |
| [`Track32.lean#L5103`](Track32.lean#L5103) | `theorem` | `murogaWeightBound_track32_certs` | All 10 exact kernel-verified integer Muroga certificates `M(s)` (`s ∈ {46, 51, 53, 55, 56, 93, 97, 99, 100, 101}`). |
| [`Track32.lean#L5466`](Track32.lean#L5466) | `theorem` | `secp256k1_and_p521_multichild_independence` | **FRONT B1 FLAGSHIP (Independence):** General `r ≥ 1` smooth & raw `±1` independence + explicit pairwise (`r = 2`) correlations **`< 2^(-124)`** (`secp256k1`) and **`< 2^(-257)`** (`NIST P-521`). |
| [`Track32.lean#L5590`](Track32.lean#L5590) | `theorem` | `secp256k1_multichild_bip32_yParity_floors` | **FRONT B2 FLAGSHIP (`secp256k1` `y_parity`, `r ∈ {2,3,4,8,16,32}`):** Zero-hypothesis concrete exponential & gate floors. |
| [`Track32.lean#L5633`](Track32.lean#L5633) | `theorem` | `secp256k1_multichild_bip32_xLsb_floors` | **FRONT B2 FLAGSHIP (`secp256k1` `LSB(x)`, `r ∈ {2,3,4,8,16,32}`):** Zero-hypothesis concrete exponential & gate floors (`THR_s ∘ THR ≥ 57` at `r = 2`). |
| [`Track32.lean#L5682`](Track32.lean#L5682) | `theorem` | `p521_multichild_bip32_yParity_floors` | **FRONT B2 FLAGSHIP (`NIST P-521` `y_parity`, `r ∈ {2,3,4,8,16,32}`):** Zero-hypothesis concrete exponential & gate floors (`THR_s ∘ THR ≥ 102` at `r = 2, 3`). |
| [`Track32.lean#L5729`](Track32.lean#L5729) | `theorem` | `p521_multichild_bip32_xLsb_floors` | **FRONT B2 FLAGSHIP (`NIST P-521` `LSB(x)`, `r ∈ {2,3,4,8,16,32}`):** Zero-hypothesis concrete exponential & gate floors (`THR_s ∘ THR ≥ 102` at `r = 2, 3`). |
| [`Track32.lean#L5780`](Track32.lean#L5780) | `theorem` | `cofactor_one_multichild_xpub_and_musig2_transport` | Universal bijection-transport theorem lifting any `MultiChildConcreteFloors` verbatim to public-key `xpub` and fixed-coefficient MuSig2/FROST multi-nonce `r`-child XOR. |
| [`Track32.lean#L5886`](Track32.lean#L5886) | `theorem` | `secp256k1_and_p521_multichild_xpub_and_musig2_floors` | **FRONT B3 FLAGSHIP:** Zero-hypothesis transport of ALL 24 `(curve, coord, r)` floor tuples onto literal `secp256k1` and `NIST P-521` public-key `xpub` and MuSig2/FROST multi-nonce domains. |

---

## 4. Verbatim `#print axioms` Audit Output (38/38 Clean)

Captured verbatim from `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 lake env lean --stdin` importing `RhoFloor.Frontier.Track32` (exit code `0`, `0` warnings, `0` errors):

```text
'RhoFloor.Frontier.Track32.ellAlgHom_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.exists_translation_aut' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.shifted_divCoordSum_eq_of_val_sub_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track32.rPoleDeg_eq_four_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.multiPoleLangCharSum_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.multiPoleLangCharSum_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.multiPole_divSum_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.algebraMap_multiPoleDivTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.multiPole_orbit_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.algebraMap_multiPoleOrbitTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.avoidsPolesL_frobAffPt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.multiPoleDivCharSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.multiPoleLangSumSeq_eq_fixPt_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.multiPoleDivCharSum_newton_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.multiPoleDivCharSum_eq_zero_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.exists_multiPole_Lpoly_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.exists_rPole_langRatFn_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.rPole_lang_artinSchreier_affine_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track32.multiPoleLangSumSeq_fence2_twists' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.elliptic_rPole_lang_expSum_sharp_weil_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track32.elliptic_rPole_lang_expSum_sharp_weil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track32.cofactor_one_rPole_E1_sharp_weil' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.secp256k1_rPole_E1_sharp_weil' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.p521_rPole_E1_sharp_weil' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.boolSign_xor_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.boolSign_finXor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.cofactor_one_hasRPoleCoordBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.multichild_sineProd_fourier_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.multichild_raw_xor_fourier_and_opNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track32.multichild_bip32_xor_master_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track32.murogaWeightBound_track32_certs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track32.secp256k1_and_p521_multichild_independence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track32.secp256k1_multichild_bip32_yParity_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track32.secp256k1_multichild_bip32_xLsb_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track32.p521_multichild_bip32_yParity_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track32.p521_multichild_bip32_xLsb_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track32.cofactor_one_multichild_xpub_and_musig2_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track32.secp256k1_and_p521_multichild_xpub_and_musig2_floors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
