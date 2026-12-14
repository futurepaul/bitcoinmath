# Track 38 Proof Draft — Beyond Degree Filtration & Unary Bitcoin `secp256k1` / `NIST P-521` `MC` & Full-`B₂` Lower Bounds

This document presents the complete mathematical proofs formalized unconditionally in Lean 4 across `RhoFloor/Frontier/Track38/*.lean` and `RhoFloor/Frontier/Track38.lean`.

---

## Part I — Front A: Beyond Boyar–Find Degree Filtration (`BeyondDegreeCore.lean`)

### 1. Circuit Models & Reduction `B₂ → MC`
- An **`MCCircuit N m`** consists of an `MCProgram N g` (a sequence of `g` 2-input `AND` gates whose inputs are affine linear forms over `𝔽₂` in previous wires and inputs) plus `m` affine linear output forms (`mcSize = g`).
- A full 16-gate **`B2Circuit N m`** allows any of the `16` binary Boolean operations `op : Bool → Bool → Bool` at each gate. Every `B₂` gate is either affine (degree `≤ 1`, 0 nonlinear gates) or quadratic (`a·b ⊕ c_1 a ⊕ c_2 b ⊕ c_0`, 1 nonlinear gate).
- **Exact simulation (`b2Circuit_to_mcCircuit`):** Every `B2Circuit N m` translates wire-for-wire into an `MCCircuit N m` of the **exact same** `mcSize = B.nonlinearGateCount`, preserving exact semantics on all inputs. Thus every lower bound on `MCCircuit.mcSize` transfers identically to `B2Circuit.nonlinearGateCount`.

### 2. Coordinate-Face Filtration (`MC ≥ D + r - 2`, Boyar–Find §3.1 Thm 5)
Let `PolyLe N d` be the `𝔽₂`-subspace of Boolean functions `F2Fun N = (Fin N → Bool) → ZMod 2` spanned by monomials of degree `≤ d`.
- By induction on `g`, wire `N + t` (`0 ≤ t < g`) of an `MCProgram N g` lies in `PolyLe N (t + 2)` (`mcProgram_gate_mem_polyLe`).
- For a coordinate face `F = (base, free)` of dimension `F.dim = |F.free|`, `faceSum F f = ∑_{x ∈ facePoints F} f x` vanishes on `PolyLe N (F.dim - 1)` (`faceSum_eq_zero_of_mem_polyLe`).
- Consequently, on any face `F` with `F.dim ≥ D ≥ 2`, the first `D - 2` AND gates (`t < D - 2`, degree `≤ D - 1`) vanish identically under `faceSum F`. Thus the face-row vector `faceRow F func ∈ (Fin m → ZMod 2)` lies in the `𝔽₂`-span of the remaining `g - (D - 2)` gate output masks, forcing `r ≤ g - (D - 2)`, i.e., **`g ≥ D + r - 2`** (recovering Boyar–Find 2018, *TCS* 720:36–46, §3.1 Theorem 5, DOI `10.1016/j.tcs.2018.02.023`, and its explicit `2n - 3` precedent at `D = n - 1, r = n`).

### 3. Universal Top-Degree `D`-Blade Decomposability at Equality `MC = D + r - 2`
**Theorem (`exists_nonzero_prefix_circuit_of_eq_bound`):** Suppose `C : MCCircuit N m` computes `func` on `P` with `C.mcSize = D + m - 2` (`D ≥ 2, m ≥ 1`). The last `m - 1` gates (`t = D - 1, ..., D + m - 3`) define a linear map `Φ : (Fin m → ZMod 2) → (Fin (m - 1) → ZMod 2)` on output combinations. Since `finrank (Fin m → ZMod 2) = m > m - 1`, `ker Φ ≠ ⊥`, yielding a **nonzero** `c : Fin m → ZMod 2` whose linear combination `∑_j c_j · func_j` depends **only** on the prefix `C'` of the first **`D - 1`** AND gates!

**Theorem (`mcCircuit_topDegree_blade_det`):** For ANY single-output circuit `C' : MCCircuit N 1` with `C'.mcSize ≤ D - 1`:
1. Every `(D + 1)`-face vanishes (`faceSum G (C'.eval · 0) = 0`), since `C'.eval · 0 ∈ PolyLe N D`.
2. There exists a `D × N` matrix `L : Fin D → Fin N → ZMod 2` such that for **every** `D`-face `F` with bijection `e : Fin D ≃ F.free`,
   $$\mathrm{faceSum}(F, C') = \det\bigl(L_{r, e(c)}\bigr)_{r, c \in \mathrm{Fin}\, D} \in \mathbb{F}_2.$$
*Proof sketch (first-gate peeling induction, `mcProgram_affine_topDegree_blade`):* We induct on `g = C'.mcSize` simultaneously over all input widths `N`:
- At `g = 0`, `C'` is affine (linear form plus constant), trivially a `1`-blade modulo `PolyLe N 0`.
- At step `g + 1`, we peel the **first** AND gate (`peelFirstGate P`), whose output is the quadratic `q(x) = L_1(x) · R_1(x) ∈ PolyLe N 2` (product of two affine forms in `x`), and replace its wire by a fresh input variable `t = x_N` to obtain a `g`-AND circuit `P'` on `N + 1` variables `(x, t)`. By the induction hypothesis on `(g, N + 1)`, the output `A'(P'(x, t))` agrees modulo `PolyLe (N + 1) g` with a single `(g + 1)`-blade `linProd M(x, t)`.
  - If column `t` of `M` is identically `0`, then `linProd M(x, q(x))` already lies in `PolyLe N (g + 1)` and substituting the quadratic `q ∈ PolyLe N 2` into the degree-`≤ g` error term lands in `PolyLe N (g + 1)` (`polyLe_subst_quad`, since `t` appears with degree `≤ 1` in every multilinear monomial), so the zero `(g + 2)`-blade works.
  - Otherwise, pick a row `r₀` with `M_{r₀, t} = 1` and add row `r₀` to every other row `r ≠ r₀` having `M_{r, t} = 1` to obtain `M'`. Determinant row-operation invariance over `𝔽₂` (`faceSum_linProd_rowAdd`) gives `linProd M + linProd M' ∈ PolyLe (N + 1) g`, while isolating `t` strictly into row `r₀`. Expanding row `r₀` as `ℓ_{r₀}(x) + t` writes `linProd M'(x, t) = a(x) + t · b(x)`, where `a(x) = ℓ_{r₀}(x) · b(x) ∈ PolyLe N (g + 1)` and `b(x) = ∏_{r ≠ r₀} ℓ_r(x)` is a decomposable `g`-blade in `x` alone. Substituting `t = q(x) = L_1(x) · R_1(x)` turns `t · b(x)` into `L_1(x) · R_1(x) · b(x)`, whose top degree-`(g + 2)` part (dropping constants in `L_1, R_1`) is the single decomposable `(g + 2)`-blade `linProd L` formed by `b(x)` together with the linear parts of `L_1` and `R_1` modulo `PolyLe N (g + 1)`, while the `PolyLe (N + 1) g` error maps into `PolyLe N (g + 1)` via `polyLe_subst_quad`.
Over `𝔽₂`, expanding `linProd L` into monomials and summing over `facePoints F` kills every non-bijective assignment and leaves `∑_{σ ∈ S_D} ∏_r L_{r, e(σ(r))} = det(L_{r, e(c)})`.

### 4. Two Universal Obstructions Beyond `D + r - 2` (`MC, B₂ NL ≥ D + r - 1`)

1. **3-Term Plücker Identity (`plucker_three_term_zero` & `mc_ge_add_sub_one_of_plucker_obstruction`):**
   For any `D × N` matrix `L` over `𝔽₂` (`D ≥ 2`), fix `D - 2` columns `a` and `4` columns `v_0, v_1, v_2, v_3`. Let `minor(p, q) = det(L|_{a, v_p, v_q})`.
   - If the `D - 2` columns `col(a_t)` are linearly dependent, every `minor(p, q) = 0`.
   - If they are linearly independent, they span a `(D - 2)`-dim subspace `W ⊆ 𝔽₂^D`; projecting to the `2`-dim quotient `π : 𝔽₂^D → 𝔽₂^2` gives `minor(p, q) = det[π(v_p), π(v_q)] = π(v_p)_0 π(v_q)_1 + π(v_p)_1 π(v_q)_0`. Direct polynomial expansion in `𝔽₂` (`2 = 0`) yields
     $$\mathrm{minor}(0,1)\mathrm{minor}(2,3) + \mathrm{minor}(0,2)\mathrm{minor}(1,3) + \mathrm{minor}(0,3)\mathrm{minor}(1,2) = 0.$$
   Hence if every nonzero `c` admits valid `D`-faces violating the 3-term Plücker identity (`= 1`), then `C.mcSize ≥ D + m - 1` (and `B.nonlinearGateCount ≥ D + m - 1`).

2. **Hodge-Dual Cross-Matrix `rank ≤ 2` (`hodge_dual_cross_rank_le_two` & `mc_ge_add_sub_one_of_crossDet3_obstruction`):**
   For `D = N - 2` (`N ≥ 4`) and any `(N - 2) × N` matrix `L` over `𝔽₂`, consider `T = mulVecLin L : 𝔽₂^N → 𝔽₂^{N-2}`. By rank–nullity, `dim(ker T) ≥ 2`.
   - If `dim(ker T) ≥ 3`, then `dim(range T) < N - 2`, so every `(N - 2) × (N - 2)` complementary minor `det(L|_{univ \ {i, j}})` is `0`.
   - If `dim(ker T) = 2` with basis `{u, v}`, then `det(L|_{univ \ {i, j}}) = 0` iff there exists a nonzero `w ∈ ker T` with `w_i = w_j = 0`, iff `det([[u_i, v_i], [u_j, v_j]]) = 0`. Over `𝔽₂` this implies the exact equality
     $$\det\bigl(L|_{\mathrm{univ} \setminus \{i, j\}}\bigr) = u_i v_j + v_i u_j.$$
   Therefore every `3 × 3` submatrix of the complementary cross-matrix has `𝔽₂`-rank `≤ 2` and `det3Z2 = 0` (`det3Z2_rank_le_two`).

### 5. Concrete Separations
- **Infinite Sharp Family (`beyondSharpTarget_mc_ge_add_sub_one`, `∀ D ≥ 2, r ≥ 2`):**
  On `N = (D - 2) + 2r` bits, define `F(x, u, v) = (⋀_{t < D-2} x_t) ∧ (u ·_{GF(2^r)} v)`.
  - Every output bit belongs to `PolyLe N D` (`beyondSharpTarget_mem_polyLe`), so Boyar–Find is hard-capped at `D + r - 2`.
  - Fixing `a_t = x_t` and varying `(u_i, v_j)` gives face-row matrix `M_{i,j} = λ(b_i b_j)` for the nonzero `𝔽₂`-linear functional `λ(z) = ∑_k c_k b_k^*(z)`. Because `GF(2^r)` is a field, `M` is nondegenerate of size `r ≥ 2`, hence has an invertible `2 × 2` submatrix (`i_1 ≠ i_2, j_1 ≠ j_2`), giving `val(0,1) = 0` and `val(0,2)val(1,3) + val(0,3)val(1,2) = 1`, violating 3-term Plücker for every nonzero `c`! Thus `MC, B₂ NL ≥ D + r - 1`.
- **Literal Modular Multiplication (`modMul_253_mc_ge_21_on_valid` & `modMul_509_mc_ge_24_on_valid`):**
  For `p = 253` (`n = 8, D = 14, r = 8`) and `p = 509` (`n = 9, D = 16, r = 9`), omitting any bit `a + 2` of `x` and `b + 2` of `y` forces `x, y ≤ 2^n - 1 - 4 < p`, so all `(2n - 2)`-faces lie inside `ValidModMulPair n p`. Pure-kernel `rfl` certificates in `ExteriorCert.lean` verify the packed cross-matrices `S(a, b)`, full `𝔽₂`-rank `n`, and explicit `3 × 3` rank-3 witnesses (`det3Mod2 = 1`) for all `2^n - 1` nonzero `c`, proving `MC, B₂ NL ≥ 21` (`p = 253`, Boyar–Find `20`) and `MC, B₂ NL ≥ 24` (`p = 509`, Boyar–Find `23`).

---

## Part II — Front A: New Modular Multiplication Records (`StripEngine.lean`, `P521Record1053.lean`, `SecpRecord518.lean`)

### 1. Shared Quotient-Strip Reciprocity & Zero-Parity `D`-Loop (`StripEngine.lean`)
For a rectangular face `rectFace n w 0 maskY` (`x < 2^w`, `y ⊆ maskY`), `faceRow` decomposes as `∑_{y ⊆ maskY} strip(y, w)` where `strip(y, w)_b = ∑_{x < 2^w} bit_b((x·y) mod p) ∈ 𝔽₂`.
Partitioning `[0, 2^w)` by quotient `q = ⌊x·y / p⌋` (`0 ≤ q ≤ k = ⌊(2^w - 1)y / p⌋`) splits `strip(y, w)` into `k` full strips on `[0, p)` with starting residues `v_j = (-j·p) mod y` plus 1 partial strip on `[0, lastVal]`. Threshold-crossing reciprocity (`threshold_reciprocity`) expresses each bit `b` via sums `∑_{t=1}^{⌊U/2^b⌋} ⌊(t·2^b + y - 1 - v_j) / y⌋ mod 2`, which we evaluate via the exact top-down zero-parity `D`-vector recurrence (`evalOddD12_sound`).

### 2. Literal `NIST P-521` Record: `MC, B₂ NL ≥ 1,053` (`P521Record1053.lean`)
At `k = 15`, consider the `534`-dim quarter face `x < 2^{519}, y < 2^{15}` (`519 + 15 = 534`).
- For every `y = u · 2^e < 2^{15}` (`u` odd), multiplying by `2^e mod (2^{521} - 1)` is an exact cyclic left rotation by `e` bits (`bitZ2_mul_two_pow_mod_p521`).
- `P521Cert15A/B.lean` certifies `p521Tree15 14 0 = p521QuarterVal15` in pure Core Lean (`rfl`, default recursion/heartbeat budgets).
- Invertibility of the `521 × 521` circulant matrix generated by the `521` cyclic bit-rotations of `p521QuarterVal15` (weight `263`) is proved directly over `𝔽₂` by exhibiting the explicit inverse word `p521RotInvMask15` and certifying `combineRot521Tree p521QuarterVal15 p521RotInvMask15 10 0 = 1` (i.e., `a · a⁻¹ ≡ 1 (mod X^{521} - 1)` in `𝔽₂[X] / (X^{521} - 1)`).
- Every rotated face `p521RotFace15 s` (`s ∈ Fin 521`) has dimension `534` and fixes two consecutive bits of `x` to `0` (forcing `x < 2^{521} - 1 = p`) and `y < 2^{15} < p`, so every point lies in `ValidP521Pair`.
- Applying `mc_ge_of_face_full_span` and `b2_nl_ge_of_face_full_span` yields **`MC ≥ 534 + 521 - 2 = 1,053`** and **`B₂ NL ≥ 1,053`**.

### 3. Literal Bitcoin `secp256k1` Record: `MC, B₂ NL ≥ 518` (`SecpRecord518.lean`)
At `k = 12` (`y < 4,096` for `w = 255`, `y < 2,048` for `w = 254`):
- `SecpCert12A/B.lean` builds certified binary lookup trees `t255_full` (`4,096` strips) and `t254_full` (`2,048` strips) of `secpStripFast12`, whose soundness (`secpStripFast12_sound`) holds unconditionally via `StripEngine.evalOddD12_sound` (high `256 - e` bits) and `lowBitsLoop12_sound` (low `e` bits).
- `secp12_faces_cert` verifies `256` faces (`252` at `w = 255` with `popcount(m) ≥ 9`, `4` at `w = 254` with `popcount(m) ≥ 10`), all having dimension `w + popcount(m) ≥ 264` and lying strictly inside `ValidSecp256k1Pair` (`x < 2^{255} < p`, `y < 4,096 < p`).
- `secp12_inv_cert` verifies an exact `256 × 256` `𝔽₂` left inverse `Inv · M = I_{256}`, yielding **`MC ≥ 264 + 256 - 2 = 518`** and **`B₂ NL ≥ 518`**.

---

## Part III — Front B: Unconditional Arbitrary-Depth `MC`, `B₂`, & `MAJ ∘ XOR` for Literal Unary `secp256k1` & `NIST P-521` Operations (`UnaryFieldMC.lean`)

### 1. Pure-Mathlib4 Quadratic Gauss Sums & Track 18 Elliptic Curve Weil Bounds
- **Quadratic Gauss Sum (`norm_gauss_sq_sum_eq_sqrt`):** For any odd prime `p` and `a, c ∈ ZMod p` with `c ≠ 0`, squaring the modulus of `S = ∑_{x ∈ ZMod p} e((c x^2 + a x) / p)` gives `|S|^2 = ∑_{x, y} e((c(x-y)(x+y) + a(x-y))/p) = ∑_d e((c d^2 + a d)/p) ∑_y e(2 c d y / p) = p` (since `2 c ≠ 0` kills all `d ≠ 0`), hence **`|S| = √p`**.
- **2-Term Riesz–Weil / Lyapunov Bridge (`Track34`):** Combining `Track34`'s exact 2-term Lyapunov weights (`λ₂ = 1323/1000`, `Cw₂ = 263/200`, giving `secpL1_2term = (21503/10000) · 2^{103}` and `p521L1_2term = (500001/300000) · (263/200) · (6177/6250) · 2^{210}`) with the Gauss sum (`|S| = √p`) or Track 18's unconditional sharp Weil bounds on literal `secp256k1` and `NIST P-521` (`P521UnconditionalWeil`, `≤ 3√p` / `≤ 4√p`) bounds the Walsh correlation of every affine linear combination over `[0, 2^m)` (`m = 255` for `secp256k1`, `m = 520` for `NIST P-521`).

### 2. Tiny-Band Lemma for Literal `bit_255` on Bitcoin `secp256k1`
On `NIST P-521` (`p = 2^{521} - 1`), the threshold `2^{520}` is exact (`y ≥ 2^{520} ↔ 2y > p`). On Bitcoin `secp256k1` (`p = 2^{256} - 2^{32} - 977`), `p/2 < 2^{255}` leaves a tiny band `p/2 < y < 2^{255}` of width `(2^{32} + 977)/2` where `sin(2π y / p)` disagrees in sign with `bit_255(y)`.
- **Pointwise Band Bound (`secp_bit255_band_sin_le`):** For every `y` with `p < 2y < 2^{256}`, `0 < 2y - p < 2^{32} + 977`, so `|sin(2π y / p)| = sin(π(2y - p)/p) ≤ 4(2^{32} + 977)/p ≤ 2^{-220}`.
- Summing over all inputs adds at most `2^{256} · 2^{-220} = 2^{36}` to the weighted sum — over `190` bits below the main signal `2^{255}` — completely absorbed by `10^{-6}` rational slack for **all three** unary families (`x²`, `QR_p √y`, and forward `lift_x`)!

### 3. Single-Bit Flagships (`MC`, `B₂`, & `MAJ ∘ XOR`)
Via `Track33Core`'s `mc_lower_of_weighted_minorant` and `UnaryFieldMC.lean`'s `maj_poly1_lower_of_weighted_minorant` / `paired_sine_master_mc_and_maj` (with exact `1/2` sign-weighting on total squaring and exact `1/4` paired-sine weighting with **promise-masked real targets** `0 : ℝ` off the promise domain for `QR_p` square roots and elliptic decompression, so arbitrary circuit behavior is allowed outside the promise domain for `MC`, `B₂`, and `MAJ ∘ XOR` alike):
- **Unary Modular Squaring `x ↦ x² mod p`** (total on `Fin 255 → Bool` / `Fin 520 → Bool`, LSB `bit 0` & literal MSB `bit 255`/`bit 520`):
  - `secp256k1`: `MC, B₂ NL ≥ 22`, `MAJ ∘ XOR ≥ 3,900,000`.
  - `NIST P-521`: `MC, B₂ NL ≥ 47`, `MAJ ∘ XOR ≥ 180,000,000,000,000`.
- **Unary `QR_p` Modular Square Root** (`y ↦ bit_{255/520}(\text{even-}\sqrt{y})` & `y ↦ \text{LSB}(\text{small-}\sqrt{y})`, promise-only on nonzero quadratic residues `y < 2^m` via the exact `2`-to-`1` squaring bijection `x ↦ x²` on `𝔽_p^\times`):
  - `secp256k1`: `MC, B₂ NL ≥ 21`, promise-only `MAJ ∘ XOR ≥ 1,900,000`.
  - `NIST P-521`: `MC, B₂ NL ≥ 46`, promise-only `MAJ ∘ XOR ≥ 90,000,000,000,000`.
- **Literal Forward BIP-340 `lift_x` (`y² = x³ + 7 mod secp_p`) & `NIST P-521` Point Decompression (`y² = x³ - 3x + b_{521} mod P-521`)** (`x ↦ bit_{255/520}(y_{\text{even}}(x))` & `x ↦ \text{LSB}(y_{\text{small}}(x))`, promise-only on valid `x < 2^m` with `y ≠ 0`):
  - `secp256k1`: `MC, B₂ NL ≥ 19`, promise-only `MAJ ∘ XOR ≥ 480,000`.
  - `NIST P-521`: `MC, B₂ NL ≥ 44`, promise-only `MAJ ∘ XOR ≥ 22,000,000,000,000`.

### 4. Multi-Output & Canonical Full-Width Unary Squaring (`MC, B₂ NL ≥ 32` & `≥ 95`)
For the low `d` output bits of `x ↦ x² mod p` on `x ∈ [0, 2^m)`:
- **Direct Affine-Independence (`mc_ge_d_of_indep_mod_aff`):** If every nonzero output combination `v ∈ {0,1}^d \ {0}` and every input mask `u` satisfies `|∑_{x < 2^m} (-1)^{⟨u,x⟩ + ⟨v, f(x)⟩}| < 2^m`, then no nonzero linear combination of the `d` outputs is affine over `𝔽₂`, so the `d` outputs are linearly independent modulo affine functions and therefore require **`MC, B₂ NL ≥ d`**!
- Covering `[0, p)` by `Q` full blocks of width `2^d` satisfying the exact block-overshoot identity **`Q · 2^d = p + gap`** (`secp256k1`: `d = 32, Q = 2^{224} - 1, gap = 977` and `d = 27, Q = 2^{229} - 2^5, gap = 977`; `NIST P-521`: `d = 95, Q = 2^{426}, gap = 1` and `d = 88, Q = 2^{433}, gap = 1`) and subtracting the `gap`-element overshoot `[p, Q · 2^d)` yields strict `< 2^m` (direct) and `≤ 2^{m - 3}` (Track 25 sharing) correlation bounds, proving:
  - **Bitcoin `secp256k1` (`d = 32` low bits & full-width canonical `0 ≤ x < p`):** **`MC, B₂ NL ≥ 32`** (plus Track 25 bias-sharing at `d = 27, m_bias = 3`: **`MC, B₂ NL ≥ 30`**, strictly beyond output rank `27`).
  - **`NIST P-521` (`d = 95` low bits & full-width canonical `0 ≤ x < p`):** **`MC, B₂ NL ≥ 95`** (plus Track 25 bias-sharing at `d = 88, m_bias = 3`: **`MC, B₂ NL ≥ 91`**, strictly beyond output rank `88`).
- **Canonical Full-Width Lifting (`restrictLastFalseProj`):** Restricting the MSB input bit `x_{255} = 0` (`secp256k1`) or `x_{520} = 0` (`P-521`) and projecting onto the `d` low output bits uses **0 extra AND gates**, lifting `MC, B₂ NL ≥ 32` (`secp256k1`) and `≥ 95` (`P-521`) directly to any circuit computing full-width `x ↦ x² mod p` on all canonical inputs `0 ≤ x < p`!

---

## Attribution & Precedents
- **Boyar–Find (2018):** J. Boyar & M. G. Find, *The multiplicative complexity of vector valued Boolean functions*, Theoretical Computer Science 720:36–46, §3.1 Theorem 5 (DOI `10.1016/j.tcs.2018.02.023`), establishing the `D + r - 2` repeated-degree quotient-rank bound and its explicit `2n - 3` precedent.
- **Sibling exterior-obstruction discovery:** `cave-math/geometry/product/README.md` starting at commit `1baba66` (after `a6ccaa8`), together with Track 28's strip-reciprocity baseline (`1,052` / `515`).
- **Analytic & exponential-sum infrastructure:** `RhoFloor.WeilCharSumEngine`, `RhoFloor.Frontier.Track18` (`P521UnconditionalWeil`), `Track25` (`sharing_mcCircuit_ge_d_add_m`), `Track33Core`, and `Track34`.
