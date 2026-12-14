# Track 40 Proof Draft: Unconditional Pure-Kernel Proofs for `MC(IsDivAlg4) ≥ 9`, `MC(GF(16)) = 9`, `MC(CycMul₅) = 10`, `MC(CycMul₃) = 4`, `MC(nonbilin_bent4) = 8`, `MC(CycMul_{2^k}) = MC(TruncMul_{2^k})`, and `det₃` Trace Slices

This document presents the complete mathematical architecture behind the Lean 4 formalization in `Track40Core.lean`, `Track40DivAlg.lean`, and `Track40.lean`. Every claim below is formalized unconditionally in Lean 4 without external solvers or unverified assumptions.

---

## 1. Circuit Models and Quadratic Polar Equivalence (`Track40Core.lean`)

### 1.1 Circuit Definitions
- **`MCCircuit n m`**: A straight-line program of `g = mcSize` binary `AND` gates over `𝔽₂`, where gate `t` computes `L_t(x, w_0, ..., w_{t-1}) · R_t(x, w_0, ..., w_{t-1})` for arbitrary affine forms `L_t, R_t`, followed by `m` affine output combinations. No restriction on multiplicative depth is imposed.
- **`B2Circuit n m`**: A straight-line circuit over the full 16-gate binary basis `B₂` (every 2-input Boolean function `{0, 1}² → {0, 1}` given by a 4-bit truth table), where `nlCount` counts only the 8 nonlinear gates (`deg = 2`, i.e., `a + b + c + d = 1` in `𝔽₂`).
- **`b2Circuit_to_mcCircuit`**: Every `B2Circuit n m` translates deterministically into an `MCCircuit n m` computing the exact same map with `C'.mcSize = C.nlCount`, because every nonlinear 2-input Boolean gate has the unique ANF `(u + α)(v + β) + γ` (1 `AND` gate) and every linear gate is affine (0 `AND` gates). Thus every unrestricted `MCCircuit` lower bound automatically transfers to `B2Circuit.nlCount`.
- **`HasDepth1QMC F k`**: Existence of an `MCCircuit` of size `k` whose `k` `AND` gates take only affine functions of the primary inputs `x` (multiplicative depth 1).

### 1.2 Polar Matrix & Depth-1 Equivalence
For any `f : 𝔽₂ⁿ → 𝔽₂`, define its polar form `B_f(u, v) = f(u + v) + f(u) + f(v) + f(0)` and symmetric alternating matrix `(polarMat f)_{i,j} = B_f(e_i, e_j)` with `quadRank f := rank(polarMat f)`.
- **`biasSum_sq_eq_of_full_quadRank`** (Weyl squaring): For any quadratic `f : 𝔽₂ⁿ → 𝔽₂`,
  `(∑_x (-1)^{f(x)})² = ∑_h ∑_x (-1)^{f(x+h) + f(x)} = 2^n · ∑_{h ∈ ker(polarMat f)} (-1)^{f(h) + f(0)}`.
  In particular, if `quadRank f = n` (a bent quadratic function), then `ker(polarMat f) = {0}` and `|biasSum f| = 2^{n/2}` (for `n = 8`, `|biasSum f| = 16`).
- **`hasDepth1QMC_iff_polarMat_span`**: For any quadratic map `F : Fin m → BFun n`, `HasDepth1QMC F k` holds if and only if there exist `k` pairs `(u_t, v_t) ∈ (𝔽₂ⁿ)²` such that `polarMat (F j) ∈ span{wedgeMat u_t v_t : t < k}` for all `j`, where `wedgeMat u v = u vᵀ + v uᵀ` has rank `≤ 2`.

---

## 2. Bent Slack-4 Rigidity at `n = 8, d ≥ 3` (`Track40Core.lean`)

Let `F : Fin d → BFun 8` (`d ≥ 3`) be a bent quadratic map — meaning every nonzero linear combination `c · F` (`c ∈ 𝔽₂ᵈ \ {0}`) is quadratic with `quadRank (c · F) = 8` (equivalently `|biasSum (c · F)| = 16`).

### 2.1 Helper-Terminal Decomposition & Backward-Expansion DP
Suppose an unrestricted arbitrary-depth circuit `C` of size `s` computes `F`. By row-reducing the `d × s` output-gate incidence matrix (the Boyar–Peralta–Turan / Mirwald–Schnorr basis elimination), `d` of the `s` gates can be put in echelon pivot positions, leaving `h = s - d` **helper gates** `H_0, ..., H_{h-1}` and `d` **terminal gates** `T_0, ..., T_{d-1}` such that each linear combination `c · F` depends linearly on the subset of terminal gates indexed by `c` plus an affine combination of helper gates and inputs.

Using the Fourier-collapse identity on a single `AND` gate `L · R`:
`(-1)^{L · R} = ½ (1 + (-1)^L + (-1)^R - (-1)^{L+R})`,
expanding a circuit backward from the last gate down to primary inputs bounds `2^h · 2^n / |biasSum(c · F)|` via an exact bitwise dynamic program `dpEval`:
- At step `j`, if gate `j` has helper-dependency masks `(u_j, v_j) ∈ (𝔽₂ʲ)²`:
  - `dpStep(j, u_j, v_j, prev)(s) = 2 · prev(lo)` if bit `j` of `s` is `0`,
  - `dpStep(j, u_j, v_j, prev)(s) = prev(lo) + prev(lo ⊕ u_j) + prev(lo ⊕ v_j) + prev(lo ⊕ u_j ⊕ v_j)` if bit `j` of `s` is `1`.
- Because `dpStep` depends only on the subspace `span{u_j, v_j} ≤ 𝔽₂ʲ`, canonicalizing each `(u_j, v_j)` via `canonPair` collapses ALL `h = 3` helper topologies to `1 × 2 × 5 = 10` cases and ALL `h = 4` helper topologies to `1 × 2 × 5 × 15 = 150` cases!

### 2.2 Exact Pure-Kernel Classification
1. **Impossibility of `h ≤ 3` (`bent8_mc_ge_d_add_4`):**
   For `h = 3`, a single bent output already forces `256 ≤ d3[c] + d3[c⊕u_T] + d3[c⊕v_T] + d3[c⊕u_T⊕v_T]`. Exhaustive kernel check over all `10 × 8³` tuples proves this inequality holds **uniquely** for the depth-1 topology `(0, 0), (0, 0)` with `c = 7, u_T = v_T = 0`. Hence two distinct bent terminal gates would share the exact same helper mask `c = 7`, so their sum cancels all 3 helpers (`c ⊕ c = 0`), collapsing the sum to a single rank-`≤ 4` pair of wedges — contradicting polar rank `8`! Thus **`MC(F) ≥ d + 4`** for every `d ≥ 2` (and in fact `d ≥ 3` in our rigidity pipeline).
2. **Exact Classification of All 150 Topologies at `h = 4` (`bent8_slack4_rigidity`, `bent8_slack4_b2_rigidity`):**
   With `d ≥ 3`, pick 3 linearly independent bent outputs (forming 7 nonzero bent combinations in a 3D subspace). Their 3 terminal cosets `(A, B, C)` must form a `(t₁, t₂)`-triangle in the `dp4` graph (`sum_A ≥ 512`, `sum_{A ⊕ B} ≥ 1024`, etc.). Pure-kernel `decide` over all `150` canonical topologies proves:
   - **134 topologies** have ZERO `(t₁, t₂)`-triangles (`h4_m4_non_surviving_noTriangle`).
   - **4 surviving `dim = 2` topologies** (`(1,2),(1,4),(2,4)` at helper `k = 3`, and `(1,2)` at `k = 2`) force every triangle-participating terminal coset to satisfy `allTriCosetsDepth1`: purely depth-1 terminals (`u_T = v_T = 0`) and bit `k` constraints that force the unique nonlinear helper to cancel cleanly into a rank-2 wedge contribution (`nested_depth2_all_variants`).
   - **11 surviving `dim = 1` topologies** have at most one helper with one linear-only input (`v_k = 0`), where `deg2_product_polar_rank_le_2` and `strict_bias_colliding_rank_le_2` collapse the nonlinear gate's quadratic polar matrix to a single wedge `wedgeMat` of rank `≤ 2`.
   - **1 surviving `dim = 0` topology** (`(0,0),(0,0),(0,0)`) is already pure depth-1.
   Consequently, EVERY `MCCircuit` with `mcSize ≤ d + 4` (and EVERY `B2Circuit` with `nlCount ≤ d + 4`) yields **`HasDepth1QMC F (d + 4)`**!

---

## 3. Universal `MC ≥ 9` for All 4D Binary Division Algebras & Exact `MC(GF(16)) = 9` (`Track40DivAlg.lean`)

Let `M : Fin 4 → M₄(𝔽₂)` satisfy `IsDivAlg4 M`: for every nonzero `c ∈ 𝔽₂⁴`, `∑_k c_k M_k ∈ GL₄(𝔽₂)`. The corresponding bilinear map `bilinMap M : Fin 4 → BFun 8` has block-skew polar matrices
`polarMat (c · bilinMap M) = [[0, A_c], [A_cᵀ, 0]]`, where `A_c = ∑_k c_k M_k` is invertible, so `quadRank = 8` for all 15 nonzero `c`.

Suppose for contradiction that `MC(bilinMap M) ≤ 8`. By `bent8_slack4_rigidity` (`d = 4`, `4 + 4 = 8`), `HasDepth1QMC (bilinMap M) 8` holds, so the 4D subspace `V = span{polarMat (bilinMap M j)} ⊂ Alt₈(𝔽₂)` lies inside `span{W_0, ..., W_7}` for 8 rank-`≤ 2` wedges `W_t = wedgeMat u_t v_t`.

### 3.1 `[8, 4, 4]` Hamming Code `H₈` Structure (`code_8_4_4_equiv_H8`)
Because every nonzero element of `V` has rank `8` and each `W_t` has rank `≤ 2`, every nonzero codeword `λ ∈ 𝔽₂⁸` with `∑_t λ_t W_t ∈ V` must have Hamming weight `wt(λ) ≥ 4` (subadditivity of matrix rank). Thus the 4D coefficient code `C ⊂ 𝔽₂⁸` is a binary `[8, 4, 4]` linear code. We prove unconditionally (`code_8_4_4_equiv_H8`) that every `[8, 4, 4]` binary code is permutation-equivalent to the extended Hamming code `H₈` (`[0xFF, 0xAA, 0xCC, 0xF0]`).

Moreover, `H₈` is self-dual (`H₈^⊥ = H₈`), and the block-zero diagonal conditions (`UL = 0`, `LR = 0` on every `W ∈ V`, reflecting the bilinearity of `bilinMap M` — equivalently the two canonical 4D Lagrangian subspaces `𝔽₂⁴ × {0}` and `{0} × 𝔽₂⁴`!) force BOTH `4×4` diagonal alternating blocks `W_t^{LL}, W_t^{RR}` (`t = 0..7`) to be orthogonal to `H₈`, hence themselves codewords of `H₈` — i.e., **affine maps `𝔽₂³ → Alt₄(𝔽₂)`** (`orth_H8_affine`)!

### 3.2 Pure-Algebraic Klein-Quadric Dichotomy (`klein_quadric_dichotomy`)
Every wedge `W_t = (a_t, b_t) ∧ (c_t, d_t)` (`a_t, b_t, c_t, d_t ∈ 𝔽₂⁴`) satisfies the Plücker/Pfaffian constraint: its `4×4` upper-left block `a_t ∧ c_t` and lower-right block `b_t ∧ d_t` lie in the **Klein quadric** `{X ∈ Alt₄(𝔽₂) : rk(X) ≤ 2}` (the zero locus of the quadratic Pfaffian `pf₄(X) = X₀₁ X₂₃ + X₀₂ X₁₃ + X₀₃ X₁₂ = 0`).

In `klein_quadric_dichotomy`, we classify ALL affine 3-spaces `L : 𝔽₂³ → {X ∈ Alt₄(𝔽₂) : rk(X) ≤ 2}` completely algebraically (without brute-forcing `64^4` maps!):
- **Case 0 (`Rank-1` / degenerate):** `L` factors through a rank-`≤ 1` affine map (all image matrices share a common 1D or 2D kernel/span constraint such that `b_t ∧ d_t` or `a_t ∧ c_t` collapses across `H₈`).
- **Case 1 (`Type I` / α-plane):** Every `L(z)` contains a fixed 1D line `ℓ` (up to `GL₄(𝔽₂)`, `L(z) = e₀ ∧ φ(z)` for an affine map `φ : 𝔽₂³ → 𝔽₂⁴`).
- **Case 2 (`Type II` / β-plane):** Every `L(z)` is supported inside a fixed 3D hyperplane `H ⊂ 𝔽₂⁴` (up to `GL₄(𝔽₂)`, supported on coordinates `{0, 1, 2}`).

Since `a_t ∧ c_t` and `b_t ∧ d_t` are BOTH affine maps `𝔽₂³ → {pf₄ = 0}`, and `Type II` is dual to `Type I` under the symplectic duality / transposition swap, every candidate 8-wedge representation falls into one of:
1. **`rank1_H8_contradiction`:** Whenever one side is degenerate/rank-1, a fixed nonzero vector lies in the kernel of a weight-8 or weight-4 combination of the cross-blocks `A_c`, contradicting `IsDivAlg4 M`.
2. **`type1_type1_H8_contradiction`:** When both sides are nondegenerate `Type I` (with fixed lines `e₀` on left and `e₀'` on right), the **`type1_plane_lemma_std`** forces every cross-block matrix `a_t d_tᵀ + c_t b_tᵀ` to map a canonical 2D plane into a fixed target, and testing the **3 fixed planes `P₀, P₁, P₂`** kills all `2^{12} = 4,096` remaining bilinear parameter assignments — yielding a rank-deficient nonzero linear combination in `V`, contradicting `IsDivAlg4 M`!

Thus **`qmc_divAlg4_ge_9`**, **`mc_divAlg4_ge_9`**, and **`b2_nl_divAlg4_ge_9`** hold for EVERY 4D binary division algebra!

### 3.3 Exact `MC(GF(16)) = 9` & Non-Bilinear Tightness Witness `nonbilin_bent4`
- **`isIrred4_isDivAlg4`**: Every irreducible quartic polynomial `p` over `𝔽₂` (`x⁴+x+1`, `x⁴+x³+1`, `x⁴+x³+x²+x+1`) defines a field `GF(16)` satisfying `IsDivAlg4`, so `MC(polyMul4 p) ≥ 9` and `B2.nlCount(polyMul4 p) ≥ 9`.
- **`mc_gf16_poly_le_9`**: The 9 separated bilinear Karatsuba gates (`a₀b₀, a₁b₁, (a₀+a₁)(b₀+b₁), a₂b₂, a₃b₃, (a₂+a₃)(b₂+b₃), (a₀+a₂)(b₀+b₂), (a₁+a₃)(b₁+b₃), (a₀+a₁+a₂+a₃)(b₀+b₁+b₂+b₃)`) span all 7 product coefficients `c₀..c₆`, hence `polyMul4 p` for EVERY quartic `p`. This gives exact **`MC(GF(16)) = qMC(GF(16)) = B2.nlCount(GF(16)) = 9`** (independently recovering and generalizing the exact `MC(GF(16)) = 9` bound, e.g., Obuchi / Cenk–Özbudak, unconditionally inside the Lean 4 kernel).
- **`nonbilin_bent4`**: Combining 8 explicit non-separated wedges `(nonbilinU t, nonbilinV t)` in `𝔽₂⁸` via the `H₈` parity-check matrix `[0xFF, 0xAA, 0xCC, 0xF0]` yields a 4-output bent quadratic map with:
  - `nonbilin_bent4_qmc_le_8`: `HasDepth1QMC nonbilin_bent4 8` (exact 8-AND upper bound).
  - `nonbilin_bent4_all_rk8` + `nonbilin_bent4_mc_ge_8`: all 15 nonzero combinations have polar rank `8` (verified via 15 explicit `8×8` inverse matrices `nonbilinInvRows`), so `MC(nonbilin_bent4) ≥ 8` by `bent8_mc_ge_d_add_4`.
  - `nonbilin_bent4_no_lagrangian`: verified via 255 explicit witness vectors `nonbilinWitness` that NO 4D subspace `L ≤ 𝔽₂⁸` is simultaneously totally isotropic for all 4 polar forms (in fact the maximum common isotropic dimension is `3`). This proves that the common-Lagrangian/bilinearity structure of division algebras is **mathematically indispensable** for the jump from `8` to `9`!

---

## 4. Direct-Sum `AND` Splitting, Odd-`n` CRT, and Exact `MC(CycMul₅) = 10`, `MC(CycMul₃) = 4` (`Track40.lean`)

### 4.1 Linear-Map Invariance (`mc_linCompose_le`, `qmc_linCompose_le`)
For any input linear map `M : 𝔽₂^{n×n'}` and output linear map `O : 𝔽₂^{m'×m}`, pulling back every gate affine form via `mcAffineSubstLin M` and taking output linear combinations `mcAffineLinComb (O j')` preserves `mcSize` and depth-1 structure identically.

### 4.2 Exact Direct-Sum `AND` Splitting (`mc_and_directSum_ge`, `mc_and_directSum_le`)
Let `andDirectSum g : Fin (m + 1) → BFun (n + 2)` compute `(z₀ · z₁ ; g(z₂, ..., z_{n+1}))`.
In `mcProgram_kill_first2`, scan the gates of any unrestricted circuit `P : MCProgram (n + 2) g` in topological order:
- **Case 0 (no gate depends on `z₀` or `z₁`):** Every gate wire is a function of `x = (z₂, ..., z_{n+1})` alone, so output `0` is affine in `(z₀, z₁)`, contradicting `z₀ · z₁` (since `0 + 0 + 0 + 1 = 1 ≠ 0` over `𝔽₂`).
- **Case 1 (first gate `t` touching `{z₀, z₁}`):** One of its affine inputs `L` has coefficient `1` on `z₀` (or `z₁`). Setting that variable equal to the remaining affine form of `L` in `(x, w_0, ..., w_{t-1})` and the other variable to `0` forces gate `t` identically to `0`, eliminating gate `t` and rewriting all subsequent gates via `mcAffineCompose` into a circuit `C'` of size `mcSize - 1` computing `g(x)` identically!
Matching the trivial `+1`-gate upper bound (`mc_and_directSum_le`), we obtain exact **`MC((z₀ · z₁) ⊕ g) = 1 + MC(g)`** for ALL `g` and arbitrary-depth circuits!

### 4.3 General Odd-`n` CRT Ring Isomorphism (`mc_cycMul_odd_ge`, `mc_cycMul_odd_le`)
For any odd `n = 2k + 1` (`m = 2k`), `gcd(x + 1, 1 + x + ⋯ + x^{2k}) = 1` over `𝔽₂[x]` because `(1 + x + ⋯ + x^{2k})(1) = 2k + 1 ≡ 1 (mod 2)`. Explicitly, the CRT ring isomorphism
`Φ : 𝔽₂[x]/(x^{2k+1} - 1) ≅ 𝔽₂ × 𝔽₂[x]/(1 + x + ⋯ + x^{2k})`
is given by:
- Forward projection: `a ↦ (u_a ; v_a)` where `u_a = ∑_{i=0}^{2k} a_i` and `v_{a,i} = a_i + a_{2k}` (`i < 2k`).
- Inverse lift: `(u_a ; v_a) ↦ a` where `a_{2k} = u_a + ∑_{i=0}^{2k-1} v_{a,i}` and `a_i = v_{a,i} + a_{2k}` (using `∑_{i=0}^{2k-1} a_{2k} = 2k · a_{2k} = 0` in `𝔽₂`!).

The ring identity `crt_mul_ring_identity` proves both components directly via elementary finite sums, yielding explicit linear matrices `(crtLiftMat k, crtProjOutMat k)` and `(crtProjInMat k, crtLiftOutMat k)` establishing:
- `linCompose (crtLiftMat k) (crtProjOutMat k) (cycMul (2k + 1)) = andDirectSum (cycQuotMul (2k))`,
- `linCompose (crtProjInMat k) (crtLiftOutMat k) (andDirectSum (cycQuotMul (2k))) = cycMul (2k + 1)`.

Combining with `mc_linCompose_le` and `mc_and_directSum_ge`/`le`:
- **`k = 2` (`n = 5`):** `cycQuotMul 4 = polyMul4 ![1, 1, 1, 1]` (`GF(16)` with exact `MC = qMC = 9`) ⇒ **`MC(CycMul₅) = qMC(CycMul₅) = B2.nlCount(CycMul₅) = 10`**!
- **`k = 1` (`n = 3`):** `cycQuotMul 2 = GF(4)`. All 3 nonzero linear combinations of `GF(4)` have polar rank `4`, whereas any `≤ 2`-gate circuit with 2 outputs admits a nonzero output combination cancelling gate 2 (leaving polar rank `≤ 2 < 4`), giving exact **`MC(GF(4)) = 3`** (matching 3-AND Karatsuba) ⇒ **`MC(CycMul₃) = qMC(CycMul₃) = B2.nlCount(CycMul₃) = 4`**!

---

## 5. General `2^k` Cyclic–Truncated Equivalence (`Track40.lean`)

In characteristic `2`, `(y + 1)^{2^k} = y^{2^k} + 1` (by `choose_two_pow_eq_zero`: `C(2^k, s) ≡ 0 (mod 2)` for all `0 < s < 2^k`, proved from scratch via Vandermonde convolution `nat_choose_add_eq`). Hence substituting `x = y + 1` induces an **involutive ring isomorphism**
`𝔽₂[x]/(x^{2^k} - 1) ≅ 𝔽₂[y]/(y^{2^k})`
represented on coefficient vectors by the upper-triangular binary Pascal matrix `(pascalMat k)_{i,j} = C(j, i) mod 2`:
1. **`pascalMat_sq_eq_one`**: `(P_k²)_{i,j} = ∑_{r=i}^j C(r, i) C(j, r) = C(j, i) · 2^{j-i} ≡ δ_{i,j} (mod 2)`.
2. **`choose_mod_two_pow_eq`**: For `r < 2^k`, `C(u + v, r) ≡ C((u + v) % 2^k, r) (mod 2)`.
3. **`pascal_cycMul_eq_truncMul` & `pascal_truncMul_eq_cycMul`**: Combining Vandermonde with `choose_mod_two_pow_eq` and `P_k² = I`, `P_k · CycMul_{2^k}(P_k a, P_k b) = TruncMul_{2^k}(a, b)` and symmetrically `P_k · TruncMul_{2^k}(P_k a, P_k b) = CycMul_{2^k}(a, b)`.
4. **`mc_cycMul_pow2_iff_truncMul` & `qmc_cycMul_pow2_iff_truncMul`**: Unrestricted `MC(CycMul_{2^k}) = MC(TruncMul_{2^k})` and depth-1 `qMC(CycMul_{2^k}) = qMC(TruncMul_{2^k})` identically for EVERY `k : ℕ`!

---

## 6. Explicit 7-AND Circuits for Both Trace Hyperplanes of `det₃` (`Track40.lean`)

Let `A = [[a, b, c], [d, e, f], [g, h, i]]` over `𝔽₂`. Expanding along the bottom row `(g, h, i)` and sharing the 6 gates
- `g₀ = b · d`, `g₁ = c · (d + e + f)`, `g₂ = (b + c) · (d + f)`, `g₃ = (a + b + c) · f`,
- `g₄ = g · (g₀ + g₁ + g₂) = g · (b f + c e)`,
- `g₅ = h · (g₀ + g₂ + g₃) = h · (a f + c d)`,
leaves only the `i`-cofactor `i · (a e + b d)`:
- On the **trace-0 hyperplane** `i = a + e`: since `a e (a + e) = a² e + a e² = a e + a e = 0` in `𝔽₂`, the cofactor collapses to `(a + e) · (b d) = (a + e) · g₀` (1 extra gate `g₆` ⇒ **7 ANDs total**, `mc_det3_tr0_le_7`).
- On the **trace-1 hyperplane** `i = a + e + 1`: `a e (a + e + 1) = a e`, while `(a + e + 1) · a = a² + a e + a = a e` in `𝔽₂`! Thus `(a + e + 1)(a e + b d) = (a + e + 1)(g₀ + a)` (1 extra gate `g₆` ⇒ **7 ANDs total**, `mc_det3_rk3_tr1_le_7`)!

---

## 7. References & Provenance
- **Track 13 (`RhoFloor/Frontier/Track13.lean`):** Analytic Pfaffian proof of `MC(TruncMul₄) = MC(CycMul₄) = 8`.
- **Track 15 (`RhoFloor/Frontier/Track15.lean`):** 5-way penultimate-gate kernel dichotomy proving `7 ≤ MC(det₃) ≤ 8`, exact `MC(det₃|_{a=0}) = 6`, and `MC(TruncMul_{n+1}) ≥ MC(TruncMul_n) + 2` (`10 ≤ MC(TruncMul₅) ≤ 11`).
- **J. Boyar, R. Peralta, D. Pochuev (2000) / R. Mirwald, C.-P. Schnorr (1992):** Multiplicative complexity of quadratic Boolean functions, polar-rank lower bounds, and affine basis elimination.
- **K. Nyberg (1991):** Maximum dimension `d ≤ n / 2` for vectorial bent functions `𝔽₂ⁿ → 𝔽₂ᵈ` (explaining why `(n = 8, d = 4)` is the extremal bent dimension attained by `GF(16)` and `nonbilin_bent4`).
- **M. Cenk, F. Özbudak (2010) / S. Winograd (1977) / C. M. Fiduccia, Y. Zalcstein (1977):** Bilinear complexity of polynomial multiplication modulo `x^n` and irreducible polynomials over `𝔽₂` (in particular bilinear rank `9` for `GF(16)` and `11` for `TruncMul₅`).
- **T. Obuchi (2024) / Boyar–Peralta literature on `GF(2^n)`:** Exact unrestricted multiplicative complexity `MC(GF(16)) = 9` (here generalized to ALL 4D binary division algebras, including non-associative ones, and full `B₂` nonlinear gate count, unconditionally inside the Lean 4 kernel).
