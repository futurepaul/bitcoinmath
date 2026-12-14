# Track 39 Brief: Universal All-`(s, k)` Exterior Symplectic Koszul Rigidity (`2ks + 2` vs `2ks`), Arbitrary Constant-Degree-`D` `(2, d - 2)` `MM_n`/`f2MatSq` Collapse, and Cubic × Cubic `Λ³ ∧ Λ³ → Λ⁶` Rigidity

## Mission & Context

Tracks 8, 35, and 36 established exterior symplectic Koszul rigidity over `𝔽₂` one degree at a time:
- Track 8 (`s = 1, k = 2`): `rank(ω) ≥ 6` forces `ω ∧ u = 0 ⇒ u ∈ {0, ω}`.
- Track 35 (all `s ≥ 1`, `k = 2`): sharp `4s + 2` vs `4s` (`𝔽_{2^s}^4`), giving unstructured `(2, 2)` degree-4 `MM_n` collapse.
- Track 36 (all `s ≥ 1`, `k = 3`): sharp `6s + 2` vs `6s` (`𝔽_{2^s}^6`), leaving all higher `k ≥ 4`, arbitrary constant degree `D ≥ 4`, and cubic × cubic (`Λ³ ∧ Λ³ → Λ⁶`) degree-6 syzygies open.

Track 39 resolves all three fronts unconditionally in pure Lean 4 / Mathlib4 (zero heavy shards; pure kernel proofs).

## Three Fronts

### Front A — Universal All-`(s, k)` Exterior Symplectic Koszul Rigidity Dichotomy (`2ks + 2` vs `2ks`)
1. **Master `q`-Fold Theorem `Star(q, m)` (`exterior_qfold_koszul_rigidity_ext_fin`):**
   Over `𝔽₂`, for every `s ≥ 1`, `q ≥ 1`, `m ≥ 0`, every finite-dimensional `E / 𝔽₂` (proved in the coordinate exterior algebra `ExtAlg N` on `𝔽₂^N` — equipped with `CommRing (ExtAlg N)`, `Module (ZMod 2) (ExtAlg N)`, and scalar-multiplication compatibility lemmas `smul_mul_assoc'`, `mul_smul_comm'` rather than an `Algebra (ZMod 2)` instance — and transported to arbitrary finite-dimensional `E` for `q = 1`), and every `ω : Fin s → Alt2FormOn E` with `min_rank(ω) ≥ 2(q + m - 1)s + 2`, the kernel of the `q`-fold wedge map
   `qfoldWedge ω C = ∑_{|I|=q} C_I · ∏_{i ∈ I} ω_i`
   equals the Koszul-trivial subspace `trivQFoldSubmodule q m ω` spanned by Type-1 (`e_I ⊗ (α · ω_a)`, `a ∈ I`) and Type-2 (`e_{J \ {u}} ⊗ (α · ω_u) + e_{J \ {v}} ⊗ (α · ω_v)`, `|J| = q + 1`) generators (`0` when `m < 2`).
2. **All-`(s, k)` Positive Theorem (`q = 1, m = k`):**
   Whenever `min_rank(ω) ≥ 2ks + 2`, every `k`-form syzygy `∑_i ω_i ∧ τ_i = 0` in `Λ^{k+2}(E)` is Koszul-trivial (`τ_i = 0` for `k = 1`; `τ_i = ∑_j A_{ij} ∧ ω_j` with symmetric `A_{ij} = A_{ji} ∈ Λ^{k-2}(E)` for `k ≥ 2`).
3. **Exact `s = 1` All-`k` Alternating Kernel Dimension Formula:**
   At `s = 1`, `rank(ω) ≥ 2k + 2`, `finrank(ker(ω ∧ · : Λ^k → Λ^{k+2})) = ∑_{j=1}^{⌊k/2⌋} (-1)^{j-1} C(dim E, k - 2j)` (via exactness of the symplectic cochain complex `(Λ^*(E), ω ∧ ·)` below degree `r = rank(ω)/2`).
4. **Universal Pointwise-Sharp Galois Obstruction Family `𝔽_{2^s}^{2k}`:**
   For EVERY `s ≥ 1` and EVERY `k ≥ 1`, over `E = (GaloisField 2 s)^{2k} ≅ 𝔽₂^{2ks}` with an `𝔽₂`-basis `(b_0, …, b_{s-1})` of `K = GaloisField 2 s` and nonzero coordinate functional `λ = b.coord 0 : K →ₗ[𝔽₂] 𝔽₂`, let `Ω = ∑_{j=0}^{k-1} X_{2j} ∧ X_{2j+1}` and `Τ = X_0 ∧ X_2 ∧ ⋯ ∧ X_{2k-2}` (`Matrix.detRowAlternating` on the `k` even coordinates). Taking the coordinate components `ω_i = b.coord i ∘ Ω` together with the **dual pairing `τ_i = λ(b_i · Τ)`** (note: naive same-basis coordinates `b.coord i ∘ Τ` fail the syzygy identity already at `s = 3, k = 1`) achieves exact `min_rank = 2ks`, satisfies `∑_i ω_i ∧ τ_i = 0`, and is provably non-Koszul (witnessed on the Lagrangian `k`-tuple `(e_0, e_2, ..., e_{2k-2})`).
5. **Exact Pointwise-Sharp Dichotomy (`2ks + 2` vs `2ks`)** for every `s ≥ 1` and `k ≥ 1`.

### Front B — Arbitrary Constant-Degree-`D` Unstructured `(2, d - 2)` Peeling for `MM_n` & `f2MatSq n`
1. **Exact All-Degree Algebraic Bridge:** For every `p, q ≥ 0`, `f ∈ IsDegLe p`, `g ∈ IsDegLe q`, `f2DerivIter (p + q) (f * g) = wedgeAlt (topForm p f) (topForm q g)`.
2. **Downward All-Degree Koszul Collapse (`D - 2` down to `1`):** Under `min_rank(ω) ≥ 2(D - 2)s* + 2`, any `IsDegLe 3` sum `∑_a q_a · P_a` (`P_a ∈ IsDegLe (D - 2)`) collapses identically on `W₁` to `∑_a L_a · q_a + ∑_a d_a · q_a` (with `L_a, d_a` unique by `linear_quad_sum_unique`) and ZERO cuts on the intermediate `(k - 2)`-form Koszul certificates `A_{ab}`!
3. **Unstructured Constant-Degree-`D` Circuit Collapse & Headlines:**
   Under `IsDeg3OrUnstructured2DProgram D C.program` (every gate satisfies either `IsGoodDeg3Gate` — there exist earlier-wire affine combinations `L₁, L₂` multiplying to the gate output with output, `L₁`, and `L₂` all in `IsDegLe 3` — or an earlier-wire `(2, D - 2)` product with zero rank cap on either operand; note that either branch is permitted regardless of output degree, e.g., a degree-`≤ 3` output can arise from a `≥ 4`-degree factor whose top-degree terms cancel, such as `(1 + a + ab)(a + cd + abcd) = ab + cd + acd` over `𝔽₂`, and because `IsGoodDeg3Gate` is existential over earlier wires, `nonDeg3GateCount C.program ≤ t` counts such a gate if and only if no alternative earlier-wire degree-`≤ 3` factorization exists):
   - `W₂ ≤ 𝔽₂^N` of codimension `≤ (D - 2) * (t * (t + 1) / 2) + 2 * t^2 + t` and a rebuilt program `P'` with the same gate count `m = C.mcSize` whose wires all have degree `≤ 3` **on `W₂`**.
   - `f2MM n` tensor-rank extraction via `degQuotDim 2` (`n - Nat.sqrt (degQuotDim C.program 2 + ((D - 2) * (t * (t + 1) / 2) + 2 * t^2 + t))`).
   - `f2MatSq n` tensor-rank extraction at sharp `5/4 n²` (`n / 2 - Nat.sqrt (...)`, via Track 30/36).

### Front C — Cubic × Cubic Degree-6 Rigidity (`Λ³ ∧ Λ³ → Λ⁶`)
1. **Exact `(3, 3)` Degree-6 Boolean Bridge:** `f2DerivIter 6 (c₁ * c₂) = τ₁ ∧ τ₂`.
2. **Universal `4 ≤ N ≤ 9` Impossibility Wall:** For EVERY `4 ≤ N ≤ 9` and EVERY nonzero `τ ∈ Λ³(𝔽₂^N)`, `2 ≤ finrank(ker(τ ∧ ·))` (non-Koszul cubic syzygy always exists; combinatorial `C(N,3) - C(N,6) ≥ 2` for `4 ≤ N ≤ 8`, and evenness of alternating rank on the 84-dimensional Poincaré pairing `Λ³ × Λ³ → Λ⁹` at `N = 9`; at `N = 3`, `dim Λ³(𝔽₂^3) = 1` so `ker = Λ³` has dim `1` trivially).
3. **Explicit `AG(2, 3)` 4-Dimensional Cartan Subspace on `𝔽₂^9`:** Four linearly independent 3-forms `p₁, p₂, p₃, p₄ ∈ Λ³(𝔽₂^9)` satisfying `p_a ∧ p_b = 0` identically for all `a, b`.
4. **Universal `Λ³ ∧ Λ³ → Λ⁶` Contraction-Rank Rigidity:** If `∀ v ≠ 0, 22 ≤ sympRank(ι_v τ)`, then `τ ∧ u = 0 ⇒ u = 0 ∨ u = τ` (exact `finrank ker = 1`), yielding the degree-6 Boolean corollary `IsDegLe 5 (c₁ * c₂) ⇒ IsDegLe 2 c₂ ∨ IsDegLe 2 (c₁ + c₂)`.
5. **Infinite Non-Vacuity Family:** `τ_m(x, y, z) = λ(det_{𝔽_{2^m}}(x, y, z))` on `(GaloisField 2 m)^3 ≅ 𝔽₂^{3m}`, where `λ = b.coord 0` is a nonzero `𝔽₂`-linear coordinate projection (the proof works for every nonzero `𝔽₂`-linear functional on `𝔽_{2^m}`), satisfies `∀ v ≠ 0, sympRank(ι_v τ_m) = 2m` exactly for every `m ≥ 1` (hence satisfies the rigidity theorem for every `m ≥ 11`, `N = 3m ≥ 33`).

## Honest Scope Boundaries
- Front A is over `𝔽₂` (in char ≠ 2, `ω_i ∧ ω_i ≠ 0` so diagonal symmetric terms are absent and `α_{ij}` is skew-symmetric).
- Front B applies to `IsDeg3OrUnstructured2DProgram D C.program` (every gate takes either the `IsGoodDeg3Gate` branch or the `(2, D - 2)` earlier-wire factorization branch regardless of output degree, with `t = nonDeg3GateCount C.program` counting gates with `¬ IsGoodDeg3Gate`; cubic × cubic gates of degree 6 are outside Front B and analyzed in Front C; finite-size extraction is non-trivial when the total cut budget is `< n²` for `MM_n` or `< (n/2)²` for `f2MatSq n`).
- Front C's general rigidity threshold `min_{v ≠ 0} sympRank(ι_v τ) ≥ 22` is a sufficient condition (empirically `ker_dim = 1` already occurs at `N = 10` and for `coord_0(det)` at `m = 4, N = 12, min_contraction_rank = 8`; the exact minimum contraction rank between `8` and `22` remains an open refinement).
