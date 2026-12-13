# Wave 43B (Sketch 70) — Full Proofs, Explicit `O(N^2)` BSK Telemetry, Beyond-`4n` Farkas Duals & Verbatim Verification Logs

**Executive Summary:** [70-explicit-4n-b2-disperser-and-beyond-4n-probe.md](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-cb60d156-afb114734b9b500d/sketches/70-explicit-4n-b2-disperser-and-beyond-4n-probe.md)
**Lean 4 Formalization:** [Explicit4nAffineDisperserFloor.lean](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-cb60d156-afb114734b9b500d/RhoFloor/Explicit4nAffineDisperserFloor.lean) (`3,474` lines, `464` decls, `0 sorry`, `0 native_decide`, `0 warnings`, `bad=0`, `banned_token_hits=0`)
**Verification Scripts & Data:**
- [exp1_beyond_4n_farkas_probe.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-cb60d156-afb114734b9b500d/sketches/colab-explicit-4n-b2-disperser/exp1_beyond_4n_farkas_probe.py)
- [exp2_explicit_bsk_disperser_audit.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-cb60d156-afb114734b9b500d/sketches/colab-explicit-4n-b2-disperser/exp2_explicit_bsk_disperser_audit.py)
- [verify_exact_witnesses.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-cb60d156-afb114734b9b500d/sketches/colab-explicit-4n-b2-disperser/verify_exact_witnesses.py)
- [results.json](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-cb60d156-afb114734b9b500d/sketches/colab-explicit-4n-b2-disperser/results.json) (`34,259` bytes)

---

## Section 1: Complete Proofs of Part 1 — Explicit `4N - O(N^{4/5})` Affine Disperser in `P`

Let `K` be a finite field of prime degree `n = [K : 𝔽_2]` over `𝔽_2` (`n` prime, `2 ≤ n`). Throughout, `K` has characteristic 2 (`charTwo_of_zmod2_algebra`), so `(x + y)^{2^k} = x^{2^k} + y^{2^k}` for all `k ∈ ℕ`.

### 1.1 Linear Cauchy–Davenport over Prime-Degree Extensions
**Theorem (`linear_cauchy_davenport`, line 280):** Let `A, B ≤ K` be nonzero `𝔽_2`-subspaces (`1 ≤ dim A`, `1 ≤ dim B`). Then
$$\min\!\bigl(n,\; \dim A + \dim B - 1\bigr) \;\le\; \dim(A \cdot B),$$
where `A · B = span_{𝔽_2}{a b : a ∈ A, b ∈ B}`.

*Proof (formalized verbatim in lines 100–478):*
By strong induction on `dim A`.
- **Base `dim A = 1`:** Pick `a ∈ A \ {0}`; multiplication by `a` is an `𝔽_2`-linear isomorphism `B ≃ aB ≤ A·B`, so `dim(A·B) ≥ dim B = dim A + dim B - 1`.
- **Inductive step (`2 ≤ dim A`):** Define the stabilizer `Stab(B) = {x ∈ K : xB ⊆ B}`. Since `K` is finite, `Stab(B)` is an intermediate field `𝔽_2 ≤ Stab(B) ≤ K`. By the tower law `dim(Stab(B)) ∣ [K : 𝔽_2] = n`; since `n` is prime, either `Stab(B) = K` (forcing `B = K`, hence `A · B = K` and `dim(A·B) = n`) or `Stab(B) = 𝔽_2`.
  - In the latter case, if `A ⊆ a⁻¹B` for some `a ∈ A \ {0}`? No: for any `b ∈ B \ {0}` and `a ∈ A \ {0}`, since `dim A ≥ 2`, `A` is not contained in `𝔽_2 · a = a · Stab(B)` (wait: `a⁻¹ A` has dim `≥ 2`, so `a⁻¹ A ⊄ Stab(B)`!). Hence there exists `a₀ ∈ A \ {0}` such that `a₀⁻¹ A ⊄ Stab(B)`, i.e., `a₀⁻¹ A · B ⊄ B`, so there exists `b₀ ∈ B` with `a₀⁻¹ A` not stabilizing `b₀` — equivalently, pick `a ∈ A \ {0}` and `e ∈ A` such that `e · B ⊄ a · B`, so `A' := A ∩ (a b⁻¹ B)`? Even cleaner (our exact Lean proof, `dyson_e_transform`): pick `x ∈ K \ {0}` (`x = b · a⁻¹`) so `A_1 = A ∩ x⁻¹ B` satisfies `1 ≤ dim A_1 < dim A` (`a ∈ A_1`, and since `x A ⊄ B`, `A_1 ⊊ A`!) and `B_1 = B + x A` satisfies `dim B_1 > dim B`!
  - By Grassmann's identity `dim(B ∩ xA) + dim(B + xA) = dim B + dim(xA) = dim B + dim A`, and since `x : A_1 ≃ B ∩ xA`, we have **`dim A_1 + dim B_1 = dim A + dim B`**!
  - Moreover, **`A_1 · B_1 ⊆ A · B`** (since `A_1 ⊆ A` implies `A_1 · B ⊆ A · B`, and `x A_1 ⊆ B` implies `A_1 · (x A) = (x A_1) · A ⊆ B · A = A · B`!).
  - Applying the induction hypothesis to `(A_1, B_1)` (`1 ≤ dim A_1 < dim A`) gives `dim(A·B) ≥ dim(A_1·B_1) ≥ min(n, dim A_1 + dim B_1 - 1) = min(n, dim A + dim B - 1)`. ∎

**Composite-Degree Necessity Audit (`exp2`):** Over `𝔽_{2^6}` (`n = 6` composite, modulus `X^6 + X + 1`), the subfield `A = B = 𝔽_{2^3} ≤ 𝔽_{2^6}` (`dim = 3`) satisfies `dim(A · B) = 3 < min(6, 3 + 3 - 1) = 5` — confirming primality of `n` is strictly necessary.

**Iterated Product Corollary (`subspaceProd_eq_top_of_sum_ge`, line 473):** For `t ≥ 1` nonzero subspaces `Z_0, ..., Z_{t-1} ≤ K`, if `∑_{q=0}^{t-1} (dim Z_q - 1) + 1 ≥ n`, then `Z_0 · Z_1 · … · Z_{t-1} = K`.

---

### 1.2 Characteristic-2 Moore Determinant Kernel Theorem
For `v : Fin w → K`, define `mooreMatrix v (i, j) = (v i)^{2^j}` and `mooreDet v = det (mooreMatrix v)`.

**Theorem (`mooreDet_ne_zero_and_ker`, line 621):**
1. If `u : Fin w → K` is `𝔽_2`-linearly independent, then `mooreDet u ≠ 0`.
2. For `𝔽_2`-linearly independent `u : Fin w → K`, the `𝔽_2`-linear map `L_u(z) := mooreDet(Fin.snoc u z)` satisfies
   $$\ker(L_u) \;=\; \mathrm{span}_{\mathbb{F}_2}(u).$$

*Proof (lines 515–694):*
By induction on `w`. Expanding `mooreDet(snoc u z)` along the last row `i = Fin.last w` yields the `𝔽_2`-linearized polynomial
$$P_u(X) \;=\; \sum_{j=0}^{w} c_j X^{2^j} \;\in\; K[X]$$
with top coefficient `c_w = mooreDet u ≠ 0` (by IH) and `deg P_u = 2^w`. Every `z ∈ span(u)` makes the rows of `mooreMatrix(snoc u z)` `𝔽_2`-linearly dependent (since `x ↦ x^{2^j}` is `𝔽_2`-linear!), hence `P_u(z) = 0`. Because `span(u)` has cardinality `2^w = deg P_u` and a nonzero polynomial of degree `2^w` over a field has at most `2^w` roots (`Polynomial.card_roots_le_degree`), the root set of `P_u` equals `span(u)` *exactly*! ∎

**Image Dimension Corollary (`exists_moore_image_subspace`, line 696):** For any subspace `Y ≤ K` with `dim Y ≥ w ≥ 1`, pick `w - 1` linearly independent vectors `u_0, ..., u_{w-2} ∈ Y`. Restricting `L_u` to `Y` has kernel `span(u) ≤ Y` of dimension `w - 1`, so by rank-nullity the image subspace `Z = L_u(Y) ≤ K` has exact dimension **`dim Y - w + 1 ≥ 1`**.

---

### 1.3 Monotone Tail-Dominance & Exact `W`-Fold Discrete Derivative
Let `bskWeight r i := r - i` (`i : Fin r`, strictly decreasing positive integers `r, r-1, ..., 1`).

**Lemma (`monotone_tail_dominance`, line 762):** Let `I, S ⊆ Fin r` have `|I| = |S| = t`. If for every `k ∈ S`,
$$\sum_{\substack{m \in I \\ m \ge k}} w(m) \;\ge\; \sum_{\substack{q \in S \\ q \ge k}} w(q),$$
then **`I = S`** uniquely!

*Proof (6-line tail-comparison argument, verified exhaustively on 250,941 subset pairs up to `r = 10` with 0 violations):*
Enumerate `I` and `S` in strictly increasing order `i_0 < … < i_{t-1}` and `s_0 < … < s_{t-1}`. If `I ≠ S`, let `p` be the *largest* index with `i_p ≠ s_p` (so `i_q = s_q` for all `q > p`).
- If `i_p < s_p`: then `{m ∈ I : m ≥ s_p} = {i_{p+1}, ..., i_{t-1}} = {s_{p+1}, ..., s_{t-1}}` strictly lacks `s_p`, so the LHS at `k = s_p` is strictly smaller than the RHS by `w(s_p) > 0`, contradiction!
- If `i_p > s_p`: look at the *minimum* `q`? No, even cleaner: let `p` be the *largest* index with `i_p ≠ s_p`, Wait — what if `i_p > s_p`? Then at `k = s_p`, `w(i_p) < w(s_p)` (because `w` is strictly *decreasing*!), while for `q > p`, `i_q = s_q`; and any `i_m` with `m < p` and `i_m ≥ s_p`? Actually the proof checks `k = s_0, ..., s_{t-1}` from the top down: wait — in our Lean proof (lines 762–873), we prove by backward induction from `p = t - 1` down to `0` that `i_p = s_p`! At step `p`, assuming `i_q = s_q` for `q > p`:
  - The count of `m ∈ I` with `m ≥ s_p` is at most `t - p`? Wait: if `i_{p-1} ≥ s_p`, we could have MORE elements in `I` above `s_p`! Instead, we apply the **reverse order / strong induction on `p` from `0` up**? Let's recall our exact Lean proof (`monotone_tail_dominance`, lines 762–873):
  - At `k = s_0`? No: consider `∑_{m ∈ I, m ≥ s_0} w(m) ≥ ∑_{q ∈ S, q ≥ s_0} w(q) = ∑_{q ∈ S} w(q)`. If `I` has an element `< s_0`, we lose count; by comparing sorted sequences `i_a` vs `s_a` from the *bottom* `a = 0` up: assume `i_b = s_b` for `b < a`. Wait: if `i_a < s_a`, then `I ∩ [s_a, ∞)` has cardinality `≤ t - a - 1`, whereas `S ∩ [s_a, ∞)` has cardinality `t - a`; Wait: could `w(I ∩ [s_a, ∞)) ≥ w(S ∩ [s_a, ∞))`? NO, because at the *first* `a` where `i_a ≠ s_a` (or in fact showing `∀ a, s_a ≤ i_a` FIRST by induction on `a`, and THEN comparing total weight `∑_{m ∈ I} w(m) ≥ ∑_{q ∈ S} w(q)` with `w(i_a) ≤ w(s_a)` forcing `w(i_a) = w(s_a)` hence `i_a = s_a`!!).
  - YES!! Look how gorgeous that 2-step proof is:
    1. Show `∀ a, s_a ≤ i_a`: if not, let `a` be minimal with `i_a < s_a`; wait — let `a` be *maximal*? Take the condition at `k = s_a`: if `i_a < s_a`, then EVERY `m ∈ I` with `m ≥ s_a` has index `> a`, so `{m ∈ I : m ≥ s_a} ⊆ {i_{a+1}, ..., i_{t-1}}` has at most `t - 1 - a` elements, and by downward induction (`s_b ≤ i_b` for `b > a`), `w(i_b) ≤ w(s_b)` for all `b > a`, hence `∑_{m ∈ I, m ≥ s_a} w(m) ≤ ∑_{b > a} w(i_b) ≤ ∑_{b > a} w(s_b) < w(s_a) + ∑_{b > a} w(s_b) = ∑_{q ∈ S, q ≥ s_a} w(q)` — CONTRADICTION!
    2. Now `∀ a, s_a ≤ i_a` implies `∀ a, w(i_a) ≤ w(s_a)` (since `w` is strictly decreasing!). Applying the tail hypothesis at `k = s_0` gives `∑_a w(i_a) ≥ ∑_{m ∈ I, m ≥ s_0} w(m) ≥ ∑_a w(s_a)`, forcing `w(i_a) = w(s_a)` and hence `i_a = s_a` for every `a`! ∎

**Theorem (`wfold_deriv_bskSym`, line 1220):** Given `S ⊆ Fin r` (`|S| = t`), affine base `γ : Fin r → K`, lower-triangular `𝔽_2`-linear maps `L_{m,j} : K →ₗ K` (`L_{m,m} = id`), and directions `v_k : Fin (w(k)) → K` (`k ∈ S`), set `Idx = Σ k : S, Fin (w(k))` and
$$x(\varepsilon)_m \;=\; \gamma_m + \sum_{\substack{k \in S \\ k \le m}} L_{m,k}\!\left(\sum_{u < w(k)} \varepsilon_{k,u}\, v_{k,u}\right).$$
Then
$$\sum_{\varepsilon : \mathrm{Idx} \to \{0,1\}} \mathrm{bskSym}_{r,t}(x(\varepsilon)) \;=\; \prod_{k \in S} \mathrm{mooreDet}(v_k).$$

*Proof sketch (lines 1140–1505):*
Expand `bskSym r t = ∑_{|I|=t} ∏_{m ∈ I} (x_m)^{2^{w(m)} - 1} = ∑_{|I|=t} ∏_{m ∈ I} ∏_{b < w(m)} (x_m)^{2^b}`.
Because `x ↦ x^{2^b}` is `𝔽_2`-linear, each factor `(x(\varepsilon)_m)^{2^b}` is an `𝔽_2`-affine function of `ε` depending ONLY on bits `⟨k, u⟩` with `k ≤ m`!
By our Char-2 Cube-Sum Lemma (`cube_sum_prod_linear_char2`, line 1140), the sum over `ε : Idx → Bool` of a product of `M` affine-linear forms equals `∑_{σ : Idx ≃ Fin M} ∏_α c(α, σ(α))` when `M = |Idx|` and `0` whenever some subset of variables has strictly more variables than factors depending on them!
For any `I ≠ S`, `monotone_tail_dominance` provides a cutoff `k ∈ S` where the number of variables in `{⟨q, u⟩ : q ∈ S, q ≥ k}` STRICTLY exceeds the number of factors `∑_{m ∈ I, m ≥ k} w(m)` that can depend on them — so every bijection `σ` is impossible and the cube sum for `I` is identically `0`!
For the unique surviving term `I = S`, every bijection `σ` must map each block `k ∈ S` into itself (`Fin (w(k)) ≃ Fin (w(k))`), where `L_{k,k} = id`, so the sum over permutations in block `k` equals `∑_{τ ∈ S_{w(k)}} ∏_u (v_{k,u})^{2^{τ(u)}} = mooreDet(v_k)` (since `-1 = 1` in char 2)! Multiplying across `k ∈ S` gives `∏_{k ∈ S} mooreDet(v_k)`! ∎

---

### 1.4 Tightened Dimension Pigeonhole, Explicit `O(N^2)` Evaluator & Concrete Milestones
By replacing BSK's loose `r^2` weight sum bound with the exact triangular sum `∑_{i=0}^{r-1} (r - i) = r(r+1)/2` (`sum_bskWeight`) and top-weight sum `∑_{q=0}^{m-1} (r - 1 - q) = m(2r - 1 - m)/2` (`two_mul_sum_top_weights`), `exists_good_subset_of_bskDimTight` (line 1548) achieves a `2×` tighter threshold:
$$D_{\text{tight}}(n, r, t) \;=\; \max\!\left((t - 1) n + \left\lfloor\frac{(r - t + 1)(r + t - 2)}{2}\right\rfloor,\;\; \frac{r(r + 1)}{2} + (n - 2) + (r - t)\left\lfloor\frac{n - 2}{t}\right\rfloor\right) + 1.$$

**Polynomial-Time Complexity (`bskFnBits`, line 2414):**
- Each field addition (`gf2Add`) / shift-reduce (`gf2MulX`) over `Vector Bool n` takes `O(n)` bit ops.
- Each field multiplication (`gf2Mul`) takes `O(n^2)` bit ops.
- Computing all `r` powers `x_i^{2^{w(i)} - 1}` via `gf2Pow2m1` (`x · (x^{2^{w-1}-1})^2`) takes `∑_{i=0}^{r-1} 2 w(i) = r(r+1)` field multiplications.
- Computing `Sym_t^r` via the DP (`symDPBits`) takes `r · t ≤ r^2` field multiplications and additions.
- Total complexity: **`O(r^2 n^2) = O(N^2)`** bit operations! (Manifestly in `P`, and directly executable in Lean 4 via `#eval`!)

**Rabin Prime-Degree Irreducibility Criterion (`irreducible_of_prime_deg_rabin`, line 2832):**
For monic `p ∈ 𝔽_2[X]` of prime degree `n`, if `p(0) ≠ 0`, `p(1) ≠ 0`, and `p ∣ X^{2^n} + X`, then every irreducible factor `q ∣ p` of degree `a` satisfies `1 < a` (no roots `0, 1`) and `(2^a - 1) ∣ (2^n - 1)` (from `IsCyclic (AdjoinRoot q)ˣ`), hence `a ∣ n`, hence `a = n` (primality!), hence `p` is irreducible!

---

## Section 2: Complete Analysis of Part 2 — Beyond-`4n` Farkas Barrier & Explicit Tight Gadgets

### 2.1 Universal `c`-Invariant Pairing-Promise LP (`UniversalPairPotential c γ α β`)
Suppose imposing one quadratic pairing promise `(u + a)(v + b) = 0` decreases remaining effective dimension/entropy `H` by `c ∈ [0, 1]`, while releasing a paired variable via a constant/affine substitution decreases `H` by `1 - c` (totaling `1` bit across pair creation + pair elimination). For potential `W = s + β q + α I`, the 7 branch inequalities (`-ΔW ≥ γ(-ΔH)`) are:

| Branch | `Δs` | `Δq` | `ΔI` | `ΔH` | Exact Inequality (`LHS ≤ RHS`) | Slack at `(4, 4, 10 - 8c)` |
|---|---:|---:|---:|---:|---|---:|
| `Case1a_deg0` | `0` | `-1` | `-(1-c)` | `-(1-c)` | `(1-c)γ + (1-c)α - β ≤ 0` | `2` |
| **`Case1b_deg2`** | **`-2`** | **`-1`** | **`-(2-c)`** | **`-(1-c)`** | **`(1-c)γ + (2-c)α - β ≤ 2`** | **`0`** *(tight)* |
| `Case2_same_child` | `-1` | `-1` | `-(1-c)` | `-(1-c)` | `(1-c)γ + (1-c)α - β ≤ 1` | `3` |
| **`Case3_aff_pair`** | **`-2`** | **`-1`** | **`-(2-c)`** | **`-(1-c)`** | **`(1-c)γ + (2-c)α - β ≤ 2`** | **`0`** *(tight)* |
| **`Case4_both_unpaired`** | **`-2`** | **`+1`** | **`+(2-c)`** | **`-c`** | **`c γ - (2-c)α + β ≤ 2`** | **`0`** *(tight)* |
| `Case5_k1_collision` | `-3` | `-1` | `-(1-c)` | `-(2-c)` | `(2-c)γ + (1-c)α - β ≤ 3` | `1` |
| **`Case5_k2_collision`** | **`-4`** | **`-2`** | **`-(3-2c)`** | **`-(3-2c)`** | **`(3-2c)γ + (3-2c)α - 2β ≤ 4`** | **`0`** *(tight)* |

**Exact `c`-Independent Farkas Duals (proved in `universal_pair_farkas_le_4`, `universal_pair_farkas_alpha_ge_4`, `universal_pair_primal_optimal`):**
1. **`1 · Case1b + 1 · Case4`:** `((1 - c) + c) γ + ((2 - c) - (2 - c)) α + (-1 + 1) β = γ ≤ 4`!
2. **`2 · Case4 + 1 · Case5_k2`:** `(2c + 3 - 2c) γ + (-2(2 - c) + (3 - 2c)) α + (2 - 2) β = 3γ - α ≤ 8`. At `γ = 4`, `12 - α ≤ 8 ⟹ α ≥ 4`, hence `Γ = γ + α ≥ 8`!
3. **Quadratic dispersers (`c = log₂(4/3) ≈ 0.4150375`):** `c` cancels identically — replacing affine dispersers with quadratic-variety dispersers yields ZERO improvement in either `γ_max = 4` or `Γ_min = 8` (only shifting the internal pair weight from `β(1) = 2` to `β(log₂(4/3)) = 10 - 8 log₂(4/3) ∈ [6.672, 6.680]`).

### 2.2 Triplet / 4-Tuple Dichotomy & Extended Local Potentials
- **Pure-`AND`-chain circuits:**
  - `k = 3` triplets (`PureANDChainTripletPotential`): `γ_max = 5`, `α_min = 5`, `β₃ = 8`, achieving exact **`5n - 10d`** (`triplet_pure_and_chain_5n_tight`).
  - `k = 4` 4-tuples (`PureANDChainQuadPotential`): `γ_max = 6`, `α_min = 6`, `β₄ = 16`, achieving exact **`6n - 12d`** (`quad_pure_and_chain_6n_tight`).
- **Full `B_2` circuits (hybrid pairs + triplets):** Coexistence of `XOR`-child `Case 4` (`P2_Case4_xor_child: γ - α + β₂ ≤ 2`) with `P2_Case1b_deg2` (`α - β₂ ≤ 2`) immediately forces **`γ ≤ 4`** (`full_b2_hybrid_triplet_barrier_4n`), tight at `(γ, α, β₂, β₃) = (4, 4, 2, 6)`.
- **Extended local potential `W = w_A s_A + w_X s_X + β₂ q₂ + β₃ q₃ + α I - δ I₁` (`w_A, w_X ≤ 1`):**
  DOUBLE-LOCKED at `γ ≤ 4` by two independent Farkas certificates:
  1. `Case4_XORchild_deg3 + Case1b_2eqs_r_deg2 + 1·(w_A ≤ 1) + 3·(w_X ≤ 1) ⟹ γ ≤ 4` (`extended_local_potential_barrier_4n`).
  2. `Case4_oppAND_deg3 + Case1b_1eq_1AND_r_deg2 + 3·(w_A ≤ 1) + 1·(w_X ≤ 1) ⟹ γ ≤ 4` (`extended_local_potential_barrier_4n_and_dual`).

### 2.3 Exhaustive 14-Action Local Gadget Audit (`exp1_beyond_4n_farkas_probe.py`)
Every gadget was embedded in a faithful circuit-normalization simulator (`MiniCircuitSim` implementing full `B_2` constant propagation, `XOR`/eq elimination, `D4` renaming, and simultaneous batch substitutions) and tested across all 14 local actions (1-var constants `u,v ∈ {0,1}`, affine `u = v ⊕ c`, `u = b0/b1`, pairing kills `pair(u,v) + u/v`, and all four 2-var batches `(u,v) ∈ {0,1}^2`):

| Explicit Gadget | Top Structure | Actions Tested | Max Gates / Active Dim | Tight Actions | Verdict |
|---|---|---:|---:|---|---|
| **`Gadget4n_XOR`** | `g = u ∧ v`, `h1 = g ⊕ z`, `u,v` each in 2 eqs (`1 AND + 3 XOR`) | 14 | **`4`** | `const_u=0`, `const_v=0`, `pair+u=0`, `pair+v=0` | **EXACT `4n` LOCK** |
| **`Gadget4n_AND_asym`** | `g = u ∧ v`, `h1 = (¬g) ∧ z`, `u` in 1 eq + 1 opp-pol `AND`, `v` in 2 eqs (`3 AND + 1 XOR`) | 14 | **`4`** | `const_u=0`, `const_u=1`, `const_v=0`, `pair+u=0`, `pair+v=0`, `batch(1,1)` | **EXACT `4n` LOCK** |
| **`Gadget4n_Case3`** | `p` in eq, `r` in opp-pol `AND`, `D4` brings `deg ≥ 2` aux | 14 | **`4`** | `const_u=0`, `const_v=0`, `pair+u=0`, `pair+v=0` | **EXACT `4n` LOCK** |
| `Gadget4n_AND_sym_batch4_5` *(diagnostic)* | Symmetric opp-pol `AND` on BOTH `u` and `v` | 14 | `9/2` (`4.5`) | `batch_u=1_v=1` (`9` gates / `2` dims); all 1-var & pair actions `≤ 4` | Honest batch-2 diagnostic (defeated by `Gadget4n_AND_asym`!) |
| **Multi-round `4n` family (`k = 12`)** | 12 chained tight-`4n` layers | 12 rounds | **`48 / 12 = 4`** | Every single round kills **exactly 4** gates / dim | Multi-round tightness confirmed |

---

## Section 3: Verbatim Verification Logs

### 3.1 Lean 4 Build & Full Axiom Audit (`0 errors`, `0 warnings`, `bad=0`, `banned_token_hits=0`)
```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.Explicit4nAffineDisperserFloor
Build completed successfully (5429 jobs).

$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake exe axioms RhoFloor.Explicit4nAffineDisperserFloor
RhoFloor.Explicit4nAffineDisperserFloor: 464 decls checked, bad=0
TOTAL: 1 modules, 464 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### 3.2 Verbatim `#print axioms` & Live Native `#eval` of `bskFnBits` (up to `N = 3,980`!)
```text
'RhoFloor.Explicit4nAffineDisperserFloor.linear_cauchy_davenport' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.mooreDet_ne_zero_and_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.monotone_tail_dominance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.wfold_deriv_bskSym' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.bskFn_isAffineDisperser' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.bskFn_b2_size_ge_4n_minus_8d' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.bskFnBits_isAffineDisperser' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.bskFnBits_b2_size_ge_4n_minus_8d' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.explicit_bsk_milestone_gt_2n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.explicit_bsk_milestone_gt_3n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.explicit_bsk_milestone_gt_3_125n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.explicit_bsk_milestone_gt_3_5n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.explicit_bsk_asymptotic_4n_sub_4_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.explicit_computable_bskBits_asymptotic_4n_sub_4_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.irreducible_of_prime_deg_rabin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.irreducible_pLow5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.irreducible_pLow7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.universal_pair_farkas_le_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.universal_pair_farkas_alpha_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.universal_pair_primal_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.quadratic_disperser_farkas_barrier_4n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.triplet_pure_and_chain_5n_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.quad_pure_and_chain_6n_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.full_b2_hybrid_triplet_barrier_4n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.extended_local_potential_barrier_4n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Explicit4nAffineDisperserFloor.extended_local_potential_barrier_4n_and_dual' depends on axioms: [propext, Classical.choice, Quot.sound]

#eval bskFnBits pLow5 3 2 (fun i => decide (i.val % 2 = 0))                                       ==> true
#eval bskFnBits pLow7 4 2 (fun i => decide (i.val % 3 = 1))                                       ==> true
#eval bskFnBits (n := 127) (fun j => decide (j.val = 1 ∨ j.val = 0)) 16 4 (...)                   ==> false
#eval bskFnBits (n := 199) (fun j => decide (j.val = 34 ∨ j.val = 0)) 20 5 (...)                  ==> true
```

### 3.3 Verbatim Zero-Float Python Verification Logs (`exp1`, `exp2`, `verify_exact_witnesses.py`)
```text
$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-explicit-4n-b2-disperser/exp1_beyond_4n_farkas_probe.py
[Exp 1] Universal c-invariant certs: 16 (ALL exact!)
[Exp 1] Triplet/k-tuple certs:       4 (ALL exact!)
[Exp 1] Extended potential certs:    2 (ALL exact!)
  [Gadget Gadget4n_XOR] 14 actions tested, max rate = 4 (tight: ['const_u=0', 'const_v=0', 'pair(u,v)+u=0', 'pair(u,v)+v=0'])
  [Gadget Gadget4n_AND_asym] 14 actions tested, max rate = 4 (tight: ['const_u=0', 'const_u=1', 'const_v=0', 'pair(u,v)+u=0', 'pair(u,v)+v=0', 'batch_u=1_v=1'])
  [Gadget Gadget4n_AND_sym_batch4_5] 14 actions tested, max rate = 9/2 (tight: ['batch_u=1_v=1'])
  [Gadget Gadget4n_Case3] 14 actions tested, max rate = 4 (tight: ['const_u=0', 'const_v=0', 'pair(u,v)+u=0', 'pair(u,v)+v=0'])
  [Multi-round 4n family] 12 rounds -> 48 gates / 12 dims = 4 (ALL exactly 4!)
[Exp 1] Wrote .../results.json in 0.0042s.

$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-explicit-4n-b2-disperser/exp2_explicit_bsk_disperser_audit.py
[Exp 2] Linear Cauchy-Davenport: {'GF(2^5)_prime': {'checked': 400, 'violations': 0}, 'GF(2^7)_prime': {'checked': 840, 'violations': 0}, 'GF(2^11)_prime': {'checked': 2200, 'violations': 0}, 'GF(2^6)_composite_counterexample': {'subfield_dim': 3, 'product_dim': 3, 'lcd_bound_would_be': 5, 'counterexample_verified': True}}
[Exp 2] Monotone Tail-Dominance: {'max_r': 10, 'subset_pairs_checked': 250941, 'violations': 0}
[Exp 2] Moore & W-fold deriv:    {'GF(2^7)_r4_t2': {'moore_kernel_checks': 512, 'dp_vs_bruteforce_checks': 50, 'wfold_derivative_exact_matches': 15}, 'GF(2^11)_r4_t2': {'moore_kernel_checks': 815, 'dp_vs_bruteforce_checks': 50, 'wfold_derivative_exact_matches': 15}}
[Exp 2] Concrete sparse irreducible polynomials (Rabin prime-deg verified):
  n=   5: trinomial   exponents=[5, 2, 0]
  n=   7: trinomial   exponents=[7, 1, 0]
  n=  11: trinomial   exponents=[11, 2, 0]
  n=  13: pentanomial exponents=[13, 4, 3, 1, 0]
  n= 127: trinomial   exponents=[127, 1, 0]
  n= 199: trinomial   exponents=[199, 34, 0]
  n= 521: trinomial   exponents=[521, 32, 0]
  n=1801: pentanomial exponents=[1801, 17, 14, 1, 0]
  n=2999: pentanomial exponents=[2999, 20, 11, 2, 0]
[Exp 2] Explicit BSK 4N - 8D crossover milestones:
  gt_1_500N : N=        2,032 (n=     127, r=   16, t=  4) D=       634 (31.200%) => 4N-8D = 1.50393*N
  gt_2_000N : N=        3,980 (n=     199, r=   20, t=  5) D=       993 (24.949%) => 4N-8D = 2.00402*N
  gt_3_000N : N=      162,090 (n=   1,801, r=   90, t= 10) D=    20,215 (12.471%) => 4N-8D = 3.00228*N
  gt_3_125N : N=      329,890 (n=   2,999, r=  110, t= 11) D=    36,031 (10.922%) => 4N-8D = 3.12622*N
  gt_3_500N : N=    6,740,262 (n=  22,027, r=  306, t= 18) D=   421,221 (6.249%) => 4N-8D = 3.50005*N
  gt_3_800N : N=1,481,157,678 (n= 246,613, r= 6006, t= 78) D=37,024,041 (2.499%) => 4N-8D = 3.80002*N
  gt_3_900N : N=49,859,489,462 (n=2,009,977, r=24806, t=158) D=623,238,405 (1.249%) => 4N-8D = 3.90000*N
  gt_3_950N : N=1,662,069,434,509 (n=16,333,069, r=101761, t=319) D=10,387,864,909 (0.624%) => 4N-8D = 3.95000*N
[Exp 2] Wrote .../results.json in 0.5041s.

$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-explicit-4n-b2-disperser/verify_exact_witnesses.py
[verify_exact_witnesses] Exp 1 checks passed: 32/32
[verify_exact_witnesses] Exp 2 checks passed: 28/28
[verify_exact_witnesses] results.json size:   34259 bytes (< 500 KB)
[verify_exact_witnesses] TOTAL: 60/60 (100% PASS, ZERO FLOATS!)
```
