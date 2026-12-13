# Razborov–Smolensky (1987) Exponential `AC⁰[p]` Circuit Lower Bounds & Arithmetic Pullbacks — Full Proofs, Witness Tables, & Verbatim Lean 4 Audit Logs

**Companion Executive Synthesis:** [sketches/76-razborov-smolensky-ac0p-exponential-floors.md](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/sketches/76-razborov-smolensky-ac0p-exponential-floors.md)  
**Lean 4 Formalization:** [RhoFloor/RazborovSmolenskyAC0pFloor.lean](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean) (`5,571` lines, `1,259` checked declarations)  
**Witness Suite:** [exp1_ac0p_prob_poly_and_parity.py](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/sketches/colab-razborov-smolensky-ac0p/exp1_ac0p_prob_poly_and_parity.py), [exp2_gf4_mod3_paley_zygmund_and_mul.py](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/sketches/colab-razborov-smolensky-ac0p/exp2_gf4_mod3_paley_zygmund_and_mul.py), [verify_exact_witnesses.py](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/sketches/colab-razborov-smolensky-ac0p/verify_exact_witnesses.py), [results.json](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/sketches/colab-razborov-smolensky-ac0p/results.json) (`22,701` bytes, `0` floats)

---

## 1. Complete Mathematical Architecture (Sections 1–7 of Lean 4 Module)

### Section 1 — Exact `AC⁰[q]` Unbounded Fan-In Circuit Models ([L83–L615](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L83-L615))
- **Gate semantics (`modqBool`):** `modqBool q bs := decide ((bs.count true) % q ≠ 0)`. For `q = 2`, `MOD_2` is exact unbounded fan-in `XOR`.
- **Inductive circuit `AC0pCircuit q n`:** Constructors `var : Fin n → _`, `const : Bool → _`, `not : _ → _`, `or : List _ → _`, `and : List _ → _`, `modq : List _ → _`.
  - `size`: `var/const = 0`, `not c = c.size + 1`, `or/and/modq cs = 1 + ∑ c ∈ cs, c.size`.
  - `depth`: `var/const = 0`, `not c = c.depth`, `or/and/modq cs = 1 + max_{c ∈ cs} c.depth`.
  - `restrict ρ` preserves evaluation (`eval_restrict`), never increases size (`size_restrict_le`), and never increases depth (`depth_restrict_le`).
- **`AC⁰` fragment (`AC0Circuit n`):** Standalone `MOD_q`-free circuit with canonical embedding `AC0Circuit.toAC0p q` preserving `eval`, `size`, `depth`, and certifying `isAC0`.
- **Full Arbitrary-Fan-Out Topological DAG (`AC0pDAG q n`):** `numGates : ℕ`, `gates : (k : Fin numGates) → DAGGate n k.val`, `out : DAGWire n numGates`, where every internal gate `k` may be referenced arbitrarily many times by later gates `j > k` while paying only `1` unit of size (`C.size = C.numGates`) and depth (`C.depth`).

### Section 2 — Explicit Constructive 4-Element Field `GF4` ([L619–L782](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L619-L782))
- `inductive GF4 | zero | one | omega | omega2` equipped with explicit computable `add`, `mul`, `inv`, `Field GF4`, `CharP GF4 2`, and `Fintype GF4` (`card_eq_four : Fintype.card GF4 = 4`).
- Key identities proved directly in kernel:
  - `omega_sq : omega ^ 2 = omega2`, `omega_cube : omega ^ 3 = 1`, `omega_poly : omega ^ 2 + omega + 1 = 0`.
  - `cube_eq_one : z ≠ 0 → z ^ 3 = 1`.
  - `indicator_eq : u ≠ 0 → 1 + u + u ^ 2 = if u = 1 then 1 else 0`.
  - Injective ring homomorphism `zmod2ToGF4 : ZMod 2 →+* GF4` and injective 3-element cube-root map `root3 : Fin 3 → GF4` (`0 ↦ 1, 1 ↦ ω, 2 ↦ ω²`).

### Section 3 — Exact Finite-Seed Probabilistic Polynomial Approximation ([L787–L2145](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L787-L2145))
No `MeasureTheory` or real numbers are used anywhere; all probability bounds are exact natural-number inequalities `Bad.card * p ^ ℓ ≤ |Seed|`.

1. **`MOD_p` gate (`modpGatePoly`, [L891–L925](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L891-L925)):**
   `P(y) = (∑ y_i)^{p - 1}` has degree `≤ (p - 1) * max deg(y_i)` and by Fermat's Little Theorem in `ZMod p`, computes `modqBool p` with **ZERO error** on every Boolean input. (For `p = 2`, degree is `1`!)
2. **Unbounded fan-in `OR` gate (`orGatePoly`, [L927–L1149](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L927-L1149)):**
   For seed `r : Fin ℓ → Fin m → ZMod p`,
   $$P_r(y) = 1 - \prod_{j=1}^\ell \Big(1 - \Big(\sum_{i=1}^m r_{j,i} y_i\Big)^{p-1}\Big)$$
   has degree `≤ (p - 1) * ℓ * max deg(y_i)`.
   - If all `y_i = 0`, then `P_r(y) = 0` for **ALL** `r` (0 bad seeds).
   - If some `y_{i_0} = 1`, then for each `j`, `r_{j,i_0}` is uniquely forced by the other `m - 1` coordinates to make `∑_i r_{j,i} y_i = 0` (`inner_prod_zero_card_mul_eq`: exact bijection showing `p * |{r : r · y = 0}| = p^m`). Taking the `ℓ`-fold Cartesian product gives `p^ℓ * |Bad| = |Seed|`.
3. **Unbounded fan-in `AND` gate (`andGatePoly`, [L1151–L1200](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L1151-L1200)):**
   De Morgan dual `1 - OR_r(1 - y)`, exact same degree `≤ (p - 1) * ℓ` and exact same `p^ℓ * |Bad| ≤ |Seed|`.
4. **Composition + Finite-Seed Union Bound + Pigeonhole (`exists_low_degree_poly_approx_on_subset` [L1615](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L1615), `AC0pDAG.exists_low_degree_poly_approx_on_subset` [L2046](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L2046)):**
   For any prime `p`, `ℓ ≥ 1`, any `C : AC0pCircuit p n` (or `AC0pDAG p n`), and any nonempty input subset `T ⊆ (Fin n → Bool)`:
   - For every fixed input `x`, `p^ℓ * #{ω : P_ω(x) ≠ C(x)} ≤ C.size * |Ω|` (proved via structural recursion on circuits, and via first-failing-gate partition `dag_first_fail_card_le` on arbitrary-fan-out DAGs!).
   - Summing over `x ∈ T`, swapping sums (`Finset.sum_comm`), and applying finite integer pigeonhole (`exists_le_of_sum_le_card_mul`) yields a **deterministic** `P : MvPolynomial (Fin n) (ZMod p)` with:
     1. `P.totalDegree ≤ ((p - 1) * ℓ) ^ C.depth`, and
     2. `p ^ ℓ * |{x ∈ T : P(x) ≠ C(x)}| ≤ C.size * |T|`.
   - For `p = 2`, lifting via `MvPolynomial.map GF4.zmod2ToGF4` yields the exact `GF4` version (`exists_low_degree_gf4_poly_approx_on_subset`, [L1667](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L1667)).

### Section 4 — Pure-Integer Anti-Concentration & Exact Moments ([L2151–L2708](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L2151-L2708))
1. **Central Binomial Upper Bound (`central_binom_sq_le` [L2167](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L2167), `choose_middle_sq_le` [L2202](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L2202)):**
   By induction using `(k + 1) * C(2k + 2, k + 1) = 2(2k + 1) * C(2k, k)` and `(2k + 3)(2k + 1) < (2k + 2)²`:
   $$(2k + 1) \binom{2k}{k}^2 \le 4^{2k}, \qquad (n + 1)\binom{n}{\lfloor n/2\rfloor}^2 \le 2^{2n}.$$
2. **Hypercube Tail Floor (`binom_tail_ge_eighth_sharp` [L2239](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L2239), `binom_tail_ge_eighth` [L2319](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L2319)):**
   By symmetry of binomial coefficients (`C(n, k) = C(n, n - k)`), the two outer tails equal `2 * binomTail n D`, leaving at most `2D + 1` middle coefficients each `≤ C(n, n/2)`:
   $$2^n \le 2 \cdot \mathrm{binomTail}(n, D) + (2D + 1)\binom{n}{\lfloor n/2\rfloor}.$$
   Squaring the middle-band bound whenever `16(2D + 1)² ≤ 9(n + 1)` forces `(2D + 1) C(n, n/2) ≤ (3/4) 2^n`, hence **`2^n ≤ 8 * binomTail n D`**! In particular, `1 ≤ n ∧ 16 * D² ≤ n` implies `2^n ≤ 8 * binomTail n D` unconditionally.
3. **Exact Trinomial Moments & Pure-Integer Paley–Zygmund (`trinomial_exact_moments` [L2354](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L2354), `trinomial_paley_zygmund_tail` [L2481](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L2481)):**
   For `Y(e) = ∑_{i < m} (e_i - 1)` on `{0, 1, 2}^m`:
   $$\sum Y = 0, \quad \sum Y^2 = 2 m \cdot 3^{m-1}, \quad \sum Y^3 = 0, \quad \sum Y^4 = 2 m (2 m - 1) \cdot 3^{m-1}.$$
   Restricting `Z = Y^2` to `A = {e : |Y(e)| > D}` and applying integer Cauchy–Schwarz `(∑_{e ∈ A} Y^2)^2 ≤ |A| · ∑ Y^4`:
   When `6 D^2 ≤ m`, `∑_{e ∉ A} Y^2 ≤ D^2 · 3^m ≤ (m/6) 3^m = (1/4) ∑ Y^2`, so `∑_{e ∈ A} Y^2 ≥ (3/4) ∑ Y^2`, yielding `3 · 3^m ≤ 16 |A|`. By `e ↦ 2 - e` symmetry (`|A| = 2 · #{∑ e_i > m + D}`), we obtain **`3 · 3^m ≤ 32 · #{∑ e_i > m + D}`** (and hence `3^m ≤ 16 · #{∑ e_i > m + D}`).

### Section 5 — Smolensky Linear-Algebraic Degree Reductions ([L2712–L3240](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L2712-L3240))
1. **Unified 2-Point Rank Bound (`smolensky_two_point_card_le` [L2768](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L2768), `smolensky_two_point_error_ge` [L2958](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L2958)):**
   Over ANY field `K` and ANY two distinct nonzero points `u₀, u₁ ∈ K`:
   - Lagrange interpolation makes `ev : MvPolynomial (Fin n) K →ₗ[K] (U → K)` surjective.
   - Any univariate power linearizes on `{u₀, u₁}`, so every polynomial multilinearizes to `∏_{i ∈ S} X_i`.
   - Whenever `|S| > n/2`, on `U` where `Q(y) = ∏_{i} y_i` (with `deg Q ≤ D`), we flip `∏_{i ∈ S} y_i = (∏_i y_i) · ∏_{i ∉ S} y_i^{-1} = Q(y) · ∏_{i ∉ S} ((u₀^{-1} + u₁^{-1}) - (u₀ u₁)^{-1} y_i)`, which has degree `≤ D + (n - |S|) ≤ n/2 + D`!
   - By `finrank_span_le_card`, `|U| = finrank(U → K) ≤ ∑_{k ≤ n/2 + D} C(n, k)`, so `|Finset.univ \ U| ≥ binomTail n D`.
2. **Exact 3-Point `GF4` Cyclic-Shift Rank Bound (`three_shift_min_le` [L3011](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L3011), `smolensky_gf4_three_point_card_le` [L3028](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L3028)):**
   On `{1, ω, ω²}^m` over `GF4`:
   - `z_i^3 = 1` reduces every monomial to `∏ z_i^{e_i}` (`e_i ∈ {0, 1, 2}`).
   - For every exponent tuple `e`, the three cyclic shifts `e`, `e + 2 mod 3`, `e + 1 mod 3` satisfy `d_0 + d_1 + d_2 = 3m`, so at least one has degree `≤ m`.
   - On `U` where `Q(z) = ∏ z_i` (`deg Q ≤ D`), multiplying by `Q` or `Q^2` shifts `e` by `+1` or `+2` mod 3 while adding degree at most `D` or `2D` — wait: because `∏ z_i = Q` and `(∏ z_i)^2 = ∏ z_i^2 = Q^2` has degree `≤ 2D`? Even better: in `smolensky_gf4_three_point_card_le`, we use `Q_1(z) = Q(z)` (representing `∏ z_i`) AND `Q_2(z)` (or `∏ z_i^2 = (∏ z_i)^2`), wait: in `smolensky_gf4_three_point_card_le` we pass BOTH `Q₁` (`deg ≤ D`, matching `∏ z_i`) and `Q₂` (`deg ≤ D`, matching `∏ z_i^2`) directly (from the 3 `MOD_3` indicators `P(z)`, `P(rot1 z)`, `P(rot2 z)`!), so EVERY monomial reduces to degree `≤ m + D` (not `m + 2D`!), giving `|U| ≤ #{e : ∑ e_i ≤ m + D}` and `|E| ≥ #{e : ∑ e_i > m + D}`!

### Section 6 — Flagship Theorems ([L3246–L4516](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L3246-L4516))
- **Theorem A (`Parity_n ∉ AC⁰[p]` for every odd prime `p`):**
  - `ac0p_parity_exponential_lower_bound` ([L3445](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L3445)): `16 * (((p - 1) * ℓ) ^ C.depth) ^ 2 ≤ n ⟹ p ^ ℓ ≤ 8 * C.size`.
  - `ac0pDAG_parity_exponential_lower_bound` ([L3462](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L3462)): same bound for arbitrary-fan-out DAGs!
  - `parity_not_in_ac0p` ([L3492](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L3492)): `∀ d k, ∃ N₀, ∀ n ≥ N₀, n ^ k < C.size`.
- **Theorem B1 (`MOD_3 ∉ AC⁰[2]`):**
  - Exact 2-slice recovery (`gf4_prod_eq_of_mod3_slices` [L3608](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L3608)): `∏ (if x_i then ω else 1) = ω + ω²(1 + mod3(x, 0)) + (1 + mod3(x, 1))`.
  - `ac0_2_mod3_exponential_lower_bound` ([L3752](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L3752)) & `ac0_2_DAG_mod3_exponential_lower_bound` ([L3792](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L3792)): `16 * (ℓ ^ C.depth) ^ 2 ≤ n ⟹ 2 ^ ℓ ≤ 16 * C.size`.
  - `ac0_2_mod3_three_point_lower_bound` ([L3880](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L3880)): 3-point `GF4` + Paley–Zygmund bound `2 ^ ℓ ≤ 48 * C.size` whenever `24 * (ℓ ^ C.depth) ^ 2 ≤ m`.
  - `mod3_not_in_ac0_2` ([L4180](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L4180)): `∀ d k, ∃ N₀, ∀ n ≥ N₀, n ^ k < C.size`.
- **Theorem B2 (`MAJ_m ∉ AC⁰[2]`):**
  - Padding `majFn m` (`m ≥ 2 N`) with `m/2 + 1 - t` ones realizes `threshFn N t` (`eval_restrict_threshFromMaj`, [L4304](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L4304)).
  - `mod3FromMajCircuit` ([L4316](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L4316)) computes `mod3Fn N` via `¬ ⋁_{k ≤ N/3} (TH_{3k} ∧ ¬ TH_{3k+1})` in `depth ≤ C.depth + 2` and `size ≤ 2 + (N/3 + 1) * (2 * C.size + 2)`.
  - `ac0_2_maj_exponential_lower_bound` ([L4450](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L4450)) & `maj_not_in_ac0_2` ([L4470](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L4470)).

### Section 7 — Arithmetic Pullbacks & Class Separations ([L4542–L5571](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L4542-L5571))
- **7A (`Mul_n`):** Middle bit `n - 1` at `y = all-1s` equals `Parity_n(x)` → `ac0p_mul_middle_exponential_lower_bound` ([L4597](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L4597)) & `mul_n_not_in_ac0p` ([L4623](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L4623)); contrasted with `mul_n_in_ac0_2` ([L4673](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L4673)), explicit `depth ≤ 2`, `size ≤ n + 1`.
- **7B (`IntAdd_n ∈ AC⁰`):** Carry-lookahead `intAddAC0Circuit` proved exact via `prefixVal_add_div_pow` & `intAddBit_eq_xor3` → `intAdd_in_ac0` ([L5084](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L5084)), `depth ≤ 5`, `size ≤ 16 * (n + 1)^2`.
- **7C (`PopCount_n`):** Bit `0 = Parity_n` and MSB bit `t - 1` at `m = 2^t - 1` equals `MAJ_m` → `ac0p_popCount_lsb_exponential_lower_bound` ([L5141](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L5141)) & `ac0_2_popCount_msb_exponential_lower_bound` ([L5153](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L5153)).
- **7D (`IntMul_N`):** Base-`2^t` digit uniqueness (`base_digit_extract` [L5173](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L5173)) + convolution (`spaced_mul_conv_eq` [L5285](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L5285)) yields `intMulFnBit_spacedRestrict` ([L5324](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L5324)): block `m - 1` equals `PopCount_m(x)` with zero carries, yielding `ac0p_intMul_exponential_lower_bound` ([L5383](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L5383)), `ac0_2_intMul_exponential_lower_bound` ([L5414](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L5414)), `intMul_not_in_ac0p` ([L5501](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L5501)), and `intMul_not_in_ac0_2` ([L5536](/home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/RhoFloor/RazborovSmolenskyAC0pFloor.lean#L5536)).

---

## 2. Exact Zero-Float Empirical Witness Tables (from `results.json`)

### 2.1 Exhaustive Finite-Seed `OR` & `AND` Probabilistic Polynomial Verification
Every row below was verified by **100% direct exhaustive enumeration** over all `p^(ℓ·m)` seeds and all `2^m` inputs:

| Prime `p` | Fan-in `m` | `ℓ` | Degree `(p-1)ℓ` | Total Seeds `p^(ℓm)` | `OR(0)` Bad | Nonzero `OR` Bad | `AND(1)` Bad | Non-all-1 `AND` Bad | Exact Error Fraction |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 2 | 3 | 1 | 1 | 8 | 0 | 4 | 0 | 4 | `1/2` |
| 2 | 3 | 2 | 2 | 64 | 0 | 16 | 0 | 16 | `1/4` |
| 2 | 3 | 3 | 3 | 512 | 0 | 64 | 0 | 64 | `1/8` |
| 2 | 4 | 1 | 1 | 16 | 0 | 8 | 0 | 8 | `1/2` |
| 2 | 4 | 2 | 2 | 256 | 0 | 64 | 0 | 64 | `1/4` |
| 3 | 3 | 1 | 2 | 27 | 0 | 9 | 0 | 9 | `1/3` |
| 3 | 3 | 2 | 4 | 729 | 0 | 81 | 0 | 81 | `1/9` |
| 5 | 2 | 1 | 4 | 25 | 0 | 5 | 0 | 5 | `1/5` |
| 5 | 2 | 2 | 8 | 625 | 0 | 25 | 0 | 25 | `1/25` |

### 2.2 Central-Binomial Continuity-Correction Audit (`n ≤ 256`)
- `(2k + 1) * C(2k, k)² ≤ 4^(2k)` passed for all `k = 0..200` (`0` failures).
- `(n + 1) * C(n, n/2)² ≤ 2^(2n)` passed for all `n = 0..400` (`0` failures).
- Sharp bound `16 * (2D + 1)² ≤ 9 * (n + 1) ⟹ 2^n ≤ 8 * binomTail(n, D)`: **`1,037` pairs checked, `0` failures**.
- Clean bound `16 * D² ≤ n ⟹ 2^n ≤ 8 * binomTail(n, D)`: **`804` pairs checked, `0` failures**.
- Naive `4 * D² ≤ n` fails on **5 exact `(n, D)` pairs** for `n ≤ 256`:

| `n` | `D` | `4 D²` | `binomTail(n, D)` | `8 * binomTail(n, D)` | `2^n` | Shortfall `2^n - 8·binomTail` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 4 | 1 | 4 | 1 | 8 | 16 | 8 |
| 6 | 1 | 4 | 7 | 56 | 64 | 8 |
| 16 | 2 | 16 | 6,885 | 55,080 | 65,536 | 10,456 |
| 18 | 2 | 16 | 31,180 | 249,440 | 262,144 | 12,704 |
| 36 | 3 | 36 | 8,348,899,448 | 66,791,195,584 | 68,719,476,736 | 1,928,281,152 |

### 2.3 Exact Trinomial Moments & Paley–Zygmund Tail (`{0, 1, 2}^m`)
Exact integer moments for `m = 1..9` (`M₁ = M₃ = 0`, `M₂ = 2 m · 3^{m-1}`, `M₄ = 2 m (2m - 1) · 3^{m-1}`), and exact DP check of `3 · 3^m ≤ 32 · #{∑ e_i > m + D}` across all `324` pairs with `1 ≤ m ≤ 100` and `6 D² ≤ m`: **`0` failures**.

| `m` | `M₁` | `M₂ = 2m·3^{m-1}` | `M₃` | `M₄ = 2m(2m-1)·3^{m-1}` |
| :---: | :---: | :---: | :---: | :---: |
| 1 | 0 | 2 | 0 | 2 |
| 2 | 0 | 12 | 0 | 36 |
| 3 | 0 | 54 | 0 | 270 |
| 4 | 0 | 216 | 0 | 1,512 |
| 5 | 0 | 810 | 0 | 7,290 |
| 6 | 0 | 2,916 | 0 | 32,076 |
| 7 | 0 | 10,206 | 0 | 132,678 |
| 8 | 0 | 34,992 | 0 | 524,880 |
| 9 | 0 | 118,098 | 0 | 2,007,666 |

### 2.4 Exact Smolensky Rank Verification (`ZMod 3`, `ZMod 5`, and `GF4`)
- **2-point Gaussian elimination over `ZMod 3` & `ZMod 5`** (`n ∈ {4, 5, 6}`, `D ∈ {0, 1, 2}`, `18` cases): `span_rank == |U| ≤ ∑_{k ≤ n/2 + D} C(n, k)` and `error_count ≥ binomTail(n, D)` in **18/18 cases**.
- **3-point Gaussian elimination over `GF4`** (`m ∈ {2, 3, 4}`, `D ∈ {0, 1, 2}`, `8` cases): `gf4_span_rank == |U| ≤ #{∑ e_i ≤ m + D}` and `error_count ≥ #{∑ e_i > m + D}` in **8/8 cases**.
- **2-slice `GF4` product recovery** checked exhaustively on all `2,046` binary inputs for `n = 1..10` (`0` errors).
- **3-shift identity `d₀ + d₁ + d₂ = 3m`** checked exhaustively on all `1,092` tuples for `m = 1..6` (`0` errors).

### 2.5 Exact Arithmetic Benchmark & Reduction Verification
- **`MOD_3 ≤ MAJ` reduction:** Exhaustively checked for `N = 1..8`, `m = 2N` (`510` inputs total, `0` errors).
- **`Mul_n ∈ AC⁰[2]`:** Exhaustively checked across all `2^{2n}` inputs and all `2n - 1` output bits for `n = 1..5`, confirming `depth = 2`, `max_size = n + 1`, `0` errors.
- **`IntAdd_n ∈ AC⁰`:** Exhaustively checked across all `2^{2n}` inputs and all `n + 1` output bits for `n = 1..5`, confirming `depth ≤ 5`, `max_size ∈ {19, 27, 39, 55, 75} ≤ 16*(n+1)²`, `0` errors.
- **`PopCount_n`:** Exhaustively checked `LSB = Parity` & `MSB = MAJ` at `m = 2^t - 1` for `t = 1..4` (`m ∈ {1, 3, 7, 15}`, up to `32,768` inputs, `0` errors).
- **`IntMul_N` spaced-block gadget:** Exhaustively checked for `(t=2, m=3, N=6)`, `(t=3, m=7, N=21)`, and `(t=4, m=15, N=60)` (`32,904` total inputs), confirming zero inter-block carries, bit `(m - 1)t = Parity_m`, and bit `mt - 1 = MAJ_m` with **`0` errors**.

### 2.6 Concrete Quantitative Exponential Lower-Bound Milestones

| Target / Class | Depth `d` | `ℓ` | Degree `D` | Input Length | Lean-Certified Size Floor |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `Parity_n ∉ AC⁰[3]` | 2 | 10 | 400 | `n = 2,560,000` | `C.size ≥ 7,382` (`3^{10} ≤ 8·size`) |
| `Parity_n ∉ AC⁰[3]` | 2 | 15 | 900 | `n = 12,960,000` | `C.size ≥ 1,793,614` (`3^{15} ≤ 8·size`) |
| `Parity_n ∉ AC⁰[3]` | 2 | 20 | 1,600 | `n = 40,960,000` | `C.size ≥ 435,848,051` (`3^{20} ≤ 8·size`) |
| `Parity_n ∉ AC⁰[3]` | 3 | 10 | 8,000 | `n = 1,024,000,000` | `C.size ≥ 7,382` (`3^{10} ≤ 8·size`) |
| `Parity_n ∉ AC⁰[5]` | 2 | 10 | 1,600 | `n = 40,960,000` | `C.size ≥ 1,220,704` (`5^{10} ≤ 8·size`) |
| `Parity_n ∉ AC⁰[7]` | 2 | 8 | 2,304 | `n = 84,934,656` | `C.size ≥ 720,601` (`7^8 ≤ 8·size`) |
| `MOD_3 ∉ AC⁰[2]` | 2 | 16 | 256 | `N = 1,048,577` | `C.size ≥ 4,096` (`2^{16} ≤ 16·size`) |
| `MOD_3 ∉ AC⁰[2]` | 2 | 24 | 576 | `N = 5,308,417` | `C.size ≥ 1,048,576` (`2^{24} ≤ 16·size`) |
| `MOD_3 ∉ AC⁰[2]` | 3 | 16 | 4,096 | `N = 268,435,457` | `C.size ≥ 4,096` (`2^{16} ≤ 16·size`) |
| `MAJ_m ∉ AC⁰[2]` | 2 | 70 | `70^4` | `m = 18,447,363,200,000,002` | `C.size ≥ 11,999` |
| `MAJ_m ∉ AC⁰[2]` | 2 | 100 | `100^4` | `m = 320,000,000,000,000,002` | `C.size ≥ 742,764,023,571` |
| `MAJ_m ∉ AC⁰[2]` | 3 | 100 | `100^5` | `m = 3,200,000,000,000,000,000,002` | `C.size ≥ 74,276,402` |

---

## 3. Verbatim Build, Axiom Audit, & Witness Verification Logs

### 3.1 Lean 4 Build & Axiom Audit
```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.RazborovSmolenskyAC0pFloor
Build completed successfully (6379 jobs).

$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake exe axioms RhoFloor.RazborovSmolenskyAC0pFloor
RhoFloor.RazborovSmolenskyAC0pFloor: 1259 decls checked, bad=0
TOTAL: 1 modules, 1259 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### 3.2 Pure-Stdlib Zero-Float Witness Suite
```text
$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-razborov-smolensky-ac0p/exp1_ac0p_prob_poly_and_parity.py
{
  "modp_cases": 20,
  "or_and_configs": 9,
  "sharp_tail_pairs": 1037,
  "clean_16D2_pairs": 804,
  "naive_4D2_counterexamples": 5,
  "smolensky_rank_checks": 18,
  "parity_milestones": 6
}

$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-razborov-smolensky-ac0p/exp2_gf4_mod3_paley_zygmund_and_mul.py
Wrote /home/futurepaul/.t3/worktrees/rhofloor/t3-a42385ef-033545ed176c8cfc/sketches/colab-razborov-smolensky-ac0p/results.json (22700 bytes, 0 floats)

$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-razborov-smolensky-ac0p/verify_exact_witnesses.py
PASS: 100% exact witness verification succeeded (3 Python scripts audited, 896 JSON nodes checked, 22701 bytes < 500 KB, 0 floats, 0 __pycache__).
```
