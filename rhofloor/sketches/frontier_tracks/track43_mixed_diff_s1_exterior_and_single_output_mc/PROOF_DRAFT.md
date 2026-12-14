# Track 43 Proof Draft: Degree-Limit Mixed-Difference Bivector Engine, Universal `s = 1` Exterior Dichotomy, Multi-Output `MC, B₂ NL ≥ D + m`, and Sharpness Rim Walls 43A–43C

This document gives the complete mathematical proof architecture corresponding line-for-line to the Lean 4.36.0 formalization under `rhofloor/RhoFloor/Frontier/Track43/` and `Track43.lean`.

---

## 0. Preliminaries & Algebraic Normal Form (`𝔽₂`-Valued Boolean Functions)

Throughout, let `F2Fun N := (Fin N → Bool) → ZMod 2` be the `𝔽₂`-algebra of `N`-variable Boolean functions (`a + a = 0`, `a² = a`).
- `monom S x := ∏_{i ∈ S} boolToZ2 (x i)` for `S ⊆ Fin N`.
- `PolyLe N d := span_{𝔽₂} { monom S : |S| ≤ d }` (`Track38.BeyondDegreeCore`), and `PolyLt N d := span_{𝔽₂} { monom S : |S| < d }` (`MixedDiffEngine.lean:L48`), so `PolyLt N 0 = ⊥` and `PolyLt N (d + 1) = PolyLe N d`.
- **Boolean directional derivative:** `(boolDiff u f)(x) := f(x ⊕ u) + f(x)` (`MixedDiffEngine.lean:L97`). It is `𝔽₂`-linear in `f`, commutes (`Δ_u Δ_v = Δ_v Δ_u`), is nilpotent (`Δ_u Δ_u = 0`), satisfies the product rule
  $$\Delta_u (f \cdot g)(x) \;=\; f(x)\,(\Delta_u g)(x) + (\Delta_u f)(x)\,g(x) + (\Delta_u f)(x)\,(\Delta_u g)(x),$$
  and lowers degree by at least `1`: `f ∈ PolyLe N d ⇒ Δ_u f ∈ PolyLt N d`.
- **Linear forms & pure `D`-blades:** For `ℓ : Fin N → ZMod 2`, `evalLin ℓ x := ∑_i ℓ_i · boolToZ2 (x_i)`. For `L : Fin D → Fin N → ZMod 2`, `linProdOn L T := ∏_{i ∈ T} evalLin (L i)` and `linProd L := linProdOn L Finset.univ`. A direction `u : Fin N → Bool` satisfies `Annihilates L u` iff `∀ i, evalLin (L i) u = 0`.
- **Zero-face Möbius extraction:** For `S ⊆ Fin N`, `zeroFace S` is the `|S|`-dimensional subcube setting all variables outside `S` to `false`. By Möbius inversion (`faceSum_zeroFace_monom_eq_ite`, `SpareGateDichotomy.lean:L1063–1076`), for any `T ⊆ Fin N`,
  $$\mathrm{faceSum}(\mathrm{zeroFace}\ S, \mathrm{monom}\ T) \;=\; [S = T].$$
  In particular, for ANY `f : F2Fun N` and `S ⊆ Fin N`, `faceSum (zeroFace S) f` extracts the EXACT ANF coefficient of `monom S` in `f` (and vanishes identically on `PolyLt N |S|`).
- **Full-`B₂` transfer & reverse compilation:** Every unrestricted 16-gate `B2Circuit N m` with `g` nonlinear gates translates via `Track38.b2Circuit_to_mcCircuit` into an `MCCircuit N m` of `mcSize = g` computing the identical function, so EVERY `MCCircuit` lower bound transfers verbatim to `B2Circuit.nonlinearGateCount`. Conversely, for `0 < N`, `Track43.mcCircuit_to_b2Circuit` compiles any `MCCircuit N m` into a `B2Circuit N m` with identical `nonlinearGateCount = mcSize`, giving formal matching `B₂` upper bounds (`pureBladeTarget_b2_nl_le`, `bivDimTarget3_b2_nl_le`, `s1SingleTarget3_b2_nl_le`).

---

## 1. Module 1 (`MixedDiffEngine.lean`) — Flagship 1: Universal Mixed-Difference & Bivector-Contraction Theorem

### 1.1 Bivector Contraction Operators

Let `upperPairs D := { (i, j) ∈ Fin D × Fin D : i < j }`. In Lean (`MixedDiffEngine.lean:L337`), `abbrev Biv (D : ℕ) := Fin D → Fin D → ZMod 2` represents bivectors as full `D × D` matrices over `𝔽₂`, while the contraction operators `contractBiv2`, `contractBiv4`, and symmetric accessor `bivGet` read ONLY the upper-triangular entries `(i, j) ∈ upperPairs D` (`i < j`), representing `β = ∑_{i < j} β_{ij} e_i^* ∧ e_j^* ∈ Λ²(𝔽₂^D)`. Define:
- **Single contraction (`deg ≤ D - 2`):**
  $$\mathrm{contractBiv2}(L, \beta) \;=\; \sum_{i < j} \beta_{ij} \cdot \mathrm{linProdOn}\ L\ \bigl(\mathrm{univ} \setminus \{i, j\}\bigr).$$
- **Double contraction (`deg ≤ D - 4`):**
  $$\mathrm{contractBiv4}(L, \beta_1, \beta_2) \;=\; \sum_{\substack{i_1 < j_1,\; i_2 < j_2 \\ \{i_1, j_1\} \cap \{i_2, j_2\} = \emptyset}} (\beta_1)_{i_1 j_1} (\beta_2)_{i_2 j_2} \cdot \mathrm{linProdOn}\ L\ \bigl(\mathrm{univ} \setminus \{i_1, j_1, i_2, j_2\}\bigr).$$
  Note that because each unordered disjoint pair `{{i_1, j_1}, {i_2, j_2}}` appears twice in the double sum (`(p_1, p_2)` and `(p_2, p_1)`), in characteristic 2 `contractBiv4 L β₁ β₂` computes the exact exterior contraction `ι_{β₁ ∧ β₂}(L_0 ∧ ⋯ ∧ L_{D-1})` (vanishing when `β₁ = β₂`!).

### 1.2 Elementary Row-Addition Equivariance (`contractBiv2_rowAdd1`, `contractBiv4_rowAdd1`, `exists_rowReduce_biv`)

For `t ≠ r₀`, adding row `r₀` into row `t` (`rowAdd1 L t r₀`, `MixedDiffEngine.lean:L443`: `L'_t ← L_t + L_{r₀}`, other rows unchanged) leaves `linProd L` invariant modulo `PolyLe N (D - 1)` (actually `evalLin (L_{r₀})² = evalLin (L_{r₀})`, so the extra term has degree `≤ D - 1`!) and induces the explicit `𝔽₂`-linear map `bivRowAdd1 t r₀ : Biv D →ₗ[ZMod 2] Biv D` (`MixedDiffEngine.lean:L448–454`), which zeros entries with `¬(a < b)` and updates every upper-triangular entry `a < b` via:
$$(\mathrm{bivRowAdd1}\ t\ r_0\ \beta)_{ab} \;=\; \begin{cases} \beta_{ab} + \mathrm{bivGet}\ \beta\ r_0\ b & \text{if } a = t,\; b \ne r_0, \\ \beta_{ab} + \mathrm{bivGet}\ \beta\ r_0\ a & \text{if } b = t,\; a \ne r_0, \\ \beta_{ab} & \text{otherwise} \end{cases}$$
(i.e., on unordered pairs `{t, s}` with `s ≠ r₀`, `β'_{ts} ← β_{ts} + β_{r₀ s}`). Direct expansion modulo `PolyLt N (D - 2)` and `PolyLt N (D - 4)` proves exact equivariance:
- `contractBiv2 L β + contractBiv2 (rowAdd1 L t r₀) (bivRowAdd1 t r₀ β) ∈ PolyLt N (D - 2)`,
- `contractBiv4 L β₁ β₂ + contractBiv4 (rowAdd1 L t r₀) (bivRowAdd1 t r₀ β₁) (bivRowAdd1 t r₀ β₂) ∈ PolyLt N (D - 4)`,
- and `Annihilates (rowAdd1 L t r₀) u ↔ Annihilates L u`.

Iterating `rowAdd1` across `{r : c r = 1}` (`exists_rowReduce_biv`, `MixedDiffEngine.lean:L1326–1333`) transforms ANY matrix `M` and row-combination `c : Fin D → ZMod 2` satisfying **`c r₀ = 0`** into `M'_r = M_r + c_r M_{r₀}` (`M'_{r₀} = M_{r₀}`) together with an `𝔽₂`-linear map `T : Biv D →ₗ[ZMod 2] Biv D` (acting as an involution composition on upper-triangular coordinates) preserving `Annihilates`, `linProd`, `contractBiv2`, and `contractBiv4` modulo their respective lower-degree subspaces!

### 1.3 Proof of `mcProgram_mixed_diff_bivector` by First-Gate Peeling Induction on `g`

**Statement (`MixedDiffEngine.lean:L2248`):** For any `P : MCProgram N g` and output affine `A : MCAffine (N + g)` whose output `H` satisfies `H ∉ PolyLe N g` (so `deg(H) = g + 1 = D`), there exist `L : Fin (g + 1) → Fin N → ZMod 2` and `β : (Fin N → Bool) → Biv (g + 1)` satisfying:
1. `H + linProd L ∈ PolyLe N g`,
2. `∀ u, Annihilates L u → boolDiff u H + contractBiv2 L (β u) ∈ PolyLt N (g - 1)`,
3. `∀ u v, Annihilates L u → Annihilates L v → boolDiff u (boolDiff v H) + contractBiv4 L (β u) (β v) ∈ PolyLt N (g - 3)`,
4. `2 ≤ g → ∃ S : Finset (Biv (g + 1)), S.card ≤ g - 1 ∧ ∀ u, Annihilates L u → β u ∈ span S`.

**Base Case (`g = 0`):** `H = const + evalLin (L 0)`. Set `β ≡ 0`. Both `PolyLt N 0 = ⊥` and `contractBiv2 / contractBiv4 = 0` hold immediately.

**Inductive Step (`g → g + 1`, so `D = g + 2`):**
Peel the first gate `g_0 = (a_0 + c_0)(a_1 + c_1)` (`a_0, a_1` linear forms on `𝔽₂^N`) into a residual `g`-gate program `P'` on `N + 1` variables `(x, z)` computing `F(x, z)`, so `H(x) = F(x, g_0(x))`. Write
$$F(x, z) \;=\; F_0(x) + z \cdot B(x), \qquad F_0(x) := F(x, 0),\quad B(x) := (\Delta_{\mathrm{lastDir}} F)(x, 0).$$
Since `F` is computed by `g` AND gates, `deg(F) ≤ g + 1` ⇒ `deg(F_0) ≤ g + 1` and `deg(B) ≤ g`. Because `H = F_0 + g_0 · B ∉ PolyLe N (g + 1)` while `F_0 ∈ PolyLe N (g + 1)` and `deg(g_0) ≤ 2`, we MUST have `F ∉ PolyLe (N + 1) g`!

Apply the induction hypothesis to `(P', A)` at size `g` on `N + 1` variables! This yields:
- `M : Fin (g + 1) → Fin (N + 1) → ZMod 2` (decomposed into `M_x : Fin (g + 1) → Fin N → ZMod 2` and last-coordinate column `col_z : Fin (g + 1) → ZMod 2`),
- `γ : (Fin (N + 1) → Bool) → Biv (g + 1)`,
- and for `g ≥ 2`, a spanning set `S_γ` of cardinality `≤ g - 1`.

Because `B(x) = Δ_{lastDir} F(x, 0) ∉ PolyLt N g` (otherwise `g_0 · B ∈ PolyLt N (g + 2) = PolyLe N (g + 1)`, valid for every `g ≥ 0` including `g = 0` where `PolyLt N 0 = ⊥`), the last-coordinate column `col_z` is **nonzero**: pick `r₀` with `col_z r₀ = 1`! Apply `exists_rowReduce_biv` to `M` with pivot `r₀` and elimination mask `c r := if r = r₀ then 0 else col_z r` (satisfying `c r₀ = 0`), zeroing out the `z`-coordinate in EVERY row `t ≠ r₀`! Thus without loss of generality:
- `M_{r₀}(x, z) = m₀(x) + z`,
- `∀ t ≠ r₀, M_t(x, z) = L_t(x)` (independent of `z`!).

Then `F(x, z) ≡ (m₀(x) + z) · ∏_{t ≠ r₀} L_t(x) (mod deg ≤ g)`, so substituting `z = g_0(x) = (a_0(x) + c_0)(a_1(x) + c_1)` gives:
$$H(x) \;\equiv\; a_0(x) \cdot a_1(x) \cdot \prod_{t \ne r_0} L_t(x) \pmod{\mathrm{PolyLe}\ N\ (g + 1)}!$$
This constructs the `g + 2` rows of `L` (`a_0`, `a_1`, and the `g` surviving rows `L_t` for `t ≠ r₀`).

Now let `u : Fin N → Bool` satisfy `Annihilates L u`! Crucially:
- `a_0(u) = 0` and `a_1(u) = 0` ⇒ `g_0(x ⊕ u) = g_0(x)` identically in `x`!
- Let `ũ := snoc u (m₀(u))` in `Fin (N + 1) → Bool`. Then `M_{r₀}(ũ) = m₀(u) + m₀(u) = 0`, and for `t ≠ r₀`, `M_t(ũ) = L_t(u) = 0`, so **`Annihilates M ũ` holds!**
- Write `δ(u) := m₀(u) ∈ 𝔽₂` and split:
  $$\Delta_u H(x) \;=\; \bigl(F(x \oplus u, g_0(x)) + F(x, g_0(x))\bigr) \;=\; (\Delta_{\tilde u} F)(x, g_0(x)) \;+\; \delta(u) \cdot (\Delta_{\mathrm{lastDir}} F)(x \oplus u, g_0(x))!$$
  - The first term uses the IH on `Δ_{ũ} F` with bivector `γ(ũ)`: substituting `z = g_0(x)` lifts `γ(ũ)` linearly via `liftBivLin (γ ũ)` into `Biv (g + 2)` (replacing the single slot `r₀` by the pair `{a_0, a_1}`!).
  - Wait: what about the second term when `δ(u) = 1`? `Δ_{lastDir} F(x ⊕ u, g_0(x)) = B(x ⊕ u) ≡ ∏_{t ≠ r₀} L_t(x) (mod deg < g)` — which is EXACTLY `contractBiv2 L (basisBivLast)` where `basisBivLast` is the single basis bivector `e_{a_0}^* ∧ e_{a_1}^*`!
  - Setting `β(u) := liftBivLin (γ ũ) + δ(u) · basisBivLast` (`liftBiv_eq_add`) simultaneously satisfies:
    1. **First difference:** `Δ_u H + contractBiv2 L (β u) ∈ PolyLt N g`.
    2. **Double difference (`boolDiff2_subst_eq_of_inv`, `MixedDiffEngine.lean:L1449–1462`):** Expanding `Δ_u Δ_v H` for `u, v ∈ Annihilates L` with `E := Δ_{lastDir}` and `y := (x, g_0(x))` yields the exact 4-term identity:
       $$\Delta_u \Delta_v H(x) \;=\; \Delta_{\tilde u} \Delta_{\tilde v} F(y) \;+\; \delta(u)\, E(\Delta_{\tilde v} F)(y) \;+\; \delta(v)\, E(\Delta_{\tilde u} F)(y) \;+\; (\delta(u) + \delta(v))\, E(\Delta_{\tilde u} \Delta_{\tilde v} F)(y).$$
       - The first term gives `contractBiv4 L (lift γ(ũ)) (lift γ(ṽ))` (modulo `PolyLt N (g - 2)`),
       - the second and third cross terms give `δ(u) · contractBiv4 L basisBivLast (lift γ(ṽ)) + δ(v) · contractBiv4 L (lift γ(ũ)) basisBivLast` (modulo `PolyLt N (g - 2)`),
       - while `δ(u) δ(v) · E(E(F)) = 0` matches `contractBiv4 L basisBivLast basisBivLast = 0`,
       - and the fourth term `(δ(u) + δ(v)) · E(Δ_{ũ} Δ_{ṽ} F)(y)` lies in `PolyLt N (g - 2)` (`MixedDiffEngine.lean:L2553–2569`): by the IH, `Δ_{ũ} Δ_{ṽ} F + contractBiv4 M' (β' ũ) (β' ṽ) ∈ PolyLt (N + 1) (g - 3)` and `contractBiv4 M' (β' ũ) (β' ṽ) ∈ PolyLt (N + 1) (g - 2)`, so `Δ_{ũ} Δ_{ṽ} F ∈ PolyLt (N + 1) (g - 2)`. When `g ≥ 3`, `boolDiff_lastDir_subst_mem_polyLt` lowers degree by `1`, placing `x ↦ E(Δ_{ũ} Δ_{ṽ} F)(x, g_0(x)) ∈ PolyLt N (g - 3) ⊆ PolyLt N (g - 2)`; when `g ≤ 2`, `g - 2 = 0` forces `Δ_{ũ} Δ_{ṽ} F = 0`, so its `E`-derivative vanishes identically!
       Adding all four terms gives EXACTLY `contractBiv4 L (β u) (β v)` modulo `PolyLt N (g - 2)`!
    3. **Spanning-set bound (`∃ S, |S| ≤ g = (g + 2) - 2`, bounding `dim(span) ≤ D - 2`):**
       - When `g = 1` (`D = 3`): `γ(ũ) ∈ Biv 2` only has the single upper pair `(0, 1)`, which contains `r₀`; `liftBivLin` drops every pair containing `r₀` (whose substitution into `z = g_0` falls below degree `D - 2`), leaving `β(u) = δ(u) • basisBivLast ∈ span {basisBivLast}` — a generating set `{basisBivLast}` of cardinality `1 = D - 2` (spanning a `≤ 1`-dimensional `𝔽₂`-subspace of at most `2` elements).
       - When `g ≥ 2`: `β(u) ∈ span (S_γ.image liftBivLin ∪ {basisBivLast})`, a generating set of cardinality `≤ (g - 1) + 1 = g = D - 2` (bounding `dim(span) ≤ D - 2`)!

This completes the induction with **zero case blowup** and yields `mcCircuit_mixed_diff_bivector` and `b2Circuit_mixed_diff_bivector`.

---

## 2. Module 2 (`PureBladeFamilies.lean`) — Gaussian Reduction to `I_D`, Flagship 2, and Flagship 3

### 2.1 Reduction to Standard Basis (`annihilates_extra_and_det_one`, `exists_biv_to_identity`)

Suppose `H : F2Fun (D + K)` has top degree-`D` part equal to the single pure `D`-blade `monom {0,…,D-1}` (with all other `D`-subsets having zero `faceSum`) and `H + linProd L ∈ PolyLe (D + K) (D - 1)`:
1. Write `L = [A | E]` where `A` is the `D × D` left block and `E` is the `D × K` right block.
2. Extracting `faceSum (zeroFace S) (linProd L)` on `S = {0,…,D-1}` yields `det(A) = 1` (`A ∈ GL_D(𝔽₂)`).
3. Replacing column `k` of `A` by any extra column `D + j` yields `faceSum = 0`, so by Cramer's rule / `Matrix.det_updateCol_sum`, `E = 0` identically (`annihilates_extra_and_det_one`)! Thus EVERY extra unit vector `unitDir (D + j)` satisfies `Annihilates L (unitDir (D + j))`.
4. Combining `rowSwap` (`contractBiv2_rowSwap`, `contractBiv4_rowSwap`) and `rowAdd1` (`exists_rowReduce_biv`), full `𝔽₂` Gaussian elimination on `A ∈ GL_D(𝔽₂)` transforms `L` into `idMat` (`[I_D | 0]`) while supplying an `𝔽₂`-linear map `T : Biv D →ₗ[ZMod 2] Biv D` preserving both `contractBiv2` and `contractBiv4` modulo `PolyLt` (`exists_biv_to_identity`, `PureBladeFamilies.lean:L482–486`; note that Lean only requires and states linearity of `T`, though mathematically `T` acts invertibly on the upper-triangular quotient `upperPairs D → ZMod 2`).
5. On `idMat`, `faceSum (zeroFace ({0,…,D-1} \ {i, j})) (contractBiv2 idMat β) = β_{ij}` for every `i < j` (`faceSum_contractBiv2_idMat`), so the **upper-triangular coordinates `β_{ij}` (`i < j`)** of `β` are uniquely determined by the degree-`(D - 2)` face sums of `Δ_u H`!

### 2.2 Flagship 2 (`pureBladeTarget_mc_ge`, `_b2_nl_ge`, `_mc_le`)

For `D ≥ 4` on `N = D + 2` variables (`x_0,…,x_{D-1}, y_0, y_1`):
$$f_D(x, y) \;=\; x_0 \cdots x_{D-1} + y_0 \cdot x_2 \cdots x_{D-1} + y_1 \cdot x_0 x_1 x_4 \cdots x_{D-1}.$$
- **Lower bound (`MC, B₂ NL ≥ D`):** Assume `C.mcSize ≤ D - 1`. Apply Flagship 1 + `exists_biv_to_identity`. Since `Δ_{y_0} f_D = x_2⋯x_{D-1}` and `Δ_{y_1} f_D = x_0 x_1 x_4⋯x_{D-1}`, `biv_eq_singleBiv_of_contractBiv2_idMat` (`PureBladeFamilies.lean:L663–666`) pins the upper-triangular entries (`x < y`) of `β'(y_0)` and `β'(y_1)` to match `singleBiv 0 1` and `singleBiv 2 3` respectively (`∀ x < y, β'(y_0) x y = singleBiv 0 1 x y` and `β'(y_1) x y = singleBiv 2 3 x y`). Since `contractBiv4` reads only upper-triangular entries, `contractBiv4 idMat (β' y_0) (β' y_1) = monom {4,…,D-1}`, whose `faceSum` on `zeroFace {4,…,D-1}` is `1`. Yet `Δ_{y_0} Δ_{y_1} f_D = 0`, whose `faceSum` is `0` — contradiction (`1 = 0`)!
- **Matching upper bound (`MC ≤ D`, `pureBladeTarget_mc_le`):** Compute `g_0 = x_0 x_1` (`1` AND), `g_1 = x_2 x_3` (`2` ANDs), `g_2 = (g_0 ⊕ y_0)(g_1 ⊕ y_1)` (`3` ANDs), and `g_3 = y_0 y_1` (`4` ANDs), so `head := g_2 ⊕ g_3 = x_0 x_1 x_2 x_3 + y_0 x_2 x_3 + y_1 x_0 x_1` cancels the `y_0 y_1` cross-term identically. Then multiply `head` sequentially by `x_4, …, x_{D-1}` (`mulTailProg`, `D - 4` ANDs), for a total of **`4 + (D - 4) = D` AND gates**.

### 2.3 Flagship 3 (`bivDimTarget_mc_ge`, `_b2_nl_ge`, `bivDimTarget3_mc_le`)

For `D ≥ 3` on `N = 2D - 1` variables (`x_0,…,x_{D-1}, y_0,…,y_{D-2}`):
$$g_D(x, y) \;=\; x_0 \cdots x_{D-1} + \sum_{j=0}^{D-2} y_j \cdot \prod_{k \ne 0,\, j+1} x_k.$$
- **Lower bound (`MC, B₂ NL ≥ D`):** Assume `C.mcSize ≤ D - 1`. Flagship 1 + `exists_biv_to_identity` yields transformed bivectors `β'(y_j)` whose upper-triangular coordinates (`x < y`) match `singleBiv 0 (j + 1)` for all `j : Fin (D - 1)` (every such pair shares index `0`, so double contractions vanish, though Lean's proof reaches a contradiction directly via dimension without needing a separate standalone vanishing lemma). Projecting onto `Fin (D - 1) → ZMod 2` via `π(b)(k) = b 0 (k + 1)` (`PureBladeFamilies.lean:L1283–1316`), all `D - 1` standard basis vectors `Pi.single j 1` lie in the span of at most `D - 2` generators (`S'.image π`), giving `D - 1 ≤ finrank ≤ |S'| ≤ D - 2`, contradiction!
- **Exact witness at `D = 3, N = 5` (`bivDimTarget3_mc_le`):** `g_3(x_0, x_1, x_2, y_0, y_1) = x_0 x_1 x_2 + y_0 x_2 + y_1 x_1 = (x_0 x_1 + y_0) x_2 + y_1 x_1` takes literally **`3` AND gates**: `g_0 = x_0 x_1`, `g_1 = (g_0 + y_0) x_2`, `g_2 = y_1 x_1`, output `g_1 + g_2`!

---

## 3. Module 3 (`SpareGateDichotomy.lean`) — Flagships 4, 5, 6, and 7

### 3.1 Key Linear-Dependence Lemma (`exists_row_linDep_of_linProd_mem_polyLe`)

If `M : Fin (d + 1) → Fin N → ZMod 2` satisfies `linProd M ∈ PolyLe N d` (i.e. the product of `d + 1` linear forms drops to degree `≤ d`), then the rows of `M` are linearly dependent over `𝔽₂`: `∃ c ≠ 0, ∑_r c_r M_r = 0`.
- **Proof:** If rows were linearly independent, extend `{M_r}` to a basis of `(𝔽₂^N)^*` (equivalently pick dual vectors `v_0,…,v_d ∈ 𝔽₂^N` with `M_r(v_s) = δ_{rs}`). Restricting `linProd M` to `span{v_0,…,v_d}` produces the exact degree-`(d + 1)` monomial `t_0 ⋯ t_d`, whose `(d + 1)`-cube sum is `1`, contradicting `linProd M ∈ PolyLe N d`!

### 3.2 Proof of Flagship 4 (`mcCircuit_s1_exterior_dichotomy`, `b2Circuit_s1_exterior_dichotomy`)

Let `C : MCCircuit N 1` have `C.mcSize ≤ D` (`N ≥ 1, D ≥ 2`) and `H(x) := boolToZ2 (C.eval x 0) ∈ PolyLe N D`.
- If `H ∈ PolyLe N (D - 1)`, then `evalLin e_0 * H ∈ PolyLe N D` (Branch 1 trivially!).
- Otherwise `H ∉ PolyLe N (D - 1)`, forcing `C.mcSize ≥ D - 1`:
  - **Subcase `C.mcSize = D - 1`:** Track 38's `mcProgram_affine_topDegree_blade` gives `D` linear forms `L_0,…,L_{D-1}` with `H + linProd L ∈ PolyLe N (D - 1)`. Taking `W = ⋂_{i < D} ker L_i` gives `codim W ≤ D ≤ D + 2`, and `∀ u ∈ W`, `Δ_u(linProd L) = 0`, so `Δ_u H ∈ PolyLe N (D - 2)` (Branch 2!).
  - **Subcase `C.mcSize = D` (`g + 1` with `g = D - 1`):** Peel the first gate `g_0 = (q_0 + c_0)(q_1 + c_1)` into a `(D - 1)`-gate program `P'` on `N + 1` variables computing `F(x, z) = F_0(x) + z · B(x)`, so `H(x) = F_0(x) + g_0(x) · B(x)` with `F_0 ∈ PolyLe N D` and `B ∈ PolyLe N (D - 1)`.
    - **Case A (`F ∈ PolyLe (N + 1) (D - 1)`):** Then `B ∈ PolyLe N (D - 2)` and `F_0 ∈ PolyLe N (D - 1)`. If `q_0 ≠ 0`, then `evalLin q_0 * g_0 = (1 + c_0) · evalLin q_0 · (evalLin q_1 + c_1)` still has degree `≤ 2` (`evalLin_mul_gateQuad_mem_polyLe`), so `evalLin q_0 * (g_0 · B) ∈ PolyLe N (2 + (D - 2)) = PolyLe N D`, while `evalLin q_0 * F_0 ∈ PolyLe N (1 + (D - 1)) = PolyLe N D`. Hence `evalLin q_0 * H ∈ PolyLe N D` (**Branch 1**). Symmetrically if `q_1 ≠ 0`, and if `q_0 = q_1 = 0`, then `g_0` is constant so `H ∈ PolyLe N (D - 1)` (**Branch 1**).
    - **Case B (`F ∉ PolyLe (N + 1) (D - 1)`):** Apply **Flagship 1 (`mcProgram_mixed_diff_bivector`)** to `(P', A)` at `g = D - 1` on `N + 1` variables! This yields `D` linear forms `M_r(x, z) = M_x r (x) + col_z r · z` and a bivector map `β : (Fin (N + 1) → Bool) → Biv D` such that `F(x, z) + ∏_r M_r(x, z) ∈ PolyLe (N + 1) (D - 1)` and `∀ w, Annihilates M w → Δ_w F + contractBiv2 M (β w) ∈ PolyLt (N + 1) (D - 2)`.
      - **Subcase B1 (`col_z = 0`):** Every `M_r` is independent of `z`, so `Annihilates M lastDir` holds automatically! By Flagship 1's first mixed-difference identity at `w = lastDir`,
        $$B(x) \;=\; (\Delta_{\mathrm{lastDir}} F)(x, 0) \;\equiv\; \mathrm{contractBiv2}\ M_x\ (\beta(\mathrm{lastDir})) \pmod{\mathrm{PolyLt}\ N\ (D - 2)}.$$
        Consequently,
        $$H(x) \;=\; F_0(x) + g_0(x) \cdot B(x) \;\equiv\; \prod_{r=0}^{D-1} M_x r (x) \;+\; q_0(x)\, q_1(x) \cdot \mathrm{contractBiv2}\ M_x\ (\beta(\mathrm{lastDir})) \pmod{\mathrm{PolyLe}\ N\ (D - 1)}.$$
        Every degree-`D` term of `H` depends **exclusively** on the `D + 2` linear forms `{M_x 0, …, M_x (D - 1), q_0, q_1}`! Setting `W := (⋂_r ker M_x r) ∩ ker q_0 ∩ ker q_1` yields `codim W ≤ D + 2` (`N ≤ finrank W + (D + 2)`), and every `u ∈ W` annihilates `M_x r`, `q_0`, and `q_1`, forcing `Δ_u H ∈ PolyLe N (D - 2)` (**Branch 2**).
      - **Subcase B2 (`col_z ≠ 0`):** Pick `r₀` with `col_z r₀ = 1` and apply `exists_rowReduce_biv` to zero out `col_z` in every row `t ≠ r₀`. Then `F(x, z) = (m₀(x) + z) · ∏_{t ≠ r₀} L_t(x) + R(x, z)` with `R ∈ PolyLe (N + 1) (D - 1)`, so
        $$H(x) \;=\; (m_0(x) + g_0(x)) \cdot \prod_{t \ne r_0} L_t(x) + R(x, 0) + g_0(x) \cdot (\Delta_{\mathrm{lastDir}} R)(x, 0),$$
        where `Δ_{lastDir} R(x, 0) ∈ PolyLe N (D - 2)`. Because `H ∈ PolyLe N D` by hypothesis while every other term lies in `PolyLe N D`, the `(D + 1)`-product `q_0 · q_1 · ∏_{t ≠ r₀} L_t` MUST lie in `PolyLe N D`. By `exists_row_linDep_of_linProd_mem_polyLe`, the `D + 1` linear forms `{q_0, q_1} ∪ {L_t : t ≠ r₀}` are linearly dependent over `𝔽₂`: `c_0 q_0 + c_1 q_1 + ∑_{t ≠ r₀} c_t L_t = 0` with `(c_0, c_1, c_t) ≠ 0`.
        - If `c_0 = 1, c_1 = 0`: `q_0 ∈ span {L_t : t ≠ r₀}`. If `q_0 ≠ 0`, then `evalLin q_0` annihilates `∏_{t ≠ r₀} L_t` modulo `PolyLe N (D - 1)` (`evalLin_mul_linProdOn_of_comb`) and stabilizes `g_0` inside `PolyLe N 2` (`evalLin_mul_gateQuad_mem_polyLe`), giving `evalLin q_0 * H ∈ PolyLe N D` (**Branch 1**). If `q_0 = 0`, `g_0` has degree `≤ 1` so `H` depends at degree `D` only on `{m_0, q_1} ∪ {L_t : t ≠ r₀}` (`≤ D + 1 ≤ D + 2` forms ⇒ **Branch 2**).
        - If `c_0 = 0, c_1 = 1`: symmetric to `c_0 = 1, c_1 = 0`.
        - If `c_0 = 1, c_1 = 1`: set `ℓ := q_0 + q_1 ∈ span {L_t : t ≠ r₀}`. Over `𝔽₂`, `(q_0 + q_1) q_0 q_1 = q_0² q_1 + q_0 q_1² = 0` (`evalLin_mul_self_pair`), so `evalLin ℓ * g_0 ∈ PolyLe N 2` AND `evalLin ℓ * ∏_{t ≠ r₀} L_t ∈ PolyLe N (D - 1)`. Thus if `ℓ ≠ 0`, `evalLin ℓ * H ∈ PolyLe N D` (**Branch 1**); if `ℓ = 0`, then `q_0 = q_1`, so `g_0` collapses to degree `≤ 1`, leaving `H` dependent at degree `D` only on `{m_0, q_0} ∪ {L_t : t ≠ r₀}` (`≤ D + 1 ≤ D + 2` forms ⇒ **Branch 2**).
        - If `c_0 = 0, c_1 = 0`: `{L_t : t ≠ r₀}` is linearly dependent, so `∏_{t ≠ r₀} L_t ∈ PolyLe N (D - 2)`. Then `m_0 · ∏_{t ≠ r₀} L_t ∈ PolyLe N (D - 1)`, so if `q_0 ≠ 0` (or `q_1 ≠ 0`), `evalLin q_0 * H ∈ PolyLe N D` (**Branch 1**); and if `q_0 = q_1 = 0`, `H ∈ PolyLe N (D - 1)` (**Branch 1**).

Every single subcase closes into Branch 1 or Branch 2 with zero leakage!

### 3.3 Multi-Output Prefix Extraction (`mc_ge_add_of_s1_obstruction`)

Suppose `C : MCCircuit N m` computes `func` with `C.mcSize < D + m`, i.e., `C.mcSize ≤ D + m - 1`:
- If `C.mcSize ≤ D`, take `c = e_0` (`C'` = 0-th output of `C`, size `≤ D`).
- If `C.mcSize > D`, the last `s := C.mcSize - D ≤ m - 1` gates induce an `m × s` output-mask matrix over `𝔽₂`. Since `s < m`, its left kernel contains a nonzero `c ∈ 𝔽₂^m \ {0}` cancelling ALL gates at indices `≥ D`, leaving a single-output `D`-AND circuit `C'` computing `H_c = ∑_j c_j func_j`!
Applying Flagship 4 to `C'` contradicts `(hNoDiv, hHighEss)`. Hence `C.mcSize ≥ D + m` (and identically `B.nonlinearGateCount ≥ D + m`).

### 3.4 Flagships 6 & 7 (`s1SingleTarget`, `s1MultiDisjointTarget`)

For `D ≥ 3` on `N = D + 3` variables, let `T_0 = {0, 1, 2}`, `T_1 = {3, 4, 5}`, and `T_step(t) = {2, t + 5, t + 6}` for `0 ≤ t < D - 3`, and define the homogeneous degree-`D` polynomial:
$$H_D \;=\; m_{\mathrm{univ} \setminus T_0} + m_{\mathrm{univ} \setminus T_1} + \sum_{t=0}^{D-4} m_{\mathrm{univ} \setminus T_{\mathrm{step}}(t)}.$$
Using `faceSum_zeroFace_evalLin_mul_compl3` and `faceSum_zeroFace_boolDiff_compl3`:
- **No linear divisor (`s1SinglePoly_no_divisor`):** Suppose `evalLin ℓ * H_D ∈ PolyLe (D + 3) D`. For every `(D + 1)`-subset `U = univ \ {a, b}`, `faceSum (zeroFace U) (evalLin ℓ * H_D) = ∑_{T ∈ 𝒯, T ⊇ {a, b}} ℓ(T \ {a, b}) = 0`.
  - Taking `{a, b} = {0, 1}` isolates `T_0` ⇒ `ℓ_2 = 0`; `{0, 2}` ⇒ `ℓ_1 = 0`; `{1, 2}` ⇒ `ℓ_0 = 0`.
  - Taking `{a, b} = {3, 4}` isolates `T_1` ⇒ `ℓ_5 = 0`; `{3, 5}` ⇒ `ℓ_4 = 0`; `{4, 5}` ⇒ `ℓ_3 = 0`.
  - By induction on `t < D - 3`, `{2, t + 5}` isolates `T_step(t)` (since `ℓ_{t+5}` is known `0` and no other triple contains `{2, t + 5}` except possibly `T_step(t - 1)` whose third element `t + 4` already has `ℓ_{t+4} = 0`!) ⇒ `ℓ_{t+6} = 0`. Thus `ℓ = 0`!
- **Full essential dimension `D + 3` (`s1SinglePoly_full_ess`):** Suppose `W` has `D + 3 ≤ finrank W + (D + 2)`, so `finrank W ≥ 1`; pick `0 ≠ u ∈ W`. Suppose `boolDiff u H_D ∈ PolyLe (D + 3) (D - 2)`. For every `(D - 1)`-subset `U = univ \ Q` (`|Q| = 4`), `faceSum (zeroFace U) (Δ_u H_D) = ∑_{T ∈ 𝒯, T ⊆ Q} u(Q \ T) = 0`!
  - Testing `Q = {0, 1, 2, k}` for `k ∈ {3, 4}` isolates `T_0` ⇒ `u_3 = u_4 = 0`; `Q = {3, 4, 5, k}` for `k ∈ {0, 1, 2}` isolates `T_1` ⇒ `u_0 = u_1 = u_2 = 0`; `Q = {0, 1, 2, 5}` isolates `T_0` ⇒ `u_5 = 0`; and inductively `Q = {0, 1, 2, t + 6}` isolates `T_0` ⇒ `u_{t+6} = 0`! Thus `u = 0`, contradiction!
- **Exact `4`-AND witness at `D = 3, N = 6` (`s1SingleTarget3_mc_le`):** `x_0 x_1 x_2 + x_3 x_4 x_5` literally uses 4 ANDs: `(x_0 x_1) x_2 + (x_3 x_4) x_5`.
- **Multi-output disjoint blocks (`s1MultiDisjointTarget_mc_ge`, `_b2_nl_ge`):** For any `c ≠ 0`, pick `j_0` with `c_{j_0} = 1` and restrict all blocks `j ≠ j_0` to `false` (`evalBlock_pullback_polyLe`). Every nonzero `ℓ` supported on block `j_0` fails by `s1SinglePoly_no_divisor`, while any `ℓ` nonzero on another block `j_1 ≠ j_0` multiplies a surviving degree-`D` monomial in block `j_0` by a disjoint variable in block `j_1`, creating a degree-`(D + 1)` monomial directly. For `hHighEss`, any subspace `W ≤ 𝔽₂^{r(D + 3)}` with `r(D + 3) ≤ finrank W + (D + 2)` has `finrank W ≥ (r - 1)(D + 3) + 1`, whereas the kernel of coordinate projection onto block `j_0` has dimension `(r - 1)(D + 3)`. By rank-nullity, there exists `u ∈ W` whose `j_0`-block projection `u_{j_0}` is nonzero; pulling back `Δ_u H_c` to block `j_0` reduces immediately to `s1SinglePoly_full_ess`.

---

## 4. Module 4 (`GaloisHodgeDet3.lean`) — Flagship 8 & Rim Walls 43A–43C

### 4.1 Flagship 8 — Minimal-Shared-Variable `GF(2^m)` Hodge-Dual Family (`N = 3m = D + 3`)

Let `m ≥ 2`, `K := GaloisField 2 m`, and fix an `𝔽₂`-basis `b : Module.Basis (Fin m) (ZMod 2) K` (`Track38.gf2Basis`). Index `Fin (3m)` as `(slot, i) ∈ Fin 3 × Fin m` via `gIdx slot i := slot * m + i`. For each output `j : Fin m`, define the degree-`(3m - 3)` polynomial:
$$P_j(x) \;=\; \sum_{i, k, l \in \mathrm{Fin}\ m} \bigl(b.\mathrm{repr}(b_i b_k b_l)\bigr)_j \cdot \mathrm{monom}\bigl(\mathrm{univ} \setminus \{\mathrm{gIdx}\ 0\ i,\; \mathrm{gIdx}\ 1\ k,\; \mathrm{gIdx}\ 2\ l\}\bigr).$$
For any nonzero output combination `c : Fin m → ZMod 2`, let `λ_c : K →ₗ[𝔽₂] ZMod 2` be the nonzero functional `z ↦ ∑_j c_j (b.repr z)_j`. Then `H_c = ∑_j c_j P_j` has degree-`(3m - 3)` coefficient `λ_c(b_i b_k b_l)` on `univ \ {(0,i), (1,k), (2,l)}`, and `0` on every complement of a 3-set that does not hit all three slots `{0, 1, 2}`!

- **No linear divisor (`galois_noDiv_slot0/1/2`):** Suppose `evalLin ℓ * H_c ∈ PolyLe (3m) (3m - 3)`. Write `ℓ` as three field elements `a_0, a_1, a_2 ∈ K` via `a_s := ∑_i ℓ(gIdx s i) b_i`. For every pair `(k, l) ∈ Fin m × Fin m`, evaluating `faceSum` on `univ \ {(1, k), (2, l)}` sums over triples containing `{(1, k), (2, l)}` — which are ONLY `{(0, i), (1, k), (2, l)}` for `i ∈ Fin m`! This gives:
  $$\sum_{i} \ell(\mathrm{gIdx}\ 0\ i) \cdot \lambda_c(b_i b_k b_l) \;=\; \lambda_c(a_0 \cdot b_k \cdot b_l) \;=\; 0 \qquad \forall k, l.$$
  If `a_0 ≠ 0`, choose `z ∈ K` with `λ_c(z) = 1`, set `y = a_0⁻¹ z`, and expand `1` and `y` in basis `b` to contradict `∀ k l, λ_c(a_0 b_k b_l) = 0`! Hence `a_0 = 0`, and symmetrically `a_1 = a_2 = 0`, so `ℓ = 0`!
- **Full essential dimension `3m` (`galois_highEss_slot0/1/2`):** Since `N = 3m` and `D + 2 = 3m - 1`, any `W` with `3m ≤ finrank W + (3m - 1)` has `finrank W ≥ 1`; pick `0 ≠ u ∈ W`. Suppose `Δ_u H_c ∈ PolyLe (3m) (3m - 5)`. Pick `u(gIdx 0 i₀) = 1` (by symmetry across the 3 slots). Since `m ≥ 2`, choose `i₁ ≠ i₀` in `Fin m`, and consider ANY `4`-set `Q = {(0, i₀), (0, i₁), (1, k), (2, l)}`. The ONLY 3-subsets of `Q` hitting all 3 slots are `T_0 = {(0, i₀), (1, k), (2, l)}` and `T_1 = {(0, i₁), (1, k), (2, l)}`, so `faceSum` on `univ \ Q` yields:
  $$u(\mathrm{gIdx}\ 0\ i_1) \cdot \lambda_c(b_{i_0} b_k b_l) \;+\; u(\mathrm{gIdx}\ 0\ i_0) \cdot \lambda_c(b_{i_1} b_k b_l) \;=\; 0 \qquad \forall k, l,$$
  i.e., `λ_c((u(0, i₁) b_{i₀} + u(0, i₀) b_{i₁}) · b_k · b_l) = 0` for all `k, l`! Because `b_{i₀}, b_{i₁}` are linearly independent over `𝔽₂` and `u(0, i₀) = 1`, the element `w := u(0, i₁) b_{i₀} + b_{i₁} ∈ K` is **NONZERO**! Using `w⁻¹` in `K` produces `(k, l)` with `λ_c(w b_k b_l) = 1`, contradiction!
- Applying Flagship 5 yields **`MC, B₂ NL ≥ (3m - 3) + m = 4m - 3`** for EVERY `m ≥ 2`!

### 4.2 Sharpness Rim Walls 43A, 43B, and 43C

1. **Rim Wall 43A (`rimWall43A_lambda_N_sub_2_full_rank`, `∀ k ≥ 2`):**
   Build `k` pairwise gates `u_j = x_{2j} x_{2j+1}` (`k` ANDs), then multiply the `k - 1` linear combinations `u_j + u_{k-1}` (`0 ≤ j ≤ k - 2`) sequentially using `k - 2` ANDs (`prodAffProg`), total **`k + (k - 2) = 2k - 2` AND gates**!
   Expanding `∏_{j=0}^{k-2} (u_j + u_{k-1})` in `𝔽₂` (using `u_{k-1}² = u_{k-1}`):
   - Every subset `S ⊆ {0,…,k-2}` with `S ≠ {0,…,k-2}` multiplies `∏_{j ∈ S} u_j` by `u_{k-1}^{k - 1 - |S|} = u_{k-1}`!
   - Thus the `2^{k-1}` terms split into `S = {0,…,k-2}` (`∏_{j=0}^{k-2} u_j`, degree `2k - 2`, missing pair `k - 1`) plus `k - 1` terms of degree `2k - 2` (`|S| = k - 2`, each missing one pair `j < k - 1`) plus strictly lower-degree terms (`|S| ≤ k - 3`, degree `≤ 2k - 4`)!
   - Therefore `deg(C) = 2k - 2`, and on EVERY `(2k - 2)`-face `univ \ {a, b}` (`a < b`), `faceSum` equals `1` iff `(a, b) = (2j, 2j + 1)` — **EXACTLY the full-rank symplectic form `∑_{j=0}^{k-1} e_{2j} ∧ e_{2j+1}` of rank `2k`**!
2. **Rim Wall 43B (`rimWall43B_deg_n_top3_layers_full_rank`, `∀ k ≥ 1`):**
   Build `u_j = x_{2j} x_{2j+1}` (`k` ANDs), then multiply `∏_{j=0}^{k-1} (u_j + 1)` using `k - 1` ANDs, total **`2k - 1` AND gates**!
   Its ANF is literally `∑_{S ⊆ Fin k} monom (⋃_{j ∈ S} {2j, 2j + 1})`:
   - `|S| = k` gives `monom univ` (`faceSum = 1` at degree `2k`),
   - NO odd-cardinality monomial appears (`faceSum = 0` on EVERY `(2k - 1)`-face!),
   - `|S| = k - 1` gives `faceSum = 1` on `univ \ {a, b}` (`a < b`) iff `(a, b) = (2j, 2j + 1)` (**full symplectic rank `2k`** at degree `2k - 2`!).
3. **Rim Wall 43C (`rimWall43C_bivector_dim_3_at_D5`):**
   The `4`-AND circuit on `8` variables `(x_0,…,x_4, y_0, y_1, y_2)`:
   `g_0 = x_0 x_1`, `g_1 = (g_0 + y_0 + x_2) x_3`, `g_2 = (g_0 + y_0 + x_4) x_2`, `g_3 = (g_1 + y_1)(g_2 + y_2)`
   expands in `ZMod 2` (by `ring_nf` + `z² = z`) to the exact 10-monomial ANF:
   $$H \;=\; x_0 x_1 x_2 x_3 x_4 + x_2 x_3 x_4 y_0 + x_0 x_1 x_2 y_1 + x_0 x_1 x_3 y_2 + x_2 x_3 x_4 + x_2 x_4 y_1 + x_2 x_3 y_2 + x_2 y_0 y_1 + x_3 y_0 y_2 + y_1 y_2.$$
   Its unique degree-5 monomial is `x_0 x_1 x_2 x_3 x_4` (pure `5`-blade), and taking `Δ_{y_0}, Δ_{y_1}, Δ_{y_2}` isolates `x_2 x_3 x_4`, `x_0 x_1 x_2`, `x_0 x_1 x_3` at degree 3 — yielding the `3 × 3` identity matrix (`dim ℬ = 3 = D - 2 > ⌊5/2⌋ = 2`)!
