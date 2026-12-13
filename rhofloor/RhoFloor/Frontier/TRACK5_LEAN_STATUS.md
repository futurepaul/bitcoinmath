# Track 5 Lean 4 Formalization Status (`4D Ghosts`, `Res(⊕)`, `I_bool`-adic Curvature, Mod-2 Lift Rigidity & Rim Walls)

**Formalization file:** [`RhoFloor/Frontier/Track5.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean) (`5,649` lines, `111` proved `theorem`/`lemma` declarations, `51` primary theorems indexed below)

**Verification command & result:**
```bash
cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track5.lean
# Exit code: 0 (ZERO errors, ZERO warnings, ZERO output)
```

**Integrity audit:**
- `sorry`: **0** (only mentioned in header docstring)
- Custom `axiom`: **0**
- `native_decide`: **0**
- `unsafe` / `admit` / linter-suppression options: **0**
- Axiom dependencies: Every single one of the `51` primary theorems was audited via `#print axioms` through `lake env lean --stdin`; every theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.

---

## 1. Master Index of Formalized `[ADVANCE]` and `[WALL]` Theorems

### Block 1 — `[ADVANCE 1]`: 4D-Ghost Seam Conservation, Coordinate Pivots & Signed Dipole Contraction (Theorems 1, 2 & 7)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `sheet_mono_of_bool_sheet_mono` | [Track5.lean:L303](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L303) | Semantic weakening on Boolean points lifts automatically to every `𝔽₂`-algebra extension `K` (including `𝔽₄`) because every linear clause vanishes on a union of linear hyperplanes. |
| `[ADVANCE]` | `leak_res_eq` | [Track5.lean:L474](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L474) | Exact `K`-leakage identity for `Res(⊕)` resolution: `Leak(res(C₁, C₂, l)) = (Leak(C₁) ∩ {l=0}) ∪ (Leak(C₂) ∩ {l=1})`. |
| `[ADVANCE]` | `leak_lin_eq` | [Track5.lean:L506](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L506) | Exact `K`-leakage identity for `Res(⊕)` linear combination rule `lin`. |
| `[ADVANCE]` | `leak_sem2_eq` | [Track5.lean:L574](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L574) | Exact `K`-leakage identity for 2-premise semantic `Sem-Lin` inference (`Leak(D) ⊆ Leak(C₁) ∪ Leak(C₂)`). |
| `[ADVANCE]` | `seam_conservation_cover` | [Track5.lean:L954](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L954) | **Theorem 1 (Seam Conservation):** Any `Res(⊕)` refutation (all 5 syntactic rules + semantic weakening + `Sem-Lin`) from `K`-sound axioms induces a finite cover of `V_K(F)` by axiom sheets (`V_K(F) ⊆ ⋃_{A ∈ Axioms} Sheet_K(A)`). |
| `[ADVANCE]` | `coordinate_pivot_label_cover` | [Track5.lean:L1099](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L1099) | **Theorem 2 (Coordinate-Pivot Labels):** For any `Res(⊕)` derivation over `K`, every non-Boolean ghost `z ∈ V_K(F)` carries a conserved coordinate-pivot label tracking its seam lineage to an axiom sheet. |
| `[ADVANCE]` | `mobius_inversion` | [Track5.lean:L1135](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L1135) | Exact Boolean-lattice Möbius inversion `f(S) = ∑_{T ⊆ S} μ_f(T)` on `Finset (Fin n) → ℤ`. |
| `[ADVANCE]` | `mobius_coord_sum_eq_diff` | [Track5.lean:L1232](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L1232) | Exact coordinate Möbius-weight sum identity `∑_{T ⊆ S, i ∈ T} μ_f(T) = f(S) - f(S \ {i})`. |
| `[ADVANCE]` | `mobius_deg_sum_eq_downward` | [Track5.lean:L1258](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L1258) | Degree-weighted Möbius sum equals `|S|·f(S) - ∑_{i ∈ S} f(S \ {i})`. |
| `[ADVANCE]` | `comDeg_eq_downward_sum` | [Track5.lean:L1279](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L1279) | **Theorem 7(1):** Exact closed form `CoM_deg(f; S) = |S| - (1/f(S)) ∑_{i ∈ S} f(S \ {i})` whenever `f(S) ≠ 0`. |
| `[ADVANCE]` | `boolean_outside_wall_comDeg` | [Track5.lean:L1291](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L1291) | **Theorem 7(2) (Boolean Outside Wall):** For any `0/1` truth table `f` with `f(S) = 1`, `CoM_deg(f; S) = #{i ∈ S | f(S \ {i}) = 0} ∈ [0, |S|]`. |
| `[ADVANCE]` | `positive_lift_overshoot_and_dipole_L1` | [Track5.lean:L1327](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L1327) | **Theorem 7(3) (Integer Suitcase Dipole L₁ Overshoot):** Any nonnegative integer lift `W = f + 2G` (`G ≥ 0`) with `W(S) = 1` shifts `CoM_deg` strictly downward by `2 ∑_{i ∈ S} G(S \ {i})` and pays exact dipole `L₁` overhead. |
| `[ADVANCE]` | `formal_euler_shift_on_bool` | [Track5.lean:L1395](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L1395) | Formal Euler-operator shift identity on Boolean cubes connecting downward-step sums to polynomial degree moments. |
| `[ADVANCE]` | `signed_dipole_contraction_invariance` | [Track5.lean:L1455](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L1455) | **Theorem 7(4) (Signed Dipole Contraction):** Adding/canceling balanced opposite-mass dipoles preserves the algebraic sum and center-of-mass moment invariant identically while changing raw `L₁`/support weight. |

### Block 2 — `[ADVANCE 2]`: Symplectic `IP_b` Lifting (`r_j < b` Threshold) & `K`-Sound `Goldreich4` Pin-to-Clause Transfer (Theorem 3 & Corollary 0)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `single_block_symplectic_pair_of_rank_lt` | [Track5.lean:L1514](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L1514) | Single-block `𝔽₂` symplectic nondegeneracy: if `rank(A_j) < b` on `2b` coordinates, there exists a nontrivial symplectic pair `(x, y)` in `ker(A_j)` with `IP_b(x, y) = 1`. |
| `[ADVANCE]` | `symplectic_ip_lifting_sharp` | [Track5.lean:L1662](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L1662) | **Theorem 3(1) (Sharp `r_j < b` Threshold):** Across `m` independent `IP_b` blocks, if every block restriction has rank `< b`, there exists an explicit `𝔽₄`-ghost solution lifting any `𝔽₂`-target on the blocks while annihilating the linear system. |
| `[ADVANCE]` | `symplectic_ip_rank_b_obstruction` | [Track5.lean:L1811](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L1811) | **Theorem 3(2) (Sharpness at `r_j = b`):** At `rank = b` (killing one full `x`-half or `y`-half of a block), every solution satisfies `IP_b = 0`, proving `r_j < b` is sharp! |
| `[ADVANCE]` | `symplectic_ip_ksound_axiom_rank_and_card` | [Track5.lean:L1865](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L1865) | Any `𝔽₄`-sound linear clause encoding a target-`1` `IP_b` block must achieve rank `≥ b` on that block (hence width `≥ b`), bounding individual axiom sheet cardinality. |
| `[ADVANCE]` | `symplectic_ip_ksound_cover_card_ge_two_pow` | [Track5.lean:L1933](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L1933) | Any `𝔽₄`-sound linear-clause cover of the `𝔽₄`-variety of `m` lifted `IP_b` constraints has exponential cardinality `≥ 2^{...}` from Theorem 1 + Theorem 3. |
| `[ADVANCE]` | `goldreich4PinClauses_width_le_three` | [Track5.lean:L1986](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L1986) | Each `Goldreich4` degree-4 pin `(a₁·a₂ ⊕ b ⊕ c = y)` expands to 3 linear clauses of width `≤ 3`. |
| `[ADVANCE]` | `goldreich4_clauses_ksound` | [Track5.lean:L1994](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L1994) | The 3-clause `Goldreich4` encoding is `K`-sound over EVERY `𝔽₂`-algebra `K` (in particular `𝔽₄`). |
| `[ADVANCE]` | `goldreich4_pin_to_clause_identities` | [Track5.lean:L2090](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L2090) | Exact polynomial-ideal identities relating the 3 clause falsity polynomials to the `Goldreich4` pin polynomial over `𝔽₂[X]` modulo Boolean axioms `X_v² - X_v`. |
| `[ADVANCE]` | `goldreich4_clause_polys_multilinear` | [Track5.lean:L2128](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L2128) | Using `Goldreich4Spec.hDistinct`, all 3 clause falsity polynomials are formally multilinear of total degree `≤ 3`. |
| `[ADVANCE]` | `pc_compile_from_derivations` | [Track5.lean:L2303](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L2303) | General Polynomial Calculus (`PC`) proof compiler preserving `PC` validity and tracking exact degree overhead `d + k`. |
| `[ADVANCE]` | `goldreich4_clause_pc_to_pin_pc` | [Track5.lean:L2383](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L2383) | Any `PC` refutation of the width-3 clause encoding compiles with `O(1)` additive degree overhead (`≤ d + 2`) to a `PC` refutation of the `Goldreich4` pin system. |
| `[ADVANCE]` | `goldreich4_clause_pc_degree_omega_m` | [Track5.lean:L2524](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L2524) | **Unconditional `Ω(m)` `PC` Degree on `Goldreich4` Clauses:** Directly invokes prebuilt `bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional` from `RhoFloor.ResXorEntropyLiftingFloor` to transfer linear `Ω(m)` `PC` degree unconditionally to the 3-clause encoding. |
| `[ADVANCE]` | `pang_goldreich4_resxor_dag_size_bridge` | [Track5.lean:L2548](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L2548) | **Corollary 0 Bridge (Hypothesis-Parameterized):** Explicitly takes Pang Corollary 1.3 (`arXiv:2610.00837`: `PC` degree `D ⇒ Res(⊕)` DAG size `≥ exp(c·D²/n)`) as a clean hypothesis (NOT an axiom!) and unconditionally deduces `exp(Ω(m²/n))` DAG `Res(⊕)` lower bounds on `Goldreich4`. |

### Block 3 — `[ADVANCE 3]`: `I_bool`-adic Expansion, 2-mm Curvature & Characteristic-2 Hasse Nilpotence (Theorems 4, 5 & 6)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `ibool_adic_decomposition_exists_unique` | [Track5.lean:L2917](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L2917) | **Theorem 4 (`I_bool`-adic Basis Theorem):** Every polynomial `C ∈ 𝔽₂[X₁,…,Xₙ]` admits a UNIQUE finitely-supported expansion `C = ∑_γ g_γ · u^γ` with every `g_γ` multilinear and `u_i = X_i² + X_i`. |
| `[ADVANCE]` | `hasseDeriv_pow_two_pow` | [Track5.lean:L3270](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L3270) | **Theorem 6(1) (Characteristic-2 Frobenius Hasse Scaling):** Exact identity `D^{(2^r α)}(f^{2^r}) = (D^{(α)} f)^{2^r}` in `𝔽₂[X₁,…,Xₙ]`. |
| `[ADVANCE]` | `hasseDeriv_pow_two_pow_eq_zero_of_odd` | [Track5.lean:L3332](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L3332) | **Theorem 6(2) (Characteristic-2 Nilpotence):** For any `r ≥ 1` and any multi-index `α` having at least one coordinate not divisible by `2^r`, `D^{(α)}(f^{2^r}) = 0`. |
| `[ADVANCE]` | `hasseDeriv_sq_mixed_zero` | [Track5.lean:L3343](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L3343) | Special case `r = 1`: all mixed second Hasse derivatives `D^{(e_i + e_j)}(f²) = 0` for `i ≠ j`. |
| `[ADVANCE]` | `hasseDeriv_sq_diag_eval` | [Track5.lean:L3351](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L3351) | Special case `r = 1`: diagonal second Hasse derivative `(D^{(2 e_i)}(f²))(b) = ((D^{(e_i)} f)(b))²`. |
| `[ADVANCE]` | `hasseDeriv_squarefree_ibool` | [Track5.lean:L3740](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L3740) | **Theorem 5(1) (Squarefree `I_bool`-adic Jet Identity):** On any Boolean corner `b ∈ 𝔽₂^n` and subset `S`, `(D^{(1_S)} C)(b) = ∑_{T ⊆ S} (Δ_{S \ T} g_{1_T})(b)` connecting Hasse derivatives to discrete Boolean differences of `I_bool`-adic layers. |
| `[ADVANCE]` | `hasse_1mm_tangent_recovery` | [Track5.lean:L3897](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L3897) | **Theorem 5(2) (1-mm Tangent Recovery):** `(D^{(e_i)} C)(b) = (Δ_i g_0)(b) + g_{e_i}(b)`, isolating the exact linear `I_bool`-adic sheet `g_{e_i}` from the Boolean shadow `g_0`. |
| `[ADVANCE]` | `hasse_2mm_mixed_curvature_curl` | [Track5.lean:L3923](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L3923) | **Theorem 5(3) (2-mm Mixed Curvature / Curl Identity):** For `i ≠ j`, `(D^{(e_i+e_j)} C)(b) = (Δ_{ij} g_0)(b) + (Δ_j g_{e_i})(b) + (Δ_i g_{e_j})(b) + g_{e_i+e_j}(b)`. |
| `[ADVANCE]` | `hasse_2mm_diagonal_recovery` | [Track5.lean:L4007](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L4007) | **Theorem 5(4) (2-mm Diagonal Curvature Identity):** `(D^{(2 e_i)} C)(b) = g_{e_i}(b) + (Δ_i g_{e_i})(b) + g_{2 e_i}(b)`, cleanly separating the `u_i²` ghost layer from `u_i`. |
| `[ADVANCE]` | `multilinear_sq_expansion` | [Track5.lean:L4195](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L4195) | Exact `I_bool`-adic square expansion for any multilinear polynomial `f`: `f² = f + ∑_{T ≠ ∅} (… ) u^{1_T}` (exact formula for the square ghost layers of `f`). |

### Block 4 — `[ADVANCE 4]`: Pure Mod-2 Integer-Lift Cut-Rank Rigidity (OpenAI Act II "Weight Doesn't Die" Theorem)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `exists_full_rank_square_submatrix` | [Track5.lean:L4343](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L4343) | Over any field `K`, every matrix `M : Matrix (Fin m) (Fin n) K` admits an `M.rank × M.rank` submatrix with nonzero determinant. |
| `[ADVANCE]` | `mod2_integer_lift_rank_rigidity` | [Track5.lean:L4402](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L4402) | **Unconditional Pure Mod-2 Integer-Lift Rigidity:** For ANY `Z : Matrix (Fin m) (Fin n) ℤ` and `Y : Matrix (Fin m) (Fin n) (ZMod 2)` with `∀ i j, (Z i j : ZMod 2) = Y i j`, **`Y.rank ≤ (Z.map (Int.cast : ℤ → ℚ)).rank`**. |
| `[ADVANCE]` | `even_4d_ghost_rank_rigidity` | [Track5.lean:L4436](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L4436) | **OpenAI Act II "Weight Doesn't Die" Corollary:** For ANY binary `0/1` matrix `Y` and ANY arbitrarily huge integer "even 4D ghost" `G : Matrix (Fin m) (Fin n) ℤ`, `Z = Y + 2·G` satisfies **`(Y.map (Int.cast : ℤ → ZMod 2)).rank ≤ (Z.map (Int.cast : ℤ → ℚ)).rank`**. |

### Block 5 — `[WALL 1]`: Acyclic `IP_h` Raw-Rank Wall (Astra's Killer Control Guarding the Rim)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[WALL]` | `ipMatrixF2_rank` | [Track5.lean:L4482](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L4482) | Over `𝔽₂`, the `2^h × 2^h` inner-product matrix `M_{x,y} = ⟨x, y⟩ mod 2` has exact rank **`h`**. |
| `[WALL]` | `walshMatrixQ_mul_transpose` | [Track5.lean:L4516](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L4516) | Exact Walsh–Hadamard orthogonality over `ℚ`: `W_h · W_hᵀ = 2^h · I_{2^h}` where `(W_h)_{x,y} = (-1)^{⟨x, y⟩}`. |
| `[WALL]` | `walshMatrixQ_rank` | [Track5.lean:L4603](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L4603) | Over `ℚ`, the Walsh matrix `W_h` has exact full rank **`2^h`**. |
| `[WALL]` | `ipMatrixQ_rank` | [Track5.lean:L4622](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L4622) | Over `ℚ`, the `0/1` truth-table matrix of `IP_h` has exact rank **`2^h - 1`** (using `W_h = J - 2·IP_h` and the zero row `x = 0`). |
| `[WALL]` | `acyclic_ip_raw_rank_wall` | [Track5.lean:L4749](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L4749) | **`[WALL 1]` Complete Acyclic `IP_h` Raw-Rank Wall:** Simultaneously certifies for ALL `h ≥ 1`: (1) `rank_{𝔽₂}(IP_h) = h`, (2) `rank_ℚ(W_h) = 2^h`, (3) `rank_ℚ(IP_h) = 2^h - 1`, (4) raw `ℚ`-vs-`𝔽₂` gap is `2^h - 1 - h`, YET (5) `IP_h` is computed by an explicit acyclic formula `ipFormula h` with exactly `h` AND gates and `≤ 2h` total gates! Permanently blocks raw unnormalized `ℚ`-vs-`𝔽₂` rank-gap circuit arguments. |

### Block 6 — `[WALL 2]`: `K`-Soundness, Inference-Node, Minimum `CoM_deg = 2`, Acyclic Negative-Dipole, `q₁₂`-Cancellation & Jet-Cutoff Walls

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[WALL]` | `non_ksound_breaks_seam_conservation` | [Track5.lean:L4778](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L4778) | **`[WALL 2A]` (`K`-Soundness Counterexample):** Concrete `𝔽₂`-unsatisfiable formula `F = {x₀x₁ = 1, x₀ + x₁ = 0}` with a Boolean-sound but NOT `𝔽₄`-sound axiom set whose `𝔽₄`-variety is nonempty (`(ω, ω) ∈ V_{𝔽₄}(F)`), breaking Theorem 1's universal cover (`Sheet_{𝔽₄}(Axioms) = ∅ ⊈ V_{𝔽₄}(F)`). |
| `[WALL]` | `thm2_inference_node_counterexample` | [Track5.lean:L4884](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L4884) | **`[WALL 2B]` (Inference-Node Leak Cover Failure):** Concrete `𝔽₄`-sound `Res(⊕)` refutation on `Fin 2` whose 8-point `𝔽₄`-variety splits disjointly across 3 axiom sheets (`2 + 2 + 4 = 8`), so NO 2-sheet subcover exists — proving inference-node pruning cannot drop below the axiom-sheet cover size. |
| `[WALL]` | `ip_comDeg_eq_two_mul_match_and_min_eq_two` | [Track5.lean:L5178](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L5178) | **`[WALL 2C]` (Minimum `CoM_deg = 2` Witness):** Proves for ALL `h ≥ 1` that on every 1-input `S` of `IP_h`, `CoM_deg(IP_h; S) = 2·|x ∩ y| ≥ 2`, AND certifies the explicit witness `w₀ = {0, h}` achieving `IP_h(w₀) = 1` and exact **`CoM_deg(IP_h; w₀) = 2`**. |
| `[WALL]` | `acyclic_dipole_tree_wall` | [Track5.lean:L5343](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L5343) | **`[WALL 2D]` (Astra's Acyclic Negative-Dipole Tree Wall):** For ALL `d ≥ 1`, an acyclic `COPY₃` + `d`-leaf-AND tree `T_d` has Boolean mod-2 shadow `x₀`, yet `T_d(∅) = 2^d`, `T_d({0}) = 1`, and **`CoM_deg(T_d; {0}) = 1 - 2^d < 0`** with ZERO cycles — proving negative `CoM_deg` alone cannot certify cycle complexity. |
| `[WALL]` | `thm6_q12_cancellation_wall` | [Track5.lean:L5401](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L5401) | **`[WALL 2E-1]` (Astra's `q₁₂`-Cancellation Wall):** For `f = X₀X₁` and `C = f² + u₀u₁`, `C` matches `f` on `𝔽₂²` and has `D^{(e₀+e₁)} C = 1`, yet its unique Theorem-4 `u₀u₁`-coefficient cancels identically to **`g(e₀ + e₁) = 0`**. |
| `[WALL]` | `thm6_jet_cutoff_blindness_wall` | [Track5.lean:L5551](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean#L5551) | **`[WALL 2E-2]` (Astra's Jet-Cutoff Blindness Wall):** For ANY `n ≥ 1`, ANY fixed jet-order cutoff `k`, and ANY `f`, `C = f² + u₀^{2k+1}` agrees with `f²` on EVERY Boolean jet of order `< k`, yet `D^{(e₀)} C = u₀^{2k} ≠ 0`, so `C` is NOT a square (`∀ h, C ≠ h²`). |

---

## 2. `#print axioms` Verification Output

Verified directly against [`RhoFloor/Frontier/Track5.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track5.lean) via `lake env lean --stdin` (exit code `0`):

```text
'RhoFloor.Frontier.Track5.sheet_mono_of_bool_sheet_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.leak_res_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.leak_lin_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.leak_sem2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.seam_conservation_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.coordinate_pivot_label_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.mobius_inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.mobius_coord_sum_eq_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.mobius_deg_sum_eq_downward' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.comDeg_eq_downward_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.boolean_outside_wall_comDeg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.positive_lift_overshoot_and_dipole_L1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.formal_euler_shift_on_bool' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.signed_dipole_contraction_invariance' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track5.single_block_symplectic_pair_of_rank_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.symplectic_ip_lifting_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.symplectic_ip_rank_b_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.symplectic_ip_ksound_axiom_rank_and_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.symplectic_ip_ksound_cover_card_ge_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.goldreich4PinClauses_width_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.goldreich4_clauses_ksound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.goldreich4_pin_to_clause_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.goldreich4_clause_polys_multilinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.pc_compile_from_derivations' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.goldreich4_clause_pc_to_pin_pc' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.goldreich4_clause_pc_degree_omega_m' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.pang_goldreich4_resxor_dag_size_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.ibool_adic_decomposition_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.hasseDeriv_pow_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.hasseDeriv_pow_two_pow_eq_zero_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.hasseDeriv_sq_mixed_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.hasseDeriv_sq_diag_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.hasseDeriv_squarefree_ibool' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.hasse_1mm_tangent_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.hasse_2mm_mixed_curvature_curl' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.hasse_2mm_diagonal_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.multilinear_sq_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.exists_full_rank_square_submatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.mod2_integer_lift_rank_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.even_4d_ghost_rank_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.ipMatrixF2_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.walshMatrixQ_mul_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.walshMatrixQ_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.ipMatrixQ_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.acyclic_ip_raw_rank_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.non_ksound_breaks_seam_conservation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.thm2_inference_node_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.ip_comDeg_eq_two_mul_match_and_min_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.acyclic_dipole_tree_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.thm6_q12_cancellation_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track5.thm6_jet_cutoff_blindness_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 3. Phase 2 Frontier Notes for the Synthesis Thread

Source sketches: [`PHASE2_SKETCH.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/phase2_ac02_frege_and_multicut/PHASE2_SKETCH.md) and [`BRIDGE_REPORT.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/openai_euclidean_tensors/BRIDGE_REPORT.md).

### 3.1 Track 5B — The Depth-3.5 `AC⁰[2]`-Frege Cliff (`o(√log n) ⟶ (log n)^{O(1)}`)

1. **Where the solved ladder ends (late 2026):**
   - **Rung 1 (`Res(⊕)`):** Solved exponentially (Braun `arXiv:2609.23015`, Pang `arXiv:2610.00837`, Alekseev et al. `ECCC TR26-316`); our `goldreich4_clause_pc_degree_omega_m` + `pang_goldreich4_resxor_dag_size_bridge` formally connects `RhoFloor`'s `Goldreich4` PC-degree engine directly into Pang Cor. 1.3.
   - **Rung 2 (`Res(PC_r)`):** Solved for constant `r` (Pang) and pushed to `r = (log n)^{3/2}` via small-majority substitution + CHLLTV correlation bounds (Alekseev–Gryaznov–Pitassi–Robere–Shekhovtsov–Tzameret). Eraser Test 2A confirms Rung 2 preserves `0.0%` false negatives on falsifiers (`0/336`, `0/354`, `0/323` at `t=1,2,3`).
   - **Rung 3 (Depth-3.5 `AC⁰[2]`-Frege, `DNF(PC_b) = ⋁⋀⨁⋀^{[b]}`):** Currently stops at **`b = o(√log n)`**.
   - **Rung 4 (Full constant-depth `AC⁰[2]`-Frege via Buss–Kołodziejczyk–Zdanowski 2015 normal form):** Requires scaling **`b`** from **`o(√log n)`** to **`(log n)^{O(1)}`**.
2. **Exact algebraic cliff blocking naive 2-layer Razborov–Smolensky on Rung 3:**
   - **Loss of one-sidedness (false-negative poisoning):** Across `W = 6` inner `AND`s (`M = 4`), naive 2-layer RS suffers **`75.1% → 63.5% → 41.4%`** false negatives on true falsifiers (`b = 1`) and **`73.7% → 59.1% → 42.0%`** (`b = 2`); suppressing false negatives forces `t₁ > log₂ W`.
   - **Multiplicative degree blowup:** Effective RS degree scales as **`b · t₁ · t₂`** (`b · (log S)²`).
   - **Exponential multiplication-map kernel decay:** For generic degree-`r` polynomials with `D₀ < n/2`, the annihilator of `(1 + P)` inside `𝔽₂[x]_{≤ D₀}` shrinks as **`(D₀ / n)^r`** (at `n = 8, D₀ = 3`: `rk = 64/93` for `r = 1` vs `84/93` for `r = 2` vs `92/93` for `r = 3`; at `D₀ = 1`: kernel drops to `0` at `r ≥ 2`).
   - **Formula Wall vs. Climbable Fence:** `Tseitin ∘ IP₁` genuinely collapses to `PC_deg = 2` (killed by `Res(PC₂)`), whereas `Goldreich4`, bit-PHP, and `Count₃` have no known Rung-3 counterexample — the open fence is measuring error-witness rank for `DNF(PC_b)` *without* melting both layers into a single naive degree-`b·t₁·t₂` polynomial.

### 3.2 Track 5A — The Natural Proofs Wall (`6-bit χ` Blender) & Euclidean-Price Ceiling

1. **Multi-cut + affine degree defeats Astra's `IP_h` control AND `Mod3` / `Maj`:**
   - While `[WALL 1]` (`acyclic_ip_raw_rank_wall`) permanently rules out unnormalized single-cut `ℚ`-vs-`𝔽₂` rank gaps, Phase 2's exhaustive multi-cut invariant **M1** + global degree/affine-restriction invariant **M2** crush `IP₆` (`min_bal_rk = 2`, 3-way min `2`, `Deg = 2`), `IP3_4` (`min_bal_rk = 2`), `AND₁₂` (`1`), `Mod3₁₂` (`min_bal_rk = 3`), and `Maj₁₂` (`7`) against `Oct6 ExistsHC` (`min_bal_rk = 17`, 3-way min `10`, `Deg = 12`, `100%` random 6D affine `deg ≥ 3`).
2. **Real Wall — The Razborov–Rudich Natural Proofs Wall in Miniature (`6-bit χ` 2-round local blender):**
   - A tiny 2-round local nonlinear `6 → 6` permutation-like map (`6-bit χ`, realizable in `O(N)` local gates) **simultaneously crushes `Oct6 ExistsHC` on M1** (`min_bal_rk = 32` vs `17`; 3-way min `15` vs `10`) **AND scores high on M2** (`Deg = 10`, half-subcube mean deg `3.96`, random 6D affine mean deg `3.56`).
   - Combined with `[ADVANCE 4]` (`even_4d_ghost_rank_rigidity`, proving mod-2 rank survives arbitrary even 4D ghosts `Y + 2G`) and the static Euclidean congestion ceiling (`O(N log N)` for single-placement star-bounded Euclidean prices on 1-bit legs), any route beyond `O(N log N)` toward `Ω(N^{1+ε})` must be **non-large (target-specific)** — detecting a global topological/collision invariant (like single-cycle `ExistsHC` or `Element Distinctness`) rather than generic pseudorandomness or raw cut entanglement.
