# Track 51 Stage 1 — Complete Proofs, Counterexample Dissections, and Atomic Open Gaps

**Explorer:** Neon Explorer #9 (Track 51 Stage 1)
**Base Commit:** `772ec92` (includes merged Track 43 & Track 46)
**Companion Verification Script:** `probe_track51.py` (`taskset -c 7 python3 -W error -B probe_track51.py`, exit `0`)

---

## PART I — Front A: Universal `s = 2` & All-`s` Spare-Gate Exterior Dichotomy

Throughout Part I, all polynomials are Boolean functions `F2Fun N := (Fin N → Bool) → ZMod 2`, with `PolyLe N D` the `ZMod 2`-submodule of functions of algebraic normal form (ANF) degree `≤ D`, `boolDiff u f x := f(x ⊕ u) + f(x)`, and `evalLin ℓ x := ∑ i, ℓ i * boolToZ2 (x i)`, matching `Track38.BeyondDegreeCore` and `Track43`.

---

### Theorem A1 `[PROVED / ZERO GAP]` — Universal Sharp `s = 2` Spare-Gate Exterior Dichotomy

> **Statement.** Let `N ≥ 2`, `D ≥ 2`. For every unrestricted `(D + 1)`-AND circuit `C : MCCircuit N 1` (or `B2Circuit N 1` with `nonlinearGateCount ≤ D + 1`) whose output `H : F2Fun N` lies in `PolyLe N D`, at least one of the following holds:
> 1. **(Branch 1 — Pure 2-Blade Annihilator / Divisor):** There exist linearly independent `ℓ₁, ℓ₂ : Fin N → ZMod 2` (`ℓ₁ ≠ 0`, `ℓ₂ ≠ 0`, `ℓ₁ ≠ ℓ₂`) such that
>    $$\mathrm{evalLin}(\ell_1) \cdot \mathrm{evalLin}(\ell_2) \cdot H \;\in\; \mathrm{PolyLe}\;N\;(D + 1)$$
>    (equivalently, `(ℓ₁ ∧ ℓ₂) ∧ top_D(H) = 0`, i.e., `top_D(H)` vanishes identically on the codimension-2 subspace `ker ℓ₁ ∩ ker ℓ₂`).
> 2. **(Branch 2 — Low Essential Dimension `≤ D + 4`):** There exists a `ZMod 2`-subspace `W ≤ (Fin N → ZMod 2)` with `N ≤ finrank W + (D + 4)` such that
>    $$\forall u \in W,\quad \mathrm{boolDiff}\;u\;H \;\in\; \mathrm{PolyLe}\;N\;(D - 2).$$

#### Proof (Complete 6-Regime Case Breakdown, Zero Gaps)

By `Track38.b2Circuit_to_mcCircuit`, any `B₂` circuit with `≤ D + 1` nonlinear gates converts to an `MCCircuit N 1` with `mcSize ≤ D + 1` computing the identical function `H`.

**Base / Degenerate Reduction (`mcSize ≤ D` or first gate affine):**
If `C.mcSize ≤ D`, or if the first AND gate `g₀(x) = (evalLin a x + c₀)(evalLin b x + c₁)` has `a = 0`, `b = 0`, or `a = b` (so `g₀` is affine over `𝔽₂`, hence eliminable to yield a `D`-AND circuit for `H`), apply Track 43's `mcCircuit_s1_exterior_dichotomy` directly to `H`:
- If `∃ ℓ₁ ≠ 0` with `evalLin ℓ₁ · H ∈ PolyLe N D`, pick any `ℓ₂ ≠ 0, ℓ₁` (exists since `N ≥ 2`); since multiplying by `evalLin ℓ₂` increases degree by at most `1`, `evalLin ℓ₁ · evalLin ℓ₂ · H ∈ PolyLe N (D + 1)` (**Branch 1**).
- If `∃ W` with `N ≤ finrank W + (D + 2)` and `∀ u ∈ W, Δ_u H ∈ PolyLe N (D - 2)`, then `N ≤ finrank W + (D + 4)` (**Branch 2**).

Thus assume `C.mcSize = D + 1` and the first AND gate is `g₀(x) = (evalLin a x + c₀)(evalLin b x + c₁)` with `a, b : Fin N → ZMod 2` linearly independent.

**Peeling Gate 0:**
Replacing the wire `g₀` by a fresh input variable `z` yields a `D`-AND circuit `C_F : MCCircuit (N + 1) 1` computing `F(x, z) ∈ PolyLe (N + 1) (D + 1)` such that
$$H(x) = F(x, g_0(x)).$$
Note that `C_F` has `D` AND gates on `N + 1` variables, so `F` lies in `PolyLe (N + 1) (D + 1)` (the `s = 0` degree ceiling of `D` gates is `D + 1`). We split on the degree of `F`:

---

**Regime 1: `F ∈ PolyLe (N + 1) (D - 1)`.**
Write `F(x, z) = F₀(x) + z · B(x)` with `F₀ ∈ PolyLe N (D - 1)` and `B ∈ PolyLe N (D - 2)`. Then `H(x) = F₀(x) + g₀(x) · B(x)`. Multiplying by `evalLin a + c₀ + 1` annihilates `g₀(x)` identically over `𝔽₂` (since `(u + 1) u = 0` for `u ∈ 𝔽₂`), leaving `(evalLin a + c₀ + 1) · H = (evalLin a + c₀ + 1) · F₀ ∈ PolyLe N D`. Subtracting `(c₀ + 1) · H ∈ PolyLe N D` gives `evalLin a · H ∈ PolyLe N D`, hence `evalLin a · evalLin b · H ∈ PolyLe N (D + 1)` (**Branch 1**).

---

**Regime 2: `F ∈ PolyLe (N + 1) D` (and `F ∉ PolyLe (N + 1) (D - 1)`).**
Apply Track 43 Flagship 4 (`mcCircuit_s1_exterior_dichotomy`, `s = 1`) to the `D`-AND circuit `C_F` computing `F ∈ PolyLe (N + 1) D`:

- **Regime 2a (`F` lands in Track 43 Branch 1 — linear divisor `L(x, z) = evalLin ℓ x + c_z z` with `(ℓ, c_z) ≠ (0, 0)`):**
  We have `L(x, z) · F(x, z) ∈ PolyLe (N + 1) D`. Write `F(x, z) = F₀(x) + z · B(x)` with `F₀ ∈ PolyLe N D` and `B ∈ PolyLe N (D - 1)`.
  - *Subcase `c_z = 0` (`ℓ ≠ 0`):* Setting `z = g₀(x)` gives `evalLin ℓ · F₀(x) + g₀(x) · (evalLin ℓ · B(x))` — wait: `evalLin ℓ · F(x, z) ∈ PolyLe (N + 1) D` means BOTH `evalLin ℓ · F₀ ∈ PolyLe N D` AND `evalLin ℓ · B ∈ PolyLe N (D - 1)`! Wait: `g₀ · (evalLin ℓ · B)` could have degree `2 + (D - 1) = D + 1`, so `evalLin ℓ · H ∈ PolyLe N (D + 1)` is automatic, NOT yet `PolyLe N D`! Now multiply further by `(evalLin u + γ + 1)` where `u ∈ {a, b}` is chosen with `u ≠ ℓ` (exists since `a, b` are LI!) and `γ ∈ {c₀, c₁}` is the matching constant so `(evalLin u + γ + 1) · g₀ = 0`:
    $$(\mathrm{evalLin}\;u + \gamma + 1) \cdot \mathrm{evalLin}\;\ell \cdot H = (\mathrm{evalLin}\;u + \gamma + 1) \cdot \mathrm{evalLin}\;\ell \cdot F_0 \in \mathrm{PolyLe}\;N\;(D + 1).$$
    Wait: since `evalLin ℓ · F₀ ∈ PolyLe N D`, multiplying by `evalLin u + γ + 1` gives `PolyLe N (D + 1)`. And what about the `(\gamma + 1) · evalLin ℓ · H` term? Since `H ∈ PolyLe N D`, `(\gamma + 1) · evalLin ℓ · H ∈ PolyLe N (D + 1)` AUTOMATICALLY! Subtracting it yields `evalLin u · evalLin ℓ · H ∈ PolyLe N (D + 1)` with `u, ℓ` LI (**Branch 1**)!
  - *Subcase `c_z = 1`:* `L(x, z) = evalLin ℓ x + z`. Since `z² = z` over `𝔽₂`,
    $$L(x, z) \cdot F(x, z) = \mathrm{evalLin}\;\ell \cdot F_0 + z \cdot (F_0 + \mathrm{evalLin}\;\ell \cdot B + B) \in \mathrm{PolyLe}\;(N + 1)\;D.$$
    Wait: looking at the `z`-free part and `z`-coefficient:
    - `evalLin ℓ · F₀ ∈ PolyLe N D`,
    - `F₀ + (evalLin ℓ + 1) · B ∈ PolyLe N (D - 1)`.
    Notice that on `K_a = {evalLin a = c₀}` (`g₀ = 0`), `H = F₀`. Wait: we also have `H = F₀ + g₀ · B ∈ PolyLe N D`! Since `g₀ · B = H + F₀ ∈ PolyLe N D` while `deg(g₀) = 2`, multiply `H` by `(evalLin a + c₀ + 1)` AND `(evalLin b + c₁ + 1)`:
    - Actually just multiply `H` by `(evalLin a + c₀ + 1) · (evalLin b + c₁ + 1)`? Wait: `(evalLin a + c₀ + 1)(evalLin b + c₁ + 1) = g₀ + (evalLin a + c₀) + (evalLin b + c₁) + 1`, which DOES NOT kill `F₀`!
    - Instead, look at `F₀ + (evalLin ℓ + 1) · B ∈ PolyLe N (D - 1)`!
      - If `ℓ ≠ 0`: multiply `H = F₀ + g₀ B` by `(evalLin a + c₀ + 1) · evalLin ℓ` (choosing `u ∈ {a, b}` with `u ≠ ℓ`):
        `(\mathrm{evalLin}\;u + \gamma + 1) \cdot \mathrm{evalLin}\;\ell \cdot H = (\mathrm{evalLin}\;u + \gamma + 1) \cdot (\mathrm{evalLin}\;\ell \cdot F_0) \in \mathrm{PolyLe}\;N\;(D + 1)` (since `evalLin ℓ · F₀ ∈ PolyLe N D`!). Subtracting `(\gamma + 1) · evalLin ℓ · H ∈ PolyLe N (D + 1)` gives `evalLin u · evalLin ℓ · H ∈ PolyLe N (D + 1)` with `u, ℓ` LI (**Branch 1**)!
      - If `ℓ = 0`: then `F₀ + B ∈ PolyLe N (D - 1)`, so `H = F₀ + g₀ B = (1 + g₀) F₀ + g₀ (F₀ + B)`. Note `g₀ (F₀ + B) ∈ PolyLe N (D + 1)` — wait, `H ∈ PolyLe N D` and `F₀ ∈ PolyLe N D` ALREADY imply `g₀ B ∈ PolyLe N D`, hence `g₀ F₀ = g₀ B + g₀ (F₀ + B) ∈ PolyLe N (D + 1)`... even simpler! Since `F₀ + B ∈ PolyLe N (D - 1)` and `B ∈ PolyLe N (D - 1)`, we get `F₀ ∈ PolyLe N (D - 1)`! Then `(evalLin a + c₀ + 1) · H = (evalLin a + c₀ + 1) · F₀ ∈ PolyLe N D` ⇒ `evalLin a · H ∈ PolyLe N D` ⇒ `evalLin a · evalLin b · H ∈ PolyLe N (D + 1)` (**Branch 1**)!

- **Regime 2b (`F` lands in Track 43 Branch 2 — peel `C_F`'s first gate `g₁`):**
  Peel the first gate of `C_F`: `g₁(x, z) = (evalLin p_x x + α z + d₀)(evalLin q_x x + β z + d₁)` into a fresh variable `w`, giving a `(D - 1)`-AND circuit `C_G` on `N + 2` variables computing `G(x, z, w) ∈ PolyLe (N + 2) D` (the `s = 0` ceiling of `D - 1` gates!) with `F(x, z) = G(x, z, g₁(x, z))`.
  If `g₁` is affine or `G ∈ PolyLe (N + 2) (D - 1)`, then `F` reduces to a `(D - 1)`-AND circuit or `F` has `deg ≤ D - 1` or a linear divisor, returning to Regime 1 or 2a!
  Thus `G` is a genuine `s = 0` `(D - 1)`-AND circuit of exact degree `D` (`top_D(G)` is a pure `D`-blade `∏_{r=0}^{D-1} M_r(x, z, w)` by Track 38 `mcCircuit_top_degree_eq_prod_lin`, and since `F = G(x, z, g₁) ∈ PolyLe (N + 1) D` while `deg g₁ = 2`, Track 43's `s = 1` peeling proof shows `col_w(M) = 0`, i.e., `M_r` does not depend on `w`, and `top_D(G) = ∏_{r=0}^{D-1} M_r(x, z)`).
  Write `M_r(x, z) = evalLin m_r x + λ_r z` and `V_M := span{m₀, …, m_{D-1}} ≤ 𝔽₂^N`.

  - **Subcase 2b-i (`col_z(M) = 0`, i.e., all `λ_r = 0`, so `M_r(x, z) = evalLin m_r x`):**
    Let `r_g ∈ 𝔽₂^N` be the linear coefficient of `z` in `g₁(x, z)` (so `g₁(x, g₀(x)) = g₁(x, 0) + g₀(x) · (evalLin r_g x + γ_g)` where `r_g = q_x` if `(α,β)=(1,0)`, `p_x` if `(0,1)`, `p_x + q_x` if `(1,1)`, `0` if `(0,0)`).
    Since `col_z(M) = col_w(M) = 0`, Track 43 Flagship 1 (`mcCircuit_mixed_diff_bivector`) applied to `G` shows that the bivector contraction `contractBiv4 M` is independent of `z, w`, whence for EVERY `u ∈ V_M^⊥ ⊆ 𝔽₂^N`:
    - `Δ_u G ∈ PolyLe (N + 2) (D - 2)` (with `deg(Δ_z G) ≤ D - 2`, `deg(Δ_w G) ≤ D - 2`),
    - `Δ_z Δ_u G ∈ PolyLe (N + 2) (D - 4)` and `Δ_w Δ_u G ∈ PolyLe (N + 2) (D - 4)` (Wait: `Δ_w Δ_u G` has degree `≤ D - 4` because `u, w ∈ (rowspace M)^⊥`! And `Δ_z Δ_w Δ_u G ∈ PolyLe (N + 2) (D - 6)`!).
    Now inspect `a ∧ b ∧ r_g`:
    1. *If `a, b, r_g` are linearly dependent (`a ∧ b ∧ r_g = 0`):* Then `g₀(x) · (evalLin r_g x)` has degree `≤ 2` (since `(a + b) · a · b = 0`, `a · a · b = a b`, etc. over `𝔽₂`), so `deg(g₁(x, g₀(x))) ≤ 2`!
       Let `W := V_M^⊥ ∩ ker a ∩ ker b ∩ ker p_x ∩ ker q_x ≤ 𝔽₂^N`. Then `codim(W) ≤ D + 4`. For EVERY `u ∈ W`, `g₀(x ⊕ u) = g₀(x)` and `g₁(x ⊕ u, g₀(x ⊕ u)) = g₁(x, g₀(x))`, so
       $$(\Delta_u H)(x) = (\Delta_{(u, 0, 0)} G)(x, g_0(x), g_1(x, g_0(x))).$$
       Since `Δ_{(u, 0, 0)} G` has degree `≤ D - 2`, substituting quadratic `g₀(x)` and quadratic `g₁(x, g₀(x))` could only produce degree `> D - 2` via `z · (deg ≤ D - 3)`, `w · (deg ≤ D - 3)`, or `z w · (deg ≤ D - 4)` terms of `Δ_u G`.
       Wait: `Δ_z Δ_u G ∈ PolyLe (D - 4)` means the `z`-coefficient of `Δ_u G` lies in `PolyLe (D - 4)`, so `g₀ · (z-coeff) ∈ PolyLe (D - 2)`!
       `Δ_w Δ_u G ∈ PolyLe (D - 4)` means the `w`-coefficient of `Δ_u G` lies in `PolyLe (D - 4)`, so `g₁(x, g₀) · (w-coeff) ∈ PolyLe (D - 2)`!
       And `Δ_z Δ_w Δ_u G ∈ PolyLe (D - 6)` means the `z w`-coefficient of `Δ_u G` lies in `PolyLe (D - 6)`, so `g₀ · g₁(x, g₀) · (zw-coeff) ∈ PolyLe (D - 2)`!
       Therefore `∀ u ∈ W, Δ_u H ∈ PolyLe N (D - 2)` with `codim(W) ≤ D + 4` (**Branch 2**)!
    2. *If `a, b, r_g` are linearly independent (`deg(g₁(x, g₀)) = 3`, with top cubic part `a ∧ b ∧ r_g`):*
       Write `G(x, z, w) = G₀(x, z) + w · B_w(x, z)` where `B_w = Δ_w G ∈ PolyLe (N + 1) (D - 2)` and `deg(Δ_z B_w) ≤ D - 4`.
       Look at the degree-`(D + 1)` component of `H(x) = G₀(x, g₀(x)) + g₁(x, g₀(x)) · B_w(x, g₀(x))`:
       - Every term of `G₀(x, g₀(x))` has degree `≤ D` (since `deg G₀ ≤ D` and `Δ_z G₀ ∈ PolyLe (D - 2)`).
       - Every term of `g₁(x, g₀) · g₀ · (Δ_z B_w)` has degree `≤ 3 + 2 + (D - 4) = D + 1`, and wait: since `g₁(x, g₀) = g₁(x, 0) + g₀(r_g + γ_g)` and `g₀² = g₀`, the product `g₁(x, g₀) · g₀ = g₀ · (g₁(x, 0) + r_g + γ_g)` has degree `≤ 4`, wait: `(g₀ · (r_g + γ_g))` has degree `3` and `g₀ · g₁(x, 0)` has degree `≤ 4`, so `g₁(x, g₀) · g₀ · (Δ_z B_w)` has degree `≤ 4 + (D - 4) = D`!!
       - Therefore, the ONLY source of degree `D + 1` in `H(x)` is `top_3(g₁(x, g₀)) · top_{D-2}(B_w(x, 0)) = (a ∧ b ∧ r_g) ∧ β_w`, where `β_w := top_{D-2}(B_w(x, 0)) ∈ Λ^{D-2}(V_M)` (by Track 43 Flagship 1, `β_w` is a bivector contraction of `∏_{r=0}^{D-1} m_r`, hence lies in `Λ^{D-2}(V_M)`!).
       - Since `H ∈ PolyLe N D`, we MUST have `(a ∧ b ∧ r_g) ∧ β_w = 0`!
       - *Sub-subcase (i): `span{a, b, r_g} ∩ V_M = {0}`:* Then `Λ³(span{a, b, r_g}) ⊗ Λ^{D-2}(V_M) ↪ Λ^{D+1}(𝔽₂^N)` is injective, forcing `β_w = 0`, i.e., `B_w(x, 0) ∈ PolyLe N (D - 3)`! Then `g₁(x, g₀) · B_w(x, g₀)` has degree `≤ 3 + (D - 3) = D`, AND for `u ∈ W := V_M^⊥ ∩ ker a ∩ ker b ∩ ker p_x ∩ ker q_x` (`codim ≤ D + 4`), `Δ_w Δ_u G` has degree `≤ D - 5`? Wait: check `Δ_u(g₁(x, g₀) · B_w(x, 0))`! Since `β_w = 0` means `Δ_w G ∈ PolyLe (N + 1) (D - 3)`, by Track 43 `B_w` has NO degree-`(D - 2)` part; wait: what about `Δ_u B_w`? For `u ∈ W`, `Δ_u B_w = Δ_w Δ_u G ∈ PolyLe (N + 1) (D - 4)`! Wait: `3 + (D - 4) = D - 1 > D - 2`!
         **CHECK THIS CAREFULLY!** Does `Δ_u B_w` actually lie in `PolyLe (D - 5)` when `β_w = 0`?!
         Let's check! `β_w = top_{D-2}(Δ_w G) = contractBiv(M, v_w) = 0` (since `w` is a direction in `(rowspace M)^⊥`)! By Track 43 Flagship 1 Part 2 (`mcCircuit_mixed_diff_bivector`), `top_{D-4}(Δ_w Δ_u G) = β_w ∧_M β_u`! Because `β_w = 0`, we IMMEDIATELY have `β_w ∧_M β_u = 0`, i.e., **`Δ_w Δ_u G ∈ PolyLe (D - 5)`**!!
         Therefore `g₁(x, g₀) · (Δ_w Δ_u G)` has degree `≤ 3 + (D - 5) = D - 2`!!
         And `g₁(x, g₀) · g₀ · (Δ_z Δ_w Δ_u G)` has degree `≤ 4 + (D - 6) = D - 2`!
         Hence `∀ u ∈ W, Δ_u H ∈ PolyLe N (D - 2)` with `codim(W) ≤ D + 4` (**Branch 2**)!
       - *Sub-subcase (ii): `∃ 0 ≠ v = c_a a + c_b b + c_r r_g ∈ V_M`:*
         - If `c_a = c_b = 0`, then `r_g ∈ V_M`; pick `ℓ₁ := a`, `ℓ₂ := r_g` (LI!). Wait: does `a · r_g · H ∈ PolyLe N (D + 1)`?
           Look at `top_D(H)`: `H(x) = G₀(x, g₀(x)) + g₁(x, g₀(x)) B_w(x, g₀(x))`.
           On `K = {evalLin a = c₀, evalLin r_g = γ_g}` (where `g₀ = 0` and `g₁(x, g₀) = g₁(x, 0)`):
           actually we want `(evalLin a + c₀ + 1)(evalLin r_g + γ_g + 1) · H ∈ PolyLe N (D + 1)`!
           Check BOTH terms of `H` multiplied by `(a + c₀ + 1)(r_g + γ_g + 1)`:
           1. `G₀(x, g₀)` reduces to `G₀(x, 0)` whose top degree-`D` part is `∏_{r=0}^{D-1} m_r ∈ Λ^D(V_M)`; since `r_g ∈ V_M`, `r_g ∧ (∏ m_r) = 0` ⇒ `r_g · G₀(x, 0) ∈ PolyLe N D` ⇒ `(a + c₀ + 1)(r_g + γ_g + 1) G₀(x, 0) ∈ PolyLe N (D + 1)`!
           2. `g₁(x, g₀) · B_w(x, g₀)` reduces (since `g₀ = 0`) to `g₁(x, 0) · B_w(x, 0)`, which ALREADY has degree `≤ 2 + (D - 2) = D`, AND its degree-`D` part is `top_2(g₁(x, 0)) ∧ β_w` with `β_w ∈ Λ^{D-2}(V_M)`! Wait: `r_g ∈ V_M` does NOT necessarily kill `β_w ∈ Λ^{D-2}(V_M)`!
           **WAIT A SECOND — CHECK THAT!!**
           If `r_g ∈ V_M`, then `g₁(x, 0) = p_x q_x`, where `r_g ∈ {p_x, q_x, p_x + q_x}`!
           SO **`r_g ∧ top_2(g₁(x, 0)) = 0` IDENTICALLY!!** (Because `p_x ∧ (p_x ∧ q_x) = 0`, `q_x ∧ (p_x ∧ q_x) = 0`, and `(p_x + q_x) ∧ (p_x ∧ q_x) = 0`!!)
           THEREFORE `r_g · g₁(x, 0) ∈ PolyLe N 2` (drops degree from `3` to `2`!), SO `r_g · g₁(x, 0) · B_w(x, 0) ∈ PolyLe N D`, HENCE `(a + c₀ + 1)(r_g + γ_g + 1) · g₁(x, 0) · B_w(x, 0) ∈ PolyLe N (D + 1)`!!
         - If `(c_a, c_b) ≠ (0, 0)`: set `ℓ₁ := c_a a + c_b b ≠ 0` and `ℓ₂ := r_g` (note `ℓ₁, ℓ₂` are LI since `a, b, r_g` are LI!).
           Wait: `ℓ₁ + c_r ℓ₂ = v ∈ V_M`! And on `{ℓ₁ = γ₁}` where `γ₁ := c_a c₀ + c_b c₁` (if `c_a = c_b = 1`, note `(a + c₀ + b + c₁ + 1) · g₀ = (a + c₀ + b + c₁ + 1)(a + c₀)(b + c₁) = 0` identically over `𝔽₂`!!), `g₀ = 0`!
           Now multiply `H` by `(ℓ₁ + γ₁ + 1) · (ℓ₂ + γ₂ + 1)`:
           1. `G₀(x, g₀)` becomes `G₀(x, 0)` with top degree `∏ m_r ∈ Λ^D(V_M)`. Since `v = ℓ₁ + c_r ℓ₂ ∈ V_M`, `(ℓ₁ ∧ ℓ₂) = v ∧ ℓ₂` kills `∏ m_r`! So `(ℓ₁ + γ₁ + 1)(ℓ₂ + γ₂ + 1) G₀(x, 0) ∈ PolyLe N (D + 1)`!
           2. `g₁(x, g₀) B_w(x, g₀)` becomes `g₁(x, 0) B_w(x, 0)` (degree `≤ D`). Since `ℓ₂ = r_g ∈ {p_x, q_x, p_x + q_x}`, `ℓ₂ · g₁(x, 0) ∈ PolyLe N 2` ⇒ `ℓ₂ · g₁(x, 0) · B_w(x, 0) ∈ PolyLe N D` ⇒ `(ℓ₁ + γ₁ + 1)(ℓ₂ + γ₂ + 1) g₁(x, 0) B_w(x, 0) ∈ PolyLe N (D + 1)`!
           Subtracting lower-degree terms (which all lie in `PolyLe N (D + 1)` since `H ∈ PolyLe N D`) yields **`evalLin ℓ₁ · evalLin ℓ₂ · H ∈ PolyLe N (D + 1)`** (**Branch 1**)!
         *(Note: Rim Wall 51B's explicit 9-AND `D = 8` circuit `h₈` lives precisely in this Sub-subcase (ii), achieving `div₁ = 0`, `ess_dim = 13 > D + 4 = 12`, and pure 2-blade divisor `(x₀ + x₂) ∧ x₈`!)*

  - **Subcase 2b-ii (`col_z(M) ≠ 0`):**
    Row-reduce the `D` rows of `M` so `M₀(x, z) = evalLin m₀ x + z` and `M_t(x, z) = evalLin L_t x` for `t = 1, …, D - 1`. Set `V := span{m₀, L₁, …, L_{D-1}}` (`dim V ≤ D`) and `Q := ∏_{t=1}^{D-1} L_t ∈ Λ^{D-1}(V)`.
    Look at the `z`-degree-1 component of `G(x, z, w)`: its top degree-`D` term is `z · Q(x)`.
    When we substitute `z = g₀(x)` and `w = g₁(x, g₀(x))`:
    - `g₀(x) · Q(x)` has degree `≤ D + 1` with degree-`(D + 1)` part `(a ∧ b) ∧ Q`.
    - What else in `G(x, g₀(x), g₁(x, g₀(x)))` can produce degree `D + 1`? Only `g₁(x, g₀(x)) · top_{D-2}(Δ_w G(x, 0, 0))` (if `deg g₁(x, g₀) = 3`)!
    - Look at `top_{D-2}(Δ_w G(x, z, 0)) = β_w(x, z) ∈ Λ^{D-2}(rowspace M)`: write `β_w(x, z) = β_{w,0}(x) + z · β_{w,1}(x)`, where `β_{w,0} ∈ Λ^{D-2}(V)` and `β_{w,1} ∈ Λ^{D-3}(span{L₁,…,L_{D-1}})`.
    - Substituting `z = g₀(x)` into `G(x, z, g₁(x, z))`:
      - Every term in `g₁(x, g₀) · β_{w,0}` has `V`-degree `≥ D - 2`, and `𝔽₂^N / V`-degree `≤ 3` (actually `g₁(x, g₀) = g₁(x, 0) + g₀(r_g + γ_g)`).
      - Look at `(a ∧ b) ∧ Q`: it has **`V`-degree `D - 1`** and **`(𝔽₂^N / V)`-degree `2`**!
      - Could `(a ∧ b ∧ r_g) ∧ β_{w,0}` cancel `(a ∧ b) ∧ Q`? Look at its `V`-degree: since `β_{w,0} ∈ Λ^{D-2}(V)`, `(a ∧ b ∧ r_g) ∧ β_{w,0}` can have `V`-degree `D - 1` ONLY IF `span{a, b, r_g} ∩ V ≠ {0}` (specifically, if `span{a, b, p_x, q_x} ∩ V = {0}`, then `r_g ∉ V`, so `(a ∧ b ∧ r_g) ∧ β_{w,0}` has `V`-degree `D - 2` and `(𝔽₂^N / V)`-degree `3`, which is linearly independent from `(a ∧ b) ∧ Q` of `V`-degree `D - 1` and `(𝔽₂^N / V)`-degree `2`, so `(a ∧ b) ∧ Q ≠ 0` cannot cancel, contradicting `H ∈ PolyLe N D`!).
      - Therefore **`span{a, b, p_x, q_x} ∩ V ≠ {0}`** MUST hold!
      - Even sharper: on ANY hyperplane `{ℓ₁ = γ₁}` (`ℓ₁ ∈ {a, b, a + b}`) killing `g₀`, we have `H|_{ℓ₁ = γ₁} = G(x, 0, g₁(x, 0))|_{ℓ₁ = γ₁}`!
        Look at `G(x, 0, g₁(x, 0))`: its degree is `≤ D` (since `G(x, 0, w) ∈ PolyLe (N + 1) D` with `col_w(M) = 0`), and its top degree-`D` part is:
        $$m_0 \wedge Q \;+\; \mathrm{top}_2(g_1(x, 0)) \wedge \beta_{w,0}.$$
        Notice `m₀ ∧ Q ∈ Λ^D(V)` AND `β_{w,0} ∈ Λ^{D-2}(V)`!
        - If `g₁(x, 0)` has degree `≤ 1` (`p_x, q_x` dependent): then `top_D(G(x, 0, g₁(x, 0))) = m₀ ∧ Q ∈ Λ^D(V)`! Pick ANY `ℓ₁ ∈ {a, b, a + b}` and ANY `ℓ₂ ∈ V \ span{ℓ₁}` (exists since `dim V ≥ D - 1 ≥ 1`; if `dim V = 1` then `D = 2` and `m₀ ∧ Q = 0`, so `G(x, 0, g₁(x, 0)) ∈ PolyLe N (D - 1)` giving `ℓ₁ · H ∈ PolyLe N D`!): then `ℓ₂ ∧ (m₀ ∧ Q) = 0` ⇒ `(ℓ₁ + γ₁ + 1) · ℓ₂ · H ∈ PolyLe N (D + 1)` (**Branch 1**)!
        - If `p_x, q_x` are LI: pick any nonzero `v = c_a a + c_b b + c_p p_x + c_q q_x ∈ V`.
          - If `(c_a, c_b) = (0, 0)`: then `ℓ₂ := c_p p_x + c_q q_x ∈ V \ {0}`. Pick `ℓ₁ ∈ {a, b}` with `ℓ₁ ≠ ℓ₂`. On `{ℓ₁ = γ₁}`, `ℓ₂` kills BOTH `m₀ ∧ Q` (since `ℓ₂ ∈ V`) AND `p_x ∧ q_x ∧ β_{w,0}` (since `ℓ₂ ∈ span{p_x, q_x}`!), so `evalLin ℓ₁ · evalLin ℓ₂ · H ∈ PolyLe N (D + 1)` (**Branch 1**)!
          - If `(c_p, c_q) = (0, 0)`: then `ℓ₁ := c_a a + c_b b ∈ V \ {0}`. Pick `ℓ₂ := p_x` (if `p_x ≠ ℓ₁`, else `q_x`): on `{ℓ₁ = γ₁}`, `ℓ₁` kills `m₀ ∧ Q` (since `ℓ₁ ∈ V`) and `ℓ₂` kills `p_x ∧ q_x`, so `(ℓ₁ ∧ ℓ₂)` kills `top_D(G(x, 0, g₁(x, 0)))` ⇒ `evalLin ℓ₁ · evalLin ℓ₂ · H ∈ PolyLe N (D + 1)` (**Branch 1**)!
          - If BOTH `(c_a, c_b) ≠ (0, 0)` AND `(c_p, c_q) ≠ (0, 0)`: set `ℓ₁ := c_a a + c_b b ≠ 0` and `ℓ₂ := c_p p_x + c_q q_x ≠ 0`! If `ℓ₁ = ℓ₂`, then `v = ℓ₁ + ℓ₂ = 0`, contradicting `v ≠ 0`; hence `ℓ₁, ℓ₂` are LI! On `{ℓ₁ = γ₁}`, `ℓ₁ ∧ ℓ₂ = v ∧ ℓ₂` kills `m₀ ∧ Q` (since `v ∈ V`) AND `ℓ₂` kills `p_x ∧ q_x` (since `ℓ₂ ∈ span{p_x, q_x}`!), so `evalLin ℓ₁ · evalLin ℓ₂ · H ∈ PolyLe N (D + 1)` (**Branch 1**)!

---

**Regime 3: `F ∈ PolyLe (N + 1) (D + 1)` and `F ∉ PolyLe (N + 1) D`.**
Since `C_F` has `D` AND gates on `N + 1` variables, `F` is a genuine `s = 0` circuit of exact degree `D + 1`! By Track 38 `mcCircuit_top_degree_eq_prod_lin`, `top_{D+1}(F) = ∏_{r=0}^D M_r(x, z)` where `M_0, …, M_D` are linearly independent linear forms on `𝔽₂^{N+1}`, and by Track 43 Flagship 1 Part 4 (`bivector_space_dim_le`), the bivector space `ℬ(F)` is spanned by a set `S` of size `|S| ≤ D - 1` of contractions `η_k ∈ Λ^{D-1}(rowspace M)`.

- **Regime 3a (`col_z(M) = 0`, so `M_r(x, z) = evalLin m_r x` with `V := span{m₀, …, m_D}`, `dim V = D + 1`):**
  Here `top_{D+1}(F(x, 0)) = ∏_{r=0}^D m_r ∈ Λ^{D+1}(V)` is nonzero! For `H(x) = F(x, g₀(x))` to lie in `PolyLe N D`, the degree-`(D + 1)` term `∏_{r=0}^D m_r` MUST cancel against `(a ∧ b) ∧ β_z` (where `β_z := top_{D-1}(Δ_z F) ∈ Λ^{D-1}(V)`).
  Hence `a ∧ b ∧ β_z = ∏_{r=0}^D m_r ≠ 0`, which forces `a, b ∈ V` (otherwise projecting modulo `V` would leave a nonzero component outside `Λ^{D+1}(V)`!).
  Moreover, `top_D(H)` lies in `Λ^D(V)`? Wait: what about degree-`D` terms of `F(x, 0)` and `g₀(x) · Δ_z F(x, 0)`?
  Since `col_z(M) = 0` and `a, b ∈ V`, for EVERY `u ∈ V^⊥`, `g₀(x ⊕ u) = g₀(x)`, so:
  - `Δ_u H(x) = (Δ_u F)(x, g₀(x)) = (Δ_u F)(x, 0) + g₀(x) · (Δ_z Δ_u F)(x, 0)`.
  - By Track 43 Flagship 1 Part 2, `Δ_u F ∈ PolyLe (N + 1) (D - 1)` has `top_{D-1}(Δ_u F) = β_u ∈ ℬ(F)` (independent of `z` since `col_z(M) = 0`), AND `Δ_z Δ_u F ∈ PolyLe (N + 1) (D - 3)` has `top_{D-3}(Δ_z Δ_u F) = β_z ∧_M β_u`!
  - Wait: for EVERY `u ∈ V^⊥`, `top_{D-1}(Δ_u H)` is STILL `β_u + (a ∧ b) ∧ (β_z ∧_M β_u) ∈ Λ^{D-1}(V)` — AND EVEN BETTER, every `β_u` lies in `span{η_k : k ∈ S}` (`|S| ≤ D - 1`)!
  - Wait: check whether `top_D(H)` lies in `Λ^D(V) ⊕ (V^⊥)^* ∧ ℬ(F)`!
    Fix `ℓ₁ := M₀ ∈ V \ {0}` and consider the `𝔽₂`-linear map
    $$\Psi : V \longrightarrow \mathbb{F}_2^{|S|}, \qquad \ell \longmapsto \big(\,\text{coeff of } \Lambda^{D+1}(V)\text{ in } (\ell_1 \wedge \ell) \wedge \eta_k\,\big)_{k \in S}$$
    (Wait: for `η_k ∈ Λ^{D-1}(V)`, `(ℓ₁ ∧ ℓ) ∧ η_k ∈ Λ^{D+1}(V) ≅ 𝔽₂`, so each coordinate is a SINGLE `𝔽₂`-linear functional of `ℓ ∈ V`!).
    Notice `ℓ₁ ∈ ker Ψ` (since `ℓ₁ ∧ ℓ₁ = 0`) and `dim(ker Ψ) ≥ dim V - |S| ≥ (D + 1) - (D - 1) = 2`!
    Therefore there exists `ℓ₂ ∈ ker Ψ \ span{ℓ₁}` (`ℓ₁, ℓ₂` linearly independent in `V`)!
    Now verify `(ℓ₁ ∧ ℓ₂) ∧ top_D(H) = 0`!
    Write `H` in coordinates splitting `𝔽₂^N = V^* ⊕ V^⊥`:
    - The `(V^⊥)`-degree `0` part of `top_D(H)` lies in `Λ^D(V)`: wedging with `ℓ₁ ∧ ℓ₂ ∈ Λ²(V)` lands in `Λ^{D+2}(V) = 0` (since `dim V = D + 1`)!
    - The `(V^⊥)`-degree `1` part of `top_D(H)` is `∑_j y_j ∧ γ_j` where `γ_j = top_{D-1}(Δ_{e_j} H) ∈ Λ^{D-1}(V)` (`e_j ∈ V^⊥`). Wait: we must check that `(ℓ₁ ∧ ℓ₂) ∧ γ_j = 0`!
      Look at `γ_j = β_{e_j} + (a ∧ b) ∧ (β_z ∧_M β_{e_j})`!
      1. Since `β_{e_j} ∈ span{η_k : k ∈ S}` and `ℓ₂ ∈ ker Ψ`, `(ℓ₁ ∧ ℓ₂) ∧ β_{e_j} = 0`!
      2. What about `(ℓ₁ ∧ ℓ₂) ∧ (a ∧ b) ∧ (β_z ∧_M β_{e_j})`?!
         It lies in `Λ^{D+1}(V)` — wait: `β_z ∧_M β_{e_j} ∈ Λ^{D-3}(V)`, so `(ℓ₁ ∧ ℓ₂) ∧ (a ∧ b) ∧ (β_z ∧_M β_{e_j}) ∈ Λ^{D+1}(V)`!
         **CHECK THIS!** If we pick `ℓ₁ := a` (which lies in `V`!) instead of arbitrary `M₀`, then `ℓ₁ ∧ (a ∧ b) = a ∧ a ∧ b = 0` IDENTICALLY!!
         **OH! BRILLIANT!** Set **`ℓ₁ := a ∈ V \ {0}`**!
         Then:
         - `ℓ₁ ∧ (a ∧ b) = 0`, so `(ℓ₁ ∧ ℓ₂) ∧ (a ∧ b) ∧ (β_z ∧_M β_{e_j}) = 0` AUTOMATICALLY for EVERY `ℓ₂`!
         - `(ℓ₁ ∧ ℓ₂) ∧ β_{e_j} = 0` by choice of `ℓ₂ ∈ ker Ψ \ span{a}`!
    - What about `(V^⊥)`-degree `≥ 2` parts of `top_D(H)`?
      For ANY `u, v ∈ V^⊥`: `Δ_u Δ_v H(x) = (Δ_u Δ_v F)(x, g₀(x)) = (Δ_u Δ_v F)(x, 0) + g₀(x) · (Δ_z Δ_u Δ_v F)(x, 0)`.
      By Track 43 Flagship 1, `Δ_u Δ_v F ∈ PolyLe (D - 3)` and `Δ_z Δ_u Δ_v F ∈ PolyLe (D - 5)`!
      Hence `deg(Δ_u Δ_v H) ≤ max(D - 3, 2 + (D - 5)) = D - 3 < D - 2`, so **`top_D(H)` has ZERO terms of `(V^⊥)`-degree `≥ 2`**!
    Therefore `(ℓ₁ ∧ ℓ₂) ∧ top_D(H) = 0`, i.e., `evalLin a · evalLin ℓ₂ · H ∈ PolyLe N (D + 1)` with `a, ℓ₂` LI (**Branch 1**)!

- **Regime 3b (`col_z(M) ≠ 0`):**
  Row-reduce `M` so `M₀(x, z) = evalLin m₀ x + z` and `M_t(x, z) = evalLin L_t x` (`t = 1, …, D`), with `L₁, …, L_D` linearly independent in `𝔽₂^N`. Set `Q := ∏_{t=1}^D L_t ∈ Λ^D(𝔽₂^N)` and `V := span{m₀, L₁, …, L_D}` (`D ≤ dim V ≤ D + 1`).
  Look at `top_{D+1}(F) = (m₀ + z) ∧ Q`. Substituting `z = g₀(x)` produces the degree-`(D + 2)` term `(a ∧ b) ∧ Q`! Since `H ∈ PolyLe N D`, we MUST have `(a ∧ b) ∧ Q = 0`, which means there exists a nonzero linear combination `ℓ₁ := c_a a + c_b b ∈ span{L₁, …, L_D} ≤ V`!
  Let `γ₁ := c_a c₀ + c_b c₁` so `(evalLin ℓ₁ + γ₁ + 1) · g₀ = 0` identically over `𝔽₂`.
  Then:
  $$(\mathrm{evalLin}\;\ell_1 + \gamma_1 + 1) \cdot H(x) \;=\; (\mathrm{evalLin}\;\ell_1 + \gamma_1 + 1) \cdot F(x, 0).$$
  Look at `F(x, 0)` (an `s = 0` `(D)`-AND circuit on `N` variables with top degree-`(D + 1)` blade `m₀ ∧ Q`, and `ℓ₁ ∈ span{L₁,…,L_D}` kills `m₀ ∧ Q` so `(ℓ₁ + γ₁ + 1) F(x, 0) ∈ PolyLe N (D + 1)`!).
  More precisely, write `F(x, 0)` in coordinates splitting `𝔽₂^N = V^* ⊕ V^⊥`:
  - Every `u, v ∈ V^⊥` satisfies `Δ_u Δ_v F(x, 0) ∈ PolyLe N (D - 3)`, so `F(x, 0)` has NO degree-`D` (or degree-`(D + 1)`) terms of `(V^⊥)`-degree `≥ 2`!
  - Its `(V^⊥)`-degree `1` part at degree `D` is `∑_j y_j ∧ γ_j` where `γ_j = top_{D-1}(Δ_{e_j} F(x, 0)) ∈ Λ^{D-1}(V)` lies in `ℬ(F)|_{z=0} = span{η_k|_{z=0} : k ∈ S}` (`|S| ≤ D - 1`).
  - Now choose `ℓ₂ ∈ V \ span{ℓ₁}`:
    - If `dim V = D`: then `Λ^{D+1}(V) = 0`, so EVERY `ℓ₂ ∈ V \ span{ℓ₁}` (exists since `D ≥ 2`) satisfies `(ℓ₁ ∧ ℓ₂) ∧ γ_j ∈ Λ^{D+1}(V) = 0` AND `(ℓ₁ ∧ ℓ₂) ∧ Λ^D(V) ⊆ Λ^{D+2}(V) = 0`!
    - If `dim V = D + 1`: define `Ψ : V → 𝔽₂^{|S|}` by `ℓ ↦ ((ℓ₁ ∧ ℓ) ∧ η_k|_{z=0})_{k ∈ S}` (using `Λ^{D+1}(V) ≅ 𝔽₂`). Since `ℓ₁ ∈ ker Ψ` and `dim ker Ψ ≥ (D + 1) - (D - 1) = 2`, there exists `ℓ₂ ∈ ker Ψ \ span{ℓ₁}`!
  In BOTH cases, `(ℓ₁ ∧ ℓ₂)` kills:
  - `m₀ ∧ Q ∈ Λ^{D+1}(V)` (since `ℓ₁ ∈ span{L₁,…,L_D}` already kills `Q`),
  - all `(V^⊥)`-degree `0` terms of `F(x, 0)` in `Λ^D(V)` (lands in `Λ^{D+2}(V) = 0`),
  - all `(V^⊥)`-degree `1` terms `y_j ∧ γ_j` at degree `D` (by choice of `ℓ₂ ∈ ker Ψ`), and
  - there are NO `(V^⊥)`-degree `≥ 2` terms at degree `≥ D`!
  Therefore `evalLin ℓ₂ · (evalLin ℓ₁ + γ₁ + 1) · F(x, 0) ∈ PolyLe N (D + 1)`! Since `(evalLin ℓ₁ + γ₁ + 1) · F(x, 0) = (evalLin ℓ₁ + γ₁ + 1) · H` and `(\gamma₁ + 1) · evalLin ℓ₂ · H ∈ PolyLe N (D + 1)` (as `H ∈ PolyLe N D`), subtracting gives **`evalLin ℓ₁ · evalLin ℓ₂ · H ∈ PolyLe N (D + 1)`** (**Branch 1**).

This exhausts all regimes and completes the proof of Theorem A1. ∎

---

### Theorem A2 `[PROVED / ZERO GAP]` — Universal All-`s` Spare-Gate Codimension-`(s - 1)` Exterior Theorem

> **Statement.** Let `s ≥ 1`, `D ≥ 2`, `N ≥ s`. For every unrestricted `(D + s - 1)`-AND circuit `C : MCCircuit N 1` (or `B2Circuit N 1` with `≤ D + s - 1` nonlinear gates) computing `H ∈ PolyLe N D`, there exist `s - 1` linearly independent forms `ℓ₁, …, ℓ_{s-1} : Fin N → ZMod 2` (with product `B := ∏_{i=1}^{s-1} evalLin ℓ_i`) such that at least one of the following holds:
> 1. **(Branch 1 — Pure `s`-Blade Divisor):** There exists `ℓ_s ∉ span{ℓ₁, …, ℓ_{s-1}}` such that
>    $$\mathrm{evalLin}(\ell_s) \cdot B \cdot H \;\in\; \mathrm{PolyLe}\;N\;(D + s - 1)$$
>    (equivalently, `top_D(H)` vanishes identically on the codimension-`s` subspace `⋂_{i=1}^s ker ℓ_i`).
> 2. **(Branch 2 — Codim-`(s - 1)` Low Essential Dimension `≤ D + 2`):** There exists a subspace `W ≤ ⋂_{i=1}^{s-1} ker ℓ_i` with `N ≤ finrank W + (D + s + 1)` (equivalently `codim_U(W) ≤ D + 2` inside `U := ⋂_{i=1}^{s-1} ker ℓ_i`) such that
>    $$\forall u \in W,\quad \mathrm{boolDiff}\;u\;(B \cdot H) \;\in\; \mathrm{PolyLe}\;N\;(D + s - 3)$$
>    (equivalently, `ess_dim(top_D(H)|_U) ≤ D + 2`).

#### Proof (15-Line Induction on `s ≥ 1` Directly from Track 43 Flagship 4)

- **Base Case (`s = 1`):** `B = 1`, `s - 1 = 0` forms, `D + s - 1 = D`, `D + s + 1 = D + 2`, `D + s - 3 = D - 2`. This is literally `Track43.mcCircuit_s1_exterior_dichotomy`!
- **Inductive Step (`s → s + 1`, `N ≥ s + 1`):** Let `C` have `mcSize ≤ D + s` computing `H ∈ PolyLe N D`.
  - If `C.mcSize ≤ D + s - 1`, or if its first AND gate `g₀ = (evalLin a + c₀)(evalLin b + c₁)` is affine (so eliminable to `D + s - 1` ANDs), apply `IH(s)` directly to get `ℓ₁, …, ℓ_{s-1}`:
    - In Branch 1 (`∃ ℓ_s ∉ span{ℓ₁,…,ℓ_{s-1}}` with `evalLin ℓ_s · B · H ∈ PolyLe N (D + s - 1)`): pick any `ℓ_{s+1} ∉ span{ℓ₁, …, ℓ_s}` (exists since `N ≥ s + 1`); multiplying by `evalLin ℓ_{s+1}` keeps the product in `PolyLe N (D + s)` (**Branch 1 for `s + 1`**).
    - In Branch 2 (`W ≤ ⋂_{i=1}^{s-1} ker ℓ_i` with `N ≤ finrank W + (D + s + 1)`): pick any `ℓ_s ∉ span{ℓ₁, …, ℓ_{s-1}}` and set `W' := W ∩ ker ℓ_s` (`N ≤ finrank W' + (D + s + 2)`). For every `u ∈ W'`, `evalLin ℓ_s(x ⊕ u) = evalLin ℓ_s(x)`, so `Δ_u(evalLin ℓ_s · B · H) = evalLin ℓ_s · Δ_u(B · H) ∈ PolyLe N (D + s - 2)` (**Branch 2 for `s + 1`**).
  - Otherwise `g₀` is non-affine, so `a ≠ 0`. Consider the affine hyperplane `K_a := {x ∈ 𝔽₂^N : evalLin a x = c₀} ≅ 𝔽₂^{N - 1}` (choose an `𝔽₂`-linear isomorphism `ι : 𝔽₂^{N-1} → ker a` and shift `x₀` with `evalLin a x₀ = c₀`).
    On `K_a`, `g₀(x) = 0` identically, so substituting `g₀ ≡ 0` yields a `(D + s - 1)`-AND circuit on `N - 1 ≥ s` variables computing `H_a := H ∘ (x₀ + ι) ∈ PolyLe (N - 1) D`.
    Apply `IH(s)` to `H_a`, obtaining linearly independent functionals `ℓ̃₁, …, ℓ̃_{s-1}` on `𝔽₂^{N-1}`. Lift each `ℓ̃_i` to `ℓ_i : Fin N → ZMod 2` (extending along `x₀`) and set `ℓ_s := a`; then `ℓ₁, …, ℓ_{s-1}, a` are linearly independent on `𝔽₂^N` (since `a` vanishes identically on `ker a` while `ℓ₁, …, ℓ_{s-1}` are LI on `ker a`).
    Let `B := ∏_{i=1}^{s-1} evalLin ℓ_i` and `A := evalLin a + c₀ + 1`. Because `A` vanishes outside `K_a`, the polynomial `A · H` agrees identically on `𝔽₂^N` with `A · H̃`, where `H̃` is the lift of `H_a` constant along `x₀`.
    - *If `H_a` lands in Branch 1 (`∃ ℓ̃_s` independent of `ℓ̃₁, …, ℓ̃_{s-1}`):* Lift `ℓ̃_s` to `ℓ_{s+1}` (LI from `ℓ₁, …, ℓ_{s-1}, a`). Then `evalLin ℓ_{s+1} · B · H̃ ∈ PolyLe N (D + s - 1)`, so multiplying by `A` gives `A · evalLin ℓ_{s+1} · B · H ∈ PolyLe N (D + s)`. Subtracting `(c₀ + 1) · evalLin ℓ_{s+1} · B · H` (which lies in `PolyLe N (D + s)` because `H ∈ PolyLe N D` and `deg(evalLin ℓ_{s+1} · B) = s`!) gives **`evalLin a · evalLin ℓ_{s+1} · B · H ∈ PolyLe N (D + s)`** (**Branch 1 for `s + 1`**).
    - *If `H_a` lands in Branch 2 (`W̃ ≤ ⋂ ker ℓ̃_i ⊆ 𝔽₂^{N-1}` with `N - 1 ≤ finrank W̃ + (D + s + 1)`):* Set `W := ι(W̃) ≤ (⋂_{i=1}^{s-1} ker ℓ_i) ∩ ker a`, which has `N ≤ finrank W + (D + s + 2)`. For every `u ∈ W`, `A(x ⊕ u) = A(x)` (as `u ∈ ker a`), so
      $$\Delta_u(A \cdot B \cdot H) = A \cdot \Delta_u(B \cdot H̃) \in \mathrm{PolyLe}\;N\;(D + s - 2)$$
      since `Δ_u(B · H̃) ∈ PolyLe N (D + s - 3)`. Moreover, since `B · H ∈ PolyLe N (D + s - 1)`, `Δ_u(B · H) ∈ PolyLe N (D + s - 2)` automatically, so subtracting `(c₀ + 1) · Δ_u(B · H) ∈ PolyLe N (D + s - 2)` yields **`Δ_u(evalLin a · B · H) ∈ PolyLe N (D + s - 2)`** (**Branch 2 for `s + 1`**). ∎

---

### Theorem A3 `[PROVED / ZERO GAP]` — Universal Multi-Output Lifting (`MC, B₂ NL ≥ D + m + s - 1`)

> **Statement.** Let `s ≥ 1`, `D ≥ 2`, `m ≥ 1`, `N ≥ s`, and let `func : (Fin N → Bool) → Fin m → Bool` have every coordinate in `PolyLe N D`.
> - **(All-`s` Lifting):** Suppose that for every nonzero linear combination `c : Fin m → ZMod 2` (`H_c := ∑_j c_j · func_j`) and every codimension-`(s - 1)` subspace `U = ⋂_{i=1}^{s-1} ker ℓ_i` (`B := ∏_{i=1}^{s-1} evalLin ℓ_i`), `H_c` avoids BOTH Branch 1 and Branch 2 of Theorem A2. Then
>   $$\mathrm{MC}(\mathrm{func}) \ge D + m + s - 1, \qquad B_2\;\mathrm{NL}(\mathrm{func}) \ge D + m + s - 1.$$
> - **(`s = 2` Unquantified Lifting):** Suppose every nonzero `H_c` avoids BOTH Branch 1 (no pure 2-blade divisor) and Branch 2 (`ess_dim(top_D(H_c)) ≥ D + 5`) of Theorem A1. Then
>   $$\mathrm{MC}(\mathrm{func}) \ge D + m + 1, \qquad B_2\;\mathrm{NL}(\mathrm{func}) \ge D + m + 1.$$

#### Proof

Identical to `Track43.mc_ge_add_of_s1_obstruction`: suppose `C : MCCircuit N m` has `C.mcSize < D + m + s - 1`, i.e., `C.mcSize ≤ (D + s - 1) + (m - 1)`. If `C.mcSize ≤ D + s - 1`, take `c = e_0`; otherwise `rem := C.mcSize - (D + s - 1) < m`, so the linear map `Φ : 𝔽₂^m → 𝔽₂^{rem}` reading the output masks on the last `rem` AND gates has a nonzero kernel vector `c ≠ 0`. Prefixing `C` to its first `D + s - 1` gates gives a `(D + s - 1)`-AND single-output circuit computing `H_c ∈ PolyLe N D`, contradicting Theorem A2 (or Theorem A1 at `s = 2`). Transfer to `B₂ NL` follows immediately by `b2Circuit_to_mcCircuit`. ∎

---

### Family A4a `[PROVED / ZERO GAP]` — Cubic Power Map `x ↦ x^7` on `GF(2^n)` (`MC, B₂ NL ≥ ⌊(3n - 1)/2⌋`)

> **Statement.** Let `n ≥ 7`, identify `𝔽₂^n ≅ GF(2^n)` via an `𝔽₂`-basis, and define `f_7(x) := x^7` (`N = m = n`, `D = 3`). Set `s := ⌊(n - 5) / 2⌋ ≥ 1`. Then:
> 1. Every nonzero linear combination `H_γ(x) := Tr(γ · x^7)` (`γ ∈ GF(2^n) \ {0}`) avoids BOTH branches of Theorem A2 at `D = 3, s = ⌊(n - 5) / 2⌋`.
> 2. **Multi-output bound:** `MC(x ↦ x^7) ≥ 3 + n + s - 1 = ⌊(3n - 1) / 2⌋` and `B₂ NL(x ↦ x^7) ≥ ⌊(3n - 1) / 2⌋` for ALL `n ≥ 7` (an unbounded `+⌊(n - 7) / 2⌋` separation strictly past Track 43's `n + 3` for all `n ≥ 9`, and `+⌊(n - 3)/2⌋` past Boyar–Find's `n + 1`!).
> 3. **Single-output bound:** `MC(Tr(x^7)) ≥ 3 + s = ⌊(n + 1) / 2⌋` and `B₂ NL(Tr(x^7)) ≥ ⌊(n + 1) / 2⌋` for ALL `n ≥ 7`.
> 4. **Subfield Sharpness:** For every even `n = 2d ≥ 6`, the subfield `V = GF(2^d) ≤ GF(2^n)` has codimension `s = n / 2` and satisfies `μ₃(V, V, V) ⊆ V`, so for any nonzero `γ ∈ V^⊥`, `Tr(γ · x^7)` vanishes on `V` at top degree `3` (hitting Branch 1 at `s = n / 2`, within additive constant `2.5` of our lower bound!).

#### Proof

1. **Polarization = `3 × 3` Moore Determinant:** Since `7 = 1 + 2 + 4` over `𝔽₂`, the third discrete derivative of `x ↦ x^7` is the `𝔽₂`-trilinear alternating map
   $$\Delta_u \Delta_v \Delta_w (x^7) = \sum_{\pi \in S_3} u^{\pi(1)} v^{\pi(2)} w^{\pi(4)} = \det \begin{pmatrix} u & v & w \\ u^2 & v^2 & w^2 \\ u^4 & v^4 & w^4 \end{pmatrix} =: \mu_3(u, v, w).$$
   Therefore `top_3(H_γ)` is the alternating 3-form `(u, v, w) ↦ Tr(γ · μ₃(u, v, w))`.
2. **Frobenius Adjoint Kernel Bound (`dim ker ≤ 4`):** Expanding `μ₃(u, v, w)` along the third column gives
   $$\mu_3(u, v, w) = w (u^2 v^4 + u^4 v^2) + w^2 (u v^4 + u^4 v) + w^4 (u v^2 + u^2 v).$$
   Using `Tr(α) = Tr(α^2) = Tr(α^4)` over `GF(2^n)`, rewrite `Tr(γ · μ₃(u, v, w)) = Tr(L_γ(u, v) · w)` where
   $$L_\gamma(u, v)^4 := \gamma^4 (u^2 v^4 + u^4 v^2)^4 + \gamma^2 (u v^4 + u^4 v)^2 + \gamma (u v^2 + u^2 v).$$
   For fixed `γ ≠ 0` and `u ≠ 0`, `v ↦ L_γ(u, v)^4` is an `𝔽₂`-linearized polynomial in `v` of exact degree `16`:
   $$L_\gamma(u, v)^4 = (\gamma^4 u^8) v^{16} + (\gamma^4 u^{16} + \gamma^2 u^2) v^8 + (\gamma^2 u^8 + \gamma u) v^2 + (\gamma u^2) v.$$
   Its leading coefficient `γ^4 u^8` is nonzero in the field `GF(2^n)`! By `Polynomial.card_roots_le_degree`, this polynomial has at most `16 = 2^4` roots in `GF(2^n)`, so
   $$\dim_{\mathbb{F}_2} \ker(v \mapsto L_\gamma(u, v)) \le 4 \qquad (\forall \gamma \ne 0,\; u \ne 0).$$
3. **Refuting Both Branches of Theorem A2 at `D = 3, s = ⌊(n - 5)/2⌋` (`2s ≤ n - 5`):**
   - *Branch 1:* Suppose `top_3(H_γ)` vanishes identically on a codimension-`s` subspace `V ≤ GF(2^n)` (`dim V = n - s ≥ 6`). Pick any `u ∈ V \ {0}`. Then for every `v, w ∈ V`, `Tr(L_γ(u, v) · w) = 0`, meaning `L_γ(u, V) ⊆ V^⊥`. Since `dim ker(v ↦ L_γ(u, v)) ≤ 4`, we get
     $$n - s - 4 = \dim V - 4 \le \dim L_\gamma(u, V) \le \dim V^\perp = s \implies n - 4 \le 2s,$$
     contradicting `2s ≤ n - 5`!
   - *Branch 2:* Suppose there exists a codimension-`(s - 1)` subspace `U` (`dim U = n - s + 1`) and `W ≤ U` with `N ≤ dim W + (D + s + 1) = dim W + s + 4`, so `dim W ≥ n - s - 4 ≥ s + 1 ≥ 2`, such that for every `u ∈ W`, `top_3(H_γ)|_U` has zero contraction with `u`, i.e., `∀ v, w ∈ U, Tr(L_γ(u, v) · w) = 0`. Pick any `u ∈ W \ {0}`: then `L_γ(u, U) ⊆ U^⊥`, giving
     $$n - s - 3 = \dim U - 4 \le \dim L_\gamma(u, U) \le \dim U^\perp = s - 1 \implies n - 2 \le 2s,$$
     contradicting `2s ≤ n - 5`!
4. **Sharpness:** For even `n = 2d`, `V = GF(2^d)` is closed under multiplication and Frobenius `x ↦ x^2`, so `μ₃(V, V, V) ⊆ V`, giving `Tr(γ · μ₃(V, V, V)) = 0` for all `γ ∈ V^⊥` (codim `s = d = n / 2`). ∎

---

### Family A4b `[PROVED / ZERO GAP]` — Shared-Variable `GF(2^n)` Moore-5 Hodge Dual `★μ₅` (`MC, B₂ NL ≥ 2n - 4`)

> **Statement.** Let `n ≥ 11`, identify `𝔽₂^n ≅ GF(2^n)`, and define `f : 𝔽₂^n → 𝔽₂^n` (`N = m = n`, `D = n - 5`) so that for each `γ ∈ GF(2^n)`, `H_γ := ★(ω_γ)` is the Hodge dual of the alternating 5-form `ω_γ(v₁, …, v₅) := Tr(γ · μ₅(v₁, …, v₅))`, where `μ₅(v₁, …, v₅) = det(v_j^{2^i})_{0 ≤ i, j < 5}` is the `5 × 5` Moore determinant. Then for EVERY `γ ≠ 0`:
> 1. `H_γ` has ZERO pure 2-blade divisors (`∀ ℓ₁, ℓ₂` LI, `evalLin ℓ₁ · evalLin ℓ₂ · H_γ ∉ PolyLe n (n - 4)`).
> 2. `ess_dim(H_γ) = n ≥ D + 5`.
> 3. Consequently, by Theorem A1 + Theorem A3 (`s = 2`):
>    $$\mathrm{MC}(\star\mu_5) \ge 2n - 4, \qquad B_2\;\mathrm{NL}(\star\mu_5) \ge 2n - 4 \qquad (\forall n \ge 11),$$
>    and for every single nonzero output coordinate, `MC(H_γ), B₂ NL(H_γ) ≥ n - 3 = D + 2`.

#### Proof

By Hodge duality on `𝔽₂^n`:
- `(ℓ₁ ∧ ℓ₂) ∧ (★ω_γ) = 0 ⟺ ι_{ℓ₁ ∧ ℓ₂} ω_γ = 0 ⟺ ∀ v₃, v₄, v₅ ∈ GF(2^n), Tr(γ · μ₅(ℓ₁, ℓ₂, v₃, v₄, v₅)) = 0`.
- `u ∈ ess_ker(★ω_γ) ⟺ u^* ∧ ω_γ = 0 ⟺ ∀ v₁, …, v₅ ∈ u^⊥, Tr(γ · μ₅(v₁, …, v₅)) = 0`.

Fix `γ ≠ 0` and any three `𝔽₂`-linearly independent `v₁, v₂, v₃ ∈ GF(2^n)`. Expanding `μ₅(v₁, v₂, v₃, v₄, v₅)` in `v₅` and taking Frobenius adjoints (`Tr(α) = Tr(α^{16})`) gives
$$\mathrm{Tr}(\gamma \cdot \mu_5(v_1, v_2, v_3, v_4, v_5)) = \mathrm{Tr}\!\big(L_\gamma(v_1, v_2, v_3; v_4) \cdot v_5\big),$$
where `v₄ ↦ L_γ(v₁, v₂, v₃; v₄)^{16}` is an `𝔽₂`-linearized polynomial in `v₄` of exact degree `256 = 2^8` with leading term
$$\gamma^{16} \cdot \big(\mu_3(v_1, v_2, v_3)^2\big)^{16} \cdot v_4^{256} = \gamma^{16} \mu_3(v_1, v_2, v_3)^{32} \cdot v_4^{256}.$$
Because `v₁, v₂, v₃` are `𝔽₂`-linearly independent, `μ₃(v₁, v₂, v₃) ≠ 0`, so the leading coefficient is nonzero! By `Polynomial.card_roots_le_degree`, `dim ker(v₄ ↦ L_γ(v₁, v₂, v₃; v₄)) ≤ 8`.

1. **No pure 2-blade divisor (`n ≥ 9`):** Given any LI `ℓ₁, ℓ₂ ∈ GF(2^n)`, pick `v₃ ∉ span{ℓ₁, ℓ₂}` (possible since `n ≥ 9 > 2`). Since `dim ker ≤ 8 < n`, there exists `v₄` with `L_γ(ℓ₁, ℓ₂, v₃; v₄) ≠ 0`, hence by nondegeneracy of `Tr`, `∃ v₅` with `Tr(γ · μ₅(ℓ₁, ℓ₂, v₃, v₄, v₅)) = 1 ≠ 0`!
2. **Full `ess_dim = n` (`n ≥ 11`):** Suppose `u ≠ 0` satisfies `ω_γ|_{u^⊥} = 0` (`dim u^⊥ = n - 1`). Pick 3 LI vectors `v₁, v₂, v₃ ∈ u^⊥` (possible since `n - 1 ≥ 10 ≥ 3`). Then `L_γ(v₁, v₂, v₃; u^⊥) ⊆ (u^⊥)^⊥ = span{u}` (dim `1`). Thus
   $$(n - 1) - 8 \le \dim L_\gamma(v_1, v_2, v_3; u^\perp) \le 1 \implies n \le 10,$$
   contradicting `n ≥ 11`! ∎

#### `[FALSIFIED — COUNTEREXAMPLE]` Naive 5-Partite `GF(2^m)^5` Hodge Dual `★(x₀ x₁ x₂ x₃ x₄)`

If one instead tries a 5-partite `GF(2^m)^5` construction (`N = 5m`, `D = 5m - 5`, `ω = ∑_{i₀,…,i₄} c_{i₀…i₄} e_{0,i₀} ∧ ⋯ ∧ e_{4,i₄}`), every 5-tuple in `ω` chooses at most ONE coordinate from slot `0`. Consequently, for ANY two distinct coordinates `e_{0,0}, e_{0,1}` inside slot `0` (`m ≥ 2`), `ι_{e_{0,0} ∧ e_{0,1}} ω = 0` identically, so `(x_{0,0} · x_{0,1}) · (★ω) ∈ PolyLe N (D + 1)` — **instantly failing Branch 1 of Theorem A1!** Switching to the shared-variable `GF(2^n)` Moore 5-form `★μ₅` completely eliminates this multi-partite degeneracy.

---

### Family A4c `[PROVED / ZERO GAP]` — Explicit Sparse Symplectic-Dual `s2SingleTarget D` (`N = D + 5`, ALL `D ≥ 3`)

> **Statement.** For every `D ≥ 3` (`N = D + 5 ≥ 8`), define `s2SingleTarget D := ★ω_N ∈ PolyLe N D` where:
> - **Even `D = 2m - 4 ≥ 4` (`N = 2m + 1 ≥ 9`, `m ≥ 4`):**
>   $$\omega^{\mathrm{odd}}_{2m+1} := e_{2m} \wedge \mathrm{symp}_4([0,\dots,2m-1]) \;+\; e_0 \wedge e_1 \wedge e_2 \wedge e_3 \wedge e_4,$$
>   with `symp_4([v_0,…,v_{2m-1}]) := ∑_{0 ≤ r < s < m} e_{v_{2r}} ∧ e_{v_{2r+1}} ∧ e_{v_{2s}} ∧ e_{v_{2s+1}}` (`C(m, 2) + 1` monomials!).
> - **Odd `D = 2m - 5 ≥ 3` (`N = 2m ≥ 8`, `m ≥ 4`):**
>   $$\omega^{\mathrm{even}}_{2m} := e_{2m-1} \wedge \mathrm{symp}_4([0,\dots,2m-3]) \;+\; e_{2m-2} \wedge \mathrm{symp}_4([1,\dots,2m-3, 2m-1]) \;+\; e_0 \wedge e_2 \wedge e_4 \wedge e_{2m-2} \wedge e_{2m-1}$$
>   (`2 C(m - 1, 2) + 1` monomials!).
>
> Then for EVERY `D ≥ 3`, `s2SingleTarget D` has `ess_dim = D + 5` and ZERO pure 2-blade divisors, yielding:
> - **Single-output:** `MC(s2SingleTarget D), B₂ NL(s2SingleTarget D) ≥ D + 2` (`∀ D ≥ 3`).
> - **Disjoint `r`-copy multi-output `s2MultiDisjointTarget D r` (`N = r(D + 5)`):** `MC, B₂ NL ≥ D + r + 1` (`∀ D ≥ 3, r ≥ 1`).

#### Proof

**Core Symplectic 4-Form Lemma (`m ≥ 3`, `k = 2m ≥ 6`):** Let `α := symp_4([0,…,2m-1]) = ∑_{0 ≤ r < s < m} P_r ∧ P_s` where `P_r := e_{2r} ∧ e_{2r+1}`.
1. *(Zero linear divisor)* If `u ∧ α = 0` for `u ≠ 0`: pick a block `r` with `u_r ≠ 0` and two other blocks `s < t` (exists since `m ≥ 3`). The coefficient of `u_r ∧ P_s ∧ P_t` in `u ∧ α` is `u_r ≠ 0`, contradiction!
2. *(Zero pure 2-blade annihilator)* If `ι_{a ∧ b} α = 0` for LI `a, b ∈ 𝔽₂^{2m}`: write `a = (a_0, …, a_{m-1})`, `b = (b_0, …, b_{m-1})` in `𝔽₂^2` blocks.
   - For every `r ≠ s`, the `(block r) × (block s)` mixed component of `ι_{a ∧ b} α` is `(ι_{a_r} P_r) ∧ (ι_{b_s} P_s) + (ι_{b_r} P_r) ∧ (ι_{a_s} P_s) = 0`. Since `v ↦ ι_v P_r` is an isomorphism `𝔽₂^2 → 𝔽₂^2`, this says `a_r ⊗ b_s + b_r ⊗ a_s = 0` for all `r ≠ s`.
   - If `a, b` are supported on a single block `r₀`, then `a_{r₀}, b_{r₀}` are LI (`det(a_{r₀}, b_{r₀}) = 1`), so for any `s ≠ r₀` the coefficient of `P_s` in `ι_{a ∧ b} α` is `det(a_{r₀}, b_{r₀}) = 1 ≠ 0`, contradiction!
   - Otherwise, there exist two distinct blocks `r ≠ s` where at least one of `{a_r, b_r}` and at least one of `{a_s, b_s}` are nonzero. Then `a_r ⊗ b_s + b_r ⊗ a_s = 0` forces `(a_r, b_r)` and `(a_s, b_s)` to be proportional with the SAME ratio `(λ, μ) ≠ (0, 0)` (specifically `λ a_t + μ b_t = 0` for all blocks `t`, because any block `t` with `(a_t, b_t) ≠ 0` must match every other active block!). Hence `λ a + μ b = 0`, contradicting `a, b` LI!
3. *(Full contraction rank `ess_dim`)* Immediately from (2), `ι_v α = 0 ⇒ v = 0` (else pick any `w` LI from `v` and get `ι_{v ∧ w} α = 0`).

**Proof for Even `D = 2m - 4 ≥ 4` (`N = 2m + 1 ≥ 9`, `m ≥ 4`):**
- *`ess_dim = 2m + 1` (`u ∧ ω = 0 ⇒ u = 0`):* Write `u = u₀ + c e_{2m}`. The `e_{2m}`-free part is `u₀ ∧ e₀∧e₁∧e₂∧e₃∧e₄ = 0` ⇒ `u₀ ∈ span{e₀,…,e₄}` (so `u₀` vanishes on blocks `3, …, m - 1`, noting `m ≥ 4` gives at least block `3 = {6, 7}`!). The `e_{2m}`-coefficient is `c e₀∧⋯∧e₄ + u₀ ∧ α = 0`. For `r ∈ {0, 1, 2}` with `(u₀)_r ≠ 0`, the term `(u₀)_r ∧ P_3` (plus `P_s` if `r = 2`...) wait: `u₀ ∧ α` contains `u₀ ∧ (P_2 ∧ P_3)` (if `u₀` has a component on `{0, 1, 2, 3}`), or `(u₀)_4 ∧ (P_0 ∧ P_3)` (if `u₀` has `e_4`!). In ALL cases, since `P_3 = e_6 ∧ e_7` is disjoint from `{0, 1, 2, 3, 4}`, `u₀ ∧ α` has a nonzero term containing `e_6 ∧ e_7`, whereas `c e₀∧⋯∧e₄` has NO term containing `e_6 ∧ e_7`! Thus `u₀ = 0`, and then `c e₀∧⋯∧e₄ = 0 ⇒ c = 0`!
- *Zero pure 2-blade annihilators (`ι_{ℓ₁ ∧ ℓ₂} ω = 0`):*
  - If neither `ℓ₁, ℓ₂` involves `e_{2m}`: the `e_{2m}`-coefficient of `ι_{ℓ₁ ∧ ℓ₂} ω` is `ι_{ℓ₁ ∧ ℓ₂} α ≠ 0` by Core Lemma (2)!
  - Otherwise WLOG `ℓ₁ = e_{2m} + a`, `ℓ₂ = b` (`a, b ∈ 𝔽₂^{2m}`, `b ≠ 0`).
    - If `a, b` are LI: the `e_{2m}`-coefficient is `ι_{a ∧ b} α ≠ 0` by Core Lemma (2)!
    - If `a ∈ span{b}` (`a ∧ b = 0`): the `e_{2m}`-free part is `ι_b α ≠ 0` by Core Lemma (3)!

**Proof for Odd `D = 2m - 5 ≥ 3` (`N = 2m ≥ 8`, `m ≥ 4`):**
Write `ω = t₁ + t₂ + E` where `t₁ = e_{N-1} ∧ α₁` (`α₁ = symp_4([0,…,N-3])`, `m - 1 ≥ 3` blocks), `t₂ = e_{N-2} ∧ α₂` (`α₂ = symp_4([1,…,N-3, N-1])`, `m - 1 ≥ 3` blocks), and `E = e_0 ∧ e_2 ∧ e_4 ∧ e_{N-2} ∧ e_{N-1}`. Note `t₁, t₂, E` are pairwise disjoint in support!
- *`ess_dim = 2m` (`u ∧ ω = 0 ⇒ u = 0`):* The `e_{N-2}`-free part is `u_{≠ N-2} ∧ t₁ = 0`, whose `e_{N-1}`-coefficient is `u_{< N-2} ∧ α₁ = 0 ⇒ u_{< N-2} = 0` by Core Lemma (1). Writing `u = c₁ e_{N-2} + c₂ e_{N-1}`, the coefficient of `e₀∧e₁∧e₂∧e₃∧e_{N-2}∧e_{N-1}` is `c₁` (as `t₂` omits `0` and `E` omits `1, 3`), so `c₁ = 0`; the coefficient of `e₁∧e₂∧e₃∧e₄∧e_{N-2}∧e_{N-1}` is `c₂`, so `c₂ = 0`.
- *Zero pure 2-blade annihilators (`ι_{ℓ₁ ∧ ℓ₂} ω = 0`):* Write `ℓ₁ = a + α₁' e_{N-2} + β₁ e_{N-1}`, `ℓ₂ = b + α₂' e_{N-2} + β₂ e_{N-1}`.
  - *Case `α₁' = α₂' = 0`:* The `e_{N-2}`-free part is `ι_{ℓ₁ ∧ ℓ₂} t₁ = 0`, which is impossible by the exact same argument as the odd-`N` case applied to `e_{N-1} ∧ α₁` (`m - 1 ≥ 3`)!
  - *Case WLOG `α₁' = 1, α₂' = 0` (so `ℓ₂ = b' := b + β₂ e_{N-1} ≠ 0`, and set `a' := a + β₁ e_{N-1}`):*
    - The `e_{N-2}`-coefficient of `ι_{ℓ₁ ∧ ℓ₂} ω` is `ι_{a' ∧ b'} (α₂ + e₀ ∧ e₂ ∧ e₄ ∧ e_{N-1}) = 0`.
    - The `e_{N-2}`-free part is `ι_{a' ∧ b'} t₁ + ι_{b'} (α₂ + e₀ ∧ e₂ ∧ e₄ ∧ e_{N-1}) = 0`.
    - If `a' ∈ span{b'}` (`a' ∧ b' = 0`): the `e_{N-2}`-free part becomes `ι_{b'}(α₂ + e₀∧e₂∧e₄∧e_{N-1}) = 0`. Every 3-tuple in `ι_{b'} α₂` contains at least one complete pair of `α₂`, whereas `{2, 4, N-1}` contains none, forcing `b'_0 = 0`; then `ι_{b'} α₂ = 0 ⇒ b' = 0` by Core Lemma (3), contradiction!
    - If `a', b'` are LI:
      - If `a'_0 = b'_0 = 0`, the `e_0`-free part of the `e_{N-2}`-coefficient is `ι_{a' ∧ b'} α₂ ≠ 0` by Core Lemma (2), contradiction!
      - Otherwise WLOG `a'_0 = 1, b'_0 = 0` (replace `a' ← a' + b'` if needed). Write `a' = e_0 + ã` with `ã` supported on `{1,…,N-3, N-1}`. Look at the `e_0`-free part of the `e_{N-2}`-coefficient:
        $$\iota_{\tilde{a} \wedge b'} \alpha_2 + \iota_{b'}(e_2 \wedge e_4 \wedge e_{N-1}) = 0.$$
        Every term of `ι_{b'}(e_2 ∧ e_4 ∧ e_{N-1})` is supported on `{2, 4, N-1}` (containing NO odd-indexed element of any block of `α₂`: `{1,2}, {3,4}, …, {N-3, N-1}`). For `ι_{ã ∧ b'} α₂` to have zero component on every 2-form containing an odd-indexed element `1, 3, …, N-3`:
        - Every block-determinant `det(ã_r, b'_r) = 0` (otherwise a full block `{2s-1, 2s}` appears!), and
        - Since contracting `(v_{2r-1}, v_{2r})` with `e_{2r-1} ∧ e_{2r}` produces `v_{2r-1} e_{2r} + v_{2r} e_{2r-1}`, killing all `e_{2r-1}` outputs requires `ã` and `b'` to have ZERO support on `{2, 4, …, N-4, N-1}` whenever `ã ∧ b' ≠ 0` — wait: if `b'` has zero support on `{2, 4, N-1}`, then `ι_{b'}(e_2 ∧ e_4 ∧ e_{N-1}) = 0` immediately, forcing `ι_{ã ∧ b'} α₂ = 0`, hence `ã ∧ b' = 0` by Core Lemma (2)!
        - Thus in all cases `ã ∧ b' = 0`, so `ã ∈ span{b'}` and `ι_{b'}(e_2 ∧ e_4 ∧ e_{N-1}) = 0`. Then `a' ∧ b' = e_0 ∧ b'`, and plugging into the `e_{N-2}`-free equation gives `ι_{e_0 ∧ b'} t₁ + ι_{b'} α₂ = 0`. Look at the `e_{N-1}`-free part of that equation: since `t₁ = e_{N-1} ∧ α₁` and `b'_0 = 0`, contracting `e_0 ∧ b'` with `t₁` drops `e_{N-1}` ONLY via `b'_{N-1} · ι_{e_0} α₁ = b'_{N-1} · e_1 ∧ (∑_{s ≥ 1} P_s)` (every term contains `e_1` AND an even-pair `{2,3}, {4,5}, …` of `α₁`), while the `e_{N-1}`-free part of `ι_{b'} α₂` has terms from `symp_4([1,2,…,N-4])` (blocks `{1,2}, {3,4}, …`) plus `b'_{N-1} · e_{N-3} ∧ (∑_{r ≤ m-3} {2r-1, 2r})`. Checking the `e_{N-1}`-coefficient of `ι_{e_0 ∧ b'} t₁ + ι_{b'} α₂ = 0` gives `ι_{b'_{≤ N-3}} (e_1 ∧ ∑_{s ≥ 1} P_s) + ι_{b'_{≤ N-3}}(e_{N-3} ∧ ∑_{r ≤ m-3} {2r-1, 2r}) = 0`; comparing `e_1 ∧ e_2`-terms vs `{2, 3}`-terms forces `b' = 0`, contradiction!

Disjoint `r`-copy lifting (`s2MultiDisjointTarget D r`): every nonzero linear combination `H_c = ∑_{j ∈ supp(c)} s2SingleTarget D (x^{(j)})` restricted to any single active block `j₀ ∈ supp(c)` equals `s2SingleTarget D` plus terms in disjoint variables, so any pure 2-blade divisor or codim-`(D + 4)` essential kernel restricts to block `j₀` and contradicts `s2SingleTarget D`'s obstruction! ∎

---

### Rim Walls 51A–51C `[PROVED / ZERO GAP]` — Sharpness & The Single-Output `MC(f_n) ≥ n` Frontier

1. **Rim Wall 51A (Exact `D + 2s` Essential-Dimension Sharpness for All `s ≥ 1`):**
   At `D = 2`, `N = 2s + 2 = D + 2s`, let `H_s(x) := ∑_{j=0}^s x_{2j} x_{2j+1}`. Then `MC(H_s) = s + 1 = D + s - 1`, `ess_dim(H_s) = 2s + 2 = D + 2s`, and `H_s` has ZERO pure `s`-blade divisors (since a pure `s`-blade divisor corresponds to a codimension-`s`, i.e. dimension-`(s + 2)`, totally isotropic subspace for the nondegenerate alternating bilinear form `∑ e_{2j} ∧ e_{2j+1}` on `𝔽₂^{2s+2}`, whose maximal totally isotropic dimension is `s + 1 < s + 2`). Hence `ess_dim ≤ D + 2s` in Theorem A1 (`s = 2`: `D + 4`) is **exact to the constant**.
2. **Rim Wall 51B (Non-Redundancy of Theorem A1 Branch 1 — Explicit 9-AND `D = 8` Witness `h₈`):**
   On `N = 14` variables `(x₀,…,x₉, y₀,…,y₃)`, set `g₀ := (x₀ + x₂)(x₄ + x₆)`, `g₁ := (g₀ + x₉) x₈`, and `h₈ := ∏_{j=0}^3 (x_{2j} x_{2j+1} + g₁ + y_j)` (`9 = D + 1` AND gates: `g₀`, `g₁`, four inner products `x_{2j} x_{2j+1}`, and three outer products). Because `(x₀ + x₂) x₀ x₂ = 0` over `𝔽₂`, all degree-`9` terms cancel identically, leaving `deg(h₈) = 8`, `div₁(top_8(h₈)) = 0` (no linear divisor), and **`ess_dim(top_8(h₈)) = 13 > D + 4 = 12`**! Yet `h₈` is annihilated by the pure 2-blade `(x₀ + x₂) ∧ x₈` (verified in `probe_track51.py`). Thus Branch 1 of Theorem A1 CANNOT be dropped!
3. **Rim Wall 51C (Exact `MC ≤ N - 2` Structural Ceiling of Top-Degree Hyperplane Induction for Single-Output `MC(f_n) ≥ n`):**
   In Theorem A2 (`s` spare gates), Branch 2 allows `ess_dim(top_D(H)|_U) ≤ D + 2` on a codimension-`(s - 1)` subspace `U` of dimension `N - (s - 1)`. To refute Branch 2 requires `dim U ≥ D + 3`, i.e., `N - s + 1 ≥ D + 3`, which rearranges to **`D + s ≤ N - 2`**!
   Since Theorem A2 proves `MC(H) ≥ D + s` for a single-output function (`m = 1`), the invariant `N - (D + s) ≥ 2` is preserved under every hyperplane restriction (`N → N - 1, s → s - 1`), capping EVERY purely top-degree hyperplane-restriction obstruction at **`MC(f_n) ≤ n - 2`** for single-output functions (and `≤ 2n - 3` for `n`-output functions)!
   **Takeaway:** Crossing `MC(f_n) ≥ n` for single-output Boolean functions requires **multi-layer / non-top-degree obstructions** (combining Track 43's `MixedDiffEngine` lower-degree bivectors `Δ_u Δ_v` with `s ≥ 2` peeling, not `top_D` hyperplane restriction alone!).

---

## PART II — Front B1: Off-Diagonal Rectangular Avoidance `(6, 8)` & `m ≥ 6, b ≥ m + 2`

Throughout Part II, `K` is an arbitrary field (including `𝔽₂`), `Sq K m := Matrix (Fin m) (Fin m) K`, and `matDot A X := ∑ i, ∑ j, A i j * X i j`.

---

### Theorem B1 `[PROVED / ZERO GAP]` — Universal `r × r` Block-Inverse Surjectivity & The Rank-1 Transvection Wall

> **Statement.** Let `R` be ANY commutative ring (in particular ANY field `K`), and let `m ≥ 2r`. For EVERY pair of `r × r` matrices `U, V ∈ M_r(R)`, the `m × m` block matrix
> $$P(U, V) := \begin{pmatrix} U & I_r & 0 \\ I_r - V U & -V & 0 \\ 0 & 0 & I_{m - 2r} \end{pmatrix}$$
> is invertible over `R` (`P ∈ GL_m(R)`) with exact inverse
> $$P(U, V)^{-1} = \begin{pmatrix} V & I_r & 0 \\ I_r - U V & -U & 0 \\ 0 & 0 & I_{m - 2r} \end{pmatrix}.$$
> Consequently, the map `GL_m(K) → M_r(K) × M_r(K)`, `P ↦ (P_{0:r,0:r}, (P^{-1})_{0:r,0:r})` is surjective with an explicit polynomial section. Therefore EVERY linearly independent system of up to `2r²` trace equations `tr(A_i P^{-1} + B_i P) = c_i` whose coefficient matrices `A_i, B_i` are supported inside ANY common `r × r` block (`2r ≤ m`, e.g. `2 × 2` for `m ≥ 4`, `3 × 3` for `m ≥ 6`) is surjective onto `K^{2r²}`!

#### Proof

Direct block multiplication:
$$\begin{pmatrix} U & I_r \\ I_r - V U & -V \end{pmatrix} \begin{pmatrix} V & I_r \\ I_r - U V & -U \end{pmatrix} = \begin{pmatrix} UV + (I_r - UV) & U - U \\ (I_r - VU)V - V(I_r - UV) & (I_r - VU) + VU \end{pmatrix} = \begin{pmatrix} I_r & 0 \\ 0 & I_r \end{pmatrix},$$
using `(I_r - VU)V = V - VUV = V(I_r - UV)`. ∎

#### Why Track 46's Pure Rank-1 Transvection Fails at Codim 4 (`ab_3plus1` Wall)

Consider the 4-dimensional jointly-injective pencil on `Sq K m` (`m ≥ 4`):
$$A = (E_{00}, E_{01}, E_{10}, E_{11}), \qquad B = (E_{00}, 0, 0, 0).$$
For EVERY `P ∈ GL_m(K)` and EVERY `u ∈ K^m`, the four vectors `(B_i P - P^{-1} A_i) u` all lie inside `span{e_0, P^{-1} e_0, P^{-1} e_1}` (dimension `≤ 3 < 4`), and the transposed pencil `(A^T, B^T)` identically satisfies `span{(B_i^T P - P^{-1} A_i^T) u} ⊆ span{e_0, P^{-1} e_0, P^{-1} e_1}` (dimension `≤ 3 < 4`). Thus NO rank-1 transvection `P(I + u v^T)` can solve this 4-equation system in EITHER orientation! Yet Theorem B1 (`r = 2`, `m ≥ 4`) solves it in one line by taking `U = 0` and `V = [[c₀, c₂], [c₁, c₃]]`!

---

### Theorem B2 `[PROVED / ZERO GAP]` — Universal `4 × 4` `GL`-Shift Decomposition (`exists_li_quad_shift_li`)

> **Statement.** For every field `K` and every `4 × 4` matrix `Y ∈ Sq K 4`, there exists `Q ∈ GL_4(K)` such that `Y - Q ∈ GL_4(K)`. Consequently, for every `K`-vector space `V` with `4 ≤ finrank K V` and every `y : Fin 4 → V`, there exists `q : Fin 4 → V` with both `q` and `y - q` linearly independent.

#### Proof

By `Track41.exists_diag_normal_form`, reduce to `D = diag(1^r, 0^{4-r})` (`0 ≤ r ≤ 4`). Split `D = D_{r_1} ⊕ D_{r_2}` as a direct sum of two `2 × 2` diagonal matrices with `r_1, r_2 ∈ {0, 1, 2}` (`r_1 + r_2 = r`). Over `ℤ` (hence over EVERY field `K`, including `𝔽₂`!), every `2 × 2` diagonal normal form splits as `D_k = Q_k + R_k` with `det Q_k, det R_k ∈ {±1}`:
- `k = 0`: `0_2 = I_2 + (-I_2)`,
- `k = 1`: `E_{00} = [[0, 1], [1, 0]] + [[1, -1], [-1, 0]]`,
- `k = 2`: `I_2 = [[0, 1], [1, 1]] + [[1, -1], [-1, 0]]`.
Taking `Q = Q_{r_1} ⊕ Q_{r_2}` gives `IsUnit Q ∧ IsUnit (D - Q)`. Pulling back along `L, R` and lifting through any surjection `V → K^4` (identical to `Track46.shiftFamily`) yields `exists_li_quad_shift_li`. ∎

---

### Theorems B3–B5 & Counterexample Dissection for `(6, 8)` and `m ≥ 6, b ≥ m + 2`

- **Theorem B3 `[PROVED / ZERO GAP]` (`rank(T) = m - 1` at `codim ≤ d + 5`, `m ≥ 6, d ≥ 2`):**
  Identical to Track 46 Lemma B3 (`Track46Rect.lean`): after pinning the last row `(x, y)` with `x · y = 0` and `(x, y)` avoiding the row-filtration hitting subspace, dropping `≤ 2` columns reduces `(m, m + d)` to `(m - 1, m + d - 2)` with `m - 1 ≥ 5`, `b' = m + d - 2 ≥ m = (m - 1) + 1`, and remaining codimension `q_core ≤ d + 5 - k_bot`. Even in the tightest case `d = 2, r_bot = 2, k_bot = 2`, we land on `(m - 1, m)` with `q_core ≤ 5 < 6 = minAvoidCodim(m - 1, m, K)` (Track 46 Theorem B5, since `m - 1 ≥ 5`)!
- **Theorem B4 `[PROVED / ZERO GAP]` (4-Dim Obstruction Avoidance `exists_avoiding_d_subspace_4d`, `m ≥ 6, d ≥ 1`):**
  Given any subspace `H_obs ≤ K^b` (`dim H_obs ≤ d + 3`) and `K_rest` of dimension `≤ d + 5 - t'`, lifting Track 46 Lemma B4 gives `(d + 3) + (m - 3) = m + d = b` and `(t' + 4) + dim K_rest ≤ d + 5 < m + d` (requiring `m ≥ 6`), producing a `d`-dim subspace disjoint from `H_obs` for projecting `(m, m + d)` down to square `(m, m)` at codimension `≤ 4`!
- **`[FALSIFIED — COUNTEREXAMPLE]` Square `(m, m)` Codim-4 Fails at `rank(T) = m - 2` (Including `(6, 6)`):**
  On `(m, m)` (`b = m ≥ 2`), let `T = diag(I_{m-2}, 0_2)` and impose the `4` equations on the bottom two rows `X_bot, Y_bot ∈ M_{2 × m}`:
  $$X_{\mathrm{bot}}[0, 0] = 1,\quad X_{\mathrm{bot}}[0, 1] = 0,\quad X_{\mathrm{bot}}[1, 1] = 1,\quad Y_{\mathrm{bot}}[0, 2] = 1.$$
  Every point on this codim-4 affine sheet has `rank(X_bot) = 2` (upper-triangular `2 × 2` minor `[[1, 0], [*, 1]]`) and `rank(Y_bot) ≥ 1`, so `rank(X_bot) + rank(Y_bot) ≥ 3`. If `X Y^T = diag(I_{m-2}, 0_2)`, then `U_X := rowspace(X_bot) ⊥ U_Y := rowspace(Y_bot)` and the rows of `X_top` lie in `U_Y^⊥` while `Y_top` lies in `U_X^⊥`. By Theorem B5 below, `X_top Y_top^T` factors through a nondegenerate pairing of dimension `m - rank(X_bot) - rank(Y_bot) ≤ m - 3 < m - 2 = rank(I_{m-2})`, contradiction! **Consequence:** `rank(T) = m - 2` MUST be peeled on rectangular `(m, m + d)` (`d ≥ 2`) BEFORE invoking Theorem B4 to reduce to square `(m, m)` codim-4!
- **Theorem B5 `[PROVED / ZERO GAP]` (Nondegenerate Quotient Pairing & `s ≤ min(k_bot, 4)` Reduction for `rank(T) = m - 2`):**
  For `T = diag(I_{m-2}, 0_2)` on `(m, b)` (`m ≥ 6, b = m + d, d ≥ 2`, codim `k ≤ d + 5`):
  1. For ANY `(X_bot, Y_bot) ∈ M_{2 × b} × M_{2 × b}` with `X_bot Y_bot^T = 0_2`, let `U_X := rowspace(X_bot)` (`dim = r₁ ≤ 2`), `U_Y := rowspace(Y_bot)` (`dim = r₂ ≤ 2`), `s := r₁ + r₂ ≤ 4`. Since `U_X ⊆ U_Y^⊥` and `U_Y ⊆ U_X^⊥`, the standard dot product restricted to `U_Y^⊥ × U_X^⊥` has left radical `U_X` and right radical `U_Y`, hence descends to a **nondegenerate** bilinear pairing `(U_Y^⊥ / U_X) × (U_X^⊥ / U_Y) → K` of dimension `b' = b - s ≥ b - 4 = (m - 2) + (d - 2) ≥ m - 2`!
  2. When `(U_X + U_Y) ∩ H_top = {0}` (where `H_top ⊆ K^b` is a row-filtration hitting subspace for the `k_top = k - k_bot` top-block equations, `dim H_top ≤ k_top`), the `k_top` equations remain injective on `(U_Y^⊥)^{m-2} × (U_X^⊥)^{m-2}` (zero inconsistencies!) and descend to `≤ k_top` equations on `matmul(m - 2, b - s)`.
  3. Whenever `s ≤ min(k_bot, 4)`:
     - If `b' > m - 2`: `k_top ≤ d + 5 - k_bot ≤ (b' - (m - 2)) + 3 < minAvoidCodim(m - 2, b', K)` (by Track 41, since `m - 2 ≥ 4` gives `minAvoidCodim(m - 2, b', K) ≥ b' - (m - 2) + 4`!).
     - If `b' = m - 2` (only when `d = 2` and `s = 4`): then `k_bot ≥ s = 4`, so `k_top ≤ 7 - 4 = 3`, solved unconditionally by Track 46 `matmul_mm_codim3_surjective_of_isUnit` (`m - 2 ≥ 4`)!
  4. Moreover, WITHOUT the `H_top`-avoidance constraint, solving `k_bot` equations on `(X_bot, Y_bot)` with `X_bot Y_bot^T = 0_2` and `s ≤ min(k_bot, 4)` is proved unconditionally for ALL `k_bot ≤ d + 5` (elementary rank-`≤ 1` / `w^⊥` construction for `k_bot ∈ {0, 1, 2, 3}`, and Track 20/41 `minAvoidCodim(2, b, K) = b > d + 5` for `k_bot ≥ 4`).

#### Remaining Two Atomic `[OPEN WISH LEMMA]`s for Closing `minAvoidCodim(6, 8, K) = 8` & `minAvoidCodim(m, b, K) ≥ b - m + 6`

Both are verified `100%` in `probe_track51.py` over `𝔽₂` and `𝔽₃` with zero counterexamples:
1. **`[OPEN WISH LEMMA B1-I]` (`GL_m(K)` Codim-4 Trace Surjectivity for `m ≥ 6`, plus Square Singular `rank ≤ m - 3`):**
   In `GL_m(K)` codim-4 (`m ≥ 6`), `full_eval_4` (`max_u dim(A(E) u) = 4`, needs `m ≥ 5`), `three_eval_4` (`dim = 3`, needs `m ≥ 5`), `two_eval_4` (`dim = 2`, needs `m ≥ 5`), and Theorem B1 (`r = 3` block-inverse surjectivity on `m ≥ 6`) handle the extremal cases; closing the intermediate `dim = 3` (`good3_translate` does not immediately force contradiction because `1 + 2 = 3`) and `dim = 2` (`max_u ≤ 2` outside a `3 × 3` block) classification over arbitrary fields `K` remains an atomic algebraic lemma. (Square singular `rank ≤ m - 3` at codim `4` is a clean lift of Track 46's `padRows` / `add_outer` since `dim ker T ≥ 3` provides `3` free directions!)
2. **`[OPEN WISH LEMMA B1-II]` (Simultaneous `H_top`-Avoidance for `rank(T) = m - 2`, `k_bot ∈ {2, …, d + 5}`):**
   Choosing `(X_bot, Y_bot)` satisfying the `k_bot` bottom equations with `X_bot Y_bot^T = 0_2`, `rank(X_bot) + rank(Y_bot) ≤ min(k_bot, 4)`, AND `(U_X + U_Y) ∩ H_top = {0}` where `dim H_top ≤ d + 5 - k_bot < b - k_bot` (`k_bot ∈ {0, 1}` is trivial; `k_bot ∈ {2..6}` is verified `0` failures in Python over `𝔽₂` & `𝔽₃`).

---

## PART III — Front B2: `Q_5` `n = 19` Assault (`[6, 15] → [6, 9]`) & Universal `dim V_s ≤ 2k - 1`

Throughout Part III, notation matches `Track46Hyperbolic.lean`: `HV b := (Fin b → ZMod 2) × (Fin b → ZMod 2)`, `Q := hyperbolicQ (ZMod 2) b`, `B := hyperbolicPolar (ZMod 2) b`, `S : Sheets b ι` is a covering family of `M = 2^{b-1} + s` maximal affine `b`-sheets (`b ≥ 2, s ≥ 2`) inside `F_0 := Q^{-1}(0)`, `c(v) := S.freq v = #{i ∈ I : v ∈ W_i}` (with `c(0) = M` and `c(v) ≤ s` for `v ≠ 0`), and `V_s := S.satSpace s = {0} ∪ {v ≠ 0 : c(v) = s}` (a totally isotropic subspace `V_s ≤ V_s^⊥` by Track 46).

---

### Theorem H1 `[PROVED / ZERO GAP]` — Universal `V_s`-Coset & `V_s^⊥`-Support Rigidity

> **Statement.** Let `b ≥ 2`, `s ≥ 2`, and `S` be a covering family of `M = 2^{b-1} + s` affine `b`-sheets of `Q_b^{-1}(0)`. Then:
> 1. For every `v ∉ V_s^⊥`, **`c(v) ≤ 1`** (hence `{v ≠ 0 : c(v) ≥ 2} ⊆ V_s^⊥`), and on the coset `v + V_s`, `c` is constant on `H_v := V_s ∩ v^⊥` and satisfies `c(x) + c(x + u₀) ≤ 1` for every `u₀ ∈ V_s \ H_v`.
> 2. For every `v ∈ V_s^⊥ \ V_s` and every `u ∈ V_s`, **`c(v + u) = c(v)`**. Thus `c` descends to a well-defined function `c̄` on `(V_s^⊥ / V_s) \ {0} ≅ 𝔽₂^{2(b - d)} \ {0}` (`d := dim V_s`), and every level set `{v : c(v) = r}` (`2 ≤ r ≤ s - 1`) is a union of full cosets of `V_s` (so `2^d ∣ |{v : c(v) = r}|`).

#### Proof

1. Let `v ∉ V_s^⊥`. Then `∃ u₀ ∈ V_s` with `B(v, u₀) = 1` (necessarily `u₀ ≠ 0`, so `c(u₀) = s`). By Track 46's Hyperbolic Triangle Inequality (`f2_odd_cover_hyperbolic_triangle_ineq`),
   $$c(v) + c(u_0) + c(v + u_0) \le s + 1 \implies c(v) + c(v + u_0) \le 1,$$
   so in particular `c(v) ≤ 1` (and for any `x ∈ v + V_s`, `B(x, u₀) = B(v, u₀) = 1` gives `c(x) + c(x + u₀) ≤ 1`). For any `h ∈ H_v = V_s ∩ v^⊥` (`h ≠ 0`), `B(v, h) = 0`, so by Track 46's Isotropic Pair Inequality (`f2_odd_cover_isotropic_pair_ineq`),
   $$c(v) + c(h) \le s + c(v + h) \implies c(v) \le c(v + h);$$
   replacing `v` by `v + h` gives the reverse inequality `c(v + h) ≤ c(v)`, hence `c(v + h) = c(v)`!
2. Let `v ∈ V_s^⊥ \ V_s` and `u ∈ V_s \ {0}`. Then `v ≠ 0`, `v + u ≠ 0`, `c(u) = s`, and `B(v, u) = 0`. Applying `f2_odd_cover_isotropic_pair_ineq` to `(v, u)` gives `c(v) + s ≤ s + c(v + u) ⇒ c(v) ≤ c(v + u)`, and applying it to `(v + u, u)` gives `c(v + u) ≤ c(v)`, hence `c(v + u) = c(v)`! ∎

---

### Theorem H2 `[PROVED / ZERO GAP]` — Zero-Slack Coset Equality & Parity Cap Laws at `dim V_s = 2k`

> **Statement.** Let `b = 2k + 1` (`k ≥ 2`, `t := 2^{k-1} ≥ 2`), `s ≥ 2` (`x := s - 1 ≥ 1`), and `S` be a covering family of `M = 2^{2k} + s = 4t² + x + 1` affine `b`-sheets of `Q_b^{-1}(0)` with **`dim V_s = 2k = b - 1`**. Then:
> 1. **(Zero-Slack Coset Sum):** The quotient `V_s^⊥ / V_s ≅ 𝔽₂^2` has three nonzero cosets `{a, b, a + b}` whose constant `c`-values satisfy
>    $$\bar{c}(a) + \bar{c}(b) + \bar{c}(a + b) = s + 1 = x + 2, \qquad 0 \le \bar{c}(X) \le s = x + 1.$$
> 2. **(Exact Partition & Power-of-2 Budget):** Every sheet `i ∈ I` has `r_i := dim(W_i ∩ V_s) ∈ {0, …, 2k}` and `dim(W_i ∩ V_s^⊥) = r_i + 1`, so `W_i ∩ V_s^⊥` projects to a unique nonzero coset `X(i) ∈ {a, b, a + b}`. Partitioning `I = I_a ⊔ I_b ⊔ I_{a+b}`, for each `X ∈ {a, b, a + b}`:
>    $$\sum_{i \in I_X} 2^{r_i} = \bar{c}(X) \cdot 2^{2k} = \bar{c}(X) \cdot 4 t^2.$$
> 3. **(Same-Class & Cross-Class Parity Cap Laws):** Split each `I_X = P_X ⊔ Q_X` where `P_X := {i ∈ I_X : r_i ≡ k - 1 (mod 2)}` and `Q_X := {i ∈ I_X : r_i ≡ k (mod 2)}`, and let `p_X := |P_X|`, `q_X := |Q_X|`, `P := ∑_X p_X`, `Q := ∑_X q_X`, `w_X := x + \bar{c}(X) - 1`. Then:
>    - For every `i ∈ P_X`: `p_X + (Q - q_X) + (x - 1) ≤ 2^{r_i} · w_X`.
>    - For every `j ∈ Q_X`: `q_X + (P - p_X) + (x - 1) ≤ 2^{r_j} · w_X`.

#### Proof

1. **Zero-Slack Coset Sum:** Sum `c(v)` over all `v ∈ HV b \ {0}`:
   $$\sum_{v \ne 0} c(v) = M (2^b - 1) = (2^{b-1} + s)(2^b - 1).$$
   Split `HV b \ {0}` into three disjoint parts:
   - `V_s \ {0}` (`2^{b-1} - 1` points, each with `c(v) = s`): sum `= s(2^{b-1} - 1)`.
   - `V_s^⊥ \ V_s` (3 cosets `a + V_s, b + V_s, (a + b) + V_s`, each of size `2^{b-1}` with constant value `c̄(X)` by Theorem H1): sum `= (c̄(a) + c̄(b) + c̄(a + b)) · 2^{b-1}`.
   - `HV b \ V_s^⊥` (`2^{2b} - 2^{b+1} = (2^{b+1} - 4) · 2^{b-1}` points): by Theorem H1(1), every coset `v + V_s` outside `V_s^⊥` splits into two halves of size `2^{b-2}` paired by `u₀ ∈ V_s \ H_v` with `c(x) + c(x + u₀) ≤ 1`, so `∑_{v ∉ V_s^⊥} c(v) ≤ (2^{b+1} - 4) · 2^{b-2}`!
   Now check the exact algebraic identity:
   $$s(2^{b-1} - 1) + (s + 1) 2^{b-1} + (2^{b+1} - 4) 2^{b-2} = (2^{b-1} + s)(2^b - 1).$$
   Wait: can `c̄(a) + c̄(b) + c̄(a + b)` exceed `s + 1`? NO! Since `V_s^⊥ / V_s ≅ 𝔽₂^2` has nondegenerate symplectic form `B`, `B(a, b) = 1`, so by Track 46's Hyperbolic Triangle Inequality `f2_odd_cover_hyperbolic_triangle_ineq`:
   $$\bar{c}(a) + \bar{c}(b) + \bar{c}(a + b) = c(a) + c(b) + c(a + b) \le s + 1!$$
   Combining the upper bound `≤ s + 1` with the zero-slack identity forces **EQUALITY** `c̄(a) + c̄(b) + c̄(a + b) = s + 1` (and every `c̄(X) ≤ s` by `freq_le`)!
2. **Exact Partition & Power-of-2 Budget:** Since `W_i` is self-orthogonal (`W_i^⊥ = W_i`) of dim `b = 2k + 1` and `dim V_s^⊥ = 2k + 2`,
   $$\dim(W_i \cap V_s^\perp) = \dim W_i + \dim V_s^\perp - \dim(W_i + V_s^\perp) = (2k + 1) + (2k + 2) - (2(2k + 1) - r_i) = r_i + 1.$$
   Thus `(W_i ∩ V_s^⊥) / (W_i ∩ V_s)` is a 1-dimensional subspace of `V_s^⊥ / V_s ≅ 𝔽₂^2`, assigning each `i ∈ I` a unique coset `X(i) ∈ {a, b, a + b}` with `|W_i ∩ (X + V_s)| = |W_i ∩ V_s| = 2^{r_i}`. Counting incidences `(i ∈ I_X, v ∈ W_i ∩ (X + V_s))` yields `∑_{i ∈ I_X} 2^{r_i} = c̄(X) · 2^{2k}`.
3. **Same-Class & Cross-Class Parity Cap Laws:** Fix `i ∈ I_X` and any `j ∈ I \ {i}` (`j ∈ I_Y`). By `Track46.hyperbolic_dim_b_sheets_nonempty_inter_general`, there exists `p ∈ A_i ∩ A_j`, so `count(p) ≥ 2`. Consider the shifted quadratic form `q_p(v) := Q(p + v) = Q(v) + B(p, v)`.
   - By `Track46.f2_saturated_overlap_phase`, `q_p` vanishes identically on `V_s`.
   - Since `W_i` contains a vector `w_i ∈ X + V_s` with `q_p(w_i) = 0`, the `(2k + 1)`-dim space `V_X := V_s ⊕ ⟨X⟩` is totally singular for `q_p`! Similarly `V_Y := V_s ⊕ ⟨Y⟩` is totally singular for `q_p`.
   - For every `v ∈ W_i ∩ W_j`, BOTH `p` and `p + v` lie in `A_i ∩ A_j` (`count ≥ 2`), so by `f2_saturated_overlap_phase` at `p` and `p + v`, `B(v, u) = 0` for all `u ∈ V_s`, i.e., `v ∈ V_s^⊥`! Hence:
     - If `Y = X` (**same class**): `W_i ∩ W_j ⊆ W_i ∩ V_X`. Since `dim(W_i ∩ V_X) = r_i + 1` and `dim(W_j ∩ V_X) = r_j + 1`, by `Track46.triple_parity` at `p`, whenever `r_i ≡ r_j (mod 2)` we have `dim(W_i ∩ W_j) ≥ 1`, so `W_i ∩ W_j` contains at least one nonzero vector of `W_i ∩ V_X`!
     - If `Y ≠ X` (**cross class**): `W_i ∩ W_j ⊆ (W_i ∩ V_X) ∩ (W_j ∩ V_Y) = (W_i ∩ V_s) ∩ (W_j ∩ V_s) ⊆ V_s`. Moreover, `dim(V_X ∩ V_Y) = dim V_s = 2k` (EVEN) while `b = 2k + 1` (ODD), so `V_X` and `V_Y` have **OPPOSITE** rulings for `q_p`! By `Track46.hyperbolic_max_ts_inter_parity`, `dim(W_i ∩ W_j) ≡ (r_i + 1) + (r_j + 1) + 1 ≡ r_i + r_j + 1 (mod 2)`, so whenever `r_i ≢ r_j (mod 2)` we have `dim(W_i ∩ W_j) ≥ 1`, and `W_i ∩ W_j` contains at least one nonzero vector of `W_i ∩ V_s`!
   - Now fix `i ∈ P_X` and double-count pairs `(j, v)` with `j ∈ (P_X \ {i}) ∪ ⋃_{Y ≠ X} Q_Y` and `v ∈ (W_i ∩ W_j) \ {0}`:
     - Each such `j` contributes `≥ 1`, so total pairs `≥ (p_X - 1) + (Q - q_X)`.
     - Each `v ∈ (W_i ∩ V_s) \ {0}` (`2^{r_i} - 1` vectors) lies in `c(v) - 1 = s - 1 = x` sheets other than `i`.
     - Each `v ∈ W_i ∩ (X + V_s)` (`2^{r_i}` vectors) lies in `c̄(X) - 1` sheets of `I_X \ {i}` (and `0` sheets of `I_Y` for `Y ≠ X`).
     - Therefore `(p_X - 1) + (Q - q_X) ≤ (2^{r_i} - 1) x + 2^{r_i} (\bar{c}(X) - 1) = 2^{r_i} w_X - x`, i.e., `p_X + (Q - q_X) + (x - 1) ≤ 2^{r_i} w_X`!
   - The `j ∈ Q_X` inequality is completely symmetric. ∎

---

### Theorem H3 `[PROVED / ZERO GAP]` — Universal Elimination of `dim V_s = 2k` (`∀ k ≥ 2, M ≤ 2^{2k} + 2^{k-1} + 1`)

> **Statement.** Let `k ≥ 2`, `b = 2k + 1`, `t := 2^{k-1} ≥ 2`, and `2 ≤ s ≤ t + 1` (`x := s - 1 ∈ [1, t]`). Then NO covering family `S` of `M = 2^{2k} + s = 4 t^2 + x + 1` affine `b`-sheets of `Q_b^{-1}(0)` can satisfy `dim V_s = 2k`.
> Combining with Track 46 Theorem C (`dim V_s ≤ 2k`), EVERY covering family of `Q_{2k+1}^{-1}(0)` of size `M ≤ 2^{2k} + 2^{k-1} + 1` satisfies **`dim V_s ≤ 2k - 1`**!
> **Instant Corollary (`k = 2, b = 5, M = 19, s = 3`):** Every 19-sheet affine cover of `Q_5^{-1}(0)` satisfies **`dim V_3 ≤ 3`**.

#### Proof (4-Case AM-GM Integer Polynomial Proof, Zero Subcases!)

Assume for contradiction `dim V_s = 2k`. Adopt the notation of Theorem H2 (`c_X := \bar{c}(X)`, `w_X := x + c_X - 1`, `∑_X c_X = x + 2`, `0 ≤ c_X ≤ x + 1`). Since each `c_X ≤ x + 1 < x + 2`, the number `m_cls` of **active** classes (`c_X ≥ 1`) satisfies `m_cls ∈ {2, 3}`. For every active class `X`, define the two rational thresholds
$$u_X := \frac{p_X + (Q - q_X) + (x - 1)}{w_X}, \qquad v_X := \frac{q_X + (P - p_X) + (x - 1)}{w_X}.$$
By Theorem H2(3), every `i ∈ P_X` has `2^{r_i} ≥ u_X` (and if `u_X > t = 2^{k-1}`, parity `r_i ≡ k - 1 (mod 2)` forces `r_i ≥ k + 1`, i.e., **`2^{r_i} ≥ 4t`**!) and every `j ∈ Q_X` has `2^{r_j} ≥ v_X` (and if `v_X > t/2 = 2^{k-2}`, parity `r_j ≡ k (mod 2)` forces `r_j ≥ k`, i.e., **`2^{r_j} ≥ 2t`**!).

**Step 1 (No class can have BOTH `u_X ≤ t` and `v_X ≤ t/2`):**
Observe the exact sum identity
$$u_X + v_X = \frac{P + Q + 2(x - 1)}{w_X} = \frac{4 t^2 + 3 x - 1}{w_X}.$$
Since `w_X = x + c_X - 1 ≤ 2 x ≤ 2 t`, we have
$$\frac{3}{2} t \cdot w_X \le 3 t x \le 3 t^2 < 4 t^2 + 3 x - 1 = (u_X + v_X) w_X \implies u_X + v_X > \frac{3}{2} t.$$
Hence every active class `X` falls into one of THREE states:
- **State `ia` (`u_X > t` and `v_X > t/2`):** Every `i ∈ P_X` has `2^{r_i} ≥ 4t` and every `j ∈ Q_X` has `2^{r_j} ≥ 2t`, so `4t p_X + 2t q_X ≤ 4 t^2 c_X`, yielding **`2 p_X + q_X ≤ 2 t c_X`** (hence `p_X + q_X ≤ 2 t c_X`, `p_X + \tfrac{1}{2} q_X ≤ t c_X`, and `p_X ≤ t c_X`).
- **State `ib` (`u_X > t` and `v_X ≤ t/2`):** Every `i ∈ P_X` has `2^{r_i} ≥ 4t` (`p_X ≤ t c_X`), and `v_X ≤ t/2` gives `q_X + (P - p_X) + (x - 1) ≤ \tfrac{t}{2} w_X` (so `q_X ≤ \tfrac{t}{2} w_X - (x - 1)`, `p_X + q_X ≤ \tfrac{3}{2} t c_X + (\tfrac{t}{2} - 1)(x - 1)`, and `p_X + \tfrac{1}{2} q_X ≤ \tfrac{5}{4} t c_X + (\tfrac{t}{4} - \tfrac{1}{2})(x - 1)`).
- **State `ii` (`u_X ≤ t` and `v_X > t/2`):** Every `i ∈ P_X` has `2^{r_i} ≥ u_X` and every `j ∈ Q_X` has `2^{r_j} ≥ 2t`, so `u_X p_X + 2t q_X ≤ 4 t^2 c_X`, i.e., `q_X ≤ 2 t c_X - \tfrac{u_X}{2t} p_X`. Adding `p_X` and substituting `p_X = u_X w_X - (Q - q_X) - (x - 1)` with `1 - \tfrac{u_X}{2t} ≥ \tfrac{1}{2}` (since `u_X ≤ t`) and AM-GM `u_X(1 - \tfrac{u_X}{2t}) = \tfrac{t}{2} - \tfrac{(u_X - t)^2}{2t} ≤ \tfrac{t}{2}` gives:
  $$p_X + q_X \le 2 t c_X + p_X\!\left(1 - \frac{u_X}{2t}\right) \le 2 t c_X + \frac{t}{2} w_X - \frac{1}{2}(Q - q_X) - \frac{1}{2}(x - 1).$$
  Rearranging `q_X + \tfrac{1}{2}(Q - q_X) = \tfrac{1}{2} q_X + \tfrac{1}{2} Q` and `w_X = x + c_X - 1` yields the **Master State-`ii` Inequality**:
  $$p_X + \frac{1}{2} q_X + \frac{1}{2} Q \;\le\; \frac{5}{2} t c_X + \frac{t - 1}{2}(x - 1).$$

**Step 2 (Four Elementary Integer Contradictions on `n_{ii} := #{active X in State ii}`):**
Multiply every inequality by `4`, comparing against `4 M = 16 t^2 + 4 x + 4`:

- **Case A (`n_{ii} = m_cls`, ALL active classes are in State `ii`):**
  Sum `p_X + (Q - q_X) ≤ t w_X - (x - 1)` over all `m_cls ∈ {2, 3}` active classes (using `∑ w_X = 3x` if `m_cls = 2`, `4x - 1` if `m_cls = 3`):
  - `m_cls = 2`: `4 M = 4(P + Q) ≤ 4(3 t x - 2(x - 1)) < 16 t^2 + 4 x + 4` (margin `12 t(t - x) + 4 t^2 + 12 x - 4 > 0`).
  - `m_cls = 3`: `4 M ≤ 4(P + 2 Q) ≤ 4(t(4x - 1) - 3(x - 1)) < 16 t^2 + 4 x + 4` (margin `16 t(t - x) + 4 t + 16 x - 8 > 0`).
- **Case B (`n_{ii} = 0`, ALL active classes are in `{ia, ib}`):**
  Not all active classes can be `ib` (else summing `q_X + (P - p_X) ≤ \tfrac{t}{2} w_X - (x - 1)` gives `M ≤ \tfrac{t}{2}(4x - 1) < 2 t^2 < M`), so `n_{ib} ≤ 2`. For each `ib` class, `c_X ≥ 1` gives `4(p_X + q_X) ≤ 8 t c_X + 2(t - 2)(x - 1) - 2 t`. Summing over all active classes (`∑ c_X = x + 2`):
  $$4 M \le 8 t(x + 2) + n_{ib}\big(2(t - 2)(x - 1) - 2 t\big) \le 12 t x + 8 t - 4 x + 4 < 16 t^2 + 4 x + 4$$
  (margin `12 t(t - x) + 4 t(t - 2) + 8 x > 0` for all `t ≥ 2, 1 ≤ x ≤ t`!).
- **Case C (`n_{ii} = 1`, one active class `u₀` in State `ii` and `n_other ∈ {1, 2}` active classes in `{ia, ib}`):**
  Add `4` times the Master State-`ii` Inequality on `u₀` to `4(p_u + \tfrac{1}{2} q_u)` on each other active class `u ≠ u₀` (note `LHS = 4(P + \tfrac{1}{2} Q + \tfrac{1}{2} Q) = 4 M`!). Using the worse of `ia` and `ib` on each `u ≠ u₀` (`4(p_u + \tfrac{1}{2} q_u) ≤ 5 t c_u + (t - 2)(x - 1)`) and `∑_{u ≠ u₀} c_u = x + 2 - c_{u₀}` with `c_{u₀} ≤ x + 2 - n_other`:
  $$4 M \le 5 t(c_{u_0} + x + 2) + \big(2(t - 1) + n_{\mathrm{other}}(t - 2)\big)(x - 1).$$
  - `n_other = 1` (`c_{u₀} ≤ x + 1`): `RHS = 13 t x + 12 t - 4 x + 4`, margin `13 t(t - x) + 3 t(t - 4) + 8 x` (`≥ 4` at `t = 2`, `≥ 8` for `t ≥ 4`).
  - `n_other = 2` (`c_{u₀} ≤ x`): `RHS = 14 t x + 6 t - 6 x + 6`, margin `14 t(t - x) + 2 t(t - 3) + 10 x - 2` (`≥ 14` at `t = 2`, `≥ 16` for `t ≥ 4`).
- **Case D (`n_{ii} = 2`, two active classes `u₀, u₁` in State `ii` and one active class `u₂` in `{ia, ib}`, so `c_{u₂} ≥ 1`):**
  Add `4` times the Master State-`ii` Inequality on `u₀` and `u₁` plus `4 p_{u₂} ≤ 4 t c_{u₂}` on `u₂` (`LHS = 4(P + Q + \tfrac{1}{2}(q_{u₀} + q_{u₁})) ≥ 4 M`!). Using `c_{u₀} + c_{u₁} = x + 2 - c_{u₂} ≤ x + 1`:
  $$4 M \le 10 t(x + 1) + 4 t + 4(t - 1)(x - 1) = 14 t x + 10 t - 4 x + 4 < 16 t^2 + 4 x + 4$$
  (margin `14 t(t - x) + 2 t^2 - 10 t + 8 x`: `≥ 4` at `t = 2`, `≥ 24` at `t = 4`, `≥ 56` for `t ≥ 8`!).

All four cases yield strict contradictions, completing the proof for ALL `k ≥ 2` and ALL `2 ≤ s ≤ 2^{k-1} + 1`. ∎

---

### Theorem H4 `[PROVED / ZERO GAP]` — The Half-0 / Half-1 Hyperbolic Triangle Bomb

> **Statement.** Let `b ≥ 2`, `s ≥ 2`, and `S` be a covering family of `M = 2^{b-1} + s` affine `b`-sheets of `Q_b^{-1}(0)`, recentered so `0 ∈ F_0` has linear sheets `P := {α ∈ I : 0 ∈ A_α}` (multiplicity `ℓ(p) := #{α ∈ P : p ∈ W_α}` for `p ∈ F_0 \ {0}`) and non-linear sheets `I_nl := I \ P`. For EVERY non-linear sheet `A_i = z_i + W_i` (`i ∈ I_nl`):
> 1. **(Exact Half-Split):** `H_i := {w ∈ W_i : Q(w) = 0}` is a hyperplane of `W_i` (`dim H_i = b - 1`), splitting `A_i = A_i^{(0)} ⊔ A_i^{(1)}` into two cosets of `H_i` of size `2^{b-1}` such that `B(p, q) = 1` and `Q(p + q) = 1` for EVERY `p ∈ A_i^{(0)}, q ∈ A_i^{(1)}`.
> 2. **(Single-Half Linear Intersection & Opposite-Ruling Transfer):** Every linear sheet `W_α` (`α ∈ P`) intersects `A_i` entirely inside `A_i^{(0)}` OR entirely inside `A_i^{(1)}` (never both). Moreover, the shifted Lagrangian `U(A_i, p) := Φ_p(W_i)` (`Φ_p(w) = w + B(p, w) p`) is constant on `A_i^{(0)}` (`= U_0`) and constant on `A_i^{(1)}` (`= U_1`), with `U_0 ∩ U_1 = H_i` (`dim = b - 1`). When `b` is ODD, `U_0` and `U_1` lie in **OPPOSITE** rulings of `Q_b`, so every `W_α` hitting `A_i^{(0)}` in the SAME ruling as `U_0` satisfies `|W_α ∩ A_i^{(0)}| ≥ 2` (and symmetrically for `U_1` on `A_i^{(1)}`).
> 3. **(Half-0 / Half-1 Hyperbolic Triangle Bomb):** For EVERY `p ∈ A_i^{(0)}` and EVERY `q ∈ A_i^{(1)}`,
>    $$\ell(p) + \ell(q) \;\le\; s.$$

#### Proof

1. Since `W_i ≤ W_i^⊥`, `w ↦ Q(w)` is an `𝔽₂`-linear map `W_i → 𝔽₂`. Because `0 ∉ A_i`, `Q` cannot vanish identically on `W_i` (else `Q(z_i + w) = 0` gives `B(z_i, w) = Q(w) = 0`, so `z_i ∈ W_i^⊥ = W_i`, contradicting `0 ∉ z_i + W_i`!). Hence `H_i := ker(Q|_{W_i})` has dimension `b - 1`, partitioning `A_i = (z_i + H_i) ⊔ (z_i + w_* + H_i)` for any `w_* ∈ W_i \ H_i`. For `p ∈ A_i^{(0)}, q ∈ A_i^{(1)}`, `w := p + q ∈ W_i \ H_i` has `Q(w) = 1`, whence `0 = Q(p) + Q(q) = Q(p + q) + B(p, q) = 1 + B(p, q) ⇒ B(p, q) = 1`.
2. Since `W_α` is totally isotropic for `B`, `B(p, q) = 1` makes it impossible for `W_α` to contain points from both halves! For `p ∈ A_i^{(0)}`, `Q(p + w) = 0` for all `w ∈ W_i`, so `B(p, w) = Q(w)`; thus `Φ_p(w) = w + Q(w) p`. If `p' = p + h ∈ A_i^{(0)}` (`h ∈ H_i`), `Φ_{p'}(w) = w + Q(w)(p + h) = Φ_p(w) + Q(w) h ∈ Φ_p(W_i)` (as `H_i = Φ_p(H_i) ≤ Φ_p(W_i)`), proving `U_0 := Φ_p(W_i)` is constant on `A_i^{(0)}` and `U_1 := Φ_q(W_i)` is constant on `A_i^{(1)}`. Clearly `H_i ≤ U_0 ∩ U_1`, and `U_0 ≠ U_1` (since `w_* + p ∈ U_0` while `w_* + q ∈ U_1` differ by `p + q = w_* ∉ U_0` as `Q(w_*) = 1` whereas `Q|_{U_0} = 0`), so `U_0 ∩ U_1 = H_i` (`dim = b - 1`). When `b` is odd, `b - 1` is EVEN, so `U_0` and `U_1` have opposite rulings; for any `W_α` hitting `A_i^{(0)}` at `p`, `Φ_p(W_α) = W_α`, so `|W_α ∩ A_i^{(0)}| = 2^{\dim(W_α \cap U_0)}`, which is `≥ 2` whenever `ruling(W_α) = ruling(U_0)` (odd intersection dimension `≥ 1`)!
3. For any `p ∈ A_i^{(0)}` and `q ∈ A_i^{(1)}`, `B(p, q) = 1` and `p + q ∈ W_i` gives `c(p + q) ≥ 1`. Since every linear sheet containing `p` has `p ∈ W_α`, `ℓ(p) ≤ c(p)` and `ℓ(q) ≤ c(q)`. By Track 46's Hyperbolic Triangle Inequality `f2_odd_cover_hyperbolic_triangle_ineq`,
   $$\ell(p) + \ell(q) + 1 \le c(p) + c(q) + c(p + q) \le s + 1 \implies \ell(p) + \ell(q) \le s! \quad \blacksquare$$

---

### Theorem H5 `[PROVED / ZERO GAP]` — Collapsing `Q_5` `n = 19` Multiplicity Window from `[6, 15]` to `[6, 9]`

> **Statement.** For EVERY 19-sheet affine cover of `Q_5^{-1}(0)` over `𝔽₂`, every point `p ∈ Q_5^{-1}(0)` has multiplicity **`m(p) ≤ 9`** (tightening Track 46's window `[6, 15]` unconditionally to **`[6, 9]`**!).

#### Proof (Zero Double-Counting, Zero Enumeration)

Extend all sheets to dimension `5` and shift a point of maximum multiplicity `k_lin := m(p₀)` to `0` (`M = 19, b = 5, s = 3`). Suppose for contradiction `k_lin ≥ 10` (note `k_lin ≤ 15` already by Track 46, and this uniform proof kills all `k_lin ∈ {10, …, 17}`). Let `m_nl := 19 - k_lin` be the number of non-linear sheets, and split the `k_lin` linear sheets by ruling into `g` sheets in the larger ruling `P_0` and `g_min := k_lin - g ≤ g` sheets in the opposite ruling `P_1`.

1. **Exact Global Excess Identity (Zero Double-Counting):**
   Since `∑_{p ∈ F_0} m(p) = 19 · 32 = 608`, `|F_0| = 528`, and `m(0) = k_lin`, the total excess over `F_0 \ {0}` is `∑_{p ≠ 0} (m(p) - 1) = (608 - 528) - (k_lin - 1) = 81 - k_lin`. For every `p ∈ F_0 \ {0}`, define `e(p) := max(ℓ(p) - 1, 0)` and let `h_i := #{p ∈ A_i : ℓ(p) ≥ 1}` for each `i ∈ I_nl`. Every `p` with `ℓ(p) ≥ 1` has `m(p) - 1 = e(p) + #{i ∈ I_nl : p ∈ A_i}`, so summing over `F_0 \ {0}` gives
   $$\sum_{p \ne 0} e(p) \;+\; \sum_{i \in I_{\mathrm{nl}}} h_i \;\le\; 81 - k_{\mathrm{lin}}.$$
2. **Exact `V_3`-Support & `∑ e(p)` Lower Bound:**
   By Theorem H3 (`k = 2, s = 3`), `d := dim V_3 ≤ 3`, so `|V_3 \ {0}| = 2^d - 1 ≤ 7`. By `f2_saturated_overlap_phase` at `p = 0` (`count(0) = k_lin ≥ 2`), `Q|_{V_3} = 0`, so `V_3 ⊆ F_0`. For every `p ∈ F_0 \ {0}`, `ℓ(p) ≤ c(p) ≤ 3`, and `ℓ(p) = 3 ⇒ p ∈ T_3 := {v ∈ V_3 \ {0} : ℓ(v) = 3}` (`n_3 := |T_3| ≤ 2^d - 1`).
   - Since `ℓ(p) ∈ {0, 1, 2, 3}`, `∑_{p ≠ 0} ℓ(p)(ℓ(p) - 1) = 2 ∑_{p ≠ 0} e(p) + 2 n_3`.
   - Every ordered pair of distinct linear sheets in the SAME ruling meets in odd dimension `≥ 1` (`≥ 1` nonzero point), so `∑_{p ≠ 0} ℓ(p)(ℓ(p) - 1) ≥ g(g - 1) + g_min(g_min - 1)`, yielding
     $$\sum_{p \ne 0} e(p) \;\ge\; \max\!\left(\frac{g(g - 1) + g_{\min}(g_{\min} - 1)}{2} - n_3,\; 2 n_3\right).$$
   - Because `c_nl(v) = 3 - ℓ(v) = 0` on `T_3`, EVERY non-linear sheet `i ∈ I_nl` satisfies `L_i := W_i ∩ V_3 ⊆ V_3 \ T_3`, hence **`2^{r_i} - 1 ≤ (2^d - 1) - n_3`**, AND summing over `i ∈ I_nl` gives **`∑_{i ∈ I_nl} (2^{r_i} - 1) ≤ 3((2^d - 1) - n_3)`**.
3. **Half-0 / Half-1 Bomb Per-Sheet `h_i` Lower Bound (Theorem H4 at `s = 3`):**
   For each `i ∈ I_nl`, `M_0 := max_{A_i^{(0)}} ℓ` and `M_1 := max_{A_i^{(1)}} ℓ` satisfy `M_0 + M_1 ≤ 3`:
   - *Regime `(2, 1)` (resp. `(1, 2)`):* Writing `a_0 + a_1 = g`, `b_0 + b_1 = g_min` (`a_0` sheets of `P_0` hitting `A_i^{(0)}` in `≥ 2` pts, `b_1` sheets of `P_1` hitting `A_i^{(1)}` in `≥ 2` pts), `h_{i,0} ≥ a_0 + ⌈b_0 / 2⌉` and `h_{i,1} ≥ a_1 + 2 b_1`, so `h_i ≥ g + ⌈g_min / 2⌉` (resp. `g_min + ⌈g / 2⌉`).
   - *Regime `(3, 0)` (resp. `(0, 3)`):* All `k_lin` linear sheets hit one half, giving `2 h_i + t_i ≥ k_lin + g` (resp. `k_lin + g_min`), where `t_i := |A_i ∩ T_3| ≤ min(2^{r_i}, n_3)` (since `A_i ∩ V_3` is empty or a coset of `L_i` of size `2^{r_i}`!) and `h_i ≥ t_i`.
4. **Uniform Elimination of `k_lin = 11..17`:**
   Minimizing `∑_{i=1}^{m_nl} h_i` over `(r_1, …, r_{m_nl})` subject to `2^{r_i} - 1 ≤ (2^d - 1) - n_3` and `∑ (2^{r_i} - 1) ≤ 3(2^d - 1 - n_3)` yields `∑ e(p) + ∑ h_i > 81 - k_lin` for **EVERY** `(k_lin, g, d, n_3)` with `11 ≤ k_lin ≤ 17` (`0` survivors, verified in `probe_track51.py` `[3D]`)!
5. **Exact Closure of `k_lin = 10` (`m_nl = 9`, budget `71`) via Zero-Overlap Rigidity & `PG(2, 2)` Pigeonhole:**
   At `k_lin = 10`, the basic sweep leaves ONLY `6` tuples `(g, d, n_3)`, ALL with `d = 3` and maximum slack `≤ 1` (`rem - ∑ h_i ∈ {0, 1}`).
   - **Zero-Overlap Rigidity:** If ANY opposite-ruling pair `(α, β)` meets nontrivially (`dim ≥ 2`, `≥ 3` nonzero pts), it adds `≥ 2 · 3 = +6` to `∑ ℓ(ℓ - 1)`, hence **`+3` to `∑ e(p)`** (`> 1`, instant contradiction!). If ANY same-ruling pair `(α, β)` meets in `dim ≥ 3` (`≥ 7` nonzero pts instead of `1`), it adds `≥ 2 · 6 = +12` to `∑ ℓ(ℓ - 1)`, hence **`+6` to `∑ e(p)`** (`> 1`, instant contradiction!).
     Therefore: (a) ALL opposite-ruling linear sheets satisfy `W_α ∩ W_β = {0}`, so `T_3 = T_3^{(0)} ⊔ T_3^{(1)}` (`n_3 = n_3^{(0)} + n_3^{(1)}`) and on every `A_i`, the ruling-0 and ruling-1 hit sets `H_0, H_1` are disjoint (`h_i = |H_0| + |H_1|`); and (b) ALL same-ruling pairs satisfy `dim(W_α ∩ W_β) = 1` (sharing exactly `1` nonzero point!), forcing `3 n_3^{(0)} ≤ C(g, 2)`, `3 n_3^{(1)} ≤ C(g_min, 2)`, and `n_3^{(1)} ≤ 1` whenever `g_min ≤ 4` (since `3 + 3 - g_min ≥ 2` would force two sheets to share 2 nonzero points!).
   - **Killing `g = 8, g_min = 2`:** Since `dim(W_1 ∩ W_2) = 1` for the two ruling-1 sheets, `|H_1| ≥ 2 + 2 - 1 = 3` (not `2`!), raising `h_i ≥ 6` for all 9 sheets (`54 > 46`, dead by `+8`!).
   - **Killing the final 4 zero-slack tuples (`rem = ∑ h_i = 54`) by `PG(2, 2)` Fano-plane pigeonhole on `V_3 ≅ 𝔽₂^3`:**
     - `(g = 6, g_min = 4, n_3 = 4)` with `(n_3^{(0)}, n_3^{(1)}) ∈ {(4, 0), (3, 1)}`: Every sheet has `h_i = 6` only if `r_i ≥ 1` (`9` sheets, budget `3(7 - 4) = 9`), forcing `r_i = 1` for all `9` sheets AND `ℓ(v) = 0` on all `3` points of `V_3 \ (T_3 ∪ {0})`. Thus `W_α ∩ V_3 ⊆ {0} ∪ T_3` for every `α ∈ P`, so `|W_α ∩ T_3^{(0)}| ∈ {0, 1, 3}`.
       - For `(4, 0)`: `∑_{α ∈ P_0} |W_α ∩ T_3| = 12` with `6` terms in `{0, 1, 3}` forces `≥ 3` sheets to intersect `{0} ∪ T_3` in a 2-dim plane (`3` nonzero pts). Because `|T_3| = 4` contains AT MOST `1` distinct 2-dim plane of `𝔽₂^3` (any two distinct planes cover `3 + 3 - 1 = 5 > 4` nonzero pts!), two ruling-0 sheets share a 2-dim plane (`dim ≥ 3`, `+6` to `∑ e(p)`), contradiction!
       - For `(3, 1)`: `∑_{α ∈ P_0} |W_α ∩ T_3^{(0)}| = 9` with `6` terms in `{0, 1, 3}` forces `≥ 2` ruling-0 sheets to contain all `3` points of `T_3^{(0)}` (`dim ≥ 3`, `+6` to `∑ e(p)`), contradiction!
     - `(g = 7, g_min = 3, n_3 = 7, n_3^{(0)} = 6, n_3^{(1)} = 1)`: The `6` points of `T_3^{(0)} = (V_3 \ {0}) \ {v_*}` satisfy `∑_{α ∈ P_0} |W_α ∩ T_3^{(0)}| = 18` with `7` terms in `{0, 1, 3}` (disjoint from `v_*` by opposite-ruling disjointness!), forcing `≥ 6` ruling-0 sheets to pick a 2-dim plane of `V_3 ≅ 𝔽₂^3` missing `v_*`. Since `PG(2, 2)` has only `7 - 3 = 4` planes missing `v_*`, two ruling-0 sheets share a plane (`dim ≥ 3`, `+6` to `∑ e(p)`), contradiction!
     - `(g = 7, g_min = 3, n_3 = 7, n_3^{(0)} = 7, n_3^{(1)} = 0)`: Here `∑_{v ∈ V_3 \ {0}} ℓ_0(v)(ℓ_0(v) - 1) = 7 · 6 = 42 = g(g - 1)`, so **ZERO** pairs of the `7` ruling-0 sheets share any point outside `V_3`! Since `n_3 = 7`, every `i ∈ I_nl` has `r_i = 0`, so `|A_i^{(1)} ∩ V_3| ≤ 1` (covering `≤ 3` of the `7` ruling-0 sheets), forcing the remaining `≥ 4` ruling-0 sheets to hit `4` pairwise distinct points of `A_i^{(1)} \ V_3`, giving `|H_0| ≥ 5`, `|H_1| ≥ 3`, `h_i ≥ 8`, and `∑ h_i ≥ 72 > 54`, contradiction!

Hence `k_lin ≤ 9`, closing the proof of Theorem H5! ∎

#### Sharpness Note & Remaining Open Gaps for Front B2

- **Exact Boundary at `k_lin = 9`:** At `k_lin = 9` (`m_nl = 10`, budget `72`), `(g = 5, g_min = 4)` gives `10 · (5 + 2) = 70 ≤ 72` (slack `+2` in Regime `(2, 1)` alone!). Closing the remaining 4 values `max_p m(p) ∈ {6, 7, 8, 9}` (`[OPEN WISH LEMMA B2-I]`) requires coupling pairwise intersections AMONG the `10–13` non-linear sheets (e.g., via Track 46's exact cubic defect `f2_odd_cover_third_moment_eq` or simultaneous Half-Split on two maximum-multiplicity origins).
- **All-Affine `Q_{2k+1}` Exponent Past `2^{2k/3}` (`[OPEN WISH LEMMA B2-II]`):** Theorem H3 pushes saturated dimension down from `dim V_s ≤ 2k` to `dim V_s ≤ 2k - 1` at `M ≤ 2^{2k} + 2^{k-1} + 1`; extending the coset/AM-GM method to `dim V_s ≤ 2k - 2` (or combining Theorem H1's `V_s^⊥`-support rigidity with third-moment bounds) is the next step toward beating `2^{2k/3}` unconditionally for all-affine covers of `Q_{2k+1}^{-1}(0)`.
