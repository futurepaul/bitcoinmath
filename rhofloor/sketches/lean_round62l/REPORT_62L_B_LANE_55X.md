# Round 62L-B · Lane 55X: all-prime, all-degree paired punctures and the phase inequality

The [Lean file](../../RhoFloor/Frontier/Round62L/Lane55XPairedPunctures.lean) proves spec items (1), (2) and (4) in full for every prime `p` and degree `d`. Item (3) is proven in its building blocks, base cases and exact inductive steps. The namespace is `RhoFloor.Round62L.Lane55X`. The end-to-end induction over the polynomial class is **not** closed: [Scope](#scope-what-is-and-is-not-closed) lists exactly what remains.

## Verification

| Check | Result |
| --- | --- |
| Command, run from `rhofloor/` | `taskset -c 4 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false RhoFloor/Frontier/Round62L/Lane55XPairedPunctures.lean` |
| Output | empty: 0 errors, 0 warnings, 0 infos |
| Compile time on core 4, last run | **9.149 s wall**, 8.459 s user, 0.642 s sys. The previous run took 9.144 s. |
| Size | 2087 lines, **174 theorems**, 39 definitions |
| Banned tokens | `grep -nwE "sorry\|admit\|axiom\|native_decide\|unsafe\|partial\|opaque\|extern\|implemented_by"` finds nothing |
| Personal paths | A grep for absolute home-directory paths and `file:` URLs finds nothing in either file |
| Build hygiene | no `lake build` or `lake update`; no edit to `RhoFloor.lean`, `lakefile.toml` or `.lake/`; no commit |

I checked axioms with a scratch copy, `<scratch>/AxiomsCheck.lean`. It consists of the file followed by 71 `#print axioms` lines and the `#eval` lines below, and compiles in 9.3 s.

## Theorem inventory

Line numbers are declaration lines in `Lane55XPairedPunctures.lean`. Definitions are in italics.

| Section | Declarations |
| --- | --- |
| §1 Blocks and measures (34) | *`bzero`* 41, *`wt`* 44, *`pt`* 47, *`nu`* 50, *`ind`* 53, *`mu`* 56, *`cat`* 59, `sum_mu` 151, `uSize_mul_mu` 156, `sum_signed_pair` 179, `sum_mul_pt_cat` 191, `sum_nu` 202 |
| §2 Paired punctures (213) | *`Gm`* 220, *`Em`* 226, *`EmInt`* 230, `Gm_eq` 235, `Em_eq` 243, `paired_puncture_generic` 260, **`paired_puncture_identity`** 266, **`paired_puncture_identity_int`** 272, `EmInt_cast` 277, `sum_Gm_right` 285, `sum_Gm_left` 290, `sum_Em_right` 298, `sum_Em_left` 303, **`paired_puncture_marginals`** 311, **`l1_Gm`** 318, `l1_mu_sub_pt` 324, **`l1_Em`** 341, `Em_zero_of_b_one` 349, *`rho`* 367, `rho_bzero` 370, **`sum_rho`** 373, **`l1_rho`** 377 |
| §3 Unmarked-site mixture (405) | *`C1`* 412, *`C2`* 416, *`C3`* 420, *`gam`* 424, `sum_mix_component` 445, `sum_C1` 459, `C_disjoint` 469, `three_uSize_le_sq` 499, `three_gam_le_one` 505, **`mixture_dominated`** 525, **`mixture_residual`** 562 |
| §4 Degree drop (574) | *`subst`* 584, `monomial_drop` 607, **`degree_drop`** 643, **`degree_drop_blocks`** 651 |
| §5 Characters (660) | *`ep`* 667, `ep_eq_toCircle` 670, **`norm_ep`** 673, **`ep_add`** 676, **`ep_zero`** 679, **`star_ep`** 682, `ep_one_ne_one` 690, `norm_one_sub_ep_pos` 699 |
| §6 Sharpness (704) | *`muN`* 713, *`Emu`* 716, *`bits`* 742, *`phase`* 746, *`Psharp`* 751, `Psharp_totalDegree` 755, **`sharpness`** 781, **`sharpness_unbounded`** 804 |
| §7 Closure, contraction, Bessel (820) | `rpow_three_halves` 827, **`closure_bound`** 834, **`closure_bound_sharp`** 857, `closure_bound_rpow` 882, `norm_sum_mul_star_le` 887, **`contraction_three_halves`** 896, `contraction_linear` 911, `sum_sq_le_max_mul_sum` 926, **`bessel_orthogonal`** 935 |
| §8 Random-halving split (987) | *`wsum`* 994, *`Bdd`* 998, *`dlt`* 1001, *`align`* 1004, `wsum_update_linear` 1027, *`sel`* 1052, *`sgn`* 1056, *`flipAt`* 1075, `sum_eq_zero_of_flip_odd` 1112, *`cT`* 1122, `prod_sel_expand` 1136, `wsum_sel_sub` 1165, `sum_norm_sq_cT_le` 1184, **`split_mean`** 1258, **`split_second_moment`** 1284, **`split_exists`** 1327 |
| §9 Field derivative (1399) | *`avg`* 1406, *`Fhat`* 1409, **`derivative_identity`** 1414 |
| §10 Boolean induction skeleton (1449) | *`wI`* 1461, *`AI`* 1465, *`Lgrp`* 1473, `norm_Emu_le` 1477, `Lgrp_zero_groups` 1487, **`base_case_k_zero`** 1496, `AI_const` 1503, **`base_case_degree_zero`** 1525, **`AI_insert`** 1538, **`norm_fix_index_le`** 1595, `totalDegree_aeval_le` 1622, *`freezeBlock`* 1637, `freezeBlock_totalDegree` 1642, `phase_update` 1653 |
| §11 Field induction skeleton (1670) | `avg_sum` 1678, `norm_avg_le` 1687, **`box_product_formula`** 1703, `norm_box_product_le` 1725, `ep_sum` 1734, `weights_factor` 1743, `ep_eq_one_iff` 1749, `sum_ep_dot_eq_zero` 1758, `Fhat_const` 1775, *`LF`* 1782, **`LF_zero_groups`** 1791, **`LF_const`** 1801 |
| §12 Explicit recursion and steps (1823) | *`CF`* 1830, `CF_zero_right` 1837, `CF_zero_left` 1840, `CF_succ` 1842, *`C_bound`* 1850, `C_bound_zero_groups` 1852, `lt_sqrt_succ` 1859, **`field_scalar_step`** 1872, **`loop2_step`** 1912 |
| §13 Field degree drop and growth (1939) | `totalDegree_shift_pow_sub` 1948, `totalDegree_shift_prod_sub` 1967, **`shift_degree_drop`** 2009, `eval_shift` 2023, **`deriv_phase`** 2032, **`CF_le`** 2044, **`C_bound_le`** 2078 |

### Headline statements

Notation: `b = d+1`, `U_b = {v ≠ 0}`, `μ_b` is uniform on `U_b`, and `ν_b(v) = (-1)^{|v|}`.

- **Paired punctures (all `d`).**
  - `ν_b ⊗ μ_b = G_b + E_b` pointwise. In cleared integer form, `ν_b ⊗ 1_{U_b} = |U_b|·G_b + E_b^ℤ`.
  - Closed forms: `G_b(x,y) = ν(x)·δ_{(init x)1}(y)` and `E_b(x,y) = ν(x)(μ(y) − δ_{(init x)1}(y))`.
  - Marginals: `G_b ↦ (ν_b, 0)` and `E_b ↦ (0, 0)`.
  - L¹ norms: `‖G_b‖₁ = 2^b` and `‖E_b‖₁ = 2^b·2(1 − |U_b|⁻¹)`.
  - Residual: `ρ = δ_0 − μ_b − ν_b` vanishes at 0, has mass 0 and `‖ρ‖₁ = |U_b| − |U_b|⁻¹`.
- **Mixture (`d ≥ 1`).** `γ(C₁+C₂+C₃) ≤ μ_b ⊗ μ_b` with `γ = (2^d−1)/(2^{d+1}−1)²`. The components `(u0,u1)`, `(u1,u0)`, `(u1,u1)` with `u ∼ μ_d` are pairwise disjoint. The residual is nonnegative with mass `1 − 3γ ≥ 0`, from `3(2^d−1) ≤ (2^{d+1}−1)²`.
- **Degree drop.** Let `subst live ℓ a i = if live i then X (ℓ i) else C (a i)`. If `deg P ≤ d`, then `deg(P∘subst a − P∘subst b) ≤ d − 1` over **every commutative ring**. `degree_drop_blocks` is the same statement for `ZMod p` on `Fin N × Fin b`. On the field side, `shift_degree_drop` gives `deg(P(X+h) − P) ≤ d − 1`.
- **Characters.** `e_p(z) = exp(2πi·z.val/p)` satisfies `‖e_p z‖ = 1`, `e_p(z+w) = e_p z·e_p w`, `e_p 0 = 1` and `star(e_p z) = e_p(−z)`.
- **Split (all `k`).**
  - The mean is `∑_σ L_σ = |Ω|·2^{-k}·L`.
  - The second moment is `∑_σ ‖L_σ − 2^{-k}L‖² ≤ |Ω|(1−2^{-k})²·K·M`.
  - Good split: if fixed-index sums are `≤ K`, `M/2 ≤ |L|` and `2^{2k+5}K < M`, then some `σ` makes both halves `≥ 2^{-(k+2)}M`.
- **Field-scalar derivative identity.** `F̂(α)·conj F̂(β) = E_h[e_p(−α·h)·(F(·+h)·conj F)^(α−β)]`. Its multi-index form is `box_product_formula`.
- **Sharpness.** `P_sharp = ∑_i ∏_a (1 − x_{i,a})` has degree `≤ b`, and `∑_i ‖E e_p(P(x_{i←0})) − E e_p(P(x))‖ = N·‖1 − e_p 1‖`. This is positive for `p ≥ 2`, so no `N`-uniform bound holds at degree `b` (`sharpness_unbounded`).
- **Exact inductive steps.**
  - `field_scalar_step`: suppose fixed-index sums are at most `K ≤ CF(r+1,k)` and every disjoint-box product is at most `CF(r, 2k+2)`. Then `M ≤ CF(r+1,k+1)`.
  - `loop2_step`: suppose box products are at most `a + B·M^{3/2}`. Then `M ≤ max(2^{2k+5}K, max(1, ((a+B)·4^{k+2})²))`.

## `#print axioms` (exact output, 71 headline theorems)

68 theorems use exactly `[propext, Classical.choice, Quot.sound]`. The three `CF` equation lemmas use only `[propext, Quot.sound]`.

```
'RhoFloor.Round62L.Lane55X.sum_signed_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.sum_nu' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.sum_mu' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.paired_puncture_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.paired_puncture_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.paired_puncture_identity_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.EmInt_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.paired_puncture_marginals' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.l1_Gm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.l1_Em' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.Em_zero_of_b_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.rho_bzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.sum_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.l1_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.sum_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.C_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.three_uSize_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.three_gam_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.mixture_dominated' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.mixture_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.degree_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.degree_drop_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.norm_ep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.ep_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.ep_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.star_ep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.ep_one_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.norm_one_sub_ep_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.Psharp_totalDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.sharpness_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.closure_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.closure_bound_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.closure_bound_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.norm_sum_mul_star_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.contraction_three_halves' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.contraction_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.sum_sq_le_max_mul_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.bessel_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.wsum_update_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.sum_eq_zero_of_flip_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.sum_norm_sq_cT_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.split_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.split_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.split_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.derivative_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.Lgrp_zero_groups' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.base_case_k_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.base_case_degree_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.AI_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.norm_fix_index_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.totalDegree_aeval_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.freezeBlock_totalDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.phase_update' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.box_product_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.norm_box_product_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.weights_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.sum_ep_dot_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.Fhat_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.LF_zero_groups' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.LF_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.CF_zero_right' depends on axioms: [propext, Quot.sound]
'RhoFloor.Round62L.Lane55X.CF_zero_left' depends on axioms: [propext, Quot.sound]
'RhoFloor.Round62L.Lane55X.CF_succ' depends on axioms: [propext, Quot.sound]
'RhoFloor.Round62L.Lane55X.C_bound_zero_groups' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.field_scalar_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.loop2_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.shift_degree_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.deriv_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.CF_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane55X.C_bound_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Scope: what is and is not closed

| Spec item | Status |
| --- | --- |
| (1) Paired punctures, marginals, L¹ norms, residual, mixture | **Closed** for all `d`, with the mixture for `d ≥ 1` |
| (2) Degree drop | **Closed** over every commutative ring and every `d`, plus the `ZMod p` block form |
| (3a) `e_p` laws | **Closed** |
| (3b) Random-halving split: mean, variance, good split | **Closed** for all `k` |
| (3c) Field-scalar derivative identity | **Closed**, including the multi-index box-product form |
| (3d) Bessel, Cauchy–Schwarz contraction, algebraic closure | **Closed** |
| (3e) Base cases `k = 0` and `d = 0` | **Closed** on both the Boolean side (`base_case_k_zero`, `base_case_degree_zero`) and the field side (`LF_zero_groups`, `LF_const`) |
| (3f) Explicit `C_bound p d k`, the r-induction recursion and exact steps | **Closed**: computable `CF` and `C_bound`, `field_scalar_step`, `loop2_step`, `CF_le`, `C_bound_le` |
| (3g) End-to-end theorem `∑_i ‖…‖ ≤ C_bound p d k` for every `P` of degree `≤ d` | **Not closed.** See the list below. |
| (4) Sharpness at degree `b` | **Closed** for every `p ≥ 2`, `N` and `b ≥ 1` |

Three pieces are missing from (3g):

1. **The `hbox` discharge.** `field_scalar_step` takes as a hypothesis that every disjoint-box product is at most `CF r (2k+2)`. Discharging it means combining three proven facts: `box_product_formula`, `deriv_phase` with `shift_degree_drop` (the derivative has degree `≤ r−1`), and the inductive hypothesis over the polynomial class. That combination needs a sup-over-class induction statement. I did not write it.
2. **The Loop 1 transfer.** The Boolean-to-field interpolation sends Boolean degree `d` to field degree `r = d(p−1)`. `C_bound` encodes this as a *definition*, with a factor of `|U_b|` per marked block (`AI_insert`, `norm_fix_index_le`) and `2(p−1)` per frequency. No theorem yet ties the Boolean quantity to `LF`.
3. **Loop 2 constants.** The cross-term and Bessel constants `a` and `B` in `loop2_step` are not derived from the Boolean recursion, and Fourier-sum index fixing with group removal is not formalized.

## `CF` values (Lean `#eval`, exact)

```
CF 1 k, k = 0..5 : [1, 128, 65536, 134217728, 1099511627776, 36028797018963968]
CF r 1, r = 0..4 : [1, 128, 2049, 32769, 1482911]
log₂ CF r 1, r = 0..4 : [0, 7, 11, 15, 20]
log₂ CF r 2, r = 0..3 : [0, 16, 24, 35]
log₂ CF r 3, r = 0..3 : [0, 27, 41, 63]
```

A floating-point evaluation of the log-space recursion, outside Lean, gives `log₂ CF(r,1)/2^{r−1}` = 1.0371 at `r = 10` and 1.0001 at `r = 20`. For `k ∈ {1,2,3,4,8}` it also gives `log₂ CF(r,k)/(2^{r−1}k²)` = 1.000 at `r = 16`.

## What Lean Tightened / Exposed for Round 63

### 1. The exponents in `M² ≲ 1 + M^{3/2}`

- **Where 3/2 comes from.** `contraction_three_halves` is the only place it arises. One side of the cross term has no Bessel saving (`‖X‖₂² ≤ C₁M²`, the `r = 0` side). The other side does (`‖Y‖₂² ≤ C₂M`). When both sides have the saving, `contraction_linear` gives a cross term of order `M`. So the 3/2 is a property of the *r = 0 against r > 0* pairing, not of the method.
- **What the exponent gap costs.** `closure_bound_sharp` proves `cM² ≤ A + B·M^{3/2} ⇒ M ≤ max(√(2A/c), (2B/c)²)`. The gap `2 − 3/2 = 1/2` **squares** `B/c`. The Loop 2 split gives `c = 4^{−(k+2)}`, so the B-branch costs `log₂ M ≈ 4k + 10 + 2·log₂B`. The A-branch costs only `½·log₂A + k + O(1)`. A cross-term exponent of `2 − ε` would give `(B/c)^{1/ε}`, so 3/2 is the last exponent at which the B-branch stays polynomial in `4^k`.
- **The packaged form.** `closure_bound` gives `M ≤ max(1, ((A+B)/c)²)`. It is cruder: it also squares `A`. Round 63 should use the sharp form, which halves `log A`.

### 2. The explicit recurrence for `C(p,d,k)`

Lean proves:

```
CF r 0 = 1,   CF 0 (k+1) = 1,
CF (r+1) (k+1) = max( 2^{2k+7} · CF (r+1) k ,  ⌊√(4^{k+3} · CF r (2k+2))⌋ + 1 ),
C_bound p d k  = (2(p−1)(2^{d+1}−1))^k · CF (d(p−1)) k.
```

It also proves the bounds `CF r k ≤ 2^{2^r (k+3)²}` and `C_bound p d k ≤ (2(p−1)(2^{d+1}−1))^k · 2^{2^{d(p−1)}(k+3)²}`. The numerics give the true asymptotic `log₂ CF(r,k) ~ 2^{r−1} k²`, so `C_bound(p,d,k) ≈ 2^{2^{d(p−1)−1} k²}`. The constant is doubly exponential in `d(p−1)` and singly exponential in `k²`.

The two branches of the recursion explain the shape:

- **The K-branch is quadratic in `k`.** The Chebyshev split threshold `2^{2k+5}` adds `2k + O(1)` to `log C` per group, so `log CF(1,k) = k² + 6k`.
- **The square-root branch gives a net factor of 2 per degree.** Each derivative step doubles the groups (`k → 2k+2`), which multiplies `k²` by 4. The square root from `cM² ≤ A` halves it. Net: `a_{r+1} = 2a_r` in `log CF ≈ a_r k²`.
- **The doubly exponential growth needs both features.** I checked this numerically, outside Lean. With a constant split threshold `2^5` in the same recursion, `log₂ CF(r,k) = rk + O(k)`. At `r = 20`, `L(20,1) = 28` against `524317` for the true recursion. Without group doubling, `log CF` stays `O(k²)` uniformly in `r`.
- **The `4^k` in the threshold comes from the split itself.** Halving all `k` groups at once makes the mean `2^{-k}L` while the deviation stays `√(KM)` (`split_mean`, `split_second_moment`). Chebyshev therefore needs `M ≳ 4^k K`. **This threshold is the single lever.** A splitting scheme with a `2^{O(1)}` or `poly(k)` threshold, for example one group at a time with re-normalization, would make the recursion singly exponential: heuristically `C(p,d,k) = 2^{O(dpk + k log p)}`.

### 3. Does the proof extend to growing degree `d(n)`?

The target is an `n^{o(1)}` loss, which means `log₂ C_bound = o(log n)`.

- **With the proven recursion, Θ(log log n) is the exact frontier.** For `k = O(1)`, `log₂ C_bound ≈ 2^{d(p−1)−1}k² + O(k(d + log p))`. This is `o(log n)` if and only if `d(p−1) ≤ log₂log₂n − ω(1)`. So `d = c·log log n` works for every `c < 1/(p−1)`. At `c = 1/(p−1)` the loss is `n^{Θ(1)}`. Beyond that it is superpolynomial.
- **Across primes, the field route costs a factor `1/(p−1)`.** The factor comes from the Loop 1 interpolation `r = d(p−1)`. A direct Boolean recursion (Loop 2) at degree `d` would replace `d(p−1)` with `d` and reach `d ≤ log₂log₂n − ω(1)` for every `p`. Two conditions apply:
  - **The A-branch must use the sharp closure.** With the A-branch `A = C(d−1, 2k)`, `closure_bound_sharp` gives `log C(d,k) ≈ ½·4·log C(d−1,k)`, the same factor of 2 per degree as the field route.
  - **The packaged `loop2_step` falls short of that.** It uses the crude `closure_bound` and squares `A`, so `log C(d,k) ≈ 8^d k²`. That gives only `d ≤ ⅓·log₂log₂n − ω(1)`.

  Both readings assume that `B` grows no faster than `A^{1/4}`. Loop 2 has not derived its `B` (see Scope).
- **Going beyond log log n needs the split threshold changed.** Under the heuristic in §2, a `poly(k)`-threshold split would allow `d·p·k = o(log n)`, that is `d` up to `o(log n / p)`. That would be exponentially further than the current frontier. It is not formalized. The modified split lemma is exactly the missing ingredient.
- **The sharpness theorem is a hard ceiling, independent of constants.** At degree `b = d+1`, the sum grows like `N·‖1 − e_p 1‖` (`sharpness`, `sharpness_unbounded`). No choice of `C(p,d,k)` survives raising the degree by one.

### 4. Smaller things Lean exposed

- **`E_1 ≡ 0` at `b = 1`** (`Em_zero_of_b_one`). The paired puncture is exact with no error term at degree 0. The `L¹` cost `2^b·2(1 − |U_b|⁻¹)` starts at `d = 1`.
- **The mixture genuinely needs `d ≥ 1`.** At `d = 0`, `U_0 = ∅` and `γ = 0`. The binding inequality is `3|U_d| ≤ |U_b|²`, which has slack for every `d ≥ 1`.
- **Degree drop needs only per-variable liveness over any commutative ring.** Characteristic `p` and the block structure play no role in it. The field-side drop `deg(P(X+h) − P) ≤ d − 1` is likewise ring-generic.
- **Two side conditions appear explicitly.** The field base case at `r = 0` (`LF_const`) requires pairwise-disjoint groups and `h_j ≠ 0`. The split lemma requires `K ≥ 0` explicitly, because the index type `ι` may be empty.
