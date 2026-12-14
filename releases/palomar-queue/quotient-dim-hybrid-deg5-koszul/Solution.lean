module

public import QuotientDimDeg5Koszul

/-!
# Solution Module for `quotient-dim-hybrid-deg5-koszul`

Exports complete, kernel-checked proofs of all 46 headline theorems stated in `Challenge.lean`
under the exact same declaration names and syntactically identical types in namespace
`QuotientDimDeg5Koszul`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QuotientDimDeg5Koszul

open scoped BigOperators Matrix
open Module Submodule

/-! ### Section 1.1 — Exact `deg4GateCount ≤ 1` Zero-Cut Collapse -/

/-- **`[EXACT SINGLE-GATE ZERO-CUT COLLAPSE ENGINE]`:**
For ANY `P : MCProgram N m` satisfying `IsDeg3ClosedOnGoodGates P` with `deg4GateCount P ≤ 1`
(the lone `> deg 3` gate has degree `≤ 6` since prior wires have `deg ≤ 3`), constructs a globally degree-`≤ 3`
program `P' : MCProgram N m` on the full space `⊤` (**`0` cuts!**) agreeing identically with `P`
on all `IsDegLe 3` wires and reproducing every globally `IsDegLe 3` affine wire combination of `P`! -/
theorem single_high_deg_gate_zero_cut_collapse {N m : ℕ} (P : MCProgram N m)
    (hclosed : IsDeg3ClosedOnGoodGates P)
    (hcnt : deg4GateCount P ≤ 1) :
    ∃ P' : MCProgram N m,
      (∀ i : Fin (N + m), IsDegLe 3 (P.wireZ2 i) → P'.wireZ2 i = P.wireZ2 i) ∧
      (∀ i : Fin (N + m), ¬ IsDegLe 3 (P.wireZ2 i) → P'.wireZ2 i = 0) ∧
      IsDegLeProgram 3 P' ∧
      degQuotDim P' 2 ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∀ x : Fin N → ZMod 2,
          c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x =
            c₀ + ∑ j : Fin (N + m), α j * P'.wireZ2 j x) :=
  Proofs.single_high_deg_gate_zero_cut_collapse P hclosed hcnt

/-- **`[FRONT A HEADLINE — EXACT t₄ ≤ 1 ZERO-CUT MM_n THEOREM (WITH d_mix)]`:**
Closes Track 35's `0 vs 5` cut gap at `deg4GateCount ≤ 1` and upgrades to Track 30's `d_mix`:
for EVERY `n : ℕ` and EVERY `MCCircuit` `C` computing `f2MM n` with
`IsDeg3ClosedOnGoodGates C.program` and `deg4GateCount C.program ≤ 1` (the lone `> deg 3`
gate has degree `≤ 6` since prior wires have `deg ≤ 3`), **ZERO extra cuts** are required:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_{\mathrm{mix}}(C)}\rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}. $$ -/
theorem track36_single_deg4_zero_cut_dmix_mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hclosed : IsDeg3ClosedOnGoodGates C.program)
    (hcnt : deg4GateCount C.program ≤ 1) :
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program)) ≤ 3150 * C.mcSize :=
  Proofs.track36_single_deg4_zero_cut_dmix_mm C hcomp hclosed hcnt

/-- Immediate `degQuotDim 2` corollary of `track36_single_deg4_zero_cut_dmix_mm` (`0` cuts vs `5`!). -/
theorem track36_single_deg4_zero_cut_mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ 1) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize :=
  Proofs.track36_single_deg4_zero_cut_mm C hcomp h22 hcnt

/-! ### Section 1.2 — Exterior Factorization Rigidity (`4s + 6`), General Peeling, & Sharpness Witness -/

/-- **`[EXTERIOR FACTORIZATION RIGIDITY AT min_rank ≥ 4s + 6]`:**
If `ω₁, …, ω_s ∈ Λ²(E)` satisfy `rank(∑ c_i ω_i) ≥ 4s + 6` for every nonzero `c : Fin s → 𝔽₂`,
and `α, β ∈ Λ²(E)` satisfy `α ∧ β = ∑_{i < j} γ_{ij} (ω_i ∧ ω_j)` in `Λ⁴(E)` with `α ∧ β ≠ 0`,
then BOTH `α` AND `β` lie in `span{ω₁, …, ω_s}`! -/
theorem wedge22_mem_span_implies_factors_mem_span
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      4 * s + 6 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (α β : Alt2FormOn E)
    (γ : Fin s → Fin s → ZMod 2)
    (hmem : ∀ v₁ v₂ v₃ v₄ : E,
      wedge22EvalBilin α.bilin β.bilin v₁ v₂ v₃ v₄ =
        ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => i < j),
          γ i j * wedge22EvalBilin (ω i).bilin (ω j).bilin v₁ v₂ v₃ v₄)
    (hne : ∃ v₁ v₂ v₃ v₄ : E, wedge22EvalBilin α.bilin β.bilin v₁ v₂ v₃ v₄ ≠ 0) :
    (∃ a : Fin s → ZMod 2, α.bilin = ∑ i : Fin s, a i • (ω i).bilin) ∧
    (∃ b : Fin s → ZMod 2, β.bilin = ∑ i : Fin s, b i • (ω i).bilin) :=
  Proofs.wedge22_mem_span_implies_factors_mem_span ω hrk α β γ hmem hne

/-- General iterative low-rank alternating-span peeling with additive bonus `bonus`:
peels `B : Fin L → Alt2FormOn E` on `V` (span dim `s`) down to `V' ≤ V` of codimension
`≤ mult * (s * (s + 1) / 2) + bonus * s` where every nonzero restricted span element has
symplectic rank `≥ 2 * (mult * s' + bonus) + 2`. -/
theorem peel_alt2_span_to_min_rank_add
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {L : ℕ} (B : Fin L → Alt2FormOn E) (mult bonus : ℕ) :
    ∀ (s : ℕ) (V : Submodule (ZMod 2) E),
      finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V).bilin)) = s →
      ∃ V' : Submodule (ZMod 2) E, V' ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) V' ≤ mult * (s * (s + 1) / 2) + bonus * s ∧
        ∀ Ω ∈ Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V').bilin),
          Ω ≠ 0 →
          2 * (mult * finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V').bilin)) + bonus) + 2 ≤
            finrank (ZMod 2) (LinearMap.range Ω) :=
  Proofs.peel_alt2_span_to_min_rank_add B mult bonus

/-- Exact cubic algebraic bridge for a sum of `Aff · Quad` products:
`IsDegLe 2 (∑ i, ℓ_i * q_i)` iff `∑ i, ℓ_i ∧ B_{q_i} = 0` in `Λ³(E)`. -/
theorem sum_lin_mul_quad_isDegLe2_iff_wedge12 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {s : ℕ} {ℓ : Fin s → (E →ₗ[ZMod 2] ZMod 2)} {q : Fin s → E → ZMod 2}
    (hq : ∀ i, IsDegLe 2 (q i))
    (Bq : Fin s → E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (hBq : ∀ i x y, Bq i x y = polarForm (q i) x y) :
    IsDegLe 2 (fun x => ∑ i : Fin s, ℓ i x * q i x) ↔
      ∀ v₁ v₂ v₃ : E, ∑ i : Fin s, wedge12Eval (ℓ i) (Bq i) v₁ v₂ v₃ = 0 :=
  Proofs.sum_lin_mul_quad_isDegLe2_iff_wedge12 hq Bq hBq

/-- **`[SHARPNESS COUNTEREXAMPLE FOR FACTORIZATION RIGIDITY AT s = 2, N = 6, min_rank = 6]`:**
On `𝔽₂^6`, explicit `ω₁, ω₂ : Alt2Form 6` satisfy `min_rank(ω₁, ω₂) = 6`, yet explicit
`α, β : Alt2Form 6` satisfy `α ∧ β = ω₁ ∧ ω₂ ≠ 0` in `Λ⁴(𝔽₂^6)` while `α ∉ span{ω₁, ω₂}`! -/
theorem factorization_rigidity_s2_rank6_counterexample :
    ∃ (ω₁ ω₂ α β : Alt2Form 6),
      (∀ c : Fin 2 → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (c 0 • ω₁.mat + c 1 • ω₂.mat))) = 6) ∧
      (∀ a b c d : Fin 6, wedge22Eval α β a b c d = wedge22Eval ω₁ ω₂ a b c d) ∧
      (∃ a b c d : Fin 6, wedge22Eval ω₁ ω₂ a b c d ≠ 0) ∧
      (∀ c : Fin 2 → ZMod 2, α.mat ≠ c 0 • ω₁.mat + c 1 • ω₂.mat) :=
  Proofs.factorization_rigidity_s2_rank6_counterexample

/-! ### Section 1.3 — Quotient-Dimension `degQuotDim 3 ≤ t₄` Collapse Engine & `MM_n` Bounds -/

/-- **`[CORE QUOTIENT-DIMENSION DEGREE-4 COLLAPSE ENGINE — QUOTIENT-DIM VARIANT OF B2.4]`:**
For ANY `P : MCProgram N m`, ANY starting subspace `V₀ ≤ 𝔽₂^N` satisfying
`IsDeg3OrUnstructured22ProgramOn P V₀` and `degQuotDimOn P 3 V₀ ≤ t₄` (**arbitrarily many `(2, 2)`
degree-4 gates!**), constructs `W₂ ≤ V₀`, a pure degree-3 program `P' : MCProgram N m` on `W₂`,
and `d_diff ≤ degQuotDimOn P 2 V₀` (`IsQuadShiftedQuarticQuotientOn P V₀ → d_diff = 0`) with:
- `finrank V₀ - finrank W₂ ≤ 4 * t₄² + 8 * t₄ + 2 * d_diff`,
- `degQuotDimOn P' 2 W₂ ≤ degQuotDimOn P 2 V₀ - d_diff`,
- every wire of `P'` is `IsDegLe 3` on `W₂`, and
- every `IsDegLe 3` affine wire combination of `P` on `V₀` equals an affine wire combination of `P'` on `W₂`! -/
theorem quotient_dim_deg4_collapse_to_deg3_subspace {N m t₄ : ℕ} (P : MCProgram N m)
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (h22 : IsDeg3OrUnstructured22ProgramOn P V₀)
    (hdim3 : degQuotDimOn P 3 V₀ ≤ t₄) :
    ∃ (W₂ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m) (d_diff : ℕ),
      W₂ ≤ V₀ ∧
      d_diff ≤ degQuotDimOn P 2 V₀ ∧
      (IsQuadShiftedQuarticQuotientOn P V₀ → d_diff = 0) ∧
      finrank (ZMod 2) V₀ - finrank (ZMod 2) W₂ ≤ 4 * t₄ ^ 2 + 8 * t₄ + 2 * d_diff ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1)) ∧
      degQuotDimOn P' 2 W₂ ≤ degQuotDimOn P 2 V₀ - d_diff ∧
      (∀ i : Fin (N + m),
        (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0)) ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : V₀ => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) :=
  Proofs.quotient_dim_deg4_collapse_to_deg3_subspace P V₀ h22 hdim3

/-- **`[FRONT A HEADLINE — QUOTIENT-DIMENSION degQuotDim 3 ≤ t₄ UNSTRUCTURED DEG-4 MM_n]`:**
Proves a weaker quotient-dimension variant of Blueprint B2.4 under `IsDeg3OrUnstructured22Program`
(with `2 d₂ + 4 t₄² + 8 t₄` rather than `d₂ + 4 t₄² + 2 t₄`, allowing arbitrarily many `(2, 2)` gates):
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{2 \cdot d_2(C) + 4 t_4^2 + 8 t_4}\rfloor}\right)
  \;\le\; 3150 \cdot C.\mathrm{mcSize}. $$ -/
theorem track36_quotient_dim_deg4_mm {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄) :
    f2MMTensorRank (n - Nat.sqrt (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤
      3150 * C.mcSize :=
  Proofs.track36_quotient_dim_deg4_mm C hcomp h22 hdim3

/-- **`[FRONT A HEADLINE — SHARP 1 * d₂ QUOTIENT-DIMENSION BOUND FOR DUPLICATED / QUAD-SHIFTED QUARTICS]`:**
When non-basis `(2, 2)` gates differ from earlier basis quartics by `IsDegLe 2`, `d_diff = 0`:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C) + 4 t_4^2 + 8 t_4}\rfloor}\right)
  \;\le\; 3150 \cdot C.\mathrm{mcSize}. $$ -/
theorem track36_quotient_dim_deg4_quad_shifted_mm {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄)
    (hqs : IsQuadShiftedQuarticQuotientOn C.program ⊤) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤
      3150 * C.mcSize :=
  Proofs.track36_quotient_dim_deg4_quad_shifted_mm C hcomp h22 hdim3 hqs

/-- Linear-scale extraction corollary for the quotient-dimension `degQuotDim 3 ≤ t₄` theorem. -/
theorem track36_quotient_dim_deg4_linear_scale {n t₄ num den : ℕ}
    (hnum : num < den)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄)
    (hbudget : den * (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄) ≤ num * (n * n)) :
    ((den - num) * n) / (2 * den) ≤
      n - Nat.sqrt (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄) ∧
    f2MMTensorRank (n - Nat.sqrt (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤
      3150 * C.mcSize :=
  Proofs.track36_quotient_dim_deg4_linear_scale hnum C hcomp h22 hdim3 hbudget

/-! ### Section 1.4 — Rim Wall 36A: Exact Weight & Individual Hyperplane Resistance -/

/-- Exact Hamming weight of `cubicDiffWall r`: `2 * wtZ2 (cubicDiffWall r) = 3 * 2^{4r} - 2^{3r+1} - 2^{2r}`. -/
theorem cubicDiffWall_wt_exact (r : ℕ) :
    2 * wtZ2 (cubicDiffWall r) + 2 ^ (3 * r + 1) + 2 ^ (2 * r) = 3 * 2 ^ (4 * r) :=
  Proofs.cubicDiffWall_wt_exact r

/-- **`[RIM WALL 36A — SHARP 2-CUT & QUARTER-WEIGHT OBSTRUCTION FOR QUOTIENT-DIMENSION CUBIC DIFFERENCES]`:**
For EVERY `r ≥ 2` (sharp!), `cubicDiffWall r = q₁ ℓ₂ + q₂ ℓ₁` on `4r + 2` variables has strictly
above-quarter Hamming weight (`2^{4r} < wtZ2 (cubicDiffWall r)`) AND resists EVERY single
hyperplane `ker L` (`codim ≤ 1`) from dropping to `IsDegLe 2`! -/
theorem wall36A_quotient_dim_2cut_cubic_diff (r : ℕ) (hr : 2 ≤ r) :
    2 ^ (4 * r) < wtZ2 (cubicDiffWall r) ∧
    ∀ L : (Fin (4 * r + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      ¬ IsDegLe 2 (fun z : LinearMap.ker L => cubicDiffWall r z.1) :=
  Proofs.wall36A_quotient_dim_2cut_cubic_diff r hr

/-! ### Section 2.1 — Matrix Squaring `f2MatSq n` (`5/4 n²` & `7/6 n²`) with Degree-4 Gates -/

/-- **Output-Only Anticommutator Bridge for `f2MatSq n`:**
Given ANY subspace `W ≤ 𝔽₂^{n²}` of codimension `≤ h`, ANY `R`-term separable span `(G, H)`
capturing `polarForm` of every `f2MatSq n` output coordinate on `W`, and ANY anticommutator `MM_c`
extraction on `U ≤ Mat_n(𝔽₂)` of codimension `≤ h`, yields `f2MMTensorRank c ≤ R`. -/
theorem separable_polarForm_matsq_outputs_tensor_rank_le {n h c R : ℕ}
    (W : Submodule (ZMod 2) (Fin (n * n) → ZMod 2))
    (hcodimW : n * n - finrank (ZMod 2) W ≤ h)
    (G H : Fin R → W → ZMod 2)
    (hout_span : ∀ i j : Fin n, ∃ coeff : Fin R → ZMod 2,
      ∀ x y : W, polarForm (fun z : W =>
        boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx i j))) x y =
        ∑ r : Fin R, coeff r * (G r x * H r y))
    (hextract : ∀ U : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)),
      n * n - finrank (ZMod 2) U ≤ h →
      ∃ (Φ₁ Φ₂ : Matrix (Fin c) (Fin c) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
        (P : Matrix (Fin c) (Fin n) (ZMod 2))
        (Q : Matrix (Fin n) (Fin c) (ZMod 2)),
        (∀ X, Φ₁ X ∈ U) ∧ (∀ Y, Φ₂ Y ∈ U) ∧
        (∀ X Y, P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y)) :
    f2MMTensorRank c ≤ R :=
  Proofs.separable_polarForm_matsq_outputs_tensor_rank_le W hcodimW G H hout_span hextract

/-- **`[FRONT B HEADLINE 1 — UNSTRUCTURED DEG-4 MATRIX SQUARING AT SHARP 5/4 n²]`:**
For EVERY `n, t₄ : ℕ` and EVERY circuit `C` computing `f2MatSq n` with `≤ t₄` arbitrary-rank
`(2, 2)` degree-4 gates:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n/2 \rfloor - \lfloor\sqrt{d_2(C) + 2 t_4^2 + 3 t_4}\rfloor}\right)
  \;\le\; 3150 \cdot C.\mathrm{mcSize}. $$ -/
theorem track36_unstructured_deg4_matsq_quarter_nsq {n t₄ : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄)) ≤
      3150 * C.mcSize :=
  Proofs.track36_unstructured_deg4_matsq_quarter_nsq C hcomp h22 hcnt

/-- **`[FRONT B COMPANION — UNSTRUCTURED DEG-4 MATRIX SQUARING AT DIRECT 7/6 n²]`:** -/
theorem track36_unstructured_deg4_matsq_direct_7_6 {n t₄ : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄) :
    f2MMTensorRank (n / 2 - Nat.sqrt (3 * (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄) / 2)) ≤
      3150 * C.mcSize :=
  Proofs.track36_unstructured_deg4_matsq_direct_7_6 C hcomp h22 hcnt

/-- **`[FRONT B HEADLINE 2 — QUOTIENT-DIMENSION degQuotDim 3 ≤ t₄ MATRIX SQUARING AT 5/4 n²]`:**
Arbitrarily many `(2, 2)` degree-4 gates spanning `degQuotDim C.program 3 ≤ t₄` dimensions mod `RM(3)`! -/
theorem track36_quotient_dim_deg4_matsq_quarter_nsq {n t₄ : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄) :
    f2MMTensorRank (n / 2 - Nat.sqrt (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤
      3150 * C.mcSize :=
  Proofs.track36_quotient_dim_deg4_matsq_quarter_nsq C hcomp h22 hdim3

/-- **`[FRONT B HEADLINE 3 — EXACT deg4GateCount ≤ 1 ZERO-CUT MATRIX SQUARING AT 5/4 n²]`:**
Under `IsDeg3OrUnstructured22Program`, a single lone deg-4 gate (unrestricted rank) incurs **ZERO** extra cuts! -/
theorem track36_single_deg4_matsq_zero_cut {n : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ 1) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize :=
  Proofs.track36_single_deg4_matsq_zero_cut C hcomp h22 hcnt

/-! ### Section 2.2 — Relativized Gate-Count Collapse & `d_mix` Upgrades -/

/-- **Subspace-Relativized Gate-Count Collapse Engine (`2 t₄² + 3 t₄` cuts + wire-identity/zero):**
Given ANY subspace `V₀ ≤ 𝔽₂^N` with `IsDeg3OrUnstructured22ProgramOn P V₀` and
`deg4GateCountOn P V₀ ≤ t₄`, produces `W₁ ≤ V₀` and `P' : MCProgram N m` with:
- `finrank V₀ - finrank W₁ ≤ 2 * t₄² + 3 * t₄`,
- every wire of `P'` is `IsDegLe 3` on `W₁` and equals either `P.wireZ2 i` or `0` on `W₁`,
- `degQuotDimOn P' 2 W₁ ≤ degQuotDimOn P 2 V₀`, and
- every `IsDegLe 3` affine wire combination of `P` on `V₀` equals an affine combination of `P'` on `W₁`. -/
theorem unstructured_deg4_collapse_to_deg3_subspace_on {N m t₄ : ℕ} (P : MCProgram N m)
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (h22 : IsDeg3OrUnstructured22ProgramOn P V₀)
    (hcnt : deg4GateCountOn P V₀ ≤ t₄) :
    ∃ (W₁ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m),
      W₁ ≤ V₀ ∧
      finrank (ZMod 2) V₀ - finrank (ZMod 2) W₁ ≤ 2 * t₄ ^ 2 + 3 * t₄ ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₁ => P'.wireZ2 i x.1)) ∧
      degQuotDimOn P' 2 W₁ ≤ degQuotDimOn P 2 V₀ ∧
      (∀ i : Fin (N + m),
        (∀ x : W₁, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₁, P'.wireZ2 i x.1 = 0)) ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : V₀ => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₁, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) :=
  Proofs.unstructured_deg4_collapse_to_deg3_subspace_on P V₀ h22 hcnt

/-- **`[FRONT B HEADLINE 4 — TRACK 30 d_mix UPGRADE FOR UNSTRUCTURED (2, 2) DEGREE-4 MM_n]`:**
Strictly sharpens Track 35's `track35_unstructured_deg4_mm_peeling_tight` from `cubicSpanDim`
down to Track 30's two-sided `d_mix = min(d_B, d_A)`:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_{\mathrm{mix}}(C) + 2 t_4^2 + 3 t_4}\rfloor}\right)
  \;\le\; 3150 \cdot C.\mathrm{mcSize}. $$ -/
theorem track36_unstructured_deg4_dmix_mm {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄) :
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program + 2 * t₄ ^ 2 + 3 * t₄)) ≤ 3150 * C.mcSize :=
  Proofs.track36_unstructured_deg4_dmix_mm C hcomp h22 hcnt

/-- **`[FRONT B HEADLINE 5 — TRACK 30 d_mix UPGRADE FOR QUOTIENT-DIMENSION QUAD-SHIFTED DEG-4 MM_n]`:**
For arbitrarily many `(2, 2)` degree-4 gates spanning `degQuotDim 3 ≤ t₄` with quadratic shifts:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_{\mathrm{mix}}(C) + 4 t_4^2 + 8 t_4}\rfloor}\right)
  \;\le\; 3150 \cdot C.\mathrm{mcSize}. $$ -/
theorem track36_quotient_dim_deg4_quad_shifted_dmix_mm {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄)
    (hqs : IsQuadShiftedQuarticQuotientOn C.program ⊤) :
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program + 4 * t₄ ^ 2 + 8 * t₄)) ≤ 3150 * C.mcSize :=
  Proofs.track36_quotient_dim_deg4_quad_shifted_dmix_mm C hcomp h22 hdim3 hqs

/-! ### Section 2.3 — `Pure_B`/`Pure_A` + Unbounded-Degree `(1, 3)+` Affine-Stepped Unification -/

/-- **Zero-Cut Cross-Polar Rank `≤ 2` for Linear-Multiple Gates in `Deg_≤2 + Pure_B`:** -/
theorem lin_mul_in_deg2PureB_cross_polar_rank_le_two {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (W_A W_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hWA : ∀ A ∈ W_A, packMatPair n (A, 0) ∈ V) (hWB : ∀ B ∈ W_B, packMatPair n (Λ B, B) ∈ V)
    {f : V → ZMod 2} (L : V →ₗ[ZMod 2] ZMod 2) (v : V → ZMod 2)
    (hf_eq : ∀ z : V, f z = L z * v z) (hf_mem : f ∈ deg2PureBSubmodule V) :
    ∃ (G : Fin 2 → W_A → ZMod 2) (H : Fin 2 → W_B → ZMod 2),
      ∀ (A : W_A) (B : W_B), polarForm f ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩ ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
        ∑ r : Fin 2, G r A * H r B :=
  Proofs.lin_mul_in_deg2PureB_cross_polar_rank_le_two V W_A W_B Λ hWA hWB L v hf_eq hf_mem

/-- Symmetric `A`-anchored version of `lin_mul_in_deg2PureB_cross_polar_rank_le_two`. -/
theorem lin_mul_in_deg2PureA_cross_polar_rank_le_two {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (W_A W_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hWA : ∀ A ∈ W_A, packMatPair n (A, Λ' A) ∈ V) (hWB : ∀ B ∈ W_B, packMatPair n (0, B) ∈ V)
    {f : V → ZMod 2} (L : V →ₗ[ZMod 2] ZMod 2) (v : V → ZMod 2)
    (hf_eq : ∀ z : V, f z = L z * v z) (hf_mem : f ∈ deg2PureASubmodule V) :
    ∃ (G : Fin 2 → W_A → ZMod 2) (H : Fin 2 → W_B → ZMod 2),
      ∀ (A : W_A) (B : W_B), polarForm f ⟨packMatPair n (A.1, Λ' A.1), hWA A.1 A.2⟩ ⟨packMatPair n (0, B.1), hWB B.1 B.2⟩ =
        ∑ r : Fin 2, G r A * H r B :=
  Proofs.lin_mul_in_deg2PureA_cross_polar_rank_le_two V W_A W_B Λ' hWA hWB L v hf_eq hf_mem

/-- **`[COSET DICKSON + AFFINE-STEPPED ONE-CUT PEELING — B-ANCHORED (ZERO EXTRA CUTS)]`:** -/
theorem deg3_pureB_affine_stepped_peeling {n m : ℕ} (P : MCProgram (n * n + n * n) m) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)),
      mixedCubicSpanDimOnB P V = k →
      IsDeg3OrPureBOrAffineSteppedOn P V →
      ∃ (W : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)), W ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) W ≤ k ∧
        ∀ (W_A W_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
          (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)),
          finrank (ZMod 2) W_A + finrank (ZMod 2) W_B = finrank (ZMod 2) W →
          (hWA : ∀ A ∈ W_A, packMatPair n (A, 0) ∈ W) →
          (hWB : ∀ B ∈ W_B, packMatPair n (Λ B, B) ∈ W) →
          ∃ (G : Fin (3150 * m) → W_A → ZMod 2) (H : Fin (3150 * m) → W_B → ZMod 2),
            ∀ w : Fin (n * n + n * n + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ (A : W_A) (B : W_B),
                polarForm (fun z : W => P.wireZ2 w z.1)
                  ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                  ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) :=
  Proofs.deg3_pureB_affine_stepped_peeling P

/-- **`[COSET DICKSON + AFFINE-STEPPED ONE-CUT PEELING — A-ANCHORED (ZERO EXTRA CUTS)]`:** -/
theorem deg3_pureA_affine_stepped_peeling {n m : ℕ} (P : MCProgram (n * n + n * n) m) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)),
      mixedCubicSpanDimOnA P V = k →
      IsDeg3OrPureAOrAffineSteppedOn P V →
      ∃ (W : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)), W ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) W ≤ k ∧
        ∀ (W_A W_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
          (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)),
          finrank (ZMod 2) W_A + finrank (ZMod 2) W_B = finrank (ZMod 2) W →
          (hWA : ∀ A ∈ W_A, packMatPair n (A, Λ' A) ∈ W) →
          (hWB : ∀ B ∈ W_B, packMatPair n (0, B) ∈ W) →
          ∃ (G : Fin (3150 * m) → W_A → ZMod 2) (H : Fin (3150 * m) → W_B → ZMod 2),
            ∀ w : Fin (n * n + n * n + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ (A : W_A) (B : W_B),
                polarForm (fun z : W => P.wireZ2 w z.1)
                  ⟨packMatPair n (A.1, Λ' A.1), hWA A.1 A.2⟩
                  ⟨packMatPair n (0, B.1), hWB B.1 B.2⟩ =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) :=
  Proofs.deg3_pureA_affine_stepped_peeling P

/-- **`[FRONT B HEADLINE 6 — PURE-B PREPROCESSING + UNBOUNDED-DEGREE (1, 3)+ AFFINE-STEPPED MM_n]`:** -/
theorem track36_pureB_prep_and_affine_stepped_mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hprep : IsDeg3OrPureBOrAffineStepped C.program) :
    f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimB C.program)) ≤ 3150 * C.mcSize :=
  Proofs.track36_pureB_prep_and_affine_stepped_mm C hcomp hprep

/-- Symmetric `A`-side unified `Pure_A + (1, 3)+` affine-stepped headline theorem. -/
theorem track36_pureA_prep_and_affine_stepped_mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hprep : IsDeg3OrPureAOrAffineStepped C.program) :
    f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimA C.program)) ≤ 3150 * C.mcSize :=
  Proofs.track36_pureA_prep_and_affine_stepped_mm C hcomp hprep

/-- **`[FRONT B HEADLINE 7 — TWO-SIDED d_mix BOUND FOR AFFINE-STEPPED + DEG-3-CLOSED CIRCUITS]`:**
Upgrades the affine-stepped `MM_n` bound from `d₂` to `d_mix = min(d_B, d_A)` under the strictly
stronger hypothesis `IsDeg3ClosedOnGoodGates C.program` (plus `IsAffineSteppedAbove 3`) with constant `3150`! -/
theorem track36_deg3_or_affine_stepped_dmix_mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hclosed : IsDeg3ClosedOnGoodGates C.program)
    (haff : IsAffineSteppedAbove 3 C.program) :
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program)) ≤ 3150 * C.mcSize :=
  Proofs.track36_deg3_or_affine_stepped_dmix_mm C hcomp hclosed haff

/-! ### Section 2.4 — Full Hybrid `(2, 2) + (1, 3)+` Pre-Collapse & Unified `MM_n`/`f2MatSq` Bounds -/

/-- **`[AFFINE-STEPPED ABSORPTION INTO (2, 2) PROGRAM — ZERO EXTRA CUTS]`:**
For ANY hybrid `(2, 2)` + unbounded-degree `(1, 3)+` affine-stepped program `P : MCProgram N m`,
peels `⊤ → V_aff` (`h_aff = N - finrank V_aff` cuts, all paid out of `degQuotDim P 2`!) and
constructs an invertible lower-triangular replacement `P_mid : MCProgram N m` on `V_aff` with:
- `N - finrank V_aff + degQuotDimOn P_mid 2 V_aff ≤ degQuotDim P 2`,
- `degQuotDimOn P_mid 3 V_aff ≤ degQuotDim P 3`,
- `deg4GateCountOn P_mid V_aff ≤ deg22GateCount P`,
- `IsDeg3OrUnstructured22ProgramOn P_mid V_aff`, and
- every affine wire combination of `P` equals an affine wire combination of `P_mid` on `V_aff`! -/
theorem peel_affine_stepped_to_22_program {N m : ℕ} (P : MCProgram N m)
    (hhyb : IsHybrid22AndAffineSteppedProgram P) :
    ∃ (V_aff : Submodule (ZMod 2) (Fin N → ZMod 2)) (P_mid : MCProgram N m),
      N - finrank (ZMod 2) V_aff + degQuotDimOn P_mid 2 V_aff ≤ degQuotDim P 2 ∧
      degQuotDimOn P_mid 3 V_aff ≤ degQuotDim P 3 ∧
      deg4GateCountOn P_mid V_aff ≤ deg22GateCount P ∧
      IsDeg3OrUnstructured22ProgramOn P_mid V_aff ∧
      ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : V_aff, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P_mid.wireZ2 j x.1 :=
  Proofs.peel_affine_stepped_to_22_program P hhyb

/-- **`[FRONT B HEADLINE 8 — FULL HYBRID (2, 2) ARBITRARY-RANK + UNBOUNDED-DEGREE (1, 3)+ MM_n]`:**
Unifies unbounded-degree `(1, 3)+` affine-stepped gates AND `≤ t₄` arbitrary-rank `(2, 2)` deg-4 gates
under `IsHybrid22AndAffineSteppedProgram` (subject to its per-gate semantic restrictions) with **ZERO extra cuts** for
the affine-stepped gates:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C) + 2 t_4^2 + 3 t_4}\rfloor}\right)
  \;\le\; 3150 \cdot C.\mathrm{mcSize}. $$ -/
theorem track36_hybrid_22_and_affine_stepped_mm {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hhyb : IsHybrid22AndAffineSteppedProgram C.program)
    (hcnt : deg22GateCount C.program ≤ t₄) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄)) ≤ 3150 * C.mcSize :=
  Proofs.track36_hybrid_22_and_affine_stepped_mm C hcomp hhyb hcnt

/-- **`[FRONT B HEADLINE 9 — HYBRID (2, 2) + (1, 3)+ QUOTIENT-DIMENSION degQuotDim 3 ≤ t₄ MM_n]`:** -/
theorem track36_hybrid_22_and_affine_stepped_quotient_dim_mm {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hhyb : IsHybrid22AndAffineSteppedProgram C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄) :
    f2MMTensorRank (n - Nat.sqrt (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤ 3150 * C.mcSize :=
  Proofs.track36_hybrid_22_and_affine_stepped_quotient_dim_mm C hcomp hhyb hdim3

/-- **`[FRONT B HEADLINE 10 — FULL HYBRID (2, 2) + (1, 3)+ MATRIX SQUARING AT SHARP 5/4 n²]`:** -/
theorem track36_hybrid_22_and_affine_stepped_matsq_quarter_nsq {n t₄ : ℕ}
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (hhyb : IsHybrid22AndAffineSteppedProgram C.program)
    (hcnt : deg22GateCount C.program ≤ t₄) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄)) ≤ 3150 * C.mcSize :=
  Proofs.track36_hybrid_22_and_affine_stepped_matsq_quarter_nsq C hcomp hhyb hcnt

/-- **`[FRONT B COMPANION — HYBRID (2, 2) + (1, 3)+ QUOTIENT-DIMENSION MATRIX SQUARING AT 5/4 n²]`:** -/
theorem track36_hybrid_22_and_affine_stepped_quotient_dim_matsq {n t₄ : ℕ}
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (hhyb : IsHybrid22AndAffineSteppedProgram C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄) :
    f2MMTensorRank (n / 2 - Nat.sqrt (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤ 3150 * C.mcSize :=
  Proofs.track36_hybrid_22_and_affine_stepped_quotient_dim_matsq C hcomp hhyb hdim3

/-! ### Section 3.1 — Exact `(2, 3)` Degree-5 Boolean Derivative Bridge (`RM(4)` ↔ `Λ⁵`) -/

/-- Every Koszul-trivial tuple `τ_i = ∑_j α_{ij} ∧ ω_j` (`α_{ij} = α_{ji}`) is automatically a 5-form syzygy. -/
theorem isFiveFormSyzygyOn_of_koszul {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    {ω : Fin s → Alt2FormOn E} {τ : Fin s → Alt3FormOn E}
    (hk : IsFiveFormKoszulOn ω τ) : IsFiveFormSyzygyOn ω τ :=
  Proofs.isFiveFormSyzygyOn_of_koszul hk

/-- **`[EXACT (2, 3) DEGREE-5 ALGEBRAIC BRIDGE]`:**
For ANY quadratic `q` (polar form `B`) and cubic `c` (3rd-derivative `T`), the 5th discrete Boolean
derivative of `q · c` equals the exterior 5-form wedge product `wedge23EvalBilin B T` identically! -/
theorem f2Deriv_five_quad_mul_cubic {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {q c : E → ZMod 2} (hq : IsDegLe 2 q) (hc : IsDegLe 3 c)
    {B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2} (hB : ∀ x y, B x y = polarForm q x y)
    {T : Alt3FormOn E} (hT : ∀ a b d x, f2Deriv a (f2Deriv b (f2Deriv d c)) x = T.trilin a b d)
    (v₁ v₂ v₃ v₄ v₅ x : E) :
    f2DerivIter ![v₁, v₂, v₃, v₄, v₅] (fun z => q z * c z) x =
      wedge23EvalBilin B T.trilin v₁ v₂ v₃ v₄ v₅ :=
  Proofs.f2Deriv_five_quad_mul_cubic hq hc hB hT v₁ v₂ v₃ v₄ v₅ x

/-- **`[EXACT (2, 3) DEGREE-5 SUM EQUIVALENCE]`:**
A sum of `(2, 3)` degree-5 gates `∑_{i=1}^s q_i · c_i` drops to degree `≤ 4` (`IsDegLe 4`)
if and only if their top-degree exterior forms satisfy the 5-form syzygy `∑_i ω_i ∧ τ_i = 0` in `Λ⁵(E)`! -/
theorem sum_quad_mul_cubic_isDegLe4_iff_syzygy {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    {q c : Fin s → E → ZMod 2} (hq : ∀ i, IsDegLe 2 (q i)) (hc : ∀ i, IsDegLe 3 (c i))
    {ω : Fin s → Alt2FormOn E} {τ : Fin s → Alt3FormOn E}
    (hω : ∀ i x y, (ω i).bilin x y = polarForm (q i) x y)
    (hτ : ∀ i a b d x, f2Deriv a (f2Deriv b (f2Deriv d (c i))) x = (τ i).trilin a b d) :
    IsDegLe 4 (fun x => ∑ i : Fin s, q i x * c i x) ↔ IsFiveFormSyzygyOn ω τ :=
  Proofs.sum_quad_mul_cubic_isDegLe4_iff_syzygy hq hc hω hτ

/-! ### Section 3.2 — General-`s` Degree-5 Exterior Koszul Rigidity (`6s + 2`) & Exact Dimension -/

/-- **`[LOCAL-TO-ZERO 3-FORM LEMMA AT min_rank ≥ 3s + 1]`:**
If `min_rank(ω) ≥ 3s + 1` and an alternating 3-form `T ∈ Λ³(E)` vanishes locally on every
orthogonal complement `H_v = ⋂_i ker(ω_i(v, ·))` (`T(v, y, z) = 0` for all `y, z ∈ H_v`), then `T = 0`! -/
theorem local_vanish_3form_eq_zero
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      3 * s + 1 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (T : Alt3FormOn E)
    (hloc : ∀ (v : E) (y z : E),
      y ∈ (⨅ i : Fin s, LinearMap.ker ((ω i).bilin v)) →
      z ∈ (⨅ i : Fin s, LinearMap.ker ((ω i).bilin v)) → T.trilin v y z = 0) :
    T.trilin = 0 :=
  Proofs.local_vanish_3form_eq_zero ω hrk T hloc

/-- **`[FRONT C FLAGSHIP — SHARP DEGREE-5 EXTERIOR KOSZUL RIGIDITY AT min_rank ≥ 6s + 2]`:**
For EVERY `s : ℕ`, EVERY finite-dimensional `𝔽₂`-vector space `E`, and EVERY tuple
`ω₁, …, ω_s ∈ Λ²(E)` whose every nonzero `𝔽₂`-linear combination has symplectic rank `≥ 6s + 2`,
EVERY degree-5 syzygy `∑_{i=1}^s ω_i ∧ τ_i = 0` in `Λ⁵(E)` (`τ_i ∈ Λ³(E)`) is Koszul-trivial:
there exists a symmetric matrix of 1-forms `A_{ij} = A_{ji} ∈ E*` with `τ_i = ∑_j A_{ij} ∧ ω_j`! -/
theorem exterior_5form_koszul_rigidity_on
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E) (τ : Fin s → Alt3FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      6 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (hsyz : IsFiveFormSyzygyOn ω τ) :
    IsFiveFormKoszulOn ω τ :=
  Proofs.exterior_5form_koszul_rigidity_on ω τ hrk hsyz

/-- **`[FRONT C — SHARP s = 1 HARD LEFSCHETZ / DEGREE-5 RIGIDITY AT RANK ≥ 8]`:** -/
theorem exterior_5form_koszul_rigidity_s1
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (ω : Alt2FormOn E) (τ : Alt3FormOn E)
    (hrk : 8 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin))
    (hsyz : ∀ v₁ v₂ v₃ v₄ v₅ : E, wedge23EvalBilin ω.bilin τ.trilin v₁ v₂ v₃ v₄ v₅ = 0) :
    ∃ α : E →ₗ[ZMod 2] ZMod 2, τ.trilin = (wedge12ToAlt3 α ω).trilin :=
  Proofs.exterior_5form_koszul_rigidity_s1 ω τ hrk hsyz

/-- **`[FRONT C — SHARP s = 2 DEGREE-5 KOSZUL RIGIDITY AT min_rank ≥ 14]`:** -/
theorem exterior_5form_koszul_rigidity_s2
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (ω₁ ω₂ : Alt2FormOn E) (τ₁ τ₂ : Alt3FormOn E)
    (hrk1 : 14 ≤ finrank (ZMod 2) (LinearMap.range ω₁.bilin))
    (hrk2 : 14 ≤ finrank (ZMod 2) (LinearMap.range ω₂.bilin))
    (hrk12 : 14 ≤ finrank (ZMod 2) (LinearMap.range (ω₁.bilin + ω₂.bilin)))
    (hsyz : IsFiveFormSyzygyOn ![ω₁, ω₂] ![τ₁, τ₂]) :
    IsFiveFormKoszulOn ![ω₁, ω₂] ![τ₁, τ₂] :=
  Proofs.exterior_5form_koszul_rigidity_s2 ω₁ ω₂ τ₁ τ₂ hrk1 hrk2 hrk12 hsyz

/-- **`[FRONT C — EXACT SYZYGY SPACE DIMENSION FORMULA AT min_rank ≥ 6s + 2]`:**
Whenever `min_rank(ω) ≥ 6s + 2`, the entire 5-form syzygy space has exact `𝔽₂`-dimension
`dim(E) · s(s + 1)/2` (bijectively parameterized by symmetric `s × s` matrices of 1-forms `A_{ij} ∈ E*`). -/
theorem finrank_fiveFormSyzygySubmodule_eq
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      6 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) :
    finrank (ZMod 2) (fiveFormSyzygySubmodule ω) = finrank (ZMod 2) E * (s * (s + 1) / 2) :=
  Proofs.finrank_fiveFormSyzygySubmodule_eq ω hrk

/-! ### Section 3.3 — Universal Galois Obstruction Family `𝔽_{2^s}^6` (`6s`) & Exact Dichotomy -/

/-- **`[FRONT C FLAGSHIP SHARPNESS — UNIVERSAL GALOIS OBSTRUCTION FAMILY 𝔽_{2^s}^6]`:**
For **EVERY** `s ≥ 1`, over `𝔽₂^{6s} ≅ 𝔽_{2^s}^6`, there exist `ω : Fin s → Alt2FormOn (Fin (6 * s) → ZMod 2)`
and `τ : Fin s → Alt3FormOn (Fin (6 * s) → ZMod 2)` such that:
1. EVERY nonzero `𝔽₂`-linear combination `∑ i, c i • ω i` has full symplectic rank **`6 * s`**,
2. `IsFiveFormSyzygyOn ω τ` holds (`∑_i ω_i ∧ τ_i = 0` in `Λ⁵`), and
3. `¬ IsFiveFormKoszulOn ω τ` holds! -/
theorem galois_deg5_obstruction_family_general_s (s : ℕ) (hs : 1 ≤ s) :
    ∃ (ω : Fin s → Alt2FormOn (Fin (6 * s) → ZMod 2)) (τ : Fin s → Alt3FormOn (Fin (6 * s) → ZMod 2)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) = 6 * s) ∧
      IsFiveFormSyzygyOn ω τ ∧ ¬ IsFiveFormKoszulOn ω τ :=
  Proofs.galois_deg5_obstruction_family_general_s s hs

/-- **`[SHARP s = 1 COUNTEREXAMPLE AT RANK 6 (𝔽₂^6 — PRIMITIVE 3-FORM)]`:** -/
theorem deg5_s1_f2_6_counterexample_rank6 :
    ∃ (ω : Alt2FormOn (Fin 6 → ZMod 2)) (τ : Alt3FormOn (Fin 6 → ZMod 2)),
      finrank (ZMod 2) (LinearMap.range ω.bilin) = 6 ∧
      (∀ v₁ v₂ v₃ v₄ v₅, wedge23EvalBilin ω.bilin τ.trilin v₁ v₂ v₃ v₄ v₅ = 0) ∧
      ¬ ∃ α : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2, τ.trilin = (wedge12ToAlt3 α ω).trilin :=
  Proofs.deg5_s1_f2_6_counterexample_rank6

/-- **`[SHARP s = 2 COUNTEREXAMPLE AT min_rank = 12 (𝔽₄^6)]`:** -/
theorem deg5_s2_f4_6_counterexample_rank12 :
    ∃ (ω : Fin 2 → Alt2FormOn (Fin 12 → ZMod 2)) (τ : Fin 2 → Alt3FormOn (Fin 12 → ZMod 2)),
      (∀ c : Fin 2 → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin 2, c i • (ω i).bilin)) = 12) ∧
      IsFiveFormSyzygyOn ω τ ∧ ¬ IsFiveFormKoszulOn ω τ :=
  Proofs.deg5_s2_f4_6_counterexample_rank12

/-- **`[SHARP s = 3 COUNTEREXAMPLE AT min_rank = 18 (𝔽₈^6)]`:** -/
theorem deg5_s3_f8_6_counterexample_rank18 :
    ∃ (ω : Fin 3 → Alt2FormOn (Fin 18 → ZMod 2)) (τ : Fin 3 → Alt3FormOn (Fin 18 → ZMod 2)),
      (∀ c : Fin 3 → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin 3, c i • (ω i).bilin)) = 18) ∧
      IsFiveFormSyzygyOn ω τ ∧ ¬ IsFiveFormKoszulOn ω τ :=
  Proofs.deg5_s3_f8_6_counterexample_rank18

/-- **`[FRONT C EXACT POINTWISE-SHARP DICHOTOMY FOR EVERY s ≥ 1 (6s + 2 vs 6s)]`:**
1. Above threshold (`min_rank ≥ 6s + 2`): EVERY degree-5 syzygy `∑ ω_i ∧ τ_i = 0` in `Λ⁵` is Koszul-trivial!
2. At threshold (`min_rank = 6s`): `𝔽_{2^s}^6 ≅ 𝔽₂^{6s}` exhibits a full-rank non-Koszul 5-form syzygy! -/
theorem exterior_5form_koszul_threshold_exact_dichotomy (s : ℕ) (hs : 1 ≤ s) :
    (∀ {N : ℕ} (ω : Fin s → Alt2FormOn (Fin N → ZMod 2)) (τ : Fin s → Alt3FormOn (Fin N → ZMod 2)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        6 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) →
      IsFiveFormSyzygyOn ω τ → IsFiveFormKoszulOn ω τ) ∧
    (∃ (ω : Fin s → Alt2FormOn (Fin (6 * s) → ZMod 2)) (τ : Fin s → Alt3FormOn (Fin (6 * s) → ZMod 2)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) = 6 * s) ∧
      IsFiveFormSyzygyOn ω τ ∧ ¬ IsFiveFormKoszulOn ω τ) :=
  Proofs.exterior_5form_koszul_threshold_exact_dichotomy s hs

end QuotientDimDeg5Koszul
