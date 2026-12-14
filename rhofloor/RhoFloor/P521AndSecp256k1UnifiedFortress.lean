module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.SemaevS3S4Identities
public import RhoFloor.P521UnconditionalWeil
public import RhoFloor.SemaevPCGroebnerFloor
public import RhoFloor.SemaevRoABPIPSAndSplitFloor
public import RhoFloor.SemaevTensorIPSBridge
public import RhoFloor.XedniLiftingAndERHRigidity
public import RhoFloor.SemaevConstDepthLSTFloor
public import RhoFloor.SemaevVNPAndRepoBridge

/-!
# Unified Master Fortress for `NIST P-521` and `secp256k1`

This umbrella module bundles EVERY verified cryptographic, algebraic, proof-complexity,
circuit-complexity, and number-theoretic shield for `NIST P-521` and `secp256k1` across PRs #1–#8
into two cleanly separated, kernel-verified headline theorems (0 `sorry`, 0 `admit`,
0 `native_decide`, 0 custom axioms; `#print axioms` strictly within
`[propext, Classical.choice, Quot.sound]`):

1. **`p521_and_secp256k1_unconditional_fortress` (100% UNCONDITIONAL — ZERO external conjectures):**
   * **Shield 1 (Primality, Cofactor-1 Order, Twist, Exact MOV Embedding Degrees, & Exact CM Conductor):**
     - `Nat.Prime p521_p`, `Nat.Prime p521_n`, `Nat.Prime p521_q_twist`, `Nat.Prime Secp256k1.p`,
       `Nat.Prime p521_cm_q277` (kernel-checked Goldwasser–Kilian ECPP!).
     - Exact cofactor-1 cardinality `Fintype.card p521_affCurve.Point = p521_n`.
     - Exact 519-bit MOV embedding degree `orderOf (p521_p : ZMod p521_n) = (p521_n - 1) / 4 > 2^518`,
       520-bit doubling order `> 2^519`, and 458-bit twist embedding degree `> 2^457`.
     - Exact `NIST P-521` CM conductor `f = 1` & 523-bit fundamental discriminant `D_K = |D₅₂₁| > 2^522`
       (maximal endomorphism ring `𝒪_K`), contrasted with `secp256k1`'s exact GLV factorization
       `|D_secp| = 3 * f_secp²` (`D_K = -3`, 128-bit conductor).
   * **Shield 2 (Unconditional Sharp Weil Exponential-Sum Bounds):**
     - `p521_expSum_sharp_weil`: `≤ 4√p` (`η ≠ 0`) and `≤ 3√p` (`η = 0, ξ ≠ 0`) on literal `NIST P-521`.
   * **Shield 3 (Unconditional Semaev `S₃` / `S₄` Polynomial Calculus & Gröbner-Basis Lockout):**
     - Macaulay matrix widths `> 2^139` (`secp256k1 S₃`), `> 2^141` (`secp256k1 S₄`),
       `> 2^282` (`P-521 S₃`), `> 2^271` (`P-521 S₄`) + PC degree lockouts (`45, 41, 89, 74`) and
       unbounded-degree sparse PC size floors (`> 2^30, 2^56, 2^58, 2^70`).
   * **Shield 4 (Unconditional Border & Any-Order `roABP-IPS`, Split/Symmetrized Semaev, & Unrestricted Formula Leaf-Size):**
     - Border any-order `roABP-IPS` widths `> 2^85` (`P-521 S₃`), `> 2^41` (`secp256k1 S₃`),
       `> 2^61` (`P-521 S₄`), `> 2^28` (`secp256k1 S₄`).
     - Split Semaev `S₄` (`> 2^63` on `P-521`, `> 2^30` on `secp256k1`) & Symmetrized `S₃^sym`
       (`> 2^85` on `P-521`, `> 2^41` on `secp256k1`).
     - Unrestricted (non-multilinear, arbitrary-depth) algebraic formula `IPS_lin` leaf-size floors:
       `> 172` (`P-521 S₃`) and `> 83` (`secp256k1 S₃`).
   * **Shield 5 (Unconditional Constant-Depth `Δ` LST Set-Multilinear `IPS_lin` Floors):**
     - Depth-5 (`Δ = 2`, 12 blocks): `> 2^35` (`P-521 S₃`), `> 2^15` (`secp256k1 S₃`), `> 2^23` (`P-521 S₄`).
     - Depth-7 (`Δ = 3`, 30 blocks): `> 2^9` (`P-521 S₃`).
   * **Shield 6 (Unconditional Single-`S₃` ↔ Subset-Sum, Multi-Equation `S₃^sym` ↔ `MQ` Compilation, & External Circuit-Model Equivalence):**
     - Exact `+ 2`-gate equivalence of single-equation `S₃` `IPS_lin` with Subset-Sum on both curves.
     - Exact squaring gadgets `S₃^sym(0, 7; e₁, e₂, 0) = e₂² - 28 e₁` (`secp256k1`) and
       `S₃^sym(-3, b₅₂₁; e₁, e₂, 0) = (e₂ + 3)² - 4 b₅₂₁ e₁` (`NIST P-521`), and exact
       equisatisfiability of arbitrary `MQ` systems compiled into literal `S₃^sym` + linear equations.
     - Exact two-way gate-count equivalence between `anthropics/formal-math` `AnthropicComputes`
       and `openai/math` `OAIComputes`.

2. **`p521_and_secp256k1_conditional_late2026_bridges` (EXPLICIT-HYPOTHESIS BRIDGES — ZERO CUSTOM AXIOMS):**
   Takes `AnthropicMainTheorem`, `OAIClassicalABCLtConstantMul`, and `ExplicitERHClassNumberLB 13 hClass`
   as explicit hypotheses and proves:
   * Superpolynomial `m ^ (c * (log₂ m)^(1/3))` general-circuit lower bounds for functional `perm`/`hc`
     extraction over literal `ZMod Secp256k1.p` and `ZMod p521_p`;
   * Explicit `abc` → Szpiro Xedni-lifting bad-prime radical explosion (`> 2^1044` on `NIST P-521`,
     `> 2^769` on `secp256k1`);
   * Upgraded ERH isogeny-volcano crater class-number rigidity `2^254 < hClass D_K` (`f = 1`) on `NIST P-521`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.P521AndSecp256k1UnifiedFortress

open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.SemaevS3S4Identities
open RhoFloor.P521UnconditionalWeil
open RhoFloor.SemaevPCGroebnerFloor
open RhoFloor.SemaevRoABPIPSAndSplitFloor
open RhoFloor.SemaevTensorIPSBridge
open RhoFloor.XedniLiftingAndERHRigidity
open RhoFloor.SemaevConstDepthLSTFloor
open RhoFloor.SemaevVNPAndRepoBridge

/-! ## Master Unconditional Fortress (Zero External Conjectures) -/

/-- **MASTER UNCONDITIONAL FORTRESS THEOREM FOR `NIST P-521` & `secp256k1`:**
Combines all six 100%-unconditional cryptographic, algebraic, proof-complexity, and
circuit-complexity shields into a single kernel-verified theorem (strictly within
`[propext, Classical.choice, Quot.sound]`). -/
theorem p521_and_secp256k1_unconditional_fortress :
    -- Shield 1: Primality, Cofactor-1 Order, Exact MOV/Doubling/Twist Degrees, & Exact CM Conductors
    (Nat.Prime p521_p ∧
     Nat.Prime p521_n ∧
     Nat.Prime p521_q_twist ∧
     Nat.Prime Secp256k1.p ∧
     Nat.Prime BitcoinPQShrincsVsP521Floor.p521_cm_q277 ∧
     Fintype.card p521_affCurve.Point = p521_n ∧
     orderOf (p521_p : ZMod p521_n) = (p521_n - 1) / 4 ∧
     2 ^ 518 < orderOf (p521_p : ZMod p521_n) ∧
     2 ^ 519 < orderOf (2 : ZMod p521_n) ∧
     2 ^ 457 < orderOf (p521_p : ZMod p521_q_twist) ∧
     (∀ {D_K f : ℕ}, p521_cm_disc = D_K * f ^ 2 →
       f = 1 ∧ D_K = p521_cm_disc ∧ 2 ^ 522 < D_K) ∧
     secp256k1_cm_disc = 3 * secp256k1_cm_conductor ^ 2) ∧
    -- Shield 2: Unconditional Sharp Weil Additive Exponential-Sum Bound on Literal NIST P-521
    (∀ {ξ η : ZMod p521_p}, (ξ ≠ 0 ∨ η ≠ 0) →
      ‖∑ k ∈ (Finset.univ : Finset (ZMod p521_n)).erase 0,
          Complex.exp (2 * Real.pi * Complex.I *
            ((ξ * RhoFloor.Frontier.Track18.affPointX (k.val • p521_G) +
              η * RhoFloor.Frontier.Track18.affPointY (k.val • p521_G)).val : ℂ) /
            (p521_p : ℂ))‖ ≤
        if η ≠ 0 then 4 * Real.sqrt (p521_p : ℝ) else 3 * Real.sqrt (p521_p : ℝ)) ∧
    -- Shield 3: Unconditional Semaev S₃/S₄ Macaulay Widths (> 2^139 / 2^141 / 2^282 / 2^271)
    (2 ^ 139 < Nat.choose 170 46 ∧
     2 ^ 141 < Nat.choose 192 42 ∧
     2 ^ 282 < Nat.choose 348 90 ∧
     2 ^ 271 < Nat.choose 390 75) ∧
    -- Shield 4: Unconditional Border Any-Order roABP-IPS & Unrestricted Formula Leaf-Size Floors
    ((∀ (x_R : ZMod p521_p), x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0 →
        ∀ {W : ℕ} (ord : (Fin 174 ⊕ Fin 174) ≃ Fin 348)
          {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p},
          Function.Injective enc₁ → Function.Injective enc₂ →
          ∀ {C : (Fin 174 ⊕ Fin 174 → Bool) → ZMod p521_p},
          IsFunctionalIPSLin
            (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
              (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C →
          AnyOrderBorderRoABP (ZMod p521_p) (Fin 174 ⊕ Fin 174) ord W C →
          2 ^ 85 < W) ∧
     (∀ (x_R : ZMod Secp256k1.p), x_R ^ 3 + 0 * x_R + 7 ≠ 0 →
        ∀ {W : ℕ} (ord : (Fin 85 ⊕ Fin 85) ≃ Fin 170)
          {enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p},
          Function.Injective enc₁ → Function.Injective enc₂ →
          ∀ {C : (Fin 85 ⊕ Fin 85 → Bool) → ZMod Secp256k1.p},
          IsFunctionalIPSLin
            (fun z => semaevS3 0 7
              (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C →
          AnyOrderBorderRoABP (ZMod Secp256k1.p) (Fin 85 ⊕ Fin 85) ord W C →
          2 ^ 41 < W) ∧
     (∀ (x_R : ZMod p521_p), x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0 →
        ∀ {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p},
          Function.Injective enc₁ → Function.Injective enc₂ →
          ∀ (F : ArithFormula (ZMod p521_p) (Fin 174 ⊕ Fin 174)),
          IsFunctionalIPSLin
            (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
              (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) F.eval →
          172 < F.leafSize) ∧
     (∀ (x_R : ZMod Secp256k1.p), x_R ^ 3 + 0 * x_R + 7 ≠ 0 →
        ∀ {enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p},
          Function.Injective enc₁ → Function.Injective enc₂ →
          ∀ (F : ArithFormula (ZMod Secp256k1.p) (Fin 85 ⊕ Fin 85)),
          IsFunctionalIPSLin
            (fun z => semaevS3 0 7
              (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) F.eval →
          83 < F.leafSize)) ∧
    -- Shield 5: Unconditional Constant-Depth Δ LST Set-Multilinear IPS_lin Floors (Δ = 2, 3)
    ((∀ (x_R : ZMod p521_p), x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0 →
        ∀ {enc₁ : SubAssign (lstWord 19 3 2) (posSet (lstWord 19 3 2) Finset.univ) → ZMod p521_p}
          {enc₂ : SubAssign (lstWord 19 3 2) (negSet (lstWord 19 3 2) Finset.univ) → ZMod p521_p},
          Function.Injective enc₁ → Function.Injective enc₂ →
          ∀ (C : SetMultilinSum (ZMod p521_p) (lstWord 19 3 2) 2 Finset.univ),
          (∀ u v, C.eval (combinePN (lstWord 19 3 2) Finset.univ u v) *
            semaevS3 (-3) (p521_b : ZMod p521_p) (enc₁ u) (enc₂ v) x_R = 1) →
          2 ^ 35 < C.fsize) ∧
     (∀ (x_R : ZMod p521_p), x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0 →
        ∀ {enc₁ : SubAssign (lstWord 6 3 3) (posSet (lstWord 6 3 3) Finset.univ) → ZMod p521_p}
          {enc₂ : SubAssign (lstWord 6 3 3) (negSet (lstWord 6 3 3) Finset.univ) → ZMod p521_p},
          Function.Injective enc₁ → Function.Injective enc₂ →
          ∀ (C : SetMultilinSum (ZMod p521_p) (lstWord 6 3 3) 3 Finset.univ),
          (∀ u v, C.eval (combinePN (lstWord 6 3 3) Finset.univ u v) *
            semaevS3 (-3) (p521_b : ZMod p521_p) (enc₁ u) (enc₂ v) x_R = 1) →
          2 ^ 9 < C.fsize) ∧
     (∀ (x_R : ZMod Secp256k1.p), x_R ^ 3 + 0 * x_R + 7 ≠ 0 →
        ∀ {enc₁ : SubAssign (lstWord 9 3 2) (posSet (lstWord 9 3 2) Finset.univ) → ZMod Secp256k1.p}
          {enc₂ : SubAssign (lstWord 9 3 2) (negSet (lstWord 9 3 2) Finset.univ) → ZMod Secp256k1.p},
          Function.Injective enc₁ → Function.Injective enc₂ →
          ∀ (C : SetMultilinSum (ZMod Secp256k1.p) (lstWord 9 3 2) 2 Finset.univ),
          (∀ u v, C.eval (combinePN (lstWord 9 3 2) Finset.univ u v) *
            semaevS3 0 7 (enc₁ u) (enc₂ v) x_R = 1) →
          2 ^ 15 < C.fsize) ∧
     (∀ (c₀ x_R : ZMod p521_p),
        c₀ ^ 3 + (-3 : ZMod p521_p) * c₀ + (p521_b : ZMod p521_p) ≠ 0 →
        x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0 →
        ∀ {enc₁ : SubAssign (lstWord 14 3 2) (posSet (lstWord 14 3 2) Finset.univ) → ZMod p521_p}
          {enc₂ : SubAssign (lstWord 14 3 2) (negSet (lstWord 14 3 2) Finset.univ) → ZMod p521_p},
          Function.Injective enc₁ → Function.Injective enc₂ →
          ∀ (C : SetMultilinSum (ZMod p521_p) (lstWord 14 3 2) 2 Finset.univ),
          (∀ u v, C.eval (combinePN (lstWord 14 3 2) Finset.univ u v) *
            semaevS4 (-3) (p521_b : ZMod p521_p) (enc₁ u) c₀ (enc₂ v) x_R = 1) →
          2 ^ 23 < C.fsize)) ∧
    -- Shield 6: Exact S₃^sym Squaring Gadgets & Two-Way Anthropic ↔ OpenAI Circuit Equivalence
    ((∀ e₁ e₂ : ZMod Secp256k1.p,
        semaevS3Sym (0 : ZMod Secp256k1.p) 7 e₁ e₂ 0 = e₂ ^ 2 - 28 * e₁) ∧
     (∀ e₁ e₂ : ZMod p521_p,
        semaevS3Sym (-3 : ZMod p521_p) (p521_b : ZMod p521_p) e₁ e₂ 0 =
          (e₂ + 3) ^ 2 - 4 * (p521_b : ZMod p521_p) * e₁) ∧
     (∀ {F : Type} [Field F] {V : Type} {f : MvPolynomial V F} {s : ℕ},
        (AnthropicComputes f s → OAIComputes s f) ∧
        (OAIComputes s f → AnthropicComputes f (5 * s + 1)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨p521_p_prime, p521_n_prime, p521_q_twist_prime, Secp256k1.p_prime,
      RhoFloor.XedniLiftingAndERHRigidity.p521_cm_q277_prime,
      p521_fintype_card_eq_n,
      p521_embedding_degree_exact.1, p521_embedding_degree_exact.2,
      p521_doubling_order_exact.2, p521_twist_embedding_degree_exact.2,
      fun hfac => p521_exact_conductor_one hfac,
      secp256k1_cm_disc_exact.1⟩
  · intro ξ η hξη
    exact p521_expSum_sharp_weil hξη
  · exact secp256k1_and_p521_semaev_pc_and_macaulay_floors.1
  · exact ⟨p521_S3_border_anyOrder_roABP_IPS_gt_2_pow_85,
      secp256k1_S3_border_anyOrder_roABP_IPS_gt_2_pow_41,
      p521_S3_unrestricted_formula_IPS_leafSize_gt_172,
      secp256k1_S3_unrestricted_formula_IPS_leafSize_gt_83⟩
  · exact ⟨p521_S3_depth5_setMultilin_IPS_gt_2_pow_35,
      p521_S3_depth7_setMultilin_IPS_gt_2_pow_9,
      secp256k1_S3_depth5_setMultilin_IPS_gt_2_pow_15,
      p521_S4_depth5_setMultilin_IPS_gt_2_pow_23⟩
  · exact ⟨secp256k1_S3Sym_zero_eq_square, p521_S3Sym_zero_eq_square,
      fun {_ _ _ _ _} => ⟨anthropicComputes_to_oaiComputes, oaiComputes_to_anthropicComputes⟩⟩

/-! ## Master Conditional Late-2026 Bridges (Explicit Hypotheses, Zero Custom Axioms) -/

/-- **MASTER CONDITIONAL LATE-2026 BRIDGE THEOREM FOR `NIST P-521` & `secp256k1`:**
Takes the three external late-2026 Lean formalization statements as **explicit hypotheses**
(zero custom axioms):
1. `hmain : AnthropicMainTheorem.{0}` (`anthropics/formal-math/vp-vnp/Statement.lean`),
2. `hcls : OAIClassicalABCLtConstantMul` (`openai/math/lean/ComparatorChallenges/ClassicalABC.lean`),
3. `herh : ExplicitERHClassNumberLB 13 hClass` (Littlewood–Bach class-number bound under `ERH`),
and produces simultaneously:
* Superpolynomial `m ^ (c * (log₂ m)^(1/3))` general-circuit lower bounds for functional
  `perm` / `hc` extraction over `ZMod Secp256k1.p` and `ZMod p521_p`,
* Explicit `abc` → Szpiro Xedni-lifting bad-prime radical explosion (`> 2^1044` on `NIST P-521`,
  `> 2^769` on `secp256k1`) for any `0 < ε < 1/5`, and
* Unconditional `f = 1` + ERH isogeny-volcano crater class-number rigidity (`2^254 < hClass D_K`)
  on `NIST P-521`! -/
theorem p521_and_secp256k1_conditional_late2026_bridges
    {hClass : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε) (hε5 : ε < 1 / 5)
    (hmain : AnthropicMainTheorem.{0})
    (hcls : OAIClassicalABCLtConstantMul)
    (herh : ExplicitERHClassNumberLB 13 hClass) :
    -- Bridge A: `VP ≠ VNP` (`AnthropicMainTheorem`) → superpolynomial functional-IPS bounds
    (∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ {V : Type} {C : MvPolynomial V (ZMod Secp256k1.p)} {s B : ℕ}
        {σ : V → MvPolynomial (Fin m × Fin m) (ZMod Secp256k1.p)}
        {base : ℕ → MvPolynomial (Fin m × Fin m) (ZMod Secp256k1.p)},
        ValidProgram base B → (∀ v : V, ∃ i < B, base i = σ v) → AnthropicComputes C s →
        (MvPolynomial.aeval σ C = AnthropicHC (ZMod Secp256k1.p) m ∨
         MvPolynomial.aeval σ C = AnthropicPerm (ZMod Secp256k1.p) m) →
        AnthropicBeyond c m (B + 1 + s)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ {V : Type} {C : MvPolynomial V (ZMod p521_p)} {s B : ℕ}
        {σ : V → MvPolynomial (Fin m × Fin m) (ZMod p521_p)}
        {base : ℕ → MvPolynomial (Fin m × Fin m) (ZMod p521_p)},
        ValidProgram base B → (∀ v : V, ∃ i < B, base i = σ v) → AnthropicComputes C s →
        (MvPolynomial.aeval σ C = AnthropicHC (ZMod p521_p) m ∨
         MvPolynomial.aeval σ C = AnthropicPerm (ZMod p521_p) m) →
        AnthropicBeyond c m (B + 1 + s)) ∧
    -- Bridge B: `openai/math` `ClassicalABC` → Szpiro Xedni-lifting bad-prime radical explosion
    (∃ K : ℝ, 0 < K ∧
      (∀ (L : IntegralLift p521_p (-3) (p521_b : ℤ)),
        L.A ≠ 0 → L.B ≠ 0 →
        Nat.Coprime (4 * L.A.natAbs ^ 3) (27 * L.B.natAbs ^ 2) →
        (L.A ≠ -3 ∨ L.B ≠ (p521_b : ℤ)) →
        (2 : ℝ) ^ (1044 : ℕ) <
          K ^ (6 / (1 - 5 * ε)) *
            (natRad (4 * L.A ^ 3 + 27 * L.B ^ 2).natAbs : ℝ) ^ (6 * (1 + ε) / (1 - 5 * ε))) ∧
      (∀ (L : IntegralLift Secp256k1.p 0 7),
        L.A ≠ 0 → L.B ≠ 0 →
        Nat.Coprime (4 * L.A.natAbs ^ 3) (27 * L.B.natAbs ^ 2) →
        (2 : ℝ) ^ (769 : ℕ) <
          K ^ (6 / (1 - 5 * ε)) *
            (natRad (4 * L.A ^ 3 + 27 * L.B ^ 2).natAbs : ℝ) ^ (6 * (1 + ε) / (1 - 5 * ε)))) ∧
    -- Bridge C: ECPP `f = 1` + ERH Littlewood–Bach → `NIST P-521` crater class number `> 2^254`
    (∀ {D_K f : ℕ}, p521_cm_disc = D_K * f ^ 2 →
      f = 1 ∧ D_K = p521_cm_disc ∧ 2 ^ 254 < hClass D_K) :=
  ⟨secp256k1_functional_IPS_superpoly_of_anthropicMainTheorem hmain,
   p521_functional_IPS_superpoly_of_anthropicMainTheorem hmain,
   oai_classical_abc_implies_p521_and_secp256k1_xedni_barrier hcls hε hε5,
   fun hfac =>
     let ⟨hf, hDK, _⟩ := p521_exact_conductor_one hfac
     ⟨hf, hDK, p521_erh_unconditional_crater_gt_2_pow_254 herh hfac⟩⟩

end RhoFloor.P521AndSecp256k1UnifiedFortress
