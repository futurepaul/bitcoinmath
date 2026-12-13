module

public import RhoFloor.SecpBeyond256MCFloor
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Wave 28C — Unconditional Beyond-Morse `MC(Mul₅) ≥ 11 > 10` & `MC(Mul₄,₅) ≥ 10` via 1-Slack Multiplicative Closure, Frobenius Rational-Orbit Collapse, Cross-Coset Derivative Rank, & Elementary `det_ℤ(M_t) = ±1` Exponential `HC_n / Det_n` Row-Cut Rank Over Every Field `𝔽`

This module formalizes the core unconditional breakthroughs of **Sketches 20 & 23** with zero
SAT-oracle axioms, zero `native_decide`, zero truth-table explosion, and zero representation theory:

1. **Section 1 — General Multiplicative Closure Engine, 1-Slack Obstruction (`mc_ge_of_oneSlack_closure`),
   & Unconditional `MC(Mul₄,₅) ≥ 10`, `MC(Mul₅) ≥ 11 > 10`, `11 ≤ MC(Mul₅) ≤ 13`:**
   * Formalizes `IsMulClosedIn`, `mulCloseStep`, `mulClosure`, the 0-slack obstruction
     `mc_ge_of_mulClosed_proper`, and the brand-new **1-Slack Multiplicative Closure Obstruction**
     `mc_ge_of_oneSlack_closure` (+ full-`B₂` transfers) directly over `LayerSliceMCFloor.MCCircuit`
     and `FullBasisGateElimFloor.B2Circuit`.
   * Proves `rk2Closure_isMulClosedIn` in 10 lines from `SecpBeyond256MCFloor.quad_prod_rigidity`
     for every quadratic ambient subspace `A ≤ polySubspace d 2`.
   * Combines bipartite ANF degree-3/degree-4 separation with the 6-dimensional double-rational
     subspace `Q₆ = span{C(0), C(∞), C(1), C'(0), C'(∞), C'(1)}` and symplectic `altMat` rank to
     discharge both `deg g ≤ 2` and `deg g ≥ 3` (Type L + Type F) unconditionally for:
     - **`polyMulF2_45_mc_ge_10` / `polyMulF2_45_b2_nonlinear_ge_10`** (`10 ≤ MC(Mul₄,₅)`),
     - **`polyMulF2_5_mc_ge_11` / `polyMulF2_5_b2_nonlinear_ge_11`** (`11 ≤ MC(Mul₅)`, strictly
       beating input bit-width `2n = 10` and going strictly beyond Gregory Morse's `Mul₄` record!),
     - **`polyMulF2_5_mc_upper_13`** (explicit 13-AND symmetric Montgomery `MCCircuit 10 9`,
       bracketing `11 ≤ MC(Mul₅) ≤ 13`).

2. **Section 2 — Universal Char-2 Cross-Coset Derivative Rank, Frobenius Rational-Orbit Collapse,
   & Blind 2-Step Peeling No-Go Witness (`a₂ = b₂ = 0`):**
   * **`polyMulF2_crossCoset_deriv_rank_ge_n`:** For every `n ≥ 1`, every nonzero `v ∈ 𝔽₂^{2n}`,
     and every hyperplane `H = ker L` with `L v ≠ 0` (cross-coset), `Φ_v(v) = 0` in `char 2` and
     `n ≤ rank(Φ_v|_H) = rank(Φ_v) ≤ 2n - 1`.
   * **`polyMulF2_frobenius_rational_orbit_collapse`:** For every `n ≥ 2`, restricting `polyMulF2 n`
     to `{a₀ ⊕ b₀ = 0}` agrees modulo `𝔽₂`-linear Frobenius terms with `t · Mul_{n, n-1}`,
     giving `polyMulF2_5_mixedRat_mc_ge_10` (`MC(Mul₅|_{a₀=b₀}) ≥ 10`).
   * **`polyMulF2_5_doubleHole_mc_le_9`:** Explicit 9-AND 2-level Karatsuba `MCCircuit 8 9`
     computing `Mul₅|_{a₂=0, b₂=0}`, permanently capping blind 2-step peeling at `2 + 9 = 11 < 12`.

3. **Section 3 — Elementary `det_ℤ(M_t) = ±1` Exponential `HC_n / Det_n` Row-Cut Rank Over EVERY Field `𝔽`:**
   * Defines `IsSingleCycle`, `cyclePairMat R t`, the inductive `2^(t-1)`-element basis
     `cycleBasis t` (`ℬ₁ = {1}`, `ℬ_{t+1} = ι(ℬ_t) ⊔ ((0, t) * ι(ℬ_t))`), and `cycleSubmatrix R t`.
   * Proves `M_{t+1} = [[0, M_t], [M_t, D_{t+1}]]` ⇒ `(cycleSubmatrix R t).det ^ 2 = 1` over EVERY
     commutative ring `R` (in particular `det_ℤ(M_t) = ±1`) and `2 ^ (t - 1) ≤ Matrix.rank (cyclePairMat F t)`
     over EVERY field `F` (including `ZMod 2`, `ZMod p`, `ℚ`, `ℝ`, `ℂ`).
   * Proves `hcRowCutMat_rank_ge_sum_pow2` (`∑_{t=1}^{n/2} C(n/2, t) C(n - n/2, t) 2^(t-1) ≤ rk(HC_n)`),
     `detRowCutMat_rank_le_choose` (`rk(Det_n) ≤ C(n, n/2)`), and strict `Det_n < HC_n` separation
     for EVERY `n ≥ 5` over EVERY field `F` (including `n = 6: 20 < 31`, `n = 8: 70 < 160`,
     `n = 10: 252 < 841`).

4. **Section 4 — Unified Wave 28C Master Capstone (`wave28c_mul5_and_hc_rank_master`).**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.Mul5EntanglementMCFloor

open scoped BigOperators Matrix
open RhoFloor.CircuitDefs
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.LayerSliceMCFloor
open RhoFloor.BeyondDegreeMCFloor
open RhoFloor.WalshDivisibilityMCFloor
open RhoFloor.GradedQuotientMCFloor
open RhoFloor.SecpBeyond256MCFloor

/-- Binary-tree index type of exact cardinality `2 ^ m` for the inductive `2^(t-1) × 2^(t-1)`
unimodular submatrix `M_t` (declared before theorem proofs so typeclass registration never
serializes downstream elaboration). -/
abbrev Pow2Idx : ℕ → Type
  | 0 => Unit
  | m + 1 => Pow2Idx m ⊕ Pow2Idx m

instance instFintypePow2Idx : ∀ m : ℕ, Fintype (Pow2Idx m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m + 1 => @instFintypeSum _ _ (instFintypePow2Idx m) (instFintypePow2Idx m)

instance instDecidableEqPow2Idx : ∀ m : ℕ, DecidableEq (Pow2Idx m)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | m + 1 => @instDecidableEqSum _ _ (instDecidableEqPow2Idx m) (instDecidableEqPow2Idx m)

/-! ## Section 1: General Multiplicative Closure Engine & 1-Slack Obstruction -/

/-! ### 1.1 Abstract Multiplicative Closure (`mc_ge_of_mulClosed_proper`, `mc_ge_of_oneSlack_closure`) -/

/-- The ambient `𝔽₂`-subspace `affineSubspace d ⊔ span(F)` spanned by all affine functions and all
`r₁` output coordinates of `F : (Fin d → Bool) → Fin r₁ → Bool`. -/
def ambientSubspace {d r₁ : ℕ} (F : (Fin d → Bool) → Fin r₁ → Bool) :
    Submodule (ZMod 2) (F2Fun d) :=
  affineSubspace d ⊔
    Submodule.span (ZMod 2) (Set.range fun j : Fin r₁ => boolFunToZ2 (fun x => F x j))

/-- A subspace `V` is multiplicatively closed inside `A` iff every pointwise product `u * v ∈ A`
of elements `u, v ∈ V` already belongs to `V`. -/
def IsMulClosedIn {d : ℕ} (A V : Submodule (ZMod 2) (F2Fun d)) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, u * v ∈ A → u * v ∈ V

/-- One step of multiplicative closure inside `A`. -/
def mulCloseStep {d : ℕ} (A V : Submodule (ZMod 2) (F2Fun d)) : Submodule (ZMod 2) (F2Fun d) :=
  V ⊔ Submodule.span (ZMod 2) { f : F2Fun d | ∃ u ∈ V, ∃ v ∈ V, u * v = f ∧ f ∈ A }

/-- Iterated multiplicative closure inside `A`. -/
def mulClosure {d : ℕ} (A V₀ : Submodule (ZMod 2) (F2Fun d)) : ℕ → Submodule (ZMod 2) (F2Fun d)
  | 0 => V₀
  | k + 1 => mulCloseStep A (mulClosure A V₀ k)

theorem mulCloseStep_eq_self_of_isMulClosedIn {d : ℕ} {A V : Submodule (ZMod 2) (F2Fun d)}
    (h : IsMulClosedIn A V) : mulCloseStep A V = V := by
  apply le_antisymm _ le_sup_left
  apply sup_le le_rfl
  apply Submodule.span_le.mpr
  rintro f ⟨u, hu, v, hv, rfl, hA⟩
  exact h u hu v hv hA

theorem mulClosure_eq_self_of_isMulClosedIn {d : ℕ} {A V : Submodule (ZMod 2) (F2Fun d)}
    (h : IsMulClosedIn A V) : ∀ k : ℕ, mulClosure A V k = V
  | 0 => rfl
  | k + 1 => by
      simp only [mulClosure, mulClosure_eq_self_of_isMulClosedIn h k]
      exact mulCloseStep_eq_self_of_isMulClosedIn h

private theorem z2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem z2_add_self_m5 (a : ZMod 2) : a + a = 0 := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

private theorem z2_mul_self_m5 (a : ZMod 2) : a * a = a := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

private theorem f2fun_add_self_m5 {d : ℕ} (f : F2Fun d) : f + f = 0 := by
  funext x; exact z2_add_self_m5 (f x)

private theorem f2fun_mul_self_m5 {d : ℕ} (f : F2Fun d) : f * f = f := by
  funext x; exact z2_mul_self_m5 (f x)

private theorem boolToZ2_inj_m5 {a b : Bool} (h : boolToZ2 a = boolToZ2 b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem finrank_span_range_le_m5 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} (v : Fin m → V) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) ≤ m := by
  let ψ : (Fin m → ZMod 2) →ₗ[ZMod 2] V :=
    { toFun := fun c => ∑ i : Fin m, c i • v i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
  have hrange : LinearMap.range ψ = Submodule.span (ZMod 2) (Set.range v) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      show ∑ i : Fin m, c i • v i ∈ Submodule.span (ZMod 2) (Set.range v)
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by simp [ψ]⟩
  rw [← hrange]
  calc Module.finrank (ZMod 2) (LinearMap.range ψ)
      ≤ Module.finrank (ZMod 2) (Fin m → ZMod 2) := LinearMap.finrank_range_le ψ
    _ = m := by simp

private theorem finrank_mcProgramWireSpace_le {d g : ℕ} (P : MCProgram d g) :
    Module.finrank (ZMod 2) (mcProgramWireSpace P) ≤ d + 1 + g := by
  unfold mcProgramWireSpace
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (affineSubspace d)
    (Submodule.span (ZMod 2) (Set.range (mcProgramGateFuns P)))
  have h2 := affineSubspace_finrank_le d
  have h3 := finrank_span_range_le_m5 (mcProgramGateFuns P)
  omega

private theorem ambientSubspace_le_wireSpace {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (C : MCCircuit d r₁) (hC : ∀ x, C.eval x = F x) :
    ambientSubspace F ≤ mcProgramWireSpace C.program := by
  apply sup_le le_sup_left
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have heq : boolFunToZ2 (fun x => F x j) = boolFunToZ2 (fun x => C.eval x j) := by
    funext x; simp [boolFunToZ2, congrFun (hC x) j]
  dsimp only
  rw [heq]
  exact mcCircuit_outputs_mem_wireSpace C j

private theorem all_gates_mem_of_isMulClosedIn {d g : ℕ} (P : MCProgram d g)
    {A V : Submodule (ZMod 2) (F2Fun d)}
    (hAff : affineSubspace d ≤ V)
    (hWire : mcProgramWireSpace P ≤ A)
    (hClosed : IsMulClosedIn A V) :
    mcProgramWireSpace P ≤ V := by
  have hgate : ∀ t : Fin g, mcProgramGateFuns P t ∈ V := by
    intro t
    induction ht : t.val using Nat.strong_induction_on generalizing t with
    | ind k ih =>
        obtain ⟨u, v, hu, hv, hprod⟩ := mcProgram_gate_is_prod_earlier P t
        have hpre : affineSubspace d ⊔
            Submodule.span (ZMod 2) (Set.image (mcProgramGateFuns P) {s : Fin g | s.val < t.val}) ≤ V := by
          apply sup_le hAff
          apply Submodule.span_le.mpr
          rintro _ ⟨s, hs, rfl⟩
          have hlt : s.val < k := by rw [← ht]; exact hs
          exact ih s.val hlt s rfl
        have hmemA : mcProgramGateFuns P t ∈ A :=
          hWire (Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩))
        rw [hprod] at hmemA ⊢
        exact hClosed u (hpre hu) v (hpre hv) hmemA
  apply sup_le hAff
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  exact hgate t

private theorem finrank_sup_span_singleton_of_not_mem {d : ℕ}
    (A : Submodule (ZMod 2) (F2Fun d)) {g : F2Fun d} (hg : g ∉ A) :
    Module.finrank (ZMod 2) ↥(A ⊔ Submodule.span (ZMod 2) {g}) =
      Module.finrank (ZMod 2) A + 1 := by
  have hg0 : g ≠ 0 := fun h => hg (h ▸ A.zero_mem)
  have hinf : A ⊓ Submodule.span (ZMod 2) {g} = ⊥ := by
    apply le_antisymm _ bot_le
    intro x ⟨hxA, hxg⟩
    rcases Submodule.mem_span_singleton.mp hxg with ⟨c, rfl⟩
    rcases z2_eq_zero_or_one c with rfl | rfl
    · simp
    · rw [one_smul] at hxA
      exact absurd hxA hg
  have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {g}) = 1 :=
    finrank_span_singleton hg0
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span (ZMod 2) {g})
  rw [hinf, finrank_bot, add_zero, hspan] at hsum
  exact hsum

/-- **Zero-Slack Multiplicative Closure Obstruction (`mc_ge_of_mulClosed_proper`, Theorem 1A):**
If `Vstar ≥ affineSubspace d` is multiplicatively closed inside `ambientSubspace F` yet does not
contain `ambientSubspace F`, and `finrank (ambientSubspace F) = d + 1 + r₁`, then EVERY unrestricted
`MCCircuit d r₁` computing `F` satisfies `r₁ + 1 ≤ C.mcSize`. -/
theorem mc_ge_of_mulClosed_proper {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (Vstar : Submodule (ZMod 2) (F2Fun d))
    (hAff : affineSubspace d ≤ Vstar)
    (hClosed : IsMulClosedIn (ambientSubspace F) Vstar)
    (hProper : ¬ ambientSubspace F ≤ Vstar)
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (C : MCCircuit d r₁) (hC : ∀ x, C.eval x = F x) :
    r₁ + 1 ≤ C.mcSize := by
  have hA_le : ambientSubspace F ≤ mcProgramWireSpace C.program :=
    ambientSubspace_le_wireSpace F C hC
  have hW_rk : Module.finrank (ZMod 2) (mcProgramWireSpace C.program) ≤ d + 1 + C.mcSize :=
    finrank_mcProgramWireSpace_le C.program
  have hA_rk : d + 1 + r₁ ≤ Module.finrank (ZMod 2) (mcProgramWireSpace C.program) := by
    rw [← hIndep]; exact Submodule.finrank_mono hA_le
  by_contra hlt
  have hsz : C.mcSize = r₁ := by omega
  have hEq : ambientSubspace F = mcProgramWireSpace C.program :=
    Submodule.eq_of_le_of_finrank_le hA_le (by omega)
  have hW_le_V : mcProgramWireSpace C.program ≤ Vstar :=
    all_gates_mem_of_isMulClosedIn C.program hAff (le_of_eq hEq.symm) hClosed
  exact hProper (hA_le.trans hW_le_V)

/-- Full-`B₂` nonlinear-gate transfer of `mc_ge_of_mulClosed_proper`. -/
theorem b2_nonlinear_ge_of_mulClosed_proper {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (Vstar : Submodule (ZMod 2) (F2Fun d))
    (hAff : affineSubspace d ≤ Vstar)
    (hClosed : IsMulClosedIn (ambientSubspace F) Vstar)
    (hProper : ¬ ambientSubspace F ≤ Vstar)
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (C : B2Circuit d r₁) (hC : ∀ x, C.eval x = F x) :
    r₁ + 1 ≤ C.nonlinearGateCount := by
  let M : MCCircuit d r₁ := b2Circuit_to_mcCircuit C
  have hM : ∀ x, M.eval x = F x := fun x => (b2Circuit_to_mcCircuit_eval C x).trans (hC x)
  have h := mc_ge_of_mulClosed_proper F Vstar hAff hClosed hProper hIndep M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-- **1-Slack Multiplicative Closure Obstruction (`mc_ge_of_oneSlack_closure`, Theorem 1B):**
Let `Vstar ≥ affineSubspace d` be multiplicatively closed inside `ambientSubspace F` with
`finrank (ambientSubspace F) = d + 1 + r₁` and `¬ ambientSubspace F ≤ Vstar`.
If for EVERY pair `u, v ∈ Vstar` with `u * v ∉ ambientSubspace F` there exists a subspace `W`
containing `Vstar ⊔ span {u * v}` that is multiplicatively closed inside `ambientSubspace F ⊔ span {u * v}`
yet does not contain `ambientSubspace F`, then EVERY unrestricted `MCCircuit d r₁` computing `F`
satisfies **`r₁ + 2 ≤ C.mcSize`** (zero Hasse-jet peeling required!). -/
theorem mc_ge_of_oneSlack_closure {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (Vstar : Submodule (ZMod 2) (F2Fun d))
    (hAff : affineSubspace d ≤ Vstar)
    (hClosed : IsMulClosedIn (ambientSubspace F) Vstar)
    (hProper : ¬ ambientSubspace F ≤ Vstar)
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (hOneSlack : ∀ u ∈ Vstar, ∀ v ∈ Vstar, u * v ∉ ambientSubspace F →
      ∃ W : Submodule (ZMod 2) (F2Fun d),
        Vstar ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
        IsMulClosedIn (ambientSubspace F ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
        ¬ ambientSubspace F ≤ W)
    (C : MCCircuit d r₁) (hC : ∀ x, C.eval x = F x) :
    r₁ + 2 ≤ C.mcSize := by
  have hge1 : r₁ + 1 ≤ C.mcSize :=
    mc_ge_of_mulClosed_proper F Vstar hAff hClosed hProper hIndep C hC
  by_contra hlt
  have hsz : C.mcSize = r₁ + 1 := by omega
  have hA_le : ambientSubspace F ≤ mcProgramWireSpace C.program :=
    ambientSubspace_le_wireSpace F C hC
  -- At least one gate must lie outside `Vstar`.
  have hex : ∃ k : ℕ, ∃ hk : k < C.mcSize, mcProgramGateFuns C.program ⟨k, hk⟩ ∉ Vstar := by
    by_contra hall
    push Not at hall
    have hW_le : mcProgramWireSpace C.program ≤ Vstar := by
      apply sup_le hAff
      apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      exact hall t.val t.isLt
    exact hProper (hA_le.trans hW_le)
  classical
  let k₀ : ℕ := Nat.find hex
  obtain ⟨hk₀, hnotV⟩ := Nat.find_spec hex
  have hmin : ∀ s : Fin C.mcSize, s.val < k₀ → mcProgramGateFuns C.program s ∈ Vstar := by
    intro s hs
    by_contra hns
    exact Nat.find_min hex hs ⟨s.isLt, hns⟩
  let t₀ : Fin C.mcSize := ⟨k₀, hk₀⟩
  let g : F2Fun d := mcProgramGateFuns C.program t₀
  obtain ⟨u, v, hu, hv, hprod⟩ := mcProgram_gate_is_prod_earlier C.program t₀
  have hpre : affineSubspace d ⊔
      Submodule.span (ZMod 2) (Set.image (mcProgramGateFuns C.program) {s : Fin C.mcSize | s.val < t₀.val}) ≤
      Vstar := by
    apply sup_le hAff
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    exact hmin s hs
  have huV : u ∈ Vstar := hpre hu
  have hvV : v ∈ Vstar := hpre hv
  have hg_not_A : g ∉ ambientSubspace F := by
    intro hgA
    have : g ∈ Vstar := by rw [show g = u * v from hprod]; exact hClosed u huV v hvV (by rwa [← hprod])
    exact hnotV this
  have hAg_le : ambientSubspace F ⊔ Submodule.span (ZMod 2) {g} ≤ mcProgramWireSpace C.program := by
    apply sup_le hA_le
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨t₀, rfl⟩)
  have hAg_rk : Module.finrank (ZMod 2) ↥(ambientSubspace F ⊔ Submodule.span (ZMod 2) {g}) = d + 1 + r₁ + 1 := by
    rw [finrank_sup_span_singleton_of_not_mem (ambientSubspace F) hg_not_A, hIndep]
  have hW_rk : Module.finrank (ZMod 2) (mcProgramWireSpace C.program) ≤ d + 1 + (r₁ + 1) := by
    rw [← hsz]; exact finrank_mcProgramWireSpace_le C.program
  have hWire_eq : mcProgramWireSpace C.program = ambientSubspace F ⊔ Submodule.span (ZMod 2) {g} :=
    (Submodule.eq_of_le_of_finrank_le hAg_le (by omega)).symm
  have huv_not_A : u * v ∉ ambientSubspace F := by rwa [← hprod]
  obtain ⟨W, hVW, hWClosed, hWProper⟩ := hOneSlack u huV v hvV huv_not_A
  rw [← hprod] at hVW hWClosed
  have hW_le : mcProgramWireSpace C.program ≤ W :=
    all_gates_mem_of_isMulClosedIn C.program (hAff.trans (le_sup_left.trans hVW))
      (le_of_eq hWire_eq) hWClosed
  exact hWProper (hA_le.trans hW_le)

/-- Full-`B₂` nonlinear-gate transfer of `mc_ge_of_oneSlack_closure`. -/
theorem b2_nonlinear_ge_of_oneSlack_closure {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (Vstar : Submodule (ZMod 2) (F2Fun d))
    (hAff : affineSubspace d ≤ Vstar)
    (hClosed : IsMulClosedIn (ambientSubspace F) Vstar)
    (hProper : ¬ ambientSubspace F ≤ Vstar)
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (hOneSlack : ∀ u ∈ Vstar, ∀ v ∈ Vstar, u * v ∉ ambientSubspace F →
      ∃ W : Submodule (ZMod 2) (F2Fun d),
        Vstar ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
        IsMulClosedIn (ambientSubspace F ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
        ¬ ambientSubspace F ≤ W)
    (C : B2Circuit d r₁) (hC : ∀ x, C.eval x = F x) :
    r₁ + 2 ≤ C.nonlinearGateCount := by
  let M : MCCircuit d r₁ := b2Circuit_to_mcCircuit C
  have hM : ∀ x, M.eval x = F x := fun x => (b2Circuit_to_mcCircuit_eval C x).trans (hC x)
  have h := mc_ge_of_oneSlack_closure F Vstar hAff hClosed hProper hIndep hOneSlack M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-- Rank-`≤ 2` quadratic closure of any subspace `A ≤ polySubspace d 2`: the span of `affineSubspace d`
together with all rank-`≤ 2` products `a * b ∈ A` (`a, b ∈ affineSubspace d`). -/
def rk2Closure {d : ℕ} (A : Submodule (ZMod 2) (F2Fun d)) : Submodule (ZMod 2) (F2Fun d) :=
  affineSubspace d ⊔
    Submodule.span (ZMod 2) { f : F2Fun d | f ∈ A ∧ ∃ a b : F2Fun d, a ∈ affineSubspace d ∧ b ∈ affineSubspace d ∧ f = a * b }

/-- **Universal Quadratic-Rigidity Closure Lemma (`rk2Closure_isMulClosedIn`):**
For EVERY subspace `A ≤ polySubspace d 2` containing `affineSubspace d`, `rk2Closure A` is
automatically multiplicatively closed inside `A` (5-line consequence of `quad_prod_rigidity`)! -/
theorem rk2Closure_isMulClosedIn {d : ℕ} {A : Submodule (ZMod 2) (F2Fun d)}
    (hAff : affineSubspace d ≤ A) (hP2 : A ≤ polySubspace d 2) :
    IsMulClosedIn A (rk2Closure A) := by
  have hle : rk2Closure A ≤ A := by
    apply sup_le hAff
    apply Submodule.span_le.mpr
    rintro f ⟨hfA, _⟩
    exact hfA
  intro u hu v hv huvA
  rcases quad_prod_rigidity u v (hP2 (hle hu)) (hP2 (hle hv)) (hP2 huvA) with
    ⟨a, b, ha, hb, heq⟩ | ⟨α, β, c, heq⟩
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨huvA, a, b, ha, hb, heq⟩)
  · rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ α hu)
      (Submodule.smul_mem _ β hv))
      (Submodule.smul_mem _ c (Submodule.mem_sup_left (one_mem_affineSubspace d)))

/-! ### 1.2 Asymmetric Binary Polynomial Multiplication, Bipartite ANF, & Symplectic `altMat` Rank -/

/-- Asymmetric binary polynomial multiplication `Mul_{na, nb} : 𝔽₂^{na + nb} → 𝔽₂^{na + nb - 1}`.
For `na = nb = k`, this is definitionally identical to `WalshDivisibilityMCFloor.polyMulF2 k`. -/
def polyMulF2Asym (na nb : ℕ) (z : Fin (na + nb) → Bool) (r : Fin (na + nb - 1)) : Bool :=
  z2ToBool (∑ i : Fin na, ∑ j : Fin nb,
    if i.val + j.val = r.val then
      boolToZ2 (z (Fin.castAdd nb i)) * boolToZ2 (z (Fin.natAdd na j))
    else 0)

theorem polyMulF2Asym_5_5 : polyMulF2Asym 5 5 = polyMulF2 5 := rfl

/-- The `r`-th output coordinate of `polyMulF2Asym na nb` as an element of `F2Fun (na + nb)`. -/
def mulOutFun (na nb : ℕ) (r : Fin (na + nb - 1)) : F2Fun (na + nb) :=
  boolFunToZ2 (fun x => polyMulF2Asym na nb x r)

/-- Linear combination of the outputs of `polyMulF2Asym na nb` with coefficient vector `m`. -/
def mulQuadMask (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) : F2Fun (na + nb) :=
  ∑ r : Fin (na + nb - 1), m r • mulOutFun na nb r

/-- Homogeneous linear form `x ↦ ∑ k, w k * x_k` in `F2Fun d`. -/
def linForm {d : ℕ} (w : Fin d → ZMod 2) : F2Fun d :=
  fun x => ∑ k : Fin d, w k * boolToZ2 (x k)

/-- Constant-`c` function in `F2Fun d`. -/
def constFun {d : ℕ} (c : ZMod 2) : F2Fun d := fun _ => c

/-- Hankel entry `m_{i + j}` for `i : Fin na`, `j : Fin nb`. -/
def hankelEntry (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) (i : Fin na) (j : Fin nb) : ZMod 2 :=
  m ⟨i.val + j.val, by omega⟩

private theorem castAdd_ne_natAdd {na nb : ℕ} (i : Fin na) (j : Fin nb) :
    Fin.castAdd nb i ≠ Fin.natAdd na j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private theorem monomialEvalZ2_singleton {d : ℕ} (k : Fin d) (x : Fin d → Bool) :
    monomialEvalZ2 ({k} : Finset (Fin d)) x = boolToZ2 (x k) := by
  simp [monomialEvalZ2]

private theorem monomialEvalZ2_pair {d : ℕ} {a b : Fin d} (hab : a ≠ b) (x : Fin d → Bool) :
    monomialEvalZ2 ({a, b} : Finset (Fin d)) x = boolToZ2 (x a) * boolToZ2 (x b) := by
  simp [monomialEvalZ2, hab]

private theorem monomialEvalZ2_mul {d : ℕ} (S T : Finset (Fin d)) :
    monomialEvalZ2 S * monomialEvalZ2 T = monomialEvalZ2 (S ∪ T) := by
  classical
  funext x
  simp only [Pi.mul_apply, monomialEvalZ2]
  rw [← Finset.prod_union_inter]
  have hsq : (∏ i ∈ S ∩ T, boolToZ2 (x i)) * (∏ i ∈ S ∩ T, boolToZ2 (x i)) =
      ∏ i ∈ S ∩ T, boolToZ2 (x i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => z2_mul_self_m5 _
  have hsub : S ∩ T ⊆ S ∪ T := Finset.inter_subset_left.trans Finset.subset_union_left
  rw [← Finset.prod_sdiff hsub]
  calc (∏ i ∈ (S ∪ T) \ (S ∩ T), boolToZ2 (x i)) * (∏ i ∈ S ∩ T, boolToZ2 (x i)) *
        (∏ i ∈ S ∩ T, boolToZ2 (x i))
      = (∏ i ∈ (S ∪ T) \ (S ∩ T), boolToZ2 (x i)) *
          ((∏ i ∈ S ∩ T, boolToZ2 (x i)) * (∏ i ∈ S ∩ T, boolToZ2 (x i))) := by ring
    _ = (∏ i ∈ (S ∪ T) \ (S ∩ T), boolToZ2 (x i)) * (∏ i ∈ S ∩ T, boolToZ2 (x i)) := by rw [hsq]

private theorem anfCoeffAt_eq_zero_of_mem_polySubspace {k d : ℕ} {S : Finset (Fin k)}
    (hS : d < S.card) {f : F2Fun k} (hf : f ∈ polySubspace k d) :
    anfCoeffAt S f = 0 :=
  LinearMap.mem_ker.mp (((polySubspace_le_ker_iff_kills_f2Degree (anfCoeffAt S)).mpr
    (fun _ hg => anfCoeffAt_eq_zero_of_f2Degree_le hS hg)) hf)

private theorem anfCoeffAt_monomialEvalZ2 {d : ℕ} (S T : Finset (Fin d)) :
    anfCoeffAt S (monomialEvalZ2 T) = if T = S then 1 else 0 := by
  classical
  by_cases hsub : T ⊆ S
  · by_cases heq : T = S
    · subst heq
      simp only [↓reduceIte]
      change ∑ x ∈ f2Cube T, ∏ i ∈ T, boolToZ2 (x i) = 1
      let ind : Fin d → Bool := fun j => decide (j ∈ T)
      have hind_mem : ind ∈ f2Cube T := by
        simp [f2Cube, ind]
      rw [Finset.sum_eq_single ind]
      · refine Finset.prod_eq_one fun i hi => ?_
        simp [ind, hi, boolToZ2]
      · intro x hx hne
        have hex : ∃ i ∈ T, x i = false := by
          by_contra hall
          push Not at hall
          apply hne
          funext j
          by_cases hj : j ∈ T
          · cases hxj : x j
            · exact absurd hxj (hall j hj)
            · simp [ind, hj]
          · have hfalse : x j = false := (Finset.mem_filter.mp hx).2 j hj
            simp [ind, hj, hfalse]
        obtain ⟨i, hi, hxi⟩ := hex
        exact Finset.prod_eq_zero hi (by simp [hxi, boolToZ2])
      · intro hnot; exact absurd hind_mem hnot
    · simp only [heq, ↓reduceIte]
      have hssub : T ⊂ S := lt_of_le_of_ne hsub heq
      obtain ⟨j, hjS, hjT⟩ := Finset.exists_of_ssubset hssub
      have hfun : monomialEvalZ2 T = boolFunToZ2 (f2ToBool (monomialEvalZ2 T)) :=
        (boolFunToZ2_f2ToBool _).symm
      rw [hfun, anfCoeffAt_boolFunToZ2]
      refine f2MonomialCoeff_of_indep _ S hjS fun x => ?_
      apply boolToZ2_inj_m5
      rw [show boolToZ2 (f2ToBool (monomialEvalZ2 T) (Function.update x j false)) =
            monomialEvalZ2 T (Function.update x j false) from
              congrFun (boolFunToZ2_f2ToBool (monomialEvalZ2 T)) _,
          show boolToZ2 (f2ToBool (monomialEvalZ2 T) (Function.update x j true)) =
            monomialEvalZ2 T (Function.update x j true) from
              congrFun (boolFunToZ2_f2ToBool (monomialEvalZ2 T)) _]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := fun h => hjT (h ▸ hi)
      simp [Function.update_of_ne hij]
  · have hne : T ≠ S := fun h => hsub (h ▸ Finset.Subset.refl _)
    simp only [hne, ↓reduceIte]
    obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp hsub
    change ∑ x ∈ f2Cube S, ∏ i ∈ T, boolToZ2 (x i) = 0
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxj : x j = false := (Finset.mem_filter.mp hx).2 j hjS
    exact Finset.prod_eq_zero hjT (by simp [hxj, boolToZ2])

private theorem mulOutFun_eq_sum (na nb : ℕ) (r : Fin (na + nb - 1)) :
    mulOutFun na nb r =
      ∑ i : Fin na, ∑ j : Fin nb,
        (if i.val + j.val = r.val then (1 : ZMod 2) else 0) •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) := by
  funext x
  simp only [mulOutFun, boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [monomialEvalZ2_pair (castAdd_ne_natAdd i j)]
  split_ifs <;> simp

private theorem mulQuadMask_eq_sum (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m =
      ∑ i : Fin na, ∑ j : Fin nb,
        hankelEntry na nb m i j •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) := by
  funext x
  simp only [mulQuadMask, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mulOutFun_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsingle : (∑ r : Fin (na + nb - 1),
      m r * ((if i.val + j.val = r.val then (1 : ZMod 2) else 0) *
        monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) x)) =
      hankelEntry na nb m i j *
        monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) x := by
    rw [Finset.sum_eq_single (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1))]
    · simp [hankelEntry]
    · intro r _ hr
      have hne : i.val + j.val ≠ r.val := fun h => hr (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact hsingle

private theorem linForm_eq_sum {d : ℕ} (w : Fin d → ZMod 2) :
    linForm w = ∑ k : Fin d, w k • monomialEvalZ2 ({k} : Finset (Fin d)) := by
  funext x
  simp [linForm, monomialEvalZ2_singleton]

private theorem linForm_mem_affineSubspace {d : ℕ} (w : Fin d → ZMod 2) :
    linForm w ∈ affineSubspace d := by
  have heq : linForm w = ∑ k : Fin d, w k • (fun x : Fin d → Bool => boolToZ2 (x k)) := by
    funext x; simp [linForm]
  rw [heq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (coord_mem_affineSubspace d k)

private theorem constFun_mem_affineSubspace {d : ℕ} (c : ZMod 2) :
    constFun (d := d) c ∈ affineSubspace d := by
  have heq : constFun (d := d) c = c • (1 : F2Fun d) := by funext x; simp [constFun]
  rw [heq]
  exact Submodule.smul_mem _ _ (one_mem_affineSubspace d)

private theorem affineSubspace_eq_const_add_linForm {d : ℕ} {f : F2Fun d}
    (hf : f ∈ affineSubspace d) :
    ∃ (c : ZMod 2) (w : Fin d → ZMod 2), f = constFun c + linForm w := by
  refine Submodule.span_induction (p := fun u _ => ∃ c w, u = constFun c + linForm w)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨idx, rfl⟩
    refine Fin.cases ?_ ?_ idx
    · refine ⟨1, 0, ?_⟩
      funext x; simp [affineBasis, constFun, linForm]
    · intro k
      refine ⟨0, Pi.single k 1, ?_⟩
      funext x
      simp only [affineBasis, Pi.add_apply, constFun, linForm, zero_add]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
  · exact ⟨0, 0, by funext x; simp [constFun, linForm]⟩
  · rintro u v _ _ ⟨cu, wu, rfl⟩ ⟨cv, wv, rfl⟩
    exact ⟨cu + cv, wu + wv, by
      funext x; simp [constFun, linForm, add_mul, Finset.sum_add_distrib]; ring⟩
  · rintro r u _ ⟨cu, wu, rfl⟩
    exact ⟨r * cu, r • wu, by
      funext x; simp [constFun, linForm, mul_add, Finset.mul_sum, mul_assoc]⟩

private theorem mulQuadMask_mem_polySubspace (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m ∈ polySubspace (na + nb) 2 := by
  rw [mulQuadMask_eq_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (monomialEvalZ2_mem_polySubspace ?_)
  exact (Finset.card_le_two)

private theorem ambientSubspace_mulAsym_le_polySubspace (na nb : ℕ) :
    ambientSubspace (polyMulF2Asym na nb) ≤ polySubspace (na + nb) 2 := by
  apply sup_le (affineSubspace_le_polySubspace (by omega))
  apply Submodule.span_le.mpr
  rintro _ ⟨r, rfl⟩
  have heq : boolFunToZ2 (fun x => polyMulF2Asym na nb x r) = mulQuadMask na nb (Pi.single r 1) := by
    unfold mulQuadMask mulOutFun
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs; simp [Pi.single_eq_of_ne hs]
    · intro h; exact absurd (Finset.mem_univ r) h
  dsimp only
  rw [heq]
  exact mulQuadMask_mem_polySubspace na nb _

private theorem mulQuadMask_mem_ambientSubspace (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m ∈ ambientSubspace (polyMulF2Asym na nb) := by
  unfold mulQuadMask
  refine Submodule.sum_mem _ fun r _ =>
    Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self r)))

private theorem ambientSubspace_mulAsym_decomp {na nb : ℕ} {f : F2Fun (na + nb)}
    (hf : f ∈ ambientSubspace (polyMulF2Asym na nb)) :
    ∃ (m : Fin (na + nb - 1) → ZMod 2) (a : F2Fun (na + nb)),
      a ∈ affineSubspace (na + nb) ∧ f = mulQuadMask na nb m + a := by
  rcases Submodule.mem_sup.mp hf with ⟨a, ha, q, hq, rfl⟩
  have hqm : ∃ m : Fin (na + nb - 1) → ZMod 2, q = mulQuadMask na nb m := by
    refine Submodule.span_induction (p := fun u _ => ∃ m, u = mulQuadMask na nb m) ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨r, rfl⟩
      refine ⟨Pi.single r 1, ?_⟩
      unfold mulQuadMask mulOutFun
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro h; exact absurd (Finset.mem_univ r) h
    · exact ⟨0, by simp [mulQuadMask]⟩
    · rintro u v _ _ ⟨mu, rfl⟩ ⟨mv, rfl⟩
      exact ⟨mu + mv, by simp [mulQuadMask, add_smul, Finset.sum_add_distrib]⟩
    · rintro c u _ ⟨mu, rfl⟩
      exact ⟨c • mu, by simp [mulQuadMask, Finset.smul_sum, smul_smul]⟩
  obtain ⟨m, rfl⟩ := hqm
  exact ⟨m, a, ha, add_comm a _⟩

private theorem mulQuadMask_add (na nb : ℕ) (m₁ m₂ : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m₁ + mulQuadMask na nb m₂ = mulQuadMask na nb (m₁ + m₂) := by
  simp [mulQuadMask, add_smul, Finset.sum_add_distrib]

private theorem mulQuadMask_zero (na nb : ℕ) :
    mulQuadMask na nb 0 = 0 := by
  simp [mulQuadMask]

/-- Exact 4-term bipartite degree-4 ANF formula for `mulQuadMask m₁ * mulQuadMask m₂`. -/
private theorem anfCoeffAt_mulQuadMask_mul_mulQuadMask {na nb : ℕ}
    (m₁ m₂ : Fin (na + nb - 1) → ZMod 2)
    {i₁ i₂ : Fin na} (hi : i₁ ≠ i₂) {j₁ j₂ : Fin nb} (hj : j₁ ≠ j₂) :
    anfCoeffAt ({Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₁, Fin.natAdd na j₂} :
        Finset (Fin (na + nb)))
      (mulQuadMask na nb m₁ * mulQuadMask na nb m₂) =
      hankelEntry na nb m₁ i₁ j₁ * hankelEntry na nb m₂ i₂ j₂ +
      hankelEntry na nb m₁ i₁ j₂ * hankelEntry na nb m₂ i₂ j₁ +
      hankelEntry na nb m₁ i₂ j₁ * hankelEntry na nb m₂ i₁ j₂ +
      hankelEntry na nb m₁ i₂ j₂ * hankelEntry na nb m₂ i₁ j₁ := by
  classical
  set S : Finset (Fin (na + nb)) :=
    {Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₁, Fin.natAdd na j₂}
  have hprod : mulQuadMask na nb m₁ * mulQuadMask na nb m₂ =
      ∑ i : Fin na, ∑ j : Fin nb, ∑ i' : Fin na, ∑ j' : Fin nb,
        (hankelEntry na nb m₁ i j * hankelEntry na nb m₂ i' j') •
          monomialEvalZ2
            ({Fin.castAdd nb i, Fin.natAdd na j, Fin.castAdd nb i', Fin.natAdd na j'} :
              Finset (Fin (na + nb))) := by
    rw [mulQuadMask_eq_sum, mulQuadMask_eq_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [smul_mul_smul_comm, monomialEvalZ2_mul]
    congr 2
    ext k; simp [or_left_comm]
  rw [hprod]
  simp only [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2]
  have heq_iff : ∀ (i i' : Fin na) (j j' : Fin nb),
      ({Fin.castAdd nb i, Fin.natAdd na j, Fin.castAdd nb i', Fin.natAdd na j'} :
        Finset (Fin (na + nb))) = S ↔
      ((i = i₁ ∧ i' = i₂) ∨ (i = i₂ ∧ i' = i₁)) ∧ ((j = j₁ ∧ j' = j₂) ∨ (j = j₂ ∧ j' = j₁)) := by
    intro i i' j j'
    constructor
    · intro h
      have hmem : ∀ x, x ∈ ({Fin.castAdd nb i, Fin.natAdd na j, Fin.castAdd nb i', Fin.natAdd na j'} :
          Finset (Fin (na + nb))) ↔ x ∈ S := fun x => by rw [h]
      have ha1 := (hmem (Fin.castAdd nb i₁)).mpr (by simp [S])
      have ha2 := (hmem (Fin.castAdd nb i₂)).mpr (by simp [S])
      have hb1 := (hmem (Fin.natAdd na j₁)).mpr (by simp [S])
      have hb2 := (hmem (Fin.natAdd na j₂)).mpr (by simp [S])
      simp only [Finset.mem_insert, Finset.mem_singleton, castAdd_ne_natAdd,
        (castAdd_ne_natAdd _ _).symm, Fin.castAdd_inj, Fin.natAdd_inj, or_false, false_or] at ha1 ha2 hb1 hb2
      constructor
      · rcases ha1 with rfl | rfl <;> rcases ha2 with h2 | h2
        · exact absurd h2.symm hi
        · exact Or.inl ⟨rfl, h2.symm⟩
        · exact Or.inr ⟨h2.symm, rfl⟩
        · exact absurd h2.symm hi
      · rcases hb1 with rfl | rfl <;> rcases hb2 with h2 | h2
        · exact absurd h2.symm hj
        · exact Or.inl ⟨rfl, h2.symm⟩
        · exact Or.inr ⟨h2.symm, rfl⟩
        · exact absurd h2.symm hj
    · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        (ext k; simp [S, or_comm, or_left_comm])
  simp_rw [heq_iff]
  have hsum_pair : ∀ (i : Fin na) (j : Fin nb),
      (∑ i' : Fin na, ∑ j' : Fin nb,
        hankelEntry na nb m₁ i j * hankelEntry na nb m₂ i' j' *
          if ((i = i₁ ∧ i' = i₂) ∨ (i = i₂ ∧ i' = i₁)) ∧
             ((j = j₁ ∧ j' = j₂) ∨ (j = j₂ ∧ j' = j₁)) then (1 : ZMod 2) else 0) =
      if i = i₁ ∧ j = j₁ then hankelEntry na nb m₁ i₁ j₁ * hankelEntry na nb m₂ i₂ j₂
      else if i = i₁ ∧ j = j₂ then hankelEntry na nb m₁ i₁ j₂ * hankelEntry na nb m₂ i₂ j₁
      else if i = i₂ ∧ j = j₁ then hankelEntry na nb m₁ i₂ j₁ * hankelEntry na nb m₂ i₁ j₂
      else if i = i₂ ∧ j = j₂ then hankelEntry na nb m₁ i₂ j₂ * hankelEntry na nb m₂ i₁ j₁
      else 0 := by
    intro i j
    by_cases h1 : i = i₁
    · subst h1
      by_cases h2 : j = j₁
      · subst h2
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single i₂]
        · rw [Finset.sum_eq_single j₂]
          · simp
          · intro j' _ hj'; simp [hj, hj']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ => by simp [hi, hi']
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases h3 : j = j₂
        · subst h3
          simp only [h2, and_false, ↓reduceIte, and_self]
          rw [Finset.sum_eq_single i₂]
          · rw [Finset.sum_eq_single j₁]
            · simp
            · intro j' _ hj'; simp [hj']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ => by simp [hi, hi']
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [h2, h3]
    · by_cases h1' : i = i₂
      · subst h1'
        by_cases h2 : j = j₁
        · subst h2
          simp only [h1, false_and, ↓reduceIte, and_self]
          rw [Finset.sum_eq_single i₁]
          · rw [Finset.sum_eq_single j₂]
            · simp
            · intro j' _ hj'; simp [hj, hj']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ => by simp [hi']
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases h3 : j = j₂
          · subst h3
            simp only [h1, h2, false_and, and_false, ↓reduceIte, and_self]
            rw [Finset.sum_eq_single i₁]
            · rw [Finset.sum_eq_single j₁]
              · simp
              · intro j' _ hj'; simp [hj']
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ => by simp [hi']
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [h2, h3]
      · simp [h1, h1']
  simp_rw [hsum_pair]
  rw [Finset.sum_eq_add i₁ i₂ hi]
  · rw [Finset.sum_eq_add j₁ j₂ hj, Finset.sum_eq_add j₁ j₂ hj]
    · simp [hi.symm, hj, hj.symm]; ring
    · rintro j _ ⟨hj1, hj2⟩; simp [hj1, hj2]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
    · rintro j _ ⟨hj1, hj2⟩; simp [hj1, hj2]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
  · rintro i _ ⟨hi1, hi2⟩; refine Finset.sum_eq_zero fun j _ => by simp [hi1, hi2]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Exact 2-term A-side degree-3 ANF formula for `mulQuadMask m * linForm w`. -/
private theorem anfCoeffAt_mulQuadMask_mul_linForm_A {na nb : ℕ}
    (m : Fin (na + nb - 1) → ZMod 2) (w : Fin (na + nb) → ZMod 2)
    {i₁ i₂ : Fin na} (hi : i₁ ≠ i₂) (j₀ : Fin nb) :
    anfCoeffAt ({Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₀} : Finset (Fin (na + nb)))
      (mulQuadMask na nb m * linForm w) =
      hankelEntry na nb m i₁ j₀ * w (Fin.castAdd nb i₂) +
      hankelEntry na nb m i₂ j₀ * w (Fin.castAdd nb i₁) := by
  classical
  set S : Finset (Fin (na + nb)) := {Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₀}
  have hprod : mulQuadMask na nb m * linForm w =
      ∑ i : Fin na, ∑ j : Fin nb, ∑ k : Fin (na + nb),
        (hankelEntry na nb m i j * w k) •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) := by
    rw [mulQuadMask_eq_sum, linForm_eq_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm, monomialEvalZ2_mul]
    congr 2; ext t; simp [or_comm, or_left_comm]
  rw [hprod]
  simp only [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2]
  have heq_iff : ∀ (i : Fin na) (j : Fin nb) (k : Fin (na + nb)),
      ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) = S ↔
      j = j₀ ∧ ((i = i₁ ∧ k = Fin.castAdd nb i₂) ∨ (i = i₂ ∧ k = Fin.castAdd nb i₁)) := by
    intro i j k
    constructor
    · intro h
      have hmem : ∀ x, x ∈ ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) ↔ x ∈ S :=
        fun x => by rw [h]
      have ha1 := (hmem (Fin.castAdd nb i₁)).mpr (by simp [S])
      have ha2 := (hmem (Fin.castAdd nb i₂)).mpr (by simp [S])
      have hja : j = j₀ := by
        have hmemj := (hmem (Fin.natAdd na j)).mp (by simp)
        simp only [S, Finset.mem_insert, Finset.mem_singleton, (castAdd_ne_natAdd _ _).symm,
          false_or] at hmemj
        exact Fin.ext (by have := congrArg Fin.val hmemj; simp at this; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, castAdd_ne_natAdd,
        Fin.castAdd_inj, false_or] at ha1 ha2
      refine ⟨hja, ?_⟩
      rcases ha1 with rfl | hk1
      · rcases ha2 with h12 | hk2
        · exact absurd h12.symm hi
        · exact Or.inl ⟨rfl, hk2.symm⟩
      · rcases ha2 with rfl | hk2
        · exact Or.inr ⟨rfl, hk1.symm⟩
        · exact absurd (Fin.castAdd_inj.mp (hk1.trans hk2.symm)) hi
    · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> (ext t; simp [S, or_comm, or_left_comm])
  simp_rw [heq_iff]
  rw [Finset.sum_eq_add i₁ i₂ hi]
  · rw [Finset.sum_eq_single j₀, Finset.sum_eq_single j₀]
    · rw [Finset.sum_eq_single (Fin.castAdd nb i₂), Finset.sum_eq_single (Fin.castAdd nb i₁)]
      · simp
      · intro k _ hk; simp [hi.symm, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hi, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ => by simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ => by simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro i _ ⟨hi1, hi2⟩; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [hi1, hi2]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Exact 2-term B-side degree-3 ANF formula for `mulQuadMask m * linForm w`. -/
private theorem anfCoeffAt_mulQuadMask_mul_linForm_B {na nb : ℕ}
    (m : Fin (na + nb - 1) → ZMod 2) (w : Fin (na + nb) → ZMod 2)
    (i₀ : Fin na) {j₁ j₂ : Fin nb} (hj : j₁ ≠ j₂) :
    anfCoeffAt ({Fin.castAdd nb i₀, Fin.natAdd na j₁, Fin.natAdd na j₂} : Finset (Fin (na + nb)))
      (mulQuadMask na nb m * linForm w) =
      hankelEntry na nb m i₀ j₁ * w (Fin.natAdd na j₂) +
      hankelEntry na nb m i₀ j₂ * w (Fin.natAdd na j₁) := by
  classical
  set S : Finset (Fin (na + nb)) := {Fin.castAdd nb i₀, Fin.natAdd na j₁, Fin.natAdd na j₂}
  have hprod : mulQuadMask na nb m * linForm w =
      ∑ i : Fin na, ∑ j : Fin nb, ∑ k : Fin (na + nb),
        (hankelEntry na nb m i j * w k) •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) := by
    rw [mulQuadMask_eq_sum, linForm_eq_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm, monomialEvalZ2_mul]
    congr 2; ext t; simp [or_comm, or_left_comm]
  rw [hprod]
  simp only [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2]
  have heq_iff : ∀ (i : Fin na) (j : Fin nb) (k : Fin (na + nb)),
      ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) = S ↔
      i = i₀ ∧ ((j = j₁ ∧ k = Fin.natAdd na j₂) ∨ (j = j₂ ∧ k = Fin.natAdd na j₁)) := by
    intro i j k
    constructor
    · intro h
      have hmem : ∀ x, x ∈ ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) ↔ x ∈ S :=
        fun x => by rw [h]
      have hb1 := (hmem (Fin.natAdd na j₁)).mpr (by simp [S])
      have hb2 := (hmem (Fin.natAdd na j₂)).mpr (by simp [S])
      have hia : i = i₀ := by
        have hmemi := (hmem (Fin.castAdd nb i)).mp (by simp)
        simp only [S, Finset.mem_insert, Finset.mem_singleton, castAdd_ne_natAdd,
          or_false, Fin.castAdd_inj] at hmemi
        exact hmemi
      have hnat_inj : ∀ {x y : Fin nb}, Fin.natAdd na x = Fin.natAdd na y → x = y := fun h =>
        Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton,
        (castAdd_ne_natAdd _ _).symm, false_or] at hb1 hb2
      refine ⟨hia, ?_⟩
      rcases hb1 with hb1' | hk1
      · have rfl1 := hnat_inj hb1'; subst rfl1
        rcases hb2 with hb2' | hk2
        · exact absurd (hnat_inj hb2').symm hj
        · exact Or.inl ⟨rfl, hk2.symm⟩
      · rcases hb2 with hb2' | hk2
        · have rfl2 := hnat_inj hb2'; subst rfl2
          exact Or.inr ⟨rfl, hk1.symm⟩
        · exact absurd (hnat_inj (hk1.trans hk2.symm)) hj
    · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> (ext t; simp [S, or_comm])
  simp_rw [heq_iff]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_add j₁ j₂ hj]
    · rw [Finset.sum_eq_single (Fin.natAdd na j₂), Finset.sum_eq_single (Fin.natAdd na j₁)]
      · simp
      · intro k _ hk; simp [hj.symm, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hj, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro j _ ⟨hj1, hj2⟩; refine Finset.sum_eq_zero fun k _ => by simp [hj1, hj2]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Pure-Algebraic Rank-1 Lemma (`mul_rank1_of_deg3_mul_lin_zero`):**
If `mulQuadMask na nb m * linForm w ∈ polySubspace (na + nb) 2` for some nonzero `w ≠ 0`, then
EVERY `2×2` Hankel minor of `m` vanishes! -/
private theorem mul_rank1_of_deg3_mul_lin_zero {na nb : ℕ}
    (m : Fin (na + nb - 1) → ZMod 2) (w : Fin (na + nb) → ZMod 2) (hw : w ≠ 0)
    (hdeg2 : mulQuadMask na nb m * linForm w ∈ polySubspace (na + nb) 2)
    (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb) :
    hankelEntry na nb m i₁ j₁ * hankelEntry na nb m i₂ j₂ +
    hankelEntry na nb m i₁ j₂ * hankelEntry na nb m i₂ j₁ = 0 := by
  by_cases hi : i₁ = i₂
  · subst hi; rw [mul_comm (hankelEntry na nb m i₁ j₁)]; exact z2_add_self_m5 _
  by_cases hj : j₁ = j₂
  · subst hj; exact z2_add_self_m5 _
  have hA : ∀ (a b : Fin na) (j : Fin nb),
      hankelEntry na nb m a j * w (Fin.castAdd nb b) =
      hankelEntry na nb m b j * w (Fin.castAdd nb a) := by
    intro a b j
    by_cases hab : a = b
    · subst hab; rfl
    · have hcard : 2 < ({Fin.castAdd nb a, Fin.castAdd nb b, Fin.natAdd na j} :
          Finset (Fin (na + nb))).card := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · omega
        · simp [castAdd_ne_natAdd]
        · simp [hab, castAdd_ne_natAdd, Fin.castAdd_inj]
      have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hdeg2
      rw [anfCoeffAt_mulQuadMask_mul_linForm_A m w hab j] at h0
      have hadd := congrArg (· + hankelEntry na nb m b j * w (Fin.castAdd nb a)) h0
      simpa [add_assoc, z2_add_self_m5] using hadd
  have hB : ∀ (i : Fin na) (a b : Fin nb),
      hankelEntry na nb m i a * w (Fin.natAdd na b) =
      hankelEntry na nb m i b * w (Fin.natAdd na a) := by
    intro i a b
    by_cases hab : a = b
    · subst hab; rfl
    · have hcard : 2 < ({Fin.castAdd nb i, Fin.natAdd na a, Fin.natAdd na b} :
          Finset (Fin (na + nb))).card := by
        have hnat_ne : Fin.natAdd na a ≠ Fin.natAdd na b := fun h =>
          hab (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · omega
        · simp [hnat_ne]
        · simp [castAdd_ne_natAdd]
      have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hdeg2
      rw [anfCoeffAt_mulQuadMask_mul_linForm_B m w i hab] at h0
      have hadd := congrArg (· + hankelEntry na nb m i b * w (Fin.natAdd na a)) h0
      simpa [add_assoc, z2_add_self_m5] using hadd
  have hex : ∃ k : Fin (na + nb), w k = 1 := by
    by_contra hall
    push Not at hall
    apply hw; funext k
    rcases z2_eq_zero_or_one (w k) with h0 | h1
    · exact h0
    · exact absurd h1 (hall k)
  obtain ⟨k, hk⟩ := hex
  by_cases hlt : k.val < na
  · let i₀ : Fin na := ⟨k.val, hlt⟩
    have hkeq : k = Fin.castAdd nb i₀ := Fin.ext rfl
    have hk' : w (Fin.castAdd nb i₀) = 1 := hkeq ▸ hk
    have e1 := hA i₁ i₀ j₁; rw [hk', mul_one] at e1
    have e2 := hA i₂ i₀ j₂; rw [hk', mul_one] at e2
    have e3 := hA i₁ i₀ j₂; rw [hk', mul_one] at e3
    have e4 := hA i₂ i₀ j₁; rw [hk', mul_one] at e4
    rw [e1, e2, e3, e4]
    have hcomm : hankelEntry na nb m i₀ j₁ * w (Fin.castAdd nb i₁) *
        (hankelEntry na nb m i₀ j₂ * w (Fin.castAdd nb i₂)) =
        hankelEntry na nb m i₀ j₂ * w (Fin.castAdd nb i₁) *
        (hankelEntry na nb m i₀ j₁ * w (Fin.castAdd nb i₂)) := by ring
    rw [hcomm]; exact z2_add_self_m5 _
  · let j₀ : Fin nb := ⟨k.val - na, by omega⟩
    have hkeq : k = Fin.natAdd na j₀ := Fin.ext (by simp [j₀]; omega)
    have hk' : w (Fin.natAdd na j₀) = 1 := hkeq ▸ hk
    have e1 := hB i₁ j₁ j₀; rw [hk', mul_one] at e1
    have e2 := hB i₂ j₂ j₀; rw [hk', mul_one] at e2
    have e3 := hB i₁ j₂ j₀; rw [hk', mul_one] at e3
    have e4 := hB i₂ j₁ j₀; rw [hk', mul_one] at e4
    rw [e1, e2, e3, e4]
    have hcomm : hankelEntry na nb m i₁ j₀ * w (Fin.natAdd na j₁) *
        (hankelEntry na nb m i₂ j₀ * w (Fin.natAdd na j₂)) =
        hankelEntry na nb m i₁ j₀ * w (Fin.natAdd na j₂) *
        (hankelEntry na nb m i₂ j₀ * w (Fin.natAdd na j₁)) := by ring
    rw [hcomm]; exact z2_add_self_m5 _

/-- Exact `d × d` alternating matrix `(parallelogramFunctional i j f)` of `f : F2Fun d`. -/
def altMat {d : ℕ} (f : F2Fun d) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun i j => SecpBeyond256MCFloor.parallelogramFunctional i j f

/-- Column space of a `d × d` matrix over `ZMod 2`. -/
def colSpace {d : ℕ} (M : Matrix (Fin d) (Fin d) (ZMod 2)) : Submodule (ZMod 2) (Fin d → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun j : Fin d => fun i : Fin d => M i j)

/-- Rank bound predicate `finrank (colSpace M) ≤ k`. -/
def HasAltRankLe {d : ℕ} (k : ℕ) (M : Matrix (Fin d) (Fin d) (ZMod 2)) : Prop :=
  Module.finrank (ZMod 2) (colSpace M) ≤ k

private theorem altMat_add {d : ℕ} (f g : F2Fun d) :
    altMat (f + g) = altMat f + altMat g := by
  ext i j; simp [altMat]

private theorem altMat_smul {d : ℕ} (c : ZMod 2) (f : F2Fun d) :
    altMat (c • f) = c • altMat f := by
  ext i j; simp [altMat]

private theorem altMat_eq_zero_of_affine {d : ℕ} {a : F2Fun d} (ha : a ∈ affineSubspace d) :
    altMat a = 0 := by
  ext i j
  exact parallelogramFunctional_eq_zero_of_affine i j ha

private theorem altMat_symm {d : ℕ} (f : F2Fun d) (i j : Fin d) :
    altMat f i j = altMat f j i := by
  simp only [altMat, Matrix.of_apply, SecpBeyond256MCFloor.parallelogramFunctional,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hbv : basisVec2 i j = basisVec2 j i := by
    funext k; simp [basisVec2, Bool.xor_comm]
  rw [hbv]; ring

private theorem parallelogramFunctional_monomialPair {d : ℕ} {p q : Fin d} (hpq : p ≠ q)
    (a b : Fin d) :
    SecpBeyond256MCFloor.parallelogramFunctional a b
      (monomialEvalZ2 ({p, q} : Finset (Fin d))) =
      if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0 := by
  simp only [SecpBeyond256MCFloor.parallelogramFunctional, LinearMap.coe_mk, AddHom.coe_mk,
    monomialEvalZ2_pair hpq, basisVec, basisVec2]
  by_cases hpa : p = a <;> by_cases hqa : q = a <;> by_cases hpb : p = b <;> by_cases hqb : q = b
  all_goals
    try subst hpa
    try subst hqa
    try subst hpb
    try subst hqb
    try exact absurd rfl hpq
  all_goals
    simp_all [Ne.symm, boolToZ2]

private theorem altMat_mulQuadMask_AA {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (i₁ i₂ : Fin na) :
    altMat (mulQuadMask na nb m) (Fin.castAdd nb i₁) (Fin.castAdd nb i₂) = 0 := by
  simp only [altMat, Matrix.of_apply, mulQuadMask_eq_sum, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i j)]
  simp [castAdd_ne_natAdd]

private theorem altMat_mulQuadMask_BB {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (j₁ j₂ : Fin nb) :
    altMat (mulQuadMask na nb m) (Fin.natAdd na j₁) (Fin.natAdd na j₂) = 0 := by
  simp only [altMat, Matrix.of_apply, mulQuadMask_eq_sum, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i j)]
  simp [(castAdd_ne_natAdd _ _).symm]

private theorem altMat_mulQuadMask_AB {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (i₀ : Fin na) (j₀ : Fin nb) :
    altMat (mulQuadMask na nb m) (Fin.castAdd nb i₀) (Fin.natAdd na j₀) =
      hankelEntry na nb m i₀ j₀ := by
  simp only [altMat, Matrix.of_apply, mulQuadMask_eq_sum, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i₀ j₀)]
      simp
    · intro j _ hj
      rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i₀ j)]
      simp [hj.symm, castAdd_ne_natAdd]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i j)]
    simp [hi.symm, castAdd_ne_natAdd]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem altMat_mulQuadMask_BA {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (j₀ : Fin nb) (i₀ : Fin na) :
    altMat (mulQuadMask na nb m) (Fin.natAdd na j₀) (Fin.castAdd nb i₀) =
      hankelEntry na nb m i₀ j₀ := by
  rw [altMat_symm, altMat_mulQuadMask_AB]

private theorem ambientSubspace_mulAsym_finrank {na nb : ℕ} (hna : 1 ≤ na) (hnb : 1 ≤ nb) :
    Module.finrank (ZMod 2) (ambientSubspace (polyMulF2Asym na nb)) =
      (na + nb) + 1 + (na + nb - 1) := by
  let V := (Fin (na + nb - 1) → ZMod 2) × ZMod 2 × (Fin (na + nb) → ZMod 2)
  let φ : V →ₗ[ZMod 2] ambientSubspace (polyMulF2Asym na nb) :=
    { toFun := fun p =>
        ⟨mulQuadMask na nb p.1 + constFun p.2.1 + linForm p.2.2,
          Submodule.add_mem _ (Submodule.add_mem _ (mulQuadMask_mem_ambientSubspace na nb p.1)
            (Submodule.mem_sup_left (constFun_mem_affineSubspace p.2.1)))
            (Submodule.mem_sup_left (linForm_mem_affineSubspace p.2.2))⟩
      map_add' := fun p q => by
        apply Subtype.ext
        funext x
        change (mulQuadMask na nb (p.1 + q.1) + constFun (d := na + nb) (p.2.1 + q.2.1) + linForm (p.2.2 + q.2.2)) x =
          (mulQuadMask na nb p.1 + constFun (d := na + nb) p.2.1 + linForm p.2.2) x +
          (mulQuadMask na nb q.1 + constFun (d := na + nb) q.2.1 + linForm q.2.2) x
        simp only [Pi.add_apply, mulQuadMask, constFun, linForm, add_smul, add_mul,
          Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r p => by
        apply Subtype.ext
        funext x
        change (mulQuadMask na nb (r • p.1) + constFun (d := na + nb) (r * p.2.1) + linForm (r • p.2.2)) x =
          r * (mulQuadMask na nb p.1 + constFun (d := na + nb) p.2.1 + linForm p.2.2) x
        simp only [Pi.add_apply, mulQuadMask, constFun, linForm, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc] }
  have hbij : Function.Bijective φ := by
    constructor
    · intro p q hpq
      have hfun : mulQuadMask na nb (p.1 + q.1) + constFun (d := na + nb) (p.2.1 + q.2.1) +
          linForm (p.2.2 + q.2.2) = 0 := by
        have hval := congrArg Subtype.val hpq
        funext x
        have hx : (mulQuadMask na nb p.1 + constFun (d := na + nb) p.2.1 + linForm p.2.2) x =
            (mulQuadMask na nb q.1 + constFun (d := na + nb) q.2.1 + linForm q.2.2) x := congrFun hval x
        have hadd := congrArg (· + (mulQuadMask na nb q.1 + constFun (d := na + nb) q.2.1 + linForm q.2.2) x) hx
        rw [z2_add_self_m5] at hadd
        simp only [Pi.add_apply, mulQuadMask, constFun, linForm, add_smul, add_mul,
          Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hadd ⊢
        rw [← hadd]; ring
      have hm : p.1 + q.1 = 0 := by
        funext r
        have hpair : ∃ (i : Fin na) (j : Fin nb), i.val + j.val = r.val := by
          by_cases hlt : r.val < nb
          · exact ⟨⟨0, by omega⟩, ⟨r.val, hlt⟩, by simp⟩
          · exact ⟨⟨r.val - (nb - 1), by have := r.isLt; omega⟩, ⟨nb - 1, by omega⟩, by simp only []; omega⟩
        obtain ⟨i, j, hij⟩ := hpair
        have halt := congrArg (fun f => altMat f (Fin.castAdd nb i) (Fin.natAdd na j)) hfun
        rw [altMat_add, altMat_add, altMat_eq_zero_of_affine (constFun_mem_affineSubspace _),
          altMat_eq_zero_of_affine (linForm_mem_affineSubspace _)] at halt
        simp only [Matrix.add_apply, Matrix.zero_apply, add_zero, altMat_mulQuadMask_AB,
          hankelEntry] at halt
        have hreq : (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1)) = r := Fin.ext hij
        rw [hreq] at halt
        simpa [altMat] using halt
      rw [hm, mulQuadMask_zero, zero_add] at hfun
      have hc : p.2.1 + q.2.1 = 0 := by
        have h0 := congrFun hfun (fun _ => false)
        simpa [constFun, linForm, boolToZ2] using h0
      rw [hc] at hfun
      have hw : p.2.2 + q.2.2 = 0 := by
        funext k
        have hk := congrFun hfun (basisVec k)
        simp only [Pi.add_apply, constFun, linForm, zero_add, Pi.zero_apply, basisVec] at hk
        rw [Finset.sum_eq_single k] at hk
        · simpa [boolToZ2] using hk
        · intro j _ hjk; simp [hjk, boolToZ2]
        · intro h; exact absurd (Finset.mem_univ k) h
      have h1 : p.1 = q.1 := by
        funext r
        have := congrFun hm r
        have hadd := congrArg (· + q.1 r) this
        simpa [add_assoc, z2_add_self_m5] using hadd
      have h2 : p.2.1 = q.2.1 := by
        have hadd := congrArg (· + q.2.1) hc
        simpa [add_assoc, z2_add_self_m5] using hadd
      have h3 : p.2.2 = q.2.2 := by
        funext k
        have := congrFun hw k
        have hadd := congrArg (· + q.2.2 k) this
        simpa [add_assoc, z2_add_self_m5] using hadd
      exact Prod.ext h1 (Prod.ext h2 h3)
    · rintro ⟨f, hf⟩
      obtain ⟨m, a, ha, rfl⟩ := ambientSubspace_mulAsym_decomp hf
      obtain ⟨c, w, rfl⟩ := affineSubspace_eq_const_add_linForm ha
      exact ⟨(m, c, w), by apply Subtype.ext; simp [φ, add_assoc]⟩
  have heq := (LinearEquiv.ofBijective φ hbij).finrank_eq
  rw [← heq]
  simp only [V, Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_fin]
  omega

private theorem colSpace_add_le {d : ℕ} (M N : Matrix (Fin d) (Fin d) (ZMod 2)) :
    colSpace (M + N) ≤ colSpace M ⊔ colSpace N := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hcol : (fun i : Fin d => (M + N) i j) = (fun i => M i j) + (fun i => N i j) := rfl
  dsimp only
  rw [SetLike.mem_coe, hcol]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self j)))
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self j)))

private theorem hasAltRankLe_add {d k₁ k₂ : ℕ} {M N : Matrix (Fin d) (Fin d) (ZMod 2)}
    (h1 : HasAltRankLe k₁ M) (h2 : HasAltRankLe k₂ N) :
    HasAltRankLe (k₁ + k₂) (M + N) := by
  unfold HasAltRankLe at h1 h2 ⊢
  have hle := Submodule.finrank_mono (colSpace_add_le M N)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (colSpace M) (colSpace N)
  omega

private theorem colSpace_altMat_aff_mul_aff {d : ℕ} {a b : F2Fun d}
    (ha : a ∈ affineSubspace d) (hb : b ∈ affineSubspace d) :
    colSpace (altMat (a * b)) ≤
      Submodule.span (ZMod 2)
        ({fun i => a (basisVec i) + a (fun _ => false),
          fun i => b (basisVec i) + b (fun _ => false)} : Set (Fin d → ZMod 2)) := by
  set va : Fin d → ZMod 2 := fun i => a (basisVec i) + a (fun _ => false)
  set vb : Fin d → ZMod 2 := fun i => b (basisVec i) + b (fun _ => false)
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hcol : (fun i : Fin d => altMat (a * b) i j) = vb j • va + va j • vb := by
    funext i
    simp only [altMat, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, va, vb,
      parallelogramFunctional_aff_mul_aff i j ha hb]
    ring
  dsimp only
  rw [SetLike.mem_coe, hcol]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private theorem hasAltRankLe_aff_mul_aff {d : ℕ} {a b : F2Fun d}
    (ha : a ∈ affineSubspace d) (hb : b ∈ affineSubspace d) :
    HasAltRankLe 2 (altMat (a * b)) := by
  unfold HasAltRankLe
  have hle := Submodule.finrank_mono (colSpace_altMat_aff_mul_aff ha hb)
  set va : Fin d → ZMod 2 := fun i => a (basisVec i) + a (fun _ => false)
  set vb : Fin d → ZMod 2 := fun i => b (basisVec i) + b (fun _ => false)
  have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({va, vb} : Set (Fin d → ZMod 2))) ≤ 2 := by
    have hrange : ({va, vb} : Set (Fin d → ZMod 2)) = Set.range ![va, vb] := by
      ext v; simp; tauto
    rw [hrange]
    exact finrank_span_range_le_m5 ![va, vb]
  exact hle.trans h2

private theorem finrank_colSpace_ge_of_submatrix_det_ne_zero {d : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin d) (Fin d) (ZMod 2)) (r c : ι → Fin d)
    (hdet : (M.submatrix r c).det ≠ 0) :
    Fintype.card ι ≤ Module.finrank (ZMod 2) (colSpace M) := by
  let cols : ι → Fin d → ZMod 2 := fun j i => M i (c j)
  have hli : LinearIndependent (ZMod 2) cols := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hmul : (M.submatrix r c) *ᵥ α = 0 := by
      funext u
      have hu := congrFun hα (r u)
      simpa [Matrix.mulVec, dotProduct, cols, Matrix.submatrix_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using hu
    have hisUnit : IsUnit (M.submatrix r c).det := isUnit_iff_ne_zero.mpr hdet
    have hinv : (M.submatrix r c)⁻¹ *ᵥ ((M.submatrix r c) *ᵥ α) = α := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hisUnit, Matrix.one_mulVec]
    rw [hmul, Matrix.mulVec_zero] at hinv
    intro i; exact congrFun hinv.symm i
  have hspan_le : Submodule.span (ZMod 2) (Set.range cols) ≤ colSpace M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨c j, rfl⟩
  have hcard : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range cols)) = Fintype.card ι :=
    finrank_span_eq_card hli
  rw [← hcard]
  exact Submodule.finrank_mono hspan_le

private theorem finrank_colSpace_altMat_ge_of_hankel_det_ne_zero {na nb k : ℕ}
    (m : Fin (na + nb - 1) → ZMod 2) (rs : Fin k → Fin na) (cs : Fin k → Fin nb)
    (hdet : (Matrix.of fun u v : Fin k => hankelEntry na nb m (rs u) (cs v)).det ≠ 0) :
    2 * k ≤ Module.finrank (ZMod 2) (colSpace (altMat (mulQuadMask na nb m))) := by
  let H : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun u v => hankelEntry na nb m (rs u) (cs v)
  let idx : Fin k ⊕ Fin k → Fin (na + nb) := Sum.elim (Fin.castAdd nb ∘ rs) (Fin.natAdd na ∘ cs)
  have hsub : (altMat (mulQuadMask na nb m)).submatrix idx idx = Matrix.fromBlocks 0 H Hᵀ 0 := by
    ext x y
    cases x <;> cases y <;>
      simp [idx, H, Matrix.submatrix_apply, Matrix.fromBlocks, altMat_mulQuadMask_AA,
        altMat_mulQuadMask_BB, altMat_mulQuadMask_AB, altMat_mulQuadMask_BA]
  have hswap : ((altMat (mulQuadMask na nb m)).submatrix idx idx).submatrix
      (Equiv.sumComm (Fin k) (Fin k)) id = Matrix.fromBlocks Hᵀ 0 0 H := by
    rw [hsub]
    ext x y
    cases x <;> cases y <;> simp [Matrix.submatrix_apply, Matrix.fromBlocks]
  have hdet_swap :
      (((altMat (mulQuadMask na nb m)).submatrix idx idx).submatrix
        (Equiv.sumComm (Fin k) (Fin k)) id).det ≠ 0 := by
    rw [hswap, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose]
    exact mul_ne_zero hdet hdet
  have hdet_full : ((altMat (mulQuadMask na nb m)).submatrix idx idx).det ≠ 0 := by
    intro h0
    rw [Matrix.det_permute (Equiv.sumComm (Fin k) (Fin k)), h0, mul_zero] at hdet_swap
    exact hdet_swap rfl
  have hge := finrank_colSpace_ge_of_submatrix_det_ne_zero (altMat (mulQuadMask na nb m)) idx idx hdet_full
  have hcard : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by simp; omega
  rwa [hcard] at hge

private theorem dotProduct_eq_zero_of_mem_colSpace_altMat {d : ℕ} (f : F2Fun d)
    {v w : Fin d → ZMod 2} (hv : v ∈ colSpace (altMat f)) (hw : altMat f *ᵥ w = 0) :
    dotProduct v w = 0 := by
  refine Submodule.span_induction (p := fun u _ => dotProduct u w = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j, rfl⟩
    have hj := congrFun hw j
    simpa [dotProduct, Matrix.mulVec, altMat_symm f] using hj
  · simp [dotProduct]
  · intro u₁ u₂ _ _ h1 h2; rw [add_dotProduct, h1, h2, add_zero]
  · intro r u _ hu; rw [smul_dotProduct, hu, smul_zero]

private theorem colSpace_le_of_add_eq_rk4 {d : ℕ} {M N₁ N₂ : Matrix (Fin d) (Fin d) (ZMod 2)}
    (heq : M = N₁ + N₂) (hM : 4 ≤ Module.finrank (ZMod 2) (colSpace M))
    (h1 : HasAltRankLe 2 N₁) (h2 : HasAltRankLe 2 N₂) :
    colSpace N₂ ≤ colSpace M := by
  have hle : colSpace M ≤ colSpace N₁ ⊔ colSpace N₂ := by
    rw [heq]; exact colSpace_add_le N₁ N₂
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (colSpace N₁) (colSpace N₂)
  unfold HasAltRankLe at h1 h2
  have hEq : colSpace M = colSpace N₁ ⊔ colSpace N₂ :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [hEq]
  exact le_sup_right

private theorem mem_colSpace_and_ne_zero_of_eq_sum_two_prods {d : ℕ} {f : F2Fun d}
    {m a b c : Fin d → ZMod 2}
    (heq : altMat f = altMat (linForm m * linForm a + linForm b * linForm c))
    (hM : 4 ≤ Module.finrank (ZMod 2) (colSpace (altMat f))) :
    m ≠ 0 ∧ m ∈ colSpace (altMat f) := by
  have hlinVec : ∀ (w : Fin d → ZMod 2),
      (fun i => linForm w (basisVec i) + linForm w (fun _ => false)) = w := by
    intro w; funext i
    simp only [linForm, basisVec, boolToZ2]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hle1 : colSpace (altMat (linForm m * linForm a)) ≤ Submodule.span (ZMod 2) ({m, a} : Set _) := by
    simpa [hlinVec] using colSpace_altMat_aff_mul_aff
      (linForm_mem_affineSubspace m) (linForm_mem_affineSubspace a)
  have hle2 : colSpace (altMat (linForm b * linForm c)) ≤ Submodule.span (ZMod 2) ({b, c} : Set _) := by
    simpa [hlinVec] using colSpace_altMat_aff_mul_aff
      (linForm_mem_affineSubspace b) (linForm_mem_affineSubspace c)
  have hle : colSpace (altMat f) ≤ Submodule.span (ZMod 2) ({m, a, b, c} : Set _) := by
    rw [heq, altMat_add]
    refine (colSpace_add_le _ _).trans (sup_le ?_ ?_)
    · exact hle1.trans (Submodule.span_mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto))
    · exact hle2.trans (Submodule.span_mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto))
  have h4 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({m, a, b, c} : Set _)) ≤ 4 := by
    have hrange : ({m, a, b, c} : Set (Fin d → ZMod 2)) = Set.range ![m, a, b, c] := by
      ext v; simp; tauto
    rw [hrange]
    exact finrank_span_range_le_m5 ![m, a, b, c]
  have hEq : colSpace (altMat f) = Submodule.span (ZMod 2) ({m, a, b, c} : Set _) :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  refine ⟨?_, ?_⟩
  · intro hm0
    have h3 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({m, a, b, c} : Set _)) ≤ 3 := by
      have hsub : Submodule.span (ZMod 2) ({m, a, b, c} : Set _) ≤
          Submodule.span (ZMod 2) ({a, b, c} : Set _) := by
        apply Submodule.span_le.mpr
        rintro x (rfl | rfl | rfl | rfl)
        · rw [hm0]; exact Submodule.zero_mem _
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
      have hrange3 : ({a, b, c} : Set (Fin d → ZMod 2)) = Set.range ![a, b, c] := by
        ext v; simp; tauto
      exact (Submodule.finrank_mono hsub).trans (by rw [hrange3]; exact finrank_span_range_le_m5 ![a, b, c])
    rw [hEq] at hM; omega
  · rw [hEq]
    exact Submodule.subset_span (by simp)

/-! ### 1.3 Rational-Place Geometry (`Q*`, `Q₆`) & Unified 1-Slack Engine (`mulAsym_mc_ge_r1_add_two`) -/

/-- The 3 rational-place evaluation masks `C(0), C(∞), C(1)` in `Fin (na + nb - 1) → ZMod 2`. -/
def placeMaskC (na nb : ℕ) (p : Fin 3) : Fin (na + nb - 1) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun r => if r.val = 0 then 1 else 0
  | ⟨1, _⟩ => fun r => if r.val = na + nb - 2 then 1 else 0
  | ⟨2, _⟩ => fun _ => 1

/-- The 3 rational-place Hasse-derivative masks `C'(0), C'(∞), C'(1)` in `Fin (na + nb - 1) → ZMod 2`. -/
def placeMaskCp (na nb : ℕ) (p : Fin 3) : Fin (na + nb - 1) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun r => if r.val = 1 then 1 else 0
  | ⟨1, _⟩ => fun r => if r.val = na + nb - 3 then 1 else 0
  | ⟨2, _⟩ => fun r => if r.val % 2 = 1 then 1 else 0

/-- Linear combination in the 3-dim rational-place space `Q*`. -/
def qStarMask (na nb : ℕ) (α : Fin 3 → ZMod 2) : Fin (na + nb - 1) → ZMod 2 :=
  ∑ p : Fin 3, α p • placeMaskC na nb p

/-- Linear combination in the 3-dim Hasse-derivative space `Q' = span{C'(p)}`. -/
def qCpMask (na nb : ℕ) (β : Fin 3 → ZMod 2) : Fin (na + nb - 1) → ZMod 2 :=
  ∑ p : Fin 3, β p • placeMaskCp na nb p

/-- Linear combination in the 6-dim double-rational space `Q₆ = span{C(p), C'(p)}`. -/
def q6Mask (na nb : ℕ) (α β : Fin 3 → ZMod 2) : Fin (na + nb - 1) → ZMod 2 :=
  (∑ p : Fin 3, α p • placeMaskC na nb p) + (∑ p : Fin 3, β p • placeMaskCp na nb p)

/-- Rational-place linear forms `a_p, b_p, a'_p, b'_p` (`p ∈ {0, ∞, 1}`) on `Fin (na + nb)`. -/
def placeVecA (na nb : ℕ) (p : Fin 3) : Fin (na + nb) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun k => if k.val = 0 then 1 else 0
  | ⟨1, _⟩ => fun k => if k.val = na - 1 then 1 else 0
  | ⟨2, _⟩ => fun k => if k.val < na then 1 else 0

def placeVecB (na nb : ℕ) (p : Fin 3) : Fin (na + nb) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun k => if k.val = na then 1 else 0
  | ⟨1, _⟩ => fun k => if k.val = na + nb - 1 then 1 else 0
  | ⟨2, _⟩ => fun k => if na ≤ k.val then 1 else 0

def placeVecAp (na nb : ℕ) (p : Fin 3) : Fin (na + nb) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun k => if k.val = 1 then 1 else 0
  | ⟨1, _⟩ => fun k => if k.val = na - 2 then 1 else 0
  | ⟨2, _⟩ => fun k => if k.val < na ∧ k.val % 2 = 1 then 1 else 0

def placeVecBp (na nb : ℕ) (p : Fin 3) : Fin (na + nb) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun k => if k.val = na + 1 then 1 else 0
  | ⟨1, _⟩ => fun k => if k.val = na + nb - 2 then 1 else 0
  | ⟨2, _⟩ => fun k => if na ≤ k.val ∧ (k.val - na) % 2 = 1 then 1 else 0

/-- Rational subspace `V* = Aff ⊔ Q*` inside `F2Fun (na + nb)`. -/
def VstarSubspace (na nb : ℕ) : Submodule (ZMod 2) (F2Fun (na + nb)) :=
  affineSubspace (na + nb) ⊔
    Submodule.span (ZMod 2) (Set.range fun p : Fin 3 => mulQuadMask na nb (placeMaskC na nb p))

/-- Double-rational subspace `V₆ = Aff ⊔ Q₆` inside `F2Fun (na + nb)`. -/
def V6Subspace (na nb : ℕ) : Submodule (ZMod 2) (F2Fun (na + nb)) :=
  VstarSubspace na nb ⊔
    Submodule.span (ZMod 2) (Set.range fun p : Fin 3 => mulQuadMask na nb (placeMaskCp na nb p))

private theorem linForm_add {d : ℕ} (u v : Fin d → ZMod 2) :
    linForm (u + v) = linForm u + linForm v := by
  funext x
  simp only [linForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem linForm_smul {d : ℕ} (c : ZMod 2) (u : Fin d → ZMod 2) :
    linForm (c • u) = c • linForm u := by
  funext x
  simp only [linForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem linForm_zero {d : ℕ} : linForm (0 : Fin d → ZMod 2) = 0 := by
  funext x; simp [linForm]

private theorem linForm_split_sum {na nb : ℕ} (u v : Fin (na + nb) → ZMod 2)
    (hu : ∀ j : Fin nb, u (Fin.natAdd na j) = 0)
    (hv : ∀ i : Fin na, v (Fin.castAdd nb i) = 0) :
    linForm u * linForm v =
      ∑ i : Fin na, ∑ j : Fin nb,
        (u (Fin.castAdd nb i) * v (Fin.natAdd na j)) •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) := by
  funext x
  have h1 : linForm u x = ∑ i : Fin na, u (Fin.castAdd nb i) * boolToZ2 (x (Fin.castAdd nb i)) := by
    unfold linForm
    rw [Fin.sum_univ_add]
    have h0 : (∑ j : Fin nb, u (Fin.natAdd na j) * boolToZ2 (x (Fin.natAdd na j))) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hu j, zero_mul]
    rw [h0, add_zero]
  have h2 : linForm v x = ∑ j : Fin nb, v (Fin.natAdd na j) * boolToZ2 (x (Fin.natAdd na j)) := by
    unfold linForm
    rw [Fin.sum_univ_add]
    have h0 : (∑ i : Fin na, v (Fin.castAdd nb i) * boolToZ2 (x (Fin.castAdd nb i))) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hv i, zero_mul]
    rw [h0, zero_add]
  rw [Pi.mul_apply, h1, h2, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [monomialEvalZ2_pair (castAdd_ne_natAdd i j)]
  ring

private theorem placeC_eq_mul {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb) (p : Fin 3) :
    mulQuadMask na nb (placeMaskC na nb p) =
      linForm (placeVecA na nb p) * linForm (placeVecB na nb p) := by
  rw [mulQuadMask_eq_sum, linForm_split_sum]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    fin_cases p
    · simp only [hankelEntry, placeMaskC, placeVecA, placeVecB, Fin.val_castAdd, Fin.val_natAdd]
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · have : i.val + j.val = 0 := by omega
        have : na + j.val = na := by omega
        simp_all
      · have : i.val + j.val ≠ 0 := by omega
        have : na + j.val ≠ na := by omega
        simp_all
      · have : i.val + j.val ≠ 0 := by omega
        simp_all
      · have : i.val + j.val ≠ 0 := by omega
        have : na + j.val ≠ na := by omega
        simp_all
    · simp only [hankelEntry, placeMaskC, placeVecA, placeVecB, Fin.val_castAdd, Fin.val_natAdd]
      have hi_le : i.val ≤ na - 1 := by omega
      have hj_le : j.val ≤ nb - 1 := by omega
      by_cases hi : i.val = na - 1 <;> by_cases hj : j.val = nb - 1
      · have : i.val + j.val = na + nb - 2 := by omega
        have : na + j.val = na + nb - 1 := by omega
        simp_all
      · have : i.val + j.val ≠ na + nb - 2 := by omega
        have : na + j.val ≠ na + nb - 1 := by omega
        simp_all
      · have : i.val + j.val ≠ na + nb - 2 := by omega
        simp_all
      · have : i.val + j.val ≠ na + nb - 2 := by omega
        have : na + j.val ≠ na + nb - 1 := by omega
        simp_all
    · simp only [hankelEntry, placeMaskC, placeVecA, placeVecB, Fin.val_castAdd, Fin.val_natAdd]
      have h1 : i.val < na := i.isLt
      have h2 : na ≤ na + j.val := by omega
      simp [h1, h2]
  · intro j; fin_cases p <;> simp [placeVecA] <;> omega
  · intro i; fin_cases p <;> simp [placeVecB] <;> omega

private theorem placeCp_eq_mul {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb) (p : Fin 3) :
    mulQuadMask na nb (placeMaskCp na nb p) =
      linForm (placeVecA na nb p) * linForm (placeVecBp na nb p) +
      linForm (placeVecAp na nb p) * linForm (placeVecB na nb p) := by
  rw [mulQuadMask_eq_sum, linForm_split_sum, linForm_split_sum]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul]
    congr 1
    fin_cases p
    · simp only [hankelEntry, placeMaskCp, placeVecA, placeVecB, placeVecAp, placeVecBp,
        Fin.val_castAdd, Fin.val_natAdd]
      by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
        by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
        first
        | omega
        | (have : (i.val + j.val = 1) ↔ (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) := by omega
           have : (na + j.val = na + 1) ↔ j.val = 1 := by omega
           have : (na + j.val = na) ↔ j.val = 0 := by omega
           simp_all)
    · simp only [hankelEntry, placeMaskCp, placeVecA, placeVecB, placeVecAp, placeVecBp,
        Fin.val_castAdd, Fin.val_natAdd]
      have hi_le : i.val ≤ na - 1 := by omega
      have hj_le : j.val ≤ nb - 1 := by omega
      by_cases hi1 : i.val = na - 1 <;> by_cases hi2 : i.val = na - 2 <;>
        by_cases hj1 : j.val = nb - 1 <;> by_cases hj2 : j.val = nb - 2 <;>
        first
        | omega
        | (have : (i.val + j.val = na + nb - 3) ↔
              (i.val = na - 1 ∧ j.val = nb - 2) ∨ (i.val = na - 2 ∧ j.val = nb - 1) := by omega
           have : (na + j.val = na + nb - 2) ↔ j.val = nb - 2 := by omega
           have : (na + j.val = na + nb - 1) ↔ j.val = nb - 1 := by omega
           simp_all)
    · simp only [hankelEntry, placeMaskCp, placeVecA, placeVecB, placeVecAp, placeVecBp,
        Fin.val_castAdd, Fin.val_natAdd]
      have hi : i.val < na := i.isLt
      have hj : na ≤ na + j.val := by omega
      simp only [Nat.add_sub_cancel_left]
      by_cases hio : i.val % 2 = 1 <;> by_cases hjo : j.val % 2 = 1
      · have : (i.val + j.val) % 2 ≠ 1 := by omega
        simp [hi, hj, hio, hjo, this]; decide
      · have : (i.val + j.val) % 2 = 1 := by omega
        simp [hi, hj, hio, hjo, this]
      · have : (i.val + j.val) % 2 = 1 := by omega
        simp [hi, hj, hio, hjo, this]
      · have : (i.val + j.val) % 2 ≠ 1 := by omega
        simp [hi, hj, hio, hjo, this]
  · intro j; fin_cases p <;> simp [placeVecAp] <;> omega
  · intro i; fin_cases p <;> simp [placeVecB] <;> omega
  · intro j; fin_cases p <;> simp [placeVecA] <;> omega
  · intro i; fin_cases p <;> simp [placeVecBp] <;> omega

private theorem placeC_mul_placeCp {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb) (p : Fin 3) :
    mulQuadMask na nb (placeMaskC na nb p) * mulQuadMask na nb (placeMaskCp na nb p) =
      linForm (placeVecAp na nb p + placeVecBp na nb p) * mulQuadMask na nb (placeMaskC na nb p) := by
  rw [placeC_eq_mul hna hnb p, placeCp_eq_mul hna hnb p, linForm_add]
  set a := linForm (placeVecA na nb p)
  set b := linForm (placeVecB na nb p)
  set a' := linForm (placeVecAp na nb p)
  set b' := linForm (placeVecBp na nb p)
  calc a * b * (a * b' + a' * b)
      = (a * a) * b * b' + a * (b * b) * a' := by ring
    _ = a * b * b' + a * b * a' := by rw [f2fun_mul_self_m5 a, f2fun_mul_self_m5 b]
    _ = (a' + b') * (a * b) := by ring

private theorem ratLin_mul_placeC {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb)
    (p : Fin 3) (cA cB : ZMod 2) :
    linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) *
      mulQuadMask na nb (placeMaskC na nb p) =
      (cA + cB) • mulQuadMask na nb (placeMaskC na nb p) := by
  rw [placeC_eq_mul hna hnb p, linForm_add, linForm_smul, linForm_smul]
  set a := linForm (placeVecA na nb p)
  set b := linForm (placeVecB na nb p)
  funext x
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ha : a x * a x = a x := z2_mul_self_m5 (a x)
  have hb : b x * b x = b x := z2_mul_self_m5 (b x)
  calc (cA * a x + cB * b x) * (a x * b x)
      = cA * (a x * a x) * b x + cB * a x * (b x * b x) := by ring
    _ = cA * a x * b x + cB * a x * b x := by rw [ha, hb]
    _ = (cA + cB) * (a x * b x) := by ring

private theorem ratLin_mul_placeCp {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb)
    (p : Fin 3) (cA cB : ZMod 2) :
    ∃ (q : F2Fun (na + nb)) (w' : Fin (na + nb) → ZMod 2),
      q ∈ V6Subspace na nb ∧
      linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) *
        mulQuadMask na nb (placeMaskCp na nb p) =
        q + linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) * linForm w' +
        linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) *
          mulQuadMask na nb (placeMaskC na nb p) := by
  rcases z2_eq_zero_or_one cA with rfl | rfl <;> rcases z2_eq_zero_or_one cB with rfl | rfl
  · refine ⟨0, 0, Submodule.zero_mem _, ?_⟩
    simp [linForm_zero]
  · refine ⟨0, placeVecAp na nb p, Submodule.zero_mem _, ?_⟩
    rw [placeC_eq_mul hna hnb p, placeCp_eq_mul hna hnb p]
    simp only [zero_smul, one_smul, zero_add]
    set a := linForm (placeVecA na nb p)
    set b := linForm (placeVecB na nb p)
    set a' := linForm (placeVecAp na nb p)
    set b' := linForm (placeVecBp na nb p)
    calc b * (a * b' + a' * b)
        = b * a * b' + a' * (b * b) := by ring
      _ = b * a * b' + a' * b := by rw [f2fun_mul_self_m5 b]
      _ = b * a' + b' * (a * b) := by ring
  · refine ⟨0, placeVecBp na nb p, Submodule.zero_mem _, ?_⟩
    rw [placeC_eq_mul hna hnb p, placeCp_eq_mul hna hnb p]
    simp only [zero_smul, one_smul, add_zero]
    set a := linForm (placeVecA na nb p)
    set b := linForm (placeVecB na nb p)
    set a' := linForm (placeVecAp na nb p)
    set b' := linForm (placeVecBp na nb p)
    calc a * (a * b' + a' * b)
        = (a * a) * b' + a' * (a * b) := by ring
      _ = 0 + a * b' + a' * (a * b) := by rw [f2fun_mul_self_m5 a, zero_add]
  · refine ⟨mulQuadMask na nb (placeMaskCp na nb p), 0,
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self p)), ?_⟩
    rw [placeC_eq_mul hna hnb p, placeCp_eq_mul hna hnb p]
    simp only [one_smul, linForm_add, linForm_zero, mul_zero, add_zero]
    set a := linForm (placeVecA na nb p)
    set b := linForm (placeVecB na nb p)
    set a' := linForm (placeVecAp na nb p)
    set b' := linForm (placeVecBp na nb p)
    calc (a + b) * (a * b' + a' * b)
        = (a * a) * b' + a' * (a * b) + b' * (a * b) + a' * (b * b) := by ring
      _ = a * b' + a' * (a * b) + b' * (a * b) + a' * b := by
            rw [f2fun_mul_self_m5 a, f2fun_mul_self_m5 b]
      _ = (a * b' + a' * b) + (a' + b') * (a * b) := by ring

private theorem Vstar_le_V6 (na nb : ℕ) : VstarSubspace na nb ≤ V6Subspace na nb := le_sup_left

private theorem V6_le_ambient (na nb : ℕ) :
    V6Subspace na nb ≤ ambientSubspace (polyMulF2Asym na nb) := by
  apply sup_le
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact mulQuadMask_mem_ambientSubspace na nb _
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact mulQuadMask_mem_ambientSubspace na nb _

private theorem z2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have hadd := congrArg (· + b) h
  simpa [add_assoc, z2_add_self_m5] using hadd

private theorem mulQuadMask_smul (na nb : ℕ) (r : ZMod 2) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb (r • m) = r • mulQuadMask na nb m := by
  funext x
  unfold mulQuadMask
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem mulQuadMask_qStar_mem_Vstar (na nb : ℕ) (α : Fin 3 → ZMod 2) :
    mulQuadMask na nb (qStarMask na nb α) ∈ VstarSubspace na nb := by
  have heq : mulQuadMask na nb (qStarMask na nb α) =
      ∑ p : Fin 3, α p • mulQuadMask na nb (placeMaskC na nb p) := by
    funext x
    unfold qStarMask mulQuadMask
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
  rw [heq]
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self p)))

private theorem mulQuadMask_q6_mem_V6 (na nb : ℕ) (α β : Fin 3 → ZMod 2) :
    mulQuadMask na nb (q6Mask na nb α β) ∈ V6Subspace na nb := by
  have heq : mulQuadMask na nb (q6Mask na nb α β) =
      mulQuadMask na nb (qStarMask na nb α) +
        ∑ p : Fin 3, β p • mulQuadMask na nb (placeMaskCp na nb p) := by
    unfold q6Mask qStarMask
    rw [← mulQuadMask_add]
    congr 1
    funext x
    unfold mulQuadMask
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
  rw [heq]
  exact Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb α))
    (Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self p))))

private theorem Vstar_decomp {na nb : ℕ} {f : F2Fun (na + nb)} (hf : f ∈ VstarSubspace na nb) :
    ∃ (α : Fin 3 → ZMod 2) (c : ZMod 2) (w : Fin (na + nb) → ZMod 2),
      f = mulQuadMask na nb (qStarMask na nb α) + constFun c + linForm w := by
  rcases Submodule.mem_sup.mp hf with ⟨a, ha, q, hq, rfl⟩
  obtain ⟨c, w, rfl⟩ := affineSubspace_eq_const_add_linForm ha
  have hqa : ∃ α : Fin 3 → ZMod 2, q = mulQuadMask na nb (qStarMask na nb α) := by
    refine Submodule.span_induction (p := fun u _ => ∃ α, u = mulQuadMask na nb (qStarMask na nb α))
      ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨p, rfl⟩
      refine ⟨Pi.single p 1, ?_⟩
      apply congrArg (mulQuadMask na nb)
      unfold qStarMask
      rw [Finset.sum_eq_single p]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro h; exact absurd (Finset.mem_univ p) h
    · exact ⟨0, by simp [qStarMask, mulQuadMask_zero]⟩
    · rintro u v _ _ ⟨α₁, rfl⟩ ⟨α₂, rfl⟩
      refine ⟨α₁ + α₂, ?_⟩
      rw [mulQuadMask_add]; apply congrArg (mulQuadMask na nb)
      unfold qStarMask; simp [add_smul, Finset.sum_add_distrib]
    · rintro r u _ ⟨α, rfl⟩
      refine ⟨r • α, ?_⟩
      rw [← mulQuadMask_smul]
      apply congrArg (mulQuadMask na nb)
      unfold qStarMask
      simp [Finset.smul_sum, smul_smul]
  obtain ⟨α, rfl⟩ := hqa
  exact ⟨α, c, w, by funext x; simp only [Pi.add_apply]; ring⟩

private theorem V6_decomp {na nb : ℕ} {f : F2Fun (na + nb)} (hf : f ∈ V6Subspace na nb) :
    ∃ (α β : Fin 3 → ZMod 2) (c : ZMod 2) (w : Fin (na + nb) → ZMod 2),
      f = mulQuadMask na nb (q6Mask na nb α β) + constFun c + linForm w := by
  rcases Submodule.mem_sup.mp hf with ⟨u, hu, q, hq, rfl⟩
  obtain ⟨α, c, w, rfl⟩ := Vstar_decomp hu
  have hqb : ∃ β : Fin 3 → ZMod 2, q = mulQuadMask na nb (qCpMask na nb β) := by
    refine Submodule.span_induction
      (p := fun v _ => ∃ β, v = mulQuadMask na nb (qCpMask na nb β))
      ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨p, rfl⟩
      refine ⟨Pi.single p 1, ?_⟩
      apply congrArg (mulQuadMask na nb)
      unfold qCpMask
      rw [Finset.sum_eq_single p]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro h; exact absurd (Finset.mem_univ p) h
    · exact ⟨0, by simp [qCpMask, mulQuadMask_zero]⟩
    · rintro u₁ u₂ _ _ ⟨β₁, rfl⟩ ⟨β₂, rfl⟩
      refine ⟨β₁ + β₂, ?_⟩
      rw [mulQuadMask_add]; apply congrArg (mulQuadMask na nb)
      unfold qCpMask; simp [add_smul, Finset.sum_add_distrib]
    · rintro r v _ ⟨β, rfl⟩
      refine ⟨r • β, ?_⟩
      rw [← mulQuadMask_smul]
      apply congrArg (mulQuadMask na nb)
      unfold qCpMask; simp [Finset.smul_sum, smul_smul]
  obtain ⟨β, rfl⟩ := hqb
  refine ⟨α, β, c, w, ?_⟩
  unfold q6Mask qStarMask qCpMask
  rw [← mulQuadMask_add]
  funext x; simp only [Pi.add_apply]; ring

/-- Elementary `GL₂(𝔽₂)` re-basising on a 2-plane in `ZMod 2`:
if `(r₁, r₂)` are two distinct elements of `{q₁, q₂, q₁ + q₂}`, then replacing `(u, v)` by
`(u', v')` with quadratic parts `(r₁, r₂)` shifts `u * v` by an element of `{0, u, v}`. -/
private theorem gl2_rebasis {d : ℕ} {Q : Type*} [AddCommGroup Q] [Module (ZMod 2) Q]
    (embed : Q →ₗ[ZMod 2] F2Fun d)
    (q₁ q₂ r₁ r₂ : Q) (ℓ₁ ℓ₂ : Fin d → ZMod 2)
    (hr₁ : r₁ = q₁ ∨ r₁ = q₂ ∨ r₁ = q₁ + q₂)
    (hr₂ : r₂ = q₁ ∨ r₂ = q₂ ∨ r₂ = q₁ + q₂)
    (hne : r₁ ≠ r₂) :
    ∃ (ℓ₁' ℓ₂' : Fin d → ZMod 2) (shift : F2Fun d),
      (shift = 0 ∨ shift = embed q₁ + linForm ℓ₁ ∨ shift = embed q₂ + linForm ℓ₂) ∧
      (embed q₁ + linForm ℓ₁) * (embed q₂ + linForm ℓ₂) =
        (embed r₁ + linForm ℓ₁') * (embed r₂ + linForm ℓ₂') + shift := by
  set u := embed q₁ + linForm ℓ₁
  set v := embed q₂ + linForm ℓ₂
  have huv : embed (q₁ + q₂) + linForm (ℓ₁ + ℓ₂) = u + v := by
    rw [map_add, linForm_add]; funext x; simp only [Pi.add_apply, u, v]; ring
  have h1 : u * (u + v) = u * v + u := by
    calc u * (u + v) = u * u + u * v := by ring
      _ = u + u * v := by rw [f2fun_mul_self_m5 u]
      _ = u * v + u := by ring
  have h2 : (u + v) * v = u * v + v := by
    calc (u + v) * v = u * v + v * v := by ring
      _ = u * v + v := by rw [f2fun_mul_self_m5 v]
  rcases hr₁ with rfl | rfl | rfl <;> rcases hr₂ with h | h | h
  · exact absurd h.symm hne
  · subst h; exact ⟨ℓ₁, ℓ₂, 0, Or.inl rfl, by simp [u, v]⟩
  · subst h
    refine ⟨ℓ₁, ℓ₁ + ℓ₂, u, Or.inr (Or.inl rfl), ?_⟩
    rw [huv, h1, add_assoc, f2fun_add_self_m5 u, add_zero]
  · subst h; exact ⟨ℓ₂, ℓ₁, 0, Or.inl rfl, by simp [u, v, mul_comm]⟩
  · exact absurd h.symm hne
  · subst h
    refine ⟨ℓ₂, ℓ₁ + ℓ₂, v, Or.inr (Or.inr rfl), ?_⟩
    rw [huv, mul_comm v (u + v), h2, add_assoc, f2fun_add_self_m5 v, add_zero]
  · subst h
    refine ⟨ℓ₁ + ℓ₂, ℓ₁, u, Or.inr (Or.inl rfl), ?_⟩
    rw [huv, mul_comm (u + v) u, h1, add_assoc, f2fun_add_self_m5 u, add_zero]
  · subst h
    refine ⟨ℓ₁ + ℓ₂, ℓ₂, v, Or.inr (Or.inr rfl), ?_⟩
    rw [huv, h2, add_assoc, f2fun_add_self_m5 v, add_zero]
  · exact absurd h.symm hne

/-- The 4-way structural classification of normalized Type-L degree-4 matching pairs `(α₁, α₂)` in `Q*`
and `(γ₁, δ₁, γ₂, δ₂)` in `Q₆`. -/
def TypeLMatched (α₁ α₂ γ₁ δ₁ γ₂ δ₂ : Fin 3 → ZMod 2) : Prop :=
  -- A1: q₁ = 0, q₃ = 0
  (α₁ = 0 ∧ γ₁ = 0 ∧ δ₁ = 0) ∨
  -- A2: q₁ = 0, span{q₃, q₄} = span{C(p), C'(p)}
  (α₁ = 0 ∧ ∃ p : Fin 3,
    ((Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₁, δ₁) ∨
     (Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₂, δ₂) ∨
     (Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₁ + γ₂, δ₁ + δ₂)) ∧
    (((0 : Fin 3 → ZMod 2), Pi.single p 1) = (γ₁, δ₁) ∨
     ((0 : Fin 3 → ZMod 2), Pi.single p 1) = (γ₂, δ₂) ∨
     ((0 : Fin 3 → ZMod 2), Pi.single p 1) = (γ₁ + γ₂, δ₁ + δ₂))) ∨
  -- B1: q₁, q₂ indep, span{q₃, q₄} = span{q₁, q₂}
  (α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₁ ≠ α₂ ∧
    ((α₁, (0 : Fin 3 → ZMod 2)) = (γ₁, δ₁) ∨
     (α₁, (0 : Fin 3 → ZMod 2)) = (γ₂, δ₂) ∨
     (α₁, (0 : Fin 3 → ZMod 2)) = (γ₁ + γ₂, δ₁ + δ₂)) ∧
    ((α₂, (0 : Fin 3 → ZMod 2)) = (γ₁, δ₁) ∨
     (α₂, (0 : Fin 3 → ZMod 2)) = (γ₂, δ₂) ∨
     (α₂, (0 : Fin 3 → ZMod 2)) = (γ₁ + γ₂, δ₁ + δ₂))) ∨
  -- B2: q₁, q₂ indep, ∃ p and x ∈ span{q₁, q₂} \ {0, C(p)} with span{q₃, q₄} = span{C(p), x + C'(p)}
  (α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₁ ≠ α₂ ∧ ∃ (p : Fin 3) (x : Fin 3 → ZMod 2),
    x ≠ Pi.single p 1 ∧
    (Pi.single p 1 = α₁ ∨ Pi.single p 1 = α₂ ∨ Pi.single p 1 = α₁ + α₂) ∧
    (x = α₁ ∨ x = α₂ ∨ x = α₁ + α₂) ∧
    ((Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₁, δ₁) ∨
     (Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₂, δ₂) ∨
     (Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₁ + γ₂, δ₁ + δ₂)) ∧
    ((x, Pi.single p 1) = (γ₁, δ₁) ∨
     (x, Pi.single p 1) = (γ₂, δ₂) ∨
     (x, Pi.single p 1) = (γ₁ + γ₂, δ₁ + δ₂)))

/-- Self-contained algebraic certificate for **Theorem 1B (1-Slack Multiplicative Closure)** on
`polyMulF2Asym na nb`, unconditionally yielding `MC(Mul_{na, nb}) ≥ (na + nb - 1) + 2 = na + nb + 1`! -/
structure MulAsymOneSlackCert (na nb : ℕ) : Prop where
  hna : 2 ≤ na
  hnb : 2 ≤ nb
  hNotQ6 : ∃ r₀ : Fin (na + nb - 1), ∀ α β : Fin 3 → ZMod 2, q6Mask na nb α β ≠ Pi.single r₀ 1
  hMinors2 : ∀ m : Fin (na + nb - 1) → ZMod 2,
    (∀ α : Fin 3 → ZMod 2, m ≠ qStarMask na nb α) →
    ∃ (rs : Fin 2 → Fin na) (cs : Fin 2 → Fin nb),
      (Matrix.of fun u v => hankelEntry na nb m (rs u) (cs v)).det ≠ 0
  hCase1 : ∀ (g : F2Fun (na + nb)),
    g ∈ polySubspace (na + nb) 2 →
    g ∉ ambientSubspace (polyMulF2Asym na nb) →
    HasAltRankLe 2 (altMat g) →
    ∃ Λ : Fin (na + nb - 1) → ZMod 2, Λ ≠ 0 ∧
      ∀ m : Fin (na + nb - 1) → ZMod 2,
        (HasAltRankLe 2 (altMat (mulQuadMask na nb m)) ∨
         HasAltRankLe 2 (altMat (mulQuadMask na nb m + g))) →
        dotProduct Λ m = 0
  hTypeF_deg4 : ∀ (m : Fin (na + nb - 1) → ZMod 2) (α β : Fin 3 → ZMod 2),
    (∀ α' β', m ≠ q6Mask na nb α' β') →
    q6Mask na nb α β ≠ 0 →
    ∃ (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb), i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      hankelEntry na nb m i₁ j₁ * hankelEntry na nb (q6Mask na nb α β) i₂ j₂ +
      hankelEntry na nb m i₁ j₂ * hankelEntry na nb (q6Mask na nb α β) i₂ j₁ +
      hankelEntry na nb m i₂ j₁ * hankelEntry na nb (q6Mask na nb α β) i₁ j₂ +
      hankelEntry na nb m i₂ j₂ * hankelEntry na nb (q6Mask na nb α β) i₁ j₁ ≠ 0
  hTypeL_deg4 : ∀ (α₁ α₂ γ₁ δ₁ γ₂ δ₂ : Fin 3 → ZMod 2),
    (α₁ = 0 ∨ (α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₁ ≠ α₂)) →
    ((γ₁ = 0 ∧ δ₁ = 0) ∨ ((γ₁, δ₁) ≠ (0, 0) ∧ (γ₂, δ₂) ≠ (0, 0) ∧ (γ₁, δ₁) ≠ (γ₂, δ₂))) →
    (∀ (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb), i₁ ≠ i₂ → j₁ ≠ j₂ →
      hankelEntry na nb (qStarMask na nb α₁) i₁ j₁ * hankelEntry na nb (qStarMask na nb α₂) i₂ j₂ +
      hankelEntry na nb (qStarMask na nb α₁) i₁ j₂ * hankelEntry na nb (qStarMask na nb α₂) i₂ j₁ +
      hankelEntry na nb (qStarMask na nb α₁) i₂ j₁ * hankelEntry na nb (qStarMask na nb α₂) i₁ j₂ +
      hankelEntry na nb (qStarMask na nb α₁) i₂ j₂ * hankelEntry na nb (qStarMask na nb α₂) i₁ j₁ =
      hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₁ j₁ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₂ j₂ +
      hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₁ j₂ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₂ j₁ +
      hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₂ j₁ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₁ j₂ +
      hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₂ j₂ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₁ j₁) →
    TypeLMatched α₁ α₂ γ₁ δ₁ γ₂ δ₂
  hTypeL_deg3 : ∀ (L : Fin 3 → Fin (na + nb) → ZMod 2) (L₃ : Fin (na + nb) → ZMod 2)
    (β : Fin 3 → ZMod 2),
    ((∑ p : Fin 3, linForm (L p) * mulQuadMask na nb (placeMaskC na nb p)) +
      linForm L₃ * mulQuadMask na nb (∑ p : Fin 3, β p • placeMaskCp na nb p)) ∈
      polySubspace (na + nb) 2 →
    (β = 0 → ∀ p : Fin 3, ∃ cA cB : ZMod 2, L p = cA • placeVecA na nb p + cB • placeVecB na nb p) ∧
    (∀ p : Fin 3, β = Pi.single p 1 → ∃ cA cB : ZMod 2,
      L₃ = cA • placeVecA na nb p + cB • placeVecB na nb p) ∧
    (β ≠ 0 → (∀ p : Fin 3, β ≠ Pi.single p 1) → L₃ = 0)
  hTypeL_rat_no_rk4 : ∀ (m : Fin (na + nb - 1) → ZMod 2) (p : Fin 3) (cA cB : ZMod 2),
    (∀ α β, m ≠ q6Mask na nb α β) →
    HasAltRankLe 4 (altMat (mulQuadMask na nb m)) →
    (cA • placeVecA na nb p + cB • placeVecB na nb p) ≠ 0 →
    (cA • placeVecA na nb p + cB • placeVecB na nb p) ∉ colSpace (altMat (mulQuadMask na nb m))

private theorem mulQuadMask_mem_Vstar_of_rk2 {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    (m : Fin (na + nb - 1) → ZMod 2) (hrk : HasAltRankLe 2 (altMat (mulQuadMask na nb m))) :
    ∃ α : Fin 3 → ZMod 2, m = qStarMask na nb α := by
  by_contra hnot
  push Not at hnot
  obtain ⟨rs, cs, hdet⟩ := cert.hMinors2 m hnot
  have hge := finrank_colSpace_altMat_ge_of_hankel_det_ne_zero m rs cs hdet
  unfold HasAltRankLe at hrk
  omega

private theorem mulAsym_zeroSlack_closed {na nb : ℕ} (cert : MulAsymOneSlackCert na nb) :
    IsMulClosedIn (ambientSubspace (polyMulF2Asym na nb)) (VstarSubspace na nb) := by
  have hle : VstarSubspace na nb ≤ polySubspace (na + nb) 2 :=
    ((Vstar_le_V6 na nb).trans (V6_le_ambient na nb)).trans (ambientSubspace_mulAsym_le_polySubspace na nb)
  intro u hu v hv huvA
  rcases quad_prod_rigidity u v (hle hu) (hle hv) (ambientSubspace_mulAsym_le_polySubspace na nb huvA) with
    ⟨a, b, ha, hb, heq⟩ | ⟨α, β, c, heq⟩
  · obtain ⟨m, aff, haff, hdeq⟩ := ambientSubspace_mulAsym_decomp huvA
    have halt : altMat (mulQuadMask na nb m) = altMat (a * b) := by
      rw [← heq, hdeq, altMat_add, altMat_eq_zero_of_affine haff, add_zero]
    have hrk : HasAltRankLe 2 (altMat (mulQuadMask na nb m)) := by
      rw [halt]; exact hasAltRankLe_aff_mul_aff ha hb
    obtain ⟨α, rfl⟩ := mulQuadMask_mem_Vstar_of_rk2 cert m hrk
    rw [hdeq]
    exact Submodule.add_mem _ (mulQuadMask_qStar_mem_Vstar na nb α) (Submodule.mem_sup_left haff)
  · rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ α hu)
      (Submodule.smul_mem _ β hv))
      (Submodule.smul_mem _ c (Submodule.mem_sup_left (one_mem_affineSubspace (na + nb))))

private theorem mulAsym_not_ambient_le_V6 {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {g : F2Fun (na + nb)} (hg : g ∉ ambientSubspace (polyMulF2Asym na nb)) :
    ¬ ambientSubspace (polyMulF2Asym na nb) ≤ V6Subspace na nb ⊔ Submodule.span (ZMod 2) {g} := by
  intro hle
  obtain ⟨r₀, hr₀⟩ := cert.hNotQ6
  have hmem : mulQuadMask na nb (Pi.single r₀ 1) ∈
      V6Subspace na nb ⊔ Submodule.span (ZMod 2) {g} :=
    hle (mulQuadMask_mem_ambientSubspace na nb _)
  rcases Submodule.mem_sup.mp hmem with ⟨v₆, hv₆, sg, hsg, heq⟩
  rcases Submodule.mem_span_singleton.mp hsg with ⟨c, rfl⟩
  rcases z2_eq_zero_or_one c with rfl | rfl
  · rw [zero_smul, add_zero] at heq
    obtain ⟨α, β, cc, ww, hdec⟩ := V6_decomp hv₆
    rw [hdec] at heq
    have hdiff : mulQuadMask na nb (q6Mask na nb α β + Pi.single r₀ 1) + constFun cc + linForm ww = 0 := by
      rw [← mulQuadMask_add]
      have hadd := congrArg (· + mulQuadMask na nb (Pi.single r₀ 1)) heq
      rw [f2fun_add_self_m5] at hadd
      funext x
      have hx := congrFun hadd x
      simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
      rw [← hx]; ring
    apply hr₀ α β
    funext r
    have hna : 1 ≤ na := by have := cert.hna; omega
    have hnb : 1 ≤ nb := by have := cert.hnb; omega
    have hpair : ∃ (i : Fin na) (j : Fin nb), i.val + j.val = r.val := by
      by_cases hlt : r.val < nb
      · exact ⟨⟨0, by omega⟩, ⟨r.val, hlt⟩, by simp⟩
      · exact ⟨⟨r.val - (nb - 1), by have := r.isLt; omega⟩, ⟨nb - 1, by omega⟩, by simp only []; omega⟩
    obtain ⟨i, j, hij⟩ := hpair
    have halt := congrArg (fun f => altMat f (Fin.castAdd nb i) (Fin.natAdd na j)) hdiff
    rw [altMat_add, altMat_add, altMat_eq_zero_of_affine (constFun_mem_affineSubspace _),
      altMat_eq_zero_of_affine (linForm_mem_affineSubspace _)] at halt
    simp only [Matrix.add_apply, Matrix.zero_apply, add_zero, altMat_mulQuadMask_AB,
      hankelEntry] at halt
    have hreq : (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1)) = r := Fin.ext hij
    rw [hreq] at halt
    have h0 : q6Mask na nb α β r + Pi.single (M := fun _ => ZMod 2) r₀ 1 r = 0 := by
      simpa [altMat] using halt
    have hadd := congrArg (· + Pi.single (M := fun _ => ZMod 2) r₀ 1 r) h0
    simpa [add_assoc, z2_add_self_m5] using hadd
  · rw [one_smul] at heq
    have hgA : g ∈ ambientSubspace (polyMulF2Asym na nb) := by
      have hsum : g = mulQuadMask na nb (Pi.single r₀ 1) + v₆ := by
        have hadd := congrArg (· + v₆) heq
        funext x
        have hx := congrFun hadd x
        simp only [Pi.add_apply] at hx ⊢
        calc g x = v₆ x + g x + v₆ x := by rw [add_comm (v₆ x) (g x), add_assoc, z2_add_self_m5, add_zero]
          _ = mulQuadMask na nb (Pi.single r₀ 1) x + v₆ x := hx
      rw [hsum]
      exact Submodule.add_mem _ (mulQuadMask_mem_ambientSubspace na nb _) (V6_le_ambient na nb hv₆)
    exact hg hgA

private theorem mulAsym_case1_oneSlack {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {u v : F2Fun (na + nb)} (hu : u ∈ VstarSubspace na nb) (hv : v ∈ VstarSubspace na nb)
    (hg_notA : u * v ∉ ambientSubspace (polyMulF2Asym na nb))
    (hg_deg2 : u * v ∈ polySubspace (na + nb) 2) :
    ∃ W : Submodule (ZMod 2) (F2Fun (na + nb)),
      VstarSubspace na nb ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
      IsMulClosedIn (ambientSubspace (polyMulF2Asym na nb) ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
      ¬ ambientSubspace (polyMulF2Asym na nb) ≤ W := by
  set g := u * v
  set A := ambientSubspace (polyMulF2Asym na nb)
  set Ag := A ⊔ Submodule.span (ZMod 2) {g}
  have hV_p2 : VstarSubspace na nb ≤ polySubspace (na + nb) 2 :=
    ((Vstar_le_V6 na nb).trans (V6_le_ambient na nb)).trans (ambientSubspace_mulAsym_le_polySubspace na nb)
  have hg_prod : ∃ a b : F2Fun (na + nb), a ∈ affineSubspace (na + nb) ∧ b ∈ affineSubspace (na + nb) ∧ g = a * b := by
    rcases quad_prod_rigidity u v (hV_p2 hu) (hV_p2 hv) hg_deg2 with h | ⟨α, β, c, heq⟩
    · exact h
    · exfalso; apply hg_notA
      apply (Vstar_le_V6 na nb).trans (V6_le_ambient na nb)
      change u * v ∈ VstarSubspace na nb
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ α hu)
        (Submodule.smul_mem _ β hv))
        (Submodule.smul_mem _ c (Submodule.mem_sup_left (one_mem_affineSubspace (na + nb))))
  obtain ⟨ga, gb, hga, hgb, hgeq⟩ := hg_prod
  have hgrk2 : HasAltRankLe 2 (altMat g) := by rw [hgeq]; exact hasAltRankLe_aff_mul_aff hga hgb
  obtain ⟨Λ, hΛne, hΛkill⟩ := cert.hCase1 g hg_deg2 hg_notA hgrk2
  refine ⟨rk2Closure Ag, ?_, ?_, ?_⟩
  · apply sup_le
    · apply sup_le le_sup_left
      apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      refine Submodule.mem_sup_right (Submodule.subset_span ⟨?_, linForm (placeVecA na nb p),
        linForm (placeVecB na nb p), linForm_mem_affineSubspace _, linForm_mem_affineSubspace _,
        placeC_eq_mul cert.hna cert.hnb p⟩)
      exact Submodule.mem_sup_left (mulQuadMask_mem_ambientSubspace na nb _)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨Submodule.mem_sup_right (Submodule.subset_span rfl), ga, gb, hga, hgb, hgeq⟩)
  · apply rk2Closure_isMulClosedIn (le_sup_left.trans le_sup_left)
    apply sup_le (ambientSubspace_mulAsym_le_polySubspace na nb)
    rw [Submodule.span_singleton_le_iff_mem]; exact hg_deg2
  · -- Show `rk2Closure Ag ≤ H_Λ ⊔ span {g}`, so `¬ A ≤ rk2Closure Ag`.
    let HΛ : Submodule (ZMod 2) (F2Fun (na + nb)) :=
      affineSubspace (na + nb) ⊔
        Submodule.span (ZMod 2) { f : F2Fun (na + nb) | ∃ m, f = mulQuadMask na nb m ∧ dotProduct Λ m = 0 }
    have hW_le : rk2Closure Ag ≤ HΛ ⊔ Submodule.span (ZMod 2) {g} := by
      apply sup_le (le_sup_left.trans le_sup_left)
      apply Submodule.span_le.mpr
      rintro f ⟨hfAg, a, b, ha, hb, rfl⟩
      rcases Submodule.mem_sup.mp hfAg with ⟨fA, hfA, sg, hsg, hfeq⟩
      obtain ⟨m, aff, haff, rfl⟩ := ambientSubspace_mulAsym_decomp hfA
      rcases Submodule.mem_span_singleton.mp hsg with ⟨c, rfl⟩
      have hdot : dotProduct Λ m = 0 := by
        apply hΛkill m
        rcases z2_eq_zero_or_one c with rfl | rfl
        · left
          rw [zero_smul, add_zero] at hfeq
          have halt : altMat (mulQuadMask na nb m) = altMat (a * b) := by
            rw [← hfeq, altMat_add, altMat_eq_zero_of_affine haff, add_zero]
          rw [halt]; exact hasAltRankLe_aff_mul_aff ha hb
        · right
          rw [one_smul] at hfeq
          have halt : altMat (mulQuadMask na nb m + g) = altMat (a * b) := by
            have hsum : mulQuadMask na nb m + g = a * b + aff := by
              have hadd := congrArg (· + aff) hfeq
              funext x
              have hx := congrFun hadd x
              simp only [Pi.add_apply] at hx ⊢
              calc mulQuadMask na nb m x + g x =
                    mulQuadMask na nb m x + aff x + g x + aff x := by
                      rw [add_assoc (mulQuadMask na nb m x), add_comm (aff x) (g x), ← add_assoc,
                        add_assoc _ (aff x) (aff x), z2_add_self_m5, add_zero]
                _ = (a * b) x + aff x := hx
            rw [hsum, altMat_add, altMat_eq_zero_of_affine haff, add_zero]
          rw [halt]; exact hasAltRankLe_aff_mul_aff ha hb
      rw [← hfeq]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.add_mem _
          (Submodule.mem_sup_right (Submodule.subset_span ⟨m, rfl, hdot⟩))
          (Submodule.mem_sup_left haff)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl)))
    intro hAle
    have hA_HΛ : A ≤ HΛ ⊔ Submodule.span (ZMod 2) {g} := hAle.trans hW_le
    have hHΛ_le_A : HΛ ≤ A := by
      apply sup_le le_sup_left
      apply Submodule.span_le.mpr
      rintro _ ⟨m, rfl, _⟩
      exact mulQuadMask_mem_ambientSubspace na nb m
    have hex : ∃ r₀ : Fin (na + nb - 1), Λ r₀ = 1 := by
      by_contra hall; push Not at hall
      apply hΛne; funext r
      rcases z2_eq_zero_or_one (Λ r) with h0 | h1
      · exact h0
      · exact absurd h1 (hall r)
    obtain ⟨r₀, hr₀⟩ := hex
    have hmem : mulQuadMask na nb (Pi.single r₀ 1) ∈ HΛ ⊔ Submodule.span (ZMod 2) {g} :=
      hA_HΛ (mulQuadMask_mem_ambientSubspace na nb _)
    rcases Submodule.mem_sup.mp hmem with ⟨h, hh, sg, hsg, heq⟩
    rcases Submodule.mem_span_singleton.mp hsg with ⟨c, rfl⟩
    rcases z2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul, add_zero] at heq
      -- Every element of `HΛ` has `dotProduct Λ m = 0`, contradicting `Λ r₀ = 1`.
      have hHΛ_dot : ∀ f ∈ HΛ, ∃ m a, a ∈ affineSubspace (na + nb) ∧ f = mulQuadMask na nb m + a ∧ dotProduct Λ m = 0 := by
        intro f hf
        rcases Submodule.mem_sup.mp hf with ⟨a, ha, q, hq, rfl⟩
        have hq' : ∃ m, q = mulQuadMask na nb m ∧ dotProduct Λ m = 0 := by
          refine Submodule.span_induction
            (p := fun v _ => ∃ m, v = mulQuadMask na nb m ∧ dotProduct Λ m = 0) ?_ ?_ ?_ ?_ hq
          · rintro _ ⟨m, rfl, hm⟩; exact ⟨m, rfl, hm⟩
          · exact ⟨0, (mulQuadMask_zero na nb).symm, by simp [dotProduct]⟩
          · rintro u₁ u₂ _ _ ⟨m₁, rfl, h1⟩ ⟨m₂, rfl, h2⟩
            exact ⟨m₁ + m₂, mulQuadMask_add na nb m₁ m₂, by rw [dotProduct_add, h1, h2, add_zero]⟩
          · rintro r v _ ⟨m, rfl, hm⟩
            refine ⟨r • m, ?_, by rw [dotProduct_smul, hm, smul_zero]⟩
            unfold mulQuadMask; simp [Finset.smul_sum, smul_smul]
        obtain ⟨m, rfl, hm⟩ := hq'
        exact ⟨m, a, ha, add_comm a _, hm⟩
      obtain ⟨m, a, ha, hmeq, hmdot⟩ := hHΛ_dot h hh
      rw [hmeq] at heq
      have hmeq' : m = Pi.single r₀ 1 := by
        have hna : 1 ≤ na := by have := cert.hna; omega
        have hnb : 1 ≤ nb := by have := cert.hnb; omega
        funext r
        have hpair : ∃ (i : Fin na) (j : Fin nb), i.val + j.val = r.val := by
          by_cases hlt : r.val < nb
          · exact ⟨⟨0, by omega⟩, ⟨r.val, hlt⟩, by simp⟩
          · exact ⟨⟨r.val - (nb - 1), by have := r.isLt; omega⟩, ⟨nb - 1, by omega⟩, by simp only []; omega⟩
        obtain ⟨i, j, hij⟩ := hpair
        have halt := congrArg (fun f => altMat f (Fin.castAdd nb i) (Fin.natAdd na j)) heq
        rw [altMat_add, altMat_eq_zero_of_affine ha] at halt
        simp only [Matrix.add_apply, Matrix.zero_apply, add_zero, altMat_mulQuadMask_AB,
          hankelEntry] at halt
        have hreq : (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1)) = r := Fin.ext hij
        rw [hreq] at halt; exact halt
      rw [hmeq'] at hmdot
      have hdot1 : dotProduct Λ (Pi.single r₀ 1) = Λ r₀ := by
        unfold dotProduct
        rw [Finset.sum_eq_single r₀]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      rw [hdot1, hr₀] at hmdot
      exact absurd hmdot (by decide)
    · rw [one_smul] at heq
      have hgA : g ∈ A := by
        have hsum : g = mulQuadMask na nb (Pi.single r₀ 1) + h := by
          have hadd := congrArg (· + h) heq
          funext x
          have hx := congrFun hadd x
          simp only [Pi.add_apply] at hx ⊢
          calc g x = h x + g x + h x := by rw [add_comm (h x) (g x), add_assoc, z2_add_self_m5, add_zero]
            _ = mulQuadMask na nb (Pi.single r₀ 1) x + h x := hx
        rw [hsum]
        exact Submodule.add_mem _ (mulQuadMask_mem_ambientSubspace na nb _) (hHΛ_le_A hh)
      exact hg_notA hgA

private theorem mul_polySubspace_le_add {d k₁ k₂ k₃ : ℕ} (hk : k₁ + k₂ ≤ k₃) {f g : F2Fun d}
    (hf : f ∈ polySubspace d k₁) (hg : g ∈ polySubspace d k₂) :
    f * g ∈ polySubspace d k₃ := by
  refine Submodule.span_induction
    (p := fun u _ => u * g ∈ polySubspace d k₃) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    refine Submodule.span_induction
      (p := fun v _ => monomialEvalZ2 S * v ∈ polySubspace d k₃) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨T, hT, rfl⟩
      rw [monomialEvalZ2_mul]
      exact monomialEvalZ2_mem_polySubspace ((Finset.card_union_le S T).trans (by omega))
    · simp
    · intro v₁ v₂ _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
    · intro r v _ hv; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hv
  · simp
  · intro u₁ u₂ _ _ h1 h2; rw [add_mul]; exact Submodule.add_mem _ h1 h2
  · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

private theorem polySubspace_mono {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    polySubspace d k₁ ≤ polySubspace d k₂ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨S, hS, rfl⟩
  exact monomialEvalZ2_mem_polySubspace (hS.trans hk)

/-- **Type-F Closure Lemma:** if `(x₀ + g) * y₀ = f ∈ A_F` (`x₀, y₀ ∈ V₆`, `g ∉ A_F`), then `f ∈ V₆`! -/
private theorem mulAsym_typeF_mem_V6 {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {g x₀ y₀ f : F2Fun (na + nb)}
    (hg_notA : g ∉ ambientSubspace (polyMulF2Asym na nb))
    (hx₀ : x₀ ∈ V6Subspace na nb) (hy₀ : y₀ ∈ V6Subspace na nb)
    (hfA : f ∈ ambientSubspace (polyMulF2Asym na nb))
    (hprod : (x₀ + g) * y₀ = f) :
    f ∈ V6Subspace na nb := by
  have hkill : f * (y₀ + 1) = 0 := by
    rw [← hprod]
    calc (x₀ + g) * y₀ * (y₀ + 1)
        = (x₀ + g) * (y₀ * y₀ + y₀) := by ring
      _ = (x₀ + g) * (y₀ + y₀) := by rw [f2fun_mul_self_m5 y₀]
      _ = (x₀ + g) * 0 := by rw [f2fun_add_self_m5 y₀]
      _ = 0 := mul_zero _
  obtain ⟨fm, faff, hfaff, hfeq⟩ := ambientSubspace_mulAsym_decomp hfA
  have hy1 : y₀ + 1 ∈ V6Subspace na nb :=
    Submodule.add_mem _ hy₀ (Vstar_le_V6 na nb (Submodule.mem_sup_left (one_mem_affineSubspace _)))
  obtain ⟨α, β, c, w, hy1eq⟩ := V6_decomp hy1
  by_cases hq : q6Mask na nb α β ≠ 0
  · -- Degree-4 separation on `mulQuadMask fm * mulQuadMask (q6Mask α β)`.
    have hdeg3 : mulQuadMask na nb fm * mulQuadMask na nb (q6Mask na nb α β) ∈
        polySubspace (na + nb) 3 := by
      have hexpand : mulQuadMask na nb fm * mulQuadMask na nb (q6Mask na nb α β) =
          f * (y₀ + 1) +
            mulQuadMask na nb fm * (constFun c + linForm w) +
            faff * (y₀ + 1) := by
        rw [hfeq, hy1eq]
        funext x
        simp only [Pi.mul_apply, Pi.add_apply]
        have h2 : ∀ a : ZMod 2, a + a = 0 := z2_add_self_m5
        have hstep :
            (mulQuadMask na nb fm x + faff x) *
              (mulQuadMask na nb (q6Mask na nb α β) x + constFun c x + linForm w x) +
            mulQuadMask na nb fm x * (constFun c x + linForm w x) +
            faff x * (mulQuadMask na nb (q6Mask na nb α β) x + constFun c x + linForm w x) =
            mulQuadMask na nb fm x * mulQuadMask na nb (q6Mask na nb α β) x +
            (mulQuadMask na nb fm x * (constFun c x + linForm w x) +
              mulQuadMask na nb fm x * (constFun c x + linForm w x)) +
            (faff x * (mulQuadMask na nb (q6Mask na nb α β) x + constFun c x + linForm w x) +
              faff x * (mulQuadMask na nb (q6Mask na nb α β) x + constFun c x + linForm w x)) := by ring
        rw [hstep, h2, h2, add_zero, add_zero]
      rw [hexpand, hkill, zero_add]
      refine Submodule.add_mem _ ?_ ?_
      · exact mul_polySubspace_le_add (by omega) (mulQuadMask_mem_polySubspace na nb fm)
          (affineSubspace_le_polySubspace le_rfl (Submodule.add_mem _
            (constFun_mem_affineSubspace c) (linForm_mem_affineSubspace w)))
      · have hy1_p2 : y₀ + 1 ∈ polySubspace (na + nb) 2 :=
          ambientSubspace_mulAsym_le_polySubspace na nb (V6_le_ambient na nb hy1)
        exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl hfaff) hy1_p2
    have hfm_q6 : ∃ α' β', fm = q6Mask na nb α' β' := by
      by_contra hnot
      push Not at hnot
      obtain ⟨i₁, i₂, j₁, j₂, hi, hj, hne⟩ := cert.hTypeF_deg4 fm α β hnot hq
      have hcard : 3 < ({Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₁, Fin.natAdd na j₂} :
          Finset (Fin (na + nb))).card := by
        have hnat_ne : Fin.natAdd na j₁ ≠ Fin.natAdd na j₂ := fun h =>
          hj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · omega
        · simp [hnat_ne]
        · simp [castAdd_ne_natAdd]
        · simp [hi, castAdd_ne_natAdd, Fin.castAdd_inj]
      have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hdeg3
      rw [anfCoeffAt_mulQuadMask_mul_mulQuadMask fm (q6Mask na nb α β) hi hj] at h0
      exact hne h0
    obtain ⟨α', β', rfl⟩ := hfm_q6
    rw [hfeq]
    exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb α' β')
      (Vstar_le_V6 na nb (Submodule.mem_sup_left hfaff))
  · push Not at hq
    rw [hq, mulQuadMask_zero, zero_add] at hy1eq
    by_cases hw : w ≠ 0
    · -- `mulQuadMask fm * linForm w ∈ polySubspace d 2` → rank-1 Hankel → `fm ∈ Q* ≤ Q_6`!
      have hdeg2 : mulQuadMask na nb fm * linForm w ∈ polySubspace (na + nb) 2 := by
        have hexpand : mulQuadMask na nb fm * linForm w =
            f * (y₀ + 1) + mulQuadMask na nb fm * constFun c + faff * (y₀ + 1) := by
          rw [hfeq, hy1eq]
          funext x
          simp only [Pi.mul_apply, Pi.add_apply]
          have h2 : ∀ a : ZMod 2, a + a = 0 := z2_add_self_m5
          have hstep :
              (mulQuadMask na nb fm x + faff x) * (constFun c x + linForm w x) +
              mulQuadMask na nb fm x * constFun c x +
              faff x * (constFun c x + linForm w x) =
              mulQuadMask na nb fm x * linForm w x +
              (mulQuadMask na nb fm x * constFun c x + mulQuadMask na nb fm x * constFun c x) +
              (faff x * (constFun c x + linForm w x) + faff x * (constFun c x + linForm w x)) := by ring
          rw [hstep, h2, h2, add_zero, add_zero]
        rw [hexpand, hkill, zero_add]
        refine Submodule.add_mem _ ?_ ?_
        · have hsmul : mulQuadMask na nb fm * constFun c = c • mulQuadMask na nb fm := by
            funext x; simp [constFun, mul_comm]
          rw [hsmul]
          exact Submodule.smul_mem _ c (mulQuadMask_mem_polySubspace na nb fm)
        · have hy1_aff : y₀ + 1 ∈ affineSubspace (na + nb) := by
            rw [hy1eq]
            exact Submodule.add_mem _ (constFun_mem_affineSubspace c) (linForm_mem_affineSubspace w)
          exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl hfaff)
            (affineSubspace_le_polySubspace le_rfl hy1_aff)
      have hfm_qstar : ∃ α' : Fin 3 → ZMod 2, fm = qStarMask na nb α' := by
        by_contra hnot; push Not at hnot
        obtain ⟨rs, cs, hdet⟩ := cert.hMinors2 fm hnot
        have hdet0 : (Matrix.of fun u v : Fin 2 => hankelEntry na nb fm (rs u) (cs v)).det = 0 := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.of_apply]
          have hsub : hankelEntry na nb fm (rs 0) (cs 0) * hankelEntry na nb fm (rs 1) (cs 1) -
              hankelEntry na nb fm (rs 0) (cs 1) * hankelEntry na nb fm (rs 1) (cs 0) =
              hankelEntry na nb fm (rs 0) (cs 0) * hankelEntry na nb fm (rs 1) (cs 1) +
              hankelEntry na nb fm (rs 0) (cs 1) * hankelEntry na nb fm (rs 1) (cs 0) := by
            have hneg : ∀ a : ZMod 2, -a = a := fun a => by rcases z2_eq_zero_or_one a with rfl | rfl <;> decide
            rw [sub_eq_add_neg, hneg]
          rw [hsub]
          exact mul_rank1_of_deg3_mul_lin_zero fm w hw hdeg2 (rs 0) (rs 1) (cs 0) (cs 1)
        exact hdet hdet0
      obtain ⟨α', rfl⟩ := hfm_qstar
      rw [hfeq]
      exact Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb α'))
        (Vstar_le_V6 na nb (Submodule.mem_sup_left hfaff))
    · push Not at hw
      rw [hw, linForm_zero, add_zero] at hy1eq
      rcases z2_eq_zero_or_one c with rfl | rfl
      · -- `y₀ + 1 = 0` ⇒ `y₀ = 1` ⇒ `x₀ + g = f` ⇒ `g ∈ A_F`, contradiction!
        have hy1_1 : y₀ = 1 := by
          have hadd := congrArg (· + (1 : F2Fun (na + nb))) hy1eq
          funext x
          have hx := congrFun hadd x
          simp only [Pi.add_apply, Pi.one_apply, constFun, zero_add] at hx ⊢
          calc y₀ x = y₀ x + 1 + 1 := by rw [add_assoc, z2_add_self_m5, add_zero]
            _ = 1 := hx
        rw [hy1_1, mul_one] at hprod
        have hgA : g ∈ ambientSubspace (polyMulF2Asym na nb) := by
          have hsum : g = f + x₀ := by
            have hadd := congrArg (· + x₀) hprod
            funext x
            have hx := congrFun hadd x
            simp only [Pi.add_apply] at hx ⊢
            calc g x = x₀ x + g x + x₀ x := by rw [add_comm (x₀ x) (g x), add_assoc, z2_add_self_m5, add_zero]
              _ = f x + x₀ x := hx
          rw [hsum]
          exact Submodule.add_mem _ hfA (V6_le_ambient na nb hx₀)
        exact absurd hgA hg_notA
      · -- `y₀ + 1 = 1` ⇒ `y₀ = 0` ⇒ `f = 0 ∈ V₆`!
        have hy0 : y₀ = 0 := by
          have hadd := congrArg (· + (1 : F2Fun (na + nb))) hy1eq
          funext x
          have hx := congrFun hadd x
          simp only [Pi.add_apply, Pi.one_apply, constFun, Pi.zero_apply] at hx ⊢
          calc y₀ x = y₀ x + 1 + 1 := by rw [add_assoc, z2_add_self_m5, add_zero]
            _ = 1 + 1 := hx
            _ = 0 := z2_add_self_m5 1
        rw [hy0, mul_zero] at hprod
        rw [← hprod]
        exact Submodule.zero_mem _

/-- Helper: if `f + v₆ = linForm m * linForm ℓ_a + linForm ℓ_b * linForm ℓ_c` for a rational linear
vector `m = cA • placeVecA p + cB • placeVecB p` and `f ∈ A_F`, `v₆ ∈ V₆`, then `f ∈ V₆`! -/
private theorem mulAsym_typeL_finish {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {f v₆ : F2Fun (na + nb)} (hfA : f ∈ ambientSubspace (polyMulF2Asym na nb))
    (hv₆ : v₆ ∈ V6Subspace na nb)
    (p : Fin 3) (cA cB : ZMod 2) (ℓa ℓb ℓc : Fin (na + nb) → ZMod 2)
    (heq : f + v₆ = linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) * linForm ℓa +
      linForm ℓb * linForm ℓc) :
    f ∈ V6Subspace na nb := by
  have hfvA : f + v₆ ∈ ambientSubspace (polyMulF2Asym na nb) :=
    Submodule.add_mem _ hfA (V6_le_ambient na nb hv₆)
  obtain ⟨fm, faff, hfaff, hdec⟩ := ambientSubspace_mulAsym_decomp hfvA
  have hfv_V6 : f + v₆ ∈ V6Subspace na nb := by
    by_cases hq6 : ∃ α β, fm = q6Mask na nb α β
    · obtain ⟨α, β, rfl⟩ := hq6
      rw [hdec]
      exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb α β)
        (Vstar_le_V6 na nb (Submodule.mem_sup_left hfaff))
    · exfalso
      push Not at hq6
      have hnotQstar : ∀ α : Fin 3 → ZMod 2, fm ≠ qStarMask na nb α := by
        intro α h; exact hq6 α 0 (by simpa [q6Mask, qStarMask] using h)
      obtain ⟨rs, cs, hdet⟩ := cert.hMinors2 fm hnotQstar
      have hge4 : 4 ≤ Module.finrank (ZMod 2) (colSpace (altMat (mulQuadMask na nb fm))) :=
        finrank_colSpace_altMat_ge_of_hankel_det_ne_zero fm rs cs hdet
      have halt : altMat (mulQuadMask na nb fm) =
          altMat (linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) * linForm ℓa +
            linForm ℓb * linForm ℓc) := by
        rw [← heq, hdec, altMat_add, altMat_eq_zero_of_affine hfaff, add_zero]
      have hrk4 : HasAltRankLe 4 (altMat (mulQuadMask na nb fm)) := by
        rw [halt, altMat_add]
        exact hasAltRankLe_add
          (hasAltRankLe_aff_mul_aff (linForm_mem_affineSubspace _) (linForm_mem_affineSubspace _))
          (hasAltRankLe_aff_mul_aff (linForm_mem_affineSubspace _) (linForm_mem_affineSubspace _))
      obtain ⟨hm_ne, hm_mem⟩ := mem_colSpace_and_ne_zero_of_eq_sum_two_prods halt hge4
      exact cert.hTypeL_rat_no_rk4 fm p cA cB hq6 hrk4 hm_ne hm_mem
  have hf_eq : f = (f + v₆) + v₆ := by rw [add_assoc, f2fun_add_self_m5 v₆, add_zero]
  rw [hf_eq]
  exact Submodule.add_mem _ hfv_V6 hv₆

/-- Helper: if `∑_p linForm (L p) * C(p) ∈ polySubspace d 2` (`pm = 0`), then it belongs to `Vstar ≤ V₆`
AND every `L p` is rational! -/
private theorem mulAsym_deg3_pm0_collapse {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    (L : Fin 3 → Fin (na + nb) → ZMod 2)
    (hp2 : (∑ p : Fin 3, linForm (L p) * mulQuadMask na nb (placeMaskC na nb p)) ∈
      polySubspace (na + nb) 2) :
    (∀ p : Fin 3, ∃ cA cB : ZMod 2, L p = cA • placeVecA na nb p + cB • placeVecB na nb p) ∧
    (∑ p : Fin 3, linForm (L p) * mulQuadMask na nb (placeMaskC na nb p)) ∈ V6Subspace na nb := by
  have hp2' : (∑ p : Fin 3, linForm (L p) * mulQuadMask na nb (placeMaskC na nb p)) +
      linForm 0 * mulQuadMask na nb (∑ p : Fin 3, (0 : ZMod 2) • placeMaskCp na nb p) ∈
      polySubspace (na + nb) 2 := by
    simpa [linForm_zero] using hp2
  have hrat := (cert.hTypeL_deg3 L 0 0 hp2').1 rfl
  refine ⟨hrat, ?_⟩
  refine Submodule.sum_mem _ fun p _ => ?_
  obtain ⟨cA, cB, hLp⟩ := hrat p
  rw [hLp, ratLin_mul_placeC cert.hna cert.hnb p cA cB]
  exact Submodule.smul_mem _ _
    (Vstar_le_V6 na nb (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self p))))

/-- Helper: handle a single-place `C'(p)` cubic term `(∑_r linForm (L r) * C(r)) + linForm L₃ * C'(p) + Q₂ = f'`! -/
private theorem mulAsym_typeL_single_Cp {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {f : F2Fun (na + nb)} (hfA : f ∈ ambientSubspace (polyMulF2Asym na nb))
    (p : Fin 3) (L : Fin 3 → Fin (na + nb) → ZMod 2) (L₃ ℓ₁ ℓ₂ ℓ₄ : Fin (na + nb) → ZMod 2)
    (v₆ : F2Fun (na + nb)) (hv₆ : v₆ ∈ V6Subspace na nb)
    (heq : f + v₆ = (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
      linForm L₃ * mulQuadMask na nb (placeMaskCp na nb p) +
      linForm ℓ₁ * linForm ℓ₂ + linForm L₃ * linForm ℓ₄) :
    f ∈ V6Subspace na nb := by
  have hcubic_p2 :
      (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
        linForm L₃ * mulQuadMask na nb (∑ r : Fin 3, (Pi.single (M := fun _ => ZMod 2) p 1 r) • placeMaskCp na nb r) ∈
      polySubspace (na + nb) 2 := by
    have hsum_single : (∑ r : Fin 3, (Pi.single (M := fun _ => ZMod 2) p 1 r) • placeMaskCp na nb r) =
        placeMaskCp na nb p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h; exact absurd (Finset.mem_univ p) h
    rw [hsum_single]
    have hrew : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
        linForm L₃ * mulQuadMask na nb (placeMaskCp na nb p) =
        (f + v₆) + linForm ℓ₁ * linForm ℓ₂ + linForm L₃ * linForm ℓ₄ := by
      rw [heq]
      funext x; simp only [Pi.add_apply]
      have h2 := z2_add_self_m5
      set S := (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x
      set T := (linForm L₃ * mulQuadMask na nb (placeMaskCp na nb p)) x
      set Q1 := (linForm ℓ₁ * linForm ℓ₂) x
      set Q2 := (linForm L₃ * linForm ℓ₄) x
      calc S + T
          = S + T + (Q1 + Q1) + (Q2 + Q2) := by rw [h2 Q1, h2 Q2, add_zero, add_zero]
        _ = (S + T + Q1 + Q2) + Q1 + Q2 := by ring
    rw [hrew]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact ambientSubspace_mulAsym_le_polySubspace na nb
        (Submodule.add_mem _ hfA (V6_le_ambient na nb hv₆))
    · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
    · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
  obtain ⟨cA, cB, hL₃⟩ := (cert.hTypeL_deg3 L L₃ (Pi.single p 1) hcubic_p2).2.1 p rfl
  obtain ⟨qp, w', hqp, hred⟩ := ratLin_mul_placeCp cert.hna cert.hnb p cA cB
  rw [hL₃, hred] at heq
  let L' : Fin 3 → Fin (na + nb) → ZMod 2 := fun r =>
    L r + if r = p then cA • placeVecAp na nb p + cB • placeVecBp na nb p else 0
  have hsumL' :
      (∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) =
      (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
        linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) *
          mulQuadMask na nb (placeMaskC na nb p) := by
    simp only [L', linForm_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte, linForm_add, add_mul]
    · intro r _ hr; simp [hr, linForm_zero]
    · intro h; exact absurd (Finset.mem_univ p) h
  have hL'_p2 : (∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) ∈
      polySubspace (na + nb) 2 := by
    have hrew : (∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) =
        (f + v₆) + qp + linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) * linForm (w' + ℓ₄) +
        linForm ℓ₁ * linForm ℓ₂ := by
      rw [heq, hsumL', linForm_add w' ℓ₄]
      funext x; simp only [Pi.add_apply, Pi.mul_apply]
      have h2 := z2_add_self_m5
      set S := (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x
      set m := linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) x
      set m' := linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
          mulQuadMask na nb (placeMaskC na nb p) x
      set Q1 := linForm ℓ₁ x * linForm ℓ₂ x
      calc S + m'
          = S + m' + (qp x + qp x) + (m * linForm w' x + m * linForm w' x) +
            (m * linForm ℓ₄ x + m * linForm ℓ₄ x) + (Q1 + Q1) := by
              rw [h2, h2, h2, h2, add_zero, add_zero, add_zero, add_zero]
        _ = (S + (qp x + m * linForm w' x + m') + Q1 + m * linForm ℓ₄ x) + qp x +
            m * (linForm w' x + linForm ℓ₄ x) + Q1 := by ring
    rw [hrew]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact ambientSubspace_mulAsym_le_polySubspace na nb
        (Submodule.add_mem _ hfA (V6_le_ambient na nb hv₆))
    · exact ambientSubspace_mulAsym_le_polySubspace na nb (V6_le_ambient na nb hqp)
    · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
    · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
  have hsumL'_V6 : (∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) ∈
      V6Subspace na nb := (mulAsym_deg3_pm0_collapse cert L' hL'_p2).2
  set v₆' := v₆ + qp + ∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)
  have hv₆' : v₆' ∈ V6Subspace na nb :=
    Submodule.add_mem _ (Submodule.add_mem _ hv₆ hqp) hsumL'_V6
  apply mulAsym_typeL_finish cert hfA hv₆' p cA cB (w' + ℓ₄) ℓ₁ ℓ₂
  rw [linForm_add w' ℓ₄]
  have hadd := congrArg (· + qp + ∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) heq
  rw [hsumL'] at hadd
  funext x
  have hx := congrFun hadd x
  simp only [Pi.add_apply, Pi.mul_apply, v₆'] at hx ⊢
  have h2 := z2_add_self_m5
  calc f x + (v₆ x + qp x + (∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) x)
      = (f x + v₆ x) + qp x + ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x +
          linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
            mulQuadMask na nb (placeMaskC na nb p) x) := by rw [hsumL']; simp only [Pi.add_apply, Pi.mul_apply]; ring
    _ = ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x +
          (qp x + linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) x * linForm w' x +
            linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
              mulQuadMask na nb (placeMaskC na nb p) x) +
          linForm ℓ₁ x * linForm ℓ₂ x +
          linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) x * linForm ℓ₄ x) +
          qp x + ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x +
          linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
            mulQuadMask na nb (placeMaskC na nb p) x) := hx
    _ = linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) x * (linForm w' x + linForm ℓ₄ x) +
          linForm ℓ₁ x * linForm ℓ₂ x +
          ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x +
           (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x) +
          (qp x + qp x) +
          (linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
              mulQuadMask na nb (placeMaskC na nb p) x +
           linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
              mulQuadMask na nb (placeMaskC na nb p) x) := by ring
    _ = linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) x * (linForm w' x + linForm ℓ₄ x) +
          linForm ℓ₁ x * linForm ℓ₂ x := by rw [h2, h2, h2, add_zero, add_zero, add_zero]

/-- **Type-L Closure Lemma:** if `u * v + x₀ * y₀ = f ∈ A_F` (`u, v ∈ V*`, `x₀, y₀ ∈ V₆`,
`u * v ∉ polySubspace d 2`), then `f ∈ V₆`! -/
private theorem mulAsym_typeL_mem_V6 {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {u v x₀ y₀ f : F2Fun (na + nb)}
    (hu : u ∈ VstarSubspace na nb) (hv : v ∈ VstarSubspace na nb)
    (hx₀ : x₀ ∈ V6Subspace na nb) (hy₀ : y₀ ∈ V6Subspace na nb)
    (hfA : f ∈ ambientSubspace (polyMulF2Asym na nb))
    (hg_notp2 : u * v ∉ polySubspace (na + nb) 2)
    (hsum : u * v + x₀ * y₀ = f) :
    f ∈ V6Subspace na nb := by
  -- Step 1: Strip constants from u, v, x₀, y₀ (shifting `f` by an element of `V₆`).
  obtain ⟨α₁, c₁, w₁, hu_eq⟩ := Vstar_decomp hu
  obtain ⟨α₂, c₂, w₂, hv_eq⟩ := Vstar_decomp hv
  obtain ⟨γ₁, δ₁, c₃, w₃, hx_eq⟩ := V6_decomp hx₀
  obtain ⟨γ₂, δ₂, c₄, w₄, hy_eq⟩ := V6_decomp hy₀
  let u' := mulQuadMask na nb (qStarMask na nb α₁) + linForm w₁
  let v' := mulQuadMask na nb (qStarMask na nb α₂) + linForm w₂
  let x' := mulQuadMask na nb (q6Mask na nb γ₁ δ₁) + linForm w₃
  let y' := mulQuadMask na nb (q6Mask na nb γ₂ δ₂) + linForm w₄
  have hu'V : u' ∈ V6Subspace na nb :=
    Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb α₁))
      (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace w₁)))
  have hv'V : v' ∈ V6Subspace na nb :=
    Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb α₂))
      (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace w₂)))
  have hx'V : x' ∈ V6Subspace na nb :=
    Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb γ₁ δ₁)
      (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace w₃)))
  have hy'V : y' ∈ V6Subspace na nb :=
    Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb γ₂ δ₂)
      (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace w₄)))
  have hconst_prod : ∀ (A B : F2Fun (na + nb)) (ca cb : ZMod 2),
      (A + constFun ca) * (B + constFun cb) = A * B + (ca • B + cb • A + constFun (ca * cb)) := by
    intro A B ca cb; funext z; simp [constFun]; ring
  have hsh1 : u * v = u' * v' + (c₁ • v' + c₂ • u' + constFun (c₁ * c₂)) := by
    have hu' : u = u' + constFun c₁ := by rw [hu_eq]; funext z; simp only [Pi.add_apply, u']; ring
    have hv' : v = v' + constFun c₂ := by rw [hv_eq]; funext z; simp only [Pi.add_apply, v']; ring
    rw [hu', hv', hconst_prod]
  have hsh2 : x₀ * y₀ = x' * y' + (c₃ • y' + c₄ • x' + constFun (c₃ * c₄)) := by
    have hx' : x₀ = x' + constFun c₃ := by rw [hx_eq]; funext z; simp only [Pi.add_apply, x']; ring
    have hy' : y₀ = y' + constFun c₄ := by rw [hy_eq]; funext z; simp only [Pi.add_apply, y']; ring
    rw [hx', hy', hconst_prod]
  let s_const : F2Fun (na + nb) :=
    (c₁ • v' + c₂ • u' + constFun (c₁ * c₂)) + (c₃ • y' + c₄ • x' + constFun (c₃ * c₄))
  have hs_const_V : s_const ∈ V6Subspace na nb :=
    Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hv'V) (Submodule.smul_mem _ _ hu'V))
        (Vstar_le_V6 na nb (Submodule.mem_sup_left (constFun_mem_affineSubspace _))))
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hy'V) (Submodule.smul_mem _ _ hx'V))
        (Vstar_le_V6 na nb (Submodule.mem_sup_left (constFun_mem_affineSubspace _))))
  have huv'_notp2 : u' * v' ∉ polySubspace (na + nb) 2 := by
    intro hp2
    apply hg_notp2
    rw [hsh1]
    exact Submodule.add_mem _ hp2
      (ambientSubspace_mulAsym_le_polySubspace na nb (V6_le_ambient na nb
        (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hv'V) (Submodule.smul_mem _ _ hu'V))
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (constFun_mem_affineSubspace _))))))
  -- Step 2: Normalize `(α₁, α₂)` and `((γ₁, δ₁), (γ₂, δ₂))` via swap / shear.
  have hnorm_Qstar : ∃ (a₁ a₂ : Fin 3 → ZMod 2) (l₁ l₂ : Fin (na + nb) → ZMod 2) (shA : F2Fun (na + nb)),
      (a₁ = 0 ∨ (a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁ ≠ a₂)) ∧ shA ∈ V6Subspace na nb ∧
      u' * v' = (mulQuadMask na nb (qStarMask na nb a₁) + linForm l₁) *
                (mulQuadMask na nb (qStarMask na nb a₂) + linForm l₂) + shA := by
    by_cases h1 : α₁ = 0
    · exact ⟨α₁, α₂, w₁, w₂, 0, Or.inl h1, Submodule.zero_mem _, by simp [u', v']⟩
    · by_cases h2 : α₂ = 0
      · exact ⟨α₂, α₁, w₂, w₁, 0, Or.inl h2, Submodule.zero_mem _, by simp [u', v', mul_comm]⟩
      · by_cases h12 : α₁ = α₂
        · refine ⟨0, α₂, w₁ + w₂, w₂, v', Or.inl rfl, hv'V, ?_⟩
          have hsum_uv : mulQuadMask na nb (qStarMask na nb 0) + linForm (w₁ + w₂) = u' + v' := by
            dsimp only [u', v']
            rw [h12, linForm_add]
            have hq0 : qStarMask na nb 0 = 0 := by simp [qStarMask]
            rw [hq0, mulQuadMask_zero, zero_add]
            funext z
            simp only [Pi.add_apply]
            have h2 := z2_add_self_m5 (mulQuadMask na nb (qStarMask na nb α₂) z)
            calc linForm w₁ z + linForm w₂ z
                = (mulQuadMask na nb (qStarMask na nb α₂) z + mulQuadMask na nb (qStarMask na nb α₂) z) +
                    (linForm w₁ z + linForm w₂ z) := by rw [h2, zero_add]
              _ = (mulQuadMask na nb (qStarMask na nb α₂) z + linForm w₁ z) +
                    (mulQuadMask na nb (qStarMask na nb α₂) z + linForm w₂ z) := by ring
          rw [hsum_uv]
          calc u' * v' = u' * v' + (v' + v') := by rw [f2fun_add_self_m5 v', add_zero]
            _ = (u' * v' + v' * v') + v' := by rw [f2fun_mul_self_m5 v']; ring
            _ = (u' + v') * v' + v' := by ring
        · exact ⟨α₁, α₂, w₁, w₂, 0, Or.inr ⟨h1, h2, h12⟩, Submodule.zero_mem _, by simp [u', v']⟩
  have hnorm_Q6 : ∃ (g₁ d₁ g₂ d₂ : Fin 3 → ZMod 2) (l₃ l₄ : Fin (na + nb) → ZMod 2) (shB : F2Fun (na + nb)),
      ((g₁ = 0 ∧ d₁ = 0) ∨ ((g₁, d₁) ≠ (0, 0) ∧ (g₂, d₂) ≠ (0, 0) ∧ (g₁, d₁) ≠ (g₂, d₂))) ∧
      shB ∈ V6Subspace na nb ∧
      x' * y' = (mulQuadMask na nb (q6Mask na nb g₁ d₁) + linForm l₃) *
                (mulQuadMask na nb (q6Mask na nb g₂ d₂) + linForm l₄) + shB := by
    by_cases h1 : (γ₁, δ₁) = (0, 0)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      exact ⟨0, 0, γ₂, δ₂, w₃, w₄, 0, Or.inl ⟨rfl, rfl⟩, Submodule.zero_mem _, by simp [x', y']⟩
    · by_cases h2 : (γ₂, δ₂) = (0, 0)
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨0, 0, γ₁, δ₁, w₄, w₃, 0, Or.inl ⟨rfl, rfl⟩, Submodule.zero_mem _, by simp [x', y', mul_comm]⟩
      · by_cases h12 : (γ₁, δ₁) = (γ₂, δ₂)
        · rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩
          refine ⟨0, 0, γ₁, δ₁, w₃ + w₄, w₄, y', Or.inl ⟨rfl, rfl⟩, hy'V, ?_⟩
          have hsum_xy : mulQuadMask na nb (q6Mask na nb 0 0) + linForm (w₃ + w₄) = x' + y' := by
            dsimp only [x', y']
            rw [linForm_add]
            have hq0 : q6Mask na nb 0 0 = 0 := by simp [q6Mask]
            rw [hq0, mulQuadMask_zero, zero_add]
            funext z; simp only [Pi.add_apply]
            have h2 := z2_add_self_m5 (mulQuadMask na nb (q6Mask na nb γ₁ δ₁) z)
            calc linForm w₃ z + linForm w₄ z
                = (mulQuadMask na nb (q6Mask na nb γ₁ δ₁) z + mulQuadMask na nb (q6Mask na nb γ₁ δ₁) z) +
                    (linForm w₃ z + linForm w₄ z) := by rw [h2, zero_add]
              _ = (mulQuadMask na nb (q6Mask na nb γ₁ δ₁) z + linForm w₃ z) +
                    (mulQuadMask na nb (q6Mask na nb γ₁ δ₁) z + linForm w₄ z) := by ring
          rw [hsum_xy]
          calc x' * y' = x' * y' + (y' + y') := by rw [f2fun_add_self_m5 y', add_zero]
            _ = (x' * y' + y' * y') + y' := by rw [f2fun_mul_self_m5 y']; ring
            _ = (x' + y') * y' + y' := by ring
        · exact ⟨γ₁, δ₁, γ₂, δ₂, w₃, w₄, 0, Or.inr ⟨h1, h2, h12⟩, Submodule.zero_mem _, by simp [x', y']⟩
  obtain ⟨a₁, a₂, l₁, l₂, shA, ha_norm, hshA_V, hshA_eq⟩ := hnorm_Qstar
  obtain ⟨g₁, d₁, g₂, d₂, l₃, l₄, shB, hg_norm, hshB_V, hshB_eq⟩ := hnorm_Q6
  set U := mulQuadMask na nb (qStarMask na nb a₁) + linForm l₁
  set V := mulQuadMask na nb (qStarMask na nb a₂) + linForm l₂
  set X := mulQuadMask na nb (q6Mask na nb g₁ d₁) + linForm l₃
  set Y := mulQuadMask na nb (q6Mask na nb g₂ d₂) + linForm l₄
  set sh0 := s_const + shA + shB
  have hsh0_V : sh0 ∈ V6Subspace na nb := Submodule.add_mem _ (Submodule.add_mem _ hs_const_V hshA_V) hshB_V
  have hUV_notp2 : U * V ∉ polySubspace (na + nb) 2 := by
    intro hp2; apply huv'_notp2
    rw [hshA_eq]
    exact Submodule.add_mem _ hp2 (ambientSubspace_mulAsym_le_polySubspace na nb (V6_le_ambient na nb hshA_V))
  have hUVXY : f + sh0 = U * V + X * Y := by
    rw [← hsum, hsh1, hsh2, hshA_eq, hshB_eq]
    funext z; simp only [Pi.add_apply, sh0, s_const]
    have h2 := z2_add_self_m5
    have hcancel : ∀ p q : ZMod 2, p + q + q = p := fun p q => by rw [add_assoc, h2, add_zero]
    ring_nf
    simp [show (2 : ZMod 2) = 0 by decide]
  -- Step 3: Extract bipartite deg-4 matching `deg4(a₁, a₂) = deg4((g₁,d₁), (g₂,d₂))`!
  have hdeg4 : ∀ (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb), i₁ ≠ i₂ → j₁ ≠ j₂ →
      hankelEntry na nb (qStarMask na nb a₁) i₁ j₁ * hankelEntry na nb (qStarMask na nb a₂) i₂ j₂ +
      hankelEntry na nb (qStarMask na nb a₁) i₁ j₂ * hankelEntry na nb (qStarMask na nb a₂) i₂ j₁ +
      hankelEntry na nb (qStarMask na nb a₁) i₂ j₁ * hankelEntry na nb (qStarMask na nb a₂) i₁ j₂ +
      hankelEntry na nb (qStarMask na nb a₁) i₂ j₂ * hankelEntry na nb (qStarMask na nb a₂) i₁ j₁ =
      hankelEntry na nb (q6Mask na nb g₁ d₁) i₁ j₁ * hankelEntry na nb (q6Mask na nb g₂ d₂) i₂ j₂ +
      hankelEntry na nb (q6Mask na nb g₁ d₁) i₁ j₂ * hankelEntry na nb (q6Mask na nb g₂ d₂) i₂ j₁ +
      hankelEntry na nb (q6Mask na nb g₁ d₁) i₂ j₁ * hankelEntry na nb (q6Mask na nb g₂ d₂) i₁ j₂ +
      hankelEntry na nb (q6Mask na nb g₁ d₁) i₂ j₂ * hankelEntry na nb (q6Mask na nb g₂ d₂) i₁ j₁ := by
    intro i₁ i₂ j₁ j₂ hi hj
    have hq4_p3 : mulQuadMask na nb (qStarMask na nb a₁) * mulQuadMask na nb (qStarMask na nb a₂) +
        mulQuadMask na nb (q6Mask na nb g₁ d₁) * mulQuadMask na nb (q6Mask na nb g₂ d₂) ∈
        polySubspace (na + nb) 3 := by
      have hrew : mulQuadMask na nb (qStarMask na nb a₁) * mulQuadMask na nb (qStarMask na nb a₂) +
          mulQuadMask na nb (q6Mask na nb g₁ d₁) * mulQuadMask na nb (q6Mask na nb g₂ d₂) =
          (f + sh0) +
          (mulQuadMask na nb (qStarMask na nb a₁) * linForm l₂ +
            linForm l₁ * mulQuadMask na nb (qStarMask na nb a₂) + linForm l₁ * linForm l₂) +
          (mulQuadMask na nb (q6Mask na nb g₁ d₁) * linForm l₄ +
            linForm l₃ * mulQuadMask na nb (q6Mask na nb g₂ d₂) + linForm l₃ * linForm l₄) := by
        rw [hUVXY]
        funext z; simp only [Pi.add_apply, Pi.mul_apply, U, V, X, Y]
        ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
      rw [hrew]
      have h23 : polySubspace (na + nb) 2 ≤ polySubspace (na + nb) 3 := polySubspace_mono (by omega)
      have h1_p1 : ∀ w, linForm w ∈ polySubspace (na + nb) 1 :=
        fun w => affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace w)
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact h23 (ambientSubspace_mulAsym_le_polySubspace na nb
          (Submodule.add_mem _ hfA (V6_le_ambient na nb hsh0_V)))
      · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact mul_polySubspace_le_add (by omega) (mulQuadMask_mem_polySubspace na nb _) (h1_p1 l₂)
        · rw [mul_comm]; exact mul_polySubspace_le_add (by omega) (mulQuadMask_mem_polySubspace na nb _) (h1_p1 l₁)
        · exact mul_polySubspace_le_add (by omega) (h1_p1 l₁) (h1_p1 l₂)
      · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact mul_polySubspace_le_add (by omega) (mulQuadMask_mem_polySubspace na nb _) (h1_p1 l₄)
        · rw [mul_comm]; exact mul_polySubspace_le_add (by omega) (mulQuadMask_mem_polySubspace na nb _) (h1_p1 l₃)
        · exact mul_polySubspace_le_add (by omega) (h1_p1 l₃) (h1_p1 l₄)
    have hcard : 3 < ({Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₁, Fin.natAdd na j₂} :
        Finset (Fin (na + nb))).card := by
      have hnat_ne : Fin.natAdd na j₁ ≠ Fin.natAdd na j₂ := fun h =>
        hj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simp [hnat_ne]
      · simp [castAdd_ne_natAdd]
      · simp [hi, castAdd_ne_natAdd, Fin.castAdd_inj]
    have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hq4_p3
    rw [map_add, anfCoeffAt_mulQuadMask_mul_mulQuadMask _ _ hi hj,
      anfCoeffAt_mulQuadMask_mul_mulQuadMask _ _ hi hj] at h0
    exact z2_eq_of_add_eq_zero h0
  -- Linear embeddings for `gl2_rebasis` on `Q*` and `Q₆`.
  let embQstar : (Fin 3 → ZMod 2) →ₗ[ZMod 2] F2Fun (na + nb) :=
    { toFun := fun α => mulQuadMask na nb (qStarMask na nb α)
      map_add' := fun α β => by
        rw [mulQuadMask_add]; apply congrArg (mulQuadMask na nb); unfold qStarMask; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r α => by
        dsimp only [RingHom.id_apply]
        rw [← mulQuadMask_smul]; apply congrArg (mulQuadMask na nb)
        unfold qStarMask; simp [Finset.smul_sum, smul_smul] }
  let embQ6 : ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) →ₗ[ZMod 2] F2Fun (na + nb) :=
    { toFun := fun p => mulQuadMask na nb (q6Mask na nb p.1 p.2)
      map_add' := fun p q => by
        rw [mulQuadMask_add]; apply congrArg (mulQuadMask na nb)
        unfold q6Mask; simp [add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun r p => by
        dsimp only [RingHom.id_apply]
        rw [← mulQuadMask_smul]; apply congrArg (mulQuadMask na nb)
        unfold q6Mask; simp [smul_add, Finset.smul_sum, smul_smul] }
  have hQstar_sum : ∀ (w : Fin (na + nb) → ZMod 2) (α : Fin 3 → ZMod 2),
      linForm w * mulQuadMask na nb (qStarMask na nb α) =
        ∑ p : Fin 3, linForm (α p • w) * mulQuadMask na nb (placeMaskC na nb p) := by
    intro w α
    have hq : mulQuadMask na nb (qStarMask na nb α) =
        ∑ p : Fin 3, α p • mulQuadMask na nb (placeMaskC na nb p) := by
      funext z; unfold qStarMask mulQuadMask
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
    rw [hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [linForm_smul, smul_mul_assoc, mul_smul_comm]
  -- Step 4: Branch on the 4 exhaustive cases of `cert.hTypeL_deg4`!
  rcases cert.hTypeL_deg4 a₁ a₂ g₁ d₁ g₂ d₂ ha_norm hg_norm hdeg4 with
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, p, hp1, hp2⟩ |
    ⟨ha1, ha2, ha12, hb1, hb2⟩ |
    ⟨ha1, ha2, ha12, p, x, hx_ne, hp_inA, hx_inA, hp_inB, hx_inB⟩
  · -- **Branch A1 (`a₁ = 0, g₁ = 0, d₁ = 0`):**
    have ha2_ne : a₂ ≠ 0 := by
      intro h0; apply hUV_notp2
      simp only [U, V, h0, qStarMask, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        mulQuadMask_zero, zero_add]
      exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
    let L : Fin 3 → Fin (na + nb) → ZMod 2 := fun r => a₂ r • l₁ + g₂ r • l₃
    have hexpand : f + sh0 =
        (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
        linForm l₃ * mulQuadMask na nb (∑ r : Fin 3, d₂ r • placeMaskCp na nb r) +
        linForm l₁ * linForm l₂ + linForm l₃ * linForm l₄ := by
      rw [hUVXY]
      have hU : U = linForm l₁ := by simp [U, qStarMask, mulQuadMask_zero]
      have hX : X = linForm l₃ := by simp [X, q6Mask, mulQuadMask_zero]
      have hY : Y = mulQuadMask na nb (qStarMask na nb g₂) +
          mulQuadMask na nb (∑ r : Fin 3, d₂ r • placeMaskCp na nb r) + linForm l₄ := by
        simp only [Y, q6Mask, qStarMask, ← mulQuadMask_add]
      rw [hU, hX, hY]
      simp only [V, L, linForm_add, add_mul, Finset.sum_add_distrib, ← hQstar_sum]
      ring
    by_cases hd0 : d₂ = 0
    · -- `d₂ = 0`: `pm = 0` collapse!
      rw [hd0] at hexpand
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, mulQuadMask_zero, mul_zero,
        add_zero] at hexpand
      have hL_p2 : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) ∈
          polySubspace (na + nb) 2 := by
        have hrew : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) =
            (f + sh0) + linForm l₁ * linForm l₂ + linForm l₃ * linForm l₄ := by
          rw [hexpand]; funext z; simp only [Pi.add_apply]
          ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
        rw [hrew]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact ambientSubspace_mulAsym_le_polySubspace na nb
            (Submodule.add_mem _ hfA (V6_le_ambient na nb hsh0_V))
        · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
            (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
            (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
      obtain ⟨hL_rat, hL_V6⟩ := mulAsym_deg3_pm0_collapse cert L hL_p2
      have hex_p : ∃ p : Fin 3, a₂ p = 1 := by
        by_contra hall; push Not at hall
        apply ha2_ne; funext r
        rcases z2_eq_zero_or_one (a₂ r) with h0 | h1
        · exact h0
        · exact absurd h1 (hall r)
      obtain ⟨p, hp⟩ := hex_p
      obtain ⟨cA, cB, hLp⟩ := hL_rat p
      set sh1 := sh0 + ∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)
      have hsh1_V : sh1 ∈ V6Subspace na nb := Submodule.add_mem _ hsh0_V hL_V6
      have hquad : f + sh1 = linForm l₁ * linForm l₂ + linForm l₃ * linForm l₄ := by
        have hadd := congrArg (· + ∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) hexpand
        funext z; have hz := congrFun hadd z
        simp only [Pi.add_apply, sh1] at hz ⊢
        have h2 := z2_add_self_m5
        calc f z + (sh0 z + (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z)
            = (f z + sh0 z) + (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z := by ring
          _ = _ := hz
          _ = linForm l₁ z * linForm l₂ z + linForm l₃ z * linForm l₄ z +
              ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z +
               (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z) := by
                simp only [Pi.mul_apply]; ring
          _ = linForm l₁ z * linForm l₂ z + linForm l₃ z * linForm l₄ z := by rw [h2, add_zero]
      rcases z2_eq_zero_or_one (g₂ p) with hg2p | hg2p
      · -- `L p = l₁` is rational!
        have hl1 : l₁ = cA • placeVecA na nb p + cB • placeVecB na nb p := by
          simpa [L, hp, hg2p] using hLp
        rw [hl1] at hquad
        exact mulAsym_typeL_finish cert hfA hsh1_V p cA cB l₂ l₃ l₄ hquad
      · -- `L p = l₁ + l₃` is rational ⇒ `l₁*l₂ + l₃*l₄ = (l₁+l₃)*l₄ + l₁*(l₂+l₄)`!
        have hl13 : l₁ + l₃ = cA • placeVecA na nb p + cB • placeVecB na nb p := by
          simpa [L, hp, hg2p] using hLp
        apply mulAsym_typeL_finish cert hfA hsh1_V p cA cB l₄ l₁ (l₂ + l₄)
        rw [hquad, ← hl13, linForm_add, linForm_add]
        funext z; simp only [Pi.add_apply, Pi.mul_apply]
        ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
    · by_cases hd1 : ∃ p : Fin 3, d₂ = Pi.single p 1
      · obtain ⟨p, rfl⟩ := hd1
        have hsum_single : (∑ r : Fin 3, (Pi.single (M := fun _ => ZMod 2) p 1 r) • placeMaskCp na nb r) =
            placeMaskCp na nb p := by
          rw [Finset.sum_eq_single p]
          · simp
          · intro r _ hr; simp [Pi.single_eq_of_ne hr]
          · intro h; exact absurd (Finset.mem_univ p) h
        rw [hsum_single] at hexpand
        exact mulAsym_typeL_single_Cp cert hfA p L l₃ l₁ l₂ l₄ sh0 hsh0_V hexpand
      · -- `d₂` has weight `≥ 2`: `l₃ = 0` ⇒ `X = 0` ⇒ `U * V = f + sh0 ∈ polySubspace d 2`, contradiction!
        push Not at hd1
        have hcubic_p2 :
            (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
              linForm l₃ * mulQuadMask na nb (∑ r : Fin 3, d₂ r • placeMaskCp na nb r) ∈
            polySubspace (na + nb) 2 := by
          have hrew : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
              linForm l₃ * mulQuadMask na nb (∑ r : Fin 3, d₂ r • placeMaskCp na nb r) =
              (f + sh0) + linForm l₁ * linForm l₂ + linForm l₃ * linForm l₄ := by
            rw [hexpand]; funext z; simp only [Pi.add_apply]
            ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
          rw [hrew]
          refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
          · exact ambientSubspace_mulAsym_le_polySubspace na nb
              (Submodule.add_mem _ hfA (V6_le_ambient na nb hsh0_V))
          · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
              (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
          · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
              (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        have hl3_0 : l₃ = 0 := (cert.hTypeL_deg3 L l₃ d₂ hcubic_p2).2.2 hd0 hd1
        have hX0 : X = 0 := by simp [X, hl3_0, q6Mask, mulQuadMask_zero, linForm_zero]
        rw [hX0, zero_mul, add_zero] at hUVXY
        exact absurd (hUVXY ▸ ambientSubspace_mulAsym_le_polySubspace na nb
          (Submodule.add_mem _ hfA (V6_le_ambient na nb hsh0_V))) hUV_notp2
  · -- **Branch A2 (`a₁ = 0`, `span{q₃, q₄} = span{C(p), C'(p)}`):**
    have hne : (Pi.single p (1 : ZMod 2), (0 : Fin 3 → ZMod 2)) ≠ ((0 : Fin 3 → ZMod 2), Pi.single p 1) := by
      intro h; have h1 := congrFun (Prod.mk.inj h).1 p; simp at h1
    obtain ⟨l₃', l₄', shR, hshR_cases, hre⟩ :=
      gl2_rebasis embQ6 (g₁, d₁) (g₂, d₂) (Pi.single p 1, 0) (0, Pi.single p 1) l₃ l₄ hp1 hp2 hne
    have hshR_V : shR ∈ V6Subspace na nb := by
      rcases hshR_cases with rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₁ d₁)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₃)))
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₂ d₂)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₄)))
    have hC_p : embQ6 (Pi.single p 1, 0) = mulQuadMask na nb (placeMaskC na nb p) := by
      change mulQuadMask na nb (q6Mask na nb (Pi.single p 1) 0) = _
      apply congrArg (mulQuadMask na nb); unfold q6Mask; simp [Finset.sum_eq_single p]
    have hCp_p : embQ6 (0, Pi.single p 1) = mulQuadMask na nb (placeMaskCp na nb p) := by
      change mulQuadMask na nb (q6Mask na nb 0 (Pi.single p 1)) = _
      apply congrArg (mulQuadMask na nb); unfold q6Mask; simp [Finset.sum_eq_single p]
    rw [hC_p, hCp_p] at hre
    let L : Fin 3 → Fin (na + nb) → ZMod 2 := fun r =>
      a₂ r • l₁ + if r = p then placeVecAp na nb p + placeVecBp na nb p + l₄' else 0
    have hL_sum : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) =
        linForm l₁ * mulQuadMask na nb (qStarMask na nb a₂) +
        linForm (placeVecAp na nb p + placeVecBp na nb p + l₄') *
          mulQuadMask na nb (placeMaskC na nb p) := by
      simp only [L, linForm_add, add_mul, Finset.sum_add_distrib, ← hQstar_sum]
      congr 1
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, linForm_add, add_mul]
      · intro r _ hr; simp [hr, linForm_zero]
      · intro h; exact absurd (Finset.mem_univ p) h
    apply mulAsym_typeL_single_Cp cert hfA p L l₃' l₁ l₂ l₄' (sh0 + shR) (Submodule.add_mem _ hsh0_V hshR_V)
    rw [hL_sum, ← add_assoc, hUVXY]
    have hU : U = linForm l₁ := by simp [U, qStarMask, mulQuadMask_zero]
    have hXY : X * Y = (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
        (mulQuadMask na nb (placeMaskCp na nb p) + linForm l₄') + shR := hre
    rw [hU, hXY]
    have hmul : (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
        (mulQuadMask na nb (placeMaskCp na nb p) + linForm l₄') =
        linForm (placeVecAp na nb p + placeVecBp na nb p + l₄') *
          mulQuadMask na nb (placeMaskC na nb p) +
        linForm l₃' * mulQuadMask na nb (placeMaskCp na nb p) +
        linForm l₃' * linForm l₄' := by
      rw [linForm_add]
      calc (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
            (mulQuadMask na nb (placeMaskCp na nb p) + linForm l₄')
          = mulQuadMask na nb (placeMaskC na nb p) * mulQuadMask na nb (placeMaskCp na nb p) +
            linForm l₄' * mulQuadMask na nb (placeMaskC na nb p) +
            linForm l₃' * mulQuadMask na nb (placeMaskCp na nb p) +
            linForm l₃' * linForm l₄' := by ring
        _ = _ := by rw [placeC_mul_placeCp cert.hna cert.hnb p]; ring
    rw [hmul]
    funext z; simp only [Pi.add_apply, Pi.mul_apply, V]
    ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
  · -- **Branch B1 (`a₁, a₂` indep, `span{q₃, q₄} = span{a₁, a₂}`):**
    have hne : (a₁, (0 : Fin 3 → ZMod 2)) ≠ (a₂, (0 : Fin 3 → ZMod 2)) := fun h =>
      ha12 (Prod.mk.inj h).1
    obtain ⟨l₃', l₄', shR, hshR_cases, hre⟩ :=
      gl2_rebasis embQ6 (g₁, d₁) (g₂, d₂) (a₁, 0) (a₂, 0) l₃ l₄ hb1 hb2 hne
    have hshR_V : shR ∈ V6Subspace na nb := by
      rcases hshR_cases with rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₁ d₁)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₃)))
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₂ d₂)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₄)))
    have hA1 : embQ6 (a₁, 0) = mulQuadMask na nb (qStarMask na nb a₁) := by
      change mulQuadMask na nb (q6Mask na nb a₁ 0) = _; simp [q6Mask, qStarMask]
    have hA2 : embQ6 (a₂, 0) = mulQuadMask na nb (qStarMask na nb a₂) := by
      change mulQuadMask na nb (q6Mask na nb a₂ 0) = _; simp [q6Mask, qStarMask]
    rw [hA1, hA2] at hre
    let L : Fin 3 → Fin (na + nb) → ZMod 2 := fun r => a₁ r • (l₂ + l₄') + a₂ r • (l₁ + l₃')
    have hL_eq : f + (sh0 + shR) =
        (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
        linForm l₁ * linForm l₂ + linForm l₃' * linForm l₄' := by
      rw [← add_assoc, hUVXY]
      have hXY : X * Y = (mulQuadMask na nb (qStarMask na nb a₁) + linForm l₃') *
          (mulQuadMask na nb (qStarMask na nb a₂) + linForm l₄') + shR := hre
      rw [hXY]
      simp only [L, linForm_add, add_mul, Finset.sum_add_distrib, ← hQstar_sum]
      funext z; simp only [Pi.add_apply, Pi.mul_apply, U, V]
      ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
    have hL_p2 : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) ∈
        polySubspace (na + nb) 2 := by
      have hrew : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) =
          (f + (sh0 + shR)) + linForm l₁ * linForm l₂ + linForm l₃' * linForm l₄' := by
        rw [hL_eq]; funext z; simp only [Pi.add_apply]
        ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
      rw [hrew]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact ambientSubspace_mulAsym_le_polySubspace na nb
          (Submodule.add_mem _ hfA (V6_le_ambient na nb (Submodule.add_mem _ hsh0_V hshR_V)))
      · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
          (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
      · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
          (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
    obtain ⟨hL_rat, hL_V6⟩ := mulAsym_deg3_pm0_collapse cert L hL_p2
    set sh1 := (sh0 + shR) + ∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)
    have hsh1_V : sh1 ∈ V6Subspace na nb := Submodule.add_mem _ (Submodule.add_mem _ hsh0_V hshR_V) hL_V6
    have hquad : f + sh1 = linForm l₁ * linForm l₂ + linForm l₃' * linForm l₄' := by
      have hadd := congrArg (· + ∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) hL_eq
      funext z; have hz := congrFun hadd z
      simp only [Pi.add_apply, sh1] at hz ⊢
      have h2 := z2_add_self_m5
      calc f z + (sh0 z + shR z + (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z)
          = f z + (sh0 z + shR z) + (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z := by ring
        _ = _ := hz
        _ = linForm l₁ z * linForm l₂ z + linForm l₃' z * linForm l₄' z +
            ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z +
             (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z) := by
              simp only [Pi.mul_apply]; ring
        _ = linForm l₁ z * linForm l₂ z + linForm l₃' z * linForm l₄' z := by rw [h2, add_zero]
    -- Since `a₁ ≠ a₂`, there exists `p : Fin 3` where `a₁ p ≠ a₂ p`!
    have hex_diff : ∃ p : Fin 3, a₁ p ≠ a₂ p := by
      by_contra hall; push Not at hall
      exact ha12 (funext hall)
    obtain ⟨p, hdiff⟩ := hex_diff
    obtain ⟨cA, cB, hLp⟩ := hL_rat p
    rcases z2_eq_zero_or_one (a₁ p) with h1 | h1 <;> rcases z2_eq_zero_or_one (a₂ p) with h2 | h2
    · exact absurd (h1.trans h2.symm) hdiff
    · -- `L p = l₁ + l₃'` is rational!
      have hl13 : l₁ + l₃' = cA • placeVecA na nb p + cB • placeVecB na nb p := by
        simpa [L, h1, h2] using hLp
      apply mulAsym_typeL_finish cert hfA hsh1_V p cA cB l₄' l₁ (l₂ + l₄')
      rw [hquad, ← hl13, linForm_add, linForm_add]
      funext z; simp only [Pi.add_apply, Pi.mul_apply]
      ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
    · -- `L p = l₂ + l₄'` is rational!
      have hl24 : l₂ + l₄' = cA • placeVecA na nb p + cB • placeVecB na nb p := by
        simpa [L, h1, h2] using hLp
      apply mulAsym_typeL_finish cert hfA hsh1_V p cA cB l₃' (l₁ + l₃') l₂
      rw [hquad, ← hl24, linForm_add, linForm_add]
      funext z; simp only [Pi.add_apply, Pi.mul_apply]
      ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
    · exact absurd (h1.trans h2.symm) hdiff
  · -- **Branch B2 (`q₁ = q₃ = C(p)`, `q₂ = x`, `q₄ = x + C'(p)`):**
    obtain ⟨l₁', l₂', shRA, hshRA_cases, hreA⟩ :=
      gl2_rebasis embQstar a₁ a₂ (Pi.single p 1) x l₁ l₂ hp_inA hx_inA hx_ne.symm
    have hneB : (Pi.single p (1 : ZMod 2), (0 : Fin 3 → ZMod 2)) ≠ (x, Pi.single p 1) := by
      intro h; have h1 := congrFun (Prod.mk.inj h).2 p; simp at h1
    obtain ⟨l₃', l₄', shRB, hshRB_cases, hreB⟩ :=
      gl2_rebasis embQ6 (g₁, d₁) (g₂, d₂) (Pi.single p 1, 0) (x, Pi.single p 1) l₃ l₄ hp_inB hx_inB hneB
    have hshRA_V : shRA ∈ V6Subspace na nb := by
      rcases hshRA_cases with rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb a₁))
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₁)))
      · exact Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb a₂))
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₂)))
    have hshRB_V : shRB ∈ V6Subspace na nb := by
      rcases hshRB_cases with rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₁ d₁)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₃)))
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₂ d₂)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₄)))
    have hA_Cp : embQstar (Pi.single p 1) = mulQuadMask na nb (placeMaskC na nb p) := by
      change mulQuadMask na nb (qStarMask na nb (Pi.single p 1)) = _
      apply congrArg (mulQuadMask na nb); unfold qStarMask; simp
    have hB_Cp : embQ6 (Pi.single p 1, 0) = mulQuadMask na nb (placeMaskC na nb p) := by
      change mulQuadMask na nb (q6Mask na nb (Pi.single p 1) 0) = _
      apply congrArg (mulQuadMask na nb); unfold q6Mask; simp [Finset.sum_eq_single p]
    have hB_xCp : embQ6 (x, Pi.single p 1) =
        mulQuadMask na nb (qStarMask na nb x) + mulQuadMask na nb (placeMaskCp na nb p) := by
      change mulQuadMask na nb (q6Mask na nb x (Pi.single p 1)) = _
      unfold q6Mask qStarMask
      rw [← mulQuadMask_add]; congr 1
      apply congrArg (mulQuadMask na nb)
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h; exact absurd (Finset.mem_univ p) h
    rw [hA_Cp] at hreA
    rw [hB_Cp, hB_xCp] at hreB
    let L : Fin 3 → Fin (na + nb) → ZMod 2 := fun r =>
      x r • (l₁' + l₃') + if r = p then placeVecAp na nb p + placeVecBp na nb p + l₂' + l₄' else 0
    have hL_sum : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) =
        linForm (l₁' + l₃') * mulQuadMask na nb (qStarMask na nb x) +
        linForm (placeVecAp na nb p + placeVecBp na nb p + l₂' + l₄') *
          mulQuadMask na nb (placeMaskC na nb p) := by
      simp only [L, linForm_add, add_mul, Finset.sum_add_distrib, ← hQstar_sum]
      congr 1
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, linForm_add, add_mul]
      · intro r _ hr; simp [hr, linForm_zero]
      · intro h; exact absurd (Finset.mem_univ p) h
    apply mulAsym_typeL_single_Cp cert hfA p L l₃' l₁' l₂' l₄' (sh0 + shRA + shRB)
      (Submodule.add_mem _ (Submodule.add_mem _ hsh0_V hshRA_V) hshRB_V)
    rw [hL_sum]
    have hUV : U * V = (mulQuadMask na nb (placeMaskC na nb p) + linForm l₁') *
        (mulQuadMask na nb (qStarMask na nb x) + linForm l₂') + shRA := hreA
    have hXY : X * Y = (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
        (mulQuadMask na nb (qStarMask na nb x) + mulQuadMask na nb (placeMaskCp na nb p) + linForm l₄') +
        shRB := hreB
    have hcomb : f + (sh0 + shRA + shRB) = (U * V + shRA) + (X * Y + shRB) := by
      rw [← add_assoc, ← add_assoc, hUVXY]
      funext z; simp only [Pi.add_apply]; ring
    rw [hcomb, hUV, hXY]
    have hprod_cancel :
        (mulQuadMask na nb (placeMaskC na nb p) + linForm l₁') *
          (mulQuadMask na nb (qStarMask na nb x) + linForm l₂') +
        (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
          (mulQuadMask na nb (qStarMask na nb x) + mulQuadMask na nb (placeMaskCp na nb p) + linForm l₄') =
        linForm (l₁' + l₃') * mulQuadMask na nb (qStarMask na nb x) +
        linForm (placeVecAp na nb p + placeVecBp na nb p + l₂' + l₄') *
          mulQuadMask na nb (placeMaskC na nb p) +
        linForm l₃' * mulQuadMask na nb (placeMaskCp na nb p) +
        linForm l₁' * linForm l₂' + linForm l₃' * linForm l₄' := by
      have hCCp := placeC_mul_placeCp cert.hna cert.hnb p
      rw [linForm_add] at hCCp
      rw [linForm_add, linForm_add, linForm_add, linForm_add]
      funext z
      have hCCpz := congrFun hCCp z
      simp only [Pi.add_apply, Pi.mul_apply] at hCCpz ⊢
      have heq1 :
          (mulQuadMask na nb (placeMaskC na nb p) z + linForm l₁' z) *
            (mulQuadMask na nb (qStarMask na nb x) z + linForm l₂' z) +
          (mulQuadMask na nb (placeMaskC na nb p) z + linForm l₃' z) *
            (mulQuadMask na nb (qStarMask na nb x) z + mulQuadMask na nb (placeMaskCp na nb p) z +
              linForm l₄' z) =
          (linForm l₁' z + linForm l₃' z) * mulQuadMask na nb (qStarMask na nb x) z +
          mulQuadMask na nb (placeMaskC na nb p) z * mulQuadMask na nb (placeMaskCp na nb p) z +
          (linForm l₂' z + linForm l₄' z) * mulQuadMask na nb (placeMaskC na nb p) z +
          linForm l₃' z * mulQuadMask na nb (placeMaskCp na nb p) z +
          linForm l₁' z * linForm l₂' z + linForm l₃' z * linForm l₄' z +
          (2 : ZMod 2) * (mulQuadMask na nb (placeMaskC na nb p) z *
            mulQuadMask na nb (qStarMask na nb x) z) := by ring
      rw [heq1, hCCpz, show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]
      ring
    funext z
    have hpc := congrFun hprod_cancel z
    simp only [Pi.add_apply, Pi.mul_apply] at hpc ⊢
    have h2 := z2_add_self_m5
    calc _ = ((mulQuadMask na nb (placeMaskC na nb p) + linForm l₁') *
                (mulQuadMask na nb (qStarMask na nb x) + linForm l₂') +
              (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
                (mulQuadMask na nb (qStarMask na nb x) + mulQuadMask na nb (placeMaskCp na nb p) +
                  linForm l₄')) z + (shRA z + shRA z) + (shRB z + shRB z) := by
                simp only [Pi.add_apply, Pi.mul_apply]; ring
      _ = _ := by rw [h2, h2, add_zero, add_zero]; simp only [Pi.add_apply, Pi.mul_apply]; exact hpc

private theorem mulAsym_case2_oneSlack {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {u v : F2Fun (na + nb)} (hu : u ∈ VstarSubspace na nb) (hv : v ∈ VstarSubspace na nb)
    (hg_notA : u * v ∉ ambientSubspace (polyMulF2Asym na nb))
    (hg_notp2 : u * v ∉ polySubspace (na + nb) 2) :
    ∃ W : Submodule (ZMod 2) (F2Fun (na + nb)),
      VstarSubspace na nb ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
      IsMulClosedIn (ambientSubspace (polyMulF2Asym na nb) ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
      ¬ ambientSubspace (polyMulF2Asym na nb) ≤ W := by
  set g := u * v
  set W := V6Subspace na nb ⊔ Submodule.span (ZMod 2) {g}
  refine ⟨W, sup_le_sup_right (Vstar_le_V6 na nb) _, ?_, mulAsym_not_ambient_le_V6 cert hg_notA⟩
  intro x hx y hy hxy
  rcases Submodule.mem_sup.mp hx with ⟨x₀, hx₀, sx, hsx, rfl⟩
  rcases Submodule.mem_span_singleton.mp hsx with ⟨α, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨y₀, hy₀, sy, hsy, rfl⟩
  rcases Submodule.mem_span_singleton.mp hsy with ⟨β, rfl⟩
  rcases Submodule.mem_sup.mp hxy with ⟨f, hfA, sf, hsf, hfeq⟩
  rcases Submodule.mem_span_singleton.mp hsf with ⟨γ, rfl⟩
  have hmem_of_fV6 : f ∈ V6Subspace na nb → f + γ • g ∈ W := fun hfV =>
    Submodule.add_mem _ (Submodule.mem_sup_left hfV)
      (Submodule.mem_sup_right (Submodule.smul_mem _ γ (Submodule.subset_span rfl)))
  rw [← hfeq]
  apply hmem_of_fV6
  rcases z2_eq_zero_or_one α with rfl | rfl <;> rcases z2_eq_zero_or_one β with rfl | rfl
  · -- `α = 0, β = 0`: `x₀ * y₀ = f + γ • g`.
    simp only [zero_smul, add_zero] at hfeq
    rcases z2_eq_zero_or_one γ with rfl | rfl
    · -- `γ = 0`: `f = x₀ * y₀ ∈ A_F` (`quad_prod_rigidity` + `hMinors2`!).
      rw [zero_smul, add_zero] at hfeq
      have hV6_p2 : V6Subspace na nb ≤ polySubspace (na + nb) 2 :=
        (V6_le_ambient na nb).trans (ambientSubspace_mulAsym_le_polySubspace na nb)
      rcases quad_prod_rigidity x₀ y₀ (hV6_p2 hx₀) (hV6_p2 hy₀)
          (hfeq ▸ ambientSubspace_mulAsym_le_polySubspace na nb hfA) with
        ⟨a, b, ha, hb, heq⟩ | ⟨c₁, c₂, c₃, heq⟩
      · obtain ⟨m, aff, haff, hdeq⟩ := ambientSubspace_mulAsym_decomp hfA
        have halt : altMat (mulQuadMask na nb m) = altMat (a * b) := by
          rw [← heq, ← hfeq, hdeq, altMat_add, altMat_eq_zero_of_affine haff, add_zero]
        have hrk : HasAltRankLe 2 (altMat (mulQuadMask na nb m)) := by
          rw [halt]; exact hasAltRankLe_aff_mul_aff ha hb
        obtain ⟨α', rfl⟩ := mulQuadMask_mem_Vstar_of_rk2 cert m hrk
        rw [hdeq]
        exact Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb α'))
          (Vstar_le_V6 na nb (Submodule.mem_sup_left haff))
      · rw [hfeq, heq]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ c₁ hx₀)
          (Submodule.smul_mem _ c₂ hy₀))
          (Submodule.smul_mem _ c₃ (Vstar_le_V6 na nb (Submodule.mem_sup_left (one_mem_affineSubspace _))))
    · -- `γ = 1`: `u * v + x₀ * y₀ = f ∈ A_F` (**Type L**!).
      rw [one_smul] at hfeq
      have hsum : u * v + x₀ * y₀ = f := by
        have hadd := congrArg (· + g) hfeq
        funext z; have hz := congrFun hadd z
        simp only [Pi.add_apply, g] at hz ⊢
        calc (u * v) z + (x₀ * y₀) z = (x₀ * y₀) z + (u * v) z := by ring
          _ = f z + (u * v) z + (u * v) z := hz.symm
          _ = f z := by rw [add_assoc, z2_add_self_m5, add_zero]
      exact mulAsym_typeL_mem_V6 cert hu hv hx₀ hy₀ hfA hg_notp2 hsum
  · -- `α = 0, β = 1`: `x₀ * (y₀ + g) = f + γ • g` (**Type F**!).
    simp only [zero_smul, add_zero, one_smul] at hfeq
    rcases z2_eq_zero_or_one γ with rfl | rfl
    · rw [zero_smul, add_zero] at hfeq
      rw [mul_comm] at hfeq
      exact mulAsym_typeF_mem_V6 cert hg_notA hy₀ hx₀ hfA hfeq.symm
    · rw [one_smul] at hfeq
      have hred : (y₀ + g) * (x₀ + 1) = f + y₀ := by
        calc (y₀ + g) * (x₀ + 1) = x₀ * (y₀ + g) + (y₀ + g) := by ring
          _ = (f + g) + (y₀ + g) := by rw [← hfeq]
          _ = f + y₀ + (g + g) := by ring
          _ = f + y₀ := by rw [f2fun_add_self_m5 g, add_zero]
      have hfyV : f + y₀ ∈ V6Subspace na nb :=
        mulAsym_typeF_mem_V6 cert hg_notA hy₀
          (Submodule.add_mem _ hx₀ (Vstar_le_V6 na nb (Submodule.mem_sup_left (one_mem_affineSubspace _))))
          (Submodule.add_mem _ hfA (V6_le_ambient na nb hy₀)) hred
      have hf_eq : f = (f + y₀) + y₀ := by rw [add_assoc, f2fun_add_self_m5 y₀, add_zero]
      rw [hf_eq]; exact Submodule.add_mem _ hfyV hy₀
  · -- `α = 1, β = 0`: `(x₀ + g) * y₀ = f + γ • g` (**Type F**!).
    simp only [zero_smul, add_zero, one_smul] at hfeq
    rcases z2_eq_zero_or_one γ with rfl | rfl
    · rw [zero_smul, add_zero] at hfeq
      exact mulAsym_typeF_mem_V6 cert hg_notA hx₀ hy₀ hfA hfeq.symm
    · rw [one_smul] at hfeq
      have hred : (x₀ + g) * (y₀ + 1) = f + x₀ := by
        calc (x₀ + g) * (y₀ + 1) = (x₀ + g) * y₀ + (x₀ + g) := by ring
          _ = (f + g) + (x₀ + g) := by rw [← hfeq]
          _ = f + x₀ + (g + g) := by ring
          _ = f + x₀ := by rw [f2fun_add_self_m5 g, add_zero]
      have hfxV : f + x₀ ∈ V6Subspace na nb :=
        mulAsym_typeF_mem_V6 cert hg_notA hx₀
          (Submodule.add_mem _ hy₀ (Vstar_le_V6 na nb (Submodule.mem_sup_left (one_mem_affineSubspace _))))
          (Submodule.add_mem _ hfA (V6_le_ambient na nb hx₀)) hred
      have hf_eq : f = (f + x₀) + x₀ := by rw [add_assoc, f2fun_add_self_m5 x₀, add_zero]
      rw [hf_eq]; exact Submodule.add_mem _ hfxV hx₀
  · -- `α = 1, β = 1`: `(x₀ + g) * (y₀ + g) = (x₀ + g) * (x₀ + y₀ + 1)` (**Type F**!).
    simp only [one_smul] at hfeq
    have hdiag : (x₀ + g) * (y₀ + g) = (x₀ + g) * (x₀ + y₀ + 1) := by
      calc (x₀ + g) * (y₀ + g) = x₀ * y₀ + x₀ * g + g * y₀ + g * g := by ring
        _ = x₀ * y₀ + x₀ * g + g * y₀ + g := by rw [f2fun_mul_self_m5 g]
        _ = x₀ * x₀ + x₀ + x₀ * y₀ + x₀ * g + g * y₀ + g := by
              rw [f2fun_mul_self_m5 x₀, f2fun_add_self_m5 x₀, zero_add]
        _ = (x₀ + g) * (x₀ + y₀ + 1) := by ring
    rw [hdiag] at hfeq
    have hxy1_V : x₀ + y₀ + 1 ∈ V6Subspace na nb :=
      Submodule.add_mem _ (Submodule.add_mem _ hx₀ hy₀)
        (Vstar_le_V6 na nb (Submodule.mem_sup_left (one_mem_affineSubspace _)))
    rcases z2_eq_zero_or_one γ with rfl | rfl
    · rw [zero_smul, add_zero] at hfeq
      exact mulAsym_typeF_mem_V6 cert hg_notA hx₀ hxy1_V hfA hfeq.symm
    · rw [one_smul] at hfeq
      have hred : (x₀ + g) * (x₀ + y₀) = f + x₀ := by
        have h1 : x₀ + y₀ = (x₀ + y₀ + 1) + 1 := by
          rw [add_assoc, f2fun_add_self_m5 (1 : F2Fun (na + nb)), add_zero]
        rw [h1]
        calc (x₀ + g) * (x₀ + y₀ + 1 + 1) = (x₀ + g) * (x₀ + y₀ + 1) + (x₀ + g) := by ring
          _ = (f + g) + (x₀ + g) := by rw [← hfeq]
          _ = f + x₀ + (g + g) := by ring
          _ = f + x₀ := by rw [f2fun_add_self_m5 g, add_zero]
      have hfxV : f + x₀ ∈ V6Subspace na nb :=
        mulAsym_typeF_mem_V6 cert hg_notA hx₀ (Submodule.add_mem _ hx₀ hy₀)
          (Submodule.add_mem _ hfA (V6_le_ambient na nb hx₀)) hred
      have hf_eq : f = (f + x₀) + x₀ := by rw [add_assoc, f2fun_add_self_m5 x₀, add_zero]
      rw [hf_eq]; exact Submodule.add_mem _ hfxV hx₀

/-- **Unified 1-Slack Multiplicative Complexity Floor (`mulAsym_mc_ge_r1_add_two`):**
Any `MulAsymOneSlackCert na nb` unconditionally proves `na + nb + 1 ≤ C.mcSize` (i.e. `r₁ + 2 ≤ MC`)
for EVERY unrestricted-depth `MCCircuit (na + nb) (na + nb - 1)` computing `polyMulF2Asym na nb`! -/
theorem mulAsym_mc_ge_r1_add_two {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    (C : MCCircuit (na + nb) (na + nb - 1))
    (hC : ∀ x, C.eval x = polyMulF2Asym na nb x) :
    (na + nb - 1) + 2 ≤ C.mcSize := by
  have hProper : ¬ ambientSubspace (polyMulF2Asym na nb) ≤ VstarSubspace na nb := by
    intro hle
    have hnot := mulAsym_not_ambient_le_V6 cert (g := fun _ => 0)
    -- Directly use `cert.hNotQ6`:
    obtain ⟨r₀, hr₀⟩ := cert.hNotQ6
    have hmem : mulQuadMask na nb (Pi.single r₀ 1) ∈ VstarSubspace na nb :=
      hle (mulQuadMask_mem_ambientSubspace na nb _)
    obtain ⟨α, c, w, heq⟩ := Vstar_decomp hmem
    apply hr₀ α 0
    have hna : 1 ≤ na := by have := cert.hna; omega
    have hnb : 1 ≤ nb := by have := cert.hnb; omega
    funext r
    have hpair : ∃ (i : Fin na) (j : Fin nb), i.val + j.val = r.val := by
      by_cases hlt : r.val < nb
      · exact ⟨⟨0, by omega⟩, ⟨r.val, hlt⟩, by simp⟩
      · exact ⟨⟨r.val - (nb - 1), by have := r.isLt; omega⟩, ⟨nb - 1, by omega⟩, by simp only []; omega⟩
    obtain ⟨i, j, hij⟩ := hpair
    have halt := congrArg (fun f => altMat f (Fin.castAdd nb i) (Fin.natAdd na j)) heq
    rw [altMat_add, altMat_add, altMat_eq_zero_of_affine (constFun_mem_affineSubspace _),
      altMat_eq_zero_of_affine (linForm_mem_affineSubspace _)] at halt
    simp only [Matrix.add_apply, Matrix.zero_apply, add_zero, altMat_mulQuadMask_AB,
      hankelEntry] at halt
    have hreq : (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1)) = r := Fin.ext hij
    rw [hreq] at halt
    simpa [q6Mask, qStarMask] using halt.symm
  refine mc_ge_of_oneSlack_closure (polyMulF2Asym na nb) (VstarSubspace na nb)
    le_sup_left (mulAsym_zeroSlack_closed cert) hProper
    (ambientSubspace_mulAsym_finrank (by have := cert.hna; omega) (by have := cert.hnb; omega))
    ?_ C hC
  intro u hu v hv huv_notA
  by_cases hp2 : u * v ∈ polySubspace (na + nb) 2
  · exact mulAsym_case1_oneSlack cert hu hv huv_notA hp2
  · exact mulAsym_case2_oneSlack cert hu hv huv_notA hp2

/-- Full-`B₂` transfer of `mulAsym_mc_ge_r1_add_two`. -/
theorem mulAsym_b2_nonlinear_ge_r1_add_two {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    (C : B2Circuit (na + nb) (na + nb - 1))
    (hC : ∀ x, C.eval x = polyMulF2Asym na nb x) :
    (na + nb - 1) + 2 ≤ C.nonlinearGateCount := by
  let M : MCCircuit (na + nb) (na + nb - 1) := b2Circuit_to_mcCircuit C
  have hM : ∀ x, M.eval x = polyMulF2Asym na nb x := fun x =>
    (b2Circuit_to_mcCircuit_eval C x).trans (hC x)
  have h := mulAsym_mc_ge_r1_add_two cert M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-! ### 1.4 Concrete Unconditional Instantiations: `MC(Mul₄,₅) ≥ 10`, `MC(Mul₅) ≥ 11 > 10`, & `MC(Mul₅) ≤ 13` -/

/-- Bitmask-to-vector decoding `x ↦ (r ↦ x.testBit r)`. -/
def maskOfNat (r₁ x : ℕ) : Fin r₁ → ZMod 2 :=
  fun r => boolToZ2 (x.testBit r.val)

/-- Vector-to-bitmask encoding `m ↦ ∑_{m r = 1} 2^r`. -/
def natOfMask {r₁ : ℕ} (m : Fin r₁ → ZMod 2) : ℕ :=
  ∑ r : Fin r₁, if m r = 1 then 2 ^ r.val else 0

/-- Parity of the low `r₁` bits of `z : ℕ`. -/
def parityBits (r₁ z : ℕ) : Bool :=
  (List.range r₁).foldl (fun acc i => xor acc (z.testBit i)) false

private theorem sum_pow_two_fin (n : ℕ) : (∑ r : Fin n, 2 ^ r.val) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega

private theorem natOfMask_lt {r₁ : ℕ} (m : Fin r₁ → ZMod 2) : natOfMask m < 2 ^ r₁ := by
  unfold natOfMask
  have hle : (∑ r : Fin r₁, if m r = 1 then 2 ^ r.val else 0) ≤ ∑ r : Fin r₁, 2 ^ r.val :=
    Finset.sum_le_sum fun r _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
  have hsum := sum_pow_two_fin r₁
  omega

private theorem testBit_add_bit_pow {a n k : ℕ} (ha : a < 2 ^ n) (b : Bool) :
    (a + if b then 2 ^ n else 0).testBit k =
      if k < n then a.testBit k else if k = n then b else false := by
  have hdiv : ∀ m : ℕ, n ≤ m → a / 2 ^ m = 0 := fun m hm =>
    Nat.div_eq_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hm))
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    by_cases hlt : k < n
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hge : n ≤ k := by omega
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv k hge]
      split_ifs <;> rfl
  · simp only [↓reduceIte]
    by_cases hlt : k < n
    · simp only [hlt, ↓reduceIte]
      have hpow : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have heven : 2 ∣ 2 ^ (n - k) := by
        obtain ⟨t, ht⟩ : ∃ t, n - k = t + 1 := ⟨n - k - 1, by omega⟩
        rw [ht, pow_succ]; exact dvd_mul_left 2 _
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
      obtain ⟨q, hq⟩ := heven
      rw [hq]
      simp [Nat.add_mul_mod_self_left]
    · by_cases heq : k = n
      · subst heq
        simp only [lt_irrefl, ↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hq : (a + 2 ^ k) / 2 ^ k = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha]
        rw [hq]; decide
      · simp only [hlt, heq, ↓reduceIte]
        have hgt : n + 1 ≤ k := by omega
        have hlt2 : a + 2 ^ n < 2 ^ k := by
          have h1 : a + 2 ^ n < 2 ^ (n + 1) := by rw [pow_succ]; omega
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hgt)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt2]; rfl

private theorem testBit_natOfMask {r₁ : ℕ} (m : Fin r₁ → ZMod 2) (r : Fin r₁) :
    (natOfMask m).testBit r.val = decide (m r = 1) := by
  induction r₁ with
  | zero => exact Fin.elim0 r
  | succ k ih =>
      let m' : Fin k → ZMod 2 := fun i => m i.castSucc
      have hsplit : natOfMask m = natOfMask m' + if decide (m (Fin.last k) = 1) then 2 ^ k else 0 := by
        unfold natOfMask m'
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, decide_eq_true_eq]
      rw [hsplit, testBit_add_bit_pow (natOfMask_lt m')]
      by_cases hlt : r.val < k
      · simp only [hlt, ↓reduceIte]
        have hreq : r = (⟨r.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
        have := ih m' ⟨r.val, hlt⟩
        simpa [m', ← hreq] using this
      · have hkeq : r.val = k := by omega
        have hreq : r = Fin.last k := Fin.ext hkeq
        simp [hreq]

private theorem maskOfNat_natOfMask {r₁ : ℕ} (m : Fin r₁ → ZMod 2) :
    maskOfNat r₁ (natOfMask m) = m := by
  funext r
  unfold maskOfNat
  rw [testBit_natOfMask]
  rcases z2_eq_zero_or_one (m r) with h0 | h1
  · simp [h0, boolToZ2]
  · simp [h1, boolToZ2]

private theorem dotProduct_maskOfNat {r₁ : ℕ} (x y : ℕ) :
    dotProduct (maskOfNat r₁ x) (maskOfNat r₁ y) = boolToZ2 (parityBits r₁ (x &&& y)) := by
  induction r₁ with
  | zero => simp [dotProduct, parityBits, boolToZ2]
  | succ k ih =>
      unfold dotProduct parityBits at ih ⊢
      rw [Fin.sum_univ_castSucc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [Fin.val_castSucc, Fin.val_last, maskOfNat] at ih ⊢
      rw [ih, boolToZ2_xor, Nat.testBit_and, boolToZ2_and]

/-- **Degree-2 Alternating-Matrix Zero Criterion (`mem_affineSubspace_of_altMat_eq_zero`):**
Any `g ∈ polySubspace d 2` whose alternating matrix `altMat g` vanishes identically lies in
`affineSubspace d`! -/
private theorem mem_affineSubspace_of_altMat_eq_zero {d : ℕ} {g : F2Fun d}
    (hp2 : g ∈ polySubspace d 2) (halt : altMat g = 0) :
    g ∈ affineSubspace d := by
  have hexp : g = ∑ S : Finset (Fin d), anfCoeffAt S g • monomialEvalZ2 S := by
    funext x
    have h1 := f2_anf_expansion (f2ToBool g) x
    have h2 : boolToZ2 (f2ToBool g x) = g x := congrFun (boolFunToZ2_f2ToBool g) x
    rw [← h2, h1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    rw [← anfCoeffAt_boolFunToZ2, boolFunToZ2_f2ToBool]
  rw [hexp]
  refine Submodule.sum_mem _ fun S _ => ?_
  by_cases h0 : S.card = 0
  · rw [Finset.card_eq_zero.mp h0]
    have h1 : monomialEvalZ2 (∅ : Finset (Fin d)) = 1 := by funext x; simp [monomialEvalZ2]
    rw [h1]; exact Submodule.smul_mem _ _ (one_mem_affineSubspace d)
  · by_cases h1 : S.card = 1
    · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1
      have hk : monomialEvalZ2 ({k} : Finset (Fin d)) = fun x => boolToZ2 (x k) := by
        funext x; simp [monomialEvalZ2]
      rw [hk]; exact Submodule.smul_mem _ _ (coord_mem_affineSubspace d k)
    · by_cases h2 : S.card = 2
      · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
        have hcube : f2Cube ({i, j} : Finset (Fin d)) =
            {fun _ => false, basisVec i, basisVec j, basisVec2 i j} := by
          ext x
          simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hx
            cases hxi : x i <;> cases hxj : x j
            · left; funext k; by_cases hki : k = i
              · subst hki; exact hxi
              · by_cases hkj : k = j
                · subst hkj; exact hxj
                · exact hx k (by simp [hki, hkj])
            · right; right; left; funext k; by_cases hki : k = i
              · subst hki; simp [basisVec, hij, hxi]
              · by_cases hkj : k = j
                · subst hkj; simp [basisVec, hxj]
                · simp [basisVec, hkj, hx k (by simp [hki, hkj])]
            · right; left; funext k; by_cases hki : k = i
              · subst hki; simp [basisVec, hxi]
              · by_cases hkj : k = j
                · subst hkj; simp [basisVec, hij.symm, hxj]
                · simp [basisVec, hki, hx k (by simp [hki, hkj])]
            · right; right; right; funext k; by_cases hki : k = i
              · subst hki; simp [basisVec2, hij, hxi]
              · by_cases hkj : k = j
                · subst hkj; simp [basisVec2, hij.symm, hxj]
                · simp [basisVec2, hki, hkj, hx k (by simp [hki, hkj])]
          · rintro (rfl | rfl | rfl | rfl) k hk
            · rfl
            · have hki : k ≠ i := fun h => hk (by simp [h])
              simp [basisVec, hki]
            · have hkj : k ≠ j := fun h => hk (by simp [h])
              simp [basisVec, hkj]
            · have hki : k ≠ i := fun h => hk (by simp [h])
              have hkj : k ≠ j := fun h => hk (by simp [h])
              simp [basisVec2, hki, hkj]
        have hne01 : (fun _ : Fin d => false) ≠ basisVec i := fun h => by
          have := congrFun h i; simp [basisVec] at this
        have hne02 : (fun _ : Fin d => false) ≠ basisVec j := fun h => by
          have := congrFun h j; simp [basisVec] at this
        have hne03 : (fun _ : Fin d => false) ≠ basisVec2 i j := fun h => by
          have := congrFun h i; simp [basisVec2, hij] at this
        have hne12 : basisVec i ≠ basisVec j := fun h => by
          have := congrFun h i; simp [basisVec, hij] at this
        have hne13 : basisVec i ≠ basisVec2 i j := fun h => by
          have := congrFun h j; simp [basisVec, basisVec2, hij.symm] at this
        have hne23 : basisVec j ≠ basisVec2 i j := fun h => by
          have := congrFun h i; simp [basisVec, basisVec2, hij] at this
        have hanf : anfCoeffAt ({i, j} : Finset (Fin d)) g = altMat g i j := by
          change ∑ x ∈ f2Cube ({i, j} : Finset (Fin d)), g x = _
          rw [hcube, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          · simp [altMat, SecpBeyond256MCFloor.parallelogramFunctional]; ring
          · simp [hne23]
          · simp [hne12, hne13]
          · simp [hne01, hne02, hne03]
        have hzero : anfCoeffAt ({i, j} : Finset (Fin d)) g = 0 := by
          rw [hanf, halt]; rfl
        rw [hzero, zero_smul]; exact Submodule.zero_mem _
      · have hgt : 2 < S.card := by omega
        rw [anfCoeffAt_eq_zero_of_mem_polySubspace hgt hp2, zero_smul]
        exact Submodule.zero_mem _

/-- Pure-`Bool` `2×2` and `3×3` Hankel determinants & bipartite degree-4 checkers. -/
private def det2Bool (k i1 i2 j1 j2 : ℕ) : Bool :=
  xor (k.testBit (i1 + j1) && k.testBit (i2 + j2)) (k.testBit (i1 + j2) && k.testBit (i2 + j1))

private def det3Bool (k i0 i1 i2 j0 j1 j2 : ℕ) : Bool :=
  xor
    (xor (k.testBit (i0 + j0) && det2Bool k i1 i2 j1 j2)
         (k.testBit (i0 + j1) && det2Bool k i1 i2 j0 j2))
    (k.testBit (i0 + j2) && det2Bool k i1 i2 j0 j1)

private def deg4Bool (k1 k2 i1 i2 j1 j2 : ℕ) : Bool :=
  xor
    (xor (k1.testBit (i1 + j1) && k2.testBit (i2 + j2))
         (k1.testBit (i1 + j2) && k2.testBit (i2 + j1)))
    (xor (k1.testBit (i2 + j1) && k2.testBit (i1 + j2))
         (k1.testBit (i2 + j2) && k2.testBit (i1 + j1)))

private def sig4Nat (quads : List (ℕ × ℕ × ℕ × ℕ)) (k1 k2 : ℕ) : ℕ :=
  quads.foldl
    (fun acc q => acc * 2 + if deg4Bool k1 k2 q.1 q.2.1 q.2.2.1 q.2.2.2 then 1 else 0) 0

private def altMulVecZeroBool (na nb m w : ℕ) : Bool :=
  (List.range na).all (fun i =>
    !(List.range nb).foldl (fun acc j => xor acc (m.testBit (i + j) && w.testBit (na + j))) false) &&
  (List.range nb).all (fun j =>
    !(List.range na).foldl (fun acc i => xor acc (m.testBit (i + j) && w.testBit i)) false)

private theorem testBit_one_shiftLeft (k idx : ℕ) :
    (1 <<< k).testBit idx = decide (k = idx) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hle : k ≤ idx
  · by_cases heq : k = idx
    · subst heq; simp
    · have hpos : 1 ≤ idx - k := by omega
      have hdiv : 1 / 2 ^ (idx - k) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
      simp only [hle, decide_true, Bool.true_and, heq, decide_false]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
  · have hne : k ≠ idx := by omega
    simp [hle, hne]

private theorem det2Bool_to_hankel_det {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (i1 i2 : Fin na) (j1 j2 : Fin nb)
    (h : det2Bool (natOfMask m) i1.val i2.val j1.val j2.val = true) :
    (Matrix.of fun u v : Fin 2 => hankelEntry na nb m (![i1, i2] u) (![j1, j2] v)).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsub : ∀ a b : ZMod 2, a - b = a + b := fun a b => by
    rcases z2_eq_zero_or_one a with rfl | rfl <;> rcases z2_eq_zero_or_one b with rfl | rfl <;> decide
  rw [hsub]
  have hbit : ∀ (i : Fin na) (j : Fin nb),
      hankelEntry na nb m i j = boolToZ2 ((natOfMask m).testBit (i.val + j.val)) := fun i j => by
    unfold hankelEntry
    conv_lhs => rw [← maskOfNat_natOfMask m]
    rfl
  rw [hbit, hbit, hbit, hbit, ← boolToZ2_and, ← boolToZ2_and, ← boolToZ2_xor]
  change boolToZ2 (det2Bool (natOfMask m) i1.val i2.val j1.val j2.val) ≠ 0
  rw [h]; decide

private theorem det3Bool_to_not_hasAltRankLe4 {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (i0 i1 i2 : Fin na) (j0 j1 j2 : Fin nb)
    (h : det3Bool (natOfMask m) i0.val i1.val i2.val j0.val j1.val j2.val = true) :
    ¬ HasAltRankLe 4 (altMat (mulQuadMask na nb m)) := by
  have hdet : (Matrix.of fun u v : Fin 3 =>
      hankelEntry na nb m (![i0, i1, i2] u) (![j0, j1, j2] v)).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsub : ∀ a b : ZMod 2, a - b = a + b := fun a b => by
      rcases z2_eq_zero_or_one a with rfl | rfl <;> rcases z2_eq_zero_or_one b with rfl | rfl <;> decide
    have hbit : ∀ (i : Fin na) (j : Fin nb),
        hankelEntry na nb m i j = boolToZ2 ((natOfMask m).testBit (i.val + j.val)) := fun i j => by
      unfold hankelEntry
      conv_lhs => rw [← maskOfNat_natOfMask m]
      rfl
    have hdet_eq :
        hankelEntry na nb m i0 j0 * hankelEntry na nb m i1 j1 * hankelEntry na nb m i2 j2 -
        hankelEntry na nb m i0 j0 * hankelEntry na nb m i1 j2 * hankelEntry na nb m i2 j1 -
        hankelEntry na nb m i0 j1 * hankelEntry na nb m i1 j0 * hankelEntry na nb m i2 j2 +
        hankelEntry na nb m i0 j1 * hankelEntry na nb m i1 j2 * hankelEntry na nb m i2 j0 +
        hankelEntry na nb m i0 j2 * hankelEntry na nb m i1 j0 * hankelEntry na nb m i2 j1 -
        hankelEntry na nb m i0 j2 * hankelEntry na nb m i1 j1 * hankelEntry na nb m i2 j0 =
        (hankelEntry na nb m i0 j0 *
          (hankelEntry na nb m i1 j1 * hankelEntry na nb m i2 j2 +
           hankelEntry na nb m i1 j2 * hankelEntry na nb m i2 j1) +
         hankelEntry na nb m i0 j1 *
          (hankelEntry na nb m i1 j0 * hankelEntry na nb m i2 j2 +
           hankelEntry na nb m i1 j2 * hankelEntry na nb m i2 j0)) +
        hankelEntry na nb m i0 j2 *
          (hankelEntry na nb m i1 j0 * hankelEntry na nb m i2 j1 +
           hankelEntry na nb m i1 j1 * hankelEntry na nb m i2 j0) := by
      simp only [hsub]; ring
    rw [hdet_eq]
    simp only [hbit, ← boolToZ2_and, ← boolToZ2_xor]
    change boolToZ2 (det3Bool (natOfMask m) i0.val i1.val i2.val j0.val j1.val j2.val) ≠ 0
    rw [h]; decide
  have hge := finrank_colSpace_altMat_ge_of_hankel_det_ne_zero m ![i0, i1, i2] ![j0, j1, j2] hdet
  intro hrk
  unfold HasAltRankLe at hrk
  omega

private theorem deg4Bool_iff {na nb : ℕ} (m₁ m₂ : Fin (na + nb - 1) → ZMod 2)
    (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb) :
    deg4Bool (natOfMask m₁) (natOfMask m₂) i₁.val i₂.val j₁.val j₂.val = true ↔
      hankelEntry na nb m₁ i₁ j₁ * hankelEntry na nb m₂ i₂ j₂ +
      hankelEntry na nb m₁ i₁ j₂ * hankelEntry na nb m₂ i₂ j₁ +
      hankelEntry na nb m₁ i₂ j₁ * hankelEntry na nb m₂ i₁ j₂ +
      hankelEntry na nb m₁ i₂ j₂ * hankelEntry na nb m₂ i₁ j₁ ≠ 0 := by
  have hbit : ∀ (m : Fin (na + nb - 1) → ZMod 2) (i : Fin na) (j : Fin nb),
      hankelEntry na nb m i j = boolToZ2 ((natOfMask m).testBit (i.val + j.val)) := fun m i j => by
    unfold hankelEntry; conv_lhs => rw [← maskOfNat_natOfMask m]
    rfl
  have hsum :
      hankelEntry na nb m₁ i₁ j₁ * hankelEntry na nb m₂ i₂ j₂ +
      hankelEntry na nb m₁ i₁ j₂ * hankelEntry na nb m₂ i₂ j₁ +
      hankelEntry na nb m₁ i₂ j₁ * hankelEntry na nb m₂ i₁ j₂ +
      hankelEntry na nb m₁ i₂ j₂ * hankelEntry na nb m₂ i₁ j₁ =
      boolToZ2 (deg4Bool (natOfMask m₁) (natOfMask m₂) i₁.val i₂.val j₁.val j₂.val) := by
    unfold deg4Bool
    simp only [hbit, boolToZ2_xor, boolToZ2_and]
    ring
  rw [hsum]
  cases deg4Bool (natOfMask m₁) (natOfMask m₂) i₁.val i₂.val j₁.val j₂.val <;> decide

private theorem sig4Nat_eq_of_all_deg4_eq {na nb : ℕ}
    (quads : List (ℕ × ℕ × ℕ × ℕ))
    (hvalid : quads.all (fun q => decide (q.1 < na ∧ q.2.1 < na ∧ q.1 ≠ q.2.1 ∧
      q.2.2.1 < nb ∧ q.2.2.2 < nb ∧ q.2.2.1 ≠ q.2.2.2)) = true)
    (a₁ a₂ b₁ b₂ : Fin (na + nb - 1) → ZMod 2)
    (heq : ∀ (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb), i₁ ≠ i₂ → j₁ ≠ j₂ →
      hankelEntry na nb a₁ i₁ j₁ * hankelEntry na nb a₂ i₂ j₂ +
      hankelEntry na nb a₁ i₁ j₂ * hankelEntry na nb a₂ i₂ j₁ +
      hankelEntry na nb a₁ i₂ j₁ * hankelEntry na nb a₂ i₁ j₂ +
      hankelEntry na nb a₁ i₂ j₂ * hankelEntry na nb a₂ i₁ j₁ =
      hankelEntry na nb b₁ i₁ j₁ * hankelEntry na nb b₂ i₂ j₂ +
      hankelEntry na nb b₁ i₁ j₂ * hankelEntry na nb b₂ i₂ j₁ +
      hankelEntry na nb b₁ i₂ j₁ * hankelEntry na nb b₂ i₁ j₂ +
      hankelEntry na nb b₁ i₂ j₂ * hankelEntry na nb b₂ i₁ j₁) :
    sig4Nat quads (natOfMask a₁) (natOfMask a₂) = sig4Nat quads (natOfMask b₁) (natOfMask b₂) := by
  have hpoint : ∀ q ∈ quads,
      deg4Bool (natOfMask a₁) (natOfMask a₂) q.1 q.2.1 q.2.2.1 q.2.2.2 =
      deg4Bool (natOfMask b₁) (natOfMask b₂) q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    intro q hq
    have hv := of_decide_eq_true (List.all_eq_true.mp hvalid q hq)
    rcases hv with ⟨hi1, hi2, hine, hj1, hj2, hjne⟩
    have h1 := deg4Bool_iff a₁ a₂ ⟨q.1, hi1⟩ ⟨q.2.1, hi2⟩ ⟨q.2.2.1, hj1⟩ ⟨q.2.2.2, hj2⟩
    have h2 := deg4Bool_iff b₁ b₂ ⟨q.1, hi1⟩ ⟨q.2.1, hi2⟩ ⟨q.2.2.1, hj1⟩ ⟨q.2.2.2, hj2⟩
    have hhe := heq ⟨q.1, hi1⟩ ⟨q.2.1, hi2⟩ ⟨q.2.2.1, hj1⟩ ⟨q.2.2.2, hj2⟩
      (fun h => hine (congrArg Fin.val h)) (fun h => hjne (congrArg Fin.val h))
    have hiff : deg4Bool (natOfMask a₁) (natOfMask a₂) q.1 q.2.1 q.2.2.1 q.2.2.2 = true ↔
        deg4Bool (natOfMask b₁) (natOfMask b₂) q.1 q.2.1 q.2.2.1 q.2.2.2 = true := by
      rw [h1, h2, hhe]
    cases ha : deg4Bool (natOfMask a₁) (natOfMask a₂) q.1 q.2.1 q.2.2.1 q.2.2.2 <;>
      cases hb : deg4Bool (natOfMask b₁) (natOfMask b₂) q.1 q.2.1 q.2.2.1 q.2.2.2 <;> simp_all
  have hfold : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)) (init : ℕ),
      (∀ q ∈ l, q ∈ quads) →
      l.foldl (fun acc q => acc * 2 + if deg4Bool (natOfMask a₁) (natOfMask a₂) q.1 q.2.1 q.2.2.1 q.2.2.2 then 1 else 0) init =
      l.foldl (fun acc q => acc * 2 + if deg4Bool (natOfMask b₁) (natOfMask b₂) q.1 q.2.1 q.2.2.1 q.2.2.2 then 1 else 0) init := by
    intro l
    induction l with
    | nil => intro init _; rfl
    | cons q qs ih =>
        intro init hmem
        simp only [List.foldl_cons, hpoint q (hmem q (by simp))]
        exact ih _ fun x hx => hmem x (by simp [hx])
  unfold sig4Nat
  exact hfold quads 0 fun q hq => hq

private theorem altMulVec_eq_zero_of_bool {na nb m w : ℕ}
    (h : altMulVecZeroBool na nb m w = true) :
    altMat (mulQuadMask na nb (maskOfNat (na + nb - 1) m)) *ᵥ maskOfNat (na + nb) w = 0 := by
  have hfold_sum : ∀ (n : ℕ) (f : ℕ → Bool),
      (∑ i : Fin n, boolToZ2 (f i.val)) =
      boolToZ2 ((List.range n).foldl (fun acc i => xor acc (f i)) false) := by
    intro n f
    induction n with
    | zero => simp [boolToZ2]
    | succ k ih =>
        rw [Fin.sum_univ_castSucc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih, boolToZ2_xor]
  unfold altMulVecZeroBool at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hA, hB⟩
  funext r
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [Fin.sum_univ_add]
  by_cases hlt : r.val < na
  · let i₀ : Fin na := ⟨r.val, hlt⟩
    have hreq : r = Fin.castAdd nb i₀ := Fin.ext rfl
    rw [hreq]
    have h1 : (∑ i : Fin na, altMat (mulQuadMask na nb (maskOfNat (na + nb - 1) m))
        (Fin.castAdd nb i₀) (Fin.castAdd nb i) * maskOfNat (na + nb) w (Fin.castAdd nb i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [altMat_mulQuadMask_AA, zero_mul]
    rw [h1, zero_add]
    have h2 : (∑ j : Fin nb, altMat (mulQuadMask na nb (maskOfNat (na + nb - 1) m))
        (Fin.castAdd nb i₀) (Fin.natAdd na j) * maskOfNat (na + nb) w (Fin.natAdd na j)) =
        ∑ j : Fin nb, boolToZ2 (m.testBit (i₀.val + j.val) && w.testBit (na + j.val)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [altMat_mulQuadMask_AB, hankelEntry, maskOfNat, maskOfNat, boolToZ2_and]
      rfl
    rw [h2, hfold_sum nb (fun j => m.testBit (i₀.val + j) && w.testBit (na + j))]
    have hiA := List.all_eq_true.mp hA i₀.val (List.mem_range.mpr i₀.isLt)
    have hfalse : (List.range nb).foldl
        (fun acc j => xor acc (m.testBit (i₀.val + j) && w.testBit (na + j))) false = false := by
      cases hx : (List.range nb).foldl
        (fun acc j => xor acc (m.testBit (i₀.val + j) && w.testBit (na + j))) false <;> simp_all
    rw [hfalse]; rfl
  · let j₀ : Fin nb := ⟨r.val - na, by omega⟩
    have hreq : r = Fin.natAdd na j₀ := Fin.ext (by simp [j₀]; omega)
    rw [hreq]
    have h2 : (∑ j : Fin nb, altMat (mulQuadMask na nb (maskOfNat (na + nb - 1) m))
        (Fin.natAdd na j₀) (Fin.natAdd na j) * maskOfNat (na + nb) w (Fin.natAdd na j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [altMat_mulQuadMask_BB, zero_mul]
    rw [h2, add_zero]
    have h1 : (∑ i : Fin na, altMat (mulQuadMask na nb (maskOfNat (na + nb - 1) m))
        (Fin.natAdd na j₀) (Fin.castAdd nb i) * maskOfNat (na + nb) w (Fin.castAdd nb i)) =
        ∑ i : Fin na, boolToZ2 (m.testBit (i.val + j₀.val) && w.testBit i.val) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [altMat_mulQuadMask_BA, hankelEntry, maskOfNat, maskOfNat, boolToZ2_and]
      rfl
    rw [h1, hfold_sum na (fun i => m.testBit (i + j₀.val) && w.testBit i)]
    have hjB := List.all_eq_true.mp hB j₀.val (List.mem_range.mpr j₀.isLt)
    have hfalse : (List.range na).foldl
        (fun acc i => xor acc (m.testBit (i + j₀.val) && w.testBit i)) false = false := by
      cases hx : (List.range na).foldl
        (fun acc i => xor acc (m.testBit (i + j₀.val) && w.testBit i)) false <;> simp_all
    rw [hfalse]; rfl

/-- Generic bitmask encoding of `Q*`, `Q'`, and `Q₆` for `na, nb` (`4, 5` and `5, 5`). -/
private def qStarNat (na nb a : ℕ) : ℕ :=
  (if a.testBit 0 then 1 else 0) ^^^
  (if a.testBit 1 then 1 <<< (na + nb - 2) else 0) ^^^
  (if a.testBit 2 then (1 <<< (na + nb - 1)) - 1 else 0)

private def qCpNat (na nb b : ℕ) : ℕ :=
  (if b.testBit 0 then 2 else 0) ^^^
  (if b.testBit 1 then 1 <<< (na + nb - 3) else 0) ^^^
  (if b.testBit 2 then 170 else 0)

private def q6Nat (na nb ab : ℕ) : ℕ :=
  qStarNat na nb (ab % 8) ^^^ qCpNat na nb (ab / 8)

private def deg3QNat (na nb pm t : ℕ) : ℕ :=
  match t with
  | 0 => 1
  | 1 => 1 <<< (na + nb - 2)
  | 2 => (1 <<< (na + nb - 1)) - 1
  | _ => qCpNat na nb pm

private def rowMaskA (na nb pm : ℕ) (tri : ℕ × ℕ × ℕ) : ℕ :=
  let (i1, i2, j) := tri
  (List.range 4).foldl (fun acc t =>
    let q := deg3QNat na nb pm t
    let acc1 := if q.testBit (i1 + j) then acc ^^^ (1 <<< (t * na + i2)) else acc
    if q.testBit (i2 + j) then acc1 ^^^ (1 <<< (t * na + i1)) else acc1) 0

private def rowMaskB (na nb pm : ℕ) (tri : ℕ × ℕ × ℕ) : ℕ :=
  let (i, j1, j2) := tri
  (List.range 4).foldl (fun acc t =>
    let q := deg3QNat na nb pm t
    let acc1 := if q.testBit (i + j1) then acc ^^^ (1 <<< (t * nb + j2)) else acc
    if q.testBit (i + j2) then acc1 ^^^ (1 <<< (t * nb + j1)) else acc1) 0

private def checkDeg3EntryA (na nb pm : ℕ) (entry : ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  entry.2.all (fun tri => decide (tri.1 < tri.2.1 ∧ tri.2.1 < na ∧ tri.2.2 < nb)) &&
  (entry.2.foldl (fun acc tri => acc ^^^ rowMaskA na nb pm tri) 0 == entry.1)

private def checkDeg3EntryB (na nb pm : ℕ) (entry : ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  entry.2.all (fun tri => decide (tri.1 < na ∧ tri.2.1 < tri.2.2 ∧ tri.2.2 < nb)) &&
  (entry.2.foldl (fun acc tri => acc ^^^ rowMaskB na nb pm tri) 0 == entry.1)

/-- Generic dual-triple linear-elimination lemma (A-side):
if every valid A-triple `(i₁, i₂, j)` annihilates `V : Fin 4 → Fin na → ZMod 2`, and the XOR of
`rowMaskA` over `tris` equals `tmask`, then `∑ t i, tmask[t*na+i] * V t i = 0`! -/
private theorem deg3_elim_A {na nb pm : ℕ}
    (V : Fin 4 → Fin na → ZMod 2)
    (heq : ∀ (i1 i2 : Fin na) (j : Fin nb), i1.val < i2.val →
      (∑ t : Fin 4,
        (boolToZ2 ((deg3QNat na nb pm t.val).testBit (i1.val + j.val)) * V t i2 +
         boolToZ2 ((deg3QNat na nb pm t.val).testBit (i2.val + j.val)) * V t i1)) = 0)
    (tmask : ℕ) (tris : List (ℕ × ℕ × ℕ))
    (hchk : checkDeg3EntryA na nb pm (tmask, tris) = true) :
    (∑ t : Fin 4, ∑ i : Fin na, boolToZ2 (tmask.testBit (t.val * na + i.val)) * V t i) = 0 := by
  have hrow_bit : ∀ (tri : ℕ × ℕ × ℕ), tri.1 < tri.2.1 → tri.2.1 < na → tri.2.2 < nb →
      ∀ (t : Fin 4) (i : Fin na),
      (rowMaskA na nb pm tri).testBit (t.val * na + i.val) =
      xor ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.2) && decide (i.val = tri.2.1))
          ((deg3QNat na nb pm t.val).testBit (tri.2.1 + tri.2.2) && decide (i.val = tri.1)) := by
    intro ⟨i1, i2, j⟩ h12 h2a hjb t i
    have hstep : ∀ (n : ℕ), n ≤ 4 →
        ((List.range n).foldl (fun acc s =>
          let q := deg3QNat na nb pm s
          let acc1 := if q.testBit (i1 + j) then acc ^^^ (1 <<< (s * na + i2)) else acc
          if q.testBit (i2 + j) then acc1 ^^^ (1 <<< (s * na + i1)) else acc1) 0).testBit
            (t.val * na + i.val) =
        if t.val < n then
          xor ((deg3QNat na nb pm t.val).testBit (i1 + j) && decide (i.val = i2))
              ((deg3QNat na nb pm t.val).testBit (i2 + j) && decide (i.val = i1))
        else false := by
      intro n hn
      induction n with
      | zero => simp
      | succ s ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have h1 : ∀ (a k idx : ℕ) (b : Bool),
              (if b then a ^^^ (1 <<< k) else a).testBit idx = xor (a.testBit idx) (b && decide (k = idx)) := by
            intro a k idx b
            cases b
            · simp
            · simp only [↓reduceIte, Bool.true_and, Nat.testBit_xor, testBit_one_shiftLeft]
          rw [h1, h1, ih (by omega)]
          have hne_idx : ∀ (u : ℕ), u < na → (s * na + u = t.val * na + i.val ↔ s = t.val ∧ u = i.val) := by
            intro u hu
            constructor
            · intro h
              have hq : s = t.val := by
                have hd1 := congrArg (· / na) h
                rw [Nat.add_comm (s * na), Nat.add_comm (t.val * na),
                  Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
                  Nat.div_eq_of_lt hu, Nat.div_eq_of_lt i.isLt] at hd1
                simpa using hd1
              subst hq; exact ⟨rfl, by omega⟩
            · rintro ⟨rfl, rfl⟩; rfl
          have h_eq1 : decide (s * na + i2 = t.val * na + i.val) = (decide (s = t.val) && decide (i.val = i2)) := by
            by_cases h : s = t.val ∧ i2 = i.val
            · rcases h with ⟨rfl, rfl⟩; simp
            · have hne : s * na + i2 ≠ t.val * na + i.val := fun he => h ((hne_idx i2 h2a).mp he)
              by_cases hs : s = t.val <;> by_cases hi : i.val = i2 <;> simp_all
          have h_eq2 : decide (s * na + i1 = t.val * na + i.val) = (decide (s = t.val) && decide (i.val = i1)) := by
            by_cases h : s = t.val ∧ i1 = i.val
            · rcases h with ⟨rfl, rfl⟩; simp
            · have hne : s * na + i1 ≠ t.val * na + i.val := fun he => h ((hne_idx i1 (by omega)).mp he)
              by_cases hs : s = t.val <;> by_cases hi : i.val = i1 <;> simp_all
          rw [h_eq1, h_eq2]
          by_cases hlt : t.val < s
          · have hne : s ≠ t.val := by omega
            have hlt' : t.val < s + 1 := by omega
            simp [hlt, hne, hlt']
          · by_cases hts : s = t.val
            · subst hts; simp
            · have hgt : ¬ t.val < s + 1 := by omega
              simp [hlt, hts, hgt]
    simpa [rowMaskA, t.isLt] using hstep 4 le_rfl
  unfold checkDeg3EntryA at hchk
  dsimp only at hchk
  rw [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hall, hfold_eq⟩
  rw [← hfold_eq]
  have hind : ∀ (l : List (ℕ × ℕ × ℕ)) (init : ℕ),
      (∀ tri ∈ l, tri.1 < tri.2.1 ∧ tri.2.1 < na ∧ tri.2.2 < nb) →
      (∑ t : Fin 4, ∑ i : Fin na,
        boolToZ2 ((l.foldl (fun acc tri => acc ^^^ rowMaskA na nb pm tri) init).testBit (t.val * na + i.val)) * V t i) =
      (∑ t : Fin 4, ∑ i : Fin na, boolToZ2 (init.testBit (t.val * na + i.val)) * V t i) := by
    intro l
    induction l with
    | nil => intro init _; rfl
    | cons tri ts ih =>
        intro init hmem
        rw [List.foldl_cons, ih _ (fun x hx => hmem x (by simp [hx]))]
        have ⟨h12, h2a, hjb⟩ := hmem tri (by simp)
        have hxor : (∑ t : Fin 4, ∑ i : Fin na,
            boolToZ2 ((init ^^^ rowMaskA na nb pm tri).testBit (t.val * na + i.val)) * V t i) =
            (∑ t : Fin 4, ∑ i : Fin na, boolToZ2 (init.testBit (t.val * na + i.val)) * V t i) +
            (∑ t : Fin 4, ∑ i : Fin na, boolToZ2 ((rowMaskA na nb pm tri).testBit (t.val * na + i.val)) * V t i) := by
          simp_rw [Nat.testBit_xor, boolToZ2_xor, add_mul, Finset.sum_add_distrib]
        rw [hxor]
        have hz : (∑ t : Fin 4, ∑ i : Fin na,
            boolToZ2 ((rowMaskA na nb pm tri).testBit (t.val * na + i.val)) * V t i) = 0 := by
          have hsub : ∀ t : Fin 4,
              (∑ i : Fin na, boolToZ2 ((rowMaskA na nb pm tri).testBit (t.val * na + i.val)) * V t i) =
              boolToZ2 ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.2)) * V t ⟨tri.2.1, h2a⟩ +
              boolToZ2 ((deg3QNat na nb pm t.val).testBit (tri.2.1 + tri.2.2)) * V t ⟨tri.1, by omega⟩ := by
            intro t
            have hpt : ∀ i : Fin na,
                boolToZ2 ((rowMaskA na nb pm tri).testBit (t.val * na + i.val)) * V t i =
                (if i = ⟨tri.2.1, h2a⟩ then boolToZ2 ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.2)) * V t i else 0) +
                (if i = ⟨tri.1, by omega⟩ then boolToZ2 ((deg3QNat na nb pm t.val).testBit (tri.2.1 + tri.2.2)) * V t i else 0) := by
              intro i
              rw [hrow_bit tri h12 h2a hjb t i, boolToZ2_xor, add_mul]
              congr 1
              · by_cases hi : i = ⟨tri.2.1, h2a⟩
                · subst hi; simp
                · have hne : i.val ≠ tri.2.1 := fun h => hi (Fin.ext h)
                  simp [hi, hne, boolToZ2]
              · by_cases hi : i = ⟨tri.1, by omega⟩
                · subst hi; simp
                · have hne : i.val ≠ tri.1 := fun h => hi (Fin.ext h)
                  simp [hi, hne, boolToZ2]
            simp_rw [hpt]; rw [Finset.sum_add_distrib]; simp
          simp_rw [hsub]
          exact heq ⟨tri.1, by omega⟩ ⟨tri.2.1, h2a⟩ ⟨tri.2.2, hjb⟩ h12
        rw [hz, add_zero]
  rw [hind tris 0 (fun tri htri => of_decide_eq_true (List.all_eq_true.mp hall tri htri))]
  simp [boolToZ2]

/-- Symmetric dual-triple linear-elimination lemma (B-side). -/
private theorem deg3_elim_B {na nb pm : ℕ}
    (V : Fin 4 → Fin nb → ZMod 2)
    (heq : ∀ (i : Fin na) (j1 j2 : Fin nb), j1.val < j2.val →
      (∑ t : Fin 4,
        (boolToZ2 ((deg3QNat na nb pm t.val).testBit (i.val + j1.val)) * V t j2 +
         boolToZ2 ((deg3QNat na nb pm t.val).testBit (i.val + j2.val)) * V t j1)) = 0)
    (tmask : ℕ) (tris : List (ℕ × ℕ × ℕ))
    (hchk : checkDeg3EntryB na nb pm (tmask, tris) = true) :
    (∑ t : Fin 4, ∑ j : Fin nb, boolToZ2 (tmask.testBit (t.val * nb + j.val)) * V t j) = 0 := by
  have hrow_bit : ∀ (tri : ℕ × ℕ × ℕ), tri.1 < na → tri.2.1 < tri.2.2 → tri.2.2 < nb →
      ∀ (t : Fin 4) (j : Fin nb),
      (rowMaskB na nb pm tri).testBit (t.val * nb + j.val) =
      xor ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.1) && decide (j.val = tri.2.2))
          ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.2) && decide (j.val = tri.2.1)) := by
    intro ⟨i, j1, j2⟩ hia h12 h2b t j
    dsimp only at hia h12 h2b
    have hstep : ∀ (n : ℕ), n ≤ 4 →
        ((List.range n).foldl (fun acc s =>
          let q := deg3QNat na nb pm s
          let acc1 := if q.testBit (i + j1) then acc ^^^ (1 <<< (s * nb + j2)) else acc
          if q.testBit (i + j2) then acc1 ^^^ (1 <<< (s * nb + j1)) else acc1) 0).testBit
            (t.val * nb + j.val) =
        if t.val < n then
          xor ((deg3QNat na nb pm t.val).testBit (i + j1) && decide (j.val = j2))
              ((deg3QNat na nb pm t.val).testBit (i + j2) && decide (j.val = j1))
        else false := by
      intro n hn
      induction n with
      | zero => simp
      | succ s ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have h1 : ∀ (a k idx : ℕ) (b : Bool),
              (if b then a ^^^ (1 <<< k) else a).testBit idx = xor (a.testBit idx) (b && decide (k = idx)) := by
            intro a k idx b
            cases b
            · simp
            · simp only [↓reduceIte, Bool.true_and, Nat.testBit_xor, testBit_one_shiftLeft]
          rw [h1, h1, ih (by omega)]
          have hne_idx : ∀ (u : ℕ), u < nb → (s * nb + u = t.val * nb + j.val ↔ s = t.val ∧ u = j.val) := by
            intro u hu
            constructor
            · intro h
              have hq : s = t.val := by
                have hd1 := congrArg (· / nb) h
                rw [Nat.add_comm (s * nb), Nat.add_comm (t.val * nb),
                  Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
                  Nat.div_eq_of_lt hu, Nat.div_eq_of_lt j.isLt] at hd1
                simpa using hd1
              subst hq; exact ⟨rfl, by omega⟩
            · rintro ⟨rfl, rfl⟩; rfl
          have h_eq1 : decide (s * nb + j2 = t.val * nb + j.val) = (decide (s = t.val) && decide (j.val = j2)) := by
            by_cases h : s = t.val ∧ j2 = j.val
            · rcases h with ⟨rfl, rfl⟩; simp
            · have hne : s * nb + j2 ≠ t.val * nb + j.val := fun he => h ((hne_idx j2 h2b).mp he)
              by_cases hs : s = t.val <;> by_cases hj : j.val = j2 <;> simp_all
          have h_eq2 : decide (s * nb + j1 = t.val * nb + j.val) = (decide (s = t.val) && decide (j.val = j1)) := by
            by_cases h : s = t.val ∧ j1 = j.val
            · rcases h with ⟨rfl, rfl⟩; simp
            · have hne : s * nb + j1 ≠ t.val * nb + j.val := fun he => h ((hne_idx j1 (by omega)).mp he)
              by_cases hs : s = t.val <;> by_cases hj : j.val = j1 <;> simp_all
          rw [h_eq1, h_eq2]
          by_cases hlt : t.val < s
          · have hne : s ≠ t.val := by omega
            have hlt' : t.val < s + 1 := by omega
            simp [hlt, hne, hlt']
          · by_cases hts : s = t.val
            · subst hts; simp
            · have hgt : ¬ t.val < s + 1 := by omega
              simp [hlt, hts, hgt]
    simpa [rowMaskB, t.isLt] using hstep 4 le_rfl
  unfold checkDeg3EntryB at hchk
  dsimp only at hchk
  rw [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hall, hfold_eq⟩
  rw [← hfold_eq]
  have hind : ∀ (l : List (ℕ × ℕ × ℕ)) (init : ℕ),
      (∀ tri ∈ l, tri.1 < na ∧ tri.2.1 < tri.2.2 ∧ tri.2.2 < nb) →
      (∑ t : Fin 4, ∑ j : Fin nb,
        boolToZ2 ((l.foldl (fun acc tri => acc ^^^ rowMaskB na nb pm tri) init).testBit (t.val * nb + j.val)) * V t j) =
      (∑ t : Fin 4, ∑ j : Fin nb, boolToZ2 (init.testBit (t.val * nb + j.val)) * V t j) := by
    intro l
    induction l with
    | nil => intro init _; rfl
    | cons tri ts ih =>
        intro init hmem
        rw [List.foldl_cons, ih _ (fun x hx => hmem x (by simp [hx]))]
        have ⟨hia, h12, h2b⟩ := hmem tri (by simp)
        have hxor : (∑ t : Fin 4, ∑ j : Fin nb,
            boolToZ2 ((init ^^^ rowMaskB na nb pm tri).testBit (t.val * nb + j.val)) * V t j) =
            (∑ t : Fin 4, ∑ j : Fin nb, boolToZ2 (init.testBit (t.val * nb + j.val)) * V t j) +
            (∑ t : Fin 4, ∑ j : Fin nb, boolToZ2 ((rowMaskB na nb pm tri).testBit (t.val * nb + j.val)) * V t j) := by
          simp_rw [Nat.testBit_xor, boolToZ2_xor, add_mul, Finset.sum_add_distrib]
        rw [hxor]
        have hz : (∑ t : Fin 4, ∑ j : Fin nb,
            boolToZ2 ((rowMaskB na nb pm tri).testBit (t.val * nb + j.val)) * V t j) = 0 := by
          have hsub : ∀ t : Fin 4,
              (∑ j : Fin nb, boolToZ2 ((rowMaskB na nb pm tri).testBit (t.val * nb + j.val)) * V t j) =
              boolToZ2 ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.1)) * V t ⟨tri.2.2, h2b⟩ +
              boolToZ2 ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.2)) * V t ⟨tri.2.1, by omega⟩ := by
            intro t
            have hpt : ∀ j : Fin nb,
                boolToZ2 ((rowMaskB na nb pm tri).testBit (t.val * nb + j.val)) * V t j =
                (if j = ⟨tri.2.2, h2b⟩ then boolToZ2 ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.1)) * V t j else 0) +
                (if j = ⟨tri.2.1, by omega⟩ then boolToZ2 ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.2)) * V t j else 0) := by
              intro j
              rw [hrow_bit tri hia h12 h2b t j, boolToZ2_xor, add_mul]
              congr 1
              · by_cases hj : j = ⟨tri.2.2, h2b⟩
                · subst hj; simp
                · have hne : j.val ≠ tri.2.2 := fun h => hj (Fin.ext h)
                  simp [hj, hne, boolToZ2]
              · by_cases hj : j = ⟨tri.2.1, by omega⟩
                · subst hj; simp
                · have hne : j.val ≠ tri.2.1 := fun h => hj (Fin.ext h)
                  simp [hj, hne, boolToZ2]
            simp_rw [hpt]; rw [Finset.sum_add_distrib]; simp
          simp_rw [hsub]
          exact heq ⟨tri.1, hia⟩ ⟨tri.2.1, by omega⟩ ⟨tri.2.2, h2b⟩ h12
        rw [hz, add_zero]
  rw [hind tris 0 (fun tri htri => of_decide_eq_true (List.all_eq_true.mp hall tri htri))]
  simp [boolToZ2]

/-- Extract a single coordinate equation `V t₀ i₀ = 0` from `tmask = 2^(t₀ * n + i₀)`. -/
private theorem single_bit_sum_eq {n : ℕ} (V : Fin 4 → Fin n → ZMod 2) (t₀ : Fin 4) (i₀ : Fin n)
    (h : (∑ t : Fin 4, ∑ i : Fin n, boolToZ2 ((1 <<< (t₀.val * n + i₀.val)).testBit (t.val * n + i.val)) * V t i) = 0) :
    V t₀ i₀ = 0 := by
  have hbit : ∀ (t : Fin 4) (i : Fin n),
      (1 <<< (t₀.val * n + i₀.val)).testBit (t.val * n + i.val) = decide (t = t₀ ∧ i = i₀) := by
    intro t i
    rw [testBit_one_shiftLeft]
    by_cases hti : t = t₀ ∧ i = i₀
    · rcases hti with ⟨rfl, rfl⟩; simp
    · have hne : t₀.val * n + i₀.val ≠ t.val * n + i.val := by
        intro heq
        have hq : t₀.val = t.val := by
          have hd := congrArg (· / n) heq
          have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
          rw [Nat.add_comm (t₀.val * n), Nat.add_comm (t.val * n),
            Nat.add_mul_div_right _ _ hn, Nat.add_mul_div_right _ _ hn,
            Nat.div_eq_of_lt i₀.isLt, Nat.div_eq_of_lt i.isLt] at hd
          simpa using hd
        rw [hq] at heq
        exact hti ⟨Fin.ext hq.symm, Fin.ext (by omega)⟩
      simp [hti, hne]
  simp_rw [hbit] at h
  rw [Finset.sum_eq_single t₀] at h
  · rw [Finset.sum_eq_single i₀] at h
    · simpa [boolToZ2] using h
    · intro i _ hi; simp [hi, boolToZ2]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  · intro t _ ht; refine Finset.sum_eq_zero fun i _ => by simp [ht, boolToZ2]
  · intro hmem; exact absurd (Finset.mem_univ t₀) hmem

/-- Extract a difference equation `V t₀ i₁ = V t₀ i₀` from `tmask = 2^(t₀*n+i₁) ^^^ 2^(t₀*n+i₀)`. -/
private theorem pair_bit_sum_eq {n : ℕ} (V : Fin 4 → Fin n → ZMod 2) (t₀ : Fin 4) {i₀ i₁ : Fin n}
    (h : (∑ t : Fin 4, ∑ i : Fin n,
      boolToZ2 (((1 <<< (t₀.val * n + i₁.val)) ^^^ (1 <<< (t₀.val * n + i₀.val))).testBit (t.val * n + i.val)) * V t i) = 0) :
    V t₀ i₁ = V t₀ i₀ := by
  have hbit : ∀ (t : Fin 4) (i : Fin n) (i' : Fin n),
      (1 <<< (t₀.val * n + i'.val)).testBit (t.val * n + i.val) = decide (t = t₀ ∧ i = i') := by
    intro t i i'
    rw [testBit_one_shiftLeft]
    by_cases hti : t = t₀ ∧ i = i'
    · rcases hti with ⟨rfl, rfl⟩; simp
    · have hne' : t₀.val * n + i'.val ≠ t.val * n + i.val := by
        intro heq
        have hq : t₀.val = t.val := by
          have hd := congrArg (· / n) heq
          have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
          rw [Nat.add_comm (t₀.val * n), Nat.add_comm (t.val * n),
            Nat.add_mul_div_right _ _ hn, Nat.add_mul_div_right _ _ hn,
            Nat.div_eq_of_lt i'.isLt, Nat.div_eq_of_lt i.isLt] at hd
          simpa using hd
        rw [hq] at heq
        exact hti ⟨Fin.ext hq.symm, Fin.ext (by omega)⟩
      simp [hti, hne']
  simp_rw [Nat.testBit_xor, hbit, boolToZ2_xor, add_mul, Finset.sum_add_distrib] at h
  have h1 : ∀ (i' : Fin n),
      (∑ t : Fin 4, ∑ i : Fin n, boolToZ2 (decide (t = t₀ ∧ i = i')) * V t i) = V t₀ i' := by
    intro i'
    rw [Finset.sum_eq_single t₀]
    · rw [Finset.sum_eq_single i']
      · simp [boolToZ2]
      · intro i _ hi; simp [hi, boolToZ2]
      · intro hm; exact absurd (Finset.mem_univ i') hm
    · intro t _ ht; refine Finset.sum_eq_zero fun i _ => by simp [ht, boolToZ2]
    · intro hm; exact absurd (Finset.mem_univ t₀) hm
  rw [h1 i₁, h1 i₀] at h
  exact z2_eq_of_add_eq_zero h

private def checkDeg3Cov (n : ℕ) (deg3 : Fin 8 → List (ℕ × List (ℕ × ℕ × ℕ))) : Bool :=
  (List.finRange 8).all (fun pm =>
    let tms := (deg3 pm).map Prod.fst
    if pm.val = 0 then
      (List.range n).all (fun i => (i == 0) || tms.contains (1 <<< (0 * n + i))) &&
      (List.range n).all (fun i => (i == n - 1) || tms.contains (1 <<< (1 * n + i))) &&
      (List.range n).all (fun i => (i == 0) || tms.contains ((1 <<< (2 * n + i)) ^^^ (1 <<< (2 * n + 0))))
    else if pm.val = 1 then
      (List.range n).all (fun i => (i == 0) || tms.contains (1 <<< (3 * n + i)))
    else if pm.val = 2 then
      (List.range n).all (fun i => (i == n - 1) || tms.contains (1 <<< (3 * n + i)))
    else if pm.val = 4 then
      (List.range n).all (fun i => (i == 0) || tms.contains ((1 <<< (3 * n + i)) ^^^ (1 <<< (3 * n + 0))))
    else
      (List.range n).all (fun i => tms.contains (1 <<< (3 * n + i))))

/-- Generic builder converting verified A/B dual-triple tables into `cert.hTypeL_deg3`! -/
private theorem build_hTypeL_deg3 {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb)
    (deg3A : Fin 8 → List (ℕ × List (ℕ × ℕ × ℕ)))
    (deg3B : Fin 8 → List (ℕ × List (ℕ × ℕ × ℕ)))
    (hQmatch : ∀ (pm : Fin 8) (t : Fin 4),
      maskOfNat (na + nb - 1) (deg3QNat na nb pm.val t.val) =
      match t.val with
      | 0 => placeMaskC na nb 0
      | 1 => placeMaskC na nb 1
      | 2 => placeMaskC na nb 2
      | _ => qCpMask na nb (maskOfNat 3 pm.val))
    (hchkA : ∀ pm : Fin 8, (deg3A pm).all (checkDeg3EntryA na nb pm.val) = true)
    (hchkB : ∀ pm : Fin 8, (deg3B pm).all (checkDeg3EntryB na nb pm.val) = true)
    (hcovA : checkDeg3Cov na deg3A = true)
    (hcovB : checkDeg3Cov nb deg3B = true) :
    ∀ (L : Fin 3 → Fin (na + nb) → ZMod 2) (L₃ : Fin (na + nb) → ZMod 2) (β : Fin 3 → ZMod 2),
      ((∑ p : Fin 3, linForm (L p) * mulQuadMask na nb (placeMaskC na nb p)) +
        linForm L₃ * mulQuadMask na nb (∑ p : Fin 3, β p • placeMaskCp na nb p)) ∈
        polySubspace (na + nb) 2 →
      (β = 0 → ∀ p : Fin 3, ∃ cA cB : ZMod 2, L p = cA • placeVecA na nb p + cB • placeVecB na nb p) ∧
      (∀ p : Fin 3, β = Pi.single p 1 → ∃ cA cB : ZMod 2,
        L₃ = cA • placeVecA na nb p + cB • placeVecB na nb p) ∧
      (β ≠ 0 → (∀ p : Fin 3, β ≠ Pi.single p 1) → L₃ = 0) := by
  intro L L₃ β hp2
  let pm : Fin 8 := ⟨natOfMask β, natOfMask_lt β⟩
  have hβ_eq : maskOfNat 3 pm.val = β := maskOfNat_natOfMask β
  let VA : Fin 4 → Fin na → ZMod 2 := fun t i =>
    match t.val with
    | 0 => L 0 (Fin.castAdd nb i)
    | 1 => L 1 (Fin.castAdd nb i)
    | 2 => L 2 (Fin.castAdd nb i)
    | _ => L₃ (Fin.castAdd nb i)
  let VB : Fin 4 → Fin nb → ZMod 2 := fun t j =>
    match t.val with
    | 0 => L 0 (Fin.natAdd na j)
    | 1 => L 1 (Fin.natAdd na j)
    | 2 => L 2 (Fin.natAdd na j)
    | _ => L₃ (Fin.natAdd na j)
  have hAeq : ∀ (i1 i2 : Fin na) (j : Fin nb), i1.val < i2.val →
      (∑ t : Fin 4,
        (boolToZ2 ((deg3QNat na nb pm.val t.val).testBit (i1.val + j.val)) * VA t i2 +
         boolToZ2 ((deg3QNat na nb pm.val t.val).testBit (i2.val + j.val)) * VA t i1)) = 0 := by
    intro i1 i2 j h12
    have hine : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; omega
    have hcard : 2 < ({Fin.castAdd nb i1, Fin.castAdd nb i2, Fin.natAdd na j} :
        Finset (Fin (na + nb))).card := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simp [castAdd_ne_natAdd]
      · simp [hine, castAdd_ne_natAdd, Fin.castAdd_inj]
    have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hp2
    rw [map_add, map_sum] at h0
    have hterm : ∀ (m : Fin (na + nb - 1) → ZMod 2) (w : Fin (na + nb) → ZMod 2),
        anfCoeffAt ({Fin.castAdd nb i1, Fin.castAdd nb i2, Fin.natAdd na j} : Finset (Fin (na + nb)))
          (linForm w * mulQuadMask na nb m) =
        hankelEntry na nb m i1 j * w (Fin.castAdd nb i2) +
        hankelEntry na nb m i2 j * w (Fin.castAdd nb i1) := fun m w => by
      rw [mul_comm, anfCoeffAt_mulQuadMask_mul_linForm_A m w hine j]
    simp_rw [hterm] at h0
    rw [Fin.sum_univ_three] at h0
    rw [Fin.sum_univ_four]
    have hq0 := hQmatch pm 0; have hq1 := hQmatch pm 1; have hq2 := hQmatch pm 2; have hq3 := hQmatch pm 3
    have hbit : ∀ (t : Fin 4) (i : Fin na),
        boolToZ2 ((deg3QNat na nb pm.val t.val).testBit (i.val + j.val)) =
        hankelEntry na nb (maskOfNat (na + nb - 1) (deg3QNat na nb pm.val t.val)) i j := fun t i => rfl
    simp_rw [hbit]
    rw [hq0, hq1, hq2, hq3]
    simpa only [VA, hβ_eq, qCpMask, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, add_assoc] using h0
  have hBeq : ∀ (i : Fin na) (j1 j2 : Fin nb), j1.val < j2.val →
      (∑ t : Fin 4,
        (boolToZ2 ((deg3QNat na nb pm.val t.val).testBit (i.val + j1.val)) * VB t j2 +
         boolToZ2 ((deg3QNat na nb pm.val t.val).testBit (i.val + j2.val)) * VB t j1)) = 0 := by
    intro i j1 j2 h12
    have hjne : j1 ≠ j2 := fun h => by have := congrArg Fin.val h; omega
    have hnat_ne : Fin.natAdd na j1 ≠ Fin.natAdd na j2 := fun h =>
      hjne (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    have hcard : 2 < ({Fin.castAdd nb i, Fin.natAdd na j1, Fin.natAdd na j2} :
        Finset (Fin (na + nb))).card := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simp [hnat_ne]
      · simp [castAdd_ne_natAdd]
    have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hp2
    rw [map_add, map_sum] at h0
    have hterm : ∀ (m : Fin (na + nb - 1) → ZMod 2) (w : Fin (na + nb) → ZMod 2),
        anfCoeffAt ({Fin.castAdd nb i, Fin.natAdd na j1, Fin.natAdd na j2} : Finset (Fin (na + nb)))
          (linForm w * mulQuadMask na nb m) =
        hankelEntry na nb m i j1 * w (Fin.natAdd na j2) +
        hankelEntry na nb m i j2 * w (Fin.natAdd na j1) := fun m w => by
      rw [mul_comm, anfCoeffAt_mulQuadMask_mul_linForm_B m w i hjne]
    simp_rw [hterm] at h0
    rw [Fin.sum_univ_three] at h0
    rw [Fin.sum_univ_four]
    have hq0 := hQmatch pm 0; have hq1 := hQmatch pm 1; have hq2 := hQmatch pm 2; have hq3 := hQmatch pm 3
    have hbit : ∀ (t : Fin 4) (j : Fin nb),
        boolToZ2 ((deg3QNat na nb pm.val t.val).testBit (i.val + j.val)) =
        hankelEntry na nb (maskOfNat (na + nb - 1) (deg3QNat na nb pm.val t.val)) i j := fun t j => rfl
    simp_rw [hbit]
    rw [hq0, hq1, hq2, hq3]
    simpa only [VB, hβ_eq, qCpMask, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, add_assoc] using h0
  have htmA : ∀ tmask, ((deg3A pm).map Prod.fst).contains tmask = true →
      (∑ t : Fin 4, ∑ i : Fin na, boolToZ2 (tmask.testBit (t.val * na + i.val)) * VA t i) = 0 := by
    intro tmask hc
    have hm : tmask ∈ (deg3A pm).map Prod.fst := List.contains_iff_mem.mp hc
    rcases List.mem_map.mp hm with ⟨⟨tm, tris⟩, hmem, rfl⟩
    exact deg3_elim_A VA hAeq tm tris (List.all_eq_true.mp (hchkA pm) (tm, tris) hmem)
  have htmB : ∀ tmask, ((deg3B pm).map Prod.fst).contains tmask = true →
      (∑ t : Fin 4, ∑ j : Fin nb, boolToZ2 (tmask.testBit (t.val * nb + j.val)) * VB t j) = 0 := by
    intro tmask hc
    have hm : tmask ∈ (deg3B pm).map Prod.fst := List.contains_iff_mem.mp hc
    rcases List.mem_map.mp hm with ⟨⟨tm, tris⟩, hmem, rfl⟩
    exact deg3_elim_B VB hBeq tm tris (List.all_eq_true.mp (hchkB pm) (tm, tris) hmem)
  have hcov_extract : ∀ {n : ℕ} (deg3 : Fin 8 → List (ℕ × List (ℕ × ℕ × ℕ))),
      checkDeg3Cov n deg3 = true →
      let tms := (deg3 pm).map Prod.fst
      (pm.val = 0 →
        (∀ i : Fin n, 0 < i.val → tms.contains (1 <<< (0 * n + i.val)) = true) ∧
        (∀ i : Fin n, i.val < n - 1 → tms.contains (1 <<< (1 * n + i.val)) = true) ∧
        (∀ i : Fin n, 0 < i.val → tms.contains ((1 <<< (2 * n + i.val)) ^^^ (1 <<< (2 * n + 0))) = true)) ∧
      (pm.val = 1 → ∀ i : Fin n, 0 < i.val → tms.contains (1 <<< (3 * n + i.val)) = true) ∧
      (pm.val = 2 → ∀ i : Fin n, i.val < n - 1 → tms.contains (1 <<< (3 * n + i.val)) = true) ∧
      (pm.val = 4 → ∀ i : Fin n, 0 < i.val → tms.contains ((1 <<< (3 * n + i.val)) ^^^ (1 <<< (3 * n + 0))) = true) ∧
      (pm.val ≠ 0 → pm.val ≠ 1 → pm.val ≠ 2 → pm.val ≠ 4 → ∀ i : Fin n, tms.contains (1 <<< (3 * n + i.val)) = true) := by
    intro n deg3 hc
    have hpm_at := List.all_eq_true.mp hc pm (List.mem_finRange pm)
    dsimp only at hpm_at ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h0; simp only [h0, ↓reduceIte] at hpm_at
      rw [Bool.and_eq_true, Bool.and_eq_true] at hpm_at
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · have := List.all_eq_true.mp hpm_at.1.1 i.val (List.mem_range.mpr i.isLt)
        have hne : (i.val == 0) = false := by simp; omega
        simpa [hne] using this
      · have := List.all_eq_true.mp hpm_at.1.2 i.val (List.mem_range.mpr i.isLt)
        have hne : (i.val == n - 1) = false := by simp; omega
        simpa [hne] using this
      · have := List.all_eq_true.mp hpm_at.2 i.val (List.mem_range.mpr i.isLt)
        have hne : (i.val == 0) = false := by simp; omega
        simpa [hne] using this
    · intro h1; simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hpm_at
      intro i hi
      have := List.all_eq_true.mp hpm_at i.val (List.mem_range.mpr i.isLt)
      have hne : (i.val == 0) = false := by simp; omega
      simpa [hne] using this
    · intro h2; simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hpm_at
      intro i hi
      have := List.all_eq_true.mp hpm_at i.val (List.mem_range.mpr i.isLt)
      have hne : (i.val == n - 1) = false := by simp; omega
      simpa [hne] using this
    · intro h4
      simp only [h4, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 2 by decide, ↓reduceIte] at hpm_at
      intro i hi
      have := List.all_eq_true.mp hpm_at i.val (List.mem_range.mpr i.isLt)
      have hne : (i.val == 0) = false := by simp; omega
      simpa [hne] using this
    · intro h0 h1 h2 h4
      simp only [h0, h1, h2, h4, ↓reduceIte] at hpm_at
      intro i
      exact List.all_eq_true.mp hpm_at i.val (List.mem_range.mpr i.isLt)
  have hbuild_p0 : ∀ (w : Fin (na + nb) → ZMod 2),
      (∀ i : Fin na, 0 < i.val → w (Fin.castAdd nb i) = 0) →
      (∀ j : Fin nb, 0 < j.val → w (Fin.natAdd na j) = 0) →
      ∃ cA cB : ZMod 2, w = cA • placeVecA na nb 0 + cB • placeVecB na nb 0 := by
    intro w hA hB
    refine ⟨w ⟨0, by omega⟩, w ⟨na, by omega⟩, ?_⟩
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, placeVecA, placeVecB]
    by_cases hlt : k.val < na
    · by_cases hk0 : k.val = 0
      · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
        have h0na : (0 : ℕ) ≠ na := by omega
        rw [hk]; simp [h0na]
      · have hne : k.val ≠ na := by omega
        have hw0 := hA ⟨k.val, hlt⟩ (show 0 < k.val by omega)
        have hkeq : Fin.castAdd nb ⟨k.val, hlt⟩ = k := Fin.ext rfl
        rw [hkeq] at hw0; simp [hw0, hk0, hne]
    · by_cases hkn : k.val = na
      · have hk : k = ⟨na, by omega⟩ := Fin.ext hkn
        have hna0 : na ≠ 0 := by omega
        rw [hk]; simp [hna0]
      · have hne0 : k.val ≠ 0 := by omega
        have hw0 := hB ⟨k.val - na, by omega⟩ (show 0 < k.val - na by omega)
        have hkeq : Fin.natAdd na ⟨k.val - na, by omega⟩ = k := Fin.ext (by simp; omega)
        rw [hkeq] at hw0; simp [hw0, hkn, hne0]
  have hbuild_p1 : ∀ (w : Fin (na + nb) → ZMod 2),
      (∀ i : Fin na, i.val < na - 1 → w (Fin.castAdd nb i) = 0) →
      (∀ j : Fin nb, j.val < nb - 1 → w (Fin.natAdd na j) = 0) →
      ∃ cA cB : ZMod 2, w = cA • placeVecA na nb 1 + cB • placeVecB na nb 1 := by
    intro w hA hB
    refine ⟨w ⟨na - 1, by omega⟩, w ⟨na + nb - 1, by omega⟩, ?_⟩
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, placeVecA, placeVecB]
    by_cases hlt : k.val < na
    · by_cases hkl : k.val = na - 1
      · have hk : k = ⟨na - 1, by omega⟩ := Fin.ext hkl
        have hne : na - 1 ≠ na + nb - 1 := by omega
        rw [hk]; simp [hne]
      · have hne : k.val ≠ na + nb - 1 := by omega
        have hw0 := hA ⟨k.val, hlt⟩ (show k.val < na - 1 by omega)
        have hkeq : Fin.castAdd nb ⟨k.val, hlt⟩ = k := Fin.ext rfl
        rw [hkeq] at hw0; simp [hw0, hkl, hne]
    · by_cases hkl : k.val = na + nb - 1
      · have hk : k = ⟨na + nb - 1, by omega⟩ := Fin.ext hkl
        have hne : na + nb - 1 ≠ na - 1 := by omega
        rw [hk]; simp [hne]
      · have hne : k.val ≠ na - 1 := by omega
        have hw0 := hB ⟨k.val - na, by omega⟩ (show k.val - na < nb - 1 by omega)
        have hkeq : Fin.natAdd na ⟨k.val - na, by omega⟩ = k := Fin.ext (by simp; omega)
        rw [hkeq] at hw0; simp [hw0, hkl, hne]
  have hbuild_p2 : ∀ (w : Fin (na + nb) → ZMod 2),
      (∀ i : Fin na, 0 < i.val → w (Fin.castAdd nb i) = w (Fin.castAdd nb ⟨0, by omega⟩)) →
      (∀ j : Fin nb, 0 < j.val → w (Fin.natAdd na j) = w (Fin.natAdd na ⟨0, by omega⟩)) →
      ∃ cA cB : ZMod 2, w = cA • placeVecA na nb 2 + cB • placeVecB na nb 2 := by
    intro w hA hB
    refine ⟨w (Fin.castAdd nb ⟨0, by omega⟩), w (Fin.natAdd na ⟨0, by omega⟩), ?_⟩
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, placeVecA, placeVecB]
    by_cases hlt : k.val < na
    · have hnot : ¬ na ≤ k.val := by omega
      simp only [hlt, hnot, ↓reduceIte, mul_one, mul_zero, add_zero]
      by_cases hk0 : k.val = 0
      · have hk : k = Fin.castAdd nb ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk]
      · have hkeq : Fin.castAdd nb ⟨k.val, hlt⟩ = k := Fin.ext rfl
        rw [← hkeq]; exact hA ⟨k.val, hlt⟩ (show 0 < k.val by omega)
    · have hge : na ≤ k.val := by omega
      simp only [hlt, hge, ↓reduceIte, mul_one, mul_zero, zero_add]
      by_cases hkn : k.val = na
      · have hk : k = Fin.natAdd na ⟨0, by omega⟩ := Fin.ext (by simp [hkn])
        rw [hk]
      · have hkeq : Fin.natAdd na ⟨k.val - na, by omega⟩ = k := Fin.ext (by simp; omega)
        rw [← hkeq]; exact hB ⟨k.val - na, by omega⟩ (show 0 < k.val - na by omega)
  have hpmA := hcov_extract deg3A hcovA
  have hpmB := hcov_extract deg3B hcovB
  refine ⟨?_, ?_, ?_⟩
  · intro hβ0
    have hpm0 : pm.val = 0 := by simp [pm, natOfMask, hβ0]
    rcases hpmA.1 hpm0 with ⟨hA0, hA1, hA2⟩
    rcases hpmB.1 hpm0 with ⟨hB0, hB1, hB2⟩
    intro p
    fin_cases p
    · exact hbuild_p0 (L 0)
        (fun i hi => single_bit_sum_eq VA 0 i (htmA _ (hA0 i hi)))
        (fun j hj => single_bit_sum_eq VB 0 j (htmB _ (hB0 j hj)))
    · exact hbuild_p1 (L 1)
        (fun i hi => single_bit_sum_eq VA 1 i (htmA _ (hA1 i hi)))
        (fun j hj => single_bit_sum_eq VB 1 j (htmB _ (hB1 j hj)))
    · exact hbuild_p2 (L 2)
        (fun i hi => pair_bit_sum_eq VA 2 (htmA _ (hA2 i hi)))
        (fun j hj => pair_bit_sum_eq VB 2 (htmB _ (hB2 j hj)))
  · intro p hβp
    have hpm_val : pm.val = 2 ^ p.val := by
      change natOfMask β = 2 ^ p.val
      rw [hβp]; unfold natOfMask
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro hm; exact absurd (Finset.mem_univ p) hm
    fin_cases p
    · have h1 : pm.val = 1 := hpm_val
      exact hbuild_p0 L₃
        (fun i hi => single_bit_sum_eq VA 3 i (htmA _ (hpmA.2.1 h1 i hi)))
        (fun j hj => single_bit_sum_eq VB 3 j (htmB _ (hpmB.2.1 h1 j hj)))
    · have h2 : pm.val = 2 := hpm_val
      exact hbuild_p1 L₃
        (fun i hi => single_bit_sum_eq VA 3 i (htmA _ (hpmA.2.2.1 h2 i hi)))
        (fun j hj => single_bit_sum_eq VB 3 j (htmB _ (hpmB.2.2.1 h2 j hj)))
    · have h4 : pm.val = 4 := hpm_val
      exact hbuild_p2 L₃
        (fun i hi => pair_bit_sum_eq VA 3 (htmA _ (hpmA.2.2.2.1 h4 i hi)))
        (fun j hj => pair_bit_sum_eq VB 3 (htmB _ (hpmB.2.2.2.1 h4 j hj)))
  · intro hne0 hne1
    have hpm_ne : pm.val ≠ 0 ∧ pm.val ≠ 1 ∧ pm.val ≠ 2 ∧ pm.val ≠ 4 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h0; apply hne0; rw [← hβ_eq, h0]; funext r; simp [maskOfNat, boolToZ2]
      · intro h1; apply hne1 0; rw [← hβ_eq, h1]; funext r; fin_cases r <;> decide
      · intro h2; apply hne1 1; rw [← hβ_eq, h2]; funext r; fin_cases r <;> decide
      · intro h4; apply hne1 2; rw [← hβ_eq, h4]; funext r; fin_cases r <;> decide
    have hAall := hpmA.2.2.2.2 hpm_ne.1 hpm_ne.2.1 hpm_ne.2.2.1 hpm_ne.2.2.2
    have hBall := hpmB.2.2.2.2 hpm_ne.1 hpm_ne.2.1 hpm_ne.2.2.1 hpm_ne.2.2.2
    funext k
    by_cases hlt : k.val < na
    · have hkeq : Fin.castAdd nb ⟨k.val, hlt⟩ = k := Fin.ext rfl
      rw [← hkeq]
      exact single_bit_sum_eq VA 3 ⟨k.val, hlt⟩ (htmA _ (hAall ⟨k.val, hlt⟩))
    · have hkeq : Fin.natAdd na ⟨k.val - na, by omega⟩ = k := Fin.ext (by simp; omega)
      rw [← hkeq]
      exact single_bit_sum_eq VB 3 ⟨k.val - na, by omega⟩ (htmB _ (hBall ⟨k.val - na, by omega⟩))

/-- Canonical 7 representatives of the 2-planes inside `Q* = 𝔽₂³`. -/
private def qStarPlane1 (k : Fin 7) : ℕ :=
  match k.val with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 4 | _ => 3

private def qStarPlane2 (k : Fin 7) : ℕ :=
  match k.val with | 0 => 2 | 1 => 4 | 2 => 4 | 3 => 6 | 4 => 5 | 5 => 3 | _ => 5

private theorem natOfMask_xor {r₁ : ℕ} (u v : Fin r₁ → ZMod 2) :
    natOfMask (u + v) = natOfMask u ^^^ natOfMask v := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  by_cases hlt : k < r₁
  · rw [testBit_natOfMask (u + v) ⟨k, hlt⟩, testBit_natOfMask u ⟨k, hlt⟩, testBit_natOfMask v ⟨k, hlt⟩]
    simp only [Pi.add_apply]
    rcases z2_eq_zero_or_one (u ⟨k, hlt⟩) with h1 | h1 <;>
      rcases z2_eq_zero_or_one (v ⟨k, hlt⟩) with h2 | h2 <;> simp [h1, h2]
  · have hge : r₁ ≤ k := by omega
    have h0 : ∀ w : Fin r₁ → ZMod 2, (natOfMask w).testBit k = false := fun w => by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le (natOfMask_lt w) (Nat.pow_le_pow_right (by omega) hge))]
      rfl
    rw [h0, h0, h0]; rfl

private theorem q6_pair_xor_fin :
    ∀ g1 d1 g2 d2 : Fin 8,
      (g1.val ^^^ g2.val) + 8 * (d1.val ^^^ d2.val) =
      (g1.val + 8 * d1.val) ^^^ (g2.val + 8 * d2.val) := by
  decide +kernel

private theorem q6_pair_xor {g₁ d₁ g₂ d₂ : Fin 3 → ZMod 2} :
    (natOfMask (g₁ + g₂) + 8 * natOfMask (d₁ + d₂)) =
    (natOfMask g₁ + 8 * natOfMask d₁) ^^^ (natOfMask g₂ + 8 * natOfMask d₂) := by
  rw [natOfMask_xor, natOfMask_xor]
  exact q6_pair_xor_fin ⟨natOfMask g₁, natOfMask_lt g₁⟩ ⟨natOfMask d₁, natOfMask_lt d₁⟩
    ⟨natOfMask g₂, natOfMask_lt g₂⟩ ⟨natOfMask d₂, natOfMask_lt d₂⟩

private theorem natOfMask_eq_of_lt {r₁ x : ℕ} (hx : x < 2 ^ r₁) :
    natOfMask (maskOfNat r₁ x) = x := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hlt : k < r₁
  · rw [testBit_natOfMask (maskOfNat r₁ x) ⟨k, hlt⟩]; unfold maskOfNat
    cases x.testBit k <;> decide
  · have hge : r₁ ≤ k := by omega
    have h0 : ∀ a < 2 ^ r₁, a.testBit k = false := fun a ha => by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hge))]; rfl
    rw [h0 _ (natOfMask_lt _), h0 _ hx]

private theorem natOfMask_eq_zero_iff {r₁ : ℕ} (m : Fin r₁ → ZMod 2) :
    natOfMask m = 0 ↔ m = 0 := by
  constructor
  · intro h0
    rw [← maskOfNat_natOfMask m, h0]
    funext r; simp [maskOfNat, boolToZ2]
  · intro h0; subst h0; simp [natOfMask]

private theorem natOfMask_inj {r₁ : ℕ} {m₁ m₂ : Fin r₁ → ZMod 2}
    (h : natOfMask m₁ = natOfMask m₂) : m₁ = m₂ := by
  rw [← maskOfNat_natOfMask m₁, ← maskOfNat_natOfMask m₂, h]

private theorem q6_pair_eq_iff {g₁ d₁ g₂ d₂ : Fin 3 → ZMod 2} :
    natOfMask g₁ + 8 * natOfMask d₁ = natOfMask g₂ + 8 * natOfMask d₂ ↔ (g₁, d₁) = (g₂, d₂) := by
  constructor
  · intro h
    have hg1 : natOfMask g₁ < 8 := natOfMask_lt g₁
    have hg2 : natOfMask g₂ < 8 := natOfMask_lt g₂
    have h1 : natOfMask g₁ = natOfMask g₂ := by omega
    have h2 : natOfMask d₁ = natOfMask d₂ := by omega
    exact Prod.ext (natOfMask_inj h1) (natOfMask_inj h2)
  · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl

private theorem sig4Nat_comm (quads : List (ℕ × ℕ × ℕ × ℕ)) (k1 k2 : ℕ) :
    sig4Nat quads k1 k2 = sig4Nat quads k2 k1 := by
  have hdeg : ∀ a b c d : ℕ, deg4Bool k1 k2 a b c d = deg4Bool k2 k1 a b c d := by
    intro a b c d
    unfold deg4Bool
    cases k1.testBit (a + c) <;> cases k2.testBit (b + d) <;>
      cases k1.testBit (a + d) <;> cases k2.testBit (b + c) <;>
      cases k1.testBit (b + c) <;> cases k2.testBit (a + d) <;>
      cases k1.testBit (b + d) <;> cases k2.testBit (a + c) <;> decide
  unfold sig4Nat
  simp only [hdeg]

private theorem sig4Nat_zero_left (quads : List (ℕ × ℕ × ℕ × ℕ)) (k2 : ℕ) :
    sig4Nat quads 0 k2 = 0 := by
  have hdeg : ∀ a b c d : ℕ, deg4Bool 0 k2 a b c d = false := fun a b c d => by
    simp [deg4Bool]
  have hfold : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)),
      l.foldl (fun acc _ => acc * 2 + 0) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  unfold sig4Nat
  simp only [hdeg, Bool.false_eq_true, ↓reduceIte]
  exact hfold quads

private theorem xor_ite_const (c₁ c₂ : Bool) (v : ℕ) :
    (if c₁ then v else 0) ^^^ (if c₂ then v else 0) = if xor c₁ c₂ then v else 0 := by
  cases c₁ <;> cases c₂ <;> simp

private theorem qStarNat_xor (na nb a b : ℕ) :
    qStarNat na nb (a ^^^ b) = qStarNat na nb a ^^^ qStarNat na nb b := by
  have hx6 : ∀ a1 b1 a2 b2 a3 b3 : Bool,
      xor (xor (xor a1 b1) (xor a2 b2)) (xor a3 b3) =
      xor (xor (xor a1 a2) a3) (xor (xor b1 b2) b3) := by decide
  unfold qStarNat
  simp only [Nat.testBit_xor, ← xor_ite_const]
  apply Nat.eq_of_testBit_eq; intro t
  simp only [Nat.testBit_xor]
  exact hx6 _ _ _ _ _ _

private theorem qCpNat_xor (na nb a b : ℕ) :
    qCpNat na nb (a ^^^ b) = qCpNat na nb a ^^^ qCpNat na nb b := by
  have hx6 : ∀ a1 b1 a2 b2 a3 b3 : Bool,
      xor (xor (xor a1 b1) (xor a2 b2)) (xor a3 b3) =
      xor (xor (xor a1 a2) a3) (xor (xor b1 b2) b3) := by decide
  unfold qCpNat
  simp only [Nat.testBit_xor, ← xor_ite_const]
  apply Nat.eq_of_testBit_eq; intro t
  simp only [Nat.testBit_xor]
  exact hx6 _ _ _ _ _ _

private theorem q6Nat_xor (na nb a b : ℕ) :
    q6Nat na nb (a ^^^ b) = q6Nat na nb a ^^^ q6Nat na nb b := by
  have hx4 : ∀ x1 y1 x2 y2 : Bool, xor (xor x1 y1) (xor x2 y2) = xor (xor x1 x2) (xor y1 y2) := by
    decide
  have hmod : (a ^^^ b) % 8 = (a % 8) ^^^ (b % 8) := by
    apply Nat.eq_of_testBit_eq; intro t
    simp only [Nat.testBit_xor, show (8 : ℕ) = 2 ^ 3 by decide, Nat.testBit_mod_two_pow]
    cases decide (t < 3) <;> simp
  have hdiv : (a ^^^ b) / 8 = (a / 8) ^^^ (b / 8) := by
    apply Nat.eq_of_testBit_eq; intro t
    simp only [Nat.testBit_xor, show (8 : ℕ) = 2 ^ 3 by decide, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight]
  unfold q6Nat
  rw [hmod, hdiv, qStarNat_xor, qCpNat_xor]
  apply Nat.eq_of_testBit_eq; intro t
  simp only [Nat.testBit_xor]
  exact hx4 _ _ _ _

private theorem deg4Bool_xor_right (m₁ m₂ i₁ i₂ j₁ j₂ : ℕ) :
    deg4Bool m₁ (m₁ ^^^ m₂) i₁ i₂ j₁ j₂ = deg4Bool m₁ m₂ i₁ i₂ j₁ j₂ := by
  unfold deg4Bool
  simp only [Nat.testBit_xor, Bool.and_xor_distrib_left]
  have h14 : (m₁.testBit (i₁ + j₁) && m₁.testBit (i₂ + j₂)) =
      (m₁.testBit (i₂ + j₂) && m₁.testBit (i₁ + j₁)) := Bool.and_comm _ _
  have h23 : (m₁.testBit (i₁ + j₂) && m₁.testBit (i₂ + j₁)) =
      (m₁.testBit (i₂ + j₁) && m₁.testBit (i₁ + j₂)) := Bool.and_comm _ _
  rw [h14, h23]
  have hcancel : ∀ x y u1 u2 u3 u4 : Bool,
      xor (xor (xor x u1) (xor y u2)) (xor (xor y u3) (xor x u4)) =
      xor (xor u1 u2) (xor u3 u4) := by decide
  exact hcancel _ _ _ _ _ _

private theorem sig4Nat_xor_right (quads : List (ℕ × ℕ × ℕ × ℕ)) (m₁ m₂ : ℕ) :
    sig4Nat quads m₁ (m₁ ^^^ m₂) = sig4Nat quads m₁ m₂ := by
  unfold sig4Nat
  simp only [deg4Bool_xor_right]

private theorem canonPlane2_exists (b1 b2 : Fin 64) (hb1 : 0 < b1.val) (hlt : b1.val < b2.val) :
    ∃ c1 c2 : Fin 64,
      0 < c1.val ∧ c1.val < c2.val ∧ c2.val < c1.val ^^^ c2.val ∧
      (∀ na nb quads,
        sig4Nat quads (q6Nat na nb c1.val) (q6Nat na nb c2.val) =
        sig4Nat quads (q6Nat na nb b1.val) (q6Nat na nb b2.val)) ∧
      (∀ v : ℕ,
        (v = c1.val ∨ v = c2.val ∨ v = c1.val ^^^ c2.val) ↔
        (v = b1.val ∨ v = b2.val ∨ v = b1.val ^^^ b2.val)) := by
  have hb3_lt : b1.val ^^^ b2.val < 64 := Nat.xor_lt_two_pow (n := 6) b1.isLt b2.isLt
  have hx1 : b1.val ^^^ (b1.val ^^^ b2.val) = b2.val := by
    apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
    cases b1.val.testBit t <;> cases b2.val.testBit t <;> decide
  have hx2 : (b1.val ^^^ b2.val) ^^^ b1.val = b2.val := by rw [Nat.xor_comm, hx1]
  have hb3_pos : 0 < b1.val ^^^ b2.val := by
    by_contra h0
    have heq0 : b1.val ^^^ b2.val = 0 := by omega
    have h12 : b1.val = b2.val := by
      have := hx1; rw [heq0, Nat.xor_zero] at this; exact this
    omega
  have hb3_ne1 : b1.val ^^^ b2.val ≠ b1.val := by
    intro h; have := congrArg (b1.val ^^^ ·) h
    rw [hx1, Nat.xor_self] at this; omega
  have hb3_ne2 : b1.val ^^^ b2.val ≠ b2.val := by
    intro h; have := congrArg (· ^^^ b2.val) h
    have hx3 : (b1.val ^^^ b2.val) ^^^ b2.val = b1.val := by
      apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
      cases b1.val.testBit t <;> cases b2.val.testBit t <;> decide
    rw [hx3, Nat.xor_self] at this; omega
  by_cases h23 : b2.val < b1.val ^^^ b2.val
  · exact ⟨b1, b2, hb1, hlt, h23, fun _ _ _ => rfl, fun _ => Iff.rfl⟩
  · by_cases h13 : b1.val < b1.val ^^^ b2.val
    · refine ⟨b1, ⟨b1.val ^^^ b2.val, hb3_lt⟩, hb1, h13, by dsimp only; rw [hx1]; omega, ?_, ?_⟩
      · intro na nb quads
        dsimp only; rw [q6Nat_xor, sig4Nat_xor_right]
      · intro v; dsimp only; rw [hx1]; tauto
    · refine ⟨⟨b1.val ^^^ b2.val, hb3_lt⟩, b1, hb3_pos, by dsimp only; omega, by dsimp only; rw [hx2]; omega, ?_, ?_⟩
      · intro na nb quads
        dsimp only; rw [sig4Nat_comm, q6Nat_xor, sig4Nat_xor_right]
      · intro v; dsimp only; rw [hx2]; tauto

private theorem natOfMask_zero (d : ℕ) : natOfMask (0 : Fin d → ZMod 2) = 0 := by
  simp [natOfMask]

private theorem natOfMask_single3 (p : Fin 3) :
    natOfMask (Pi.single (M := fun _ => ZMod 2) p 1) = 1 <<< p.val := by
  unfold natOfMask
  rw [Finset.sum_eq_single p]
  · simp [Nat.one_shiftLeft]
  · intro r _ hr; simp [Pi.single_eq_of_ne hr]
  · intro hm; exact absurd (Finset.mem_univ p) hm

private theorem xor_span2_trans {u₁ u₂ v₁ v₂ w : ℕ} (hv : v₁ ≠ v₂)
    (h1 : v₁ = u₁ ∨ v₁ = u₂ ∨ v₁ = u₁ ^^^ u₂)
    (h2 : v₂ = u₁ ∨ v₂ = u₂ ∨ v₂ = u₁ ^^^ u₂)
    (hw : w = v₁ ∨ w = v₂ ∨ w = v₁ ^^^ v₂) :
    w = u₁ ∨ w = u₂ ∨ w = u₁ ^^^ u₂ := by
  have hx1 : (u₁ ^^^ u₂) ^^^ u₁ = u₂ := by
    apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
    cases u₁.testBit t <;> cases u₂.testBit t <;> decide
  have hx2 : (u₁ ^^^ u₂) ^^^ u₂ = u₁ := by
    apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
    cases u₁.testBit t <;> cases u₂.testBit t <;> decide
  have hx3 : u₁ ^^^ (u₁ ^^^ u₂) = u₂ := by rw [Nat.xor_comm, hx1]
  have hx4 : u₂ ^^^ (u₁ ^^^ u₂) = u₁ := by rw [Nat.xor_comm, hx2]
  rcases hw with rfl | rfl | rfl
  · exact h1
  · exact h2
  · rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact absurd h.symm hv
    · right; right; rw [h]
    · right; left; rw [h, hx3]
    · right; right; rw [h, Nat.xor_comm]
    · exact absurd h.symm hv
    · left; rw [h, hx4]
    · right; left; rw [h, hx1]
    · left; rw [h, hx2]
    · exact absurd h.symm hv

private theorem xor_span2_symm {u₁ u₂ v₁ v₂ : ℕ} (hv : v₁ ≠ v₂)
    (h1 : v₁ = u₁ ∨ v₁ = u₂ ∨ v₁ = u₁ ^^^ u₂)
    (h2 : v₂ = u₁ ∨ v₂ = u₂ ∨ v₂ = u₁ ^^^ u₂) :
    (u₁ = v₁ ∨ u₁ = v₂ ∨ u₁ = v₁ ^^^ v₂) ∧ (u₂ = v₁ ∨ u₂ = v₂ ∨ u₂ = v₁ ^^^ v₂) := by
  have hx1 : (u₁ ^^^ u₂) ^^^ u₁ = u₂ := by
    apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
    cases u₁.testBit t <;> cases u₂.testBit t <;> decide
  have hx2 : (u₁ ^^^ u₂) ^^^ u₂ = u₁ := by
    apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
    cases u₁.testBit t <;> cases u₂.testBit t <;> decide
  have hx3 : u₁ ^^^ (u₁ ^^^ u₂) = u₂ := by rw [Nat.xor_comm, hx1]
  have hx4 : u₂ ^^^ (u₁ ^^^ u₂) = u₁ := by rw [Nat.xor_comm, hx2]
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
  · exact absurd rfl hv
  · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨Or.inl rfl, Or.inr (Or.inr hx3.symm)⟩
  · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
  · exact absurd rfl hv
  · exact ⟨Or.inr (Or.inr hx4.symm), Or.inl rfl⟩
  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr hx1.symm)⟩
  · exact ⟨Or.inr (Or.inr hx2.symm), Or.inr (Or.inl rfl)⟩
  · exact absurd rfl hv

private theorem build_hTypeL_deg4 {na nb : ℕ}
    (quads : List (ℕ × ℕ × ℕ × ℕ))
    (hvalid : quads.all (fun q => decide (q.1 < na ∧ q.2.1 < na ∧ q.1 ≠ q.2.1 ∧
      q.2.2.1 < nb ∧ q.2.2.2 < nb ∧ q.2.2.1 ≠ q.2.2.2)) = true)
    (hQstar_eq : ∀ a : Fin 8, maskOfNat (na + nb - 1) (qStarNat na nb a.val) = qStarMask na nb (maskOfNat 3 a.val))
    (hQstar_lt : ∀ a : Fin 8, qStarNat na nb a.val < 2 ^ (na + nb - 1))
    (hQ6_eq : ∀ ab : Fin 64, maskOfNat (na + nb - 1) (q6Nat na nb ab.val) =
      q6Mask na nb (maskOfNat 3 (ab.val % 8)) (maskOfNat 3 (ab.val / 8)))
    (hQ6_lt : ∀ ab : Fin 64, q6Nat na nb ab.val < 2 ^ (na + nb - 1))
    (hL_zero : ∀ b1 b2 : Fin 64, b1.val < b2.val →
      sig4Nat quads (q6Nat na nb b1.val) (q6Nat na nb b2.val) = 0 →
      b1.val = 0 ∨ ∃ p : Fin 3,
        (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
        (8 * (1 <<< p.val) = b1.val ∨ 8 * (1 <<< p.val) = b2.val ∨ 8 * (1 <<< p.val) = b1.val ^^^ b2.val))
    (hL_plane : ∀ a1 a2 : Fin 8, 0 < a1.val → 0 < a2.val → a1.val ≠ a2.val →
      ∃ k : Fin 7,
        sig4Nat quads (qStarNat na nb a1.val) (qStarNat na nb a2.val) =
          sig4Nat quads (qStarNat na nb (qStarPlane1 k)) (qStarNat na nb (qStarPlane2 k)) ∧
        sig4Nat quads (qStarNat na nb (qStarPlane1 k)) (qStarNat na nb (qStarPlane2 k)) ≠ 0 ∧
        (qStarPlane1 k = a1.val ∨ qStarPlane1 k = a2.val ∨ qStarPlane1 k = a1.val ^^^ a2.val) ∧
        (qStarPlane2 k = a1.val ∨ qStarPlane2 k = a2.val ∨ qStarPlane2 k = a1.val ^^^ a2.val))
    (hL_nz : ∀ b1 b2 : Fin 64, 0 < b1.val → b1.val < b2.val →
      let s := sig4Nat quads (q6Nat na nb b1.val) (q6Nat na nb b2.val)
      ∀ k : Fin 7, s = sig4Nat quads (qStarNat na nb (qStarPlane1 k)) (qStarNat na nb (qStarPlane2 k)) →
        ((qStarPlane1 k = b1.val ∨ qStarPlane1 k = b2.val ∨ qStarPlane1 k = b1.val ^^^ b2.val) ∧
         (qStarPlane2 k = b1.val ∨ qStarPlane2 k = b2.val ∨ qStarPlane2 k = b1.val ^^^ b2.val)) ∨
        ∃ p : Fin 3, ∃ x : Fin 8,
          x.val ≠ 1 <<< p.val ∧
          (1 <<< p.val = qStarPlane1 k ∨ 1 <<< p.val = qStarPlane2 k ∨ 1 <<< p.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
          (x.val = qStarPlane1 k ∨ x.val = qStarPlane2 k ∨ x.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
          (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
          ((x.val + 8 * (1 <<< p.val)) = b1.val ∨ (x.val + 8 * (1 <<< p.val)) = b2.val ∨
           (x.val + 8 * (1 <<< p.val)) = b1.val ^^^ b2.val)) :
    ∀ (α₁ α₂ γ₁ δ₁ γ₂ δ₂ : Fin 3 → ZMod 2),
      (α₁ = 0 ∨ (α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₁ ≠ α₂)) →
      ((γ₁ = 0 ∧ δ₁ = 0) ∨ ((γ₁, δ₁) ≠ (0, 0) ∧ (γ₂, δ₂) ≠ (0, 0) ∧ (γ₁, δ₁) ≠ (γ₂, δ₂))) →
      (∀ (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb), i₁ ≠ i₂ → j₁ ≠ j₂ →
        hankelEntry na nb (qStarMask na nb α₁) i₁ j₁ * hankelEntry na nb (qStarMask na nb α₂) i₂ j₂ +
        hankelEntry na nb (qStarMask na nb α₁) i₁ j₂ * hankelEntry na nb (qStarMask na nb α₂) i₂ j₁ +
        hankelEntry na nb (qStarMask na nb α₁) i₂ j₁ * hankelEntry na nb (qStarMask na nb α₂) i₁ j₂ +
        hankelEntry na nb (qStarMask na nb α₁) i₂ j₂ * hankelEntry na nb (qStarMask na nb α₂) i₁ j₁ =
        hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₁ j₁ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₂ j₂ +
        hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₁ j₂ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₂ j₁ +
        hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₂ j₁ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₁ j₂ +
        hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₂ j₂ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₁ j₁) →
      TypeLMatched α₁ α₂ γ₁ δ₁ γ₂ δ₂ := by
  intro α₁ α₂ γ₁ δ₁ γ₂ δ₂ hα hγ hdeg4
  have hsig := sig4Nat_eq_of_all_deg4_eq quads hvalid (qStarMask na nb α₁) (qStarMask na nb α₂)
    (q6Mask na nb γ₁ δ₁) (q6Mask na nb γ₂ δ₂) hdeg4
  have hqs : ∀ α : Fin 3 → ZMod 2, natOfMask (qStarMask na nb α) = qStarNat na nb (natOfMask α) := by
    intro α
    let a : Fin 8 := ⟨natOfMask α, natOfMask_lt α⟩
    have h1 := hQstar_eq a
    rw [show maskOfNat 3 a.val = α from maskOfNat_natOfMask α] at h1
    rw [← h1, natOfMask_eq_of_lt (hQstar_lt a)]
  have hq6 : ∀ γ δ : Fin 3 → ZMod 2,
      natOfMask (q6Mask na nb γ δ) = q6Nat na nb (natOfMask γ + 8 * natOfMask δ) := by
    intro γ δ
    have hg : natOfMask γ < 8 := natOfMask_lt γ
    have hd : natOfMask δ < 8 := natOfMask_lt δ
    let ab : Fin 64 := ⟨natOfMask γ + 8 * natOfMask δ, by omega⟩
    have h1 := hQ6_eq ab
    have hmod : ab.val % 8 = natOfMask γ := by simp [ab, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
    have hdiv : ab.val / 8 = natOfMask δ := by
      simp [ab, Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hg]
    rw [hmod, hdiv, maskOfNat_natOfMask γ, maskOfNat_natOfMask δ] at h1
    rw [← h1, natOfMask_eq_of_lt (hQ6_lt ab)]
  rw [hqs α₁, hqs α₂, hq6 γ₁ δ₁, hq6 γ₂ δ₂] at hsig
  let na1 : Fin 8 := ⟨natOfMask α₁, natOfMask_lt α₁⟩
  let na2 : Fin 8 := ⟨natOfMask α₂, natOfMask_lt α₂⟩
  let nb1 : Fin 64 := ⟨natOfMask γ₁ + 8 * natOfMask δ₁, by have := natOfMask_lt γ₁; have := natOfMask_lt δ₁; omega⟩
  let nb2 : Fin 64 := ⟨natOfMask γ₂ + 8 * natOfMask δ₂, by have := natOfMask_lt γ₂; have := natOfMask_lt δ₂; omega⟩
  have hLiftB : ∀ (g d : Fin 3 → ZMod 2),
      ((natOfMask g + 8 * natOfMask d) = nb1.val ∨
       (natOfMask g + 8 * natOfMask d) = nb2.val ∨
       (natOfMask g + 8 * natOfMask d) = nb1.val ^^^ nb2.val) →
      ((g, d) = (γ₁, δ₁) ∨ (g, d) = (γ₂, δ₂) ∨ (g, d) = (γ₁ + γ₂, δ₁ + δ₂)) := by
    intro g d hor
    rcases hor with h | h | h
    · left; exact q6_pair_eq_iff.mp h
    · right; left; exact q6_pair_eq_iff.mp h
    · right; right; rw [← q6_pair_xor] at h; exact q6_pair_eq_iff.mp h
  have hLiftB_swap : ∀ (g d : Fin 3 → ZMod 2),
      ((natOfMask g + 8 * natOfMask d) = nb2.val ∨
       (natOfMask g + 8 * natOfMask d) = nb1.val ∨
       (natOfMask g + 8 * natOfMask d) = nb2.val ^^^ nb1.val) →
      ((g, d) = (γ₁, δ₁) ∨ (g, d) = (γ₂, δ₂) ∨ (g, d) = (γ₁ + γ₂, δ₁ + δ₂)) := by
    intro g d hor
    apply hLiftB g d
    rw [Nat.xor_comm nb2.val nb1.val] at hor
    tauto
  have hLiftA : ∀ (a : Fin 3 → ZMod 2),
      (natOfMask a = na1.val ∨ natOfMask a = na2.val ∨ natOfMask a = na1.val ^^^ na2.val) →
      (a = α₁ ∨ a = α₂ ∨ a = α₁ + α₂) := by
    intro a hor
    rcases hor with h | h | h
    · left; exact natOfMask_inj h
    · right; left; exact natOfMask_inj h
    · right; right; rw [← natOfMask_xor] at h; exact natOfMask_inj h
  rcases hα with rfl | ⟨ha1, ha2, ha12⟩
  · -- `α₁ = 0` ⇒ `sig4 = 0`!
    have hzero : sig4Nat quads (q6Nat na nb nb1.val) (q6Nat na nb nb2.val) = 0 := by
      have h0 : qStarNat na nb (natOfMask (0 : Fin 3 → ZMod 2)) = 0 := by simp [natOfMask, qStarNat]
      rw [h0, sig4Nat_zero_left] at hsig
      exact hsig.symm
    rcases hγ with ⟨rfl, rfl⟩ | ⟨hg1, hg2, hg12⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · have hnb1_pos : 0 < nb1.val := by
        by_contra h0
        apply hg1
        have heq0 : natOfMask γ₁ + 8 * natOfMask δ₁ = 0 := by dsimp only [nb1] at h0; omega
        exact Prod.ext ((natOfMask_eq_zero_iff γ₁).mp (by omega)) ((natOfMask_eq_zero_iff δ₁).mp (by omega))
      have hnb_ne : nb1.val ≠ nb2.val := fun h => hg12 (q6_pair_eq_iff.mp h)
      right; left; refine ⟨rfl, ?_⟩
      by_cases hlt : nb1.val < nb2.val
      · rcases hL_zero nb1 nb2 hlt hzero with h0 | ⟨p, hpC, hpCp⟩
        · omega
        · refine ⟨p, ?_, ?_⟩
          · apply hLiftB (Pi.single p 1) 0
            rw [natOfMask_single3, natOfMask_zero]; simpa using hpC
          · apply hLiftB 0 (Pi.single p 1)
            rw [natOfMask_single3, natOfMask_zero]; simpa using hpCp
      · have hgt : nb2.val < nb1.val := by omega
        rw [sig4Nat_comm] at hzero
        rcases hL_zero nb2 nb1 hgt hzero with h0 | ⟨p, hpC, hpCp⟩
        · exfalso; apply hg2
          have heq0 : natOfMask γ₂ + 8 * natOfMask δ₂ = 0 := h0
          exact Prod.ext ((natOfMask_eq_zero_iff γ₂).mp (by omega)) ((natOfMask_eq_zero_iff δ₂).mp (by omega))
        · refine ⟨p, ?_, ?_⟩
          · apply hLiftB_swap (Pi.single p 1) 0
            rw [natOfMask_single3, natOfMask_zero]; simpa using hpC
          · apply hLiftB_swap 0 (Pi.single p 1)
            rw [natOfMask_single3, natOfMask_zero]; simpa using hpCp
  · -- `α₁ ≠ 0, α₂ ≠ 0, α₁ ≠ α₂`: `sig4 ≠ 0`, so `(γ₁, δ₁) ≠ (0, 0)`!
    have hna1_pos : 0 < na1.val := by
      have : na1.val ≠ 0 := fun h => ha1 ((natOfMask_eq_zero_iff α₁).mp h)
      omega
    have hna2_pos : 0 < na2.val := by
      have : na2.val ≠ 0 := fun h => ha2 ((natOfMask_eq_zero_iff α₂).mp h)
      omega
    have hna_ne : na1.val ≠ na2.val := fun h => ha12 (natOfMask_inj h)
    obtain ⟨k, hksig, hknz, hkp1, hkp2⟩ := hL_plane na1 na2 hna1_pos hna2_pos hna_ne
    have hsig_k : sig4Nat quads (q6Nat na nb nb1.val) (q6Nat na nb nb2.val) =
        sig4Nat quads (qStarNat na nb (qStarPlane1 k)) (qStarNat na nb (qStarPlane2 k)) := by
      rw [← hsig, hksig]
    rcases hγ with ⟨rfl, rfl⟩ | ⟨hg1, hg2, hg12⟩
    · exfalso
      have hnb0 : nb1.val = 0 := by simp [nb1, natOfMask]
      have hq60 : q6Nat na nb 0 = 0 := by simp [q6Nat, qStarNat, qCpNat]
      rw [hnb0, hq60, sig4Nat_zero_left] at hsig_k
      exact hknz hsig_k.symm
    · have hnb1_pos : 0 < nb1.val := by
        by_contra h0; apply hg1
        have heq0 : natOfMask γ₁ + 8 * natOfMask δ₁ = 0 := by dsimp only [nb1] at h0; omega
        exact Prod.ext ((natOfMask_eq_zero_iff γ₁).mp (by omega)) ((natOfMask_eq_zero_iff δ₁).mp (by omega))
      have hnb2_pos : 0 < nb2.val := by
        by_contra h0; apply hg2
        have heq0 : natOfMask γ₂ + 8 * natOfMask δ₂ = 0 := by dsimp only [nb2] at h0; omega
        exact Prod.ext ((natOfMask_eq_zero_iff γ₂).mp (by omega)) ((natOfMask_eq_zero_iff δ₂).mp (by omega))
      have hnb_ne : nb1.val ≠ nb2.val := fun h => hg12 (q6_pair_eq_iff.mp h)
      -- Helper lifting `(qStarPlane1 k, qStarPlane2 k)` membership in `{b1, b2, b1^b2}` to `TypeLMatched`!
      have hFinish : ∀ (u1 u2 : Fin 64), 0 < u1.val → u1.val < u2.val →
          sig4Nat quads (q6Nat na nb u1.val) (q6Nat na nb u2.val) =
            sig4Nat quads (qStarNat na nb (qStarPlane1 k)) (qStarNat na nb (qStarPlane2 k)) →
          (∀ g d : Fin 3 → ZMod 2,
            (natOfMask g + 8 * natOfMask d = u1.val ∨ natOfMask g + 8 * natOfMask d = u2.val ∨
              natOfMask g + 8 * natOfMask d = u1.val ^^^ u2.val) →
            ((g, d) = (γ₁, δ₁) ∨ (g, d) = (γ₂, δ₂) ∨ (g, d) = (γ₁ + γ₂, δ₁ + δ₂))) →
          TypeLMatched α₁ α₂ γ₁ δ₁ γ₂ δ₂ := by
        intro u1 u2 hu1 hlt husig hLiftU
        have hp_ne : qStarPlane1 k ≠ qStarPlane2 k := by fin_cases k <;> decide
        rcases hL_nz u1 u2 hu1 hlt k husig with ⟨hp1B, hp2B⟩ | ⟨p, x, hx_ne, hp_inP, hx_inP, hp_inU, hxp_inU⟩
        · -- **B1:** `span{qStarPlane1 k, qStarPlane2 k} = span{na1, na2} = span{u1, u2}`!
          have hsym := xor_span2_symm hp_ne hkp1 hkp2
          right; right; left
          refine ⟨ha1, ha2, ha12, ?_, ?_⟩
          · apply hLiftU α₁ 0
            rw [natOfMask_zero, mul_zero, add_zero]
            exact xor_span2_trans hp_ne hp1B hp2B hsym.1
          · apply hLiftU α₂ 0
            rw [natOfMask_zero, mul_zero, add_zero]
            exact xor_span2_trans hp_ne hp1B hp2B hsym.2
        · -- **B2!**
          have hxlt : x.val < 2 ^ 3 := x.isLt
          right; right; right
          refine ⟨ha1, ha2, ha12, p, maskOfNat 3 x.val, ?_, ?_, ?_, ?_, ?_⟩
          · intro heq; apply hx_ne
            have h1 := congrArg natOfMask heq
            rw [natOfMask_eq_of_lt hxlt, natOfMask_single3] at h1; exact h1
          · apply hLiftA (Pi.single p 1)
            rw [natOfMask_single3]; exact xor_span2_trans hp_ne hkp1 hkp2 hp_inP
          · apply hLiftA (maskOfNat 3 x.val)
            rw [natOfMask_eq_of_lt hxlt]; exact xor_span2_trans hp_ne hkp1 hkp2 hx_inP
          · apply hLiftU (Pi.single p 1) 0
            rw [natOfMask_single3, natOfMask_zero]; simpa using hp_inU
          · apply hLiftU (maskOfNat 3 x.val) (Pi.single p 1)
            rw [natOfMask_eq_of_lt hxlt, natOfMask_single3]; exact hxp_inU
      by_cases hlt : nb1.val < nb2.val
      · exact hFinish nb1 nb2 hnb1_pos hlt hsig_k hLiftB
      · have hgt : nb2.val < nb1.val := by omega
        rw [sig4Nat_comm] at hsig_k
        exact hFinish nb2 nb1 hnb2_pos hgt hsig_k hLiftB_swap

/-- Linear `m`-coefficient bitmask of a packed quad `code = i1 + 8*i2 + 64*j1 + 512*j2` against `q`. -/
private def deg4CodeRowMask (q code : ℕ) : ℕ :=
  let i1 := code &&& 7
  let i2 := (code >>> 3) &&& 7
  let j1 := (code >>> 6) &&& 7
  let j2 := (code >>> 9) &&& 7
  let m0 := if q.testBit (i2 + j2) then 1 <<< (i1 + j1) else 0
  let m1 := if q.testBit (i2 + j1) then 1 <<< (i1 + j2) else 0
  let m2 := if q.testBit (i1 + j2) then 1 <<< (i2 + j1) else 0
  let m3 := if q.testBit (i1 + j1) then 1 <<< (i2 + j2) else 0
  m0 ^^^ m1 ^^^ m2 ^^^ m3

private def checkTypeFEntry (na nb q target : ℕ) (codes : List ℕ) : Bool :=
  codes.all (fun c =>
    let i1 := c &&& 7; let i2 := (c >>> 3) &&& 7
    let j1 := (c >>> 6) &&& 7; let j2 := (c >>> 9) &&& 7
    decide (i1 < na ∧ i2 < na ∧ i1 ≠ i2 ∧ j1 < nb ∧ j2 < nb ∧ j1 ≠ j2)) &&
  (codes.foldl (fun acc c => acc ^^^ deg4CodeRowMask q c) 0 == target)

/-- Linear `Q₆^⊥` dual-quad elimination for `hTypeF_deg4`: if `codes` XOR-combines to `target`
and `⟨m, target⟩ ≠ 0`, then at least one quad in `codes` has nonzero degree-4 product with `q`. -/
private theorem deg4_elim_typeF {na nb : ℕ}
    (m q : Fin (na + nb - 1) → ZMod 2) (target : ℕ) (codes : List ℕ)
    (hchk : checkTypeFEntry na nb (natOfMask q) target codes = true)
    (hdot : (∑ r : Fin (na + nb - 1), boolToZ2 (target.testBit r.val) * m r) ≠ 0) :
    ∃ (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb), i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      hankelEntry na nb m i₁ j₁ * hankelEntry na nb q i₂ j₂ +
      hankelEntry na nb m i₁ j₂ * hankelEntry na nb q i₂ j₁ +
      hankelEntry na nb m i₂ j₁ * hankelEntry na nb q i₁ j₂ +
      hankelEntry na nb m i₂ j₂ * hankelEntry na nb q i₁ j₁ ≠ 0 := by
  have hsingle_term : ∀ (a b : ℕ) (ha : a < na + nb - 1) (hb : b < na + nb - 1),
      (∑ r : Fin (na + nb - 1),
        boolToZ2 ((if (natOfMask q).testBit b then 1 <<< a else 0).testBit r.val) * m r) =
      m ⟨a, ha⟩ * q ⟨b, hb⟩ := by
    intro a b ha hb
    rw [testBit_natOfMask q ⟨b, hb⟩]
    rcases z2_eq_zero_or_one (q ⟨b, hb⟩) with hq | hq
    · simp [hq, boolToZ2]
    · simp only [hq, decide_true, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single ⟨a, ha⟩]
      · rw [testBit_one_shiftLeft]; simp [boolToZ2]
      · intro r _ hr
        have hne : a ≠ r.val := fun h => hr (Fin.ext h.symm)
        rw [testBit_one_shiftLeft]; simp [hne, boolToZ2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hcode : ∀ c : ℕ,
      let i1 := c &&& 7; let i2 := (c >>> 3) &&& 7
      let j1 := (c >>> 6) &&& 7; let j2 := (c >>> 9) &&& 7
      (hi1 : i1 < na) → (hi2 : i2 < na) → (hj1 : j1 < nb) → (hj2 : j2 < nb) →
      (∑ r : Fin (na + nb - 1), boolToZ2 ((deg4CodeRowMask (natOfMask q) c).testBit r.val) * m r) =
        hankelEntry na nb m ⟨i1, hi1⟩ ⟨j1, hj1⟩ * hankelEntry na nb q ⟨i2, hi2⟩ ⟨j2, hj2⟩ +
        hankelEntry na nb m ⟨i1, hi1⟩ ⟨j2, hj2⟩ * hankelEntry na nb q ⟨i2, hi2⟩ ⟨j1, hj1⟩ +
        hankelEntry na nb m ⟨i2, hi2⟩ ⟨j1, hj1⟩ * hankelEntry na nb q ⟨i1, hi1⟩ ⟨j2, hj2⟩ +
        hankelEntry na nb m ⟨i2, hi2⟩ ⟨j2, hj2⟩ * hankelEntry na nb q ⟨i1, hi1⟩ ⟨j1, hj1⟩ := by
    intro c i1 i2 j1 j2 hi1 hi2 hj1 hj2
    unfold deg4CodeRowMask
    simp only [Nat.testBit_xor, boolToZ2_xor, add_mul, Finset.sum_add_distrib]
    rw [hsingle_term (i1 + j1) (i2 + j2) (by omega) (by omega),
        hsingle_term (i1 + j2) (i2 + j1) (by omega) (by omega),
        hsingle_term (i2 + j1) (i1 + j2) (by omega) (by omega),
        hsingle_term (i2 + j2) (i1 + j1) (by omega) (by omega)]
    rfl
  by_contra hnone
  push Not at hnone
  unfold checkTypeFEntry at hchk
  rw [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hall, hfold_eq⟩
  have hind : ∀ (l : List ℕ) (init : ℕ),
      (∀ c ∈ l, let i1 := c &&& 7; let i2 := (c >>> 3) &&& 7
        let j1 := (c >>> 6) &&& 7; let j2 := (c >>> 9) &&& 7
        i1 < na ∧ i2 < na ∧ i1 ≠ i2 ∧ j1 < nb ∧ j2 < nb ∧ j1 ≠ j2) →
      (∑ r : Fin (na + nb - 1),
        boolToZ2 ((l.foldl (fun acc c => acc ^^^ deg4CodeRowMask (natOfMask q) c) init).testBit r.val) * m r) =
      (∑ r : Fin (na + nb - 1), boolToZ2 (init.testBit r.val) * m r) := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons c cs ih =>
        intro init hmem
        rw [List.foldl_cons, ih _ (fun x hx => hmem x (by simp [hx]))]
        have ⟨hi1, hi2, hine, hj1, hj2, hjne⟩ := hmem c (by simp)
        simp_rw [Nat.testBit_xor, boolToZ2_xor, add_mul, Finset.sum_add_distrib]
        rw [hcode c hi1 hi2 hj1 hj2, hnone ⟨_, hi1⟩ ⟨_, hi2⟩ ⟨_, hj1⟩ ⟨_, hj2⟩
          (fun h => hine (congrArg Fin.val h)) (fun h => hjne (congrArg Fin.val h)), add_zero]
  have hzero : (∑ r : Fin (na + nb - 1), boolToZ2 (target.testBit r.val) * m r) = 0 := by
    rw [← hfold_eq, hind codes 0 (fun c hc => of_decide_eq_true (List.all_eq_true.mp hall c hc))]
    simp [boolToZ2]
  exact hdot hzero

private theorem sum_testBit_two {d : ℕ} (i j : Fin d) (m : Fin d → ZMod 2) :
    (∑ r : Fin d, boolToZ2 (((1 <<< i.val) ^^^ (1 <<< j.val)).testBit r.val) * m r) = m i + m j := by
  simp_rw [Nat.testBit_xor, testBit_one_shiftLeft, boolToZ2_xor, add_mul, Finset.sum_add_distrib]
  have h1 : ∀ k : Fin d, (∑ r : Fin d, boolToZ2 (decide (k.val = r.val)) * m r) = m k := fun k => by
    rw [Finset.sum_eq_single k]
    · simp [boolToZ2]
    · intro r _ hr
      have hne : k.val ≠ r.val := fun h => hr (Fin.ext h.symm)
      simp [hne, boolToZ2]
    · intro hm; exact absurd (Finset.mem_univ k) hm
  rw [h1 i, h1 j]

/-! #### 1.4A Concrete Witnesses & Unconditional Floor for `Mul₄,₅` (`MC(Mul₄,₅) ≥ 10`) -/

private def mul45Minors2 : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 1), (0, 1)), ((0, 1), (2, 3)), ((0, 2), (0, 2)), ((1, 2), (3, 4)),
   ((0, 1), (3, 4)), ((2, 3), (3, 4)), ((0, 3), (0, 4))]

private def mul45Minors3 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  [((0, 1, 2), (0, 1, 2)), ((1, 2, 3), (2, 3, 4)), ((0, 1, 3), (0, 2, 3)), ((0, 1, 3), (1, 3, 4)),
   ((0, 1, 2), (0, 1, 4)), ((0, 1, 3), (0, 1, 4)), ((0, 2, 3), (0, 3, 4)), ((0, 1, 2), (0, 3, 4))]

private def mul45TypeFWit : Array (Array (List ℕ)) := #[
  #[
    [], [520,1544], [2200,2265], [520,1544], [1032,1544], [1032,2056], [1032,1544], [1032,2056],
    [1032,2056], [1032,1544], [1032,2056], [1032,1544], [520,1096,1544], [520,1032,2120], [520,1096,1544], [520,1032,2120],
    [2192,2264], [520,1544], [2192,2256,2264], [520,1544], [1032,1544], [1032,2056], [1032,1544], [1032,2056],
    [1032,2056], [1032,1544], [1032,2056], [1032,1544], [520,1096,1544], [520,1032,2120], [520,1096,1544], [520,1032,2120],
    [1032,2056], [520,1096,1544], [1032,2056], [520,1096,1544], [520,1544], [2120], [520,1544], [2120],
    [2184], [520,1096,1544], [2184], [520,1096,1544], [520,1096,1544], [1032,2056], [520,1096,1544], [1032,2056],
    [1032,2056], [520,1096,1544], [1032,2056], [520,1096,1544], [520,1544], [2120], [520,1544], [2120],
    [2184], [520,1096,1544], [2184], [520,1096,1544], [520,1096,1544], [1032,2056], [520,1096,1544], [1032,2056]
  ],
  #[
    [], [1032,2056], [2264,2266], [1032,2056], [1544,2056], [520,1032,1544,2056,2120], [1544,2056], [520,1032,1544,2056,2120],
    [1544,2120], [1544,2056], [1544,2120], [1544,2056], [1032,2056], [520,1032,2120,2184], [1032,2056], [520,1032,2120,2184],
    [2256,2265], [1032,2056], [2264,2265], [1032,2056], [1544,2056], [520,1032,1544,2056,2120], [1544,2056], [520,1032,1544,2056,2120],
    [1544,2120], [1544,2056], [1544,2120], [1544,2056], [1032,2056], [520,1032,2120,2184], [1032,2056], [520,1032,2120,2184],
    [1544,2120], [520,1032,1096,1544,2056], [1544,2120], [520,1032,1096,1544,2056], [1032,2056], [2184], [1032,2056], [2184],
    [2248], [1032,2056], [2248], [1032,2056], [520,1032,1096,1544,2056], [520,1032,1544,2056,2120], [520,1032,1096,1544,2056], [520,1032,1544,2056,2120],
    [1544,2120], [520,1032,1096,1544,2056], [1544,2120], [520,1032,1096,1544,2056], [1032,2056], [2184], [1032,2056], [2184],
    [2248], [1032,2056], [2248], [1032,2056], [520,1032,1096,1544,2056], [520,1032,1544,2056,2120], [520,1032,1096,1544,2056], [520,1032,1544,2056,2120]
  ]
]

private def mul45QuadsL : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 0, 1), (0, 3, 2, 4), (0, 3, 0, 4), (0, 3, 1, 4), (0, 1, 0, 2), (0, 2, 1, 4),
   (0, 3, 3, 4), (0, 2, 0, 4), (0, 1, 0, 3), (0, 1, 1, 3), (0, 2, 3, 4)]

private def mul45Deg3A (pm : Fin 8) : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  match pm.val with
  | 0 => [(2, [(0, 1, 0), (0, 1, 1)]), (4, [(0, 2, 0), (0, 2, 1)]), (8, [(0, 3, 0), (0, 3, 1)]),
          (16, [(0, 3, 1), (0, 3, 4)]), (32, [(0, 1, 1), (0, 3, 1), (1, 3, 4)]),
          (64, [(0, 2, 1), (0, 3, 1), (2, 3, 4)]), (768, [(0, 1, 1)]), (1280, [(0, 2, 1)]), (2304, [(0, 3, 1)])]
  | 1 => [(8192, [(0, 1, 1), (0, 1, 2)]), (16384, [(0, 2, 1), (0, 2, 2)]), (32768, [(0, 3, 1), (0, 3, 2)])]
  | 2 => [(4096, [(0, 2, 1), (0, 2, 4)]), (8192, [(0, 1, 1), (0, 2, 1), (1, 2, 4)]),
          (16384, [(0, 2, 1), (0, 3, 1), (2, 3, 3)])]
  | 3 => [(4096, [(0, 2, 2), (0, 2, 4)]), (8192, [(0, 1, 1), (0, 1, 2)]),
          (16384, [(0, 2, 1), (0, 2, 2)]), (32768, [(0, 3, 1), (0, 3, 2)])]
  | 4 => [(12288, [(0, 1, 1), (0, 1, 2)]), (20480, [(0, 2, 1), (0, 2, 2)]), (36864, [(0, 3, 1), (0, 3, 2)])]
  | 5 => [(4096, [(0, 1, 1), (0, 1, 2)]), (8192, [(0, 1, 1), (0, 1, 3)]),
          (16384, [(0, 2, 1), (0, 2, 3)]), (32768, [(0, 3, 1), (0, 3, 3)])]
  | 6 => [(4096, [(0, 2, 2), (0, 2, 4)]), (8192, [(0, 1, 1), (0, 1, 2), (0, 2, 2), (0, 2, 4)]),
          (16384, [(0, 2, 1), (0, 2, 4)]), (32768, [(0, 2, 2), (0, 2, 4), (0, 3, 1), (0, 3, 2)])]
  | _ => [(4096, [(0, 1, 1), (0, 1, 2)]), (8192, [(0, 1, 1), (0, 1, 3)]),
          (16384, [(0, 2, 1), (0, 2, 3)]), (32768, [(0, 1, 1), (0, 1, 2), (0, 3, 1), (0, 3, 3)])]

private def mul45Deg3B (pm : Fin 8) : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  match pm.val with
  | 0 => [(2, [(0, 0, 1), (1, 0, 1)]), (4, [(0, 0, 2), (0, 1, 2), (1, 0, 1)]),
          (8, [(0, 0, 3), (0, 1, 3), (1, 0, 1)]), (16, [(0, 0, 4), (0, 1, 4), (1, 0, 1)]),
          (32, [(0, 1, 4), (1, 0, 1), (3, 0, 4)]), (64, [(0, 1, 4), (3, 1, 4)]),
          (128, [(0, 1, 2), (0, 1, 4), (3, 2, 4)]), (256, [(0, 1, 3), (0, 1, 4), (3, 3, 4)]),
          (3072, [(1, 0, 1)]), (5120, [(0, 1, 2), (1, 0, 1)]),
          (9216, [(0, 1, 3), (1, 0, 1)]), (17408, [(0, 1, 4), (1, 0, 1)])]
  | 1 => [(65536, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (131072, [(0, 1, 2), (1, 1, 2)]),
          (262144, [(0, 1, 3), (0, 2, 3), (1, 1, 2)]), (524288, [(0, 1, 4), (0, 2, 4), (1, 1, 2)])]
  | 2 => [(32768, [(0, 1, 4), (1, 0, 1), (2, 0, 4)]), (65536, [(0, 1, 4), (2, 1, 4)]),
          (131072, [(0, 1, 2), (0, 1, 4), (2, 2, 4)]), (262144, [(0, 1, 3), (0, 1, 4), (2, 3, 4)])]
  | 3 => [(32768, [(0, 1, 2), (0, 2, 4), (1, 0, 2), (1, 1, 2), (2, 0, 4)]),
          (65536, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (131072, [(0, 1, 2), (1, 1, 2)]),
          (262144, [(0, 1, 3), (0, 2, 3), (1, 1, 2)]), (524288, [(0, 1, 4), (0, 2, 4), (1, 1, 2)])]
  | 4 => [(98304, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (163840, [(1, 0, 1), (1, 0, 2), (1, 1, 2)]),
          (294912, [(0, 1, 3), (0, 2, 3), (1, 0, 1), (1, 0, 2)]),
          (557056, [(0, 1, 2), (0, 1, 4), (0, 2, 4), (1, 0, 1), (1, 0, 2), (1, 1, 2)])]
  | 5 => [(32768, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (65536, [(0, 1, 3), (1, 0, 1), (1, 0, 3)]),
          (131072, [(0, 1, 2), (0, 2, 3), (1, 0, 1), (1, 0, 3)]),
          (262144, [(0, 1, 2), (1, 0, 1), (1, 0, 3), (1, 2, 3)]),
          (524288, [(0, 1, 4), (0, 3, 4), (1, 0, 1), (1, 0, 3)])]
  | 6 => [(32768, [(0, 2, 4), (1, 0, 1), (1, 1, 2), (2, 0, 4)]),
          (65536, [(0, 1, 2), (0, 2, 4), (1, 0, 2), (1, 1, 2), (2, 0, 4)]),
          (131072, [(0, 2, 4), (1, 0, 2), (2, 0, 4)]),
          (262144, [(0, 1, 3), (0, 2, 3), (0, 2, 4), (1, 0, 2), (1, 1, 2), (2, 0, 4)]),
          (524288, [(0, 1, 2), (0, 1, 4), (1, 0, 2), (2, 0, 4)])]
  | _ => [(32768, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (65536, [(0, 1, 3), (1, 0, 1), (1, 0, 3)]),
          (131072, [(0, 1, 2), (0, 2, 3), (1, 0, 1), (1, 0, 3)]),
          (262144, [(0, 1, 2), (1, 0, 1), (1, 0, 3), (1, 2, 3)]),
          (524288, [(0, 1, 4), (0, 3, 4), (1, 0, 1), (1, 0, 3)])]

private theorem mul45_qStar_eq :
    ∀ a : Fin 8, maskOfNat 8 (qStarNat 4 5 a.val) = qStarMask 4 5 (maskOfNat 3 a.val) := by
  intro a; funext r; revert a r; decide +kernel

private theorem mul45_q6_eq :
    ∀ ab : Fin 64, maskOfNat 8 (q6Nat 4 5 ab.val) =
      q6Mask 4 5 (maskOfNat 3 (ab.val % 8)) (maskOfNat 3 (ab.val / 8)) := by
  intro ab; funext r; revert ab r; decide +kernel

private theorem mul45_deg3Q_eq :
    ∀ (pm : Fin 8) (t : Fin 4),
      maskOfNat 8 (deg3QNat 4 5 pm.val t.val) =
      match t.val with
      | 0 => placeMaskC 4 5 0
      | 1 => placeMaskC 4 5 1
      | 2 => placeMaskC 4 5 2
      | _ => qCpMask 4 5 (maskOfNat 3 pm.val) := by
  intro pm t; funext r; revert pm t r; decide +kernel

private theorem mul45_minors2_check :
    ∀ k : Fin 256, (∀ a : Fin 8, k.val ≠ qStarNat 4 5 a.val) →
      mul45Minors2.any (fun p => det2Bool k.val p.1.1 p.1.2 p.2.1 p.2.2) = true := by
  decide +kernel

private theorem mul45_minors3_check :
    ∀ k : Fin 256,
      mul45Minors3.all (fun p => !det3Bool k.val p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) = true →
      k.val ∈ ([0, 1, 2, 3, 64, 85, 109, 127, 128, 129, 170, 182, 192, 219, 254, 255] : List ℕ) := by
  decide +kernel

private theorem mul45_typeF_check :
    ∀ ab : Fin 64, 0 < ab.val →
      checkTypeFEntry 4 5 (q6Nat 4 5 ab.val) 20 ((mul45TypeFWit[0]!)[ab.val]!) = true ∧
      checkTypeFEntry 4 5 (q6Nat 4 5 ab.val) 40 ((mul45TypeFWit[1]!)[ab.val]!) = true := by
  decide +kernel

private def mul45QStarSig (k : Fin 7) : ℕ :=
  match k.val with | 0 => 256 | 1 => 1356 | 2 => 912 | 3 => 1100 | 4 => 656 | 5 => 1756 | _ => 2012

private theorem mul45_qStarSig_eq :
    ∀ k : Fin 7, sig4Nat mul45QuadsL (qStarNat 4 5 (qStarPlane1 k)) (qStarNat 4 5 (qStarPlane2 k)) =
      mul45QStarSig k := by
  decide +kernel

private def sig4Fast45Bits (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : ℕ :=
  let d (x1 y1 x2 y2 x3 y3 x4 y4 : Bool) : ℕ :=
    if xor (xor (x1 && y1) (x2 && y2)) (xor (x3 && y3) (x4 && y4)) then 1 else 0
  let s1 := 0 * 2 + d a0 b2 a1 b1 a1 b1 a2 b0
  let s2 := s1 * 2 + d a2 b7 a4 b5 a5 b4 a7 b2
  let s3 := s2 * 2 + d a0 b7 a4 b3 a3 b4 a7 b0
  let s4 := s3 * 2 + d a1 b7 a4 b4 a4 b4 a7 b1
  let s5 := s4 * 2 + d a0 b3 a2 b1 a1 b2 a3 b0
  let s6 := s5 * 2 + d a1 b6 a4 b3 a3 b4 a6 b1
  let s7 := s6 * 2 + d a3 b7 a4 b6 a6 b4 a7 b3
  let s8 := s7 * 2 + d a0 b6 a4 b2 a2 b4 a6 b0
  let s9 := s8 * 2 + d a0 b4 a3 b1 a1 b3 a4 b0
  let s10 := s9 * 2 + d a1 b4 a3 b2 a2 b3 a4 b1
  s10 * 2 + d a3 b6 a4 b5 a5 b4 a6 b3

private theorem sig4Fast45Bits_eq (q1 q2 : ℕ) :
    sig4Fast45Bits (q1.testBit 0) (q1.testBit 1) (q1.testBit 2) (q1.testBit 3)
      (q1.testBit 4) (q1.testBit 5) (q1.testBit 6) (q1.testBit 7)
      (q2.testBit 0) (q2.testBit 1) (q2.testBit 2) (q2.testBit 3)
      (q2.testBit 4) (q2.testBit 5) (q2.testBit 6) (q2.testBit 7) =
    sig4Nat mul45QuadsL q1 q2 := rfl

private theorem mul45_typeL_canon_fast :
    ∀ b1 : Fin 64, 0 < b1.val →
      let q1 := q6Nat 4 5 b1.val
      let a0 := q1.testBit 0; let a1 := q1.testBit 1; let a2 := q1.testBit 2; let a3 := q1.testBit 3
      let a4 := q1.testBit 4; let a5 := q1.testBit 5; let a6 := q1.testBit 6; let a7 := q1.testBit 7
      ∀ b2 : Fin 64, b1.val < b2.val → b2.val < b1.val ^^^ b2.val →
        let q2 := q6Nat 4 5 b2.val
        let s := sig4Fast45Bits a0 a1 a2 a3 a4 a5 a6 a7
          (q2.testBit 0) (q2.testBit 1) (q2.testBit 2) (q2.testBit 3)
          (q2.testBit 4) (q2.testBit 5) (q2.testBit 6) (q2.testBit 7)
        (s = 0 → ∃ p : Fin 3,
          (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
          (8 * (1 <<< p.val) = b1.val ∨ 8 * (1 <<< p.val) = b2.val ∨ 8 * (1 <<< p.val) = b1.val ^^^ b2.val)) ∧
        (∀ k : Fin 7, s = mul45QStarSig k →
          ((qStarPlane1 k = b1.val ∨ qStarPlane1 k = b2.val ∨ qStarPlane1 k = b1.val ^^^ b2.val) ∧
           (qStarPlane2 k = b1.val ∨ qStarPlane2 k = b2.val ∨ qStarPlane2 k = b1.val ^^^ b2.val)) ∨
          ∃ p : Fin 3, ∃ x : Fin 8,
            x.val ≠ 1 <<< p.val ∧
            (1 <<< p.val = qStarPlane1 k ∨ 1 <<< p.val = qStarPlane2 k ∨ 1 <<< p.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
            (x.val = qStarPlane1 k ∨ x.val = qStarPlane2 k ∨ x.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
            (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
            ((x.val + 8 * (1 <<< p.val)) = b1.val ∨ (x.val + 8 * (1 <<< p.val)) = b2.val ∨
             (x.val + 8 * (1 <<< p.val)) = b1.val ^^^ b2.val)) := by
  decide +kernel

private theorem mul45_typeL_canon_check :
    ∀ b1 b2 : Fin 64, 0 < b1.val → b1.val < b2.val → b2.val < b1.val ^^^ b2.val →
      let s := sig4Nat mul45QuadsL (q6Nat 4 5 b1.val) (q6Nat 4 5 b2.val)
      (s = 0 → ∃ p : Fin 3,
        (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
        (8 * (1 <<< p.val) = b1.val ∨ 8 * (1 <<< p.val) = b2.val ∨ 8 * (1 <<< p.val) = b1.val ^^^ b2.val)) ∧
      (∀ k : Fin 7, s = mul45QStarSig k →
        ((qStarPlane1 k = b1.val ∨ qStarPlane1 k = b2.val ∨ qStarPlane1 k = b1.val ^^^ b2.val) ∧
         (qStarPlane2 k = b1.val ∨ qStarPlane2 k = b2.val ∨ qStarPlane2 k = b1.val ^^^ b2.val)) ∨
        ∃ p : Fin 3, ∃ x : Fin 8,
          x.val ≠ 1 <<< p.val ∧
          (1 <<< p.val = qStarPlane1 k ∨ 1 <<< p.val = qStarPlane2 k ∨ 1 <<< p.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
          (x.val = qStarPlane1 k ∨ x.val = qStarPlane2 k ∨ x.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
          (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
          ((x.val + 8 * (1 <<< p.val)) = b1.val ∨ (x.val + 8 * (1 <<< p.val)) = b2.val ∨
           (x.val + 8 * (1 <<< p.val)) = b1.val ^^^ b2.val)) := fun b1 b2 hb1 h12 h23 =>
  mul45_typeL_canon_fast b1 hb1 b2 h12 h23

private theorem mul45_typeL_zero_check :
    ∀ b1 b2 : Fin 64, b1.val < b2.val →
      sig4Nat mul45QuadsL (q6Nat 4 5 b1.val) (q6Nat 4 5 b2.val) = 0 →
      b1.val = 0 ∨ ∃ p : Fin 3,
        (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
        (8 * (1 <<< p.val) = b1.val ∨ 8 * (1 <<< p.val) = b2.val ∨ 8 * (1 <<< p.val) = b1.val ^^^ b2.val) := by
  intro b1 b2 hlt hsig
  by_cases h0 : b1.val = 0
  · exact Or.inl h0
  · obtain ⟨c1, c2, hc1, hc12, hc23, hcsig, hcmem⟩ := canonPlane2_exists b1 b2 (by omega) hlt
    obtain ⟨p, hp1, hp2⟩ := (mul45_typeL_canon_check c1 c2 hc1 hc12 hc23).1 (by rw [hcsig]; exact hsig)
    exact Or.inr ⟨p, (hcmem _).mp hp1, (hcmem _).mp hp2⟩

private theorem mul45_typeL_plane_check :
    ∀ a1 a2 : Fin 8, 0 < a1.val → 0 < a2.val → a1.val ≠ a2.val →
      ∃ k : Fin 7,
        sig4Nat mul45QuadsL (qStarNat 4 5 a1.val) (qStarNat 4 5 a2.val) =
          sig4Nat mul45QuadsL (qStarNat 4 5 (qStarPlane1 k)) (qStarNat 4 5 (qStarPlane2 k)) ∧
        sig4Nat mul45QuadsL (qStarNat 4 5 (qStarPlane1 k)) (qStarNat 4 5 (qStarPlane2 k)) ≠ 0 ∧
        (qStarPlane1 k = a1.val ∨ qStarPlane1 k = a2.val ∨ qStarPlane1 k = a1.val ^^^ a2.val) ∧
        (qStarPlane2 k = a1.val ∨ qStarPlane2 k = a2.val ∨ qStarPlane2 k = a1.val ^^^ a2.val) := by
  decide +kernel

private theorem mul45_typeL_nz_check :
    ∀ b1 b2 : Fin 64, 0 < b1.val → b1.val < b2.val →
      let s := sig4Nat mul45QuadsL (q6Nat 4 5 b1.val) (q6Nat 4 5 b2.val)
      ∀ k : Fin 7, s = sig4Nat mul45QuadsL (qStarNat 4 5 (qStarPlane1 k)) (qStarNat 4 5 (qStarPlane2 k)) →
        ((qStarPlane1 k = b1.val ∨ qStarPlane1 k = b2.val ∨ qStarPlane1 k = b1.val ^^^ b2.val) ∧
         (qStarPlane2 k = b1.val ∨ qStarPlane2 k = b2.val ∨ qStarPlane2 k = b1.val ^^^ b2.val)) ∨
        ∃ p : Fin 3, ∃ x : Fin 8,
          x.val ≠ 1 <<< p.val ∧
          (1 <<< p.val = qStarPlane1 k ∨ 1 <<< p.val = qStarPlane2 k ∨ 1 <<< p.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
          (x.val = qStarPlane1 k ∨ x.val = qStarPlane2 k ∨ x.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
          (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
          ((x.val + 8 * (1 <<< p.val)) = b1.val ∨ (x.val + 8 * (1 <<< p.val)) = b2.val ∨
           (x.val + 8 * (1 <<< p.val)) = b1.val ^^^ b2.val) := by
  intro b1 b2 hb1 hlt s k hk
  rw [mul45_qStarSig_eq k] at hk
  obtain ⟨c1, c2, hc1, hc12, hc23, hcsig, hcmem⟩ := canonPlane2_exists b1 b2 hb1 hlt
  rcases (mul45_typeL_canon_check c1 c2 hc1 hc12 hc23).2 k (by rw [hcsig]; exact hk) with
    ⟨h1, h2⟩ | ⟨p, x, hne, hpP, hxP, hpB, hxpB⟩
  · exact Or.inl ⟨(hcmem _).mp h1, (hcmem _).mp h2⟩
  · exact Or.inr ⟨p, x, hne, hpP, hxP, (hcmem _).mp hpB, (hcmem _).mp hxpB⟩

private theorem mul45_crt_ker_check :
    ∀ v : Fin 512, 0 < v.val →
      (([7, 9, 112, 144, 288] : List ℕ).any (fun w => parityBits 9 (v.val &&& w)) = true) ∨
      (([4, 8, 64, 128, 256] : List ℕ).any (fun w => parityBits 9 (v.val &&& w)) = true ∧
       ([5, 10, 80, 160, 272] : List ℕ).any (fun w => parityBits 9 (v.val &&& w)) = true) := by
  decide +kernel

private theorem mul45_cert : MulAsymOneSlackCert 4 5 where
  hna := by decide
  hnb := by decide
  hNotQ6 := by
    refine ⟨⟨2, by decide⟩, fun α β h => ?_⟩
    have h2 := congrFun h ⟨2, by decide⟩
    have h4 := congrFun h ⟨4, by decide⟩
    have heq2 : q6Mask 4 5 α β ⟨2, by decide⟩ = α 2 := by
      simp [q6Mask, Fin.sum_univ_three, placeMaskC, placeMaskCp]
    have heq4 : q6Mask 4 5 α β ⟨4, by decide⟩ = α 2 := by
      simp [q6Mask, Fin.sum_univ_three, placeMaskC, placeMaskCp]
    rw [heq2] at h2; rw [heq4] at h4
    have h01 : (1 : ZMod 2) = 0 := by
      calc (1 : ZMod 2) = Pi.single (M := fun _ => ZMod 2) (⟨2, by decide⟩ : Fin 8) 1 ⟨2, by decide⟩ := by simp
        _ = α 2 := h2.symm
        _ = Pi.single (M := fun _ => ZMod 2) (⟨2, by decide⟩ : Fin 8) 1 ⟨4, by decide⟩ := h4
        _ = 0 := by simp
    exact absurd h01 (by decide)
  hMinors2 := by
    intro m hm
    let k : Fin 256 := ⟨natOfMask m, natOfMask_lt m⟩
    have hk : ∀ a : Fin 8, k.val ≠ qStarNat 4 5 a.val := by
      intro a heq; apply hm (maskOfNat 3 a.val)
      rw [← mul45_qStar_eq a, ← heq, maskOfNat_natOfMask]
    have hany := mul45_minors2_check k hk
    rw [List.any_eq_true] at hany
    rcases hany with ⟨p, hp_mem, hp_det⟩
    have hp_val : p.1.1 < 4 ∧ p.1.2 < 4 ∧ p.2.1 < 5 ∧ p.2.2 < 5 := by
      have hall : mul45Minors2.all (fun p => decide (p.1.1 < 4 ∧ p.1.2 < 4 ∧ p.2.1 < 5 ∧ p.2.2 < 5)) = true := by
        decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall p hp_mem)
    exact ⟨![⟨p.1.1, hp_val.1⟩, ⟨p.1.2, hp_val.2.1⟩], ![⟨p.2.1, hp_val.2.2.1⟩, ⟨p.2.2, hp_val.2.2.2⟩],
      det2Bool_to_hankel_det m ⟨p.1.1, hp_val.1⟩ ⟨p.1.2, hp_val.2.1⟩ ⟨p.2.1, hp_val.2.2.1⟩ ⟨p.2.2, hp_val.2.2.2⟩ hp_det⟩
  hCase1 := by
    intro g hg_p2 hg_notA hgrk2
    have halt_ne : altMat g ≠ 0 := fun h0 =>
      hg_notA (Submodule.mem_sup_left (mem_affineSubspace_of_altMat_eq_zero hg_p2 h0))
    have hex_col : ∃ j₀ : Fin 9, (fun i : Fin 9 => altMat g i j₀) ≠ 0 := by
      by_contra hall; push Not at hall
      apply halt_ne; ext i j; exact congrFun (hall j) i
    obtain ⟨j₀, hv_ne⟩ := hex_col
    let v : Fin 9 → ZMod 2 := fun i => altMat g i j₀
    have hv_mem : v ∈ colSpace (altMat g) := Submodule.subset_span ⟨j₀, rfl⟩
    let vn : Fin 512 := ⟨natOfMask v, natOfMask_lt v⟩
    have hvn_pos : 0 < vn.val := by
      have : vn.val ≠ 0 := fun h0 => hv_ne ((natOfMask_eq_zero_iff v).mp h0)
      omega
    have hR4_of_rk4 : ∀ m : Fin (4 + 5 - 1) → ZMod 2, HasAltRankLe 4 (altMat (mulQuadMask 4 5 m)) →
        natOfMask m ∈ ([0, 1, 2, 3, 64, 85, 109, 127, 128, 129, 170, 182, 192, 219, 254, 255] : List ℕ) := by
      intro m hrk4
      apply mul45_minors3_check ⟨natOfMask m, natOfMask_lt m⟩
      rw [List.all_eq_true]
      intro p hp
      have hp_val : p.1.1 < 4 ∧ p.1.2.1 < 4 ∧ p.1.2.2 < 4 ∧ p.2.1 < 5 ∧ p.2.2.1 < 5 ∧ p.2.2.2 < 5 := by
        have hall : mul45Minors3.all (fun p => decide (p.1.1 < 4 ∧ p.1.2.1 < 4 ∧ p.1.2.2 < 4 ∧
            p.2.1 < 5 ∧ p.2.2.1 < 5 ∧ p.2.2.2 < 5)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hall p hp)
      cases hdet : det3Bool (natOfMask m) p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2
      · rfl
      · exact absurd hrk4 (det3Bool_to_not_hasAltRankLe4 (na := 4) (nb := 5) m ⟨p.1.1, hp_val.1⟩ ⟨p.1.2.1, hp_val.2.1⟩
          ⟨p.1.2.2, hp_val.2.2.1⟩ ⟨p.2.1, hp_val.2.2.2.1⟩ ⟨p.2.2.1, hp_val.2.2.2.2.1⟩
          ⟨p.2.2.2, hp_val.2.2.2.2.2⟩ hdet)
    have hKerKill : ∀ (m : Fin (4 + 5 - 1) → ZMod 2) (w : ℕ),
        HasAltRankLe 2 (altMat (mulQuadMask 4 5 m + g)) →
        (∀ a : Fin 8, natOfMask m ≠ qStarNat 4 5 a.val) →
        altMulVecZeroBool 4 5 (natOfMask m) w = true →
        parityBits 9 (vn.val &&& w) = false := by
      intro m w hadd_rk2 hnotQ hker
      have hge4 : 4 ≤ Module.finrank (ZMod 2) (colSpace (altMat (mulQuadMask 4 5 m))) := by
        have hany := mul45_minors2_check ⟨natOfMask m, natOfMask_lt m⟩ hnotQ
        rw [List.any_eq_true] at hany
        rcases hany with ⟨p, hp_mem, hp_det⟩
        have hp_val : p.1.1 < 4 ∧ p.1.2 < 4 ∧ p.2.1 < 5 ∧ p.2.2 < 5 := by
          have hall : mul45Minors2.all (fun p => decide (p.1.1 < 4 ∧ p.1.2 < 4 ∧ p.2.1 < 5 ∧ p.2.2 < 5)) = true := by
            decide +kernel
          exact of_decide_eq_true (List.all_eq_true.mp hall p hp_mem)
        exact finrank_colSpace_altMat_ge_of_hankel_det_ne_zero m
          ![⟨p.1.1, hp_val.1⟩, ⟨p.1.2, hp_val.2.1⟩] ![⟨p.2.1, hp_val.2.2.1⟩, ⟨p.2.2, hp_val.2.2.2⟩]
          (det2Bool_to_hankel_det m ⟨p.1.1, hp_val.1⟩ ⟨p.1.2, hp_val.2.1⟩ ⟨p.2.1, hp_val.2.2.1⟩ ⟨p.2.2, hp_val.2.2.2⟩ hp_det)
      have heq_mat : altMat (mulQuadMask 4 5 m) = altMat (mulQuadMask 4 5 m + g) + altMat g := by
        rw [altMat_add, add_assoc]
        ext i j; simp [Matrix.add_apply, z2_add_self_m5]
      have hv_in_m : v ∈ colSpace (altMat (mulQuadMask 4 5 m)) :=
        colSpace_le_of_add_eq_rk4 heq_mat hge4 hadd_rk2 hgrk2 hv_mem
      have hmul0 : altMat (mulQuadMask 4 5 m) *ᵥ maskOfNat 9 w = 0 := by
        rw [← maskOfNat_natOfMask m]
        exact altMulVec_eq_zero_of_bool hker
      have hdot0 := dotProduct_eq_zero_of_mem_colSpace_altMat (mulQuadMask 4 5 m) hv_in_m hmul0
      rw [← maskOfNat_natOfMask v, dotProduct_maskOfNat] at hdot0
      cases hb : parityBits 9 (vn.val &&& w)
      · rfl
      · rw [hb] at hdot0; exact absurd hdot0 (by decide)
    -- Choose `Λ = maskOfNat 8 20` or `Λ = maskOfNat 8 18` via our 2-mask CRT lemma!
    rcases mul45_crt_ker_check vn hvn_pos with h20 | ⟨h18a, h18b⟩
    · refine ⟨maskOfNat 8 20, by intro h0; have := congrFun h0 ⟨2, by decide⟩; revert this; decide, ?_⟩
      intro m hm
      rw [← maskOfNat_natOfMask m, dotProduct_maskOfNat]
      have hm_rk4 : HasAltRankLe 4 (altMat (mulQuadMask 4 5 m)) := by
        rcases hm with h2 | h2
        · unfold HasAltRankLe at h2 ⊢; omega
        · have heq_mat : altMat (mulQuadMask 4 5 m) = altMat (mulQuadMask 4 5 m + g) + altMat g := by
            rw [altMat_add, add_assoc]; ext i j; simp [Matrix.add_apply, z2_add_self_m5]
          rw [heq_mat]; exact hasAltRankLe_add h2 hgrk2
      have hmem := hR4_of_rk4 m hm_rk4
      by_cases hpar : parityBits 8 (20 &&& natOfMask m) = false
      · rw [hpar]; rfl
      · exfalso
        have h109_219 : natOfMask m = 109 ∨ natOfMask m = 219 := by
          have hchk : ∀ x ∈ ([0, 1, 2, 3, 64, 85, 109, 127, 128, 129, 170, 182, 192, 219, 254, 255] : List ℕ),
              parityBits 8 (20 &&& x) = true → x = 109 ∨ x = 219 := by decide +kernel
          exact hchk (natOfMask m) hmem (by cases hx : parityBits 8 (20 &&& natOfMask m) <;> simp_all)
        rcases hm with h2 | h2
        · have hnotQ : ∀ a : Fin 8, natOfMask m ≠ qStarNat 4 5 a.val := by
            rcases h109_219 with h | h <;> rw [h] <;> decide
          have hany := mul45_minors2_check ⟨natOfMask m, natOfMask_lt m⟩ hnotQ
          rw [List.any_eq_true] at hany; rcases hany with ⟨p, hp_mem, hp_det⟩
          have hp_val : p.1.1 < 4 ∧ p.1.2 < 4 ∧ p.2.1 < 5 ∧ p.2.2 < 5 := by
            have hall : mul45Minors2.all (fun p => decide (p.1.1 < 4 ∧ p.1.2 < 4 ∧ p.2.1 < 5 ∧ p.2.2 < 5)) = true := by decide +kernel
            exact of_decide_eq_true (List.all_eq_true.mp hall p hp_mem)
          have hge4 := finrank_colSpace_altMat_ge_of_hankel_det_ne_zero m
            ![⟨p.1.1, hp_val.1⟩, ⟨p.1.2, hp_val.2.1⟩] ![⟨p.2.1, hp_val.2.2.1⟩, ⟨p.2.2, hp_val.2.2.2⟩]
            (det2Bool_to_hankel_det m ⟨p.1.1, hp_val.1⟩ ⟨p.1.2, hp_val.2.1⟩ ⟨p.2.1, hp_val.2.2.1⟩ ⟨p.2.2, hp_val.2.2.2⟩ hp_det)
          unfold HasAltRankLe at h2; omega
        · rw [List.any_eq_true] at h20
          rcases h20 with ⟨w, hw_mem, hw_par⟩
          have hker_ok : altMulVecZeroBool 4 5 (natOfMask m) w = true := by
            have hchk : ∀ x ∈ ([109, 219] : List ℕ), ∀ w ∈ ([7, 9, 112, 144, 288] : List ℕ),
                altMulVecZeroBool 4 5 x w = true := by decide +kernel
            exact hchk (natOfMask m) (by rcases h109_219 with h | h <;> simp [h]) w hw_mem
          have hnotQ : ∀ a : Fin 8, natOfMask m ≠ qStarNat 4 5 a.val := by
            rcases h109_219 with h | h <;> rw [h] <;> decide
          have hfalse := hKerKill m w h2 hnotQ hker_ok
          rw [hfalse] at hw_par; exact absurd hw_par (by decide)
    · refine ⟨maskOfNat 8 18, by intro h0; have := congrFun h0 ⟨1, by decide⟩; revert this; decide, ?_⟩
      intro m hm
      rw [← maskOfNat_natOfMask m, dotProduct_maskOfNat]
      have hm_rk4 : HasAltRankLe 4 (altMat (mulQuadMask 4 5 m)) := by
        rcases hm with h2 | h2
        · unfold HasAltRankLe at h2 ⊢; omega
        · have heq_mat : altMat (mulQuadMask 4 5 m) = altMat (mulQuadMask 4 5 m + g) + altMat g := by
            rw [altMat_add, add_assoc]; ext i j; simp [Matrix.add_apply, z2_add_self_m5]
          rw [heq_mat]; exact hasAltRankLe_add h2 hgrk2
      have hmem := hR4_of_rk4 m hm_rk4
      by_cases hpar : parityBits 8 (18 &&& natOfMask m) = false
      · rw [hpar]; rfl
      · exfalso
        have hbad : natOfMask m ∈ ([2, 3, 85, 170] : List ℕ) := by
          have hchk : ∀ x ∈ ([0, 1, 2, 3, 64, 85, 109, 127, 128, 129, 170, 182, 192, 219, 254, 255] : List ℕ),
              parityBits 8 (18 &&& x) = true → x ∈ ([2, 3, 85, 170] : List ℕ) := by decide +kernel
          exact hchk (natOfMask m) hmem (by cases hx : parityBits 8 (18 &&& natOfMask m) <;> simp_all)
        have hnotQ : ∀ a : Fin 8, natOfMask m ≠ qStarNat 4 5 a.val := by
          have hchk : ∀ x ∈ ([2, 3, 85, 170] : List ℕ), ∀ a : Fin 8, x ≠ qStarNat 4 5 a.val := by decide +kernel
          exact hchk (natOfMask m) hbad
        rcases hm with h2 | h2
        · have hany := mul45_minors2_check ⟨natOfMask m, natOfMask_lt m⟩ hnotQ
          rw [List.any_eq_true] at hany; rcases hany with ⟨p, hp_mem, hp_det⟩
          have hp_val : p.1.1 < 4 ∧ p.1.2 < 4 ∧ p.2.1 < 5 ∧ p.2.2 < 5 := by
            have hall : mul45Minors2.all (fun p => decide (p.1.1 < 4 ∧ p.1.2 < 4 ∧ p.2.1 < 5 ∧ p.2.2 < 5)) = true := by decide +kernel
            exact of_decide_eq_true (List.all_eq_true.mp hall p hp_mem)
          have hge4 := finrank_colSpace_altMat_ge_of_hankel_det_ne_zero m
            ![⟨p.1.1, hp_val.1⟩, ⟨p.1.2, hp_val.2.1⟩] ![⟨p.2.1, hp_val.2.2.1⟩, ⟨p.2.2, hp_val.2.2.2⟩]
            (det2Bool_to_hankel_det m ⟨p.1.1, hp_val.1⟩ ⟨p.1.2, hp_val.2.1⟩ ⟨p.2.1, hp_val.2.2.1⟩ ⟨p.2.2, hp_val.2.2.2⟩ hp_det)
          unfold HasAltRankLe at h2; omega
        · by_cases h23 : natOfMask m = 2 ∨ natOfMask m = 3
          · rw [List.any_eq_true] at h18a; rcases h18a with ⟨w, hw_mem, hw_par⟩
            have hker_ok : altMulVecZeroBool 4 5 (natOfMask m) w = true := by
              have hchk : ∀ x ∈ ([2, 3] : List ℕ), ∀ w ∈ ([4, 8, 64, 128, 256] : List ℕ),
                  altMulVecZeroBool 4 5 x w = true := by decide +kernel
              exact hchk (natOfMask m) (by rcases h23 with h | h <;> simp [h]) w hw_mem
            have hfalse := hKerKill m w h2 hnotQ hker_ok
            rw [hfalse] at hw_par; exact absurd hw_par (by decide)
          · have h85 : natOfMask m = 85 ∨ natOfMask m = 170 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hbad
              rcases hbad with h | h | h | h
              · exact absurd (Or.inl h) h23
              · exact absurd (Or.inr h) h23
              · exact Or.inl h
              · exact Or.inr h
            rw [List.any_eq_true] at h18b; rcases h18b with ⟨w, hw_mem, hw_par⟩
            have hker_ok : altMulVecZeroBool 4 5 (natOfMask m) w = true := by
              have hchk : ∀ x ∈ ([85, 170] : List ℕ), ∀ w ∈ ([5, 10, 80, 160, 272] : List ℕ),
                  altMulVecZeroBool 4 5 x w = true := by decide +kernel
              exact hchk (natOfMask m) (by rcases h85 with h | h <;> simp [h]) w hw_mem
            have hfalse := hKerKill m w h2 hnotQ hker_ok
            rw [hfalse] at hw_par; exact absurd hw_par (by decide)
  hTypeF_deg4 := by
    intro m α β hm hq
    have hg : natOfMask α < 8 := natOfMask_lt α
    have hd : natOfMask β < 8 := natOfMask_lt β
    let ab : Fin 64 := ⟨natOfMask α + 8 * natOfMask β, by omega⟩
    have hq_nat : natOfMask (q6Mask 4 5 α β) = q6Nat 4 5 ab.val := by
      have h1 := mul45_q6_eq ab
      have hmod : ab.val % 8 = natOfMask α := by simp [ab, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
      have hdiv : ab.val / 8 = natOfMask β := by
        simp [ab, Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hg]
      rw [hmod, hdiv, maskOfNat_natOfMask α, maskOfNat_natOfMask β] at h1
      have hlt : q6Nat 4 5 ab.val < 2 ^ 8 := by
        have hall : ∀ x : Fin 64, q6Nat 4 5 x.val < 2 ^ 8 := by decide +kernel
        exact hall ab
      rw [← h1, natOfMask_eq_of_lt hlt]
    have hab_pos : 0 < ab.val := by
      by_contra h0
      have heq0 : ab.val = 0 := by omega
      apply hq
      apply (natOfMask_eq_zero_iff _).mp
      rw [hq_nat, heq0]; decide
    have hperp : m 2 + m 4 ≠ 0 ∨ m 3 + m 5 ≠ 0 := by
      by_contra hall; push Not at hall
      have hm24 : m 4 = m 2 := (z2_eq_of_add_eq_zero hall.1).symm
      have hm35 : m 5 = m 3 := (z2_eq_of_add_eq_zero hall.2).symm
      have h2z : (2 : ZMod 2) = 0 := rfl
      apply hm ![m 0 + m 2, m 7 + m 3, m 2] ![m 1 + m 3, m 6 + m 2, m 3 + m 2]
      funext r
      fin_cases r <;>
        simp [q6Mask, Fin.sum_univ_three, placeMaskC, placeMaskCp, hm24, hm35] <;>
        (ring_nf; simp [h2z])
    rcases mul45_typeF_check ab hab_pos with ⟨hc20, hc40⟩
    rw [← hq_nat] at hc20 hc40
    rcases hperp with h20 | h40
    · refine deg4_elim_typeF m (q6Mask 4 5 α β) 20 _ hc20 ?_
      have hsum := sum_testBit_two (d := 8) ⟨2, by decide⟩ ⟨4, by decide⟩ m
      change (∑ r : Fin 8, boolToZ2 ((20 : ℕ).testBit r.val) * m r) = m 2 + m 4 at hsum
      rwa [hsum]
    · refine deg4_elim_typeF m (q6Mask 4 5 α β) 40 _ hc40 ?_
      have hsum := sum_testBit_two (d := 8) ⟨3, by decide⟩ ⟨5, by decide⟩ m
      change (∑ r : Fin 8, boolToZ2 ((40 : ℕ).testBit r.val) * m r) = m 3 + m 5 at hsum
      rwa [hsum]
  hTypeL_deg4 :=
    build_hTypeL_deg4 mul45QuadsL (by decide +kernel) mul45_qStar_eq (by decide +kernel)
      mul45_q6_eq (by decide +kernel) mul45_typeL_zero_check mul45_typeL_plane_check mul45_typeL_nz_check
  hTypeL_deg3 :=
    build_hTypeL_deg3 (by decide) (by decide) mul45Deg3A mul45Deg3B mul45_deg3Q_eq
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  hTypeL_rat_no_rk4 := by
    intro m p cA cB hm hrk4 hne hmem
    have hr4 : natOfMask m ∈ ([0, 1, 2, 3, 64, 85, 109, 127, 128, 129, 170, 182, 192, 219, 254, 255] : List ℕ) := by
      apply mul45_minors3_check ⟨natOfMask m, natOfMask_lt m⟩
      rw [List.all_eq_true]; intro q hq
      have hqv : q.1.1 < 4 ∧ q.1.2.1 < 4 ∧ q.1.2.2 < 4 ∧ q.2.1 < 5 ∧ q.2.2.1 < 5 ∧ q.2.2.2 < 5 := by
        have hall : mul45Minors3.all (fun q => decide (q.1.1 < 4 ∧ q.1.2.1 < 4 ∧ q.1.2.2 < 4 ∧
            q.2.1 < 5 ∧ q.2.2.1 < 5 ∧ q.2.2.2 < 5)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hall q hq)
      cases hd : det3Bool (natOfMask m) q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2
      · rfl
      · exact absurd hrk4 (det3Bool_to_not_hasAltRankLe4 (na := 4) (nb := 5) m ⟨q.1.1, hqv.1⟩ ⟨q.1.2.1, hqv.2.1⟩
          ⟨q.1.2.2, hqv.2.2.1⟩ ⟨q.2.1, hqv.2.2.2.1⟩ ⟨q.2.2.1, hqv.2.2.2.2.1⟩
          ⟨q.2.2.2, hqv.2.2.2.2.2⟩ hd)
    have h3 : natOfMask m ∈ ([109, 182, 219] : List ℕ) := by
      have hnotQ6 : ∀ ab : Fin 64, natOfMask m ≠ q6Nat 4 5 ab.val := by
        intro ab heq; apply hm (maskOfNat 3 (ab.val % 8)) (maskOfNat 3 (ab.val / 8))
        rw [← mul45_q6_eq ab, ← heq, maskOfNat_natOfMask]
      have hchk : ∀ x ∈ ([0, 1, 2, 3, 64, 85, 109, 127, 128, 129, 170, 182, 192, 219, 254, 255] : List ℕ),
          (∀ ab : Fin 64, x ≠ q6Nat 4 5 ab.val) → x ∈ ([109, 182, 219] : List ℕ) := by decide +kernel
      exact hchk (natOfMask m) hr4 hnotQ6
    have hhit : ∃ w ∈ ([7, 9, 112, 144, 288] : List ℕ),
        dotProduct (cA • placeVecA 4 5 p + cB • placeVecB 4 5 p) (maskOfNat 9 w) ≠ 0 := by
      have hc : cA ≠ 0 ∨ cB ≠ 0 := by
        by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl⟩; simp at hne
      have hchk : ∀ (p : Fin 3) (cA cB : ZMod 2),
          (cA ≠ 0 ∨ cB ≠ 0) →
          ∃ w ∈ ([7, 9, 112, 144, 288] : List ℕ),
            dotProduct (cA • placeVecA 4 5 p + cB • placeVecB 4 5 p) (maskOfNat 9 w) ≠ 0 := by decide +kernel
      exact hchk p cA cB hc
    obtain ⟨w, hw_mem, hw_dot⟩ := hhit
    have hker_ok : altMulVecZeroBool 4 5 (natOfMask m) w = true := by
      have hchk : ∀ x ∈ ([109, 182, 219] : List ℕ), ∀ w ∈ ([7, 9, 112, 144, 288] : List ℕ),
          altMulVecZeroBool 4 5 x w = true := by decide +kernel
      exact hchk (natOfMask m) h3 w hw_mem
    have hmul0 : altMat (mulQuadMask 4 5 m) *ᵥ maskOfNat 9 w = 0 := by
      rw [← maskOfNat_natOfMask m]
      exact altMulVec_eq_zero_of_bool hker_ok
    exact hw_dot (dotProduct_eq_zero_of_mem_colSpace_altMat (mulQuadMask 4 5 m) hmem hmul0)

/-- **UNCONDITIONAL ASYMMETRIC `Mul₄,₅` MULTIPLICATIVE COMPLEXITY FLOOR (`MC(Mul₄,₅) ≥ 10`):**
Every unrestricted-depth `MCCircuit 9 8` computing `Mul₄,₅ : 𝔽₂⁹ → 𝔽₂⁸` requires at least `10`
`AND` gates (strictly exceeding input bit-width `9`!) — proved unconditionally via 1-slack
multiplicative closure with zero SAT-oracle axioms and zero truth-table enumeration! -/
theorem polyMulF2_45_mc_ge_10 (C : MCCircuit 9 8)
    (hC : ∀ x, C.eval x = polyMulF2Asym 4 5 x) :
    10 ≤ C.mcSize :=
  mulAsym_mc_ge_r1_add_two mul45_cert C hC

/-- Full-`B₂` nonlinear-gate transfer: `10 ≤ C.nonlinearGateCount` for `Mul₄,₅`. -/
theorem polyMulF2_45_b2_nonlinear_ge_10 (C : B2Circuit 9 8)
    (hC : ∀ x, C.eval x = polyMulF2Asym 4 5 x) :
    10 ≤ C.nonlinearGateCount :=
  mulAsym_b2_nonlinear_ge_r1_add_two mul45_cert C hC

/-! #### 1.4B Concrete Witnesses & UNCONDITIONAL Beyond-Morse Floor for `Mul₅` (`MC(Mul₅) ≥ 11 > 10`) -/

private def mul5Minors2 : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 1), (0, 1)), ((0, 1), (2, 3)), ((0, 2), (0, 2)), ((0, 4), (0, 4)),
   ((1, 2), (3, 4)), ((2, 4), (2, 4)), ((3, 4), (3, 4))]

private def mul5Minors3 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  [((0, 1, 2), (0, 1, 2)), ((1, 2, 3), (2, 3, 4)), ((0, 2, 4), (0, 2, 4)), ((0, 3, 4), (0, 3, 4)),
   ((2, 3, 4), (2, 3, 4)), ((0, 1, 2), (1, 2, 3)), ((0, 1, 4), (0, 1, 4)), ((0, 1, 2), (0, 2, 3)),
   ((0, 1, 3), (0, 1, 4))]

private def mul5TypeFWit : Array (Array (List ℕ)) := #[
  #[
    [], [520,1544], [2208,2273], [520,1544], [1032,1544], [1032,2056], [1032,1544], [1032,2056],
    [1032,2056], [1032,1544], [1032,2056], [1032,1544], [520,1096,1544], [520,1032,2120], [520,1096,1544], [520,1032,2120],
    [2200,2272], [520,1544], [2200,2264,2272], [520,1544], [1032,1544], [1032,2056], [1032,1544], [1032,2056],
    [1032,2056], [1032,1544], [1032,2056], [1032,1544], [520,1096,1544], [520,1032,2120], [520,1096,1544], [520,1032,2120],
    [1032,2056], [520,1096,1544], [1032,2056], [520,1096,1544], [520,1544], [2120], [520,1544], [2120],
    [2184], [520,1096,1544], [2184], [520,1096,1544], [520,1096,1544], [1032,2056], [520,1096,1544], [1032,2056],
    [1032,2056], [520,1096,1544], [1032,2056], [520,1096,1544], [520,1544], [2120], [520,1544], [2120],
    [2184], [520,1096,1544], [2184], [520,1096,1544], [520,1096,1544], [1032,2056], [520,1096,1544], [1032,2056]
  ],
  #[
    [], [1032,2056], [2272,2274], [1032,2056], [1544,2056], [520,1032,1544,2056,2120], [1544,2056], [520,1032,1544,2056,2120],
    [1544,2120], [1544,2056], [1544,2120], [1544,2056], [1032,2056], [520,1032,2120,2184], [1032,2056], [520,1032,2120,2184],
    [2264,2273], [1032,2056], [2272,2273], [1032,2056], [1544,2056], [520,1032,1544,2056,2120], [1544,2056], [520,1032,1544,2056,2120],
    [1544,2120], [1544,2056], [1544,2120], [1544,2056], [1032,2056], [520,1032,2120,2184], [1032,2056], [520,1032,2120,2184],
    [1544,2120], [520,1032,1096,1544,2056], [1544,2120], [520,1032,1096,1544,2056], [1032,2056], [2184], [1032,2056], [2184],
    [2248], [1032,2056], [2248], [1032,2056], [520,1032,1096,1544,2056], [520,1032,1544,2056,2120], [520,1032,1096,1544,2056], [520,1032,1544,2056,2120],
    [1544,2120], [520,1032,1096,1544,2056], [1544,2120], [520,1032,1096,1544,2056], [1032,2056], [2184], [1032,2056], [2184],
    [2248], [1032,2056], [2248], [1032,2056], [520,1032,1096,1544,2056], [520,1032,1544,2056,2120], [520,1032,1096,1544,2056], [520,1032,1544,2056,2120]
  ],
  #[
    [], [520,2064], [2208,2275], [520,2064], [520,1032,1544,2064], [520,1032,1544,2056,2128], [520,1032,1544,2064], [520,1032,1544,2056,2128],
    [1032,2128], [520,2064], [1032,2128], [520,2064], [1096,1544,2064], [2192], [1096,1544,2064], [2192],
    [2200,2274], [520,2064], [2200,2264,2272,2273,2274], [520,2064], [520,1032,1544,2064], [520,1032,1544,2056,2128], [520,1032,1544,2064], [520,1032,1544,2056,2128],
    [1032,2128], [520,2064], [1032,2128], [520,2064], [1096,1544,2064], [2192], [1096,1544,2064], [2192],
    [1032,2056,2128], [520,2064], [1032,2056,2128], [520,2064], [1544,2064], [2192], [1544,2064], [2192],
    [2184,2256], [520,2064], [2184,2256], [520,2064], [1096,1544,2064], [520,1032,1544,2128], [1096,1544,2064], [520,1032,1544,2128],
    [1032,2056,2128], [520,2064], [1032,2056,2128], [520,2064], [1544,2064], [2192], [1544,2064], [2192],
    [2184,2256], [520,2064], [2184,2256], [520,2064], [1096,1544,2064], [520,1032,1544,2128], [1096,1544,2064], [520,1032,1544,2128]
  ]
]

private def mul5QuadsL : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 0, 1), (0, 4, 0, 4), (0, 4, 2, 4), (0, 1, 0, 2), (0, 3, 0, 4), (0, 4, 3, 4),
   (0, 4, 1, 4), (0, 3, 1, 4), (0, 1, 1, 3), (0, 1, 0, 3), (0, 3, 3, 4)]

private def mul5Deg3A (pm : Fin 8) : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  match pm.val with
  | 0 => [(2, [(0, 1, 0), (0, 1, 1)]), (4, [(0, 2, 0), (0, 2, 1)]), (8, [(0, 3, 0), (0, 3, 1)]),
          (16, [(0, 4, 0), (0, 4, 1)]), (32, [(0, 4, 1), (0, 4, 4)]),
          (64, [(0, 1, 1), (0, 4, 1), (1, 4, 4)]), (128, [(0, 2, 1), (0, 4, 1), (2, 4, 4)]),
          (256, [(0, 3, 1), (0, 4, 1), (3, 4, 4)]), (3072, [(0, 1, 1)]), (5120, [(0, 2, 1)]),
          (9216, [(0, 3, 1)]), (17408, [(0, 4, 1)])]
  | 1 => [(65536, [(0, 1, 1), (0, 1, 2)]), (131072, [(0, 2, 1), (0, 2, 2)]),
          (262144, [(0, 3, 1), (0, 3, 2)]), (524288, [(0, 4, 1), (0, 4, 2)])]
  | 2 => [(32768, [(0, 3, 1), (0, 3, 4)]), (65536, [(0, 1, 1), (0, 3, 1), (1, 3, 4)]),
          (131072, [(0, 2, 1), (0, 3, 1), (2, 3, 4)]), (262144, [(0, 3, 1), (0, 4, 1), (3, 4, 3)])]
  | 3 => [(32768, [(0, 3, 2), (0, 3, 4)]), (65536, [(0, 1, 1), (0, 1, 2)]),
          (131072, [(0, 2, 1), (0, 2, 2)]), (262144, [(0, 3, 1), (0, 3, 2)]),
          (524288, [(0, 4, 1), (0, 4, 2)])]
  | 4 => [(98304, [(0, 1, 1), (0, 1, 2)]), (163840, [(0, 2, 1), (0, 2, 2)]),
          (294912, [(0, 3, 1), (0, 3, 2)]), (557056, [(0, 4, 1), (0, 4, 2)])]
  | 5 => [(32768, [(0, 1, 1), (0, 1, 2)]), (65536, [(0, 1, 1), (0, 1, 3)]),
          (131072, [(0, 2, 1), (0, 2, 3)]), (262144, [(0, 3, 1), (0, 3, 3)]),
          (524288, [(0, 4, 1), (0, 4, 3)])]
  | 6 => [(32768, [(0, 3, 2), (0, 3, 4)]), (65536, [(0, 1, 1), (0, 1, 2), (0, 3, 2), (0, 3, 4)]),
          (131072, [(0, 2, 1), (0, 2, 2), (0, 3, 2), (0, 3, 4)]),
          (262144, [(0, 3, 1), (0, 3, 4)]), (524288, [(0, 3, 2), (0, 3, 4), (0, 4, 1), (0, 4, 2)])]
  | _ => [(32768, [(0, 1, 1), (0, 1, 2)]), (65536, [(0, 1, 1), (0, 1, 3)]),
          (131072, [(0, 2, 1), (0, 2, 3)]), (262144, [(0, 3, 1), (0, 3, 3)]),
          (524288, [(0, 1, 1), (0, 1, 2), (0, 4, 1), (0, 4, 3)])]

private def mul5Deg3B (pm : Fin 8) : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  match pm.val with
  | 0 => [(2, [(0, 0, 1), (1, 0, 1)]), (4, [(0, 0, 2), (0, 1, 2), (1, 0, 1)]),
          (8, [(0, 0, 3), (0, 1, 3), (1, 0, 1)]), (16, [(0, 0, 4), (0, 1, 4), (1, 0, 1)]),
          (32, [(0, 1, 4), (1, 0, 1), (4, 0, 4)]), (64, [(0, 1, 4), (4, 1, 4)]),
          (128, [(0, 1, 2), (0, 1, 4), (4, 2, 4)]), (256, [(0, 1, 3), (0, 1, 4), (4, 3, 4)]),
          (3072, [(1, 0, 1)]), (5120, [(0, 1, 2), (1, 0, 1)]),
          (9216, [(0, 1, 3), (1, 0, 1)]), (17408, [(0, 1, 4), (1, 0, 1)])]
  | 1 => [(65536, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (131072, [(0, 1, 2), (1, 1, 2)]),
          (262144, [(0, 1, 3), (0, 2, 3), (1, 1, 2)]), (524288, [(0, 1, 4), (0, 2, 4), (1, 1, 2)])]
  | 2 => [(32768, [(0, 1, 4), (1, 0, 1), (3, 0, 4)]), (65536, [(0, 1, 4), (3, 1, 4)]),
          (131072, [(0, 1, 2), (0, 1, 4), (3, 2, 4)]), (262144, [(0, 1, 3), (0, 1, 4), (3, 3, 4)])]
  | 3 => [(32768, [(0, 1, 2), (0, 2, 4), (1, 0, 2), (1, 1, 2), (3, 0, 4)]),
          (65536, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (131072, [(0, 1, 2), (1, 1, 2)]),
          (262144, [(0, 1, 3), (0, 2, 3), (1, 1, 2)]), (524288, [(0, 1, 4), (0, 2, 4), (1, 1, 2)])]
  | 4 => [(98304, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (163840, [(1, 0, 1), (1, 0, 2), (1, 1, 2)]),
          (294912, [(0, 1, 3), (0, 2, 3), (1, 0, 1), (1, 0, 2)]),
          (557056, [(0, 1, 2), (0, 1, 4), (0, 2, 4), (1, 0, 1), (1, 0, 2), (1, 1, 2)])]
  | 5 => [(32768, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (65536, [(0, 1, 3), (1, 0, 1), (1, 0, 3)]),
          (131072, [(0, 1, 2), (0, 2, 3), (1, 0, 1), (1, 0, 3)]),
          (262144, [(0, 1, 2), (1, 0, 1), (1, 0, 3), (1, 2, 3)]),
          (524288, [(0, 1, 4), (0, 3, 4), (1, 0, 1), (1, 0, 3)])]
  | 6 => [(32768, [(0, 1, 2), (0, 1, 4), (1, 0, 2), (3, 0, 4)]),
          (65536, [(0, 1, 4), (1, 0, 1), (3, 0, 4)]),
          (131072, [(0, 1, 2), (0, 1, 4), (1, 0, 1), (1, 1, 2), (3, 0, 4)]),
          (262144, [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (1, 0, 1), (3, 0, 4)]),
          (524288, [(0, 2, 4), (1, 0, 1), (1, 1, 2), (3, 0, 4)])]
  | _ => [(32768, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (65536, [(0, 1, 3), (1, 0, 1), (1, 0, 3)]),
          (131072, [(0, 1, 2), (0, 2, 3), (1, 0, 1), (1, 0, 3)]),
          (262144, [(0, 1, 2), (1, 0, 1), (1, 0, 3), (1, 2, 3)]),
          (524288, [(0, 1, 4), (0, 3, 4), (1, 0, 1), (1, 0, 3)])]

private theorem mul5_qStar_eq :
    ∀ a : Fin 8, maskOfNat 9 (qStarNat 5 5 a.val) = qStarMask 5 5 (maskOfNat 3 a.val) := by
  intro a; funext r; revert a r; decide +kernel

private theorem mul5_q6_eq :
    ∀ ab : Fin 64, maskOfNat 9 (q6Nat 5 5 ab.val) =
      q6Mask 5 5 (maskOfNat 3 (ab.val % 8)) (maskOfNat 3 (ab.val / 8)) := by
  intro ab; funext r; revert ab r; decide +kernel

private theorem mul5_deg3Q_eq :
    ∀ (pm : Fin 8) (t : Fin 4),
      maskOfNat 9 (deg3QNat 5 5 pm.val t.val) =
      match t.val with
      | 0 => placeMaskC 5 5 0
      | 1 => placeMaskC 5 5 1
      | 2 => placeMaskC 5 5 2
      | _ => qCpMask 5 5 (maskOfNat 3 pm.val) := by
  intro pm t; funext r; revert pm t r; decide +kernel

private theorem mul5_minors2_check :
    ∀ k : Fin 512, (∀ a : Fin 8, k.val ≠ qStarNat 5 5 a.val) →
      mul5Minors2.any (fun p => det2Bool k.val p.1.1 p.1.2 p.2.1 p.2.2) = true := by
  decide +kernel

private theorem mul5_minors3_check :
    ∀ k : Fin 512,
      mul5Minors3.all (fun p => !det3Bool k.val p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) = true →
      k.val ∈ ([0, 1, 2, 3, 128, 170, 219, 255, 256, 257, 341, 365, 384, 438, 510, 511] : List ℕ) := by
  decide +kernel

private theorem mul5_typeF_check :
    ∀ ab : Fin 64, 0 < ab.val →
      checkTypeFEntry 5 5 (q6Nat 5 5 ab.val) 20 ((mul5TypeFWit[0]!)[ab.val]!) = true ∧
      checkTypeFEntry 5 5 (q6Nat 5 5 ab.val) 40 ((mul5TypeFWit[1]!)[ab.val]!) = true ∧
      checkTypeFEntry 5 5 (q6Nat 5 5 ab.val) 68 ((mul5TypeFWit[2]!)[ab.val]!) = true := by
  decide +kernel

private def mul5QStarSig (k : Fin 7) : ℕ :=
  match k.val with | 0 => 512 | 1 => 1730 | 2 => 816 | 3 => 1218 | 4 => 304 | 5 => 1522 | _ => 2034

private theorem mul5_qStarSig_eq :
    ∀ k : Fin 7, sig4Nat mul5QuadsL (qStarNat 5 5 (qStarPlane1 k)) (qStarNat 5 5 (qStarPlane2 k)) =
      mul5QStarSig k := by
  decide +kernel

private def sig4Fast55Bits (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : ℕ :=
  let d (x1 y1 x2 y2 x3 y3 x4 y4 : Bool) : ℕ :=
    if xor (xor (x1 && y1) (x2 && y2)) (xor (x3 && y3) (x4 && y4)) then 1 else 0
  let s1 := 0 * 2 + d a0 b2 a1 b1 a1 b1 a2 b0
  let s2 := s1 * 2 + d a0 b8 a4 b4 a4 b4 a8 b0
  let s3 := s2 * 2 + d a2 b8 a4 b6 a6 b4 a8 b2
  let s4 := s3 * 2 + d a0 b3 a2 b1 a1 b2 a3 b0
  let s5 := s4 * 2 + d a0 b7 a4 b3 a3 b4 a7 b0
  let s6 := s5 * 2 + d a3 b8 a4 b7 a7 b4 a8 b3
  let s7 := s6 * 2 + d a1 b8 a4 b5 a5 b4 a8 b1
  let s8 := s7 * 2 + d a1 b7 a4 b4 a4 b4 a7 b1
  let s9 := s8 * 2 + d a1 b4 a3 b2 a2 b3 a4 b1
  let s10 := s9 * 2 + d a0 b4 a3 b1 a1 b3 a4 b0
  s10 * 2 + d a3 b7 a4 b6 a6 b4 a7 b3

private theorem sig4Fast55Bits_eq (q1 q2 : ℕ) :
    sig4Fast55Bits (q1.testBit 0) (q1.testBit 1) (q1.testBit 2) (q1.testBit 3)
      (q1.testBit 4) (q1.testBit 5) (q1.testBit 6) (q1.testBit 7) (q1.testBit 8)
      (q2.testBit 0) (q2.testBit 1) (q2.testBit 2) (q2.testBit 3)
      (q2.testBit 4) (q2.testBit 5) (q2.testBit 6) (q2.testBit 7) (q2.testBit 8) =
    sig4Nat mul5QuadsL q1 q2 := rfl

private theorem mul5_typeL_canon_fast :
    ∀ b1 : Fin 64, 0 < b1.val →
      let q1 := q6Nat 5 5 b1.val
      let a0 := q1.testBit 0; let a1 := q1.testBit 1; let a2 := q1.testBit 2; let a3 := q1.testBit 3
      let a4 := q1.testBit 4; let a5 := q1.testBit 5; let a6 := q1.testBit 6; let a7 := q1.testBit 7
      let a8 := q1.testBit 8
      ∀ b2 : Fin 64, b1.val < b2.val → b2.val < b1.val ^^^ b2.val →
        let q2 := q6Nat 5 5 b2.val
        let s := sig4Fast55Bits a0 a1 a2 a3 a4 a5 a6 a7 a8
          (q2.testBit 0) (q2.testBit 1) (q2.testBit 2) (q2.testBit 3)
          (q2.testBit 4) (q2.testBit 5) (q2.testBit 6) (q2.testBit 7) (q2.testBit 8)
        (s = 0 → ∃ p : Fin 3,
          (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
          (8 * (1 <<< p.val) = b1.val ∨ 8 * (1 <<< p.val) = b2.val ∨ 8 * (1 <<< p.val) = b1.val ^^^ b2.val)) ∧
        (∀ k : Fin 7, s = mul5QStarSig k →
          ((qStarPlane1 k = b1.val ∨ qStarPlane1 k = b2.val ∨ qStarPlane1 k = b1.val ^^^ b2.val) ∧
           (qStarPlane2 k = b1.val ∨ qStarPlane2 k = b2.val ∨ qStarPlane2 k = b1.val ^^^ b2.val)) ∨
          ∃ p : Fin 3, ∃ x : Fin 8,
            x.val ≠ 1 <<< p.val ∧
            (1 <<< p.val = qStarPlane1 k ∨ 1 <<< p.val = qStarPlane2 k ∨ 1 <<< p.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
            (x.val = qStarPlane1 k ∨ x.val = qStarPlane2 k ∨ x.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
            (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
            ((x.val + 8 * (1 <<< p.val)) = b1.val ∨ (x.val + 8 * (1 <<< p.val)) = b2.val ∨
             (x.val + 8 * (1 <<< p.val)) = b1.val ^^^ b2.val)) := by
  decide +kernel

private theorem mul5_typeL_canon_check :
    ∀ b1 b2 : Fin 64, 0 < b1.val → b1.val < b2.val → b2.val < b1.val ^^^ b2.val →
      let s := sig4Nat mul5QuadsL (q6Nat 5 5 b1.val) (q6Nat 5 5 b2.val)
      (s = 0 → ∃ p : Fin 3,
        (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
        (8 * (1 <<< p.val) = b1.val ∨ 8 * (1 <<< p.val) = b2.val ∨ 8 * (1 <<< p.val) = b1.val ^^^ b2.val)) ∧
      (∀ k : Fin 7, s = mul5QStarSig k →
        ((qStarPlane1 k = b1.val ∨ qStarPlane1 k = b2.val ∨ qStarPlane1 k = b1.val ^^^ b2.val) ∧
         (qStarPlane2 k = b1.val ∨ qStarPlane2 k = b2.val ∨ qStarPlane2 k = b1.val ^^^ b2.val)) ∨
        ∃ p : Fin 3, ∃ x : Fin 8,
          x.val ≠ 1 <<< p.val ∧
          (1 <<< p.val = qStarPlane1 k ∨ 1 <<< p.val = qStarPlane2 k ∨ 1 <<< p.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
          (x.val = qStarPlane1 k ∨ x.val = qStarPlane2 k ∨ x.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
          (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
          ((x.val + 8 * (1 <<< p.val)) = b1.val ∨ (x.val + 8 * (1 <<< p.val)) = b2.val ∨
           (x.val + 8 * (1 <<< p.val)) = b1.val ^^^ b2.val)) := fun b1 b2 hb1 h12 h23 =>
  mul5_typeL_canon_fast b1 hb1 b2 h12 h23

private theorem mul5_typeL_zero_check :
    ∀ b1 b2 : Fin 64, b1.val < b2.val →
      sig4Nat mul5QuadsL (q6Nat 5 5 b1.val) (q6Nat 5 5 b2.val) = 0 →
      b1.val = 0 ∨ ∃ p : Fin 3,
        (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
        (8 * (1 <<< p.val) = b1.val ∨ 8 * (1 <<< p.val) = b2.val ∨ 8 * (1 <<< p.val) = b1.val ^^^ b2.val) := by
  intro b1 b2 hlt hsig
  by_cases h0 : b1.val = 0
  · exact Or.inl h0
  · obtain ⟨c1, c2, hc1, hc12, hc23, hcsig, hcmem⟩ := canonPlane2_exists b1 b2 (by omega) hlt
    obtain ⟨p, hp1, hp2⟩ := (mul5_typeL_canon_check c1 c2 hc1 hc12 hc23).1 (by rw [hcsig]; exact hsig)
    exact Or.inr ⟨p, (hcmem _).mp hp1, (hcmem _).mp hp2⟩

private theorem mul5_typeL_plane_check :
    ∀ a1 a2 : Fin 8, 0 < a1.val → 0 < a2.val → a1.val ≠ a2.val →
      ∃ k : Fin 7,
        sig4Nat mul5QuadsL (qStarNat 5 5 a1.val) (qStarNat 5 5 a2.val) =
          sig4Nat mul5QuadsL (qStarNat 5 5 (qStarPlane1 k)) (qStarNat 5 5 (qStarPlane2 k)) ∧
        sig4Nat mul5QuadsL (qStarNat 5 5 (qStarPlane1 k)) (qStarNat 5 5 (qStarPlane2 k)) ≠ 0 ∧
        (qStarPlane1 k = a1.val ∨ qStarPlane1 k = a2.val ∨ qStarPlane1 k = a1.val ^^^ a2.val) ∧
        (qStarPlane2 k = a1.val ∨ qStarPlane2 k = a2.val ∨ qStarPlane2 k = a1.val ^^^ a2.val) := by
  decide +kernel

private theorem mul5_typeL_nz_check :
    ∀ b1 b2 : Fin 64, 0 < b1.val → b1.val < b2.val →
      let s := sig4Nat mul5QuadsL (q6Nat 5 5 b1.val) (q6Nat 5 5 b2.val)
      ∀ k : Fin 7, s = sig4Nat mul5QuadsL (qStarNat 5 5 (qStarPlane1 k)) (qStarNat 5 5 (qStarPlane2 k)) →
        ((qStarPlane1 k = b1.val ∨ qStarPlane1 k = b2.val ∨ qStarPlane1 k = b1.val ^^^ b2.val) ∧
         (qStarPlane2 k = b1.val ∨ qStarPlane2 k = b2.val ∨ qStarPlane2 k = b1.val ^^^ b2.val)) ∨
        ∃ p : Fin 3, ∃ x : Fin 8,
          x.val ≠ 1 <<< p.val ∧
          (1 <<< p.val = qStarPlane1 k ∨ 1 <<< p.val = qStarPlane2 k ∨ 1 <<< p.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
          (x.val = qStarPlane1 k ∨ x.val = qStarPlane2 k ∨ x.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
          (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
          ((x.val + 8 * (1 <<< p.val)) = b1.val ∨ (x.val + 8 * (1 <<< p.val)) = b2.val ∨
           (x.val + 8 * (1 <<< p.val)) = b1.val ^^^ b2.val) := by
  intro b1 b2 hb1 hlt s k hk
  rw [mul5_qStarSig_eq k] at hk
  obtain ⟨c1, c2, hc1, hc12, hc23, hcsig, hcmem⟩ := canonPlane2_exists b1 b2 hb1 hlt
  rcases (mul5_typeL_canon_check c1 c2 hc1 hc12 hc23).2 k (by rw [hcsig]; exact hk) with
    ⟨h1, h2⟩ | ⟨p, x, hne, hpP, hxP, hpB, hxpB⟩
  · exact Or.inl ⟨(hcmem _).mp h1, (hcmem _).mp h2⟩
  · exact Or.inr ⟨p, x, hne, hpP, hxP, (hcmem _).mp hpB, (hcmem _).mp hxpB⟩

private theorem mul5_cert : MulAsymOneSlackCert 5 5 where
  hna := by decide
  hnb := by decide
  hNotQ6 := by
    refine ⟨⟨2, by decide⟩, fun α β h => ?_⟩
    have h2 := congrFun h ⟨2, by decide⟩
    have h4 := congrFun h ⟨4, by decide⟩
    have heq2 : q6Mask 5 5 α β ⟨2, by decide⟩ = α 2 := by
      simp [q6Mask, Fin.sum_univ_three, placeMaskC, placeMaskCp]
    have heq4 : q6Mask 5 5 α β ⟨4, by decide⟩ = α 2 := by
      simp [q6Mask, Fin.sum_univ_three, placeMaskC, placeMaskCp]
    rw [heq2] at h2; rw [heq4] at h4
    have h01 : (1 : ZMod 2) = 0 := by
      calc (1 : ZMod 2) = Pi.single (M := fun _ => ZMod 2) (⟨2, by decide⟩ : Fin 9) 1 ⟨2, by decide⟩ := by simp
        _ = α 2 := h2.symm
        _ = Pi.single (M := fun _ => ZMod 2) (⟨2, by decide⟩ : Fin 9) 1 ⟨4, by decide⟩ := h4
        _ = 0 := by simp
    exact absurd h01 (by decide)
  hMinors2 := by
    intro m hm
    let k : Fin 512 := ⟨natOfMask m, natOfMask_lt m⟩
    have hk : ∀ a : Fin 8, k.val ≠ qStarNat 5 5 a.val := by
      intro a heq; apply hm (maskOfNat 3 a.val)
      rw [← mul5_qStar_eq a, ← heq, maskOfNat_natOfMask]
    have hany := mul5_minors2_check k hk
    rw [List.any_eq_true] at hany
    rcases hany with ⟨p, hp_mem, hp_det⟩
    have hp_val : p.1.1 < 5 ∧ p.1.2 < 5 ∧ p.2.1 < 5 ∧ p.2.2 < 5 := by
      have hall : mul5Minors2.all (fun p => decide (p.1.1 < 5 ∧ p.1.2 < 5 ∧ p.2.1 < 5 ∧ p.2.2 < 5)) = true := by
        decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall p hp_mem)
    exact ⟨![⟨p.1.1, hp_val.1⟩, ⟨p.1.2, hp_val.2.1⟩], ![⟨p.2.1, hp_val.2.2.1⟩, ⟨p.2.2, hp_val.2.2.2⟩],
      det2Bool_to_hankel_det m ⟨p.1.1, hp_val.1⟩ ⟨p.1.2, hp_val.2.1⟩ ⟨p.2.1, hp_val.2.2.1⟩ ⟨p.2.2, hp_val.2.2.2⟩ hp_det⟩
  hCase1 := by
    intro g _ _ hgrk2
    -- Single universal hyperplane annihilator `Λ = 108` (`t²(1+t)²(1+t+t²) = t² + t³ + t⁵ + t⁶`)
    -- kills EVERY Hankel matrix of rank `≤ 2` (`R_{≤ 4}`) on `Mul₅`!
    refine ⟨maskOfNat 9 108, by intro h0; have := congrFun h0 ⟨2, by decide⟩; revert this; decide, ?_⟩
    intro m hm
    have hm_rk4 : HasAltRankLe 4 (altMat (mulQuadMask 5 5 m)) := by
      rcases hm with h2 | h2
      · unfold HasAltRankLe at h2 ⊢; omega
      · have heq_mat : altMat (mulQuadMask 5 5 m) = altMat (mulQuadMask 5 5 m + g) + altMat g := by
          rw [altMat_add, add_assoc]; ext i j; simp [Matrix.add_apply, z2_add_self_m5]
        rw [heq_mat]; exact hasAltRankLe_add h2 hgrk2
    have hmem : natOfMask m ∈ ([0, 1, 2, 3, 128, 170, 219, 255, 256, 257, 341, 365, 384, 438, 510, 511] : List ℕ) := by
      apply mul5_minors3_check ⟨natOfMask m, natOfMask_lt m⟩
      rw [List.all_eq_true]; intro p hp
      have hpv : p.1.1 < 5 ∧ p.1.2.1 < 5 ∧ p.1.2.2 < 5 ∧ p.2.1 < 5 ∧ p.2.2.1 < 5 ∧ p.2.2.2 < 5 := by
        have hall : mul5Minors3.all (fun p => decide (p.1.1 < 5 ∧ p.1.2.1 < 5 ∧ p.1.2.2 < 5 ∧
            p.2.1 < 5 ∧ p.2.2.1 < 5 ∧ p.2.2.2 < 5)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hall p hp)
      cases hd : det3Bool (natOfMask m) p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2
      · rfl
      · exact absurd hm_rk4 (det3Bool_to_not_hasAltRankLe4 (na := 5) (nb := 5) m ⟨p.1.1, hpv.1⟩ ⟨p.1.2.1, hpv.2.1⟩
          ⟨p.1.2.2, hpv.2.2.1⟩ ⟨p.2.1, hpv.2.2.2.1⟩ ⟨p.2.2.1, hpv.2.2.2.2.1⟩
          ⟨p.2.2.2, hpv.2.2.2.2.2⟩ hd)
    have hpar : parityBits 9 (108 &&& natOfMask m) = false := by
      have hchk : ∀ x ∈ ([0, 1, 2, 3, 128, 170, 219, 255, 256, 257, 341, 365, 384, 438, 510, 511] : List ℕ),
          parityBits 9 (108 &&& x) = false := by decide +kernel
      exact hchk (natOfMask m) hmem
    rw [← maskOfNat_natOfMask m, dotProduct_maskOfNat, hpar]; rfl
  hTypeF_deg4 := by
    intro m α β hm hq
    have hg : natOfMask α < 8 := natOfMask_lt α
    have hd : natOfMask β < 8 := natOfMask_lt β
    let ab : Fin 64 := ⟨natOfMask α + 8 * natOfMask β, by omega⟩
    have hq_nat : natOfMask (q6Mask 5 5 α β) = q6Nat 5 5 ab.val := by
      have h1 := mul5_q6_eq ab
      have hmod : ab.val % 8 = natOfMask α := by simp [ab, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
      have hdiv : ab.val / 8 = natOfMask β := by
        simp [ab, Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hg]
      rw [hmod, hdiv, maskOfNat_natOfMask α, maskOfNat_natOfMask β] at h1
      have hlt : q6Nat 5 5 ab.val < 2 ^ 9 := by
        have hall : ∀ x : Fin 64, q6Nat 5 5 x.val < 2 ^ 9 := by decide +kernel
        exact hall ab
      rw [← h1, natOfMask_eq_of_lt hlt]
    have hab_pos : 0 < ab.val := by
      by_contra h0
      have heq0 : ab.val = 0 := by omega
      apply hq
      apply (natOfMask_eq_zero_iff _).mp
      rw [hq_nat, heq0]; decide
    have hperp : m 2 + m 4 ≠ 0 ∨ m 3 + m 5 ≠ 0 ∨ m 2 + m 6 ≠ 0 := by
      by_contra hall; push Not at hall
      have hm24 : m 4 = m 2 := (z2_eq_of_add_eq_zero hall.1).symm
      have hm35 : m 5 = m 3 := (z2_eq_of_add_eq_zero hall.2.1).symm
      have hm26 : m 6 = m 2 := (z2_eq_of_add_eq_zero hall.2.2).symm
      have h2z : (2 : ZMod 2) = 0 := rfl
      apply hm ![m 0 + m 2, m 8 + m 2, m 2] ![m 1 + m 3, m 7 + m 3, m 3 + m 2]
      funext r
      fin_cases r <;>
        simp [q6Mask, Fin.sum_univ_three, placeMaskC, placeMaskCp, hm24, hm35, hm26] <;>
        (ring_nf; simp [h2z])
    rcases mul5_typeF_check ab hab_pos with ⟨hc20, hc40, hc68⟩
    rw [← hq_nat] at hc20 hc40 hc68
    rcases hperp with h20 | h40 | h68
    · refine deg4_elim_typeF m (q6Mask 5 5 α β) 20 _ hc20 ?_
      have hsum := sum_testBit_two (d := 9) ⟨2, by decide⟩ ⟨4, by decide⟩ m
      change (∑ r : Fin 9, boolToZ2 ((20 : ℕ).testBit r.val) * m r) = m 2 + m 4 at hsum
      rwa [hsum]
    · refine deg4_elim_typeF m (q6Mask 5 5 α β) 40 _ hc40 ?_
      have hsum := sum_testBit_two (d := 9) ⟨3, by decide⟩ ⟨5, by decide⟩ m
      change (∑ r : Fin 9, boolToZ2 ((40 : ℕ).testBit r.val) * m r) = m 3 + m 5 at hsum
      rwa [hsum]
    · refine deg4_elim_typeF m (q6Mask 5 5 α β) 68 _ hc68 ?_
      have hsum := sum_testBit_two (d := 9) ⟨2, by decide⟩ ⟨6, by decide⟩ m
      change (∑ r : Fin 9, boolToZ2 ((68 : ℕ).testBit r.val) * m r) = m 2 + m 6 at hsum
      rwa [hsum]
  hTypeL_deg4 :=
    build_hTypeL_deg4 mul5QuadsL (by decide +kernel) mul5_qStar_eq (by decide +kernel)
      mul5_q6_eq (by decide +kernel) mul5_typeL_zero_check mul5_typeL_plane_check mul5_typeL_nz_check
  hTypeL_deg3 :=
    build_hTypeL_deg3 (by decide) (by decide) mul5Deg3A mul5Deg3B mul5_deg3Q_eq
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  hTypeL_rat_no_rk4 := by
    intro m p cA cB hm hrk4 hne hmem
    have hr4 : natOfMask m ∈ ([0, 1, 2, 3, 128, 170, 219, 255, 256, 257, 341, 365, 384, 438, 510, 511] : List ℕ) := by
      apply mul5_minors3_check ⟨natOfMask m, natOfMask_lt m⟩
      rw [List.all_eq_true]; intro q hq
      have hqv : q.1.1 < 5 ∧ q.1.2.1 < 5 ∧ q.1.2.2 < 5 ∧ q.2.1 < 5 ∧ q.2.2.1 < 5 ∧ q.2.2.2 < 5 := by
        have hall : mul5Minors3.all (fun q => decide (q.1.1 < 5 ∧ q.1.2.1 < 5 ∧ q.1.2.2 < 5 ∧
            q.2.1 < 5 ∧ q.2.2.1 < 5 ∧ q.2.2.2 < 5)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hall q hq)
      cases hd : det3Bool (natOfMask m) q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2
      · rfl
      · exact absurd hrk4 (det3Bool_to_not_hasAltRankLe4 (na := 5) (nb := 5) m ⟨q.1.1, hqv.1⟩ ⟨q.1.2.1, hqv.2.1⟩
          ⟨q.1.2.2, hqv.2.2.1⟩ ⟨q.2.1, hqv.2.2.2.1⟩ ⟨q.2.2.1, hqv.2.2.2.2.1⟩
          ⟨q.2.2.2, hqv.2.2.2.2.2⟩ hd)
    have h3 : natOfMask m ∈ ([219, 365, 438] : List ℕ) := by
      have hnotQ6 : ∀ ab : Fin 64, natOfMask m ≠ q6Nat 5 5 ab.val := by
        intro ab heq; apply hm (maskOfNat 3 (ab.val % 8)) (maskOfNat 3 (ab.val / 8))
        rw [← mul5_q6_eq ab, ← heq, maskOfNat_natOfMask]
      have hchk : ∀ x ∈ ([0, 1, 2, 3, 128, 170, 219, 255, 256, 257, 341, 365, 384, 438, 510, 511] : List ℕ),
          (∀ ab : Fin 64, x ≠ q6Nat 5 5 ab.val) → x ∈ ([219, 365, 438] : List ℕ) := by decide +kernel
      exact hchk (natOfMask m) hr4 hnotQ6
    have hhit : ∃ w ∈ ([7, 9, 18, 224, 288, 576] : List ℕ),
        dotProduct (cA • placeVecA 5 5 p + cB • placeVecB 5 5 p) (maskOfNat 10 w) ≠ 0 := by
      have hc : cA ≠ 0 ∨ cB ≠ 0 := by
        by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl⟩; simp at hne
      have hchk : ∀ (p : Fin 3) (cA cB : ZMod 2),
          (cA ≠ 0 ∨ cB ≠ 0) →
          ∃ w ∈ ([7, 9, 18, 224, 288, 576] : List ℕ),
            dotProduct (cA • placeVecA 5 5 p + cB • placeVecB 5 5 p) (maskOfNat 10 w) ≠ 0 := by decide +kernel
      exact hchk p cA cB hc
    obtain ⟨w, hw_mem, hw_dot⟩ := hhit
    have hker_ok : altMulVecZeroBool 5 5 (natOfMask m) w = true := by
      have hchk : ∀ x ∈ ([219, 365, 438] : List ℕ), ∀ w ∈ ([7, 9, 18, 224, 288, 576] : List ℕ),
          altMulVecZeroBool 5 5 x w = true := by decide +kernel
      exact hchk (natOfMask m) h3 w hw_mem
    have hmul0 : altMat (mulQuadMask 5 5 m) *ᵥ maskOfNat 10 w = 0 := by
      rw [← maskOfNat_natOfMask m]
      exact altMulVec_eq_zero_of_bool hker_ok
    exact hw_dot (dotProduct_eq_zero_of_mem_colSpace_altMat (mulQuadMask 5 5 m) hmem hmul0)

/-- **UNCONDITIONAL BEYOND-MORSE BREAKTHROUGH (`MC(Mul₅) ≥ 11 > 10`):**
Every unrestricted-depth `MCCircuit 10 9` computing 5-bit binary polynomial multiplication
`polyMulF2 5 : 𝔽₂¹⁰ → 𝔽₂⁹` requires at least **`11` `AND` gates** — strictly beating input bit-width
`2n = 10` and going strictly beyond Gregory Morse's Aug 2026 `Mul₄` record, with ZERO SAT-oracle
axioms, ZERO `native_decide`, and ZERO `2¹⁰` truth-table explosion! -/
theorem polyMulF2_5_mc_ge_11 (C : MCCircuit 10 9)
    (hC : ∀ x, C.eval x = polyMulF2 5 x) :
    11 ≤ C.mcSize :=
  mulAsym_mc_ge_r1_add_two mul5_cert C hC

/-- Full-`B₂` nonlinear-gate transfer: `11 ≤ C.nonlinearGateCount` for `Mul₅`. -/
theorem polyMulF2_5_b2_nonlinear_ge_11 (C : B2Circuit 10 9)
    (hC : ∀ x, C.eval x = polyMulF2 5 x) :
    11 ≤ C.nonlinearGateCount :=
  mulAsym_b2_nonlinear_ge_r1_add_two mul5_cert C hC

/-! #### 1.4C Explicit 13-AND Symmetric Montgomery Upper Bound (`11 ≤ MC(Mul₅) ≤ 13`) -/

/-- Bitmasks of the 13 symmetric bilinear Montgomery linear forms for `Mul₅`. -/
def mont5U : Fin 13 → ℕ
  | ⟨0, _⟩ => 27 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 18 | ⟨4, _⟩ => 7
  | ⟨5, _⟩ => 24 | ⟨6, _⟩ => 3 | ⟨7, _⟩ => 8 | ⟨8, _⟩ => 13 | ⟨9, _⟩ => 22
  | ⟨10, _⟩ => 16 | ⟨11, _⟩ => 31 | ⟨12, _⟩ => 2

/-- Output linear combination gate-index lists for the 13-gate symmetric Montgomery `Mul₅` circuit. -/
def mont5OutGates : Fin 9 → List (Fin 13)
  | ⟨0, _⟩ => [1]
  | ⟨1, _⟩ => [1, 6, 12]
  | ⟨2, _⟩ => [2, 4, 6]
  | ⟨3, _⟩ => [0, 1, 2, 3, 7, 8, 9, 11, 12]
  | ⟨4, _⟩ => [1, 5, 6, 7, 8, 9, 10, 11, 12]
  | ⟨5, _⟩ => [0, 2, 4, 6, 9, 10, 11]
  | ⟨6, _⟩ => [2, 3, 7, 9, 12]
  | ⟨7, _⟩ => [5, 7, 10]
  | ⟨8, _⟩ => [10]

/-- Homogeneous `MCAffine w` selecting input wires `offset + i` for `i < n` with `mask.testBit i`. -/
def affineOfMask {w : ℕ} (offset n mask : ℕ) : MCAffine w :=
  ⟨false, fun i => decide (offset ≤ i.val ∧ i.val < offset + n ∧ mask.testBit (i.val - offset))⟩

/-- Homogeneous `MCAffine w` selecting gate wires `offset + g` for `g ∈ gates`. -/
def affineOfGates {w gNum : ℕ} (offset : ℕ) (gates : List (Fin gNum)) : MCAffine w :=
  ⟨false, fun i => decide (offset ≤ i.val ∧ (gates.map Fin.val).contains (i.val - offset))⟩

/-- Depth-1 bilinear `MCProgram` whose `k`-th `AND` gate computes `(u k · A) ∧ (v k · B)`. -/
def mkBilinearProg (na nb : ℕ) (u v : ℕ → ℕ) : (g : ℕ) → MCProgram (na + nb) g
  | 0 => .empty
  | g + 1 => .gate (mkBilinearProg na nb u v g) ⟨affineOfMask 0 na (u g), affineOfMask na nb (v g)⟩

/-- Explicit 13-`AND` symmetric Montgomery `MCCircuit 10 9` computing `polyMulF2 5`. -/
def polyMulF2_5_circuit : MCCircuit 10 9 where
  mcSize := 13
  program := mkBilinearProg 5 5 (fun k => if h : k < 13 then mont5U ⟨k, h⟩ else 0)
    (fun k => if h : k < 13 then mont5U ⟨k, h⟩ else 0) 13
  outputs := fun r => affineOfGates 10 (mont5OutGates r)

private theorem eval_affineOfMask {w : ℕ} (offset n mask : ℕ) (hbound : offset + n ≤ w)
    (wires : Fin w → Bool) :
    boolToZ2 ((affineOfMask (w := w) offset n mask).eval wires) =
      ∑ i : Fin n, if mask.testBit i.val then boolToZ2 (wires ⟨offset + i.val, by omega⟩) else 0 := by
  unfold MCAffine.eval MCAffine.evalZ2 affineOfMask
  rw [boolToZ2_z2ToBool, show boolToZ2 false = 0 from rfl, zero_add]
  let emb : Fin n ↪ Fin w := ⟨fun i => ⟨offset + i.val, by omega⟩, fun i j h =>
    Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : offset ≤ offset + i.val := by omega
    have h2 : offset + i.val < offset + n := by omega
    have h3 : offset + i.val - offset = i.val := by omega
    change boolToZ2 (decide (offset ≤ offset + i.val ∧ offset + i.val < offset + n ∧
      mask.testBit (offset + i.val - offset) = true)) * boolToZ2 (wires ⟨offset + i.val, by omega⟩) = _
    rw [h3]
    simp only [h1, h2, true_and]
    cases mask.testBit i.val <;> simp [boolToZ2]
  · intro k _ hnot
    have hcond : ¬ (offset ≤ k.val ∧ k.val < offset + n ∧ mask.testBit (k.val - offset) = true) := by
      rintro ⟨h1, h2, _⟩
      apply hnot
      rw [Finset.mem_map]
      refine ⟨⟨k.val - offset, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change offset + (k.val - offset) = k.val; omega
    simp [hcond, boolToZ2]

private theorem eval_affineOfGates {w gNum : ℕ} (offset : ℕ) (hbound : offset + gNum ≤ w)
    (gates : List (Fin gNum)) (hnodup : gates.Nodup) (wires : Fin w → Bool) :
    boolToZ2 ((affineOfGates (w := w) offset gates).eval wires) =
      (gates.map (fun g => boolToZ2 (wires ⟨offset + g.val, by omega⟩))).sum := by
  unfold MCAffine.eval MCAffine.evalZ2 affineOfGates
  rw [boolToZ2_z2ToBool, show boolToZ2 false = 0 from rfl, zero_add]
  let emb : Fin gNum ↪ Fin w := ⟨fun g => ⟨offset + g.val, by omega⟩, fun g₁ g₂ h =>
    Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    have hfin : (∑ g : Fin gNum,
        boolToZ2 (decide (offset ≤ (emb g).val ∧ (gates.map Fin.val).contains ((emb g).val - offset) = true)) *
        boolToZ2 (wires (emb g))) =
        ∑ g ∈ gates.toFinset, boolToZ2 (wires (emb g)) := by
      rw [← Finset.sum_subset (Finset.subset_univ gates.toFinset)]
      · refine Finset.sum_congr rfl fun g hg => ?_
        have hmem : g ∈ gates := List.mem_toFinset.mp hg
        have h1 : offset ≤ (emb g).val := by change offset ≤ offset + g.val; omega
        have h2 : (emb g).val - offset = g.val := by change offset + g.val - offset = g.val; omega
        have hc : (gates.map Fin.val).contains g.val = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr ⟨g, hmem, rfl⟩)
        rw [h2, hc]; simp [h1, boolToZ2]
      · intro g _ hg
        have hnot : g ∉ gates := fun h => hg (List.mem_toFinset.mpr h)
        have h2 : (emb g).val - offset = g.val := by change offset + g.val - offset = g.val; omega
        have hc : (gates.map Fin.val).contains g.val = false := by
          cases hx : (gates.map Fin.val).contains g.val
          · rfl
          · exfalso
            rcases List.mem_map.mp (List.contains_iff_mem.mp hx) with ⟨g', hg', hval⟩
            exact hnot (Fin.ext hval ▸ hg')
        rw [h2, hc]; simp [boolToZ2]
    rw [hfin, List.sum_toFinset _ hnodup]
    rfl
  · intro k _ hnot
    have hcond : ¬ (offset ≤ k.val ∧ (gates.map Fin.val).contains (k.val - offset) = true) := by
      rintro ⟨h1, hc⟩
      rcases List.mem_map.mp (List.contains_iff_mem.mp hc) with ⟨g, _, hval⟩
      apply hnot
      rw [Finset.mem_map]
      refine ⟨g, Finset.mem_univ _, Fin.ext ?_⟩
      change offset + g.val = k.val; omega
    dsimp only
    rw [decide_eq_false hcond]; simp [boolToZ2]

private theorem mkBilinearProg_allWires_lt (na nb : ℕ) (u v : ℕ → ℕ) (x : Fin (na + nb) → Bool) :
    ∀ (g k : ℕ) (hk : k < na + nb),
      (mkBilinearProg na nb u v g).allWires x ⟨k, by omega⟩ = x ⟨k, hk⟩
  | 0, k, hk => rfl
  | g + 1, k, hk => by
      simp only [mkBilinearProg, MCProgram.allWires]
      have hcast : (⟨k, show k < na + nb + (g + 1) by omega⟩ : Fin (na + nb + (g + 1))) =
          Fin.castSucc (⟨k, show k < na + nb + g by omega⟩ : Fin (na + nb + g)) := Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc]
      exact mkBilinearProg_allWires_lt na nb u v x g k hk

private theorem mkBilinearProg_allWires_gate (na nb : ℕ) (u v : ℕ → ℕ) (x : Fin (na + nb) → Bool) :
    ∀ (g k : ℕ) (hk : k < g),
      boolToZ2 ((mkBilinearProg na nb u v g).allWires x ⟨na + nb + k, by omega⟩) =
        (∑ i : Fin na, if (u k).testBit i.val then boolToZ2 (x (Fin.castAdd nb i)) else 0) *
        (∑ j : Fin nb, if (v k).testBit j.val then boolToZ2 (x (Fin.natAdd na j)) else 0)
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | g + 1, k, hk => by
      simp only [mkBilinearProg, MCProgram.allWires]
      by_cases hlt : k < g
      · have hcast : (⟨na + nb + k, show na + nb + k < na + nb + (g + 1) by omega⟩ : Fin (na + nb + (g + 1))) =
            Fin.castSucc (⟨na + nb + k, show na + nb + k < na + nb + g by omega⟩ : Fin (na + nb + g)) := Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]
        exact mkBilinearProg_allWires_gate na nb u v x g k hlt
      · have heq : k = g := by omega
        subst heq
        have hlast : (⟨na + nb + k, show na + nb + k < na + nb + (k + 1) by omega⟩ : Fin (na + nb + (k + 1))) =
            Fin.last (na + nb + k) := Fin.ext rfl
        rw [hlast]
        have hsnoc : Fin.snoc (α := fun _ => Bool) ((mkBilinearProg na nb u v k).allWires x)
            ((affineOfMask (w := na + nb + k) 0 na (u k)).eval ((mkBilinearProg na nb u v k).allWires x) &&
             (affineOfMask (w := na + nb + k) na nb (v k)).eval ((mkBilinearProg na nb u v k).allWires x))
            (Fin.last (na + nb + k)) =
            ((affineOfMask (w := na + nb + k) 0 na (u k)).eval ((mkBilinearProg na nb u v k).allWires x) &&
             (affineOfMask (w := na + nb + k) na nb (v k)).eval ((mkBilinearProg na nb u v k).allWires x)) :=
          Fin.snoc_last _ _
        rw [hsnoc, boolToZ2_and,
            eval_affineOfMask (w := na + nb + k) 0 na (u k) (by omega),
            eval_affineOfMask (w := na + nb + k) na nb (v k) (by omega)]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hw := mkBilinearProg_allWires_lt na nb u v x k (0 + i.val) (by omega)
          have hfi : (⟨0 + i.val, by omega⟩ : Fin (na + nb)) = Fin.castAdd nb i := Fin.ext (by simp)
          rw [hw, hfi]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hw := mkBilinearProg_allWires_lt na nb u v x k (na + j.val) (by omega)
          have hfj : (⟨na + j.val, by omega⟩ : Fin (na + nb)) = Fin.natAdd na j := Fin.ext (by simp)
          rw [hw, hfj]

private theorem mont5_bilinear_check :
    ∀ (r : Fin 9) (i j : Fin 5),
      ((mont5OutGates r).map (fun g =>
        if (mont5U g).testBit i.val && (mont5U g).testBit j.val then (1 : ZMod 2) else 0)).sum =
      if i.val + j.val = r.val then (1 : ZMod 2) else 0 := by
  decide +kernel

private theorem mont5_nodup : ∀ r : Fin 9, (mont5OutGates r).Nodup := by decide +kernel

/-- **Explicit 13-`AND` Montgomery Upper Bound (`polyMulF2_5_mc_upper_13`):**
`polyMulF2_5_circuit` computes `polyMulF2 5` identically in `13` `AND` gates, bracketing
unrestricted multiplicative complexity to **`11 ≤ MC(Mul₅) ≤ 13`**! -/
theorem polyMulF2_5_mc_upper_13 :
    ∃ C : MCCircuit 10 9, C.mcSize ≤ 13 ∧ ∀ x, C.eval x = polyMulF2 5 x := by
  refine ⟨polyMulF2_5_circuit, le_rfl, fun x => funext fun r => ?_⟩
  apply boolToZ2_inj_m5
  let uFn : ℕ → ℕ := fun k => if h : k < 13 then mont5U ⟨k, h⟩ else 0
  let P : MCProgram (5 + 5) 13 := mkBilinearProg 5 5 uFn uFn 13
  have hgate : ∀ g : Fin 13,
      boolToZ2 (P.allWires x ⟨10 + g.val, by omega⟩) =
      (∑ i : Fin 5, if (mont5U g).testBit i.val then boolToZ2 (x (Fin.castAdd 5 i)) else 0) *
      (∑ j : Fin 5, if (mont5U g).testBit j.val then boolToZ2 (x (Fin.natAdd 5 j)) else 0) := by
    intro g
    have hg := mkBilinearProg_allWires_gate 5 5 uFn uFn x 13 g.val g.isLt
    simpa only [uFn, g.isLt, ↓reduceDIte] using hg
  have hout : boolToZ2 (polyMulF2_5_circuit.eval x r) =
      ((mont5OutGates r).map (fun g => boolToZ2 (P.allWires x ⟨10 + g.val, by omega⟩))).sum :=
    eval_affineOfGates (w := 10 + 13) 10 (by omega) (mont5OutGates r) (mont5_nodup r) (P.allWires x)
  rw [hout]
  have hmap : ∀ (l : List (Fin 13)),
      (l.map (fun g => boolToZ2 (P.allWires x ⟨10 + g.val, by omega⟩))).sum =
      ∑ i : Fin 5, ∑ j : Fin 5,
        (l.map (fun g => if (mont5U g).testBit i.val && (mont5U g).testBit j.val then (1 : ZMod 2) else 0)).sum *
        (boolToZ2 (x (Fin.castAdd 5 i)) * boolToZ2 (x (Fin.natAdd 5 j))) := by
    intro l
    induction l with
    | nil => simp
    | cons g gs ih =>
        rw [List.map_cons, List.sum_cons, ih, hgate g]
        have hterm :
            (∑ i : Fin 5, if (mont5U g).testBit i.val then boolToZ2 (x (Fin.castAdd 5 i)) else 0) *
            (∑ j : Fin 5, if (mont5U g).testBit j.val then boolToZ2 (x (Fin.natAdd 5 j)) else 0) =
            ∑ i : Fin 5, ∑ j : Fin 5,
              (if (mont5U g).testBit i.val && (mont5U g).testBit j.val then (1 : ZMod 2) else 0) *
              (boolToZ2 (x (Fin.castAdd 5 i)) * boolToZ2 (x (Fin.natAdd 5 j))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases (mont5U g).testBit i.val <;> cases (mont5U g).testBit j.val <;> simp
        rw [hterm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [List.map_cons, List.sum_cons, add_mul]
  rw [hmap]
  simp_rw [mont5_bilinear_check r]
  simp only [polyMulF2, boolToZ2_z2ToBool]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-! ## Section 2: Char-2 Cross-Coset Derivative Rank, Frobenius Rational-Orbit Collapse, & `a₂ = b₂ = 0` Witness -/

/-! ### 2.1 Universal Char-2 Cross-Coset Derivative Rank (`polyMulF2_crossCoset_deriv_rank_ge_n`) -/

/-- The `𝔽₂`-linear directional derivative `Φ_v(x) = Mul_n(x ⊕ v) ⊕ Mul_n(x) ⊕ Mul_n(v)`
of binary polynomial multiplication `polyMulF2 n` in direction `v ∈ 𝔽₂^{2n}`. -/
def polyMulF2Deriv (n : ℕ) (v : Fin (n + n) → ZMod 2) :
    (Fin (n + n) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * n - 1) → ZMod 2) where
  toFun x r :=
    ∑ i : Fin n, ∑ j : Fin n,
      if i.val + j.val = r.val then
        v (Fin.castAdd n i) * x (Fin.natAdd n j) + x (Fin.castAdd n i) * v (Fin.natAdd n j)
      else 0
  map_add' x y := by
    funext r
    simp only [Pi.add_apply, mul_add, add_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  map_smul' c x := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

/-- Exact finite-difference identity in `ZMod 2`:
`Mul_n(x ⊕ v) ⊕ Mul_n(x) = Mul_n(v) + Φ_v(x)`. -/
theorem polyMulF2Deriv_eq_xor (n : ℕ) (v x : Fin (n + n) → Bool) (r : Fin (2 * n - 1)) :
    boolToZ2 (xor (polyMulF2 n x r) (polyMulF2 n (fun k => xor (x k) (v k)) r)) =
      boolToZ2 (polyMulF2 n v r) +
        polyMulF2Deriv n (fun k => boolToZ2 (v k)) (fun k => boolToZ2 (x k)) r := by
  rw [boolToZ2_xor]
  simp only [polyMulF2, polyMulF2Deriv, LinearMap.coe_mk, AddHom.coe_mk, boolToZ2_z2ToBool]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [boolToZ2_xor]
    have h2 : (2 : ZMod 2) = 0 := rfl
    ring_nf
    simp [h2]
  · simp

/-- Universal characteristic-2 self-annihilation: `Φ_v(v) = 0` for every direction `v ∈ 𝔽₂^{2n}`. -/
theorem polyMulF2Deriv_self_eq_zero (n : ℕ) (v : Fin (n + n) → ZMod 2) :
    polyMulF2Deriv n v v = 0 := by
  funext r
  simp only [polyMulF2Deriv, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  · exact z2_add_self_m5 _
  · rfl

private theorem linearIndependent_of_lower_tri {n m : ℕ} (f : Fin n → Fin m → ZMod 2)
    (pivot : Fin n → Fin m)
    (hdiag : ∀ j : Fin n, f j (pivot j) ≠ 0)
    (hbelow : ∀ j k : Fin n, k.val < j.val → f j (pivot k) = 0) :
    LinearIndependent (ZMod 2) f := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  have hall : ∀ k : ℕ, (hk : k < n) → g ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro hk
        have hrow := congrFun hsum (pivot ⟨k, hk⟩)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
        rw [Finset.sum_eq_single ⟨k, hk⟩] at hrow
        · rcases mul_eq_zero.mp hrow with hg | hf
          · exact hg
          · exact absurd hf (hdiag ⟨k, hk⟩)
        · intro j _ hne
          by_cases hlt : j.val < k
          · rw [ih j.val hlt j.isLt, zero_mul]
          · have hgt : k < j.val := by
              have hne' : j.val ≠ k := fun h => hne (Fin.ext h)
              omega
            rw [hbelow j ⟨k, hk⟩ hgt, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
  intro j
  exact hall j.val j.isLt

/-- **Universal Char-2 Cross-Coset Derivative Rank Theorem (`polyMulF2_crossCoset_deriv_rank_ge_n`):**
For EVERY `n ≥ 1` and EVERY nonzero direction `v ∈ 𝔽₂^{2n}`:
1. `Φ_v(v) = 0` (universal characteristic-2 self-annihilation),
2. `n ≤ rank(Φ_v) ≤ 2n - 1`, and
3. For EVERY hyperplane `H = ker L` with `L v ≠ 0` (every cross-coset shift), restricting `Φ_v`
   to `H` preserves the ENTIRE image and rank:
   `range(Φ_v|_H) = range(Φ_v)` and `n ≤ rank(Φ_v|_H) ≤ 2n - 1`! -/
theorem polyMulF2_crossCoset_deriv_rank_ge_n {n : ℕ} (hn : 1 ≤ n)
    (v : Fin (n + n) → ZMod 2) (hv : v ≠ 0) :
    polyMulF2Deriv n v v = 0 ∧
    n ≤ Module.finrank (ZMod 2) (LinearMap.range (polyMulF2Deriv n v)) ∧
    Module.finrank (ZMod 2) (LinearMap.range (polyMulF2Deriv n v)) ≤ 2 * n - 1 ∧
    ∀ (L : (Fin (n + n) → ZMod 2) →ₗ[ZMod 2] ZMod 2), L v ≠ 0 →
      LinearMap.range ((polyMulF2Deriv n v).domRestrict (LinearMap.ker L)) =
        LinearMap.range (polyMulF2Deriv n v) ∧
      n ≤ Module.finrank (ZMod 2)
        (LinearMap.range ((polyMulF2Deriv n v).domRestrict (LinearMap.ker L))) := by
  have hself : polyMulF2Deriv n v v = 0 := polyMulF2Deriv_self_eq_zero n v
  have hle : Module.finrank (ZMod 2) (LinearMap.range (polyMulF2Deriv n v)) ≤ 2 * n - 1 := by
    calc Module.finrank (ZMod 2) (LinearMap.range (polyMulF2Deriv n v))
        ≤ Module.finrank (ZMod 2) (Fin (2 * n - 1) → ZMod 2) := Submodule.finrank_le _
      _ = 2 * n - 1 := Module.finrank_fin_fun (ZMod 2)
  have hge : n ≤ Module.finrank (ZMod 2) (LinearMap.range (polyMulF2Deriv n v)) := by
    have hex_coord : (∃ i : Fin n, v (Fin.castAdd n i) ≠ 0) ∨ (∃ j : Fin n, v (Fin.natAdd n j) ≠ 0) := by
      by_contra hnone; push Not at hnone
      apply hv; funext k
      by_cases hlt : k.val < n
      · have hk : Fin.castAdd n ⟨k.val, hlt⟩ = k := Fin.ext rfl
        rw [← hk]; exact hnone.1 ⟨k.val, hlt⟩
      · have hk : Fin.natAdd n ⟨k.val - n, by omega⟩ = k := Fin.ext (by simp; omega)
        rw [← hk]; exact hnone.2 ⟨k.val - n, by omega⟩
    rcases hex_coord with ⟨i₀_wit, hi₀_wit⟩ | ⟨j₀_wit, hj₀_wit⟩
    · -- Lowest nonzero `A`-coordinate `i₀`: shifts `e_{n + j}` give lower-triangular image of rank `n`!
      have hexN : ∃ m : ℕ, ∃ hm : m < n, v (Fin.castAdd n ⟨m, hm⟩) ≠ 0 := ⟨i₀_wit.val, i₀_wit.isLt, hi₀_wit⟩
      classical
      let m := Nat.find hexN
      have hspec := Nat.find_spec hexN
      have hm : m < n := hspec.1
      have hvm : v (Fin.castAdd n ⟨m, hm⟩) ≠ 0 := hspec.2
      have hmin : ∀ i : Fin n, i.val < m → v (Fin.castAdd n i) = 0 := fun i hi => by
        by_contra hne
        exact Nat.find_min hexN hi ⟨i.isLt, hne⟩
      let w : Fin n → LinearMap.range (polyMulF2Deriv n v) := fun j =>
        ⟨polyMulF2Deriv n v (Pi.single (Fin.natAdd n j) 1), ⟨Pi.single (Fin.natAdd n j) 1, rfl⟩⟩
      have heval : ∀ (j : Fin n) (r : Fin (2 * n - 1)),
          (w j : Fin (2 * n - 1) → ZMod 2) r =
            ∑ i : Fin n, if i.val + j.val = r.val then v (Fin.castAdd n i) else 0 := by
        intro j r
        change (∑ i : Fin n, ∑ j' : Fin n,
          if i.val + j'.val = r.val then
            v (Fin.castAdd n i) * Pi.single (M := fun _ => ZMod 2) (Fin.natAdd n j) 1 (Fin.natAdd n j') +
            Pi.single (M := fun _ => ZMod 2) (Fin.natAdd n j) 1 (Fin.castAdd n i) * v (Fin.natAdd n j')
          else 0) = _
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single j]
        · rw [Pi.single_eq_same, Pi.single_eq_of_ne (castAdd_ne_natAdd i j)]; simp
        · intro j' _ hj'
          have hne1 : Fin.natAdd n j' ≠ Fin.natAdd n j := fun h =>
            hj' (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne (castAdd_ne_natAdd i j)]; simp
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      have hli_val : LinearIndependent (ZMod 2) (fun j : Fin n => (w j : Fin (2 * n - 1) → ZMod 2)) := by
        refine linearIndependent_of_lower_tri _ (fun k : Fin n => ⟨m + k.val, by omega⟩) ?_ ?_
        · intro j
          rw [heval]
          rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp only [↓reduceIte]; exact hvm
          · intro i _ hi
            have hne : i.val + j.val ≠ m + j.val := fun h => hi (Fin.ext (show i.val = m by omega))
            change (if i.val + j.val = m + j.val then v (Fin.castAdd n i) else 0) = 0
            simp only [hne, ↓reduceIte]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro j k hkj
          rw [heval]
          refine Finset.sum_eq_zero fun i _ => ?_
          change (if i.val + j.val = m + k.val then v (Fin.castAdd n i) else 0) = 0
          split_ifs with heq
          · exact hmin i (by omega)
          · rfl
      have hli : LinearIndependent (ZMod 2) w :=
        LinearIndependent.of_comp (LinearMap.range (polyMulF2Deriv n v)).subtype hli_val
      simpa using hli.fintype_card_le_finrank
    · -- Symmetric case: lowest nonzero `B`-coordinate `j₀`!
      have hexN : ∃ m : ℕ, ∃ hm : m < n, v (Fin.natAdd n ⟨m, hm⟩) ≠ 0 := ⟨j₀_wit.val, j₀_wit.isLt, hj₀_wit⟩
      classical
      let m := Nat.find hexN
      have hspec := Nat.find_spec hexN
      have hm : m < n := hspec.1
      have hvm : v (Fin.natAdd n ⟨m, hm⟩) ≠ 0 := hspec.2
      have hmin : ∀ j : Fin n, j.val < m → v (Fin.natAdd n j) = 0 := fun j hj => by
        by_contra hne
        exact Nat.find_min hexN hj ⟨j.isLt, hne⟩
      let w : Fin n → LinearMap.range (polyMulF2Deriv n v) := fun i =>
        ⟨polyMulF2Deriv n v (Pi.single (Fin.castAdd n i) 1), ⟨Pi.single (Fin.castAdd n i) 1, rfl⟩⟩
      have heval : ∀ (i : Fin n) (r : Fin (2 * n - 1)),
          (w i : Fin (2 * n - 1) → ZMod 2) r =
            ∑ j : Fin n, if i.val + j.val = r.val then v (Fin.natAdd n j) else 0 := by
        intro i r
        change (∑ i' : Fin n, ∑ j : Fin n,
          if i'.val + j.val = r.val then
            v (Fin.castAdd n i') * Pi.single (M := fun _ => ZMod 2) (Fin.castAdd n i) 1 (Fin.natAdd n j) +
            Pi.single (M := fun _ => ZMod 2) (Fin.castAdd n i) 1 (Fin.castAdd n i') * v (Fin.natAdd n j)
          else 0) = _
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Pi.single_eq_same, Pi.single_eq_of_ne (castAdd_ne_natAdd i j).symm]; simp
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne2 : Fin.castAdd n i' ≠ Fin.castAdd n i := fun h =>
            hi' (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          rw [Pi.single_eq_of_ne (castAdd_ne_natAdd i j).symm, Pi.single_eq_of_ne hne2]; simp
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      have hli_val : LinearIndependent (ZMod 2) (fun i : Fin n => (w i : Fin (2 * n - 1) → ZMod 2)) := by
        refine linearIndependent_of_lower_tri _ (fun k : Fin n => ⟨k.val + m, by omega⟩) ?_ ?_
        · intro i
          rw [heval]
          rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp only [↓reduceIte]; exact hvm
          · intro j _ hj
            have hne : i.val + j.val ≠ i.val + m := fun h => hj (Fin.ext (show j.val = m by omega))
            change (if i.val + j.val = i.val + m then v (Fin.natAdd n j) else 0) = 0
            simp only [hne, ↓reduceIte]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro i k hki
          rw [heval]
          refine Finset.sum_eq_zero fun j _ => ?_
          change (if i.val + j.val = k.val + m then v (Fin.natAdd n j) else 0) = 0
          split_ifs with heq
          · exact hmin j (by omega)
          · rfl
      have hli : LinearIndependent (ZMod 2) w :=
        LinearIndependent.of_comp (LinearMap.range (polyMulF2Deriv n v)).subtype hli_val
      simpa using hli.fintype_card_le_finrank
  refine ⟨hself, hge, hle, fun L hLv => ?_⟩
  have hLv1 : L v = 1 := by
    rcases z2_eq_zero_or_one (L v) with h0 | h1
    · exact absurd h0 hLv
    · exact h1
  have hrange : LinearMap.range ((polyMulF2Deriv n v).domRestrict (LinearMap.ker L)) =
      LinearMap.range (polyMulF2Deriv n v) := by
    apply le_antisymm
    · rintro y ⟨⟨x, _⟩, rfl⟩; exact ⟨x, rfl⟩
    · rintro y ⟨x, rfl⟩
      let h : Fin (n + n) → ZMod 2 := x + L x • v
      have hh_ker : h ∈ LinearMap.ker L := by
        rw [LinearMap.mem_ker]
        simp only [h, map_add, map_smul, smul_eq_mul, hLv1, mul_one, z2_add_self_m5]
      refine ⟨⟨h, hh_ker⟩, ?_⟩
      change polyMulF2Deriv n v (x + L x • v) = polyMulF2Deriv n v x
      rw [map_add, map_smul, hself, smul_zero, add_zero]
  exact ⟨hrange, by rwa [hrange]⟩

/-! ### 2.2 Frobenius Rational-Orbit Collapse (`polyMulF2_frobenius_rational_orbit_collapse` & `MC(Mul₅|_{a₀=b₀}) ≥ 10`) -/

/-- Linear parameterization of the mixed-rational hyperplane `{x : a₀ = b₀} ⊂ 𝔽₂^{2n}`:
`A(t) = a(t)` and `B(t) = A(t) + t · B̃(t)` (`B₀ = a₀`, `B_{k+1} = a_{k+1} ⊕ b̃_k`). -/
def mixedRatParam (n : ℕ) (y : Fin (n + (n - 1)) → Bool) : Fin (n + n) → Bool :=
  fun k =>
    if hlt : k.val < n then
      y ⟨k.val, by omega⟩
    else if h0 : k.val = n then
      y ⟨0, by omega⟩
    else
      xor (y ⟨k.val - n, by omega⟩) (y ⟨n + (k.val - n - 1), by omega⟩)

/-- Inverse linear map `{x : a₀ = b₀} → 𝔽₂^{2n-1}` recovering `(A, B̃)` from `(A, B)`. -/
def mixedRatUnparam (n : ℕ) (x : Fin (n + n) → Bool) : Fin (n + (n - 1)) → Bool :=
  fun k =>
    if hlt : k.val < n then
      x ⟨k.val, by omega⟩
    else
      xor (x ⟨k.val - n + 1, by omega⟩) (x ⟨n + (k.val - n + 1), by omega⟩)

theorem mixedRatParam_on_hyperplane {n : ℕ} (hn : 2 ≤ n) (y : Fin (n + (n - 1)) → Bool) :
    mixedRatParam n y (Fin.castAdd n ⟨0, by omega⟩) =
      mixedRatParam n y (Fin.natAdd n ⟨0, by omega⟩) := by
  have h0n : (0 : ℕ) < n := by omega
  simp [mixedRatParam, h0n]

theorem mixedRatParam_leftInverse {n : ℕ} (hn : 2 ≤ n) (y : Fin (n + (n - 1)) → Bool) :
    mixedRatUnparam n (mixedRatParam n y) = y := by
  funext k
  unfold mixedRatUnparam mixedRatParam
  by_cases hlt : k.val < n
  · simp [hlt]
  · have hlt1 : k.val - n + 1 < n := by omega
    have hnot2 : ¬ (n + (k.val - n + 1) < n) := by omega
    have hne2 : n + (k.val - n + 1) ≠ n := by omega
    simp only [hlt, hlt1, hnot2, hne2, ↓reduceDIte]
    have hsub1 : n + (k.val - n + 1) - n = k.val - n + 1 := by omega
    have hsub2 : n + (n + (k.val - n + 1) - n - 1) = k.val := by omega
    have heq1 : (⟨n + (k.val - n + 1) - n, by omega⟩ : Fin (n + (n - 1))) = ⟨k.val - n + 1, by omega⟩ :=
      Fin.ext hsub1
    have heq2 : (⟨n + (n + (k.val - n + 1) - n - 1), by omega⟩ : Fin (n + (n - 1))) = k :=
      Fin.ext hsub2
    rw [heq1, heq2]
    cases y ⟨k.val - n + 1, by omega⟩ <;> cases y k <;> rfl

theorem mixedRatParam_rightInverse {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + n) → Bool)
    (hx : x (Fin.castAdd n ⟨0, by omega⟩) = x (Fin.natAdd n ⟨0, by omega⟩)) :
    mixedRatParam n (mixedRatUnparam n x) = x := by
  funext k
  unfold mixedRatParam mixedRatUnparam
  by_cases hlt : k.val < n
  · simp [hlt]
  · by_cases h0 : k.val = n
    · have h0n : (0 : ℕ) < n := by omega
      have hnlt : ¬ n < n := Nat.lt_irrefl n
      simp only [h0, h0n, hnlt, ↓reduceDIte]
      have h1 : (⟨0, by omega⟩ : Fin (n + n)) = Fin.castAdd n ⟨0, h0n⟩ := Fin.ext rfl
      have h2 : k = Fin.natAdd n ⟨0, h0n⟩ := Fin.ext (by simp [h0])
      rw [h1, h2]; exact hx
    · have hlt1 : k.val - n < n := by omega
      have hnot2 : ¬ (n + (k.val - n - 1) < n) := by omega
      simp only [hlt, h0, hlt1, hnot2, ↓reduceDIte]
      have heq1 : (⟨n + (k.val - n - 1) - n + 1, by omega⟩ : Fin (n + n)) = ⟨k.val - n, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have heq2 : (⟨n + (n + (k.val - n - 1) - n + 1), by omega⟩ : Fin (n + n)) = k :=
        Fin.ext (by dsimp; omega)
      rw [heq1, heq2]
      cases x ⟨k.val - n, by omega⟩ <;> cases x k <;> rfl

/-- **Universal Frobenius Rational-Orbit Collapse (`polyMulF2_frobenius_rational_orbit_collapse`):**
For EVERY `n ≥ 2`, restricting `polyMulF2 n` to the mixed-rational hyperplane `{a₀ = b₀}` via
`mixedRatParam n` (`A(t) = a(t)`, `B(t) = A(t) + t · B̃(t)`) collapses identically in `𝔽₂[t]` to
`A(t)² + t · A(t) · B̃(t)`: the `𝔽₂`-linear Frobenius square `∑ a_i t^{2i}` plus the shifted
asymmetric product `t · Mul_{n, n-1}(A, B̃)`! -/
theorem polyMulF2_frobenius_rational_orbit_collapse {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n + (n - 1)) → Bool) (r : Fin (2 * n - 1)) :
    boolToZ2 (polyMulF2 n (mixedRatParam n y) r) =
      (if r.val % 2 = 0 then boolToZ2 (y (Fin.castAdd (n - 1) ⟨r.val / 2, by omega⟩)) else 0) +
      (if h : 0 < r.val then boolToZ2 (polyMulF2Asym n (n - 1) y ⟨r.val - 1, by omega⟩) else 0) := by
  have hA : ∀ i : Fin n,
      boolToZ2 (mixedRatParam n y (Fin.castAdd n i)) = boolToZ2 (y (Fin.castAdd (n - 1) i)) := by
    intro i
    simp [mixedRatParam]; rfl
  have hB : ∀ j : Fin n,
      boolToZ2 (mixedRatParam n y (Fin.natAdd n j)) =
        boolToZ2 (y (Fin.castAdd (n - 1) j)) +
        (if h : 0 < j.val then boolToZ2 (y (Fin.natAdd n ⟨j.val - 1, by omega⟩)) else 0) := by
    intro j
    have hnot : ¬ (Fin.natAdd n j).val < n := by simp
    by_cases hj0 : j.val = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
      simp [mixedRatParam, hj]
    · have hne : (Fin.natAdd n j).val ≠ n := by simp [hj0]
      have hpos : 0 < j.val := by omega
      simp only [mixedRatParam, hnot, hne, hpos, ↓reduceDIte, boolToZ2_xor]
      congr 1
      · exact congrArg (fun idx => boolToZ2 (y idx)) (Fin.ext (by simp))
      · exact congrArg (fun idx => boolToZ2 (y idx)) (Fin.ext (by simp))
  simp only [polyMulF2, boolToZ2_z2ToBool]
  simp_rw [hA, hB, mul_add]
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n,
        if i.val + j.val = r.val then
          boolToZ2 (y (Fin.castAdd (n - 1) i)) * boolToZ2 (y (Fin.castAdd (n - 1) j)) +
          boolToZ2 (y (Fin.castAdd (n - 1) i)) *
            (if h : 0 < j.val then boolToZ2 (y (Fin.natAdd n ⟨j.val - 1, by omega⟩)) else 0)
        else 0) =
      (∑ i : Fin n, ∑ j : Fin n,
        if i.val + j.val = r.val then
          boolToZ2 (y (Fin.castAdd (n - 1) i)) * boolToZ2 (y (Fin.castAdd (n - 1) j))
        else 0) +
      (∑ i : Fin n, ∑ j : Fin n,
        if i.val + j.val = r.val then
          boolToZ2 (y (Fin.castAdd (n - 1) i)) *
            (if h : 0 < j.val then boolToZ2 (y (Fin.natAdd n ⟨j.val - 1, by omega⟩)) else 0)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hsplit]
  congr 1
  · -- Frobenius square `∑_{i+j=r} a_i a_j = (r % 2 = 0 ? a_{r/2} : 0)` in `ZMod 2`!
    let f : Fin n → Fin n → ZMod 2 := fun i j =>
      if i.val + j.val = r.val then
        boolToZ2 (y (Fin.castAdd (n - 1) i)) * boolToZ2 (y (Fin.castAdd (n - 1) j))
      else 0
    have hf_sym : ∀ i j : Fin n, f i j = f j i := fun i j => by
      simp only [f, add_comm, mul_comm]
    have hdiag_split :
        (∑ i : Fin n, ∑ j : Fin n, f i j) =
        (∑ i : Fin n, f i i) +
        (∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then f i j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if j.val < i.val then f i j else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrow : (∑ j : Fin n, f i j) =
          f i i + (∑ j : Fin n, if i.val < j.val then f i j else 0) +
          (∑ j : Fin n, if j.val < i.val then f i j else 0) := by
        have hpt : ∀ j : Fin n, f i j =
            (if j = i then f i i else 0) + (if i.val < j.val then f i j else 0) +
            (if j.val < i.val then f i j else 0) := fun j => by
          rcases lt_trichotomy i.val j.val with hlt | heq | hgt
          · have hne : j ≠ i := fun h => by subst h; omega
            have hng : ¬ j.val < i.val := by omega
            simp [hne, hlt, hng]
          · have hji : j = i := Fin.ext heq.symm
            subst hji; simp
          · have hne : j ≠ i := fun h => by subst h; omega
            have hnl : ¬ i.val < j.val := by omega
            simp [hne, hnl, hgt]
        calc (∑ j : Fin n, f i j)
            = ∑ j : Fin n, ((if j = i then f i i else 0) + (if i.val < j.val then f i j else 0) +
                (if j.val < i.val then f i j else 0)) := Finset.sum_congr rfl fun j _ => hpt j
          _ = (∑ j : Fin n, if j = i then f i i else 0) +
              (∑ j : Fin n, if i.val < j.val then f i j else 0) +
              (∑ j : Fin n, if j.val < i.val then f i j else 0) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ = f i i + (∑ j : Fin n, if i.val < j.val then f i j else 0) +
              (∑ j : Fin n, if j.val < i.val then f i j else 0) := by simp
      exact hrow
    have hoff_eq :
        (∑ i : Fin n, ∑ j : Fin n, if j.val < i.val then f i j else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then f i j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hf_sym j i]
    change (∑ i : Fin n, ∑ j : Fin n, f i j) = _
    rw [hdiag_split, hoff_eq, add_assoc, z2_add_self_m5, add_zero]
    by_cases heven : r.val % 2 = 0
    · simp only [heven, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨r.val / 2, by omega⟩]
      · simp only [f, show r.val / 2 + r.val / 2 = r.val by omega, ↓reduceIte]
        cases y (Fin.castAdd (n - 1) ⟨r.val / 2, by omega⟩) <;> decide
      · intro i _ hi
        have hne : i.val + i.val ≠ r.val := by
          intro h; apply hi; exact Fin.ext (show i.val = r.val / 2 by omega)
        simp [f, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [heven, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : i.val + i.val ≠ r.val := by omega
      simp [f, hne]
  · -- Shifted asymmetric product `t · Mul_{n, n-1}(A, B̃)`!
    by_cases hr0 : 0 < r.val
    · simp only [hr0, ↓reduceDIte, polyMulF2Asym, boolToZ2_z2ToBool]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsucc : ∀ g : Fin n → ZMod 2,
          (∑ j : Fin n, g j) = g ⟨0, by omega⟩ + ∑ j' : Fin (n - 1), g ⟨j'.val + 1, by omega⟩ := by
        intro g
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [Fin.sum_univ_succ]
        rfl
      rw [hsucc]
      simp only [lt_irrefl, ↓reduceDIte, mul_zero, ite_self, zero_add]
      refine Finset.sum_congr rfl fun j' _ => ?_
      have hpos : 0 < j'.val + 1 := by omega
      have hiff : (i.val + (j'.val + 1) = r.val) ↔ (i.val + j'.val = r.val - 1) := by omega
      simp only [hpos, ↓reduceDIte, hiff]
      rfl
    · have hreq : r.val = 0 := by omega
      simp only [hr0, ↓reduceDIte]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with heq hj
      · omega
      · simp
      · rfl

/-! #### General `MCCircuit` Affine Input Precomposition & `MC(Mul₅|_{a₀=b₀}) ≥ 10` -/

def precompEnv {n₁ n₂ : ℕ} (φ : Fin n₁ → MCAffine n₂) (g : ℕ) :
    Fin (n₁ + g) → MCAffine (n₂ + g) := fun idx =>
  if hlt : idx.val < n₁ then
    ⟨(φ ⟨idx.val, hlt⟩).const,
     fun j => if hj : j.val < n₂ then (φ ⟨idx.val, hlt⟩).mask ⟨j.val, hj⟩ else false⟩
  else
    MCAffine.var ⟨n₂ + (idx.val - n₁), by omega⟩

/-- Precompose an `MCProgram n₁ g` with an `𝔽₂`-affine input map `φ : Fin n₁ → MCAffine n₂`,
preserving gate count `g` identically. -/
def mcProgramPrecompAffine {n₁ n₂ : ℕ} (φ : Fin n₁ → MCAffine n₂) :
    ∀ {g : ℕ}, MCProgram n₁ g → MCProgram n₂ g
  | 0, .empty => .empty
  | g + 1, .gate prev line =>
      .gate (mcProgramPrecompAffine φ prev)
        ⟨line.lhs.bind (precompEnv φ g), line.rhs.bind (precompEnv φ g)⟩

/-- Precompose an `MCCircuit n₁ m` with an `𝔽₂`-affine input map `φ : Fin n₁ → MCAffine n₂`,
preserving `mcSize` identically. -/
def mcCircuitPrecompAffine {n₁ n₂ m : ℕ} (C : MCCircuit n₁ m) (φ : Fin n₁ → MCAffine n₂) :
    MCCircuit n₂ m where
  mcSize := C.mcSize
  program := mcProgramPrecompAffine φ C.program
  outputs := fun j => (C.outputs j).bind (precompEnv φ C.mcSize)

private theorem mcProgram_allWires_lt {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (x : Fin n → Bool) (k : ℕ) (hk : k < n),
      P.allWires x ⟨k, by omega⟩ = x ⟨k, hk⟩
  | 0, .empty, _, _, _ => rfl
  | g + 1, .gate prev _, x, k, hk => by
      simp only [MCProgram.allWires]
      have hcast : (⟨k, show k < n + (g + 1) by omega⟩ : Fin (n + (g + 1))) =
          Fin.castSucc (⟨k, show k < n + g by omega⟩ : Fin (n + g)) := Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc]
      exact mcProgram_allWires_lt prev x k hk

private theorem eval_precompEnv_lift {n₂ g : ℕ} (a : MCAffine n₂) (w : Fin (n₂ + g) → Bool)
    (y : Fin n₂ → Bool) (hy : ∀ j : Fin n₂, w ⟨j.val, by omega⟩ = y j) :
    (MCAffine.mk a.const
      (fun j : Fin (n₂ + g) => if hj : j.val < n₂ then a.mask ⟨j.val, hj⟩ else false)).eval w =
      a.eval y := by
  apply boolToZ2_inj_m5
  unfold MCAffine.eval MCAffine.evalZ2
  rw [boolToZ2_z2ToBool, boolToZ2_z2ToBool]
  congr 1
  let emb : Fin n₂ ↪ Fin (n₂ + g) := ⟨fun j => ⟨j.val, by omega⟩, fun i j h =>
    Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    change boolToZ2 (if hj : j.val < n₂ then a.mask ⟨j.val, hj⟩ else false) *
        boolToZ2 (w ⟨j.val, by omega⟩) = _
    simp only [j.isLt, ↓reduceDIte, hy j]
  · intro k _ hnot
    have hge : ¬ k.val < n₂ := fun hlt => hnot (Finset.mem_map.mpr
      ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hge, boolToZ2]

private theorem mcProgram_precompAffine_wires {n₁ n₂ : ℕ} (φ : Fin n₁ → MCAffine n₂)
    (y : Fin n₂ → Bool) :
    ∀ {g : ℕ} (P : MCProgram n₁ g),
      (∀ k : ℕ, (hk : k < g) →
        (mcProgramPrecompAffine φ P).allWires y ⟨n₂ + k, by omega⟩ =
          P.allWires (fun i => (φ i).eval y) ⟨n₁ + k, by omega⟩)
  | 0, .empty => fun _ hk => absurd hk (Nat.not_lt_zero _)
  | g + 1, .gate prev line => by
      have ih := mcProgram_precompAffine_wires φ y prev
      have henv : ∀ idx : Fin (n₁ + g),
          (precompEnv φ g idx).eval ((mcProgramPrecompAffine φ prev).allWires y) =
            prev.allWires (fun i => (φ i).eval y) idx := by
        intro idx
        unfold precompEnv
        by_cases hlt : idx.val < n₁
        · simp only [hlt, ↓reduceDIte]
          rw [eval_precompEnv_lift (φ ⟨idx.val, hlt⟩) _ y (fun j => mcProgram_allWires_lt _ y j.val j.isLt)]
          have h1 := mcProgram_allWires_lt prev (fun i => (φ i).eval y) idx.val hlt
          simpa using h1.symm
        · simp only [hlt, ↓reduceDIte, MCAffine.eval_var]
          have h1 := ih (idx.val - n₁) (by omega)
          have hidx : (⟨n₁ + (idx.val - n₁), by omega⟩ : Fin (n₁ + g)) = idx := Fin.ext (by dsimp; omega)
          rw [hidx] at h1
          exact h1
      intro k hk
      simp only [mcProgramPrecompAffine, MCProgram.allWires]
      by_cases hlt : k < g
      · have hc1 : (⟨n₂ + k, show n₂ + k < n₂ + (g + 1) by omega⟩ : Fin (n₂ + (g + 1))) =
            Fin.castSucc (⟨n₂ + k, show n₂ + k < n₂ + g by omega⟩ : Fin (n₂ + g)) := Fin.ext rfl
        have hc2 : (⟨n₁ + k, show n₁ + k < n₁ + (g + 1) by omega⟩ : Fin (n₁ + (g + 1))) =
            Fin.castSucc (⟨n₁ + k, show n₁ + k < n₁ + g by omega⟩ : Fin (n₁ + g)) := Fin.ext rfl
        rw [hc1, hc2, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact ih k hlt
      · have heq : k = g := by omega
        subst heq
        have hl1 : (⟨n₂ + k, show n₂ + k < n₂ + (k + 1) by omega⟩ : Fin (n₂ + (k + 1))) =
            Fin.last (n₂ + k) := Fin.ext rfl
        have hl2 : (⟨n₁ + k, show n₁ + k < n₁ + (k + 1) by omega⟩ : Fin (n₁ + (k + 1))) =
            Fin.last (n₁ + k) := Fin.ext rfl
        rw [hl1, hl2]
        have hs1 : Fin.snoc (α := fun _ => Bool) ((mcProgramPrecompAffine φ prev).allWires y)
            ((line.lhs.bind (precompEnv φ k)).eval ((mcProgramPrecompAffine φ prev).allWires y) &&
             (line.rhs.bind (precompEnv φ k)).eval ((mcProgramPrecompAffine φ prev).allWires y))
            (Fin.last (n₂ + k)) =
            ((line.lhs.bind (precompEnv φ k)).eval ((mcProgramPrecompAffine φ prev).allWires y) &&
             (line.rhs.bind (precompEnv φ k)).eval ((mcProgramPrecompAffine φ prev).allWires y)) :=
          Fin.snoc_last _ _
        have hs2 : Fin.snoc (α := fun _ => Bool) (prev.allWires (fun i => (φ i).eval y))
            (line.lhs.eval (prev.allWires (fun i => (φ i).eval y)) &&
             line.rhs.eval (prev.allWires (fun i => (φ i).eval y)))
            (Fin.last (n₁ + k)) =
            (line.lhs.eval (prev.allWires (fun i => (φ i).eval y)) &&
             line.rhs.eval (prev.allWires (fun i => (φ i).eval y))) :=
          Fin.snoc_last _ _
        rw [hs1, hs2, MCAffine.eval_bind, MCAffine.eval_bind]
        simp_rw [henv]

theorem eval_mcCircuitPrecompAffine {n₁ n₂ m : ℕ} (C : MCCircuit n₁ m)
    (φ : Fin n₁ → MCAffine n₂) (y : Fin n₂ → Bool) :
    (mcCircuitPrecompAffine C φ).eval y = C.eval (fun i => (φ i).eval y) := by
  funext j
  unfold MCCircuit.eval mcCircuitPrecompAffine
  dsimp only
  rw [MCAffine.eval_bind]
  congr 1
  funext idx
  unfold precompEnv
  by_cases hlt : idx.val < n₁
  · simp only [hlt, ↓reduceDIte]
    rw [eval_precompEnv_lift (φ ⟨idx.val, hlt⟩) _ y (fun j => mcProgram_allWires_lt _ y j.val j.isLt)]
    have h1 := mcProgram_allWires_lt C.program (fun i => (φ i).eval y) idx.val hlt
    simpa using h1.symm
  · simp only [hlt, ↓reduceDIte, MCAffine.eval_var]
    have h1 := mcProgram_precompAffine_wires φ y C.program (idx.val - n₁) (by omega)
    have hidx : (⟨n₁ + (idx.val - n₁), by omega⟩ : Fin (n₁ + C.mcSize)) = idx :=
      Fin.ext (by dsimp; omega)
    rw [hidx] at h1
    exact h1

/-- **Unconditional Floor on the Mixed-Rational Hyperplane (`polyMulF2_5_mixedRat_mc_ge_10`):**
Every `MCCircuit 9 9` computing the Frobenius-collapsed restriction `y ↦ Mul₅(mixedRatParam 5 y)`
— and consequently every `MCCircuit 10 9` agreeing with `polyMulF2 5` on `{a₀ = b₀}` — requires
at least **`10` `AND` gates**! -/
theorem polyMulF2_5_mixedRat_mc_ge_10 (C : MCCircuit 9 9)
    (hC : ∀ y : Fin 9 → Bool, C.eval y = polyMulF2 5 (mixedRatParam 5 y)) :
    10 ≤ C.mcSize := by
  -- Swap `4`-bit and `5`-bit factors: `z = (A₄, B₅) ↦ y = (B₅, A₄)` so `Mul_{5,4}(y) = Mul_{4,5}(z)`.
  let φ : Fin 9 → MCAffine 9 := fun k =>
    if hlt : k.val < 5 then
      MCAffine.var ⟨4 + k.val, by omega⟩
    else
      MCAffine.var ⟨k.val - 5, by omega⟩
  let C1 : MCCircuit 9 9 := mcCircuitPrecompAffine C φ
  let frobVar : Fin 8 → MCAffine (9 + C.mcSize) := fun r =>
    if (r.val + 1) % 2 = 0 then
      MCAffine.var ⟨4 + (r.val + 1) / 2, by omega⟩
    else
      MCAffine.constForm false
  let C2 : MCCircuit 9 8 :=
    { mcSize := C.mcSize
      program := mcProgramPrecompAffine φ C.program
      outputs := fun r => ((C.outputs ⟨r.val + 1, by omega⟩).bind (precompEnv φ C.mcSize)).add (frobVar r) }
  have hC2 : ∀ z : Fin 9 → Bool, C2.eval z = polyMulF2Asym 4 5 z := by
    intro z
    funext r
    apply boolToZ2_inj_m5
    have h1 : C2.eval z r = xor (C1.eval z ⟨r.val + 1, by omega⟩)
        (if (r.val + 1) % 2 = 0 then z ⟨4 + (r.val + 1) / 2, by omega⟩ else false) := by
      change (((C.outputs ⟨r.val + 1, by omega⟩).bind (precompEnv φ C.mcSize)).add (frobVar r)).eval
          ((mcProgramPrecompAffine φ C.program).allWires z) = _
      rw [MCAffine.eval_add]
      congr 1
      dsimp only [frobVar]
      split_ifs
      · rw [MCAffine.eval_var]
        exact mcProgram_allWires_lt (mcProgramPrecompAffine φ C.program) z (4 + (r.val + 1) / 2) (by omega)
      · exact MCAffine.eval_constForm false _
    rw [h1, boolToZ2_xor]
    have hC1 : C1.eval z = polyMulF2 5 (mixedRatParam 5 (fun i => (φ i).eval z)) := by
      rw [eval_mcCircuitPrecompAffine, hC]
    rw [hC1]
    have hfrob := polyMulF2_frobenius_rational_orbit_collapse (n := 5) (by decide)
      (fun i => (φ i).eval z) ⟨r.val + 1, by omega⟩
    rw [hfrob]
    have hφA : ∀ j : Fin 5, (φ (Fin.castAdd 4 j)).eval z = z (Fin.natAdd 4 j) := fun j => by
      have hj : (Fin.castAdd 4 j).val < 5 := j.isLt
      simp only [φ, hj, ↓reduceDIte, MCAffine.eval_var]
      rfl
    have hφB : ∀ i : Fin 4, (φ (Fin.natAdd 5 i)).eval z = z (Fin.castAdd 5 i) := fun i => by
      have hi : ¬ (Fin.natAdd 5 i).val < 5 := by simp
      simp only [φ, hi, ↓reduceDIte, MCAffine.eval_var]
      congr 1; exact Fin.ext (by simp)
    have hlin : (if (r.val + 1) % 2 = 0 then
          boolToZ2 ((φ (Fin.castAdd 4 ⟨(r.val + 1) / 2, by omega⟩)).eval z) else 0) =
        boolToZ2 (if (r.val + 1) % 2 = 0 then z ⟨4 + (r.val + 1) / 2, by omega⟩ else false) := by
      split_ifs
      · rw [hφA]; rfl
      · rfl
    rw [hlin, add_comm, ← add_assoc, z2_add_self_m5, zero_add]
    have hpos : 0 < (⟨r.val + 1, by omega⟩ : Fin 9).val := by simp
    simp only [hpos, ↓reduceDIte, polyMulF2Asym, boolToZ2_z2ToBool]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hφA j, hφB i, mul_comm, add_comm j.val i.val]
    have hsub : (⟨r.val + 1, by omega⟩ : Fin 9).val - 1 = r.val := by simp
    simp [hsub]
  exact polyMulF2_45_mc_ge_10 C2 hC2

/-- Hyperplane-agreement form of `polyMulF2_5_mixedRat_mc_ge_10`: every `MCCircuit 10 9`
agreeing with `polyMulF2 5` on `{x | x 0 = x 5}` requires at least `10` `AND` gates. -/
theorem polyMulF2_5_mixedRat_hyperplane_mc_ge_10 (C : MCCircuit 10 9)
    (hC : ∀ x : Fin 10 → Bool, x ⟨0, by decide⟩ = x ⟨5, by decide⟩ → C.eval x = polyMulF2 5 x) :
    10 ≤ C.mcSize := by
  let ψ : Fin 10 → MCAffine 9 := fun k =>
    if hlt : k.val < 5 then
      MCAffine.var ⟨k.val, by omega⟩
    else if h0 : k.val = 5 then
      MCAffine.var ⟨0, by decide⟩
    else
      (MCAffine.var ⟨k.val - 5, by omega⟩).add (MCAffine.var ⟨5 + (k.val - 6), by omega⟩)
  have hψ : ∀ y : Fin 9 → Bool, (fun k => (ψ k).eval y) = mixedRatParam 5 y := by
    intro y; funext k
    unfold ψ mixedRatParam
    by_cases hlt : k.val < 5
    · simp [hlt]
    · by_cases h0 : k.val = 5
      · simp [h0]
      · simp only [hlt, h0, ↓reduceDIte, MCAffine.eval_add, MCAffine.eval_var]
        congr 1
  have hC' : ∀ y : Fin 9 → Bool, (mcCircuitPrecompAffine C ψ).eval y = polyMulF2 5 (mixedRatParam 5 y) := by
    intro y
    rw [eval_mcCircuitPrecompAffine, hψ y]
    exact hC (mixedRatParam 5 y) (mixedRatParam_on_hyperplane (n := 5) (by decide) y)
  exact polyMulF2_5_mixedRat_mc_ge_10 (mcCircuitPrecompAffine C ψ) hC'

/-! ### 2.3 Blind 2-Step Peeling No-Go Witness (`a₂ = b₂ = 0` in `9` `AND` Gates) -/

/-- Embed the 8 surviving variables `(a₀, a₁, a₃, a₄, b₀, b₁, b₃, b₄)` into `𝔽₂¹⁰` with `a₂ = b₂ = 0`. -/
def doubleHole5Embed (z : Fin 8 → Bool) : Fin 10 → Bool
  | ⟨0, _⟩ => z 0 | ⟨1, _⟩ => z 1 | ⟨2, _⟩ => false | ⟨3, _⟩ => z 2 | ⟨4, _⟩ => z 3
  | ⟨5, _⟩ => z 4 | ⟨6, _⟩ => z 5 | ⟨7, _⟩ => false | ⟨8, _⟩ => z 6 | ⟨9, _⟩ => z 7

/-- Symmetric 9-gate 2-level Karatsuba masks on `(a₀, a₁, a₃, a₄)` / `(b₀, b₁, b₃, b₄)`. -/
def doubleHole5U : Fin 9 → ℕ
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 8 | ⟨5, _⟩ => 12
  | ⟨6, _⟩ => 5 | ⟨7, _⟩ => 10 | ⟨8, _⟩ => 15

/-- Output gate-index lists for the 9-gate Karatsuba `Mul₅|_{a₂=0, b₂=0}` circuit. -/
def doubleHole5OutGates : Fin 9 → List (Fin 9)
  | ⟨0, _⟩ => [0]
  | ⟨1, _⟩ => [0, 1, 2]
  | ⟨2, _⟩ => [1]
  | ⟨3, _⟩ => [0, 3, 6]
  | ⟨4, _⟩ => [0, 1, 2, 3, 4, 5, 6, 7, 8]
  | ⟨5, _⟩ => [1, 4, 7]
  | ⟨6, _⟩ => [3]
  | ⟨7, _⟩ => [3, 4, 5]
  | ⟨8, _⟩ => [4]

/-- Explicit 9-`AND` 2-level Karatsuba `MCCircuit 8 9` computing `Mul₅|_{a₂=0, b₂=0}`. -/
def polyMulF2_5_doubleHole_circuit : MCCircuit 8 9 where
  mcSize := 9
  program := mkBilinearProg 4 4
    (fun k => if h : k < 9 then doubleHole5U ⟨k, h⟩ else 0)
    (fun k => if h : k < 9 then doubleHole5U ⟨k, h⟩ else 0) 9
  outputs := fun r => affineOfGates 8 (doubleHole5OutGates r)

private def dhDeg : Fin 4 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 4

private theorem doubleHole5_bilinear_check :
    ∀ (r : Fin 9) (i j : Fin 4),
      ((doubleHole5OutGates r).map (fun g =>
        if (doubleHole5U g).testBit i.val && (doubleHole5U g).testBit j.val then (1 : ZMod 2) else 0)).sum =
      if dhDeg i + dhDeg j = r.val then (1 : ZMod 2) else 0 := by
  decide +kernel

private theorem doubleHole5_nodup : ∀ r : Fin 9, (doubleHole5OutGates r).Nodup := by decide +kernel

/-- **Blind 2-Step Peeling No-Go Witness (`polyMulF2_5_doubleHole_mc_le_9`):**
Setting `a₂ = b₂ = 0` inside `Mul₅` drops multiplicative complexity to `≤ 9` via 2-level
Karatsuba (`polyMulF2_5_doubleHole_circuit`), proving that naive 2-variable peeling is capped
at `2 + 9 = 11 < 12`. -/
theorem polyMulF2_5_doubleHole_mc_le_9 :
    ∃ C : MCCircuit 8 9, C.mcSize ≤ 9 ∧
      ∀ z : Fin 8 → Bool, C.eval z = polyMulF2 5 (doubleHole5Embed z) := by
  refine ⟨polyMulF2_5_doubleHole_circuit, le_rfl, fun z => funext fun r => ?_⟩
  apply boolToZ2_inj_m5
  let uFn : ℕ → ℕ := fun k => if h : k < 9 then doubleHole5U ⟨k, h⟩ else 0
  let P : MCProgram (4 + 4) 9 := mkBilinearProg 4 4 uFn uFn 9
  have hgate : ∀ g : Fin 9,
      boolToZ2 (P.allWires z ⟨8 + g.val, by omega⟩) =
      (∑ i : Fin 4, if (doubleHole5U g).testBit i.val then boolToZ2 (z (Fin.castAdd 4 i)) else 0) *
      (∑ j : Fin 4, if (doubleHole5U g).testBit j.val then boolToZ2 (z (Fin.natAdd 4 j)) else 0) := by
    intro g
    have hg := mkBilinearProg_allWires_gate 4 4 uFn uFn z 9 g.val g.isLt
    simpa only [uFn, g.isLt, ↓reduceDIte] using hg
  have hout : boolToZ2 (polyMulF2_5_doubleHole_circuit.eval z r) =
      ((doubleHole5OutGates r).map (fun g => boolToZ2 (P.allWires z ⟨8 + g.val, by omega⟩))).sum :=
    eval_affineOfGates (w := 8 + 9) 8 (by omega) (doubleHole5OutGates r) (doubleHole5_nodup r)
      (P.allWires z)
  rw [hout]
  have hmap : ∀ (l : List (Fin 9)),
      (l.map (fun g => boolToZ2 (P.allWires z ⟨8 + g.val, by omega⟩))).sum =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (l.map (fun g => if (doubleHole5U g).testBit i.val && (doubleHole5U g).testBit j.val then (1 : ZMod 2) else 0)).sum *
        (boolToZ2 (z (Fin.castAdd 4 i)) * boolToZ2 (z (Fin.natAdd 4 j))) := by
    intro l
    induction l with
    | nil => simp
    | cons g gs ih =>
        rw [List.map_cons, List.sum_cons, ih, hgate g]
        have hterm :
            (∑ i : Fin 4, if (doubleHole5U g).testBit i.val then boolToZ2 (z (Fin.castAdd 4 i)) else 0) *
            (∑ j : Fin 4, if (doubleHole5U g).testBit j.val then boolToZ2 (z (Fin.natAdd 4 j)) else 0) =
            ∑ i : Fin 4, ∑ j : Fin 4,
              (if (doubleHole5U g).testBit i.val && (doubleHole5U g).testBit j.val then (1 : ZMod 2) else 0) *
              (boolToZ2 (z (Fin.castAdd 4 i)) * boolToZ2 (z (Fin.natAdd 4 j))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases (doubleHole5U g).testBit i.val <;> cases (doubleHole5U g).testBit j.val <;> simp
        rw [hterm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [List.map_cons, List.sum_cons, add_mul]
  rw [hmap]
  simp_rw [doubleHole5_bilinear_check r]
  simp only [polyMulF2, boolToZ2_z2ToBool]
  have hsum5 : ∀ (f : Fin 5 → ZMod 2), f 2 = 0 →
      (∑ i : Fin 5, f i) = ∑ i : Fin 4, f ⟨dhDeg i, by fin_cases i <;> decide⟩ := fun f hf2 => by
    rw [Fin.sum_univ_five, Fin.sum_univ_four, hf2]
    simp [dhDeg]
  rw [hsum5]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum5]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hA : doubleHole5Embed z (Fin.castAdd 5 (⟨dhDeg i, by fin_cases i <;> decide⟩ : Fin 5)) = z (Fin.castAdd 4 i) := by
        fin_cases i <;> rfl
      have hB : doubleHole5Embed z (Fin.natAdd 5 (⟨dhDeg j, by fin_cases j <;> decide⟩ : Fin 5)) = z (Fin.natAdd 4 j) := by
        fin_cases j <;> rfl
      rw [hA, hB]
      split_ifs <;> simp
    · simp [doubleHole5Embed, boolToZ2]
  · refine Finset.sum_eq_zero fun j _ => ?_
    simp [doubleHole5Embed, boolToZ2]

/-! ## Section 3: Elementary `det_ℤ(M_t) = ±1` Exponential `HC_n / Det_n` Row-Cut Rank Over EVERY Field `𝔽` -/

/-! ### 3.1 Single-Cycle Permutations, 1-Step Splicing, & The 5-Line Block Identity `det_R(M_m)² = 1` -/

/-- A permutation `σ : Equiv.Perm (Fin t)` (`t ≥ 1`) is a single `t`-cycle iff the orbit map
`k ↦ (σ ^ k) 0` is bijective on `Fin t`. -/
def IsSingleCycle {t : ℕ} (ht : 0 < t) (σ : Equiv.Perm (Fin t)) : Prop :=
  Function.Bijective (fun k : Fin t => (σ ^ k.val) ⟨0, ht⟩)

/-- Type-polymorphic single-cycle predicate on any finite type `α`: every vertex has a full
orbit of length `|α|`. -/
private def IsSingleCycleOn {α : Type*} [Fintype α] (σ : Equiv.Perm α) : Prop :=
  ∀ a : α, Function.Bijective (fun k : Fin (Fintype.card α) => (σ ^ k.val) a)

private theorem isSingleCycleOn_of_single {α : Type*} [Fintype α] {σ : Equiv.Perm α} {a₀ : α}
    (hbij : Function.Bijective (fun k : Fin (Fintype.card α) => (σ ^ k.val) a₀)) :
    IsSingleCycleOn σ := by
  set t := Fintype.card α
  have ht : 0 < t := Fintype.card_pos_iff.mpr ⟨a₀⟩
  have hpow_a0 : (σ ^ t) a₀ = a₀ := by
    obtain ⟨k, hk⟩ := hbij.2 ((σ ^ t) a₀)
    have hkeq0 : k.val = 0 := by
      by_contra hne
      have hpos : 0 < k.val := Nat.pos_of_ne_zero hne
      have hlt : t - k.val < t := by omega
      have hsame : (σ ^ (t - k.val)) a₀ = a₀ := by
        have h1 : (σ ^ k.val) ((σ ^ (t - k.val)) a₀) = (σ ^ k.val) a₀ := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, show k.val + (t - k.val) = t by omega, ← hk]
        exact (σ ^ k.val).injective h1
      have hinj := hbij.1 (show (fun j : Fin t => (σ ^ j.val) a₀) ⟨t - k.val, hlt⟩ =
          (fun j : Fin t => (σ ^ j.val) a₀) ⟨0, ht⟩ by simpa using hsame)
      have hval := congrArg Fin.val hinj
      dsimp only at hval
      omega
    have hk0 : k = ⟨0, ht⟩ := Fin.ext hkeq0
    rw [hk0] at hk
    simpa using hk.symm
  have hpow_one : σ ^ t = 1 := by
    ext x
    obtain ⟨j, rfl⟩ := hbij.2 x
    rw [Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add,
      Equiv.Perm.mul_apply, hpow_a0]
  have hpow_mod : ∀ m : ℕ, σ ^ m = σ ^ (m % t) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m t]
    rw [pow_add, pow_mul, hpow_one, one_pow, one_mul]
  intro a
  obtain ⟨j, rfl⟩ := hbij.2 a
  let shift : Fin t ≃ Fin t :=
    { toFun := fun k => ⟨(k.val + j.val) % t, Nat.mod_lt _ ht⟩
      invFun := fun k => ⟨(k.val + (t - j.val)) % t, Nat.mod_lt _ ht⟩
      left_inv := fun k => Fin.ext (by
        dsimp only
        rw [Nat.mod_add_mod, show k.val + j.val + (t - j.val) = k.val + t by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt])
      right_inv := fun k => Fin.ext (by
        dsimp only
        rw [Nat.mod_add_mod, show k.val + (t - j.val) + j.val = k.val + t by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]) }
  have hcomp : (fun k : Fin t => (σ ^ k.val) ((σ ^ j.val) a₀)) =
      (fun k : Fin t => (σ ^ k.val) a₀) ∘ shift := by
    funext k
    simp only [Function.comp_apply, shift, Equiv.coe_fn_mk, ← Equiv.Perm.mul_apply, ← pow_add]
    rw [hpow_mod]
  rw [hcomp]
  exact hbij.comp shift.bijective

private theorem isSingleCycle_iff_on {t : ℕ} (ht : 0 < t) (σ : Equiv.Perm (Fin t)) :
    IsSingleCycle ht σ ↔ IsSingleCycleOn σ := by
  constructor
  · intro h
    have hbij : Function.Bijective (fun k : Fin (Fintype.card (Fin t)) => (σ ^ k.val) ⟨0, ht⟩) := by
      rw [Fintype.card_fin]; exact h
    exact isSingleCycleOn_of_single hbij
  · intro h
    have hbij := h ⟨0, ht⟩
    rw [Fintype.card_fin] at hbij
    exact hbij

private theorem isSingleCycleOn_permCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (σ : Equiv.Perm α) :
    IsSingleCycleOn (e.permCongr σ) ↔ IsSingleCycleOn σ := by
  have hcard : Fintype.card β = Fintype.card α := Fintype.card_congr e.symm
  have hpow : ∀ (k : ℕ) (b : β), ((e.permCongr σ) ^ k) b = e ((σ ^ k) (e.symm b)) := by
    intro k b
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.permCongr_apply, Equiv.symm_apply_apply,
          pow_succ', Equiv.Perm.mul_apply]
  constructor
  · intro h a
    have hb := h (e a)
    let eFin : Fin (Fintype.card α) ≃ Fin (Fintype.card β) := finCongr hcard.symm
    have hcomp : (fun k : Fin (Fintype.card α) => (σ ^ k.val) a) =
        e.symm ∘ (fun k : Fin (Fintype.card β) => ((e.permCongr σ) ^ k.val) (e a)) ∘ eFin := by
      funext k
      simp only [Function.comp_apply, eFin, finCongr_apply, Fin.val_cast, hpow,
        Equiv.symm_apply_apply]
    rw [hcomp]
    exact e.symm.bijective.comp (hb.comp eFin.bijective)
  · intro h b
    have ha := h (e.symm b)
    let eFin : Fin (Fintype.card β) ≃ Fin (Fintype.card α) := finCongr hcard
    have hcomp : (fun k : Fin (Fintype.card β) => ((e.permCongr σ) ^ k.val) b) =
        e ∘ (fun k : Fin (Fintype.card α) => (σ ^ k.val) (e.symm b)) ∘ eFin := by
      funext k
      simp only [Function.comp_apply, eFin, finCongr_apply, Fin.val_cast, hpow]
    rw [hcomp]
    exact e.bijective.comp (ha.comp eFin.bijective)

private theorem isSingleCycleOn_conj {α : Type*} [Fintype α] (γ σ : Equiv.Perm α) :
    IsSingleCycleOn (γ * σ * γ⁻¹) ↔ IsSingleCycleOn σ := by
  have h : γ * σ * γ⁻¹ = γ.permCongr σ := by
    ext x; simp
  rw [h]
  exact isSingleCycleOn_permCongr γ σ

private theorem isSingleCycle_mul_comm {t : ℕ} (ht : 0 < t) (α β : Equiv.Perm (Fin t)) :
    IsSingleCycle ht (α * β) ↔ IsSingleCycle ht (β * α) := by
  rw [isSingleCycle_iff_on ht, isSingleCycle_iff_on ht]
  have h : β * α = α⁻¹ * (α * β) * (α⁻¹)⁻¹ := by group
  rw [h, isSingleCycleOn_conj]

/-- Splice one new vertex `none : Option α` right before `y : α` (into the edge `σ⁻¹ y → y`). -/
private def splicePerm {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (y : α) :
    Equiv.Perm (Option α) :=
  Equiv.swap (some y) none * Equiv.optionCongr σ

/-- **Universal 1-Step Splice Equivalence (`isSingleCycleOn_splicePerm`):**
Splicing a new vertex into any edge of `σ` preserves the single-cycle property identically! -/
private theorem isSingleCycleOn_splicePerm {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (σ : Equiv.Perm α) (y : α) :
    IsSingleCycleOn (splicePerm σ y) ↔ IsSingleCycleOn σ := by
  set n := Fintype.card α
  have hn : 0 < n := Fintype.card_pos
  set π : Equiv.Perm (Option α) := splicePerm σ y
  have hπ_none : π none = some y := by
    simp [π, splicePerm]
  have hπ_some : ∀ x : α, π (some x) = if σ x = y then none else some (σ x) := fun x => by
    simp only [π, splicePerm, Equiv.Perm.mul_apply, Equiv.optionCongr_apply, Option.map_some]
    by_cases hxy : σ x = y
    · simp [hxy]
    · have hne1 : some (σ x) ≠ some y := fun h => hxy (Option.some.inj h)
      have hne2 : some (σ x) ≠ (none : Option α) := Option.some_ne_none _
      simp [hxy, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  constructor
  · intro hπ
    have hbij := hπ none
    have hcard : Fintype.card (Option α) = n + 1 := Fintype.card_option
    have hne_none : ∀ k : ℕ, 0 < k → k ≤ n → (π ^ k) none ≠ none := by
      intro k hk1 hkn heq
      have h1 : (⟨k, by omega⟩ : Fin (Fintype.card (Option α))) = ⟨0, by omega⟩ :=
        hbij.1 (by simpa using heq)
      have hval := congrArg Fin.val h1
      dsimp only at hval
      omega
    have horb : ∀ k : ℕ, k < n → (π ^ (k + 1)) none = some ((σ ^ k) y) := by
      intro k
      induction k with
      | zero => intro _; simpa using hπ_none
      | succ k ih =>
          intro hk
          rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hπ_some]
          have hne : σ ((σ ^ k) y) ≠ y := by
            intro heq
            have hnext : (π ^ (k + 2)) none = none := by
              rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hπ_some]
              simp only [heq, ↓reduceIte]
            exact hne_none (k + 2) (by omega) (by omega) hnext
          simp only [hne, ↓reduceIte]
          rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hinj : Function.Injective (fun k : Fin n => (σ ^ k.val) y) := by
      intro k₁ k₂ heq
      dsimp only at heq
      have h1 : (π ^ (k₁.val + 1)) none = (π ^ (k₂.val + 1)) none := by
        rw [horb k₁.val k₁.isLt, horb k₂.val k₂.isLt, heq]
      have h2 : (⟨k₁.val + 1, by omega⟩ : Fin (Fintype.card (Option α))) = ⟨k₂.val + 1, by omega⟩ :=
        hbij.1 h1
      exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega)
    exact isSingleCycleOn_of_single ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩)
  · intro hσ
    have hbij := hσ y
    have hcard : Fintype.card (Option α) = n + 1 := Fintype.card_option
    have horb : ∀ k : ℕ, k < n → (π ^ (k + 1)) none = some ((σ ^ k) y) := by
      intro k
      induction k with
      | zero => intro _; simpa using hπ_none
      | succ k ih =>
          intro hk
          rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hπ_some]
          have hne : σ ((σ ^ k) y) ≠ y := by
            intro heq
            have h1 : (⟨k + 1, hk⟩ : Fin n) = ⟨0, hn⟩ := hbij.1 (by
              simpa [pow_succ', Equiv.Perm.mul_apply] using heq)
            have hval := congrArg Fin.val h1
            dsimp only at hval
            omega
          simp only [hne, ↓reduceIte]
          rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hinj : Function.Injective (fun k : Fin (Fintype.card (Option α)) => (π ^ k.val) none) := by
      intro k₁ k₂ heq
      dsimp only at heq
      by_cases h1 : k₁.val = 0 <;> by_cases h2 : k₂.val = 0
      · exact Fin.ext (by omega)
      · have hlt2 : k₂.val - 1 < n := by omega
        have hk2 : k₂.val = (k₂.val - 1) + 1 := by omega
        rw [h1, hk2, pow_zero, Equiv.Perm.one_apply, horb (k₂.val - 1) hlt2] at heq
        exact absurd heq.symm (Option.some_ne_none _)
      · have hlt1 : k₁.val - 1 < n := by omega
        have hk1 : k₁.val = (k₁.val - 1) + 1 := by omega
        rw [h2, hk1, pow_zero, Equiv.Perm.one_apply, horb (k₁.val - 1) hlt1] at heq
        exact absurd heq (Option.some_ne_none _)
      · have hlt1 : k₁.val - 1 < n := by omega
        have hlt2 : k₂.val - 1 < n := by omega
        have hk1 : k₁.val = (k₁.val - 1) + 1 := by omega
        have hk2 : k₂.val = (k₂.val - 1) + 1 := by omega
        rw [hk1, hk2, horb (k₁.val - 1) hlt1, horb (k₂.val - 1) hlt2] at heq
        have hs := Option.some.inj heq
        have hfin : (⟨k₁.val - 1, hlt1⟩ : Fin n) = ⟨k₂.val - 1, hlt2⟩ := hbij.1 hs
        exact Fin.ext (by have := congrArg Fin.val hfin; dsimp only at this; omega)
    exact isSingleCycleOn_of_single ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩)

/-- Canonical embedding `S_t ↪ S_{t+1}` fixing `Fin.last t`. -/
def permEmbed {t : ℕ} : Equiv.Perm (Fin t) →* Equiv.Perm (Fin (t + 1)) where
  toFun σ :=
    { toFun := fun i => if h : i.val < t then ⟨(σ ⟨i.val, h⟩).val, by omega⟩ else i
      invFun := fun i => if h : i.val < t then ⟨(σ⁻¹ ⟨i.val, h⟩).val, by omega⟩ else i
      left_inv := fun i => by
        by_cases h : i.val < t
        · simp only [h, ↓reduceDIte, (σ ⟨i.val, h⟩).isLt]
          exact Fin.ext (by simp)
        · simp [h]
      right_inv := fun i => by
        by_cases h : i.val < t
        · simp only [h, ↓reduceDIte, (σ⁻¹ ⟨i.val, h⟩).isLt]
          exact Fin.ext (by simp)
        · simp [h] }
  map_one' := by
    ext i
    by_cases h : i.val < t <;> simp
  map_mul' σ τ := by
    ext i
    by_cases h : i.val < t
    · simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, h, ↓reduceDIte, (τ ⟨i.val, h⟩).isLt]
    · simp [h]

private theorem not_isSingleCycle_permEmbed {t : ℕ} (ht : 0 < t) (σ : Equiv.Perm (Fin t)) :
    ¬ IsSingleCycle (Nat.succ_pos t) (permEmbed σ) := by
  intro hcyc
  have hlt : ∀ k : ℕ, ((permEmbed σ ^ k) ⟨0, Nat.succ_pos t⟩).val < t := by
    intro k
    induction k with
    | zero => simpa using ht
    | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        change (if h : ((permEmbed σ ^ k) ⟨0, Nat.succ_pos t⟩).val < t then
          (⟨(σ ⟨_, h⟩).val, by omega⟩ : Fin (t + 1)) else _).val < t
        simp only [ih, ↓reduceDIte]
        exact (σ ⟨_, ih⟩).isLt
  obtain ⟨k, hk⟩ := hcyc.2 (Fin.last t)
  dsimp only at hk
  have h1 := hlt k.val
  rw [hk] at h1
  simp at h1

private theorem isSingleCycle_swap_mul_permEmbed {t : ℕ} (ht : 0 < t) (σ : Equiv.Perm (Fin t)) :
    IsSingleCycle (Nat.succ_pos t)
      (Equiv.swap (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)) (Fin.last t) * permEmbed σ) ↔
    IsSingleCycle ht σ := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let e : Option (Fin t) ≃ Fin (t + 1) :=
    { toFun := fun o => match o with | none => Fin.last t | some i => i.castSucc
      invFun := fun i => if h : i.val < t then some ⟨i.val, h⟩ else none
      left_inv := fun o => by cases o with | none => simp | some i => simp [i.isLt]
      right_inv := fun i => by
        by_cases h : i.val < t
        · simp [h]
        · simp [h]; exact Fin.ext (by simp; omega) }
  have hconj : e.permCongr (splicePerm σ ⟨0, ht⟩) =
      Equiv.swap (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)) (Fin.last t) * permEmbed σ := by
    ext i
    rw [Equiv.permCongr_apply, Equiv.Perm.mul_apply]
    by_cases h : i.val < t
    · have he1 : e.symm i = some ⟨i.val, h⟩ := by simp [e, h]
      rw [he1]
      simp only [splicePerm, permEmbed, Equiv.Perm.mul_apply, Equiv.optionCongr_apply,
        Option.map_some, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, h, ↓reduceDIte]
      by_cases h0 : σ ⟨i.val, h⟩ = ⟨0, ht⟩
      · have hcast : (⟨(σ ⟨i.val, h⟩).val, by omega⟩ : Fin (t + 1)) = ⟨0, Nat.succ_pos t⟩ :=
          Fin.ext (by simp [h0])
        rw [hcast, h0]; simp [e]
      · have hne1 : some (σ ⟨i.val, h⟩) ≠ some ⟨0, ht⟩ := fun he => h0 (Option.some.inj he)
        have hne2 : some (σ ⟨i.val, h⟩) ≠ (none : Option (Fin t)) := Option.some_ne_none _
        have hne1' : (⟨(σ ⟨i.val, h⟩).val, by omega⟩ : Fin (t + 1)) ≠ ⟨0, Nat.succ_pos t⟩ :=
          fun he => h0 (Fin.ext (by have := congrArg Fin.val he; simpa using this))
        have hne2' : (⟨(σ ⟨i.val, h⟩).val, by omega⟩ : Fin (t + 1)) ≠ Fin.last t := by
          intro he
          have hv := congrArg Fin.val he
          have := (σ ⟨i.val, h⟩).isLt
          simp at hv; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hne1' hne2']
        rfl
    · have hilast : i = Fin.last t := Fin.ext (by simp; omega)
      subst hilast
      have he1 : e.symm (Fin.last t) = none := by simp [e]
      have hpe : permEmbed σ (Fin.last t) = Fin.last t := by
        change (if h : (Fin.last t).val < t then _ else Fin.last t) = Fin.last t
        simp
      rw [he1, hpe]
      simp [splicePerm, e]
  rw [isSingleCycle_iff_on (Nat.succ_pos t), isSingleCycle_iff_on ht, ← hconj,
    isSingleCycleOn_permCongr, isSingleCycleOn_splicePerm]

theorem card_pow2Idx : ∀ m : ℕ, Fintype.card (Pow2Idx m) = 2 ^ m
  | 0 => rfl
  | m + 1 => by
      change Fintype.card (Pow2Idx m ⊕ Pow2Idx m) = 2 ^ (m + 1)
      rw [Fintype.card_sum, card_pow2Idx m, pow_succ, mul_two]

/-- The `t! × t!` single-cycle pairing matrix `A_t[σ, π] = 1[σ · π is a single t-cycle]` over
any ring/field `R`. -/
noncomputable def cyclePairMat (R : Type*) [Zero R] [One R] (t : ℕ) (ht : 0 < t) :
    Matrix (Equiv.Perm (Fin t)) (Equiv.Perm (Fin t)) R :=
  fun σ π => by
    classical
    exact if IsSingleCycle ht (σ * π) then 1 else 0

/-- Inductive `2 ^ m`-element permutation basis `ℬ_{m+1} ⊂ S_{m+1}`:
`ℬ_1 = {1}`, `ℬ_{m+2} = ι(ℬ_{m+1}) ⊔ ((0, m+1) · ι(ℬ_{m+1}))`. -/
def cycleBasisSucc : (m : ℕ) → Pow2Idx m → Equiv.Perm (Fin (m + 1))
  | 0, () => 1
  | m + 1, Sum.inl i => permEmbed (cycleBasisSucc m i)
  | m + 1, Sum.inr i =>
      Equiv.swap (⟨0, Nat.succ_pos (m + 1)⟩ : Fin (m + 2)) (Fin.last (m + 1)) *
        permEmbed (cycleBasisSucc m i)

/-- The `2 ^ m × 2 ^ m` principal submatrix `M_{m+1}` of `cyclePairMat R (m + 1)` indexed by
`cycleBasisSucc m`. -/
noncomputable def cycleSubmatrix (R : Type*) [Zero R] [One R] (m : ℕ) :
    Matrix (Pow2Idx m) (Pow2Idx m) R :=
  (cyclePairMat R (m + 1) (Nat.succ_pos m)).submatrix (cycleBasisSucc m) (cycleBasisSucc m)

private theorem cycleSubmatrix_succ_eq_fromBlocks (R : Type*) [Zero R] [One R] (m : ℕ) :
    cycleSubmatrix R (m + 1) =
      Matrix.fromBlocks (0 : Matrix (Pow2Idx m) (Pow2Idx m) R)
        (cycleSubmatrix R m) (cycleSubmatrix R m)
        (fun i j => cycleSubmatrix R (m + 1) (Sum.inr i) (Sum.inr j)) := by
  ext x y
  classical
  rcases x with i | i <;> rcases y with j | j
  · -- Top-left block: `permEmbed(σ_i) * permEmbed(σ_j) = permEmbed(σ_i * σ_j)` is NEVER a single cycle!
    simp only [cycleSubmatrix, cyclePairMat, Matrix.submatrix_apply, cycleBasisSucc,
      Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Matrix.zero_apply, ← map_mul]
    simp only [not_isSingleCycle_permEmbed (Nat.succ_pos m) _, ↓reduceIte]
  · -- Top-right block: `permEmbed(σ_i) * (τ * permEmbed(σ_j))` is single cycle iff `σ_i * σ_j` is!
    simp only [cycleSubmatrix, cyclePairMat, Matrix.submatrix_apply, cycleBasisSucc,
      Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    have hiff :
        IsSingleCycle (Nat.succ_pos (m + 1))
          (permEmbed (cycleBasisSucc m i) *
            (Equiv.swap (⟨0, Nat.succ_pos (m + 1)⟩ : Fin (m + 2)) (Fin.last (m + 1)) *
              permEmbed (cycleBasisSucc m j))) ↔
        IsSingleCycle (Nat.succ_pos m) (cycleBasisSucc m i * cycleBasisSucc m j) := by
      rw [isSingleCycle_mul_comm (Nat.succ_pos (m + 1)), mul_assoc, ← map_mul,
        isSingleCycle_swap_mul_permEmbed (Nat.succ_pos m), isSingleCycle_mul_comm (Nat.succ_pos m)]
    by_cases h : IsSingleCycle (Nat.succ_pos m) (cycleBasisSucc m i * cycleBasisSucc m j)
    · simp only [hiff.mpr h, h, ↓reduceIte]
    · simp only [show ¬ IsSingleCycle (Nat.succ_pos (m + 1)) _ from fun h' => h (hiff.mp h'), h, ↓reduceIte]
  · -- Bottom-left block: `(τ * permEmbed(σ_i)) * permEmbed(σ_j) = τ * permEmbed(σ_i * σ_j)`!
    simp only [cycleSubmatrix, cyclePairMat, Matrix.submatrix_apply, cycleBasisSucc,
      Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, mul_assoc, ← map_mul]
    have hiff := isSingleCycle_swap_mul_permEmbed (Nat.succ_pos m)
      (cycleBasisSucc m i * cycleBasisSucc m j)
    by_cases h : IsSingleCycle (Nat.succ_pos m) (cycleBasisSucc m i * cycleBasisSucc m j)
    · simp only [hiff.mpr h, h, ↓reduceIte]
    · simp only [show ¬ IsSingleCycle (Nat.succ_pos (m + 1)) _ from fun h' => h (hiff.mp h'), h, ↓reduceIte]
  · -- Bottom-right block: `D` (exact identity).
    rfl

/-- **5-Line Elementary Unimodularity Theorem (`cycleSubmatrix_det_sq_eq_one`):**
Over EVERY commutative ring `R`, `(cycleSubmatrix R m).det ^ 2 = 1`!
Proof: `M_{m+1} = [[0, M_m], [M_m, D]]` becomes `[[M_m, D], [0, M_m]]` after swapping row blocks,
whose determinant is `(M_m.det) ^ 2` by `Matrix.det_fromBlocks_zero₂₁`! -/
theorem cycleSubmatrix_det_sq_eq_one (R : Type*) [CommRing R] :
    ∀ m : ℕ, (cycleSubmatrix R m).det ^ 2 = 1
  | 0 => by
      have h1 : cycleSubmatrix R 0 = 1 := by
        ext ⟨⟩ ⟨⟩
        classical
        simp only [cycleSubmatrix, cyclePairMat, Matrix.submatrix_apply, cycleBasisSucc, mul_one,
          Matrix.one_apply_eq]
        have hcyc : IsSingleCycle (Nat.succ_pos 0) (1 : Equiv.Perm (Fin 1)) := by
          refine ⟨fun a b _ => Subsingleton.elim a b, fun a => ⟨⟨0, by decide⟩, Subsingleton.elim _ a⟩⟩
        simp only [hcyc, ↓reduceIte]
      rw [h1, Matrix.det_one, one_pow]
  | m + 1 => by
      let M := cycleSubmatrix R m
      let D : Matrix (Pow2Idx m) (Pow2Idx m) R :=
        fun i j => cycleSubmatrix R (m + 1) (Sum.inr i) (Sum.inr j)
      have hblk : cycleSubmatrix R (m + 1) = Matrix.fromBlocks 0 M M D :=
        cycleSubmatrix_succ_eq_fromBlocks R m
      let e : Equiv.Perm (Pow2Idx m ⊕ Pow2Idx m) := Equiv.sumComm (Pow2Idx m) (Pow2Idx m)
      have hswap : (cycleSubmatrix R (m + 1)).submatrix e id = Matrix.fromBlocks M D 0 M := by
        rw [hblk]
        ext x y
        rcases x with i | i <;> rcases y with j | j <;> simp [e, Matrix.submatrix_apply]
      have hdet : ((Equiv.Perm.sign e : ℤ) : R) * (cycleSubmatrix R (m + 1)).det = M.det * M.det := by
        have h1 := Matrix.det_permute e (cycleSubmatrix R (m + 1))
        rw [hswap, Matrix.det_fromBlocks_zero₂₁] at h1
        simpa [Units.smul_def] using h1.symm
      have hsgn_sq : (((Equiv.Perm.sign e : ℤ) : R)) ^ 2 = 1 := by
        have hz : ((Equiv.Perm.sign e : ℤ)) ^ 2 = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]
        rw [← Int.cast_pow, hz, Int.cast_one]
      calc (cycleSubmatrix R (m + 1)).det ^ 2
          = (((Equiv.Perm.sign e : ℤ) : R) ^ 2) * (cycleSubmatrix R (m + 1)).det ^ 2 := by
              rw [hsgn_sq, one_mul]
        _ = (((Equiv.Perm.sign e : ℤ) : R) * (cycleSubmatrix R (m + 1)).det) ^ 2 := by ring
        _ = (M.det * M.det) ^ 2 := by rw [hdet]
        _ = (M.det ^ 2) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [cycleSubmatrix_det_sq_eq_one R m]
        _ = 1 := one_pow 2

/-- **Integer Unimodularity (`cycleSubmatrix_int_det_eq_pm_one`):**
Over `ℤ`, `det_ℤ(M_{m+1}) = ±1` for every `m : ℕ`! -/
theorem cycleSubmatrix_int_det_eq_pm_one (m : ℕ) :
    (cycleSubmatrix ℤ m).det = 1 ∨ (cycleSubmatrix ℤ m).det = -1 :=
  sq_eq_one_iff.mp (cycleSubmatrix_det_sq_eq_one ℤ m)

/-- **Universal Non-Singularity Over Every Field `𝔽` (`cycleSubmatrix_det_ne_zero`):**
`det_F(M_{m+1}) ≠ 0` over EVERY field `F` (every characteristic `p = 2, 3, 5, ..., 0`!). -/
theorem cycleSubmatrix_det_ne_zero (F : Type*) [Field F] (m : ℕ) :
    (cycleSubmatrix F m).det ≠ 0 := by
  intro h0
  have h1 := cycleSubmatrix_det_sq_eq_one F m
  rw [h0, zero_pow (by decide)] at h1
  exact zero_ne_one h1

/-- **Universal Exponential Cycle-Pairing Rank (`cyclePairMat_rank_ge_two_pow_every_field`):**
Over EVERY field `F` (including `ZMod 2`, `ZMod p`, `ℚ`, `ℝ`, `ℂ`), for every `t ≥ 1`:
`2 ^ (t - 1) ≤ Matrix.rank (cyclePairMat F t ht)`! -/
theorem cyclePairMat_rank_ge_two_pow_every_field (F : Type*) [Field F] {t : ℕ} (ht : 0 < t) :
    2 ^ (t - 1) ≤ Matrix.rank (cyclePairMat F t ht) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  have hsub : Matrix.rank (cycleSubmatrix F m) ≤ Matrix.rank (cyclePairMat F (m + 1) ht) :=
    Matrix.rank_submatrix_le (cyclePairMat F (m + 1) ht) (cycleBasisSucc m) (cycleBasisSucc m)
  have hfull : Matrix.rank (cycleSubmatrix F m) = Fintype.card (Pow2Idx m) :=
    Matrix.rank_of_det_ne_zero (cycleSubmatrix_det_ne_zero F m)
  rw [hfull, card_pow2Idx] at hsub
  simpa using hsub

/-! ### 3.2 `HC_n` vs `Det_n` Row-Cut Communication Matrices Over EVERY Field `𝔽` -/

/-- Assemble a top-half row assignment `f : Fin (n / 2) → Fin n` and a bottom-half row assignment
`g : Fin (n - n / 2) → Fin n` into a function `Fin n → Fin n`. -/
def combineRowAssign {n : ℕ} (f : Fin (n / 2) → Fin n) (g : Fin (n - n / 2) → Fin n) :
    Fin n → Fin n := fun i =>
  if h : i.val < n / 2 then f ⟨i.val, h⟩ else g ⟨i.val - n / 2, by omega⟩

/-- The `(n / 2 | n - n / 2)` row-cut communication matrix of the Hamiltonian-cycle polynomial
`HC_n(X) = ∑_{π single n-cycle} ∏_i X_{i, π(i)}` over any ring/field `R`. -/
noncomputable def hcRowCutMat (R : Type*) [Zero R] [One R] (n : ℕ) (hn : 0 < n) :
    Matrix (Fin (n / 2) → Fin n) (Fin (n - n / 2) → Fin n) R :=
  fun f g => by
    classical
    exact if hbij : Function.Bijective (combineRowAssign f g) then
      if IsSingleCycle hn (Equiv.ofBijective (combineRowAssign f g) hbij) then 1 else 0
    else 0

/-- The `(n / 2 | n - n / 2)` row-cut communication matrix of the determinant polynomial
`Det_n(X) = ∑_{π ∈ S_n} sgn(π) ∏_i X_{i, π(i)}` over any commutative ring/field `R`. -/
noncomputable def detRowCutMat (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin (n / 2) → Fin n) (Fin (n - n / 2) → Fin n) R :=
  fun f g => by
    classical
    exact if hbij : Function.Bijective (combineRowAssign f g) then
      ((Equiv.Perm.sign (Equiv.ofBijective (combineRowAssign f g) hbij) : ℤ) : R)
    else 0

/-! #### 3.2A `Det_n` Upper Bound: `rank_F(Det_n) ≤ C(n, n / 2)` Over EVERY Field `𝔽` -/

private noncomputable def shufflePerm {n : ℕ} (S : Finset (Fin n)) (hS : S.card = n / 2) :
    Equiv.Perm (Fin n) :=
  let hSc : Sᶜ.card = n - n / 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  let e1 : Fin (n / 2) ↪o Fin n := S.orderEmbOfFin hS
  let e2 : Fin (n - n / 2) ↪o Fin n := Sᶜ.orderEmbOfFin hSc
  Equiv.ofBijective (combineRowAssign (fun i => e1 i) (fun j => e2 j)) (by
    rw [← Finite.injective_iff_bijective]
    intro i j heq
    unfold combineRowAssign at heq
    by_cases hi : i.val < n / 2 <;> by_cases hj : j.val < n / 2
    · simp only [hi, hj, ↓reduceDIte] at heq
      have h1 := e1.injective heq
      exact Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; exact this)
    · simp only [hi, hj, ↓reduceDIte] at heq
      have hm1 : e1 ⟨i.val, hi⟩ ∈ S := Finset.orderEmbOfFin_mem S hS _
      have hm2 : e2 ⟨j.val - n / 2, by omega⟩ ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ hSc _
      rw [heq] at hm1
      exact absurd hm1 (Finset.mem_compl.mp hm2)
    · simp only [hi, hj, ↓reduceDIte] at heq
      have hm1 : e1 ⟨j.val, hj⟩ ∈ S := Finset.orderEmbOfFin_mem S hS _
      have hm2 : e2 ⟨i.val - n / 2, by omega⟩ ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ hSc _
      rw [← heq] at hm1
      exact absurd hm1 (Finset.mem_compl.mp hm2)
    · simp only [hi, hj, ↓reduceDIte] at heq
      have h1 := e2.injective heq
      exact Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; omega))

private noncomputable def splitPerm {n : ℕ} (π₁ : Equiv.Perm (Fin (n / 2)))
    (π₂ : Equiv.Perm (Fin (n - n / 2))) : Equiv.Perm (Fin n) where
  toFun i :=
    if h : i.val < n / 2 then ⟨(π₁ ⟨i.val, h⟩).val, by omega⟩
    else ⟨n / 2 + (π₂ ⟨i.val - n / 2, by omega⟩).val, by omega⟩
  invFun i :=
    if h : i.val < n / 2 then ⟨(π₁⁻¹ ⟨i.val, h⟩).val, by omega⟩
    else ⟨n / 2 + (π₂⁻¹ ⟨i.val - n / 2, by omega⟩).val, by omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    by_cases h : i.val < n / 2
    · simp only [h, ↓reduceDIte, (π₁ ⟨i.val, h⟩).isLt]
      have hinv : π₁⁻¹ (π₁ ⟨i.val, h⟩) = ⟨i.val, h⟩ := Equiv.symm_apply_apply π₁ _
      rw [hinv]
    · have hnot : ¬ (n / 2 + (π₂ ⟨i.val - n / 2, by omega⟩).val < n / 2) := by omega
      simp only [h, hnot, ↓reduceDIte]
      have hsub : (⟨n / 2 + (π₂ ⟨i.val - n / 2, by omega⟩).val - n / 2, by omega⟩ : Fin (n - n / 2)) =
          π₂ ⟨i.val - n / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hinv : π₂⁻¹ (π₂ ⟨i.val - n / 2, by omega⟩) = ⟨i.val - n / 2, by omega⟩ :=
        Equiv.symm_apply_apply π₂ _
      rw [hsub, hinv]
      dsimp only
      omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    by_cases h : i.val < n / 2
    · simp only [h, ↓reduceDIte, (π₁⁻¹ ⟨i.val, h⟩).isLt]
      have hinv : π₁ (π₁⁻¹ ⟨i.val, h⟩) = ⟨i.val, h⟩ := Equiv.apply_symm_apply π₁ _
      rw [hinv]
    · have hnot : ¬ (n / 2 + (π₂⁻¹ ⟨i.val - n / 2, by omega⟩).val < n / 2) := by omega
      simp only [h, hnot, ↓reduceDIte]
      have hsub : (⟨n / 2 + (π₂⁻¹ ⟨i.val - n / 2, by omega⟩).val - n / 2, by omega⟩ : Fin (n - n / 2)) =
          π₂⁻¹ ⟨i.val - n / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hinv : π₂ (π₂⁻¹ ⟨i.val - n / 2, by omega⟩) = ⟨i.val - n / 2, by omega⟩ :=
        Equiv.apply_symm_apply π₂ _
      rw [hsub, hinv]
      dsimp only
      omega

private theorem splitPerm_eq_mul {n : ℕ} (π₁ : Equiv.Perm (Fin (n / 2)))
    (π₂ : Equiv.Perm (Fin (n - n / 2))) :
    splitPerm π₁ π₂ = splitPerm π₁ 1 * splitPerm 1 π₂ := by
  ext i
  rw [Equiv.Perm.mul_apply]
  unfold splitPerm
  by_cases h : i.val < n / 2
  · simp [h]
  · have hnot : ¬ (n / 2 + (π₂ ⟨i.val - n / 2, by omega⟩).val < n / 2) := by omega
    simp only [Equiv.coe_fn_mk, h, hnot, ↓reduceDIte, Equiv.Perm.one_apply]
    omega

/-- **Universal `Det_n` Row-Cut Rank Ceiling (`detRowCutMat_rank_le_choose`):**
Over EVERY field `F`, the `(n / 2 | n - n / 2)` row-cut rank of `Det_n` is at most
`Nat.choose n (n / 2)` (Laplace / shuffle-sign factorization through `{S : Finset (Fin n) // S.card = n / 2}`). -/
theorem detRowCutMat_rank_le_choose (F : Type*) [Field F] (n : ℕ) :
    Matrix.rank (detRowCutMat F n) ≤ Nat.choose n (n / 2) := by
  classical
  let Mid := {S : Finset (Fin n) // S.card = n / 2}
  have htopPerm : ∀ (f : Fin (n / 2) → Fin n) (S : Mid),
      Function.Injective f → Finset.univ.image f = S.1 →
      ∃ π₁ : Equiv.Perm (Fin (n / 2)), ∀ i : Fin (n / 2), S.1.orderEmbOfFin S.2 (π₁ i) = f i := by
    intro f S hfinj hfimg
    let e1 := S.1.orderEmbOfFin S.2
    have hmem : ∀ i : Fin (n / 2), f i ∈ Set.range e1 := fun i => by
      rw [Finset.range_orderEmbOfFin, ← hfimg]
      exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    let toFun : Fin (n / 2) → Fin (n / 2) := fun i => Classical.choose (hmem i)
    have hspec : ∀ i, e1 (toFun i) = f i := fun i => Classical.choose_spec (hmem i)
    have hinj : Function.Injective toFun := fun i j hij =>
      hfinj (by rw [← hspec i, ← hspec j, hij])
    exact ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj), hspec⟩
  have hbotPerm : ∀ (g : Fin (n - n / 2) → Fin n) (S : Mid),
      Function.Injective g → Finset.univ.image g = S.1ᶜ →
      ∃ π₂ : Equiv.Perm (Fin (n - n / 2)),
        ∀ j : Fin (n - n / 2),
          S.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, S.2]) (π₂ j) = g j := by
    intro g S hginj hgimg
    have hSc : S.1ᶜ.card = n - n / 2 := by rw [Finset.card_compl, Fintype.card_fin, S.2]
    let e2 := S.1ᶜ.orderEmbOfFin hSc
    have hmem : ∀ j : Fin (n - n / 2), g j ∈ Set.range e2 := fun j => by
      rw [Finset.range_orderEmbOfFin, ← hgimg]
      exact Finset.mem_image_of_mem g (Finset.mem_univ j)
    let toFun : Fin (n - n / 2) → Fin (n - n / 2) := fun j => Classical.choose (hmem j)
    have hspec : ∀ j, e2 (toFun j) = g j := fun j => Classical.choose_spec (hmem j)
    have hinj : Function.Injective toFun := fun i j hij =>
      hginj (by rw [← hspec i, ← hspec j, hij])
    exact ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj), hspec⟩
  let L : Matrix (Fin (n / 2) → Fin n) Mid F := fun f S =>
    if h : Function.Injective f ∧ Finset.univ.image f = S.1 then
      let π₁ := Classical.choose (htopPerm f S h.1 h.2)
      ((Equiv.Perm.sign (shufflePerm S.1 S.2 * splitPerm π₁ 1) : ℤ) : F)
    else 0
  let R : Matrix Mid (Fin (n - n / 2) → Fin n) F := fun S g =>
    if h : Function.Injective g ∧ Finset.univ.image g = S.1ᶜ then
      let π₂ := Classical.choose (hbotPerm g S h.1 h.2)
      ((Equiv.Perm.sign (splitPerm 1 π₂) : ℤ) : F)
    else 0
  have hfac : detRowCutMat F n = L * R := by
    ext f g
    rw [Matrix.mul_apply]
    unfold detRowCutMat
    by_cases hbij : Function.Bijective (combineRowAssign f g)
    · simp only [hbij, ↓reduceDIte]
      have hfinj : Function.Injective f := fun i₁ i₂ h => by
        have h1 : combineRowAssign f g ⟨i₁.val, by omega⟩ = combineRowAssign f g ⟨i₂.val, by omega⟩ := by
          simp [combineRowAssign, i₁.isLt, i₂.isLt, h]
        have h2 := hbij.1 h1
        exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; exact this)
      have hginj : Function.Injective g := fun j₁ j₂ h => by
        have h1 : combineRowAssign f g ⟨n / 2 + j₁.val, by omega⟩ =
            combineRowAssign f g ⟨n / 2 + j₂.val, by omega⟩ := by
          have hn1 : ¬ (n / 2 + j₁.val < n / 2) := by omega
          have hn2 : ¬ (n / 2 + j₂.val < n / 2) := by omega
          simp only [combineRowAssign, hn1, hn2, ↓reduceDIte]
          have he1 : (⟨n / 2 + j₁.val - n / 2, by omega⟩ : Fin (n - n / 2)) = j₁ := Fin.ext (by dsimp; omega)
          have he2 : (⟨n / 2 + j₂.val - n / 2, by omega⟩ : Fin (n - n / 2)) = j₂ := Fin.ext (by dsimp; omega)
          rw [he1, he2, h]
        have h2 := hbij.1 h1
        exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega)
      have hcardS : (Finset.univ.image f).card = n / 2 := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
      let S₀ : Mid := ⟨Finset.univ.image f, hcardS⟩
      have hgimg : Finset.univ.image g = S₀.1ᶜ := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl, S₀]
        constructor
        · rintro ⟨j, rfl⟩ ⟨i, hi⟩
          have heq := hbij.1 (show combineRowAssign f g ⟨i.val, by omega⟩ =
              combineRowAssign f g ⟨n / 2 + j.val, by omega⟩ by
            have hn : ¬ (n / 2 + j.val < n / 2) := by omega
            simp only [combineRowAssign, i.isLt, hn, ↓reduceDIte]
            have he2 : (⟨n / 2 + j.val - n / 2, by omega⟩ : Fin (n - n / 2)) = j := Fin.ext (by dsimp; omega)
            rw [he2, hi])
          have hv := congrArg Fin.val heq
          dsimp only at hv
          omega
        · intro hnot
          obtain ⟨k, hk⟩ := hbij.2 x
          by_cases hlt : k.val < n / 2
          · exfalso; apply hnot
            refine ⟨⟨k.val, hlt⟩, ?_⟩
            simpa [combineRowAssign, hlt] using hk
          · refine ⟨⟨k.val - n / 2, by omega⟩, ?_⟩
            simpa [combineRowAssign, hlt] using hk
      rw [Finset.sum_eq_single S₀]
      · have hL0 : Function.Injective f ∧ Finset.univ.image f = S₀.1 := ⟨hfinj, rfl⟩
        have hR0 : Function.Injective g ∧ Finset.univ.image g = S₀.1ᶜ := ⟨hginj, hgimg⟩
        simp only [L, R, hL0, hR0, and_self, ↓reduceDIte]
        let π₁ := Classical.choose (htopPerm f S₀ hL0.1 hL0.2)
        let π₂ := Classical.choose (hbotPerm g S₀ hR0.1 hR0.2)
        have hπ₁ : ∀ i, S₀.1.orderEmbOfFin S₀.2 (π₁ i) = f i :=
          Classical.choose_spec (htopPerm f S₀ hL0.1 hL0.2)
        have hπ₂ : ∀ j, S₀.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, S₀.2]) (π₂ j) = g j :=
          Classical.choose_spec (hbotPerm g S₀ hR0.1 hR0.2)
        have hperm_eq : Equiv.ofBijective (combineRowAssign f g) hbij =
            (shufflePerm S₀.1 S₀.2 * splitPerm π₁ 1) * splitPerm 1 π₂ := by
          rw [mul_assoc, ← splitPerm_eq_mul]
          ext i
          rw [Equiv.Perm.mul_apply]
          change (combineRowAssign f g i).val =
            (shufflePerm S₀.1 S₀.2 (splitPerm π₁ π₂ i)).val
          dsimp only [shufflePerm, splitPerm, Equiv.ofBijective_apply, Equiv.coe_fn_mk]
          unfold combineRowAssign
          by_cases h : i.val < n / 2
          · simp only [h, ↓reduceDIte, (π₁ ⟨i.val, h⟩).isLt]
            exact congrArg Fin.val (hπ₁ ⟨i.val, h⟩).symm
          · have hnot : ¬ (n / 2 + (π₂ ⟨i.val - n / 2, by omega⟩).val < n / 2) := by omega
            simp only [h, hnot, ↓reduceDIte]
            have hsub : (⟨n / 2 + (π₂ ⟨i.val - n / 2, by omega⟩).val - n / 2, by omega⟩ : Fin (n - n / 2)) =
                π₂ ⟨i.val - n / 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hsub]
            exact congrArg Fin.val (hπ₂ ⟨i.val - n / 2, by omega⟩).symm
        rw [hperm_eq, map_mul, Units.val_mul, Int.cast_mul]
      · intro S _ hne
        have hnot : ¬ (Function.Injective f ∧ Finset.univ.image f = S.1) := by
          rintro ⟨_, heq⟩
          exact hne (Subtype.ext heq.symm)
        simp [L, hnot]
      · intro hmem; exact absurd (Finset.mem_univ S₀) hmem
    · simp only [hbij, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hL : Function.Injective f ∧ Finset.univ.image f = S.1
      · by_cases hR : Function.Injective g ∧ Finset.univ.image g = S.1ᶜ
        · exfalso; apply hbij
          rw [← Finite.injective_iff_bijective]
          intro i j heq
          unfold combineRowAssign at heq
          by_cases hi : i.val < n / 2 <;> by_cases hj : j.val < n / 2
          · simp only [hi, hj, ↓reduceDIte] at heq
            exact Fin.ext (by have := congrArg Fin.val (hL.1 heq); dsimp only at this; exact this)
          · simp only [hi, hj, ↓reduceDIte] at heq
            have h1 : f ⟨i.val, hi⟩ ∈ S.1 := hL.2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
            have h2 : g ⟨j.val - n / 2, by omega⟩ ∈ S.1ᶜ :=
              hR.2 ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)
            rw [heq] at h1
            exact absurd h1 (Finset.mem_compl.mp h2)
          · simp only [hi, hj, ↓reduceDIte] at heq
            have h1 : f ⟨j.val, hj⟩ ∈ S.1 := hL.2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
            have h2 : g ⟨i.val - n / 2, by omega⟩ ∈ S.1ᶜ :=
              hR.2 ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)
            rw [← heq] at h1
            exact absurd h1 (Finset.mem_compl.mp h2)
          · simp only [hi, hj, ↓reduceDIte] at heq
            have h1 := hR.1 heq
            exact Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; omega)
        · simp [R, hR]
      · simp [L, hL]
  have hcardMid : Fintype.card Mid = Nat.choose n (n / 2) := by
    have heq : Fintype.card Mid = (Finset.powersetCard (n / 2) (Finset.univ : Finset (Fin n))).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext S
      simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_fin]
  calc Matrix.rank (detRowCutMat F n)
      = Matrix.rank (L * R) := by rw [hfac]
    _ ≤ Matrix.rank L := Matrix.rank_mul_le_left L R
    _ ≤ Fintype.card Mid := Matrix.rank_le_card_width L
    _ = Nat.choose n (n / 2) := hcardMid

/-! #### 3.2B `HC_n` Lower Bound: `∑_{t=1}^{n/2} C(n/2,t) C(n-n/2,t) 2^(t-1) ≤ rank_F(HC_n)` Over EVERY Field `𝔽` -/

/-- Canonical bipartite alternating permutation on `Fin t ⊕ Fin t`:
`inl k ↦ inr (σ k)`, `inr k ↦ inl (π k)`. -/
private def bipartitePerm {t : ℕ} (σ π : Equiv.Perm (Fin t)) : Equiv.Perm (Fin t ⊕ Fin t) where
  toFun
    | Sum.inl k => Sum.inr (σ k)
    | Sum.inr k => Sum.inl (π k)
  invFun
    | Sum.inl k => Sum.inr (π⁻¹ k)
    | Sum.inr k => Sum.inl (σ⁻¹ k)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

private theorem isSingleCycleOn_bipartitePerm {t : ℕ} (ht : 0 < t) (σ π : Equiv.Perm (Fin t)) :
    IsSingleCycleOn (bipartitePerm σ π) ↔ IsSingleCycle ht (π * σ) := by
  let α := bipartitePerm σ π
  have hpow_even : ∀ k : ℕ, (α ^ (2 * k)) (Sum.inl ⟨0, ht⟩) = Sum.inl (((π * σ) ^ k) ⟨0, ht⟩) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
          pow_succ', Equiv.Perm.mul_apply, ih]
        simp [α, bipartitePerm, pow_succ', Equiv.Perm.mul_apply]
  have hpow_odd : ∀ k : ℕ, (α ^ (2 * k + 1)) (Sum.inl ⟨0, ht⟩) = Sum.inr (σ (((π * σ) ^ k) ⟨0, ht⟩)) := by
    intro k
    rw [pow_succ', Equiv.Perm.mul_apply, hpow_even]
    rfl
  have hcard : Fintype.card (Fin t ⊕ Fin t) = t + t := by simp
  constructor
  · intro hα
    have hbij := hα (Sum.inl ⟨0, ht⟩)
    unfold IsSingleCycle
    rw [← Finite.injective_iff_bijective]
    intro k₁ k₂ heq
    dsimp only at heq
    have h1 : (α ^ (2 * k₁.val)) (Sum.inl ⟨0, ht⟩) = (α ^ (2 * k₂.val)) (Sum.inl ⟨0, ht⟩) := by
      rw [hpow_even, hpow_even, heq]
    have h2 : (⟨2 * k₁.val, by omega⟩ : Fin (Fintype.card (Fin t ⊕ Fin t))) = ⟨2 * k₂.val, by omega⟩ :=
      hbij.1 h1
    exact Fin.ext (by have := congrArg Fin.val h2; dsimp only at this; omega)
  · intro hcyc
    have hinj : Function.Injective
        (fun m : Fin (Fintype.card (Fin t ⊕ Fin t)) => (α ^ m.val) (Sum.inl ⟨0, ht⟩)) := by
      intro m₁ m₂ heq
      dsimp only at heq
      rcases Nat.even_or_odd' m₁.val with ⟨k₁, hk1 | hk1⟩ <;>
        rcases Nat.even_or_odd' m₂.val with ⟨k₂, hk2 | hk2⟩
      · rw [hk1, hk2, hpow_even, hpow_even] at heq
        have hfin : (⟨k₁, by omega⟩ : Fin t) = ⟨k₂, by omega⟩ := hcyc.1 (Sum.inl.inj heq)
        exact Fin.ext (by have := congrArg Fin.val hfin; dsimp only at this; omega)
      · rw [hk1, hk2, hpow_even, hpow_odd] at heq
        exact absurd heq (by simp)
      · rw [hk1, hk2, hpow_odd, hpow_even] at heq
        exact absurd heq (by simp)
      · rw [hk1, hk2, hpow_odd, hpow_odd] at heq
        have hfin : (⟨k₁, by omega⟩ : Fin t) = ⟨k₂, by omega⟩ := hcyc.1 (σ.injective (Sum.inr.inj heq))
        exact Fin.ext (by have := congrArg Fin.val hfin; dsimp only at this; omega)
    exact isSingleCycleOn_of_single ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩)

/-- Canonical portal-chain model permutation on `(Fin t ⊕ Fin s) ⊕ (Fin t ⊕ Fin p)`:
chains the `s` top non-portals on edge `inl(inl 0) → inr(inl (σ 0))` and the `p` bottom
non-portals on edge `inr(inl 0) → inl(inl (π 0))`. -/
private def portalModelPerm {t : ℕ} (ht : 0 < t) (s p : ℕ) (σ π : Equiv.Perm (Fin t)) :
    Equiv.Perm ((Fin t ⊕ Fin s) ⊕ (Fin t ⊕ Fin p)) where
  toFun
    | Sum.inl (Sum.inl k) =>
        if k.val = 0 then
          if hs : 0 < s then Sum.inl (Sum.inr ⟨0, hs⟩) else Sum.inr (Sum.inl (σ k))
        else Sum.inr (Sum.inl (σ k))
    | Sum.inl (Sum.inr u) =>
        if hu : u.val + 1 < s then Sum.inl (Sum.inr ⟨u.val + 1, hu⟩)
        else Sum.inr (Sum.inl (σ ⟨0, ht⟩))
    | Sum.inr (Sum.inl k) =>
        if k.val = 0 then
          if hp : 0 < p then Sum.inr (Sum.inr ⟨0, hp⟩) else Sum.inl (Sum.inl (π k))
        else Sum.inl (Sum.inl (π k))
    | Sum.inr (Sum.inr v) =>
        if hv : v.val + 1 < p then Sum.inr (Sum.inr ⟨v.val + 1, hv⟩)
        else Sum.inl (Sum.inl (π ⟨0, ht⟩))
  invFun
    | Sum.inl (Sum.inl k) =>
        if (π⁻¹ k).val = 0 then
          if hp : 0 < p then Sum.inr (Sum.inr ⟨p - 1, by omega⟩) else Sum.inr (Sum.inl (π⁻¹ k))
        else Sum.inr (Sum.inl (π⁻¹ k))
    | Sum.inl (Sum.inr u) =>
        if hu : 0 < u.val then Sum.inl (Sum.inr ⟨u.val - 1, by omega⟩)
        else Sum.inl (Sum.inl ⟨0, ht⟩)
    | Sum.inr (Sum.inl k) =>
        if (σ⁻¹ k).val = 0 then
          if hs : 0 < s then Sum.inl (Sum.inr ⟨s - 1, by omega⟩) else Sum.inl (Sum.inl (σ⁻¹ k))
        else Sum.inl (Sum.inl (σ⁻¹ k))
    | Sum.inr (Sum.inr v) =>
        if hv : 0 < v.val then Sum.inr (Sum.inr ⟨v.val - 1, by omega⟩)
        else Sum.inr (Sum.inl ⟨0, ht⟩)
  left_inv x := by
    rcases x with (k | u) | (k | v)
    · by_cases hk : k.val = 0
      · have hk0 : k = ⟨0, ht⟩ := Fin.ext hk
        subst hk0
        by_cases hs : 0 < s
        · simp [hs]
        · have hinv : σ⁻¹ (σ ⟨0, ht⟩) = ⟨0, ht⟩ := Equiv.symm_apply_apply σ _
          simp [hs, hinv]
      · have hinv : σ⁻¹ (σ k) = k := Equiv.symm_apply_apply σ k
        simp [hk, hinv]
    · by_cases hu : u.val + 1 < s
      · simp [hu]
      · have hs : 0 < s := by omega
        have hinv : σ⁻¹ (σ ⟨0, ht⟩) = ⟨0, ht⟩ := Equiv.symm_apply_apply σ _
        have hus : (⟨s - 1, by omega⟩ : Fin s) = u := Fin.ext (by dsimp; omega)
        simp [hu, hs, hinv, hus]
    · by_cases hk : k.val = 0
      · have hk0 : k = ⟨0, ht⟩ := Fin.ext hk
        subst hk0
        by_cases hp : 0 < p
        · simp [hp]
        · have hinv : π⁻¹ (π ⟨0, ht⟩) = ⟨0, ht⟩ := Equiv.symm_apply_apply π _
          simp [hp, hinv]
      · have hinv : π⁻¹ (π k) = k := Equiv.symm_apply_apply π k
        simp [hk, hinv]
    · by_cases hv : v.val + 1 < p
      · simp [hv]
      · have hp : 0 < p := by omega
        have hinv : π⁻¹ (π ⟨0, ht⟩) = ⟨0, ht⟩ := Equiv.symm_apply_apply π _
        have hvp : (⟨p - 1, by omega⟩ : Fin p) = v := Fin.ext (by dsimp; omega)
        simp [hv, hp, hinv, hvp]
  right_inv x := by
    rcases x with (k | u) | (k | v)
    · by_cases hk : (π.symm k).val = 0
      · have hk0 : π.symm k = ⟨0, ht⟩ := Fin.ext hk
        have hkeq : π ⟨0, ht⟩ = k := by rw [← hk0]; exact Equiv.apply_symm_apply π k
        by_cases hp : 0 < p
        · have hnot : ¬ (p - 1 + 1 < p) := by omega
          simp [hk, hp, hnot, hkeq]
        · simp [hp, hk0, hkeq]
      · simp [hk]
    · by_cases hu : 0 < u.val
      · have hlt : u.val - 1 + 1 < s := by omega
        have heq : (⟨u.val - 1 + 1, hlt⟩ : Fin s) = u := Fin.ext (by dsimp; omega)
        simp [hu, hlt, heq]
      · have hs : 0 < s := by omega
        have hu0 : (⟨0, hs⟩ : Fin s) = u := Fin.ext (by dsimp; omega)
        simp [hu, hs, hu0]
    · by_cases hk : (σ.symm k).val = 0
      · have hk0 : σ.symm k = ⟨0, ht⟩ := Fin.ext hk
        have hkeq : σ ⟨0, ht⟩ = k := by rw [← hk0]; exact Equiv.apply_symm_apply σ k
        by_cases hs : 0 < s
        · have hnot : ¬ (s - 1 + 1 < s) := by omega
          simp [hk, hs, hnot, hkeq]
        · simp [hs, hk0, hkeq]
      · simp [hk]
    · by_cases hv : 0 < v.val
      · have hlt : v.val - 1 + 1 < p := by omega
        have heq : (⟨v.val - 1 + 1, hlt⟩ : Fin p) = v := Fin.ext (by dsimp; omega)
        simp [hv, hlt, heq]
      · have hp : 0 < p := by omega
        have hv0 : (⟨0, hp⟩ : Fin p) = v := Fin.ext (by dsimp; omega)
        simp [hv, hp, hv0]

private theorem portalModelPerm_inv_isLeft {t : ℕ} (ht : 0 < t) (s p : ℕ)
    (σ π : Equiv.Perm (Fin t)) (w : (Fin t ⊕ Fin s) ⊕ (Fin t ⊕ Fin p)) :
    ((portalModelPerm ht s p σ π)⁻¹ w).isLeft =
      match w with
      | Sum.inl (Sum.inl _) => false
      | Sum.inl (Sum.inr _) => true
      | Sum.inr (Sum.inl _) => true
      | Sum.inr (Sum.inr _) => false := by
  change ((portalModelPerm ht s p σ π).symm w).isLeft = _
  rcases w with (k | u) | (k | v) <;>
    (simp only [portalModelPerm, Equiv.coe_fn_symm_mk]; split_ifs <;> rfl)

/-- Splicing induction: `portalModelPerm ht s p σ π` is a single cycle iff `σ * π` is! -/
private theorem isSingleCycleOn_portalModelPerm {t : ℕ} (ht : 0 < t) (s p : ℕ)
    (σ π : Equiv.Perm (Fin t)) :
    IsSingleCycleOn (portalModelPerm ht s p σ π) ↔ IsSingleCycle ht (σ * π) := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  induction s with
  | zero =>
      induction p with
      | zero =>
          let e0 : (Fin t ⊕ Fin t) ≃ ((Fin t ⊕ Fin 0) ⊕ (Fin t ⊕ Fin 0)) :=
            { toFun := fun x => match x with
                | Sum.inl k => Sum.inl (Sum.inl k)
                | Sum.inr k => Sum.inr (Sum.inl k)
              invFun := fun x => match x with
                | Sum.inl (Sum.inl k) => Sum.inl k
                | Sum.inl (Sum.inr u) => Fin.elim0 u
                | Sum.inr (Sum.inl k) => Sum.inr k
                | Sum.inr (Sum.inr v) => Fin.elim0 v
              left_inv := fun x => by cases x <;> rfl
              right_inv := fun x => by rcases x with (k | u) | (k | v) <;> first | rfl | exact Fin.elim0 u | exact Fin.elim0 v }
          have hconj : e0.permCongr (bipartitePerm σ π) = portalModelPerm ht 0 0 σ π := by
            ext x
            rcases x with (k | u) | (k | v)
            · simp [e0, bipartitePerm, portalModelPerm]
            · exact Fin.elim0 u
            · simp [e0, bipartitePerm, portalModelPerm]
            · exact Fin.elim0 v
          rw [← hconj, isSingleCycleOn_permCongr, isSingleCycleOn_bipartitePerm ht,
            isSingleCycle_mul_comm ht]
      | succ p ihp =>
          let ep : Option ((Fin t ⊕ Fin 0) ⊕ (Fin t ⊕ Fin p)) ≃
              ((Fin t ⊕ Fin 0) ⊕ (Fin t ⊕ Fin (p + 1))) :=
            { toFun := fun o => match o with
                | none => Sum.inr (Sum.inr (Fin.last p))
                | some (Sum.inl x) => Sum.inl x
                | some (Sum.inr (Sum.inl k)) => Sum.inr (Sum.inl k)
                | some (Sum.inr (Sum.inr v)) => Sum.inr (Sum.inr v.castSucc)
              invFun := fun x => match x with
                | Sum.inl y => some (Sum.inl y)
                | Sum.inr (Sum.inl k) => some (Sum.inr (Sum.inl k))
                | Sum.inr (Sum.inr v) =>
                    if h : v.val < p then some (Sum.inr (Sum.inr ⟨v.val, h⟩)) else none
              left_inv := fun o => by
                rcases o with _ | ((k | u) | (k | v))
                · simp
                · rfl
                · exact Fin.elim0 u
                · rfl
                · simp [v.isLt]
              right_inv := fun x => by
                rcases x with (k | u) | (k | v)
                · rfl
                · exact Fin.elim0 u
                · rfl
                · by_cases h : v.val < p
                  · simp [h]
                  · simp [h]; exact Fin.ext (by simp; omega) }
          have hconj : ep.permCongr (splicePerm (portalModelPerm ht 0 p σ π) (Sum.inl (Sum.inl (π ⟨0, ht⟩)))) =
              portalModelPerm ht 0 (p + 1) σ π := by
            ext x
            rw [Equiv.permCongr_apply]
            rcases x with (k | u) | (k | v)
            · simp only [ep, Equiv.coe_fn_symm_mk, splicePerm, Equiv.Perm.mul_apply,
                Equiv.optionCongr_apply, Option.map_some]
              have hne1 : some (portalModelPerm ht 0 p σ π (Sum.inl (Sum.inl k))) ≠
                  some (Sum.inl (Sum.inl (π ⟨0, ht⟩))) := by
                simp [portalModelPerm]
              have hne2 : some (portalModelPerm ht 0 p σ π (Sum.inl (Sum.inl k))) ≠ none :=
                Option.some_ne_none _
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              simp [portalModelPerm]
            · exact Fin.elim0 u
            · simp only [ep, Equiv.coe_fn_symm_mk, splicePerm, Equiv.Perm.mul_apply,
                Equiv.optionCongr_apply, Option.map_some]
              by_cases hk : k.val = 0
              · have hk0 : k = ⟨0, ht⟩ := Fin.ext hk
                subst hk0
                by_cases hp : 0 < p
                · have hne1 : some (portalModelPerm ht 0 p σ π (Sum.inr (Sum.inl ⟨0, ht⟩))) ≠
                      some (Sum.inl (Sum.inl (π ⟨0, ht⟩))) := by simp [portalModelPerm, hp]
                  have hne2 : some (portalModelPerm ht 0 p σ π (Sum.inr (Sum.inl ⟨0, ht⟩))) ≠ none :=
                    Option.some_ne_none _
                  rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
                  simp [portalModelPerm, hp]
                · have hp0 : p = 0 := by omega
                  subst hp0
                  simp [portalModelPerm]
              · have hne1 : some (portalModelPerm ht 0 p σ π (Sum.inr (Sum.inl k))) ≠
                    some (Sum.inl (Sum.inl (π ⟨0, ht⟩))) := by
                  simp only [portalModelPerm, Equiv.coe_fn_mk, hk, ↓reduceIte, ne_eq, Option.some.injEq,
                    Sum.inl.injEq]
                  intro heq
                  exact hk (by have := congrArg Fin.val (π.injective heq); simpa using this)
                have hne2 : some (portalModelPerm ht 0 p σ π (Sum.inr (Sum.inl k))) ≠ none :=
                  Option.some_ne_none _
                rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
                simp [portalModelPerm, hk]
            · by_cases hlt : v.val < p
              · have hinv : ep.symm (Sum.inr (Sum.inr v)) = some (Sum.inr (Sum.inr ⟨v.val, hlt⟩)) := by
                  simp [ep, hlt]
                rw [hinv]
                simp only [splicePerm, Equiv.Perm.mul_apply, Equiv.optionCongr_apply, Option.map_some]
                by_cases hlt1 : v.val + 1 < p
                · have hne1 : some (portalModelPerm ht 0 p σ π (Sum.inr (Sum.inr ⟨v.val, hlt⟩))) ≠
                      some (Sum.inl (Sum.inl (π ⟨0, ht⟩))) := by simp [portalModelPerm, hlt1]
                  have hne2 : some (portalModelPerm ht 0 p σ π (Sum.inr (Sum.inr ⟨v.val, hlt⟩))) ≠ none :=
                    Option.some_ne_none _
                  rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
                  simp [portalModelPerm, hlt, hlt1, ep]
                · have hval : v.val + 1 = p := by omega
                  simp [portalModelPerm, hlt, ep, Fin.ext_iff, hval]
              · have hvlast : v = Fin.last p := Fin.ext (by simp; omega)
                subst hvlast
                have hinv : ep.symm (Sum.inr (Sum.inr (Fin.last p))) = none := by simp [ep]
                rw [hinv]
                simp [splicePerm, ep, portalModelPerm]
          rw [← hconj, isSingleCycleOn_permCongr, isSingleCycleOn_splicePerm]
          exact ihp
  | succ s ihs =>
      let es : Option ((Fin t ⊕ Fin s) ⊕ (Fin t ⊕ Fin p)) ≃
          ((Fin t ⊕ Fin (s + 1)) ⊕ (Fin t ⊕ Fin p)) :=
        { toFun := fun o => match o with
            | none => Sum.inl (Sum.inr (Fin.last s))
            | some (Sum.inl (Sum.inl k)) => Sum.inl (Sum.inl k)
            | some (Sum.inl (Sum.inr u)) => Sum.inl (Sum.inr u.castSucc)
            | some (Sum.inr y) => Sum.inr y
          invFun := fun x => match x with
            | Sum.inl (Sum.inl k) => some (Sum.inl (Sum.inl k))
            | Sum.inl (Sum.inr u) =>
                if h : u.val < s then some (Sum.inl (Sum.inr ⟨u.val, h⟩)) else none
            | Sum.inr y => some (Sum.inr y)
          left_inv := fun o => by
            rcases o with _ | ((k | u) | y)
            · simp
            · rfl
            · simp [u.isLt]
            · rfl
          right_inv := fun x => by
            rcases x with (k | u) | y
            · rfl
            · by_cases h : u.val < s
              · simp [h]
              · simp [h]; exact Fin.ext (by simp; omega)
            · rfl }
      have hconj : es.permCongr (splicePerm (portalModelPerm ht s p σ π) (Sum.inr (Sum.inl (σ ⟨0, ht⟩)))) =
          portalModelPerm ht (s + 1) p σ π := by
        ext x
        rw [Equiv.permCongr_apply]
        rcases x with (k | u) | (k | v)
        · simp only [es, Equiv.coe_fn_symm_mk, splicePerm, Equiv.Perm.mul_apply,
            Equiv.optionCongr_apply, Option.map_some]
          by_cases hk : k.val = 0
          · have hk0 : k = ⟨0, ht⟩ := Fin.ext hk
            subst hk0
            by_cases hs : 0 < s
            · have hne1 : some (portalModelPerm ht s p σ π (Sum.inl (Sum.inl ⟨0, ht⟩))) ≠
                  some (Sum.inr (Sum.inl (σ ⟨0, ht⟩))) := by simp [portalModelPerm, hs]
              have hne2 : some (portalModelPerm ht s p σ π (Sum.inl (Sum.inl ⟨0, ht⟩))) ≠ none :=
                Option.some_ne_none _
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              simp [portalModelPerm, hs]
            · have hs0 : s = 0 := by omega
              subst hs0
              simp [portalModelPerm]
          · have hne1 : some (portalModelPerm ht s p σ π (Sum.inl (Sum.inl k))) ≠
                some (Sum.inr (Sum.inl (σ ⟨0, ht⟩))) := by
              simp only [portalModelPerm, Equiv.coe_fn_mk, hk, ↓reduceIte, ne_eq, Option.some.injEq,
                Sum.inr.injEq, Sum.inl.injEq]
              intro heq
              exact hk (by have := congrArg Fin.val (σ.injective heq); simpa using this)
            have hne2 : some (portalModelPerm ht s p σ π (Sum.inl (Sum.inl k))) ≠ none :=
              Option.some_ne_none _
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            simp [portalModelPerm, hk]
        · by_cases hlt : u.val < s
          · have hinv : es.symm (Sum.inl (Sum.inr u)) = some (Sum.inl (Sum.inr ⟨u.val, hlt⟩)) := by
              simp [es, hlt]
            rw [hinv]
            simp only [splicePerm, Equiv.Perm.mul_apply, Equiv.optionCongr_apply, Option.map_some]
            by_cases hlt1 : u.val + 1 < s
            · have hne1 : some (portalModelPerm ht s p σ π (Sum.inl (Sum.inr ⟨u.val, hlt⟩))) ≠
                  some (Sum.inr (Sum.inl (σ ⟨0, ht⟩))) := by simp [portalModelPerm, hlt1]
              have hne2 : some (portalModelPerm ht s p σ π (Sum.inl (Sum.inr ⟨u.val, hlt⟩))) ≠ none :=
                Option.some_ne_none _
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              simp [portalModelPerm, hlt, hlt1, es]
            · have hval : u.val + 1 = s := by omega
              simp [portalModelPerm, hlt, es, Fin.ext_iff, hval]
          · have hulast : u = Fin.last s := Fin.ext (by simp; omega)
            subst hulast
            have hinv : es.symm (Sum.inl (Sum.inr (Fin.last s))) = none := by simp [es]
            rw [hinv]
            simp [splicePerm, es, portalModelPerm]
        · simp only [es, Equiv.coe_fn_symm_mk, splicePerm, Equiv.Perm.mul_apply,
            Equiv.optionCongr_apply, Option.map_some]
          have hne1 : some (portalModelPerm ht s p σ π (Sum.inr (Sum.inl k))) ≠
              some (Sum.inr (Sum.inl (σ ⟨0, ht⟩))) := by
            by_cases hk : k.val = 0 <;> by_cases hp : 0 < p <;> simp [portalModelPerm, hk, hp]
          have hne2 : some (portalModelPerm ht s p σ π (Sum.inr (Sum.inl k))) ≠ none :=
            Option.some_ne_none _
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          by_cases hk : k.val = 0 <;> by_cases hp : 0 < p <;> simp [portalModelPerm, hk, hp]
        · simp only [es, Equiv.coe_fn_symm_mk, splicePerm, Equiv.Perm.mul_apply,
            Equiv.optionCongr_apply, Option.map_some]
          have hne1 : some (portalModelPerm ht s p σ π (Sum.inr (Sum.inr v))) ≠
              some (Sum.inr (Sum.inl (σ ⟨0, ht⟩))) := by
            by_cases hv : v.val + 1 < p <;> simp [portalModelPerm, hv]
          have hne2 : some (portalModelPerm ht s p σ π (Sum.inr (Sum.inr v))) ≠ none :=
            Option.some_ne_none _
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          by_cases hv : v.val + 1 < p <;> simp [portalModelPerm, hv]
      rw [← hconj, isSingleCycleOn_permCongr, isSingleCycleOn_splicePerm]
      exact ihs

/-- Varying-size block-diagonal rank lemma: if a square matrix on `Σ b : B, I b` is block-diagonal
and every diagonal block has nonzero determinant over a field `F`, then it has full rank
`Fintype.card (Σ b : B, I b)`. -/
private theorem rank_sigma_block_diag_eq_card {F : Type*} [Field F]
    {B : Type*} [Fintype B] [DecidableEq B]
    {I : B → Type*} [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]
    (M : Matrix (Σ b : B, I b) (Σ b : B, I b) F)
    (hoff : ∀ (b₁ b₂ : B) (i : I b₁) (j : I b₂), b₁ ≠ b₂ → M ⟨b₁, i⟩ ⟨b₂, j⟩ = 0)
    (hdet : ∀ b : B, (Matrix.of fun i j : I b => M ⟨b, i⟩ ⟨b, j⟩).det ≠ 0) :
    Matrix.rank M = Fintype.card (Σ b : B, I b) := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    funext ⟨b, j⟩
    let Db : Matrix (I b) (I b) F := Matrix.of fun i j => M ⟨b, i⟩ ⟨b, j⟩
    have hDb : Db.mulVec (fun j' => v ⟨b, j'⟩) = 0 := by
      funext i
      have hi := congrFun hv ⟨b, i⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢
      rw [Fintype.sum_sigma] at hi
      rw [Finset.sum_eq_single b] at hi
      · exact hi
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun j' _ => ?_
        rw [hoff b b' i j' hb'.symm, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ b) hmem
    have hvb : (fun j' : I b => v ⟨b, j'⟩) = 0 :=
      Matrix.mulVec_injective_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (hdet b))
        (by simpa [Matrix.mulVec_zero] using hDb)
    exact congrFun hvb j
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_eq_card_basis (Pi.basisFun F _)]

/-- **Universal Exponential `HC_n` Row-Cut Rank Lower Bound (`hcRowCutMat_rank_ge_sum_pow2`):**
Over EVERY field `F` (every characteristic!) and EVERY `n ≥ 1`, the `(n / 2 | n - n / 2)`
row-cut rank of `HC_n` is at least
`∑_{t = 1}^{n / 2} C(n / 2, t) · C(n - n / 2, t) · 2 ^ (t - 1)`! -/
theorem hcRowCutMat_rank_ge_sum_pow2 (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) :
    (∑ t ∈ Finset.Icc 1 (n / 2),
      Nat.choose (n / 2) t * Nat.choose (n - n / 2) t * 2 ^ (t - 1)) ≤
    Matrix.rank (hcRowCutMat F n hn) := by
  classical
  set m := n / 2
  set r := n - m
  let Block := Σ (t : Finset.Icc 1 m),
    {A : Finset (Fin m) // A.card = t.1} × {C : Finset (Fin r) // C.card = t.1}
  let Idx := Σ b : Block, Pow2Idx (b.1.1 - 1)
  -- For each block `b = ⟨⟨t, ht⟩, A, C⟩`, build the explicit equivalence
  -- `((Fin t ⊕ Fin (m - t)) ⊕ (Fin t ⊕ Fin (r - t))) ≃ Fin n`.
  let portalEquiv (b : Block) :
      ((Fin b.1.1 ⊕ Fin (m - b.1.1)) ⊕ (Fin b.1.1 ⊕ Fin (r - b.1.1))) ≃ Fin n := by
    let t := b.1.1
    let A := b.2.1.1; have hA : A.card = t := b.2.1.2
    let C := b.2.2.1; have hC : C.card = t := b.2.2.2
    have hAc : Aᶜ.card = m - t := by rw [Finset.card_compl, Fintype.card_fin, hA]
    have hCc : Cᶜ.card = r - t := by rw [Finset.card_compl, Fintype.card_fin, hC]
    let eA := A.orderEmbOfFin hA
    let eAc := Aᶜ.orderEmbOfFin hAc
    let eC := C.orderEmbOfFin hC
    let eCc := Cᶜ.orderEmbOfFin hCc
    let toF : ((Fin t ⊕ Fin (m - t)) ⊕ (Fin t ⊕ Fin (r - t))) → Fin n := fun x =>
      match x with
      | Sum.inl (Sum.inl k) => ⟨(eA k).val, by have := (eA k).isLt; omega⟩
      | Sum.inl (Sum.inr u) => ⟨(eAc u).val, by have := (eAc u).isLt; omega⟩
      | Sum.inr (Sum.inl k) => ⟨m + (eC k).val, by have := (eC k).isLt; omega⟩
      | Sum.inr (Sum.inr v) => ⟨m + (eCc v).val, by have := (eCc v).isLt; omega⟩
    have hinj : Function.Injective toF := by
      intro x y hxy
      rcases x with (k | u) | (k | v) <;> rcases y with (k' | u') | (k' | v') <;>
        simp only [toF, Fin.mk.injEq] at hxy
      · exact congrArg (Sum.inl ∘ Sum.inl) (eA.injective (Fin.ext hxy))
      · exfalso
        have h1 : eA k ∈ A := Finset.orderEmbOfFin_mem A hA k
        have h2 : eAc u' ∈ Aᶜ := Finset.orderEmbOfFin_mem Aᶜ hAc u'
        rw [Fin.ext hxy] at h1
        exact Finset.mem_compl.mp h2 h1
      · exfalso; have := (eA k).isLt; omega
      · exfalso; have := (eA k).isLt; omega
      · exfalso
        have h1 : eA k' ∈ A := Finset.orderEmbOfFin_mem A hA k'
        have h2 : eAc u ∈ Aᶜ := Finset.orderEmbOfFin_mem Aᶜ hAc u
        rw [← Fin.ext hxy] at h1
        exact Finset.mem_compl.mp h2 h1
      · exact congrArg (Sum.inl ∘ Sum.inr) (eAc.injective (Fin.ext hxy))
      · exfalso; have := (eAc u).isLt; omega
      · exfalso; have := (eAc u).isLt; omega
      · exfalso; have := (eA k').isLt; omega
      · exfalso; have := (eAc u').isLt; omega
      · exact congrArg (Sum.inr ∘ Sum.inl) (eC.injective (Fin.ext (by omega)))
      · exfalso
        have h1 : eC k ∈ C := Finset.orderEmbOfFin_mem C hC k
        have h2 : eCc v' ∈ Cᶜ := Finset.orderEmbOfFin_mem Cᶜ hCc v'
        rw [Fin.ext (show (eC k).val = (eCc v').val by omega)] at h1
        exact Finset.mem_compl.mp h2 h1
      · exfalso; have := (eA k').isLt; omega
      · exfalso; have := (eAc u').isLt; omega
      · exfalso
        have h1 : eC k' ∈ C := Finset.orderEmbOfFin_mem C hC k'
        have h2 : eCc v ∈ Cᶜ := Finset.orderEmbOfFin_mem Cᶜ hCc v
        rw [← Fin.ext (show (eCc v).val = (eC k').val by omega)] at h1
        exact Finset.mem_compl.mp h2 h1
      · exact congrArg (Sum.inr ∘ Sum.inr) (eCc.injective (Fin.ext (by omega)))
    have hcard : Fintype.card ((Fin t ⊕ Fin (m - t)) ⊕ (Fin t ⊕ Fin (r - t))) = Fintype.card (Fin n) := by
      have ht_le_m : t ≤ m := (Finset.mem_Icc.mp b.1.2).2
      have ht_le_r : t ≤ r := by omega
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    exact Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, hcard⟩)
  -- Helper: top/bottom half partition of `portalEquiv b`.
  have hpe_lt : ∀ (b : Block) (x : (Fin b.1.1 ⊕ Fin (m - b.1.1)) ⊕ (Fin b.1.1 ⊕ Fin (r - b.1.1))),
      (portalEquiv b x).val < m ↔ x.isLeft := by
    intro b x
    rcases x with (k | u) | (k | v)
    · simp only [portalEquiv, Equiv.ofBijective_apply, Sum.isLeft_inl, iff_true]
      exact (b.2.1.1.orderEmbOfFin b.2.1.2 k).isLt
    · simp only [portalEquiv, Equiv.ofBijective_apply, Sum.isLeft_inl, iff_true]
      exact (b.2.1.1ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, b.2.1.2]) u).isLt
    · simp only [portalEquiv, Equiv.ofBijective_apply, Sum.isLeft_inr, Bool.false_eq_true, iff_false]
      omega
    · simp only [portalEquiv, Equiv.ofBijective_apply, Sum.isLeft_inr, Bool.false_eq_true, iff_false]
      omega
  -- Row and column embeddings `Idx → (Fin m → Fin n)` and `Idx → (Fin r → Fin n)`:
  let basisPerm (b : Block) (i : Pow2Idx (b.1.1 - 1)) : Equiv.Perm (Fin b.1.1) :=
    (finCongr (show b.1.1 - 1 + 1 = b.1.1 by have := (Finset.mem_Icc.mp b.1.2).1; omega)).permCongr
      (cycleBasisSucc (b.1.1 - 1) i)
  let rowMap (p : Idx) : Fin m → Fin n := fun i =>
    let b := p.1
    let σ := basisPerm b p.2
    let ht : 0 < b.1.1 := by have := (Finset.mem_Icc.mp b.1.2).1; omega
    (portalEquiv b).permCongr (portalModelPerm ht (m - b.1.1) (r - b.1.1) σ 1) ⟨i.val, by omega⟩
  let colMap (p : Idx) : Fin r → Fin n := fun j =>
    let b := p.1
    let π := basisPerm b p.2
    let ht : 0 < b.1.1 := by have := (Finset.mem_Icc.mp b.1.2).1; omega
    (portalEquiv b).permCongr (portalModelPerm ht (m - b.1.1) (r - b.1.1) 1 π) ⟨m + j.val, by omega⟩
  -- Key property 1: for a SAME block `b`, `combineRowAssign (rowMap ⟨b, i⟩) (colMap ⟨b, j⟩)`
  -- is literally `(portalEquiv b).permCongr (portalModelPerm ht _ _ σ π)`!
  have hsame : ∀ (b : Block) (i j : Pow2Idx (b.1.1 - 1)),
      combineRowAssign (rowMap ⟨b, i⟩) (colMap ⟨b, j⟩) =
        ((portalEquiv b).permCongr
          (portalModelPerm (show 0 < b.1.1 by have := (Finset.mem_Icc.mp b.1.2).1; omega)
            (m - b.1.1) (r - b.1.1)
            (basisPerm b i) (basisPerm b j)) : Fin n → Fin n) := by
    intro b i j
    funext x
    unfold combineRowAssign
    by_cases hx : x.val < n / 2
    · simp only [hx, ↓reduceDIte, rowMap, Equiv.permCongr_apply]
      congr 1
      have hleft : ((portalEquiv b).symm x).isLeft := by
        rw [← hpe_lt b]; simp [m, hx]
      have hx' : (⟨x.val, show x.val < n by omega⟩ : Fin n) = x := Fin.ext rfl
      rw [hx']
      cases hpre : (portalEquiv b).symm x with
      | inl y =>
          rcases y with k | u
          · by_cases hk : k.val = 0 <;> by_cases hs : 0 < m - b.1.1 <;> simp [portalModelPerm, hk, hs]
          · by_cases hu : u.val + 1 < m - b.1.1 <;> simp [portalModelPerm, hu]
      | inr _ => rw [hpre] at hleft; simp at hleft
    · simp only [hx, ↓reduceDIte, colMap, Equiv.permCongr_apply]
      congr 1
      have hright : ¬ ((portalEquiv b).symm x).isLeft := by
        rw [← hpe_lt b]; simp [m, hx]
      have hx' : (⟨m + (x.val - n / 2), show m + (x.val - n / 2) < n by omega⟩ : Fin n) = x :=
        Fin.ext (by dsimp [m]; omega)
      rw [hx']
      cases hpre : (portalEquiv b).symm x with
      | inl _ => rw [hpre] at hright; simp at hright
      | inr y =>
          rcases y with k | v
          · by_cases hk : k.val = 0 <;> by_cases hp : 0 < r - b.1.1 <;> simp [portalModelPerm, hk, hp]
          · by_cases hv : v.val + 1 < r - b.1.1 <;> simp [portalModelPerm, hv]
  -- Key property 2: exact images of `rowMap ⟨b, i⟩` and `colMap ⟨b, j⟩` determine `b` uniquely!
  have hrowImg : ∀ (b : Block) (i : Pow2Idx (b.1.1 - 1)) (z : Fin n),
      (∃ u : Fin m, rowMap ⟨b, i⟩ u = z) ↔
        (if hz : z.val < m then ⟨z.val, hz⟩ ∉ b.2.1.1 else ⟨z.val - m, by omega⟩ ∈ b.2.2.1) := by
    intro b i z
    let ht : 0 < b.1.1 := by have := (Finset.mem_Icc.mp b.1.2).1; omega
    let σ := basisPerm b i
    let e := portalEquiv b
    let ρ := portalModelPerm ht (m - b.1.1) (r - b.1.1) σ 1
    -- `z = e (ρ (e.symm u))` with `u.val < m` iff `(ρ⁻¹ (e.symm z)).isLeft`!
    have hiff1 : (∃ u : Fin m, rowMap ⟨b, i⟩ u = z) ↔ (ρ⁻¹ (e.symm z)).isLeft := by
      constructor
      · rintro ⟨u, hu⟩
        have h1 : ρ (e.symm ⟨u.val, by omega⟩) = e.symm z := e.injective (by simpa [rowMap, e, ρ] using hu)
        rw [← h1, show ρ⁻¹ (ρ (e.symm ⟨u.val, by omega⟩)) = e.symm ⟨u.val, by omega⟩ from
          Equiv.symm_apply_apply ρ _, ← hpe_lt b]
        simp [e, u.isLt]
      · intro hleft
        let w : Fin n := e (ρ⁻¹ (e.symm z))
        have hw : w.val < m := (hpe_lt b _).mpr hleft
        refine ⟨⟨w.val, hw⟩, ?_⟩
        change e (ρ (e.symm ⟨w.val, by omega⟩)) = z
        have hw' : (⟨w.val, by omega⟩ : Fin n) = w := Fin.ext rfl
        rw [hw']; simp [w]
    rw [hiff1, portalModelPerm_inv_isLeft]
    cases hpre : e.symm z with
    | inl y =>
        have hz_lt : z.val < m := by
          have := (hpe_lt b (Sum.inl y)).mpr rfl
          rwa [← hpre, Equiv.apply_symm_apply] at this
        simp only [hz_lt, ↓reduceDIte]
        have hz_eq : e (Sum.inl y) = z := by rw [← hpre, Equiv.apply_symm_apply]
        rcases y with k | u
        · have hmem : ⟨z.val, hz_lt⟩ ∈ b.2.1.1 := by
            have hk : b.2.1.1.orderEmbOfFin b.2.1.2 k = ⟨z.val, hz_lt⟩ :=
              Fin.ext (by have hv := congrArg Fin.val hz_eq; dsimp only [e, portalEquiv, Equiv.ofBijective_apply] at hv; exact hv)
            rw [← hk]; exact Finset.orderEmbOfFin_mem _ _ k
          simp [hmem]
        · have hnot : ⟨z.val, hz_lt⟩ ∉ b.2.1.1 := by
            have hAc : b.2.1.1ᶜ.card = m - b.1.1 := by rw [Finset.card_compl, Fintype.card_fin, b.2.1.2]
            have hu : b.2.1.1ᶜ.orderEmbOfFin hAc u = ⟨z.val, hz_lt⟩ :=
              Fin.ext (by have hv := congrArg Fin.val hz_eq; dsimp only [e, portalEquiv, Equiv.ofBijective_apply] at hv; exact hv)
            have hmem := Finset.orderEmbOfFin_mem _ hAc u
            rw [hu] at hmem
            exact Finset.mem_compl.mp hmem
          simp [hnot]
    | inr y =>
        have hz_nlt : ¬ z.val < m := by
          have := (hpe_lt b (Sum.inr y)).not.mpr (by simp)
          rwa [← hpre, Equiv.apply_symm_apply] at this
        simp only [hz_nlt, ↓reduceDIte]
        have hz_eq : e (Sum.inr y) = z := by rw [← hpre, Equiv.apply_symm_apply]
        rcases y with k | v
        · have hmem : ⟨z.val - m, by omega⟩ ∈ b.2.2.1 := by
            have hk : b.2.2.1.orderEmbOfFin b.2.2.2 k = ⟨z.val - m, by omega⟩ :=
              Fin.ext (by have hv := congrArg Fin.val hz_eq; dsimp only [e, portalEquiv, Equiv.ofBijective_apply] at hv; dsimp only; omega)
            rw [← hk]; exact Finset.orderEmbOfFin_mem _ _ k
          simp [hmem]
        · have hnot : ⟨z.val - m, by omega⟩ ∉ b.2.2.1 := by
            have hCc : b.2.2.1ᶜ.card = r - b.1.1 := by rw [Finset.card_compl, Fintype.card_fin, b.2.2.2]
            have hv : b.2.2.1ᶜ.orderEmbOfFin hCc v = ⟨z.val - m, by omega⟩ :=
              Fin.ext (by have hv := congrArg Fin.val hz_eq; dsimp only [e, portalEquiv, Equiv.ofBijective_apply] at hv; dsimp only; omega)
            have hmem := Finset.orderEmbOfFin_mem _ hCc v
            rw [hv] at hmem
            exact Finset.mem_compl.mp hmem
          simp [hnot]
  have hcolImg : ∀ (b : Block) (j : Pow2Idx (b.1.1 - 1)) (z : Fin n),
      (∃ v : Fin r, colMap ⟨b, j⟩ v = z) ↔
        (if hz : z.val < m then ⟨z.val, hz⟩ ∈ b.2.1.1 else ⟨z.val - m, by omega⟩ ∉ b.2.2.1) := by
    intro b j z
    let ht : 0 < b.1.1 := by have := (Finset.mem_Icc.mp b.1.2).1; omega
    let π := basisPerm b j
    let e := portalEquiv b
    let ρ := portalModelPerm ht (m - b.1.1) (r - b.1.1) 1 π
    have hiff1 : (∃ v : Fin r, colMap ⟨b, j⟩ v = z) ↔ ¬ (ρ⁻¹ (e.symm z)).isLeft := by
      constructor
      · rintro ⟨v, hv⟩
        have h1 : ρ (e.symm ⟨m + v.val, by omega⟩) = e.symm z :=
          e.injective (by simpa [colMap, e, ρ] using hv)
        rw [← h1, show ρ⁻¹ (ρ (e.symm ⟨m + v.val, by omega⟩)) = e.symm ⟨m + v.val, by omega⟩ from
          Equiv.symm_apply_apply ρ _, ← hpe_lt b]
        simp [e]
      · intro hright
        let w : Fin n := e (ρ⁻¹ (e.symm z))
        have hw : ¬ w.val < m := (hpe_lt b _).not.mpr hright
        refine ⟨⟨w.val - m, by omega⟩, ?_⟩
        change e (ρ (e.symm ⟨m + (w.val - m), by omega⟩)) = z
        have hw' : (⟨m + (w.val - m), by omega⟩ : Fin n) = w := Fin.ext (by dsimp; omega)
        rw [hw']; simp [w]
    rw [hiff1, portalModelPerm_inv_isLeft]
    cases hpre : e.symm z with
    | inl y =>
        have hz_lt : z.val < m := by
          have := (hpe_lt b (Sum.inl y)).mpr rfl
          rwa [← hpre, Equiv.apply_symm_apply] at this
        simp only [hz_lt, ↓reduceDIte]
        have hz_eq : e (Sum.inl y) = z := by rw [← hpre, Equiv.apply_symm_apply]
        rcases y with k | u
        · have hmem : ⟨z.val, hz_lt⟩ ∈ b.2.1.1 := by
            have hk : b.2.1.1.orderEmbOfFin b.2.1.2 k = ⟨z.val, hz_lt⟩ :=
              Fin.ext (by have hv := congrArg Fin.val hz_eq; dsimp only [e, portalEquiv, Equiv.ofBijective_apply] at hv; exact hv)
            rw [← hk]; exact Finset.orderEmbOfFin_mem _ _ k
          simp [hmem]
        · have hnot : ⟨z.val, hz_lt⟩ ∉ b.2.1.1 := by
            have hAc : b.2.1.1ᶜ.card = m - b.1.1 := by rw [Finset.card_compl, Fintype.card_fin, b.2.1.2]
            have hu : b.2.1.1ᶜ.orderEmbOfFin hAc u = ⟨z.val, hz_lt⟩ :=
              Fin.ext (by have hv := congrArg Fin.val hz_eq; dsimp only [e, portalEquiv, Equiv.ofBijective_apply] at hv; exact hv)
            have hmem := Finset.orderEmbOfFin_mem _ hAc u
            rw [hu] at hmem
            exact Finset.mem_compl.mp hmem
          simp [hnot]
    | inr y =>
        have hz_nlt : ¬ z.val < m := by
          have := (hpe_lt b (Sum.inr y)).not.mpr (by simp)
          rwa [← hpre, Equiv.apply_symm_apply] at this
        simp only [hz_nlt, ↓reduceDIte]
        have hz_eq : e (Sum.inr y) = z := by rw [← hpre, Equiv.apply_symm_apply]
        rcases y with k | v
        · have hmem : ⟨z.val - m, by omega⟩ ∈ b.2.2.1 := by
            have hk : b.2.2.1.orderEmbOfFin b.2.2.2 k = ⟨z.val - m, by omega⟩ :=
              Fin.ext (by have hv := congrArg Fin.val hz_eq; dsimp only [e, portalEquiv, Equiv.ofBijective_apply] at hv; dsimp only; omega)
            rw [← hk]; exact Finset.orderEmbOfFin_mem _ _ k
          simp [hmem]
        · have hnot : ⟨z.val - m, by omega⟩ ∉ b.2.2.1 := by
            have hCc : b.2.2.1ᶜ.card = r - b.1.1 := by rw [Finset.card_compl, Fintype.card_fin, b.2.2.2]
            have hv : b.2.2.1ᶜ.orderEmbOfFin hCc v = ⟨z.val - m, by omega⟩ :=
              Fin.ext (by have hv := congrArg Fin.val hz_eq; dsimp only [e, portalEquiv, Equiv.ofBijective_apply] at hv; dsimp only; omega)
            have hmem := Finset.orderEmbOfFin_mem _ hCc v
            rw [hv] at hmem
            exact Finset.mem_compl.mp hmem
          simp [hnot]
  -- Define the `Idx × Idx` submatrix `M := (hcRowCutMat F n hn).submatrix rowMap colMap`!
  let M : Matrix Idx Idx F := (hcRowCutMat F n hn).submatrix rowMap colMap
  have hoff : ∀ (b₁ b₂ : Block) (i : Pow2Idx (b₁.1.1 - 1)) (j : Pow2Idx (b₂.1.1 - 1)),
      b₁ ≠ b₂ → M ⟨b₁, i⟩ ⟨b₂, j⟩ = 0 := by
    intro b₁ b₂ i j hne
    simp only [M, Matrix.submatrix_apply, hcRowCutMat]
    have hnbij : ¬ Function.Bijective (combineRowAssign (rowMap ⟨b₁, i⟩) (colMap ⟨b₂, j⟩)) := by
      intro hbij
      -- Every `z` has `z ∈ rowImg(b₁) ↔ z ∉ colImg(b₂)`, forcing `A₁ = A₂`, `C₁ = C₂`, `b₁ = b₂`!
      have hpart : ∀ z : Fin n,
          (∃ u : Fin m, rowMap ⟨b₁, i⟩ u = z) ↔ ¬ (∃ v : Fin r, colMap ⟨b₂, j⟩ v = z) := fun z => by
        constructor
        · rintro ⟨u, rfl⟩ ⟨v, hv⟩
          have heq := hbij.1 (show combineRowAssign (rowMap ⟨b₁, i⟩) (colMap ⟨b₂, j⟩) ⟨u.val, by omega⟩ =
              combineRowAssign (rowMap ⟨b₁, i⟩) (colMap ⟨b₂, j⟩) ⟨m + v.val, by omega⟩ by
            have hu : u.val < n / 2 := u.isLt
            have hnot : ¬ (m + v.val < n / 2) := by omega
            simp only [combineRowAssign, hu, hnot, ↓reduceDIte]
            have hv' : (⟨m + v.val - n / 2, by omega⟩ : Fin r) = v := Fin.ext (by dsimp [m]; omega)
            rw [hv', hv])
          have hval := congrArg Fin.val heq; dsimp only at hval; omega
        · intro hnot
          obtain ⟨k, hk⟩ := hbij.2 z
          by_cases hlt : k.val < n / 2
          · refine ⟨⟨k.val, hlt⟩, ?_⟩
            simpa [combineRowAssign, hlt] using hk
          · exfalso; apply hnot
            refine ⟨⟨k.val - m, by omega⟩, ?_⟩
            simpa [combineRowAssign, m, hlt] using hk
      have hA_eq : b₁.2.1.1 = b₂.2.1.1 := by
        ext a
        have hz := hpart ⟨a.val, by omega⟩
        rw [hrowImg b₁ i, hcolImg b₂ j] at hz
        simp only [a.isLt, ↓reduceDIte] at hz
        have ha : (⟨a.val, a.isLt⟩ : Fin m) = a := Fin.ext rfl
        rw [ha] at hz
        exact not_iff_not.mp hz
      have hC_eq : b₁.2.2.1 = b₂.2.2.1 := by
        ext c
        have hz := hpart ⟨m + c.val, by omega⟩
        rw [hrowImg b₁ i, hcolImg b₂ j] at hz
        have hnot : ¬ (m + c.val < m) := by omega
        simp only [hnot, ↓reduceDIte, not_not] at hz
        have hc : (⟨m + c.val - m, by omega⟩ : Fin r) = c := Fin.ext (by dsimp; omega)
        rw [hc] at hz
        exact hz
      have ht_eq : b₁.1 = b₂.1 := Subtype.ext (by rw [← b₁.2.1.2, hA_eq, b₂.2.1.2])
      apply hne
      rcases b₁ with ⟨t₁, ⟨A₁, hA₁⟩, ⟨C₁, hC₁⟩⟩
      rcases b₂ with ⟨t₂, ⟨A₂, hA₂⟩, ⟨C₂, hC₂⟩⟩
      dsimp only at ht_eq hA_eq hC_eq
      subst ht_eq; subst hA_eq; subst hC_eq; rfl
    simp only [hnbij, ↓reduceDIte]
  have hdiag : ∀ b : Block,
      (Matrix.of fun i j : Pow2Idx (b.1.1 - 1) => M ⟨b, i⟩ ⟨b, j⟩) =
        cycleSubmatrix F (b.1.1 - 1) := by
    intro b
    ext i j
    simp only [Matrix.of_apply, M, Matrix.submatrix_apply, hcRowCutMat, hsame b i j,
      cycleSubmatrix, cyclePairMat]
    let ht : 0 < b.1.1 := by have := (Finset.mem_Icc.mp b.1.2).1; omega
    let ρ := (portalEquiv b).permCongr
      (portalModelPerm ht (m - b.1.1) (r - b.1.1) (basisPerm b i) (basisPerm b j))
    have hbij : Function.Bijective
        ((portalEquiv b).permCongr
          (portalModelPerm ht (m - b.1.1) (r - b.1.1) (basisPerm b i) (basisPerm b j)) : Fin n → Fin n) :=
      ρ.bijective
    simp only [hbij, ↓reduceDIte]
    have hperm : Equiv.ofBijective (ρ : Fin n → Fin n) ρ.bijective = ρ := by ext x; rfl
    rw [hperm, isSingleCycle_iff_on hn]
    have hiff : IsSingleCycleOn ρ ↔
        IsSingleCycle (Nat.succ_pos (b.1.1 - 1))
          (cycleBasisSucc (b.1.1 - 1) i * cycleBasisSucc (b.1.1 - 1) j) := by
      dsimp only [ρ]
      rw [isSingleCycleOn_permCongr, isSingleCycleOn_portalModelPerm ht, isSingleCycle_iff_on ht,
        isSingleCycle_iff_on (Nat.succ_pos (b.1.1 - 1))]
      have hmul : basisPerm b i * basisPerm b j =
          (finCongr (show b.1.1 - 1 + 1 = b.1.1 by omega)).permCongr
            (cycleBasisSucc (b.1.1 - 1) i * cycleBasisSucc (b.1.1 - 1) j) := by
        simp [basisPerm]
      rw [hmul, isSingleCycleOn_permCongr]
    by_cases h : IsSingleCycle (Nat.succ_pos (b.1.1 - 1))
        (cycleBasisSucc (b.1.1 - 1) i * cycleBasisSucc (b.1.1 - 1) j)
    · simp only [h, hiff.mpr h, ↓reduceIte]
    · have hnot : ¬ IsSingleCycleOn ρ := fun h' => h (hiff.mp h')
      simp only [h, hnot, ↓reduceIte]
  have hrankM : Matrix.rank M = Fintype.card Idx :=
    rank_sigma_block_diag_eq_card M hoff fun b => by
      rw [hdiag b]
      exact cycleSubmatrix_det_ne_zero F (b.1.1 - 1)
  have hcardIdx : Fintype.card Idx =
      ∑ t ∈ Finset.Icc 1 m, Nat.choose m t * Nat.choose r t * 2 ^ (t - 1) := by
    rw [Fintype.card_sigma]
    simp_rw [card_pow2Idx]
    change ∑ b : Block, 2 ^ (b.1.1 - 1) = _
    rw [Fintype.sum_sigma]
    have hinner : ∀ t : Finset.Icc 1 m,
        (∑ _ : {A : Finset (Fin m) // A.card = t.1} × {C : Finset (Fin r) // C.card = t.1},
          2 ^ (t.1 - 1)) =
        Nat.choose m t.1 * Nat.choose r t.1 * 2 ^ (t.1 - 1) := fun t => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
      have h1 : Fintype.card {A : Finset (Fin m) // A.card = t.1} = Nat.choose m t.1 := by
        rw [Fintype.card_subtype]
        have heq : (Finset.univ.filter fun A : Finset (Fin m) => A.card = t.1) =
            Finset.powersetCard t.1 Finset.univ := by ext A; simp [Finset.mem_powersetCard]
        rw [heq, Finset.card_powersetCard, Finset.card_fin]
      have h2 : Fintype.card {C : Finset (Fin r) // C.card = t.1} = Nat.choose r t.1 := by
        rw [Fintype.card_subtype]
        have heq : (Finset.univ.filter fun C : Finset (Fin r) => C.card = t.1) =
            Finset.powersetCard t.1 Finset.univ := by ext C; simp [Finset.mem_powersetCard]
        rw [heq, Finset.card_powersetCard, Finset.card_fin]
      rw [h1, h2]
    simp_rw [hinner]
    exact Finset.sum_coe_sort (Finset.Icc 1 m) (fun t => Nat.choose m t * Nat.choose r t * 2 ^ (t - 1))
  have hle : Matrix.rank M ≤ Matrix.rank (hcRowCutMat F n hn) :=
    Matrix.rank_submatrix_le (hcRowCutMat F n hn) rowMap colMap
  rw [hrankM, hcardIdx] at hle
  exact hle

/-! #### 3.2C Universal Strict `HC_n > Det_n` Row-Cut Separation For ALL `n ≥ 5` Over EVERY Field `𝔽` -/

/-- Pure combinatorial Vandermonde inequality: for EVERY `n ≥ 5`,
`C(n, n / 2) < ∑_{t = 1}^{n / 2} C(n / 2, t) · C(n - n / 2, t) · 2 ^ (t - 1)`. -/
theorem choose_lt_sum_pow2_all_ge_5 {n : ℕ} (hn : 5 ≤ n) :
    Nat.choose n (n / 2) <
      ∑ t ∈ Finset.Icc 1 (n / 2),
        Nat.choose (n / 2) t * Nat.choose (n - n / 2) t * 2 ^ (t - 1) := by
  set m := n / 2
  set r := n - m
  have hm : 2 ≤ m := by omega
  have hr : 3 ≤ r := by omega
  have hmr : m + r = n := by omega
  -- Vandermonde identity: `C(m + r, m) = ∑_{t = 0}^m C(m, t) * C(r, t)`!
  have hvand : Nat.choose n m = ∑ t ∈ Finset.range (m + 1), Nat.choose m t * Nat.choose r t := by
    rw [← hmr, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Nat.choose m a * Nat.choose r b)]
    rw [← Finset.sum_range_reflect (fun t => Nat.choose m t * Nat.choose r (m - t)) (m + 1)]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm : t ≤ m := by have := Finset.mem_range.mp ht; omega
    have hsub : m + 1 - 1 - t = m - t := by omega
    rw [hsub, Nat.choose_symm htm, show m - (m - t) = t by omega]
  have hsplit : (∑ t ∈ Finset.range (m + 1), Nat.choose m t * Nat.choose r t) =
      1 + ∑ t ∈ Finset.Icc 1 m, Nat.choose m t * Nat.choose r t := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, mul_one, add_comm]
    congr 1
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc]; have := Finset.mem_range.mp hi; omega
    · intro i₁ _ i₂ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  -- Compare `∑_{t ∈ Icc 1 m} C(m,t) C(r,t)` against `∑_{t ∈ Icc 1 m} C(m,t) C(r,t) * 2^(t-1)`:
  -- every term is `≤`, and at `t = 2` we gain an extra `C(m, 2) * C(r, 2) ≥ 1 * 3 = 3 > 1`!
  have hgain : (∑ t ∈ Finset.Icc 1 m, Nat.choose m t * Nat.choose r t) +
      Nat.choose m 2 * Nat.choose r 2 ≤
      ∑ t ∈ Finset.Icc 1 m, Nat.choose m t * Nat.choose r t * 2 ^ (t - 1) := by
    have h2mem : (2 : ℕ) ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, hm⟩
    have hadd_eq :
        (∑ t ∈ Finset.Icc 1 m, Nat.choose m t * Nat.choose r t) +
          Nat.choose m 2 * Nat.choose r 2 =
        ∑ t ∈ Finset.Icc 1 m,
          (Nat.choose m t * Nat.choose r t + if t = 2 then Nat.choose m 2 * Nat.choose r 2 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.Icc 1 m) 2]
      simp [h2mem]
    rw [hadd_eq]
    refine Finset.sum_le_sum fun t ht => ?_
    by_cases ht2 : t = 2
    · subst ht2; simp [mul_two]
    · simp only [ht2, ↓reduceIte, add_zero]
      have hpow : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by decide)
      exact Nat.le_mul_of_pos_right _ hpow
  have hcm2 : 1 ≤ Nat.choose m 2 := by
    calc 1 = Nat.choose 2 2 := by decide
      _ ≤ Nat.choose m 2 := Nat.choose_le_choose 2 hm
  have hcr2 : 3 ≤ Nat.choose r 2 := by
    calc 3 = Nat.choose 3 2 := by decide
      _ ≤ Nat.choose r 2 := Nat.choose_le_choose 2 hr
  have hprod : 3 ≤ Nat.choose m 2 * Nat.choose r 2 := by
    calc 3 = 1 * 3 := by omega
      _ ≤ Nat.choose m 2 * Nat.choose r 2 := Nat.mul_le_mul hcm2 hcr2
  omega

/-- **Universal Strict `HC_n > Det_n` Row-Cut Rank Separation (`hc_beats_det_rowCutRank_all_ge_5`):**
Over EVERY field `F` (including `ZMod 2`, `ZMod p`, `ℚ`, `ℝ`, `ℂ`) and EVERY `n ≥ 5`,
`Matrix.rank (detRowCutMat F n) < Matrix.rank (hcRowCutMat F n)`! -/
theorem hc_beats_det_rowCutRank_all_ge_5 (F : Type*) [Field F] {n : ℕ} (hn : 5 ≤ n) :
    Matrix.rank (detRowCutMat F n) < Matrix.rank (hcRowCutMat F n (by omega)) :=
  lt_of_le_of_lt (detRowCutMat_rank_le_choose F n)
    (lt_of_lt_of_le (choose_lt_sum_pow2_all_ge_5 hn) (hcRowCutMat_rank_ge_sum_pow2 F (by omega)))

/-- Concrete every-field separation witnesses at `n = 5, 6, 8, 10`:
`10 < 12`, `20 < 31`, `70 < 160`, `252 < 841` over EVERY field `F` (including `ZMod 2`)! -/
theorem hc_beats_det_concrete_5_6_8_10 (F : Type*) [Field F] :
    (Matrix.rank (detRowCutMat F 5) ≤ 10 ∧ 12 ≤ Matrix.rank (hcRowCutMat F 5 (by decide))) ∧
    (Matrix.rank (detRowCutMat F 6) ≤ 20 ∧ 31 ≤ Matrix.rank (hcRowCutMat F 6 (by decide))) ∧
    (Matrix.rank (detRowCutMat F 8) ≤ 70 ∧ 160 ≤ Matrix.rank (hcRowCutMat F 8 (by decide))) ∧
    (Matrix.rank (detRowCutMat F 10) ≤ 252 ∧ 841 ≤ Matrix.rank (hcRowCutMat F 10 (by decide))) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact le_trans (detRowCutMat_rank_le_choose F 5) (by decide)
  · exact le_trans (by decide) (hcRowCutMat_rank_ge_sum_pow2 F (n := 5) (by decide))
  · exact le_trans (detRowCutMat_rank_le_choose F 6) (by decide)
  · exact le_trans (by decide) (hcRowCutMat_rank_ge_sum_pow2 F (n := 6) (by decide))
  · exact le_trans (detRowCutMat_rank_le_choose F 8) (by decide)
  · exact le_trans (by decide) (hcRowCutMat_rank_ge_sum_pow2 F (n := 8) (by decide))
  · exact le_trans (detRowCutMat_rank_le_choose F 10) (by decide)
  · exact le_trans (by decide) (hcRowCutMat_rank_ge_sum_pow2 F (n := 10) (by decide))

/-- Explicit `ZMod 2` instantiation of the `n = 5, 6, 8, 10` `Det_n < HC_n` row-cut separation. -/
theorem hc_beats_det_zmod2_5_6_8_10 :
    (Matrix.rank (detRowCutMat (ZMod 2) 5) ≤ 10 ∧ 12 ≤ Matrix.rank (hcRowCutMat (ZMod 2) 5 (by decide))) ∧
    (Matrix.rank (detRowCutMat (ZMod 2) 6) ≤ 20 ∧ 31 ≤ Matrix.rank (hcRowCutMat (ZMod 2) 6 (by decide))) ∧
    (Matrix.rank (detRowCutMat (ZMod 2) 8) ≤ 70 ∧ 160 ≤ Matrix.rank (hcRowCutMat (ZMod 2) 8 (by decide))) ∧
    (Matrix.rank (detRowCutMat (ZMod 2) 10) ≤ 252 ∧ 841 ≤ Matrix.rank (hcRowCutMat (ZMod 2) 10 (by decide))) :=
  hc_beats_det_concrete_5_6_8_10 (ZMod 2)

/-! ## Section 4: Unified Wave 28C Master Capstone (`wave28c_mul5_and_hc_rank_master`) -/

/-- **Wave 28C Master Capstone (`wave28c_mul5_and_hc_rank_master`):**
Bundles all unconditional breakthroughs of Sketches 20 & 23 into a single theorem:
1. **Unconditional `MC(Mul₄,₅) ≥ 10` (`MCCircuit` and full-`B₂` nonlinear gates)**,
2. **Unconditional Beyond-Morse `MC(Mul₅) ≥ 11 > 10` (`MCCircuit` and full-`B₂` nonlinear gates)**,
3. **Explicit 13-`AND` Montgomery upper bound (`11 ≤ MC(Mul₅) ≤ 13`)**,
4. **Universal char-2 cross-coset derivative rank (`n ≤ rank(Φ_v|_H) = rank(Φ_v) ≤ 2n - 1`)**,
5. **Universal Frobenius rational-orbit collapse + `MC(Mul₅|_{a₀=b₀}) ≥ 10`**,
6. **Blind 2-step peeling no-go witness (`MC(Mul₅|_{a₂=0, b₂=0}) ≤ 9`)**,
7. **Elementary `det_ℤ(M_{m+1}) = ±1` and `2^(t-1) ≤ rank_F(cyclePairMat F t)` over EVERY field `F`**,
8. **Universal `Det_n < HC_n` row-cut rank separation for EVERY `n ≥ 5` over EVERY field `F`**
   (with concrete `n = 5, 6, 8, 10` bounds `10 < 12`, `20 < 31`, `70 < 160`, `252 < 841`). -/
theorem wave28c_mul5_and_hc_rank_master :
    (∀ C : MCCircuit 9 8, (∀ x, C.eval x = polyMulF2Asym 4 5 x) → 10 ≤ C.mcSize) ∧
    (∀ C : B2Circuit 9 8, (∀ x, C.eval x = polyMulF2Asym 4 5 x) → 10 ≤ C.nonlinearGateCount) ∧
    (∀ C : MCCircuit 10 9, (∀ x, C.eval x = polyMulF2 5 x) → 11 ≤ C.mcSize) ∧
    (∀ C : B2Circuit 10 9, (∀ x, C.eval x = polyMulF2 5 x) → 11 ≤ C.nonlinearGateCount) ∧
    (∃ C : MCCircuit 10 9, C.mcSize ≤ 13 ∧ ∀ x, C.eval x = polyMulF2 5 x) ∧
    (∀ {n : ℕ} (_ : 1 ≤ n) (v : Fin (n + n) → ZMod 2), v ≠ 0 →
      polyMulF2Deriv n v v = 0 ∧
      n ≤ Module.finrank (ZMod 2) (LinearMap.range (polyMulF2Deriv n v)) ∧
      Module.finrank (ZMod 2) (LinearMap.range (polyMulF2Deriv n v)) ≤ 2 * n - 1 ∧
      ∀ (L : (Fin (n + n) → ZMod 2) →ₗ[ZMod 2] ZMod 2), L v ≠ 0 →
        LinearMap.range ((polyMulF2Deriv n v).domRestrict (LinearMap.ker L)) =
          LinearMap.range (polyMulF2Deriv n v) ∧
        n ≤ Module.finrank (ZMod 2)
          (LinearMap.range ((polyMulF2Deriv n v).domRestrict (LinearMap.ker L)))) ∧
    (∀ {n : ℕ} (_ : 2 ≤ n) (y : Fin (n + (n - 1)) → Bool) (r : Fin (2 * n - 1)),
      boolToZ2 (polyMulF2 n (mixedRatParam n y) r) =
        (if r.val % 2 = 0 then boolToZ2 (y (Fin.castAdd (n - 1) ⟨r.val / 2, by omega⟩)) else 0) +
        (if h : 0 < r.val then boolToZ2 (polyMulF2Asym n (n - 1) y ⟨r.val - 1, by omega⟩) else 0)) ∧
    (∀ C : MCCircuit 9 9, (∀ y, C.eval y = polyMulF2 5 (mixedRatParam 5 y)) → 10 ≤ C.mcSize) ∧
    (∃ C : MCCircuit 8 9, C.mcSize ≤ 9 ∧ ∀ z, C.eval z = polyMulF2 5 (doubleHole5Embed z)) ∧
    (∀ m : ℕ, (cycleSubmatrix ℤ m).det = 1 ∨ (cycleSubmatrix ℤ m).det = -1) ∧
    (∀ (F : Type) [Field F] {t : ℕ} (ht : 0 < t),
      2 ^ (t - 1) ≤ Matrix.rank (cyclePairMat F t ht)) ∧
    (∀ (F : Type) [Field F] {n : ℕ} (hn : 5 ≤ n),
      Matrix.rank (detRowCutMat F n) < Matrix.rank (hcRowCutMat F n (by omega))) :=
  ⟨polyMulF2_45_mc_ge_10,
   polyMulF2_45_b2_nonlinear_ge_10,
   polyMulF2_5_mc_ge_11,
   polyMulF2_5_b2_nonlinear_ge_11,
   polyMulF2_5_mc_upper_13,
   fun hn v hv => polyMulF2_crossCoset_deriv_rank_ge_n hn v hv,
   fun hn y r => polyMulF2_frobenius_rational_orbit_collapse hn y r,
   polyMulF2_5_mixedRat_mc_ge_10,
   polyMulF2_5_doubleHole_mc_le_9,
   cycleSubmatrix_int_det_eq_pm_one,
   fun F _ _ ht => cyclePairMat_rank_ge_two_pow_every_field F ht,
   fun F _ _ hn => hc_beats_det_rowCutRank_all_ge_5 F hn⟩

end RhoFloor.Mul5EntanglementMCFloor
