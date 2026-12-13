module

public import AlgebraicRigidityIPS.Statements.Rigidity
public import AlgebraicRigidityIPS.Statements.ResXor
public import AlgebraicRigidityIPS.Statements.DeterminantsAndIPS
public import AlgebraicRigidityIPS.Statements.HybridSwap

set_option warn.sorry false

@[expose] public section

namespace AlgebraicRigidityIPS

open Finset MvPolynomial Matrix
open scoped BigOperators Classical
open AlgebraicRigidityIPS.Rigidity
open AlgebraicRigidityIPS.LocalMaps
open AlgebraicRigidityIPS.Expansion
open AlgebraicRigidityIPS.PolynomialModels
open AlgebraicRigidityIPS.DeterminantsAndIPS
open AlgebraicRigidityIPS.PolynomialCalculus
open AlgebraicRigidityIPS.BooleanPolynomials
open AlgebraicRigidityIPS.HybridSwap
open AlgebraicRigidityIPS.ResXor

theorem legendreHankelF2_superlog_rigidity_any_delta {p B u v : ℕ} [Fact p.Prime]
    (hp_B : 2 ^ B ≤ p) (hB64 : 64 ≤ B)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hBu : 32 * v ≤ B * u)
    (hDk_le : 2 * (2 * (B * u / (32 * v))) ≤ 2 ^ (B / 8)) :
    δ * ((p : ℝ) ^ 2) <
      (matrixRigidity (legendreHankelF2 p) ((B * u / (32 * v)) * (B / 2) - 1) : ℝ) := by
  sorry

theorem circulantLegendreToeplitzF2_superlog_rigidity_any_delta {p B u v : ℕ} [Fact p.Prime]
    (hp_B : 2 ^ B ≤ p) (hB64 : 64 ≤ B)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hBu : 32 * v ≤ B * u)
    (hDk_le : 2 * (2 * (B * u / (32 * v))) ≤ 2 ^ (B / 8)) :
    δ * ((p : ℝ) ^ 2) <
      (matrixRigidity (circulantLegendreToeplitzF2 p) ((B * u / (32 * v)) * (B / 2) - 1) : ℝ) := by
  sorry

theorem tensor3_quad_f2_cp_superlog_rigidity {p B u v : ℕ} [Fact p.Prime]
    (hp_B : 2 ^ B ≤ p) (hB64 : 64 ≤ B)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hdyadic : (1 : ℝ) ≤ (2 : ℝ) ^ v * (1 - 2 * δ) ^ u)
    (hBu : 48 * v ≤ B * u)
    (hDk_le : 4 * (2 * (B * u / (48 * v))) ≤ 2 ^ (B / 8)) :
    δ * ((p : ℝ) * ((p * (p - 1) / 2 : ℕ) : ℝ)) <
      (tensor3CPRigidity (tensor3QuadF2 p) ((B * u / (48 * v)) * (2 * B) - 1) : ℝ) := by
  sorry

theorem bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional (k : ℕ) (hk : 2 ^ 103 ≤ k) :
    ∃ (spec : Goldreich4Spec (2 * k) (2 * k + 1) 3) (y : Fin (2 * k + 1) → ZMod 2),
      spec.toPrinter.Avoids y ∧
      (∀ pf : NSProof (ZMod 2) (2 * k) (goldreich4PCAxioms spec y), k / 2 ^ 99 ≤ pf.degree) ∧
      (∀ pf : PCProof (ZMod 2) (2 * k) (goldreich4PCAxioms spec y),
        k / 2 ^ 99 ≤ pf.varDegree ∧ 2 ^ (k / 2 ^ 204) ≤ pf.monomialSize) ∧
      (∀ pf : PCProof (ZMod 2) (2 * (2 * k)) (goldreich4PCRAxioms spec y),
        k / 2 ^ 99 ≤ pf.varDegree ∧ 2 ^ (k / 2 ^ 204) ≤ pf.monomialSize) := by
  sorry

theorem bounty4b_goldreich4_resxor_width_omega_m {m N Δ_Q s_max D : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (y : Fin N → ZMod 2) (hD5 : 5 ≤ D) (hD : 192 * D ≤ s_max)
    (pf : ResXorProof spec y) :
    D ≤ 3 * pf.maxPolyDeg ∧ pf.maxPolyDeg ≤ pf.maxWidth := by
  sorry

theorem goldreich4_resxor_complete {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) :
    Nonempty (ResXorProof spec y) ↔ spec.toPrinter.Avoids y := by
  sorry

theorem wave37_mac_resxor_entropy_and_bounty4b_master (k : ℕ) (hk : 2 ^ 103 ≤ k) :
    (∀ b (z₀ : IPVec b) (U : Submodule (ZMod 2) (IPVec b)) (L : IPVec b →ₗ[ZMod 2] ZMod 2),
      |∑ u : U, signZ2 (ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) + L u.1)| ≤ (2 : ℤ) ^ b) ∧
    (∀ b (_hb : 1 ≤ b) (z₀ : IPVec b) (U : Submodule (ZMod 2) (IPVec b)),
      (∀ u : U, ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) = 1) → 2 * Fintype.card U ≤ 2 ^ b) ∧
    (∀ b n, 1 ≤ n → (2 ^ (2 * b)) ^ n < 2 ^ n * (ipFiber b 0).card ^ n) ∧
    (∀ w : ℕ,
      (∏ j : Fin w, (BoolPoly.var (⟨2 * j.val, evenLiteralIndex_lt j⟩ : Fin (2 * w)) +
                     BoolPoly.var (⟨2 * j.val + 1, oddLiteralIndex_lt j⟩ : Fin (2 * w)))).supp.card = 2 ^ w) ∧
    (∃ (spec : Goldreich4Spec (2 * k) (2 * k + 1) 3) (y : Fin (2 * k + 1) → ZMod 2),
      spec.toPrinter.Avoids y ∧
      (∀ pf : NSProof (ZMod 2) (2 * k) (goldreich4PCAxioms spec y), k / 2 ^ 99 ≤ pf.degree) ∧
      (∀ pf : PCProof (ZMod 2) (2 * k) (goldreich4PCAxioms spec y),
        k / 2 ^ 99 ≤ pf.varDegree ∧ 2 ^ (k / 2 ^ 204) ≤ pf.monomialSize) ∧
      (∀ pf : PCProof (ZMod 2) (2 * (2 * k)) (goldreich4PCRAxioms spec y),
        k / 2 ^ 99 ≤ pf.varDegree ∧ 2 ^ (k / 2 ^ 204) ≤ pf.monomialSize) ∧
      (∀ pf : ResXorProof spec y, k / 2 ^ 99 ≤ 3 * pf.maxPolyDeg ∧ pf.maxPolyDeg ≤ pf.maxWidth)) := by
  sorry

theorem mignon_ressayre_hessian_lb_any_field {K V : Type*} [Field K] [Fintype V]
    {n : ℕ} {f : MvPolynomial V K} (hdet : HasExactDet n f) (a : V → K)
    (hzero : MvPolynomial.eval a f = 0) :
    (hessianMatrix f a).rank ≤ 2 * n := by
  sorry

theorem hc4_exact_det_lb_f2 :
    MvPolynomial.eval hc4ZeroWitness (hcPolyF2 4) = 0 ∧
    12 ≤ (hessianMatrix (hcPolyF2 4) hc4ZeroWitness).rank ∧
    ∀ n : ℕ, HasExactDet n (hcPolyF2 4) → 6 ≤ n := by
  sorry

theorem orderOblivious_roabp_ipsLin_exp_lb_f2 {m w : ℕ} (hm : 1 ≤ m)
    (ord : ObliviousVar m ≃ Fin (Fintype.card (ObliviousVar m)))
    (pf : IPSLinRefutation (ZMod 2) (ObliviousVar m) (obliviousAxiomsF2 m))
    (P : ∀ i : Fin (Fintype.card (K2mEdge m × Bool)),
      AnyOrderRoABP (ZMod 2) (ObliviousVar m) ord w (pf.cofactors i.castSucc)) :
    2 ^ m ≤ 2 * m * w := by
  sorry

theorem wave36b_hybrid_swap_fmm_and_bounty4b_master (k : ℕ) (hk : 2 ^ 100 ≤ k) :
    (∀ x y u v : Bool, swap1Bit x y u v = id1Bit x y u v - singlet1Bit x y * singlet1Bit u v) ∧
    (∀ lam i : ℕ, i ≤ lam → swapRowRank lam i * swapColRank lam i ≤ 12 ^ lam) ∧
    ((1 : ℝ) / 8 < Real.logb 2 (12 / 11) ∧
     Real.logb 2 (12 / 11) < 1 / 7 ∧
     1 / 7 < Real.logb 2 (4 / Real.logb 2 12) ∧
     Real.logb 2 (4 / Real.logb 2 12) < 1 / 6 ∧
     (1 : ℝ) / 6 < 1 / 2) ∧
    (∀ f : ℕ, ttnBits f ≤ 4 * f) ∧
    (∀ β γ : ℚ, 2 * β ≤ γ → 1 + β < 2 - 2 * γ → β < 1 / 5) ∧
    (∃ (spec : Goldreich4Spec (2 * k) (2 * k + 1) 3) (y : Fin (2 * k + 1) → ZMod 2),
      spec.toPrinter.Avoids y ∧
      (∃ E : DualLinear (2 * k), E.evalMon ∅ = 1 ∧
        ∀ (i : Fin (2 * k + 1)) (S : Finset (Fin (2 * k))),
          S.card + 2 ≤ k / 2 ^ 99 →
          E.eval (BoolPoly.monomial S * pinPoly spec.toPrinter y i) = 0) ∧
      IsEmpty (SyzygyDegDCert (k / 2 ^ 99) spec.toPrinter y) ∧
      (∀ t : SplitBranchTree spec.toPrinter y, k / 2 ^ 99 < t.depth + 2) ∧
      (∀ (D₀ : ℕ) (t : SplitBranchSyzygyTree D₀ spec.toPrinter y),
        k / 2 ^ 99 < D₀ + t.depth)) := by
  sorry

end AlgebraicRigidityIPS
