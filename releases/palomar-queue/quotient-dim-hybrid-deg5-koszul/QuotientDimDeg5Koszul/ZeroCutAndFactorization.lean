module

public import QuotientDimDeg5Koszul.CosetDicksonBase
public import QuotientDimDeg5Koszul.UnstructuredDeg4Base

/-!
# Exact `deg4GateCount ≤ 1` Zero-Cut Collapse & `4s + 6` Exterior Factorization Rigidity

Front A (Sections 1.1–1.2):
1. Exact zero-cut single-gate collapse (`single_high_deg_gate_zero_cut_collapse`) and zero-cut
   `d_mix` / `d₂` `MM_n` bounds (`track36_single_deg4_zero_cut_dmix_mm`, `track36_single_deg4_zero_cut_mm`).
2. Exterior factorization rigidity at `min_rank ≥ 4s + 6` (`wedge22_mem_span_implies_factors_mem_span`),
   generalized alternating-span peeling (`peel_alt2_span_to_min_rank_add`), exact cubic bridge
   (`sum_lin_mul_quad_isDegLe2_iff_wedge12`), and the sharp `6 × 6` `s = 2, min_rank = 6`
   counterexample (`factorization_rigidity_s2_rank6_counterexample`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QuotientDimDeg5Koszul.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-! ## Section 1: Front A — Single-Gate Zero-Cut Collapse, Exterior Factorization Rigidity
(`4s + 6`), Quotient-Dimension `degQuotDim 3 ≤ t₄` Unstructured Deg-4 `MM_n`, & `Wall 36A` -/

section FrontAQuotientDim

/-- Fast `IsDegLe` pull-back along any additive map (avoids `Module (ZMod 2)` / `Submodule.subtype`
instance-unification overhead!). -/
lemma f2DerivIter_comp_add {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    (φ : E₁ → E₂) (hadd : ∀ x y, φ (x + y) = φ x + φ y) :
    ∀ {k : ℕ} (dirs : Fin k → E₁) (f : E₂ → ZMod 2) (x : E₁),
      f2DerivIter dirs (fun y => f (φ y)) x = f2DerivIter (fun i => φ (dirs i)) f (φ x)
  | 0, _, _, _ => rfl
  | k + 1, dirs, f, x => by
    simp only [f2DerivIter, f2Deriv]
    rw [f2DerivIter_comp_add φ hadd (fun i => dirs i.succ) f (x + dirs 0),
        f2DerivIter_comp_add φ hadd (fun i => dirs i.succ) f x, hadd]

/-- Fast `IsDegLe` pull-back along any additive map `φ : E₁ → E₂`.
Using `{g}` as the return function avoids higher-order unification unfolding `IsDegLe`. -/
lemma isDegLe_comp_add {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂] {d : ℕ}
    (φ : E₁ → E₂) (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    {f : E₂ → ZMod 2} (hf : IsDegLe d f)
    {g : E₁ → ZMod 2} (hg : ∀ x, g x = f (φ x) := by intro _; rfl) :
    IsDegLe d g := fun dirs x => by
  have heq : g = fun y => f (φ y) := funext hg
  rw [heq, f2DerivIter_comp_add φ hadd dirs f x]; exact hf _ _

/-- Fast `IsDegLe 2` proof for a product of two affine functions `(L₁ x + c₁) * (L₂ x + c₂)`
on any `ZMod 2`-module `E`, avoiding higher-order `whnf` unification on `IsDegLe`. -/
lemma isDegLe_aff_mul_aff {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L₁ L₂ : E →ₗ[ZMod 2] ZMod 2) (c₁ c₂ : ZMod 2)
    {g : E → ZMod 2} (hg : ∀ x, g x = (L₁ x + c₁) * (L₂ x + c₂) := by intro _; rfl) :
    IsDegLe 2 g := by
  have heq : g = fun x => (L₁ x + c₁) * (L₂ x + c₂) := funext hg
  rw [heq]
  exact isDegLe_mul (isDegLe_add (isDegLe_linear 1 (le_refl 1) L₁) (isDegLe_const 1 c₁))
    (isDegLe_add (isDegLe_linear 1 (le_refl 1) L₂) (isDegLe_const 1 c₂))

open Classical in
/-- Monotonicity of `f2MMTensorRank` in the extracted matrix dimension `c₁ ≤ c₂`. -/
lemma f2MMTensorRank_le_of_le {c₁ c₂ : ℕ} (hle : c₁ ≤ c₂) :
    f2MMTensorRank c₁ ≤ f2MMTensorRank c₂ := by
  have hex : ∃ R, Nonempty (MMRectBilinearDecomp (ZMod 2) c₂ c₂ c₂ R) :=
    ⟨c₂ * c₂ * c₂, ⟨mmRectBilinearDecomp_schoolbook (ZMod 2) c₂ c₂ c₂⟩⟩
  obtain ⟨D⟩ := Nat.find_spec hex
  have hle' : f2MMTensorRank c₁ ≤ Nat.find hex := mmRectTensorRank_le_of_decomp
    { U := fun r a b => D.U r (Fin.castLE hle a) (Fin.castLE hle b)
      V := fun r c d => D.V r (Fin.castLE hle c) (Fin.castLE hle d)
      W := fun r i j => D.W r (Fin.castLE hle i) (Fin.castLE hle j)
      spec := fun i j a b c d => by
        have h := D.spec (Fin.castLE hle i) (Fin.castLE hle j) (Fin.castLE hle a)
          (Fin.castLE hle b) (Fin.castLE hle c) (Fin.castLE hle d)
        simpa [Fin.ext_iff] using h }
  exact hle'

/-! ### 1.1 Exact `deg4GateCount ≤ 1` Zero-Cut Collapse (Zero Extra Cuts, Arbitrary Lone-Gate Degree!) -/

lemma isDeg3ClosedOnGoodGates_of_unstructured22 {N m : ℕ} {P : MCProgram N m}
    (h22 : IsDeg3OrUnstructured22Program P) : IsDeg3ClosedOnGoodGates P := by
  intro g hg _
  obtain ⟨L₁, L₂, hgate, hbranch⟩ := h22 g hg
  rcases hbranch with ⟨_, hu3, hv3⟩ | ⟨hu2, hv2⟩
  · exact ⟨L₁, L₂, hgate, hu3, hv3⟩
  · exact ⟨L₁, L₂, hgate, isDegLe_mono (by omega) hu2, isDegLe_mono (by omega) hv2⟩

/-- In any program with `deg4GateCount P ≤ 1`, EVERY `IsDegLe 3` affine combination of wires
places coefficient `0` on the lone `¬ IsDegLe 3` wire (if any)! -/
lemma coeff_eq_zero_of_not_isDegLe3_of_deg4GateCount_le_one {N m : ℕ} (P : MCProgram N m)
    (hcnt : deg4GateCount P ≤ 1)
    (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2)
    (h3 : IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x))
    (j₀ : Fin (N + m)) (hj₀ : ¬ IsDegLe 3 (P.wireZ2 j₀)) :
    α j₀ = 0 := by
  classical
  have huniq : ∀ j : Fin (N + m), ¬ IsDegLe 3 (P.wireZ2 j) → j = j₀ := by
    intro j hj
    have hnot_in : ∀ k : Fin (N + m), ¬ IsDegLe 3 (P.wireZ2 k) → N ≤ k.1 := by
      intro k hk
      by_contra hlt; push Not at hlt; apply hk
      have hlin : P.wireZ2 k = coordLin ⟨k.1, hlt⟩ :=
        funext fun y => mcProgram_input_wire_eq P ⟨k.1, hlt⟩ y
      rw [hlin]; exact isDegLe_linear 3 (by omega) _
    have hjN := hnot_in j hj
    have hj₀N := hnot_in j₀ hj₀
    let g : Fin m := ⟨j.1 - N, by omega⟩
    let g₀ : Fin m := ⟨j₀.1 - N, by omega⟩
    let S : Finset (Fin m) := Finset.univ.filter fun g' : Fin m => ¬ IsDegLe 3 (P.wireZ2 ⟨N + g'.1, by omega⟩)
    have hgS : g ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have heq : (⟨N + g.1, by omega⟩ : Fin (N + m)) = j := Fin.ext (by dsimp only [g]; omega)
      rwa [heq]⟩
    have hg₀S : g₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have heq : (⟨N + g₀.1, by omega⟩ : Fin (N + m)) = j₀ := Fin.ext (by dsimp only [g₀]; omega)
      rwa [heq]⟩
    have hcard : S.card ≤ 1 := by simpa [deg4GateCount, S] using hcnt
    have hgeq : g = g₀ := Finset.card_le_one.mp hcard g hgS g₀ hg₀S
    have hval : g.1 = g₀.1 := congrArg Fin.val hgeq
    exact Fin.ext (by dsimp only [g, g₀] at hval; omega)
  by_contra hne
  rcases zmod2_eq_zero_or_one (α j₀) with h0 | h1
  · exact hne h0
  · apply hj₀
    have hfn : P.wireZ2 j₀ =
        (fun x => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) +
        (fun _ => c₀) +
        (fun x => ∑ j ∈ Finset.univ.erase j₀, α j * P.wireZ2 j x) := by
      funext x; simp only [Pi.add_apply]
      rw [← Finset.add_sum_erase Finset.univ (fun j => α j * P.wireZ2 j x) (Finset.mem_univ j₀),
        h1, one_mul]
      set S' := ∑ j ∈ Finset.univ.erase j₀, α j * P.wireZ2 j x
      calc P.wireZ2 j₀ x
          = P.wireZ2 j₀ x + (c₀ + c₀) + (S' + S') := by simp [zmod2_add_self]
        _ = (c₀ + (P.wireZ2 j₀ x + S')) + c₀ + S' := by ring
    rw [hfn]
    refine isDegLe_add (isDegLe_add h3 (isDegLe_const 3 c₀))
      (isDegLe_sum (Finset.univ.erase j₀) _ fun j hj => ?_)
    have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have hj3 : IsDegLe 3 (P.wireZ2 j) := by by_contra hnot; exact hj_ne (huniq j hnot)
    exact isDegLe_smul (α j) hj3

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
            c₀ + ∑ j : Fin (N + m), α j * P'.wireZ2 j x) := by
  classical
  have hgate_pick : ∀ (g : ℕ) (hg : g < m),
      ∃ gate' : MCGate N g,
        (IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
          (∀ j : Fin (N + g), gate'.lhs.mask j = true → IsDegLe 3 (P.wireZ2 ⟨j.1, by omega⟩)) ∧
          (∀ j : Fin (N + g), gate'.rhs.mask j = true → IsDegLe 3 (P.wireZ2 ⟨j.1, by omega⟩)) ∧
          (∀ x : Fin N → ZMod 2,
            P.wireZ2 ⟨N + g, by omega⟩ x =
              (boolToZ2 gate'.lhs.const + ∑ j : Fin (N + g), boolToZ2 (gate'.lhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
              (boolToZ2 gate'.rhs.const + ∑ j : Fin (N + g), boolToZ2 (gate'.rhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))) ∧
        (¬ IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
          gate' = ⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩) := by
    intro g hg
    by_cases h3 : IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩)
    · obtain ⟨L₁, L₂, hgate, hu3, hv3⟩ := hclosed g hg h3
      have hmask_ok : ∀ (L : MCAffine (N + g)),
          IsDegLe 3 (fun x => boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) →
          ∀ j : Fin (N + g), L.mask j = true → IsDegLe 3 (P.wireZ2 ⟨j.1, by omega⟩) := by
        intro L hL3 j hj
        by_contra hnot3
        let αL : Fin (N + m) → ZMod 2 := fun k =>
          if h : k.1 < N + g then boolToZ2 (L.mask ⟨k.1, h⟩) else 0
        have hsum_eq : ∀ x, boolToZ2 L.const + ∑ k : Fin (N + m), αL k * P.wireZ2 k x =
            boolToZ2 L.const + ∑ j' : Fin (N + g), boolToZ2 (L.mask j') * P.wireZ2 ⟨j'.1, by omega⟩ x := fun x => by
          congr 1
          calc ∑ k : Fin (N + m), αL k * P.wireZ2 k x
              = ∑ k ∈ Finset.univ.filter (fun k : Fin (N + m) => k.1 < N + g), αL k * P.wireZ2 k x := by
                symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; simp [αL, hk]
            _ = ∑ j' : Fin (N + g), boolToZ2 (L.mask j') * P.wireZ2 ⟨j'.1, by omega⟩ x := by
                refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                · intro j' _; exact ⟨⟨j'.1, by omega⟩, by simp [j'.isLt], Fin.ext rfl⟩
                · intro k hk; have hlt := (Finset.mem_filter.mp hk).2; simp [αL, hlt]
        have h3' : IsDegLe 3 (fun x => boolToZ2 L.const + ∑ k : Fin (N + m), αL k * P.wireZ2 k x) := by
          have hfn : (fun x => boolToZ2 L.const + ∑ k : Fin (N + m), αL k * P.wireZ2 k x) =
              fun x => boolToZ2 L.const + ∑ j' : Fin (N + g), boolToZ2 (L.mask j') * P.wireZ2 ⟨j'.1, by omega⟩ x :=
            funext hsum_eq
          rw [hfn]; exact hL3
        have hzero := coeff_eq_zero_of_not_isDegLe3_of_deg4GateCount_le_one P hcnt
          (boolToZ2 L.const) αL h3' ⟨j.1, by omega⟩ hnot3
        have hval : αL ⟨j.1, by omega⟩ = 1 := by simp [αL, j.isLt, hj, boolToZ2]
        rw [hval] at hzero; exact one_ne_zero hzero
      exact ⟨⟨L₁, L₂⟩, fun _ => ⟨hmask_ok L₁ hu3, hmask_ok L₂ hv3, hgate⟩, fun hnot => absurd h3 hnot⟩
    · exact ⟨⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩, fun h3' => absurd h3' h3, fun _ => rfl⟩
  choose gates' hgates'_good hgates'_bad using hgate_pick
  let P' : MCProgram N m := mkMCProgram m gates'
  have hP'_wires : ∀ (idx : ℕ) (hidx : idx < N + m),
      (IsDegLe 3 (P.wireZ2 ⟨idx, hidx⟩) → P'.wireZ2 ⟨idx, hidx⟩ = P.wireZ2 ⟨idx, hidx⟩) ∧
      (¬ IsDegLe 3 (P.wireZ2 ⟨idx, hidx⟩) → P'.wireZ2 ⟨idx, hidx⟩ = 0) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx
        by_cases hin : idx < N
        · have h3 : IsDegLe 3 (P.wireZ2 ⟨idx, hidx⟩) := by
            have hlin : P.wireZ2 ⟨idx, hidx⟩ = coordLin ⟨idx, hin⟩ :=
              funext fun y => mcProgram_input_wire_eq P ⟨idx, hin⟩ y
            rw [hlin]; exact isDegLe_linear 3 (by omega) _
          refine ⟨fun _ => funext fun x => ?_, fun hnot => absurd h3 hnot⟩
          rw [mcProgram_input_wire_eq P' ⟨idx, hin⟩ x, mcProgram_input_wire_eq P ⟨idx, hin⟩ x]
        · let g : ℕ := idx - N
          have hg : g < m := by omega
          have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g, by omega⟩ := Fin.ext (by dsimp only [g]; omega)
          rw [hidx_eq]
          constructor
          · intro h3
            have ⟨hml, hmr, hgate⟩ := hgates'_good g hg h3
            funext x
            rw [mkMCProgram_gate_wire_eq m gates' g hg x, hgate x]
            congr 1
            · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
              cases hm : (gates' g hg).lhs.mask j
              · simp [boolToZ2]
              · rw [(ih j.1 (by omega) (by omega)).1 (hml j hm)]
            · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
              cases hm : (gates' g hg).rhs.mask j
              · simp [boolToZ2]
              · rw [(ih j.1 (by omega) (by omega)).1 (hmr j hm)]
          · intro hnot; funext x
            rw [mkMCProgram_gate_wire_eq m gates' g hg x, hgates'_bad g hg hnot]; simp [boolToZ2]
  have hP'_deg3 : IsDegLeProgram 3 P' := fun i => by
    by_cases h3 : IsDegLe 3 (P.wireZ2 i)
    · rw [(hP'_wires i.1 i.isLt).1 h3]; exact h3
    · rw [(hP'_wires i.1 i.isLt).2 h3]; exact isDegLe_const 3 0
  have hP'_dim : degQuotDim P' 2 ≤ degQuotDim P 2 := by
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    by_cases h3 : IsDegLe 3 (P.wireZ2 i)
    · have hfn : (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => P'.wireZ2 i x.1) =
          fun x => P.wireZ2 i x.1 := funext fun x => congrFun ((hP'_wires i.1 i.isLt).1 h3) x.1
      dsimp only; rw [hfn]; exact Submodule.subset_span ⟨i, rfl⟩
    · have hfn : (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => P'.wireZ2 i x.1) =
          fun _ => 0 := funext fun x => congrFun ((hP'_wires i.1 i.isLt).2 h3) x.1
      dsimp only; rw [hfn]
      have h0 : Submodule.Quotient.mk (p := degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) 2)
          (fun _ => (0 : ZMod 2)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (isDegLe_const 2 0)
      rw [h0]; exact Submodule.zero_mem _
  refine ⟨P', fun i h3 => (hP'_wires i.1 i.isLt).1 h3, fun i hnot => (hP'_wires i.1 i.isLt).2 hnot,
    hP'_deg3, hP'_dim, fun c₀ α h3 x => ?_⟩
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj3 : IsDegLe 3 (P.wireZ2 j)
  · rw [(hP'_wires j.1 j.isLt).1 hj3]
  · rw [coeff_eq_zero_of_not_isDegLe3_of_deg4GateCount_le_one P hcnt c₀ α h3 j hj3, zero_mul, zero_mul]

/-- Global quadratic `IsDegLe 3` property of every `f2MM n` output entry. -/
lemma f2MM_output_isDegLe3 {n : ℕ} (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n)) (i j : Fin n) :
    IsDegLe 3 (fun x : Fin (n * n + n * n) → ZMod 2 =>
      boolToZ2 (C.outputs (matIdx i j)).const +
        ∑ w : Fin (n * n + n * n + C.mcSize),
          boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x) := by
  let N := n * n + n * n
  have hout_eq : ∀ x : Fin N → ZMod 2,
      (((packMatPair n).symm x).1 * ((packMatPair n).symm x).2) i j =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (N + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm x).1 ((packMatPair n).symm x).2 i j
    rw [LinearEquiv.apply_symm_apply] at h1; rw [← h1]
    have h2 := congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j); rw [← h2]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]; rfl
  have hfn : (fun x : Fin N → ZMod 2 => boolToZ2 (C.outputs (matIdx i j)).const +
      ∑ w : Fin (N + C.mcSize),
        boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x) =
      fun x : Fin N → ZMod 2 => ∑ k : Fin n,
        (((packMatPair n).symm x).1 i k) * (((packMatPair n).symm x).2 k j) :=
    funext fun x => by rw [← hout_eq x, Matrix.mul_apply]
  rw [hfn]
  refine isDegLe_mono (by omega : 2 ≤ 3) (isDegLe_sum Finset.univ _ fun k _ => ?_)
  let LA : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => ((packMatPair n).symm x).1 i k
      map_add' := fun _ _ => by rw [map_add]; rfl
      map_smul' := fun _ _ => by rw [map_smul]; rfl }
  let LB : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => ((packMatPair n).symm x).2 k j
      map_add' := fun _ _ => by rw [map_add]; rfl
      map_smul' := fun _ _ => by rw [map_smul]; rfl }
  exact isDegLe_mul (isDegLe_linear 1 (le_refl 1) LA) (isDegLe_linear 1 (le_refl 1) LB)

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
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program)) ≤ 3150 * C.mcSize := by
  obtain ⟨P', hgood, hbad, hP'_deg3, _, hcomb⟩ :=
    single_high_deg_gate_zero_cut_collapse C.program hclosed hcnt
  let C' : MCCircuit (n * n + n * n) (n * n) := ⟨C.mcSize, P', C.outputs⟩
  have hcomp' : C'.computes (f2MM n) := by
    intro x; funext outIdx
    have hn_pos : 0 < n := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) outIdx.isLt)
    let i : Fin n := ⟨outIdx.1 / n, Nat.div_lt_of_lt_mul (by omega)⟩
    let j : Fin n := ⟨outIdx.1 % n, Nat.mod_lt _ hn_pos⟩
    have hout_eq_idx : matIdx i j = outIdx := by
      apply Fin.ext; unfold matIdx; rw [matRectIdx_val]; dsimp only [i, j]; rw [mul_comm]; exact Nat.div_add_mod outIdx.1 n
    have hz : boolToZ2 (C'.eval x outIdx) = boolToZ2 (f2MM n x outIdx) := by
      rw [← congrFun (hcomp x) outIdx, ← hout_eq_idx]
      change boolToZ2 ((C.outputs (matIdx i j)).eval (P'.allWires x)) =
        boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires x))
      have hEval : ∀ (Q : MCProgram (n * n + n * n) C.mcSize),
          boolToZ2 ((C.outputs (matIdx i j)).eval (Q.allWires x)) =
            boolToZ2 (C.outputs (matIdx i j)).const +
              ∑ w : Fin (n * n + n * n + C.mcSize),
                boolToZ2 ((C.outputs (matIdx i j)).mask w) * Q.wireZ2 w (fun k => boolToZ2 (x k)) := by
        intro Q
        have hwire : Q.allWires x = Q.allWires (fun k => z2ToBool (boolToZ2 (x k))) := by
          congr 1; funext k; exact (z2ToBool_boolToZ2 (x k)).symm
        rw [hwire]; simp only [MCAffine.eval, MCAffine.evalZ2, MCProgram.wireZ2, boolToZ2_z2ToBool]
      rw [hEval P', hEval C.program]
      exact (hcomb _ _ (f2MM_output_isDegLe3 C hcomp i j) (fun k => boolToZ2 (x k))).symm
    have := congrArg z2ToBool hz; simpa [z2ToBool_boolToZ2] using this
  have hB_le : mixedCubicSpanDimB P' ≤ mixedCubicSpanDimB C.program := by
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    by_cases h3 : IsDegLe 3 (C.program.wireZ2 i)
    · have hfn : (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => P'.wireZ2 i x.1) =
          fun x => C.program.wireZ2 i x.1 := funext fun x => congrFun (hgood i h3) x.1
      dsimp only; rw [hfn]; exact Submodule.subset_span ⟨i, rfl⟩
    · have hfn : (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => P'.wireZ2 i x.1) =
          fun _ => 0 := funext fun x => congrFun (hbad i h3) x.1
      dsimp only; rw [hfn]
      have h0 : Submodule.Quotient.mk (p := deg2PureBSubmodule (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)))
          (fun _ => (0 : ZMod 2)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left (isDegLe_const 2 0))
      rw [h0]; exact Submodule.zero_mem _
  have hA_le : mixedCubicSpanDimA P' ≤ mixedCubicSpanDimA C.program := by
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    by_cases h3 : IsDegLe 3 (C.program.wireZ2 i)
    · have hfn : (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => P'.wireZ2 i x.1) =
          fun x => C.program.wireZ2 i x.1 := funext fun x => congrFun (hgood i h3) x.1
      dsimp only; rw [hfn]; exact Submodule.subset_span ⟨i, rfl⟩
    · have hfn : (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => P'.wireZ2 i x.1) =
          fun _ => 0 := funext fun x => congrFun (hbad i h3) x.1
      dsimp only; rw [hfn]
      have h0 : Submodule.Quotient.mk (p := deg2PureASubmodule (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)))
          (fun _ => (0 : ZMod 2)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left (isDegLe_const 2 0))
      rw [h0]; exact Submodule.zero_mem _
  have hmono : n - Nat.sqrt (d_mix C.program) ≤ n - Nat.sqrt (d_mix P') :=
    Nat.sub_le_sub_left (Nat.sqrt_le_sqrt (min_le_min hB_le hA_le)) n
  exact le_trans (f2MMTensorRank_le_of_le hmono) (track30_deg3_mc_f2mm_d_mix C' hcomp' hP'_deg3)

/-- Immediate `degQuotDim 2` corollary of `track36_single_deg4_zero_cut_dmix_mm` (`0` cuts vs `5`!). -/
theorem track36_single_deg4_zero_cut_mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ 1) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize := by
  have hmono : n - Nat.sqrt (degQuotDim C.program 2) ≤ n - Nat.sqrt (d_mix C.program) :=
    Nat.sub_le_sub_left (Nat.sqrt_le_sqrt (d_mix_le_cubicSpanDim C.program)) n
  exact le_trans (f2MMTensorRank_le_of_le hmono)
    (track36_single_deg4_zero_cut_dmix_mm C hcomp (isDeg3ClosedOnGoodGates_of_unstructured22 h22) hcnt)

/-! ### 1.2 Exterior Factorization Rigidity (`4s + 6`), General Peeling, & Cubic Bridge -/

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
    (∃ b : Fin s → ZMod 2, β.bilin = ∑ i : Fin s, b i • (ω i).bilin) := by
  have hcomb_rk : ∀ c : Fin 2 → ZMod 2, c ≠ 0 →
      2 * s + 6 ≤ finrank (ZMod 2) (LinearMap.range (c 0 • α.bilin + c 1 • β.bilin)) := by
    intro c hc
    by_contra hlt; push Not at hlt
    let Ωc : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 := c 0 • α.bilin + c 1 • β.bilin
    have hΩc_alt : ∀ x : E, Ωc x x = 0 := fun x => by simp [Ωc, α.alt x, β.alt x]
    have hΩc_even : Even (finrank (ZMod 2) (LinearMap.range Ωc)) :=
      even_finrank_range_alternating (finrank (ZMod 2) E) rfl Ωc hΩc_alt
    have hΩc_le : finrank (ZMod 2) (LinearMap.range Ωc) ≤ 2 * (s + 2) := by
      rcases hΩc_even with ⟨k, hk⟩
      have hlt' : finrank (ZMod 2) (LinearMap.range Ωc) < 2 * s + 6 := hlt
      omega
    obtain ⟨I, hI_codim, hI_iso⟩ := alternating_exists_isotropic_codim_le (s + 2) Ωc hΩc_alt hΩc_le
    have hvan_I : ∀ x₁ x₂ x₃ x₄ : I,
        wedge22EvalBilin α.bilin β.bilin x₁.1 x₂.1 x₃.1 x₄.1 = 0 := by
      intro x₁ x₂ x₃ x₄
      rcases zmod2_eq_zero_or_one (c 0) with hc0 | hc0
      · rcases zmod2_eq_zero_or_one (c 1) with hc1 | hc1
        · exfalso; exact hc (funext fun k => by fin_cases k <;> assumption)
        · have hβ0 : ∀ u v : I, β.bilin u.1 v.1 = 0 := fun u v => by
            have := hI_iso u.1 u.2 v.1 v.2; simpa [Ωc, hc0, hc1] using this
          unfold wedge22EvalBilin
          rw [hβ0 x₃ x₄, hβ0 x₂ x₄, hβ0 x₂ x₃, hβ0 x₁ x₂, hβ0 x₁ x₃, hβ0 x₁ x₄]; ring
      · have hα_eq : ∀ u v : I, α.bilin u.1 v.1 = c 1 * β.bilin u.1 v.1 := fun u v => by
          have h := hI_iso u.1 u.2 v.1 v.2
          simp only [Ωc, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hc0, one_mul] at h
          calc α.bilin u.1 v.1
              = (α.bilin u.1 v.1 + c 1 * β.bilin u.1 v.1) + c 1 * β.bilin u.1 v.1 := by
                rw [add_assoc, zmod2_add_self, add_zero]
            _ = c 1 * β.bilin u.1 v.1 := by rw [h, zero_add]
        have hres : wedge22EvalBilin α.bilin β.bilin x₁.1 x₂.1 x₃.1 x₄.1 =
            c 1 * wedge22EvalBilin β.bilin β.bilin x₁.1 x₂.1 x₃.1 x₄.1 := by
          unfold wedge22EvalBilin
          rw [hα_eq x₁ x₂, hα_eq x₁ x₃, hα_eq x₁ x₄, hα_eq x₃ x₄, hα_eq x₂ x₄, hα_eq x₂ x₃]; ring
        rw [hres, wedge22EvalBilin_self, mul_zero]
    have hrk_I : ∀ d : Fin s → ZMod 2, d ≠ 0 →
        2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, d i • ((ω i).restrict I).bilin)) := by
      intro d hd
      have hres_eq : (∑ i : Fin s, d i • ((ω i).restrict I).bilin) =
          restrictBilin (∑ i : Fin s, d i • (ω i).bilin) I := by
        refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
        simp [Alt2FormOn.restrict, restrictBilin, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [hres_eq]
      have h1 := finrank_range_restrict_ge (∑ i : Fin s, d i • (ω i).bilin) I
      have h2 := hrk d hd; omega
    have hsum_I : ∀ x₁ x₂ x₃ x₄ : I,
        ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j : Fin s => i < j),
          γ i j * wedge22EvalBilin ((ω i).restrict I).bilin ((ω j).restrict I).bilin x₁ x₂ x₃ x₄ = 0 := fun x₁ x₂ x₃ x₄ => by
      have h := hmem x₁.1 x₂.1 x₃.1 x₄.1; rw [hvan_I x₁ x₂ x₃ x₄] at h; exact h.symm
    have hγ0 := exterior_wedge_pair_linear_independent (fun i => (ω i).restrict I) hrk_I γ hsum_I
    obtain ⟨v₁, v₂, v₃, v₄, hvne⟩ := hne
    apply hvne; rw [hmem v₁ v₂ v₃ v₄]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => by
      rw [hγ0 i j (Finset.mem_filter.mp hj).2, zero_mul]
  have hloc : ∀ v : E,
      (∃ a : Fin s → ZMod 2, α.bilin v = ∑ i : Fin s, a i • (ω i).bilin v) ∧
      (∃ b : Fin s → ZMod 2, β.bilin v = ∑ i : Fin s, b i • (ω i).bilin v) := by
    intro v
    let Hv : Submodule (ZMod 2) E := ⨅ i : Fin s, LinearMap.ker ((ω i).bilin v)
    have hHv_codim : finrank (ZMod 2) E - finrank (ZMod 2) Hv ≤ s :=
      codim_iInf_ker_le (fun i => (ω i).bilin v)
    let pairHv : Fin 2 → Alt2FormOn Hv := ![β.restrict Hv, α.restrict Hv]
    have hrk_pair : ∀ c : Fin 2 → ZMod 2, c ≠ 0 →
        2 * 2 + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ k : Fin 2, c k • (pairHv k).bilin)) := by
      intro c hc
      let c' : Fin 2 → ZMod 2 := ![c 1, c 0]
      have hc' : c' ≠ 0 := fun h0 => hc (funext fun k => by
        fin_cases k
        · exact congrFun h0 1
        · exact congrFun h0 0)
      have hres_eq : (∑ k : Fin 2, c k • (pairHv k).bilin) =
          restrictBilin (c' 0 • α.bilin + c' 1 • β.bilin) Hv := by
        refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
        rw [Fin.sum_univ_two]
        change c 0 * β.bilin x.1 y.1 + c 1 * α.bilin x.1 y.1 =
          c 1 * α.bilin x.1 y.1 + c 0 * β.bilin x.1 y.1
        ring
      rw [hres_eq]
      have h1 := finrank_range_restrict_ge (c' 0 • α.bilin + c' 1 • β.bilin) Hv
      have h2 := hcomb_rk c' hc'; omega
    have h3_Hv : ∀ w₁ w₂ w₃ : Hv,
        ∑ k : Fin 2, wedge12Eval (![(α.bilin v).comp Hv.subtype, (β.bilin v).comp Hv.subtype] k)
          (pairHv k).bilin w₁ w₂ w₃ = 0 := by
      intro w₁ w₂ w₃
      rw [Fin.sum_univ_two]
      change wedge12Eval ((α.bilin v).comp Hv.subtype) (β.restrict Hv).bilin w₁ w₂ w₃ +
        wedge12Eval ((β.bilin v).comp Hv.subtype) (α.restrict Hv).bilin w₁ w₂ w₃ = 0
      have hcontr : wedge12Eval ((α.bilin v).comp Hv.subtype) (β.restrict Hv).bilin w₁ w₂ w₃ +
          wedge12Eval ((β.bilin v).comp Hv.subtype) (α.restrict Hv).bilin w₁ w₂ w₃ =
          wedge22EvalBilin α.bilin β.bilin v w₁.1 w₂.1 w₃.1 := by
        rw [wedge22EvalBilin_contraction]; rfl
      rw [hcontr, hmem v w₁.1 w₂.1 w₃.1]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hmem1 : w₁.1 ∈ ⨅ m : Fin s, LinearMap.ker ((ω m).bilin v) := w₁.2
      have hmem2 : w₂.1 ∈ ⨅ m : Fin s, LinearMap.ker ((ω m).bilin v) := w₂.2
      have hmem3 : w₃.1 ∈ ⨅ m : Fin s, LinearMap.ker ((ω m).bilin v) := w₃.2
      rw [Submodule.mem_iInf] at hmem1 hmem2 hmem3
      rw [wedge22EvalBilin_contraction]
      have h1 : wedge12Eval ((ω i).bilin v) (ω j).bilin w₁.1 w₂.1 w₃.1 = 0 := by
        unfold wedge12Eval; rw [hmem1 i, hmem2 i, hmem3 i]; ring
      have h2 : wedge12Eval ((ω j).bilin v) (ω i).bilin w₁.1 w₂.1 w₃.1 = 0 := by
        unfold wedge12Eval; rw [hmem1 j, hmem2 j, hmem3 j]; ring
      rw [h1, h2, add_zero, mul_zero]
    have hzero := exterior_threeForm_contraction_rigidity pairHv hrk_pair
      ![(α.bilin v).comp Hv.subtype, (β.bilin v).comp Hv.subtype] h3_Hv
    have hα_le : Hv ≤ LinearMap.ker (α.bilin v) := fun x hx => LinearMap.congr_fun (hzero 0) ⟨x, hx⟩
    have hβ_le : Hv ≤ LinearMap.ker (β.bilin v) := fun x hx => LinearMap.congr_fun (hzero 1) ⟨x, hx⟩
    exact ⟨exists_linComb_of_iInf_ker_le_ker (α.bilin v) (fun i => (ω i).bilin v) hα_le,
      exists_linComb_of_iInf_ker_le_ker (β.bilin v) (fun i => (ω i).bilin v) hβ_le⟩
  have hrk_2s : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) := fun c hc => by
    have := hrk c hc; omega
  exact ⟨local_span_implies_global_span (fun i => (ω i).bilin) hrk_2s α.bilin (fun v => (hloc v).1),
    local_span_implies_global_span (fun i => (ω i).bilin) hrk_2s β.bilin (fun v => (hloc v).2)⟩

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
            finrank (ZMod 2) (LinearMap.range Ω) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
      intro V hs
      let SV : Submodule (ZMod 2) (V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) :=
        Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V).bilin)
      by_cases hall : ∀ Ω ∈ SV, Ω ≠ 0 → 2 * (mult * s + bonus) + 2 ≤ finrank (ZMod 2) (LinearMap.range Ω)
      · refine ⟨V, le_refl V, by omega, ?_⟩
        intro Ω hΩ hne
        change 2 * (mult * finrank (ZMod 2) SV + bonus) + 2 ≤ finrank (ZMod 2) (LinearMap.range Ω)
        rw [hs]; exact hall Ω hΩ hne
      · push Not at hall
        obtain ⟨Ω, hΩ_mem, hΩ_ne, hΩ_lt⟩ := hall
        have hΩ_alt : ∀ x : V, Ω x x = 0 := by
          have hmem' : Ω ∈ Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V).bilin) := hΩ_mem
          rw [Submodule.mem_span_range_iff_exists_fun] at hmem'
          obtain ⟨c, rfl⟩ := hmem'
          intro x; simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun p _ => by rw [((B p).restrict V).alt x, mul_zero]
        have hΩ_even : Even (finrank (ZMod 2) (LinearMap.range Ω)) :=
          even_finrank_range_alternating (finrank (ZMod 2) V) rfl Ω hΩ_alt
        have hΩ_le : finrank (ZMod 2) (LinearMap.range Ω) ≤ 2 * (mult * s + bonus) := by
          rcases hΩ_even with ⟨k, hk⟩; omega
        obtain ⟨I_V, hIV_codim, hIV_iso⟩ := alternating_exists_isotropic_codim_le (mult * s + bonus) Ω hΩ_alt hΩ_le
        let V₁ : Submodule (ZMod 2) E := I_V.map V.subtype
        have hV₁_le : V₁ ≤ V := by rintro _ ⟨x, _, rfl⟩; exact x.2
        have hV₁_dim : finrank (ZMod 2) V₁ = finrank (ZMod 2) I_V := Submodule.finrank_map_subtype_eq V I_V
        let SV₁ : Submodule (ZMod 2) (V₁ →ₗ[ZMod 2] V₁ →ₗ[ZMod 2] ZMod 2) :=
          Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V₁).bilin)
        have hdrop : finrank (ZMod 2) SV₁ + 1 ≤ s := by
          rw [← hs]
          refine finrank_span_strict_lt_of_ker_rel
            (fun p : Fin L => ((B p).restrict V).bilin)
            (fun p : Fin L => ((B p).restrict V₁).bilin) ?_ ?_
          · intro c hc
            refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
            have hxy := LinearMap.congr_fun (LinearMap.congr_fun hc ⟨x.1, hV₁_le x.2⟩) ⟨y.1, hV₁_le y.2⟩
            simpa [LinearMap.sum_apply, LinearMap.smul_apply, Alt2FormOn.restrict, restrictBilin] using hxy
          · have hmem' : Ω ∈ Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V).bilin) := hΩ_mem
            rw [Submodule.mem_span_range_iff_exists_fun] at hmem'
            obtain ⟨c, hc⟩ := hmem'
            refine ⟨c, by rwa [hc], LinearMap.ext fun x => LinearMap.ext fun y => ?_⟩
            rcases x.2 with ⟨xv, hxv, hxeq⟩; rcases y.2 with ⟨yv, hyv, hyeq⟩
            have hxy := LinearMap.congr_fun (LinearMap.congr_fun hc xv) yv
            rw [hIV_iso xv hxv yv hyv] at hxy
            simpa [LinearMap.sum_apply, LinearMap.smul_apply, Alt2FormOn.restrict, restrictBilin,
              ← hxeq, ← hyeq] using hxy
        set s₁ : ℕ := finrank (ZMod 2) SV₁
        obtain ⟨V', hle', hcodim', hmin'⟩ := ih s₁ (by omega) V₁ rfl
        have hV₁_le_dim : finrank (ZMod 2) V₁ ≤ finrank (ZMod 2) V := Submodule.finrank_mono hV₁_le
        have hV'_le_dim : finrank (ZMod 2) V' ≤ finrank (ZMod 2) V₁ := Submodule.finrank_mono hle'
        have htri : mult * (s₁ * (s₁ + 1) / 2) + mult * s ≤ mult * (s * (s + 1) / 2) := by
          rw [← mul_add]; exact Nat.mul_le_mul_left mult (tri_step_le hdrop)
        have hbon : bonus * s₁ + bonus ≤ bonus * s := by
          have : bonus * s₁ + bonus = bonus * (s₁ + 1) := by ring
          rw [this]; exact Nat.mul_le_mul_left bonus hdrop
        exact ⟨V', le_trans hle' hV₁_le, by omega, hmin'⟩

/-- Exact cubic algebraic bridge for a sum of `Aff · Quad` products:
`IsDegLe 2 (∑ i, ℓ_i * q_i)` iff `∑ i, ℓ_i ∧ B_{q_i} = 0` in `Λ³(E)`. -/
theorem sum_lin_mul_quad_isDegLe2_iff_wedge12 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {s : ℕ} {ℓ : Fin s → (E →ₗ[ZMod 2] ZMod 2)} {q : Fin s → E → ZMod 2}
    (hq : ∀ i, IsDegLe 2 (q i))
    (Bq : Fin s → E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (hBq : ∀ i x y, Bq i x y = polarForm (q i) x y) :
    IsDegLe 2 (fun x => ∑ i : Fin s, ℓ i x * q i x) ↔
      ∀ v₁ v₂ v₃ : E, ∑ i : Fin s, wedge12Eval (ℓ i) (Bq i) v₁ v₂ v₃ = 0 := by
  have hterm : ∀ i (v₁ v₂ v₃ x : E),
      f2DerivIter ![v₁, v₂, v₃] (fun z => ℓ i z * q i z) x = wedge12Eval (ℓ i) (Bq i) v₁ v₂ v₃ := by
    intro i v₁ v₂ v₃ x
    have h1 := f2Deriv_three_mul_deg1_deg2 (isDegLe_linear 1 (le_refl 1) (ℓ i)) (hq i) v₁ v₂ v₃ x
    have hL : ∀ v z, f2Deriv v (fun y => ℓ i y) z = ℓ i v := fun v z => by
      change ℓ i (z + v) + ℓ i z = ℓ i v; rw [map_add]
      calc ℓ i z + ℓ i v + ℓ i z = (ℓ i z + ℓ i z) + ℓ i v := by ring
        _ = ℓ i v := by rw [zmod2_add_self, zero_add]
    change f2Deriv v₁ (f2Deriv v₂ (f2Deriv v₃ (fun z => ℓ i z * q i z))) x = _
    rw [h1, hL, hL, hL, ← hBq, ← hBq, ← hBq]
    unfold wedge12Eval; ring
  constructor
  · intro h2 v₁ v₂ v₃
    have h0 := h2 ![v₁, v₂, v₃] 0
    rw [f2DerivIter_sum] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => (hterm i v₁ v₂ v₃ 0).symm
  · intro h0 dirs x
    rw [f2DerivIter_sum]
    have hdirs : dirs = ![dirs 0, dirs 1, dirs 2] := by funext k; fin_cases k <;> rfl
    rw [hdirs]
    calc ∑ i : Fin s, f2DerivIter ![dirs 0, dirs 1, dirs 2] (fun z => ℓ i z * q i z) x
        = ∑ i : Fin s, wedge12Eval (ℓ i) (Bq i) (dirs 0) (dirs 1) (dirs 2) :=
          Finset.sum_congr rfl fun i _ => hterm i (dirs 0) (dirs 1) (dirs 2) x
      _ = 0 := h0 (dirs 0) (dirs 1) (dirs 2)

/-- **`[SHARPNESS COUNTEREXAMPLE FOR FACTORIZATION RIGIDITY AT s = 2, N = 6, min_rank = 6]`:**
On `𝔽₂^6`, explicit `ω₁, ω₂ : Alt2Form 6` satisfy `min_rank(ω₁, ω₂) = 6`, yet explicit
`α, β : Alt2Form 6` satisfy `α ∧ β = ω₁ ∧ ω₂ ≠ 0` in `Λ⁴(𝔽₂^6)` while `α ∉ span{ω₁, ω₂}`! -/
theorem factorization_rigidity_s2_rank6_counterexample :
    ∃ (ω₁ ω₂ α β : Alt2Form 6),
      (∀ c : Fin 2 → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (c 0 • ω₁.mat + c 1 • ω₂.mat))) = 6) ∧
      (∀ a b c d : Fin 6, wedge22Eval α β a b c d = wedge22Eval ω₁ ω₂ a b c d) ∧
      (∃ a b c d : Fin 6, wedge22Eval ω₁ ω₂ a b c d ≠ 0) ∧
      (∀ c : Fin 2 → ZMod 2, α.mat ≠ c 0 • ω₁.mat + c 1 • ω₂.mat) := by
  let m1 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
    !![0, 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0;
       0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0]
  let m2 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
    !![0, 1, 1, 0, 0, 0; 1, 0, 0, 0, 1, 0; 1, 0, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 1; 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0]
  let mα : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
    !![0, 0, 0, 0, 0, 1; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0]
  let mβ : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
    !![0, 0, 1, 0, 0, 1; 0, 0, 0, 0, 1, 0; 1, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0; 0, 1, 1, 0, 0, 0; 1, 0, 0, 0, 0, 0]
  let inv2 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
    !![0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 1, 0; 1, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 1; 0, 1, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0]
  let inv12 : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
    !![0, 1, 1, 0, 0, 1; 1, 0, 0, 1, 1, 0; 1, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 1; 0, 1, 0, 0, 0, 0; 1, 0, 0, 1, 0, 0]
  let ω₁ : Alt2Form 6 := ⟨m1, fun i j => by fin_cases i <;> fin_cases j <;> rfl, fun i => by fin_cases i <;> rfl⟩
  let ω₂ : Alt2Form 6 := ⟨m2, fun i j => by fin_cases i <;> fin_cases j <;> rfl, fun i => by fin_cases i <;> rfl⟩
  let α : Alt2Form 6 := ⟨mα, fun i j => by fin_cases i <;> fin_cases j <;> rfl, fun i => by fin_cases i <;> rfl⟩
  let β : Alt2Form 6 := ⟨mβ, fun i j => by fin_cases i <;> fin_cases j <;> rfl, fun i => by fin_cases i <;> rfl⟩
  have hfull : ∀ M Minv : Matrix (Fin 6) (Fin 6) (ZMod 2), M * Minv = 1 →
      finrank (ZMod 2) (LinearMap.range (Matrix.toLin' M)) = 6 := by
    intro M Minv hmul
    have hsurj : Function.Surjective (Matrix.toLin' M) := fun y =>
      ⟨Matrix.toLin' Minv y, by
        change (Matrix.toLin' M).comp (Matrix.toLin' Minv) y = y
        rw [← Matrix.toLin'_mul, hmul, Matrix.toLin'_one]; rfl⟩
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  have h1_inv : m1 * m1 = 1 := by decide
  have h2_inv : m2 * inv2 = 1 := by decide
  have h12_inv : (m1 + m2) * inv12 = 1 := by decide
  refine ⟨ω₁, ω₂, α, β, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
    · exfalso; exact hc (funext fun k => by fin_cases k <;> assumption)
    · have hm : c 0 • ω₁.mat + c 1 • ω₂.mat = m2 := by simp [ω₁, ω₂, h0, h1]
      rw [hm]; exact hfull m2 inv2 h2_inv
    · have hm : c 0 • ω₁.mat + c 1 • ω₂.mat = m1 := by simp [ω₁, ω₂, h0, h1]
      rw [hm]; exact hfull m1 m1 h1_inv
    · have hm : c 0 • ω₁.mat + c 1 • ω₂.mat = m1 + m2 := by simp [ω₁, ω₂, h0, h1]
      rw [hm]; exact hfull (m1 + m2) inv12 h12_inv
  · decide
  · refine ⟨0, 1, 3, 5, by decide⟩
  · intro c heq
    have h05 := congrFun (congrFun heq 0) 5
    have h1 : mα 0 5 = 1 := by decide
    have h2 : m1 0 5 = 0 := by decide
    have h3 : m2 0 5 = 0 := by decide
    simp only [α, ω₁, ω₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h1, h2, h3,
      mul_zero, add_zero] at h05
    exact one_ne_zero h05


end FrontAQuotientDim

end QuotientDimDeg5Koszul.Proofs
