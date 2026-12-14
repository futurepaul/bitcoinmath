module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic
public import RhoFloor.Frontier.Track23
public import RhoFloor.Frontier.Track30
public import RhoFloor.Frontier.Track35

/-!
# Track 36: Quotient-Dimension `degQuotDim 3 ≤ t₄` Unstructured Deg-4 `MM_n`,
  Exact `deg4GateCount ≤ 1` Zero-Cut Collapse, Hybrid `(2, 2) + (1, 3)+` & Track 30
  `d_mix`/`f2MatSq` Unification, & Pointwise-Sharp Degree-5 Exterior Koszul Rigidity

Self-contained Lean 4 formalization importing only Mathlib4 and the pure-Mathlib4
frontier modules `Track23`, `Track30`, and `Track35` (zero heavy shards; pure Lean kernel proofs).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track36

open scoped BigOperators Matrix
open Module Submodule
open RhoFloor.Frontier.Track23
open RhoFloor.Frontier.Track30
open RhoFloor.Frontier.Track35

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

/-- Every gate `g < m` of `P` whose wire is globally `IsDegLe 3` has an equivalent factorization
`u * v` through earlier wires `< N + g` with both `u, v` globally `IsDegLe 3`. Note there is NO
degree or rank constraint on any `¬ IsDegLe 3` gate! -/
def IsDeg3ClosedOnGoodGates {N m : ℕ} (P : MCProgram N m) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
    ∃ (L₁ L₂ : MCAffine (N + g)),
      (∀ x : Fin N → ZMod 2,
        P.wireZ2 ⟨N + g, by omega⟩ x =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      IsDegLe 3 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
      IsDegLe 3 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)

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

/-! ### 1.3 Quotient-Dimension `degQuotDim 3 ≤ t₄` Unstructured Deg-4 Collapse Engine & `MM_n` Headlines -/

/-- Subspace-relativized two-branch circuit predicate `IsDeg3OrUnstructured22ProgramOn P V₀`. -/
def IsDeg3OrUnstructured22ProgramOn {N m : ℕ} (P : MCProgram N m)
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2)) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    ∃ (L₁ L₂ : MCAffine (N + g)),
      (∀ x : V₀,
        P.wireZ2 ⟨N + g, by omega⟩ x.1 =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      ((IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g, by omega⟩ x.1) ∧
        IsDegLe 3 (fun x : V₀ => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
        IsDegLe 3 (fun x : V₀ => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∨
       (IsDegLe 2 (fun x : V₀ => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
        IsDegLe 2 (fun x : V₀ => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)))

lemma isDeg3OrUnstructured22ProgramOn_top {N m : ℕ} {P : MCProgram N m}
    (h22 : IsDeg3OrUnstructured22Program P) : IsDeg3OrUnstructured22ProgramOn P ⊤ := by
  intro g hg
  obtain ⟨L₁, L₂, hgate, hbranch⟩ := h22 g hg
  refine ⟨L₁, L₂, fun x => hgate x.1, ?_⟩
  rcases hbranch with ⟨hw3, hu3, hv3⟩ | ⟨hu2, hv2⟩
  · exact Or.inl ⟨isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => x.1) (fun _ _ => rfl) hw3,
      isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => x.1) (fun _ _ => rfl) hu3,
      isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => x.1) (fun _ _ => rfl) hv3⟩
  · exact Or.inr ⟨isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => x.1) (fun _ _ => rfl) hu2,
      isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => x.1) (fun _ _ => rfl) hv2⟩

/-- Quadratic-shifted quartic quotient predicate on `V₀` (satisfied e.g. by arbitrary quartic duplication!). -/
def IsQuadShiftedQuarticQuotientOn {N m : ℕ} (P : MCProgram N m)
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2)) : Prop :=
  ∀ (g : Fin m) (c : Fin m → ZMod 2),
    ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1) →
    (∀ b : Fin m, c b ≠ 0 → b < g ∧ ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + b.1, by omega⟩ x.1)) →
    IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1 +
      ∑ b : Fin m, c b * P.wireZ2 ⟨N + b.1, by omega⟩ x.1) →
    IsDegLe 2 (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1 +
      ∑ b : Fin m, c b * P.wireZ2 ⟨N + b.1, by omega⟩ x.1)

private lemma sum_symm_alt_zmod2 {ι : Type*} [LinearOrder ι] (J : Finset ι)
    (W : ι → ι → ZMod 2)
    (hW_self : ∀ a ∈ J, W a a = 0)
    (hW_comm : ∀ a ∈ J, ∀ b ∈ J, W a b = W b a)
    (M : ι → ι → ZMod 2) (hsymm : ∀ a ∈ J, ∀ b ∈ J, M a b = M b a) :
    ∑ a ∈ J, ∑ b ∈ J, M a b * W a b = 0 := by
  have hsplit : (∑ a ∈ J, ∑ b ∈ J, M a b * W a b) =
      (∑ a ∈ J, ∑ b ∈ J.filter (fun b => a < b), M a b * W a b) +
      (∑ a ∈ J, ∑ b ∈ J.filter (fun b => b < a), M a b * W a b) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a ha => ?_
    have hdecomp : J = insert a (J.filter (fun b => a < b) ∪ J.filter (fun b => b < a)) := by
      ext b; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hb; rcases lt_trichotomy a b with h | rfl | h
        · exact Or.inr (Or.inl ⟨hb, h⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hb, h⟩)
      · rintro (rfl | ⟨hb, _⟩ | ⟨hb, _⟩) <;> assumption
    have hdisj : Disjoint (J.filter (fun b => a < b)) (J.filter (fun b => b < a)) := by
      rw [Finset.disjoint_left]; intro b h1 h2; exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    conv_lhs => rw [hdecomp]
    rw [Finset.sum_insert (by simp), hW_self a ha, mul_zero, zero_add, Finset.sum_union hdisj]
  rw [hsplit]
  have hswap : (∑ a ∈ J, ∑ b ∈ J.filter (fun b => b < a), M a b * W a b) =
      (∑ a ∈ J, ∑ b ∈ J.filter (fun b => a < b), M a b * W a b) := by
    have hL : (∑ a ∈ J, ∑ b ∈ J.filter (fun b => b < a), M a b * W a b) =
        ∑ p ∈ (J ×ˢ J).filter (fun p => p.2 < p.1), M p.1 p.2 * W p.1 p.2 := by
      rw [Finset.sum_filter, Finset.sum_product]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_filter]
    have hR : (∑ a ∈ J, ∑ b ∈ J.filter (fun b => a < b), M a b * W a b) =
        ∑ p ∈ (J ×ˢ J).filter (fun p => p.1 < p.2), M p.1 p.2 * W p.1 p.2 := by
      rw [Finset.sum_filter, Finset.sum_product]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_filter]
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro _ _ _ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
      dsimp only; rw [hsymm p.1 hp.1.1 p.2 hp.1.2, hW_comm p.1 hp.1.1 p.2 hp.1.2]
  rw [hswap, zmod2_add_self]

private lemma fold_wedge_sum_to_upper_tri {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {ι : Type*} [LinearOrder ι] (J : Finset ι) (eJ : Fin J.card ≃ J)
    (B : ι → E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (M : ι → ι → ZMod 2) :
    ∃ γ : Fin J.card → Fin J.card → ZMod 2,
      ∀ v₁ v₂ v₃ v₄ : E,
        ∑ a ∈ J, ∑ b ∈ J, M a b * wedge22EvalBilin (B a) (B b) v₁ v₂ v₃ v₄ =
          ∑ i : Fin J.card, ∑ j ∈ Finset.univ.filter (fun j : Fin J.card => i < j),
            γ i j * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄ := by
  let γ : Fin J.card → Fin J.card → ZMod 2 := fun i j => M (eJ i).1 (eJ j).1 + M (eJ j).1 (eJ i).1
  refine ⟨γ, fun v₁ v₂ v₃ v₄ => ?_⟩
  have h1 : (∑ a ∈ J, ∑ b ∈ J, M a b * wedge22EvalBilin (B a) (B b) v₁ v₂ v₃ v₄) =
      ∑ i : Fin J.card, ∑ j : Fin J.card,
        M (eJ i).1 (eJ j).1 * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄ := by
    rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ]
  rw [h1]
  have hsplit : (∑ i : Fin J.card, ∑ j : Fin J.card,
        M (eJ i).1 (eJ j).1 * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄) =
      (∑ i : Fin J.card, ∑ j ∈ Finset.univ.filter (fun j : Fin J.card => i < j),
        M (eJ i).1 (eJ j).1 * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄) +
      (∑ i : Fin J.card, ∑ j ∈ Finset.univ.filter (fun j : Fin J.card => j < i),
        M (eJ i).1 (eJ j).1 * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    have hdecomp : (Finset.univ : Finset (Fin J.card)) =
        insert i ((Finset.univ.filter fun j => i < j) ∪ (Finset.univ.filter fun j => j < i)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin J.card => i < j)
        (Finset.univ.filter fun j : Fin J.card => j < i) := by
      rw [Finset.disjoint_left]; intro j h1 h2; exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    conv_lhs => rw [hdecomp]
    rw [Finset.sum_insert (by simp), wedge22EvalBilin_self, mul_zero, zero_add, Finset.sum_union hdisj]
  rw [hsplit]
  have hswap : (∑ i : Fin J.card, ∑ j ∈ Finset.univ.filter (fun j : Fin J.card => j < i),
        M (eJ i).1 (eJ j).1 * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄) =
      (∑ i : Fin J.card, ∑ j ∈ Finset.univ.filter (fun j : Fin J.card => i < j),
        M (eJ j).1 (eJ i).1 * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄) := by
    have hL : (∑ i : Fin J.card, ∑ j ∈ Finset.univ.filter (fun j : Fin J.card => j < i),
          M (eJ i).1 (eJ j).1 * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄) =
        ∑ p ∈ (Finset.univ : Finset (Fin J.card × Fin J.card)).filter (fun p => p.2 < p.1),
          M (eJ p.1).1 (eJ p.2).1 * wedge22EvalBilin (B (eJ p.1).1) (B (eJ p.2).1) v₁ v₂ v₃ v₄ := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
    have hR : (∑ i : Fin J.card, ∑ j ∈ Finset.univ.filter (fun j : Fin J.card => i < j),
          M (eJ j).1 (eJ i).1 * wedge22EvalBilin (B (eJ i).1) (B (eJ j).1) v₁ v₂ v₃ v₄) =
        ∑ p ∈ (Finset.univ : Finset (Fin J.card × Fin J.card)).filter (fun p => p.1 < p.2),
          M (eJ p.2).1 (eJ p.1).1 * wedge22EvalBilin (B (eJ p.1).1) (B (eJ p.2).1) v₁ v₂ v₃ v₄ := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro _ _ _ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq; exact ⟨(q.2, q.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq, rfl⟩
    · intro p _; dsimp only; rw [wedge22EvalBilin_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by dsimp only [γ]; ring

private lemma build_deg3_program_from_elim_on {N m : ℕ} (P : MCProgram N m)
    (V₀ Vstar W₂ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hVstar_le : Vstar ≤ V₀) (hW₂_le : W₂ ≤ Vstar)
    (L₁ L₂ : ∀ (g : ℕ), g < m → MCAffine (N + g))
    (hgate : ∀ (g : ℕ) (hg : g < m) (x : V₀),
      P.wireZ2 ⟨N + g, by omega⟩ x.1 =
        (boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))
    (hdeg3_ops : ∀ (g : ℕ) (hg : g < m),
      IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g, by omega⟩ z.1) →
      IsDegLe 3 (fun z : Vstar => boolToZ2 (L₁ g hg).const +
        ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) ∧
      IsDegLe 3 (fun z : Vstar => boolToZ2 (L₂ g hg).const +
        ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1))
    (hchron_elim : ∀ (idx : ℕ), idx ≤ N + m →
      ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        (∀ j : Fin (N + m), α j ≠ 0 → j.1 < idx) →
        IsDegLe 3 (fun z : Vstar => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j z.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          (∀ j : Fin (N + m), β j ≠ 0 → j.1 < idx ∧ IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1)) ∧
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P.wireZ2 j x.1) :
    ∃ P' : MCProgram N m,
      (∀ i : Fin (N + m), IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1) →
        ∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∧
      (∀ i : Fin (N + m), ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1) →
        ∀ x : W₂, P'.wireZ2 i x.1 = 0) ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1)) ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun z : Vstar => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j z.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  let uOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let vOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  have hgate_elim : ∀ (g : ℕ) (hg : g < m),
      ∃ (gate' : MCGate N g),
        (IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g, by omega⟩ z.1) →
          (∀ j : Fin (N + g), gate'.lhs.mask j = true → IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨j.1, by omega⟩ z.1)) ∧
          (∀ j : Fin (N + g), gate'.rhs.mask j = true → IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨j.1, by omega⟩ z.1)) ∧
          (∀ x : W₂, uOp g hg x.1 = boolToZ2 gate'.lhs.const +
            ∑ j : Fin (N + g), boolToZ2 (gate'.lhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
          (∀ x : W₂, vOp g hg x.1 = boolToZ2 gate'.rhs.const +
            ∑ j : Fin (N + g), boolToZ2 (gate'.rhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
        (¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g, by omega⟩ z.1) →
          gate' = ⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩) := by
    intro g hg
    by_cases h3 : IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g, by omega⟩ z.1)
    · have ⟨hu3, hv3⟩ := hdeg3_ops g hg h3
      have elimAff : ∀ (L : MCAffine (N + g)),
          IsDegLe 3 (fun z : Vstar =>
            boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) →
          ∃ L' : MCAffine (N + g),
            (∀ j : Fin (N + g), L'.mask j = true → IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨j.1, by omega⟩ z.1)) ∧
            ∀ x : W₂,
              boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 =
              boolToZ2 L'.const + ∑ j : Fin (N + g), boolToZ2 (L'.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 := by
        intro L hL3
        let αL : Fin (N + m) → ZMod 2 := fun j => if h : j.1 < N + g then boolToZ2 (L.mask ⟨j.1, h⟩) else 0
        have hL_eq : ∀ x : Fin N → ZMod 2,
            boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x =
              boolToZ2 L.const + ∑ j : Fin (N + m), αL j * P.wireZ2 j x := fun x => by
          congr 1; symm
          calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), αL j * P.wireZ2 j x := by
                symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αL, hj]
            _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩) (fun j hj => by simp [αL, (Finset.mem_filter.mp hj).2])
        obtain ⟨c', β', hβ_supp, hβ_eq⟩ := hchron_elim (N + g) (by omega) (boolToZ2 L.const) αL
          (fun j hj => by by_contra hge; exact hj (by dsimp only [αL]; simp [hge]))
          (by rw [show (fun z : Vstar => boolToZ2 L.const + ∑ j : Fin (N + m), αL j * P.wireZ2 j z.1) =
              fun z : Vstar => boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 from funext fun z => (hL_eq z.1).symm]; exact hL3)
        refine ⟨⟨z2ToBool c', fun j => z2ToBool (β' ⟨j.1, by omega⟩)⟩,
          fun j hj => (hβ_supp ⟨j.1, by omega⟩ (fun h0 => by simp [h0, z2ToBool] at hj)).2, fun x => ?_⟩
        rw [hL_eq x.1, hβ_eq x, boolToZ2_z2ToBool]; congr 1
        calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), β' j * P.wireZ2 j x.1 := by
              symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                rw [show β' j = 0 by by_contra hne; exact hj (hβ_supp j hne).1, zero_mul]
          _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩) (fun _ _ => by simp [boolToZ2_z2ToBool])
      obtain ⟨L₁', hL₁'_mask, hL₁'_eq⟩ := elimAff (L₁ g hg) hu3
      obtain ⟨L₂', hL₂'_mask, hL₂'_eq⟩ := elimAff (L₂ g hg) hv3
      exact ⟨⟨L₁', L₂'⟩, fun _ => ⟨hL₁'_mask, hL₂'_mask, hL₁'_eq, hL₂'_eq⟩, fun hnot => absurd h3 hnot⟩
    · exact ⟨⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩, fun h3' => absurd h3' h3, fun _ => rfl⟩
  choose gates' hgates'_good hgates'_bad using hgate_elim
  let P' : MCProgram N m := mkMCProgram m gates'
  have hP'_wires : ∀ (idx : ℕ) (hidx : idx < N + m) (x : W₂),
      (IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨idx, hidx⟩ z.1) → P'.wireZ2 ⟨idx, hidx⟩ x.1 = P.wireZ2 ⟨idx, hidx⟩ x.1) ∧
      (¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨idx, hidx⟩ z.1) → P'.wireZ2 ⟨idx, hidx⟩ x.1 = 0) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx x
        by_cases hin : idx < N
        · have h3 : IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨idx, hidx⟩ z.1) := by
            have hlin : (fun z : Vstar => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                fun z : Vstar => (coordLin ⟨idx, hin⟩).comp Vstar.subtype z :=
              funext fun y => mcProgram_input_wire_eq P ⟨idx, hin⟩ y.1
            rw [hlin]; exact isDegLe_linear 3 (by omega) _
          exact ⟨fun _ => by rw [mcProgram_input_wire_eq P' ⟨idx, hin⟩ x.1, mcProgram_input_wire_eq P ⟨idx, hin⟩ x.1],
            fun hnot => absurd h3 hnot⟩
        · let g : ℕ := idx - N
          have hg : g < m := by omega
          have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g, by omega⟩ := Fin.ext (by dsimp only [g]; omega)
          rw [hidx_eq]
          constructor
          · intro h3
            have ⟨hml, hmr, hul, hur⟩ := hgates'_good g hg h3
            rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hgate g hg ⟨x.1, hVstar_le (hW₂_le x.2)⟩]
            congr 1
            · change _ = uOp g hg x.1; rw [hul x]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
              cases hm : (gates' g hg).lhs.mask j
              · simp [boolToZ2]
              · rw [(ih j.1 (by omega) (by omega) x).1 (hml j hm)]
            · change _ = vOp g hg x.1; rw [hur x]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
              cases hm : (gates' g hg).rhs.mask j
              · simp [boolToZ2]
              · rw [(ih j.1 (by omega) (by omega) x).1 (hmr j hm)]
          · intro hnot
            rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hgates'_bad g hg hnot]; simp [boolToZ2]
  refine ⟨P', fun i h3 x => (hP'_wires i.1 i.isLt x).1 h3,
    fun i hnot x => (hP'_wires i.1 i.isLt x).2 hnot, ?_, ?_⟩
  · intro i
    by_cases h3 : IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1)
    · have hfn : (fun x : W₂ => P'.wireZ2 i x.1) = fun x : W₂ => P.wireZ2 i (⟨x.1, hW₂_le x.2⟩ : Vstar).1 :=
        funext fun x => (hP'_wires i.1 i.isLt x).1 h3
      rw [hfn]; exact isDegLe_comp_add (fun x : W₂ => (⟨x.1, hW₂_le x.2⟩ : Vstar)) (fun _ _ => rfl) h3
    · have hfn : (fun x : W₂ => P'.wireZ2 i x.1) = fun _ : W₂ => 0 :=
        funext fun x => (hP'_wires i.1 i.isLt x).2 h3
      rw [hfn]; exact isDegLe_const 3 0
  · intro c₀ α h3V
    obtain ⟨c', β, hβ_supp, hβ_eq⟩ := hchron_elim (N + m) (le_refl _) c₀ α (fun j _ => j.isLt) h3V
    refine ⟨c', β, fun x => ?_⟩
    rw [hβ_eq x]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hβ0 : β j = 0
    · rw [hβ0, zero_mul, zero_mul]
    · rw [(hP'_wires j.1 j.isLt x).1 (hβ_supp j hβ0).2]

/-- Modular algebraic expansion of `u · v + ∑ p, c p * opB(2p) * opB(2p+1)` when `u, v, opB` are
expressed in basis `{opB a | a ∈ J}` plus linear tails `ℓL, ℓR, LtailB` and the combined quadratic
cross-term matrix `Mtot` is symmetric! Used ONCE for BOTH `Vsub` (modulo `IsDegLe 2`) AND `W₂`! -/
private lemma heavy_delta_algebraic_identity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {k : ℕ} (J : Finset (Fin (2 * k)))
    (opB : Fin (2 * k) → E → ZMod 2)
    (lamB : Fin (2 * k) → Fin (2 * k) → ZMod 2)
    (LtailB : Fin (2 * k) → E → ZMod 2) (ctailB : Fin (2 * k) → ZMod 2)
    (hopB : ∀ κ z, opB κ z = LtailB κ z + ctailB κ + ∑ a ∈ J, lamB κ a * opB a z)
    (leftIdx rightIdx : Fin k → Fin (2 * k))
    (u v : E → ZMod 2) (cP : Fin k → ZMod 2)
    (lamL lamR : Fin (2 * k) → ZMod 2)
    (ℓL ℓR : E → ZMod 2) (cL cR : ZMod 2)
    (hu : ∀ z, u z = ℓL z + cL + ∑ a ∈ J, lamL a * opB a z)
    (hv : ∀ z, v z = ℓR z + cR + ∑ a ∈ J, lamR a * opB a z)
    (hM_symm : ∀ a ∈ J, ∀ b ∈ J,
      lamL a * lamR b + ∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b =
      lamL b * lamR a + ∑ p : Fin k, cP p * lamB (leftIdx p) b * lamB (rightIdx p) a)
    (z : E) :
    (u z * v z + ∑ p : Fin k, cP p * (opB (leftIdx p) z * opB (rightIdx p) z)) =
      (ℓL z + cL) * (ℓR z + cR) +
      (∑ p : Fin k, cP p * ((LtailB (leftIdx p) z + ctailB (leftIdx p)) * (LtailB (rightIdx p) z + ctailB (rightIdx p)))) +
      (∑ a ∈ J,
        (lamL a * ℓR z + lamR a * ℓL z +
          (∑ p : Fin k, cP p * lamB (leftIdx p) a * LtailB (rightIdx p) z) +
          (∑ p : Fin k, cP p * lamB (rightIdx p) a * LtailB (leftIdx p) z)) * opB a z) +
      (∑ a ∈ J,
        ((lamL a * lamR a + ∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) a) +
          lamL a * cR + cL * lamR a +
          (∑ p : Fin k, cP p * lamB (leftIdx p) a * ctailB (rightIdx p)) +
          (∑ p : Fin k, cP p * ctailB (leftIdx p) * lamB (rightIdx p) a)) * opB a z) := by
  let Mtot : Fin (2 * k) → Fin (2 * k) → ZMod 2 := fun a b =>
    lamL a * lamR b + ∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b
  rw [hu z, hv z]
  have hB_exp : ∀ p : Fin k,
      cP p * (opB (leftIdx p) z * opB (rightIdx p) z) =
        cP p * ((LtailB (leftIdx p) z + ctailB (leftIdx p)) * (LtailB (rightIdx p) z + ctailB (rightIdx p))) +
        (∑ a ∈ J, cP p * lamB (leftIdx p) a * LtailB (rightIdx p) z * opB a z) +
        (∑ a ∈ J, cP p * lamB (leftIdx p) a * ctailB (rightIdx p) * opB a z) +
        (∑ a ∈ J, cP p * lamB (rightIdx p) a * LtailB (leftIdx p) z * opB a z) +
        (∑ a ∈ J, cP p * ctailB (leftIdx p) * lamB (rightIdx p) a * opB a z) +
        (∑ a ∈ J, ∑ b ∈ J, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b * (opB a z * opB b z)) := fun p => by
    rw [hopB (leftIdx p) z, hopB (rightIdx p) z]
    set aL := LtailB (leftIdx p) z; set kL := ctailB (leftIdx p); set aR := LtailB (rightIdx p) z; set kR := ctailB (rightIdx p)
    set sL := ∑ a ∈ J, lamB (leftIdx p) a * opB a z; set sR := ∑ b ∈ J, lamB (rightIdx p) b * opB b z
    rw [show cP p * ((aL + kL + sL) * (aR + kR + sR)) = cP p * ((aL + kL) * (aR + kR)) + (cP p * aR) * sL +
      (cP p * kR) * sL + (cP p * aL) * sR + (cP p * kL) * sR + cP p * (sL * sR) by ring]
    rw [show (cP p * aR) * sL = ∑ a ∈ J, cP p * lamB (leftIdx p) a * aR * opB a z by dsimp only [sL]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      show (cP p * kR) * sL = ∑ a ∈ J, cP p * lamB (leftIdx p) a * kR * opB a z by dsimp only [sL]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      show (cP p * aL) * sR = ∑ a ∈ J, cP p * lamB (rightIdx p) a * aL * opB a z by dsimp only [sR]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      show (cP p * kL) * sR = ∑ a ∈ J, cP p * kL * lamB (rightIdx p) a * opB a z by dsimp only [sR]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      show cP p * (sL * sR) = ∑ a ∈ J, ∑ b ∈ J, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b * (opB a z * opB b z) by
        dsimp only [sL, sR]; rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  have hg_exp : (ℓL z + cL + ∑ a ∈ J, lamL a * opB a z) * (ℓR z + cR + ∑ b ∈ J, lamR b * opB b z) =
      (ℓL z + cL) * (ℓR z + cR) + (∑ a ∈ J, lamL a * ℓR z * opB a z) + (∑ a ∈ J, lamL a * cR * opB a z) +
      (∑ a ∈ J, lamR a * ℓL z * opB a z) + (∑ a ∈ J, cL * lamR a * opB a z) +
      (∑ a ∈ J, ∑ b ∈ J, lamL a * lamR b * (opB a z * opB b z)) := by
    set sL := ∑ a ∈ J, lamL a * opB a z; set sR := ∑ b ∈ J, lamR b * opB b z
    rw [show (ℓL z + cL + sL) * (ℓR z + cR + sR) = (ℓL z + cL) * (ℓR z + cR) + ℓR z * sL + cR * sL + ℓL z * sR + cL * sR + sL * sR by ring]
    rw [show ℓR z * sL = ∑ a ∈ J, lamL a * ℓR z * opB a z by dsimp only [sL]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      show cR * sL = ∑ a ∈ J, lamL a * cR * opB a z by dsimp only [sL]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      show ℓL z * sR = ∑ a ∈ J, lamR a * ℓL z * opB a z by dsimp only [sR]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      show cL * sR = ∑ a ∈ J, cL * lamR a * opB a z by dsimp only [sR]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
      show sL * sR = ∑ a ∈ J, ∑ b ∈ J, lamL a * lamR b * (opB a z * opB b z) by
        dsimp only [sL, sR]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  rw [hg_exp]; simp_rw [hB_exp, Finset.sum_add_distrib]
  have hQ_tot : (∑ a ∈ J, ∑ b ∈ J, lamL a * lamR b * (opB a z * opB b z)) +
        (∑ p : Fin k, ∑ a ∈ J, ∑ b ∈ J, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b * (opB a z * opB b z)) =
      ∑ a ∈ J, Mtot a a * opB a z := by
    have hswap : (∑ p : Fin k, ∑ a ∈ J, ∑ b ∈ J, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b * (opB a z * opB b z)) =
        ∑ a ∈ J, ∑ b ∈ J, (∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b) * (opB a z * opB b z) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    rw [hswap, ← Finset.sum_add_distrib]
    rw [show (∑ a ∈ J, (∑ b ∈ J, lamL a * lamR b * (opB a z * opB b z) +
          ∑ b ∈ J, (∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b) * (opB a z * opB b z))) =
        ∑ a ∈ J, ∑ b ∈ J, Mtot a b * (opB a z * opB b z) from Finset.sum_congr rfl fun _ _ => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [Mtot]; ring]
    exact sum_symm_quad_zmod2 J Mtot hM_symm (fun a => opB a z)
  have hswap1 : ∀ (f : Fin k → Fin (2 * k) → ZMod 2), (∑ p : Fin k, ∑ a ∈ J, f p a * opB a z) = ∑ a ∈ J, (∑ p : Fin k, f p a) * opB a z :=
    fun _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
  rw [hswap1 (fun p a => cP p * lamB (leftIdx p) a * LtailB (rightIdx p) z),
    hswap1 (fun p a => cP p * lamB (rightIdx p) a * LtailB (leftIdx p) z),
    hswap1 (fun p a => cP p * lamB (leftIdx p) a * ctailB (rightIdx p)),
    hswap1 (fun p a => cP p * ctailB (leftIdx p) * lamB (rightIdx p) a)]
  set T1 := (ℓL z + cL) * (ℓR z + cR)
  set T2 := ∑ p : Fin k, cP p * ((LtailB (leftIdx p) z + ctailB (leftIdx p)) * (LtailB (rightIdx p) z + ctailB (rightIdx p)))
  set A1 := ∑ a ∈ J, lamL a * ℓR z * opB a z; set A2 := ∑ a ∈ J, lamR a * ℓL z * opB a z
  set A3 := ∑ a ∈ J, (∑ p : Fin k, cP p * lamB (leftIdx p) a * LtailB (rightIdx p) z) * opB a z
  set A4 := ∑ a ∈ J, (∑ p : Fin k, cP p * lamB (rightIdx p) a * LtailB (leftIdx p) z) * opB a z
  set B1 := ∑ a ∈ J, lamL a * cR * opB a z; set B2 := ∑ a ∈ J, cL * lamR a * opB a z
  set B3 := ∑ a ∈ J, (∑ p : Fin k, cP p * lamB (leftIdx p) a * ctailB (rightIdx p)) * opB a z
  set B4 := ∑ a ∈ J, (∑ p : Fin k, cP p * ctailB (leftIdx p) * lamB (rightIdx p) a) * opB a z
  set Q1 := ∑ a ∈ J, ∑ b ∈ J, lamL a * lamR b * (opB a z * opB b z)
  set Q2 := ∑ p : Fin k, ∑ a ∈ J, ∑ b ∈ J, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b * (opB a z * opB b z)
  calc (T1 + A1 + B1 + A2 + B2 + Q1) + (T2 + A3 + B3 + A4 + B4 + Q2)
      = T1 + T2 + (A1 + A2 + A3 + A4) + ((Q1 + Q2) + B1 + B2 + B3 + B4) := by ring
    _ = T1 + T2 + (A1 + A2 + A3 + A4) + ((∑ a ∈ J, Mtot a a * opB a z) + B1 + B2 + B3 + B4) := by rw [hQ_tot]
    _ = _ := by
        congr 1
        · congr 1; simp only [A1, A2, A3, A4, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        · simp only [B1, B2, B3, B4, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [Mtot]; ring

private lemma basis_deg4_sum_collapse_on_W1 {N k : ℕ}
    (V₀ Vstar W₁ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (_hVstar_le : Vstar ≤ V₀)
    (opB : Fin (2 * k) → (Fin N → ZMod 2) → ZMod 2)
    (hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1))
    (Bop : Fin (2 * k) → Alt2FormOn V₀)
    (hBop : ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y)
    (J : Finset (Fin (2 * k))) (eJ : Fin J.card ≃ J)
    (hωJ_rk : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict (Vstar.comap V₀.subtype)).bilin)))
    (lamB : Fin (2 * k) → Fin (2 * k) → ZMod 2)
    (hlamB_eq : ∀ κ, ((Bop κ).restrict (Vstar.comap V₀.subtype)).bilin =
      ∑ a ∈ J, lamB κ a • ((Bop a).restrict (Vstar.comap V₀.subtype)).bilin)
    (ctailB : Fin (2 * k) → ZMod 2)
    (hopB_W₁ : ∀ κ (x : W₁), opB κ x.1 = ctailB κ + ∑ a ∈ J, lamB κ a * opB a x.1)
    (leftIdx rightIdx : Fin k → Fin (2 * k))
    (γ : Fin k → ZMod 2)
    (hdeg3 : IsDegLe 3 (fun z : Vstar =>
      ∑ p : Fin k, (γ p * opB (leftIdx p) z.1) * opB (rightIdx p) z.1)) :
    ∃ (c_bad : ZMod 2) (eta : Fin (2 * k) → ZMod 2),
      (∀ a ∈ J, eta a ≠ 0 →
        ∃ p : Fin k, γ p ≠ 0 ∧ (lamB (leftIdx p) a ≠ 0 ∨ lamB (rightIdx p) a ≠ 0)) ∧
      ∀ x : W₁,
        (∑ p : Fin k, γ p * (opB (leftIdx p) x.1 * opB (rightIdx p) x.1)) =
          c_bad + ∑ a ∈ J, eta a * opB a x.1 := by
  let Vsub : Submodule (ZMod 2) V₀ := Vstar.comap V₀.subtype
  let ωJ : Fin J.card → Alt2FormOn Vsub := fun idx => (Bop (eJ idx).1).restrict Vsub
  have hdeg3_sub : IsDegLe 3 (fun z : Vsub =>
      ∑ p : Fin k, (γ p * opB (leftIdx p) z.1.1) * opB (rightIdx p) z.1.1) :=
    isDegLe_comp_add (fun z : Vsub => (⟨z.1.1, z.2⟩ : Vstar)) (fun _ _ => rfl) hdeg3
  have h4syz : ∀ v₁ v₂ v₃ v₄ : Vsub,
      ∑ p : Fin k, γ p *
        wedge22EvalBilin ((Bop (leftIdx p)).restrict Vsub).bilin
          ((Bop (rightIdx p)).restrict Vsub).bilin v₁ v₂ v₃ v₄ = 0 := by
    have hbr := (sum_quad_mul_isDegLe3_iff_syzygy
      (q := fun p (z : Vsub) => γ p * opB (leftIdx p) z.1.1)
      (r := fun p (z : Vsub) => opB (rightIdx p) z.1.1)
      (fun p => isDegLe_smul (γ p) (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) (hopB_deg2 (leftIdx p))))
      (fun p => isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) (hopB_deg2 (rightIdx p)))
      (Bq := fun p => γ p • ((Bop (leftIdx p)).restrict Vsub).bilin)
      (Br := fun p => ((Bop (rightIdx p)).restrict Vsub).bilin)
      (fun p x y => by change γ p * (Bop (leftIdx p)).bilin x.1 y.1 = _; rw [hBop, polarForm_smul_fn]; rfl)
      (fun p x y => by change (Bop (rightIdx p)).bilin x.1 y.1 = _; rw [hBop]; rfl)).mp hdeg3_sub
    intro v₁ v₂ v₃ v₄; rw [← hbr v₁ v₂ v₃ v₄]
    exact Finset.sum_congr rfl fun p _ => (wedge22EvalBilin_smul_left _ _ _ _ _ _ _).symm
  let M : Fin (2 * k) → Fin (2 * k) → ZMod 2 := fun a b =>
    ∑ p : Fin k, γ p * lamB (leftIdx p) a * lamB (rightIdx p) b
  have hM_symm : ∀ a ∈ J, ∀ b ∈ J, M a b = M b a := by
    let Mmat : Matrix (Fin J.card) (Fin J.card) (ZMod 2) := fun i₁ i₂ => M (eJ i₁).1 (eJ i₂).1
    have hM_sum : ∀ v₁ v₂ v₃ v₄ : Vsub,
        ∑ i₁ : Fin J.card, ∑ i₂ : Fin J.card,
          Mmat i₁ i₂ * wedge22EvalBilin (ωJ i₁).bilin (ωJ i₂).bilin v₁ v₂ v₃ v₄ = 0 := by
      intro v₁ v₂ v₃ v₄; rw [← h4syz v₁ v₂ v₃ v₄]
      calc ∑ i₁ : Fin J.card, ∑ i₂ : Fin J.card,
              Mmat i₁ i₂ * wedge22EvalBilin (ωJ i₁).bilin (ωJ i₂).bilin v₁ v₂ v₃ v₄
          = ∑ a ∈ J, ∑ b ∈ J, M a b * wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄ := by
            rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ]
            exact Finset.sum_congr rfl fun i₁ _ => by rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ]
        _ = ∑ p : Fin k, γ p * (∑ a ∈ J, ∑ b ∈ J, lamB (leftIdx p) a * lamB (rightIdx p) b *
              wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄) := by
            simp only [M, Finset.sum_mul]
            calc _ = ∑ a ∈ J, ∑ p : Fin k, ∑ b ∈ J,
                    γ p * lamB (leftIdx p) a * lamB (rightIdx p) b *
                      wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄ :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ p : Fin k, ∑ a ∈ J, ∑ b ∈ J,
                    γ p * lamB (leftIdx p) a * lamB (rightIdx p) b *
                      wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄ :=
                  Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun p _ => by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        _ = _ := Finset.sum_congr rfl fun p _ => by
            congr 1; rw [hlamB_eq (leftIdx p), hlamB_eq (rightIdx p), wedge22EvalBilin_sum_left]
            refine Finset.sum_congr rfl fun a _ => by
              rw [wedge22EvalBilin_sum_right]; exact Finset.sum_congr rfl fun b _ => by
                rw [wedge22EvalBilin_smul_left, wedge22EvalBilin_smul_right]; ring
    have hsym := exterior_wedge_pair_symmetric_of_sum_zero ωJ hωJ_rk Mmat hM_sum
    intro a ha b hb; simpa [Mmat] using hsym (eJ.symm ⟨a, ha⟩) (eJ.symm ⟨b, hb⟩)
  let c_bad : ZMod 2 := ∑ p : Fin k, γ p * ctailB (leftIdx p) * ctailB (rightIdx p)
  let eta : Fin (2 * k) → ZMod 2 := fun a =>
    M a a + (∑ p : Fin k, γ p * lamB (leftIdx p) a * ctailB (rightIdx p)) +
    (∑ p : Fin k, γ p * ctailB (leftIdx p) * lamB (rightIdx p) a)
  refine ⟨c_bad, eta, ?_, ?_⟩
  · intro a _ heta_ne; by_contra hall; push Not at hall; apply heta_ne; dsimp only [eta, M]
    have h1 : ∀ p : Fin k, γ p * lamB (leftIdx p) a * lamB (rightIdx p) a = 0 := fun p => by
      by_cases hγ : γ p = 0; · rw [hγ, zero_mul, zero_mul]
      · rw [(hall p hγ).1, mul_zero, zero_mul]
    have h2 : ∀ p : Fin k, γ p * lamB (leftIdx p) a * ctailB (rightIdx p) = 0 := fun p => by
      by_cases hγ : γ p = 0; · rw [hγ, zero_mul, zero_mul]
      · rw [(hall p hγ).1, mul_zero, zero_mul]
    have h3 : ∀ p : Fin k, γ p * ctailB (leftIdx p) * lamB (rightIdx p) a = 0 := fun p => by
      by_cases hγ : γ p = 0; · rw [hγ, zero_mul, zero_mul]
      · rw [(hall p hγ).2, mul_zero]
    simp [h1, h2, h3]
  · intro x
    have hid := heavy_delta_algebraic_identity J (fun κ (y : W₁) => opB κ y.1) lamB
      (fun _ _ => 0) ctailB (fun κ y => by simpa using hopB_W₁ κ y) leftIdx rightIdx
      (fun _ => 0) (fun _ => 0) γ (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 0
      (fun _ => by simp) (fun _ => by simp)
      (fun a ha b hb => by simpa [M] using hM_symm a ha b hb) x
    simp only [zero_mul, zero_add, add_zero, mul_zero, Finset.sum_const_zero] at hid
    rw [hid]; congr 1
    exact Finset.sum_congr rfl fun p _ => by ring

/-- Part A of `heavy_gate_factor_on_Vsub`: applies Exterior Factorization Rigidity (`4s + 6`)
to express `αg, βg` in the earlier basis `{Bop a | a ∈ J, gateOfB a < g_idx}`. -/
private lemma heavy_gate_factor_coeffs_on_Vsub {N k : ℕ}
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2)) (Vsub : Submodule (ZMod 2) V₀)
    (g_idx : ℕ) (gateOfB : Fin (2 * k) → ℕ)
    (hgateOfB_mono : ∀ {κ₁ κ₂ : Fin (2 * k)}, κ₁ ≤ κ₂ → gateOfB κ₁ ≤ gateOfB κ₂)
    (opB : Fin (2 * k) → (Fin N → ZMod 2) → ZMod 2)
    (hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1))
    (Bop : Fin (2 * k) → Alt2FormOn V₀)
    (hBopRaw : ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y)
    (J : Finset (Fin (2 * k))) (eJ : Fin J.card ≃ J)
    (hωJ_rk46 : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      4 * J.card + 6 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin)))
    (lamB : Fin (2 * k) → Fin (2 * k) → ZMod 2)
    (hlamB_supp : ∀ κ a, lamB κ a ≠ 0 → a ∈ J ∧ a ≤ κ)
    (hlamB_eq : ∀ κ, ((Bop κ).restrict Vsub).bilin = ∑ a ∈ J, lamB κ a • ((Bop a).restrict Vsub).bilin)
    (leftIdx rightIdx : Fin k → Fin (2 * k))
    (hgl : ∀ p, gateOfB (leftIdx p) = gateOfB (rightIdx p))
    (cP : Fin k → ZMod 2)
    (hcP_lt : ∀ p, cP p ≠ 0 → gateOfB (leftIdx p) < g_idx)
    (u v : (Fin N → ZMod 2) → ZMod 2)
    (hu2 : IsDegLe 2 (fun x : V₀ => u x.1)) (hv2 : IsDegLe 2 (fun x : V₀ => v x.1))
    (hnot3 : ¬ IsDegLe 3 (fun z : Vsub => u z.1.1 * v z.1.1))
    (hδ3 : IsDegLe 3 (fun z : Vsub => u z.1.1 * v z.1.1 +
      ∑ p : Fin k, (cP p * opB (leftIdx p) z.1.1) * opB (rightIdx p) z.1.1)) :
    ∃ (αg βg : Alt2FormOn Vsub) (lamL lamR : Fin (2 * k) → ZMod 2),
      (∀ x y : Vsub, αg.bilin x y = polarForm (fun z : Vsub => u z.1.1) x y) ∧
      (∀ x y : Vsub, βg.bilin x y = polarForm (fun z : Vsub => v z.1.1) x y) ∧
      (∃ v₁ v₂ v₃ v₄ : Vsub, wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ ≠ 0) ∧
      (∀ v₁ v₂ v₃ v₄ : Vsub, wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ =
        ∑ a ∈ J, ∑ b ∈ J, (∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b) *
          wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄) ∧
      (∀ a, lamL a ≠ 0 → a ∈ J ∧ gateOfB a < g_idx) ∧
      (∀ a, lamR a ≠ 0 → a ∈ J ∧ gateOfB a < g_idx) ∧
      αg.bilin = ∑ a ∈ J, lamL a • ((Bop a).restrict Vsub).bilin ∧
      βg.bilin = ∑ a ∈ J, lamR a • ((Bop a).restrict Vsub).bilin := by
  classical
  obtain ⟨BuRaw, hBuRaw⟩ := polarForm_bilinear (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) hu2)
  obtain ⟨BvRaw, hBvRaw⟩ := polarForm_bilinear (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) hv2)
  let αg : Alt2FormOn Vsub := ⟨BuRaw, fun x => by rw [hBuRaw x x, polarForm_self]⟩
  let βg : Alt2FormOn Vsub := ⟨BvRaw, fun x => by rw [hBvRaw x x, polarForm_self]⟩
  have hαβ_ne : ∃ v₁ v₂ v₃ v₄ : Vsub, wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hnot3 ((quad_mul_isDegLe3_iff_wedge_zero (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) hu2)
      (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) hv2)
      (B₁ := αg.bilin) (B₂ := βg.bilin) hBuRaw hBvRaw).mpr hall)
  have hwedge_eq : ∀ v₁ v₂ v₃ v₄ : Vsub,
      wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ =
        ∑ p : Fin k, cP p * wedge22EvalBilin ((Bop (leftIdx p)).restrict Vsub).bilin
          ((Bop (rightIdx p)).restrict Vsub).bilin v₁ v₂ v₃ v₄ := by
    let qAll : Fin (k + 1) → Vsub → ZMod 2 := Fin.cons (fun z : Vsub => u z.1.1)
      (fun p (z : Vsub) => cP p * opB (leftIdx p) z.1.1)
    let rAll : Fin (k + 1) → Vsub → ZMod 2 := Fin.cons (fun z : Vsub => v z.1.1)
      (fun p (z : Vsub) => opB (rightIdx p) z.1.1)
    let BqAll : Fin (k + 1) → Vsub →ₗ[ZMod 2] Vsub →ₗ[ZMod 2] ZMod 2 := Fin.cons αg.bilin
      (fun p => cP p • ((Bop (leftIdx p)).restrict Vsub).bilin)
    let BrAll : Fin (k + 1) → Vsub →ₗ[ZMod 2] Vsub →ₗ[ZMod 2] ZMod 2 := Fin.cons βg.bilin
      (fun p => ((Bop (rightIdx p)).restrict Vsub).bilin)
    have hbr := (sum_quad_mul_isDegLe3_iff_syzygy (q := qAll) (r := rAll)
      (fun idx => Fin.cases (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) hu2)
        (fun p => isDegLe_smul _ (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) (hopB_deg2 (leftIdx p)))) idx)
      (fun idx => Fin.cases (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) hv2)
        (fun p => isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) (hopB_deg2 (rightIdx p))) idx)
      (Bq := BqAll) (Br := BrAll)
      (fun idx x y => Fin.cases (hBuRaw x y) (fun p => by
        change cP p * (Bop (leftIdx p)).bilin x.1 y.1 = _
        rw [hBopRaw]
        exact (polarForm_smul_fn (cP p) (fun z : Vsub => opB (leftIdx p) z.1.1) x y).symm) idx)
      (fun idx x y => Fin.cases (hBvRaw x y) (fun p => by
        change (Bop (rightIdx p)).bilin x.1 y.1 = _; rw [hBopRaw]; rfl) idx)).mp (by
          have hfn : (fun z : Vsub => ∑ idx : Fin (k + 1), qAll idx z * rAll idx z) =
              fun z : Vsub => u z.1.1 * v z.1.1 +
                ∑ p : Fin k, (cP p * opB (leftIdx p) z.1.1) * opB (rightIdx p) z.1.1 :=
            funext fun z => Fin.sum_univ_succ _
          rw [hfn]; exact hδ3)
    intro v₁ v₂ v₃ v₄
    have h0 := hbr v₁ v₂ v₃ v₄
    rw [Fin.sum_univ_succ] at h0
    have htail : ∑ p : Fin k, wedge22EvalBilin (BqAll p.succ) (BrAll p.succ) v₁ v₂ v₃ v₄ =
        ∑ p : Fin k, cP p * wedge22EvalBilin ((Bop (leftIdx p)).restrict Vsub).bilin
          ((Bop (rightIdx p)).restrict Vsub).bilin v₁ v₂ v₃ v₄ :=
      Finset.sum_congr rfl fun p _ => wedge22EvalBilin_smul_left _ _ _ _ _ _ _
    rw [htail] at h0
    set S := ∑ p : Fin k, cP p * wedge22EvalBilin ((Bop (leftIdx p)).restrict Vsub).bilin
      ((Bop (rightIdx p)).restrict Vsub).bilin v₁ v₂ v₃ v₄
    change wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ + S = 0 at h0
    calc wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄
        = (wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ + S) + S := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = S := by rw [h0, zero_add]
  let J_lt : Finset (Fin (2 * k)) := J.filter fun a => gateOfB a < g_idx
  let eJlt : Fin J_lt.card ≃ J_lt := (finCongr (Fintype.card_coe J_lt).symm).trans (Fintype.equivFin J_lt).symm
  let ωlt : Fin J_lt.card → Alt2FormOn Vsub := fun i => (Bop (eJlt i).1).restrict Vsub
  have hJlt_card_le : J_lt.card ≤ J.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hrk_lt : ∀ c : Fin J_lt.card → ZMod 2, c ≠ 0 →
      4 * J_lt.card + 6 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin J_lt.card, c i • (ωlt i).bilin)) := by
    intro c hc
    let cFull : Fin J.card → ZMod 2 := fun idx =>
      if h : (eJ idx).1 ∈ J_lt then c (eJlt.symm ⟨(eJ idx).1, h⟩) else 0
    have hcFull_ne : cFull ≠ 0 := by
      intro h0; apply hc; funext i
      have hiJ : (eJlt i).1 ∈ J := (Finset.mem_filter.mp (eJlt i).2).1
      have h := congrFun h0 (eJ.symm ⟨(eJlt i).1, hiJ⟩)
      dsimp only [cFull] at h
      have hmem : (eJ (eJ.symm ⟨(eJlt i).1, hiJ⟩)).1 ∈ J_lt := by simp [(eJlt i).2]
      simp only [hmem, ↓reduceDIte] at h
      have heq : (⟨(eJ (eJ.symm ⟨(eJlt i).1, hiJ⟩)).1, hmem⟩ : J_lt) = eJlt i := Subtype.ext (by simp)
      rwa [heq, Equiv.symm_apply_apply] at h
    have hsum_eq : (∑ i : Fin J_lt.card, c i • (ωlt i).bilin) =
        ∑ idx : Fin J.card, cFull idx • ((Bop (eJ idx).1).restrict Vsub).bilin := by
      symm
      calc _ = ∑ idx ∈ Finset.univ.filter (fun idx : Fin J.card => (eJ idx).1 ∈ J_lt),
              cFull idx • ((Bop (eJ idx).1).restrict Vsub).bilin := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun idx _ hidx => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
            simp only [cFull, hidx, ↓reduceDIte, zero_smul]
        _ = ∑ i : Fin J_lt.card, c i • (ωlt i).bilin := by
            refine Finset.sum_bij (fun idx hidx => eJlt.symm ⟨(eJ idx).1, (Finset.mem_filter.mp hidx).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ hEq
              have h1 := congrArg (fun t => (eJlt t).1) hEq
              simp only [Equiv.apply_symm_apply] at h1; exact eJ.injective (Subtype.ext h1)
            · intro i _
              have hiJ : (eJlt i).1 ∈ J := (Finset.mem_filter.mp (eJlt i).2).1
              refine ⟨eJ.symm ⟨(eJlt i).1, hiJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(eJlt i).2]⟩, ?_⟩
              apply eJlt.injective; apply Subtype.ext; simp
            · intro idx hidx; have hm : (eJ idx).1 ∈ J_lt := (Finset.mem_filter.mp hidx).2
              simp only [cFull, hm, ↓reduceDIte, ωlt, Equiv.apply_symm_apply]
    rw [hsum_eq]; have := hωJ_rk46 cFull hcFull_ne; omega
  let Mb : Fin (2 * k) → Fin (2 * k) → ZMod 2 := fun a b =>
    ∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b
  have hMb_J : ∀ v₁ v₂ v₃ v₄ : Vsub,
      wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ =
        ∑ a ∈ J, ∑ b ∈ J, Mb a b * wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄ := by
    intro v₁ v₂ v₃ v₄; rw [hwedge_eq v₁ v₂ v₃ v₄]
    calc _ = ∑ p : Fin k, cP p * (∑ a ∈ J, ∑ b ∈ J, lamB (leftIdx p) a * lamB (rightIdx p) b *
            wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄) :=
          Finset.sum_congr rfl fun p _ => by
            congr 1; rw [hlamB_eq (leftIdx p), hlamB_eq (rightIdx p), wedge22EvalBilin_sum_left]
            refine Finset.sum_congr rfl fun a _ => by
              rw [wedge22EvalBilin_sum_right]; exact Finset.sum_congr rfl fun b _ => by
                rw [wedge22EvalBilin_smul_left, wedge22EvalBilin_smul_right]; ring
      _ = _ := by
          simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => by
            dsimp only [Mb]; rw [Finset.sum_mul]
  have hMb_supp : ∀ a ∈ J, ∀ b ∈ J, Mb a b ≠ 0 → a ∈ J_lt ∧ b ∈ J_lt := by
    intro a ha b hb hne
    have hex : ∃ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero fun p _ => hall p)
    obtain ⟨p, hp⟩ := hex
    have hc_ne : cP p ≠ 0 := fun h0 => hp (by rw [h0, zero_mul, zero_mul])
    have hL_ne : lamB (leftIdx p) a ≠ 0 := fun h0 => hp (by rw [h0, mul_zero, zero_mul])
    have hR_ne : lamB (rightIdx p) b ≠ 0 := fun h0 => hp (by rw [h0, mul_zero])
    have hp_lt := hcP_lt p hc_ne
    have ha_le := hgateOfB_mono (hlamB_supp (leftIdx p) a hL_ne).2
    have hb_le := hgateOfB_mono (hlamB_supp (rightIdx p) b hR_ne).2
    rw [← hgl p] at hb_le
    exact ⟨Finset.mem_filter.mpr ⟨ha, lt_of_le_of_lt ha_le hp_lt⟩,
      Finset.mem_filter.mpr ⟨hb, lt_of_le_of_lt hb_le hp_lt⟩⟩
  have hMb_lt : ∀ v₁ v₂ v₃ v₄ : Vsub,
      wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ =
        ∑ a ∈ J_lt, ∑ b ∈ J_lt, Mb a b * wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄ := by
    intro v₁ v₂ v₃ v₄; rw [hMb_J v₁ v₂ v₃ v₄]
    calc _ = ∑ a ∈ J_lt, ∑ b ∈ J, Mb a b * wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄ := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha ha_not =>
            Finset.sum_eq_zero fun b hb => by
              have h0 : Mb a b = 0 := by by_contra hne; exact ha_not (hMb_supp a ha b hb hne).1
              rw [h0, zero_mul]
      _ = _ := Finset.sum_congr rfl fun a ha => by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hb_not => by
            have h0 : Mb a b = 0 := by
              by_contra hne; exact hb_not (hMb_supp a (Finset.mem_filter.mp ha).1 b hb hne).2
            rw [h0, zero_mul]
  obtain ⟨γ_lt, hγ_lt⟩ := fold_wedge_sum_to_upper_tri (E := Vsub) J_lt eJlt (fun a => ((Bop a).restrict Vsub).bilin) Mb
  obtain ⟨⟨aCoeff, haEq⟩, ⟨bCoeff, hbEq⟩⟩ := wedge22_mem_span_implies_factors_mem_span ωlt hrk_lt αg βg γ_lt
    (fun v₁ v₂ v₃ v₄ => by rw [hMb_lt, hγ_lt]) hαβ_ne
  let lamL : Fin (2 * k) → ZMod 2 := fun a => if h : a ∈ J_lt then aCoeff (eJlt.symm ⟨a, h⟩) else 0
  let lamR : Fin (2 * k) → ZMod 2 := fun a => if h : a ∈ J_lt then bCoeff (eJlt.symm ⟨a, h⟩) else 0
  have hsum_ext : ∀ (c : Fin J_lt.card → ZMod 2),
      (∑ i : Fin J_lt.card, c i • (ωlt i).bilin) =
      ∑ a ∈ J, (if h : a ∈ J_lt then c (eJlt.symm ⟨a, h⟩) else 0) • ((Bop a).restrict Vsub).bilin := fun c => by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    calc ∑ i : Fin J_lt.card, c i * (ωlt i).bilin x y
        = ∑ a ∈ J_lt, (if h : a ∈ J_lt then c (eJlt.symm ⟨a, h⟩) else 0) * ((Bop a).restrict Vsub).bilin x y := by
            rw [← Finset.sum_coe_sort J_lt, ← Equiv.sum_comp eJlt]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hm : (eJlt i).1 ∈ J_lt := (eJlt i).2
            simp only [hm, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]; rfl
      _ = ∑ a ∈ J, (if h : a ∈ J_lt then c (eJlt.symm ⟨a, h⟩) else 0) * ((Bop a).restrict Vsub).bilin x y :=
            Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha_not => by
              simp only [ha_not, ↓reduceDIte, zero_mul]
  have hα_exp : αg.bilin = ∑ a ∈ J, lamL a • ((Bop a).restrict Vsub).bilin := by rw [haEq]; exact hsum_ext aCoeff
  have hβ_exp : βg.bilin = ∑ a ∈ J, lamR a • ((Bop a).restrict Vsub).bilin := by rw [hbEq]; exact hsum_ext bCoeff
  exact ⟨αg, βg, lamL, lamR, hBuRaw, hBvRaw, hαβ_ne, hMb_J,
    fun a ha => by by_contra hnot; exact ha (by have hna : a ∉ J_lt := fun hm => hnot (Finset.mem_filter.mp hm); simp only [lamL, hna, ↓reduceDIte]),
    fun a ha => by by_contra hnot; exact ha (by have hna : a ∉ J_lt := fun hm => hnot (Finset.mem_filter.mp hm); simp only [lamR, hna, ↓reduceDIte]),
    hα_exp, hβ_exp⟩

/-- Modular helper for Step 4 of `quotient_dim_deg4_collapse_to_deg3_subspace`:
extracts `lamL, lamR, ℓL, ℓR, cL, cR`, the invertible `2 × 2` minor, and symmetry of `Mtot`. -/
private lemma heavy_gate_factor_on_Vsub {N k : ℕ}
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2)) (Vsub : Submodule (ZMod 2) V₀)
    (g_idx : ℕ) (gateOfB : Fin (2 * k) → ℕ)
    (hgateOfB_mono : ∀ {κ₁ κ₂ : Fin (2 * k)}, κ₁ ≤ κ₂ → gateOfB κ₁ ≤ gateOfB κ₂)
    (opB : Fin (2 * k) → (Fin N → ZMod 2) → ZMod 2)
    (hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1))
    (Bop : Fin (2 * k) → Alt2FormOn V₀)
    (hBopRaw : ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y)
    (J : Finset (Fin (2 * k))) (eJ : Fin J.card ≃ J)
    (hωJ_rk46 : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      4 * J.card + 6 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin)))
    (lamB : Fin (2 * k) → Fin (2 * k) → ZMod 2)
    (hlamB_supp : ∀ κ a, lamB κ a ≠ 0 → a ∈ J ∧ a ≤ κ)
    (hlamB_eq : ∀ κ, ((Bop κ).restrict Vsub).bilin = ∑ a ∈ J, lamB κ a • ((Bop a).restrict Vsub).bilin)
    (leftIdx rightIdx : Fin k → Fin (2 * k))
    (hgl : ∀ p, gateOfB (leftIdx p) = gateOfB (rightIdx p))
    (cP : Fin k → ZMod 2)
    (hcP_lt : ∀ p, cP p ≠ 0 → gateOfB (leftIdx p) < g_idx)
    (u v : (Fin N → ZMod 2) → ZMod 2)
    (hu2 : IsDegLe 2 (fun x : V₀ => u x.1)) (hv2 : IsDegLe 2 (fun x : V₀ => v x.1))
    (hnot3 : ¬ IsDegLe 3 (fun z : Vsub => u z.1.1 * v z.1.1))
    (hδ3 : IsDegLe 3 (fun z : Vsub => u z.1.1 * v z.1.1 +
      ∑ p : Fin k, (cP p * opB (leftIdx p) z.1.1) * opB (rightIdx p) z.1.1)) :
    ∃ (lamL lamR : Fin (2 * k) → ZMod 2)
      (ℓL ℓR : Vsub →ₗ[ZMod 2] ZMod 2) (cL cR : ZMod 2),
      (∀ a, lamL a ≠ 0 → a ∈ J ∧ gateOfB a < g_idx) ∧
      (∀ a, lamR a ≠ 0 → a ∈ J ∧ gateOfB a < g_idx) ∧
      (∃ a₁ ∈ J, ∃ a₂ ∈ J, lamL a₁ * lamR a₂ + lamL a₂ * lamR a₁ = 1) ∧
      (∀ z : Vsub, u z.1.1 = ℓL z + cL + ∑ a ∈ J, lamL a * opB a z.1.1) ∧
      (∀ z : Vsub, v z.1.1 = ℓR z + cR + ∑ a ∈ J, lamR a * opB a z.1.1) ∧
      (∀ a ∈ J, ∀ b ∈ J,
        lamL a * lamR b + ∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b =
        lamL b * lamR a + ∑ p : Fin k, cP p * lamB (leftIdx p) b * lamB (rightIdx p) a) := by
  classical
  obtain ⟨αg, βg, lamL, lamR, hBuRaw, hBvRaw, hαβ_ne, hMb_J, hlamL_supp, hlamR_supp, hα_exp, hβ_exp⟩ :=
    heavy_gate_factor_coeffs_on_Vsub V₀ Vsub g_idx gateOfB hgateOfB_mono opB hopB_deg2 Bop hBopRaw
      J eJ hωJ_rk46 lamB hlamB_supp hlamB_eq leftIdx rightIdx hgl cP hcP_lt u v hu2 hv2 hnot3 hδ3
  let Mb : Fin (2 * k) → Fin (2 * k) → ZMod 2 := fun a b =>
    ∑ p : Fin k, cP p * lamB (leftIdx p) a * lamB (rightIdx p) b
  have hminor : ∃ a₁ ∈ J, ∃ a₂ ∈ J, lamL a₁ * lamR a₂ + lamL a₂ * lamR a₁ = 1 := by
    by_contra hall; push Not at hall
    have hsymm : ∀ a₁ ∈ J, ∀ a₂ ∈ J, lamL a₁ * lamR a₂ = lamL a₂ * lamR a₁ := fun a₁ ha₁ a₂ ha₂ => by
      rcases zmod2_eq_zero_or_one (lamL a₁ * lamR a₂ + lamL a₂ * lamR a₁) with h0 | h1
      · calc lamL a₁ * lamR a₂ = (lamL a₁ * lamR a₂ + lamL a₂ * lamR a₁) + lamL a₂ * lamR a₁ := by
              rw [add_assoc, zmod2_add_self, add_zero]
          _ = lamL a₂ * lamR a₁ := by rw [h0, zero_add]
      · exact absurd h1 (hall a₁ ha₁ a₂ ha₂)
    obtain ⟨v₁, v₂, v₃, v₄, hvne⟩ := hαβ_ne
    apply hvne; rw [hα_exp, hβ_exp, wedge22EvalBilin_sum_left]
    have hrew : (∑ a ∈ J, wedge22EvalBilin (lamL a • ((Bop a).restrict Vsub).bilin)
          (∑ b ∈ J, lamR b • ((Bop b).restrict Vsub).bilin) v₁ v₂ v₃ v₄) =
        ∑ a ∈ J, ∑ b ∈ J, (lamL a * lamR b) *
          wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄ :=
      Finset.sum_congr rfl fun a _ => by
        rw [wedge22EvalBilin_sum_right]; exact Finset.sum_congr rfl fun b _ => by
          rw [wedge22EvalBilin_smul_left, wedge22EvalBilin_smul_right]; ring
    rw [hrew]; exact sum_symm_alt_zmod2 J
      (fun a b => wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄)
      (fun a _ => by
        unfold wedge22EvalBilin
        set B := ((Bop a).restrict Vsub).bilin
        calc B v₁ v₂ * B v₃ v₄ + B v₁ v₃ * B v₂ v₄ + B v₁ v₄ * B v₂ v₃ +
              B v₃ v₄ * B v₁ v₂ + B v₂ v₄ * B v₁ v₃ + B v₂ v₃ * B v₁ v₄
            = (B v₁ v₂ * B v₃ v₄ + B v₁ v₂ * B v₃ v₄) + (B v₁ v₃ * B v₂ v₄ + B v₁ v₃ * B v₂ v₄) +
              (B v₁ v₄ * B v₂ v₃ + B v₁ v₄ * B v₂ v₃) := by ring
          _ = 0 := by simp [zmod2_add_self])
      (fun a _ b _ => by unfold wedge22EvalBilin; ring)
      (fun a b => lamL a * lamR b) hsymm
  have mkAff : ∀ (f : (Fin N → ZMod 2) → ZMod 2) (Bf : Vsub →ₗ[ZMod 2] Vsub →ₗ[ZMod 2] ZMod 2)
      (hBf : ∀ x y : Vsub, Bf x y = polarForm (fun z : Vsub => f z.1.1) x y)
      (lam : Fin (2 * k) → ZMod 2) (hexp : Bf = ∑ a ∈ J, lam a • ((Bop a).restrict Vsub).bilin),
      ∃ (ℓ : Vsub →ₗ[ZMod 2] ZMod 2) (c : ZMod 2), ∀ z : Vsub, f z.1.1 = ℓ z + c + ∑ a ∈ J, lam a * opB a z.1.1 := by
    intro f Bf hBf lam hexp
    let diff : Vsub → ZMod 2 := fun z => f z.1.1 + ∑ a ∈ J, lam a * opB a z.1.1
    have hpf0 : ∀ x y : Vsub, polarForm diff x y = 0 := fun x y => by
      have h1 : polarForm diff x y = polarForm (fun z : Vsub => f z.1.1) x y +
          ∑ a ∈ J, lam a * polarForm (fun z : Vsub => opB a z.1.1) x y := by
        change polarForm ((fun z : Vsub => f z.1.1) + fun z : Vsub => ∑ a ∈ J, lam a * opB a z.1.1) x y = _
        rw [polarForm_add_fn, polarForm_sum_fn]; congr 1; exact Finset.sum_congr rfl fun a _ => polarForm_smul_fn _ _ _ _
      rw [h1, ← hBf x y]
      have hB : ∀ a, polarForm (fun z : Vsub => opB a z.1.1) x y = ((Bop a).restrict Vsub).bilin x y :=
        fun a => (hBopRaw a x.1 y.1).symm
      simp_rw [hB]
      have hlin := LinearMap.congr_fun (LinearMap.congr_fun hexp x) y
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hlin
      rw [hlin, zmod2_add_self]
    obtain ⟨L, c, hLc⟩ := (polarForm_eq_zero_iff_affine diff).mp hpf0
    exact ⟨L, c, fun z => by
      calc f z.1.1 = diff z + ∑ a ∈ J, lam a * opB a z.1.1 := by dsimp only [diff]; rw [add_assoc, zmod2_add_self, add_zero]
        _ = L z + c + ∑ a ∈ J, lam a * opB a z.1.1 := by rw [hLc z]⟩
  obtain ⟨ℓL, cL, hℓL⟩ := mkAff u αg.bilin hBuRaw lamL hα_exp
  obtain ⟨ℓR, cR, hℓR⟩ := mkAff v βg.bilin hBvRaw lamR hβ_exp
  have hMtot_symm : ∀ a ∈ J, ∀ b ∈ J, lamL a * lamR b + Mb a b = lamL b * lamR a + Mb b a := by
    let Mmat : Matrix (Fin J.card) (Fin J.card) (ZMod 2) := fun i₁ i₂ =>
      lamL (eJ i₁).1 * lamR (eJ i₂).1 + Mb (eJ i₁).1 (eJ i₂).1
    let ωJ : Fin J.card → Alt2FormOn Vsub := fun idx => (Bop (eJ idx).1).restrict Vsub
    have hM_sum : ∀ v₁ v₂ v₃ v₄ : Vsub,
        ∑ i₁ : Fin J.card, ∑ i₂ : Fin J.card, Mmat i₁ i₂ * wedge22EvalBilin (ωJ i₁).bilin (ωJ i₂).bilin v₁ v₂ v₃ v₄ = 0 := by
      intro v₁ v₂ v₃ v₄
      have hstep1 : (∑ i₁ : Fin J.card, ∑ i₂ : Fin J.card,
            Mmat i₁ i₂ * wedge22EvalBilin (ωJ i₁).bilin (ωJ i₂).bilin v₁ v₂ v₃ v₄) =
          (∑ a ∈ J, ∑ b ∈ J, (lamL a * lamR b) *
            wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄) +
          (∑ a ∈ J, ∑ b ∈ J, Mb a b *
            wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ]
        refine Finset.sum_congr rfl fun i₁ _ => by
          rw [← Finset.sum_add_distrib, ← Finset.sum_coe_sort J, ← Equiv.sum_comp eJ]
          exact Finset.sum_congr rfl fun i₂ _ => by dsimp only [Mmat, ωJ]; ring
      have hleft : (∑ a ∈ J, ∑ b ∈ J, (lamL a * lamR b) *
            wedge22EvalBilin ((Bop a).restrict Vsub).bilin ((Bop b).restrict Vsub).bilin v₁ v₂ v₃ v₄) =
          wedge22EvalBilin αg.bilin βg.bilin v₁ v₂ v₃ v₄ := by
        rw [hα_exp, hβ_exp, wedge22EvalBilin_sum_left]
        refine Finset.sum_congr rfl fun a _ => by
          rw [wedge22EvalBilin_sum_right]; exact Finset.sum_congr rfl fun b _ => by
            rw [wedge22EvalBilin_smul_left, wedge22EvalBilin_smul_right]; ring
      rw [hstep1, hleft, ← hMb_J v₁ v₂ v₃ v₄, zmod2_add_self]
    have hsym := exterior_wedge_pair_symmetric_of_sum_zero ωJ
      (fun c hc => by
        have := hωJ_rk46 c hc
        change 2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin J.card, c i • ((Bop (eJ i).1).restrict Vsub).bilin))
        omega) Mmat hM_sum
    intro a ha b hb; simpa [Mmat] using hsym (eJ.symm ⟨a, ha⟩) (eJ.symm ⟨b, hb⟩)
  exact ⟨lamL, lamR, ℓL, ℓR, cL, cR, hlamL_supp, hlamR_supp, hminor, hℓL, hℓR, hMtot_symm⟩

/-- Modular Step 7 helper: Rank-Nullity drops `degQuotDimOn P' 2 W₂ ≤ degQuotDimOn P 2 V₀ - |I₂_idx|`
when `|I₂_idx|` linearly independent cubic-difference classes on `Vsub` become `IsDegLe 2` on `W₂`. -/
private lemma quotient_dim_rank_nullity_drop {N m Hcard : ℕ} (P P' : MCProgram N m)
    (V₀ Vstar W₂ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hVstar_le : Vstar ≤ V₀) (hW₂_le_Vstar : W₂ ≤ Vstar)
    (hP'_good : ∀ i : Fin (N + m), IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1) →
      ∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1)
    (hP'_bad : ∀ i : Fin (N + m), ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1) →
      ∀ x : W₂, P'.wireZ2 i x.1 = 0)
    (I₂_idx : Finset (Fin Hcard))
    (δFn : Fin Hcard → (Fin N → ZMod 2) → ZMod 2)
    (hδ_span : ∀ h : I₂_idx,
      Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun z : Vstar => δFn h.1 z.1) ∈
        Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun z : Vstar => P.wireZ2 i z.1)))
    (hδ_deg2_W₂ : ∀ h : I₂_idx, IsDegLe 2 (fun x : W₂ => δFn h.1 x.1))
    (hI₂_li : LinearIndependent (ZMod 2) (fun h : I₂_idx =>
      (Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun z : Vstar => δFn h.1 z.1) :
        (Vstar → ZMod 2) ⧸ degLeSubmodule Vstar 2))) :
    I₂_idx.card ≤ degQuotDimOn P 2 V₀ ∧ degQuotDimOn P' 2 W₂ ≤ degQuotDimOn P 2 V₀ - I₂_idx.card := by
  let S_Vstar := Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
    Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun z : Vstar => P.wireZ2 i z.1))
  let S_W₂ := Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
    Submodule.Quotient.mk (p := degLeSubmodule W₂ 2) (fun x : W₂ => P.wireZ2 i x.1))
  let S_P' := Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
    Submodule.Quotient.mk (p := degLeSubmodule W₂ 2) (fun x : W₂ => P'.wireZ2 i x.1))
  have hSP'_le : S_P' ≤ S_W₂ := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    by_cases h3 : IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1)
    · have hfn : (fun x : W₂ => P'.wireZ2 i x.1) = fun x : W₂ => P.wireZ2 i x.1 := funext fun x => hP'_good i h3 x
      dsimp only; rw [hfn]; exact Submodule.subset_span ⟨i, rfl⟩
    · have hfn : (fun x : W₂ => P'.wireZ2 i x.1) = fun _ : W₂ => 0 := funext fun x => hP'_bad i h3 x
      dsimp only; rw [hfn]
      have h0 : Submodule.Quotient.mk (p := degLeSubmodule W₂ 2) (fun _ : W₂ => (0 : ZMod 2)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (isDegLe_const 2 0)
      rw [h0]; exact Submodule.zero_mem _)
  let res : (Vstar → ZMod 2) →ₗ[ZMod 2] (W₂ → ZMod 2) :=
    { toFun := fun f x => f ⟨x.1, hW₂_le_Vstar x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hres_le : degLeSubmodule Vstar 2 ≤ (degLeSubmodule W₂ 2).comap res := fun f hf =>
    isDegLe_comp_add (fun x : W₂ => (⟨x.1, hW₂_le_Vstar x.2⟩ : Vstar)) (fun _ _ => rfl)
      (show IsDegLe 2 f from hf)
  let qmap := Submodule.mapQ (degLeSubmodule Vstar 2) (degLeSubmodule W₂ 2) res hres_le
  let φ : S_Vstar →ₗ[ZMod 2] ((W₂ → ZMod 2) ⧸ degLeSubmodule W₂ 2) := qmap.comp S_Vstar.subtype
  have hrg_φ : LinearMap.range φ = S_W₂ := by
    have hmap : S_Vstar.map qmap = S_W₂ := by
      dsimp only [S_Vstar, S_W₂]; rw [Submodule.map_span]
      congr 1; ext y; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]; rfl
    rw [← hmap]; ext y; simp [φ, LinearMap.mem_range, Submodule.mem_map]
  let δClass : I₂_idx → S_Vstar := fun h =>
    ⟨Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun z : Vstar => δFn h.1 z.1), hδ_span h⟩
  have hδClass_ker : ∀ h : I₂_idx, δClass h ∈ LinearMap.ker φ := fun h => by
    change qmap (Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun z : Vstar => δFn h.1 z.1)) = 0
    dsimp only [qmap]; rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hδ_deg2_W₂ h
  have hδClass_li : LinearIndependent (ZMod 2) δClass := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hv : (∑ h : I₂_idx, c h • (δClass h).1) = 0 := by
      have := congrArg Subtype.val hc; rwa [Submodule.coe_sum] at this
    exact (Fintype.linearIndependent_iff.mp hI₂_li) c hv
  have hker_ge : I₂_idx.card ≤ finrank (ZMod 2) (LinearMap.ker φ) := by
    let ψ : (I₂_idx → ZMod 2) →ₗ[ZMod 2] S_Vstar :=
      { toFun := fun c => ∑ h : I₂_idx, c h • δClass h
        map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun k _ => by simp [Finset.smul_sum, smul_smul] }
    have hψ_inj : LinearMap.ker ψ = ⊥ := eq_bot_iff.mpr fun c hc => by
      rw [Submodule.mem_bot]; exact funext ((Fintype.linearIndependent_iff.mp hδClass_li) c hc)
    have hψ_le : LinearMap.range ψ ≤ LinearMap.ker φ := by
      rintro _ ⟨c, rfl⟩; exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (hδClass_ker h)
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hψ_inj, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
    have := Submodule.finrank_mono hψ_le; omega
  have hrn_φ := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrg_φ] at hrn_φ
  have hSV_le : finrank (ZMod 2) S_Vstar ≤ degQuotDimOn P 2 V₀ := degQuotDimOn_le_of_le P 2 hVstar_le
  have hSP'_dim_le : degQuotDimOn P' 2 W₂ ≤ finrank (ZMod 2) S_W₂ := Submodule.finrank_mono hSP'_le
  omega

open Classical in
/-- Helper splitting any wire combination into Good (`IsDegLe 3`), Heavy (`δ g`), and Basis (`B₄`) parts. -/
private lemma split_sum_good_heavy_basis {N m : ℕ} (P : MCProgram N m)
    (V₀ Vstar : Submodule (ZMod 2) (Fin N → ZMod 2))
    (B₄ : Finset (Fin m)) (eB₄ : Fin B₄.card ↪o Fin m)
    (heB₄_mem : ∀ p : Fin B₄.card, eB₄ p ∈ B₄)
    (heB₄_range : ∀ b ∈ B₄, ∃ p : Fin B₄.card, eB₄ p = b)
    (cBasis : Fin m → Fin m → ZMod 2)
    (δ : Fin m → (Fin N → ZMod 2) → ZMod 2)
    (hδ_def : ∀ g x, δ g x = P.wireZ2 ⟨N + g.1, by omega⟩ x + ∑ b ∈ B₄, cBasis g b * P.wireZ2 ⟨N + b.1, by omega⟩ x)
    (opB : Fin (2 * B₄.card) → (Fin N → ZMod 2) → ZMod 2)
    (leftIdx rightIdx : Fin B₄.card → Fin (2 * B₄.card))
    (hB_wire : ∀ p (x : V₀), opB (leftIdx p) x.1 * opB (rightIdx p) x.1 = P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1)
    (Heavy : Finset (Fin m))
    (hHeavy_iff : ∀ g : Fin m, g ∈ Heavy ↔
      ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) ∧ g ∉ B₄)
    (idx : ℕ) (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2)
    (hα_supp : ∀ j : Fin (N + m), α j ≠ 0 → j.1 < idx) (x : V₀) :
    c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
      (c₀ + ∑ j : Fin (N + m), (if IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1) then α j else 0) * P.wireZ2 j x.1) +
      (∑ g : Heavy, (if N + g.1.1 < idx then α ⟨N + g.1.1, by omega⟩ else 0) * δ g.1 x.1) +
      (∑ p : Fin B₄.card,
        ((if N + (eB₄ p).1 < idx ∧ ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)
          then α ⟨N + (eB₄ p).1, by omega⟩ else 0) +
          ∑ g : Heavy, (if N + g.1.1 < idx then α ⟨N + g.1.1, by omega⟩ else 0) * cBasis g.1 (eB₄ p)) *
          (opB (leftIdx p) x.1 * opB (rightIdx p) x.1)) := by
  let αGood : Fin (N + m) → ZMod 2 := fun j => if IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1) then α j else 0
  let αH : Heavy → ZMod 2 := fun g => if N + g.1.1 < idx then α ⟨N + g.1.1, by omega⟩ else 0
  let γB : Fin B₄.card → ZMod 2 := fun p =>
    (if N + (eB₄ p).1 < idx ∧ ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)
      then α ⟨N + (eB₄ p).1, by omega⟩ else 0) + ∑ g : Heavy, αH g * cBasis g.1 (eB₄ p)
  let BadW : Finset (Fin (N + m)) := Finset.univ.filter fun j => ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1)
  have hBadW_in : ∀ j ∈ BadW, N ≤ j.1 := fun j hj => by
    by_contra hlt; push Not at hlt; apply (Finset.mem_filter.mp hj).2
    have hlin : (fun z : Vstar => P.wireZ2 j z.1) = fun z => (coordLin ⟨j.1, hlt⟩).comp Vstar.subtype z :=
      funext fun z => mcProgram_input_wire_eq P ⟨j.1, hlt⟩ z.1
    rw [hlin]; exact isDegLe_linear 3 (by omega) _
  let BadH : Finset (Fin (N + m)) := BadW.filter fun j => ∃ h : N ≤ j.1, (⟨j.1 - N, by omega⟩ : Fin m) ∉ B₄
  let BadB : Finset (Fin (N + m)) := BadW.filter fun j => ∃ h : N ≤ j.1, (⟨j.1 - N, by omega⟩ : Fin m) ∈ B₄
  have hbad_eq : (∑ j : Fin (N + m), (if ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1) then α j else 0) * P.wireZ2 j x.1) =
      (∑ g : Heavy, αH g * P.wireZ2 ⟨N + g.1.1, by omega⟩ x.1) +
      (∑ p : Fin B₄.card,
        (if N + (eB₄ p).1 < idx ∧ ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)
          then α ⟨N + (eB₄ p).1, by omega⟩ else 0) * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1) := by
    have h1 : (∑ j : Fin (N + m), (if ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1) then α j else 0) * P.wireZ2 j x.1) =
        ∑ j ∈ BadW, α j * P.wireZ2 j x.1 := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have hdisj : Disjoint BadH BadB := Finset.disjoint_left.mpr fun j h1 h2 => by
      rcases (Finset.mem_filter.mp h1).2 with ⟨_, hnot⟩; rcases (Finset.mem_filter.mp h2).2 with ⟨_, hmem⟩; exact hnot hmem
    have hunion : BadW = BadH ∪ BadB := by
      ext j; simp only [Finset.mem_union, BadH, BadB, Finset.mem_filter]
      exact ⟨fun hj => by have hN := hBadW_in j hj; by_cases hm : (⟨j.1 - N, by omega⟩ : Fin m) ∈ B₄
                          · exact Or.inr ⟨hj, hN, hm⟩
                          · exact Or.inl ⟨hj, hN, hm⟩,
             fun h => h.elim And.left And.left⟩
    rw [h1, hunion, Finset.sum_union hdisj]; congr 1
    · refine Finset.sum_bij (fun j hj =>
        ⟨⟨j.1 - N, by have := hBadW_in j (Finset.mem_filter.mp hj).1; omega⟩, by
          have hjBad := (Finset.mem_filter.mp hj).1; have hN := hBadW_in j hjBad
          rcases (Finset.mem_filter.mp hj).2 with ⟨_, hnotB⟩
          rw [hHeavy_iff]; refine ⟨?_, hnotB⟩
          have heq : (⟨N + (j.1 - N), by omega⟩ : Fin (N + m)) = j := Fin.ext (by dsimp only; omega)
          rw [heq]; exact (Finset.mem_filter.mp hjBad).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ hEq
        have hN1 := hBadW_in j₁ (Finset.mem_filter.mp hj₁).1; have hN2 := hBadW_in j₂ (Finset.mem_filter.mp hj₂).1
        have hv := congrArg (fun t : Heavy => t.1.1) hEq; dsimp only at hv; exact Fin.ext (by omega)
      · intro g _
        have hg_mem := (hHeavy_iff g.1).mp g.2
        refine ⟨⟨N + g.1.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hg_mem.1⟩, by dsimp only; omega, by
            have heq : (⟨N + g.1.1 - N, by omega⟩ : Fin m) = g.1 := Fin.ext (by dsimp only; omega)
            rw [heq]; exact hg_mem.2⟩, Subtype.ext (Fin.ext (by dsimp only; omega))⟩
      · intro j hj
        have hN := hBadW_in j (Finset.mem_filter.mp hj).1
        have heq : (⟨N + (j.1 - N), by omega⟩ : Fin (N + m)) = j := Fin.ext (by dsimp only; omega)
        dsimp only [αH]; simp only [heq]
        by_cases hlt : N + (j.1 - N) < idx
        · simp only [hlt, ↓reduceIte]
        · have hα0 : α j = 0 := by by_contra hne; exact hlt (by have := hα_supp j hne; omega)
          simp only [hlt, ↓reduceIte, hα0, zero_mul]
    · symm
      calc _ = ∑ p ∈ Finset.univ.filter (fun p : Fin B₄.card =>
              ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)),
              α ⟨N + (eB₄ p).1, by omega⟩ * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1 := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hnot3 : ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)
            · by_cases hlt : N + (eB₄ p).1 < idx; · simp [hnot3, hlt]
              · have hα0 : α ⟨N + (eB₄ p).1, by omega⟩ = 0 := by by_contra hne; exact hlt (hα_supp _ hne)
                simp [hnot3, hlt, hα0]
            · simp [hnot3]
        _ = ∑ j ∈ BadB, α j * P.wireZ2 j x.1 := by
            refine Finset.sum_bij (fun p _ => (⟨N + (eB₄ p).1, by omega⟩ : Fin (N + m))) ?_ ?_ ?_ ?_
            · intro p hp
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, by dsimp only; omega, ?_⟩
              have heq : (⟨N + (eB₄ p).1 - N, by omega⟩ : Fin m) = eB₄ p := Fin.ext (by dsimp only; omega)
              rw [heq]; exact heB₄_mem p
            · intro _ _ _ _ hEq; apply eB₄.injective; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega)
            · intro j hj
              have hjBad := (Finset.mem_filter.mp hj).1; have hN := hBadW_in j hjBad
              rcases (Finset.mem_filter.mp hj).2 with ⟨_, hmemB⟩
              obtain ⟨p, hp⟩ := heB₄_range ⟨j.1 - N, by omega⟩ hmemB
              have hval : (eB₄ p).1 = j.1 - N := by rw [hp]
              have heq : (⟨N + (eB₄ p).1, by omega⟩ : Fin (N + m)) = j := Fin.ext (by dsimp only; omega)
              exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact (Finset.mem_filter.mp hjBad).2⟩, heq⟩
            · intro _ _; rfl
  have hδ_B_sum : ∀ g : Heavy, δ g.1 x.1 = P.wireZ2 ⟨N + g.1.1, by omega⟩ x.1 +
      ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1 := fun g => by
    rw [hδ_def g.1 x.1]; congr 1; symm
    refine Finset.sum_bij (fun p _ => eB₄ p) (fun p _ => heB₄_mem p)
      (fun _ _ _ _ h => eB₄.injective h)
      (fun b hb => by obtain ⟨p, hp⟩ := heB₄_range b hb; exact ⟨p, Finset.mem_univ p, hp⟩)
      (fun _ _ => rfl)
  have hbase : c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
      (c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j x.1) +
      ∑ j : Fin (N + m), (if ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1) then α j else 0) * P.wireZ2 j x.1 := by
    rw [add_assoc, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun j _ => by dsimp only [αGood]; split_ifs <;> simp
  change c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
    (c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j x.1) + (∑ g : Heavy, αH g * δ g.1 x.1) +
    (∑ p : Fin B₄.card, γB p * (opB (leftIdx p) x.1 * opB (rightIdx p) x.1))
  rw [hbase, hbad_eq]; simp_rw [hB_wire _ x, hδ_B_sum, mul_add, Finset.sum_add_distrib]
  have hdouble : (∑ g : Heavy, αH g * ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1) =
      ∑ p : Fin B₄.card, (∑ g : Heavy, αH g * cBasis g.1 (eB₄ p)) * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1 := by
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
  rw [hdouble]
  have hγ_split : (∑ p : Fin B₄.card, γB p * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1) =
      (∑ p : Fin B₄.card, (if N + (eB₄ p).1 < idx ∧ ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)
        then α ⟨N + (eB₄ p).1, by omega⟩ else 0) * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1) +
      ∑ p : Fin B₄.card, (∑ g : Heavy, αH g * cBasis g.1 (eB₄ p)) * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => by dsimp only [γB]; ring
  rw [hγ_split]
  set S1 := c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j x.1
  set S2 := ∑ g : Heavy, αH g * P.wireZ2 ⟨N + g.1.1, by omega⟩ x.1
  set S3 := ∑ p : Fin B₄.card, (if N + (eB₄ p).1 < idx ∧ ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)
      then α ⟨N + (eB₄ p).1, by omega⟩ else 0) * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1
  set U4 := ∑ p : Fin B₄.card, (∑ g : Heavy, αH g * cBasis g.1 (eB₄ p)) * P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1
  calc S1 + (S2 + S3) = S1 + (S2 + S3) + (U4 + U4) := by rw [zmod2_add_self, add_zero]
    _ = S1 + (S2 + U4) + (S3 + U4) := by ring

open Classical in
/-- Modular Step 6 helper: chronological elimination of ALL non-`IsDegLe 3` wires (both basis `B₄`
and arbitrarily many heavy non-basis `Heavy` gates!) on `W₂`. -/
private lemma chronological_elim_heavy_and_basis {N m : ℕ} (P : MCProgram N m)
    (V₀ Vstar W₂ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hVstar_le : Vstar ≤ V₀) (hW₂_le_V₀ : W₂ ≤ V₀)
    (L₁ L₂ : ∀ (g : ℕ), g < m → MCAffine (N + g))
    (B₄ : Finset (Fin m)) (eB₄ : Fin B₄.card ↪o Fin m)
    (heB₄_mem : ∀ p : Fin B₄.card, eB₄ p ∈ B₄)
    (heB₄_range : ∀ b ∈ B₄, ∃ p : Fin B₄.card, eB₄ p = b)
    (cBasis : Fin m → Fin m → ZMod 2)
    (hcBasis_supp : ∀ g b, cBasis g b ≠ 0 → b ∈ B₄ ∧ b ≤ g)
    (δ : Fin m → (Fin N → ZMod 2) → ZMod 2)
    (hδ_def : ∀ g x, δ g x = P.wireZ2 ⟨N + g.1, by omega⟩ x + ∑ b ∈ B₄, cBasis g b * P.wireZ2 ⟨N + b.1, by omega⟩ x)
    (hδ_deg3_V₀ : ∀ g : Fin m, IsDegLe 3 (fun x : V₀ => δ g x.1))
    (gateOfB : Fin (2 * B₄.card) → Fin m)
    (hgateOfB_mono : ∀ {κ₁ κ₂ : Fin (2 * B₄.card)}, κ₁ ≤ κ₂ → (gateOfB κ₁).1 ≤ (gateOfB κ₂).1)
    (opB : Fin (2 * B₄.card) → (Fin N → ZMod 2) → ZMod 2)
    (hopB_def : ∀ κ x, opB κ x =
      if κ.1 % 2 = 0 then
        boolToZ2 (L₁ (gateOfB κ).1 (gateOfB κ).isLt).const +
          ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₁ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
      else
        boolToZ2 (L₂ (gateOfB κ).1 (gateOfB κ).isLt).const +
          ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₂ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)
    (hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1))
    (Bop : Fin (2 * B₄.card) → Alt2FormOn V₀)
    (hBopRaw : ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y)
    (J : Finset (Fin (2 * B₄.card))) (eJ : Fin J.card ≃ J)
    (hωJ_rk_comap : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict (Vstar.comap V₀.subtype)).bilin)))
    (lamB : Fin (2 * B₄.card) → Fin (2 * B₄.card) → ZMod 2)
    (hlamB_supp : ∀ κ a, lamB κ a ≠ 0 → a ∈ J ∧ a ≤ κ)
    (hlamB_eq_comap : ∀ κ, ((Bop κ).restrict (Vstar.comap V₀.subtype)).bilin =
      ∑ a ∈ J, lamB κ a • ((Bop a).restrict (Vstar.comap V₀.subtype)).bilin)
    (ctailB : Fin (2 * B₄.card) → ZMod 2)
    (hopB_W₂ : ∀ κ (x : W₂), opB κ x.1 = ctailB κ + ∑ a ∈ J, lamB κ a * opB a x.1)
    (leftIdx rightIdx : Fin B₄.card → Fin (2 * B₄.card))
    (hgl_eq : ∀ p, gateOfB (leftIdx p) = eB₄ p)
    (hgr_eq : ∀ p, gateOfB (rightIdx p) = eB₄ p)
    (hB_wire : ∀ p (x : V₀), opB (leftIdx p) x.1 * opB (rightIdx p) x.1 = P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ x.1)
    (Heavy : Finset (Fin m))
    (hHeavy_iff : ∀ g : Fin m, g ∈ Heavy ↔
      ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) ∧ g ∉ B₄)
    (cH : Heavy → ZMod 2) (etaH : Heavy → Fin (2 * B₄.card) → ZMod 2)
    (hδ_W₂ : ∀ (g : Heavy) (x : W₂), δ g.1 x.1 = cH g + ∑ a ∈ J, etaH g a * opB a x.1)
    (hetaH_lt : ∀ (g : Heavy) (a : Fin (2 * B₄.card)), a ∈ J → etaH g a ≠ 0 → (gateOfB a).1 < g.1.1) :
    ∀ (idx : ℕ), idx ≤ N + m →
      ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        (∀ j : Fin (N + m), α j ≠ 0 → j.1 < idx) →
        IsDegLe 3 (fun z : Vstar => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j z.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          (∀ j : Fin (N + m), β j ≠ 0 → j.1 < idx ∧ IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1)) ∧
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P.wireZ2 j x.1 := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
      intro hidx_le c₀ α hα_supp hdeg3
      let αGood : Fin (N + m) → ZMod 2 := fun j => if IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1) then α j else 0
      let αH : Heavy → ZMod 2 := fun g => if N + g.1.1 < idx then α ⟨N + g.1.1, by omega⟩ else 0
      let γB : Fin B₄.card → ZMod 2 := fun p =>
        (if N + (eB₄ p).1 < idx ∧ ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)
          then α ⟨N + (eB₄ p).1, by omega⟩ else 0) + ∑ g : Heavy, αH g * cBasis g.1 (eB₄ p)
      have hsplit_sum : ∀ x : V₀,
          c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            (c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j x.1) +
            (∑ g : Heavy, αH g * δ g.1 x.1) +
            (∑ p : Fin B₄.card, γB p * (opB (leftIdx p) x.1 * opB (rightIdx p) x.1)) :=
        split_sum_good_heavy_basis P V₀ Vstar B₄ eB₄ heB₄_mem heB₄_range cBasis δ hδ_def opB leftIdx rightIdx
          hB_wire Heavy hHeavy_iff idx c₀ α hα_supp
      have hγB_deg3 : IsDegLe 3 (fun z : Vstar =>
          ∑ p : Fin B₄.card, (γB p * opB (leftIdx p) z.1) * opB (rightIdx p) z.1) := by
        have hfn : (fun z : Vstar => ∑ p : Fin B₄.card, (γB p * opB (leftIdx p) z.1) * opB (rightIdx p) z.1) =
            (fun z : Vstar => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j z.1) +
            (fun z : Vstar => c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j z.1) +
            (fun z : Vstar => ∑ g : Heavy, αH g * δ g.1 z.1) := by
          funext z; simp only [Pi.add_apply]
          have hmul : ∀ p : Fin B₄.card, (γB p * opB (leftIdx p) z.1) * opB (rightIdx p) z.1 =
              γB p * (opB (leftIdx p) z.1 * opB (rightIdx p) z.1) := fun _ => by ring
          simp_rw [hmul]; rw [hsplit_sum ⟨z.1, hVstar_le z.2⟩]
          have hrearr : ∀ a b c : ZMod 2, c = (a + b + c) + a + b := fun a b c => by
            calc c = c + (a + a) + (b + b) := by simp only [zmod2_add_self, add_zero]
              _ = (a + b + c) + a + b := by ring
          exact hrearr _ _ _
        rw [hfn]
        refine isDegLe_add (isDegLe_add hdeg3 (isDegLe_add (isDegLe_const 3 c₀)
          (isDegLe_sum Finset.univ _ fun j _ => ?_)))
          (isDegLe_sum Finset.univ _ fun g _ =>
            isDegLe_smul (αH g) (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) (hδ_deg3_V₀ g.1)))
        dsimp only [αGood]; split_ifs with h3
        · exact isDegLe_smul (α j) h3
        · simpa using isDegLe_const 3 (0 : ZMod 2)
      obtain ⟨c_bad, eta_bad, heta_bad_supp, hbad_W₂⟩ :=
        basis_deg4_sum_collapse_on_W1 V₀ Vstar W₂ hVstar_le opB hopB_deg2 Bop hBopRaw
          J eJ hωJ_rk_comap lamB hlamB_eq_comap ctailB hopB_W₂ leftIdx rightIdx γB hγB_deg3
      let c_tot : ZMod 2 := c_bad + ∑ g : Heavy, αH g * cH g
      let eta_tot : Fin (2 * B₄.card) → ZMod 2 := fun a => eta_bad a + ∑ g : Heavy, αH g * etaH g a
      have heta_tot_lt : ∀ a ∈ J, eta_tot a ≠ 0 → N + (gateOfB a).1 < idx := by
        intro a ha heta_ne
        by_cases h1 : eta_bad a ≠ 0
        · obtain ⟨p, hp_ne, hlam_ne⟩ := heta_bad_supp a ha h1
          have hp_lt : N + (eB₄ p).1 < idx := by
            by_contra hge; apply hp_ne; dsimp only [γB]
            have hnotc : ¬ (N + (eB₄ p).1 < idx ∧ ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + (eB₄ p).1, by omega⟩ z.1)) :=
              fun hc => hge hc.1
            simp only [hnotc, ↓reduceIte, zero_add]
            refine Finset.sum_eq_zero fun g _ => ?_
            by_cases hαH : αH g = 0; · rw [hαH, zero_mul]
            · have hg_lt : N + g.1.1 < idx := by by_contra hge'; exact hαH (by dsimp only [αH]; simp [hge'])
              have hc0 : cBasis g.1 (eB₄ p) = 0 := by
                by_contra hcne; have : (eB₄ p).1 ≤ g.1.1 := (hcBasis_supp g.1 (eB₄ p) hcne).2; omega
              rw [hc0, mul_zero]
          rcases hlam_ne with hL | hR
          · have hle := hgateOfB_mono (hlamB_supp (leftIdx p) a hL).2; rw [hgl_eq p] at hle; omega
          · have hle := hgateOfB_mono (hlamB_supp (rightIdx p) a hR).2; rw [hgr_eq p] at hle; omega
        · push Not at h1
          have hex : ∃ g : Heavy, αH g * etaH g a ≠ 0 := by
            by_contra hall; push Not at hall; apply heta_ne; dsimp only [eta_tot]; rw [h1, zero_add]
            exact Finset.sum_eq_zero fun g _ => hall g
          obtain ⟨g, hg⟩ := hex
          have hαH_ne : αH g ≠ 0 := fun h0 => hg (by rw [h0, zero_mul])
          have hetaH_ne : etaH g a ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
          have hg_lt : N + g.1.1 < idx := by by_contra hge; exact hαH_ne (by dsimp only [αH]; simp [hge])
          have ha_lt := hetaH_lt g a ha hetaH_ne; omega
      have helim_J : ∀ a : J, ∃ (ca : ZMod 2) (βa : Fin (N + m) → ZMod 2),
          (∀ j : Fin (N + m), βa j ≠ 0 → j.1 < idx ∧ IsDegLe 3 (fun z : Vstar => P.wireZ2 j z.1)) ∧
          ∀ x : W₂, eta_tot a.1 * opB a.1 x.1 = ca + ∑ j : Fin (N + m), βa j * P.wireZ2 j x.1 := by
        intro a
        by_cases heta0 : eta_tot a.1 = 0
        · exact ⟨0, 0, fun _ h => absurd rfl h, fun _ => by simp [heta0]⟩
        · have hlt := heta_tot_lt a.1 a.2 heta0
          let g := gateOfB a.1
          let La : MCAffine (N + g.1) := if a.1.1 % 2 = 0 then L₁ g.1 g.isLt else L₂ g.1 g.isLt
          let αa : Fin (N + m) → ZMod 2 := fun j => if h : j.1 < N + g.1 then boolToZ2 (La.mask ⟨j.1, h⟩) else 0
          have hop_eq : ∀ x : Fin N → ZMod 2,
              opB a.1 x = boolToZ2 La.const + ∑ j : Fin (N + m), αa j * P.wireZ2 j x := fun x => by
            have hsum_eq : ∑ j : Fin (N + m), αa j * P.wireZ2 j x =
                ∑ j : Fin (N + g.1), boolToZ2 (La.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x := by
              calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g.1), αa j * P.wireZ2 j x := by
                    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αa, hj]
                _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
                    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                    (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
                    (fun j hj => by have := (Finset.mem_filter.mp hj).2; simp [αa, this])
            rw [hsum_eq, hopB_def a.1 x]; dsimp only [La, g]; split_ifs <;> rfl
          have hdeg3_a : IsDegLe 3 (fun z : Vstar => boolToZ2 La.const + ∑ j : Fin (N + m), αa j * P.wireZ2 j z.1) := by
            have hfun : (fun z : Vstar => boolToZ2 La.const + ∑ j : Fin (N + m), αa j * P.wireZ2 j z.1) =
                fun z : Vstar => opB a.1 (⟨z.1, hVstar_le z.2⟩ : V₀).1 := funext fun z => (hop_eq z.1).symm
            rw [hfun]; exact isDegLe_mono (by omega) (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) (hopB_deg2 a.1))
          obtain ⟨ca', βa', hβa'_supp, hβa'_eq⟩ := ih (N + g.1) hlt (by omega) (boolToZ2 La.const) αa
            (fun j hj => by by_contra hge; exact hj (by dsimp only [αa]; simp [hge])) hdeg3_a
          refine ⟨eta_tot a.1 * ca', fun j => eta_tot a.1 * βa' j, fun j hj => ?_, fun x => ?_⟩
          · have ⟨h1, h2⟩ := hβa'_supp j (fun h0 => hj (by dsimp only; rw [h0, mul_zero])); exact ⟨by omega, h2⟩
          · rw [hop_eq x.1, hβa'_eq x, mul_add, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
      choose ca βa hβa_supp hβa_eq using helim_J
      refine ⟨c₀ + c_tot + ∑ a : J, ca a, fun j => αGood j + ∑ a : J, βa a j, ?_, fun x => ?_⟩
      · intro j hj
        by_cases h1 : αGood j ≠ 0
        · dsimp only [αGood] at h1; split_ifs at h1 with h3; · exact ⟨hα_supp j h1, h3⟩
          · exact absurd rfl h1
        · push Not at h1
          have hex : ∃ a : J, βa a j ≠ 0 := by
            by_contra hall; push Not at hall; apply hj; dsimp only; rw [h1, zero_add]
            exact Finset.sum_eq_zero fun a _ => hall a
          obtain ⟨a, ha⟩ := hex; exact hβa_supp a j ha
      · rw [hsplit_sum ⟨x.1, hW₂_le_V₀ x.2⟩, hbad_W₂ x]
        have hH_sum : ∑ g : Heavy, αH g * δ g.1 x.1 =
            (∑ g : Heavy, αH g * cH g) + ∑ a ∈ J, (∑ g : Heavy, αH g * etaH g a) * opB a x.1 := by
          simp_rw [hδ_W₂ _ x, mul_add, Finset.sum_add_distrib]; congr 1
          simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
        rw [hH_sum]
        have hcomb_J : (∑ a ∈ J, (∑ g : Heavy, αH g * etaH g a) * opB a x.1) +
              (∑ a ∈ J, eta_bad a * opB a x.1) =
            (∑ a : J, ca a) + ∑ j : Fin (N + m), (∑ a : J, βa a j) * P.wireZ2 j x.1 := by
          rw [← Finset.sum_add_distrib]
          have h1 : (∑ a ∈ J, ((∑ g : Heavy, αH g * etaH g a) * opB a x.1 + eta_bad a * opB a x.1)) =
              ∑ a ∈ J, eta_tot a * opB a x.1 := Finset.sum_congr rfl fun a _ => by dsimp only [eta_tot]; ring
          rw [h1, ← Finset.sum_coe_sort J]; simp_rw [hβa_eq _ x, Finset.sum_add_distrib]; congr 1
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        have hrew_add : (c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j x.1) +
              ((∑ g : Heavy, αH g * cH g) + ∑ a ∈ J, (∑ g : Heavy, αH g * etaH g a) * opB a x.1) +
              (c_bad + ∑ a ∈ J, eta_bad a * opB a x.1) =
            (c₀ + c_tot) + (∑ j : Fin (N + m), αGood j * P.wireZ2 j x.1) +
              ((∑ a ∈ J, (∑ g : Heavy, αH g * etaH g a) * opB a x.1) +
                (∑ a ∈ J, eta_bad a * opB a x.1)) := by dsimp only [c_tot]; ring
        rw [hrew_add, hcomb_J]; simp_rw [add_mul, Finset.sum_add_distrib]; ring

/-- Modular Step 5 helper: Lemma L1 (`exterior_threeForm_contraction_rigidity`) plus the
invertible `2 × 2` minor forces EVERY heavy gate's linear tails `ℓL g, ℓR g` to vanish on `K_tot`. -/
private lemma heavy_tails_vanish_on_Ktot {N k Hcard : ℕ}
    (V₀ Vstar : Submodule (ZMod 2) (Fin N → ZMod 2))
    (Vsub : Submodule (ZMod 2) V₀)
    (hVsub_mem : ∀ z : Vsub, z.1.1 ∈ Vstar)
    (opB : Fin (2 * k) → (Fin N → ZMod 2) → ZMod 2)
    (hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1))
    (Bop : Fin (2 * k) → Alt2FormOn V₀)
    (hBopRaw : ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y)
    (J : Finset (Fin (2 * k))) (eJ : Fin J.card ≃ J)
    (hωJ_rk46 : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      4 * J.card + 6 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin)))
    (lamB : Fin (2 * k) → Fin (2 * k) → ZMod 2)
    (LtailB : Fin (2 * k) → (Vsub →ₗ[ZMod 2] ZMod 2))
    (leftIdx rightIdx : Fin k → Fin (2 * k))
    (cP : Fin Hcard → Fin k → ZMod 2)
    (δFn : Fin Hcard → (Fin N → ZMod 2) → ZMod 2)
    (lamL lamR : Fin Hcard → Fin (2 * k) → ZMod 2)
    (ℓL ℓR : Fin Hcard → (Vsub →ₗ[ZMod 2] ZMod 2))
    (hminor : ∀ g : Fin Hcard, ∃ a₁ ∈ J, ∃ a₂ ∈ J, lamL g a₁ * lamR g a₂ + lamL g a₂ * lamR g a₁ = 1)
    (I₂_idx : Finset (Fin Hcard))
    (hI₂_span : ∀ g : Fin Hcard, ∃ μ : Fin Hcard → ZMod 2,
      Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun w : Vstar => δFn g w.1) =
        ∑ h ∈ I₂_idx, μ h • Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun w : Vstar => δFn h w.1))
    (Fcub : Fin Hcard → Fin (2 * k) → (Vsub →ₗ[ZMod 2] ZMod 2))
    (hFcub_def : ∀ g a, Fcub g a =
      lamL g a • ℓR g + lamR g a • ℓL g +
      ∑ p : Fin k, (cP g p * lamB (leftIdx p) a) • LtailB (rightIdx p) +
      ∑ p : Fin k, (cP g p * lamB (rightIdx p) a) • LtailB (leftIdx p))
    (hδ_mod_deg2 : ∀ g : Fin Hcard, IsDegLe 2 (fun z : Vsub => δFn g z.1.1 + ∑ a ∈ J, Fcub g a z * opB a z.1.1))
    (g : Fin Hcard) (z : Vsub)
    (hKz_B : ∀ κ, LtailB κ z = 0)
    (hKz_I₂ : ∀ h ∈ I₂_idx, ℓL h z = 0 ∧ ℓR h z = 0) :
    ℓL g z = 0 ∧ ℓR g z = 0 := by
  obtain ⟨μ, hμ_eq⟩ := hI₂_span g
  have hcomb_deg2 : IsDegLe 2 (fun w : Vsub => δFn g w.1.1 + ∑ h ∈ I₂_idx, μ h * δFn h w.1.1) := by
    have hq0 : Submodule.Quotient.mk (p := degLeSubmodule Vstar 2)
        (fun w : Vstar => δFn g w.1 + ∑ h ∈ I₂_idx, μ h * δFn h w.1) = 0 := by
      have hfn : (fun w : Vstar => δFn g w.1 + ∑ h ∈ I₂_idx, μ h * δFn h w.1) =
          (fun w : Vstar => δFn g w.1) + ∑ h ∈ I₂_idx, μ h • (fun w : Vstar => δFn h w.1) := by
        funext w; simp [Finset.sum_apply, smul_eq_mul]
      rw [hfn, Submodule.Quotient.mk_add]
      change Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun w : Vstar => δFn g w.1) +
        (degLeSubmodule Vstar 2).mkQ (∑ h ∈ I₂_idx, μ h • (fun w : Vstar => δFn h w.1)) = 0
      rw [map_sum]
      have hsum : (∑ h ∈ I₂_idx, (degLeSubmodule Vstar 2).mkQ (μ h • (fun w : Vstar => δFn h w.1))) =
          ∑ h ∈ I₂_idx, μ h • Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun w : Vstar => δFn h w.1) :=
        Finset.sum_congr rfl fun h _ => by rw [map_smul]; rfl
      rw [hsum, ← hμ_eq]
      have h2 := add_smul (1 : ZMod 2) (1 : ZMod 2)
        (Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun w : Vstar => δFn g w.1))
      have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      rw [h11, zero_smul, one_smul] at h2; exact h2.symm
    exact isDegLe_comp_add (fun w : Vsub => (⟨w.1.1, hVsub_mem w⟩ : Vstar))
      (fun _ _ => rfl) ((Submodule.Quotient.mk_eq_zero _).mp hq0)
  let Fdiff : Fin J.card → (Vsub →ₗ[ZMod 2] ZMod 2) := fun idx =>
    Fcub g (eJ idx).1 + ∑ h ∈ I₂_idx, μ h • Fcub h (eJ idx).1
  have hFdiff_deg2 : IsDegLe 2 (fun w : Vsub => ∑ idx : Fin J.card, Fdiff idx w * opB (eJ idx).1 w.1.1) := by
    have hfn : (fun w : Vsub => ∑ idx : Fin J.card, Fdiff idx w * opB (eJ idx).1 w.1.1) =
        (fun w : Vsub => δFn g w.1.1 + ∑ h ∈ I₂_idx, μ h * δFn h w.1.1) +
        (fun w : Vsub => δFn g w.1.1 + ∑ a ∈ J, Fcub g a w * opB a w.1.1) +
        (fun w : Vsub => ∑ h ∈ I₂_idx, μ h * (δFn h w.1.1 + ∑ a ∈ J, Fcub h a w * opB a w.1.1)) := by
      funext w; simp only [Pi.add_apply]
      have hLHS : ∑ idx : Fin J.card, Fdiff idx w * opB (eJ idx).1 w.1.1 =
          (∑ a ∈ J, Fcub g a w * opB a w.1.1) + ∑ h ∈ I₂_idx, μ h * (∑ a ∈ J, Fcub h a w * opB a w.1.1) := by
        rw [← Equiv.sum_comp eJ.symm]
        calc ∑ a : J, Fdiff (eJ.symm a) w * opB (eJ (eJ.symm a)).1 w.1.1
            = ∑ a : J, (Fcub g a.1 w * opB a.1 w.1.1 + ∑ h ∈ I₂_idx, μ h * (Fcub h a.1 w * opB a.1 w.1.1)) :=
              Finset.sum_congr rfl fun a _ => by
                simp only [Equiv.apply_symm_apply, Fdiff, LinearMap.add_apply, LinearMap.sum_apply,
                  LinearMap.smul_apply, smul_eq_mul, add_mul, Finset.sum_mul, mul_assoc]
          _ = (∑ a ∈ J, Fcub g a w * opB a w.1.1) + ∑ h ∈ I₂_idx, μ h * (∑ a ∈ J, Fcub h a w * opB a w.1.1) := by
              rw [Finset.sum_add_distrib]
              congr 1
              · exact Finset.sum_coe_sort J (fun a => Fcub g a w * opB a w.1.1)
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun h _ => by
                  rw [Finset.mul_sum]; exact Finset.sum_coe_sort J (fun a => μ h * (Fcub h a w * opB a w.1.1))
      rw [hLHS]; simp_rw [mul_add, Finset.sum_add_distrib]
      have hrearr : ∀ x1 x2 y1 y2 : ZMod 2, y1 + y2 = (x1 + x2) + (x1 + y1) + (x2 + y2) := fun x1 x2 y1 y2 => by
        calc y1 + y2 = (x1 + x1) + (x2 + x2) + (y1 + y2) := by simp only [zmod2_add_self, zero_add]
          _ = (x1 + x2) + (x1 + y1) + (x2 + y2) := by ring
      exact hrearr _ _ _ _
    rw [hfn]
    exact isDegLe_add (isDegLe_add hcomb_deg2 (hδ_mod_deg2 g))
      (isDegLe_sum I₂_idx _ fun h _ => isDegLe_smul (μ h) (hδ_mod_deg2 h))
  let ωJ : Fin J.card → Alt2FormOn Vsub := fun idx => (Bop (eJ idx).1).restrict Vsub
  have h3zero := (sum_lin_mul_quad_isDegLe2_iff_wedge12 (ℓ := Fdiff)
    (q := fun idx (w : Vsub) => opB (eJ idx).1 w.1.1)
    (fun idx => isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) (hopB_deg2 (eJ idx).1))
    (fun idx => (ωJ idx).bilin) (fun idx x y => hBopRaw (eJ idx).1 x.1 y.1)).mp hFdiff_deg2
  have hFdiff0 := exterior_threeForm_contraction_rigidity ωJ
    (fun c hc => by
      have := hωJ_rk46 c hc
      change 2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin J.card, c i • ((Bop (eJ i).1).restrict Vsub).bilin))
      omega) Fdiff h3zero
  have hpair0 : ∀ a ∈ J, lamL g a * ℓR g z + lamR g a * ℓL g z = 0 := fun a ha => by
    have h0 := LinearMap.congr_fun (hFdiff0 (eJ.symm ⟨a, ha⟩)) z
    dsimp only [Fdiff] at h0
    simp only [Equiv.apply_symm_apply, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] at h0
    have hF_ev : ∀ g' : Fin Hcard, Fcub g' a z = lamL g' a * ℓR g' z + lamR g' a * ℓL g' z := fun g' => by
      rw [hFcub_def g' a]
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        hKz_B, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hF_ev g] at h0
    have hsum0 : ∑ h ∈ I₂_idx, μ h * Fcub h a z = 0 :=
      Finset.sum_eq_zero fun h hh => by rw [hF_ev h, (hKz_I₂ h hh).1, (hKz_I₂ h hh).2]; ring
    rwa [hsum0, add_zero] at h0
  obtain ⟨a₁, ha₁, a₂, ha₂, hdet⟩ := hminor g
  have heq1 := hpair0 a₁ ha₁; have heq2 := hpair0 a₂ ha₂
  constructor
  · calc ℓL g z = (lamL g a₁ * lamR g a₂ + lamL g a₂ * lamR g a₁) * ℓL g z := by rw [hdet, one_mul]
      _ = (lamL g a₁ * lamR g a₂ + lamL g a₂ * lamR g a₁) * ℓL g z +
          (lamL g a₁ * lamL g a₂ * ℓR g z + lamL g a₁ * lamL g a₂ * ℓR g z) := by rw [zmod2_add_self, add_zero]
      _ = lamL g a₂ * (lamL g a₁ * ℓR g z + lamR g a₁ * ℓL g z) +
          lamL g a₁ * (lamL g a₂ * ℓR g z + lamR g a₂ * ℓL g z) := by ring
      _ = 0 := by rw [heq1, heq2]; ring
  · calc ℓR g z = (lamL g a₁ * lamR g a₂ + lamL g a₂ * lamR g a₁) * ℓR g z := by rw [hdet, one_mul]
      _ = (lamL g a₁ * lamR g a₂ + lamL g a₂ * lamR g a₁) * ℓR g z +
          (lamR g a₁ * lamR g a₂ * ℓL g z + lamR g a₁ * lamR g a₂ * ℓL g z) := by rw [zmod2_add_self, add_zero]
      _ = lamR g a₂ * (lamL g a₁ * ℓR g z + lamR g a₁ * ℓL g z) +
          lamR g a₁ * (lamL g a₂ * ℓR g z + lamR g a₂ * ℓL g z) := by ring
      _ = 0 := by rw [heq1, heq2]; ring

/-- Modular Steps 4–7 of `quotient_dim_deg4_collapse_to_deg3_subspace`, treating Steps 1–3
(`B₄, Vsub, Vstar, J, lamB, LtailB, ctailB`) as opaque parameters so kernel checking stays fast. -/
private lemma quotient_dim_collapse_from_peeled_basis {N m t₄ : ℕ} (P : MCProgram N m)
    (V₀ Vstar : Submodule (ZMod 2) (Fin N → ZMod 2)) (Vsub : Submodule (ZMod 2) V₀)
    (hVstar_le : Vstar ≤ V₀)
    (hVstar_dim : finrank (ZMod 2) Vstar = finrank (ZMod 2) Vsub)
    (hVsub_eq_comap : Vstar.comap V₀.subtype = Vsub)
    (hVstar_codim : finrank (ZMod 2) V₀ - finrank (ZMod 2) Vstar ≤ 4 * t₄ ^ 2 + 6 * t₄)
    (hVsub_mem : ∀ z : Vsub, z.1.1 ∈ Vstar)
    (L₁ L₂ : ∀ (g : ℕ), g < m → MCAffine (N + g))
    (hgate : ∀ (g : ℕ) (hg : g < m) (x : V₀),
      P.wireZ2 ⟨N + g, by omega⟩ x.1 =
        (boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))
    (hbranch : ∀ (g : ℕ) (hg : g < m),
      (IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g, by omega⟩ x.1) ∧
       IsDegLe 3 (fun x : V₀ => boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
       IsDegLe 3 (fun x : V₀ => boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∨
      (IsDegLe 2 (fun x : V₀ => boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
       IsDegLe 2 (fun x : V₀ => boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)))
    (B₄ : Finset (Fin m)) (hB₄_card : B₄.card ≤ t₄)
    (hB₄_not3 : ∀ b ∈ B₄, ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + b.1, by omega⟩ x.1))
    (eB₄ : Fin B₄.card ↪o Fin m)
    (heB₄_mem : ∀ p : Fin B₄.card, eB₄ p ∈ B₄)
    (heB₄_range : ∀ b ∈ B₄, ∃ p : Fin B₄.card, eB₄ p = b)
    (cBasis : Fin m → Fin m → ZMod 2)
    (hcBasis_supp : ∀ g b, cBasis g b ≠ 0 → b ∈ B₄ ∧ b ≤ g)
    (δ : Fin m → (Fin N → ZMod 2) → ZMod 2)
    (hδ_def : ∀ g x, δ g x = P.wireZ2 ⟨N + g.1, by omega⟩ x + ∑ b ∈ B₄, cBasis g b * P.wireZ2 ⟨N + b.1, by omega⟩ x)
    (hδ_deg3_V₀ : ∀ g : Fin m, IsDegLe 3 (fun x : V₀ => δ g x.1))
    (gateOfB : Fin (2 * B₄.card) → Fin m)
    (hgateOfB_mono : ∀ {κ₁ κ₂ : Fin (2 * B₄.card)}, κ₁ ≤ κ₂ → (gateOfB κ₁).1 ≤ (gateOfB κ₂).1)
    (opB : Fin (2 * B₄.card) → (Fin N → ZMod 2) → ZMod 2)
    (hopB_def : ∀ κ x, opB κ x =
      if κ.1 % 2 = 0 then
        boolToZ2 (L₁ (gateOfB κ).1 (gateOfB κ).isLt).const +
          ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₁ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
      else
        boolToZ2 (L₂ (gateOfB κ).1 (gateOfB κ).isLt).const +
          ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₂ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)
    (hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1))
    (Bop : Fin (2 * B₄.card) → Alt2FormOn V₀)
    (hBopRaw : ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y)
    (J : Finset (Fin (2 * B₄.card))) (eJ : Fin J.card ≃ J)
    (hωJ_rk46 : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      4 * J.card + 6 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin)))
    (lamB : Fin (2 * B₄.card) → Fin (2 * B₄.card) → ZMod 2)
    (hlamB_supp : ∀ κ a, lamB κ a ≠ 0 → a ∈ J ∧ a ≤ κ)
    (hlamB_eq : ∀ κ, ((Bop κ).restrict Vsub).bilin = ∑ a ∈ J, lamB κ a • ((Bop a).restrict Vsub).bilin)
    (LtailB : Fin (2 * B₄.card) → (Vsub →ₗ[ZMod 2] ZMod 2))
    (ctailB : Fin (2 * B₄.card) → ZMod 2)
    (htailB : ∀ κ (z : Vsub), opB κ z.1.1 = LtailB κ z + ctailB κ + ∑ a ∈ J, lamB κ a * opB a z.1.1)
    (leftIdx rightIdx : Fin B₄.card → Fin (2 * B₄.card))
    (hgl_eq : ∀ p, gateOfB (leftIdx p) = eB₄ p)
    (hgr_eq : ∀ p, gateOfB (rightIdx p) = eB₄ p)
    (hopB_left : ∀ p x, opB (leftIdx p) x =
      boolToZ2 (L₁ (eB₄ p).1 (eB₄ p).isLt).const +
        ∑ j : Fin (N + (eB₄ p).1), boolToZ2 ((L₁ (eB₄ p).1 (eB₄ p).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)
    (hopB_right : ∀ p x, opB (rightIdx p) x =
      boolToZ2 (L₂ (eB₄ p).1 (eB₄ p).isLt).const +
        ∑ j : Fin (N + (eB₄ p).1), boolToZ2 ((L₂ (eB₄ p).1 (eB₄ p).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) :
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
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  let uOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let vOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let eVS : Vsub ≃ₗ[ZMod 2] Vstar :=
    { toFun := fun z => ⟨z.1.1, hVsub_mem z⟩
      invFun := fun z => ⟨⟨z.1, hVstar_le z.2⟩, by rw [← hVsub_eq_comap]; exact z.2⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let Heavy : Finset (Fin m) := Finset.univ.filter fun g : Fin m =>
    ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) ∧ g ∉ B₄
  have hHeavy_factor : ∀ g : Heavy,
      ∃ (lamL lamR : Fin (2 * B₄.card) → ZMod 2)
        (ℓL ℓR : Vsub →ₗ[ZMod 2] ZMod 2) (cL cR : ZMod 2),
        (∀ a, lamL a ≠ 0 → a ∈ J ∧ (gateOfB a).1 < g.1.1) ∧
        (∀ a, lamR a ≠ 0 → a ∈ J ∧ (gateOfB a).1 < g.1.1) ∧
        (∃ a₁ ∈ J, ∃ a₂ ∈ J, lamL a₁ * lamR a₂ + lamL a₂ * lamR a₁ = 1) ∧
        (∀ z : Vsub, uOp g.1.1 g.1.isLt z.1.1 = ℓL z + cL + ∑ a ∈ J, lamL a * opB a z.1.1) ∧
        (∀ z : Vsub, vOp g.1.1 g.1.isLt z.1.1 = ℓR z + cR + ∑ a ∈ J, lamR a * opB a z.1.1) ∧
        (∀ a ∈ J, ∀ b ∈ J,
          lamL a * lamR b + ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * lamB (rightIdx p) b =
          lamL b * lamR a + ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) b * lamB (rightIdx p) a) := by
    intro g
    have hg_not3_Vstar := (Finset.mem_filter.mp g.2).2.1
    have hg_notB₄ := (Finset.mem_filter.mp g.2).2.2
    have hg_not3_V₀ : ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g.1.1, by omega⟩ x.1) := fun h3 =>
      hg_not3_Vstar (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) h3)
    have hg_deg2 : IsDegLe 2 (fun x : V₀ => uOp g.1.1 g.1.isLt x.1) ∧
        IsDegLe 2 (fun x : V₀ => vOp g.1.1 g.1.isLt x.1) := by
      rcases hbranch g.1.1 g.1.isLt with ⟨h3, _, _⟩ | h2
      · exact absurd h3 hg_not3_V₀
      · exact h2
    refine heavy_gate_factor_on_Vsub V₀ Vsub g.1.1 (fun κ => (gateOfB κ).1) hgateOfB_mono
      opB hopB_deg2 Bop hBopRaw J eJ hωJ_rk46 lamB hlamB_supp hlamB_eq leftIdx rightIdx
      (fun p => by rw [hgl_eq p, hgr_eq p]) (fun p => cBasis g.1 (eB₄ p))
      (fun p hcp => by
        rw [hgl_eq p]
        have hle := (hcBasis_supp g.1 (eB₄ p) hcp).2
        have hlt : eB₄ p < g.1 := lt_of_le_of_ne hle fun heq => hg_notB₄ (heq ▸ heB₄_mem p)
        exact hlt)
      (uOp g.1.1 g.1.isLt) (vOp g.1.1 g.1.isLt) hg_deg2.1 hg_deg2.2
      (fun h3 => hg_not3_Vstar (by
        have hfn : (fun z : Vstar => P.wireZ2 ⟨N + g.1.1, by omega⟩ z.1) =
            fun z : Vstar => (fun w : Vsub => uOp g.1.1 g.1.isLt w.1.1 * vOp g.1.1 g.1.isLt w.1.1) (eVS.symm z) :=
          funext fun z => hgate g.1.1 g.1.isLt ⟨z.1, hVstar_le z.2⟩
        rw [hfn]; exact isDegLe_comp_add eVS.symm (fun x y => eVS.symm.map_add x y) h3))
      (by
        have hfn : (fun z : Vsub => uOp g.1.1 g.1.isLt z.1.1 * vOp g.1.1 g.1.isLt z.1.1 +
              ∑ p : Fin B₄.card, (cBasis g.1 (eB₄ p) * opB (leftIdx p) z.1.1) * opB (rightIdx p) z.1.1) =
            fun z : Vsub => δ g.1 z.1.1 := by
          funext z; rw [hδ_def g.1 z.1.1, hgate g.1.1 g.1.isLt z.1]; congr 1
          refine Finset.sum_bij (fun p _ => eB₄ p) (fun p _ => heB₄_mem p) (fun _ _ _ _ h => eB₄.injective h)
            (fun b hb => by obtain ⟨p, hp⟩ := heB₄_range b hb; exact ⟨p, Finset.mem_univ p, hp⟩)
            (fun p _ => by rw [mul_assoc, hopB_left p z.1.1, hopB_right p z.1.1, ← hgate (eB₄ p).1 (eB₄ p).isLt z.1])
        rw [hfn]; exact isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) (hδ_deg3_V₀ g.1))
  choose lamL lamR ℓL ℓR cL cR hlamL_supp hlamR_supp hminor hℓL hℓR hMtot_symm using hHeavy_factor
  let eH : Fin Heavy.card ≃ Heavy := (finCongr (Fintype.card_coe Heavy).symm).trans (Fintype.equivFin Heavy).symm
  let qδ : Fin Heavy.card → ((Vstar → ZMod 2) ⧸ degLeSubmodule Vstar 2) := fun idx =>
    Submodule.Quotient.mk (p := degLeSubmodule Vstar 2) (fun z : Vstar => δ (eH idx).1 z.1)
  obtain ⟨I₂_idx, hI₂_li, hI₂_span, hI₂_card_eq⟩ := chronological_basis_subset (K := ZMod 2) qδ
  let d_diff : ℕ := I₂_idx.card
  let K_B : Submodule (ZMod 2) Vsub := ⨅ κ : Fin (2 * B₄.card), LinearMap.ker (LtailB κ)
  let K_I₂ : Submodule (ZMod 2) Vsub :=
    (⨅ h : I₂_idx, LinearMap.ker (ℓL (eH h.1))) ⊓ (⨅ h : I₂_idx, LinearMap.ker (ℓR (eH h.1)))
  let K_tot : Submodule (ZMod 2) Vsub := K_B ⊓ K_I₂
  have hmem_K_tot : ∀ z : Vsub, z ∈ K_tot ↔
      (∀ κ, LtailB κ z = 0) ∧ (∀ h : I₂_idx, ℓL (eH h.1) z = 0) ∧ (∀ h : I₂_idx, ℓR (eH h.1) z = 0) := by
    intro z
    simp only [K_tot, K_B, K_I₂, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  let W₂ : Submodule (ZMod 2) (Fin N → ZMod 2) := (K_tot.map Vsub.subtype).map V₀.subtype
  have hW₂_le_Vstar : W₂ ≤ Vstar := by
    rintro _ ⟨x, ⟨z, _, rfl⟩, rfl⟩; exact hVsub_mem z
  have hW₂_le_V₀ : W₂ ≤ V₀ := le_trans hW₂_le_Vstar hVstar_le
  have hW₂_dim : finrank (ZMod 2) W₂ = finrank (ZMod 2) K_tot := by
    dsimp only [W₂]; rw [Submodule.finrank_map_subtype_eq V₀, Submodule.finrank_map_subtype_eq Vsub]
  have hW₂_codim : finrank (ZMod 2) V₀ - finrank (ZMod 2) W₂ ≤ 4 * t₄ ^ 2 + 8 * t₄ + 2 * d_diff := by
    let eI₂ : Fin d_diff ≃ I₂_idx := (finCongr (Fintype.card_coe I₂_idx).symm).trans (Fintype.equivFin I₂_idx).symm
    let allL : Fin (2 * B₄.card + d_diff + d_diff) → (Vsub →ₗ[ZMod 2] ZMod 2) := fun i =>
      if h1 : i.1 < 2 * B₄.card then LtailB ⟨i.1, h1⟩
      else if h2 : i.1 < 2 * B₄.card + d_diff then ℓL (eH (eI₂ ⟨i.1 - 2 * B₄.card, by omega⟩).1)
      else ℓR (eH (eI₂ ⟨i.1 - (2 * B₄.card + d_diff), by omega⟩).1)
    let eVstar := (Module.finBasis (ZMod 2) Vstar).equivFun
    let eVsub : Vsub ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) Vstar) → ZMod 2) := eVS.trans eVstar
    let Φ : (Fin (finrank (ZMod 2) Vstar) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * B₄.card + d_diff + d_diff) → ZMod 2) :=
      { toFun := fun v i => allL i (eVsub.symm v)
        map_add' := fun x y => funext fun i => by rw [map_add, map_add]; rfl
        map_smul' := fun c x => funext fun i => by rw [map_smul, map_smul]; rfl }
    have hker_le : (LinearMap.ker Φ).map eVsub.symm.toLinearMap ≤ K_tot := by
      rintro _ ⟨v, hv, rfl⟩; have hall : ∀ i, allL i (eVsub.symm v) = 0 := fun i => congrFun hv i
      refine (hmem_K_tot (eVsub.symm v)).mpr ⟨fun κ => by have h1 := hall ⟨κ.1, by omega⟩; dsimp only [allL] at h1; simp only [κ.isLt, ↓reduceDIte] at h1; exact h1,
        fun h => by have h1 := hall ⟨2 * B₄.card + (eI₂.symm h).1, by have := (eI₂.symm h).isLt; omega⟩; dsimp only [allL] at h1
                    have hna : ¬ 2 * B₄.card + (eI₂.symm h).1 < 2 * B₄.card := by omega
                    have hnb : 2 * B₄.card + (eI₂.symm h).1 < 2 * B₄.card + d_diff := by have := (eI₂.symm h).isLt; omega
                    simp only [hna, hnb, ↓reduceDIte] at h1
                    rwa [show (⟨2 * B₄.card + (eI₂.symm h).1 - 2 * B₄.card, by omega⟩ : Fin d_diff) = eI₂.symm h from Fin.ext (by dsimp only; omega), Equiv.apply_symm_apply] at h1,
        fun h => by have h1 := hall ⟨2 * B₄.card + d_diff + (eI₂.symm h).1, by have := (eI₂.symm h).isLt; omega⟩; dsimp only [allL] at h1
                    have hna : ¬ 2 * B₄.card + d_diff + (eI₂.symm h).1 < 2 * B₄.card := by omega
                    have hnb : ¬ 2 * B₄.card + d_diff + (eI₂.symm h).1 < 2 * B₄.card + d_diff := by omega
                    simp only [hna, hnb, ↓reduceDIte] at h1
                    rwa [show (⟨2 * B₄.card + d_diff + (eI₂.symm h).1 - (2 * B₄.card + d_diff), by omega⟩ : Fin d_diff) = eI₂.symm h from Fin.ext (by dsimp only; omega), Equiv.apply_symm_apply] at h1⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ; rw [Module.finrank_fin_fun] at hrn
    have hrg : finrank (ZMod 2) (LinearMap.range Φ) ≤ 2 * B₄.card + d_diff + d_diff := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range Φ)
    have hmono := Submodule.finrank_mono hker_le; rw [eVsub.symm.finrank_map_eq] at hmono
    have h1 := Submodule.finrank_mono hVstar_le; have h2 : finrank (ZMod 2) K_tot ≤ finrank (ZMod 2) Vstar := by rw [hVstar_dim]; exact Submodule.finrank_le K_tot
    rw [hW₂_dim]; omega
  let Fcub : Heavy → Fin (2 * B₄.card) → (Vsub →ₗ[ZMod 2] ZMod 2) := fun g a =>
    lamL g a • ℓR g + lamR g a • ℓL g +
    ∑ p : Fin B₄.card, (cBasis g.1 (eB₄ p) * lamB (leftIdx p) a) • LtailB (rightIdx p) +
    ∑ p : Fin B₄.card, (cBasis g.1 (eB₄ p) * lamB (rightIdx p) a) • LtailB (leftIdx p)
  have hδ_Vsub_id : ∀ (g : Heavy) (z : Vsub),
      δ g.1 z.1.1 =
        (ℓL g z + cL g) * (ℓR g z + cR g) +
        (∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * ((LtailB (leftIdx p) z + ctailB (leftIdx p)) *
          (LtailB (rightIdx p) z + ctailB (rightIdx p)))) +
        (∑ a ∈ J, Fcub g a z * opB a z.1.1) +
        (∑ a ∈ J,
          ((lamL g a * lamR g a + ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * lamB (rightIdx p) a) +
            lamL g a * cR g + cL g * lamR g a +
            (∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * ctailB (rightIdx p)) +
            (∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * ctailB (leftIdx p) * lamB (rightIdx p) a)) * opB a z.1.1) := by
    intro g z
    have hδ_exp : δ g.1 z.1.1 = uOp g.1.1 g.1.isLt z.1.1 * vOp g.1.1 g.1.isLt z.1.1 +
        ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * (opB (leftIdx p) z.1.1 * opB (rightIdx p) z.1.1) := by
      rw [hδ_def g.1 z.1.1, hgate g.1.1 g.1.isLt z.1]; congr 1
      symm
      refine Finset.sum_bij (fun p _ => eB₄ p) (fun p _ => heB₄_mem p) (fun _ _ _ _ h => eB₄.injective h)
        (fun b hb => by obtain ⟨p, hp⟩ := heB₄_range b hb; exact ⟨p, Finset.mem_univ p, hp⟩)
        (fun p _ => by rw [hopB_left p z.1.1, hopB_right p z.1.1, ← hgate (eB₄ p).1 (eB₄ p).isLt z.1])
    rw [hδ_exp]
    have hid := heavy_delta_algebraic_identity J (fun κ (w : Vsub) => opB κ w.1.1) lamB
      (fun κ w => LtailB κ w) ctailB htailB leftIdx rightIdx
      (fun w => uOp g.1.1 g.1.isLt w.1.1) (fun w => vOp g.1.1 g.1.isLt w.1.1)
      (fun p => cBasis g.1 (eB₄ p)) (lamL g) (lamR g) (fun w => ℓL g w) (fun w => ℓR g w)
      (cL g) (cR g) (hℓL g) (hℓR g) (hMtot_symm g) z
    rw [hid]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [Fcub]; simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hδ_mod_deg2 : ∀ g : Heavy, IsDegLe 2 (fun z : Vsub => δ g.1 z.1.1 + ∑ a ∈ J, Fcub g a z * opB a z.1.1) := fun g => by
    have hfn : (fun z : Vsub => δ g.1 z.1.1 + ∑ a ∈ J, Fcub g a z * opB a z.1.1) =
        fun z : Vsub => (ℓL g z + cL g) * (ℓR g z + cR g) +
          (∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * ((LtailB (leftIdx p) z + ctailB (leftIdx p)) *
            (LtailB (rightIdx p) z + ctailB (rightIdx p)))) +
          (∑ a ∈ J,
            ((lamL g a * lamR g a + ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * lamB (rightIdx p) a) +
              lamL g a * cR g + cL g * lamR g a +
              (∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * ctailB (rightIdx p)) +
              (∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * ctailB (leftIdx p) * lamB (rightIdx p) a)) * opB a z.1.1) := by
      funext z; rw [hδ_Vsub_id g z]
      have hrearr : ∀ t1 t2 f q : ZMod 2, (t1 + t2 + f + q) + f = t1 + t2 + q := fun t1 t2 f q => by
        calc (t1 + t2 + f + q) + f = (t1 + t2 + q) + (f + f) := by ring
          _ = t1 + t2 + q := by rw [zmod2_add_self, add_zero]
      exact hrearr _ _ _ _
    rw [hfn]
    refine isDegLe_add (isDegLe_add ?_ ?_) ?_
    · exact isDegLe_aff_mul_aff (ℓL g) (ℓR g) (cL g) (cR g)
    · exact isDegLe_sum Finset.univ _ fun p _ => isDegLe_smul _
        (isDegLe_aff_mul_aff (LtailB (leftIdx p)) (LtailB (rightIdx p)) (ctailB (leftIdx p)) (ctailB (rightIdx p)))
    · exact isDegLe_sum J _ fun a _ => isDegLe_smul _ (isDegLe_comp_add (fun z : Vsub => z.1) (fun _ _ => rfl) (hopB_deg2 a))
  have hℓ_zero_Ktot : ∀ (g : Heavy) (z : Vsub), z ∈ K_tot → ℓL g z = 0 ∧ ℓR g z = 0 := fun g z hz => by
    have hres := heavy_tails_vanish_on_Ktot V₀ Vstar Vsub hVsub_mem
      opB hopB_deg2 Bop hBopRaw J eJ hωJ_rk46 lamB LtailB leftIdx rightIdx
      (fun idx p => cBasis (eH idx).1 (eB₄ p)) (fun idx => δ (eH idx).1)
      (fun idx => lamL (eH idx)) (fun idx => lamR (eH idx))
      (fun idx => ℓL (eH idx)) (fun idx => ℓR (eH idx))
      (fun idx => hminor (eH idx)) I₂_idx
      (fun idx => by obtain ⟨μ, _, hμ⟩ := hI₂_span idx; exact ⟨μ, hμ⟩)
      (fun idx => Fcub (eH idx)) (fun _ _ => rfl) (fun idx => hδ_mod_deg2 (eH idx))
      (eH.symm g) z
      (fun κ => ((hmem_K_tot z).mp hz).1 κ)
      (fun h hh => ⟨((hmem_K_tot z).mp hz).2.1 ⟨h, hh⟩, ((hmem_K_tot z).mp hz).2.2 ⟨h, hh⟩⟩)
    simpa only [Equiv.apply_symm_apply] using hres
  let cH : Heavy → ZMod 2 := fun g =>
    cL g * cR g + ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * (ctailB (leftIdx p) * ctailB (rightIdx p))
  let etaH : Heavy → Fin (2 * B₄.card) → ZMod 2 := fun g a =>
    (lamL g a * lamR g a + ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * lamB (rightIdx p) a) +
      lamL g a * cR g + cL g * lamR g a +
      (∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * ctailB (rightIdx p)) +
      (∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * ctailB (leftIdx p) * lamB (rightIdx p) a)
  have hδ_W₂ : ∀ (g : Heavy) (x : W₂), δ g.1 x.1 = cH g + ∑ a ∈ J, etaH g a * opB a x.1 := by
    intro g x
    rcases x.2 with ⟨x₀, ⟨z, hz_K, hzx₀⟩, hx₀x⟩
    have hzx : z.1.1 = x.1 := by change V₀.subtype (Vsub.subtype z) = x.1; rw [hzx₀, hx₀x]
    have hKz_B : ∀ κ, LtailB κ z = 0 := fun κ => ((hmem_K_tot z).mp hz_K).1 κ
    have ⟨hℓLz, hℓRz⟩ := hℓ_zero_Ktot g z hz_K
    rw [← hzx, hδ_Vsub_id g z]
    have hF0 : ∑ a ∈ J, Fcub g a z * opB a z.1.1 = 0 :=
      Finset.sum_eq_zero fun a _ => by
        dsimp only [Fcub]
        simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          hKz_B, hℓLz, hℓRz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    simp only [hℓLz, hℓRz, hKz_B, zero_add, hF0, add_zero]; rfl
  have hetaH_lt : ∀ (g : Heavy) (a : Fin (2 * B₄.card)), a ∈ J → etaH g a ≠ 0 → (gateOfB a).1 < g.1.1 := by
    intro g a _ heta_ne; by_contra hge
    have hL0 : lamL g a = 0 := by by_contra hne; exact hge (hlamL_supp g a hne).2
    have hR0 : lamR g a = 0 := by by_contra hne; exact hge (hlamR_supp g a hne).2
    have hB0 : ∀ p : Fin B₄.card, cBasis g.1 (eB₄ p) ≠ 0 → lamB (leftIdx p) a = 0 ∧ lamB (rightIdx p) a = 0 := fun p hcp => by
      have hp_lt : eB₄ p < g.1 := lt_of_le_of_ne (hcBasis_supp g.1 (eB₄ p) hcp).2 fun heq =>
        (Finset.mem_filter.mp g.2).2.2 (heq ▸ heB₄_mem p)
      constructor
      · by_contra hne; have hle := hgateOfB_mono (hlamB_supp (leftIdx p) a hne).2
        rw [hgl_eq p] at hle; exact hge (lt_of_le_of_lt hle hp_lt)
      · by_contra hne; have hle := hgateOfB_mono (hlamB_supp (rightIdx p) a hne).2
        rw [hgr_eq p] at hle; exact hge (lt_of_le_of_lt hle hp_lt)
    apply heta_ne; dsimp only [etaH]
    have hs1 : ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * lamB (rightIdx p) a = 0 :=
      Finset.sum_eq_zero fun p _ => by by_cases h : cBasis g.1 (eB₄ p) = 0; · simp [h]
                                       · rw [(hB0 p h).1, mul_zero, zero_mul]
    have hs2 : ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * lamB (leftIdx p) a * ctailB (rightIdx p) = 0 :=
      Finset.sum_eq_zero fun p _ => by by_cases h : cBasis g.1 (eB₄ p) = 0; · simp [h]
                                       · rw [(hB0 p h).1, mul_zero, zero_mul]
    have hs3 : ∑ p : Fin B₄.card, cBasis g.1 (eB₄ p) * ctailB (leftIdx p) * lamB (rightIdx p) a = 0 :=
      Finset.sum_eq_zero fun p _ => by by_cases h : cBasis g.1 (eB₄ p) = 0; · simp [h]
                                       · rw [(hB0 p h).2, mul_zero]
    rw [hL0, hR0, hs1, hs2, hs3]; ring
  have hopB_W₂ : ∀ κ (x : W₂), opB κ x.1 = ctailB κ + ∑ a ∈ J, lamB κ a * opB a x.1 := fun κ x => by
    rcases x.2 with ⟨x₀, ⟨z, hz_K, hzx₀⟩, hx₀x⟩
    have hzx : z.1.1 = x.1 := by change V₀.subtype (Vsub.subtype z) = x.1; rw [hzx₀, hx₀x]
    have hKz_B : LtailB κ z = 0 := ((hmem_K_tot z).mp hz_K).1 κ
    rw [← hzx, htailB κ z, hKz_B, zero_add]
  have hωJ_rk_comap : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict (Vstar.comap V₀.subtype)).bilin)) := by
    intro c hc; rw [hVsub_eq_comap]; have := hωJ_rk46 c hc; omega
  have hlamB_eq_comap : ∀ κ, ((Bop κ).restrict (Vstar.comap V₀.subtype)).bilin =
      ∑ a ∈ J, lamB κ a • ((Bop a).restrict (Vstar.comap V₀.subtype)).bilin := by
    rw [hVsub_eq_comap]; exact hlamB_eq
  have hchron_elim := chronological_elim_heavy_and_basis P V₀ Vstar W₂ hVstar_le hW₂_le_V₀ L₁ L₂
    B₄ eB₄ heB₄_mem heB₄_range cBasis hcBasis_supp δ hδ_def hδ_deg3_V₀
    gateOfB hgateOfB_mono opB hopB_def hopB_deg2 Bop hBopRaw J eJ hωJ_rk_comap
    lamB hlamB_supp hlamB_eq_comap ctailB hopB_W₂ leftIdx rightIdx hgl_eq hgr_eq
    (fun p x => by rw [hopB_left p x.1, hopB_right p x.1, ← hgate (eB₄ p).1 (eB₄ p).isLt x])
    Heavy (fun g => by simp only [Heavy, Finset.mem_filter, Finset.mem_univ, true_and]) cH etaH hδ_W₂ hetaH_lt
  have hdeg3_ops : ∀ (g : ℕ) (hg : g < m),
      IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g, by omega⟩ z.1) →
      IsDegLe 3 (fun z : Vstar => uOp g hg z.1) ∧ IsDegLe 3 (fun z : Vstar => vOp g hg z.1) := fun g hg _ => by
    rcases hbranch g hg with ⟨_, hu3, hv3⟩ | ⟨hu2, hv2⟩
    · exact ⟨isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hu3,
        isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hv3⟩
    · exact ⟨isDegLe_mono (by omega) (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hu2),
        isDegLe_mono (by omega) (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hv2)⟩
  obtain ⟨P', hP'_good, hP'_bad, hP'_deg3, hP'_elim⟩ :=
    build_deg3_program_from_elim_on P V₀ Vstar W₂ hVstar_le hW₂_le_Vstar L₁ L₂ hgate hdeg3_ops hchron_elim
  have hd_diff_and_dim : d_diff ≤ degQuotDimOn P 2 V₀ ∧ degQuotDimOn P' 2 W₂ ≤ degQuotDimOn P 2 V₀ - d_diff := by
    refine quotient_dim_rank_nullity_drop P P' V₀ Vstar W₂ hVstar_le hW₂_le_Vstar
      hP'_good hP'_bad I₂_idx (fun idx => δ (eH idx).1) ?_ ?_ hI₂_li
    · intro h
      let coeff : Fin (N + m) → ZMod 2 := fun j =>
        (if j.1 = N + (eH h.1).1.1 then 1 else 0) +
        (if hj : N ≤ j.1 ∧ j.1 - N < m then
          if (⟨j.1 - N, hj.2⟩ : Fin m) ∈ B₄ then cBasis (eH h.1).1 ⟨j.1 - N, hj.2⟩ else 0 else 0)
      have hfn : (fun z : Vstar => δ (eH h.1).1 z.1) =
          fun z : Vstar => (0 : ZMod 2) + ∑ j : Fin (N + m), coeff j * P.wireZ2 j z.1 := by
        funext z; rw [zero_add, hδ_def (eH h.1).1 z.1]
        have h1 : (∑ j : Fin (N + m), coeff j * P.wireZ2 j z.1) =
            (∑ j : Fin (N + m), (if j.1 = N + (eH h.1).1.1 then (1 : ZMod 2) else 0) * P.wireZ2 j z.1) +
            (∑ j : Fin (N + m), (if hj : N ≤ j.1 ∧ j.1 - N < m then
              if (⟨j.1 - N, hj.2⟩ : Fin m) ∈ B₄ then cBasis (eH h.1).1 ⟨j.1 - N, hj.2⟩ else 0 else 0) * P.wireZ2 j z.1) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by dsimp only [coeff]; ring
        rw [h1]
        have hL : (∑ j : Fin (N + m), (if j.1 = N + (eH h.1).1.1 then (1 : ZMod 2) else 0) * P.wireZ2 j z.1) =
            P.wireZ2 ⟨N + (eH h.1).1.1, by omega⟩ z.1 := by
          rw [Finset.sum_eq_single ⟨N + (eH h.1).1.1, by omega⟩]
          · simp
          · intro j _ hj; have : j.1 ≠ N + (eH h.1).1.1 := fun h => hj (Fin.ext h); simp [this]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        have hR : (∑ j : Fin (N + m), (if hj : N ≤ j.1 ∧ j.1 - N < m then
              if (⟨j.1 - N, hj.2⟩ : Fin m) ∈ B₄ then cBasis (eH h.1).1 ⟨j.1 - N, hj.2⟩ else 0 else 0) * P.wireZ2 j z.1) =
            ∑ b ∈ B₄, cBasis (eH h.1).1 b * P.wireZ2 ⟨N + b.1, by omega⟩ z.1 := by
          calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) =>
                    ∃ hj : N ≤ j.1 ∧ j.1 - N < m, (⟨j.1 - N, hj.2⟩ : Fin m) ∈ B₄),
                    (if hj : N ≤ j.1 ∧ j.1 - N < m then
                      if (⟨j.1 - N, hj.2⟩ : Fin m) ∈ B₄ then cBasis (eH h.1).1 ⟨j.1 - N, hj.2⟩ else 0 else 0) *
                      P.wireZ2 j z.1 := by
                symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                by_cases hc : N ≤ j.1 ∧ j.1 - N < m
                · have hn : (⟨j.1 - N, hc.2⟩ : Fin m) ∉ B₄ := fun hm => hj ⟨hc, hm⟩; simp [hc, hn]
                · simp [hc]
            _ = _ := by
                symm; refine Finset.sum_bij (fun b _ => (⟨N + b.1, by omega⟩ : Fin (N + m))) ?_ ?_ ?_ ?_
                · intro b hb; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
                  have heq : (⟨(⟨N + b.1, by omega⟩ : Fin (N + m)).1 - N, by dsimp only; omega⟩ : Fin m) = b :=
                    Fin.ext (by dsimp only; omega)
                  rwa [heq]
                · intro _ _ _ _ hEq; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega)
                · intro j hj; rcases (Finset.mem_filter.mp hj).2 with ⟨⟨hN, hlt⟩, hmem⟩
                  exact ⟨⟨j.1 - N, hlt⟩, hmem, Fin.ext (by dsimp only; omega)⟩
                · intro b hb
                  have hc : N ≤ N + b.1 ∧ N + b.1 - N < m := ⟨by omega, by omega⟩
                  simp [hc, hb]
        rw [hL, hR]
      rw [hfn]; exact affine_wire_comb_mem_degQuot_span P Vstar 0 coeff
    · intro h
      have hfn : (fun x : W₂ => δ (eH h.1).1 x.1) = fun x : W₂ => cH (eH h.1) + ∑ a ∈ J, etaH (eH h.1) a * opB a x.1 :=
        funext fun x => hδ_W₂ (eH h.1) x
      rw [hfn]
      exact isDegLe_add (isDegLe_const 2 _) (isDegLe_sum J _ fun a _ =>
        isDegLe_smul _ (isDegLe_comp_add (fun x : W₂ => (⟨x.1, hW₂_le_V₀ x.2⟩ : V₀)) (fun _ _ => rfl) (hopB_deg2 a)))
  have hqs_zero : IsQuadShiftedQuarticQuotientOn P V₀ → d_diff = 0 := fun hqs => by
    have hqδ0 : ∀ idx : Fin Heavy.card, qδ idx = 0 := fun idx => by
      rw [Submodule.Quotient.mk_eq_zero]
      have hg_not3_Vstar := (Finset.mem_filter.mp (eH idx).2).2.1
      have hg_notB₄ := (Finset.mem_filter.mp (eH idx).2).2.2
      have hg_not3_V₀ : ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + (eH idx).1.1, by omega⟩ x.1) := fun h3 =>
        hg_not3_Vstar (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) h3)
      let cFull : Fin m → ZMod 2 := fun b => if b ∈ B₄ then cBasis (eH idx).1 b else 0
      have hδ_eq : ∀ x : V₀, δ (eH idx).1 x.1 =
          P.wireZ2 ⟨N + (eH idx).1.1, by omega⟩ x.1 + ∑ b : Fin m, cFull b * P.wireZ2 ⟨N + b.1, by omega⟩ x.1 := fun x => by
        rw [hδ_def (eH idx).1 x.1]; congr 1; symm
        calc _ = ∑ b ∈ B₄, cFull b * P.wireZ2 ⟨N + b.1, by omega⟩ x.1 := by
              symm; refine Finset.sum_subset (Finset.subset_univ B₄) fun b _ hb => by simp [cFull, hb]
          _ = _ := Finset.sum_congr rfl fun b hb => by simp [cFull, hb]
      have hsupp : ∀ b : Fin m, cFull b ≠ 0 →
          b < (eH idx).1 ∧ ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + b.1, by omega⟩ x.1) := fun b hb => by
        have hbB : b ∈ B₄ := by by_contra hnot; exact hb (by simp [cFull, hnot])
        have hcb : cBasis (eH idx).1 b ≠ 0 := by simpa [cFull, hbB] using hb
        exact ⟨lt_of_le_of_ne (hcBasis_supp (eH idx).1 b hcb).2 fun heq => hg_notB₄ (heq ▸ hbB), hB₄_not3 b hbB⟩
      have hfn : (fun x : V₀ => δ (eH idx).1 x.1) =
          fun x : V₀ => P.wireZ2 ⟨N + (eH idx).1.1, by omega⟩ x.1 + ∑ b : Fin m, cFull b * P.wireZ2 ⟨N + b.1, by omega⟩ x.1 :=
        funext hδ_eq
      have hδ2_V₀ : IsDegLe 2 (fun x : V₀ => δ (eH idx).1 x.1) := by
        rw [hfn]; exact hqs (eH idx).1 cFull hg_not3_V₀ hsupp (by rw [← hfn]; exact hδ_deg3_V₀ _)
      exact isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hδ2_V₀
    have hsp_bot : Submodule.span (ZMod 2) (Set.range qδ) = ⊥ :=
      Submodule.span_eq_bot.mpr (by rintro _ ⟨idx, rfl⟩; exact hqδ0 idx)
    change I₂_idx.card = 0; rw [hI₂_card_eq, hsp_bot, finrank_bot]
  exact ⟨W₂, P', d_diff, hW₂_le_V₀, hd_diff_and_dim.1, hqs_zero, hW₂_codim, hP'_deg3,
    hd_diff_and_dim.2, fun i => by
      by_cases h3 : IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1)
      · exact Or.inl (hP'_good i h3)
      · exact Or.inr (hP'_bad i h3),
    fun c₀ α h3 => hP'_elim c₀ α (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) h3)⟩

/-- Shared helper: peels a bank of `k` quadratic functions `opB` (with polar forms `Bop`) on `V₀`
to `min_rank ≥ 2 * (a * |J| + b + 1)` on `Vsub ≤ V₀` (`Vstar = Vsub.map V₀.subtype`), returning
an opaque chronological basis `J` and affine tails `(LtailB, ctailB)` with zero duplicate code. -/
private lemma peel_alt2_ops_on_subspace {N k : ℕ}
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (opB : Fin k → (Fin N → ZMod 2) → ZMod 2)
    (Bop : Fin k → Alt2FormOn V₀)
    (hBopRaw : ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y)
    (a b : ℕ) :
    ∃ (Vsub : Submodule (ZMod 2) V₀) (Vstar : Submodule (ZMod 2) (Fin N → ZMod 2))
      (J : Finset (Fin k)) (eJ : Fin J.card ≃ J)
      (lamB : Fin k → Fin k → ZMod 2)
      (LtailB : Fin k → (Vsub →ₗ[ZMod 2] ZMod 2))
      (ctailB : Fin k → ZMod 2) (s₀ : ℕ),
      s₀ ≤ k ∧ Vstar ≤ V₀ ∧ finrank (ZMod 2) Vstar = finrank (ZMod 2) Vsub ∧
      Vstar.comap V₀.subtype = Vsub ∧
      finrank (ZMod 2) V₀ - finrank (ZMod 2) Vstar ≤ a * (s₀ * (s₀ + 1) / 2) + b * s₀ ∧
      (∀ z : Vsub, z.1.1 ∈ Vstar) ∧
      (∀ c : Fin J.card → ZMod 2, c ≠ 0 →
        2 * (a * J.card + b + 1) ≤ finrank (ZMod 2) (LinearMap.range
          (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin))) ∧
      (∀ κ a', lamB κ a' ≠ 0 → a' ∈ J ∧ a' ≤ κ) ∧
      (∀ κ, ((Bop κ).restrict Vsub).bilin = ∑ a' ∈ J, lamB κ a' • ((Bop a').restrict Vsub).bilin) ∧
      (∀ κ (z : Vsub), opB κ z.1.1 = LtailB κ z + ctailB κ + ∑ a' ∈ J, lamB κ a' * opB a' z.1.1) := by
  classical
  let s₀ : ℕ := finrank (ZMod 2) (Submodule.span (ZMod 2)
    (Set.range fun κ : Fin k => ((Bop κ).restrict (⊤ : Submodule (ZMod 2) V₀)).bilin))
  have hs₀_le : s₀ ≤ k :=
    le_trans (finrank_span_range_le_card
      (fun κ : Fin k => ((Bop κ).restrict (⊤ : Submodule (ZMod 2) V₀)).bilin)) (by simp)
  obtain ⟨Vsub, _, hVsub_codim, hVsub_min⟩ := peel_alt2_span_to_min_rank_add Bop a b s₀ ⊤ rfl
  rw [finrank_top] at hVsub_codim
  let Vstar : Submodule (ZMod 2) (Fin N → ZMod 2) := Vsub.map V₀.subtype
  have hVstar_le : Vstar ≤ V₀ := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hVstar_dim : finrank (ZMod 2) Vstar = finrank (ZMod 2) Vsub := Submodule.finrank_map_subtype_eq V₀ Vsub
  have hVsub_eq_comap : Vstar.comap V₀.subtype = Vsub := by
    ext z; simp only [Submodule.mem_comap, Vstar, Submodule.mem_map, Submodule.coe_subtype]
    exact ⟨fun ⟨w, hw, heq⟩ => (Subtype.ext heq) ▸ hw, fun hz => ⟨z, hz, rfl⟩⟩
  obtain ⟨J, hJ_li, hJ_span, hJ_card⟩ :=
    chronological_basis_subset (K := ZMod 2) (fun κ : Fin k => ((Bop κ).restrict Vsub).bilin)
  choose lamB hlamB_supp hlamB_eq using hJ_span
  have hex_affB : ∀ κ : Fin k,
      ∃ (L : Vsub →ₗ[ZMod 2] ZMod 2) (c : ZMod 2),
        ∀ z : Vsub, opB κ z.1.1 = L z + c + ∑ a' ∈ J, lamB κ a' * opB a' z.1.1 := fun κ => by
    let diff : Vsub → ZMod 2 := fun z => opB κ z.1.1 + ∑ a' ∈ J, lamB κ a' * opB a' z.1.1
    have hpf0 : ∀ x y : Vsub, polarForm diff x y = 0 := fun x y => by
      have h1 : polarForm diff x y = polarForm (fun z : Vsub => opB κ z.1.1) x y +
          ∑ a' ∈ J, lamB κ a' * polarForm (fun z : Vsub => opB a' z.1.1) x y := by
        change polarForm ((fun z : Vsub => opB κ z.1.1) + fun z : Vsub => ∑ a' ∈ J, lamB κ a' * opB a' z.1.1) x y = _
        rw [polarForm_add_fn, polarForm_sum_fn]; congr 1; exact Finset.sum_congr rfl fun a' _ => polarForm_smul_fn _ _ _ _
      rw [h1]
      have hB : ∀ j, polarForm (fun z : Vsub => opB j z.1.1) x y = ((Bop j).restrict Vsub).bilin x y :=
        fun j => (hBopRaw j x.1 y.1).symm
      simp_rw [hB]
      have hlin := LinearMap.congr_fun (LinearMap.congr_fun (hlamB_eq κ) x) y
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hlin
      rw [hlin, zmod2_add_self]
    obtain ⟨L, c, hLc⟩ := (polarForm_eq_zero_iff_affine diff).mp hpf0
    exact ⟨L, c, fun z => by
      calc opB κ z.1.1 = diff z + ∑ a' ∈ J, lamB κ a' * opB a' z.1.1 := by
            dsimp only [diff]; rw [add_assoc, zmod2_add_self, add_zero]
        _ = L z + c + ∑ a' ∈ J, lamB κ a' * opB a' z.1.1 := by rw [hLc z]⟩
  choose LtailB ctailB htailB using hex_affB
  let eJ : Fin J.card ≃ J := (finCongr (Fintype.card_coe J).symm).trans (Fintype.equivFin J).symm
  have hωJ_rk : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * (a * J.card + b + 1) ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin)) := by
    intro c hc
    have hmem : (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin) ∈
        Submodule.span (ZMod 2) (Set.range fun κ : Fin k => ((Bop κ).restrict Vsub).bilin) :=
      Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(eJ idx).1, rfl⟩)
    have hne : (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin) ≠ 0 := by
      intro h0; apply hc; funext idx
      have hli_c : ∑ j : J, c (eJ.symm j) • ((Bop j.1).restrict Vsub).bilin = 0 := by
        rw [← h0, ← Equiv.sum_comp eJ]; exact Finset.sum_congr rfl fun i _ => by simp
      simpa using (Fintype.linearIndependent_iff.mp hJ_li) (fun j => c (eJ.symm j)) hli_c (eJ idx)
    have h := hVsub_min _ hmem hne; rw [← hJ_card] at h; exact h
  exact ⟨Vsub, Vstar, J, eJ, lamB, LtailB, ctailB, s₀, hs₀_le, hVstar_le, hVstar_dim, hVsub_eq_comap,
    by rw [hVstar_dim]; exact hVsub_codim, fun z => Submodule.mem_map.mpr ⟨z.1, z.2, rfl⟩,
    hωJ_rk, hlamB_supp, hlamB_eq, htailB⟩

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
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  choose L₁ L₂ hgate hbranch using h22
  let uOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let vOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  -- Step 1: Chronological basis `B₄ ⊆ Fin m` of gate wires mod `RM(3)(V₀)` (`|B₄| ≤ t₄`).
  let q3 : Fin m → ((V₀ → ZMod 2) ⧸ degLeSubmodule V₀ 3) := fun g =>
    Submodule.Quotient.mk (p := degLeSubmodule V₀ 3) (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1)
  obtain ⟨B₄, hB₄_li, hB₄_span, hB₄_card_eq⟩ := chronological_basis_subset (K := ZMod 2) q3
  have hB₄_card : B₄.card ≤ t₄ := by
    have hsp_le : Submodule.span (ZMod 2) (Set.range q3) ≤
        Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule V₀ 3) (fun x : V₀ => P.wireZ2 i x.1)) :=
      Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨⟨N + g.1, by omega⟩, rfl⟩)
    have hle := Submodule.finrank_mono hsp_le
    unfold degQuotDimOn at hdim3; omega
  choose cBasis hcBasis_supp hcBasis_eq using hB₄_span
  have hB₄_not3 : ∀ b ∈ B₄, ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + b.1, by omega⟩ x.1) := fun b hb h3 => by
    have hq0 : q3 b = 0 := (Submodule.Quotient.mk_eq_zero (degLeSubmodule V₀ 3)).mpr h3
    exact hB₄_li.ne_zero ⟨b, hb⟩ hq0
  have hB₄_deg2 : ∀ b ∈ B₄,
      IsDegLe 2 (fun x : V₀ => uOp b.1 b.isLt x.1) ∧ IsDegLe 2 (fun x : V₀ => vOp b.1 b.isLt x.1) := fun b hb => by
    rcases hbranch b.1 b.isLt with ⟨h3, _, _⟩ | h2
    · exact absurd h3 (hB₄_not3 b hb)
    · exact h2
  let δ : Fin m → (Fin N → ZMod 2) → ZMod 2 := fun g x =>
    P.wireZ2 ⟨N + g.1, by omega⟩ x + ∑ b ∈ B₄, cBasis g b * P.wireZ2 ⟨N + b.1, by omega⟩ x
  have hδ_deg3_V₀ : ∀ g : Fin m, IsDegLe 3 (fun x : V₀ => δ g x.1) := fun g => by
    have hq : Submodule.Quotient.mk (p := degLeSubmodule V₀ 3) (fun x : V₀ => δ g x.1) = 0 := by
      have hfn : (fun x : V₀ => δ g x.1) =
          (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1) +
          ∑ b ∈ B₄, cBasis g b • (fun x : V₀ => P.wireZ2 ⟨N + b.1, by omega⟩ x.1) := by
        funext x; simp [δ, Finset.sum_apply, smul_eq_mul]
      rw [hfn, Submodule.Quotient.mk_add]
      change q3 g + (degLeSubmodule V₀ 3).mkQ (∑ b ∈ B₄, cBasis g b • (fun x : V₀ => P.wireZ2 ⟨N + b.1, by omega⟩ x.1)) = 0
      rw [map_sum]
      have hsum : (∑ b ∈ B₄, (degLeSubmodule V₀ 3).mkQ (cBasis g b • (fun x : V₀ => P.wireZ2 ⟨N + b.1, by omega⟩ x.1))) =
          ∑ b ∈ B₄, cBasis g b • q3 b := Finset.sum_congr rfl fun b _ => by rw [map_smul]; rfl
      rw [hsum, ← hcBasis_eq g]
      have h2 := add_smul (1 : ZMod 2) (1 : ZMod 2) (q3 g)
      have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      rw [h11, zero_smul, one_smul] at h2; exact h2.symm
    exact (Submodule.Quotient.mk_eq_zero _).mp hq
  -- Step 2: Peel basis operands `Bop` (`≤ 2 t₄`) to `min_rank ≥ 4s* + 6` in `≤ 4 t₄² + 6 t₄` cuts.
  let eB₄ : Fin B₄.card ↪o Fin m := B₄.orderEmbOfFin rfl
  let gateOfB : Fin (2 * B₄.card) → Fin m := fun κ => eB₄ ⟨κ.1 / 2, by have := κ.isLt; omega⟩
  have hgateOfB_mem : ∀ κ, gateOfB κ ∈ B₄ := fun κ => B₄.orderEmbOfFin_mem rfl ⟨κ.1 / 2, by have := κ.isLt; omega⟩
  have hgateOfB_mono : ∀ {κ₁ κ₂ : Fin (2 * B₄.card)}, κ₁ ≤ κ₂ → (gateOfB κ₁).1 ≤ (gateOfB κ₂).1 := fun hle =>
    eB₄.monotone (show (⟨_ / 2, _⟩ : Fin B₄.card) ≤ ⟨_ / 2, _⟩ from Nat.div_le_div_right hle)
  let opB : Fin (2 * B₄.card) → (Fin N → ZMod 2) → ZMod 2 := fun κ =>
    if κ.1 % 2 = 0 then uOp (gateOfB κ).1 (gateOfB κ).isLt else vOp (gateOfB κ).1 (gateOfB κ).isLt
  have hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1) := fun κ => by
    dsimp only [opB]; split_ifs
    · exact (hB₄_deg2 (gateOfB κ) (hgateOfB_mem κ)).1
    · exact (hB₄_deg2 (gateOfB κ) (hgateOfB_mem κ)).2
  -- Step 2–3: Peel `Bop` (`≤ 2 t₄`) and produce opaque `(Vsub, Vstar, J, eJ, lamB, LtailB, ctailB)`.
  have hBop_ex : ∃ (Bop : Fin (2 * B₄.card) → Alt2FormOn V₀),
      ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y := by
    choose BopRaw hBopRaw using fun κ => polarForm_bilinear (hopB_deg2 κ)
    exact ⟨fun κ => ⟨BopRaw κ, fun x => by rw [hBopRaw κ x x, polarForm_self]⟩, hBopRaw⟩
  obtain ⟨Bop, hBopRaw⟩ := hBop_ex
  obtain ⟨Vsub, Vstar, J, eJ, lamB, LtailB, ctailB, s₀, hs₀_le_k, hVstar_le, hVstar_dim, hVsub_eq_comap,
    hVstar_codim0, hVsub_mem, hωJ_rk0, hlamB_supp, hlamB_eq, htailB⟩ :=
    peel_alt2_ops_on_subspace V₀ opB Bop hBopRaw 2 2
  have hVstar_codim : finrank (ZMod 2) V₀ - finrank (ZMod 2) Vstar ≤ 4 * t₄ ^ 2 + 6 * t₄ := by
    have hs₀_le : s₀ ≤ 2 * t₄ := by omega
    have h1 : 2 * (s₀ * (s₀ + 1) / 2) = s₀ * (s₀ + 1) := Nat.mul_div_cancel' (by
      rcases Nat.even_or_odd s₀ with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (r + r + 1), by rw [hr]; ring⟩
      · exact ⟨(2 * r + 1) * (r + 1), by rw [hr]; ring⟩)
    have h2 : s₀ * (s₀ + 1) + 2 * s₀ ≤ (2 * t₄) * (2 * t₄ + 1) + 2 * (2 * t₄) := by
      have := Nat.mul_le_mul hs₀_le (show s₀ + 1 ≤ 2 * t₄ + 1 by omega); omega
    have h3 : (2 * t₄) * (2 * t₄ + 1) + 2 * (2 * t₄) = 4 * t₄ ^ 2 + 6 * t₄ := by ring
    omega
  have hωJ_rk46 : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      4 * J.card + 6 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vsub).bilin)) := fun c hc => by
    have := hωJ_rk0 c hc; omega
  -- Step 4–7: Delegate to `quotient_dim_collapse_from_peeled_basis`!
  let leftIdx : Fin B₄.card → Fin (2 * B₄.card) := fun p => ⟨2 * p.1, by have := p.isLt; omega⟩
  let rightIdx : Fin B₄.card → Fin (2 * B₄.card) := fun p => ⟨2 * p.1 + 1, by have := p.isLt; omega⟩
  have hgl_eq : ∀ p : Fin B₄.card, gateOfB (leftIdx p) = eB₄ p := fun p => by
    dsimp only [gateOfB, leftIdx]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hgr_eq : ∀ p : Fin B₄.card, gateOfB (rightIdx p) = eB₄ p := fun p => by
    dsimp only [gateOfB, rightIdx]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hopB_left : ∀ p x, opB (leftIdx p) x = uOp (eB₄ p).1 (eB₄ p).isLt x := fun p x => by
    have h1 : (leftIdx p).1 % 2 = 0 := by dsimp only [leftIdx]; omega
    dsimp only [opB]; split_ifs; rw [hgl_eq p]
  have hopB_right : ∀ p x, opB (rightIdx p) x = vOp (eB₄ p).1 (eB₄ p).isLt x := fun p x => by
    have h1 : (rightIdx p).1 % 2 ≠ 0 := by dsimp only [rightIdx]; omega
    dsimp only [opB]; split_ifs; · contradiction
    · rw [hgr_eq p]
  exact quotient_dim_collapse_from_peeled_basis P V₀ Vstar Vsub hVstar_le hVstar_dim hVsub_eq_comap
    hVstar_codim hVsub_mem L₁ L₂ hgate hbranch
    B₄ hB₄_card hB₄_not3 eB₄ (fun p => B₄.orderEmbOfFin_mem rfl p)
    (fun b hb => by rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin B₄ rfl] at hb; exact hb)
    cBasis hcBasis_supp δ (fun _ _ => rfl) hδ_deg3_V₀
    gateOfB hgateOfB_mono opB (fun κ x => by dsimp only [opB]; split_ifs <;> rfl) hopB_deg2 Bop hBopRaw J eJ hωJ_rk46
    lamB hlamB_supp hlamB_eq LtailB ctailB htailB leftIdx rightIdx hgl_eq hgr_eq hopB_left hopB_right

/-- Helper: connect ANY collapse engine `(W₂, P')` to `f2MMTensorRank` via `Track23` peeling! -/
private lemma mm_tensor_rank_of_deg3_collapse {n h : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (W₂ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (P' : MCProgram (n * n + n * n) C.mcSize)
    (hP'_deg3 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1))
    (hcodim_tot : (n * n + n * n) - finrank (ZMod 2) W₂ + degQuotDimOn P' 2 W₂ ≤ h)
    (helim : ∀ (c₀ : ZMod 2) (α : Fin (n * n + n * n + C.mcSize) → ZMod 2),
      IsDegLe 3 (fun x : Fin (n * n + n * n) → ZMod 2 => c₀ + ∑ j, α j * C.program.wireZ2 j x) →
      ∃ (c' : ZMod 2) (β : Fin (n * n + n * n + C.mcSize) → ZMod 2),
        ∀ x : W₂, c₀ + ∑ j, α j * C.program.wireZ2 j x.1 = c' + ∑ j, β j * P'.wireZ2 j x.1) :
    f2MMTensorRank (n - Nat.sqrt h) ≤ 3150 * C.mcSize := by
  let N := n * n + n * n
  obtain ⟨W₃, hW₃_le, hW₃_codim, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling P' (degQuotDimOn P' 2 W₂) W₂ rfl hP'_deg3
  have hW₃_tot : N - finrank (ZMod 2) W₃ ≤ h := by
    have h1 : finrank (ZMod 2) W₂ ≤ N := by have := Submodule.finrank_le W₂; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₃ ≤ finrank (ZMod 2) W₂ := Submodule.finrank_mono hW₃_le
    omega
  refine separable_polarForm_outputs_on_subspace_tensor_rank_le W₃ hW₃_tot G H ?_
  intro i j
  have hout_eq : ∀ x : Fin N → ZMod 2,
      (((packMatPair n).symm x).1 * ((packMatPair n).symm x).2) i j =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (N + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm x).1 ((packMatPair n).symm x).2 i j
    rw [LinearEquiv.apply_symm_apply] at h1; rw [← h1]
    have h2 := congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j); rw [← h2]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]; rfl
  obtain ⟨c', β, hβ_W₂⟩ := helim _ _ (f2MM_output_isDegLe3 C hcomp i j)
  choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w : Fin (N + C.mcSize), β w * wcoeff w r, fun x y => ?_⟩
  have hfun_W₃ : (fun z : W₃ => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) =
      (fun _ : W₃ => c') + (fun z : W₃ => ∑ w : Fin (N + C.mcSize), β w * P'.wireZ2 w z.1) := by
    funext z; rw [hout_eq z.1]; exact hβ_W₂ ⟨z.1, hW₃_le z.2⟩
  rw [hfun_W₃, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w : Fin (N + C.mcSize), polarForm (fun z : W₃ => β w * P'.wireZ2 w z.1) x y
      = ∑ w : Fin (N + C.mcSize), β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) :=
        Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = ∑ r : Fin (3150 * C.mcSize), (∑ w : Fin (N + C.mcSize), β w * wcoeff w r) * (G r x * H r y) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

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
      3150 * C.mcSize := by
  obtain ⟨W₂, P', d_diff, _, hd_le, _, hW₂_codim, hP'_deg3, hP'_dim, _, helim⟩ :=
    quotient_dim_deg4_collapse_to_deg3_subspace C.program ⊤ (isDeg3OrUnstructured22ProgramOn_top h22) hdim3
  rw [finrank_top, Module.finrank_fin_fun] at hW₂_codim
  change degQuotDimOn P' 2 W₂ ≤ degQuotDim C.program 2 - d_diff at hP'_dim
  change d_diff ≤ degQuotDim C.program 2 at hd_le
  refine mm_tensor_rank_of_deg3_collapse C hcomp W₂ P' hP'_deg3 (by omega) ?_
  intro c₀ α h3
  exact helim c₀ α (isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => x.1) (fun _ _ => rfl) h3)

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
      3150 * C.mcSize := by
  obtain ⟨W₂, P', d_diff, _, _, hqs0, hW₂_codim, hP'_deg3, hP'_dim, _, helim⟩ :=
    quotient_dim_deg4_collapse_to_deg3_subspace C.program ⊤ (isDeg3OrUnstructured22ProgramOn_top h22) hdim3
  have hd0 : d_diff = 0 := hqs0 hqs
  rw [hd0] at hW₂_codim hP'_dim
  rw [finrank_top, Module.finrank_fin_fun] at hW₂_codim
  change degQuotDimOn P' 2 W₂ ≤ degQuotDim C.program 2 - 0 at hP'_dim
  refine mm_tensor_rank_of_deg3_collapse C hcomp W₂ P' hP'_deg3 (by omega) ?_
  intro c₀ α h3
  exact helim c₀ α (isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => x.1) (fun _ _ => rfl) h3)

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
  ⟨sub_sqrt_ge_half_gap (by omega) hnum hbudget,
   track36_quotient_dim_deg4_mm C hcomp h22 hdim3⟩

/-! ### 1.4 Rim Wall 36A: Structural 2-Cut Resistance of Quotient-Dimension Cubic Differences `δ = q₁ ℓ₂ + q₂ ℓ₁` -/

/-- Explicit `t₄ = 1` cubic-difference witness `cubicDiffWall r` on `4r + 2` variables:
`δ_r(u, v, l₁, l₂) = sympQuad r u * l₂ + sympQuad r v * l₁`. -/
def cubicDiffWall (r : ℕ) (x : Fin (4 * r + 2) → ZMod 2) : ZMod 2 :=
  sympQuad r (fun j => x ⟨j.1, by omega⟩) * x ⟨4 * r + 1, by omega⟩ +
  sympQuad r (fun j => x ⟨2 * r + j.1, by omega⟩) * x ⟨4 * r, by omega⟩

/-- Equivalence splitting `Fin (4r + 2) → 𝔽₂` into `(Fin (2r) → 𝔽₂) × (Fin (2r) → 𝔽₂) × 𝔽₂ × 𝔽₂`. -/
def split4r2Equiv (r : ℕ) :
    (Fin (4 * r + 2) → ZMod 2) ≃
      ((Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) × ZMod 2 × ZMod 2) where
  toFun x := (fun j => x ⟨j.1, by omega⟩, fun j => x ⟨2 * r + j.1, by omega⟩,
    x ⟨4 * r, by omega⟩, x ⟨4 * r + 1, by omega⟩)
  invFun p i :=
    if h1 : i.1 < 2 * r then p.1 ⟨i.1, h1⟩
    else if h2 : i.1 < 4 * r then p.2.1 ⟨i.1 - 2 * r, by omega⟩
    else if i.1 = 4 * r then p.2.2.1
    else p.2.2.2
  left_inv x := by
    funext i; dsimp only
    split_ifs with h1 h2 h3
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
    · congr 1; exact Fin.ext h3.symm
    · have h4 : i.1 = 4 * r + 1 := by have := i.isLt; omega
      congr 1; exact Fin.ext h4.symm
  right_inv p := by
    rcases p with ⟨u, v, l₁, l₂⟩
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (Prod.ext ?_ ?_))
    · simp [j.isLt]
    · have h1 : ¬ 2 * r + j.1 < 2 * r := by omega
      have h2 : 2 * r + j.1 < 4 * r := by omega
      simp [h1, h2]
    · have h1 : ¬ 4 * r < 2 * r := by omega
      simp [h1]
    · have h1 : ¬ 4 * r + 1 < 2 * r := by omega
      have h2 : ¬ 4 * r + 1 < 4 * r := by omega
      simp [h1, h2]

/-- Exact Hamming weight of `cubicDiffWall r`: `2 * wtZ2 (cubicDiffWall r) = 3 * 2^{4r} - 2^{3r+1} - 2^{2r}`. -/
theorem cubicDiffWall_wt_exact (r : ℕ) :
    2 * wtZ2 (cubicDiffWall r) + 2 ^ (3 * r + 1) + 2 ^ (2 * r) = 3 * 2 ^ (4 * r) := by
  classical
  let e := split4r2Equiv r
  have hwt_split : wtZ2 (cubicDiffWall r) =
      wtZ2 (fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) => sympQuad r p.1) +
      wtZ2 (fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) => sympQuad r p.2) +
      wtZ2 (fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) => sympQuad r p.1 + sympQuad r p.2) := by
    have hbij : wtZ2 (cubicDiffWall r) = (Finset.univ.filter fun q : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) × ZMod 2 × ZMod 2 =>
        sympQuad r q.1 * q.2.2.2 + sympQuad r q.2.1 * q.2.2.1 = 1).card := by
      unfold wtZ2
      exact Finset.card_bij (fun x _ => e x) (fun _ hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx) (fun _ _ _ _ h => e.injective h)
        (fun q hq => ⟨e.symm q, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
                                   change sympQuad r (e (e.symm q)).1 * (e (e.symm q)).2.2.2 + sympQuad r (e (e.symm q)).2.1 * (e (e.symm q)).2.2.1 = 1
                                   rw [e.apply_symm_apply]; exact hq, e.apply_symm_apply q⟩)
    rw [hbij]
    let S := Finset.univ.filter fun q : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) × ZMod 2 × ZMod 2 => sympQuad r q.1 * q.2.2.2 + sympQuad r q.2.1 * q.2.2.1 = 1
    let S01 := S.filter fun q => q.2.2.1 = 0 ∧ q.2.2.2 = 1; let S10 := S.filter fun q => q.2.2.1 = 1 ∧ q.2.2.2 = 0; let S11 := S.filter fun q => q.2.2.1 = 1 ∧ q.2.2.2 = 1
    have hS_eq : S = (S01 ∪ S10) ∪ S11 := by
      ext ⟨u, v, l₁, l₂⟩; simp only [Finset.mem_union, S01, S10, S11, Finset.mem_filter, Finset.mem_univ, true_and, S]
      rcases zmod2_eq_zero_or_one l₁ with rfl | rfl <;> rcases zmod2_eq_zero_or_one l₂ with rfl | rfl <;> simp
    have hd1 : Disjoint S01 S10 := Finset.disjoint_left.mpr fun _ h1 h2 => zero_ne_one ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    have hd2 : Disjoint (S01 ∪ S10) S11 := Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_union.mp h1).elim (fun h01 => zero_ne_one ((Finset.mem_filter.mp h01).2.1.symm.trans (Finset.mem_filter.mp h2).2.1))
        (fun h10 => zero_ne_one ((Finset.mem_filter.mp h10).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))
    change S.card = _; rw [hS_eq, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hfiber : ∀ (a b : ZMod 2) (f : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) → ZMod 2),
        (∀ u v, sympQuad r u * b + sympQuad r v * a = f (u, v)) → (S.filter fun q => q.2.2.1 = a ∧ q.2.2.2 = b).card = wtZ2 f := fun a b f hf => by
      unfold wtZ2
      refine Finset.card_bij (fun q _ => (q.1, q.2.1))
        (fun q hq => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; rw [hq.2.1, hq.2.2, hf] at hq; exact hq.1)
        (fun ⟨_, _, _, _⟩ h₁ ⟨_, _, _, _⟩ h₂ hEq => by
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; have l1 := (Finset.mem_filter.mp h₁).2; have l2 := (Finset.mem_filter.mp h₂).2
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext (l1.1.trans l2.1.symm) (l1.2.trans l2.2.symm))))
        (fun p hp => ⟨(p.1, p.2, a, b), by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact ⟨by rw [hf]; exact hp, trivial⟩, rfl⟩)
    rw [hfiber 0 1 (fun p => sympQuad r p.1) (fun _ _ => by ring), hfiber 1 0 (fun p => sympQuad r p.2) (fun _ _ => by ring),
        hfiber 1 1 (fun p => sympQuad r p.1 + sympQuad r p.2) (fun _ _ => by ring)]
  have hwt1 : wtZ2 (fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) => sympQuad r p.1) =
      wtZ2 (sympQuad r) * 2 ^ (2 * r) := by
    unfold wtZ2
    have heq : (Finset.univ.filter fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) => sympQuad r p.1 = 1) =
        (Finset.univ.filter fun u : Fin (2 * r) → ZMod 2 => sympQuad r u = 1) ×ˢ Finset.univ := by ext ⟨u, v⟩; simp
    rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hwt2 : wtZ2 (fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) => sympQuad r p.2) =
      2 ^ (2 * r) * wtZ2 (sympQuad r) := by
    unfold wtZ2
    have heq : (Finset.univ.filter fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) => sympQuad r p.2 = 1) =
        Finset.univ ×ˢ (Finset.univ.filter fun v : Fin (2 * r) → ZMod 2 => sympQuad r v = 1) := by ext ⟨u, v⟩; simp
    rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hwt12 : wtZ2 (fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) => sympQuad r p.1 + sympQuad r p.2) =
      wtZ2 (sympQuad r) * (2 ^ (2 * r) - wtZ2 (sympQuad r)) +
      (2 ^ (2 * r) - wtZ2 (sympQuad r)) * wtZ2 (sympQuad r) := by
    unfold wtZ2
    let A1 := Finset.univ.filter fun u : Fin (2 * r) → ZMod 2 => sympQuad r u = 1
    let A0 := Finset.univ.filter fun u : Fin (2 * r) → ZMod 2 => sympQuad r u = 0
    have hA0_card : A0.card = 2 ^ (2 * r) - A1.card := by
      have hd : Disjoint A0 A1 := Finset.disjoint_left.mpr fun u h0 h1 =>
        zero_ne_one ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2)
      have hu : A0 ∪ A1 = Finset.univ := by ext u; simp only [Finset.mem_union, A0, A1, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact zmod2_eq_zero_or_one _
      have hc := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hc; omega
    have hfilt : (Finset.univ.filter fun p : (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) =>
          sympQuad r p.1 + sympQuad r p.2 = 1) = (A1 ×ˢ A0) ∪ (A0 ×ˢ A1) := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product, A0, A1]
      rcases zmod2_eq_zero_or_one (sympQuad r u) with hu | hu <;>
      rcases zmod2_eq_zero_or_one (sympQuad r v) with hv | hv <;> simp [hu, hv]
    have hd : Disjoint (A1 ×ˢ A0) (A0 ×ˢ A1) := Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 =>
      one_ne_zero ((Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.symm.trans (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2)
    rw [hfilt, Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product, hA0_card]
  have hsq := sympQuad_wt_exact r
  have hle : wtZ2 (sympQuad r) ≤ 2 ^ (2 * r) := by
    have h1 : wtZ2 (sympQuad r) ≤ (Finset.univ : Finset (Fin (2 * r) → ZMod 2)).card := Finset.card_filter_le _ _
    rwa [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
  have hpow4 : 2 ^ (4 * r) = 2 ^ (2 * r) * 2 ^ (2 * r) := by rw [← pow_add]; congr 1; omega
  have hpow3 : 2 ^ (3 * r + 1) = 2 * (2 ^ r * 2 ^ (2 * r)) := by rw [pow_succ, ← pow_add]; ring_nf
  have hpow2 : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [← pow_add]; congr 1; omega
  zify [hle] at hsq hwt_split hwt1 hwt2 hwt12 hpow4 hpow3 hpow2 ⊢
  rw [hwt_split, hwt1, hwt2, hwt12]; nlinarith

/-- **`[RIM WALL 36A — SHARP 2-CUT & QUARTER-WEIGHT OBSTRUCTION FOR QUOTIENT-DIMENSION CUBIC DIFFERENCES]`:**
For EVERY `r ≥ 2` (sharp!), `cubicDiffWall r = q₁ ℓ₂ + q₂ ℓ₁` on `4r + 2` variables has strictly
above-quarter Hamming weight (`2^{4r} < wtZ2 (cubicDiffWall r)`) AND resists EVERY single
hyperplane `ker L` (`codim ≤ 1`) from dropping to `IsDegLe 2`! -/
theorem wall36A_quotient_dim_2cut_cubic_diff (r : ℕ) (hr : 2 ≤ r) :
    2 ^ (4 * r) < wtZ2 (cubicDiffWall r) ∧
    ∀ L : (Fin (4 * r + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      ¬ IsDegLe 2 (fun z : LinearMap.ker L => cubicDiffWall r z.1) := by
  constructor
  · have hwt := cubicDiffWall_wt_exact r
    have ha : 2 ^ (3 * r + 1) ≤ 2 ^ (4 * r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hb : 2 ^ (2 * r) < 2 ^ (4 * r - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hc : 2 ^ (4 * r - 1) + 2 ^ (4 * r - 1) = 2 ^ (4 * r) := by (conv_rhs => rw [show 4 * r = (4 * r - 1) + 1 by omega, pow_succ]); ring
    omega
  · intro L hdeg2
    let K := LinearMap.ker L
    have hK_codim : finrank (ZMod 2) (Fin (4 * r + 2) → ZMod 2) - finrank (ZMod 2) K ≤ 1 := by
      have hrn : finrank (ZMod 2) (LinearMap.range L) + finrank (ZMod 2) K = finrank (ZMod 2) (Fin (4 * r + 2) → ZMod 2) := LinearMap.finrank_range_add_finrank_ker L
      have hrg : finrank (ZMod 2) (LinearMap.range L) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range L); rwa [Module.finrank_self] at this
      omega
    let l₁ : (Fin (4 * r + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := coordLin ⟨4 * r, by omega⟩
    let l₂ : (Fin (4 * r + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := coordLin ⟨4 * r + 1, by omega⟩
    let q₁ : (Fin (4 * r + 2) → ZMod 2) → ZMod 2 := fun x => sympQuad r (fun j => x ⟨j.1, by omega⟩)
    let q₂ : (Fin (4 * r + 2) → ZMod 2) → ZMod 2 := fun x => sympQuad r (fun j => x ⟨2 * r + j.1, by omega⟩)
    have hq₁_deg2 : IsDegLe 2 q₁ := isDegLe_sum Finset.univ _ fun i _ =>
      isDegLe_mul (isDegLe_linear 1 (le_refl 1) (coordLin ⟨2 * i.1, by omega⟩)) (isDegLe_linear 1 (le_refl 1) (coordLin ⟨2 * i.1 + 1, by omega⟩))
    have hq₂_deg2 : IsDegLe 2 q₂ := isDegLe_sum Finset.univ _ fun i _ =>
      isDegLe_mul (isDegLe_linear 1 (le_refl 1) (coordLin ⟨2 * r + 2 * i.1, by omega⟩)) (isDegLe_linear 1 (le_refl 1) (coordLin ⟨2 * r + (2 * i.1 + 1), by omega⟩))
    obtain ⟨B₁, hB₁⟩ := polarForm_bilinear hq₁_deg2; obtain ⟨B₂, hB₂⟩ := polarForm_bilinear hq₂_deg2
    have hB₁_eval : ∀ x y, B₁ x y = ∑ j : Fin (2 * r), x ⟨j.1, by omega⟩ * y ⟨(sympFlip r j).1, by omega⟩ := fun x y => by
      rw [hB₁]; exact polarForm_sympQuad_eq_sum r (fun j => x ⟨j.1, by omega⟩) (fun j => y ⟨j.1, by omega⟩)
    have hB₂_eval : ∀ x y, B₂ x y = ∑ j : Fin (2 * r), x ⟨2 * r + j.1, by omega⟩ * y ⟨2 * r + (sympFlip r j).1, by omega⟩ := fun x y => by
      rw [hB₂]; exact polarForm_sympQuad_eq_sum r (fun j => x ⟨2 * r + j.1, by omega⟩) (fun j => y ⟨2 * r + j.1, by omega⟩)
    let eA : Fin (4 * r + 2) → ZMod 2 := Pi.single ⟨4 * r, by omega⟩ 1; let eB : Fin (4 * r + 2) → ZMod 2 := Pi.single ⟨4 * r + 1, by omega⟩ 1
    obtain ⟨c₁, c₂, hc_ne, hwK⟩ : ∃ c₁ c₂ : ZMod 2, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • eA + c₂ • eB ∈ K := by
      rcases zmod2_eq_zero_or_one (L eA) with hA | hA
      · exact ⟨1, 0, Or.inl one_ne_zero, by change L (1 • eA + 0 • eB) = 0; simp [hA]⟩
      · rcases zmod2_eq_zero_or_one (L eB) with hB | hB
        · exact ⟨0, 1, Or.inr one_ne_zero, by change L (0 • eA + 1 • eB) = 0; simp [hB]⟩
        · exact ⟨1, 1, Or.inl one_ne_zero, by change L (1 • eA + 1 • eB) = 0; simp [map_add, hA, hB, zmod2_add_self]⟩
    let w : K := ⟨c₁ • eA + c₂ • eB, hwK⟩
    have hw_coord : ∀ (k : ℕ) (hk : k < 4 * r), w.1 ⟨k, by omega⟩ = 0 := fun k hk => by
      dsimp only [w, eA, eB]
      simp [Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp only at this; omega : (⟨k, by omega⟩ : Fin (4 * r + 2)) ≠ ⟨4 * r, by omega⟩),
        Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp only at this; omega : (⟨k, by omega⟩ : Fin (4 * r + 2)) ≠ ⟨4 * r + 1, by omega⟩)]
    have hB₁_w : ∀ y, B₁ w.1 y = 0 := fun y => by rw [hB₁_eval]; exact Finset.sum_eq_zero fun j _ => by rw [hw_coord j.1 (by omega), zero_mul]
    have hB₂_w : ∀ y, B₂ w.1 y = 0 := fun y => by rw [hB₂_eval]; exact Finset.sum_eq_zero fun j _ => by rw [hw_coord (2 * r + j.1) (by omega), zero_mul]
    have hl₁_w : l₁ w.1 = c₁ := by change (c₁ • eA + c₂ • eB) ⟨4 * r, by omega⟩ = c₁; simp [eA, eB]
    have hl₂_w : l₂ w.1 = c₂ := by change (c₁ • eA + c₂ • eB) ⟨4 * r + 1, by omega⟩ = c₂; simp [eA, eB]
    have h3zero := (sum_lin_mul_quad_isDegLe2_iff_wedge12 (ℓ := ![l₂.comp K.subtype, l₁.comp K.subtype])
      (q := ![fun z : K => q₁ z.1, fun z : K => q₂ z.1])
      (fun idx => by fin_cases idx; exact isDegLe_comp_add (fun z : K => z.1) (fun _ _ => rfl) hq₁_deg2; exact isDegLe_comp_add (fun z : K => z.1) (fun _ _ => rfl) hq₂_deg2)
      (Bq := ![restrictBilin B₁ K, restrictBilin B₂ K]) (fun idx x y => by fin_cases idx; exact hB₁ x.1 y.1; exact hB₂ x.1 y.1)).mp (by
        have hfn : (fun z : K => ∑ idx : Fin 2, (![l₂.comp K.subtype, l₁.comp K.subtype] idx) z * (![fun z : K => q₁ z.1, fun z : K => q₂ z.1] idx) z) =
            fun z : K => cubicDiffWall r z.1 := funext fun z => by
          rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.comp_apply, Submodule.coe_subtype, l₁, l₂, coordLin, LinearMap.coe_mk, AddHom.coe_mk]
          unfold cubicDiffWall q₁ q₂; ring
        rw [hfn]; exact hdeg2)
    let T := c₂ • B₁ + c₁ • B₂
    have hT_van : ∀ x ∈ K, ∀ y ∈ K, T x y = 0 := fun x hx y hy => by
      have h0 := h3zero w ⟨x, hx⟩ ⟨y, hy⟩; rw [Fin.sum_univ_two] at h0
      change wedge12Eval (l₂.comp K.subtype) (restrictBilin B₁ K) w ⟨x, hx⟩ ⟨y, hy⟩ +
        wedge12Eval (l₁.comp K.subtype) (restrictBilin B₂ K) w ⟨x, hx⟩ ⟨y, hy⟩ = 0 at h0
      unfold wedge12Eval at h0
      change (l₂ w.1 * B₁ x y + l₂ x * B₁ w.1 y + l₂ y * B₁ w.1 x) + (l₁ w.1 * B₂ x y + l₁ x * B₂ w.1 y + l₁ y * B₂ w.1 x) = 0 at h0
      rw [hl₂_w, hl₁_w, hB₁_w y, hB₁_w x, hB₂_w y, hB₂_w x] at h0; simpa [T, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using h0
    have hT_rk_le : finrank (ZMod 2) (LinearMap.range T) ≤ 2 := by have := finrank_range_le_two_mul_codim_of_vanish T K hT_van; omega
    have hT_rk_ge : 2 * r ≤ finrank (ZMod 2) (LinearMap.range T) := by
      have hfrom_block : ∀ (offset : ℕ) (_ : (offset = 0 ∧ c₂ = 1) ∨ (offset = 2 * r ∧ c₁ = 1)), 2 * r ≤ finrank (ZMod 2) (LinearMap.range T) := fun offset hoff => by
        have hli : LinearIndependent (ZMod 2) (fun j : Fin (2 * r) => T (Pi.single ⟨offset + j.1, by omega⟩ 1)) := by
          rw [Fintype.linearIndependent_iff]; intro a ha j
          have hev := LinearMap.congr_fun ha (Pi.single ⟨offset + (sympFlip r j).1, by omega⟩ 1)
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hev
          have hpair : ∀ k : Fin (2 * r), T (Pi.single ⟨offset + k.1, by omega⟩ 1) (Pi.single ⟨offset + (sympFlip r j).1, by omega⟩ 1) = if k = j then 1 else 0 := fun k => by
            change c₂ * B₁ _ _ + c₁ * B₂ _ _ = _; rw [hB₁_eval, hB₂_eval]
            have h1 : ∀ (off' : ℕ) (h' : off' + 2 * r ≤ 4 * r + 2) (hdisj : off' = offset ∨ off' + 2 * r ≤ offset ∨ offset + 2 * r ≤ off'),
                (∑ i : Fin (2 * r), (Pi.single ⟨offset + k.1, by omega⟩ (1 : ZMod 2) : Fin (4 * r + 2) → ZMod 2) ⟨off' + i.1, by omega⟩ *
                  (Pi.single ⟨offset + (sympFlip r j).1, by omega⟩ (1 : ZMod 2) : Fin (4 * r + 2) → ZMod 2) ⟨off' + (sympFlip r i).1, by omega⟩) =
                if offset = off' ∧ k = j then 1 else 0 := fun off' _ hdisj => by
              rcases hdisj with rfl | hdis
              · rw [Finset.sum_eq_single k]
                · simp only [true_and, Pi.single_eq_same, one_mul, Pi.single_apply]
                  have heq : (⟨off' + (sympFlip r k).1, by omega⟩ : Fin (4 * r + 2)) = ⟨off' + (sympFlip r j).1, by omega⟩ ↔ k = j :=
                    ⟨fun h => by have hv : sympFlip r k = sympFlip r j := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
                                 simpa [sympFlip_invol] using congrArg (sympFlip r) hv, by rintro rfl; rfl⟩
                  by_cases hkj : k = j <;> simp [heq, hkj]
                · intro i _ hik; simp [Pi.single_eq_of_ne (fun h => hik (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)) : (⟨off' + i.1, by omega⟩ : Fin (4 * r + 2)) ≠ ⟨off' + k.1, by omega⟩)]
                · intro hm; exact absurd (Finset.mem_univ k) hm
              · have hne : offset ≠ off' := by omega
                simp only [hne, false_and, ↓reduceIte]
                exact Finset.sum_eq_zero fun i _ => by simp [Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; dsimp only at this; omega : (⟨off' + i.1, by omega⟩ : Fin (4 * r + 2)) ≠ ⟨offset + k.1, by omega⟩)]
            rw [show (∑ i : Fin (2 * r), (Pi.single ⟨offset + k.1, by omega⟩ (1 : ZMod 2) : Fin (4 * r + 2) → ZMod 2) ⟨i.1, by omega⟩ *
                  (Pi.single ⟨offset + (sympFlip r j).1, by omega⟩ (1 : ZMod 2) : Fin (4 * r + 2) → ZMod 2) ⟨(sympFlip r i).1, by omega⟩) =
                ∑ i : Fin (2 * r), (Pi.single ⟨offset + k.1, by omega⟩ (1 : ZMod 2) : Fin (4 * r + 2) → ZMod 2) ⟨0 + i.1, by omega⟩ *
                  (Pi.single ⟨offset + (sympFlip r j).1, by omega⟩ (1 : ZMod 2) : Fin (4 * r + 2) → ZMod 2) ⟨0 + (sympFlip r i).1, by omega⟩
              from Finset.sum_congr rfl fun _ _ => by simp]
            rcases hoff with ⟨rfl, hc₂⟩ | ⟨rfl, hc₁⟩
            · rw [h1 0 (by omega) (Or.inl rfl), h1 (2 * r) (by omega) (Or.inr (Or.inr (by omega)))]; simp [hc₂, show (0 : ℕ) ≠ 2 * r by omega]
            · rw [h1 0 (by omega) (Or.inr (Or.inl (by omega))), h1 (2 * r) (by omega) (Or.inl rfl)]; simp [hc₁, show 2 * r ≠ 0 by omega]
          simp_rw [hpair] at hev; rw [Finset.sum_eq_single j] at hev
          · simpa using hev
          · intro k _ hkj; simp [hkj]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        let ψ : (Fin (2 * r) → ZMod 2) →ₗ[ZMod 2] ((Fin (4 * r + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
          ⟨⟨fun a => ∑ j : Fin (2 * r), a j • T (Pi.single ⟨offset + j.1, by omega⟩ 1), fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩,
           fun _ _ => by simp [Finset.smul_sum, smul_smul]⟩
        have hker : LinearMap.ker ψ = ⊥ := eq_bot_iff.mpr fun a ha => by rw [Submodule.mem_bot]; exact funext ((Fintype.linearIndependent_iff.mp hli) a ha)
        have hrg_le : LinearMap.range ψ ≤ LinearMap.range T := by
          rintro _ ⟨a, rfl⟩; change (∑ j : Fin (2 * r), a j • T (Pi.single ⟨offset + j.1, by omega⟩ 1)) ∈ LinearMap.range T
          exact Submodule.sum_mem (LinearMap.range T) fun j _ => Submodule.smul_mem (LinearMap.range T) (a j) ⟨Pi.single ⟨offset + j.1, by omega⟩ 1, rfl⟩
        have hrn := LinearMap.finrank_range_add_finrank_ker ψ; rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
        have := Submodule.finrank_mono hrg_le; omega
      rcases hc_ne with hc₁ | hc₂
      · exact hfrom_block (2 * r) (Or.inr ⟨rfl, (zmod2_eq_zero_or_one c₁).resolve_left hc₁⟩)
      · exact hfrom_block 0 (Or.inl ⟨rfl, (zmod2_eq_zero_or_one c₂).resolve_left hc₂⟩)
    omega

end FrontAQuotientDim

/-!
## Section 2: Front B — Unifying Track 35 Koszul Rigidity with Track 30 (`f2MatSq` `5/4 n²`, `d_mix`, `Pure_B`/`Pure_A`) & Track 23 Hybrid `(2, 2) + (1, 3)+` Circuits

We unify all three frontier engines:
1. **Unstructured `(2, 2)` Degree-4 Matrix Squaring `f2MatSq n`** at both the sharp `5/4 n²`
   off-diagonal rate (`offdiag_diagonal_extraction_beyond_nsq`) and the `7/6 n²` direct
   block-orthogonal rate (`coupled_diagonal_extraction_beyond_nsq`), across gate-count,
   quotient-dimension, and exact `t₄ ≤ 1` zero-cut regimes.
2. **Track 30 `d_mix = min(d_B, d_A)` upgrade** for unstructured `(2, 2)` degree-4 `MM_n`
   circuits via a subspace-relativized gate-count collapse engine and output-only cross-polar bridge.
3. **Track 30 `Pure_B`/`Pure_A` + unbounded-degree `(1, 3)+` affine-stepped unification** with
   **zero extra cuts** (upgrading affine-stepped `d₂` to `d_mix` under `IsDeg3ClosedOnGoodGates`).
4. **Full Hybrid `(2, 2)` Arbitrary-Rank + Unbounded-Degree `(1, 3)+` Affine-Stepped circuits**
   for both `MM_n` and `f2MatSq n`, absorbing arbitrarily many unbounded-degree affine-stepped gates
   into `d₂` with zero extra cut overhead via invertible lower-triangular wire replacement.
-/

section FrontBUnification

open Module

/-! ### 2.1 Unstructured `(2, 2)` Degree-4 Matrix Squaring `f2MatSq n` (`5/4 n²` & `7/6 n²`) -/

/-- Every output coordinate `(A * A) i j` of any circuit computing `f2MatSq n` is globally
`IsDegLe 2`, hence `IsDegLe 3`. -/
lemma f2MatSq_output_isDegLe3 {n : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n)) (i j : Fin n) :
    IsDegLe 3 (fun x : Fin (n * n) → ZMod 2 =>
      boolToZ2 (C.outputs (matIdx i j)).const +
        ∑ w : Fin (n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x) := by
  let eFlat := matRectFlattenEquivK (ZMod 2) n n
  have hfun : (fun x : Fin (n * n) → ZMod 2 =>
      boolToZ2 (C.outputs (matIdx i j)).const +
        ∑ w : Fin (n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x) =
      fun x => ∑ k : Fin n, (eFlat.symm x) i k * (eFlat.symm x) k j := by
    funext x
    have h1 := congrFun (hcomp (fun t => z2ToBool (x t))) (matIdx i j)
    have h2 : boolToZ2 (f2MatSq n (fun t => z2ToBool (x t)) (matIdx i j)) =
        (eFlat.symm x * eFlat.symm x) i j := by
      have hsq := boolToZ2_f2MatSq_flatten (eFlat.symm x) i j
      simpa only [eFlat, LinearEquiv.apply_symm_apply] using hsq
    rw [← Matrix.mul_apply, ← h2, ← h1]
    symm
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun t => z2ToBool (x t)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  rw [hfun]
  refine isDegLe_mono (by omega : 2 ≤ 3) (isDegLe_sum Finset.univ _ fun k _ => ?_)
  let L₁ : (Fin (n * n) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => (eFlat.symm x) i k
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
  let L₂ : (Fin (n * n) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => (eFlat.symm x) k j
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
  exact isDegLe_mul (isDegLe_linear 1 (le_refl 1) L₁) (isDegLe_linear 1 (le_refl 1) L₂)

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
    f2MMTensorRank c ≤ R := by
  classical
  let eFlat := matRectFlattenEquivK (ZMod 2) n n
  let U : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) := W.comap eFlat.toLinearMap
  have hdimU : finrank (ZMod 2) U = finrank (ZMod 2) W := by
    have hmap : U.map eFlat.toLinearMap = W := Submodule.map_comap_eq_self (by
      rw [LinearMap.range_eq_top.mpr eFlat.surjective]; exact le_top)
    rw [← hmap, eFlat.finrank_map_eq]
  have hcodimU : n * n - finrank (ZMod 2) U ≤ h := by rw [hdimU]; exact hcodimW
  obtain ⟨Φ₁, Φ₂, P, Q, hΦ₁U, hΦ₂U, hanti⟩ := hextract U hcodimU
  choose coeff hcoeff using hout_span
  refine mmRectTensorRank_le_of_decomp
    { U := fun r a b => G r ⟨eFlat (Φ₁ (Matrix.single a b (1 : ZMod 2))), hΦ₁U _⟩
      V := fun r c' d => H r ⟨eFlat (Φ₂ (Matrix.single c' d (1 : ZMod 2))), hΦ₂U _⟩
      W := fun r i j => ∑ p : Fin n, ∑ q : Fin n, P i p * coeff p q r * Q q j
      spec := fun i j a b c' d => by
        let E1 : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single a b 1
        let E2 : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single c' d 1
        let xW : W := ⟨eFlat (Φ₁ E1), hΦ₁U E1⟩
        let yW : W := ⟨eFlat (Φ₂ E2), hΦ₂U E2⟩
        have hpf_entry : ∀ p q : Fin n,
            polarForm (fun z : W => boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx p q))) xW yW =
              (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) p q := fun p q => by
          unfold polarForm
          have hadd : (xW + yW).1 = eFlat (Φ₁ E1 + Φ₂ E2) := by
            change eFlat (Φ₁ E1) + eFlat (Φ₂ E2) = eFlat (Φ₁ E1 + Φ₂ E2)
            exact (map_add eFlat _ _).symm
          have h0 : (0 : W).1 = eFlat 0 := (map_zero eFlat).symm
          dsimp only; rw [hadd, h0]
          change boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat (Φ₁ E1 + Φ₂ E2) k)) (matIdx p q)) +
            boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat (Φ₁ E1) k)) (matIdx p q)) +
            boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat (Φ₂ E2) k)) (matIdx p q)) +
            boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat 0 k)) (matIdx p q)) = _
          rw [boolToZ2_f2MatSq_flatten, boolToZ2_f2MatSq_flatten, boolToZ2_f2MatSq_flatten,
            boolToZ2_f2MatSq_flatten]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_zero, Matrix.add_apply, Matrix.zero_apply, add_zero]
          have hrearr : ∀ t11 t12 t21 t22 : ZMod 2,
              (t11 + t21 + (t12 + t22)) + t11 + t22 = t12 + t21 := fun t11 t12 t21 t22 => by
            calc (t11 + t21 + (t12 + t22)) + t11 + t22
                = (t11 + t11) + (t22 + t22) + (t12 + t21) := by ring
              _ = t12 + t21 := by simp [zmod2_add_self]
          exact hrearr _ _ _ _
        have hLHS : ∑ r : Fin R,
              G r xW * H r yW * (∑ p : Fin n, ∑ q : Fin n, P i p * coeff p q r * Q q j) =
            (P * (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) * Q) i j := by
          calc ∑ r : Fin R, G r xW * H r yW * (∑ p : Fin n, ∑ q : Fin n, P i p * coeff p q r * Q q j)
              = ∑ r : Fin R, ∑ p : Fin n, ∑ q : Fin n, P i p * (coeff p q r * (G r xW * H r yW)) * Q q j := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
            _ = ∑ p : Fin n, ∑ q : Fin n, P i p * (∑ r : Fin R, coeff p q r * (G r xW * H r yW)) * Q q j := by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
            _ = ∑ p : Fin n, ∑ q : Fin n, P i p * (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) p q * Q q j := by
                  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                  rw [← hcoeff p q xW yW, hpf_entry p q]
            _ = (P * (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) * Q) i j := by
                  rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm
        rw [hLHS, hanti E1 E2, Matrix.mul_apply]
        by_cases h : i = a ∧ b = c' ∧ d = j
        · rcases h with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single b]
          · simp [E1, E2, Matrix.single]
          · intro t _ ht; simp [E1, Matrix.single, ht.symm]
          · intro hm; exact absurd (Finset.mem_univ b) hm
        · simp only [h, ↓reduceIte]
          refine Finset.sum_eq_zero fun t _ => ?_
          by_cases h1 : a = i ∧ b = t
          · rcases h1 with ⟨rfl, rfl⟩
            have h2 : ¬ (c' = b ∧ d = j) := fun ⟨hcb, hdj⟩ => h ⟨rfl, hcb.symm, hdj⟩
            simp [E2, Matrix.single, h2]
          · simp [E1, Matrix.single, h1] }

/-- Private helper: connect ANY degree-3 collapse `(W₂, P')` to `f2MatSq n` via Track 23 peeling. -/
private lemma matsq_tensor_rank_of_deg3_collapse {n h c : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (W₂ : Submodule (ZMod 2) (Fin (n * n) → ZMod 2))
    (P' : MCProgram (n * n) C.mcSize)
    (hP'_deg3 : ∀ i : Fin (n * n + C.mcSize), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1))
    (hcodim_tot : n * n - finrank (ZMod 2) W₂ + degQuotDimOn P' 2 W₂ ≤ h)
    (helim : ∀ (c₀ : ZMod 2) (α : Fin (n * n + C.mcSize) → ZMod 2),
      IsDegLe 3 (fun x : Fin (n * n) → ZMod 2 => c₀ + ∑ j, α j * C.program.wireZ2 j x) →
      ∃ (c' : ZMod 2) (β : Fin (n * n + C.mcSize) → ZMod 2),
        ∀ x : W₂, c₀ + ∑ j, α j * C.program.wireZ2 j x.1 = c' + ∑ j, β j * P'.wireZ2 j x.1)
    (hextract : ∀ U : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)),
      n * n - finrank (ZMod 2) U ≤ h →
      ∃ (Φ₁ Φ₂ : Matrix (Fin c) (Fin c) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
        (P : Matrix (Fin c) (Fin n) (ZMod 2))
        (Q : Matrix (Fin n) (Fin c) (ZMod 2)),
        (∀ X, Φ₁ X ∈ U) ∧ (∀ Y, Φ₂ Y ∈ U) ∧
        (∀ X Y, P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y)) :
    f2MMTensorRank c ≤ 3150 * C.mcSize := by
  obtain ⟨W₃, hW₃_le, hW₃_codim, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling P' (degQuotDimOn P' 2 W₂) W₂ rfl hP'_deg3
  have hW₃_tot : n * n - finrank (ZMod 2) W₃ ≤ h := by
    have h1 : finrank (ZMod 2) W₂ ≤ n * n := by have := Submodule.finrank_le W₂; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₃ ≤ finrank (ZMod 2) W₂ := Submodule.finrank_mono hW₃_le
    omega
  refine separable_polarForm_matsq_outputs_tensor_rank_le W₃ hW₃_tot G H ?_ hextract
  intro i j
  have hout_eq : ∀ x : Fin (n * n) → ZMod 2,
      boolToZ2 (f2MatSq n (fun k => z2ToBool (x k)) (matIdx i j)) =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    have h1 := congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j); rw [← h1]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  obtain ⟨c', β, hβ_W₂⟩ := helim _ _ (f2MatSq_output_isDegLe3 C hcomp i j)
  choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w : Fin (n * n + C.mcSize), β w * wcoeff w r, fun x y => ?_⟩
  have hfun_W₃ : (fun z : W₃ => boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx i j))) =
      (fun _ : W₃ => c') + (fun z : W₃ => ∑ w : Fin (n * n + C.mcSize), β w * P'.wireZ2 w z.1) := by
    funext z; rw [hout_eq z.1]; exact hβ_W₂ ⟨z.1, hW₃_le z.2⟩
  rw [hfun_W₃, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w : Fin (n * n + C.mcSize), polarForm (fun z : W₃ => β w * P'.wireZ2 w z.1) x y
      = ∑ w : Fin (n * n + C.mcSize), β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) :=
        Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = ∑ r : Fin (3150 * C.mcSize), (∑ w : Fin (n * n + C.mcSize), β w * wcoeff w r) * (G r x * H r y) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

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
      3150 * C.mcSize := by
  obtain ⟨W₁, P', hW₁_codim, hP'_deg3, hP'_dim, helim⟩ :=
    unstructured_deg4_collapse_to_deg3_subspace C.program h22 hcnt
  exact matsq_tensor_rank_of_deg3_collapse C hcomp W₁ P' hP'_deg3 (by omega) helim
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)

/-- **`[FRONT B COMPANION — UNSTRUCTURED DEG-4 MATRIX SQUARING AT DIRECT 7/6 n²]`:** -/
theorem track36_unstructured_deg4_matsq_direct_7_6 {n t₄ : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄) :
    f2MMTensorRank (n / 2 - Nat.sqrt (3 * (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄) / 2)) ≤
      3150 * C.mcSize := by
  obtain ⟨W₁, P', hW₁_codim, hP'_deg3, hP'_dim, helim⟩ :=
    unstructured_deg4_collapse_to_deg3_subspace C.program h22 hcnt
  exact matsq_tensor_rank_of_deg3_collapse C hcomp W₁ P' hP'_deg3 (by omega) helim
    (fun U hU => coupled_diagonal_extraction_beyond_nsq U hU)

/-- **`[FRONT B HEADLINE 2 — QUOTIENT-DIMENSION degQuotDim 3 ≤ t₄ MATRIX SQUARING AT 5/4 n²]`:**
Arbitrarily many `(2, 2)` degree-4 gates spanning `degQuotDim C.program 3 ≤ t₄` dimensions mod `RM(3)`! -/
theorem track36_quotient_dim_deg4_matsq_quarter_nsq {n t₄ : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄) :
    f2MMTensorRank (n / 2 - Nat.sqrt (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤
      3150 * C.mcSize := by
  obtain ⟨W₂, P', d_diff, _, hd_le, _, hW₂_codim, hP'_deg3, hP'_dim, _, helim⟩ :=
    quotient_dim_deg4_collapse_to_deg3_subspace C.program ⊤ (isDeg3OrUnstructured22ProgramOn_top h22) hdim3
  rw [finrank_top, Module.finrank_fin_fun] at hW₂_codim
  change degQuotDimOn P' 2 W₂ ≤ degQuotDim C.program 2 - d_diff at hP'_dim
  change d_diff ≤ degQuotDim C.program 2 at hd_le
  refine matsq_tensor_rank_of_deg3_collapse C hcomp W₂ P' hP'_deg3 (by omega) ?_
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)
  intro c₀ α h3
  exact helim c₀ α (isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n) → ZMod 2)) => x.1) (fun _ _ => rfl) h3)

/-- **`[FRONT B HEADLINE 3 — EXACT deg4GateCount ≤ 1 ZERO-CUT MATRIX SQUARING AT 5/4 n²]`:**
Under `IsDeg3OrUnstructured22Program`, a single lone deg-4 gate (unrestricted rank) incurs **ZERO** extra cuts! -/
theorem track36_single_deg4_matsq_zero_cut {n : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ 1) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize := by
  obtain ⟨P', _, _, hP'_deg3, hP'_dim, helim⟩ :=
    single_high_deg_gate_zero_cut_collapse C.program (isDeg3ClosedOnGoodGates_of_unstructured22 h22) hcnt
  have hP'_deg3_top : ∀ i : Fin (n * n + C.mcSize),
      IsDegLe 3 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n) → ZMod 2)) => P'.wireZ2 i x.1) :=
    fun i => isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n) → ZMod 2)) => x.1) (fun _ _ => rfl) (hP'_deg3 i)
  refine matsq_tensor_rank_of_deg3_collapse C hcomp ⊤ P' hP'_deg3_top ?_ (fun c₀ α h3 => ?_)
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)
  · rw [finrank_top, Module.finrank_fin_fun, Nat.sub_self, zero_add]; exact hP'_dim
  · exact ⟨c₀, α, fun x => helim c₀ α h3 x.1⟩

/-! ### 2.2 Subspace-Relativized Gate-Count Collapse & Track 30 `d_mix` Upgrade for Degree-4 `MM_n` -/

open Classical in
/-- Number of gates of `P` failing `IsDegLe 3` on a subspace `V₀ ≤ 𝔽₂^N`. -/
noncomputable def deg4GateCountOn {N m : ℕ} (P : MCProgram N m)
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2)) : ℕ :=
  (Finset.univ.filter fun g : Fin m => ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1)).card

lemma deg4GateCountOn_top {N m : ℕ} (P : MCProgram N m) :
    deg4GateCountOn P ⊤ = deg4GateCount P := by
  classical
  unfold deg4GateCountOn deg4GateCount
  congr 1; ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h h3; exact h (isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => x.1) (fun _ _ => rfl) h3)
  · intro h h3; exact h (isDegLe_comp_add (fun x : Fin N → ZMod 2 => (⟨x, trivial⟩ : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)))) (fun _ _ => rfl) h3)

/-- Private kernel-friendly helper: completes `unstructured_deg4_collapse_to_deg3_subspace_on`
from an already-peeled `(Vstar, W₁, J, eJ, lamB, ctailB)` without exposing `let`-bound definitions. -/
private lemma unstructured_deg4_collapse_from_peeled {N m : ℕ} (P : MCProgram N m)
    (V₀ Vstar W₁ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hVstar_le : Vstar ≤ V₀) (hW₁_le_Vstar : W₁ ≤ Vstar)
    (L₁ L₂ : ∀ (g : ℕ), g < m → MCAffine (N + g))
    (hgate : ∀ (g : ℕ) (hg : g < m) (x : V₀), P.wireZ2 ⟨N + g, by omega⟩ x.1 =
      (boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
      (boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))
    (hbranch : ∀ (g : ℕ) (hg : g < m),
      (IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g, by omega⟩ x.1) ∧
       IsDegLe 3 (fun x : V₀ => boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
       IsDegLe 3 (fun x : V₀ => boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∨
      (IsDegLe 2 (fun x : V₀ => boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
       IsDegLe 2 (fun x : V₀ => boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)))
    (G₄ : Finset (Fin m)) (eG₄ : Fin G₄.card ↪o Fin m)
    (heG₄_mem : ∀ p, eG₄ p ∈ G₄) (heG₄_surj : ∀ b ∈ G₄, b ∈ Set.range eG₄)
    (hG₄_iff : ∀ g : Fin m, g ∈ G₄ ↔ ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1))
    (gateOfB : Fin (2 * G₄.card) → Fin m)
    (hgateOfB_mono : ∀ {κ₁ κ₂ : Fin (2 * G₄.card)}, κ₁ ≤ κ₂ → (gateOfB κ₁).1 ≤ (gateOfB κ₂).1)
    (opB : Fin (2 * G₄.card) → (Fin N → ZMod 2) → ZMod 2)
    (hopB_gate : ∀ κ x, opB κ x =
      if κ.1 % 2 = 0
      then boolToZ2 (L₁ (gateOfB κ).1 (gateOfB κ).isLt).const +
        ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₁ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
      else boolToZ2 (L₂ (gateOfB κ).1 (gateOfB κ).isLt).const +
        ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₂ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)
    (hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1))
    (Bop : Fin (2 * G₄.card) → Alt2FormOn V₀)
    (hBopRaw : ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y)
    (J : Finset (Fin (2 * G₄.card))) (eJ : Fin J.card ≃ J)
    (hωJ_rk : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict (Vstar.comap V₀.subtype)).bilin)))
    (lamB : Fin (2 * G₄.card) → Fin (2 * G₄.card) → ZMod 2)
    (hlamB_supp : ∀ κ a, lamB κ a ≠ 0 → a ∈ J ∧ a ≤ κ)
    (hlamB_eq : ∀ κ, ((Bop κ).restrict (Vstar.comap V₀.subtype)).bilin =
      ∑ a ∈ J, lamB κ a • ((Bop a).restrict (Vstar.comap V₀.subtype)).bilin)
    (ctailB : Fin (2 * G₄.card) → ZMod 2)
    (hopB_W₁ : ∀ κ (x : W₁), opB κ x.1 = ctailB κ + ∑ a ∈ J, lamB κ a * opB a x.1)
    (leftIdx rightIdx : Fin G₄.card → Fin (2 * G₄.card))
    (hgl_eq : ∀ p, gateOfB (leftIdx p) = eG₄ p)
    (hgr_eq : ∀ p, gateOfB (rightIdx p) = eG₄ p)
    (hB₄_mul : ∀ p (x : V₀), opB (leftIdx p) x.1 * opB (rightIdx p) x.1 = P.wireZ2 ⟨N + (eG₄ p).1, by omega⟩ x.1) :
    ∃ (P' : MCProgram N m),
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₁ => P'.wireZ2 i x.1)) ∧
      degQuotDimOn P' 2 W₁ ≤ degQuotDimOn P 2 V₀ ∧
      (∀ i : Fin (N + m),
        (∀ x : W₁, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₁, P'.wireZ2 i x.1 = 0)) ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : V₀ => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₁, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  have hW₁_le_V₀ : W₁ ≤ V₀ := le_trans hW₁_le_Vstar hVstar_le
  let cBasis : Fin m → Fin m → ZMod 2 := fun g b => if g = b ∧ b ∈ G₄ then 1 else 0
  let δ : Fin m → (Fin N → ZMod 2) → ZMod 2 := fun g x =>
    P.wireZ2 ⟨N + g.1, by omega⟩ x + ∑ b ∈ G₄, cBasis g b * P.wireZ2 ⟨N + b.1, by omega⟩ x
  have hδ_deg3_V₀ : ∀ g : Fin m, IsDegLe 3 (fun x : V₀ => δ g x.1) := fun g => by
    by_cases hg : g ∈ G₄
    · have h0 : (fun x : V₀ => δ g x.1) = fun _ => 0 := funext fun x => by
        dsimp only [δ]; rw [Finset.sum_eq_single g]
        · simp [cBasis, hg, zmod2_add_self]
        · intro b _ hbg; simp [cBasis, hbg.symm]
        · intro hm; exact absurd hg hm
      rw [h0]; exact isDegLe_const 3 0
    · have hfn : (fun x : V₀ => δ g x.1) = fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1 := funext fun x => by
        dsimp only [δ]
        have hs0 : ∑ b ∈ G₄, cBasis g b * P.wireZ2 ⟨N + b.1, by omega⟩ x.1 = 0 :=
          Finset.sum_eq_zero fun b hb => by
            have hne : g ≠ b := fun heq => hg (heq ▸ hb)
            simp [cBasis, hne]
        rw [hs0, add_zero]
      rw [hfn]; by_contra hnot3; exact hg ((hG₄_iff g).mpr hnot3)
  have hHeavy_iff : ∀ g : Fin m, g ∈ (∅ : Finset (Fin m)) ↔
      ¬ IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) ∧ g ∉ G₄ := fun g => by
    simp only [Finset.notMem_empty, false_iff, not_and, not_not]
    intro hnot3; exact (hG₄_iff g).mpr fun h3 =>
      hnot3 (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) h3)
  have hchron_elim := chronological_elim_heavy_and_basis P V₀ Vstar W₁ hVstar_le hW₁_le_V₀ L₁ L₂
    G₄ eG₄ heG₄_mem heG₄_surj cBasis
    (fun g b hne => by
      have hcond : g = b ∧ b ∈ G₄ := by by_contra hnc; exact hne (by simp [cBasis, hnc])
      exact ⟨hcond.2, hcond.1 ▸ le_refl b⟩)
    δ (fun _ _ => rfl) hδ_deg3_V₀ gateOfB hgateOfB_mono opB hopB_gate hopB_deg2 Bop hBopRaw J eJ hωJ_rk
    lamB hlamB_supp hlamB_eq ctailB hopB_W₁ leftIdx rightIdx hgl_eq hgr_eq hB₄_mul
    ∅ hHeavy_iff (fun g => absurd g.2 (Finset.notMem_empty _)) (fun g => absurd g.2 (Finset.notMem_empty _))
    (fun g => absurd g.2 (Finset.notMem_empty _)) (fun g => absurd g.2 (Finset.notMem_empty _))
  have hdeg3_ops : ∀ (g : ℕ) (hg : g < m),
      IsDegLe 3 (fun z : Vstar => P.wireZ2 ⟨N + g, by omega⟩ z.1) →
      IsDegLe 3 (fun z : Vstar => boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) ∧
      IsDegLe 3 (fun z : Vstar => boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := fun g hg _ => by
    rcases hbranch g hg with ⟨_, hu3, hv3⟩ | ⟨hu2, hv2⟩
    · exact ⟨isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hu3,
        isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hv3⟩
    · exact ⟨isDegLe_mono (by omega) (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hu2),
        isDegLe_mono (by omega) (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) hv2)⟩
  obtain ⟨P', hP'_good, hP'_bad, hP'_deg3, hP'_elim⟩ :=
    build_deg3_program_from_elim_on P V₀ Vstar W₁ hVstar_le hW₁_le_Vstar L₁ L₂ hgate hdeg3_ops hchron_elim
  have hdim_le : degQuotDimOn P' 2 W₁ ≤ degQuotDimOn P 2 V₀ := by
    let resLin : (V₀ → ZMod 2) →ₗ[ZMod 2] (W₁ → ZMod 2) :=
      { toFun := fun f x => f ⟨x.1, hW₁_le_V₀ x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hmap_sub : degLeSubmodule V₀ 2 ≤ (degLeSubmodule W₁ 2).comap resLin :=
      fun f hf => isDegLe_comp_add (fun x : W₁ => (⟨x.1, hW₁_le_V₀ x.2⟩ : V₀)) (fun _ _ => rfl) hf
    let qMap := Submodule.mapQ (degLeSubmodule V₀ 2) (degLeSubmodule W₁ 2) resLin hmap_sub
    have hsp_le : Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule W₁ 2) (fun x : W₁ => P'.wireZ2 i x.1)) ≤
        (Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule V₀ 2) (fun x : V₀ => P.wireZ2 i x.1))).map qMap := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
      by_cases h3 : IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1)
      · refine ⟨Submodule.Quotient.mk (p := degLeSubmodule V₀ 2) (fun x : V₀ => P.wireZ2 i x.1),
          Submodule.subset_span ⟨i, rfl⟩, ?_⟩
        exact congrArg (Submodule.Quotient.mk (p := degLeSubmodule W₁ 2)) (funext fun x => (hP'_good i h3 x).symm)
      · have hfn : (fun x : W₁ => P'.wireZ2 i x.1) = 0 := funext fun x => hP'_bad i h3 x
        dsimp only; rw [hfn, Submodule.Quotient.mk_zero]; exact Submodule.zero_mem _
    exact le_trans (Submodule.finrank_mono hsp_le) (Submodule.finrank_map_le qMap _)
  exact ⟨P', hP'_deg3, hdim_le,
    fun i => by by_cases h3 : IsDegLe 3 (fun z : Vstar => P.wireZ2 i z.1); · exact Or.inl (hP'_good i h3)
                · exact Or.inr (hP'_bad i h3),
    fun c₀ α h3 => hP'_elim c₀ α (isDegLe_comp_add (fun z : Vstar => (⟨z.1, hVstar_le z.2⟩ : V₀)) (fun _ _ => rfl) h3)⟩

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
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  choose L₁ L₂ hgate hbranch using h22
  have hG₄_ex : ∃ (G₄ : Finset (Fin m)), G₄.card ≤ t₄ ∧
      ∀ g : Fin m, g ∈ G₄ ↔ ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1) := by
    let S := Finset.univ.filter (fun g : Fin m => ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1))
    refine ⟨S, ?_, fun g => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]⟩
    have heq : S.card = deg4GateCountOn P V₀ := by
      unfold deg4GateCountOn
      exact Finset.card_bij (fun g _ => g)
        (fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩)
        (fun _ _ _ _ h => h)
        (fun g hg => ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩, rfl⟩)
    omega
  obtain ⟨G₄, hG₄_card, hG₄_iff⟩ := hG₄_ex
  have hG₄_deg2 : ∀ g ∈ G₄,
      IsDegLe 2 (fun x : V₀ => boolToZ2 (L₁ g.1 g.isLt).const + ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g.1 g.isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
      IsDegLe 2 (fun x : V₀ => boolToZ2 (L₂ g.1 g.isLt).const + ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g.1 g.isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) := fun g hg => by
    rcases hbranch g.1 g.isLt with ⟨h3, _, _⟩ | h2
    · exact absurd h3 ((hG₄_iff g).mp hg)
    · exact h2
  let eG₄ : Fin G₄.card ↪o Fin m := G₄.orderEmbOfFin rfl
  let gateOfB : Fin (2 * G₄.card) → Fin m := fun κ => eG₄ ⟨κ.1 / 2, by have := κ.isLt; omega⟩
  have hgateOfB_mem : ∀ κ, gateOfB κ ∈ G₄ := fun κ => G₄.orderEmbOfFin_mem rfl ⟨κ.1 / 2, by have := κ.isLt; omega⟩
  have hgateOfB_mono : ∀ {κ₁ κ₂ : Fin (2 * G₄.card)}, κ₁ ≤ κ₂ → (gateOfB κ₁).1 ≤ (gateOfB κ₂).1 := fun hle =>
    eG₄.monotone (show (⟨_ / 2, _⟩ : Fin G₄.card) ≤ ⟨_ / 2, _⟩ from Nat.div_le_div_right hle)
  let opB : Fin (2 * G₄.card) → (Fin N → ZMod 2) → ZMod 2 := fun κ x =>
    if κ.1 % 2 = 0
    then boolToZ2 (L₁ (gateOfB κ).1 (gateOfB κ).isLt).const + ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₁ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
    else boolToZ2 (L₂ (gateOfB κ).1 (gateOfB κ).isLt).const + ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₂ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  have hopB_deg2 : ∀ κ, IsDegLe 2 (fun x : V₀ => opB κ x.1) := fun κ => by
    by_cases h0 : κ.1 % 2 = 0
    · have hfn : (fun x : V₀ => opB κ x.1) =
          (fun x : V₀ => boolToZ2 (L₁ (gateOfB κ).1 (gateOfB κ).isLt).const +
            ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₁ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) :=
        funext fun x => by dsimp only [opB]; simp only [h0, ↓reduceIte]
      rw [hfn]; exact (hG₄_deg2 (gateOfB κ) (hgateOfB_mem κ)).1
    · have hfn : (fun x : V₀ => opB κ x.1) =
          (fun x : V₀ => boolToZ2 (L₂ (gateOfB κ).1 (gateOfB κ).isLt).const +
            ∑ j : Fin (N + (gateOfB κ).1), boolToZ2 ((L₂ (gateOfB κ).1 (gateOfB κ).isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) :=
        funext fun x => by dsimp only [opB]; simp only [h0, ↓reduceIte]
      rw [hfn]; exact (hG₄_deg2 (gateOfB κ) (hgateOfB_mem κ)).2
  have hBop_ex : ∃ (Bop : Fin (2 * G₄.card) → Alt2FormOn V₀),
      ∀ κ (x y : V₀), (Bop κ).bilin x y = polarForm (fun z : V₀ => opB κ z.1) x y := by
    choose BopRaw hBopRaw using fun κ => polarForm_bilinear (hopB_deg2 κ)
    exact ⟨fun κ => ⟨BopRaw κ, fun x => by rw [hBopRaw κ x x, polarForm_self]⟩, hBopRaw⟩
  obtain ⟨Bop, hBopRaw⟩ := hBop_ex
  obtain ⟨Vsub, Vstar, J, eJ, lamB, LtailB, ctailB, s₀, hs₀_le_k, hVstar_le, hVstar_dim, hVsub_eq_comap,
    hVstar_codim0, hVsub_mem, hωJ_rk0, hlamB_supp, hlamB_eq0, htailB⟩ :=
    peel_alt2_ops_on_subspace V₀ opB Bop hBopRaw 1 0
  let K_B : Submodule (ZMod 2) Vsub := ⨅ κ : Fin (2 * G₄.card), LinearMap.ker (LtailB κ)
  let W₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := (K_B.map Vsub.subtype).map V₀.subtype
  have hW₁_le_Vstar : W₁ ≤ Vstar := by rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩; exact hVsub_mem z
  have hW₁_codim : finrank (ZMod 2) V₀ - finrank (ZMod 2) W₁ ≤ 2 * t₄ ^ 2 + 3 * t₄ := by
    let eVS : Vsub ≃ₗ[ZMod 2] Vstar :=
      { toFun := fun z => ⟨z.1.1, hVsub_mem z⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun z => ⟨⟨z.1, hVstar_le z.2⟩, hVsub_eq_comap ▸ z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eVsub := eVS.trans (Module.finBasis (ZMod 2) Vstar).equivFun
    let Φ : (Fin (finrank (ZMod 2) Vstar) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * G₄.card) → ZMod 2) :=
      { toFun := fun v κ => LtailB κ (eVsub.symm v)
        map_add' := fun x y => funext fun κ => by rw [map_add, map_add]; rfl
        map_smul' := fun c x => funext fun κ => by rw [map_smul, map_smul]; rfl }
    have hker_le : (LinearMap.ker Φ).map eVsub.symm.toLinearMap ≤ K_B := by
      rintro _ ⟨v, hv, rfl⟩; dsimp only [K_B]; rw [Submodule.mem_iInf]; intro κ; exact congrFun hv κ
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [Module.finrank_fin_fun] at hrn
    have hrg : finrank (ZMod 2) (LinearMap.range Φ) ≤ 2 * G₄.card := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range Φ)
    have hmono := Submodule.finrank_mono hker_le
    rw [eVsub.symm.finrank_map_eq] at hmono
    have hW₁_dim : finrank (ZMod 2) W₁ = finrank (ZMod 2) K_B := by
      dsimp only [W₁]; rw [Submodule.finrank_map_subtype_eq V₀, Submodule.finrank_map_subtype_eq Vsub]
    have h1 := Submodule.finrank_mono hVstar_le
    have h2 : finrank (ZMod 2) K_B ≤ finrank (ZMod 2) Vstar := by rw [hVstar_dim]; exact Submodule.finrank_le K_B
    have hquad : s₀ * (s₀ + 1) / 2 ≤ 2 * t₄ ^ 2 + t₄ := by
      have hmul : s₀ * (s₀ + 1) ≤ (2 * t₄) * (2 * t₄ + 1) :=
        Nat.mul_le_mul (by omega) (show s₀ + 1 ≤ 2 * t₄ + 1 by omega)
      have hring : (2 * t₄) * (2 * t₄ + 1) = 2 * (2 * t₄ ^ 2 + t₄) := by ring
      omega
    rw [one_mul, zero_mul, add_zero] at hVstar_codim0
    rw [hW₁_dim]; omega
  have hωJ_rk : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict (Vstar.comap V₀.subtype)).bilin)) := fun c hc => by
    rw [hVsub_eq_comap]; have := hωJ_rk0 c hc; omega
  have hopB_W₁ : ∀ κ (x : W₁), opB κ x.1 = ctailB κ + ∑ a ∈ J, lamB κ a * opB a x.1 := fun κ x => by
    rcases x.2 with ⟨x₀, ⟨z, hz_K, hzx₀⟩, hx₀x⟩
    have hzx : z.1.1 = x.1 := by change V₀.subtype (Vsub.subtype z) = x.1; rw [hzx₀, hx₀x]
    have hKz : LtailB κ z = 0 := by
      have h : z ∈ (⨅ κ' : Fin (2 * G₄.card), LinearMap.ker (LtailB κ')) := hz_K
      rw [Submodule.mem_iInf] at h; exact h κ
    rw [← hzx, htailB κ z, hKz, zero_add]
  let leftIdx : Fin G₄.card → Fin (2 * G₄.card) := fun p => ⟨2 * p.1, by have := p.isLt; omega⟩
  let rightIdx : Fin G₄.card → Fin (2 * G₄.card) := fun p => ⟨2 * p.1 + 1, by have := p.isLt; omega⟩
  have hgl_eq : ∀ p : Fin G₄.card, gateOfB (leftIdx p) = eG₄ p := fun p =>
    congrArg eG₄ (Fin.ext (by dsimp only [leftIdx]; omega))
  have hgr_eq : ∀ p : Fin G₄.card, gateOfB (rightIdx p) = eG₄ p := fun p =>
    congrArg eG₄ (Fin.ext (by dsimp only [rightIdx]; omega))
  have hB₄_mul : ∀ p (x : V₀), opB (leftIdx p) x.1 * opB (rightIdx p) x.1 = P.wireZ2 ⟨N + (eG₄ p).1, by omega⟩ x.1 := fun p x => by
    have h1 : (leftIdx p).1 % 2 = 0 := by dsimp only [leftIdx]; omega
    have h2 : (rightIdx p).1 % 2 ≠ 0 := by dsimp only [rightIdx]; omega
    have hL : ∀ g₁ g₂ : Fin m, g₁ = g₂ →
        (boolToZ2 (L₁ g₁.1 g₁.isLt).const + ∑ j : Fin (N + g₁.1), boolToZ2 ((L₁ g₁.1 g₁.isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) =
        (boolToZ2 (L₁ g₂.1 g₂.isLt).const + ∑ j : Fin (N + g₂.1), boolToZ2 ((L₁ g₂.1 g₂.isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) := by
      rintro _ _ rfl; rfl
    have hR : ∀ g₁ g₂ : Fin m, g₁ = g₂ →
        (boolToZ2 (L₂ g₁.1 g₁.isLt).const + ∑ j : Fin (N + g₁.1), boolToZ2 ((L₂ g₁.1 g₁.isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) =
        (boolToZ2 (L₂ g₂.1 g₂.isLt).const + ∑ j : Fin (N + g₂.1), boolToZ2 ((L₂ g₂.1 g₂.isLt).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) := by
      rintro _ _ rfl; rfl
    dsimp only [opB]; simp only [h1, h2, ↓reduceIte]
    rw [hL _ _ (hgl_eq p), hR _ _ (hgr_eq p), ← hgate (eG₄ p).1 (eG₄ p).isLt x]
  obtain ⟨P', hP'_deg3, hdim_le, hP'_eq0, hP'_elim⟩ :=
    unstructured_deg4_collapse_from_peeled P V₀ Vstar W₁ hVstar_le hW₁_le_Vstar L₁ L₂ hgate hbranch
      G₄ eG₄ (fun p => G₄.orderEmbOfFin_mem rfl p)
      (fun b hb => by rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin G₄ rfl] at hb; exact hb)
      hG₄_iff gateOfB hgateOfB_mono opB (fun _ _ => rfl) hopB_deg2 Bop hBopRaw J eJ hωJ_rk
      lamB hlamB_supp (fun κ => by rw [hVsub_eq_comap]; exact hlamB_eq0 κ) ctailB hopB_W₁
      leftIdx rightIdx hgl_eq hgr_eq hB₄_mul
  exact ⟨W₁, P', le_trans hW₁_le_Vstar hVstar_le, hW₁_codim, hP'_deg3, hdim_le, hP'_eq0, hP'_elim⟩

/-- Shared monotonicity of quotient span dimensions under wire-identity/zero replacement on `W ≤ V`. -/
private lemma quotSpanDim_le_of_eq_or_zero {N m : ℕ} (P P' : MCProgram N m)
    {W V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hle : W ≤ V)
    (QV : Submodule (ZMod 2) (V → ZMod 2)) (QW : Submodule (ZMod 2) (W → ZMod 2))
    (hres : ∀ f ∈ QV, (fun x : W => f ⟨x.1, hle x.2⟩) ∈ QW)
    (heq0 : ∀ i : Fin (N + m), (∀ x : W, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W, P'.wireZ2 i x.1 = 0)) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) => Submodule.Quotient.mk (p := QW) (fun x : W => P'.wireZ2 i x.1))) ≤
    finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) => Submodule.Quotient.mk (p := QV) (fun x : V => P.wireZ2 i x.1))) := by
  let resLin : (V → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2) := ⟨⟨fun f x => f ⟨x.1, hle x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let qMap := Submodule.mapQ QV QW resLin fun f hf => hres f hf
  refine le_trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_)) (Submodule.finrank_map_le qMap _)
  rintro _ ⟨i, rfl⟩
  rcases heq0 i with hEq | h0
  · exact ⟨Submodule.Quotient.mk (p := QV) (fun x : V => P.wireZ2 i x.1), Submodule.subset_span ⟨i, rfl⟩,
      congrArg (Submodule.Quotient.mk (p := QW)) (funext fun x => (hEq x).symm)⟩
  · have hfn : (fun x : W => P'.wireZ2 i x.1) = 0 := funext h0
    dsimp only; rw [hfn, Submodule.Quotient.mk_zero]; exact Submodule.zero_mem _

private lemma mixedCubicSpanDimOnB_le_of_eq_or_zero {n m : ℕ} (P P' : MCProgram (n * n + n * n) m)
    {W V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)} (hle : W ≤ V)
    (heq0 : ∀ i : Fin (n * n + n * n + m), (∀ x : W, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W, P'.wireZ2 i x.1 = 0)) :
    mixedCubicSpanDimOnB P' W ≤ mixedCubicSpanDimOnB P V :=
  quotSpanDim_le_of_eq_or_zero P P' hle (deg2PureBSubmodule V) (deg2PureBSubmodule W) (fun f hf => by
    rcases Submodule.mem_sup.mp hf with ⟨q, hq, hB, ⟨h, hh⟩, rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_left (isDegLe_comp_add (fun x : W => (⟨x.1, hle x.2⟩ : V)) (fun _ _ => rfl) hq))
      (Submodule.mem_sup_right ⟨h, fun x => hh ⟨x.1, hle x.2⟩⟩)) heq0

private lemma mixedCubicSpanDimOnA_le_of_eq_or_zero {n m : ℕ} (P P' : MCProgram (n * n + n * n) m)
    {W V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)} (hle : W ≤ V)
    (heq0 : ∀ i : Fin (n * n + n * n + m), (∀ x : W, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W, P'.wireZ2 i x.1 = 0)) :
    mixedCubicSpanDimOnA P' W ≤ mixedCubicSpanDimOnA P V :=
  quotSpanDim_le_of_eq_or_zero P P' hle (deg2PureASubmodule V) (deg2PureASubmodule W) (fun f hf => by
    rcases Submodule.mem_sup.mp hf with ⟨q, hq, hA, ⟨h, hh⟩, rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_left (isDegLe_comp_add (fun x : W => (⟨x.1, hle x.2⟩ : V)) (fun _ _ => rfl) hq))
      (Submodule.mem_sup_right ⟨h, fun x => hh ⟨x.1, hle x.2⟩⟩)) heq0

/-- Unified output-only cross-polar tensor-rank extraction for both `B`-anchored and `A`-anchored
coupled embeddings of `MM_c` inside a subspace `W ≤ 𝔽₂^{2n²}`. -/
private lemma mm_tensor_rank_of_output_cross_polar {n c R : ℕ}
    (W : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (ΦA ΦB : Matrix (Fin c) (Fin c) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (P : Matrix (Fin c) (Fin n) (ZMod 2)) (Q : Matrix (Fin n) (Fin c) (ZMod 2))
    (hEx : ∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y)
    (p₁ p₂ : Matrix (Fin c) (Fin c) (ZMod 2) → W)
    (hpf_entry : ∀ (u t : Fin n) X Y,
      polarForm (fun z : W => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) u t)
        (p₁ X) (p₂ Y) = (ΦA X * ΦB Y) u t)
    (G H : Fin R → Matrix (Fin c) (Fin c) (ZMod 2) → ZMod 2)
    (hout_pf : ∀ i j : Fin n, ∃ coeff : Fin R → ZMod 2,
      ∀ X Y, polarForm (fun z : W => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j)
        (p₁ X) (p₂ Y) = ∑ r : Fin R, coeff r * (G r X * H r Y)) :
    f2MMTensorRank c ≤ R := by
  classical
  choose outCoeff hout using hout_pf
  exact mmRectTensorRank_le_of_decomp
    { U := fun r a b => G r (Matrix.single a b 1)
      V := fun r c' d => H r (Matrix.single c' d 1)
      W := fun r i j => ∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j
      spec := fun i j a b c' d => by
        let X : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single a b 1
        let Y : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single c' d 1
        have hLHS : ∑ r : Fin R, G r X * H r Y *
              (∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j) =
            (P * (ΦA X * ΦB Y) * Q) i j := by
          calc ∑ r : Fin R, G r X * H r Y * (∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j)
              = ∑ u : Fin n, ∑ t : Fin n, P i u * (∑ r : Fin R, outCoeff u t r * (G r X * H r Y)) * Q t j := by
                  simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by ring
            _ = ∑ u : Fin n, ∑ t : Fin n, P i u * (ΦA X * ΦB Y) u t * Q t j := by
                  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
                  rw [← hout u t X Y, hpf_entry u t X Y]
            _ = (P * (ΦA X * ΦB Y) * Q) i j := by
                  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
        rw [hLHS, hEx X Y, Matrix.mul_apply]
        by_cases hcond : i = a ∧ b = c' ∧ d = j
        · rcases hcond with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single b]
          · simp [X, Y, Matrix.single]
          · intro r _ hrb; simp [X, Y, Matrix.single, hrb.symm]
          · intro hm; exact absurd (Finset.mem_univ b) hm
        · simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ => ?_
          simp only [X, Y, Matrix.single, Matrix.of_apply]
          by_cases h1 : a = i ∧ b = r
          · by_cases h2 : c' = r ∧ d = j
            · exact absurd ⟨h1.1.symm, h1.2.trans h2.1.symm, h2.2⟩ hcond
            · simp [h2]
          · simp [h1] }

/-- Private helper: connect ANY wire-identity/zero degree-3 collapse `(W₂, P')` to Track 30's
two-sided `d_mix = min(d_B, d_A)` bound `f2MMTensorRank (n - √(d_mix + codim_W₂)) ≤ 3150 * mcSize`! -/
private lemma mm_tensor_rank_of_deg3_collapse_dmix {n h_extra : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (W₂ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) (P' : MCProgram (n * n + n * n) C.mcSize)
    (hW₂_codim : (n * n + n * n) - finrank (ZMod 2) W₂ ≤ h_extra)
    (hP'_deg3 : ∀ i : Fin (n * n + n * n + C.mcSize), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1))
    (hP'_eq0 : ∀ i : Fin (n * n + n * n + C.mcSize),
      (∀ x : W₂, P'.wireZ2 i x.1 = C.program.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0))
    (helim : ∀ (c₀ : ZMod 2) (α : Fin (n * n + n * n + C.mcSize) → ZMod 2),
      IsDegLe 3 (fun x : Fin (n * n + n * n) → ZMod 2 => c₀ + ∑ j, α j * C.program.wireZ2 j x) →
      ∃ (c' : ZMod 2) (β : Fin (n * n + n * n + C.mcSize) → ZMod 2),
        ∀ x : W₂, c₀ + ∑ j, α j * C.program.wireZ2 j x.1 = c' + ∑ j, β j * P'.wireZ2 j x.1) :
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program + h_extra)) ≤ 3150 * C.mcSize := by
  let N := n * n + n * n
  have hdeg3_gate : ∀ g : Fin C.mcSize, ∃ L₁ L₂ : MCAffine (N + g.1),
      (∀ x : W₂, P'.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
        (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P'.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P'.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      IsDegLe 3 (fun x : W₂ => P'.wireZ2 ⟨N + g.1, by omega⟩ x.1) ∧
      IsDegLe 3 (fun x : W₂ => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P'.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
      IsDegLe 3 (fun x : W₂ => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P'.wireZ2 ⟨j.1, by omega⟩ x.1) := fun g => by
    obtain ⟨L₁, L₂, hgate⟩ := mcProgram_gate_wire_eq_mul P' g.1 g.isLt
    exact ⟨L₁, L₂, fun x => hgate x.1, hP'_deg3 ⟨N + g.1, by omega⟩,
      isDegLe_add (isDegLe_const 3 _) (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hP'_deg3 ⟨j.1, by omega⟩)),
      isDegLe_add (isDegLe_const 3 _) (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hP'_deg3 ⟨j.1, by omega⟩))⟩
  have hout_eq : ∀ (i j : Fin n) (x : Fin N → ZMod 2),
      (((packMatPair n).symm x).1 * ((packMatPair n).symm x).2) i j =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (N + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun i j x => by
    have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm x).1 ((packMatPair n).symm x).2 i j
    rw [LinearEquiv.apply_symm_apply] at h1; rw [← h1]
    have h2 := congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j); rw [← h2]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]; rfl
  have hWmat_dim : ∀ W₃ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2),
      finrank (ZMod 2) (W₃.comap (packMatPair n).toLinearMap) = finrank (ZMod 2) W₃ := fun W₃ => by
    have heq : (W₃.comap (packMatPair n).toLinearMap).map (packMatPair n).toLinearMap = W₃ := by
      ext z; simp only [Submodule.mem_map, Submodule.mem_comap]
      exact ⟨fun ⟨p, hp, hpz⟩ => hpz ▸ hp, fun hz => ⟨(packMatPair n).symm z, by simpa using hz, by simp⟩⟩
    conv_rhs => rw [← heq]
    rw [(packMatPair n).finrank_map_eq]
  have hout_lift : ∀ {c : ℕ} (W₃ : Submodule (ZMod 2) (Fin N → ZMod 2)) (_ : W₃ ≤ W₂)
      (p₁ p₂ : Matrix (Fin c) (Fin c) (ZMod 2) → W₃)
      (G H : Fin (3150 * C.mcSize) → Matrix (Fin c) (Fin c) (ZMod 2) → ZMod 2),
      (∀ w : Fin (N + C.mcSize), ∃ coeff : Fin (3150 * C.mcSize) → ZMod 2,
        ∀ X Y, polarForm (fun z : W₃ => P'.wireZ2 w z.1) (p₁ X) (p₂ Y) = ∑ r, coeff r * (G r X * H r Y)) →
      ∀ i j : Fin n, ∃ coeff : Fin (3150 * C.mcSize) → ZMod 2,
        ∀ X Y, polarForm (fun z : W₃ => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) (p₁ X) (p₂ Y) =
          ∑ r, coeff r * (G r X * H r Y) := fun W₃ hle p₁ p₂ G H hsp i j => by
    obtain ⟨c', β, hβ_W₂⟩ := helim _ _ (f2MM_output_isDegLe3 C hcomp i j)
    choose wcoeff hwcoeff using hsp
    refine ⟨fun r => ∑ w : Fin (N + C.mcSize), β w * wcoeff w r, fun X Y => ?_⟩
    have hfun : (fun z : W₃ => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) =
        (fun _ : W₃ => c') + (fun z : W₃ => ∑ w : Fin (N + C.mcSize), β w * P'.wireZ2 w z.1) :=
      funext fun z => by rw [hout_eq i j z.1]; exact hβ_W₂ ⟨z.1, hle z.2⟩
    rw [hfun, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
    calc ∑ w : Fin (N + C.mcSize), polarForm (fun z : W₃ => β w * P'.wireZ2 w z.1) (p₁ X) (p₂ Y)
        = ∑ w : Fin (N + C.mcSize), β w * ∑ r, wcoeff w r * (G r X * H r Y) :=
          Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w X Y]
      _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
  have hN_eq : N = n * n + n * n := rfl
  have hW₂_le_N : finrank (ZMod 2) W₂ ≤ N := by have := Submodule.finrank_le W₂; rwa [Module.finrank_fin_fun] at this
  unfold d_mix
  rcases le_total (mixedCubicSpanDimB C.program) (mixedCubicSpanDimA C.program) with hle | hle
  · rw [min_eq_left hle]
    obtain ⟨W₃, hW₃_le, hW₃_codim, hsplit⟩ :=
      deg3_pureB_coset_dickson_peeling P' (mixedCubicSpanDimOnB P' W₂) W₂ rfl (fun g => Or.inr (Or.inr (hdeg3_gate g)))
    have hdimB_le : mixedCubicSpanDimOnB P' W₂ ≤ mixedCubicSpanDimB C.program :=
      mixedCubicSpanDimOnB_le_of_eq_or_zero C.program P' le_top hP'_eq0
    have hW₃_le_W₂ := Submodule.finrank_mono hW₃_le
    let Wmat := W₃.comap (packMatPair n).toLinearMap
    have hcodim_mat : n * n + n * n - finrank (ZMod 2) Wmat ≤ mixedCubicSpanDimB C.program + h_extra := by rw [hWmat_dim W₃]; omega
    obtain ⟨ΦA, ΦB, Λ_ex, P, Q, hMem, hEx⟩ := polarized_sharp_square_extraction Wmat hcodim_mat
    obtain ⟨W_A, W_B, Λ_rn, hsum_rn, hWA_iff, hWB_iff, hΛ_rn⟩ := polarized_rank_nullity_split_canonical Wmat
    rw [hWmat_dim W₃] at hsum_rn
    have hWA_mem : ∀ A ∈ W_A, packMatPair n (A, 0) ∈ W₃ := fun A hA => (hWA_iff A).mp hA
    have hWB_mem : ∀ B ∈ W_B, packMatPair n (Λ_rn B, B) ∈ W₃ := fun B hB => hΛ_rn B hB
    obtain ⟨G, H, hspan⟩ := hsplit W_A W_B Λ_rn hsum_rn hWA_mem hWB_mem
    have hΦA_in : ∀ X, ΦA X ∈ W_A := fun X => (hWA_iff (ΦA X)).mpr (by simpa [map_zero] using hMem X 0)
    have hΦB_in : ∀ Y, ΦB Y ∈ W_B := fun Y => (hWB_iff (ΦB Y)).mpr ⟨Λ_ex (ΦB Y), by simpa [map_zero] using hMem 0 Y⟩
    let p₁ : Matrix (Fin _) (Fin _) (ZMod 2) → W₃ := fun X => ⟨packMatPair n (ΦA X, 0), hWA_mem _ (hΦA_in X)⟩
    let p₂ : Matrix (Fin _) (Fin _) (ZMod 2) → W₃ := fun Y => ⟨packMatPair n (Λ_rn (ΦB Y), ΦB Y), hWB_mem _ (hΦB_in Y)⟩
    refine mm_tensor_rank_of_output_cross_polar W₃ ΦA ΦB P Q hEx p₁ p₂ (fun u t X Y => ?_)
      (fun r X => G r ⟨ΦA X, hΦA_in X⟩) (fun r Y => H r ⟨ΦB Y, hΦB_in Y⟩)
      (hout_lift W₃ hW₃_le p₁ p₂ _ _ fun w => by obtain ⟨c, hc⟩ := hspan w; exact ⟨c, fun X Y => hc ⟨ΦA X, hΦA_in X⟩ ⟨ΦB Y, hΦB_in Y⟩⟩)
    have hadd : (p₁ X + p₂ Y).1 = packMatPair n (ΦA X + Λ_rn (ΦB Y), ΦB Y) := by
      change packMatPair n (ΦA X, 0) + packMatPair n (Λ_rn (ΦB Y), ΦB Y) = _; rw [← map_add]; simp
    have h0 : ((0 : W₃).1) = packMatPair n (0, 0) := (map_zero _).symm
    dsimp only [polarForm, p₁, p₂]; rw [hadd, h0]
    simp only [LinearEquiv.symm_apply_apply, Matrix.add_mul, Matrix.mul_zero, Matrix.add_apply, Matrix.zero_apply, add_zero]
    rw [add_assoc, zmod2_add_self, add_zero]
  · rw [min_eq_right hle]
    obtain ⟨W₃, hW₃_le, hW₃_codim, hsplit⟩ :=
      deg3_pureA_coset_dickson_peeling P' (mixedCubicSpanDimOnA P' W₂) W₂ rfl (fun g => Or.inr (Or.inr (hdeg3_gate g)))
    have hdimA_le : mixedCubicSpanDimOnA P' W₂ ≤ mixedCubicSpanDimA C.program :=
      mixedCubicSpanDimOnA_le_of_eq_or_zero C.program P' le_top hP'_eq0
    have hW₃_le_W₂ := Submodule.finrank_mono hW₃_le
    let Wmat := W₃.comap (packMatPair n).toLinearMap
    have hcodim_mat : n * n + n * n - finrank (ZMod 2) Wmat ≤ mixedCubicSpanDimA C.program + h_extra := by rw [hWmat_dim W₃]; omega
    obtain ⟨ΦA, ΦB, Λ_ex', P, Q, hMemA, hMemB, hEx⟩ := polarized_sharp_square_extraction_A Wmat hcodim_mat
    obtain ⟨W_A', W_B', Λ_rn', hsum_rn, hWA_iff, hWB_iff, hΛ_rn'⟩ := polarized_rank_nullity_split_canonical_A Wmat
    rw [hWmat_dim W₃] at hsum_rn
    have hWA_mem : ∀ A ∈ W_A', packMatPair n (A, Λ_rn' A) ∈ W₃ := fun A hA => hΛ_rn' A hA
    have hWB_mem : ∀ B ∈ W_B', packMatPair n (0, B) ∈ W₃ := fun B hB => (hWB_iff B).mp hB
    obtain ⟨G, H, hspan⟩ := hsplit W_A' W_B' Λ_rn' hsum_rn hWA_mem hWB_mem
    have hΦA_in : ∀ X, ΦA X ∈ W_A' := fun X => (hWA_iff (ΦA X)).mpr ⟨Λ_ex' (ΦA X), hMemA X⟩
    have hΦB_in : ∀ Y, ΦB Y ∈ W_B' := fun Y => (hWB_iff (ΦB Y)).mpr (hMemB Y)
    let p₁ : Matrix (Fin _) (Fin _) (ZMod 2) → W₃ := fun X => ⟨packMatPair n (ΦA X, Λ_rn' (ΦA X)), hWA_mem _ (hΦA_in X)⟩
    let p₂ : Matrix (Fin _) (Fin _) (ZMod 2) → W₃ := fun Y => ⟨packMatPair n (0, ΦB Y), hWB_mem _ (hΦB_in Y)⟩
    refine mm_tensor_rank_of_output_cross_polar W₃ ΦA ΦB P Q hEx p₁ p₂ (fun u t X Y => ?_)
      (fun r X => G r ⟨ΦA X, hΦA_in X⟩) (fun r Y => H r ⟨ΦB Y, hΦB_in Y⟩)
      (hout_lift W₃ hW₃_le p₁ p₂ _ _ fun w => by obtain ⟨c, hc⟩ := hspan w; exact ⟨c, fun X Y => hc ⟨ΦA X, hΦA_in X⟩ ⟨ΦB Y, hΦB_in Y⟩⟩)
    have hadd : (p₁ X + p₂ Y).1 = packMatPair n (ΦA X, Λ_rn' (ΦA X) + ΦB Y) := by
      change packMatPair n (ΦA X, Λ_rn' (ΦA X)) + packMatPair n (0, ΦB Y) = _; rw [← map_add]; simp
    have h0 : ((0 : W₃).1) = packMatPair n (0, 0) := (map_zero _).symm
    dsimp only [polarForm, p₁, p₂]; rw [hadd, h0]
    simp only [LinearEquiv.symm_apply_apply, Matrix.mul_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.add_apply, Matrix.zero_apply, add_zero]
    calc (ΦA X * Λ_rn' (ΦA X)) u t + (ΦA X * ΦB Y) u t + (ΦA X * Λ_rn' (ΦA X)) u t
        = (ΦA X * ΦB Y) u t + ((ΦA X * Λ_rn' (ΦA X)) u t + (ΦA X * Λ_rn' (ΦA X)) u t) := by ring
      _ = (ΦA X * ΦB Y) u t := by rw [zmod2_add_self, add_zero]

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
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program + 2 * t₄ ^ 2 + 3 * t₄)) ≤ 3150 * C.mcSize := by
  have hcnt_top : deg4GateCountOn C.program ⊤ ≤ t₄ := by rw [deg4GateCountOn_top]; exact hcnt
  obtain ⟨W₁, P', _, hW₁_codim, hP'_deg3, _, hP'_eq0, helim⟩ :=
    unstructured_deg4_collapse_to_deg3_subspace_on C.program ⊤ (isDeg3OrUnstructured22ProgramOn_top h22) hcnt_top
  rw [finrank_top, Module.finrank_fin_fun] at hW₁_codim
  have hbound : d_mix C.program + 2 * t₄ ^ 2 + 3 * t₄ = d_mix C.program + (2 * t₄ ^ 2 + 3 * t₄) := by ring
  rw [hbound]
  refine mm_tensor_rank_of_deg3_collapse_dmix C hcomp W₁ P' hW₁_codim hP'_deg3 hP'_eq0 ?_
  intro c₀ α h3
  exact helim c₀ α (isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => x.1) (fun _ _ => rfl) h3)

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
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program + 4 * t₄ ^ 2 + 8 * t₄)) ≤ 3150 * C.mcSize := by
  obtain ⟨W₂, P', d_diff, _, _, hqs0, hW₂_codim, hP'_deg3, _, hP'_eq0, helim⟩ :=
    quotient_dim_deg4_collapse_to_deg3_subspace C.program ⊤ (isDeg3OrUnstructured22ProgramOn_top h22) hdim3
  have hd0 : d_diff = 0 := hqs0 hqs
  rw [hd0, mul_zero, add_zero, finrank_top, Module.finrank_fin_fun] at hW₂_codim
  have hbound : d_mix C.program + 4 * t₄ ^ 2 + 8 * t₄ = d_mix C.program + (4 * t₄ ^ 2 + 8 * t₄) := by ring
  rw [hbound]
  refine mm_tensor_rank_of_deg3_collapse_dmix C hcomp W₂ P' hW₂_codim hP'_deg3 hP'_eq0 ?_
  intro c₀ α h3
  exact helim c₀ α (isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => x.1) (fun _ _ => rfl) h3)

/-! ### 2.3 Track 30 `Pure_B`/`Pure_A` + Track 23 Unbounded-Degree `(1, 3)+` Affine-Stepped (`ZERO` Extra Cuts!) -/

/-- Any bilinear form `B : U →ₗ V →ₗ 𝔽₂` vanishing on `ker ℓU × ker ℓV` has separable rank `≤ 2`. -/
lemma bilinear_vanish_codim1_rank_le_two {U V : Type*}
    [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup V] [Module (ZMod 2) V]
    (B : U →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (ℓU : U →ₗ[ZMod 2] ZMod 2) (ℓV : V →ₗ[ZMod 2] ZMod 2)
    (hvan : ∀ u v, ℓU u = 0 → ℓV v = 0 → B u v = 0) :
    ∃ (G₁ G₂ : U → ZMod 2) (H₁ H₂ : V → ZMod 2),
      ∀ u v, B u v = G₁ u * H₁ v + G₂ u * H₂ v := by
  by_cases hU0 : ∀ u, ℓU u = 0
  · by_cases hV0 : ∀ v, ℓV v = 0
    · exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun u v => by rw [hvan u v (hU0 u) (hV0 v)]; ring⟩
    · push Not at hV0; obtain ⟨v₀, hv₀⟩ := hV0
      have hv1 : ℓV v₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hv₀
      refine ⟨fun u => B u v₀, fun _ => 0, fun v => ℓV v, fun _ => 0, fun u v => ?_⟩
      have hv' : ℓV (v + ℓV v • v₀) = 0 := by rw [map_add, map_smul, smul_eq_mul, hv1, mul_one, zmod2_add_self]
      have h0 := hvan u (v + ℓV v • v₀) (hU0 u) hv'
      rw [map_add, map_smul, smul_eq_mul] at h0
      have hsum : B u v = ℓV v * B u v₀ := by
        calc B u v = (B u v + ℓV v * B u v₀) + ℓV v * B u v₀ := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = ℓV v * B u v₀ := by rw [h0, zero_add]
      rw [hsum]; ring
  · push Not at hU0; obtain ⟨u₀, hu₀⟩ := hU0
    have hu1 : ℓU u₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hu₀
    by_cases hV0 : ∀ v, ℓV v = 0
    · refine ⟨fun u => ℓU u, fun _ => 0, fun v => B u₀ v, fun _ => 0, fun u v => ?_⟩
      have hu' : ℓU (u + ℓU u • u₀) = 0 := by rw [map_add, map_smul, smul_eq_mul, hu1, mul_one, zmod2_add_self]
      have h0 := hvan (u + ℓU u • u₀) v hu' (hV0 v)
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h0
      have hsum : B u v = ℓU u * B u₀ v := by
        calc B u v = (B u v + ℓU u * B u₀ v) + ℓU u * B u₀ v := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = ℓU u * B u₀ v := by rw [h0, zero_add]
      rw [hsum]; ring
    · push Not at hV0; obtain ⟨v₀, hv₀⟩ := hV0
      have hv1 : ℓV v₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hv₀
      refine ⟨fun u => ℓU u, fun u => B u v₀ + ℓU u * B u₀ v₀, fun v => B u₀ v, fun v => ℓV v, fun u v => ?_⟩
      have hu' : ℓU (u + ℓU u • u₀) = 0 := by rw [map_add, map_smul, smul_eq_mul, hu1, mul_one, zmod2_add_self]
      have hv' : ℓV (v + ℓV v • v₀) = 0 := by rw [map_add, map_smul, smul_eq_mul, hv1, mul_one, zmod2_add_self]
      have h0 := hvan (u + ℓU u • u₀) (v + ℓV v • v₀) hu' hv'
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h0
      have hrearr : ∀ a b c d : ZMod 2, a + b + (c + d) = 0 → a = b + c + d := fun a b c d h => by
        calc a = (a + b + (c + d)) + (b + c + d) := by
              calc a = a + (b + b) + (c + c) + (d + d) := by simp [zmod2_add_self]
                _ = (a + b + (c + d)) + (b + c + d) := by ring
          _ = b + c + d := by rw [h, zero_add]
      have hB : B u v = ℓU u * B u₀ v + (ℓV v * B u v₀ + ℓU u * (ℓV v * B u₀ v₀)) := by
        have h0' : B u v + ℓU u * B u₀ v + (ℓV v * B u v₀ + ℓU u * (ℓV v * B u₀ v₀)) = 0 := by
          calc B u v + ℓU u * B u₀ v + (ℓV v * B u v₀ + ℓU u * (ℓV v * B u₀ v₀))
              = B u v + ℓU u * B u₀ v + ℓV v * (B u v₀ + ℓU u * B u₀ v₀) := by ring
            _ = 0 := h0
        have := hrearr _ _ _ _ h0'; rw [this]; ring
      rw [hB]; ring

private lemma lin_mul_in_deg2Pure_core {V U₁ U₂ : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup U₁] [Module (ZMod 2) U₁] [AddCommGroup U₂] [Module (ZMod 2) U₂]
    (p₁ : U₁ →ₗ[ZMod 2] V) (p₂ : U₂ →ₗ[ZMod 2] V)
    {q h f : V → ZMod 2} (hq : IsDegLe 2 q) (hpf0 : ∀ u v, polarForm h (p₁ u) (p₂ v) = 0)
    (hf_sum : f = q + h) (L : V →ₗ[ZMod 2] ZMod 2) (v : V → ZMod 2) (hf_eq : ∀ z : V, f z = L z * v z) :
    ∃ (G : Fin 2 → U₁ → ZMod 2) (H : Fin 2 → U₂ → ZMod 2), ∀ u w, polarForm f (p₁ u) (p₂ w) = ∑ r : Fin 2, G r u * H r w := by
  obtain ⟨Bq, hBq⟩ := polarForm_bilinear hq
  let B_12 : U₁ →ₗ[ZMod 2] U₂ →ₗ[ZMod 2] ZMod 2 :=
    ⟨⟨fun u => (Bq (p₁ u)).comp p₂, fun _ _ => LinearMap.ext fun _ => by simp [map_add]⟩,
      fun _ _ => LinearMap.ext fun _ => by simp [map_smul]⟩
  have hB_eq : ∀ u w, B_12 u w = polarForm f (p₁ u) (p₂ w) := fun u w => by
    change Bq (p₁ u) (p₂ w) = _; rw [hf_sum, polarForm_add_fn, hBq, hpf0 u w, add_zero]
  obtain ⟨G₁, G₂, H₁, H₂, hGH⟩ := bilinear_vanish_codim1_rank_le_two B_12 (L.comp p₁) (L.comp p₂) fun u w hu hw => by
    rw [hB_eq]; unfold polarForm
    have hu' : L (p₁ u) = 0 := hu; have hw' : L (p₂ w) = 0 := hw
    have h1 : L (p₁ u + p₂ w) = 0 := by rw [map_add, hu', hw', add_zero]
    rw [hf_eq, hf_eq, hf_eq, hf_eq, h1, hu', hw', map_zero]; ring
  exact ⟨![G₁, G₂], ![H₁, H₂], fun u w => by rw [← hB_eq u w, hGH u w, Fin.sum_univ_two]; rfl⟩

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
        ∑ r : Fin 2, G r A * H r B := by
  rcases Submodule.mem_sup.mp hf_mem with ⟨q, hq, hB, hhB, rfl⟩
  let pA : W_A →ₗ[ZMod 2] V :=
    ⟨⟨fun A => ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩,
      fun _ _ => Subtype.ext (by change packMatPair n (_ + _, 0) = packMatPair n (_, 0) + packMatPair n (_, 0); rw [← map_add]; simp)⟩,
      fun c _ => Subtype.ext (by change packMatPair n (c • _, 0) = c • packMatPair n (_, 0); rw [← map_smul]; simp)⟩
  let pB : W_B →ₗ[ZMod 2] V :=
    ⟨⟨fun B => ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩,
      fun _ _ => Subtype.ext (by change packMatPair n (Λ (_ + _), _ + _) = packMatPair n (_, _) + packMatPair n (_, _); rw [← map_add]; exact congrArg (packMatPair n) (Prod.ext (map_add Λ _ _) rfl))⟩,
      fun c _ => Subtype.ext (by change packMatPair n (Λ (c • _), c • _) = c • packMatPair n (_, _); rw [← map_smul]; exact congrArg (packMatPair n) (Prod.ext (map_smul Λ c _) rfl))⟩
  exact lin_mul_in_deg2Pure_core pA pB hq (fun A B => pureB_cross_polar_zero V Λ hhB (hWA A.1 A.2) (hWB B.1 B.2)) rfl L v hf_eq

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
        ∑ r : Fin 2, G r A * H r B := by
  rcases Submodule.mem_sup.mp hf_mem with ⟨q, hq, hA, hhA, rfl⟩
  let pA : W_A →ₗ[ZMod 2] V :=
    ⟨⟨fun A => ⟨packMatPair n (A.1, Λ' A.1), hWA A.1 A.2⟩,
      fun _ _ => Subtype.ext (by change packMatPair n (_ + _, Λ' (_ + _)) = packMatPair n (_, _) + packMatPair n (_, _); rw [← map_add]; exact congrArg (packMatPair n) (Prod.ext rfl (map_add Λ' _ _)))⟩,
      fun c _ => Subtype.ext (by change packMatPair n (c • _, Λ' (c • _)) = c • packMatPair n (_, _); rw [← map_smul]; exact congrArg (packMatPair n) (Prod.ext rfl (map_smul Λ' c _)))⟩
  let pB : W_B →ₗ[ZMod 2] V :=
    ⟨⟨fun B => ⟨packMatPair n (0, B.1), hWB B.1 B.2⟩,
      fun _ _ => Subtype.ext (by change packMatPair n (0, _ + _) = packMatPair n (0, _) + packMatPair n (0, _); rw [← map_add]; simp)⟩,
      fun c _ => Subtype.ext (by change packMatPair n (0, c • _) = c • packMatPair n (0, _); rw [← map_smul]; simp)⟩
  exact lin_mul_in_deg2Pure_core pA pB hq (fun A B => pureA_cross_polar_zero V Λ' hhA (hWA A.1 A.2) (hWB B.1 B.2)) rfl L v hf_eq

/-- Unified `B`-side gate class combining Track 30's `IsDeg3OrPureBPrepOn` (arbitrary-degree pure-`B`,
`Aff · Pure_B`, and deg-3 closed gates) with Track 23's unbounded-degree `(1, 3)+` affine-stepped gates! -/
def IsDeg3OrPureBOrAffineSteppedOn {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) : Prop :=
  ∀ g : Fin m,
    IsPureB V (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∨
    (∃ u v : V → ZMod 2,
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 = u x * v x) ∧
      IsDegLe 1 u ∧ IsPureB V v) ∨
    (∃ L₁ L₂ : MCAffine (n * n + n * n + g.1),
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 =
        (boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      ((IsDegLe 3 (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∧
        IsDegLe 3 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
        IsDegLe 3 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∨
       (IsDegLe 1 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∨
        IsDegLe 1 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))))

/-- Global `B`-side unified class `IsDeg3OrPureBOrAffineStepped`. -/
def IsDeg3OrPureBOrAffineStepped {n m : ℕ} (P : MCProgram (n * n + n * n) m) : Prop :=
  IsDeg3OrPureBOrAffineSteppedOn P ⊤

/-- Symmetric `A`-side unified gate class combining `Pure_A`, `Aff · Pure_A`, deg-3, and affine-stepped. -/
def IsDeg3OrPureAOrAffineSteppedOn {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) : Prop :=
  ∀ g : Fin m,
    IsPureA V (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∨
    (∃ u v : V → ZMod 2,
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 = u x * v x) ∧
      IsDegLe 1 u ∧ IsPureA V v) ∨
    (∃ L₁ L₂ : MCAffine (n * n + n * n + g.1),
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 =
        (boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      ((IsDegLe 3 (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∧
        IsDegLe 3 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
        IsDegLe 3 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∨
       (IsDegLe 1 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∨
        IsDegLe 1 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))))

/-- Global `A`-side unified class `IsDeg3OrPureAOrAffineStepped`. -/
def IsDeg3OrPureAOrAffineStepped {n m : ℕ} (P : MCProgram (n * n + n * n) m) : Prop :=
  IsDeg3OrPureAOrAffineSteppedOn P ⊤

private lemma pad_separable_3150 {α β : Type*} {k : ℕ} (hk : k ≤ 3150)
    (u : Fin k → α → ZMod 2) (v : Fin k → β → ZMod 2) :
    ∃ (G : Fin 3150 → α → ZMod 2) (H : Fin 3150 → β → ZMod 2),
      ∀ x y, ∑ r : Fin 3150, G r x * H r y = ∑ j : Fin k, u j x * v j y := by
  let G : Fin 3150 → α → ZMod 2 := fun r x => if h : r.1 < k then u ⟨r.1, h⟩ x else 0
  let H : Fin 3150 → β → ZMod 2 := fun r y => if h : r.1 < k then v ⟨r.1, h⟩ y else 0
  refine ⟨G, H, fun x y => ?_⟩
  calc ∑ r : Fin 3150, G r x * H r y
      = ∑ r ∈ Finset.univ.filter (fun r : Fin 3150 => r.1 < k), G r x * H r y := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => by
          have hn : ¬ r.1 < k := by simpa using hr
          simp [G, hn]
    _ = ∑ j : Fin k, u j x * v j y := by
        refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.isLt hk⟩, by simp [j.isLt], Fin.ext rfl⟩)
          (fun r hr => by have hlt : r.1 < k := (Finset.mem_filter.mp hr).2; simp [G, H, hlt])

/-- Shared inductive assembly of a `3150 * m` separable cross-polar span from per-gate choices. -/
private lemma cross_polar_assemble_3150_span {N m : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) {α β : Type*} (pA : α → V) (pB : β → V)
    (hgate_choice : ∀ g : Fin m,
      (∃ (Gg : Fin 3150 → α → ZMod 2) (Hg : Fin 3150 → β → ZMod 2),
        ∀ A B, polarForm (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) (pA A) (pB B) =
          ∑ q : Fin 3150, Gg q A * Hg q B) ∨
      (∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2)
        (Gg : Fin 3150 → α → ZMod 2) (Hg : Fin 3150 → β → ZMod 2),
        (∀ x : V, P.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
        (∀ A B, polarForm (fun z : V =>
          ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
          ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b))
          (pA A) (pB B) = ∑ q : Fin 3150, Gg q A * Hg q B))) :
    ∃ (G : Fin (3150 * m) → α → ZMod 2) (H : Fin (3150 * m) → β → ZMod 2),
      ∀ w : Fin (N + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
        ∀ A B, polarForm (fun z : V => P.wireZ2 w z.1) (pA A) (pB B) =
          ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
  classical
  have hpack : ∀ g : Fin m, ∃ (Gg : Fin 3150 → α → ZMod 2) (Hg : Fin 3150 → β → ZMod 2),
      (∀ A B, polarForm (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) (pA A) (pB B) =
        ∑ q : Fin 3150, Gg q A * Hg q B) ∨
      (∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2),
        (∀ x : V, P.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
        (∀ A B, polarForm (fun z : V =>
          ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
          ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b))
          (pA A) (pB B) = ∑ q : Fin 3150, Gg q A * Hg q B)) := fun g => by
    rcases hgate_choice g with ⟨Gg, Hg, hdir⟩ | ⟨L₁, L₂, a, b, Gg, Hg, hgt, hpf⟩
    · exact ⟨Gg, Hg, Or.inl hdir⟩
    · exact ⟨Gg, Hg, Or.inr ⟨L₁, L₂, a, b, hgt, hpf⟩⟩
  choose Gg Hg hspec using hpack
  let eIdx : Fin 3150 × Fin m ≃ Fin (3150 * m) := finProdFinEquiv
  let G : Fin (3150 * m) → α → ZMod 2 := fun r => Gg (eIdx.symm r).2 (eIdx.symm r).1
  let H : Fin (3150 * m) → β → ZMod 2 := fun r => Hg (eIdx.symm r).2 (eIdx.symm r).1
  refine ⟨G, H, ?_⟩
  have hwire : ∀ idx : ℕ, (hidx : idx < N + m) → ∃ coeff : Fin (3150 * m) → ZMod 2,
      ∀ A B, polarForm (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) (pA A) (pB B) =
        ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx
        by_cases hin : idx < N
        · refine ⟨fun _ => 0, fun A B => ?_⟩
          have hlin : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) = fun z => (coordLin ⟨idx, hin⟩).comp V.subtype z :=
            funext fun z => mcProgram_input_wire_eq P ⟨idx, hin⟩ z.1
          rw [hlin, polarForm_linear]; simp
        · let g : Fin m := ⟨idx - N, by omega⟩
          have hg_eq : N + g.1 = idx := by dsimp only [g]; omega
          let c_f : Fin (3150 * m) → ZMod 2 := fun r => if (eIdx.symm r).2 = g then 1 else 0
          have hcf_sum : ∀ A B, ∑ r : Fin (3150 * m), c_f r * (G r A * H r B) = ∑ q : Fin 3150, Gg g q A * Hg g q B := by
            intro A B; rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_eq_single g]
            · simp [c_f, G, H]
            · intro g' _ hne; simp [c_f, hne]
            · intro hm; exact absurd (Finset.mem_univ g) hm
          rcases hspec g with hdir | ⟨L₁, L₂, a, b, hgt, hpf⟩
          · refine ⟨c_f, fun A B => ?_⟩
            have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
            rw [hidx_eq, hdir A B, ← hcf_sum A B]
          · choose cprev hcprev using fun j : Fin (N + g.1) => ih j.1 (by omega) (by omega)
            let c_u : Fin (3150 * m) → ZMod 2 := fun r => ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * cprev j r
            let c_v : Fin (3150 * m) → ZMod 2 := fun r => ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * cprev j r
            refine ⟨fun r => c_f r + b * c_u r + a * c_v r, fun A B => ?_⟩
            let u_g : V → ZMod 2 := fun z => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            let v_g : V → ZMod 2 := fun z => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            let f_g : V → ZMod 2 := fun z => (u_g z + a) * (v_g z + b)
            have hpf_lin : ∀ (M : MCAffine (N + g.1)),
                polarForm (fun z : V => boolToZ2 M.const + ∑ j : Fin (N + g.1), boolToZ2 (M.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) (pA A) (pB B) =
                  ∑ r : Fin (3150 * m), (∑ j : Fin (N + g.1), boolToZ2 (M.mask j) * cprev j r) * (G r A * H r B) := fun M => by
              have hsp : (fun z : V => boolToZ2 M.const + ∑ j : Fin (N + g.1), boolToZ2 (M.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) =
                  (fun _ => boolToZ2 M.const) + (fun z => ∑ j : Fin (N + g.1), boolToZ2 (M.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
              rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
              calc ∑ j : Fin (N + g.1), polarForm (fun z : V => boolToZ2 (M.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) (pA A) (pB B)
                  = ∑ j : Fin (N + g.1), boolToZ2 (M.mask j) * ∑ r : Fin (3150 * m), cprev j r * (G r A * H r B) :=
                    Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j A B]
                _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
            have hw_eq : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                ((f_g + fun z => b * u_g z) + fun z => a * v_g z) + fun _ => a * b := by
              funext z; have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
              rw [hidx_eq, hgt z]; simp only [Pi.add_apply, f_g, u_g, v_g]
              have hrearr : ∀ x y : ZMod 2, x * y = ((x + a) * (y + b) + b * x + a * y) + a * b := fun x y => by
                calc x * y = x * y + (b * x + b * x) + (a * y + a * y) + (a * b + a * b) := by simp [zmod2_add_self]
                  _ = ((x + a) * (y + b) + b * x + a * y) + a * b := by ring
              exact hrearr _ _
            rw [hw_eq, polarForm_add_fn, polarForm_const, add_zero, polarForm_add_fn, polarForm_add_fn,
              polarForm_smul_fn, polarForm_smul_fn, hpf A B, ← hcf_sum A B, hpf_lin L₁, hpf_lin L₂]
            dsimp only [c_u, c_v]
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => by ring
  exact fun w => hwire w.1 w.isLt

/-- Shared affine wire-combination membership in `span(wires)` modulo any submodule `Q` containing constants. -/
private lemma shifted_gate_mem_wire_quot_span {N m : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (Q : Submodule (ZMod 2) (V → ZMod 2))
    (hconst : ∀ c : ZMod 2, (fun _ : V => c) ∈ Q)
    (g : Fin m) (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2)
    (hgate : ∀ x : V, P.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
      (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
      (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) :
    Submodule.Quotient.mk (p := Q) (fun z : V =>
      ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
      ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b)) ∈
      Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := Q) (fun x : V => P.wireZ2 i x.1)) := by
  let c0 : ZMod 2 := b * boolToZ2 L₁.const + a * boolToZ2 L₂.const + a * b
  have hfn : (fun z : V =>
      ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
      ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b)) =
      (fun _ : V => c0) + (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) +
      (∑ j : Fin (N + g.1), (b * boolToZ2 (L₁.mask j) + a * boolToZ2 (L₂.mask j)) •
        (fun z : V => P.wireZ2 ⟨j.1, by omega⟩ z.1)) := by
    funext z; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hgate z]
    have hsum : (∑ j : Fin (N + g.1), (b * boolToZ2 (L₁.mask j) + a * boolToZ2 (L₂.mask j)) * P.wireZ2 ⟨j.1, by omega⟩ z.1) =
        b * (∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) +
        a * (∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]; dsimp only [c0]; ring
  rw [hfn, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add]
  have hc0 : Submodule.Quotient.mk (p := Q) (fun _ : V => c0) = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr (hconst c0)
  rw [hc0, zero_add]
  refine Submodule.add_mem _ (Submodule.subset_span ⟨⟨N + g.1, by omega⟩, rfl⟩) ?_
  change Q.mkQ (∑ j : Fin (N + g.1), _) ∈ _; rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, by omega⟩, rfl⟩)

open Classical in
/-- Shared peeling core for `deg3_pureB_affine_stepped_peeling` and `deg3_pureA_affine_stepped_peeling`:
handles the entire strong induction, `(1, 3)+` affine-stepped 1-cut peel, and quarter-weight dichotomy once. -/
private lemma deg3_pure_affine_stepped_peeling_core {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (Q : ∀ V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2), Submodule (ZMod 2) (V → ZMod 2))
    (dQ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2) → ℕ)
    (hQ_deg2 : ∀ (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) (f : V → ZMod 2), IsDegLe 2 f → f ∈ Q V)
    (hdrop_span : ∀ {V₁ V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)} (hle : V₁ ≤ V)
      (f : V → ZMod 2),
      Submodule.Quotient.mk (p := Q V) f ∈ Submodule.span (ZMod 2)
        (Set.range fun i : Fin (n * n + n * n + m) => Submodule.Quotient.mk (p := Q V) (fun x : V => P.wireZ2 i x.1)) →
      f ∉ Q V → (fun x : V₁ => f (Submodule.inclusion hle x)) ∈ Q V₁ → dQ V₁ + 1 ≤ dQ V)
    (IsGoodOn : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2) → Prop)
    (hGood_mono : ∀ {V₁ V}, V₁ ≤ V → IsGoodOn V → IsGoodOn V₁)
    (Params : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2) → Type)
    (α β : ∀ V, Params V → Type)
    (pA : ∀ V (π : Params V), α V π → V) (pB : ∀ V (π : Params V), β V π → V)
    (hgate_handle : ∀ V (π : Params V), IsGoodOn V → ∀ g : Fin m,
      (∃ (Gg : Fin 3150 → α V π → ZMod 2) (Hg : Fin 3150 → β V π → ZMod 2),
        ∀ A B, polarForm (fun z : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ z.1) (pA V π A) (pB V π B) =
          ∑ q : Fin 3150, Gg q A * Hg q B) ∨
      ∃ L₁ L₂ : MCAffine (n * n + n * n + g.1),
        (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 =
          (boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
          (boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
        ((IsDegLe 3 (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∧
          IsDegLe 3 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
          IsDegLe 3 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∨
         (IsDegLe 1 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∨
          IsDegLe 1 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))))
    (hcoset : ∀ V (π : Params V) (f : V → ZMod 2), f ∈ Q V → 4 * wtZ2 f ≤ Fintype.card V →
      ∃ (G : Fin 2 → α V π → ZMod 2) (H : Fin 2 → β V π → ZMod 2),
        ∀ A B, polarForm f (pA V π A) (pB V π B) = ∑ r : Fin 2, G r A * H r B)
    (hlin_mul : ∀ V (π : Params V) (f : V → ZMod 2) (L : V →ₗ[ZMod 2] ZMod 2) (v : V → ZMod 2),
      (∀ z, f z = L z * v z) → f ∈ Q V →
      ∃ (G : Fin 2 → α V π → ZMod 2) (H : Fin 2 → β V π → ZMod 2),
        ∀ A B, polarForm f (pA V π A) (pB V π B) = ∑ r : Fin 2, G r A * H r B) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)),
      dQ V = k → IsGoodOn V →
      ∃ W ≤ V, finrank (ZMod 2) V - finrank (ZMod 2) W ≤ k ∧
        ∀ (π : Params W),
          ∃ (G : Fin (3150 * m) → α W π → ZMod 2) (H : Fin (3150 * m) → β W π → ZMod 2),
            ∀ w : Fin (n * n + n * n + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ A B, polarForm (fun z : W => P.wireZ2 w z.1) (pA W π A) (pB W π B) =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro V hk hgood
      by_cases hcut : ∃ V₁ ≤ V, finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 ∧ dQ V₁ + 1 ≤ dQ V
      · obtain ⟨V₁, hle1, hcod1, hdrop⟩ := hcut
        obtain ⟨W, hleW, hcodW, hsp⟩ := ih (dQ V₁) (by omega) V₁ rfl (hGood_mono hle1 hgood)
        have h1 := Submodule.finrank_mono hle1; have h2 := Submodule.finrank_mono hleW
        exact ⟨W, le_trans hleW hle1, by omega, hsp⟩
      · refine ⟨V, le_refl V, by omega, fun π => ?_⟩
        classical
        let N := n * n + n * n
        let eV : V ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) V) → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun
        refine cross_polar_assemble_3150_span P V (pA V π) (pB V π) fun g => ?_
        rcases hgate_handle V π hgood g with hdir | ⟨L₁, L₂, hgt, hbr⟩
        · exact Or.inl hdir
        · rcases hbr with ⟨hw3, hu3, hv3⟩ | haff
          · let u : V → ZMod 2 := fun z => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            let v : V → ZMod 2 := fun z => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            obtain ⟨a, b, hwt'⟩ := exists_quarter_weight_fiber (fun t => u (eV.symm t)) (fun t => v (eV.symm t))
            let f : V → ZMod 2 := fun z => (u z + a) * (v z + b)
            let f' : (Fin (finrank (ZMod 2) V) → ZMod 2) → ZMod 2 := fun t => (u (eV.symm t) + a) * (v (eV.symm t) + b)
            have hf_eq_f' : ∀ z : V, f z = f' (eV z) := fun z => by dsimp only [f, f']; rw [eV.symm_apply_apply]
            have hwt_V : 4 * wtZ2 f ≤ Fintype.card V := by
              have hcard_eq : Fintype.card V = 2 ^ finrank (ZMod 2) V := by rw [Fintype.card_congr eV.toEquiv, card_fin_fun_zmod2]
              have hwt_eq : wtZ2 f = wtZ2 f' := Finset.card_bij (fun z _ => eV z)
                (fun z hz => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; rwa [← hf_eq_f' z])
                (fun _ _ _ _ h => eV.injective h)
                (fun t ht => ⟨eV.symm t, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; rwa [hf_eq_f', eV.apply_symm_apply], eV.apply_symm_apply t⟩)
              rw [hwt_eq, hcard_eq]; exact hwt'
            by_cases hf_in : f ∈ Q V
            · obtain ⟨G2, H2, hGH2⟩ := hcoset V π f hf_in hwt_V
              obtain ⟨Gg, Hg, hpad⟩ := pad_separable_3150 (by omega : 2 ≤ 3150) G2 H2
              exact Or.inr ⟨L₁, L₂, a, b, Gg, Hg, hgt, fun A B => by rw [hpad A B, hGH2 A B]⟩
            · have hf_deg3 : IsDegLe 3 f := by
                have hfn : f = fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b := funext fun z => by
                  dsimp only [f]; rw [hgt z]; change (u z + a) * (v z + b) = u z * v z + b * u z + a * v z + a * b; ring
                rw [hfn]; exact isDegLe_add (isDegLe_add (isDegLe_add hw3 (isDegLe_smul b hu3)) (isDegLe_smul a hv3)) (isDegLe_const 3 _)
              rcases rm3_quarter_weight_dichotomy (isDegLe_comp_add eV.symm (fun x y => map_add eV.symm x y) hf_deg3) hwt' with ⟨L', hL'⟩ | ⟨G', H', hGH'⟩
              · exfalso; apply hcut
                let L_V : V →ₗ[ZMod 2] ZMod 2 := L'.comp eV.toLinearMap
                let V₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := (LinearMap.ker L_V).map V.subtype
                have hle : V₁ ≤ V := by rintro _ ⟨z, _, rfl⟩; exact z.2
                have hcod1 : finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 := by
                  have hdim : finrank (ZMod 2) V₁ = finrank (ZMod 2) (LinearMap.ker L_V) :=
                    Submodule.finrank_map_subtype_eq V (LinearMap.ker L_V)
                  have hrn := LinearMap.finrank_range_add_finrank_ker L_V
                  have hrg : finrank (ZMod 2) (LinearMap.range L_V) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range L_V); rwa [Module.finrank_self] at this
                  omega
                have hf_V1 : (fun x : V₁ => f (Submodule.inclusion hle x)) ∈ Q V₁ := by
                  refine hQ_deg2 V₁ _ ?_
                  let φ : V₁ →ₗ[ZMod 2] LinearMap.ker L' :=
                    { toFun := fun x => ⟨eV (Submodule.inclusion hle x), by
                        rcases x.2 with ⟨z, hz, hzx⟩; have : Submodule.inclusion hle x = z := Subtype.ext hzx.symm; rw [this]; exact hz⟩
                      map_add' := fun _ _ => Subtype.ext (by simp [map_add])
                      map_smul' := fun _ _ => Subtype.ext (by simp [map_smul]) }
                  exact isDegLe_comp_add φ (fun x y => map_add φ x y) hL' (fun z => hf_eq_f' (Submodule.inclusion hle z))
                have hf_mem := shifted_gate_mem_wire_quot_span P V (Q V) (fun c => hQ_deg2 V _ (isDegLe_const 2 c)) g L₁ L₂ a b hgt
                exact ⟨V₁, hle, hcod1, hdrop_span hle f hf_mem hf_in hf_V1⟩
              · exact Or.inr ⟨L₁, L₂, a, b, fun q A => G' q (eV (pA V π A)), fun q B => H' q (eV (pB V π B)), hgt, fun A B => by
                  have hp : polarForm f (pA V π A) (pB V π B) = polarForm f' (eV (pA V π A)) (eV (pB V π B)) := by
                    unfold polarForm; simp only [hf_eq_f', map_add, map_zero]
                  rw [hp, hGH']⟩
          · have hsw : ∃ (M₁ M₂ : MCAffine (N + g.1)),
                (∀ x : V, P.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
                  (boolToZ2 M₁.const + ∑ j : Fin (N + g.1), boolToZ2 (M₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
                  (boolToZ2 M₂.const + ∑ j : Fin (N + g.1), boolToZ2 (M₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
                IsDegLe 1 (fun x : V => boolToZ2 M₁.const + ∑ j : Fin (N + g.1), boolToZ2 (M₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) :=
              haff.elim (fun hu1 => ⟨L₁, L₂, hgt, hu1⟩) (fun hv1 => ⟨L₂, L₁, fun x => by rw [hgt x, mul_comm], hv1⟩)
            obtain ⟨M₁, M₂, hmgt, hm1⟩ := hsw
            obtain ⟨L, c, hLc⟩ := (isDegLe_one_iff_affine _).mp hm1
            let v : V → ZMod 2 := fun z => boolToZ2 M₂.const + ∑ j : Fin (N + g.1), boolToZ2 (M₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            let f : V → ZMod 2 := fun z => ((boolToZ2 M₁.const + ∑ j : Fin (N + g.1), boolToZ2 (M₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + c) * (v z + 0)
            have hf_Lv : ∀ z : V, f z = L z * v z := fun z => by dsimp only [f]; rw [hLc z, add_assoc, zmod2_add_self, add_zero, add_zero]
            by_cases hf_in : f ∈ Q V
            · obtain ⟨G2, H2, hGH2⟩ := hlin_mul V π f L v hf_Lv hf_in
              obtain ⟨Gg, Hg, hpad⟩ := pad_separable_3150 (by omega : 2 ≤ 3150) G2 H2
              exact Or.inr ⟨M₁, M₂, c, 0, Gg, Hg, hmgt, fun A B => by rw [hpad A B, hGH2 A B]⟩
            · exfalso; apply hcut
              let V₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := (LinearMap.ker L).map V.subtype
              have hle : V₁ ≤ V := by rintro _ ⟨z, _, rfl⟩; exact z.2
              have hcod1 : finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 := by
                have hdim : finrank (ZMod 2) V₁ = finrank (ZMod 2) (LinearMap.ker L) :=
                  Submodule.finrank_map_subtype_eq V (LinearMap.ker L)
                have hrn := LinearMap.finrank_range_add_finrank_ker L
                have hrg : finrank (ZMod 2) (LinearMap.range L) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range L); rwa [Module.finrank_self] at this
                omega
              have hf_V1 : (fun x : V₁ => f (Submodule.inclusion hle x)) ∈ Q V₁ := by
                refine hQ_deg2 V₁ _ ?_
                have h0 : (fun x : V₁ => f (Submodule.inclusion hle x)) = fun _ => 0 := funext fun x => by
                  rw [hf_Lv]; rcases x.2 with ⟨z, hz, hzx⟩; have : Submodule.inclusion hle x = z := Subtype.ext hzx.symm; rw [this, hz, zero_mul]
                rw [h0]; exact isDegLe_const 2 0
              have hf_mem := shifted_gate_mem_wire_quot_span P V (Q V) (fun c' => hQ_deg2 V _ (isDegLe_const 2 c')) g M₁ M₂ c 0 hmgt
              exact ⟨V₁, hle, hcod1, hdrop_span hle f hf_mem hf_in hf_V1⟩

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
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
  let ParamsB (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) :=
    { t : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) ×
          Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) ×
          (Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)) //
      finrank (ZMod 2) t.1 + finrank (ZMod 2) t.2.1 = finrank (ZMod 2) V ∧
      (∀ A ∈ t.1, packMatPair n (A, 0) ∈ V) ∧ (∀ B ∈ t.2.1, packMatPair n (t.2.2 B, B) ∈ V) }
  intro k V hk hprep
  classical
  obtain ⟨W, hleW, hcodW, hsp⟩ := deg3_pure_affine_stepped_peeling_core P
    deg2PureBSubmodule (mixedCubicSpanDimOnB P) (fun _ _ h2 => Submodule.mem_sup_left h2)
    (fun hle f hm hn h1 => mixedCubicSpanDimOnB_strict_drop_span P hle f hm hn h1)
    (IsDeg3OrPureBOrAffineSteppedOn P)
    (fun hle h g => by
      rcases h g with ⟨f, hf⟩ | ⟨u, v, huv, hu1, ⟨f, hf⟩⟩ | ⟨L₁, L₂, hgt, hbr⟩
      · exact Or.inl ⟨f, fun x => hf ⟨x.1, hle x.2⟩⟩
      · exact Or.inr (Or.inl ⟨fun x => u ⟨x.1, hle x.2⟩, fun x => v ⟨x.1, hle x.2⟩, fun x => huv ⟨x.1, hle x.2⟩,
          isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl) hu1, ⟨f, fun x => hf ⟨x.1, hle x.2⟩⟩⟩)
      · exact Or.inr (Or.inr ⟨L₁, L₂, fun x => hgt ⟨x.1, hle x.2⟩, hbr.imp
          (fun ⟨a, b, c⟩ => ⟨isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl) a,
            isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl) b,
            isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl) c⟩)
          (fun h1 => h1.imp (isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl))
            (isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl)))⟩))
    ParamsB (fun _ π => π.1.1) (fun _ π => π.1.2.1)
    (fun _ π A => ⟨packMatPair n (A.1, 0), π.2.2.1 A.1 A.2⟩)
    (fun _ π B => ⟨packMatPair n (π.1.2.2 B.1, B.1), π.2.2.2 B.1 B.2⟩)
    (fun V π hg g => by
      rcases hg g with hpB | ⟨u, v, huv, hu1, hvB⟩ | ⟨L₁, L₂, hgt, hbr⟩
      · exact Or.inl ⟨fun _ _ => 0, fun _ _ => 0, fun A B => by
          rw [pureB_cross_polar_zero V π.1.2.2 hpB (π.2.2.1 A.1 A.2) (π.2.2.2 B.1 B.2)]; simp⟩
      · obtain ⟨G1, H1, hGH1⟩ := aff_mul_pureB_cross_polar_rank_le_one V π.1.1 π.1.2.1 π.1.2.2 π.2.2.1 π.2.2.2 hu1 hvB
        obtain ⟨Gg, Hg, hpad⟩ := pad_separable_3150 (by omega : 1 ≤ 3150) (fun _ => G1) (fun _ => H1)
        exact Or.inl ⟨Gg, Hg, fun A B => by
          have hfn : (fun z : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ z.1) = fun z => u z * v z := funext huv
          rw [hfn, hGH1 A B, hpad A B]; simp⟩
      · exact Or.inr ⟨L₁, L₂, hgt, hbr⟩)
    (fun V π _ hf hwt => coset_dickson_coupled_B V π.1.1 π.1.2.1 π.1.2.2 π.2.1 π.2.2.1 π.2.2.2 hf hwt)
    (fun V π _ L v hLv hf => lin_mul_in_deg2PureB_cross_polar_rank_le_two V π.1.1 π.1.2.1 π.1.2.2 π.2.2.1 π.2.2.2 L v hLv hf)
    k V hk hprep
  exact ⟨W, hleW, hcodW, fun W_A W_B Λ hsum hWA hWB => hsp ⟨(W_A, W_B, Λ), hsum, hWA, hWB⟩⟩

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
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
  let ParamsA (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) :=
    { t : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) ×
          Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) ×
          (Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)) //
      finrank (ZMod 2) t.1 + finrank (ZMod 2) t.2.1 = finrank (ZMod 2) V ∧
      (∀ A ∈ t.1, packMatPair n (A, t.2.2 A) ∈ V) ∧ (∀ B ∈ t.2.1, packMatPair n (0, B) ∈ V) }
  intro k V hk hprep
  classical
  obtain ⟨W, hleW, hcodW, hsp⟩ := deg3_pure_affine_stepped_peeling_core P
    deg2PureASubmodule (mixedCubicSpanDimOnA P) (fun _ _ h2 => Submodule.mem_sup_left h2)
    (fun hle f hm hn h1 => mixedCubicSpanDimOnA_strict_drop_span P hle f hm hn h1)
    (IsDeg3OrPureAOrAffineSteppedOn P)
    (fun hle h g => by
      rcases h g with ⟨f, hf⟩ | ⟨u, v, huv, hu1, ⟨f, hf⟩⟩ | ⟨L₁, L₂, hgt, hbr⟩
      · exact Or.inl ⟨f, fun x => hf ⟨x.1, hle x.2⟩⟩
      · exact Or.inr (Or.inl ⟨fun x => u ⟨x.1, hle x.2⟩, fun x => v ⟨x.1, hle x.2⟩, fun x => huv ⟨x.1, hle x.2⟩,
          isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl) hu1, ⟨f, fun x => hf ⟨x.1, hle x.2⟩⟩⟩)
      · exact Or.inr (Or.inr ⟨L₁, L₂, fun x => hgt ⟨x.1, hle x.2⟩, hbr.imp
          (fun ⟨a, b, c⟩ => ⟨isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl) a,
            isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl) b,
            isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl) c⟩)
          (fun h1 => h1.imp (isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl))
            (isDegLe_comp_add (fun x => (⟨x.1, hle x.2⟩ : _)) (fun _ _ => rfl)))⟩))
    ParamsA (fun _ π => π.1.1) (fun _ π => π.1.2.1)
    (fun _ π A => ⟨packMatPair n (A.1, π.1.2.2 A.1), π.2.2.1 A.1 A.2⟩)
    (fun _ π B => ⟨packMatPair n (0, B.1), π.2.2.2 B.1 B.2⟩)
    (fun V π hg g => by
      rcases hg g with hpA | ⟨u, v, huv, hu1, hvA⟩ | ⟨L₁, L₂, hgt, hbr⟩
      · exact Or.inl ⟨fun _ _ => 0, fun _ _ => 0, fun A B => by
          rw [pureA_cross_polar_zero V π.1.2.2 hpA (π.2.2.1 A.1 A.2) (π.2.2.2 B.1 B.2)]; simp⟩
      · obtain ⟨G1, H1, hGH1⟩ := aff_mul_pureA_cross_polar_rank_le_one V π.1.1 π.1.2.1 π.1.2.2 π.2.2.1 π.2.2.2 hu1 hvA
        obtain ⟨Gg, Hg, hpad⟩ := pad_separable_3150 (by omega : 1 ≤ 3150) (fun _ => G1) (fun _ => H1)
        exact Or.inl ⟨Gg, Hg, fun A B => by
          have hfn : (fun z : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ z.1) = fun z => u z * v z := funext huv
          rw [hfn, hGH1 A B, hpad A B]; simp⟩
      · exact Or.inr ⟨L₁, L₂, hgt, hbr⟩)
    (fun V π _ hf hwt => coset_dickson_coupled_A V π.1.1 π.1.2.1 π.1.2.2 π.2.1 π.2.2.1 π.2.2.2 hf hwt)
    (fun V π _ L v hLv hf => lin_mul_in_deg2PureA_cross_polar_rank_le_two V π.1.1 π.1.2.1 π.1.2.2 π.2.2.1 π.2.2.2 L v hLv hf)
    k V hk hprep
  exact ⟨W, hleW, hcodW, fun W_A W_B Λ' hsum hWA hWB => hsp ⟨(W_A, W_B, Λ'), hsum, hWA, hWB⟩⟩

/-- **`[FRONT B HEADLINE 6 — PURE-B PREPROCESSING + UNBOUNDED-DEGREE (1, 3)+ AFFINE-STEPPED MM_n]`:** -/
theorem track36_pureB_prep_and_affine_stepped_mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hprep : IsDeg3OrPureBOrAffineStepped C.program) :
    f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimB C.program)) ≤ 3150 * C.mcSize := by
  obtain ⟨W, _, hcodimW, hsplit⟩ :=
    deg3_pureB_affine_stepped_peeling C.program (mixedCubicSpanDimB C.program) ⊤ rfl hprep
  rw [finrank_top, Module.finrank_fin_fun] at hcodimW
  let Wmat := W.comap (packMatPair n).toLinearMap
  have hWmat_dim : finrank (ZMod 2) Wmat = finrank (ZMod 2) W := by
    have heq : Wmat.map (packMatPair n).toLinearMap = W := by
      ext z; simp only [Submodule.mem_map, Wmat, Submodule.mem_comap]
      exact ⟨fun ⟨p, hp, hpz⟩ => hpz ▸ hp, fun hz => ⟨(packMatPair n).symm z, by simpa using hz, by simp⟩⟩
    rw [← heq, (packMatPair n).finrank_map_eq]
  have hcodim_mat : (n * n + n * n) - finrank (ZMod 2) Wmat ≤ mixedCubicSpanDimB C.program := by
    rw [hWmat_dim]; exact hcodimW
  obtain ⟨ΦA, ΦB, Λ_ex, P, Q, hMem, hEx⟩ := polarized_sharp_square_extraction Wmat hcodim_mat
  obtain ⟨W_A, W_B, Λ_rn, hsum_rn, hWA_iff, hWB_iff, hΛ_rn⟩ := polarized_rank_nullity_split_canonical Wmat
  rw [hWmat_dim] at hsum_rn
  have hWA_mem : ∀ A ∈ W_A, packMatPair n (A, 0) ∈ W := fun A hA => (hWA_iff A).mp hA
  have hWB_mem : ∀ B ∈ W_B, packMatPair n (Λ_rn B, B) ∈ W := fun B hB => hΛ_rn B hB
  obtain ⟨G, H, hspan⟩ := hsplit W_A W_B Λ_rn hsum_rn hWA_mem hWB_mem
  have hΦA_in : ∀ X, ΦA X ∈ W_A := fun X => (hWA_iff (ΦA X)).mpr (by simpa [map_zero] using hMem X 0)
  have hΦB_in : ∀ Y, ΦB Y ∈ W_B := fun Y => (hWB_iff (ΦB Y)).mpr ⟨Λ_ex (ΦB Y), by simpa [map_zero] using hMem 0 Y⟩
  exact cross_polar_rect_tensor_rank_le_B C hcomp W 0 ΦA ΦB Λ_rn P Q
    (fun X => hWA_mem _ (hΦA_in X)) (fun Y => hWB_mem _ (hΦB_in Y)) hEx
    (fun r X => G r ⟨ΦA X, hΦA_in X⟩) (fun r Y => H r ⟨ΦB Y, hΦB_in Y⟩)
    (fun w => by obtain ⟨c, hc⟩ := hspan w; exact ⟨c, fun X Y => by simpa only [add_zero] using hc ⟨ΦA X, hΦA_in X⟩ ⟨ΦB Y, hΦB_in Y⟩⟩)

/-- Symmetric `A`-side unified `Pure_A + (1, 3)+` affine-stepped headline theorem. -/
theorem track36_pureA_prep_and_affine_stepped_mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hprep : IsDeg3OrPureAOrAffineStepped C.program) :
    f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimA C.program)) ≤ 3150 * C.mcSize := by
  obtain ⟨W, _, hcodimW, hsplit⟩ :=
    deg3_pureA_affine_stepped_peeling C.program (mixedCubicSpanDimA C.program) ⊤ rfl hprep
  rw [finrank_top, Module.finrank_fin_fun] at hcodimW
  let Wmat := W.comap (packMatPair n).toLinearMap
  have hWmat_dim : finrank (ZMod 2) Wmat = finrank (ZMod 2) W := by
    have heq : Wmat.map (packMatPair n).toLinearMap = W := by
      ext z; simp only [Submodule.mem_map, Wmat, Submodule.mem_comap]
      exact ⟨fun ⟨p, hp, hpz⟩ => hpz ▸ hp, fun hz => ⟨(packMatPair n).symm z, by simpa using hz, by simp⟩⟩
    rw [← heq, (packMatPair n).finrank_map_eq]
  have hcodim_mat : (n * n + n * n) - finrank (ZMod 2) Wmat ≤ mixedCubicSpanDimA C.program := by
    rw [hWmat_dim]; exact hcodimW
  obtain ⟨ΦA, ΦB, Λ_ex', P, Q, hMemA, hMemB, hEx⟩ := polarized_sharp_square_extraction_A Wmat hcodim_mat
  obtain ⟨W_A', W_B', Λ_rn', hsum_rn, hWA_iff, hWB_iff, hΛ_rn'⟩ := polarized_rank_nullity_split_canonical_A Wmat
  rw [hWmat_dim] at hsum_rn
  have hWA_mem : ∀ A ∈ W_A', packMatPair n (A, Λ_rn' A) ∈ W := fun A hA => hΛ_rn' A hA
  have hWB_mem : ∀ B ∈ W_B', packMatPair n (0, B) ∈ W := fun B hB => (hWB_iff B).mp hB
  obtain ⟨G, H, hspan⟩ := hsplit W_A' W_B' Λ_rn' hsum_rn hWA_mem hWB_mem
  have hΦA_in : ∀ X, ΦA X ∈ W_A' := fun X => (hWA_iff (ΦA X)).mpr ⟨Λ_ex' (ΦA X), hMemA X⟩
  have hΦB_in : ∀ Y, ΦB Y ∈ W_B' := fun Y => (hWB_iff (ΦB Y)).mpr (hMemB Y)
  exact cross_polar_rect_tensor_rank_le_A C hcomp W 0 ΦA ΦB Λ_rn' P Q
    (fun X => hWA_mem _ (hΦA_in X)) (fun Y => hWB_mem _ (hΦB_in Y)) hEx
    (fun r X => G r ⟨ΦA X, hΦA_in X⟩) (fun r Y => H r ⟨ΦB Y, hΦB_in Y⟩)
    (fun w => by obtain ⟨c, hc⟩ := hspan w; exact ⟨c, fun X Y => by simpa only [add_zero] using hc ⟨ΦA X, hΦA_in X⟩ ⟨ΦB Y, hΦB_in Y⟩⟩)

/-- **`[FRONT B HEADLINE 7 — TWO-SIDED d_mix BOUND FOR AFFINE-STEPPED + DEG-3-CLOSED CIRCUITS]`:**
Upgrades the affine-stepped `MM_n` bound from `d₂` to `d_mix = min(d_B, d_A)` under the strictly
stronger hypothesis `IsDeg3ClosedOnGoodGates C.program` (plus `IsAffineSteppedAbove 3`) with constant `3150`! -/
theorem track36_deg3_or_affine_stepped_dmix_mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hclosed : IsDeg3ClosedOnGoodGates C.program)
    (haff : IsAffineSteppedAbove 3 C.program) :
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program)) ≤ 3150 * C.mcSize := by
  have hboth : ∀ g : Fin C.mcSize, ∃ L₁ L₂ : MCAffine (n * n + n * n + g.1),
      (∀ x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)), C.program.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 =
        (boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      ((IsDegLe 3 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => C.program.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∧
        IsDegLe 3 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
        IsDegLe 3 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1)) ∨
       (IsDegLe 1 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1) ∨
        IsDegLe 1 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * C.program.wireZ2 ⟨j.1, by omega⟩ x.1))) := fun g => by
    by_cases h3 : IsDegLe 3 (C.program.wireZ2 ⟨n * n + n * n + g.1, by omega⟩)
    · obtain ⟨L₁, L₂, hgt, hu3, hv3⟩ := hclosed g.1 g.isLt h3
      exact ⟨L₁, L₂, fun x => hgt x.1, Or.inl ⟨isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) _) => x.1) (fun _ _ => rfl) h3,
        isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) _) => x.1) (fun _ _ => rfl) hu3,
        isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) _) => x.1) (fun _ _ => rfl) hv3⟩⟩
    · obtain ⟨L₁, L₂, hgt, h1⟩ := haff g.1 g.isLt h3
      exact ⟨L₁, L₂, fun x => hgt x.1, Or.inr (h1.imp
        (fun hu1 => isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) _) => x.1) (fun _ _ => rfl) hu1)
        (fun hv1 => isDegLe_comp_add (fun x : (⊤ : Submodule (ZMod 2) _) => x.1) (fun _ _ => rfl) hv1))⟩
  unfold d_mix
  rcases le_total (mixedCubicSpanDimB C.program) (mixedCubicSpanDimA C.program) with hle | hle
  · rw [min_eq_left hle]; exact track36_pureB_prep_and_affine_stepped_mm C hcomp (fun g => Or.inr (Or.inr (hboth g)))
  · rw [min_eq_right hle]; exact track36_pureA_prep_and_affine_stepped_mm C hcomp (fun g => Or.inr (Or.inr (hboth g)))

/-! ### 2.4 Full Hybrid `(2, 2)` Arbitrary-Rank + Unbounded-Degree `(1, 3)+` Affine-Stepped (`MM_n` & `f2MatSq n`) -/

/-- Exact degree-2 linearization of a linear multiple: if `IsDegLe 2 (L * v)` then `L * v = L * (L' + c')`. -/
lemma lin_mul_isDegLe2_eq_lin_mul_aff {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) (v : E → ZMod 2)
    (h2 : IsDegLe 2 (fun x => L x * v x)) :
    ∃ (L' : E →ₗ[ZMod 2] ZMod 2) (c' : ZMod 2), ∀ x, L x * v x = L x * (L' x + c') := by
  by_cases hL0 : ∀ x, L x = 0
  · exact ⟨0, 0, fun x => by rw [hL0 x]; simp⟩
  · push Not at hL0; obtain ⟨e, he⟩ := hL0
    have he1 : L e = 1 := (zmod2_eq_zero_or_one _).resolve_left he
    obtain ⟨Bf, hBf⟩ := polarForm_bilinear h2
    let L' : E →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => Bf x e
        map_add' := fun x y => by rw [map_add]; rfl
        map_smul' := fun c x => by rw [map_smul]; rfl }
    refine ⟨L', L e * v e, fun x => ?_⟩
    rcases zmod2_eq_zero_or_one (L x) with hx0 | hx1
    · rw [hx0, zero_mul, zero_mul]
    · have hxe : L (x + e) = 0 := by rw [map_add, hx1, he1, zmod2_add_self]
      have hpf : L' x = L x * v x + L e * v e := by
        change Bf x e = _; rw [hBf x e]; unfold polarForm; dsimp only
        rw [hxe, map_zero, zero_mul, zero_mul, zero_add, add_zero]
      rw [hpf, add_assoc, zmod2_add_self, add_zero, hx1, one_mul, one_mul]

/-- Hybrid gate class permitting arbitrary interleaving of (1) deg-3 closed gates, (2) arbitrary-rank
`(2, 2)` deg-4 gates, and (3) `(1, 3)+` affine-stepped gates (subject to per-gate semantic restrictions). -/
def IsHybrid22AndAffineSteppedProgram {N m : ℕ} (P : MCProgram N m) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    ∃ L₁ L₂ : MCAffine (N + g),
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g, by omega⟩ x =
        (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      ((IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) ∧
        IsDegLe 3 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
        IsDegLe 3 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∨
       (IsDegLe 2 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
        IsDegLe 2 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∨
       (IsDegLe 1 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
        IsDegLe 1 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)))

open Classical in
/-- Count of genuine unstructured `(2, 2)` degree-4 gates in a hybrid program: gates that exceed
degree 3 AND do NOT possess an affine-stepped factorization (so arbitrarily many `(1, 3)+` gates count `0`!). -/
noncomputable def deg22GateCount {N m : ℕ} (P : MCProgram N m) : ℕ :=
  (Finset.univ.filter fun g : Fin m =>
    ¬ IsDegLe 3 (P.wireZ2 ⟨N + g.1, by omega⟩) ∧
    ¬ ∃ L₁ L₂ : MCAffine (N + g.1),
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g.1, by omega⟩ x =
        (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      (IsDegLe 1 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
       IsDegLe 1 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))).card

/-- Compose an `MCAffine k` mask with a bank of `k` earlier `MCAffine k` expressions over `ZMod 2`. -/
private def composeMCAffine {k : ℕ} (M : MCAffine k) (T : Fin k → MCAffine k) : MCAffine k where
  const := z2ToBool (boolToZ2 M.const + ∑ j : Fin k, boolToZ2 (M.mask j) * boolToZ2 (T j).const)
  mask := fun i => z2ToBool (∑ j : Fin k, boolToZ2 (M.mask j) * boolToZ2 ((T j).mask i))

private lemma composeMCAffine_eval {k : ℕ} (M : MCAffine k) (T : Fin k → MCAffine k) (w : Fin k → ZMod 2) :
    boolToZ2 (composeMCAffine M T).const + ∑ i : Fin k, boolToZ2 ((composeMCAffine M T).mask i) * w i =
      boolToZ2 M.const + ∑ j : Fin k, boolToZ2 (M.mask j) * (boolToZ2 (T j).const + ∑ i : Fin k, boolToZ2 ((T j).mask i) * w i) := by
  simp only [composeMCAffine, boolToZ2_z2ToBool]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [add_assoc]; congr 1; congr 1; exact Finset.sum_comm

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
            c' + ∑ j : Fin (N + m), β j * P_mid.wireZ2 j x.1 := by
  classical
  -- Step 1: Peel `⊤ → V_aff` until no 1-cut drops `degQuotDimOn P 2 V_aff`.
  have hpeel_d2 : ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin N → ZMod 2)),
      degQuotDimOn P 2 V = k →
      ∃ V_aff ≤ V, finrank (ZMod 2) V - finrank (ZMod 2) V_aff + degQuotDimOn P 2 V_aff ≤ k ∧
        ¬ ∃ V₁ ≤ V_aff, finrank (ZMod 2) V_aff - finrank (ZMod 2) V₁ ≤ 1 ∧
          degQuotDimOn P 2 V₁ + 1 ≤ degQuotDimOn P 2 V_aff := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro V hk
        by_cases hcut : ∃ V₁ ≤ V, finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 ∧ degQuotDimOn P 2 V₁ + 1 ≤ degQuotDimOn P 2 V
        · obtain ⟨V₁, hle1, hcod1, hdrop⟩ := hcut
          obtain ⟨V_aff, hle2, hbud2, hno⟩ := ih (degQuotDimOn P 2 V₁) (by omega) V₁ rfl
          have h1 := Submodule.finrank_mono hle1; have h2 := Submodule.finrank_mono hle2
          exact ⟨V_aff, le_trans hle2 hle1, by omega, hno⟩
        · exact ⟨V, le_refl V, by omega, hcut⟩
  obtain ⟨V_aff, _, hVaff_bud, hno_cut⟩ := hpeel_d2 (degQuotDim P 2) ⊤ (degQuotDimOn_top P 2)
  rw [finrank_top, Module.finrank_fin_fun] at hVaff_bud
  obtain ⟨projV, hprojV⟩ := LinearMap.exists_leftInverse_of_injective V_aff.subtype (Submodule.ker_subtype V_aff)
  let extAff : ∀ (k : ℕ), (V_aff →ₗ[ZMod 2] ZMod 2) → ZMod 2 → MCAffine (N + k) := fun k L c =>
    ⟨z2ToBool c, fun j => if h : j.1 < N then z2ToBool (L (projV (Pi.single ⟨j.1, h⟩ 1))) else false⟩
  have hextAff_eval : ∀ (k : ℕ) (Pk : MCProgram N k) (L : V_aff →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) (x : V_aff),
      boolToZ2 (extAff k L c).const + ∑ j : Fin (N + k), boolToZ2 ((extAff k L c).mask j) * Pk.wireZ2 j x.1 = L x + c := fun k Pk L c x => by
    dsimp only [extAff]; rw [boolToZ2_z2ToBool]
    have hsum : (∑ j : Fin (N + k), boolToZ2 (if h : j.1 < N then z2ToBool (L (projV (Pi.single ⟨j.1, h⟩ 1))) else false) *
          Pk.wireZ2 j x.1) = L x := by
      calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + k) => j.1 < N),
                boolToZ2 (if h : j.1 < N then z2ToBool (L (projV (Pi.single ⟨j.1, h⟩ 1))) else false) * Pk.wireZ2 j x.1 := by
              symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by have hn : ¬ j.1 < N := (by simpa using hj); simp [hn, boolToZ2]
        _ = ∑ i : Fin N, L (projV (Pi.single i 1)) * x.1 i :=
              Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun i _ => ⟨⟨i.1, by omega⟩, by simp [i.isLt], Fin.ext rfl⟩)
                (fun j hj => by have hlt : j.1 < N := (Finset.mem_filter.mp hj).2; simp only [hlt, ↓reduceDIte, boolToZ2_z2ToBool]; congr 1; exact mcProgram_input_wire_eq Pk ⟨j.1, hlt⟩ x.1)
        _ = L (projV (∑ i : Fin N, x.1 i • Pi.single i (1 : ZMod 2))) := by
              rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_eq_mul, mul_comm]
        _ = L (projV x.1) := by
              congr 2; ext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
              · intro hm; exact absurd (Finset.mem_univ i) hm
        _ = L x := by have hpx : projV x.1 = x := LinearMap.congr_fun hprojV x; rw [hpx]
    rw [hsum, add_comm]
  have hbf : boolToZ2 false = 0 := rfl; have hbt : boolToZ2 true = 1 := rfl
  have hlt_pres : ∀ (k : ℕ) (Pk : MCProgram N k) (gate_k : MCGate N k),
      IsDeg3OrUnstructured22ProgramOn Pk V_aff → ∀ (g : ℕ) (hgk : g < k),
        ∃ A₁ A₂ : MCAffine (N + g),
          (∀ x : V_aff, (MCProgram.gate Pk gate_k).wireZ2 ⟨N + g, by omega⟩ x.1 =
            (boolToZ2 A₁.const + ∑ j : Fin (N + g), boolToZ2 (A₁.mask j) * (MCProgram.gate Pk gate_k).wireZ2 ⟨j.1, by omega⟩ x.1) *
            (boolToZ2 A₂.const + ∑ j : Fin (N + g), boolToZ2 (A₂.mask j) * (MCProgram.gate Pk gate_k).wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
          ((IsDegLe 3 (fun x : V_aff => (MCProgram.gate Pk gate_k).wireZ2 ⟨N + g, by omega⟩ x.1) ∧
            IsDegLe 3 (fun x : V_aff => boolToZ2 A₁.const + ∑ j : Fin (N + g), boolToZ2 (A₁.mask j) * (MCProgram.gate Pk gate_k).wireZ2 ⟨j.1, by omega⟩ x.1) ∧
            IsDegLe 3 (fun x : V_aff => boolToZ2 A₂.const + ∑ j : Fin (N + g), boolToZ2 (A₂.mask j) * (MCProgram.gate Pk gate_k).wireZ2 ⟨j.1, by omega⟩ x.1)) ∨
           (IsDegLe 2 (fun x : V_aff => boolToZ2 A₁.const + ∑ j : Fin (N + g), boolToZ2 (A₁.mask j) * (MCProgram.gate Pk gate_k).wireZ2 ⟨j.1, by omega⟩ x.1) ∧
            IsDegLe 2 (fun x : V_aff => boolToZ2 A₂.const + ∑ j : Fin (N + g), boolToZ2 (A₂.mask j) * (MCProgram.gate Pk gate_k).wireZ2 ⟨j.1, by omega⟩ x.1))) := fun k Pk gate_k h22k g hgk => by
    obtain ⟨A₁, A₂, hgt', hbr'⟩ := h22k g hgk
    have hw_eq : ∀ (j : Fin (N + g)) (x : Fin N → ZMod 2), (MCProgram.gate Pk gate_k).wireZ2 ⟨j.1, by omega⟩ x = Pk.wireZ2 ⟨j.1, by omega⟩ x :=
      fun j x => mcProgram_wireZ2_castSucc Pk gate_k ⟨j.1, by omega⟩ x
    have hsame : ∀ (M : MCAffine (N + g)),
        (fun x : V_aff => boolToZ2 M.const + ∑ j : Fin (N + g), boolToZ2 (M.mask j) * (MCProgram.gate Pk gate_k).wireZ2 ⟨j.1, by omega⟩ x.1) =
        fun x : V_aff => boolToZ2 M.const + ∑ j : Fin (N + g), boolToZ2 (M.mask j) * Pk.wireZ2 ⟨j.1, by omega⟩ x.1 :=
      fun M => funext fun x => by congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hw_eq j x.1]
    have hwg : (fun x : V_aff => (MCProgram.gate Pk gate_k).wireZ2 ⟨N + g, by omega⟩ x.1) = fun x => Pk.wireZ2 ⟨N + g, by omega⟩ x.1 :=
      funext fun x => mcProgram_wireZ2_castSucc Pk gate_k ⟨N + g, by omega⟩ x.1
    exact ⟨A₁, A₂, fun x => by rw [congrFun hwg x, hgt' x]; simp_rw [hw_eq _ x.1], by rw [hwg, hsame A₁, hsame A₂]; exact hbr'⟩
  -- Step 2: Build `P_mid : MCProgram N m` inductively on `k ≤ m` with invertible `(fwd, bwd)`.
  have hbuild : ∀ (k : ℕ) (hkm : k ≤ m),
      ∃ (Pk : MCProgram N k) (fwd bwd : Fin (N + k) → MCAffine (N + k)),
        (∀ i : Fin (N + k), ∀ x : V_aff, P.wireZ2 ⟨i.1, by omega⟩ x.1 = boolToZ2 (fwd i).const + ∑ j : Fin (N + k), boolToZ2 ((fwd i).mask j) * Pk.wireZ2 j x.1) ∧
        (∀ i : Fin (N + k), ∀ x : V_aff, Pk.wireZ2 i x.1 = boolToZ2 (bwd i).const + ∑ j : Fin (N + k), boolToZ2 ((bwd i).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
        IsDeg3OrUnstructured22ProgramOn Pk V_aff ∧
        ∀ (g : ℕ) (hg : g < k),
          (IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) ∨
           ∃ L₁ L₂ : MCAffine (N + g),
             (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g, by omega⟩ x =
               (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
               (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
             (IsDegLe 1 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
              IsDegLe 1 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))) →
          IsDegLe 3 (fun x : V_aff => Pk.wireZ2 ⟨N + g, by omega⟩ x.1) := by
    intro k; induction k with
    | zero =>
        intro _; let idA : Fin (N + 0) → MCAffine (N + 0) := fun i => ⟨false, fun j => decide (j = i)⟩
        have hid : ∀ (Q : MCProgram N 0) (i : Fin (N + 0)) (x : V_aff),
            boolToZ2 (idA i).const + ∑ j : Fin (N + 0), boolToZ2 ((idA i).mask j) * Q.wireZ2 j x.1 = Q.wireZ2 i x.1 := fun Q i x => by
          dsimp only [idA]; rw [hbf, zero_add, Finset.sum_eq_single i]
          · simp [hbt]
          · intro j _ hji; simp [hji, hbf]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        refine ⟨MCProgram.empty, idA, idA, fun i x => ?_, fun i x => ?_, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
        · rw [hid, mcProgram_input_wire_eq P ⟨i.1, i.isLt⟩ x.1, mcProgram_input_wire_eq MCProgram.empty ⟨i.1, i.isLt⟩ x.1]
        · rw [mcProgram_input_wire_eq MCProgram.empty ⟨i.1, i.isLt⟩ x.1]; dsimp only [idA]; rw [hbf, zero_add, Finset.sum_eq_single i]
          · simp [hbt, mcProgram_input_wire_eq P ⟨i.1, i.isLt⟩ x.1]
          · intro j _ hji; simp [hji, hbf]
          · intro hm; exact absurd (Finset.mem_univ i) hm
    | succ k ih =>
        intro hkm; obtain ⟨Pk, fwd, bwd, hfwd, hbwd, h22k, hgoodk⟩ := ih (by omega)
        let liftA : MCAffine (N + k) → MCAffine (N + (k + 1)) := fun M => ⟨M.const, fun j => if h : j.1 < N + k then M.mask ⟨j.1, h⟩ else false⟩
        have hlift_eval : ∀ (M : MCAffine (N + k)) (w : Fin (N + (k + 1)) → ZMod 2),
            boolToZ2 (liftA M).const + ∑ j : Fin (N + (k + 1)), boolToZ2 ((liftA M).mask j) * w j =
              boolToZ2 M.const + ∑ j : Fin (N + k), boolToZ2 (M.mask j) * w ⟨j.1, by omega⟩ := fun M w => by
          dsimp only [liftA]; congr 1
          calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + (k + 1)) => j.1 < N + k),
                    boolToZ2 (if h : j.1 < N + k then M.mask ⟨j.1, h⟩ else false) * w j := by
                  symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by have hn : ¬ j.1 < N + k := (by simpa using hj); simp [hn, hbf]
            _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
                  (fun j hj => by have hlt : j.1 < N + k := (Finset.mem_filter.mp hj).2; simp [hlt])
        by_cases haff_k : ∃ L₁ L₂ : MCAffine (N + k),
            (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + k, by omega⟩ x =
              (boolToZ2 L₁.const + ∑ j : Fin (N + k), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
              (boolToZ2 L₂.const + ∑ j : Fin (N + k), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
            (IsDegLe 1 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + k), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
             IsDegLe 1 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + k), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))
        · -- Case A: Gate `k` is affine-stepped `w_k = (L + c) * v`. Absorb into `(1, 1)` gate `L * (L' + c')`!
          obtain ⟨L₁, L₂, hgt, h1⟩ := haff_k
          obtain ⟨M₁, M₂, hmgt, hm1⟩ : ∃ (M₁ M₂ : MCAffine (N + k)),
              (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + k, by omega⟩ x =
                (boolToZ2 M₁.const + ∑ j : Fin (N + k), boolToZ2 (M₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
                (boolToZ2 M₂.const + ∑ j : Fin (N + k), boolToZ2 (M₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
              IsDegLe 1 (fun x : V_aff => boolToZ2 M₁.const + ∑ j : Fin (N + k), boolToZ2 (M₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) :=
            h1.elim (fun hu1 => ⟨L₁, L₂, hgt, isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) hu1⟩)
              (fun hv1 => ⟨L₂, L₁, fun x => by rw [hgt x, mul_comm], isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) hv1⟩)
          obtain ⟨L, c, hLc⟩ := (isDegLe_one_iff_affine _).mp hm1
          let v : V_aff → ZMod 2 := fun x => boolToZ2 M₂.const + ∑ j : Fin (N + k), boolToZ2 (M₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1
          let f : V_aff → ZMod 2 := fun x => L x * v x
          have hf_deg2 : IsDegLe 2 f := by
            by_contra hnot2; apply hno_cut
            let V₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := (LinearMap.ker L).map V_aff.subtype
            have hle : V₁ ≤ V_aff := by rintro _ ⟨z, _, rfl⟩; exact z.2
            have hcod1 : finrank (ZMod 2) V_aff - finrank (ZMod 2) V₁ ≤ 1 := by
              have hdim : finrank (ZMod 2) V₁ = finrank (ZMod 2) (LinearMap.ker L) := Submodule.finrank_map_subtype_eq V_aff (LinearMap.ker L)
              have hrn := LinearMap.finrank_range_add_finrank_ker L
              have hrg : finrank (ZMod 2) (LinearMap.range L) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range L); rwa [Module.finrank_self] at this
              omega
            have hf_V1 : IsDegLe 2 (fun x : V₁ => f (Submodule.inclusion hle x)) := by
              have h0 : (fun x : V₁ => f (Submodule.inclusion hle x)) = fun _ => 0 := funext fun x => by
                dsimp only [f]; rcases x.2 with ⟨z, hz, hzx⟩; rw [show Submodule.inclusion hle x = z from Subtype.ext hzx.symm, hz, zero_mul]
              rw [h0]; exact isDegLe_const 2 0
            have hf_mem := shifted_gate_mem_wire_quot_span P V_aff (degLeSubmodule V_aff 2) (fun c' => isDegLe_const 2 c') ⟨k, by omega⟩ M₁ M₂ c 0 (fun x => hmgt x.1)
            have hf_eq_sh : f = fun z : V_aff => ((boolToZ2 M₁.const + ∑ j : Fin (N + k), boolToZ2 (M₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + c) * (v z + 0) :=
              funext fun z => by dsimp only [f]; rw [hLc z, add_assoc, zmod2_add_self, add_zero, add_zero]
            rw [← hf_eq_sh] at hf_mem; exact ⟨V₁, hle, hcod1, degQuotDimOn_strict_drop_span P 2 hle f hf_mem hnot2 hf_V1⟩
          obtain ⟨L', c', hLv_eq⟩ := lin_mul_isDegLe2_eq_lin_mul_aff L v hf_deg2
          let gate_k : MCGate N k := ⟨extAff k L 0, extAff k L' c'⟩; let Pk1 : MCProgram N (k + 1) := MCProgram.gate Pk gate_k
          have hwire_lt : ∀ (j : Fin (N + k)) (x : Fin N → ZMod 2), Pk1.wireZ2 ⟨j.1, by omega⟩ x = Pk.wireZ2 j x := fun j x => mcProgram_wireZ2_castSucc Pk gate_k j x
          have hwire_top : ∀ x : V_aff, Pk1.wireZ2 ⟨N + k, by omega⟩ x.1 = L x * (L' x + c') := fun x => by
            have h1 := mcProgram_wireZ2_last Pk gate_k x.1
            change Pk1.wireZ2 (Fin.last (N + k)) x.1 = L x * (L' x + c')
            dsimp only [Pk1, gate_k] at h1 ⊢; rw [h1, hextAff_eval k Pk L 0 x, add_zero, hextAff_eval k Pk L' c' x]
          have hPk1_eq_P : ∀ x : V_aff, Pk1.wireZ2 ⟨N + k, by omega⟩ x.1 = P.wireZ2 ⟨N + k, by omega⟩ x.1 + c * v x := fun x => by
            rw [hwire_top x, ← hLv_eq x, hmgt x.1, hLc x]; dsimp only [v]
            have hrearr : ∀ a b d : ZMod 2, a * d = (a + b) * d + b * d := fun a b d => by
              calc a * d = a * d + (b * d + b * d) := by rw [zmod2_add_self, add_zero]
                _ = (a + b) * d + b * d := by ring
            exact hrearr _ _ _
          let M₂_fwd : MCAffine (N + k) := composeMCAffine M₂ fwd
          let mkTop : MCAffine (N + k) → MCAffine (N + (k + 1)) := fun M =>
            ⟨z2ToBool (c * boolToZ2 M.const), fun j => if h : j.1 < N + k then z2ToBool (c * boolToZ2 (M.mask ⟨j.1, h⟩)) else true⟩
          have htop_eval : ∀ (M : MCAffine (N + k)) (w : Fin (N + (k + 1)) → ZMod 2),
              boolToZ2 (mkTop M).const + ∑ j : Fin (N + (k + 1)), boolToZ2 ((mkTop M).mask j) * w j =
                w ⟨N + k, by omega⟩ + c * (boolToZ2 M.const + ∑ j : Fin (N + k), boolToZ2 (M.mask j) * w ⟨j.1, by omega⟩) := fun M w => by
            dsimp only [mkTop]; rw [boolToZ2_z2ToBool]; change c * boolToZ2 M.const + ∑ j : Fin ((N + k) + 1), _ = _; rw [Fin.sum_univ_castSucc]
            have hlast : ¬ (Fin.last (N + k)).1 < N + k := by simp
            simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, hlast, boolToZ2_z2ToBool, hbt, one_mul, Fin.eta]
            have h1 : w (Fin.last (N + k)) = w ⟨N + k, by omega⟩ := rfl
            have h2 : ∀ x : Fin (N + k), w x.castSucc = w ⟨x.1, by omega⟩ := fun _ => rfl
            simp_rw [h1, h2, mul_add, Finset.mul_sum, mul_assoc]; ring
          refine ⟨Pk1, fun i => if h : i.1 < N + k then liftA (fwd ⟨i.1, h⟩) else mkTop M₂_fwd,
            fun i => if h : i.1 < N + k then liftA (bwd ⟨i.1, h⟩) else mkTop M₂, ?_, ?_, ?_, ?_⟩
          · intro i x; dsimp only; split_ifs with hi
            · rw [hlift_eval, hfwd ⟨i.1, hi⟩ x]; congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hwire_lt j x.1]
            · have hidx : (⟨i.1, by omega⟩ : Fin (N + m)) = ⟨N + k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
              rw [hidx, htop_eval M₂_fwd]
              have hv_eq : boolToZ2 M₂_fwd.const + ∑ j : Fin (N + k), boolToZ2 (M₂_fwd.mask j) * Pk1.wireZ2 ⟨j.1, by omega⟩ x.1 = v x := by
                have h1 : (∑ j : Fin (N + k), boolToZ2 (M₂_fwd.mask j) * Pk1.wireZ2 ⟨j.1, by omega⟩ x.1) = ∑ j : Fin (N + k), boolToZ2 (M₂_fwd.mask j) * Pk.wireZ2 j x.1 :=
                  Finset.sum_congr rfl fun j _ => by rw [hwire_lt j x.1]
                rw [h1, composeMCAffine_eval M₂ fwd (fun j => Pk.wireZ2 j x.1)]; dsimp only [v]; congr 1; exact Finset.sum_congr rfl fun j _ => by rw [← hfwd j x]
              rw [hv_eq, hPk1_eq_P x, add_assoc, zmod2_add_self, add_zero]
          · intro i x; dsimp only; split_ifs with hi
            · rw [hlift_eval, ← hbwd ⟨i.1, hi⟩ x]; exact hwire_lt ⟨i.1, hi⟩ x.1
            · rw [show i = ⟨N + k, by omega⟩ from Fin.ext (by have := i.isLt; dsimp only; omega), htop_eval M₂, hPk1_eq_P x]
          · intro g hg; by_cases hgk : g < k
            · exact hlt_pres k Pk gate_k h22k g hgk
            · have hgk_eq : g = k := by omega
              subst g
              have hEval : ∀ (L₀ : V_aff →ₗ[ZMod 2] ZMod 2) (c₀ : ZMod 2),
                  (fun x : V_aff => boolToZ2 (extAff k L₀ c₀).const + ∑ j : Fin (N + k), boolToZ2 ((extAff k L₀ c₀).mask j) * Pk1.wireZ2 ⟨j.1, by omega⟩ x.1) =
                  fun x => L₀ x + c₀ := fun L₀ c₀ => funext fun x => by
                have hs : (∑ j : Fin (N + k), boolToZ2 ((extAff k L₀ c₀).mask j) * Pk1.wireZ2 ⟨j.1, by omega⟩ x.1) =
                    ∑ j : Fin (N + k), boolToZ2 ((extAff k L₀ c₀).mask j) * Pk.wireZ2 j x.1 := Finset.sum_congr rfl fun j _ => by rw [hwire_lt j x.1]
                rw [hs, hextAff_eval k Pk L₀ c₀ x]
              exact ⟨extAff k L 0, extAff k L' c', fun x => by rw [hwire_top x, congrFun (hEval L 0) x, congrFun (hEval L' c') x, add_zero],
                Or.inr ⟨by rw [hEval L 0]; exact isDegLe_add (isDegLe_linear 2 (by omega) L) (isDegLe_const 2 0),
                  by rw [hEval L' c']; exact isDegLe_add (isDegLe_linear 2 (by omega) L') (isDegLe_const 2 c')⟩⟩
          · intro g hg hgood; by_cases hgk : g < k
            · rw [show (fun x : V_aff => Pk1.wireZ2 ⟨N + g, by omega⟩ x.1) = fun x => Pk.wireZ2 ⟨N + g, by omega⟩ x.1 from funext fun x => hwire_lt ⟨N + g, by omega⟩ x.1]
              exact hgoodk g hgk hgood
            · have hgk_eq : g = k := by omega
              subst g; rw [show (fun x : V_aff => Pk1.wireZ2 ⟨N + k, by omega⟩ x.1) = fun x => (L x + 0) * (L' x + c') from funext fun x => by rw [hwire_top x, add_zero]]
              exact isDegLe_mono (by omega : 2 ≤ 3) (isDegLe_aff_mul_aff L L' 0 c')
        · -- Case B: Gate `k` is deg-3 or `(2, 2)`. Preserve `Pk1.wireZ2 (N + k) = P.wireZ2 (N + k)` via `composeMCAffine`!
          obtain ⟨L₁, L₂, hgt, hbr⟩ := hhyb k (by omega)
          have hbr22 : _ ∨ _ := hbr.elim Or.inl (fun h23 => h23.elim Or.inr fun h1 => absurd ⟨L₁, L₂, hgt, h1⟩ haff_k)
          let A₁ := composeMCAffine L₁ fwd; let A₂ := composeMCAffine L₂ fwd
          let gate_k : MCGate N k := ⟨A₁, A₂⟩; let Pk1 : MCProgram N (k + 1) := MCProgram.gate Pk gate_k
          have hwire_lt : ∀ (j : Fin (N + k)) (x : Fin N → ZMod 2), Pk1.wireZ2 ⟨j.1, by omega⟩ x = Pk.wireZ2 j x := fun j x => mcProgram_wireZ2_castSucc Pk gate_k j x
          have hA_eval : ∀ (M : MCAffine (N + k)) (x : V_aff),
              boolToZ2 (composeMCAffine M fwd).const + ∑ j : Fin (N + k), boolToZ2 ((composeMCAffine M fwd).mask j) * Pk.wireZ2 j x.1 =
              boolToZ2 M.const + ∑ j : Fin (N + k), boolToZ2 (M.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 := fun M x => by
            rw [composeMCAffine_eval M fwd (fun j => Pk.wireZ2 j x.1)]; congr 1; exact Finset.sum_congr rfl fun j _ => by rw [← hfwd j x]
          have hwire_top : ∀ x : V_aff, Pk1.wireZ2 ⟨N + k, by omega⟩ x.1 = P.wireZ2 ⟨N + k, by omega⟩ x.1 := fun x => by
            have h1 := mcProgram_wireZ2_last Pk gate_k x.1
            change Pk1.wireZ2 (Fin.last (N + k)) x.1 = _; dsimp only [Pk1, gate_k, A₁, A₂] at h1 ⊢; rw [h1, hA_eval L₁ x, hA_eval L₂ x, hgt x.1]
          let topId : MCAffine (N + (k + 1)) := ⟨false, fun j => decide (j.1 = N + k)⟩
          have htopId_eval : ∀ (w : Fin (N + (k + 1)) → ZMod 2),
              boolToZ2 topId.const + ∑ j : Fin (N + (k + 1)), boolToZ2 (topId.mask j) * w j = w ⟨N + k, by omega⟩ := fun w => by
            dsimp only [topId]; rw [hbf, zero_add, Finset.sum_eq_single ⟨N + k, by omega⟩]
            · simp [hbt]
            · intro j _ hj; have hne : j.1 ≠ N + k := fun h => hj (Fin.ext h); simp [hne, hbf]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          refine ⟨Pk1, fun i => if h : i.1 < N + k then liftA (fwd ⟨i.1, h⟩) else topId,
            fun i => if h : i.1 < N + k then liftA (bwd ⟨i.1, h⟩) else topId, ?_, ?_, ?_, ?_⟩
          · intro i x; dsimp only; split_ifs with hi
            · rw [hlift_eval, hfwd ⟨i.1, hi⟩ x]; congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hwire_lt j x.1]
            · rw [show (⟨i.1, by omega⟩ : Fin (N + m)) = ⟨N + k, by omega⟩ from Fin.ext (by have := i.isLt; dsimp only; omega), htopId_eval, hwire_top x]
          · intro i x; dsimp only; split_ifs with hi
            · rw [hlift_eval, ← hbwd ⟨i.1, hi⟩ x]; exact hwire_lt ⟨i.1, hi⟩ x.1
            · rw [show i = ⟨N + k, by omega⟩ from Fin.ext (by have := i.isLt; dsimp only; omega), htopId_eval, hwire_top x]
          · intro g hg; by_cases hgk : g < k
            · exact hlt_pres k Pk gate_k h22k g hgk
            · have hgk_eq : g = k := by omega
              subst g
              have hev : ∀ (M : MCAffine (N + k)),
                  (fun x : V_aff => boolToZ2 (composeMCAffine M fwd).const + ∑ j : Fin (N + k), boolToZ2 ((composeMCAffine M fwd).mask j) * Pk1.wireZ2 ⟨j.1, by omega⟩ x.1) =
                  fun x : V_aff => boolToZ2 M.const + ∑ j : Fin (N + k), boolToZ2 (M.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 := fun M => funext fun x => by
                have hs : (∑ j : Fin (N + k), boolToZ2 ((composeMCAffine M fwd).mask j) * Pk1.wireZ2 ⟨j.1, by omega⟩ x.1) =
                    ∑ j : Fin (N + k), boolToZ2 ((composeMCAffine M fwd).mask j) * Pk.wireZ2 j x.1 := Finset.sum_congr rfl fun j _ => by rw [hwire_lt j x.1]
                rw [hs, hA_eval M x]
              refine ⟨A₁, A₂, fun x => by rw [hwire_top x, hgt x.1, ← congrFun (hev L₁) x, ← congrFun (hev L₂) x], ?_⟩
              dsimp only [A₁, A₂]; rw [show (fun x : V_aff => Pk1.wireZ2 ⟨N + k, by omega⟩ x.1) = fun x => P.wireZ2 ⟨N + k, by omega⟩ x.1 from funext hwire_top, hev L₁, hev L₂]
              rcases hbr22 with ⟨hw3, hu3, hv3⟩ | ⟨hu2, hv2⟩
              · exact Or.inl ⟨isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) hw3, isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) hu3, isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) hv3⟩
              · exact Or.inr ⟨isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) hu2, isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) hv2⟩
          · intro g hg hgood; by_cases hgk : g < k
            · rw [show (fun x : V_aff => Pk1.wireZ2 ⟨N + g, by omega⟩ x.1) = fun x => Pk.wireZ2 ⟨N + g, by omega⟩ x.1 from funext fun x => hwire_lt ⟨N + g, by omega⟩ x.1]
              exact hgoodk g hgk hgood
            · have hgk_eq : g = k := by omega
              subst g
              rcases hgood with h3 | haff'
              · rw [show (fun x : V_aff => Pk1.wireZ2 ⟨N + k, by omega⟩ x.1) = fun x => P.wireZ2 ⟨N + k, by omega⟩ x.1 from funext hwire_top]
                exact isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) h3
              · exact absurd haff' haff_k
  obtain ⟨P_mid, fwd, bwd, hfwd, hbwd, h22_mid, hgood_mid⟩ := hbuild m (le_refl m)
  -- Step 3: Derive `degQuotDimOn P_mid d V_aff ≤ degQuotDimOn P d V_aff`, `deg4GateCountOn ≤ deg22GateCount`, and `helim`!
  have hdim_le : ∀ d : ℕ, degQuotDimOn P_mid d V_aff ≤ degQuotDimOn P d V_aff := fun d => Submodule.finrank_mono <| Submodule.span_le.mpr fun _ ⟨i, hi⟩ => by
    subst hi
    have hfn : (fun x : V_aff => P_mid.wireZ2 i x.1) = (fun _ : V_aff => boolToZ2 (bwd i).const) +
        ∑ j : Fin (N + m), boolToZ2 ((bwd i).mask j) • (fun x : V_aff => P.wireZ2 j x.1) :=
      funext fun x => by simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact hbwd i x
    dsimp only; rw [hfn, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr (isDegLe_const d _), zero_add]
    change (degLeSubmodule V_aff d).mkQ (∑ j : Fin (N + m), _) ∈ _; rw [map_sum]
    exact Submodule.sum_mem _ fun j _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hdim3_le : degQuotDimOn P_mid 3 V_aff ≤ degQuotDim P 3 :=
    le_trans (hdim_le 3) (by rw [← degQuotDimOn_top P 3]; exact degQuotDimOn_le_of_le P 3 le_top)
  have hcnt_le : deg4GateCountOn P_mid V_aff ≤ deg22GateCount P := Finset.card_le_card fun g hg =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h3 => (Finset.mem_filter.mp hg).2 (hgood_mid g.1 g.isLt (Or.inl h3)),
      fun haff => (Finset.mem_filter.mp hg).2 (hgood_mid g.1 g.isLt (Or.inr haff))⟩
  refine ⟨V_aff, P_mid, by have := hdim_le 2; omega, hdim3_le, hcnt_le, h22_mid, fun c₀ α =>
    ⟨c₀ + ∑ j : Fin (N + m), α j * boolToZ2 (fwd j).const, fun i => ∑ j : Fin (N + m), α j * boolToZ2 ((fwd j).mask i), fun x => ?_⟩⟩
  calc c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1
      = c₀ + ∑ j : Fin (N + m), α j * (boolToZ2 (fwd j).const + ∑ i : Fin (N + m), boolToZ2 ((fwd j).mask i) * P_mid.wireZ2 i x.1) := by
        congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hfwd j x]
    _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [add_assoc]; congr 1; congr 1; exact Finset.sum_comm

/-- Helper composing `peel_affine_stepped_to_22_program`'s elimination map with a degree-3 collapse on `W ≤ V_aff`. -/
private lemma compose_elim_subspace {N m : ℕ} (P P_mid P' : MCProgram N m)
    {W V_aff : Submodule (ZMod 2) (Fin N → ZMod 2)} (hW_le : W ≤ V_aff)
    (helim_mid : ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
      ∃ (c₁ : ZMod 2) (β₁ : Fin (N + m) → ZMod 2),
        ∀ x : V_aff, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 = c₁ + ∑ j, β₁ j * P_mid.wireZ2 j x.1)
    (helim' : ∀ (c₁ : ZMod 2) (β₁ : Fin (N + m) → ZMod 2),
      IsDegLe 3 (fun x : V_aff => c₁ + ∑ j : Fin (N + m), β₁ j * P_mid.wireZ2 j x.1) →
      ∃ (c₂ : ZMod 2) (β₂ : Fin (N + m) → ZMod 2),
        ∀ x : W, c₁ + ∑ j, β₁ j * P_mid.wireZ2 j x.1 = c₂ + ∑ j, β₂ j * P'.wireZ2 j x.1) :
    ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
      IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
      ∃ (c₂ : ZMod 2) (β₂ : Fin (N + m) → ZMod 2),
        ∀ x : W, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 = c₂ + ∑ j, β₂ j * P'.wireZ2 j x.1 := fun c₀ α h3 => by
  obtain ⟨c₁, β₁, hβ₁⟩ := helim_mid c₀ α
  have h3_mid : IsDegLe 3 (fun x : V_aff => c₁ + ∑ j, β₁ j * P_mid.wireZ2 j x.1) := by
    have hfn : (fun x : V_aff => c₁ + ∑ j, β₁ j * P_mid.wireZ2 j x.1) =
        fun x : V_aff => c₀ + ∑ j, α j * P.wireZ2 j x.1 := funext fun x => (hβ₁ x).symm
    rw [hfn]; exact isDegLe_comp_add (fun x : V_aff => x.1) (fun _ _ => rfl) h3
  obtain ⟨c₂, β₂, hβ₂⟩ := helim' c₁ β₁ h3_mid
  exact ⟨c₂, β₂, fun x => by rw [hβ₁ ⟨x.1, hW_le x.2⟩, hβ₂ x]⟩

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
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄)) ≤ 3150 * C.mcSize := by
  obtain ⟨V_aff, P_mid, hVaff_bud, _, hcnt_mid, h22_mid, helim_mid⟩ := peel_affine_stepped_to_22_program C.program hhyb
  obtain ⟨W₁, P', hW₁_le, hW₁_codim, hP'_deg3, hP'_dim, _, helim'⟩ :=
    unstructured_deg4_collapse_to_deg3_subspace_on P_mid V_aff h22_mid (le_trans hcnt_mid hcnt)
  have h1 : finrank (ZMod 2) V_aff ≤ n * n + n * n := by have := Submodule.finrank_le V_aff; rwa [Module.finrank_fin_fun] at this
  have h2 := Submodule.finrank_mono hW₁_le
  exact mm_tensor_rank_of_deg3_collapse C hcomp W₁ P' hP'_deg3 (by omega)
    (compose_elim_subspace C.program P_mid P' hW₁_le helim_mid helim')

/-- **`[FRONT B HEADLINE 9 — HYBRID (2, 2) + (1, 3)+ QUOTIENT-DIMENSION degQuotDim 3 ≤ t₄ MM_n]`:** -/
theorem track36_hybrid_22_and_affine_stepped_quotient_dim_mm {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hhyb : IsHybrid22AndAffineSteppedProgram C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄) :
    f2MMTensorRank (n - Nat.sqrt (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤ 3150 * C.mcSize := by
  obtain ⟨V_aff, P_mid, hVaff_bud, hdim3_mid, _, h22_mid, helim_mid⟩ := peel_affine_stepped_to_22_program C.program hhyb
  obtain ⟨W₂, P', d_diff, hW₂_le, hd_le, _, hW₂_codim, hP'_deg3, hP'_dim, _, helim'⟩ :=
    quotient_dim_deg4_collapse_to_deg3_subspace P_mid V_aff h22_mid (le_trans hdim3_mid hdim3)
  have h1 : finrank (ZMod 2) V_aff ≤ n * n + n * n := by have := Submodule.finrank_le V_aff; rwa [Module.finrank_fin_fun] at this
  have h2 := Submodule.finrank_mono hW₂_le
  exact mm_tensor_rank_of_deg3_collapse C hcomp W₂ P' hP'_deg3 (by omega)
    (compose_elim_subspace C.program P_mid P' hW₂_le helim_mid helim')

/-- **`[FRONT B HEADLINE 10 — FULL HYBRID (2, 2) + (1, 3)+ MATRIX SQUARING AT SHARP 5/4 n²]`:** -/
theorem track36_hybrid_22_and_affine_stepped_matsq_quarter_nsq {n t₄ : ℕ}
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (hhyb : IsHybrid22AndAffineSteppedProgram C.program)
    (hcnt : deg22GateCount C.program ≤ t₄) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄)) ≤ 3150 * C.mcSize := by
  obtain ⟨V_aff, P_mid, hVaff_bud, _, hcnt_mid, h22_mid, helim_mid⟩ := peel_affine_stepped_to_22_program C.program hhyb
  obtain ⟨W₁, P', hW₁_le, hW₁_codim, hP'_deg3, hP'_dim, _, helim'⟩ :=
    unstructured_deg4_collapse_to_deg3_subspace_on P_mid V_aff h22_mid (le_trans hcnt_mid hcnt)
  have h1 : finrank (ZMod 2) V_aff ≤ n * n := by have := Submodule.finrank_le V_aff; rwa [Module.finrank_fin_fun] at this
  have h2 := Submodule.finrank_mono hW₁_le
  exact matsq_tensor_rank_of_deg3_collapse C hcomp W₁ P' hP'_deg3 (by omega)
    (compose_elim_subspace C.program P_mid P' hW₁_le helim_mid helim')
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)

/-- **`[FRONT B COMPANION — HYBRID (2, 2) + (1, 3)+ QUOTIENT-DIMENSION MATRIX SQUARING AT 5/4 n²]`:** -/
theorem track36_hybrid_22_and_affine_stepped_quotient_dim_matsq {n t₄ : ℕ}
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (hhyb : IsHybrid22AndAffineSteppedProgram C.program)
    (hdim3 : degQuotDim C.program 3 ≤ t₄) :
    f2MMTensorRank (n / 2 - Nat.sqrt (2 * degQuotDim C.program 2 + 4 * t₄ ^ 2 + 8 * t₄)) ≤ 3150 * C.mcSize := by
  obtain ⟨V_aff, P_mid, hVaff_bud, hdim3_mid, _, h22_mid, helim_mid⟩ := peel_affine_stepped_to_22_program C.program hhyb
  obtain ⟨W₂, P', d_diff, hW₂_le, hd_le, _, hW₂_codim, hP'_deg3, hP'_dim, _, helim'⟩ :=
    quotient_dim_deg4_collapse_to_deg3_subspace P_mid V_aff h22_mid (le_trans hdim3_mid hdim3)
  have h1 : finrank (ZMod 2) V_aff ≤ n * n := by have := Submodule.finrank_le V_aff; rwa [Module.finrank_fin_fun] at this
  have h2 := Submodule.finrank_mono hW₂_le
  exact matsq_tensor_rank_of_deg3_collapse C hcomp W₂ P' hP'_deg3 (by omega)
    (compose_elim_subspace C.program P_mid P' hW₂_le helim_mid helim')
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)

end FrontBUnification

/-! ## Section 3: Front C — Pointwise-Sharp Degree-5 Exterior Koszul Rigidity (`Λ² ∧ Λ³ → Λ⁵`, `6s + 2` vs `6s`) -/

section FrontCDeg5Koszul

/-! ### 3.1 Alternating 3-Forms, `Λ² ∧ Λ³ → Λ⁵` Wedge Operator, and Exact `(2, 3)` Boolean Derivative Bridge -/

/-- Alternating trilinear 3-form on an `𝔽₂`-vector space `E`. -/
structure Alt3FormOn (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] : Type _ where
  trilin : E →ₗ[ZMod 2] E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2
  alt12 : ∀ x z, trilin x x z = 0
  alt23 : ∀ x y, trilin x y y = 0

lemma Alt3FormOn.swap12 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (T : Alt3FormOn E) (x y z : E) : T.trilin x y z = T.trilin y x z := by
  have h := T.alt12 (x + y) z
  simp only [map_add, LinearMap.add_apply, T.alt12, zero_add, add_zero] at h
  have h2 : T.trilin x y z + (T.trilin y x z + T.trilin y x z) = (T.trilin y x z + T.trilin x y z) + T.trilin y x z := by ring
  rw [zmod2_add_self, add_zero, h, zero_add] at h2; exact h2

lemma Alt3FormOn.swap23 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (T : Alt3FormOn E) (x y z : E) : T.trilin x y z = T.trilin x z y := by
  have h := T.alt23 x (y + z)
  simp only [map_add, LinearMap.add_apply, T.alt23, zero_add, add_zero] at h
  have h2 : T.trilin x y z + (T.trilin x z y + T.trilin x z y) = (T.trilin x z y + T.trilin x y z) + T.trilin x z y := by ring
  rw [zmod2_add_self, add_zero, h, zero_add] at h2; exact h2

lemma Alt3FormOn.alt13 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (T : Alt3FormOn E) (x y : E) : T.trilin x y x = 0 := by rw [T.swap23, T.alt12]

lemma Alt3FormOn.swap13 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (T : Alt3FormOn E) (x y z : E) : T.trilin x y z = T.trilin z y x := by rw [T.swap12, T.swap23, T.swap12]

/-- Contraction `ι_v T ∈ Λ²(E)` of an alternating 3-form `T ∈ Λ³(E)` by `v ∈ E`. -/
def Alt3FormOn.contract {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (T : Alt3FormOn E) (v : E) : Alt2FormOn E := ⟨T.trilin v, fun x => T.alt23 v x⟩

/-- Exterior wedge product `α ∧ ω ∈ Λ³(E)` of a 1-form `α : E →ₗ ZMod 2` and a 2-form `ω : Alt2FormOn E`. -/
def wedge12ToAlt3 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (α : E →ₗ[ZMod 2] ZMod 2) (ω : Alt2FormOn E) : Alt3FormOn E where
  trilin :=
    { toFun := fun x =>
        { toFun := fun y =>
            { toFun := fun z => wedge12Eval α ω.bilin x y z
              map_add' := fun _ _ => by unfold wedge12Eval; simp only [map_add]; ring
              map_smul' := fun _ _ => by unfold wedge12Eval; simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
          map_add' := fun y₁ y₂ => LinearMap.ext fun z => by
            change wedge12Eval α ω.bilin x (y₁ + y₂) z = wedge12Eval α ω.bilin x y₁ z + wedge12Eval α ω.bilin x y₂ z
            unfold wedge12Eval; simp only [map_add, LinearMap.add_apply]; ring
          map_smul' := fun c y => LinearMap.ext fun z => by
            change wedge12Eval α ω.bilin x (c • y) z = c * wedge12Eval α ω.bilin x y z
            unfold wedge12Eval; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => LinearMap.ext fun z => by
        change wedge12Eval α ω.bilin (x₁ + x₂) y z = wedge12Eval α ω.bilin x₁ y z + wedge12Eval α ω.bilin x₂ y z
        unfold wedge12Eval; simp only [map_add, LinearMap.add_apply]; ring
      map_smul' := fun c x => LinearMap.ext fun y => LinearMap.ext fun z => by
        change wedge12Eval α ω.bilin (c • x) y z = c * wedge12Eval α ω.bilin x y z
        unfold wedge12Eval; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring }
  alt12 := fun x z => by change α x * ω.bilin x z + α x * ω.bilin x z + α z * ω.bilin x x = 0; rw [ω.alt x, mul_zero, add_zero, zmod2_add_self]
  alt23 := fun x y => by change α x * ω.bilin y y + α y * ω.bilin x y + α y * ω.bilin x y = 0; rw [ω.alt y, mul_zero, zero_add, zmod2_add_self]

/-- Coordinate-free `Λ² ∧ Λ³ → Λ⁵` wedge evaluation (the 10-term `C(5, 2)` alternating sum over `𝔽₂`). -/
def wedge23EvalBilin {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (T : E →ₗ[ZMod 2] E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (v₁ v₂ v₃ v₄ v₅ : E) : ZMod 2 :=
  B v₁ v₂ * T v₃ v₄ v₅ + B v₁ v₃ * T v₂ v₄ v₅ + B v₁ v₄ * T v₂ v₃ v₅ + B v₁ v₅ * T v₂ v₃ v₄ +
  B v₂ v₃ * T v₁ v₄ v₅ + B v₂ v₄ * T v₁ v₃ v₅ + B v₂ v₅ * T v₁ v₃ v₄ +
  B v₃ v₄ * T v₁ v₂ v₅ + B v₃ v₅ * T v₁ v₂ v₄ + B v₄ v₅ * T v₁ v₂ v₃

lemma wedge23EvalBilin_contraction_on_ker {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (T : E →ₗ[ZMod 2] E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    {v w₁ w₂ w₃ w₄ : E}
    (h1 : B v w₁ = 0) (h2 : B v w₂ = 0) (h3 : B v w₃ = 0) (h4 : B v w₄ = 0) :
    wedge23EvalBilin B T v w₁ w₂ w₃ w₄ = wedge22EvalBilin B (T v) w₁ w₂ w₃ w₄ := by
  unfold wedge23EvalBilin wedge22EvalBilin; rw [h1, h2, h3, h4]; ring

lemma wedge23EvalBilin_sum_right {E ι : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (s : Finset ι)
    (T : ι → E →ₗ[ZMod 2] E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (v₁ v₂ v₃ v₄ v₅ : E) :
    wedge23EvalBilin B (∑ i ∈ s, T i) v₁ v₂ v₃ v₄ v₅ =
      ∑ i ∈ s, wedge23EvalBilin B (T i) v₁ v₂ v₃ v₄ v₅ := by
  unfold wedge23EvalBilin
  simp only [LinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]

lemma wedge23EvalBilin_wedge12_expand {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω₁ ω₂ : Alt2FormOn E) (α : E →ₗ[ZMod 2] ZMod 2) (v₁ v₂ v₃ v₄ v₅ : E) :
    wedge23EvalBilin ω₁.bilin (wedge12ToAlt3 α ω₂).trilin v₁ v₂ v₃ v₄ v₅ =
      α v₁ * wedge22EvalBilin ω₁.bilin ω₂.bilin v₂ v₃ v₄ v₅ + α v₂ * wedge22EvalBilin ω₁.bilin ω₂.bilin v₁ v₃ v₄ v₅ +
      α v₃ * wedge22EvalBilin ω₁.bilin ω₂.bilin v₁ v₂ v₄ v₅ + α v₄ * wedge22EvalBilin ω₁.bilin ω₂.bilin v₁ v₂ v₃ v₅ +
      α v₅ * wedge22EvalBilin ω₁.bilin ω₂.bilin v₁ v₂ v₃ v₄ := by
  simp only [wedge23EvalBilin, wedge12ToAlt3, LinearMap.coe_mk, AddHom.coe_mk, wedge12Eval, wedge22EvalBilin]; ring

/-- Coordinate-free 5-form syzygy `∑_i ω_i ∧ τ_i = 0` in `Λ⁵(E)`. -/
def IsFiveFormSyzygyOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E) (τ : Fin s → Alt3FormOn E) : Prop :=
  ∀ v₁ v₂ v₃ v₄ v₅ : E, ∑ i : Fin s, wedge23EvalBilin (ω i).bilin (τ i).trilin v₁ v₂ v₃ v₄ v₅ = 0

/-- Coordinate-free degree-5 Koszul-trivial syzygy `τ_i = ∑_j α_{ij} ∧ ω_j` with `α_{ij} = α_{ji} ∈ E*`. -/
def IsFiveFormKoszulOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E) (τ : Fin s → Alt3FormOn E) : Prop :=
  ∃ A : Fin s → Fin s → (E →ₗ[ZMod 2] ZMod 2),
    (∀ i j, A i j = A j i) ∧
    ∀ i, (τ i).trilin = ∑ j : Fin s, (wedge12ToAlt3 (A i j) (ω j)).trilin

/-- Every Koszul-trivial tuple `τ_i = ∑_j α_{ij} ∧ ω_j` (`α_{ij} = α_{ji}`) is automatically a 5-form syzygy. -/
theorem isFiveFormSyzygyOn_of_koszul {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    {ω : Fin s → Alt2FormOn E} {τ : Fin s → Alt3FormOn E}
    (hk : IsFiveFormKoszulOn ω τ) : IsFiveFormSyzygyOn ω τ := by
  obtain ⟨A, hsymm, hA⟩ := hk
  intro v₁ v₂ v₃ v₄ v₅
  have hterm : ∀ i j : Fin s,
      wedge23EvalBilin (ω i).bilin (wedge12ToAlt3 (A i j) (ω j)).trilin v₁ v₂ v₃ v₄ v₅ =
      wedge23EvalBilin (ω j).bilin (wedge12ToAlt3 (A j i) (ω i)).trilin v₁ v₂ v₃ v₄ v₅ := fun i j => by
    rw [wedge23EvalBilin_wedge12_expand, wedge23EvalBilin_wedge12_expand, hsymm i j]
    simp_rw [wedge22EvalBilin_comm (ω i).bilin (ω j).bilin]
  have hdiag : ∀ i : Fin s,
      wedge23EvalBilin (ω i).bilin (wedge12ToAlt3 (A i i) (ω i)).trilin v₁ v₂ v₃ v₄ v₅ = 0 := fun i => by
    rw [wedge23EvalBilin_wedge12_expand]; simp_rw [wedge22EvalBilin_self]; ring
  have hexp : ∑ i : Fin s, wedge23EvalBilin (ω i).bilin (τ i).trilin v₁ v₂ v₃ v₄ v₅ =
      ∑ i : Fin s, ∑ j : Fin s, wedge23EvalBilin (ω i).bilin (wedge12ToAlt3 (A i j) (ω j)).trilin v₁ v₂ v₃ v₄ v₅ :=
    Finset.sum_congr rfl fun i _ => by rw [hA i, wedge23EvalBilin_sum_right]
  rw [hexp]
  let F : Fin s → Fin s → ZMod 2 := fun i j =>
    wedge23EvalBilin (ω i).bilin (wedge12ToAlt3 (A i j) (ω j)).trilin v₁ v₂ v₃ v₄ v₅
  change ∑ i : Fin s, ∑ j : Fin s, F i j = 0
  have hpair : ∑ p : Fin s × Fin s, F p.1 p.2 = 0 := by
    have hsplit : (Finset.univ : Finset (Fin s × Fin s)) =
        (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2) ∪
        ((Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
         (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1)) := by
      ext ⟨i, j⟩; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hd1 : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2)
        ((Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪ (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp2 with h | h <;> exact (ne_of_lt h) (by simpa [eq_comm] using hp1)
    have hd2 : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2)
        (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact lt_asymm h1 h2
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
    have h0 : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 = p.2), F p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun p hp => by
        have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
        rw [← heq]; exact hdiag p.1
    have hsym : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2), F p.1 p.2 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.2 < p.1), F p.1 p.2 :=
      Finset.sum_bij (fun p _ => (p.2, p.1))
        (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
        (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
        (fun p _ => hterm p.1 p.2)
    rw [h0, zero_add, hsym, zmod2_add_self]
  rwa [Fintype.sum_prod_type] at hpair

/-- Every cubic Boolean function `IsDegLe 3 c` has a canonical alternating trilinear 3rd derivative `Alt3FormOn E`. -/
lemma f2Deriv_three_eq_alt3_of_isDegLe3 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {c : E → ZMod 2} (hc : IsDegLe 3 c) :
    ∃ T : Alt3FormOn E, ∀ a b d x, f2Deriv a (f2Deriv b (f2Deriv d c)) x = T.trilin a b d := by
  have hindep : ∀ a b d x, f2Deriv a (f2Deriv b (f2Deriv d c)) x = f2Deriv a (f2Deriv b (f2Deriv d c)) 0 := by
    intro a b d x
    have h0 := hc ![x, a, b, d] 0
    change f2Deriv a (f2Deriv b (f2Deriv d c)) (0 + x) + f2Deriv a (f2Deriv b (f2Deriv d c)) 0 = 0 at h0
    rw [zero_add] at h0
    calc f2Deriv a (f2Deriv b (f2Deriv d c)) x
        = (f2Deriv a (f2Deriv b (f2Deriv d c)) x + f2Deriv a (f2Deriv b (f2Deriv d c)) 0) +
          f2Deriv a (f2Deriv b (f2Deriv d c)) 0 := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = f2Deriv a (f2Deriv b (f2Deriv d c)) 0 := by rw [h0, zero_add]
  let F : E → E → E → ZMod 2 := fun a b d => f2Deriv a (f2Deriv b (f2Deriv d c)) 0
  have hadd1 : ∀ a₁ a₂ b d, F (a₁ + a₂) b d = F a₁ b d + F a₂ b d := fun a₁ a₂ b d => by
    obtain ⟨L, k, hLk⟩ := (isDegLe_one_iff_affine (f2Deriv b (f2Deriv d c))).mp (isDegLe_deriv (isDegLe_deriv hc d) b)
    have hval : ∀ u, F u b d = L u := fun u => by
      change f2Deriv b (f2Deriv d c) (0 + u) + f2Deriv b (f2Deriv d c) 0 = L u
      rw [zero_add, hLk u, hLk 0, map_zero, zero_add]
      calc L u + k + k = L u + (k + k) := by ring
        _ = L u := by rw [zmod2_add_self, add_zero]
    rw [hval, hval, hval, map_add]
  have hswap12 : ∀ a b d, F a b d = F b a d := fun a b d => by dsimp only [F]; rw [f2Deriv_comm a b]
  have hswap23 : ∀ a b d, F a b d = F a d b := fun a b d => by dsimp only [F]; rw [f2Deriv_comm b d]
  have hsmul1 : ∀ (r : ZMod 2) a b d, F (r • a) b d = r * F a b d := fun r a b d => by
    rcases zmod2_eq_zero_or_one r with rfl | rfl
    · simp only [zero_smul, zero_mul, F, f2Deriv, add_zero, zmod2_add_self]
    · simp only [one_smul, one_mul]
  let T : Alt3FormOn E :=
    { trilin :=
        { toFun := fun a =>
            { toFun := fun b =>
                { toFun := fun d => F a b d
                  map_add' := fun d₁ d₂ => by rw [hswap23 a b (d₁ + d₂), hswap12 a (d₁ + d₂), hadd1, hswap12 d₁ a, hswap23 a d₁ b, hswap12 d₂ a, hswap23 a d₂ b]
                  map_smul' := fun r d => by rw [hswap23 a b, hswap12 a, hsmul1, hswap12, hswap23]; rfl }
              map_add' := fun b₁ b₂ => LinearMap.ext fun d => by change F a (b₁ + b₂) d = F a b₁ d + F a b₂ d; rw [hswap12 a (b₁ + b₂), hadd1, hswap12 b₁ a, hswap12 b₂ a]
              map_smul' := fun r b => LinearMap.ext fun d => by change F a (r • b) d = r * F a b d; rw [hswap12 a, hsmul1, hswap12] }
          map_add' := fun a₁ a₂ => LinearMap.ext fun b => LinearMap.ext fun d => hadd1 a₁ a₂ b d
          map_smul' := fun r a => LinearMap.ext fun b => LinearMap.ext fun d => hsmul1 r a b d }
      alt12 := fun a d => congrFun (f2Deriv_self a (f2Deriv d c)) 0
      alt23 := fun a b => by change f2Deriv a (f2Deriv b (f2Deriv b c)) 0 = 0; rw [f2Deriv_self b c]; simp [f2Deriv] }
  exact ⟨T, fun a b d x => hindep a b d x⟩

/-- **`[EXACT (2, 3) DEGREE-5 ALGEBRAIC BRIDGE]`:**
For ANY quadratic `q` (polar form `B`) and cubic `c` (3rd-derivative `T`), the 5th discrete Boolean
derivative of `q · c` equals the exterior 5-form wedge product `wedge23EvalBilin B T` identically! -/
theorem f2Deriv_five_quad_mul_cubic {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {q c : E → ZMod 2} (hq : IsDegLe 2 q) (hc : IsDegLe 3 c)
    {B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2} (hB : ∀ x y, B x y = polarForm q x y)
    {T : Alt3FormOn E} (hT : ∀ a b d x, f2Deriv a (f2Deriv b (f2Deriv d c)) x = T.trilin a b d)
    (v₁ v₂ v₃ v₄ v₅ x : E) :
    f2DerivIter ![v₁, v₂, v₃, v₄, v₅] (fun z => q z * c z) x =
      wedge23EvalBilin B T.trilin v₁ v₂ v₃ v₄ v₅ := by
  change f2DerivIter ![v₁, v₂, v₃, v₄] (f2Deriv v₅ (fun z => q z * c z)) x = _
  have hstep5 : f2Deriv v₅ (fun z => q z * c z) =
      (fun z => f2Deriv v₅ q z * c z) + (fun z => q z * f2Deriv v₅ c z) +
      (fun z => f2Deriv v₅ q z * f2Deriv v₅ c z) := funext fun z => f2Deriv_mul_symm v₅ q c z
  rw [hstep5, f2DerivIter_add, f2DerivIter_add, Pi.add_apply, Pi.add_apply]
  have hcross5 : f2DerivIter ![v₁, v₂, v₃, v₄] (fun z => f2Deriv v₅ q z * f2Deriv v₅ c z) x = 0 :=
    (isDegLe_mul (isDegLe_deriv hq v₅) (isDegLe_deriv hc v₅)) ![v₁, v₂, v₃, v₄] x
  rw [hcross5, add_zero]
  have hpol_c5 : ∀ y z, T.trilin v₅ y z = polarForm (f2Deriv v₅ c) y z := fun y z => by
    rw [← f2Deriv_two_eq_polarForm_of_isDegLe2 (isDegLe_deriv hc v₅) y z 0, hT y z v₅ 0, T.swap12, T.swap23]
  have hpart2 : f2DerivIter ![v₁, v₂, v₃, v₄] (fun z => q z * f2Deriv v₅ c z) x =
      wedge22EvalBilin B (T.trilin v₅) v₁ v₂ v₃ v₄ :=
    quad_mul_deg4_part_eq_wedge hq (isDegLe_deriv hc v₅) hB hpol_c5 v₁ v₂ v₃ v₄ x
  rw [hpart2]
  change f2Deriv v₁ (f2Deriv v₂ (f2Deriv v₃ (f2Deriv v₄ (fun z => f2Deriv v₅ q z * c z)))) x + _ = _
  have hstep4 : f2Deriv v₄ (fun z => f2Deriv v₅ q z * c z) =
      (fun z => f2Deriv v₄ (f2Deriv v₅ q) z * c z) + (fun z => f2Deriv v₅ q z * f2Deriv v₄ c z) +
      (fun z => f2Deriv v₄ (f2Deriv v₅ q) z * f2Deriv v₄ c z) := funext fun z => f2Deriv_mul_symm v₄ _ _ z
  rw [hstep4]; simp only [f2Deriv_add, Pi.add_apply]
  have hcross4 : f2Deriv v₁ (f2Deriv v₂ (f2Deriv v₃ (fun z => f2Deriv v₄ (f2Deriv v₅ q) z * f2Deriv v₄ c z))) x = 0 :=
    (isDegLe_mul (isDegLe_deriv (isDegLe_deriv hq v₅) v₄) (isDegLe_deriv hc v₄)) ![v₁, v₂, v₃] x
  rw [hcross4, add_zero]
  have hq45 : (fun z => f2Deriv v₄ (f2Deriv v₅ q) z * c z) = fun z => B v₄ v₅ * c z :=
    funext fun z => by rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hq, hB]
  rw [hq45, f2Deriv_smul, f2Deriv_smul, f2Deriv_smul]; dsimp only
  rw [hT v₁ v₂ v₃ x, f2Deriv_three_mul_deg1_deg2 (isDegLe_deriv hq v₅) (isDegLe_deriv hc v₄) v₁ v₂ v₃ x]
  have hq_pair : ∀ u, f2Deriv u (f2Deriv v₅ q) x = B u v₅ := fun u => by
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hq, hB]
  have hc_pair : ∀ u w, polarForm (f2Deriv v₄ c) u w = T.trilin u w v₄ := fun u w => by
    rw [← f2Deriv_two_eq_polarForm_of_isDegLe2 (isDegLe_deriv hc v₄) u w 0, hT u w v₄ 0]
  rw [hq_pair v₁, hq_pair v₂, hq_pair v₃, hc_pair v₂ v₃, hc_pair v₁ v₃, hc_pair v₁ v₂]
  have hsymT : ∀ a b, T.trilin v₅ a b = T.trilin a b v₅ := fun a b => by rw [T.swap12, T.swap23]
  unfold wedge22EvalBilin wedge23EvalBilin
  rw [hsymT v₃ v₄, hsymT v₂ v₄, hsymT v₂ v₃, hsymT v₁ v₂, hsymT v₁ v₃, hsymT v₁ v₄]; ring

/-- **`[EXACT (2, 3) DEGREE-5 SUM EQUIVALENCE]`:**
A sum of `(2, 3)` degree-5 gates `∑_{i=1}^s q_i · c_i` drops to degree `≤ 4` (`IsDegLe 4`)
if and only if their top-degree exterior forms satisfy the 5-form syzygy `∑_i ω_i ∧ τ_i = 0` in `Λ⁵(E)`! -/
theorem sum_quad_mul_cubic_isDegLe4_iff_syzygy {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    {q c : Fin s → E → ZMod 2} (hq : ∀ i, IsDegLe 2 (q i)) (hc : ∀ i, IsDegLe 3 (c i))
    {ω : Fin s → Alt2FormOn E} {τ : Fin s → Alt3FormOn E}
    (hω : ∀ i x y, (ω i).bilin x y = polarForm (q i) x y)
    (hτ : ∀ i a b d x, f2Deriv a (f2Deriv b (f2Deriv d (c i))) x = (τ i).trilin a b d) :
    IsDegLe 4 (fun x => ∑ i : Fin s, q i x * c i x) ↔ IsFiveFormSyzygyOn ω τ := by
  constructor
  · intro h4 v₁ v₂ v₃ v₄ v₅
    have h0 := h4 ![v₁, v₂, v₃, v₄, v₅] 0
    rw [f2DerivIter_sum] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => (f2Deriv_five_quad_mul_cubic (hq i) (hc i) (hω i) (hτ i) v₁ v₂ v₃ v₄ v₅ 0).symm
  · intro hsyz dirs x
    have hd : dirs = ![dirs 0, dirs 1, dirs 2, dirs 3, dirs 4] := funext fun i => by fin_cases i <;> rfl
    rw [hd, f2DerivIter_sum]
    have hsum : (∑ i : Fin s, f2DerivIter ![dirs 0, dirs 1, dirs 2, dirs 3, dirs 4] (fun z => q i z * c i z) x) =
        ∑ i : Fin s, wedge23EvalBilin (ω i).bilin (τ i).trilin (dirs 0) (dirs 1) (dirs 2) (dirs 3) (dirs 4) :=
      Finset.sum_congr rfl fun i _ => f2Deriv_five_quad_mul_cubic (hq i) (hc i) (hω i) (hτ i) _ _ _ _ _ x
    rw [hsum]; exact hsyz _ _ _ _ _

/-! ### 3.2 Local-to-Zero 3-Form Lemma (`3s + 1`) & Flagship Degree-5 Koszul Rigidity (`6s + 2`) -/

/-- Dual-span disjointness implies kernel-intersection sum equals `⊤`:
if `span(f) ⊓ span(g) = ⊥` in `E*`, then `(⋂ ker f_i) ⊔ (⋂ ker g_i) = ⊤`. -/
private lemma sup_iInf_ker_eq_top_of_disjoint_span
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (f g : Fin s → (E →ₗ[ZMod 2] ZMod 2))
    (hdisj : Submodule.span (ZMod 2) (Set.range f) ⊓ Submodule.span (ZMod 2) (Set.range g) = ⊥) :
    (⨅ i : Fin s, LinearMap.ker (f i)) ⊔ (⨅ i : Fin s, LinearMap.ker (g i)) = ⊤ := by
  let H := (⨅ i : Fin s, LinearMap.ker (f i)) ⊔ (⨅ i : Fin s, LinearMap.ker (g i))
  by_contra hne
  have hq_pos : 0 < finrank (ZMod 2) (E ⧸ H) := by
    by_contra h0; push Not at h0
    have hbot : finrank (ZMod 2) (E ⧸ H) = 0 := by omega
    have hsub : Subsingleton (E ⧸ H) := Module.finrank_zero_iff.mp hbot
    apply hne; rw [eq_top_iff]; intro x _
    exact (Submodule.Quotient.mk_eq_zero H).mp (Subsingleton.elim (Submodule.Quotient.mk x) 0)
  let bQ := Module.finBasis (ZMod 2) (E ⧸ H)
  let ℓ : E →ₗ[ZMod 2] ZMod 2 := (bQ.coord ⟨0, hq_pos⟩).comp H.mkQ
  have hℓ_ne : ℓ ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective H (bQ ⟨0, hq_pos⟩)
    have h1 := LinearMap.congr_fun h0 x
    change bQ.coord ⟨0, hq_pos⟩ (Submodule.Quotient.mk x) = 0 at h1
    rw [hx, bQ.coord_apply, bQ.repr_self, Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  have hℓ_f : ℓ ∈ Submodule.span (ZMod 2) (Set.range f) := by
    obtain ⟨a, ha⟩ := exists_linComb_of_iInf_ker_le_ker ℓ f fun x hx => by
      change bQ.coord ⟨0, hq_pos⟩ (Submodule.Quotient.mk x) = 0
      rw [(Submodule.Quotient.mk_eq_zero H).mpr (Submodule.mem_sup_left hx), map_zero]
    rw [ha]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hℓ_g : ℓ ∈ Submodule.span (ZMod 2) (Set.range g) := by
    obtain ⟨a, ha⟩ := exists_linComb_of_iInf_ker_le_ker ℓ g fun x hx => by
      change bQ.coord ⟨0, hq_pos⟩ (Submodule.Quotient.mk x) = 0
      rw [(Submodule.Quotient.mk_eq_zero H).mpr (Submodule.mem_sup_right hx), map_zero]
    rw [ha]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hmem : ℓ ∈ (⊥ : Submodule (ZMod 2) (E →ₗ[ZMod 2] ZMod 2)) := hdisj ▸ ⟨hℓ_f, hℓ_g⟩
  rw [Submodule.mem_bot] at hmem; exact hℓ_ne hmem

/-- Pigeonhole disjoint-span splitting on any codimension-`≤ s` subspace `U ≤ E` under `min_rank ≥ 3s + 1`. -/
private lemma exists_disjoint_span_split
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      3 * s + 1 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (U : Submodule (ZMod 2) E) (hU : finrank (ZMod 2) E - finrank (ZMod 2) U ≤ s)
    (u : E) (v : U) :
    ∃ y z : U, v = y + z ∧
      Submodule.span (ZMod 2) (Set.range fun i => (ω i).bilin y.1) ⊓
        Submodule.span (ZMod 2) (Set.range fun i => (ω i).bilin u) = ⊥ ∧
      Submodule.span (ZMod 2) (Set.range fun i => (ω i).bilin z.1) ⊓
        Submodule.span (ZMod 2) (Set.range fun i => (ω i).bilin u) = ⊥ := by
  classical
  let _ : Fintype U := Fintype.ofEquiv _ (Module.finBasis (ZMod 2) U).equivFun.toEquiv.symm
  let Su : Submodule (ZMod 2) (E →ₗ[ZMod 2] ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range fun i : Fin s => (ω i).bilin u)
  let Bad : Finset U := Finset.univ.filter fun x : U =>
    Submodule.span (ZMod 2) (Set.range fun i : Fin s => (ω i).bilin x.1) ⊓ Su ≠ ⊥
  let Good : Finset U := Finset.univ.filter fun x : U =>
    Submodule.span (ZMod 2) (Set.range fun i : Fin s => (ω i).bilin x.1) ⊓ Su = ⊥
  have hcardU : Fintype.card U = 2 ^ finrank (ZMod 2) U := by
    rw [Fintype.card_congr (Module.finBasis (ZMod 2) U).equivFun.toEquiv, card_fin_fun_zmod2]
  have hBad_lt : 2 * Bad.card < Fintype.card U := by
    by_cases hs0 : s = 0
    · subst hs0
      have hB0 : Bad = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
        have hne := (Finset.mem_filter.mp hx).2; rw [show Submodule.span (ZMod 2) (Set.range fun i : Fin 0 => (ω i).bilin x.1) = ⊥ by simp, bot_inf_eq] at hne; exact hne rfl
      rw [hB0, Finset.card_empty, mul_zero, hcardU]; exact pow_pos (by omega) _
    · let Pairs : Finset ((Fin s → ZMod 2) × (Fin s → ZMod 2)) := (Finset.univ.filter fun c : Fin s → ZMod 2 => c ≠ 0) ×ˢ Finset.univ
      let fiber : (Fin s → ZMod 2) × (Fin s → ZMod 2) → Finset U := fun cd =>
        Finset.univ.filter fun x : U => (∑ i : Fin s, cd.1 i • (ω i).bilin) x.1 = ∑ j : Fin s, cd.2 j • (ω j).bilin u
      have hBad_sub : Bad ⊆ Pairs.biUnion fiber := fun x hx => by
        have hne := (Finset.mem_filter.mp hx).2
        have ⟨ℓ, hℓ_mem, hℓ_ne⟩ : ∃ ℓ ∈ Submodule.span (ZMod 2) (Set.range fun i => (ω i).bilin x.1) ⊓ Su, ℓ ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (eq_bot_iff.mpr fun ℓ hℓ => by rw [Submodule.mem_bot]; exact hall ℓ hℓ)
        have hℓ1 : ℓ ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin s => (ω i).bilin x.1) := hℓ_mem.1
        have hℓ2 : ℓ ∈ Su := hℓ_mem.2
        rw [Submodule.mem_span_range_iff_exists_fun] at hℓ1 hℓ2
        obtain ⟨c, hc⟩ := hℓ1; obtain ⟨d, hd⟩ := hℓ2
        have hc_ne : c ≠ 0 := fun h0 => hℓ_ne (by subst h0; simp [← hc])
        refine Finset.mem_biUnion.mpr ⟨(c, d), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_ne⟩, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [show (∑ i : Fin s, c i • (ω i).bilin) x.1 = ∑ i : Fin s, c i • (ω i).bilin x.1 from LinearMap.ext fun _ => by simp [LinearMap.sum_apply, LinearMap.smul_apply], hc, ← hd]
      have hfiber_card : ∀ cd ∈ Pairs, (fiber cd).card ≤ 2 ^ (finrank (ZMod 2) E - (3 * s + 1)) := fun cd hcd => by
        have hc_ne : cd.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hcd).1).2
        let B : E →ₗ[ZMod 2] (E →ₗ[ZMod 2] ZMod 2) := ∑ i : Fin s, cd.1 i • (ω i).bilin
        let K := LinearMap.ker B
        let _ : Fintype K := Fintype.ofEquiv _ (Module.finBasis (ZMod 2) K).equivFun.toEquiv.symm
        have hK_card : Fintype.card K ≤ 2 ^ (finrank (ZMod 2) E - (3 * s + 1)) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker B
          have hrk_B : 3 * s + 1 ≤ finrank (ZMod 2) (LinearMap.range B) := hrk cd.1 hc_ne
          rw [Fintype.card_congr (Module.finBasis (ZMod 2) K).equivFun.toEquiv, card_fin_fun_zmod2]
          exact Nat.pow_le_pow_right (by omega) (by change finrank (ZMod 2) (LinearMap.ker B) ≤ _; omega)
        by_cases hemp : (fiber cd).Nonempty
        · obtain ⟨x₀, hx₀⟩ := hemp; have hx₀_eq := (Finset.mem_filter.mp hx₀).2
          have hinj : ∀ x ∈ fiber cd, x.1 - x₀.1 ∈ K := fun x hx => by change B (x.1 - x₀.1) = 0; rw [map_sub, (Finset.mem_filter.mp hx).2, hx₀_eq, sub_self]
          refine le_trans (Finset.card_le_card_of_injOn (fun x => if h : x ∈ fiber cd then ⟨x.1 - x₀.1, hinj x h⟩ else 0)
            (fun _ _ => Finset.mem_univ _) fun x₁ hx₁ x₂ hx₂ heq => ?_) hK_card
          have h1 : x₁ ∈ fiber cd := hx₁; have h2 : x₂ ∈ fiber cd := hx₂
          dsimp only at heq; simp only [h1, h2, ↓reduceDIte] at heq; exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val heq))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; exact Nat.zero_le _
      have hcard_le : Bad.card ≤ Pairs.card * 2 ^ (finrank (ZMod 2) E - (3 * s + 1)) :=
        le_trans (Finset.card_le_card hBad_sub) (le_trans Finset.card_biUnion_le (by simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hfiber_card))
      have hPairs_lt : Pairs.card < 2 ^ (2 * s) := by
        have hc1 : (Finset.univ.filter fun c : Fin s → ZMod 2 => c ≠ 0).card < 2 ^ s := by
          have hss : (Finset.univ.filter fun c : Fin s → ZMod 2 => c ≠ 0) ⊂ Finset.univ :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
              have h0 : (0 : Fin s → ZMod 2) ∈ Finset.univ.filter (fun c : Fin s → ZMod 2 => c ≠ 0) := by rw [heq]; exact Finset.mem_univ 0
              exact (Finset.mem_filter.mp h0).2 rfl⟩
          simpa [card_fin_fun_zmod2] using Finset.card_lt_card hss
        rw [Finset.card_product, Finset.card_univ, card_fin_fun_zmod2]
        have hmul := Nat.mul_lt_mul_of_pos_right hc1 (pow_pos (by omega : 0 < 2) s)
        rwa [← pow_add, show s + s = 2 * s by omega] at hmul
      have hdim_ge : 3 * s + 1 ≤ finrank (ZMod 2) E := by
        have h1 := hrk (fun _ => 1) fun h0 => by have := congrFun h0 ⟨0, Nat.pos_of_ne_zero hs0⟩; simp at this
        have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, (1 : ZMod 2) • (ω i).bilin); omega
      calc 2 * Bad.card ≤ 2 * (Pairs.card * 2 ^ (finrank (ZMod 2) E - (3 * s + 1))) := Nat.mul_le_mul_left 2 hcard_le
        _ < 2 * (2 ^ (2 * s) * 2 ^ (finrank (ZMod 2) E - (3 * s + 1))) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hPairs_lt (pow_pos (by omega) _)) (by omega)
        _ = 2 ^ (2 * s + 1 + (finrank (ZMod 2) E - (3 * s + 1))) := by rw [pow_add, pow_succ]; ring
        _ ≤ 2 ^ finrank (ZMod 2) U := Nat.pow_le_pow_right (by omega) (by omega)
        _ = Fintype.card U := hcardU.symm
  have hGood_gt : Fintype.card U < 2 * Good.card := by
    have hd : Disjoint Bad Good := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hsum : Bad.card + Good.card = Fintype.card U := by
      rw [← Finset.card_union_of_disjoint hd, show Bad ∪ Good = Finset.univ from Finset.ext fun x => by simp [Bad, Good, ne_or_eq], Finset.card_univ]
    omega
  let shiftG : Finset U := Good.image (fun x => v + x)
  have hshift_card : shiftG.card = Good.card := Finset.card_image_of_injective Good fun _ _ h => add_left_cancel h
  have hinter : (Good ∩ shiftG).Nonempty := by
    by_contra hemp
    have hle : (Good ∪ shiftG).card ≤ Fintype.card U := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)), hshift_card] at hle; omega
  obtain ⟨y, hy⟩ := hinter
  obtain ⟨z, hzG, hzy⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
  have hzz : z + z = 0 := by have h := add_smul (1 : ZMod 2) (1 : ZMod 2) z; rw [show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul, one_smul] at h; exact h.symm
  exact ⟨y, z, by rw [← hzy]; calc v = v + (z + z) := by rw [hzz, add_zero]
                                 _ = v + z + z := by abel,
    (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2, (Finset.mem_filter.mp hzG).2⟩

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
    T.trilin = 0 := by
  let H : E → Submodule (ZMod 2) E := fun v => ⨅ i : Fin s, LinearMap.ker ((ω i).bilin v)
  let S : E → Submodule (ZMod 2) (E →ₗ[ZMod 2] ZMod 2) := fun v =>
    Submodule.span (ZMod 2) (Set.range fun i : Fin s => (ω i).bilin v)
  have hsym_H : ∀ {u v : E}, v ∈ H u → u ∈ H v := fun {u v} hv => by
    rw [Submodule.mem_iInf] at hv ⊢; intro i; change (ω i).bilin v u = 0; rw [(ω i).symm]; exact hv i
  -- Step 1: If `v ∈ H u` and `S u ⊓ S v = ⊥`, then `T u v w = 0` for all `w`.
  have hstep1 : ∀ {u v : E}, v ∈ H u → S u ⊓ S v = ⊥ → ∀ w : E, T.trilin u v w = 0 := fun {u v} hvu hdisj w => by
    have htop := sup_iInf_ker_eq_top_of_disjoint_span (fun i => (ω i).bilin u) (fun i => (ω i).bilin v) hdisj
    have hw : w ∈ H u ⊔ H v := htop ▸ trivial
    rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [map_add, hloc u v w₁ hvu hw₁, zero_add, T.swap12, hloc v u w₂ (hsym_H hvu) hw₂]
  -- Step 2: For ANY `v ∈ H u` and ANY `w : E`, `T u v w = 0`.
  have hstep2 : ∀ {u v : E}, v ∈ H u → ∀ w : E, T.trilin u v w = 0 := fun {u v} hvu w => by
    have hcod : finrank (ZMod 2) E - finrank (ZMod 2) (H u) ≤ s := codim_iInf_ker_le (fun i => (ω i).bilin u)
    obtain ⟨y, z, hyz, hy_d, hz_d⟩ := exists_disjoint_span_split ω hrk (H u) hcod u ⟨v, hvu⟩
    have hv_eq : v = y.1 + z.1 := congrArg Subtype.val hyz
    rw [hv_eq, map_add, LinearMap.add_apply, hstep1 y.2 (by rwa [inf_comm]), hstep1 z.2 (by rwa [inf_comm]), add_zero]
  -- Step 3: If `S u ⊓ S v = ⊥`, then `T u v w = 0` for all `w`.
  have hstep3 : ∀ {u v : E}, S u ⊓ S v = ⊥ → ∀ w : E, T.trilin u v w = 0 := fun {u v} hdisj w => by
    have htop := sup_iInf_ker_eq_top_of_disjoint_span (fun i => (ω i).bilin u) (fun i => (ω i).bilin v) hdisj
    have hw : w ∈ H u ⊔ H v := htop ▸ trivial
    rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [map_add, T.swap23 u v w₁, hstep2 hw₁ v, zero_add, T.swap12 u v w₂, T.swap23 v u w₂, hstep2 hw₂ u]
  -- Step 4: Arbitrary `(u, v, w)` by splitting `v` inside `⊤`.
  refine LinearMap.ext fun u => LinearMap.ext fun v => LinearMap.ext fun w => ?_
  have hcod_top : finrank (ZMod 2) E - finrank (ZMod 2) (⊤ : Submodule (ZMod 2) E) ≤ s := by
    rw [finrank_top, Nat.sub_self]; exact Nat.zero_le s
  obtain ⟨y, z, hyz, hy_d, hz_d⟩ := exists_disjoint_span_split ω hrk ⊤ hcod_top u ⟨v, trivial⟩
  have hv_eq : v = y.1 + z.1 := congrArg Subtype.val hyz
  rw [hv_eq, map_add, LinearMap.add_apply, hstep3 (by rwa [inf_comm]), hstep3 (by rwa [inf_comm]), add_zero]; rfl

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
    IsFiveFormKoszulOn ω τ := by
  let H : E → Submodule (ZMod 2) E := fun v => ⨅ j : Fin s, LinearMap.ker ((ω j).bilin v)
  -- Step 1: On each `H v` (codim ≤ s, min_rank ≥ 4s + 2), Track 35's 4-form Koszul rigidity gives symmetric `α v`.
  have hloc_ex : ∀ v : E, ∃ α : Fin s → Fin s → ZMod 2,
      (∀ i j, α i j = α j i) ∧
      ∀ (i : Fin s) (y z : H v), (τ i).trilin v y.1 z.1 = ∑ j : Fin s, α i j * (ω j).bilin y.1 z.1 := fun v => by
    have hHv_cod : finrank (ZMod 2) E - finrank (ZMod 2) (H v) ≤ s := codim_iInf_ker_le (fun j => (ω j).bilin v)
    have hrk_Hv : ∀ c : Fin s → ZMod 2, c ≠ 0 →
        4 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ j : Fin s, c j • ((ω j).restrict (H v)).bilin)) := fun c hc => by
      have hres : (∑ j : Fin s, c j • ((ω j).restrict (H v)).bilin) = restrictBilin (∑ j : Fin s, c j • (ω j).bilin) (H v) :=
        LinearMap.ext fun x => LinearMap.ext fun y => by simp [Alt2FormOn.restrict, restrictBilin, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [hres]; have h1 := finrank_range_restrict_ge (∑ j : Fin s, c j • (ω j).bilin) (H v); have h2 := hrk c hc; omega
    have h4_Hv : IsFourFormSyzygyOn (fun i => (ω i).restrict (H v)) (fun i => ((τ i).contract v).restrict (H v)) := by
      intro w₁ w₂ w₃ w₄
      have h0 := hsyz v w₁.1 w₂.1 w₃.1 w₄.1
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hm : ∀ (w : H v), (ω i).bilin v w.1 = 0 := fun w => by
        have h : w.1 ∈ (⨅ j : Fin s, LinearMap.ker ((ω j).bilin v)) := w.2
        rw [Submodule.mem_iInf] at h; exact h i
      rw [wedge23EvalBilin_contraction_on_ker _ _ (hm w₁) (hm w₂) (hm w₃) (hm w₄)]; rfl
    obtain ⟨α, hsymm, hα⟩ := exterior_4form_koszul_rigidity_on
      (fun i => (ω i).restrict (H v)) (fun i => ((τ i).contract v).restrict (H v)) hrk_Hv h4_Hv
    refine ⟨α, hsymm, fun i y z => ?_⟩
    have h := LinearMap.congr_fun (LinearMap.congr_fun (hα i) y) z
    simpa [Alt2FormOn.restrict, restrictBilin, Alt3FormOn.contract, LinearMap.sum_apply, LinearMap.smul_apply] using h
  choose α hα_symm hα_eq using hloc_ex
  -- Step 2: Linearity of `v ↦ α v i j` by restricting to `H v ⊓ H w` (`codim ≤ 2s`, `min_rank ≥ 2s + 2 > 0`).
  have hα_add : ∀ (v w : E) (i j : Fin s), α (v + w) i j = α v i j + α w i j := fun v w i => by
    let Hvw : Submodule (ZMod 2) E := H v ⊓ H w
    have hHvw_cod : finrank (ZMod 2) E - finrank (ZMod 2) Hvw ≤ 2 * s := by
      have hle_eq : Hvw = ⨅ k : Fin (2 * s), LinearMap.ker (if h : k.1 < s then (ω ⟨k.1, h⟩).bilin v else (ω ⟨k.1 - s, by omega⟩).bilin w) := by
        ext x; simp only [Hvw, H, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
        exact ⟨fun ⟨hv, hw⟩ k => by split_ifs with hk; exact hv ⟨k.1, hk⟩; exact hw ⟨k.1 - s, by omega⟩,
          fun h => ⟨fun j => by have h1 := h ⟨j.1, by omega⟩; simp only [j.isLt, ↓reduceDIte] at h1; exact h1,
            fun j => by have h2 := h ⟨s + j.1, by omega⟩; have hnot : ¬ (s + j.1 < s) := by omega
                        simp only [hnot, ↓reduceDIte] at h2; rwa [show (⟨s + j.1 - s, by omega⟩ : Fin s) = j from Fin.ext (by dsimp only; omega)] at h2⟩⟩
      rw [hle_eq]; exact codim_iInf_ker_le _
    have hHvw_le_vw : Hvw ≤ H (v + w) := fun x hx => by
      rcases Submodule.mem_inf.mp hx with ⟨hv, hw⟩; rw [Submodule.mem_iInf] at hv hw ⊢; intro j
      change (ω j).bilin (v + w) x = 0; rw [map_add, LinearMap.add_apply, hv j, hw j, add_zero]
    let d : Fin s → ZMod 2 := fun j => α (v + w) i j + α v i j + α w i j
    have hd0 : d = 0 := by
      by_contra hne
      have hres_rk : 2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (restrictBilin (∑ j : Fin s, d j • (ω j).bilin) Hvw)) := by
        have h1 := finrank_range_restrict_ge (∑ j : Fin s, d j • (ω j).bilin) Hvw; have h2 := hrk d hne; omega
      have hzero : restrictBilin (∑ j : Fin s, d j • (ω j).bilin) Hvw = 0 := LinearMap.ext fun y => LinearMap.ext fun z => by
        have hLHS : restrictBilin (∑ j : Fin s, d j • (ω j).bilin) Hvw y z = ∑ j : Fin s, d j * (ω j).bilin y.1 z.1 := by
          simp [restrictBilin, LinearMap.sum_apply, LinearMap.smul_apply]
        rw [hLHS, LinearMap.zero_apply, LinearMap.zero_apply]
        have hsum : (∑ j : Fin s, d j * (ω j).bilin y.1 z.1) = (∑ j : Fin s, α (v + w) i j * (ω j).bilin y.1 z.1) +
            (∑ j : Fin s, α v i j * (ω j).bilin y.1 z.1) + (∑ j : Fin s, α w i j * (ω j).bilin y.1 z.1) := by
          simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by dsimp only [d]; ring
        rw [hsum, ← hα_eq (v + w) i ⟨y.1, hHvw_le_vw y.2⟩ ⟨z.1, hHvw_le_vw z.2⟩,
          ← hα_eq v i ⟨y.1, y.2.1⟩ ⟨z.1, z.2.1⟩, ← hα_eq w i ⟨y.1, y.2.2⟩ ⟨z.1, z.2.2⟩, map_add, LinearMap.add_apply, LinearMap.add_apply]
        have h2 : ((τ i).trilin v y.1 z.1 + (τ i).trilin w y.1 z.1) + (τ i).trilin v y.1 z.1 + (τ i).trilin w y.1 z.1 =
            ((τ i).trilin v y.1 z.1 + (τ i).trilin v y.1 z.1) + ((τ i).trilin w y.1 z.1 + (τ i).trilin w y.1 z.1) := by ring
        rw [h2, zmod2_add_self, zmod2_add_self, add_zero]
      rw [hzero, LinearMap.range_zero, finrank_bot] at hres_rk; omega
    intro j; have hdj : α (v + w) i j + α v i j + α w i j = 0 := congrFun hd0 j
    have h2 : α (v + w) i j + (α v i j + α v i j) + (α w i j + α w i j) = (α (v + w) i j + α v i j + α w i j) + (α v i j + α w i j) := by ring
    rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero, hdj, zero_add] at h2; exact h2
  have hα_zero : ∀ i j, α 0 i j = 0 := fun i j => by have h := hα_add 0 0 i j; rwa [add_zero, zmod2_add_self] at h
  let A : Fin s → Fin s → (E →ₗ[ZMod 2] ZMod 2) := fun i j =>
    ⟨⟨fun v => α v i j, fun v w => hα_add v w i j⟩, fun c v => by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [hα_zero]⟩
  -- Step 3: Kill the residual `R i = τ i + ∑ j, A i j ∧ ω j` via `local_vanish_3form_eq_zero`!
  refine ⟨A, fun i j => LinearMap.ext fun v => hα_symm v i j, fun i => ?_⟩
  let R : Alt3FormOn E :=
    { trilin := (τ i).trilin + ∑ j : Fin s, (wedge12ToAlt3 (A i j) (ω j)).trilin
      alt12 := fun x z => by
        simp only [LinearMap.add_apply, LinearMap.sum_apply, (τ i).alt12, zero_add]
        exact Finset.sum_eq_zero fun j _ => (wedge12ToAlt3 (A i j) (ω j)).alt12 x z
      alt23 := fun x y => by
        simp only [LinearMap.add_apply, LinearMap.sum_apply, (τ i).alt23, zero_add]
        exact Finset.sum_eq_zero fun j _ => (wedge12ToAlt3 (A i j) (ω j)).alt23 x y }
  have hR0 : R.trilin = 0 := local_vanish_3form_eq_zero ω (fun c hc => by have := hrk c hc; omega) R fun v y z hy hz => by
    dsimp only [R]; simp only [LinearMap.add_apply, LinearMap.sum_apply]
    have hsum : (∑ j : Fin s, (wedge12ToAlt3 (A i j) (ω j)).trilin v y z) = ∑ j : Fin s, α v i j * (ω j).bilin y z := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hvy : (ω j).bilin v y = 0 := by rw [Submodule.mem_iInf] at hy; exact hy j
      have hvz : (ω j).bilin v z = 0 := by rw [Submodule.mem_iInf] at hz; exact hz j
      change wedge12Eval (A i j) (ω j).bilin v y z = α v i j * (ω j).bilin y z
      unfold wedge12Eval; rw [hvy, hvz]; change α v i j * (ω j).bilin y z + A i j y * 0 + A i j z * 0 = _; ring
    rw [hsum, hα_eq v i ⟨y, hy⟩ ⟨z, hz⟩, zmod2_add_self]
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
  have h := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hR0 x) y) z
  simp only [R, LinearMap.add_apply, LinearMap.zero_apply] at h
  calc (τ i).trilin x y z = ((τ i).trilin x y z + (∑ j : Fin s, (wedge12ToAlt3 (A i j) (ω j)).trilin) x y z) +
        (∑ j : Fin s, (wedge12ToAlt3 (A i j) (ω j)).trilin) x y z := by rw [add_assoc, zmod2_add_self, add_zero]
    _ = (∑ j : Fin s, (wedge12ToAlt3 (A i j) (ω j)).trilin) x y z := by rw [h, zero_add]

/-- **`[FRONT C — SHARP s = 1 HARD LEFSCHETZ / DEGREE-5 RIGIDITY AT RANK ≥ 8]`:** -/
theorem exterior_5form_koszul_rigidity_s1
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (ω : Alt2FormOn E) (τ : Alt3FormOn E)
    (hrk : 8 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin))
    (hsyz : ∀ v₁ v₂ v₃ v₄ v₅ : E, wedge23EvalBilin ω.bilin τ.trilin v₁ v₂ v₃ v₄ v₅ = 0) :
    ∃ α : E →ₗ[ZMod 2] ZMod 2, τ.trilin = (wedge12ToAlt3 α ω).trilin := by
  have hrk1 : ∀ c : Fin 1 → ZMod 2, c ≠ 0 →
      6 * 1 + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin 1, c i • (![ω] i).bilin)) := fun c hc => by
    have hc1 : c 0 = 1 := (zmod2_eq_zero_or_one (c 0)).resolve_left fun h0 => hc (funext fun i => by fin_cases i; exact h0)
    have hsum : (∑ i : Fin 1, c i • (![ω] i).bilin) = ω.bilin := by rw [Fin.sum_univ_one, hc1, one_smul]; rfl
    rw [hsum]; exact hrk
  obtain ⟨A, _, hA⟩ := exterior_5form_koszul_rigidity_on ![ω] ![τ] hrk1 fun v₁ v₂ v₃ v₄ v₅ => by
    rw [Fin.sum_univ_one]; exact hsyz v₁ v₂ v₃ v₄ v₅
  exact ⟨A 0 0, by simpa [Fin.sum_univ_one] using hA 0⟩

/-- **`[FRONT C — SHARP s = 2 DEGREE-5 KOSZUL RIGIDITY AT min_rank ≥ 14]`:** -/
theorem exterior_5form_koszul_rigidity_s2
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (ω₁ ω₂ : Alt2FormOn E) (τ₁ τ₂ : Alt3FormOn E)
    (hrk1 : 14 ≤ finrank (ZMod 2) (LinearMap.range ω₁.bilin))
    (hrk2 : 14 ≤ finrank (ZMod 2) (LinearMap.range ω₂.bilin))
    (hrk12 : 14 ≤ finrank (ZMod 2) (LinearMap.range (ω₁.bilin + ω₂.bilin)))
    (hsyz : IsFiveFormSyzygyOn ![ω₁, ω₂] ![τ₁, τ₂]) :
    IsFiveFormKoszulOn ![ω₁, ω₂] ![τ₁, τ₂] :=
  exterior_5form_koszul_rigidity_on ![ω₁, ω₂] ![τ₁, τ₂] (fun c hc => by
    rw [Fin.sum_univ_two]
    rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;> rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
    · exact absurd (funext fun i => by fin_cases i <;> assumption) hc
    · have hsum : c 0 • (![ω₁, ω₂] 0).bilin + c 1 • (![ω₁, ω₂] 1).bilin = ω₂.bilin := by
        rw [h0, h1, zero_smul, one_smul, zero_add]; rfl
      rw [hsum]; exact hrk2
    · have hsum : c 0 • (![ω₁, ω₂] 0).bilin + c 1 • (![ω₁, ω₂] 1).bilin = ω₁.bilin := by
        rw [h0, h1, zero_smul, one_smul, add_zero]; rfl
      rw [hsum]; exact hrk1
    · have hsum : c 0 • (![ω₁, ω₂] 0).bilin + c 1 • (![ω₁, ω₂] 1).bilin = ω₁.bilin + ω₂.bilin := by
        rw [h0, h1, one_smul, one_smul]; rfl
      rw [hsum]; exact hrk12) hsyz

/-- The `𝔽₂`-submodule of all alternating 3-form 5-form syzygies `(τ₁, …, τ_s)` for a tuple `ω : Fin s → Alt2FormOn E`. -/
def fiveFormSyzygySubmodule {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E) :
    Submodule (ZMod 2) (Fin s → E →ₗ[ZMod 2] E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) where
  carrier := { T | (∀ i x z, T i x x z = 0) ∧ (∀ i x y, T i x y y = 0) ∧
    ∀ v₁ v₂ v₃ v₄ v₅ : E, ∑ i : Fin s, wedge23EvalBilin (ω i).bilin (T i) v₁ v₂ v₃ v₄ v₅ = 0 }
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => by simp [wedge23EvalBilin]⟩
  add_mem' := fun {a b} ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩ =>
    ⟨fun i x z => by simp [ha1 i x z, hb1 i x z],
     fun i x y => by simp [ha2 i x y, hb2 i x y],
     fun v₁ v₂ v₃ v₄ v₅ => by
      have h1 : ∀ i, wedge23EvalBilin (ω i).bilin ((a + b) i) v₁ v₂ v₃ v₄ v₅ =
          wedge23EvalBilin (ω i).bilin (a i) v₁ v₂ v₃ v₄ v₅ + wedge23EvalBilin (ω i).bilin (b i) v₁ v₂ v₃ v₄ v₅ := fun i => by
        unfold wedge23EvalBilin; simp only [Pi.add_apply, LinearMap.add_apply]; ring
      simp_rw [h1]; rw [Finset.sum_add_distrib, ha3, hb3, add_zero]⟩
  smul_mem' := fun c {a} ⟨ha1, ha2, ha3⟩ =>
    ⟨fun i x z => by simp [ha1 i x z],
     fun i x y => by simp [ha2 i x y],
     fun v₁ v₂ v₃ v₄ v₅ => by
      have h1 : ∀ i, wedge23EvalBilin (ω i).bilin ((c • a) i) v₁ v₂ v₃ v₄ v₅ =
          c * wedge23EvalBilin (ω i).bilin (a i) v₁ v₂ v₃ v₄ v₅ := fun i => by
        unfold wedge23EvalBilin; simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]; ring
      simp_rw [h1]; rw [← Finset.mul_sum, ha3, mul_zero]⟩

private lemma card_upper_tri (s : ℕ) :
    Fintype.card { p : Fin s × Fin s // p.1 ≤ p.2 } = s * (s + 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
      let e : { p : Fin (s + 1) × Fin (s + 1) // p.1 ≤ p.2 } ≃
          { p : Fin s × Fin s // p.1 ≤ p.2 } ⊕ Fin (s + 1) :=
        { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
            if hj : j.1 < s then Sum.inl ⟨(⟨i.1, lt_of_le_of_lt hij hj⟩, ⟨j.1, hj⟩), hij⟩ else Sum.inr i
          invFun := fun
            | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨(i.castSucc, j.castSucc), hij⟩
            | Sum.inr i => ⟨(i, Fin.last s), Fin.le_last i⟩
          left_inv := fun ⟨⟨i, j⟩, hij⟩ => by
            by_cases hj : j.1 < s
            · simp [hj]
            · have hjeq : j = Fin.last s := Fin.ext (by have := j.isLt; dsimp only [Fin.last]; omega)
              simp [hjeq]
          right_inv := fun
            | Sum.inl ⟨⟨i, j⟩, hij⟩ => by simp [j.isLt]
            | Sum.inr i => by simp }
      rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin]
      have hev : 2 ∣ s * (s + 1) := by
        rcases Nat.even_or_odd s with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * (2 * r + 1), by rw [hr]; ring⟩
        · exact ⟨(2 * r + 1) * (r + 1), by rw [hr]; ring⟩
      have hmul : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by ring
      omega

/-- **`[FRONT C — EXACT SYZYGY SPACE DIMENSION FORMULA AT min_rank ≥ 6s + 2]`:**
Whenever `min_rank(ω) ≥ 6s + 2`, the entire 5-form syzygy space has exact `𝔽₂`-dimension
`dim(E) · s(s + 1)/2` (bijectively parameterized by symmetric `s × s` matrices of 1-forms `A_{ij} ∈ E*`). -/
theorem finrank_fiveFormSyzygySubmodule_eq
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      6 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) :
    finrank (ZMod 2) (fiveFormSyzygySubmodule ω) = finrank (ZMod 2) E * (s * (s + 1) / 2) := by
  let Idx := { p : Fin s × Fin s // p.1 ≤ p.2 }
  let symMat : (Idx → (E →ₗ[ZMod 2] ZMod 2)) → Fin s → Fin s → (E →ₗ[ZMod 2] ZMod 2) := fun B i j =>
    if h : i ≤ j then B ⟨(i, j), h⟩ else B ⟨(j, i), le_of_not_ge h⟩
  have hsym_add : ∀ B₁ B₂ i j, symMat (B₁ + B₂) i j = symMat B₁ i j + symMat B₂ i j := fun _ _ _ _ => by dsimp only [symMat]; split_ifs <;> rfl
  have hsym_smul : ∀ (c : ZMod 2) B i j, symMat (c • B) i j = c • symMat B i j := fun _ _ _ _ => by dsimp only [symMat]; split_ifs <;> rfl
  have hsym_sym : ∀ B i j, symMat B i j = symMat B j i := fun B i j => by
    dsimp only [symMat]; by_cases h : i ≤ j
    · by_cases h' : j ≤ i; · have heq : i = j := le_antisymm h h'; subst heq; simp
      · simp [h, h']
    · simp [h, le_of_not_ge h]
  have hmem : ∀ B, (fun i => ∑ j : Fin s, (wedge12ToAlt3 (symMat B i j) (ω j)).trilin) ∈ fiveFormSyzygySubmodule ω := fun B =>
    ⟨fun _ x z => by simp only [LinearMap.sum_apply]; exact Finset.sum_eq_zero fun j _ => (wedge12ToAlt3 _ (ω j)).alt12 x z,
     fun _ x y => by simp only [LinearMap.sum_apply]; exact Finset.sum_eq_zero fun j _ => (wedge12ToAlt3 _ (ω j)).alt23 x y,
     isFiveFormSyzygyOn_of_koszul (τ := fun i => ⟨∑ j : Fin s, (wedge12ToAlt3 (symMat B i j) (ω j)).trilin,
       fun x z => by simp only [LinearMap.sum_apply]; exact Finset.sum_eq_zero fun j _ => (wedge12ToAlt3 _ (ω j)).alt12 x z,
       fun x y => by simp only [LinearMap.sum_apply]; exact Finset.sum_eq_zero fun j _ => (wedge12ToAlt3 _ (ω j)).alt23 x y⟩) ⟨symMat B, hsym_sym B, fun _ => rfl⟩⟩
  let Ψ : (Idx → (E →ₗ[ZMod 2] ZMod 2)) →ₗ[ZMod 2] fiveFormSyzygySubmodule ω :=
    { toFun := fun B => ⟨fun i => ∑ j : Fin s, (wedge12ToAlt3 (symMat B i j) (ω j)).trilin, hmem B⟩
      map_add' := fun B₁ B₂ => Subtype.ext <| funext fun i => LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => by
        simp only [Submodule.coe_add, Pi.add_apply, LinearMap.sum_apply, LinearMap.add_apply, hsym_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          change wedge12Eval (symMat B₁ i j + symMat B₂ i j) (ω j).bilin x y z = wedge12Eval (symMat B₁ i j) (ω j).bilin x y z + wedge12Eval (symMat B₂ i j) (ω j).bilin x y z
          unfold wedge12Eval; simp only [LinearMap.add_apply]; ring
      map_smul' := fun c B => Subtype.ext <| funext fun i => LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => by
        simp only [SetLike.val_smul, Pi.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hsym_smul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun j _ => by
          change wedge12Eval (c • symMat B i j) (ω j).bilin x y z = c * wedge12Eval (symMat B i j) (ω j).bilin x y z
          unfold wedge12Eval; simp only [LinearMap.smul_apply, smul_eq_mul]; ring }
  have hinj : Function.Injective Ψ := fun B₁ B₂ hEq => by
    have hdiff : Ψ (B₁ + B₂) = 0 := by rw [map_add, hEq]; have h2 := add_smul (1 : ZMod 2) (1 : ZMod 2) (Ψ B₂); rw [show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul, one_smul] at h2; exact h2.symm
    have hB0 : ∀ (p : Idx) (v : E), (B₁ + B₂) p v = 0 := fun ⟨⟨i, j⟩, hij⟩ v => by
      let Hv : Submodule (ZMod 2) E := ⨅ k : Fin s, LinearMap.ker ((ω k).bilin v)
      have hHv_cod : finrank (ZMod 2) E - finrank (ZMod 2) Hv ≤ s := codim_iInf_ker_le _
      let c : Fin s → ZMod 2 := fun k => symMat (B₁ + B₂) i k v
      have hc0 : c = 0 := by
        by_contra hne
        have hrk_Hv : 4 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (restrictBilin (∑ k : Fin s, c k • (ω k).bilin) Hv)) := by
          have h1 := finrank_range_restrict_ge (∑ k : Fin s, c k • (ω k).bilin) Hv; have h2 := hrk c hne; omega
        have hres0 : restrictBilin (∑ k : Fin s, c k • (ω k).bilin) Hv = 0 := LinearMap.ext fun y => LinearMap.ext fun z => by
          have hval := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun (congrFun (congrArg Subtype.val hdiff) i) v) y.1) z.1
          simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero, Pi.zero_apply, LinearMap.sum_apply, LinearMap.zero_apply] at hval
          have heq_sum : (∑ k : Fin s, (wedge12ToAlt3 (symMat (B₁ + B₂) i k) (ω k)).trilin v y.1 z.1) = ∑ k : Fin s, c k * (ω k).bilin y.1 z.1 :=
            Finset.sum_congr rfl fun k _ => by
              have hy : (ω k).bilin v y.1 = 0 := by have h := y.2; rw [Submodule.mem_iInf] at h; exact h k
              have hz : (ω k).bilin v z.1 = 0 := by have h := z.2; rw [Submodule.mem_iInf] at h; exact h k
              change wedge12Eval _ _ _ _ _ = _; unfold wedge12Eval; rw [hy, hz]; dsimp only [c]; ring
          have hLHS : restrictBilin (∑ k : Fin s, c k • (ω k).bilin) Hv y z = ∑ k : Fin s, c k * (ω k).bilin y.1 z.1 := by simp [restrictBilin, LinearMap.sum_apply, LinearMap.smul_apply]
          rw [hLHS, LinearMap.zero_apply, LinearMap.zero_apply, ← heq_sum]; exact hval
        rw [hres0, LinearMap.range_zero, finrank_bot] at hrk_Hv; omega
      simpa [c, symMat, hij] using congrFun hc0 j
    funext p; exact LinearMap.ext fun v => by
      have h0 : B₁ p v + B₂ p v = 0 := hB0 p v
      calc B₁ p v = (B₁ p v + B₂ p v) + B₂ p v := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = B₂ p v := by rw [h0, zero_add]
  have hsurj : Function.Surjective Ψ := fun ⟨T, hT1, hT2, hT3⟩ => by
    obtain ⟨A, hsymm, hA⟩ := exterior_5form_koszul_rigidity_on ω (fun i => ⟨T i, hT1 i, hT2 i⟩) hrk hT3
    refine ⟨fun p => A p.1.1 p.1.2, Subtype.ext <| funext fun i => ?_⟩
    have hAi : T i = ∑ j : Fin s, (wedge12ToAlt3 (A i j) (ω j)).trilin := hA i
    change ∑ j : Fin s, (wedge12ToAlt3 (symMat (fun p => A p.1.1 p.1.2) i j) (ω j)).trilin = T i
    rw [hAi]; refine Finset.sum_congr rfl fun j _ => ?_
    have hsym_eq : symMat (fun p => A p.1.1 p.1.2) i j = A i j := by
      dsimp only [symMat]; split_ifs with h; · rfl
      · exact hsymm j i
    rw [hsym_eq]
  have heq_dim := (LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩).finrank_eq.symm
  rw [heq_dim, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Subspace.dual_finrank_eq, card_upper_tri, mul_comm]

/-! ### 3.3 Universal Galois Obstruction Family `𝔽_{2^s}^6` at Exact `min_rank = 6s` -/

private def wedge23K {K V : Type*} [Field K] (B : V → V → K) (T : V → V → V → K) (v₁ v₂ v₃ v₄ v₅ : V) : K :=
  B v₁ v₂ * T v₃ v₄ v₅ + B v₁ v₃ * T v₂ v₄ v₅ + B v₁ v₄ * T v₂ v₃ v₅ + B v₁ v₅ * T v₂ v₃ v₄ +
  B v₂ v₃ * T v₁ v₄ v₅ + B v₂ v₄ * T v₁ v₃ v₅ + B v₂ v₅ * T v₁ v₃ v₄ +
  B v₃ v₄ * T v₁ v₂ v₅ + B v₃ v₅ * T v₁ v₂ v₄ + B v₄ v₅ * T v₁ v₂ v₃

/-- Characteristic-2 vanishing: `(p ∧ q) ∧ (p ∧ M) = 0` in `Λ⁵` for any symmetric `M` over `CharP K 2`. -/
private lemma wedge23_shared_coord_zero {K : Type*} [Field K] [CharP K 2] {V : Type*}
    (p q : V → K) (M : V → V → K) (v₁ v₂ v₃ v₄ v₅ : V) :
    wedge23K (fun x y => p x * q y + q x * p y) (fun x y z => p x * M y z + p y * M x z + p z * M x y) v₁ v₂ v₃ v₄ v₅ = 0 := by
  have hfactor : wedge23K (fun x y => p x * q y + q x * p y) (fun x y z => p x * M y z + p y * M x z + p z * M x y) v₁ v₂ v₃ v₄ v₅ =
      2 * (p v₁ * p v₂ * (q v₃ * M v₄ v₅ + q v₄ * M v₃ v₅ + q v₅ * M v₃ v₄) +
      p v₁ * p v₃ * (q v₂ * M v₄ v₅ + q v₄ * M v₂ v₅ + q v₅ * M v₂ v₄) +
      p v₁ * p v₄ * (q v₂ * M v₃ v₅ + q v₃ * M v₂ v₅ + q v₅ * M v₂ v₃) +
      p v₁ * p v₅ * (q v₂ * M v₃ v₄ + q v₃ * M v₂ v₄ + q v₄ * M v₂ v₃) +
      p v₂ * p v₃ * (q v₁ * M v₄ v₅ + q v₄ * M v₁ v₅ + q v₅ * M v₁ v₄) +
      p v₂ * p v₄ * (q v₁ * M v₃ v₅ + q v₃ * M v₁ v₅ + q v₅ * M v₁ v₃) +
      p v₂ * p v₅ * (q v₁ * M v₃ v₄ + q v₃ * M v₁ v₄ + q v₄ * M v₁ v₃) +
      p v₃ * p v₄ * (q v₁ * M v₂ v₅ + q v₂ * M v₁ v₅ + q v₅ * M v₁ v₂) +
      p v₃ * p v₅ * (q v₁ * M v₂ v₄ + q v₂ * M v₁ v₄ + q v₄ * M v₁ v₂) +
      p v₄ * p v₅ * (q v₁ * M v₂ v₃ + q v₂ * M v₁ v₃ + q v₃ * M v₁ v₂)) := by unfold wedge23K; ring
  rw [hfactor, CharTwo.two_eq_zero, zero_mul]

/-- On `K^6` (`CharP K 2`), `Ω = X₀∧X₁ + X₂∧X₃ + X₄∧X₅` and `Τ = X₀∧X₂∧X₄` satisfy `Ω ∧ Τ = 0` in `Λ⁵_K(K^6)`. -/
private lemma galois_deg5_omega_wedge_tau_zero {K : Type*} [Field K] [CharP K 2] (v₁ v₂ v₃ v₄ v₅ : Fin 6 → K) :
    wedge23K (fun x y => x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 + x 4 * y 5 + x 5 * y 4)
      (fun x y z => x 0 * (y 2 * z 4 + y 4 * z 2) + x 2 * (y 0 * z 4 + y 4 * z 0) + x 4 * (y 0 * z 2 + y 2 * z 0))
      v₁ v₂ v₃ v₄ v₅ = 0 := by
  let B₀ : (Fin 6 → K) → (Fin 6 → K) → K := fun x y => x 0 * y 1 + x 1 * y 0
  let B₂ : (Fin 6 → K) → (Fin 6 → K) → K := fun x y => x 2 * y 3 + x 3 * y 2
  let B₄ : (Fin 6 → K) → (Fin 6 → K) → K := fun x y => x 4 * y 5 + x 5 * y 4
  let Τ : (Fin 6 → K) → (Fin 6 → K) → (Fin 6 → K) → K := fun x y z =>
    x 0 * (y 2 * z 4 + y 4 * z 2) + x 2 * (y 0 * z 4 + y 4 * z 0) + x 4 * (y 0 * z 2 + y 2 * z 0)
  have hsplit : wedge23K (fun x y => x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 + x 4 * y 5 + x 5 * y 4) Τ v₁ v₂ v₃ v₄ v₅ =
      wedge23K B₀ Τ v₁ v₂ v₃ v₄ v₅ + wedge23K B₂ Τ v₁ v₂ v₃ v₄ v₅ + wedge23K B₄ Τ v₁ v₂ v₃ v₄ v₅ := by
    unfold wedge23K B₀ B₂ B₄; ring
  have hT0 : Τ = fun x y z => x 0 * (y 2 * z 4 + y 4 * z 2) + y 0 * (x 2 * z 4 + x 4 * z 2) + z 0 * (x 2 * y 4 + x 4 * y 2) :=
    funext fun _ => funext fun _ => funext fun _ => by dsimp only [Τ]; ring
  have hT2 : Τ = fun x y z => x 2 * (y 0 * z 4 + y 4 * z 0) + y 2 * (x 0 * z 4 + x 4 * z 0) + z 2 * (x 0 * y 4 + x 4 * y 0) :=
    funext fun _ => funext fun _ => funext fun _ => by dsimp only [Τ]; ring
  have hT4 : Τ = fun x y z => x 4 * (y 0 * z 2 + y 2 * z 0) + y 4 * (x 0 * z 2 + x 2 * z 0) + z 4 * (x 0 * y 2 + x 2 * y 0) :=
    funext fun _ => funext fun _ => funext fun _ => by dsimp only [Τ]; ring
  have h0 : wedge23K B₀ Τ v₁ v₂ v₃ v₄ v₅ = 0 := by rw [hT0]; exact wedge23_shared_coord_zero (fun x : Fin 6 → K => x 0) (fun x => x 1) (fun x y => x 2 * y 4 + x 4 * y 2) v₁ v₂ v₃ v₄ v₅
  have h2 : wedge23K B₂ Τ v₁ v₂ v₃ v₄ v₅ = 0 := by rw [hT2]; exact wedge23_shared_coord_zero (fun x : Fin 6 → K => x 2) (fun x => x 3) (fun x y => x 0 * y 4 + x 4 * y 0) v₁ v₂ v₃ v₄ v₅
  have h4 : wedge23K B₄ Τ v₁ v₂ v₃ v₄ v₅ = 0 := by rw [hT4]; exact wedge23_shared_coord_zero (fun x : Fin 6 → K => x 4) (fun x => x 5) (fun x y => x 0 * y 2 + x 2 * y 0) v₁ v₂ v₃ v₄ v₅
  rw [hsplit, h0, h2, h4, add_zero, add_zero]

/-- Coordinate-free Galois obstruction on `K^6` (`[K : 𝔽₂] = s`): full rank `6s`, 5-form syzygy, non-Koszul! -/
private lemma galois_deg5_obstruction_on_field_space
    (K : Type*) [Field K] [CharP K 2] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (s : ℕ) (hs : 1 ≤ s) (hdim : finrank (ZMod 2) K = s) :
    ∃ (ωV : Fin s → Alt2FormOn (Fin 6 → K)) (τV : Fin s → Alt3FormOn (Fin 6 → K)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ωV i).bilin)) = 6 * s) ∧
      IsFiveFormSyzygyOn ωV τV ∧ ¬ IsFiveFormKoszulOn ωV τV := by
  let b : Module.Basis (Fin s) (ZMod 2) K := (Module.finBasis (ZMod 2) K).reindex (finCongr hdim)
  let k₀ : Fin s := ⟨0, hs⟩; let tr : K →ₗ[ZMod 2] ZMod 2 := b.coord k₀
  have hV_dim : finrank (ZMod 2) (Fin 6 → K) = 6 * s := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hdim]
  let Ω : (Fin 6 → K) → (Fin 6 → K) → K := fun x y => x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 + x 4 * y 5 + x 5 * y 4
  let Τ : (Fin 6 → K) → (Fin 6 → K) → (Fin 6 → K) → K := fun x y z =>
    x 0 * (y 2 * z 4 + y 4 * z 2) + x 2 * (y 0 * z 4 + y 4 * z 0) + x 4 * (y 0 * z 2 + y 2 * z 0)
  have hΩa1 : ∀ x₁ x₂ y, Ω (x₁ + x₂) y = Ω x₁ y + Ω x₂ y := fun _ _ _ => by simp only [Ω, Pi.add_apply]; ring
  have hΩa2 : ∀ x y₁ y₂, Ω x (y₁ + y₂) = Ω x y₁ + Ω x y₂ := fun _ _ _ => by simp only [Ω, Pi.add_apply]; ring
  have hΩs1 : ∀ (c : ZMod 2) x y, Ω (c • x) y = c • Ω x y := fun c _ _ => by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [Ω]
  have hΩs2 : ∀ (c : ZMod 2) x y, Ω x (c • y) = c • Ω x y := fun c _ _ => by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [Ω]
  have hΩ_alt : ∀ x, Ω x x = 0 := fun x => by
    have h : Ω x x = (x 0 * x 1 + x 0 * x 1) + (x 2 * x 3 + x 2 * x 3) + (x 4 * x 5 + x 4 * x 5) := by dsimp only [Ω]; ring
    rw [h]; simp [CharTwo.add_self_eq_zero]
  have hΤ_alt12 : ∀ x z, Τ x x z = 0 := fun x z => by
    have h : Τ x x z = (x 0 * x 2 * z 4 + x 0 * x 2 * z 4) + (x 0 * x 4 * z 2 + x 0 * x 4 * z 2) + (x 2 * x 4 * z 0 + x 2 * x 4 * z 0) := by dsimp only [Τ]; ring
    rw [h]; simp [CharTwo.add_self_eq_zero]
  have hΤ_alt23 : ∀ x y, Τ x y y = 0 := fun x y => by
    have h : Τ x y y = x 0 * (y 2 * y 4 + y 2 * y 4) + x 2 * (y 0 * y 4 + y 0 * y 4) + x 4 * (y 0 * y 2 + y 0 * y 2) := by dsimp only [Τ]; ring
    rw [h]; simp [CharTwo.add_self_eq_zero]
  let ωV : Fin s → Alt2FormOn (Fin 6 → K) := fun i =>
    { bilin :=
        { toFun := fun x =>
            { toFun := fun y => b.coord i (Ω x y)
              map_add' := fun _ _ => by rw [hΩa2, map_add]
              map_smul' := fun _ _ => by rw [hΩs2, map_smul]; rfl }
          map_add' := fun _ _ => LinearMap.ext fun _ => by change b.coord i (Ω _ _) = _; rw [hΩa1, map_add]; rfl
          map_smul' := fun _ _ => LinearMap.ext fun _ => by change b.coord i (Ω _ _) = _; rw [hΩs1, map_smul]; rfl }
      alt := fun x => by change b.coord i (Ω x x) = 0; rw [hΩ_alt, map_zero] }
  let τV : Fin s → Alt3FormOn (Fin 6 → K) := fun i =>
    { trilin :=
        { toFun := fun x =>
            { toFun := fun y =>
                { toFun := fun z => tr (b i * Τ x y z)
                  map_add' := fun z₁ z₂ => by have h : Τ x y (z₁ + z₂) = Τ x y z₁ + Τ x y z₂ := by simp only [Τ, Pi.add_apply]; ring
                                              rw [h, mul_add, map_add]
                  map_smul' := fun c z => by have h : Τ x y (c • z) = c • Τ x y z := by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [Τ]
                                             rw [h, Algebra.mul_smul_comm, map_smul]; rfl }
              map_add' := fun y₁ y₂ => LinearMap.ext fun z => by
                have h : Τ x (y₁ + y₂) z = Τ x y₁ z + Τ x y₂ z := by simp only [Τ, Pi.add_apply]; ring
                change tr (b i * Τ x (y₁ + y₂) z) = tr (b i * Τ x y₁ z) + tr (b i * Τ x y₂ z); rw [h, mul_add, map_add]
              map_smul' := fun c y => LinearMap.ext fun z => by
                have h : Τ x (c • y) z = c • Τ x y z := by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [Τ]
                change tr (b i * Τ x (c • y) z) = c * tr (b i * Τ x y z); rw [h, Algebra.mul_smul_comm, map_smul]; rfl }
          map_add' := fun x₁ x₂ => LinearMap.ext fun y => LinearMap.ext fun z => by
            have h : Τ (x₁ + x₂) y z = Τ x₁ y z + Τ x₂ y z := by simp only [Τ, Pi.add_apply]; ring
            change tr (b i * Τ (x₁ + x₂) y z) = tr (b i * Τ x₁ y z) + tr (b i * Τ x₂ y z); rw [h, mul_add, map_add]
          map_smul' := fun c x => LinearMap.ext fun y => LinearMap.ext fun z => by
            have h : Τ (c • x) y z = c • Τ x y z := by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [Τ]
            change tr (b i * Τ (c • x) y z) = c * tr (b i * Τ x y z); rw [h, Algebra.mul_smul_comm, map_smul]; rfl }
      alt12 := fun x z => by change tr (b i * Τ x x z) = 0; rw [hΤ_alt12, mul_zero, map_zero]
      alt23 := fun x y => by change tr (b i * Τ x y y) = 0; rw [hΤ_alt23, mul_zero, map_zero] }
  have hrkV : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ωV i).bilin)) = 6 * s := fun c hc => by
    let φ : K →ₗ[ZMod 2] ZMod 2 := ∑ i : Fin s, c i • b.coord i
    have ⟨i₀, hi₀⟩ : ∃ i₀, c i₀ ≠ 0 := by by_contra h; push Not at h; exact hc (funext h)
    have hz : φ (b i₀) = 1 := by
      dsimp only [φ]; rw [LinearMap.sum_apply, Finset.sum_eq_single i₀]
      · simp [b.coord_apply, (zmod2_eq_zero_or_one (c i₀)).resolve_left hi₀]
      · intro j _ hji; simp [b.coord_apply, b.repr_self, Ne.symm hji]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    have hker_bot : LinearMap.ker (∑ i : Fin s, c i • (ωV i).bilin) = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
      have hx0 : ∀ y : Fin 6 → K, φ (Ω x y) = 0 := fun y => by
        have h := LinearMap.congr_fun hx y; simpa [φ, ωV, LinearMap.sum_apply, LinearMap.smul_apply] using h
      let mate : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
      have hΩ_single : ∀ (idx : Fin 6) (a : K), Ω x (Pi.single (mate idx) a) = x idx * a := fun idx _ => by fin_cases idx <;> simp [Ω, mate]
      funext idx; by_contra hne
      have h := hx0 (Pi.single (mate idx) ((x idx)⁻¹ * b i₀))
      rw [hΩ_single idx, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, hz] at h; exact one_ne_zero h
    have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, c i • (ωV i).bilin)
    rw [hker_bot, finrank_bot, add_zero, hV_dim] at hrn; exact hrn
  have hprod_id : ∀ a d : K, ∑ i : Fin s, b.coord i a * tr (b i * d) = tr (a * d) := fun a d => by
    conv_rhs => rw [← b.sum_repr a, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]; rfl
  have hsyzV : IsFiveFormSyzygyOn ωV τV := fun v₁ v₂ v₃ v₄ v₅ => by
    unfold wedge23EvalBilin; simp only [Finset.sum_add_distrib]
    change (∑ i : Fin s, b.coord i (Ω v₁ v₂) * tr (b i * Τ v₃ v₄ v₅)) + (∑ i : Fin s, b.coord i (Ω v₁ v₃) * tr (b i * Τ v₂ v₄ v₅)) +
      (∑ i : Fin s, b.coord i (Ω v₁ v₄) * tr (b i * Τ v₂ v₃ v₅)) + (∑ i : Fin s, b.coord i (Ω v₁ v₅) * tr (b i * Τ v₂ v₃ v₄)) +
      (∑ i : Fin s, b.coord i (Ω v₂ v₃) * tr (b i * Τ v₁ v₄ v₅)) + (∑ i : Fin s, b.coord i (Ω v₂ v₄) * tr (b i * Τ v₁ v₃ v₅)) +
      (∑ i : Fin s, b.coord i (Ω v₂ v₅) * tr (b i * Τ v₁ v₃ v₄)) + (∑ i : Fin s, b.coord i (Ω v₃ v₄) * tr (b i * Τ v₁ v₂ v₅)) +
      (∑ i : Fin s, b.coord i (Ω v₃ v₅) * tr (b i * Τ v₁ v₂ v₄)) + (∑ i : Fin s, b.coord i (Ω v₄ v₅) * tr (b i * Τ v₁ v₂ v₃)) = 0
    simp_rw [hprod_id, ← map_add]
    have h0 := galois_deg5_omega_wedge_tau_zero v₁ v₂ v₃ v₄ v₅
    unfold wedge23K at h0; rw [h0, map_zero]
  have hnotKoszulV : ¬ IsFiveFormKoszulOn ωV τV := by
    rintro ⟨A, _, hA⟩
    let e₀ : Fin 6 → K := Pi.single 0 1; let e₂ : Fin 6 → K := Pi.single 2 1; let e₄ : Fin 6 → K := Pi.single 4 1
    have hval := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun (hA k₀) e₀) e₂) e₄
    have hLHS : (τV k₀).trilin e₀ e₂ e₄ = 1 := by
      change tr (b k₀ * Τ e₀ e₂ e₄) = 1; have hΤ1 : Τ e₀ e₂ e₄ = 1 := by simp [Τ, e₀, e₂, e₄]
      rw [hΤ1, mul_one]; simp [tr, b.coord_apply]
    have hΩ02 : Ω e₀ e₂ = 0 := by simp [Ω, e₀, e₂]
    have hΩ04 : Ω e₀ e₄ = 0 := by simp [Ω, e₀, e₄]
    have hΩ24 : Ω e₂ e₄ = 0 := by simp [Ω, e₂, e₄]
    have hRHS : (∑ j : Fin s, (wedge12ToAlt3 (A k₀ j) (ωV j)).trilin) e₀ e₂ e₄ = 0 := by
      simp only [LinearMap.sum_apply]; refine Finset.sum_eq_zero fun j _ => ?_
      change A k₀ j e₀ * b.coord j (Ω e₂ e₄) + A k₀ j e₂ * b.coord j (Ω e₀ e₄) + A k₀ j e₄ * b.coord j (Ω e₀ e₂) = 0
      rw [hΩ24, hΩ04, hΩ02, map_zero]; ring
    rw [hLHS, hRHS] at hval; exact one_ne_zero hval
  exact ⟨ωV, τV, hrkV, hsyzV, hnotKoszulV⟩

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
      IsFiveFormSyzygyOn ω τ ∧ ¬ IsFiveFormKoszulOn ω τ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK_dim : finrank (ZMod 2) (GaloisField 2 s) = s := GaloisField.finrank 2 (by omega)
  have hV_dim : finrank (ZMod 2) (Fin 6 → GaloisField 2 s) = 6 * s := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hK_dim]
  obtain ⟨ωV, τV, hrkV, hsyzV, hnkV⟩ := galois_deg5_obstruction_on_field_space (GaloisField 2 s) s hs hK_dim
  let eV : (Fin 6 → GaloisField 2 s) ≃ₗ[ZMod 2] (Fin (6 * s) → ZMod 2) := finEquivOfFinrankEq hV_dim
  let tr2 : Alt2FormOn (Fin 6 → GaloisField 2 s) → Alt2FormOn (Fin (6 * s) → ZMod 2) := fun F =>
    ⟨⟨⟨fun x => (F.bilin (eV.symm x)).comp eV.symm.toLinearMap,
      fun _ _ => LinearMap.ext fun _ => by simp [map_add]⟩,
      fun _ _ => LinearMap.ext fun _ => by simp [map_smul]⟩, fun x => F.alt (eV.symm x)⟩
  let tr3 : Alt3FormOn (Fin 6 → GaloisField 2 s) → Alt3FormOn (Fin (6 * s) → ZMod 2) := fun F =>
    ⟨⟨⟨fun x => ⟨⟨fun y => (F.trilin (eV.symm x) (eV.symm y)).comp eV.symm.toLinearMap,
      fun _ _ => LinearMap.ext fun _ => by simp [map_add]⟩, fun _ _ => LinearMap.ext fun _ => by simp [map_smul]⟩,
      fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [map_add]⟩,
      fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [map_smul]⟩,
      fun x z => F.alt12 (eV.symm x) (eV.symm z), fun x y => F.alt23 (eV.symm x) (eV.symm y)⟩
  refine ⟨fun i => tr2 (ωV i), fun i => tr3 (τV i), ?_,
    fun v₁ v₂ v₃ v₄ v₅ => hsyzV (eV.symm v₁) (eV.symm v₂) (eV.symm v₃) (eV.symm v₄) (eV.symm v₅), ?_⟩
  · intro c hc
    let B_V := ∑ i : Fin s, c i • (ωV i).bilin; let B_F := ∑ i : Fin s, c i • (tr2 (ωV i)).bilin
    have hB_eq : ∀ x y, B_F x y = B_V (eV.symm x) (eV.symm y) := fun _ _ => by simp [B_F, B_V, tr2, LinearMap.sum_apply, LinearMap.smul_apply]
    have hkerV : LinearMap.ker B_V = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker B_V; rw [hrkV c hc, hV_dim] at hrn; exact Submodule.finrank_eq_zero.mp (by omega)
    have hkerF : LinearMap.ker B_F = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
      have hmem : eV.symm x ∈ LinearMap.ker B_V := LinearMap.ext fun y => by
        have h := LinearMap.congr_fun hx (eV y); rwa [hB_eq, eV.symm_apply_apply] at h
      rw [hkerV, Submodule.mem_bot] at hmem; have h2 := congrArg eV hmem; rwa [eV.apply_symm_apply, map_zero] at h2
    have hrnF := LinearMap.finrank_range_add_finrank_ker B_F
    rw [hkerF, finrank_bot, add_zero, Module.finrank_fin_fun] at hrnF; exact hrnF
  · rintro ⟨A, hsymm, hA⟩; apply hnkV
    refine ⟨fun i j => (A i j).comp eV.toLinearMap, fun i j => by dsimp only; rw [hsymm i j],
      fun i => LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_⟩
    have h := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun (hA i) (eV x)) (eV y)) (eV z)
    have hL : (tr3 (τV i)).trilin (eV x) (eV y) (eV z) = (τV i).trilin x y z := by
      change (τV i).trilin (eV.symm (eV x)) (eV.symm (eV y)) (eV.symm (eV z)) = _; simp
    have hR : (∑ j : Fin s, (wedge12ToAlt3 (A i j) (tr2 (ωV j))).trilin) (eV x) (eV y) (eV z) =
        (∑ j : Fin s, (wedge12ToAlt3 ((A i j).comp eV.toLinearMap) (ωV j)).trilin) x y z := by
      simp only [LinearMap.sum_apply]; refine Finset.sum_congr rfl fun j _ => ?_
      change A i j (eV x) * (ωV j).bilin (eV.symm (eV y)) (eV.symm (eV z)) +
        A i j (eV y) * (ωV j).bilin (eV.symm (eV x)) (eV.symm (eV z)) +
        A i j (eV z) * (ωV j).bilin (eV.symm (eV x)) (eV.symm (eV y)) = _
      simp [wedge12ToAlt3, wedge12Eval]
    rw [hL, hR] at h; exact h

/-- **`[SHARP s = 1 COUNTEREXAMPLE AT RANK 6 (𝔽₂^6 — PRIMITIVE 3-FORM)]`:** -/
theorem deg5_s1_f2_6_counterexample_rank6 :
    ∃ (ω : Alt2FormOn (Fin 6 → ZMod 2)) (τ : Alt3FormOn (Fin 6 → ZMod 2)),
      finrank (ZMod 2) (LinearMap.range ω.bilin) = 6 ∧
      (∀ v₁ v₂ v₃ v₄ v₅, wedge23EvalBilin ω.bilin τ.trilin v₁ v₂ v₃ v₄ v₅ = 0) ∧
      ¬ ∃ α : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2, τ.trilin = (wedge12ToAlt3 α ω).trilin := by
  obtain ⟨ωf, τf, hrk, hsyz, hnk⟩ := galois_deg5_obstruction_family_general_s 1 (le_refl 1)
  refine ⟨ωf 0, τf 0, ?_, fun v₁ v₂ v₃ v₄ v₅ => by simpa [Fin.sum_univ_one] using hsyz v₁ v₂ v₃ v₄ v₅, ?_⟩
  · have h := hrk (fun _ => 1) (fun h0 => by have := congrFun h0 0; simp at this)
    have h1 : (∑ i : Fin 1, (1 : ZMod 2) • (ωf i).bilin) = (ωf 0).bilin := by rw [Fin.sum_univ_one, one_smul]
    rwa [h1] at h
  · rintro ⟨α, hα⟩; apply hnk
    exact ⟨fun _ _ => α, fun _ _ => rfl, fun i => by fin_cases i; simpa [Fin.sum_univ_one] using hα⟩

/-- **`[SHARP s = 2 COUNTEREXAMPLE AT min_rank = 12 (𝔽₄^6)]`:** -/
theorem deg5_s2_f4_6_counterexample_rank12 :
    ∃ (ω : Fin 2 → Alt2FormOn (Fin 12 → ZMod 2)) (τ : Fin 2 → Alt3FormOn (Fin 12 → ZMod 2)),
      (∀ c : Fin 2 → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin 2, c i • (ω i).bilin)) = 12) ∧
      IsFiveFormSyzygyOn ω τ ∧ ¬ IsFiveFormKoszulOn ω τ :=
  galois_deg5_obstruction_family_general_s 2 (by omega)

/-- **`[SHARP s = 3 COUNTEREXAMPLE AT min_rank = 18 (𝔽₈^6)]`:** -/
theorem deg5_s3_f8_6_counterexample_rank18 :
    ∃ (ω : Fin 3 → Alt2FormOn (Fin 18 → ZMod 2)) (τ : Fin 3 → Alt3FormOn (Fin 18 → ZMod 2)),
      (∀ c : Fin 3 → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin 3, c i • (ω i).bilin)) = 18) ∧
      IsFiveFormSyzygyOn ω τ ∧ ¬ IsFiveFormKoszulOn ω τ :=
  galois_deg5_obstruction_family_general_s 3 (by omega)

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
  ⟨fun ω τ hrk hsyz => exterior_5form_koszul_rigidity_on ω τ hrk hsyz,
   galois_deg5_obstruction_family_general_s s hs⟩

end FrontCDeg5Koszul

end RhoFloor.Frontier.Track36
