module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic
public import RhoFloor.Frontier.Track38.BeyondDegreeCore
public import RhoFloor.Frontier.Track43.MixedDiffEngine
public import RhoFloor.Frontier.Track43.PureBladeFamilies

/-!
# Track 43 — Section 3 (`SpareGateDichotomy`):
Universal `s = 1` Spare-Gate Exterior Dichotomy (`MC ≤ D` ⇒ Linear Divisor OR Low Essential
Dimension `codim ≤ D + 2`), Universal Multi-Output **`MC, B₂ NL ≥ D + m`** (`+2` Past Boyar–Find,
`+1` Past Track 38), & Explicit Single-Output (`N = D + 3`, `MC ≥ D + 1`, Exact `MC = 4` at `D = 3`)
and Multi-Output (`∀ D ≥ 3, r ≥ 1`, `MC ≥ D + r`) Families

100% pure-Mathlib4 Lean 4 formalization (`0` Era-2 imports, default heartbeats, strict
`autoImplicit = false`, every public declaration depending strictly on
`[propext, Classical.choice, Quot.sound]`).

## Main Exported Results
1. **Flagship 4 (`mcCircuit_s1_exterior_dichotomy`, `b2Circuit_s1_exterior_dichotomy`):**
   For ANY `N ≥ 1`, `D ≥ 2`, and ANY unrestricted `MCCircuit N 1` (or 16-gate `B2Circuit N 1`)
   of size `≤ D` computing a degree-`≤ D` Boolean function `H : F2Fun N`, EITHER:
   - there exists a nonzero linear form `ℓ : Fin N → ZMod 2` such that `evalLin ℓ * H ∈ PolyLe N D`, OR
   - there exists a subspace `W ≤ (Fin N → ZMod 2)` with `N ≤ finrank W + (D + 2)` such that
     every `u` in `W` satisfies `boolDiff u H ∈ PolyLe N (D - 2)`.
2. **Flagship 5 (`mc_ge_add_of_s1_obstruction`, `b2_nl_ge_add_of_s1_obstruction`):**
   Universal multi-output lower bound **`MC, B₂ NL ≥ D + m`** (`+2` past Boyar–Find `D + m - 2`,
   `+1` past Track 38 `D + m - 1`) whenever every nonzero output combination `H_c` avoids both
   branches of the `s = 1` dichotomy.
3. **Flagship 6 (`s1SingleTarget`, `s1SingleTarget_mc_ge`, `s1SingleTarget_b2_nl_ge`,
   `s1SingleTarget3_mc_le`):**
   For EVERY `D ≥ 3`, an explicit single-output degree-`D` Boolean function on minimal `N = D + 3`
   variables (`★τ_{D+3}`) with **`MC, B₂ NL ≥ D + 1`** (`+2` past Schnorr's `D - 1`), and an
   explicit `4`-AND circuit at `D = 3, N = 6` (`x_0 x_1 x_2 + x_3 x_4 x_5`) proving **`MC = 4`**.
4. **Flagship 7 (`s1MultiDisjointTarget`, `s1MultiDisjointTarget_mc_ge`,
   `s1MultiDisjointTarget_b2_nl_ge`):**
   For EVERY `D ≥ 3` and `r ≥ 1`, an explicit `r`-output degree-`D` family on `r * (D + 3)`
   variables with **`MC, B₂ NL ≥ D + r`**.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track43

open scoped BigOperators Matrix
open Finset
open RhoFloor.Frontier.Track38

/-! ## Section 3.1: Linear-Algebraic & Degree Helpers for `s = 1` -/

section S1Helpers

lemma evalLin_add_eq {N : ℕ} (u v : Fin N → ZMod 2) :
    evalLin (u + v) = evalLin u + evalLin v := by
  funext x; exact evalLin_add_form u v x

lemma evalLin_smul_eq {N : ℕ} (c : ZMod 2) (u : Fin N → ZMod 2) :
    evalLin (c • u) = c • evalLin u := by
  funext x; exact evalLin_smul_form c u x

lemma evalLin_sum_eq {N : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Fin N → ZMod 2) :
    evalLin (∑ i ∈ s, f i) = ∑ i ∈ s, evalLin (f i) := by
  induction s using Finset.induction_on with
  | empty =>
      funext x; simp [evalLin]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, evalLin_add_eq, ih, Finset.sum_insert ha]

lemma evalLin_mul_self_pair {N : ℕ} (ca cb : ZMod 2) (a b : Fin N → ZMod 2) :
    evalLin (ca • a + cb • b) * (evalLin a * evalLin b) =
      (ca + cb) • (evalLin a * evalLin b) := by
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, evalLin_add_eq, evalLin_smul_eq, Pi.add_apply]
  rcases z2_eq_zero_or_one (evalLin a x) with hA | hA <;>
    rcases z2_eq_zero_or_one (evalLin b x) with hB | hB <;>
    simp [hA, hB]

lemma gateQuad_decomp {N : ℕ} (G : MCGate N) :
    let a : Fin N → ZMod 2 := fun i => boolToZ2 (G.left.mask i)
    let b : Fin N → ZMod 2 := fun i => boolToZ2 (G.right.mask i)
    let cL : ZMod 2 := boolToZ2 G.left.const
    let cR : ZMod 2 := boolToZ2 G.right.const
    (fun x => boolToZ2 (G.left.eval x && G.right.eval x)) =
      (fun _ => cL * cR) + cR • evalLin a + cL • evalLin b + evalLin a * evalLin b := by
  intro a b cL cR
  funext x
  simp only [boolToZ2_and, mcAffine_eval_z2, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
    smul_eq_mul, evalLin, a, b, cL, cR]
  ring

lemma gateQuad_mem_polyLe {N : ℕ} (G : MCGate N) :
    (fun x => boolToZ2 (G.left.eval x && G.right.eval x)) ∈ PolyLe N 2 := by
  rw [gateQuad_decomp G]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (const_mem_polyLe _)
    (Submodule.smul_mem _ _ (polyLe_mono (by omega : 1 ≤ 2) (evalLin_mem_polyLe _))))
    (Submodule.smul_mem _ _ (polyLe_mono (by omega : 1 ≤ 2) (evalLin_mem_polyLe _))))
    (by simpa using polyLe_mul (evalLin_mem_polyLe _) (evalLin_mem_polyLe _))

lemma evalLin_mul_gateQuad_mem_polyLe {N : ℕ} (G : MCGate N) (ca cb : ZMod 2) :
    let a : Fin N → ZMod 2 := fun i => boolToZ2 (G.left.mask i)
    let b : Fin N → ZMod 2 := fun i => boolToZ2 (G.right.mask i)
    evalLin (ca • a + cb • b) * (fun x => boolToZ2 (G.left.eval x && G.right.eval x)) ∈ PolyLe N 2 := by
  intro a b
  let ℓ := ca • a + cb • b
  have hexp : evalLin ℓ * (fun x => boolToZ2 (G.left.eval x && G.right.eval x)) =
      (boolToZ2 G.left.const * boolToZ2 G.right.const) • evalLin ℓ +
      boolToZ2 G.right.const • (evalLin ℓ * evalLin a) +
      boolToZ2 G.left.const • (evalLin ℓ * evalLin b) +
      (ca + cb) • (evalLin a * evalLin b) := by
    have hq := gateQuad_decomp G
    have hp := evalLin_mul_self_pair ca cb a b
    funext x
    have hqx := congrFun hq x
    have hpx := congrFun hp x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ℓ] at hqx hpx ⊢
    rw [hqx]; linear_combination hpx
  rw [hexp]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (polyLe_mono (by omega : 1 ≤ 2) (evalLin_mem_polyLe ℓ)))
    (Submodule.smul_mem _ _ (by simpa using polyLe_mul (evalLin_mem_polyLe ℓ) (evalLin_mem_polyLe a))))
    (Submodule.smul_mem _ _ (by simpa using polyLe_mul (evalLin_mem_polyLe ℓ) (evalLin_mem_polyLe b))))
    (Submodule.smul_mem _ _ (by simpa using polyLe_mul (evalLin_mem_polyLe a) (evalLin_mem_polyLe b)))

lemma evalLin_mul_linProdOn_of_comb {N D : ℕ} (M : Fin D → Fin N → ZMod 2)
    (s : Finset (Fin D)) (c : Fin D → ZMod 2) :
    evalLin (∑ r ∈ s, c r • M r) * linProdOn M s = (∑ r ∈ s, c r) • linProdOn M s := by
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, evalLin_sum_eq, evalLin_smul_eq,
    Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hprod : linProdOn M s x = evalLin (M r) x * linProdOn M (s.erase r) x := by
    unfold linProdOn; rw [← Finset.mul_prod_erase s _ hr]
  rw [mul_assoc, hprod, ← mul_assoc (evalLin (M r) x), z2_mul_self]

lemma eval_snoc_decomp {N : ℕ} (F : F2Fun (N + 1)) (q : (Fin N → Bool) → Bool) (x : Fin N → Bool) :
    F (Fin.snoc (α := fun _ => Bool) x (q x)) =
      F (Fin.snoc (α := fun _ => Bool) x false) +
        boolToZ2 (q x) * boolDiff (lastDir N) F (Fin.snoc (α := fun _ => Bool) x false) := by
  cases hq : q x
  · simp
  · simp only [boolToZ2_true, one_mul, boolDiff]
    have hxor : (fun i => xor (Fin.snoc (α := fun _ => Bool) x false i) (lastDir N i)) =
        Fin.snoc (α := fun _ => Bool) x true := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [lastDir]
      · intro j; simp [lastDir, Fin.snoc_castSucc]
    rw [hxor]
    set A := F (Fin.snoc (α := fun _ => Bool) x false)
    set B := F (Fin.snoc (α := fun _ => Bool) x true)
    calc B = A + (A + B) := by rw [← add_assoc, z2_add_self, zero_add]
      _ = A + (B + A) := by rw [add_comm A B]

lemma eval_snoc_false_mem_polyLe {N d : ℕ} {F : F2Fun (N + 1)} (hF : F ∈ PolyLe (N + 1) d) :
    (fun x : Fin N → Bool => F (Fin.snoc (α := fun _ => Bool) x false)) ∈ PolyLe N d := by
  refine Submodule.span_induction
    (p := fun G _ => (fun x : Fin N → Bool => G (Fin.snoc (α := fun _ => Bool) x false)) ∈ PolyLe N d)
    ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨S, hS, rfl⟩
    by_cases hlast : Fin.last N ∈ S
    · have h0 : (fun x : Fin N → Bool => monom S (Fin.snoc (α := fun _ => Bool) x false)) = 0 := by
        funext x; simp only [monom, Pi.zero_apply]
        exact Finset.prod_eq_zero hlast (by simp)
      rw [h0]; exact Submodule.zero_mem _
    · let S0 : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.castSucc ∈ S)
      have hcard : S0.card ≤ S.card := by
        have hinj : Function.Injective (Fin.castSucc : Fin N → Fin (N + 1)) := Fin.castSucc_injective N
        rw [← Finset.card_image_of_injective S0 hinj]
        refine Finset.card_le_card fun y hy => ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hi).2
      have heq : (fun x : Fin N → Bool => monom S (Fin.snoc (α := fun _ => Bool) x false)) = monom S0 := by
        funext x; simp only [monom]
        symm
        refine Finset.prod_bij (fun i _ => i.castSucc)
          (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.castSucc_injective N h)
          (fun y hy => ?_)
          (fun i _ => by simp [Fin.snoc_castSucc])
        refine Fin.lastCases (fun h => absurd h hlast) (fun i hi => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩) y hy
      rw [heq]; exact monom_mem_polyLe S0 (le_trans hcard hS)
  · exact Submodule.zero_mem _
  · intro f g _ _ hf hg; exact Submodule.add_mem _ hf hg
  · intro c f _ hf; exact Submodule.smul_mem _ c hf

lemma subst_polyLe_of_deg1 {N d : ℕ} {F : F2Fun (N + 1)} (hF : F ∈ PolyLe (N + 1) d)
    (q : (Fin N → Bool) → Bool) (hq : (fun x => boolToZ2 (q x)) ∈ PolyLe N 1) :
    (fun x => F (Fin.snoc (α := fun _ => Bool) x (q x))) ∈ PolyLe N d := by
  have hdec : (fun x => F (Fin.snoc (α := fun _ => Bool) x (q x))) =
      (fun x => F (Fin.snoc (α := fun _ => Bool) x false)) +
        (fun x => boolToZ2 (q x)) *
          (fun x => boolDiff (lastDir N) F (Fin.snoc (α := fun _ => Bool) x false)) := by
    funext x; exact eval_snoc_decomp F q x
  rw [hdec]
  refine Submodule.add_mem _ (eval_snoc_false_mem_polyLe hF) ?_
  cases d with
  | zero =>
      have h0 : boolDiff (lastDir N) F = 0 :=
        mem_polyLt_zero_iff.mp (boolDiff_mem_polyLt (lastDir N) hF)
      rw [h0]
      have hz : (fun x => boolToZ2 (q x)) * (fun x : Fin N → Bool => (0 : F2Fun (N + 1)) (Fin.snoc (α := fun _ => Bool) x false)) = 0 := by
        funext x; simp
      rw [hz]; exact Submodule.zero_mem _
  | succ d' =>
      have hdiff : boolDiff (lastDir N) F ∈ PolyLe (N + 1) d' := boolDiff_mem_polyLe (lastDir N) hF
      have hprod := polyLe_mul hq (eval_snoc_false_mem_polyLe hdiff)
      simpa [Nat.add_comm] using hprod

lemma subst_polyLe_of_deg2 {N d : ℕ} {F : F2Fun (N + 1)} (hF : F ∈ PolyLe (N + 1) d)
    (q : (Fin N → Bool) → Bool) (hq : (fun x => boolToZ2 (q x)) ∈ PolyLe N 2) :
    (fun x => F (Fin.snoc (α := fun _ => Bool) x (q x))) ∈ PolyLe N (d + 1) := by
  have hdec : (fun x => F (Fin.snoc (α := fun _ => Bool) x (q x))) =
      (fun x => F (Fin.snoc (α := fun _ => Bool) x false)) +
        (fun x => boolToZ2 (q x)) *
          (fun x => boolDiff (lastDir N) F (Fin.snoc (α := fun _ => Bool) x false)) := by
    funext x; exact eval_snoc_decomp F q x
  rw [hdec]
  refine Submodule.add_mem _ (polyLe_mono (by omega) (eval_snoc_false_mem_polyLe hF)) ?_
  cases d with
  | zero =>
      have h0 : boolDiff (lastDir N) F = 0 :=
        mem_polyLt_zero_iff.mp (boolDiff_mem_polyLt (lastDir N) hF)
      rw [h0]
      have hz : (fun x => boolToZ2 (q x)) * (fun x : Fin N → Bool => (0 : F2Fun (N + 1)) (Fin.snoc (α := fun _ => Bool) x false)) = 0 := by
        funext x; simp
      rw [hz]; exact Submodule.zero_mem _
  | succ d' =>
      have hdiff : boolDiff (lastDir N) F ∈ PolyLe (N + 1) d' := boolDiff_mem_polyLe (lastDir N) hF
      have hprod := polyLe_mul hq (eval_snoc_false_mem_polyLe hdiff)
      exact polyLe_mono (by omega : 2 + d' ≤ d' + 1 + 1) hprod

/-- If a product `linProd L` of `k + 1` linear forms over `𝔽₂` drops into `PolyLe N k`,
    then the `k + 1` rows of `L` are linearly dependent over `ZMod 2`. -/
theorem exists_row_linDep_of_linProd_mem_polyLe {N k : ℕ}
    (L : Fin (k + 1) → Fin N → ZMod 2) (h : linProd L ∈ PolyLe N k) :
    ∃ c : Fin (k + 1) → ZMod 2, c ≠ 0 ∧ ∑ r : Fin (k + 1), c r • L r = 0 := by
  by_contra hno
  push Not at hno
  have hrow_li : LinearIndependent (ZMod 2) L := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    exact hno c (fun h0 => hne (fun r => congrFun h0 r)) hc
  let col : Fin N → (Fin (k + 1) → ZMod 2) := fun i r => L r i
  let W : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2) := Submodule.span (ZMod 2) (Set.range col)
  have hW_top : W = ⊤ := by
    by_contra hne
    have hlt : Module.finrank (ZMod 2) W < k + 1 := by
      have h1 := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
      rw [finrank_top, Module.finrank_pi] at h1; simpa using h1
    have hq_pos : 0 < Module.finrank (ZMod 2) ((Fin (k + 1) → ZMod 2) ⧸ W) := by
      have hadd := Submodule.finrank_quotient_add_finrank W
      rw [Module.finrank_pi] at hadd; simp at hadd; omega
    let qdim := Module.finrank (ZMod 2) ((Fin (k + 1) → ZMod 2) ⧸ W)
    let eQ : ((Fin (k + 1) → ZMod 2) ⧸ W) ≃ₗ[ZMod 2] (Fin qdim → ZMod 2) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi]; simp [qdim])
    let proj0 : (Fin qdim → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj ⟨0, hq_pos⟩
    let φ : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      proj0.comp (eQ.toLinearMap.comp W.mkQ)
    let c : Fin (k + 1) → ZMod 2 := fun r => φ (Pi.single r 1)
    have hφ_apply : ∀ v : Fin (k + 1) → ZMod 2, φ v = ∑ r : Fin (k + 1), c r * v r := fun v => by
      have hv : v = ∑ r : Fin (k + 1), v r • Pi.single r (1 : ZMod 2) := by
        funext r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single r]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
        · intro h; exact absurd (Finset.mem_univ r) h
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hφ0 : ∀ v, φ v = 0 := fun v => by
        rw [hφ_apply v]; refine Finset.sum_eq_zero fun r _ => by simp [congrFun hc0 r]
      let target : Fin qdim → ZMod 2 := Pi.single ⟨0, hq_pos⟩ 1
      obtain ⟨v, hv⟩ := W.mkQ_surjective (eQ.symm target)
      have h1 : φ v = 1 := by
        simp [φ, proj0, hv, target]
      exact zero_ne_one ((hφ0 v).symm.trans h1)
    have hsum0 : ∑ r : Fin (k + 1), c r • L r = 0 := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hmem : col i ∈ W := Submodule.subset_span ⟨i, rfl⟩
      have h0 : φ (col i) = 0 := by
        simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply]
        have hmk : (Submodule.Quotient.mk (col i) : (Fin (k + 1) → ZMod 2) ⧸ W) = 0 :=
          (Submodule.Quotient.mk_eq_zero W).mpr hmem
        rw [hmk, map_zero, map_zero]
      rw [hφ_apply (col i)] at h0
      exact h0
    exact hno c hc_ne hsum0
  -- Extract a basis of k + 1 columns from Set.range col!
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent (ZMod 2) (Set.range col)
  change Submodule.span (ZMod 2) s = W at hs_span
  rw [hW_top] at hs_span
  have hfin_s : s.Finite := Set.toFinite s
  let sf : Finset (Fin (k + 1) → ZMod 2) := hfin_s.toFinset
  have hsf_coe : (sf : Set (Fin (k + 1) → ZMod 2)) = s := Set.Finite.coe_toFinset hfin_s
  have hsf_card : sf.card = k + 1 := by
    have : Fintype s := hfin_s.fintype
    have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) s) = Fintype.card s := by
      have h := finrank_span_eq_card hs_li
      rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq] at h
    rw [hs_span, finrank_top, Module.finrank_pi] at h1
    simp only [Fintype.card_fin] at h1
    have hcard_eq : Fintype.card s = sf.card := by simp [sf]
    omega
  let e_sf : Fin (k + 1) ≃ sf := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hsf_card])).symm
  have hmem_range : ∀ t : Fin (k + 1), ∃ i : Fin N, col i = (e_sf t).1 := fun t => by
    have h1 : (e_sf t).1 ∈ s := by rw [← hsf_coe]; exact (e_sf t).2
    exact hs_sub h1
  let idx : Fin (k + 1) → Fin N := fun t => Classical.choose (hmem_range t)
  have hidx_col : ∀ t : Fin (k + 1), col (idx t) = (e_sf t).1 := fun t =>
    Classical.choose_spec (hmem_range t)
  have hcol_li : LinearIndependent (ZMod 2) (fun t : Fin (k + 1) => col (idx t)) := by
    let incl : Fin (k + 1) → s := fun t => ⟨(e_sf t).1, by rw [← hsf_coe]; exact (e_sf t).2⟩
    have hincl_inj : Function.Injective incl := fun a b hab => by
      apply e_sf.injective
      exact Subtype.ext (congrArg (Subtype.val : s → _) hab)
    have hcomp : (fun t : Fin (k + 1) => col (idx t)) = ((↑) : s → Fin (k + 1) → ZMod 2) ∘ incl := by
      funext t; exact hidx_col t
    rw [hcomp]
    exact hs_li.comp incl hincl_inj
  have hidx_inj : Function.Injective idx := fun a b hab => by
    have h1 : col (idx a) = col (idx b) := congrArg col hab
    exact hcol_li.injective h1
  let S : Finset (Fin N) := Finset.univ.image idx
  have hS_card : S.card = k + 1 := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
  let eS : Fin (k + 1) ≃ (zeroFace S).free :=
    Equiv.ofBijective (fun t => ⟨idx t, Finset.mem_image_of_mem idx (Finset.mem_univ t)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b hab => hidx_inj (congrArg Subtype.val hab), by
          change Fintype.card (Fin (k + 1)) = Fintype.card S
          rw [Fintype.card_fin, Fintype.card_coe, hS_card]⟩)
  let Msub : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2) :=
    Matrix.of fun r t => L r (idx t)
  have hdet1 : Msub.det = 1 := by
    rcases z2_eq_zero_or_one Msub.det with h0 | h1
    · exfalso
      obtain ⟨v, hv_ne, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr h0
      have hcomb : ∑ t : Fin (k + 1), v t • col (idx t) = 0 := by
        funext r
        have hr := congrFun hMv r
        simp only [Msub, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hr
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col]
        rw [← hr]; exact Finset.sum_congr rfl fun t _ => mul_comm _ _
      have hv0 := Fintype.linearIndependent_iff.mp hcol_li v hcomb
      exact hv_ne (funext hv0)
    · exact h1
  have hfs := faceSum_linProd_eq_det L (zeroFace S) eS
  have hfs0 := faceSum_eq_zero_of_mem_polyLe (zeroFace S) h (by simp [zeroFace, CoordFace.dim, hS_card])
  rw [hfs0] at hfs
  have hmat_eq : (Matrix.of fun r c : Fin (k + 1) => L r (eS c).1) = Msub := by
    ext r c; rfl
  rw [hmat_eq, hdet1] at hfs
  exact zero_ne_one hfs

end S1Helpers

/-! ## Section 3.2: Flagship 4 — Universal `s = 1` Spare-Gate Exterior Dichotomy -/

section S1Dichotomy

lemma mcAffine_castLen_eval_eq {k k' : ℕ} (h : k = k') (A : MCAffine k)
    (v : Fin k → Bool) (v' : Fin k' → Bool) (hv : ∀ i : Fin k, v i = v' (Fin.cast h i)) :
    (A.castLen h).eval v' = A.eval v := by
  apply boolToZ2_injective
  rw [mcAffine_eval_z2, mcAffine_eval_z2]
  simp only [MCAffine.castLen]
  congr 1
  symm
  refine Fintype.sum_equiv (finCongr h) _ _ fun i => ?_
  simp only [finCongr, Equiv.coe_fn_mk, hv i]
  congr 2

/-- **FLAGSHIP 4A (Universal `s = 1` Spare-Gate Exterior Dichotomy, `MCCircuit`):**
    For EVERY `N ≥ 1`, `D ≥ 2`, and EVERY unrestricted `MCCircuit N 1` of size `C.mcSize ≤ D`
    computing a function `H(x) := boolToZ2 (C.eval x 0)` with `H ∈ PolyLe N D`, AT LEAST ONE holds:
    1. (**Linear Divisor**) `∃ ℓ : Fin N → ZMod 2, ℓ ≠ 0 ∧ evalLin ℓ * H ∈ PolyLe N D`; OR
    2. (**Low Essential Dimension**) `∃ W : Submodule (ZMod 2) (Fin N → ZMod 2)` with
       `N ≤ Module.finrank (ZMod 2) W + (D + 2)` such that every `u` with `(fun i => boolToZ2 (u i)) ∈ W`
       satisfies `boolDiff u H ∈ PolyLe N (D - 2)`. -/
theorem mcCircuit_s1_exterior_dichotomy {N D : ℕ} (hN : 1 ≤ N) (hD : 2 ≤ D)
    (C : MCCircuit N 1) (hsize : C.mcSize ≤ D)
    (hdeg : (fun x => boolToZ2 (C.eval x 0)) ∈ PolyLe N D) :
    let H : F2Fun N := fun x => boolToZ2 (C.eval x 0)
    (∃ ℓ : Fin N → ZMod 2, ℓ ≠ 0 ∧ evalLin ℓ * H ∈ PolyLe N D) ∨
    (∃ W : Submodule (ZMod 2) (Fin N → ZMod 2),
      N ≤ Module.finrank (ZMod 2) W + (D + 2) ∧
      ∀ u : Fin N → Bool, (fun i => boolToZ2 (u i)) ∈ W → boolDiff u H ∈ PolyLe N (D - 2)) := by
  intro H
  -- Helper: if H ∈ PolyLe N (D - 1), then any nonzero linear form gives Branch 1!
  have hbranch1_of_deg_lt : H ∈ PolyLe N (D - 1) →
      ∃ ℓ : Fin N → ZMod 2, ℓ ≠ 0 ∧ evalLin ℓ * H ∈ PolyLe N D := fun hHlt => by
    let e0 : Fin N → ZMod 2 := Pi.single (⟨0, hN⟩ : Fin N) (1 : ZMod 2)
    refine ⟨e0, fun h0 => (one_ne_zero (α := ZMod 2)) (by simpa [e0] using congrFun h0 ⟨0, hN⟩), ?_⟩
    have hmul := polyLe_mul (evalLin_mem_polyLe e0) hHlt
    exact polyLe_mono (by omega : 1 + (D - 1) ≤ D) hmul
  -- Handle C.mcSize = 0 vs g + 1 by matching C directly!
  rcases C with ⟨mcSz, prog, outputs⟩
  cases mcSz with
  | zero =>
      left; apply hbranch1_of_deg_lt
      have hout : H = (fun _ => boolToZ2 (outputs 0).const) +
          ∑ i : Fin (N + 0), boolToZ2 ((outputs 0).mask i) •
            (fun x => boolToZ2 (prog.evalWires x i)) := by
        funext x; simp only [H, MCCircuit.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact mcAffine_eval_z2 (outputs 0) (prog.evalWires x)
      rw [hout]
      refine polyLe_mono (by omega : 0 + 1 ≤ D - 1) (Submodule.add_mem _ (const_mem_polyLe _)
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mcProgram_wire_mem_polyLe 0 N prog i)))
  | succ g =>
      -- Peel Gate 1 from prog (which has g + 1 gates, g ≤ D - 1).
      dsimp only at hsize hdeg H
      have hg_le : g ≤ D - 1 := by omega
      let P : MCProgram N (g + 1) := prog
      let outA : MCAffine (N + (g + 1)) := outputs 0
      have hH_P : H = fun x => boolToZ2 (outA.eval (P.evalWires x)) := rfl
      let res := peelFirstGate P
      let q : (Fin N → Bool) → Bool := fun x => res.1.left.eval x && res.1.right.eval x
      let a : Fin N → ZMod 2 := fun i => boolToZ2 (res.1.left.mask i)
      let b : Fin N → ZMod 2 := fun i => boolToZ2 (res.1.right.mask i)
      let cL : ZMod 2 := boolToZ2 res.1.left.const
      let cR : ZMod 2 := boolToZ2 res.1.right.const
      let A' : MCAffine ((N + 1) + g) := outA.castLen (by omega : N + (g + 1) = (N + 1) + g)
      let G : F2Fun (N + 1) := fun y => boolToZ2 (A'.eval (res.2.evalWires y))
      have hH_eq_G : ∀ x : Fin N → Bool, H x = G (Fin.snoc (α := fun _ => Bool) x (q x)) := fun x => by
        rw [hH_P]
        dsimp only [G, A', q]
        have heq := mcAffine_castLen_eval_eq (by omega : N + (g + 1) = (N + 1) + g) outA
          (P.evalWires x) (res.2.evalWires (Fin.snoc (α := fun _ => Bool) x (res.1.left.eval x && res.1.right.eval x)))
          (fun i => peelFirstGate_evalWires P x i)
        rw [heq]
      -- Helper: for any E ∈ PolyLe (N + 1) (D - 1) and any ca cb, evalLin (ca•a + cb•b) * E(·, q) ∈ PolyLe N D!
      have hmul_E : ∀ (E : F2Fun (N + 1)) (_ : E ∈ PolyLe (N + 1) (D - 1)) (ca cb : ZMod 2),
          evalLin (ca • a + cb • b) * (fun x => E (Fin.snoc (α := fun _ => Bool) x (q x))) ∈ PolyLe N D := by
        intro E hE ca cb
        have hdec : evalLin (ca • a + cb • b) * (fun x => E (Fin.snoc (α := fun _ => Bool) x (q x))) =
            evalLin (ca • a + cb • b) * (fun x => E (Fin.snoc (α := fun _ => Bool) x false)) +
            (evalLin (ca • a + cb • b) * (fun x => boolToZ2 (q x))) *
              (fun x => boolDiff (lastDir N) E (Fin.snoc (α := fun _ => Bool) x false)) := by
          funext x
          simp only [Pi.mul_apply, Pi.add_apply, eval_snoc_decomp E q x]; ring
        rw [hdec]
        refine Submodule.add_mem _
          (polyLe_mono (by omega : 1 + (D - 1) ≤ D)
            (polyLe_mul (evalLin_mem_polyLe _) (eval_snoc_false_mem_polyLe hE))) ?_
        have hdiffE : boolDiff (lastDir N) E ∈ PolyLe (N + 1) (D - 2) := by
          have hE' : E ∈ PolyLe (N + 1) ((D - 2) + 1) := polyLe_mono (by omega) hE
          exact boolDiff_mem_polyLe (lastDir N) hE'
        have hmul2 := polyLe_mul (evalLin_mul_gateQuad_mem_polyLe res.1 ca cb) (eval_snoc_false_mem_polyLe hdiffE)
        exact polyLe_mono (by omega : 2 + (D - 2) ≤ D) hmul2
      -- Split on whether G ∈ PolyLe (N + 1) (D - 1).
      by_cases hG_lt : G ∈ PolyLe (N + 1) (D - 1)
      · -- Case A: G ∈ PolyLe (N + 1) (D - 1).
        left
        by_cases ha0 : a = 0
        · apply hbranch1_of_deg_lt
          have hq1 : (fun x => boolToZ2 (q x)) ∈ PolyLe N 1 := by
            rw [gateQuad_decomp res.1]
            have ha_zero : evalLin a = 0 := by funext x; simp [evalLin, ha0]
            have hsimp : (fun _ => cL * cR) + cR • evalLin a + cL • evalLin b + evalLin a * evalLin b =
                (fun _ => cL * cR) + cL • evalLin b := by
              funext x; simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
              have hx := congrFun ha_zero x; simp [a] at hx; rw [hx]; ring
            change (fun _ => cL * cR) + cR • evalLin a + cL • evalLin b + evalLin a * evalLin b ∈ PolyLe N 1
            rw [hsimp]
            exact Submodule.add_mem _ (const_mem_polyLe _) (Submodule.smul_mem _ _ (evalLin_mem_polyLe b))
          have hHeq : H = fun x => G (Fin.snoc (α := fun _ => Bool) x (q x)) := funext hH_eq_G
          rw [hHeq]; exact subst_polyLe_of_deg1 hG_lt q hq1
        · refine ⟨a, ha0, ?_⟩
          have hHeq : H = fun x => G (Fin.snoc (α := fun _ => Bool) x (q x)) := funext hH_eq_G
          rw [hHeq]
          have ha_comb : a = (1 : ZMod 2) • a + (0 : ZMod 2) • b := by simp
          simpa [← ha_comb] using hmul_E G hG_lt 1 0
      · -- Case B: G ∉ PolyLe (N + 1) (D - 1). Since G ∈ PolyLe (N + 1) (g + 1), we have g = D - 1!
        have hG_deg : G ∈ PolyLe (N + 1) (g + 1) := by
          have hout : G = (fun _ => boolToZ2 A'.const) +
              ∑ i : Fin ((N + 1) + g), boolToZ2 (A'.mask i) •
                (fun y => boolToZ2 (res.2.evalWires y i)) := by
            funext y; simp only [G, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            exact mcAffine_eval_z2 A' (res.2.evalWires y)
          rw [hout]
          exact Submodule.add_mem _ (const_mem_polyLe _)
            (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mcProgram_wire_mem_polyLe g (N + 1) res.2 i))
        have hg_eq : g + 1 = D := by
          by_contra hne
          exact hG_lt (polyLe_mono (by omega : g + 1 ≤ D - 1) hG_deg)
        have hG_not_lt : G ∉ PolyLe (N + 1) g := by
          rwa [show g = D - 1 by omega]
        obtain ⟨M, β_G, hM_top, hM_d1, hM_d2, _⟩ := mcProgram_mixed_diff_bivector g (N + 1) res.2 A' hG_not_lt
        -- Check whether ANY row of M has entry 1 in the last column (Fin.last N)!
        by_cases hlast : ∃ r₀ : Fin (g + 1), M r₀ (Fin.last N) = 1
        · -- Subcase B1: row r₀ uses the new variable z = q(x) ⇒ Branch 1 (Linear Divisor)!
          left
          obtain ⟨r₀, hr₀⟩ := hlast
          let c_red : Fin (g + 1) → ZMod 2 := fun r => if r = r₀ then 0 else M r (Fin.last N)
          have hc_red0 : c_red r₀ = 0 := by simp [c_red]
          obtain ⟨_, _, hM'_top, _, _⟩ := exists_rowReduce_biv M r₀ c_red hc_red0
          let M' : Fin (g + 1) → Fin (N + 1) → ZMod 2 := fun r j => M r j + c_red r * M r₀ j
          have hM'_last : ∀ r : Fin (g + 1), M' r (Fin.last N) = if r = r₀ then 1 else 0 := fun r => by
            dsimp only [M', c_red]
            by_cases hr : r = r₀
            · subst hr; simp [hr₀]
            · simp [hr, hr₀]
          let E : F2Fun (N + 1) := G + linProd M'
          have hE_mem : E ∈ PolyLe (N + 1) (D - 1) := by
            have hE_g : E ∈ PolyLe (N + 1) g := by
              have htri : E = (G + linProd M) + (linProd M + linProd M') := by
                funext y; simp only [E, Pi.add_apply]
                rw [add_assoc, ← add_assoc (linProd M y), z2_add_self, zero_add]
              rw [htri]; exact Submodule.add_mem _ hM_top hM'_top
            exact polyLe_mono (by omega : g ≤ D - 1) hE_g
          let Mold : Fin (g + 1) → Fin N → ZMod 2 := fun r i => M' r i.castSucc
          let Q : F2Fun N := linProdOn Mold (Finset.univ.erase r₀)
          have hQ_mem : Q ∈ PolyLe N (D - 1) := by
            have hc : (Finset.univ.erase r₀).card = D - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]; omega
            rw [← hc]; exact linProdOn_mem_polyLe Mold _
          have hlinM'_subst : (fun x => linProd M' (Fin.snoc (α := fun _ => Bool) x (q x))) =
              (evalLin (Mold r₀) + (fun x => boolToZ2 (q x))) * Q := by
            funext x
            simp only [linProd, Pi.mul_apply, Pi.add_apply, Q, linProdOn]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
            congr 1
            · rw [Fin.sum_univ_castSucc, hM'_last r₀]
              simp only [↓reduceIte, one_mul, Fin.snoc_last, evalLin, Mold]
              congr 1; exact Finset.sum_congr rfl fun i _ => by simp [Fin.snoc_castSucc]
            · refine Finset.prod_congr rfl fun r hr => ?_
              have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
              rw [Fin.sum_univ_castSucc, hM'_last r]
              simp only [hne, ↓reduceIte, zero_mul, add_zero, evalLin, Mold]
              exact Finset.sum_congr rfl fun i _ => by simp [Fin.snoc_castSucc]
          have hH_decomp : H = (fun x => E (Fin.snoc (α := fun _ => Bool) x (q x))) +
              (evalLin (Mold r₀) + (fun x => boolToZ2 (q x))) * Q := by
            funext x
            have h1 := hH_eq_G x
            have h2 := congrFun hlinM'_subst x
            simp only [E, Pi.add_apply, Pi.mul_apply] at h2 ⊢
            rw [h1, ← h2, add_assoc, z2_add_self, add_zero]
          -- Linear part of (Mold r₀ + q):
          let Lq : F2Fun N := (fun _ => cL * cR) + evalLin (Mold r₀) + cR • evalLin a + cL • evalLin b
          have hLq_mem : Lq ∈ PolyLe N 1 :=
            Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (const_mem_polyLe _)
              (evalLin_mem_polyLe _)) (Submodule.smul_mem _ _ (evalLin_mem_polyLe a)))
              (Submodule.smul_mem _ _ (evalLin_mem_polyLe b))
          have hH_split : H = (fun x => E (Fin.snoc (α := fun _ => Bool) x (q x))) +
              Lq * Q + (evalLin a * evalLin b) * Q := by
            rw [hH_decomp]
            have hq := gateQuad_decomp res.1
            funext x
            have hqx := congrFun hq x
            simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Lq, a, b, cL, cR, q] at hqx ⊢
            rw [hqx]; ring
          -- Deduce (evalLin a * evalLin b) * Q ∈ PolyLe N D!
          have habQ_mem : (evalLin a * evalLin b) * Q ∈ PolyLe N D := by
            have hE_q : (fun x => E (Fin.snoc (α := fun _ => Bool) x (q x))) ∈ PolyLe N D :=
              polyLe_mono (by omega : (D - 1) + 1 ≤ D) (subst_polyLe_of_deg2 hE_mem q (gateQuad_mem_polyLe res.1))
            have hLqQ : Lq * Q ∈ PolyLe N D :=
              polyLe_mono (by omega : 1 + (D - 1) ≤ D) (polyLe_mul hLq_mem hQ_mem)
            have hsolve : (evalLin a * evalLin b) * Q =
                H + (fun x => E (Fin.snoc (α := fun _ => Bool) x (q x))) + Lq * Q := by
              rw [hH_split]; funext x; simp only [Pi.add_apply]; ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]
            rw [hsolve]
            exact Submodule.add_mem _ (Submodule.add_mem _ hdeg hE_q) hLqQ
          -- Build the (D + 1)-row matrix L1 whose linProd equals (evalLin a * evalLin b) * Q!
          let L1 : Fin (D + 1) → Fin N → ZMod 2 := fun t =>
            if ht : t.1 < g + 1 then
              if (⟨t.1, ht⟩ : Fin (g + 1)) = r₀ then a else Mold ⟨t.1, ht⟩
            else b
          have hlin1 : linProd L1 = (evalLin a * evalLin b) * Q := by
            funext x
            simp only [linProd, Pi.mul_apply, Q, linProdOn]
            rw [Fin.prod_univ_castSucc]
            have hlast_b : (∑ i : Fin N, L1 (Fin.last D) i * boolToZ2 (x i)) = evalLin b x := by
              have hnot : ¬ ((Fin.last D).1 < g + 1) := by simp only [Fin.val_last]; omega
              simp only [L1, hnot, ↓reduceDIte, evalLin]
            rw [hlast_b]
            have heq_pre : (∏ r : Fin D, ∑ i : Fin N, L1 r.castSucc i * boolToZ2 (x i)) =
                evalLin a x * ∏ r ∈ Finset.univ.erase r₀, evalLin (Mold r) x := by
              have heq_idx : (∏ r : Fin D, ∑ i : Fin N, L1 r.castSucc i * boolToZ2 (x i)) =
                  ∏ r : Fin (g + 1), evalLin (if r = r₀ then a else Mold r) x := by
                refine Fintype.prod_equiv (finCongr hg_eq.symm) _ _ fun r => ?_
                have hlt : r.castSucc.1 < g + 1 := by simp only [Fin.val_castSucc]; omega
                have hmk : (⟨r.castSucc.1, hlt⟩ : Fin (g + 1)) = finCongr hg_eq.symm r := by ext; simp
                simp only [L1, hlt, ↓reduceDIte, hmk, evalLin]
              rw [heq_idx, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
              simp only [↓reduceIte]
              congr 1
              exact Finset.prod_congr rfl fun r hr => by simp [(Finset.mem_erase.mp hr).1]
            rw [heq_pre]; ring
          have hlin1_mem : linProd L1 ∈ PolyLe N D := by rwa [hlin1]
          obtain ⟨c, hc_ne, hc_dep⟩ := exists_row_linDep_of_linProd_mem_polyLe L1 hlin1_mem
          -- Split the linear dependence into ca • a + cb • b = ∑_{r ≠ r₀} c_r • Mold r!
          let r0D : Fin D := finCongr hg_eq r₀
          let ca : ZMod 2 := c r0D.castSucc
          let cb : ZMod 2 := c (Fin.last D)
          let cM : Fin (g + 1) → ZMod 2 := fun r => c (finCongr hg_eq r).castSucc
          let ℓ : Fin N → ZMod 2 := ca • a + cb • b
          have hℓ_eq_sum : ℓ = ∑ r ∈ Finset.univ.erase r₀, cM r • Mold r := by
            have hsplit : ∑ t : Fin (D + 1), c t • L1 t =
                cb • b + ca • a + ∑ r ∈ Finset.univ.erase r₀, cM r • Mold r := by
              rw [Fin.sum_univ_castSucc]
              have hlastL : L1 (Fin.last D) = b := by
                have hnot : ¬ ((Fin.last D).1 < g + 1) := by simp only [Fin.val_last]; omega
                simp only [L1, hnot, ↓reduceDIte]
              rw [hlastL]
              have hpre : ∑ r : Fin D, c r.castSucc • L1 r.castSucc =
                  ca • a + ∑ r ∈ Finset.univ.erase r₀, cM r • Mold r := by
                have h1 : ∑ r : Fin D, c r.castSucc • L1 r.castSucc =
                    ∑ r : Fin (g + 1), cM r • (if r = r₀ then a else Mold r) := by
                  refine Fintype.sum_equiv (finCongr hg_eq.symm) _ _ fun r => ?_
                  have hlt : r.castSucc.1 < g + 1 := by simp only [Fin.val_castSucc]; omega
                  have hmk : (⟨r.castSucc.1, hlt⟩ : Fin (g + 1)) = finCongr hg_eq.symm r := by ext; simp
                  simp only [L1, hlt, ↓reduceDIte, hmk, cM]
                  congr 1
                rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
                simp only [↓reduceIte, cM, ca, r0D]
                congr 1
                exact Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_erase.mp hr).1]
              rw [hpre]; abel
            rw [hsplit] at hc_dep
            funext i
            have hi := congrFun hc_dep i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply, ℓ] at hi ⊢
            set S := ∑ r ∈ Finset.univ.erase r₀, cM r * Mold r i
            calc ca * a i + cb * b i = (cb * b i + ca * a i + S) + S := by
                  ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]
              _ = S := by rw [hi, zero_add]
          by_cases hℓ_nz : ℓ ≠ 0
          · -- Sub-subcase B1a: ℓ = ca•a + cb•b ≠ 0!
            refine ⟨ℓ, hℓ_nz, ?_⟩
            have hℓQ : evalLin ℓ * Q ∈ PolyLe N (D - 1) := by
              rw [hℓ_eq_sum]
              have h1 : (∑ r ∈ Finset.univ.erase r₀, cM r) • Q ∈ PolyLe N (D - 1) :=
                Submodule.smul_mem _ _ hQ_mem
              rwa [← evalLin_mul_linProdOn_of_comb Mold (Finset.univ.erase r₀) cM] at h1
            have hmul_H : evalLin ℓ * H =
                evalLin ℓ * (fun x => E (Fin.snoc (α := fun _ => Bool) x (q x))) +
                Lq * (evalLin ℓ * Q) +
                (ca + cb) • ((evalLin a * evalLin b) * Q) := by
              rw [hH_split]
              have hp := evalLin_mul_self_pair ca cb a b
              funext x
              have hpx := congrFun hp x
              simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ℓ] at hpx ⊢
              linear_combination Q x * hpx
            rw [hmul_H]
            exact Submodule.add_mem _ (Submodule.add_mem _ (hmul_E E hE_mem ca cb)
              (polyLe_mono (by omega : 1 + (D - 1) ≤ D) (polyLe_mul hLq_mem hℓQ)))
              (Submodule.smul_mem _ _ habQ_mem)
          · -- Sub-subcase B1b: ℓ = ca•a + cb•b = 0!
            push Not at hℓ_nz
            by_cases hcab : ca = 0 ∧ cb = 0
            · -- Then {Mold r : r ≠ r₀} are linearly dependent ⇒ Q ∈ PolyLe N (D - 2)!
              have hex_r1 : ∃ r₁ ∈ Finset.univ.erase r₀, cM r₁ = 1 := by
                by_contra hnone; push Not at hnone
                apply hc_ne; funext t
                refine Fin.lastCases ?_ ?_ t
                · exact hcab.2
                · intro r
                  let r' : Fin (g + 1) := finCongr hg_eq.symm r
                  have hrt : r.castSucc = (finCongr hg_eq r').castSucc := by ext; simp [r']
                  by_cases hr0 : r' = r₀
                  · rw [hrt, hr0]; exact hcab.1
                  · have hne1 := hnone r' (Finset.mem_erase.mpr ⟨hr0, Finset.mem_univ _⟩)
                    rcases z2_eq_zero_or_one (cM r') with h0 | h1
                    · rwa [hrt]
                    · exact absurd h1 hne1
              obtain ⟨r₁, hr₁_mem, hr₁_val⟩ := hex_r1
              let s' := (Finset.univ.erase r₀).erase r₁
              have hMold_r1 : Mold r₁ = ∑ r ∈ s', cM r • Mold r := by
                have h0 : ∑ r ∈ Finset.univ.erase r₀, cM r • Mold r = 0 := hℓ_eq_sum.symm.trans hℓ_nz
                rw [← Finset.add_sum_erase _ _ hr₁_mem, hr₁_val, one_smul] at h0
                funext i
                have hi := congrFun h0 i
                simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
                calc Mold r₁ i = (Mold r₁ i + ∑ r ∈ s', cM r * Mold r i) + ∑ r ∈ s', cM r * Mold r i := by
                      rw [add_assoc, z2_add_self, add_zero]
                  _ = ∑ r ∈ s', cM r * Mold r i := by rw [hi, zero_add]
              have hQ_lt : Q ∈ PolyLe N (D - 2) := by
                have hQ_eq : Q = evalLin (Mold r₁) * linProdOn Mold s' := by
                  funext x; simp only [Q, linProdOn, Pi.mul_apply]
                  rw [← Finset.mul_prod_erase _ _ hr₁_mem]
                rw [hQ_eq, hMold_r1, evalLin_mul_linProdOn_of_comb Mold s' cM]
                have hs'_card : s'.card = D - 2 := by
                  rw [Finset.card_erase_of_mem hr₁_mem, Finset.card_erase_of_mem (Finset.mem_univ r₀),
                    Finset.card_univ, Fintype.card_fin]; omega
                rw [← hs'_card]
                exact Submodule.smul_mem _ _ (linProdOn_mem_polyLe Mold s')
              by_cases ha0 : a = 0
              · -- q ∈ PolyLe N 1, Q ∈ PolyLe N (D - 2), E ∈ PolyLe (N + 1) (D - 1) ⇒ H ∈ PolyLe N (D - 1)!
                apply hbranch1_of_deg_lt
                have hq1 : (fun x => boolToZ2 (q x)) ∈ PolyLe N 1 := by
                  rw [gateQuad_decomp res.1]
                  have ha_zero : evalLin a = 0 := by funext x; simp [evalLin, ha0]
                  have hsimp : (fun _ => cL * cR) + cR • evalLin a + cL • evalLin b + evalLin a * evalLin b =
                      (fun _ => cL * cR) + cL • evalLin b := by
                    funext x; simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
                    have hx := congrFun ha_zero x; simp [a] at hx; rw [hx]; ring
                  change (fun _ => cL * cR) + cR • evalLin a + cL • evalLin b + evalLin a * evalLin b ∈ PolyLe N 1
                  rw [hsimp]
                  exact Submodule.add_mem _ (const_mem_polyLe _) (Submodule.smul_mem _ _ (evalLin_mem_polyLe b))
                rw [hH_decomp]
                exact Submodule.add_mem _ (subst_polyLe_of_deg1 hE_mem q hq1)
                  (polyLe_mono (by omega : 1 + (D - 2) ≤ D - 1)
                    (polyLe_mul (Submodule.add_mem _ (evalLin_mem_polyLe _) hq1) hQ_lt))
              · -- a ≠ 0 ⇒ evalLin a * H ∈ PolyLe N D!
                refine ⟨a, ha0, ?_⟩
                have ha_comb : a = (1 : ZMod 2) • a + (0 : ZMod 2) • b := by simp
                have hmul_H : evalLin a * H =
                    evalLin a * (fun x => E (Fin.snoc (α := fun _ => Bool) x (q x))) +
                    (evalLin a * evalLin (Mold r₀)) * Q +
                    (evalLin a * (fun x => boolToZ2 (q x))) * Q := by
                  rw [hH_decomp]; funext x; simp only [Pi.mul_apply, Pi.add_apply]; ring
                rw [hmul_H]
                refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
                · simpa [← ha_comb] using hmul_E E hE_mem 1 0
                · exact polyLe_mono (by omega : (1 + 1) + (D - 2) ≤ D)
                    (polyLe_mul (polyLe_mul (evalLin_mem_polyLe a) (evalLin_mem_polyLe (Mold r₀))) hQ_lt)
                · have hqa : evalLin a * (fun x => boolToZ2 (q x)) ∈ PolyLe N 2 := by
                    simpa [← ha_comb] using evalLin_mul_gateQuad_mem_polyLe res.1 1 0
                  exact polyLe_mono (by omega : 2 + (D - 2) ≤ D) (polyLe_mul hqa hQ_lt)
            · -- ca•a + cb•b = 0 with (ca, cb) ≠ (0, 0) ⇒ a = 0 ∨ b = 0 ∨ a = b ⇒ q is affine!
              have hq_aff : ∃ (c0 : ZMod 2) (u0 : Fin N → ZMod 2),
                  (fun x => boolToZ2 (q x)) = (fun _ => c0) + evalLin u0 := by
                rcases z2_eq_zero_or_one ca with hca | hca <;> rcases z2_eq_zero_or_one cb with hcb | hcb
                · exact absurd ⟨hca, hcb⟩ hcab
                · have hb0 : b = 0 := by simpa [hca, hcb, ℓ] using hℓ_nz
                  refine ⟨cL * cR, cR • a, ?_⟩
                  rw [gateQuad_decomp res.1]; funext x
                  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, evalLin_smul_eq]
                  have hbx : evalLin b x = 0 := by simp [evalLin, hb0]
                  change cL * cR + cR * evalLin a x + cL * evalLin b x + evalLin a x * evalLin b x = _
                  rw [hbx]; ring
                · have ha0 : a = 0 := by simpa [hca, hcb, ℓ] using hℓ_nz
                  refine ⟨cL * cR, cL • b, ?_⟩
                  rw [gateQuad_decomp res.1]; funext x
                  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, evalLin_smul_eq]
                  have hax : evalLin a x = 0 := by simp [evalLin, ha0]
                  change cL * cR + cR * evalLin a x + cL * evalLin b x + evalLin a x * evalLin b x = _
                  rw [hax]; ring
                · have hab : a = b := by
                    funext i
                    have hi := congrFun hℓ_nz i
                    simp only [ℓ, hca, hcb, one_smul, Pi.add_apply, Pi.zero_apply] at hi
                    calc a i = (a i + b i) + b i := by rw [add_assoc, z2_add_self, add_zero]
                      _ = b i := by rw [hi, zero_add]
                  refine ⟨cL * cR, (cR + cL + 1) • a, ?_⟩
                  rw [gateQuad_decomp res.1]; funext x
                  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, evalLin_smul_eq]
                  change cL * cR + cR * evalLin a x + cL * evalLin b x + evalLin a x * evalLin b x = _
                  rw [← hab, z2_mul_self]; ring
              obtain ⟨c0, u0, hq_eq⟩ := hq_aff
              have hq1 : (fun x => boolToZ2 (q x)) ∈ PolyLe N 1 := by
                rw [hq_eq]; exact Submodule.add_mem _ (const_mem_polyLe _) (evalLin_mem_polyLe u0)
              let m0 : Fin N → ZMod 2 := Mold r₀ + u0
              have hblade : H + evalLin m0 * Q ∈ PolyLe N (D - 1) := by
                have heq : H + evalLin m0 * Q =
                    (fun x => E (Fin.snoc (α := fun _ => Bool) x (q x))) + c0 • Q := by
                  rw [hH_decomp, hq_eq]; funext x
                  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, evalLin_add_eq, m0]
                  ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]
                rw [heq]
                exact Submodule.add_mem _ (subst_polyLe_of_deg1 hE_mem q hq1) (Submodule.smul_mem _ c0 hQ_mem)
              by_cases hm0 : m0 = 0
              · apply hbranch1_of_deg_lt
                have hzero : evalLin m0 * Q = 0 := by funext x; simp [evalLin, hm0]
                rwa [hzero, add_zero] at hblade
              · refine ⟨m0, hm0, ?_⟩
                have hself : evalLin m0 * H = evalLin m0 * (H + evalLin m0 * Q) + evalLin m0 * Q := by
                  funext x; simp only [Pi.mul_apply, Pi.add_apply]
                  have hsq : evalLin m0 x * (evalLin m0 x * Q x) = evalLin m0 x * Q x := by
                    rw [← mul_assoc, z2_mul_self]
                  rw [mul_add, hsq, add_assoc, z2_add_self, add_zero]
                rw [hself]
                exact Submodule.add_mem _
                  (polyLe_mono (by omega : 1 + (D - 1) ≤ D) (polyLe_mul (evalLin_mem_polyLe m0) hblade))
                  (polyLe_mono (by omega : 1 + (D - 1) ≤ D) (polyLe_mul (evalLin_mem_polyLe m0) hQ_mem))
        · -- Subcase B2: ∀ r, M r (Fin.last N) = 0 ⇒ Branch 2 (Low Essential Dimension, codim ≤ D + 2)!
          right
          push Not at hlast
          have hM_last0 : ∀ r : Fin (g + 1), M r (Fin.last N) = 0 := fun r => by
            rcases z2_eq_zero_or_one (M r (Fin.last N)) with h0 | h1
            · exact h0
            · exact absurd h1 (hlast r)
          -- Build the linear map Φ : (Fin N → ZMod 2) → (Fin (D + 2) → ZMod 2) with rows M|_{old}, a, b!
          let Φ : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin (D + 2) → ZMod 2) :=
            { toFun := fun v k =>
                if hk : k.1 < g + 1 then ∑ i : Fin N, M ⟨k.1, hk⟩ i.castSucc * v i
                else if k.1 = g + 1 then ∑ i : Fin N, a i * v i
                else ∑ i : Fin N, b i * v i
              map_add' := fun v₁ v₂ => by
                funext k; simp only [Pi.add_apply]
                split_ifs <;> (rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
              map_smul' := fun r v => by
                funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
                split_ifs <;> (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring) }
          refine ⟨LinearMap.ker Φ, ?_, ?_⟩
          · have hrn := LinearMap.finrank_range_add_finrank_ker Φ
            have hdom : Module.finrank (ZMod 2) (Fin N → ZMod 2) = N := by rw [Module.finrank_pi]; simp
            have hcod : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ D + 2 := by
              have h := Submodule.finrank_le (LinearMap.range Φ)
              rw [Module.finrank_pi] at h; simpa using h
            omega
          · intro u hu_mem
            have hu_ker : Φ (fun i => boolToZ2 (u i)) = 0 := LinearMap.mem_ker.mp hu_mem
            have hu_a : evalLin a u = 0 := by
              have h1 := congrFun hu_ker ⟨g + 1, by omega⟩
              simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, lt_self_iff_false, ↓reduceDIte, ↓reduceIte] at h1
              exact h1
            have hu_b : evalLin b u = 0 := by
              have h1 := congrFun hu_ker ⟨g + 2, by omega⟩
              have hnot1 : ¬ (g + 2 < g + 1) := by omega
              have hnot2 : g + 2 ≠ g + 1 := by omega
              simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hnot1, hnot2, ↓reduceDIte, ↓reduceIte] at h1
              exact h1
            have hq_inv : ∀ x : Fin N → Bool, q (fun i => xor (x i) (u i)) = q x := fun x => by
              apply boolToZ2_injective
              have hq1 := congrFun (gateQuad_decomp res.1) (fun i => xor (x i) (u i))
              have hq2 := congrFun (gateQuad_decomp res.1) x
              dsimp only [a, b] at hu_a hu_b
              simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
                evalLin_xor, hu_a, hu_b, add_zero] at hq1 hq2
              exact hq1.trans hq2.symm
            let u' : Fin (N + 1) → Bool := Fin.snoc (α := fun _ => Bool) u false
            have hu'_ann : Annihilates M u' := fun r => by
              rw [evalLin, Fin.sum_univ_castSucc, hM_last0 r, zero_mul, add_zero]
              have h1 := congrFun hu_ker ⟨r.1, by omega⟩
              simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, r.isLt, ↓reduceDIte, Fin.eta] at h1
              simpa [u', Fin.snoc_castSucc] using h1
            have hlast_ann : Annihilates M (lastDir N) := fun r => by
              rw [evalLin, Fin.sum_univ_castSucc, hM_last0 r, zero_mul, add_zero]
              exact Finset.sum_eq_zero fun i _ => by simp [lastDir]
            -- Since q(x ⊕ u) = q(x), boolDiff u H x = boolDiff u' G (x, 0) + q(x) * boolDiff u' (boolDiff (lastDir N) G) (x, 0)!
            have hdiff_H : boolDiff u H =
                (fun x => boolDiff u' G (Fin.snoc (α := fun _ => Bool) x false)) +
                (fun x => boolToZ2 (q x)) *
                  (fun x => boolDiff u' (boolDiff (lastDir N) G) (Fin.snoc (α := fun _ => Bool) x false)) := by
              funext x
              simp only [boolDiff, Pi.add_apply, Pi.mul_apply, hH_eq_G, hq_inv x]
              have hx1 : (fun i => xor (Fin.snoc (α := fun _ => Bool) x false i) (u' i)) =
                  Fin.snoc (α := fun _ => Bool) (fun i => xor (x i) (u i)) false := by
                funext i; refine Fin.lastCases ?_ ?_ i
                · simp [u']
                · intro j; simp [u', Fin.snoc_castSucc]
              have hx12 : (fun i => xor (xor (Fin.snoc (α := fun _ => Bool) x false i) (u' i)) (lastDir N i)) =
                  Fin.snoc (α := fun _ => Bool) (fun i => xor (x i) (u i)) true := by
                funext i; refine Fin.lastCases ?_ ?_ i
                · simp [u', lastDir]
                · intro j; simp [u', lastDir, Fin.snoc_castSucc]
              have hx3 : (fun i => xor (Fin.snoc (α := fun _ => Bool) x false i) (lastDir N i)) =
                  Fin.snoc (α := fun _ => Bool) x true := by
                funext i; refine Fin.lastCases ?_ ?_ i
                · simp [lastDir]
                · intro j; simp [lastDir, Fin.snoc_castSucc]
              rw [hx12, hx1, hx3]
              cases q x
              · simp
              · simp only [boolToZ2_true, one_mul]
                ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]
            rw [hdiff_H]
            -- Term 1: boolDiff u' G ∈ PolyLt (N + 1) g = PolyLe (N + 1) (D - 2)!
            have ht1_G : boolDiff u' G ∈ PolyLe (N + 1) (D - 2) := by
              have h1 := hM_d1 u' hu'_ann
              have hcb : contractBiv2 M (β_G u') ∈ PolyLt (N + 1) g :=
                contractBiv2_mem_polyLt M (β_G u')
              have hlt_g : boolDiff u' G ∈ PolyLt (N + 1) g := by
                have hsum : boolDiff u' G = (boolDiff u' G + contractBiv2 M (β_G u')) + contractBiv2 M (β_G u') := by
                  funext y; simp only [Pi.add_apply, add_assoc, z2_add_self, add_zero]
                rw [hsum]
                exact Submodule.add_mem _ (polyLt_mono (by omega) h1) hcb
              have heq_g : g = (D - 2) + 1 := by omega
              rw [heq_g, PolyLt] at hlt_g
              exact hlt_g
            -- Term 2: boolDiff u' (boolDiff (lastDir N) G) ∈ PolyLt (N + 1) (g - 2)!
            have ht2_G : boolDiff u' (boolDiff (lastDir N) G) ∈ PolyLt (N + 1) (g - 2) := by
              have h2 := hM_d2 u' (lastDir N) hu'_ann hlast_ann
              have hcb4 : contractBiv4 M (β_G u') (β_G (lastDir N)) ∈ PolyLt (N + 1) (g - 2) := by
                simpa using contractBiv4_mem_polyLt M (β_G u') (β_G (lastDir N))
              have hsum : boolDiff u' (boolDiff (lastDir N) G) =
                  (boolDiff u' (boolDiff (lastDir N) G) + contractBiv4 M (β_G u') (β_G (lastDir N))) +
                  contractBiv4 M (β_G u') (β_G (lastDir N)) := by
                funext y; simp only [Pi.add_apply, add_assoc, z2_add_self, add_zero]
              rw [hsum]
              exact Submodule.add_mem _ (polyLt_mono (by omega) h2) hcb4
            refine Submodule.add_mem _ (eval_snoc_false_mem_polyLe ht1_G) ?_
            by_cases hD4 : 4 ≤ D
            · have heq_g2 : g - 2 = (D - 4) + 1 := by omega
              rw [heq_g2, PolyLt] at ht2_G
              have hprod := polyLe_mul (gateQuad_mem_polyLe res.1) (eval_snoc_false_mem_polyLe ht2_G)
              exact polyLe_mono (by omega : 2 + (D - 4) ≤ D - 2) hprod
            · have h0 : g - 2 = 0 := by omega
              rw [h0, mem_polyLt_zero_iff] at ht2_G
              rw [ht2_G]
              have hz : (fun x => boolToZ2 (q x)) *
                  (fun x : Fin N → Bool => (0 : F2Fun (N + 1)) (Fin.snoc (α := fun _ => Bool) x false)) = 0 := by
                funext x; simp
              rw [hz]; exact Submodule.zero_mem _

/-- **FLAGSHIP 4B (Full-`B₂` Interface for the Universal `s = 1` Spare-Gate Exterior Dichotomy):** -/
theorem b2Circuit_s1_exterior_dichotomy {N D : ℕ} (hN : 1 ≤ N) (hD : 2 ≤ D)
    (B : B2Circuit N 1) (hsize : B.nonlinearGateCount ≤ D)
    (hdeg : (fun x => boolToZ2 (B.eval x 0)) ∈ PolyLe N D) :
    let H : F2Fun N := fun x => boolToZ2 (B.eval x 0)
    (∃ ℓ : Fin N → ZMod 2, ℓ ≠ 0 ∧ evalLin ℓ * H ∈ PolyLe N D) ∨
    (∃ W : Submodule (ZMod 2) (Fin N → ZMod 2),
      N ≤ Module.finrank (ZMod 2) W + (D + 2) ∧
      ∀ u : Fin N → Bool, (fun i => boolToZ2 (u i)) ∈ W → boolDiff u H ∈ PolyLe N (D - 2)) := by
  let C := b2Circuit_to_mcCircuit B
  have hev : (fun x => boolToZ2 (C.eval x 0)) = (fun x => boolToZ2 (B.eval x 0)) := by
    funext x; rw [b2Circuit_to_mcCircuit_eval]
  have hsz : C.mcSize ≤ D := by rwa [b2Circuit_to_mcCircuit_mcSize]
  have hdeg' : (fun x => boolToZ2 (C.eval x 0)) ∈ PolyLe N D := by rwa [hev]
  simpa [hev] using mcCircuit_s1_exterior_dichotomy hN hD C hsz hdeg'

end S1Dichotomy

/-! ## Section 3.3: Flagship 5 — Universal Multi-Output `MC, B₂ NL ≥ D + m` Theorem -/

section MultiOutputS1

/-- **FLAGSHIP 5A (Universal Multi-Output `MC ≥ D + m` Beyond-Track-38 Theorem, `MCCircuit`):**
    If every output of `func : (Fin N → Bool) → Fin m → Bool` has degree `≤ D` (`N ≥ 1, D ≥ 2, m ≥ 1`)
    and EVERY nonzero linear combination `H_c(x) = ∑ j, c j * func x j` avoids both branches of the
    `s = 1` exterior dichotomy, then EVERY unrestricted `MCCircuit N m` computing `func` requires
    **`D + m ≤ C.mcSize`** (`+2` past Boyar–Find `D + m - 2`, `+1` past Track 38 `D + m - 1`)! -/
theorem mc_ge_add_of_s1_obstruction {N m D : ℕ} (hN : 1 ≤ N) (hD : 2 ≤ D) (hm : 1 ≤ m)
    (func : (Fin N → Bool) → Fin m → Bool)
    (hdeg : ∀ j : Fin m, (fun x => boolToZ2 (func x j)) ∈ PolyLe N D)
    (hNoDiv : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      ∀ ℓ : Fin N → ZMod 2, ℓ ≠ 0 →
        evalLin ℓ * (fun x => ∑ j : Fin m, c j * boolToZ2 (func x j)) ∉ PolyLe N D)
    (hHighEss : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      ∀ W : Submodule (ZMod 2) (Fin N → ZMod 2),
        N ≤ Module.finrank (ZMod 2) W + (D + 2) →
        ∃ u : Fin N → Bool, (fun i => boolToZ2 (u i)) ∈ W ∧
          boolDiff u (fun x => ∑ j : Fin m, c j * boolToZ2 (func x j)) ∉ PolyLe N (D - 2))
    (C : MCCircuit N m) (hC : C.computes func) :
    D + m ≤ C.mcSize := by
  by_contra hlt; push Not at hlt
  -- Extract a nonzero output combination c and a single-output circuit C' of size ≤ D!
  have hex : ∃ (c : Fin m → ZMod 2) (C' : MCCircuit N 1),
      c ≠ 0 ∧ C'.mcSize ≤ D ∧
      (fun x => boolToZ2 (C'.eval x 0)) = (fun x => ∑ j : Fin m, c j * boolToZ2 (func x j)) := by
    by_cases hleD : C.mcSize ≤ D
    · let j0 : Fin m := ⟨0, hm⟩
      let c : Fin m → ZMod 2 := Pi.single j0 (1 : ZMod 2)
      let C' : MCCircuit N 1 := ⟨C.mcSize, C.prog, fun _ => C.outputs j0⟩
      refine ⟨c, C', fun h0 => (one_ne_zero (α := ZMod 2)) (by simpa [c] using congrFun h0 j0), hleD, ?_⟩
      funext x
      rw [Finset.sum_eq_single j0]
      · simp only [c, Pi.single_eq_same, one_mul, C', MCCircuit.eval]
        exact congrArg boolToZ2 (congrFun (hC x) j0)
      · intro j _ hj; simp [c, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ j0) h
    · push Not at hleD
      let rem := C.mcSize - D
      have hrem_lt : rem < m := by omega
      let Φ : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin rem → ZMod 2) :=
        { toFun := fun c u => ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask ⟨N + (D + u.1), by omega⟩)
          map_add' := fun c₁ c₂ => by
            funext u; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          map_smul' := fun r c => by
            funext u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring }
      have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker Φ) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker Φ
        have hdom : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by rw [Module.finrank_pi]; simp
        have hcod : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ rem := by
          have h := Submodule.finrank_le (LinearMap.range Φ); rw [Module.finrank_pi] at h; simpa using h
        omega
      have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hker_pos; omega
      obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hc_orth : ∀ u : Fin rem,
          ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask ⟨N + (D + u.1), by omega⟩) = 0 :=
        fun u => congrFun (LinearMap.mem_ker.mp hc_ker) u
      have hD_le : D ≤ C.mcSize := by omega
      let outAff : MCAffine (N + D) :=
        { const := z2ToBool (∑ j : Fin m, c j * boolToZ2 (C.outputs j).const)
          mask := fun i => z2ToBool (∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask ⟨i.1, by omega⟩)) }
      let C' : MCCircuit N 1 := ⟨D, mcProgramPrefix C.prog D hD_le, fun _ => outAff⟩
      refine ⟨c, C', hc_ne, le_refl D, ?_⟩
      funext x
      have hCeval : ∀ j : Fin m, boolToZ2 (func x j) = boolToZ2 (C.eval x j) := fun j => by
        rw [← hC x]
      simp_rw [hCeval]
      change boolToZ2 (outAff.eval ((mcProgramPrefix C.prog D hD_le).evalWires x)) =
        ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).eval (C.prog.evalWires x))
      rw [mcAffine_eval_z2]
      simp_rw [mcAffine_eval_z2, mul_add, Finset.sum_add_distrib]
      simp only [outAff, boolToZ2_z2ToBool]
      congr 1
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (N + C.mcSize) => i.1 < N + D)]
      have hhi0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (N + C.mcSize) => ¬ i.1 < N + D),
          ∑ j : Fin m, c j * boolToZ2 ((C.outputs j).mask i) * boolToZ2 (C.prog.evalWires x i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hge : N + D ≤ i.1 := by simp at hi; omega
        rw [← Finset.sum_mul]
        have hfin : i = ⟨N + (D + (i.1 - (N + D))), by omega⟩ := by ext; simp; omega
        have hu_lt : i.1 - (N + D) < rem := by omega
        rw [hfin, hc_orth ⟨i.1 - (N + D), hu_lt⟩, zero_mul]
      rw [hhi0, add_zero]
      refine Finset.sum_bij (fun i _ => (⟨i.1, by omega⟩ : Fin (N + C.mcSize))) (fun i _ => by simp [i.isLt])
        (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => ?_)
      rw [Finset.sum_mul, mcProgramPrefix_evalWires C.prog D hD_le x i]
  obtain ⟨c, C', hc_ne, hC'_sz, hC'_eq⟩ := hex
  have hH_deg : (fun x => boolToZ2 (C'.eval x 0)) ∈ PolyLe N D := by
    rw [hC'_eq]
    have hsum : (fun x => ∑ j : Fin m, c j * boolToZ2 (func x j)) =
        ∑ j : Fin m, c j • (fun x => boolToZ2 (func x j)) := by
      funext x; simp [Finset.sum_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hdeg j)
  rcases mcCircuit_s1_exterior_dichotomy hN hD C' hC'_sz hH_deg with ⟨ℓ, hℓ_ne, hℓ_mem⟩ | ⟨W, hW_dim, hW_diff⟩
  · rw [hC'_eq] at hℓ_mem
    exact hNoDiv c hc_ne ℓ hℓ_ne hℓ_mem
  · obtain ⟨u, hu_W, hu_not⟩ := hHighEss c hc_ne W hW_dim
    rw [hC'_eq] at hW_diff
    exact hu_not (hW_diff u hu_W)

/-- **FLAGSHIP 5B (Full-`B₂` Transfer for Universal Multi-Output `B₂ NL ≥ D + m`):** -/
theorem b2_nl_ge_add_of_s1_obstruction {N m D : ℕ} (hN : 1 ≤ N) (hD : 2 ≤ D) (hm : 1 ≤ m)
    (func : (Fin N → Bool) → Fin m → Bool)
    (hdeg : ∀ j : Fin m, (fun x => boolToZ2 (func x j)) ∈ PolyLe N D)
    (hNoDiv : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      ∀ ℓ : Fin N → ZMod 2, ℓ ≠ 0 →
        evalLin ℓ * (fun x => ∑ j : Fin m, c j * boolToZ2 (func x j)) ∉ PolyLe N D)
    (hHighEss : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      ∀ W : Submodule (ZMod 2) (Fin N → ZMod 2),
        N ≤ Module.finrank (ZMod 2) W + (D + 2) →
        ∃ u : Fin N → Bool, (fun i => boolToZ2 (u i)) ∈ W ∧
          boolDiff u (fun x => ∑ j : Fin m, c j * boolToZ2 (func x j)) ∉ PolyLe N (D - 2))
    (B : B2Circuit N m) (hB : B.computes func) :
    D + m ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  refine mc_ge_add_of_s1_obstruction hN hD hm func hdeg hNoDiv hHighEss (b2Circuit_to_mcCircuit B) fun x => ?_
  rw [b2Circuit_to_mcCircuit_eval, hB x]

end MultiOutputS1

/-! ## Section 3.4: Exact Hodge-Dual Contraction & Wedge Formulas for `★τ` (`D = N - 3`) -/

section HodgeDualFormulas

/-- Exact Möbius-inversion identity: `faceSum (zeroFace A) (monom U) = if U = A then 1 else 0`. -/
lemma faceSum_zeroFace_monom_eq_ite {N : ℕ} (A U : Finset (Fin N)) :
    faceSum (zeroFace A) (monom U) = if U = A then 1 else 0 := by
  by_cases hUA : U = A
  · subst hUA; simp only [↓reduceIte]; exact faceSum_zeroFace_monom_self U
  · simp only [hUA, ↓reduceIte]
    by_cases hsub : A ⊆ U
    · obtain ⟨j, hjU, hjA⟩ : ∃ j, j ∈ U ∧ j ∉ A := by
        by_contra hall; push Not at hall
        exact hUA (Finset.Subset.antisymm hall hsub)
      unfold faceSum
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxj : x j = false := (mem_facePoints_iff.mp hx) j hjA
      exact Finset.prod_eq_zero hjU (by simp [hxj])
    · exact faceSum_monom_eq_zero_of_not_subset (zeroFace A) U hsub

/-- Exact degree-`(D + 1)` face sum of `evalLin ℓ * monom S` on a `(D + 1)`-face `P` (`|P| = |S| + 1`). -/
lemma faceSum_zeroFace_evalLin_mul_monom {N : ℕ} (ℓ : Fin N → ZMod 2)
    (P S : Finset (Fin N)) (hcard : P.card = S.card + 1) :
    faceSum (zeroFace P) (evalLin ℓ * monom S) =
      ∑ i : Fin N, if i ∉ S ∧ insert i S = P then ℓ i else 0 := by
  have hexp : evalLin ℓ * monom S = ∑ i : Fin N, ℓ i • monom (insert i S) := by
    funext x
    simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evalLin, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc]; congr 1
    by_cases hi : i ∈ S
    · rw [Finset.insert_eq_of_mem hi]
      unfold monom
      rw [← Finset.mul_prod_erase S _ hi, ← mul_assoc, z2_mul_self]
    · unfold monom; rw [Finset.prod_insert hi]
  rw [hexp, faceSum_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [faceSum_smul, faceSum_zeroFace_monom_eq_ite]
  by_cases hi : i ∉ S
  · by_cases heq : insert i S = P
    · simp [hi, heq]
    · simp [hi, heq]
  · push Not at hi
    have hne : S ≠ P := fun h => by rw [h] at hcard; omega
    simp [hi, hne]

/-- Exact Hodge-dual interior contraction formula for a complementary `3`-subset `T`:
    for `p ≠ q`, `faceSum (zeroFace (univ \ {p, q})) (evalLin ℓ * monom (univ \ T))`
    extracts `ℓ k` precisely when `T = {p, q, k}` with `k ∉ {p, q}`. -/
lemma faceSum_zeroFace_evalLin_mul_compl3 {N : ℕ} (ℓ : Fin N → ZMod 2)
    (p q : Fin N) (hpq : p ≠ q) (T : Finset (Fin N)) (hT : T.card = 3) :
    faceSum (zeroFace (Finset.univ \ {p, q})) (evalLin ℓ * monom (Finset.univ \ T)) =
      ∑ i : Fin N, if i ≠ p ∧ i ≠ q ∧ T = {p, q, i} then ℓ i else 0 := by
  have hcard : (Finset.univ \ ({p, q} : Finset (Fin N))).card = (Finset.univ \ T).card + 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, Finset.card_pair hpq, hT]
    have hle : 3 ≤ N := by
      have := Finset.card_le_univ T; rw [Fintype.card_fin] at this; omega
    omega
  rw [faceSum_zeroFace_evalLin_mul_monom ℓ _ _ hcard]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : (i ∉ Finset.univ \ T ∧ insert i (Finset.univ \ T) = Finset.univ \ ({p, q} : Finset (Fin N))) ↔
      (i ≠ p ∧ i ≠ q ∧ T = {p, q, i}) := by
    constructor
    · rintro ⟨hi_not, hins⟩
      have hiT : i ∈ T := by simpa using hi_not
      have hne_pq : i ≠ p ∧ i ≠ q := by
        have hmem : i ∈ Finset.univ \ ({p, q} : Finset (Fin N)) := by
          rw [← hins]; exact Finset.mem_insert_self i _
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hmem
        exact hmem
      refine ⟨hne_pq.1, hne_pq.2, ?_⟩
      ext k
      have hk := Finset.ext_iff.mp hins k
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at hk ⊢
      by_cases hki : k = i
      · subst hki; simp [hiT]
      · simp only [hki, false_or, or_false] at hk ⊢; tauto
    · rintro ⟨hip, hiq, rfl⟩
      refine ⟨by simp, ?_⟩
      ext k
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hki : k = i
      · subst hki; simp [hip, hiq]
      · simp [hki]
  simp only [hiff]

/-- Exact degree-`(D - 1)` face sum of `boolDiff u (monom S)` on a `(D - 1)`-face `A` (`|S| = |A| + 1`). -/
lemma faceSum_zeroFace_boolDiff_monom {N : ℕ} (u : Fin N → Bool)
    (A S : Finset (Fin N)) (hcard : S.card = A.card + 1) :
    faceSum (zeroFace A) (boolDiff u (monom S)) =
      ∑ i : Fin N, if i ∈ S ∧ S.erase i = A then boolToZ2 (u i) else 0 := by
  have hexp : boolDiff u (monom S) =
      (∑ U ∈ S.powerset, (∏ j ∈ S \ U, boolToZ2 (u j)) • monom U) + monom S := by
    funext x
    simp only [boolDiff, monom, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    have hxor : ∀ j : Fin N, boolToZ2 (xor (x j) (u j)) = boolToZ2 (x j) + boolToZ2 (u j) := fun j =>
      boolToZ2_xor (x j) (u j)
    simp_rw [hxor, Finset.prod_add]
    refine Finset.sum_congr rfl fun U _ => mul_comm _ _
  rw [hexp, faceSum_add, faceSum_sum, faceSum_zeroFace_monom_eq_ite]
  have hSA_ne : S ≠ A := fun h => by rw [h] at hcard; omega
  simp only [hSA_ne, ↓reduceIte, add_zero]
  simp_rw [faceSum_smul, faceSum_zeroFace_monom_eq_ite, mul_ite, mul_one, mul_zero]
  by_cases hsub : A ⊆ S
  · rw [Finset.sum_eq_single A]
    · simp only [↓reduceIte]
      have hcard_diff : (S \ A).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard_diff
      have hi₀_mem : i₀ ∈ S := (Finset.mem_sdiff.mp (hi₀ ▸ Finset.mem_singleton_self i₀)).1
      have hi₀_erase : S.erase i₀ = A := by
        ext k
        have h1 : k ∈ S \ A ↔ k = i₀ := by rw [hi₀, Finset.mem_singleton]
        simp only [Finset.mem_sdiff] at h1
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨hkne, hkS⟩; by_contra hkA; exact hkne (h1.mp ⟨hkS, hkA⟩)
        · intro hkA; refine ⟨fun hki => ?_, hsub hkA⟩
          subst hki; exact (h1.mpr rfl).2 hkA
      rw [hi₀, Finset.prod_singleton]
      symm
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀_mem, hi₀_erase]
      · intro i _ hne
        have hnot : ¬ (i ∈ S ∧ S.erase i = A) := by
          rintro ⟨hiS, her⟩
          have hiA : i ∉ A := by rw [← her]; exact Finset.notMem_erase i S
          have hi_in : i ∈ S \ A := Finset.mem_sdiff.mpr ⟨hiS, hiA⟩
          rw [hi₀, Finset.mem_singleton] at hi_in
          exact hne hi_in
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · intro U _ hUA; simp [hUA]
    · intro h; exact absurd (Finset.mem_powerset.mpr hsub) h
  · have hleft : ∑ U ∈ S.powerset, (if U = A then ∏ j ∈ S \ U, boolToZ2 (u j) else 0) = 0 :=
      Finset.sum_eq_zero fun U hU => by
        have hne : U ≠ A := fun h => hsub (h ▸ Finset.mem_powerset.mp hU)
        simp [hne]
    rw [hleft]; symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : ¬ (i ∈ S ∧ S.erase i = A) := by
      rintro ⟨_, her⟩; exact hsub (her ▸ Finset.erase_subset i S)
    simp [hnot]

/-- Exact Hodge-dual wedge formula for a complementary `3`-subset `T` and a `4`-subset `Q`:
    `faceSum (zeroFace (univ \ Q)) (boolDiff u (monom (univ \ T)))` extracts `u i` precisely when
    `i ∈ Q` and `Q.erase i = T`. -/
lemma faceSum_zeroFace_boolDiff_compl3 {N : ℕ} (u : Fin N → Bool)
    (Q T : Finset (Fin N)) (hQ : Q.card = 4) (hT : T.card = 3) :
    faceSum (zeroFace (Finset.univ \ Q)) (boolDiff u (monom (Finset.univ \ T))) =
      ∑ i : Fin N, if i ∈ Q ∧ Q.erase i = T then boolToZ2 (u i) else 0 := by
  have hcard : (Finset.univ \ T).card = (Finset.univ \ Q).card + 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, hQ, hT]
    have hle : 4 ≤ N := by
      have := Finset.card_le_univ Q; rw [Fintype.card_fin] at this; omega
    omega
  rw [faceSum_zeroFace_boolDiff_monom u _ _ hcard]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hiff : (i ∈ Finset.univ \ T ∧ (Finset.univ \ T).erase i = Finset.univ \ Q) ↔
      (i ∈ Q ∧ Q.erase i = T) := by
    constructor
    · rintro ⟨hiS, her⟩
      have hiT : i ∉ T := (Finset.mem_sdiff.mp hiS).2
      have hiQ : i ∈ Q := by
        have hnot : i ∉ Finset.univ \ Q := by rw [← her]; exact Finset.notMem_erase i _
        simpa using hnot
      refine ⟨hiQ, ?_⟩
      ext k
      have hk := Finset.ext_iff.mp her k
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and] at hk ⊢
      by_cases hki : k = i
      · subst hki; simp [hiT]
      · tauto
    · rintro ⟨hiQ, rfl⟩
      refine ⟨by simp, ?_⟩
      ext k
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hki : k = i
      · subst hki; simp [hiQ]
      · simp [hki]
  simp only [hiff]

end HodgeDualFormulas

/-! ## Section 3.5: Flagship 6 — Explicit Single-Output `N = D + 3` Family (`MC, B₂ NL ≥ D + 1`, Exact `MC = 4` at `D = 3`) -/

section S1SingleTarget

/-- The `3`-subsets `T_0 = {0,1,2}`, `T_1 = {3,4,5}`, and `T_step(m) = {2, m + 5, m + 6}`
    on `Fin (D + 3)` (`D ≥ 3`). -/
def s1Triple0 (D : ℕ) (hD : 3 ≤ D) : Finset (Fin (D + 3)) :=
  {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}

def s1Triple1 (D : ℕ) (hD : 3 ≤ D) : Finset (Fin (D + 3)) :=
  {⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩}

def s1TripleStep (D : ℕ) (m : Fin (D - 3)) : Finset (Fin (D + 3)) :=
  {⟨2, by omega⟩, ⟨m.1 + 5, by omega⟩, ⟨m.1 + 6, by omega⟩}

lemma s1Triple0_card (D : ℕ) (hD : 3 ≤ D) : (s1Triple0 D hD).card = 3 := by
  unfold s1Triple0
  rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]

lemma s1Triple1_card (D : ℕ) (hD : 3 ≤ D) : (s1Triple1 D hD).card = 3 := by
  unfold s1Triple1
  rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]

lemma s1TripleStep_card (D : ℕ) (m : Fin (D - 3)) : (s1TripleStep D m).card = 3 := by
  unfold s1TripleStep
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton, Fin.ext_iff]; omega),
      Finset.card_singleton]

/-- **FLAGSHIP 6 Target (`s1SingleTarget D`, `∀ D ≥ 3`, `N = D + 3`):**
    Explicit degree-`D` single-output Boolean function on minimal `D + 3` variables:
    `H_D(x) = monom (univ \ {0,1,2}) + monom (univ \ {3,4,5}) + ∑_{m < D - 3} monom (univ \ {2, m+5, m+6})`.
    At `D = 3` (`N = 6`), this is literally `x_3 x_4 x_5 + x_0 x_1 x_2`! -/
def s1SingleTarget (D : ℕ) (hD : 3 ≤ D) (x : Fin (D + 3) → Bool) : Fin 1 → Bool :=
  fun _ =>
    z2ToBool
      (monom (Finset.univ \ s1Triple0 D hD) x +
       monom (Finset.univ \ s1Triple1 D hD) x +
       ∑ m : Fin (D - 3), monom (Finset.univ \ s1TripleStep D m) x)

def s1SinglePoly (D : ℕ) (hD : 3 ≤ D) : F2Fun (D + 3) :=
  monom (Finset.univ \ s1Triple0 D hD) +
  monom (Finset.univ \ s1Triple1 D hD) +
  ∑ m : Fin (D - 3), monom (Finset.univ \ s1TripleStep D m)

lemma s1SingleTarget_z2 (D : ℕ) (hD : 3 ≤ D) :
    (fun x => boolToZ2 (s1SingleTarget D hD x 0)) = s1SinglePoly D hD := by
  funext x
  simp only [s1SingleTarget, s1SinglePoly, boolToZ2_z2ToBool, Pi.add_apply, Finset.sum_apply]

lemma s1SinglePoly_mem_polyLe (D : ℕ) (hD : 3 ≤ D) :
    s1SinglePoly D hD ∈ PolyLe (D + 3) D := by
  unfold s1SinglePoly
  have hc : ∀ T : Finset (Fin (D + 3)), T.card = 3 → (Finset.univ \ T).card ≤ D := fun T hT => by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hT]; omega
  exact Submodule.add_mem _ (Submodule.add_mem _
    (monom_mem_polyLe _ (hc _ (s1Triple0_card D hD)))
    (monom_mem_polyLe _ (hc _ (s1Triple1_card D hD))))
    (Submodule.sum_mem _ fun m _ => monom_mem_polyLe _ (hc _ (s1TripleStep_card D m)))

/-- Helper: exact evaluation of `faceSum (zeroFace (univ \ {p, q})) (evalLin ℓ * s1SinglePoly D hD)`. -/
private lemma s1SinglePoly_pair_contraction (D : ℕ) (hD : 3 ≤ D) (ℓ : Fin (D + 3) → ZMod 2)
    (p q : Fin (D + 3)) (hpq : p ≠ q) :
    faceSum (zeroFace (Finset.univ \ {p, q})) (evalLin ℓ * s1SinglePoly D hD) =
      (∑ i : Fin (D + 3), if i ≠ p ∧ i ≠ q ∧ s1Triple0 D hD = {p, q, i} then ℓ i else 0) +
      (∑ i : Fin (D + 3), if i ≠ p ∧ i ≠ q ∧ s1Triple1 D hD = {p, q, i} then ℓ i else 0) +
      ∑ m : Fin (D - 3), ∑ i : Fin (D + 3),
        if i ≠ p ∧ i ≠ q ∧ s1TripleStep D m = {p, q, i} then ℓ i else 0 := by
  unfold s1SinglePoly
  rw [mul_add, mul_add, Finset.mul_sum, faceSum_add, faceSum_add, faceSum_sum]
  rw [faceSum_zeroFace_evalLin_mul_compl3 ℓ p q hpq _ (s1Triple0_card D hD),
      faceSum_zeroFace_evalLin_mul_compl3 ℓ p q hpq _ (s1Triple1_card D hD)]
  congr 1
  refine Finset.sum_congr rfl fun m _ =>
    faceSum_zeroFace_evalLin_mul_compl3 ℓ p q hpq _ (s1TripleStep_card D m)

/-- No nonzero linear form divides / annihilates `s1SinglePoly D hD` modulo `PolyLe (D + 3) D`. -/
theorem s1SinglePoly_no_divisor (D : ℕ) (hD : 3 ≤ D) (ℓ : Fin (D + 3) → ZMod 2) (hℓ : ℓ ≠ 0) :
    evalLin ℓ * s1SinglePoly D hD ∉ PolyLe (D + 3) D := by
  intro hmem
  have hpair0 : ∀ p q : Fin (D + 3), p ≠ q →
      faceSum (zeroFace (Finset.univ \ {p, q})) (evalLin ℓ * s1SinglePoly D hD) = 0 := fun p q hpq => by
    refine faceSum_eq_zero_of_mem_polyLe _ hmem ?_
    simp only [zeroFace, CoordFace.dim]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_pair hpq]; omega
  -- Helper: check T = {a, b, c} via Finset membership!
  have htriple_ne_step : ∀ (a b c : ℕ) (_ : a ≤ 5) (_ : b ≤ 5) (_ : c ≤ 5)
      (ha : a < D + 3) (hb : b < D + 3) (hc : c < D + 3) (m : Fin (D - 3)),
      s1TripleStep D m ≠ ({⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩} : Finset (Fin (D + 3))) := by
    intro a b c ha5 hb5 hc5 ha hb hc m heq
    have hm6 : (⟨m.1 + 6, by omega⟩ : Fin (D + 3)) ∈ ({⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩} : Finset (Fin (D + 3))) := by
      rw [← heq]; simp [s1TripleStep]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm6; omega
  have hkill_012 : ∀ (p q k : Fin (D + 3)),
      p.1 ≤ 2 → q.1 ≤ 2 → k.1 ≤ 2 → p ≠ q → k ≠ p → k ≠ q → ℓ k = 0 := by
    intro p q k hp hq hk hpq hkp hkq
    have h0 := hpair0 p q hpq
    rw [s1SinglePoly_pair_contraction D hD ℓ p q hpq] at h0
    have hT0_eq : s1Triple0 D hD = {p, q, k} := by
      ext x; simp only [s1Triple0, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      have hpq' : p.1 ≠ q.1 := fun h => hpq (Fin.ext h)
      have hkp' : k.1 ≠ p.1 := fun h => hkp (Fin.ext h)
      have hkq' : k.1 ≠ q.1 := fun h => hkq (Fin.ext h)
      omega
    have hsum0 : (∑ i : Fin (D + 3), if i ≠ p ∧ i ≠ q ∧ s1Triple0 D hD = {p, q, i} then ℓ i else 0) = ℓ k := by
      rw [Finset.sum_eq_single k]
      · simp [hkp, hkq, hT0_eq]
      · intro i _ hik
        have hnot : ¬ (i ≠ p ∧ i ≠ q ∧ s1Triple0 D hD = {p, q, i}) := by
          rintro ⟨hip, hiq, heq⟩
          have hi_in : i ∈ s1Triple0 D hD := by rw [heq]; simp
          rw [hT0_eq] at hi_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi_in
          rcases hi_in with rfl | rfl | rfl
          · exact hip rfl
          · exact hiq rfl
          · exact hik rfl
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hsum1 : (∑ i : Fin (D + 3), if i ≠ p ∧ i ≠ q ∧ s1Triple1 D hD = {p, q, i} then ℓ i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ (i ≠ p ∧ i ≠ q ∧ s1Triple1 D hD = {p, q, i}) := by
        rintro ⟨_, _, heq⟩
        have hp_in : p ∈ s1Triple1 D hD := by rw [heq]; simp
        simp only [s1Triple1, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hp_in; omega
      simp [hnot]
    have hsumS : (∑ m : Fin (D - 3), ∑ i : Fin (D + 3),
        if i ≠ p ∧ i ≠ q ∧ s1TripleStep D m = {p, q, i} then ℓ i else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ (i ≠ p ∧ i ≠ q ∧ s1TripleStep D m = {p, q, i}) := by
        rintro ⟨_, _, heq⟩
        have h1 : p ∈ s1TripleStep D m := by rw [heq]; simp
        have h2 : q ∈ s1TripleStep D m := by rw [heq]; simp
        simp only [s1TripleStep, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2
        exact hpq (Fin.ext (by omega))
      simp [hnot]
    rw [hsum0, hsum1, hsumS, add_zero, add_zero] at h0
    exact h0
  have hkill_345 : ∀ (p q k : Fin (D + 3)),
      3 ≤ p.1 ∧ p.1 ≤ 5 → 3 ≤ q.1 ∧ q.1 ≤ 5 → 3 ≤ k.1 ∧ k.1 ≤ 5 → p ≠ q → k ≠ p → k ≠ q → ℓ k = 0 := by
    intro p q k hp hq hk hpq hkp hkq
    have h0 := hpair0 p q hpq
    rw [s1SinglePoly_pair_contraction D hD ℓ p q hpq] at h0
    have hT1_eq : s1Triple1 D hD = {p, q, k} := by
      ext x; simp only [s1Triple1, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      have hpq' : p.1 ≠ q.1 := fun h => hpq (Fin.ext h)
      have hkp' : k.1 ≠ p.1 := fun h => hkp (Fin.ext h)
      have hkq' : k.1 ≠ q.1 := fun h => hkq (Fin.ext h)
      omega
    have hsum0 : (∑ i : Fin (D + 3), if i ≠ p ∧ i ≠ q ∧ s1Triple0 D hD = {p, q, i} then ℓ i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ (i ≠ p ∧ i ≠ q ∧ s1Triple0 D hD = {p, q, i}) := by
        rintro ⟨_, _, heq⟩
        have hp_in : p ∈ s1Triple0 D hD := by rw [heq]; simp
        simp only [s1Triple0, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hp_in; omega
      simp [hnot]
    have hsum1 : (∑ i : Fin (D + 3), if i ≠ p ∧ i ≠ q ∧ s1Triple1 D hD = {p, q, i} then ℓ i else 0) = ℓ k := by
      rw [Finset.sum_eq_single k]
      · simp [hkp, hkq, hT1_eq]
      · intro i _ hik
        have hnot : ¬ (i ≠ p ∧ i ≠ q ∧ s1Triple1 D hD = {p, q, i}) := by
          rintro ⟨hip, hiq, heq⟩
          have hi_in : i ∈ s1Triple1 D hD := by rw [heq]; simp
          rw [hT1_eq] at hi_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi_in
          rcases hi_in with rfl | rfl | rfl
          · exact hip rfl
          · exact hiq rfl
          · exact hik rfl
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hsumS : (∑ m : Fin (D - 3), ∑ i : Fin (D + 3),
        if i ≠ p ∧ i ≠ q ∧ s1TripleStep D m = {p, q, i} then ℓ i else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ (i ≠ p ∧ i ≠ q ∧ s1TripleStep D m = {p, q, i}) := by
        rintro ⟨_, _, heq⟩
        have h1 : p ∈ s1TripleStep D m := by rw [heq]; simp
        have h2 : q ∈ s1TripleStep D m := by rw [heq]; simp
        simp only [s1TripleStep, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2
        exact hpq (Fin.ext (by omega))
      simp [hnot]
    rw [hsum0, hsum1, hsumS, zero_add, add_zero] at h0
    exact h0
  have hne_mk : ∀ (a b : ℕ) (ha : a < D + 3) (hb : b < D + 3), a ≠ b →
      (⟨a, ha⟩ : Fin (D + 3)) ≠ ⟨b, hb⟩ := fun _ _ _ _ h he => h (congrArg Fin.val he)
  -- Strong induction on n < D + 3 proving ℓ ⟨n, hn⟩ = 0!
  have hall0 : ∀ (n : ℕ) (hn : n < D + 3), ℓ ⟨n, hn⟩ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases hn6 : n < 6
      · interval_cases n
        · exact hkill_012 ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, hn⟩ (by simp) (by simp) (by simp)
            (hne_mk 1 2 _ _ (by decide)) (hne_mk 0 1 _ _ (by decide)) (hne_mk 0 2 _ _ (by decide))
        · exact hkill_012 ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, hn⟩ (by simp) (by simp) (by simp)
            (hne_mk 0 2 _ _ (by decide)) (hne_mk 1 0 _ _ (by decide)) (hne_mk 1 2 _ _ (by decide))
        · exact hkill_012 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, hn⟩ (by simp) (by simp) (by simp)
            (hne_mk 0 1 _ _ (by decide)) (hne_mk 2 0 _ _ (by decide)) (hne_mk 2 1 _ _ (by decide))
        · exact hkill_345 ⟨4, by omega⟩ ⟨5, by omega⟩ ⟨3, hn⟩ (by simp) (by simp) (by simp)
            (hne_mk 4 5 _ _ (by decide)) (hne_mk 3 4 _ _ (by decide)) (hne_mk 3 5 _ _ (by decide))
        · exact hkill_345 ⟨3, by omega⟩ ⟨5, by omega⟩ ⟨4, hn⟩ (by simp) (by simp) (by simp)
            (hne_mk 3 5 _ _ (by decide)) (hne_mk 4 3 _ _ (by decide)) (hne_mk 4 5 _ _ (by decide))
        · exact hkill_345 ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨5, hn⟩ (by simp) (by simp) (by simp)
            (hne_mk 3 4 _ _ (by decide)) (hne_mk 5 3 _ _ (by decide)) (hne_mk 5 4 _ _ (by decide))
      · -- n ≥ 6: use pair {2, n - 1}!
        let p : Fin (D + 3) := ⟨2, by omega⟩
        let q : Fin (D + 3) := ⟨n - 1, by omega⟩
        have hpq : p ≠ q := fun h => by have := congrArg Fin.val h; simp [p, q] at this; omega
        have h0 := hpair0 p q hpq
        rw [s1SinglePoly_pair_contraction D hD ℓ p q hpq] at h0
        have hsum0 : (∑ i : Fin (D + 3), if i ≠ p ∧ i ≠ q ∧ s1Triple0 D hD = {p, q, i} then ℓ i else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hnot : ¬ (i ≠ p ∧ i ≠ q ∧ s1Triple0 D hD = {p, q, i}) := by
            rintro ⟨_, _, heq⟩
            have hq_in : q ∈ s1Triple0 D hD := by rw [heq]; simp
            simp only [s1Triple0, q, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hq_in; omega
          simp [hnot]
        have hsum1 : (∑ i : Fin (D + 3), if i ≠ p ∧ i ≠ q ∧ s1Triple1 D hD = {p, q, i} then ℓ i else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hnot : ¬ (i ≠ p ∧ i ≠ q ∧ s1Triple1 D hD = {p, q, i}) := by
            rintro ⟨_, _, heq⟩
            have hp_in : p ∈ s1Triple1 D hD := by rw [heq]; simp
            simp only [s1Triple1, p, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hp_in; omega
          simp [hnot]
        rw [hsum0, hsum1, zero_add, zero_add] at h0
        -- In the m-sum, only m = n - 6 (giving i = n) and, if n ≥ 7, m = n - 7 (giving i = n - 2) survive!
        let m0 : Fin (D - 3) := ⟨n - 6, by omega⟩
        have hm0_val : (∑ i : Fin (D + 3),
            if i ≠ p ∧ i ≠ q ∧ s1TripleStep D m0 = {p, q, i} then ℓ i else 0) = ℓ ⟨n, hn⟩ := by
          rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin (D + 3))]
          · have h1 : (⟨n, hn⟩ : Fin (D + 3)) ≠ p := fun h => by have := congrArg Fin.val h; simp [p] at this; omega
            have h2 : (⟨n, hn⟩ : Fin (D + 3)) ≠ q := fun h => by have := congrArg Fin.val h; simp [q] at this; omega
            have h3 : s1TripleStep D m0 = {p, q, ⟨n, hn⟩} := by
              ext x; simp only [s1TripleStep, m0, p, q, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
            simp [h1, h2, h3]
          · intro i _ hin
            have hnot : ¬ (i ≠ p ∧ i ≠ q ∧ s1TripleStep D m0 = {p, q, i}) := by
              rintro ⟨hip, hiq, heq⟩
              have hi_in : i ∈ s1TripleStep D m0 := by rw [heq]; simp
              simp only [s1TripleStep, m0, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi_in
              rcases hi_in with h | h | h
              · exact hip (Fin.ext (by simp [p, h]))
              · exact hiq (Fin.ext (by simp [q]; omega))
              · exact hin (Fin.ext (by dsimp only; omega))
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hother_m : ∀ m : Fin (D - 3), m ≠ m0 →
            (∑ i : Fin (D + 3), if i ≠ p ∧ i ≠ q ∧ s1TripleStep D m = {p, q, i} then ℓ i else 0) = 0 := by
          intro m hmne
          refine Finset.sum_eq_zero fun i _ => ?_
          split_ifs with hcond
          · have hq_in : q ∈ s1TripleStep D m := by rw [hcond.2.2]; simp
            have hi_in : i ∈ s1TripleStep D m := by rw [hcond.2.2]; simp
            simp only [s1TripleStep, q, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hq_in hi_in
            have hm_eq : m.1 + 6 = n - 1 := by
              have hne : m.1 ≠ n - 6 := fun h => hmne (Fin.ext h)
              omega
            have hi_lt : i.1 < n := by
              have hip' : i.1 ≠ 2 := fun h => hcond.1 (Fin.ext (by simp [p, h]))
              have hiq' : i.1 ≠ n - 1 := fun h => hcond.2.1 (Fin.ext (by simp [q, h]))
              omega
            simpa using ih i.1 hi_lt i.isLt
          · rfl
        rw [Finset.sum_eq_single m0] at h0
        · rw [hm0_val] at h0; exact h0
        · intro m _ hmne; exact hother_m m hmne
        · intro h; exact absurd (Finset.mem_univ m0) h
  apply hℓ
  funext k; exact hall0 k.1 k.isLt

/-- Full essential dimension of `s1SinglePoly D hD`: for EVERY nonzero direction `u`,
    `boolDiff u (s1SinglePoly D hD) ∉ PolyLe (D + 3) (D - 2)`. -/
theorem s1SinglePoly_full_ess (D : ℕ) (hD : 3 ≤ D) (u : Fin (D + 3) → Bool)
    (hu : ∃ k : Fin (D + 3), u k = true) :
    boolDiff u (s1SinglePoly D hD) ∉ PolyLe (D + 3) (D - 2) := by
  intro hmem
  obtain ⟨k, hk⟩ := hu
  have hface_diff : ∀ Q : Finset (Fin (D + 3)), Q.card = 4 →
      faceSum (zeroFace (Finset.univ \ Q)) (boolDiff u (s1SinglePoly D hD)) = 0 := fun Q hQ => by
    refine faceSum_eq_zero_of_mem_polyLe _ hmem ?_
    simp only [zeroFace, CoordFace.dim]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hQ]; omega
  by_cases hk3 : 3 ≤ k.1
  · -- Take Q = {0, 1, 2, k}: ONLY T_0 = {0, 1, 2} sits inside Q!
    let Q : Finset (Fin (D + 3)) := insert k (s1Triple0 D hD)
    have hk_not0 : k ∉ s1Triple0 D hD := by
      simp only [s1Triple0, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    have hQ_card : Q.card = 4 := by
      rw [Finset.card_insert_of_notMem hk_not0, s1Triple0_card D hD]
    have h0 := hface_diff Q hQ_card
    unfold s1SinglePoly at h0
    rw [boolDiff_add, boolDiff_add, boolDiff_sum, faceSum_add, faceSum_add, faceSum_sum] at h0
    rw [faceSum_zeroFace_boolDiff_compl3 u Q _ hQ_card (s1Triple0_card D hD),
        faceSum_zeroFace_boolDiff_compl3 u Q _ hQ_card (s1Triple1_card D hD)] at h0
    have hsum0 : (∑ i : Fin (D + 3), if i ∈ Q ∧ Q.erase i = s1Triple0 D hD then boolToZ2 (u i) else 0) = 1 := by
      rw [Finset.sum_eq_single k]
      · simp [Q, Finset.erase_insert hk_not0, hk]
      · intro i _ hik
        have hnot : ¬ (i ∈ Q ∧ Q.erase i = s1Triple0 D hD) := by
          rintro ⟨_, her⟩
          have hk_in : k ∈ s1Triple0 D hD := by
            rw [← her]; exact Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_insert_self k _⟩
          exact hk_not0 hk_in
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hsum1 : (∑ i : Fin (D + 3), if i ∈ Q ∧ Q.erase i = s1Triple1 D hD then boolToZ2 (u i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ (i ∈ Q ∧ Q.erase i = s1Triple1 D hD) := by
        rintro ⟨_, her⟩
        have hsub : s1Triple1 D hD ⊆ Q := her ▸ Finset.erase_subset i Q
        have h3 : (⟨3, by omega⟩ : Fin (D + 3)) ∈ Q := hsub (by simp [s1Triple1])
        have h4 : (⟨4, by omega⟩ : Fin (D + 3)) ∈ Q := hsub (by simp [s1Triple1])
        simp only [Q, s1Triple0, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h3 h4; omega
      simp [hnot]
    have hsumS : (∑ m : Fin (D - 3), faceSum (zeroFace (Finset.univ \ Q))
        (boolDiff u (monom (Finset.univ \ s1TripleStep D m)))) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [faceSum_zeroFace_boolDiff_compl3 u Q _ hQ_card (s1TripleStep_card D m)]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ (i ∈ Q ∧ Q.erase i = s1TripleStep D m) := by
        rintro ⟨_, her⟩
        have hsub : s1TripleStep D m ⊆ Q := her ▸ Finset.erase_subset i Q
        have h5 : (⟨m.1 + 5, by omega⟩ : Fin (D + 3)) ∈ Q := hsub (by simp [s1TripleStep])
        have h6 : (⟨m.1 + 6, by omega⟩ : Fin (D + 3)) ∈ Q := hsub (by simp [s1TripleStep])
        simp only [Q, s1Triple0, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h5 h6; omega
      simp [hnot]
    rw [hsum0, hsum1, hsumS, add_zero, add_zero] at h0
    exact one_ne_zero h0
  · -- k.1 < 3: take Q = {3, 4, 5, k}: ONLY T_1 = {3, 4, 5} sits inside Q!
    let Q : Finset (Fin (D + 3)) := insert k (s1Triple1 D hD)
    have hk_not1 : k ∉ s1Triple1 D hD := by
      simp only [s1Triple1, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    have hQ_card : Q.card = 4 := by
      rw [Finset.card_insert_of_notMem hk_not1, s1Triple1_card D hD]
    have h0 := hface_diff Q hQ_card
    unfold s1SinglePoly at h0
    rw [boolDiff_add, boolDiff_add, boolDiff_sum, faceSum_add, faceSum_add, faceSum_sum] at h0
    rw [faceSum_zeroFace_boolDiff_compl3 u Q _ hQ_card (s1Triple0_card D hD),
        faceSum_zeroFace_boolDiff_compl3 u Q _ hQ_card (s1Triple1_card D hD)] at h0
    have hsum0 : (∑ i : Fin (D + 3), if i ∈ Q ∧ Q.erase i = s1Triple0 D hD then boolToZ2 (u i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ (i ∈ Q ∧ Q.erase i = s1Triple0 D hD) := by
        rintro ⟨_, her⟩
        have hsub : s1Triple0 D hD ⊆ Q := her ▸ Finset.erase_subset i Q
        have h0_in : (⟨0, by omega⟩ : Fin (D + 3)) ∈ Q := hsub (by simp [s1Triple0])
        have h1_in : (⟨1, by omega⟩ : Fin (D + 3)) ∈ Q := hsub (by simp [s1Triple0])
        simp only [Q, s1Triple1, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h0_in h1_in; omega
      simp [hnot]
    have hsum1 : (∑ i : Fin (D + 3), if i ∈ Q ∧ Q.erase i = s1Triple1 D hD then boolToZ2 (u i) else 0) = 1 := by
      rw [Finset.sum_eq_single k]
      · simp [Q, Finset.erase_insert hk_not1, hk]
      · intro i _ hik
        have hnot : ¬ (i ∈ Q ∧ Q.erase i = s1Triple1 D hD) := by
          rintro ⟨_, her⟩
          have hk_in : k ∈ s1Triple1 D hD := by
            rw [← her]; exact Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_insert_self k _⟩
          exact hk_not1 hk_in
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hsumS : (∑ m : Fin (D - 3), faceSum (zeroFace (Finset.univ \ Q))
        (boolDiff u (monom (Finset.univ \ s1TripleStep D m)))) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [faceSum_zeroFace_boolDiff_compl3 u Q _ hQ_card (s1TripleStep_card D m)]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ (i ∈ Q ∧ Q.erase i = s1TripleStep D m) := by
        rintro ⟨_, her⟩
        have hsub : s1TripleStep D m ⊆ Q := her ▸ Finset.erase_subset i Q
        have h6 : (⟨m.1 + 6, by omega⟩ : Fin (D + 3)) ∈ Q := hsub (by simp [s1TripleStep])
        simp only [Q, s1Triple1, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h6; omega
      simp [hnot]
    rw [hsum0, hsum1, hsumS, zero_add, add_zero] at h0
    exact one_ne_zero h0

/-- **FLAGSHIP 6A (Single-Output `D + 1` Lower Bound on Minimal `N = D + 3` Variables, `MCCircuit`):**
    For EVERY `D ≥ 3`, EVERY unrestricted `MCCircuit (D + 3) 1` computing `s1SingleTarget D hD`
    requires **`D + 1 ≤ C.mcSize`** (`+2` strictly past Schnorr's degree bound `D - 1`)! -/
theorem s1SingleTarget_mc_ge (D : ℕ) (hD : 3 ≤ D) (C : MCCircuit (D + 3) 1)
    (hC : C.computes (s1SingleTarget D hD)) :
    D + 1 ≤ C.mcSize := by
  refine mc_ge_add_of_s1_obstruction (by omega) (by omega) (le_refl 1) (s1SingleTarget D hD) ?_ ?_ ?_ C hC
  · intro j; fin_cases j
    change (fun x => boolToZ2 (s1SingleTarget D hD x 0)) ∈ PolyLe (D + 3) D
    rw [s1SingleTarget_z2 D hD]; exact s1SinglePoly_mem_polyLe D hD
  · intro c hc ℓ hℓ
    have hc0 : c 0 = 1 := by
      rcases z2_eq_zero_or_one (c 0) with h0 | h1
      · exfalso; apply hc; funext j; fin_cases j; exact h0
      · exact h1
    have hsum : (fun x => ∑ j : Fin 1, c j * boolToZ2 (s1SingleTarget D hD x j)) = s1SinglePoly D hD := by
      funext x; simp [hc0, congrFun (s1SingleTarget_z2 D hD) x]
    rw [hsum]; exact s1SinglePoly_no_divisor D hD ℓ hℓ
  · intro c hc W hW
    have hc0 : c 0 = 1 := by
      rcases z2_eq_zero_or_one (c 0) with h0 | h1
      · exfalso; apply hc; funext j; fin_cases j; exact h0
      · exact h1
    have hpos : 0 < Module.finrank (ZMod 2) W := by omega
    have hne : W ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hpos; omega
    obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let u : Fin (D + 3) → Bool := fun i => z2ToBool (v i)
    have hu_vec : (fun i => boolToZ2 (u i)) = v := funext fun i => boolToZ2_z2ToBool (v i)
    have hu_ex : ∃ k : Fin (D + 3), u k = true := by
      by_contra hnone; push Not at hnone
      apply hv_ne; funext k
      have hk : u k = false := by cases h : u k <;> simp_all
      have := congrFun hu_vec k; simpa [hk] using this.symm
    refine ⟨u, hu_vec.symm ▸ hvW, ?_⟩
    have hsum : (fun x => ∑ j : Fin 1, c j * boolToZ2 (s1SingleTarget D hD x j)) = s1SinglePoly D hD := by
      funext x; simp [hc0, congrFun (s1SingleTarget_z2 D hD) x]
    rw [hsum]; exact s1SinglePoly_full_ess D hD u hu_ex

/-- **FLAGSHIP 6B (Full-`B₂` Transfer for `s1SingleTarget D`):** -/
theorem s1SingleTarget_b2_nl_ge (D : ℕ) (hD : 3 ≤ D) (B : B2Circuit (D + 3) 1)
    (hB : B.computes (s1SingleTarget D hD)) :
    D + 1 ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  refine s1SingleTarget_mc_ge D hD (b2Circuit_to_mcCircuit B) fun x => ?_
  rw [b2Circuit_to_mcCircuit_eval, hB x]

/-- **FLAGSHIP 6C (Exact `4`-AND Upper Bound at `D = 3, N = 6`):**
    At `D = 3`, `s1SingleTarget 3 (x) = x_3 x_4 x_5 + x_0 x_1 x_2`, computed by the explicit 4-AND
    circuit `g_0 = x_0 x_1`, `g_1 = g_0 x_2`, `g_2 = x_3 x_4`, `g_3 = g_2 x_5`, `out = g_1 ⊕ g_3`.
    Combined with `s1SingleTarget_mc_ge 3`, this pins down **`MC(s1SingleTarget 3) = B₂ NL = 4`**! -/
theorem s1SingleTarget3_mc_le :
    ∃ C : MCCircuit (3 + 3) 1, C.mcSize = 4 ∧ C.computes (s1SingleTarget 3 (le_refl 3)) := by
  let g0 : MCGate 6 := ⟨mcAffVar 0, mcAffVar 1⟩
  let P1 : MCProgram 6 1 := MCProgram.snoc MCProgram.nil g0
  let g1 : MCGate 7 := ⟨mcAffVar 6, mcAffVar 2⟩
  let P2 : MCProgram 6 2 := MCProgram.snoc P1 g1
  let g2 : MCGate 8 := ⟨mcAffVar 3, mcAffVar 4⟩
  let P3 : MCProgram 6 3 := MCProgram.snoc P2 g2
  let g3 : MCGate 9 := ⟨mcAffVar 8, mcAffVar 5⟩
  let P4 : MCProgram 6 4 := MCProgram.snoc P3 g3
  let outAff : MCAffine 10 := mcAffAdd (mcAffVar 7) (mcAffVar 9)
  refine ⟨⟨4, P4, fun _ => outAff⟩, rfl, fun x => funext fun _ => ?_⟩
  apply boolToZ2_injective
  have heval_var : ∀ (m : ℕ) (v : Fin m → Bool) (i : Fin m),
      boolToZ2 ((mcAffVar i).eval v) = boolToZ2 (v i) := fun m v i => by
    rw [mcAffine_eval_z2]; simp only [mcAffVar, boolToZ2_false, zero_add]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [beq_false_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have heval_add : ∀ (m : ℕ) (v : Fin m → Bool) (a b : MCAffine m),
      boolToZ2 ((mcAffAdd a b).eval v) = boolToZ2 (a.eval v) + boolToZ2 (b.eval v) := fun m v a b => by
    simp only [mcAffine_eval_z2, mcAffAdd, boolToZ2_xor]
    simp_rw [add_mul, Finset.sum_add_distrib]; ring
  have hw6 : P1.evalWires x (Fin.last 6) = (x 0 && x 1) := by
    apply boolToZ2_injective
    simp only [P1, MCProgram.evalWires, g0]
    rw [Fin.snoc_last (α := fun _ => Bool), boolToZ2_and, boolToZ2_and, heval_var, heval_var]; rfl
  have hw7 : P2.evalWires x (Fin.last 7) = ((x 0 && x 1) && x 2) := by
    apply boolToZ2_injective
    simp only [P2, MCProgram.evalWires, g1]
    rw [Fin.snoc_last (α := fun _ => Bool), boolToZ2_and, boolToZ2_and, heval_var, heval_var]
    have h6 : (6 : Fin 7) = Fin.last 6 := rfl
    have h2 : (2 : Fin 7) = Fin.castAdd 1 2 := rfl
    rw [h6, h2, hw6, mcProgram_input_wire, boolToZ2_and]
  have hw8 : P3.evalWires x (Fin.last 8) = (x 3 && x 4) := by
    apply boolToZ2_injective
    simp only [P3, MCProgram.evalWires, g2]
    rw [Fin.snoc_last (α := fun _ => Bool), boolToZ2_and, boolToZ2_and, heval_var, heval_var]
    have h3 : (3 : Fin 8) = Fin.castAdd 2 3 := rfl
    have h4 : (4 : Fin 8) = Fin.castAdd 2 4 := rfl
    rw [h3, h4, mcProgram_input_wire, mcProgram_input_wire]
  have hw9 : P4.evalWires x (Fin.last 9) = ((x 3 && x 4) && x 5) := by
    apply boolToZ2_injective
    simp only [P4, MCProgram.evalWires, g3]
    rw [Fin.snoc_last (α := fun _ => Bool), boolToZ2_and, boolToZ2_and, heval_var, heval_var]
    have h8 : (8 : Fin 9) = Fin.last 8 := rfl
    have h5 : (5 : Fin 9) = Fin.castAdd 3 5 := rfl
    rw [h8, h5, hw8, mcProgram_input_wire, boolToZ2_and]
  change boolToZ2 (outAff.eval (P4.evalWires x)) = boolToZ2 (s1SingleTarget 3 (le_refl 3) x 0)
  rw [congrFun (s1SingleTarget_z2 3 (le_refl 3)) x, heval_add, heval_var, heval_var]
  have h7_10 : (7 : Fin 10) = ((Fin.last 7).castSucc).castSucc := rfl
  have h9_10 : (9 : Fin 10) = Fin.last 9 := rfl
  rw [h7_10, h9_10, hw9]
  simp only [P4, P3, MCProgram.evalWires, Fin.snoc_castSucc, hw7, boolToZ2_and]
  unfold s1SinglePoly
  have hS0 : Finset.univ \ s1Triple0 3 (le_refl 3) = ({3, 4, 5} : Finset (Fin 6)) := by decide
  have hS1 : Finset.univ \ s1Triple1 3 (le_refl 3) = ({0, 1, 2} : Finset (Fin 6)) := by decide
  simp only [Pi.add_apply, Finset.sum_apply, hS0, hS1, monom]
  have hzero_sum : (∑ m : Fin (3 - 3), ∏ i ∈ Finset.univ \ s1TripleStep 3 m, boolToZ2 (x i)) = 0 :=
    Finset.sum_eq_zero fun m _ => Fin.elim0 m
  rw [hzero_sum, add_zero]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

end S1SingleTarget

/-! ## Section 3.6: Flagship 7 — Explicit Multi-Output `D + r` Family (`∀ D ≥ 3, r ≥ 1`) -/

section S1MultiDisjointTarget

/-- Block coordinate map embedding `(j : Fin r, t : Fin (D + 3))` into `Fin (r * (D + 3))`. -/
def blockIdx {D r : ℕ} (j : Fin r) (t : Fin (D + 3)) : Fin (r * (D + 3)) :=
  ⟨j.1 * (D + 3) + t.1, by
    have h1 : (j.1 + 1) * (D + 3) ≤ r * (D + 3) := Nat.mul_le_mul_right (D + 3) j.isLt
    linarith [t.isLt]⟩

lemma blockIdx_div {D r : ℕ} (j : Fin r) (t : Fin (D + 3)) :
    (blockIdx j t).1 / (D + 3) = j.1 := by
  change (j.1 * (D + 3) + t.1) / (D + 3) = j.1
  rw [Nat.mul_comm j.1 (D + 3), Nat.mul_add_div (by omega : 0 < D + 3), Nat.div_eq_of_lt t.isLt, add_zero]

lemma blockIdx_mod {D r : ℕ} (j : Fin r) (t : Fin (D + 3)) :
    (blockIdx j t).1 % (D + 3) = t.1 := by
  change (j.1 * (D + 3) + t.1) % (D + 3) = t.1
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt t.isLt]

lemma blockIdx_injective {D r : ℕ} :
    Function.Injective (fun p : Fin r × Fin (D + 3) => blockIdx p.1 p.2) := by
  rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h
  dsimp only at h
  have hdiv : j₁.1 = j₂.1 := by
    rw [← blockIdx_div j₁ t₁, ← blockIdx_div j₂ t₂, h]
  have hmod : t₁.1 = t₂.1 := by
    rw [← blockIdx_mod j₁ t₁, ← blockIdx_mod j₂ t₂, h]
  exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)

lemma blockIdx_inj_right {D r : ℕ} (j : Fin r) :
    Function.Injective (blockIdx (D := D) j) := fun a b h =>
  congrArg Prod.snd (blockIdx_injective (show (fun p : Fin r × Fin (D + 3) => blockIdx p.1 p.2) (j, a) =
    (fun p : Fin r × Fin (D + 3) => blockIdx p.1 p.2) (j, b) from h))

/-- **FLAGSHIP 7 Target (`s1MultiDisjointTarget D r`, `∀ D ≥ 3, r ≥ 1`, `N = r * (D + 3)`):**
    The `r`-output Boolean function applying `s1SingleTarget D` independently to `r` disjoint
    blocks of `D + 3` variables. Achieves **`MC, B₂ NL ≥ D + r`** for ALL `D ≥ 3, r ≥ 1`! -/
def s1MultiDisjointTarget (D r : ℕ) (hD : 3 ≤ D) (x : Fin (r * (D + 3)) → Bool) : Fin r → Bool :=
  fun j => s1SingleTarget D hD (fun t => x (blockIdx j t)) 0

private lemma restrictBlock_mem_polyLe {D r d : ℕ} (j : Fin r) {f : F2Fun (D + 3)}
    (hf : f ∈ PolyLe (D + 3) d) :
    (fun x : Fin (r * (D + 3)) → Bool => f (fun t => x (blockIdx j t))) ∈ PolyLe (r * (D + 3)) d := by
  refine Submodule.span_induction
    (p := fun g _ => (fun x : Fin (r * (D + 3)) → Bool => g (fun t => x (blockIdx j t))) ∈ PolyLe (r * (D + 3)) d)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    let S' : Finset (Fin (r * (D + 3))) := S.image (blockIdx j)
    have hcard : S'.card ≤ d := le_trans Finset.card_image_le hS
    have heq : (fun x : Fin (r * (D + 3)) → Bool => monom S (fun t => x (blockIdx j t))) = monom S' := by
      funext x; simp only [monom, S']
      rw [Finset.prod_image (fun a _ b _ h => blockIdx_inj_right j h)]
    rw [heq]; exact monom_mem_polyLe S' hcard
  · exact Submodule.zero_mem _
  · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; exact Submodule.smul_mem _ c ha

private lemma evalBlock_pullback_polyLe {D r d : ℕ} (j0 : Fin r)
    {F : F2Fun (r * (D + 3))} (hF : F ∈ PolyLe (r * (D + 3)) d) :
    (fun y : Fin (D + 3) → Bool =>
      F (fun idx => if idx.1 / (D + 3) = j0.1 then y ⟨idx.1 % (D + 3), Nat.mod_lt _ (by omega)⟩ else false)) ∈
      PolyLe (D + 3) d := by
  let emb : (Fin (D + 3) → Bool) → (Fin (r * (D + 3)) → Bool) := fun y idx =>
    if idx.1 / (D + 3) = j0.1 then y ⟨idx.1 % (D + 3), Nat.mod_lt _ (by omega)⟩ else false
  refine Submodule.span_induction
    (p := fun g _ => (fun y : Fin (D + 3) → Bool => g (emb y)) ∈ PolyLe (D + 3) d)
    ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨S, hS, rfl⟩
    by_cases hall : ∀ idx ∈ S, idx.1 / (D + 3) = j0.1
    · let S0 : Finset (Fin (D + 3)) := S.image fun idx => ⟨idx.1 % (D + 3), Nat.mod_lt _ (by omega)⟩
      have hcard : S0.card ≤ d := le_trans Finset.card_image_le hS
      have hinj : Set.InjOn (fun idx : Fin (r * (D + 3)) => (⟨idx.1 % (D + 3), Nat.mod_lt _ (by omega)⟩ : Fin (D + 3))) S := by
        intro a ha b hb hab
        have hq := (hall a ha).trans (hall b hb).symm
        have hr' : a.1 % (D + 3) = b.1 % (D + 3) := congrArg Fin.val hab
        exact Fin.ext (by rw [← Nat.div_add_mod a.1 (D + 3), ← Nat.div_add_mod b.1 (D + 3), hq, hr'])
      have heq : (fun y : Fin (D + 3) → Bool => monom S (emb y)) = monom S0 := by
        funext y; simp only [monom, S0]
        rw [Finset.prod_image hinj]
        refine Finset.prod_congr rfl fun idx hidx => by simp [emb, hall idx hidx]
      rw [heq]; exact monom_mem_polyLe S0 hcard
    · push Not at hall
      obtain ⟨idx, hidxS, hne⟩ := hall
      have h0 : (fun y : Fin (D + 3) → Bool => monom S (emb y)) = 0 := by
        funext y; simp only [monom, Pi.zero_apply]
        exact Finset.prod_eq_zero hidxS (by simp [emb, hne])
      rw [h0]; exact Submodule.zero_mem _
  · exact Submodule.zero_mem _
  · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; exact Submodule.smul_mem _ c ha

/-- **FLAGSHIP 7A (Explicit Multi-Output `MC ≥ D + r` Lower Bound, `MCCircuit`):**
    For EVERY `D ≥ 3` and EVERY `r ≥ 1`, EVERY unrestricted `MCCircuit (r * (D + 3)) r` computing
    `s1MultiDisjointTarget D r hD` requires **`D + r ≤ C.mcSize`**! -/
theorem s1MultiDisjointTarget_mc_ge (D r : ℕ) (hD : 3 ≤ D) (hr : 1 ≤ r)
    (C : MCCircuit (r * (D + 3)) r) (hC : C.computes (s1MultiDisjointTarget D r hD)) :
    D + r ≤ C.mcSize := by
  have hN : 1 ≤ r * (D + 3) := by nlinarith
  refine mc_ge_add_of_s1_obstruction hN (by omega) hr (s1MultiDisjointTarget D r hD) ?_ ?_ ?_ C hC
  · intro j
    have heq : (fun x => boolToZ2 (s1MultiDisjointTarget D r hD x j)) =
        (fun x => s1SinglePoly D hD (fun t => x (blockIdx j t))) := by
      funext x; exact congrFun (s1SingleTarget_z2 D hD) (fun t => x (blockIdx j t))
    rw [heq]; exact restrictBlock_mem_polyLe j (s1SinglePoly_mem_polyLe D hD)
  · intro c hc ℓ hℓ hmem
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin r, c j0 = 1 := by
      by_contra hnone; push Not at hnone
      apply hc; funext j
      rcases z2_eq_zero_or_one (c j) with h0 | h1
      · exact h0
      · exact absurd h1 (hnone j)
    let ℓ0 : Fin (D + 3) → ZMod 2 := fun t => ℓ (blockIdx j0 t)
    by_cases hℓ0 : ℓ0 ≠ 0
    · -- Pull back to block j0 (setting all other blocks to false)!
      have hpb := evalBlock_pullback_polyLe j0 hmem
      have hpb_eq : (fun y : Fin (D + 3) → Bool =>
            (evalLin ℓ * fun x => ∑ j : Fin r, c j * boolToZ2 (s1MultiDisjointTarget D r hD x j))
              (fun idx => if idx.1 / (D + 3) = j0.1 then y ⟨idx.1 % (D + 3), Nat.mod_lt _ (by omega)⟩ else false)) =
          evalLin ℓ0 * s1SinglePoly D hD := by
        funext y
        simp only [Pi.mul_apply]
        congr 1
        · unfold evalLin
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun idx : Fin (r * (D + 3)) => idx.1 / (D + 3) = j0.1)]
          have h0 : ∑ idx ∈ Finset.univ.filter (fun idx : Fin (r * (D + 3)) => ¬ idx.1 / (D + 3) = j0.1),
              ℓ idx * boolToZ2 (if idx.1 / (D + 3) = j0.1 then y ⟨idx.1 % (D + 3), Nat.mod_lt _ (by omega)⟩ else false) = 0 :=
            Finset.sum_eq_zero fun idx hidx => by simp [(Finset.mem_filter.mp hidx).2]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun idx _ => (⟨idx.1 % (D + 3), Nat.mod_lt _ (by omega)⟩ : Fin (D + 3)))
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb hab => by
              have haq := (Finset.mem_filter.mp ha).2
              have hbq := (Finset.mem_filter.mp hb).2
              have hr' : a.1 % (D + 3) = b.1 % (D + 3) := congrArg Fin.val hab
              exact Fin.ext (by rw [← Nat.div_add_mod a.1 (D + 3), ← Nat.div_add_mod b.1 (D + 3), haq, hbq, hr']))
            (fun t _ => ⟨blockIdx j0 t, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockIdx_div],
              Fin.ext (blockIdx_mod j0 t)⟩)
            (fun idx hidx => by
              have hq := (Finset.mem_filter.mp hidx).2
              simp only [hq, ↓reduceIte, ℓ0]
              have hidx_eq : blockIdx j0 ⟨idx.1 % (D + 3), Nat.mod_lt _ (by omega)⟩ = idx := by
                ext; simp only [blockIdx]; rw [← hq, Nat.mul_comm, Nat.div_add_mod]
              rw [hidx_eq])
        · rw [Finset.sum_eq_single j0]
          · rw [hj0, one_mul, s1MultiDisjointTarget, congrFun (s1SingleTarget_z2 D hD)]
            congr 1; funext t
            simp only [blockIdx_div, ↓reduceIte]
            congr 1; exact Fin.ext (blockIdx_mod j0 t)
          · intro j _ hne
            have hzero : s1SinglePoly D hD (fun _ => false) = 0 := by
              unfold s1SinglePoly
              have hmon : ∀ T : Finset (Fin (D + 3)), T.card = 3 →
                  monom (Finset.univ \ T) (fun _ => false) = 0 := fun T hT => by
                have hne_s : (Finset.univ \ T).Nonempty := by
                  rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
                      Fintype.card_fin, hT]; omega
                obtain ⟨t0, ht0⟩ := hne_s
                exact Finset.prod_eq_zero ht0 rfl
              simp only [Pi.add_apply, Finset.sum_apply, hmon _ (s1Triple0_card D hD),
                hmon _ (s1Triple1_card D hD), zero_add]
              exact Finset.sum_eq_zero fun m _ => hmon _ (s1TripleStep_card D m)
            have heval : boolToZ2 (s1MultiDisjointTarget D r hD
                (fun idx => if idx.1 / (D + 3) = j0.1 then y ⟨idx.1 % (D + 3), Nat.mod_lt _ (by omega)⟩ else false) j) = 0 := by
              rw [s1MultiDisjointTarget, congrFun (s1SingleTarget_z2 D hD)]
              have harg : (fun t : Fin (D + 3) =>
                  if (blockIdx j t).1 / (D + 3) = j0.1 then y ⟨(blockIdx j t).1 % (D + 3), Nat.mod_lt _ (by omega)⟩ else false) =
                  fun _ => false := by
                funext t
                have hne' : j.1 ≠ j0.1 := fun h => hne (Fin.ext h)
                simp [blockIdx_div, hne']
              rw [harg, hzero]
            rw [heval, mul_zero]
          · intro h; exact absurd (Finset.mem_univ j0) h
      rw [hpb_eq] at hpb
      exact s1SinglePoly_no_divisor D hD ℓ0 hℓ0 hpb
    · -- ℓ vanishes on block j0, so ℓ k = 1 for some k outside block j0!
      push Not at hℓ0
      obtain ⟨k, hk_val⟩ : ∃ k : Fin (r * (D + 3)), ℓ k = 1 := by
        by_contra hnone; push Not at hnone
        apply hℓ; funext k
        rcases z2_eq_zero_or_one (ℓ k) with h0 | h1
        · exact h0
        · exact absurd h1 (hnone k)
      have hk_out : ∀ t : Fin (D + 3), k ≠ blockIdx j0 t := fun t heq => by
        have := congrFun hℓ0 t
        simp only [ℓ0, ← heq, hk_val, Pi.zero_apply] at this
        exact one_ne_zero this
      let S0 : Finset (Fin (r * (D + 3))) := (Finset.univ \ s1Triple0 D hD).image (blockIdx j0)
      let P : Finset (Fin (r * (D + 3))) := insert k S0
      have hk_not_S0 : k ∉ S0 := by
        simp only [S0, Finset.mem_image, not_exists, not_and]
        intro t _ heq; exact hk_out t heq.symm
      have hS0_card : S0.card = D := by
        dsimp only [S0]
        rw [Finset.card_image_of_injective _ (blockIdx_inj_right j0),
            Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, s1Triple0_card D hD]; omega
      have hP_card : P.card = D + 1 := by
        rw [Finset.card_insert_of_notMem hk_not_S0, hS0_card]
      have hfs0 := faceSum_eq_zero_of_mem_polyLe (zeroFace P) hmem (by simp [zeroFace, CoordFace.dim, hP_card])
      have hexp : (evalLin ℓ * fun x => ∑ j : Fin r, c j * boolToZ2 (s1MultiDisjointTarget D r hD x j)) =
          ∑ j : Fin r, c j • (evalLin ℓ * (fun x => s1SinglePoly D hD (fun t => x (blockIdx j t)))) := by
        funext x
        simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [s1MultiDisjointTarget, congrFun (s1SingleTarget_z2 D hD)]; ring
      rw [hexp, faceSum_sum] at hfs0
      -- Every block j ≠ j0 vanishes on zeroFace P (at most 1 coordinate k in block j, while every monomial has D ≥ 3 coords)!
      have hother_j : ∀ j : Fin r, j ≠ j0 →
          faceSum (zeroFace P) (c j • (evalLin ℓ * (fun x => s1SinglePoly D hD (fun t => x (blockIdx j t))))) = 0 := by
        intro j hjne
        rw [faceSum_smul]
        suffices h0 : faceSum (zeroFace P) (evalLin ℓ * (fun x => s1SinglePoly D hD (fun t => x (blockIdx j t)))) = 0 by
          rw [h0, mul_zero]
        have hmon0 : ∀ T : Finset (Fin (D + 3)), T.card = 3 →
            faceSum (zeroFace P) (evalLin ℓ * monom ((Finset.univ \ T).image (blockIdx j))) = 0 := by
          intro T hT
          have hcard : P.card = ((Finset.univ \ T).image (blockIdx j)).card + 1 := by
            rw [hP_card, Finset.card_image_of_injective _ (blockIdx_inj_right j),
                Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hT]; omega
          rw [faceSum_zeroFace_evalLin_mul_monom ℓ P _ hcard]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hnot : ¬ (i ∉ (Finset.univ \ T).image (blockIdx j) ∧
              insert i ((Finset.univ \ T).image (blockIdx j)) = P) := by
            rintro ⟨_, hins⟩
            have hcardS0 : 3 ≤ S0.card := by omega
            -- Pick two distinct elements of S0 (both in block j0): at most 1 can equal i!
            obtain ⟨a, haS0⟩ := Finset.card_pos.mp (by omega : 0 < S0.card)
            obtain ⟨b, hbS0⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haS0]; omega : 0 < (S0.erase a).card)
            have hba : b ≠ a := (Finset.mem_erase.mp hbS0).1
            have hb_in : b ∈ S0 := (Finset.mem_erase.mp hbS0).2
            have ha_mem : a ∈ insert i ((Finset.univ \ T).image (blockIdx j)) := by
              rw [hins]; exact Finset.mem_insert_of_mem haS0
            have hb_mem : b ∈ insert i ((Finset.univ \ T).image (blockIdx j)) := by
              rw [hins]; exact Finset.mem_insert_of_mem hb_in
            have hnot_img : ∀ z ∈ S0, z ∉ (Finset.univ \ T).image (blockIdx j) := by
              intro z hz hz'
              obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp hz
              obtain ⟨t2, _, heq⟩ := Finset.mem_image.mp hz'
              exact hjne (congrArg Prod.fst (blockIdx_injective
                (show (fun p : Fin r × Fin (D + 3) => blockIdx p.1 p.2) (j, t2) =
                  (fun p : Fin r × Fin (D + 3) => blockIdx p.1 p.2) (j0, t1) from heq)))
            have ha_i : a = i := (Finset.mem_insert.mp ha_mem).resolve_right (hnot_img a haS0)
            have hb_i : b = i := (Finset.mem_insert.mp hb_mem).resolve_right (hnot_img b hb_in)
            exact hba (hb_i.trans ha_i.symm)
          simp only [hnot, ↓reduceIte]
        have hpoly_eq : (fun x => s1SinglePoly D hD (fun t => x (blockIdx j t))) =
            monom ((Finset.univ \ s1Triple0 D hD).image (blockIdx j)) +
            monom ((Finset.univ \ s1Triple1 D hD).image (blockIdx j)) +
            ∑ m : Fin (D - 3), monom ((Finset.univ \ s1TripleStep D m).image (blockIdx j)) := by
          funext x; simp only [s1SinglePoly, Pi.add_apply, Finset.sum_apply, monom]
          congr 1
          · congr 1
            · rw [Finset.prod_image (fun a _ b _ h => blockIdx_inj_right j h)]
            · rw [Finset.prod_image (fun a _ b _ h => blockIdx_inj_right j h)]
          · refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.prod_image (fun a _ b _ h => blockIdx_inj_right j h)]
        have hdist : evalLin ℓ * (fun x => s1SinglePoly D hD (fun t => x (blockIdx j t))) =
            evalLin ℓ * monom ((Finset.univ \ s1Triple0 D hD).image (blockIdx j)) +
            evalLin ℓ * monom ((Finset.univ \ s1Triple1 D hD).image (blockIdx j)) +
            ∑ m : Fin (D - 3), evalLin ℓ * monom ((Finset.univ \ s1TripleStep D m).image (blockIdx j)) := by
          rw [hpoly_eq]; funext x
          simp only [Pi.mul_apply, Pi.add_apply, Finset.sum_apply, mul_add, Finset.mul_sum]
        rw [hdist, faceSum_add, faceSum_add, faceSum_sum,
            hmon0 _ (s1Triple0_card D hD), hmon0 _ (s1Triple1_card D hD), zero_add, zero_add]
        exact Finset.sum_eq_zero fun m _ => hmon0 _ (s1TripleStep_card D m)
      rw [Finset.sum_eq_single j0] at hfs0
      · rw [faceSum_smul, hj0, one_mul] at hfs0
        have hpoly_eq : (fun x => s1SinglePoly D hD (fun t => x (blockIdx j0 t))) =
            monom S0 +
            monom ((Finset.univ \ s1Triple1 D hD).image (blockIdx j0)) +
            ∑ m : Fin (D - 3), monom ((Finset.univ \ s1TripleStep D m).image (blockIdx j0)) := by
          funext x; simp only [s1SinglePoly, S0, Pi.add_apply, Finset.sum_apply, monom]
          congr 1
          · congr 1
            · rw [Finset.prod_image (fun a _ b _ h => blockIdx_inj_right j0 h)]
            · rw [Finset.prod_image (fun a _ b _ h => blockIdx_inj_right j0 h)]
          · refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.prod_image (fun a _ b _ h => blockIdx_inj_right j0 h)]
        have hdist : evalLin ℓ * (fun x => s1SinglePoly D hD (fun t => x (blockIdx j0 t))) =
            evalLin ℓ * monom S0 +
            evalLin ℓ * monom ((Finset.univ \ s1Triple1 D hD).image (blockIdx j0)) +
            ∑ m : Fin (D - 3), evalLin ℓ * monom ((Finset.univ \ s1TripleStep D m).image (blockIdx j0)) := by
          rw [hpoly_eq]; funext x
          simp only [Pi.mul_apply, Pi.add_apply, Finset.sum_apply, mul_add, Finset.mul_sum]
        rw [hdist, faceSum_add, faceSum_add, faceSum_sum] at hfs0
        have hS0_val : faceSum (zeroFace P) (evalLin ℓ * monom S0) = 1 := by
          rw [faceSum_zeroFace_evalLin_mul_monom ℓ P S0 (by omega)]
          rw [Finset.sum_eq_single k]
          · simp [hk_not_S0, P, hk_val]
          · intro i _ hik
            have hnot : ¬ (i ∉ S0 ∧ insert i S0 = P) := by
              rintro ⟨_, hins⟩
              have hk_in : k ∈ insert i S0 := by rw [hins]; exact Finset.mem_insert_self k S0
              rcases Finset.mem_insert.mp hk_in with hki | hkS
              · exact hik hki.symm
              · exact hk_not_S0 hkS
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ k) h
        have hother_T : ∀ T : Finset (Fin (D + 3)), T.card = 3 → T ≠ s1Triple0 D hD →
            faceSum (zeroFace P) (evalLin ℓ * monom ((Finset.univ \ T).image (blockIdx j0))) = 0 := by
          intro T hT hTne
          have hcard : P.card = ((Finset.univ \ T).image (blockIdx j0)).card + 1 := by
            rw [hP_card, Finset.card_image_of_injective _ (blockIdx_inj_right j0),
                Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hT]; omega
          rw [faceSum_zeroFace_evalLin_mul_monom ℓ P _ hcard]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hnot : ¬ (i ∉ (Finset.univ \ T).image (blockIdx j0) ∧
              insert i ((Finset.univ \ T).image (blockIdx j0)) = P) := by
            rintro ⟨hi_not, hins⟩
            have hk_not_img : k ∉ (Finset.univ \ T).image (blockIdx j0) := by
              simp only [Finset.mem_image, not_exists, not_and]; intro t _ heq; exact hk_out t heq.symm
            have hki : k = i := by
              have hk_in : k ∈ insert i ((Finset.univ \ T).image (blockIdx j0)) := by
                rw [hins]; exact Finset.mem_insert_self k S0
              exact (Finset.mem_insert.mp hk_in).resolve_right hk_not_img
            subst hki
            have hS_eq : (Finset.univ \ T).image (blockIdx j0) = S0 := by
              have := congrArg (fun A => A.erase k) hins
              rwa [Finset.erase_insert hi_not, Finset.erase_insert hk_not_S0] at this
            apply hTne
            ext t
            have ht := Finset.ext_iff.mp hS_eq (blockIdx j0 t)
            simp only [S0, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and] at ht
            constructor
            · intro htT; by_contra ht0
              obtain ⟨t', ht', heq⟩ := ht.mpr ⟨t, ht0, rfl⟩
              exact ht' ((blockIdx_inj_right j0 heq) ▸ htT)
            · intro ht0; by_contra htT
              obtain ⟨t', ht', heq⟩ := ht.mp ⟨t, htT, rfl⟩
              exact ht' ((blockIdx_inj_right j0 heq) ▸ ht0)
          simp only [hnot, ↓reduceIte]
        have hT1_ne : s1Triple1 D hD ≠ s1Triple0 D hD := by
          intro heq
          have h0_in : (⟨0, by omega⟩ : Fin (D + 3)) ∈ s1Triple1 D hD := by rw [heq]; simp [s1Triple0]
          simp only [s1Triple1, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h0_in; omega
        have hTS_ne : ∀ m : Fin (D - 3), s1TripleStep D m ≠ s1Triple0 D hD := fun m heq => by
          have hm6 : (⟨m.1 + 6, by omega⟩ : Fin (D + 3)) ∈ s1Triple0 D hD := by rw [← heq]; simp [s1TripleStep]
          simp only [s1Triple0, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm6; omega
        rw [hS0_val, hother_T _ (s1Triple1_card D hD) hT1_ne, add_zero] at hfs0
        have hsumS0 : ∑ m : Fin (D - 3), faceSum (zeroFace P)
            (evalLin ℓ * monom ((Finset.univ \ s1TripleStep D m).image (blockIdx j0))) = 0 :=
          Finset.sum_eq_zero fun m _ => hother_T _ (s1TripleStep_card D m) (hTS_ne m)
        rw [hsumS0, add_zero] at hfs0
        exact one_ne_zero hfs0
      · intro j _ hjne; exact hother_j j hjne
      · intro h; exact absurd (Finset.mem_univ j0) h
  · -- High essential dimension: any W of codim ≤ D + 2 has nonzero projection onto block j0!
    intro c hc W hW
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin r, c j0 = 1 := by
      by_contra hnone; push Not at hnone
      apply hc; funext j
      rcases z2_eq_zero_or_one (c j) with h0 | h1
      · exact h0
      · exact absurd h1 (hnone j)
    let π0 : (Fin (r * (D + 3)) → ZMod 2) →ₗ[ZMod 2] (Fin (D + 3) → ZMod 2) :=
      { toFun := fun v t => v (blockIdx j0 t)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker π0) = r * (D + 3) - (D + 3) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker π0
      have hdom : Module.finrank (ZMod 2) (Fin (r * (D + 3)) → ZMod 2) = r * (D + 3) := by
        rw [Module.finrank_pi]; simp
      have hsurj : Function.Surjective π0 := fun w => by
        refine ⟨fun idx => if idx.1 / (D + 3) = j0.1 then w ⟨idx.1 % (D + 3), Nat.mod_lt _ (by omega)⟩ else 0, ?_⟩
        funext t
        simp only [π0, LinearMap.coe_mk, AddHom.coe_mk, blockIdx_div, ↓reduceIte]
        congr 1; exact Fin.ext (blockIdx_mod j0 t)
      have hrng : Module.finrank (ZMod 2) (LinearMap.range π0) = D + 3 := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi]; simp
      omega
    have hnot_le : ¬ (W ≤ LinearMap.ker π0) := fun hle => by
      have h1 := Submodule.finrank_mono hle
      rw [hker_dim] at h1
      have hge : D + 3 ≤ r * (D + 3) := by nlinarith
      omega
    obtain ⟨v, hvW, hv_nker⟩ : ∃ v ∈ W, v ∉ LinearMap.ker π0 := by
      by_contra hall; push Not at hall; exact hnot_le hall
    let u : Fin (r * (D + 3)) → Bool := fun idx => z2ToBool (v idx)
    have hu_vec : (fun idx => boolToZ2 (u idx)) = v := funext fun idx => boolToZ2_z2ToBool (v idx)
    let u0 : Fin (D + 3) → Bool := fun t => u (blockIdx j0 t)
    have hu0_ex : ∃ t : Fin (D + 3), u0 t = true := by
      by_contra hnone; push Not at hnone
      apply hv_nker; rw [LinearMap.mem_ker]; funext t
      have ht : u0 t = false := by cases h : u0 t <;> simp_all
      have := congrFun hu_vec (blockIdx j0 t)
      simpa [u0, ht, π0] using this.symm
    refine ⟨u, hu_vec.symm ▸ hvW, ?_⟩
    intro hmem
    -- Pull back to block j0 (fixing all other blocks to false) to contradict s1SinglePoly_full_ess!
    -- Wait: boolDiff u on another block j ≠ j0 adds a CONSTANT s1SinglePoly D hD (u|_j), which is degree 0 ≤ D - 2!
    -- Even better: evaluate at emb y where outside block j0 every wire is false;
    -- then for j ≠ j0, F_j(emb y ⊕ u) + F_j(emb y) = const_j ∈ PolyLe (D + 3) 0 ⊆ PolyLe (D + 3) (D - 2)!
    have hpb := evalBlock_pullback_polyLe j0 hmem
    let emb : (Fin (D + 3) → Bool) → (Fin (r * (D + 3)) → Bool) := fun y idx =>
      if idx.1 / (D + 3) = j0.1 then y ⟨idx.1 % (D + 3), Nat.mod_lt _ (by omega)⟩ else false
    have hpb_eq : (fun y : Fin (D + 3) → Bool =>
          boolDiff u (fun x => ∑ j : Fin r, c j * boolToZ2 (s1MultiDisjointTarget D r hD x j)) (emb y)) =
        boolDiff u0 (s1SinglePoly D hD) +
          (fun _ => ∑ j ∈ Finset.univ.erase j0, c j *
            (s1SinglePoly D hD (fun t => u (blockIdx j t)) + s1SinglePoly D hD (fun _ => false))) := by
      funext y
      simp only [boolDiff, Pi.add_apply]
      rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
      congr 1
      · rw [hj0, one_mul, one_mul, s1MultiDisjointTarget, s1MultiDisjointTarget,
            congrFun (s1SingleTarget_z2 D hD), congrFun (s1SingleTarget_z2 D hD)]
        have harg1 : (fun t : Fin (D + 3) => xor (emb y (blockIdx j0 t)) (u (blockIdx j0 t))) =
            (fun t => xor (y t) (u0 t)) := by
          funext t
          simp only [emb, u0, blockIdx_div, ↓reduceIte]
          congr 2; exact Fin.ext (blockIdx_mod j0 t)
        have harg2 : (fun t : Fin (D + 3) => emb y (blockIdx j0 t)) = y := by
          funext t
          simp only [emb, blockIdx_div, ↓reduceIte]
          congr 1; exact Fin.ext (blockIdx_mod j0 t)
        rw [harg1, harg2]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
        rw [← mul_add, s1MultiDisjointTarget, s1MultiDisjointTarget,
            congrFun (s1SingleTarget_z2 D hD), congrFun (s1SingleTarget_z2 D hD)]
        have harg_false : (fun t : Fin (D + 3) => emb y (blockIdx j t)) = fun _ => false := by
          funext t
          have hne' : j.1 ≠ j0.1 := fun h => hne (Fin.ext h)
          simp [emb, blockIdx_div, hne']
        have harg_u : (fun t : Fin (D + 3) => xor (emb y (blockIdx j t)) (u (blockIdx j t))) =
            fun t => u (blockIdx j t) := by
          funext t; rw [congrFun harg_false t, Bool.false_xor]
        rw [harg_u, harg_false]
    change (fun y : Fin (D + 3) → Bool =>
      boolDiff u (fun x => ∑ j : Fin r, c j * boolToZ2 (s1MultiDisjointTarget D r hD x j)) (emb y)) ∈
      PolyLe (D + 3) (D - 2) at hpb
    rw [hpb_eq] at hpb
    have hdiff_mem : boolDiff u0 (s1SinglePoly D hD) ∈ PolyLe (D + 3) (D - 2) := by
      set constVal := ∑ j ∈ Finset.univ.erase j0, c j *
        (s1SinglePoly D hD (fun t => u (blockIdx j t)) + s1SinglePoly D hD (fun _ => false))
      have heq : boolDiff u0 (s1SinglePoly D hD) =
          (boolDiff u0 (s1SinglePoly D hD) + fun _ => constVal) + (fun _ => constVal) := by
        funext y; simp only [Pi.add_apply, add_assoc, z2_add_self, add_zero]
      rw [heq]; exact Submodule.add_mem _ hpb (const_mem_polyLe constVal)
    exact s1SinglePoly_full_ess D hD u0 hu0_ex hdiff_mem

/-- **FLAGSHIP 7B (Full-`B₂` Transfer for `s1MultiDisjointTarget D r`):** -/
theorem s1MultiDisjointTarget_b2_nl_ge (D r : ℕ) (hD : 3 ≤ D) (hr : 1 ≤ r)
    (B : B2Circuit (r * (D + 3)) r) (hB : B.computes (s1MultiDisjointTarget D r hD)) :
    D + r ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  refine s1MultiDisjointTarget_mc_ge D r hD hr (b2Circuit_to_mcCircuit B) fun x => ?_
  rw [b2Circuit_to_mcCircuit_eval, hB x]

end S1MultiDisjointTarget

end RhoFloor.Frontier.Track43
