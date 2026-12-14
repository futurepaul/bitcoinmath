module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic
public import RhoFloor.Frontier.Track23
public import RhoFloor.Frontier.Track30
public import RhoFloor.Frontier.Track35
public import RhoFloor.Frontier.Track36
public import RhoFloor.Frontier.Track39

/-!
# Track 42 (Part I): Sharpened Single-Form `Λ³ ∧ Λ³ → Λ⁶` Rigidity (`14` & Exact `N = 10`),
  Multi-Form Cubic × Cubic Koszul Rigidity (`9 s² + 9 s + 2`), and Universal All-`s`
  Galois `6s` Obstruction Family

Self-contained Lean 4 formalization importing only Mathlib4 and the pure-Mathlib4
frontier modules `Track23`, `Track30`, `Track35`, `Track36`, and `Track39`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track42

open scoped BigOperators Matrix
open Module Submodule
open RhoFloor.Frontier.Track23
open RhoFloor.Frontier.Track30
open RhoFloor.Frontier.Track35
open RhoFloor.Frontier.Track36
open RhoFloor.Frontier.Track39

/-! ============================================================================
    SECTION 1 (FRONT A): SHARPENED SINGLE-FORM `Λ³ ∧ Λ³ → Λ⁶` RIGIDITY AT `14`
    (DOUBLE-CONTRACTION PROOF) & KERNEL-CERTIFIED MINIMAL RIGID `N = 10` FORM
    ============================================================================ -/

section FrontASharpSingleForm

lemma mod2_add_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (x : E) : x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [zmod2_add_self, zero_smul]

lemma orderEmbOfFin_eq_of_strictMono' {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k)
    (f : Fin k → Fin n) (hf : StrictMono f) (hmem : ∀ i, f i ∈ S) (i : Fin k) :
    S.orderEmbOfFin hS i = f i :=
  congrArg (fun φ : Fin k ↪o Fin n => φ i)
    (Finset.orderEmbOfFin_unique' hS (f := OrderEmbedding.ofStrictMono f hf) hmem).symm

lemma orderEmbOfFin_congr' {n k : ℕ} {S T : Finset (Fin n)} (hEq : S = T)
    (hS : S.card = k) (hT : T.card = k) (a : Fin k) :
    S.orderEmbOfFin hS a = T.orderEmbOfFin hT a := by
  subst hEq; rfl

/-- Helper: in `wedgeAlt (alt2ToAltForm A) B (Fin.cons w x)` (`A ∈ Λ²`, `B ∈ Λ³`), if `A(w, x_i) = 0`
for all `i : Fin 4`, then all terms pairing `w` inside `A` vanish, leaving `(A ∧ ι_w B)(x)`. -/
lemma wedgeAlt_alt2_alt3_cons_of_ker {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (A : Alt2FormOn E) (B : AltFormOn E 3) (w : E) (x : Fin 4 → E)
    (hAw : ∀ i : Fin 4, A.bilin w (x i) = 0) :
    wedgeAlt (alt2ToAltForm A) B (Fin.cons (α := fun _ => E) w x) =
      wedgeAlt (alt2ToAltForm A) (alt2ToAltForm (contractAlt3 B w)) x := by
  rw [wedgeAlt_apply, wedgeAlt_apply]
  let P5 := (Finset.univ : Finset (Fin 5)).powersetCard 2
  let P4 := (Finset.univ : Finset (Fin 4)).powersetCard 2
  let t5 : Finset (Fin 5) → ZMod 2 := fun S =>
    if h : S.card = 2 then
      (alt2ToAltForm A) (fun i => Fin.cons (α := fun _ => E) w x (S.orderEmbOfFin h i)) *
      B (fun j => Fin.cons (α := fun _ => E) w x
        (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3) h) j))
    else 0
  let t4 : Finset (Fin 4) → ZMod 2 := fun T =>
    if h : T.card = 2 then
      (alt2ToAltForm A) (fun i => x (T.orderEmbOfFin h i)) *
      (alt2ToAltForm (contractAlt3 B w))
        (fun j => x (Tᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 2) h) j))
    else 0
  have hL : (∑ S ∈ P5.attach,
      (alt2ToAltForm A) (fun i => Fin.cons (α := fun _ => E) w x
        (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) *
      B (fun j => Fin.cons (α := fun _ => E) w x
        (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3)
          (Finset.mem_powersetCard.mp S.2).2) j))) = ∑ S ∈ P5, t5 S := by
    conv_rhs => rw [← Finset.sum_attach]
    exact Finset.sum_congr rfl fun S _ => by simp only [t5, (Finset.mem_powersetCard.mp S.2).2, ↓reduceDIte]
  have hR : (∑ T ∈ P4.attach,
      (alt2ToAltForm A) (fun i => x (T.1.orderEmbOfFin (Finset.mem_powersetCard.mp T.2).2 i)) *
      (alt2ToAltForm (contractAlt3 B w))
        (fun j => x (T.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 2)
          (Finset.mem_powersetCard.mp T.2).2) j))) = ∑ T ∈ P4, t4 T := by
    conv_rhs => rw [← Finset.sum_attach]
    exact Finset.sum_congr rfl fun T _ => by simp only [t4, (Finset.mem_powersetCard.mp T.2).2, ↓reduceDIte]
  rw [hL, hR]
  have hsplit : P5 = P5.filter (fun S => (0 : Fin 5) ∈ S) ∪ P5.filter (fun S => (0 : Fin 5) ∉ S) := by
    ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (P5.filter fun S => (0 : Fin 5) ∈ S) (P5.filter fun S => (0 : Fin 5) ∉ S) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hsplit, Finset.sum_union hdisj]
  have hzero_in : ∑ S ∈ P5.filter (fun S => (0 : Fin 5) ∈ S), t5 S = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    have hSc : S.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have h0S : (0 : Fin 5) ∈ S := (Finset.mem_filter.mp hS).2
    simp only [t5, hSc, ↓reduceDIte]
    have h0eq : S.orderEmbOfFin hSc 0 = 0 := by
      have hle : S.orderEmbOfFin hSc 0 ≤ 0 := by
        have h0r : (0 : Fin 5) ∈ Set.range (S.orderEmbOfFin hSc) :=
          (Finset.range_orderEmbOfFin S hSc).symm ▸ Finset.mem_coe.mpr h0S
        obtain ⟨k, hk⟩ := h0r
        calc S.orderEmbOfFin hSc 0 ≤ S.orderEmbOfFin hSc k := (S.orderEmbOfFin hSc).monotone (Fin.zero_le k)
          _ = 0 := hk
      exact le_antisymm hle (Fin.zero_le _)
    have h1ne : S.orderEmbOfFin hSc 1 ≠ 0 := by
      intro h1
      have hlt : S.orderEmbOfFin hSc 0 < S.orderEmbOfFin hSc 1 := (S.orderEmbOfFin hSc).strictMono (by decide)
      rw [h0eq, h1] at hlt; exact lt_irrefl 0 hlt
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero h1ne
    change A.bilin (Fin.cons (α := fun _ => E) w x (S.orderEmbOfFin hSc 0))
        (Fin.cons (α := fun _ => E) w x (S.orderEmbOfFin hSc 1)) * _ = 0
    rw [h0eq, ← hj, Fin.cons_zero, Fin.cons_succ, hAw j, zero_mul]
  rw [hzero_in, zero_add]
  have hse : ∀ a : Fin 4, Fin.succEmb 4 a = a.succ := fun _ => rfl
  have hnotmem : ∀ T : Finset (Fin 4), (0 : Fin 5) ∉ T.map (Fin.succEmb 4) := fun T h => by
    rcases Finset.mem_map.mp h with ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
  symm
  refine Finset.sum_bij (fun T _ => T.map (Fin.succEmb 4))
    (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_map, (Finset.mem_powersetCard.mp hT).2]⟩, hnotmem T⟩)
    (fun T₁ _ T₂ _ hEq => by
      ext j; have := congrArg (fun S => j.succ ∈ S) hEq
      simp only [Finset.mem_map, hse, Fin.succ_inj, exists_eq_right] at this
      exact eq_iff_iff.mp this)
    (fun S hS => by
      let T := Finset.univ.filter fun j : Fin 4 => j.succ ∈ S
      have hST : T.map (Fin.succEmb 4) = S := by
        ext i; refine Fin.cases ?_ (fun j => ?_) i
        · exact iff_of_false (hnotmem T) (Finset.mem_filter.mp hS).2
        · simp only [Finset.mem_map, hse, Fin.succ_inj, exists_eq_right, T, Finset.mem_filter,
            Finset.mem_univ, true_and]
      have hTc : T.card = 2 := by
        have h1 := congrArg Finset.card hST
        rw [Finset.card_map, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2] at h1
        exact h1
      exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩, hST⟩)
    (fun T hT => by
      have hTc : T.card = 2 := (Finset.mem_powersetCard.mp hT).2
      have hM : (T.map (Fin.succEmb 4)).card = 2 := by rw [Finset.card_map, hTc]
      have hTcc : Tᶜ.card = 2 := card_compl_of_card_eq (p := 2) (q := 2) hTc
      have hcompl : (T.map (Fin.succEmb 4))ᶜ = insert (0 : Fin 5) (Tᶜ.map (Fin.succEmb 4)) := by
        ext i; refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Finset.mem_compl, Finset.mem_insert, true_or, iff_true]; exact hnotmem T
        · simp only [Finset.mem_compl, Finset.mem_map, hse, Fin.succ_inj, exists_eq_right,
            Finset.mem_insert, Fin.succ_ne_zero, false_or]
      have hI : (insert (0 : Fin 5) (Tᶜ.map (Fin.succEmb 4))).card = 3 := by
        rw [Finset.card_insert_of_notMem (hnotmem Tᶜ), Finset.card_map, hTcc]
      simp only [t4, t5, hTc, hM, ↓reduceDIte]
      congr 1
      · refine congrArg (alt2ToAltForm A) (funext fun i => ?_)
        have hmono : StrictMono (Fin.succ ∘ T.orderEmbOfFin hTc) :=
          fun _ _ h => Fin.succ_lt_succ_iff.mpr ((T.orderEmbOfFin hTc).strictMono h)
        have hmem : ∀ r, (Fin.succ ∘ T.orderEmbOfFin hTc) r ∈ T.map (Fin.succEmb 4) :=
          fun r => Finset.mem_map.mpr ⟨_, T.orderEmbOfFin_mem hTc r, rfl⟩
        rw [orderEmbOfFin_eq_of_strictMono' hM _ hmono hmem i]; rfl
      · let fEmb : Fin 3 → Fin 5 := Fin.cons 0 (Fin.succ ∘ Tᶜ.orderEmbOfFin hTcc)
        have hfMono : StrictMono fEmb := fun a b hab => by
          fin_cases a <;> fin_cases b <;>
            first | exact absurd hab (by decide) | exact Fin.succ_pos _
                  | exact Fin.succ_lt_succ_iff.mpr ((Tᶜ.orderEmbOfFin hTcc).strictMono (by decide))
        have hmem : ∀ r : Fin 3, fEmb r ∈ insert (0 : Fin 5) (Tᶜ.map (Fin.succEmb 4)) := fun r =>
          Fin.cases (Finset.mem_insert_self _ _)
            (fun r' => Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, Tᶜ.orderEmbOfFin_mem hTcc r', rfl⟩)) r
        have harg : (fun j : Fin 3 => Fin.cons (α := fun _ => E) w x
            ((T.map (Fin.succEmb 4))ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3) hM) j)) =
            ![w, x (Tᶜ.orderEmbOfFin hTcc 0), x (Tᶜ.orderEmbOfFin hTcc 1)] := by
          funext j
          rw [orderEmbOfFin_congr' hcompl (card_compl_of_card_eq (p := 2) (q := 3) hM) hI j,
              orderEmbOfFin_eq_of_strictMono' hI fEmb hfMono hmem j]
          fin_cases j <;> rfl
        rw [harg]; rfl)

/-- Commutativity of `wedgeAlt` on two alternating 2-forms over `𝔽₂`. -/
lemma wedgeAlt_alt2_comm {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (A B : Alt2FormOn E) :
    wedgeAlt (alt2ToAltForm A) (alt2ToAltForm B) =
      wedgeAlt (alt2ToAltForm B) (alt2ToAltForm A) := by
  ext v
  rw [wedgeAlt_apply, wedgeAlt_apply]
  let P4 := (Finset.univ : Finset (Fin 4)).powersetCard 2
  have hL : (∑ S ∈ P4.attach,
      (alt2ToAltForm A) (fun i => v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) *
      (alt2ToAltForm B) (fun j => v (S.1ᶜ.orderEmbOfFin
        (card_compl_of_card_eq (p := 2) (q := 2) (Finset.mem_powersetCard.mp S.2).2) j))) =
      ∑ S ∈ P4, if h : S.card = 2 then
        (alt2ToAltForm A) (fun i => v (S.orderEmbOfFin h i)) *
        (alt2ToAltForm B) (fun j => v (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 2) h) j))
      else 0 := by
    conv_rhs => rw [← Finset.sum_attach]
    exact Finset.sum_congr rfl fun S _ => by simp only [(Finset.mem_powersetCard.mp S.2).2, ↓reduceDIte]
  have hR : (∑ S ∈ P4.attach,
      (alt2ToAltForm B) (fun i => v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) *
      (alt2ToAltForm A) (fun j => v (S.1ᶜ.orderEmbOfFin
        (card_compl_of_card_eq (p := 2) (q := 2) (Finset.mem_powersetCard.mp S.2).2) j))) =
      ∑ S ∈ P4, if h : S.card = 2 then
        (alt2ToAltForm B) (fun i => v (S.orderEmbOfFin h i)) *
        (alt2ToAltForm A) (fun j => v (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 2) h) j))
      else 0 := by
    conv_rhs => rw [← Finset.sum_attach]
    exact Finset.sum_congr rfl fun S _ => by simp only [(Finset.mem_powersetCard.mp S.2).2, ↓reduceDIte]
  rw [hL, hR]
  refine Finset.sum_bij (fun S _ => Sᶜ)
    (fun S hS => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      card_compl_of_card_eq (p := 2) (q := 2) (Finset.mem_powersetCard.mp hS).2⟩)
    (fun S₁ _ S₂ _ h => compl_injective h)
    (fun S hS => ⟨Sᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      card_compl_of_card_eq (p := 2) (q := 2) (Finset.mem_powersetCard.mp hS).2⟩, compl_compl S⟩)
    (fun S hS => by
      have hSc : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
      have hScc : Sᶜ.card = 2 := card_compl_of_card_eq (p := 2) (q := 2) hSc
      simp only [hSc, hScc, ↓reduceDIte]
      rw [mul_comm]
      congr 1
      refine congrArg (alt2ToAltForm A) (funext fun j => congrArg v
        (orderEmbOfFin_congr' (compl_compl S).symm hSc (card_compl_of_card_eq (p := 2) (q := 2) hScc) j)))

/-- **Double-Contraction Degree-4 Identity for `(3, 3)` Syzygies:**
If `τ ∧ u = 0` in `Λ⁶(E)`, then for any `v, w : E`, on the subspace
`H = ker(ι_w ι_v τ) ∩ ker(ι_w ι_v u)` (`codim ≤ 2`), the contracted 2-forms satisfy the
2-form Koszul syzygy `(ι_v τ)|_H ∧ (ι_w u)|_H + (ι_w τ)|_H ∧ (ι_v u)|_H = 0` in `Λ⁴(H)`. -/
lemma contractAlt3_double_wedge33_eq_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (τ u : AltFormOn E 3) (h0 : wedgeAlt τ u = 0) (v w : E)
    (H : Submodule (ZMod 2) E)
    (hHτ : ∀ x : H, (contractAlt3 τ v).bilin w x.1 = 0)
    (hHu : ∀ x : H, (contractAlt3 u v).bilin w x.1 = 0) :
    wedgeAlt (alt2ToAltForm ((contractAlt3 τ v).restrict H))
             (alt2ToAltForm ((contractAlt3 u w).restrict H)) +
    wedgeAlt (alt2ToAltForm ((contractAlt3 τ w).restrict H))
             (alt2ToAltForm ((contractAlt3 u v).restrict H)) = 0 := by
  have h5 := contractAlt3_wedge33_eq_zero τ u h0 v
  ext x
  have hev : (wedgeAlt (alt2ToAltForm (contractAlt3 τ v)) u +
      wedgeAlt (alt2ToAltForm (contractAlt3 u v)) τ) (Fin.cons (α := fun _ => E) w (fun i => (x i).1)) = 0 :=
    congrArg (fun f : AltFormOn E 5 => f (Fin.cons (α := fun _ => E) w (fun i => (x i).1))) h5
  simp only [add_apply] at hev
  rw [wedgeAlt_alt2_alt3_cons_of_ker (contractAlt3 τ v) u w (fun i => (x i).1) (fun i => hHτ (x i)),
      wedgeAlt_alt2_alt3_cons_of_ker (contractAlt3 u v) τ w (fun i => (x i).1) (fun i => hHu (x i)),
      wedgeAlt_alt2_comm (contractAlt3 u v) (contractAlt3 τ w)] at hev
  have hres1 : wedgeAlt (alt2ToAltForm ((contractAlt3 τ v).restrict H))
      (alt2ToAltForm ((contractAlt3 u w).restrict H)) x =
      wedgeAlt (alt2ToAltForm (contractAlt3 τ v)) (alt2ToAltForm (contractAlt3 u w)) (fun i => (x i).1) := by
    have h := congrArg (fun f : AltFormOn H 4 => f x)
      (wedgeAlt_compLinearMap H.subtype (alt2ToAltForm (contractAlt3 τ v)) (alt2ToAltForm (contractAlt3 u w)))
    exact h.symm
  have hres2 : wedgeAlt (alt2ToAltForm ((contractAlt3 τ w).restrict H))
      (alt2ToAltForm ((contractAlt3 u v).restrict H)) x =
      wedgeAlt (alt2ToAltForm (contractAlt3 τ w)) (alt2ToAltForm (contractAlt3 u v)) (fun i => (x i).1) := by
    have h := congrArg (fun f : AltFormOn H 4 => f x)
      (wedgeAlt_compLinearMap H.subtype (alt2ToAltForm (contractAlt3 τ w)) (alt2ToAltForm (contractAlt3 u v)))
    exact h.symm
  simp only [add_apply, zero_apply]
  rw [hres1, hres2]; exact hev

/-- Helper: contracting an alternating 3-form is linear in the contraction vector. -/
lemma contractAlt3_add_vec {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (τ : AltFormOn E 3) (v₁ v₂ : E) :
    (contractAlt3 τ (v₁ + v₂)).bilin = (contractAlt3 τ v₁).bilin + (contractAlt3 τ v₂).bilin := by
  ext x y
  change τ ![v₁ + v₂, x, y] = τ ![v₁, x, y] + τ ![v₂, x, y]
  have h := τ.map_update_add ![v₁, x, y] 0 v₁ v₂
  have h1 : Function.update ![v₁, x, y] 0 (v₁ + v₂) = ![v₁ + v₂, x, y] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![v₁, x, y] 0 v₁ = ![v₁, x, y] := by ext i; fin_cases i <;> rfl
  have h3 : Function.update ![v₁, x, y] 0 v₂ = ![v₂, x, y] := by ext i; fin_cases i <;> rfl
  rw [h1, h2, h3] at h; exact h

lemma contractAlt3_smul_vec {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (τ : AltFormOn E 3) (c : ZMod 2) (v : E) :
    (contractAlt3 τ (c • v)).bilin = c • (contractAlt3 τ v).bilin := by
  ext x y
  change τ ![c • v, x, y] = c * τ ![v, x, y]
  have h := τ.map_update_smul ![v, x, y] 0 c v
  have h1 : Function.update ![v, x, y] 0 (c • v) = ![c • v, x, y] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![v, x, y] 0 v = ![v, x, y] := by ext i; fin_cases i <;> rfl
  rw [h1, h2] at h; exact h

lemma contractAlt3_zero_vec {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (τ : AltFormOn E 3) :
    (contractAlt3 τ 0).bilin = 0 := by
  have h := contractAlt3_smul_vec τ 0 0
  simpa using h

/-- Helper: contracting an alternating 3-form is linear in the 3-form. -/
lemma contractAlt3_sum_form {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {ι : Type*} (S : Finset ι) (f : ι → AltFormOn E 3) (v : E) :
    (contractAlt3 (∑ i ∈ S, f i) v).bilin = ∑ i ∈ S, (contractAlt3 (f i) v).bilin := by
  ext x y
  change (∑ i ∈ S, f i) ![v, x, y] = (∑ i ∈ S, (contractAlt3 (f i) v).bilin) x y
  rw [altFormOn_sum_apply]
  simp only [LinearMap.sum_apply]; rfl

lemma contractAlt3_smul_form {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (c : ZMod 2) (τ : AltFormOn E 3) (v : E) :
    (contractAlt3 (c • τ) v).bilin = c • (contractAlt3 τ v).bilin := by
  ext x y; rfl

/-- Helper: subadditivity of symplectic rank `finrank (range (B₁ + B₂)) ≤ finrank (range B₁) + finrank (range B₂)`. -/
lemma finrank_range_add_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) :
    finrank (ZMod 2) (LinearMap.range (B₁ + B₂)) ≤
      finrank (ZMod 2) (LinearMap.range B₁) + finrank (ZMod 2) (LinearMap.range B₂) := by
  have hle : LinearMap.range (B₁ + B₂) ≤ LinearMap.range B₁ ⊔ LinearMap.range B₂ := by
    rintro _ ⟨x, rfl⟩; exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range B₁) (LinearMap.range B₂)
  have hmono := Submodule.finrank_mono hle
  omega

/-- Helper: if a bilinear map vanishes on `H × H`, its rank is at most `2 * codim(H)`. -/
lemma finrank_range_le_two_mul_codim_of_restrict_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (H : Submodule (ZMod 2) E)
    (h0 : restrictBilin B H = 0) :
    finrank (ZMod 2) (LinearMap.range B) ≤ 2 * (finrank (ZMod 2) E - finrank (ZMod 2) H) := by
  have hdrop := finrank_range_restrict_ge B H
  rw [h0, LinearMap.range_zero, finrank_bot] at hdrop
  omega

/-- Helper: codimension of the common kernel of `k` linear functionals is at most `k`. -/
lemma codim_iInf_ker_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {k : ℕ} (f : Fin k → E →ₗ[ZMod 2] ZMod 2) :
    finrank (ZMod 2) E - finrank (ZMod 2) (⨅ i : Fin k, LinearMap.ker (f i) : Submodule (ZMod 2) E) ≤ k := by
  let φ : E →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun x i => f i x
      map_add' := fun x y => funext fun i => map_add (f i) x y
      map_smul' := fun c x => funext fun i => map_smul (f i) c x }
  have hker : LinearMap.ker φ = ⨅ i : Fin k, LinearMap.ker (f i) := by
    ext x; simp [φ, Submodule.mem_iInf, funext_iff]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker] at hrn
  have hrg : finrank (ZMod 2) (LinearMap.range φ) ≤ k := by
    have := Submodule.finrank_le (LinearMap.range φ); rwa [Module.finrank_fin_fun] at this
  omega

/-- **FRONT A HEADLINE — Sharpened Single-Form Cubic × Cubic Contraction-Rank Rigidity (`14`, down from Track 39's `22`!):**
On ANY finite-dimensional `𝔽₂`-space `E`, if a nonzero 3-form `τ ∈ Λ³(E)` satisfies
`∀ v ≠ 0, 14 ≤ sympRank(ι_v τ)`, then EVERY degree-6 syzygy `τ ∧ u = 0` (`u ∈ Λ³(E)`) is
100% Koszul-trivial (`u = 0 ∨ u = τ`), hence `finrank (ker (τ ∧ ·)) = 1`!

Proof via the Double-Contraction Miracle: contracting `τ ∧ u = 0` at linearly independent `(v, w)`
and restricting to `H = ker(ι_w ι_v τ) ∩ ker(ι_w ι_v u)` (`codim ≤ 2`) yields an `s = 2, k = 2`
symplectic Koszul syzygy `(ι_v τ)|_H ∧ (ι_w u)|_H + (ι_w τ)|_H ∧ (ι_v u)|_H = 0` at exact
threshold `14 - 4 = 10 = 2 · 2 · 2 + 2`, completely eliminating any low-rank case split! -/
theorem cubic_wedge_cubic_koszul_rigidity_14 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (τ : AltFormOn E 3) (hτ : τ ≠ 0)
    (hrk : ∀ v : E, v ≠ 0 → 14 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin)) :
    (∀ u : AltFormOn E 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
    finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 := by
  have : FiniteDimensional (ZMod 2) (AltFormOn E 3) := finiteDimensional_altFormOn 3
  have hE_ge : 14 ≤ finrank (ZMod 2) E := by
    have hEne : ∃ v : E, v ≠ 0 := by
      by_contra h0; push Not at h0
      exact hτ (by ext w; have hw : w = ![0, w 1, w 2] := by ext i; fin_cases i; exact h0 (w 0); rfl; rfl
                   rw [hw]; exact LinearMap.congr_fun (LinearMap.congr_fun (contractAlt3_zero_vec τ) (w 1)) (w 2))
    obtain ⟨v₀, hv₀⟩ := hEne
    have h1 := hrk v₀ hv₀
    have h2 := LinearMap.finrank_range_add_finrank_ker (contractAlt3 τ v₀).bilin
    omega
  have hmain : ∀ u : AltFormOn E 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ := fun u hu => by
    -- Step 1: For any linearly independent (v, w), double contraction on H (codim ≤ 2) gives b, c ∈ 𝔽₂
    have hpair : ∀ (v w : E), v ≠ 0 → w ≠ 0 → w ≠ v →
        ∃ (b c : ZMod 2),
          let H : Submodule (ZMod 2) E :=
            LinearMap.ker ((contractAlt3 τ v).bilin w) ⊓ LinearMap.ker ((contractAlt3 u v).bilin w)
          restrictBilin ((contractAlt3 u v).bilin + b • (contractAlt3 τ v).bilin + c • (contractAlt3 τ w).bilin) H = 0 := by
      intro v w hv hw hwv
      let H : Submodule (ZMod 2) E :=
        LinearMap.ker ((contractAlt3 τ v).bilin w) ⊓ LinearMap.ker ((contractAlt3 u v).bilin w)
      have hH_eq : H = ⨅ i : Fin 2, LinearMap.ker (![(contractAlt3 τ v).bilin w, (contractAlt3 u v).bilin w] i) := by
        ext x; simp [H, Submodule.mem_iInf, Fin.forall_fin_two]
      have hH_cod : finrank (ZMod 2) E - finrank (ZMod 2) H ≤ 2 := by
        rw [hH_eq]; exact codim_iInf_ker_le ![(contractAlt3 τ v).bilin w, (contractAlt3 u v).bilin w]
      let ωH : Fin 2 → Alt2FormOn H := ![(contractAlt3 τ v).restrict H, (contractAlt3 τ w).restrict H]
      let ηH : Fin 2 → AltFormOn H 2 :=
        ![alt2ToAltForm ((contractAlt3 u w).restrict H), alt2ToAltForm ((contractAlt3 u v).restrict H)]
      have hsyz : ∑ i : Fin 2, wedgeAlt (alt2ToAltForm (ωH i)) (ηH i) = 0 := by
        rw [Fin.sum_univ_two]
        exact contractAlt3_double_wedge33_eq_zero τ u hu v w H (fun x => x.2.1) (fun x => x.2.2)
      have hrkH : ∀ c : Fin 2 → ZMod 2, c ≠ 0 →
          2 * 2 * 2 + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin 2, c i • (ωH i).bilin)) := by
        intro c hc
        have hvec_ne : c 0 • v + c 1 • w ≠ 0 := by
          rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;> rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
          · exact absurd (funext fun i => by fin_cases i <;> assumption) hc
          · simpa [h0, h1] using hw
          · simpa [h0, h1] using hv
          · simp only [h0, h1, one_smul]
            intro hsum
            exact hwv (by
              calc w = (v + w) + v := by rw [add_comm v w, add_assoc, mod2_add_self, add_zero]
                _ = v := by rw [hsum, zero_add])
        have hsum_eq : (∑ i : Fin 2, c i • (ωH i).bilin) =
            restrictBilin (contractAlt3 τ (c 0 • v + c 1 • w)).bilin H := by
          rw [Fin.sum_univ_two, contractAlt3_add_vec, contractAlt3_smul_vec, contractAlt3_smul_vec]
          ext x y; rfl
        rw [hsum_eq]
        have hdrop := finrank_range_restrict_ge (contractAlt3 τ (c 0 • v + c 1 • w)).bilin H
        have h14 := hrk (c 0 • v + c 1 • w) hvec_ne
        omega
      obtain ⟨A, _, hA⟩ := (exterior_kform_koszul_rigidity_all_s_k (s := 2) (k := 2) (by omega) (by omega)
        ωH hrkH ηH hsyz).2 (le_refl 2)
      let b : ZMod 2 := A 1 0 Fin.elim0
      let c : ZMod 2 := A 1 1 Fin.elim0
      refine ⟨b, c, ?_⟩
      ext x y
      have h1 := congrArg (fun f : AltFormOn H 2 => f ![x, y]) (hA 1)
      have hP0 : (Finset.univ : Finset (Fin 2)).powersetCard 0 = {∅} := by decide
      have hE0 : ((Finset.univ : Finset (Fin 2)).powersetCard 0).attach = {⟨∅, by simp [hP0]⟩} := by
        ext ⟨S, hS⟩; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Finset.mem_singleton.mp (hP0 ▸ hS)
      have hev0 : ∀ (M : AltFormOn H 0) (B : Alt2FormOn H),
          wedgeAlt M (alt2ToAltForm B) ![x, y] = M Fin.elim0 * B.bilin x y := fun M B => by
        rw [wedgeAlt_apply, hE0, Finset.sum_singleton]
        have hf0 : (fun a : Fin 0 => ![x, y] ((∅ : Finset (Fin 2)).orderEmbOfFin Finset.card_empty a)) = Fin.elim0 :=
          funext fun a => Fin.elim0 a
        have hf2 : (fun b : Fin 2 => ![x, y] ((∅ : Finset (Fin 2))ᶜ.orderEmbOfFin
            (card_compl_of_card_eq (p := 0) (q := 2) Finset.card_empty) b)) = ![x, y] :=
          funext fun j => by
            have h0c := orderEmbOfFin_eq_of_strictMono'
              (card_compl_of_card_eq (p := 0) (q := 2) Finset.card_empty) id strictMono_id (fun _ => by simp) j
            rw [h0c]; rfl
        rw [hf0, hf2]; rfl
      simp only [AlternatingMap.domDomCongr_apply, Fin.sum_univ_two, add_apply] at h1
      have harg_eq : (![x, y] ∘ finCongr rfl) = ![x, y] := rfl
      rw [harg_eq, hev0 (A 1 0) (ωH 0), hev0 (A 1 1) (ωH 1)] at h1
      change (contractAlt3 u v).bilin x.1 y.1 + b * (contractAlt3 τ v).bilin x.1 y.1 +
        c * (contractAlt3 τ w).bilin x.1 y.1 = 0
      change (contractAlt3 u v).bilin x.1 y.1 =
        b * (contractAlt3 τ v).bilin x.1 y.1 + c * (contractAlt3 τ w).bilin x.1 y.1 at h1
      rw [h1]
      have hadd2 : ∀ p q : ZMod 2, p + q + p + q = 0 := fun p q => by
        have hp : p + p = 0 := zmod2_add_self p
        have hq : q + q = 0 := zmod2_add_self q
        calc p + q + p + q = (p + p) + (q + q) := by ring
          _ = 0 := by rw [hp, hq, add_zero]
      have := hadd2 (b * (contractAlt3 τ v).bilin x.1 y.1) (c * (contractAlt3 τ w).bilin x.1 y.1)
      simpa [add_assoc] using this
    -- Step 2: For any v ≠ 0, kill c and prove ι_v u = b(v) • ι_v τ identically!
    have hloc : ∀ v : E, (contractAlt3 u v).bilin = 0 ∨ (contractAlt3 u v).bilin = (contractAlt3 τ v).bilin := by
      intro v
      by_cases hv : v = 0
      · subst hv; left; exact contractAlt3_zero_vec u
      · -- Helper: if v, w₁, w₂ are linearly independent (w₁ ≠ 0, w₁ ≠ v, w₂ ∉ {0, v, w₁, v + w₁}),
        -- their pair coefficients satisfy b₁ = b₂ ∧ c₁ = 0 ∧ c₂ = 0!
        have hkill : ∀ (w₁ w₂ : E) (b₁ c₁ b₂ c₂ : ZMod 2),
            w₁ ≠ 0 → w₁ ≠ v → w₂ ≠ 0 → w₂ ≠ v → w₂ ≠ w₁ → w₂ ≠ v + w₁ →
            restrictBilin ((contractAlt3 u v).bilin + b₁ • (contractAlt3 τ v).bilin + c₁ • (contractAlt3 τ w₁).bilin)
              (LinearMap.ker ((contractAlt3 τ v).bilin w₁) ⊓ LinearMap.ker ((contractAlt3 u v).bilin w₁)) = 0 →
            restrictBilin ((contractAlt3 u v).bilin + b₂ • (contractAlt3 τ v).bilin + c₂ • (contractAlt3 τ w₂).bilin)
              (LinearMap.ker ((contractAlt3 τ v).bilin w₂) ⊓ LinearMap.ker ((contractAlt3 u v).bilin w₂)) = 0 →
            b₁ = b₂ ∧ c₁ = 0 ∧ c₂ = 0 := by
          intro w₁ w₂ b₁ c₁ b₂ c₂ hw₁0 hw₁v hw₂0 hw₂v hw₂1 hw₂s hr1 hr2
          have hcod1 : finrank (ZMod 2) E - finrank (ZMod 2)
              (LinearMap.ker ((contractAlt3 τ v).bilin w₁) ⊓ LinearMap.ker ((contractAlt3 u v).bilin w₁) : Submodule (ZMod 2) E) ≤ 2 := by
            rw [show (LinearMap.ker ((contractAlt3 τ v).bilin w₁) ⊓ LinearMap.ker ((contractAlt3 u v).bilin w₁)) =
              ⨅ i : Fin 2, LinearMap.ker (![(contractAlt3 τ v).bilin w₁, (contractAlt3 u v).bilin w₁] i) by
              ext x; simp [Submodule.mem_iInf, Fin.forall_fin_two]]
            exact codim_iInf_ker_le _
          have hcod2 : finrank (ZMod 2) E - finrank (ZMod 2)
              (LinearMap.ker ((contractAlt3 τ v).bilin w₂) ⊓ LinearMap.ker ((contractAlt3 u v).bilin w₂) : Submodule (ZMod 2) E) ≤ 2 := by
            rw [show (LinearMap.ker ((contractAlt3 τ v).bilin w₂) ⊓ LinearMap.ker ((contractAlt3 u v).bilin w₂)) =
              ⨅ i : Fin 2, LinearMap.ker (![(contractAlt3 τ v).bilin w₂, (contractAlt3 u v).bilin w₂] i) by
              ext x; simp [Submodule.mem_iInf, Fin.forall_fin_two]]
            exact codim_iInf_ker_le _
          have hrk1 : finrank (ZMod 2) (LinearMap.range ((contractAlt3 u v).bilin + b₁ • (contractAlt3 τ v).bilin +
              c₁ • (contractAlt3 τ w₁).bilin)) ≤ 4 :=
            le_trans (finrank_range_le_two_mul_codim_of_restrict_zero _ _ hr1) (by omega)
          have hrk2 : finrank (ZMod 2) (LinearMap.range ((contractAlt3 u v).bilin + b₂ • (contractAlt3 τ v).bilin +
              c₂ • (contractAlt3 τ w₂).bilin)) ≤ 4 :=
            le_trans (finrank_range_le_two_mul_codim_of_restrict_zero _ _ hr2) (by omega)
          have hsum_bilin : ((contractAlt3 u v).bilin + b₁ • (contractAlt3 τ v).bilin + c₁ • (contractAlt3 τ w₁).bilin) +
              ((contractAlt3 u v).bilin + b₂ • (contractAlt3 τ v).bilin + c₂ • (contractAlt3 τ w₂).bilin) =
              (contractAlt3 τ ((b₁ + b₂) • v + c₁ • w₁ + c₂ • w₂)).bilin := by
            rw [contractAlt3_add_vec, contractAlt3_add_vec, contractAlt3_smul_vec, contractAlt3_smul_vec,
                contractAlt3_smul_vec]
            ext x y
            simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            have hz : (contractAlt3 u v).bilin x y + (contractAlt3 u v).bilin x y = 0 := zmod2_add_self _
            calc ((contractAlt3 u v).bilin x y + b₁ * (contractAlt3 τ v).bilin x y + c₁ * (contractAlt3 τ w₁).bilin x y) +
                 ((contractAlt3 u v).bilin x y + b₂ * (contractAlt3 τ v).bilin x y + c₂ * (contractAlt3 τ w₂).bilin x y)
                = ((contractAlt3 u v).bilin x y + (contractAlt3 u v).bilin x y) +
                  ((b₁ + b₂) * (contractAlt3 τ v).bilin x y + c₁ * (contractAlt3 τ w₁).bilin x y +
                   c₂ * (contractAlt3 τ w₂).bilin x y) := by ring
              _ = _ := by rw [hz, zero_add]
          have hvec0 : (b₁ + b₂) • v + c₁ • w₁ + c₂ • w₂ = 0 := by
            by_contra hne
            have h14 := hrk _ hne
            have h8 := finrank_range_add_le
              ((contractAlt3 u v).bilin + b₁ • (contractAlt3 τ v).bilin + c₁ • (contractAlt3 τ w₁).bilin)
              ((contractAlt3 u v).bilin + b₂ • (contractAlt3 τ v).bilin + c₂ • (contractAlt3 τ w₂).bilin)
            rw [hsum_bilin] at h8; omega
          have hz_eq : ∀ a b : ZMod 2, a + b = 0 → a = b := fun a b h => by
            calc a = (a + b) + b := by rw [add_assoc, zmod2_add_self, add_zero]
              _ = b := by rw [h, zero_add]
          rcases zmod2_eq_zero_or_one (b₁ + b₂) with hbb | hbb <;>
            rcases zmod2_eq_zero_or_one c₁ with hc1 | hc1 <;>
            rcases zmod2_eq_zero_or_one c₂ with hc2 | hc2
          · exact ⟨hz_eq b₁ b₂ hbb, hc1, hc2⟩
          · simp only [hbb, hc1, hc2, zero_smul, one_smul, zero_add] at hvec0; exact absurd hvec0 hw₂0
          · simp only [hbb, hc1, hc2, zero_smul, one_smul, zero_add, add_zero] at hvec0; exact absurd hvec0 hw₁0
          · simp only [hbb, hc1, hc2, zero_smul, one_smul, zero_add] at hvec0
            exact absurd (by calc w₂ = (w₁ + w₂) + w₁ := by rw [add_comm w₁ w₂, add_assoc, mod2_add_self, add_zero]
                              _ = w₁ := by rw [hvec0, zero_add]) hw₂1
          · simp only [hbb, hc1, hc2, zero_smul, one_smul, add_zero] at hvec0; exact absurd hvec0 hv
          · simp only [hbb, hc1, hc2, zero_smul, one_smul, add_zero] at hvec0
            exact absurd (by calc w₂ = (v + w₂) + v := by rw [add_comm v w₂, add_assoc, mod2_add_self, add_zero]
                              _ = v := by rw [hvec0, zero_add]) hw₂v
          · simp only [hbb, hc1, hc2, zero_smul, one_smul, add_zero] at hvec0
            exact absurd (by calc w₁ = (v + w₁) + v := by rw [add_comm v w₁, add_assoc, mod2_add_self, add_zero]
                              _ = v := by rw [hvec0, zero_add]) hw₁v
          · simp only [hbb, hc1, hc2, one_smul] at hvec0
            exact absurd (by calc w₂ = ((v + w₁) + w₂) + (v + w₁) := by
                                    rw [add_comm (v + w₁) w₂, add_assoc, mod2_add_self, add_zero]
                              _ = v + w₁ := by rw [hvec0, zero_add]) hw₂s
        -- Pick two vectors w₀, w₁ making (v, w₀, w₁) linearly independent
        have hex_w0 : ∃ w₀ : E, w₀ ∉ Submodule.span (ZMod 2) ({v} : Set E) := by
          by_contra hall; push Not at hall
          have htop : Submodule.span (ZMod 2) ({v} : Set E) = ⊤ := eq_top_iff.mpr fun x _ => hall x
          have h1 : finrank (ZMod 2) (Submodule.span (ZMod 2) ({v} : Set E)) = 1 := finrank_span_singleton hv
          rw [htop, finrank_top] at h1; omega
        obtain ⟨w₀, hw₀⟩ := hex_w0
        have hw₀0 : w₀ ≠ 0 := fun h0 => hw₀ (h0 ▸ Submodule.zero_mem _)
        have hw₀v : w₀ ≠ v := fun h1 => hw₀ (h1 ▸ Submodule.subset_span rfl)
        have hex_w1 : ∃ w₁ : E, w₁ ∉ Submodule.span (ZMod 2) ({v, w₀} : Set E) := by
          by_contra hall; push Not at hall
          have htop : Submodule.span (ZMod 2) (Set.range ![v, w₀]) = ⊤ := eq_top_iff.mpr fun x _ => by
            have hsr : ({v, w₀} : Set E) = Set.range ![v, w₀] := by
              ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
                Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
            rw [← hsr]; exact hall x
          have h1 : finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ![v, w₀])) ≤ 2 :=
            finrank_span_range_le_card ![v, w₀]
          rw [htop, finrank_top] at h1; omega
        obtain ⟨w₁, hw₁⟩ := hex_w1
        have hw₁_not : w₁ ≠ 0 ∧ w₁ ≠ v ∧ w₁ ≠ w₀ ∧ w₁ ≠ v + w₀ :=
          ⟨fun h => hw₁ (h ▸ Submodule.zero_mem _),
           fun h => hw₁ (h ▸ Submodule.subset_span (by simp)),
           fun h => hw₁ (h ▸ Submodule.subset_span (by simp)),
           fun h => hw₁ (h ▸ Submodule.add_mem _ (Submodule.subset_span (by simp))
             (Submodule.subset_span (by simp)))⟩
        obtain ⟨b₀, c₀, hr0⟩ := hpair v w₀ hv hw₀0 hw₀v
        obtain ⟨b₁, c₁, hr1⟩ := hpair v w₁ hv hw₁_not.1 hw₁_not.2.1
        obtain ⟨hb01, hc0, hc1⟩ := hkill w₀ w₁ b₀ c₀ b₁ c₁ hw₀0 hw₀v hw₁_not.1 hw₁_not.2.1 hw₁_not.2.2.1 hw₁_not.2.2.2 hr0 hr1
        -- Now for EVERY w ∉ {0, v}, restrictBilin (η_v + b₀ ω_v) H_{v,w} = 0!
        have hall_w : ∀ w : E, w ≠ 0 → w ≠ v →
            restrictBilin ((contractAlt3 u v).bilin + b₀ • (contractAlt3 τ v).bilin)
              (LinearMap.ker ((contractAlt3 τ v).bilin w) ⊓ LinearMap.ker ((contractAlt3 u v).bilin w)) = 0 := by
          intro w hw0 hwv
          obtain ⟨bw, cw, hrw⟩ := hpair v w hv hw0 hwv
          have hbc : bw = b₀ ∧ cw = 0 := by
            by_cases hspan : w = w₀ ∨ w = v + w₀
            · have hw1_ne : w₁ ≠ w ∧ w₁ ≠ v + w := by
                rcases hspan with rfl | rfl
                · exact ⟨hw₁_not.2.2.1, hw₁_not.2.2.2⟩
                · refine ⟨hw₁_not.2.2.2, ?_⟩
                  have hvv : v + (v + w₀) = w₀ := by rw [← add_assoc, mod2_add_self, zero_add]
                  rw [hvv]; exact hw₁_not.2.2.1
              obtain ⟨hb, hc, _⟩ := hkill w w₁ bw cw b₁ c₁ hw0 hwv hw₁_not.1 hw₁_not.2.1 hw1_ne.1 hw1_ne.2 hrw hr1
              exact ⟨hb.trans hb01.symm, hc⟩
            · push Not at hspan
              obtain ⟨hb, _, hc⟩ := hkill w₀ w b₀ c₀ bw cw hw₀0 hw₀v hw0 hwv hspan.1 hspan.2 hr0 hrw
              exact ⟨hb.symm, hc⟩
          simpa [hbc.1, hbc.2] using hrw
        -- Step 3: For arbitrary x, y : E, pick w ∉ {0, v} in ker of 4 functionals!
        have hEq_b0 : (contractAlt3 u v).bilin = b₀ • (contractAlt3 τ v).bilin := by
          ext x y
          let f4 : Fin 4 → E →ₗ[ZMod 2] ZMod 2 :=
            ![{ toFun := fun w => τ ![v, w, x]
                map_add' := fun w₁ w₂ => by
                  have h := τ.map_update_add ![v, w₁, x] 1 w₁ w₂
                  have h1 : Function.update ![v, w₁, x] 1 (w₁ + w₂) = ![v, w₁ + w₂, x] := by ext i; fin_cases i <;> rfl
                  have h2 : Function.update ![v, w₁, x] 1 w₁ = ![v, w₁, x] := by ext i; fin_cases i <;> rfl
                  have h3 : Function.update ![v, w₁, x] 1 w₂ = ![v, w₂, x] := by ext i; fin_cases i <;> rfl
                  rw [h1, h2, h3] at h; exact h
                map_smul' := fun c w => by
                  have h := τ.map_update_smul ![v, w, x] 1 c w
                  have h1 : Function.update ![v, w, x] 1 (c • w) = ![v, c • w, x] := by ext i; fin_cases i <;> rfl
                  have h2 : Function.update ![v, w, x] 1 w = ![v, w, x] := by ext i; fin_cases i <;> rfl
                  rw [h1, h2] at h; exact h },
              { toFun := fun w => u ![v, w, x]
                map_add' := fun w₁ w₂ => by
                  have h := u.map_update_add ![v, w₁, x] 1 w₁ w₂
                  have h1 : Function.update ![v, w₁, x] 1 (w₁ + w₂) = ![v, w₁ + w₂, x] := by ext i; fin_cases i <;> rfl
                  have h2 : Function.update ![v, w₁, x] 1 w₁ = ![v, w₁, x] := by ext i; fin_cases i <;> rfl
                  have h3 : Function.update ![v, w₁, x] 1 w₂ = ![v, w₂, x] := by ext i; fin_cases i <;> rfl
                  rw [h1, h2, h3] at h; exact h
                map_smul' := fun c w => by
                  have h := u.map_update_smul ![v, w, x] 1 c w
                  have h1 : Function.update ![v, w, x] 1 (c • w) = ![v, c • w, x] := by ext i; fin_cases i <;> rfl
                  have h2 : Function.update ![v, w, x] 1 w = ![v, w, x] := by ext i; fin_cases i <;> rfl
                  rw [h1, h2] at h; exact h },
              { toFun := fun w => τ ![v, w, y]
                map_add' := fun w₁ w₂ => by
                  have h := τ.map_update_add ![v, w₁, y] 1 w₁ w₂
                  have h1 : Function.update ![v, w₁, y] 1 (w₁ + w₂) = ![v, w₁ + w₂, y] := by ext i; fin_cases i <;> rfl
                  have h2 : Function.update ![v, w₁, y] 1 w₁ = ![v, w₁, y] := by ext i; fin_cases i <;> rfl
                  have h3 : Function.update ![v, w₁, y] 1 w₂ = ![v, w₂, y] := by ext i; fin_cases i <;> rfl
                  rw [h1, h2, h3] at h; exact h
                map_smul' := fun c w => by
                  have h := τ.map_update_smul ![v, w, y] 1 c w
                  have h1 : Function.update ![v, w, y] 1 (c • w) = ![v, c • w, y] := by ext i; fin_cases i <;> rfl
                  have h2 : Function.update ![v, w, y] 1 w = ![v, w, y] := by ext i; fin_cases i <;> rfl
                  rw [h1, h2] at h; exact h },
              { toFun := fun w => u ![v, w, y]
                map_add' := fun w₁ w₂ => by
                  have h := u.map_update_add ![v, w₁, y] 1 w₁ w₂
                  have h1 : Function.update ![v, w₁, y] 1 (w₁ + w₂) = ![v, w₁ + w₂, y] := by ext i; fin_cases i <;> rfl
                  have h2 : Function.update ![v, w₁, y] 1 w₁ = ![v, w₁, y] := by ext i; fin_cases i <;> rfl
                  have h3 : Function.update ![v, w₁, y] 1 w₂ = ![v, w₂, y] := by ext i; fin_cases i <;> rfl
                  rw [h1, h2, h3] at h; exact h
                map_smul' := fun c w => by
                  have h := u.map_update_smul ![v, w, y] 1 c w
                  have h1 : Function.update ![v, w, y] 1 (c • w) = ![v, c • w, y] := by ext i; fin_cases i <;> rfl
                  have h2 : Function.update ![v, w, y] 1 w = ![v, w, y] := by ext i; fin_cases i <;> rfl
                  rw [h1, h2] at h; exact h }]
          let W := ⨅ i : Fin 4, LinearMap.ker (f4 i)
          have hW_dim : 10 ≤ finrank (ZMod 2) W := by
            have := codim_iInf_ker_le f4; dsimp only [W]; omega
          have hex_w : ∃ w ∈ W, w ∉ Submodule.span (ZMod 2) ({v} : Set E) := by
            by_contra hall; push Not at hall
            have hle : W ≤ Submodule.span (ZMod 2) ({v} : Set E) := fun w hw => hall w hw
            have h1 := Submodule.finrank_mono hle; rw [finrank_span_singleton hv] at h1; omega
          obtain ⟨w, hwW, hw_not⟩ := hex_w
          have hw0 : w ≠ 0 := fun h0 => hw_not (h0 ▸ Submodule.zero_mem _)
          have hwv : w ≠ v := fun h1 => hw_not (h1 ▸ Submodule.subset_span rfl)
          have hmem : ∀ i : Fin 4, f4 i w = 0 := fun i => (Submodule.mem_iInf _).mp hwW i
          have hxH : x ∈ LinearMap.ker ((contractAlt3 τ v).bilin w) ⊓ LinearMap.ker ((contractAlt3 u v).bilin w) :=
            ⟨hmem 0, hmem 1⟩
          have hyH : y ∈ LinearMap.ker ((contractAlt3 τ v).bilin w) ⊓ LinearMap.ker ((contractAlt3 u v).bilin w) :=
            ⟨hmem 2, hmem 3⟩
          have h0 := LinearMap.congr_fun (LinearMap.congr_fun (hall_w w hw0 hwv) ⟨x, hxH⟩) ⟨y, hyH⟩
          change (contractAlt3 u v).bilin x y + b₀ * (contractAlt3 τ v).bilin x y = 0 at h0
          change (contractAlt3 u v).bilin x y = b₀ * (contractAlt3 τ v).bilin x y
          calc (contractAlt3 u v).bilin x y
              = ((contractAlt3 u v).bilin x y + b₀ * (contractAlt3 τ v).bilin x y) +
                b₀ * (contractAlt3 τ v).bilin x y := by rw [add_assoc, zmod2_add_self, add_zero]
            _ = b₀ * (contractAlt3 τ v).bilin x y := by rw [h0, zero_add]
        rcases zmod2_eq_zero_or_one b₀ with rfl | rfl
        · left; simpa using hEq_b0
        · right; simpa using hEq_b0
    -- Step 4: Global constancy of the scalar across all v ∈ E
    have hT_ne : ∀ v : E, v ≠ 0 → (contractAlt3 τ v).bilin ≠ 0 := fun v hv h0 => by
      have := hrk v hv; rw [h0, LinearMap.range_zero, finrank_bot] at this; omega
    obtain ⟨v₁, hv₁⟩ : ∃ v : E, v ≠ 0 :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ZMod 2)).mp (by omega)
    rcases hloc v₁ with h1 | h1
    · left; ext w
      have hEq : (contractAlt3 u (w 0)).bilin = 0 := by
        rcases hloc (w 0) with h2 | h2
        · exact h2
        · by_cases hw0 : w 0 = 0
          · rw [hw0]; exact contractAlt3_zero_vec u
          · exfalso; rcases hloc (v₁ + w 0) with h3 | h3
            · rw [contractAlt3_add_vec, h1, h2, zero_add] at h3; exact hT_ne (w 0) hw0 h3
            · rw [contractAlt3_add_vec, h1, h2, zero_add, contractAlt3_add_vec] at h3
              exact hT_ne v₁ hv₁ (LinearMap.ext fun x => LinearMap.ext fun y => by
                have hxy := LinearMap.congr_fun (LinearMap.congr_fun h3 x) y
                simp only [LinearMap.add_apply] at hxy
                calc (contractAlt3 τ v₁).bilin x y
                    = ((contractAlt3 τ v₁).bilin x y + (contractAlt3 τ (w 0)).bilin x y) +
                      (contractAlt3 τ (w 0)).bilin x y := by rw [add_assoc, zmod2_add_self, add_zero]
                  _ = 0 := by rw [← hxy, zmod2_add_self])
      have hw3 : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
      rw [hw3]; exact LinearMap.congr_fun (LinearMap.congr_fun hEq (w 1)) (w 2)
    · right; ext w
      have hEq : (contractAlt3 u (w 0)).bilin = (contractAlt3 τ (w 0)).bilin := by
        rcases hloc (w 0) with h2 | h2
        · by_cases hw0 : w 0 = 0
          · rw [hw0, contractAlt3_zero_vec, contractAlt3_zero_vec]
          · exfalso; rcases hloc (v₁ + w 0) with h3 | h3
            · rw [contractAlt3_add_vec, h1, h2, add_zero] at h3; exact hT_ne v₁ hv₁ h3
            · rw [contractAlt3_add_vec, h1, h2, add_zero, contractAlt3_add_vec] at h3
              exact hT_ne (w 0) hw0 (LinearMap.ext fun x => LinearMap.ext fun y => by
                have hxy := LinearMap.congr_fun (LinearMap.congr_fun h3 x) y
                simp only [LinearMap.add_apply] at hxy
                calc (contractAlt3 τ (w 0)).bilin x y
                    = ((contractAlt3 τ v₁).bilin x y + (contractAlt3 τ (w 0)).bilin x y) +
                      (contractAlt3 τ v₁).bilin x y := by
                        rw [add_comm ((contractAlt3 τ v₁).bilin x y), add_assoc, zmod2_add_self, add_zero]
                  _ = 0 := by rw [← hxy, zmod2_add_self])
        · exact h2
      have hw3 : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
      rw [hw3]; exact LinearMap.congr_fun (LinearMap.congr_fun hEq (w 1)) (w 2)
  refine ⟨hmain, ?_⟩
  have hker_eq : LinearMap.ker (wedgeLeftAlt3 τ) = Submodule.span (ZMod 2) ({τ} : Set (AltFormOn E 3)) := by
    ext u; simp only [LinearMap.mem_ker, wedgeLeftAlt3, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_span_singleton]
    exact ⟨fun hu => (hmain u hu).elim (fun h => ⟨0, by rw [h, zero_smul]⟩) (fun h => ⟨1, by rw [h, one_smul]⟩),
      fun ⟨c, hc⟩ => by rw [← hc, wedgeAlt_smul_right, wedgeAlt_self_three, smul_zero]⟩
  rw [hker_eq, finrank_span_singleton hτ]

/-- Boolean degree-6 cubic × cubic corollary at the sharpened threshold `14`. -/
theorem cubic_mul_cubic_deg5_koszul_rigidity_14 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {c₁ c₂ : E → ZMod 2} (hc₁ : IsDegLe 3 c₁) (hc₂ : IsDegLe 3 c₂)
    (hτne : topFormOn 3 c₁ hc₁ ≠ 0)
    (hrk : ∀ v : E, v ≠ 0 → 14 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (topFormOn 3 c₁ hc₁) v).bilin))
    (h5 : IsDegLe 5 (fun x => c₁ x * c₂ x)) :
    IsDegLe 2 c₂ ∨ IsDegLe 2 (fun x => c₁ x + c₂ x) := by
  have hwedge : wedgeAlt (topFormOn 3 c₁ hc₁) (topFormOn 3 c₂ hc₂) = 0 := by
    ext v; rw [← f2DerivIter_six_cubic_mul_cubic hc₁ hc₂ v 0]; exact h5 v 0
  rcases (cubic_wedge_cubic_koszul_rigidity_14 (topFormOn 3 c₁ hc₁) hτne hrk).1 (topFormOn 3 c₂ hc₂) hwedge with h0 | hEq
  · left; intro d x
    rw [f2DerivIter_base_indep hc₂ d x]; exact congrArg (fun f : AltFormOn E 3 => f d) h0
  · right; intro d x
    have h1 : f2DerivIter d c₂ 0 = f2DerivIter d c₁ 0 := congrArg (fun f : AltFormOn E 3 => f d) hEq
    change f2DerivIter d (c₁ + c₂) x = 0
    rw [f2DerivIter_add, Pi.add_apply, f2DerivIter_base_indep hc₁ d x, f2DerivIter_base_indep hc₂ d x, h1, zmod2_add_self]

/-- **Sharpened Infinite Non-Vacuous Witness Family (`m ≥ 7`, `N = 3m ≥ 21`, down from Track 39's `m ≥ 11`, `N ≥ 33`!):**
For EVERY `m ≥ 7`, `τ_m = coord_0(det)` on `(GaloisField 2 m)^3 ≅ 𝔽₂^{3m}` has exact uniform contraction
rank `2m ≥ 14`, hence `dim ker(τ_m ∧ ·) = 1` unconditionally! -/
theorem galois_det3_koszul_rigidity_all_m_ge_7 (m : ℕ) (hm : 7 ≤ m) :
    ∃ τ : AltFormOn (Fin (3 * m) → ZMod 2) 3,
      (∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 → finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin) = 2 * m) ∧
      (∀ u : AltFormOn (Fin (3 * m) → ZMod 2) 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
      finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 := by
  obtain ⟨τ, hrk⟩ := galois_det3_contraction_rank_exact m (by omega)
  have hτ_ne : τ ≠ 0 := fun h0 => by
    have h1 := hrk (Pi.single ⟨0, by omega⟩ 1) (by intro h; have := congrFun h ⟨0, by omega⟩; simp at this)
    have h2 : (contractAlt3 τ (Pi.single ⟨0, by omega⟩ 1)).bilin = 0 :=
      LinearMap.ext fun x => LinearMap.ext fun y => by rw [h0]; rfl
    rw [h2, LinearMap.range_zero, finrank_bot] at h1; omega
  obtain ⟨h1, h2⟩ := cubic_wedge_cubic_koszul_rigidity_14 τ hτ_ne fun v hv => by rw [hrk v hv]; omega
  exact ⟨τ, hrk, h1, h2⟩

/-! ### 1.2 Kernel-Certified Minimal Rigid 3-Form on `𝔽₂^{10}` (`N = 9 → 10` Sharp Transition!) -/

private def tau10Triples : Fin 9 → Finset (Fin 10) :=
  ![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {0, 3, 9}, {1, 4, 9},
    {2, 6, 9}, {5, 7, 9}, {0, 5, 8}, {1, 6, 7}]

private def tau10Masks : Fin 9 → ℕ :=
  ![7, 56, 448, 521, 530, 580, 672, 289, 194]

private def maskOfFinset10 (S : Finset (Fin 10)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.1

private def finsetOfMask10 (m : ℕ) : Finset (Fin 10) :=
  Finset.univ.filter fun i : Fin 10 => (m / 2 ^ i.1) % 2 = 1

private lemma maskOfFinset10_lt (S : Finset (Fin 10)) : maskOfFinset10 S < 1024 := by
  have hle : maskOfFinset10 S ≤ ∑ i : Fin 10, 2 ^ i.1 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsum : (∑ i : Fin 10, 2 ^ i.1) = 1023 := by decide
  omega

private lemma mem_finsetOfMask10_iff (m : ℕ) (i : Fin 10) :
    i ∈ finsetOfMask10 m ↔ (m / 2 ^ i.1) % 2 = 1 := by
  simp [finsetOfMask10]

private lemma testBit_maskOfFinset10 (S : Finset (Fin 10)) (i : Fin 10) :
    (maskOfFinset10 S / 2 ^ i.1) % 2 = if i ∈ S then 1 else 0 := by
  have hsum : maskOfFinset10 S = (∑ j ∈ Finset.univ.filter (fun j : Fin 10 => j < i), if j ∈ S then 2 ^ j.1 else 0) +
      (if i ∈ S then 2 ^ i.1 else 0) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin 10 => i < j), if j ∈ S then 2 ^ j.1 else 0) := by
    have h1 : maskOfFinset10 S = ∑ j : Fin 10, if j ∈ S then 2 ^ j.1 else 0 := by
      simp [maskOfFinset10, Finset.sum_ite_mem]
    rw [h1]
    have huniv : (Finset.univ : Finset (Fin 10)) =
        (Finset.univ.filter (fun j : Fin 10 => j < i) ∪ {i}) ∪ Finset.univ.filter (fun j : Fin 10 => i < j) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, true_and, true_iff]
      rcases lt_trichotomy j i with h | rfl | h <;> tauto
    have hd1 : Disjoint (Finset.univ.filter (fun j : Fin 10 => j < i)) {i} :=
      Finset.disjoint_singleton_right.mpr (by simp)
    have hd2 : Disjoint (Finset.univ.filter (fun j : Fin 10 => j < i) ∪ {i})
        (Finset.univ.filter (fun j : Fin 10 => i < j)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj1 hj2
      rcases hj1 with hlt | rfl
      · exact lt_asymm hlt hj2
      · exact lt_irrefl _ hj2
    conv_lhs => rw [huniv]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  let lo := ∑ j ∈ Finset.univ.filter (fun j : Fin 10 => j < i), if j ∈ S then 2 ^ j.1 else 0
  let hi := ∑ j ∈ Finset.univ.filter (fun j : Fin 10 => i < j), if j ∈ S then 2 ^ j.1 else 0
  have hlo_lt : lo < 2 ^ i.1 := by
    have hle : lo ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin 10 => j < i), 2 ^ j.1 :=
      Finset.sum_le_sum fun j _ => by split_ifs; · exact le_refl _
                                      · exact Nat.zero_le _
    have hgeom : ∀ (k : ℕ) (hk : k < 10),
        (∑ j ∈ Finset.univ.filter (fun j : Fin 10 => j.1 < k), 2 ^ j.1) < 2 ^ k := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hsp : Finset.univ.filter (fun j : Fin 10 => j.1 < k + 1) =
            Finset.univ.filter (fun j : Fin 10 => j.1 < k) ∪ {⟨k, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton, Fin.ext_iff]
          omega
        have hd : Disjoint (Finset.univ.filter (fun j : Fin 10 => j.1 < k)) {⟨k, by omega⟩} :=
          Finset.disjoint_singleton_right.mpr (by simp)
        rw [hsp, Finset.sum_union hd, Finset.sum_singleton]
        have := ih (by omega); simp only [Nat.pow_succ]; omega
    exact lt_of_le_of_lt hle (hgeom i.1 i.isLt)
  have hhi_dvd : 2 ^ (i.1 + 1) ∣ hi := by
    refine Finset.dvd_sum fun j hj => ?_
    have hlt : i.1 < j.1 := (Finset.mem_filter.mp hj).2
    split_ifs
    · exact Nat.pow_dvd_pow 2 (by omega)
    · exact dvd_zero _
  rcases hhi_dvd with ⟨q, hq⟩
  rw [hsum]; change (lo + (if i ∈ S then 2 ^ i.1 else 0) + hi) / 2 ^ i.1 % 2 = _
  rw [hq, Nat.pow_succ]
  have hp : 0 < 2 ^ i.1 := Nat.two_pow_pos i.1
  split_ifs
  · have hrew : lo + 2 ^ i.1 + 2 ^ i.1 * 2 * q = lo + 2 ^ i.1 * (1 + 2 * q) := by ring
    rw [hrew, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlo_lt, zero_add]; omega
  · have hrew : lo + 0 + 2 ^ i.1 * 2 * q = lo + 2 ^ i.1 * (2 * q) := by ring
    rw [hrew, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlo_lt, zero_add]; omega

private lemma finsetOfMask10_maskOfFinset10 (S : Finset (Fin 10)) :
    finsetOfMask10 (maskOfFinset10 S) = S := by
  ext i; rw [mem_finsetOfMask10_iff, testBit_maskOfFinset10]; split_ifs with h <;> simp [h]

private lemma maskOfFinset10_inj {S T : Finset (Fin 10)} (h : maskOfFinset10 S = maskOfFinset10 T) :
    S = T := by
  rw [← finsetOfMask10_maskOfFinset10 S, ← finsetOfMask10_maskOfFinset10 T, h]

private lemma maskOfFinset10_finsetOfMask10 (m : ℕ) (hm : m < 1024) :
    maskOfFinset10 (finsetOfMask10 m) = m := by
  have hbits : ∀ (k : ℕ) (hk : k ≤ 10) (n : ℕ), n < 2 ^ k →
      (∑ i ∈ Finset.univ.filter (fun i : Fin 10 => i.1 < k), if (n / 2 ^ i.1) % 2 = 1 then 2 ^ i.1 else 0) = n := by
    intro k; induction k with
    | zero => intro _ n hn; simp at hn; simp [hn]
    | succ k ih =>
      intro hk n hn
      have hsp : Finset.univ.filter (fun i : Fin 10 => i.1 < k + 1) =
          Finset.univ.filter (fun i : Fin 10 => i.1 < k) ∪ {⟨k, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton, Fin.ext_iff]
        omega
      have hd : Disjoint (Finset.univ.filter (fun i : Fin 10 => i.1 < k)) {⟨k, by omega⟩} :=
        Finset.disjoint_singleton_right.mpr (by simp)
      rw [hsp, Finset.sum_union hd, Finset.sum_singleton]
      have hq_lt : n / 2 ^ k < 2 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]; rw [Nat.pow_succ] at hn; omega
      have hrem_lt : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (Nat.two_pow_pos k)
      have hsame : ∀ i ∈ Finset.univ.filter (fun i : Fin 10 => i.1 < k),
          ((n / 2 ^ i.1) % 2 = 1) ↔ (((n % 2 ^ k) / 2 ^ i.1) % 2 = 1) := by
        intro i hi
        have hik : i.1 < k := (Finset.mem_filter.mp hi).2
        have hdvd : 2 ^ (i.1 + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        rcases hdvd with ⟨r, hr⟩
        have hdiv : n = (n % 2 ^ k) + 2 ^ k * (n / 2 ^ k) := (Nat.mod_add_div n (2 ^ k)).symm
        have hcalc : n / 2 ^ i.1 = (n % 2 ^ k) / 2 ^ i.1 + 2 * (r * (n / 2 ^ k)) := by
          conv_lhs => rw [hdiv]
          have hrew : n % 2 ^ k + 2 ^ k * (n / 2 ^ k) =
              n % 2 ^ k + 2 ^ i.1 * (2 * (r * (n / 2 ^ k))) := by rw [hr, Nat.pow_succ]; ring
          rw [hrew, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.1)]
        rw [hcalc]; omega
      have hsum_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin 10 => i.1 < k),
          if (n / 2 ^ i.1) % 2 = 1 then 2 ^ i.1 else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin 10 => i.1 < k),
          if ((n % 2 ^ k) / 2 ^ i.1) % 2 = 1 then 2 ^ i.1 else 0 :=
        Finset.sum_congr rfl fun i hi => by simp only [hsame i hi]
      rw [hsum_eq, ih (by omega) (n % 2 ^ k) hrem_lt]
      have hdiv := Nat.mod_add_div n (2 ^ k)
      have hq01 : n / 2 ^ k = 0 ∨ n / 2 ^ k = 1 := by
        cases hq : n / 2 ^ k with
        | zero => left; rfl
        | succ r =>
          cases r with
          | zero => right; rfl
          | succ r' => rw [hq] at hq_lt; omega
      rcases hq01 with h0 | h1
      · simp only [h0, Nat.zero_mod, zero_ne_one, ↓reduceIte, add_zero]
        rw [h0, mul_zero, add_zero] at hdiv; exact hdiv
      · simp only [h1, Nat.one_mod, ↓reduceIte]
        rw [h1, mul_one] at hdiv; linarith
  have hall : (Finset.univ.filter fun i : Fin 10 => i.1 < 10) = Finset.univ := by
    ext i; simp
  have h0 := hbits 10 (le_refl 10) m hm
  rw [hall] at h0
  rw [show maskOfFinset10 (finsetOfMask10 m) =
      ∑ i : Fin 10, if (m / 2 ^ i.1) % 2 = 1 then 2 ^ i.1 else 0 by
        simp [maskOfFinset10, finsetOfMask10, Finset.sum_filter]]
  exact h0

private lemma finsetOfMask10_subset_iff (a s : ℕ) (ha : a < 1024) (_hs : s < 1024) :
    finsetOfMask10 a ⊆ finsetOfMask10 s ↔ (a &&& s) = a := by
  have ht : ∀ (n k : ℕ), (n / 2 ^ k) % 2 = if n.testBit k then 1 else 0 := fun n k => by
    rw [Nat.testBit_eq_decide_div_mod_eq]; have : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by omega)
    split_ifs with h <;> simp_all
  constructor
  · intro hsub
    have halt : a &&& s < 1024 := lt_of_le_of_lt Nat.and_le_left ha
    calc a &&& s = maskOfFinset10 (finsetOfMask10 (a &&& s)) := (maskOfFinset10_finsetOfMask10 _ halt).symm
      _ = maskOfFinset10 (finsetOfMask10 a) := congrArg maskOfFinset10 (by
          ext i; simp only [mem_finsetOfMask10_iff, ht, Nat.testBit_and]
          by_cases h1 : a.testBit i.1
          · have hi : i ∈ finsetOfMask10 a := by rw [mem_finsetOfMask10_iff, ht]; simp [h1]
            have hi' := hsub hi; rw [mem_finsetOfMask10_iff, ht] at hi'
            have h2 : s.testBit i.1 = true := by by_contra hf; simp [hf] at hi'
            simp [h1, h2]
          · simp [h1])
      _ = a := maskOfFinset10_finsetOfMask10 a ha
  · intro hand i hi
    rw [mem_finsetOfMask10_iff] at hi ⊢
    have h1 : a.testBit i.1 = true := by rw [ht] at hi; by_contra hf; simp [hf] at hi
    have h2 : (a &&& s).testBit i.1 = true := by rw [hand]; exact h1
    rw [Nat.testBit_and, h1, Bool.true_and] at h2
    rw [ht]; simp [h2]

private lemma maskOfFinset10_sdiff (A S : Finset (Fin 10)) (hsub : A ⊆ S) :
    maskOfFinset10 (S \ A) = maskOfFinset10 S - maskOfFinset10 A := by
  have hun : (S \ A) ∪ A = S := Finset.sdiff_union_of_subset hsub
  have hd : Disjoint (S \ A) A := Finset.sdiff_disjoint
  have hsum : maskOfFinset10 (S \ A) + maskOfFinset10 A = maskOfFinset10 S := by
    unfold maskOfFinset10; rw [← Finset.sum_union hd, hun]
  omega

/-- Unit upper-triangular 119-step elimination table `(targetMask, sixMask)` for `tau10`.
Depth-2 switch on `i / 16` and `i % 16` for O(1) pure-kernel reduction. -/
private def tau10Step (i : ℕ) : ℕ × ℕ :=
  match i / 16 with
  | 0 => match i % 16 with
    | 0 => (56, 63) | 1 => (88, 95) | 2 => (152, 159) | 3 => (280, 287)
    | 4 => (104, 111) | 5 => (168, 175) | 6 => (328, 335) | 7 => (392, 399)
    | 8 => (112, 119) | 9 => (176, 183) | 10 => (336, 343) | 11 => (400, 407)
    | 12 => (672, 679) | 13 => (896, 903) | 14 => (67, 123) | _ => (131, 187)
  | 1 => match i % 16 with
    | 0 => (25, 219) | 1 => (41, 235) | 2 => (74, 363) | 3 => (98, 619)
    | 4 => (138, 427) | 5 => (322, 843) | 6 => (386, 907) | 7 => (49, 243)
    | 8 => (82, 371) | 9 => (73, 603) | 10 => (97, 627) | 11 => (146, 435)
    | 12 => (137, 667) | 13 => (321, 851) | 14 => (385, 915) | _ => (545, 739)
  | 2 => match i % 16 with
    | 0 => (578, 867) | 1 => (69, 125) | 2 => (133, 189) | 3 => (656, 663)
    | 4 => (84, 605) | 5 => (148, 669) | 6 => (276, 797) | 7 => (76, 365)
    | 8 => (100, 621) | 9 => (140, 429) | 10 => (13, 461) | 11 => (200, 207)
    | 12 => (164, 685) | 13 => (196, 717) | 14 => (388, 909) | _ => (21, 693)
  | 3 => match i % 16 with
    | 0 => (208, 215) | 1 => (532, 821) | 2 => (145, 725) | 3 => (273, 853)
    | 4 => (19, 467) | 5 => (592, 599) | 6 => (161, 691) | 7 => (37, 485)
    | 8 => (560, 567) | 9 => (224, 231) | 10 => (517, 965) | 11 => (704, 711)
    | 12 => (52, 573) | 13 => (193, 249) | 14 => (529, 723) | _ => (577, 633)
  | 4 => match i % 16 with
    | 0 => (641, 697) | 1 => (81, 753) | 2 => (70, 126) | 3 => (352, 359)
    | 4 => (584, 873) | 5 => (11, 591) | 6 => (162, 683) | 7 => (265, 459)
    | 8 => (274, 795) | 9 => (324, 845) | 10 => (134, 190) | 11 => (648, 655)
    | 12 => (416, 423) | 13 => (262, 318) | 14 => (776, 783) | _ => (28, 222)
  | 5 => match i % 16 with
    | 0 => (261, 317) | 1 => (784, 791) | 2 => (448, 455) | 3 => (644, 933)
    | 4 => (521, 969) | 5 => (194, 715) | 6 => (26, 606) | 7 => (259, 315)
    | 8 => (832, 839) | 9 => (642, 931) | 10 => (268, 798) | 11 => (44, 238)
    | 12 => (518, 574) | 13 => (800, 807) | 14 => (42, 622) | _ => (14, 686)
  | 6 => match i % 16 with
    | 0 => (296, 303) | 1 => (524, 718) | 2 => (292, 813) | 3 => (266, 846)
    | 4 => (50, 630) | 5 => (515, 571) | 6 => (769, 963) | 7 => (22, 694)
    | 8 => (536, 543) | 9 => (304, 311) | 10 => (38, 486) | 11 => (552, 559)
    | 12 => (548, 742) | 13 => (290, 870) | 14 => (522, 811) | _ => (772, 966)
  | _ => match i % 16 with
    | 0 => (770, 826) | 1 => (530, 978) | 2 => (289, 819) | 3 => (35, 483)
    | 4 => (608, 615) | 5 => (580, 869) | _ => (546, 994)

/-- Inverse rank table mapping each 3-subset bitmask `m` to its elimination rank (`7 ↦ 0`, `step i ↦ i + 1`). -/
private def tau10Rank (m : ℕ) : ℕ :=
  match m / 64 with
  | 0 => match m % 64 with
    | 7 => 0 | 11 => 70 | 13 => 43 | 14 => 96 | 19 => 53 | 21 => 48 | 22 => 104
    | 25 => 17 | 26 => 87 | 28 => 80 | 35 => 116 | 37 => 56 | 38 => 107 | 41 => 18
    | 42 => 95 | 44 => 92 | 49 => 24 | 50 => 101 | 52 => 61 | 56 => 1 | _ => 999
  | 1 => match m % 64 with
    | 3 => 15 | 5 => 34 | 6 => 67 | 9 => 26 | 10 => 19 | 12 => 40 | 17 => 66
    | 18 => 25 | 20 => 37 | 24 => 2 | 33 => 27 | 34 => 20 | 36 => 41 | 40 => 5 | 48 => 9 | _ => 999
  | 2 => match m % 64 with
    | 3 => 16 | 5 => 35 | 6 => 75 | 9 => 29 | 10 => 21 | 12 => 42 | 17 => 51
    | 18 => 28 | 20 => 38 | 24 => 3 | 33 => 55 | 34 => 71 | 36 => 45 | 40 => 6 | 48 => 10 | _ => 999
  | 3 => match m % 64 with
    | 1 => 62 | 2 => 86 | 4 => 46 | 8 => 44 | 16 => 49 | 32 => 58 | _ => 999
  | 4 => match m % 64 with
    | 3 => 88 | 5 => 81 | 6 => 78 | 9 => 72 | 10 => 100 | 12 => 91 | 17 => 52
    | 18 => 73 | 20 => 39 | 24 => 4 | 33 => 115 | 34 => 110 | 36 => 99 | 40 => 97 | 48 => 106 | _ => 999
  | 5 => match m % 64 with
    | 1 => 30 | 2 => 22 | 4 => 74 | 8 => 7 | 16 => 11 | 32 => 68 | _ => 999
  | 6 => match m % 64 with
    | 1 => 31 | 2 => 23 | 4 => 47 | 8 => 8 | 16 => 12 | 32 => 77 | _ => 999
  | 7 => match m % 64 with | 0 => 83 | _ => 999
  | 8 => match m % 64 with
    | 3 => 102 | 5 => 59 | 6 => 93 | 9 => 85 | 10 => 111 | 12 => 98 | 17 => 63
    | 18 => 114 | 20 => 50 | 24 => 105 | 33 => 32 | 34 => 119 | 36 => 109 | 40 => 108 | 48 => 57 | _ => 999
  | 9 => match m % 64 with
    | 1 => 64 | 2 => 33 | 4 => 118 | 8 => 69 | 16 => 54 | 32 => 117 | _ => 999
  | 10 => match m % 64 with
    | 1 => 65 | 2 => 90 | 4 => 84 | 8 => 76 | 16 => 36 | 32 => 13 | _ => 999
  | 11 => match m % 64 with | 0 => 60 | _ => 999
  | 12 => match m % 64 with
    | 1 => 103 | 2 => 113 | 4 => 112 | 8 => 79 | 16 => 82 | 32 => 94 | _ => 999
  | 13 => match m % 64 with | 0 => 89 | _ => 999
  | 14 => match m % 64 with | 0 => 14 | _ => 999
  | _ => 999

private lemma tau10_triples_mask_eq : ∀ k : Fin 9, maskOfFinset10 (tau10Triples k) = tau10Masks k := by
  decide

private lemma tau10_triples_card : ∀ k : Fin 9, (tau10Triples k).card = 3 := by
  decide

private lemma tau10_step_bounds : ∀ i : Fin 119, (tau10Step i.1).1 < 1024 ∧ (tau10Step i.1).2 < 1024 := by
  decide

private lemma tau10_step_unit_triangular :
    ∀ i : Fin 119,
      ((Finset.univ.filter fun k : Fin 9 =>
        (tau10Masks k &&& (tau10Step i.1).2) = tau10Masks k ∧
        (tau10Step i.1).2 - tau10Masks k = (tau10Step i.1).1).card = 1) ∧
      (∀ k : Fin 9, (tau10Masks k &&& (tau10Step i.1).2) = tau10Masks k →
        (tau10Step i.1).2 - tau10Masks k = (tau10Step i.1).1 ∨
        ((tau10Step i.1).2 - tau10Masks k = 7) ∨
        (let r := tau10Rank ((tau10Step i.1).2 - tau10Masks k)
         1 ≤ r ∧ r ≤ i.1 ∧ (tau10Step (r - 1)).1 = (tau10Step i.1).2 - tau10Masks k)) := by
  decide

private lemma tau10_covers_all_triples :
    ∀ a b c : Fin 10, a < b → b < c →
      let m := 2 ^ a.1 + 2 ^ b.1 + 2 ^ c.1
      m = 7 ∨ (let r := tau10Rank m; 1 ≤ r ∧ r ≤ 119 ∧ (tau10Step (r - 1)).1 = m) := by
  decide

/-- **FRONT A KERNEL-CERTIFIED WITNESS — Minimal Rigid 3-Form on `𝔽₂^{10}` (`dim ker = 1`):**
Constructs the explicit 9-term alternating 3-form `τ₁₀ ∈ Λ³(𝔽₂^{10})` and certifies
`∀ u, τ₁₀ ∧ u = 0 → u = 0 ∨ u = τ₁₀` (`finrank ker = 1`) via a 119-step pure-kernel
unit upper-triangular elimination certificate (pure kernel-checked proof, zero custom kernel options). -/
theorem exists_rigid_alt3_f2_10 :
    ∃ τ : AltFormOn (Fin 10 → ZMod 2) 3,
      τ ≠ 0 ∧
      (∀ u : AltFormOn (Fin 10 → ZMod 2) 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
      finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 := by
  let τExt : ExtAlg 10 := ∑ k : Fin 9, ExtAlg.basisElem (tau10Triples k)
  have hτ_hom : ExtAlg.IsHomog 3 τExt :=
    ExtAlg.isHomog_sum Finset.univ _ fun k _ => by
      rw [← tau10_triples_card k]; exact ExtAlg.isHomog_basisElem (tau10Triples k)
  let τ : AltFormOn (Fin 10 → ZMod 2) 3 := ofExtAlg 3 τExt
  have htoτ : toExtAlg τ = τExt := toExtAlg_ofExtAlg hτ_hom
  have hτ_coeff0 : τExt.coeff {0, 1, 2} = 1 := by
    change (∑ k : Fin 9, ExtAlg.basisElem (tau10Triples k)).coeff {0, 1, 2} = 1
    rw [ExtAlg.coeff_sum]; decide
  have hτ_ne : τ ≠ 0 := fun h0 => by
    have := congrArg (fun f : AltFormOn (Fin 10 → ZMod 2) 3 => (toExtAlg f).coeff {0, 1, 2}) h0
    rw [htoτ, hτ_coeff0] at this
    change (1 : ZMod 2) = 0 at this; exact one_ne_zero this
  have hzero_of_c0 : ∀ u : AltFormOn (Fin 10 → ZMod 2) 3,
      wedgeAlt τ u = 0 → (toExtAlg u).coeff {0, 1, 2} = 0 → u = 0 := by
    intro u hu hu0
    have hmul0 : τExt * toExtAlg u = 0 := by
      rw [← htoτ, ← toExtAlg_wedgeAlt, hu]; ext S; simp [toExtAlg]
    -- Strong induction on elimination step `i < 119`
    have hstep_zero : ∀ i : ℕ, i < 119 → (toExtAlg u).coeff (finsetOfMask10 (tau10Step i).1) = 0 := by
      intro i; induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi
        let S : Finset (Fin 10) := finsetOfMask10 (tau10Step i).2
        have hSc : (τExt * toExtAlg u).coeff S = 0 := by rw [hmul0]; rfl
        have hexp : (τExt * toExtAlg u).coeff S =
            ∑ k : Fin 9, if tau10Triples k ⊆ S then (toExtAlg u).coeff (S \ tau10Triples k) else 0 := by
          change ((∑ k : Fin 9, ExtAlg.basisElem (tau10Triples k)) * toExtAlg u).coeff S = _
          rw [Finset.sum_mul, ExtAlg.coeff_sum]
          refine Finset.sum_congr rfl fun k _ => ExtAlg.basisElem_mul_coeff (tau10Triples k) (toExtAlg u) S
        rw [hexp] at hSc
        obtain ⟨huniq, htri⟩ := tau10_step_unit_triangular ⟨i, hi⟩
        have hsub_iff : ∀ k : Fin 9, tau10Triples k ⊆ S ↔ (tau10Masks k &&& (tau10Step i).2) = tau10Masks k := fun k => by
          have hk_eq : tau10Triples k = finsetOfMask10 (tau10Masks k) := by
            rw [← tau10_triples_mask_eq k, finsetOfMask10_maskOfFinset10]
          have hkm : tau10Masks k < 1024 := by
            rw [← tau10_triples_mask_eq k]; exact maskOfFinset10_lt _
          rw [hk_eq]
          exact finsetOfMask10_subset_iff (tau10Masks k) (tau10Step i).2 hkm (tau10_step_bounds ⟨i, hi⟩).2
        have hsdiff_eq : ∀ k : Fin 9, tau10Triples k ⊆ S →
            S \ tau10Triples k = finsetOfMask10 ((tau10Step i).2 - tau10Masks k) := fun k hsub => by
          have hsb : (tau10Step i).2 < 1024 := (tau10_step_bounds ⟨i, hi⟩).2
          apply maskOfFinset10_inj
          rw [maskOfFinset10_sdiff _ _ hsub, maskOfFinset10_finsetOfMask10 _ hsb,
              tau10_triples_mask_eq k, maskOfFinset10_finsetOfMask10 _ (by omega)]
        obtain ⟨k₀, hk₀_mem⟩ := Finset.card_pos.mp (by rw [huniq]; omega)
        have hk₀_cond := Finset.mem_filter.mp hk₀_mem
        have hk₀_eq : ∀ k : Fin 9, (tau10Masks k &&& (tau10Step i).2) = tau10Masks k →
            (tau10Step i).2 - tau10Masks k = (tau10Step i).1 → k = k₀ := fun k h1 h2 => by
          have hk_mem : k ∈ Finset.univ.filter (fun k : Fin 9 =>
              (tau10Masks k &&& (tau10Step i).2) = tau10Masks k ∧
              (tau10Step i).2 - tau10Masks k = (tau10Step i).1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
          exact (Finset.card_le_one.mp (le_of_eq huniq)) k hk_mem k₀ hk₀_mem
        have hother0 : ∀ k : Fin 9, k ≠ k₀ →
            (if tau10Triples k ⊆ S then (toExtAlg u).coeff (S \ tau10Triples k) else 0) = 0 := by
          intro k hne
          split_ifs with hsub
          · have hand := (hsub_iff k).mp hsub
            rw [hsdiff_eq k hsub]
            rcases htri k hand with heq | h7 | ⟨hr1, hri, hst⟩
            · exact absurd (hk₀_eq k hand heq) hne
            · rw [h7]; have h7f : finsetOfMask10 7 = ({0, 1, 2} : Finset (Fin 10)) := by decide
              rw [h7f]; exact hu0
            · dsimp only at hr1 hri hst
              rw [← hst]; exact ih (tau10Rank ((tau10Step i).2 - tau10Masks k) - 1) (by omega) (by omega)
          · rfl
        rw [Finset.sum_eq_single k₀ (fun k _ hne => hother0 k hne) (fun h => absurd (Finset.mem_univ _) h)] at hSc
        have hk₀_sub : tau10Triples k₀ ⊆ S := (hsub_iff k₀).mpr hk₀_cond.2.1
        simp only [hk₀_sub, ↓reduceIte] at hSc
        rw [hsdiff_eq k₀ hk₀_sub, hk₀_cond.2.2] at hSc
        exact hSc
    -- Now every 3-subset `T : Finset (Fin 10)` has `(toExtAlg u).coeff T = 0`!
    have huExt0 : toExtAlg u = 0 := by
      ext T
      by_cases hTc : T.card = 3
      · let a := T.orderEmbOfFin hTc 0
        let b := T.orderEmbOfFin hTc 1
        let c := T.orderEmbOfFin hTc 2
        have hab : a < b := (T.orderEmbOfFin hTc).strictMono (by decide)
        have hbc : b < c := (T.orderEmbOfFin hTc).strictMono (by decide)
        have hTeq : T = {a, b, c} := by
          ext x
          constructor
          · intro hx
            have hxr : x ∈ Set.range (T.orderEmbOfFin hTc) :=
              (Finset.range_orderEmbOfFin T hTc).symm ▸ Finset.mem_coe.mpr hx
            obtain ⟨r, hr⟩ := hxr
            fin_cases r <;> simp [a, b, c, ← hr]
          · intro hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact T.orderEmbOfFin_mem hTc _
        have hTmask : maskOfFinset10 T = 2 ^ a.1 + 2 ^ b.1 + 2 ^ c.1 := by
          rw [hTeq]; unfold maskOfFinset10
          have h1 : a ≠ b := ne_of_lt hab
          have h2 : a ≠ c := ne_of_lt (lt_trans hab hbc)
          have h3 : b ≠ c := ne_of_lt hbc
          rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]), Finset.sum_singleton]; ring
        rcases tau10_covers_all_triples a b c hab hbc with h7 | ⟨hr1, hr119, hst⟩
        · have h7f : T = {0, 1, 2} := maskOfFinset10_inj (by rw [hTmask, h7]; decide)
          rw [h7f]; exact hu0
        · have hTf : T = finsetOfMask10 (tau10Step (tau10Rank (2 ^ a.1 + 2 ^ b.1 + 2 ^ c.1) - 1)).1 := by
            rw [hst, ← hTmask, finsetOfMask10_maskOfFinset10]
          rw [hTf]; exact hstep_zero _ (by omega)
      · by_contra hne; exact hTc (toExtAlg_isHomog u T hne)
    rw [← ofExtAlg_toExtAlg u, huExt0]; ext v; simp [ofExtAlg]
  have hmain : ∀ u : AltFormOn (Fin 10 → ZMod 2) 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ := fun u hu => by
    rcases zmod2_eq_zero_or_one ((toExtAlg u).coeff {0, 1, 2}) with h0 | h1
    · left; exact hzero_of_c0 u hu h0
    · right
      have hdiff0 : u + τ = 0 := hzero_of_c0 (u + τ)
        (by rw [wedgeAlt_add_right, hu, wedgeAlt_self_three, add_zero])
        (by rw [toExtAlg_add]; change (toExtAlg u).coeff {0, 1, 2} + (toExtAlg τ).coeff {0, 1, 2} = 0
            rw [htoτ, h1, hτ_coeff0]; exact zmod2_add_self 1)
      ext v
      have hv := congrArg (fun f : AltFormOn (Fin 10 → ZMod 2) 3 => f v) hdiff0
      simp only [add_apply, zero_apply] at hv
      calc u v = (u v + τ v) + τ v := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = τ v := by rw [hv, zero_add]
  refine ⟨τ, hτ_ne, hmain, ?_⟩
  have : FiniteDimensional (ZMod 2) (AltFormOn (Fin 10 → ZMod 2) 3) := finiteDimensional_altFormOn 3
  have hker_eq : LinearMap.ker (wedgeLeftAlt3 τ) = Submodule.span (ZMod 2) ({τ} : Set (AltFormOn (Fin 10 → ZMod 2) 3)) := by
    ext u; simp only [LinearMap.mem_ker, wedgeLeftAlt3, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_span_singleton]
    exact ⟨fun hu => (hmain u hu).elim (fun h => ⟨0, by rw [h, zero_smul]⟩) (fun h => ⟨1, by rw [h, one_smul]⟩),
      fun ⟨c, hc⟩ => by rw [← hc, wedgeAlt_smul_right, wedgeAlt_self_three, smul_zero]⟩
  rw [hker_eq, finrank_span_singleton hτ_ne]

/-- **Sharp `N = 9 → 10` Wall-to-Rigidity Transition Theorem:**
Combines Track 39's universal `4 ≤ N ≤ 9` wall (`dim ker ≥ 2` for every nonzero 3-form)
with `exists_rigid_alt3_f2_10` (`dim ker = 1` at `N = 10`), certifying `N = 10` as the exact
minimal dimension `N ≥ 4` of a Koszul-rigid alternating 3-form over `𝔽₂`. -/
theorem cubic_wedge_cubic_exact_min_dim_10 :
    (∀ N : ℕ, 4 ≤ N → N ≤ 9 → ∀ τ : AltFormOn (Fin N → ZMod 2) 3, τ ≠ 0 →
      2 ≤ finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ))) ∧
    (∃ τ : AltFormOn (Fin 10 → ZMod 2) 3, τ ≠ 0 ∧
      finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1) :=
  ⟨fun _ h4 h9 τ hτ => cubic_wedge_cubic_wall_4_to_9 h4 h9 τ hτ,
   let ⟨τ, hτ, _, hker⟩ := exists_rigid_alt3_f2_10; ⟨τ, hτ, hker⟩⟩

end FrontASharpSingleForm

end RhoFloor.Frontier.Track42
