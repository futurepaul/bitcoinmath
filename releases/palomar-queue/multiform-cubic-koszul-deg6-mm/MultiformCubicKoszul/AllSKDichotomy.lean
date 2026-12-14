module

public import MultiformCubicKoszul.AdaptedExtSplit
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Front A: Universal All-`(s, k)` Exterior Symplectic Koszul Rigidity Dichotomy (`2ks + 2` vs `2ks`)

Master `q`-fold theorem `Star(q, m)` (`exterior_qfold_koszul_rigidity_ext_fin`), coordinate-free
all-`(s, k)` Koszul rigidity (`exterior_kform_koszul_rigidity_all_s_k`), exact `s = 1` alternating
kernel dimension formula (`finrank_ker_wedgeLeftAlt2_add_two`, `finrank_ker_wedgeLeftAlt2_eq_alt_sum`),
universal pointwise-sharp Galois obstruction family `(GaloisField 2 s)^{2k}` at exact
`min_rank = 2ks` (`galois_kform_obstruction_family_all_s_k`), and exact dichotomy
(`exterior_kform_koszul_exact_dichotomy_all_s_k`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiformCubicKoszul.Proofs

open scoped BigOperators Matrix
open Module Submodule

section FrontAAllSKKoszul

/-- **Master Theorem `Star(q, m)` on `Fin N → ZMod 2` (strong induction on `D = q + m`):**
For ALL `s ≥ 1`, `q ≥ 1`, `m ≥ 0`, if `min_rank(ω) ≥ 2(q + m - 1)s + 2`, then EVERY homogeneous
degree-`m` `q`-fold syzygy `∑_{|I| = q} C_I * ∏_{i ∈ I} ω_i = 0` lies in `trivQFoldSubmodule q m ω`! -/
theorem exterior_qfold_koszul_rigidity_ext_fin :
    ∀ (D : ℕ) {N s q m : ℕ}, 1 ≤ q → q + m ≤ D → ∀ (ω : Fin s → Alt2FormOn (Fin N → ZMod 2)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * (q + m - 1) * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) →
      ∀ (C : QSet s q → ExtAlg N),
      (∀ I, ExtAlg.IsHomog m (C I)) →
      qfoldWedge (fun i => toExtAlg (alt2ToAltForm (ω i))) C = 0 →
      C ∈ trivQFoldSubmodule q m (fun i => toExtAlg (alt2ToAltForm (ω i))) := by
  intro D
  induction D with
  | zero => intro N s q m hq hD; omega
  | succ D ih =>
    intro N s q m hq hD ω hrk C hChom hsyz; let ωN : Fin s → ExtAlg N := fun i => toExtAlg (alt2ToAltForm (ω i)); have hωN_hom : ∀ i, ExtAlg.IsHomog 2 (ωN i) := fun i => toExtAlg_isHomog _
    -- Vacuous if `q > s` (since `QSet s q` is empty!).
    by_cases hqs : s < q
    · have hC0 : C = 0 := funext fun I => absurd I.2 (by
        have hle : I.1.card ≤ s := by simpa using Finset.card_le_univ I.1
        omega)
      rw [hC0]; exact Submodule.zero_mem _
    have hs1 : 1 ≤ s := by omega
    -- Split by `m = 0`, `m = 1`, or `m ≥ 2`!
    rcases m with _ | _ | m'
    · -- **BASE CASE `m = 0` (`min_rank ≥ 2(q - 1)s + 2`):**
      change C ∈ trivQFoldSubmodule q 0 ωN
      unfold trivQFoldSubmodule; simp only [show (0 : ℕ) < 2 by omega, ↓reduceIte, Submodule.mem_bot]
      by_cases hq1 : q = 1
      · -- `q = 1, m = 0`: `∑ i, C {i} • ωN i = 0`, while `min_rank ≥ 2 > 0` forces `c = 0`!
        subst hq1; let c : Fin s → ZMod 2 := fun i => (C ⟨{i}, Finset.card_singleton i⟩).coeff ∅
        have hC_eq : ∀ I : QSet s 1, C I = c (Finset.card_eq_one.mp I.2).choose • (1 : ExtAlg N) := fun I => by
          set a := (Finset.card_eq_one.mp I.2).choose; have hI : I = ⟨{a}, Finset.card_singleton a⟩ := Subtype.ext (Finset.card_eq_one.mp I.2).choose_spec
          ext U; by_cases hU : U = ∅
          · subst hU; simp [c, hI]
          · have h1 : (C I).coeff U = 0 := by by_contra hne; exact hU (Finset.card_eq_zero.mp (hChom I U hne))
            simp [h1, hU]
        have hsum0 : ∑ i : Fin s, c i • (ω i).bilin = 0 := by
          have hsyz' : ∑ i : Fin s, c i • ωN i = 0 := by
            rw [← hsyz]; unfold qfoldWedge; symm
            refine Finset.sum_bij (fun I _ => (Finset.card_eq_one.mp I.2).choose)
              (fun _ _ => Finset.mem_univ _)
              (fun I₁ _ I₂ _ hEq => Subtype.ext (by
                rw [(Finset.card_eq_one.mp I₁.2).choose_spec, (Finset.card_eq_one.mp I₂.2).choose_spec, hEq]))
              (fun i _ => ⟨⟨{i}, Finset.card_singleton i⟩, Finset.mem_univ _, Finset.singleton_injective (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec.symm⟩)
              (fun I _ => by
                set a := (Finset.card_eq_one.mp I.2).choose; have hIa : I.1 = {a} := (Finset.card_eq_one.mp I.2).choose_spec
                rw [hC_eq I]; change c a • (1 : ExtAlg N) * ∏ i ∈ I.1, ωN i = c a • ωN a
                rw [hIa, Finset.prod_singleton, ExtAlg.smul_mul_assoc', one_mul])
          -- Any nonzero `c` would give `∑ c_i ω_i = 0`, contradicting `rank ≥ 2`!
          have hcomb : toExtAlg (alt2ToAltForm
              ({ bilin := ∑ i : Fin s, c i • (ω i).bilin
                 alt := fun x => by
                   simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
                   exact Finset.sum_eq_zero fun i _ => by rw [(ω i).alt x, mul_zero] } : Alt2FormOn (Fin N → ZMod 2))) = 0 := by
            have hlin : toExtAlg (alt2ToAltForm
                ({ bilin := ∑ i : Fin s, c i • (ω i).bilin
                   alt := fun x => by
                     simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
                     exact Finset.sum_eq_zero fun i _ => by rw [(ω i).alt x, mul_zero] } : Alt2FormOn (Fin N → ZMod 2))) =
                ∑ i : Fin s, c i • ωN i := by
              ext U; simp only [ExtAlg.coeff_sum, ExtAlg.smul_coeff, ωN]; dsimp only [toExtAlg]; split_ifs with hU
              · simp [alt2ToAltForm, smul_eq_mul]
              · simp
            rw [hlin, hsyz']
          have hzero_alt : alt2ToAltForm
              ({ bilin := ∑ i : Fin s, c i • (ω i).bilin
                 alt := fun x => by
                   simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
                   exact Finset.sum_eq_zero fun i _ => by rw [(ω i).alt x, mul_zero] } : Alt2FormOn (Fin N → ZMod 2)) = 0 := by
            have := congrArg (ofExtAlg 2) hcomb; rw [ofExtAlg_toExtAlg] at this; have h0 : ofExtAlg 2 (0 : ExtAlg N) = 0 := by simp [ofExtAlg]
            rwa [h0] at this
          refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
          have := congrArg (fun f : AltFormOn (Fin N → ZMod 2) 2 => f ![x, y]) hzero_alt; simpa [alt2ToAltForm] using this
        have hc0 : c = 0 := by
          by_contra hne
          have hge := hrk c hne; rw [hsum0, LinearMap.range_zero, finrank_bot] at hge; omega
        funext I; rw [hC_eq I, hc0]; simp
      · -- `q ≥ 2, m = 0`: `min_rank ≥ 2(q - 1)s + 2 ≥ 2s + 2` ⇒ pick regular `e`, take `coeffA · {a}`!
        have hq2 : 2 ≤ q := by omega
        obtain ⟨Sreg, hSreg_gt, hSreg⟩ := exists_many_regular_vectors hs1 ω
          (fun c hc => le_trans (by
            have := Nat.mul_le_mul_right s (show 2 ≤ 2 * (q + 0 - 1) by omega); omega) (hrk c hc))
        have hSreg_ne : Sreg.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hSreg_gt); obtain ⟨e₀, he₀⟩ := hSreg_ne
        obtain ⟨M, _, eAdapt, _, hf, hH, hrk_H0⟩ := exists_adapted_equiv_of_regular hs1 ω e₀ (hSreg e₀ he₀)
        let ωE : Fin s → ExtAlg (1 + s + M) := fun i => toExtAlg (alt2ToAltForm (pullAlt2 eAdapt.symm.toLinearMap (ω i)))
        let ω0_alt : Fin s → Alt2FormOn (Fin M → ZMod 2) := fun i => alt2FormH0 eAdapt (ω i); let ω0 : Fin s → ExtAlg M := fun i => toExtAlg (alt2ToAltForm (ω0_alt i))
        have hA_om : ∀ i S, coeffA (ωE i) S = if S = {i} then 1 else 0 := fun i => (adapted_omega_coeffA_coeffB eAdapt ω hf hH i).1
        have hB_om : ∀ i, coeffB (ωE i) ∅ = ω0 i := fun i => (adapted_omega_coeffA_coeffB eAdapt ω hf hH i).2
        let C' : QSet s q → ExtAlg (1 + s + M) := fun I => mapExt eAdapt 0 (C I); have hC'_hom : ∀ I, ExtAlg.IsHomog 0 (C' I) := fun I => mapExt_isHomog eAdapt 0 (C I)
        have hsyz' : qfoldWedge ωE C' = 0 := by
          have h1 := mapExt_qfoldWedge eAdapt ωN hωN_hom C hChom
          have hωEq : (fun i => mapExt eAdapt 2 (ωN i)) = ωE := funext fun i => by dsimp only [ωN, ωE]; rw [mapExt_toExtAlg, alt2ToAltForm_pullAlt2]
          rw [hsyz, mapExt_zero, hωEq] at h1; exact h1.symm
        -- For every `a : Fin s`, `coeffA (qfoldWedge ωE C') {a} = 0` gives a `(q - 1, 0)` syzygy on `Fin (s - 1)`!
        have hC'_zero_of_mem : ∀ (a : Fin s) (I : QSet s q), a ∈ I.1 → C' I = 0 := fun a => by
          obtain ⟨emb, hemb_ne, hemb_surj⟩ := exists_emb_avoiding a; have hC'_A0 : ∀ I S, coeffA (C' I) S = 0 := fun I S => (coeffA_isHomog (hC'_hom I) S).1 (by omega)
          have hC'_B0 : ∀ I T, 0 < T.card → coeffB (C' I) T = 0 := fun I T hT => (coeffB_isHomog (hC'_hom I) T).1 (by omega)
          have hcoeff_a : coeffA (qfoldWedge ωE C') {a} = 0 := by rw [hsyz']; rfl
          unfold qfoldWedge at hcoeff_a; rw [coeffA_sum] at hcoeff_a
          have hterm : ∀ I : QSet s q, coeffA (C' I * ∏ i ∈ I.1, ωE i) {a} =
              if a ∈ I.1 then coeffB (C' I) ∅ * ∏ i ∈ I.1.erase a, ω0 i else 0 := fun I => by
            rw [coeffA_mul_prod_leading ωE hA_om (r := 1) (fun S _ => hC'_A0 I S) (fun T hT => by omega) I {a} (Finset.card_singleton a)]
            rw [hC'_A0 I {a}, zero_mul, zero_add, Finset.sum_singleton, Finset.erase_singleton]
            by_cases haI : a ∈ I.1
            · simp only [haI, ↓reduceIte]; congr 1; exact Finset.prod_congr rfl fun i _ => hB_om i
            · simp [haI]
          simp_rw [hterm] at hcoeff_a
          let D0 : QSet (s - 1) (q - 1) → ExtAlg M := fun I' =>
            coeffB (C' ⟨insert a (I'.1.map emb), by
              have hnot : a ∉ I'.1.map emb := fun hm => by
                rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact hemb_ne j hj
              rw [Finset.card_insert_of_notMem hnot, Finset.card_map, I'.2]; omega⟩) ∅
          have hD0_hom : ∀ I', ExtAlg.IsHomog 0 (D0 I') := fun I' => by simpa using (coeffB_isHomog (hC'_hom _) ∅).2 (by simp)
          have hD0_syz : qfoldWedge (fun j => ω0 (emb j)) D0 = 0 := by
            rw [← hcoeff_a]; unfold qfoldWedge; symm; rw [← Finset.sum_filter (p := fun I : QSet s q => a ∈ I.1)]
            refine Finset.sum_bij
              (fun I hI =>
                let S' : Finset (Fin (s - 1)) := Finset.univ.filter fun j => emb j ∈ I.1
                have hcard : S'.card = q - 1 := by
                  have hmap : S'.map emb = I.1.erase a := by
                    ext i; simp only [Finset.mem_map, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                    constructor
                    · rintro ⟨j, hj, rfl⟩; exact ⟨hemb_ne j, hj⟩
                    · rintro ⟨hne, hiI⟩; obtain ⟨j, rfl⟩ := hemb_surj i hne; exact ⟨j, hiI, rfl⟩
                  have := congrArg Finset.card hmap; rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_filter.mp hI).2, I.2] at this; exact this
                ⟨S', hcard⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun I₁ hI₁ I₂ hI₂ hEq => Subtype.ext (by
                have ha1 := (Finset.mem_filter.mp hI₁).2; have ha2 := (Finset.mem_filter.mp hI₂).2
                have h12 : ∀ j, emb j ∈ I₁.1 ↔ emb j ∈ I₂.1 := fun j => by
                  have h := congrArg (fun x : QSet (s - 1) (q - 1) => j ∈ x.1) hEq; simpa [Finset.mem_filter] using h
                ext i; by_cases hia : i = a
                · subst hia; exact ⟨fun _ => ha2, fun _ => ha1⟩
                · obtain ⟨j, rfl⟩ := hemb_surj i hia; exact h12 j))
              (fun I' _ => by
                have hnot : a ∉ I'.1.map emb := fun hm => by
                  rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact hemb_ne j hj
                refine ⟨⟨insert a (I'.1.map emb), by rw [Finset.card_insert_of_notMem hnot, Finset.card_map, I'.2]; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, Subtype.ext ?_⟩
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
                constructor
                · rintro (h | ⟨j', hj', he⟩)
                  · exact absurd h (hemb_ne j)
                  · exact (emb.injective he) ▸ hj'
                · intro hj; exact Or.inr ⟨j, hj, rfl⟩)
              (fun I hI => by
                have haI := (Finset.mem_filter.mp hI).2; let S' : Finset (Fin (s - 1)) := Finset.univ.filter fun j => emb j ∈ I.1
                have hmap : S'.map emb = I.1.erase a := by
                  ext i; simp only [Finset.mem_map, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                  constructor
                  · rintro ⟨j, hj, rfl⟩; exact ⟨hemb_ne j, hj⟩
                  · rintro ⟨hne, hiI⟩; obtain ⟨j, rfl⟩ := hemb_surj i hne; exact ⟨j, hiI, rfl⟩
                have hins : insert a (S'.map emb) = I.1 := by rw [hmap, Finset.insert_erase haI]
                dsimp only [D0]; have hIeq : (⟨insert a (S'.map emb), by rw [hins]; exact I.2⟩ : QSet s q) = I := Subtype.ext hins
                rw [hIeq]; congr 1
                rw [← hmap, Finset.prod_map])
          have hrk_sub : ∀ c' : Fin (s - 1) → ZMod 2, c' ≠ 0 →
              2 * (q - 1 + 0 - 1) * (s - 1) + 2 ≤
                finrank (ZMod 2) (LinearMap.range (∑ j : Fin (s - 1), c' j • (ω0_alt (emb j)).bilin)) := by
            intro c' hc'; let c : Fin s → ZMod 2 := fun i => if h : i = a then 0 else c' (hemb_surj i h).choose
            have hc_emb : ∀ j : Fin (s - 1), c (emb j) = c' j := fun j => by
              dsimp only [c]; simp only [hemb_ne j, ↓reduceDIte]; congr 1; exact emb.injective (hemb_surj (emb j) (hemb_ne j)).choose_spec
            have hc_ne : c ≠ 0 := fun h0 => hc' (funext fun j => by rw [← hc_emb j, h0]; rfl)
            have hsum_eq : ∑ j : Fin (s - 1), c' j • (ω0_alt (emb j)).bilin =
                ∑ i : Fin s, c i • (ω0_alt i).bilin := by
              symm; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
              · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ => by rw [hc_emb j]
              · intro i _ hnot
                have hia : i = a := by
                  by_contra hne; obtain ⟨j, rfl⟩ := hemb_surj i hne
                  exact hnot (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
                subst hia; simp [c]
            rw [hsum_eq]; have h1 := hrk c hc_ne; have h2 := hrk_H0 c
            change finrank (ZMod 2) (LinearMap.range (∑ i, c i • (ω i).bilin)) ≤ finrank (ZMod 2) (LinearMap.range (∑ i, c i • (ω0_alt i).bilin)) + 2 * s at h2
            have hbound : 2 * (q - 1 + 0 - 1) * (s - 1) + 2 + 2 * s ≤ 2 * (q + 0 - 1) * s + 2 := by
              have hle1 : 2 * (q - 1 + 0 - 1) * (s - 1) ≤ 2 * (q - 1 + 0 - 1) * s := Nat.mul_le_mul_left _ (by omega)
              have hle2 : 2 * (q - 1 + 0 - 1) + 2 ≤ 2 * (q + 0 - 1) := by omega
              have hle3 := Nat.mul_le_mul_right s hle2; rw [Nat.add_mul] at hle3; omega
            omega
          have hD0_triv := ih (by omega : 1 ≤ q - 1) (by omega : (q - 1) + 0 ≤ D)
            (fun j => ω0_alt (emb j)) hrk_sub D0 hD0_hom hD0_syz
          unfold trivQFoldSubmodule at hD0_triv; simp only [show (0 : ℕ) < 2 by omega, ↓reduceIte, Submodule.mem_bot] at hD0_triv
          intro I haI; let S' : Finset (Fin (s - 1)) := Finset.univ.filter fun j => emb j ∈ I.1
          have hmap : S'.map emb = I.1.erase a := by
            ext i; simp only [Finset.mem_map, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨hemb_ne j, hj⟩
            · rintro ⟨hne, hiI⟩; obtain ⟨j, rfl⟩ := hemb_surj i hne; exact ⟨j, hiI, rfl⟩
          have hcard : S'.card = q - 1 := by have := congrArg Finset.card hmap; rw [Finset.card_map, Finset.card_erase_of_mem haI, I.2] at this; exact this
          have hB0 : coeffB (C' I) ∅ = 0 := by
            have h0 := congrFun hD0_triv ⟨S', hcard⟩; dsimp only [D0, Pi.zero_apply] at h0
            have hIeq : (⟨insert a (S'.map emb), by rw [hmap, Finset.insert_erase haI]; exact I.2⟩ : QSet s q) = I :=
              Subtype.ext (by change insert a (S'.map emb) = I.1; rw [hmap, Finset.insert_erase haI])
            rwa [hIeq] at h0
          exact extAlg_eq_zero_of_coeffA_coeffB (fun S => hC'_A0 I S) (fun T => by
            by_cases hT : T = ∅; · subst hT; exact hB0
            · exact hC'_B0 I T (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)))
        have hC'0 : ∀ I, C' I = 0 := fun I => by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [I.2]; omega : 0 < I.1.card); exact hC'_zero_of_mem a I ha
        funext I; rw [← mapExt_symm_mapExt eAdapt (hChom I)]
        change mapExt eAdapt.symm 0 (C' I) = 0; rw [hC'0 I, mapExt_zero]
    · -- **BASE CASE `m = 1` (`min_rank ≥ 2qs + 2 ≥ 2s + 2`):**
      change C ∈ trivQFoldSubmodule q 1 ωN
      unfold trivQFoldSubmodule; simp only [show (1 : ℕ) < 2 by omega, ↓reduceIte, Submodule.mem_bot]
      have hrk1 : ∀ c : Fin s → ZMod 2, c ≠ 0 →
          2 * q * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) := fun c hc => by
        simpa [show q + (0 + 1) - 1 = q by omega] using hrk c hc
      obtain ⟨Sreg, hSreg_gt, hSreg⟩ := exists_many_regular_vectors hs1 ω
        (fun c hc => le_trans (by have := Nat.mul_le_mul_right s (show 2 ≤ 2 * q by omega); omega) (hrk1 c hc))
      -- For EVERY regular `v₀ ∈ Sreg`, `(C I)(v₀) = 0` via `m = 0` base case on `H₀`!
      have hvan : ∀ I : QSet s q, ∀ v₀ ∈ Sreg, (ofExtAlg 1 (C I)) ![v₀] = 0 := fun I v₀ hv₀ => by
        obtain ⟨M, _, eAdapt, hev0, hf, hH, hrk_H0⟩ := exists_adapted_equiv_of_regular hs1 ω v₀ (hSreg v₀ hv₀)
        let ωE : Fin s → ExtAlg (1 + s + M) := fun i => toExtAlg (alt2ToAltForm (pullAlt2 eAdapt.symm.toLinearMap (ω i)))
        let ω0_alt : Fin s → Alt2FormOn (Fin M → ZMod 2) := fun i => alt2FormH0 eAdapt (ω i); let ω0 : Fin s → ExtAlg M := fun i => toExtAlg (alt2ToAltForm (ω0_alt i))
        have hA_om : ∀ i S, coeffA (ωE i) S = if S = {i} then 1 else 0 := fun i => (adapted_omega_coeffA_coeffB eAdapt ω hf hH i).1
        have hB_om : ∀ i, coeffB (ωE i) ∅ = ω0 i := fun i => (adapted_omega_coeffA_coeffB eAdapt ω hf hH i).2
        let C' : QSet s q → ExtAlg (1 + s + M) := fun K => mapExt eAdapt 1 (C K); have hC'_hom : ∀ K, ExtAlg.IsHomog 1 (C' K) := fun K => mapExt_isHomog eAdapt 1 (C K)
        have hsyz' : qfoldWedge ωE C' = 0 := by
          have h1 := mapExt_qfoldWedge eAdapt ωN hωN_hom C hChom
          have hωEq : (fun i => mapExt eAdapt 2 (ωN i)) = ωE := funext fun i => by dsimp only [ωN, ωE]; rw [mapExt_toExtAlg, alt2ToAltForm_pullAlt2]
          rw [hsyz, mapExt_zero, hωEq] at h1; exact h1.symm
        let A0 : QSet s q → ExtAlg M := fun K => coeffA (C' K) ∅
        have hA0_hom : ∀ K, ExtAlg.IsHomog 0 (A0 K) := fun K => by simpa using (coeffA_isHomog (hC'_hom K) ∅).2 (by simp)
        have hA0_syz : qfoldWedge ω0 A0 = 0 := by
          have h0 : coeffA (qfoldWedge ωE C') ∅ = 0 := by rw [hsyz']; rfl
          unfold qfoldWedge at h0 ⊢; rw [coeffA_sum] at h0; rw [← h0]
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [coeffA_mul_prod_leading ωE hA_om (r := 0) (fun S hS => by omega) (fun T hT => by omega) K.1 ∅ Finset.card_empty]
          simp only [Finset.sum_empty, add_zero, A0]; congr 1; exact Finset.prod_congr rfl fun i _ => (hB_om i).symm
        have hrk0 : ∀ c : Fin s → ZMod 2, c ≠ 0 →
            2 * (q + 0 - 1) * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω0_alt i).bilin)) := by
          intro c hc; have h1 := hrk1 c hc; have h2 := hrk_H0 c
          change finrank (ZMod 2) (LinearMap.range (∑ i, c i • (ω i).bilin)) ≤ finrank (ZMod 2) (LinearMap.range (∑ i, c i • (ω0_alt i).bilin)) + 2 * s at h2
          have hbound : 2 * (q + 0 - 1) * s + 2 + 2 * s ≤ 2 * q * s + 2 := by
            have := Nat.mul_le_mul_right s (show 2 * (q + 0 - 1) + 2 ≤ 2 * q by omega)
            rw [Nat.add_mul] at this; omega
          omega
        have hA0_triv := ih hq (by omega : q + 0 ≤ D) ω0_alt hrk0 A0 hA0_hom hA0_syz
        unfold trivQFoldSubmodule at hA0_triv; simp only [show (0 : ℕ) < 2 by omega, ↓reduceIte, Submodule.mem_bot] at hA0_triv
        have hcoeff0 : (A0 I).coeff ∅ = 0 := by rw [hA0_triv]; rfl
        -- Relate `(A0 I).coeff ∅ = (C' I).coeff {0}` to `(ofExtAlg 1 (C I)) ![v₀]`!
        have hrel : (A0 I).coeff ∅ = (ofExtAlg 1 (C I)) ![v₀] := by
          dsimp only [A0, coeffA, C', mapExt]
          have hset : insert (⟨0, by omega⟩ : Fin (1 + s + M)) ((∅ : Finset (Fin s)).map (embF s M) ∪ (∅ : Finset (Fin M)).map (embH s M)) =
              {⟨0, by omega⟩} := by simp
          rw [hset]; dsimp only [toExtAlg]; have hc1 : ({⟨0, by omega⟩} : Finset (Fin (1 + s + M))).card = 1 := Finset.card_singleton _
          simp only [hc1, ↓reduceDIte, AlternatingMap.compLinearMap_apply, LinearEquiv.coe_coe]; congr 1; funext j; fin_cases j
          have hmem : ({⟨0, by omega⟩} : Finset (Fin (1 + s + M))).orderEmbOfFin hc1 ⟨0, by omega⟩ ∈
              ({⟨0, by omega⟩} : Finset (Fin (1 + s + M))) := Finset.orderEmbOfFin_mem _ _ _
          rw [Finset.mem_singleton] at hmem; dsimp only [Function.comp_apply]; rw [hmem, ← hev0, eAdapt.symm_apply_apply]; rfl
        rw [← hrel, hcoeff0]
      funext I
      let L : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun v => (ofExtAlg 1 (C I)) ![v]
          map_add' := fun v₁ v₂ => by
            have h1 := (ofExtAlg 1 (C I)).map_update_add ![v₁] 0 v₁ v₂
            have hu1 : Function.update (![v₁] : Fin 1 → Fin N → ZMod 2) 0 (v₁ + v₂) = ![v₁ + v₂] := by funext j; fin_cases j; rfl
            have hu2 : Function.update (![v₁] : Fin 1 → Fin N → ZMod 2) 0 v₁ = ![v₁] := by funext j; fin_cases j; rfl
            have hu3 : Function.update (![v₁] : Fin 1 → Fin N → ZMod 2) 0 v₂ = ![v₂] := by funext j; fin_cases j; rfl
            rwa [hu1, hu2, hu3] at h1
          map_smul' := fun r v => by
            have h1 := (ofExtAlg 1 (C I)).map_update_smul ![v] 0 r v
            have hu1 : Function.update (![v] : Fin 1 → Fin N → ZMod 2) 0 (r • v) = ![r • v] := by funext j; fin_cases j; rfl
            have hu2 : Function.update (![v] : Fin 1 → Fin N → ZMod 2) 0 v = ![v] := by funext j; fin_cases j; rfl
            rwa [hu1, hu2] at h1 }
      have hL0 : L = 0 := linearMap_eq_zero_of_card_vanish_gt_half L Sreg hSreg_gt (hvan I)
      have hof0 : ofExtAlg 1 (C I) = 0 := by
        ext v; have hv : v = ![v 0] := by funext j; fin_cases j; rfl
        rw [hv]; exact LinearMap.congr_fun hL0 (v 0)
      rw [← toExtAlg_ofExtAlg (hChom I), hof0]; ext U; simp [toExtAlg]
    · -- **INDUCTIVE STEP `m = m' + 2 ≥ 2` (`min_rank ≥ 2(q + m' + 1)s + 2 ≥ 4s + 2`):**
      set m : ℕ := m' + 2; have hm2 : 2 ≤ m := by omega
      obtain ⟨Sreg, hSreg_gt, hSreg⟩ := exists_many_regular_vectors hs1 ω
        (fun c hc => le_trans (by
          have := Nat.mul_le_mul_right s (show 2 ≤ 2 * (q + m - 1) by omega); omega) (hrk c hc))
      have hSreg_ne : Sreg.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hSreg_gt); obtain ⟨e₀, he₀⟩ := hSreg_ne
      obtain ⟨M, _, eAdapt, _, hf, hH, hrk_H0⟩ := exists_adapted_equiv_of_regular hs1 ω e₀ (hSreg e₀ he₀)
      let ωE : Fin s → ExtAlg (1 + s + M) := fun i => toExtAlg (alt2ToAltForm (pullAlt2 eAdapt.symm.toLinearMap (ω i))); have hωE_hom : ∀ i, ExtAlg.IsHomog 2 (ωE i) := fun i => toExtAlg_isHomog _
      let ω0_alt : Fin s → Alt2FormOn (Fin M → ZMod 2) := fun i => alt2FormH0 eAdapt (ω i); let ω0 : Fin s → ExtAlg M := fun i => toExtAlg (alt2ToAltForm (ω0_alt i))
      have hω0_hom : ∀ i, ExtAlg.IsHomog 2 (ω0 i) := fun i => toExtAlg_isHomog _; have hA_om : ∀ i S, coeffA (ωE i) S = if S = {i} then 1 else 0 := fun i => (adapted_omega_coeffA_coeffB eAdapt ω hf hH i).1
      have hB_om : ∀ i, coeffB (ωE i) ∅ = ω0 i := fun i => (adapted_omega_coeffA_coeffB eAdapt ω hf hH i).2
      have htriv_eq : ∀ q₀ m₀, trivQFoldSubmodule q₀ m₀ (fun i => coeffB (ωE i) ∅) = trivQFoldSubmodule q₀ m₀ ω0 := fun q₀ m₀ => by congr 1; funext i; exact hB_om i
      have hrk_H0_all : ∀ {q' m'₀ : ℕ}, 1 ≤ q' → q' + m'₀ ≤ q + m - 1 → ∀ c : Fin s → ZMod 2, c ≠ 0 →
          2 * (q' + m'₀ - 1) * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω0_alt i).bilin)) := by
        intro q' m'₀ hq' hle c hc; have h1 := hrk c hc; have h2 := hrk_H0 c
        change finrank (ZMod 2) (LinearMap.range (∑ i, c i • (ω i).bilin)) ≤ finrank (ZMod 2) (LinearMap.range (∑ i, c i • (ω0_alt i).bilin)) + 2 * s at h2
        have hbound : 2 * (q' + m'₀ - 1) * s + 2 + 2 * s ≤ 2 * (q + m - 1) * s + 2 := by
          have := Nat.mul_le_mul_right s (show 2 * (q' + m'₀ - 1) + 2 ≤ 2 * (q + m - 1) by omega)
          rw [Nat.add_mul] at this; omega
        omega
      let C₀ : QSet s q → ExtAlg (1 + s + M) := fun I => mapExt eAdapt m (C I); have hC₀_hom : ∀ I, ExtAlg.IsHomog m (C₀ I) := fun I => mapExt_isHomog eAdapt m (C I)
      have hC₀_syz : qfoldWedge ωE C₀ = 0 := by
        have h1 := mapExt_qfoldWedge eAdapt ωN hωN_hom C hChom
        have hωEq : (fun i => mapExt eAdapt 2 (ωN i)) = ωE := funext fun i => by dsimp only [ωN, ωE]; rw [mapExt_toExtAlg, alt2ToAltForm_pullAlt2]
        rw [hsyz, mapExt_zero, hωEq] at h1; exact h1.symm
      -- **Inner Induction on `r = 0, 1, ..., m + 1`:**
      -- Show `∃ G ∈ trivQFoldSubmodule q m ωE`, `C' := C₀ + G` vanishes on `coeffA · S` (`|S| ≤ r`) and `coeffB · T` (`|T| < r`)!
      have hInv : ∀ r : ℕ, ∃ G ∈ trivQFoldSubmodule q m ωE, (∀ I S, S.card ≤ r → coeffA ((C₀ + G) I) S = 0) ∧
          (∀ I T, T.card < r → coeffB ((C₀ + G) I) T = 0) := by
        intro r
        induction r with
        | zero =>
          -- `r = 0`: kill `coeffA · ∅` via IH `Star(q, m - 1)` and `lift_trivQFold_A` at `S = ∅`!
          let A0 : QSet s q → ExtAlg M := fun I => coeffA (C₀ I) ∅
          have hA0_hom : ∀ I, ExtAlg.IsHomog (m - 1) (A0 I) := fun I => by simpa using (coeffA_isHomog (hC₀_hom I) ∅).2 (by simp; omega)
          have hA0_syz : qfoldWedge ω0 A0 = 0 := by
            have h0 : coeffA (qfoldWedge ωE C₀) ∅ = 0 := by rw [hC₀_syz]; rfl
            unfold qfoldWedge at h0 ⊢; rw [coeffA_sum] at h0; rw [← h0]
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [coeffA_mul_prod_leading ωE hA_om (r := 0) (fun S hS => by omega) (fun T hT => by omega) I.1 ∅ Finset.card_empty]
            simp only [Finset.sum_empty, add_zero, A0]; congr 1; exact Finset.prod_congr rfl fun i _ => (hB_om i).symm
          have hA0_triv : A0 ∈ trivQFoldSubmodule q (m - 1 - 0) (fun i => coeffB (ωE i) ∅) := by rw [Nat.sub_zero, htriv_eq]; exact ih hq (by omega) ω0_alt (hrk_H0_all hq (by omega)) A0 hA0_hom hA0_syz
          obtain ⟨G, hG, _, _, hGA⟩ := lift_trivQFold_A ωE ∅ Finset.card_empty (by omega : 0 + 1 ≤ m) hA0_triv
          refine ⟨G, hG, fun I S hS => ?_, fun _ _ hT => by omega⟩
          have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega); subst hS0; simp only [Pi.add_apply, coeffA_add, hGA I ∅ Finset.card_empty, ↓reduceIte]; exact ExtAlg.add_self_eq_zero _
        | succ r' ihr =>
          obtain ⟨G₁, hG₁, hA₁, hB₁⟩ := ihr; let C₁ := C₀ + G₁; have hC₁_hom : ∀ I, ExtAlg.IsHomog m (C₁ I) := fun I => ExtAlg.isHomog_add (hC₀_hom I) ((trivQFold_isHomog_and_syzygy hωE_hom hG₁).1 I)
          have hC₁_syz : qfoldWedge ωE C₁ = 0 := by rw [qfoldWedge_add, hC₀_syz, (trivQFold_isHomog_and_syzygy hωE_hom hG₁).2, add_zero]
          -- **Stage 1: kill `coeffB (C₁ ·) T` for all `|T| = r'` while preserving `hA₁` and `hB₁`!**
          have hStage1 : ∃ G₂ ∈ trivQFoldSubmodule q m ωE, (∀ I S, S.card ≤ r' → coeffA ((C₁ + G₂) I) S = 0) ∧
              (∀ I T, T.card ≤ r' → coeffB ((C₁ + G₂) I) T = 0) := by
            by_cases hr'0 : r' = 0
            · -- **`r' = 0` (the crucial `r = 1` step!):** Kill `coeffB (C₁ ·) ∅`!
              subst hr'0
              -- Step 1a: show EVERY `coeffB (C₁ I) ∅` lies in `∑ j, Λ^{m-2} * ω0 j`!
              have hB0_span : ∀ I : QSet s q, ∃ E : Fin s → ExtAlg M,
                  (∀ j, ExtAlg.IsHomog (m - 2) (E j)) ∧ coeffB (C₁ I) ∅ = ∑ j : Fin s, E j * ω0 j := by
                -- From `coeffA (qfoldWedge ωE C₁) {a} = 0` for any `a : Fin s`:
                have hEq_a : ∀ a : Fin s, (∑ I : QSet s q, if a ∈ I.1 then coeffB (C₁ I) ∅ * ∏ i ∈ I.1.erase a, ω0 i else 0) +
                    (∑ I : QSet s q, coeffA (C₁ I) {a} * ∏ i ∈ I.1, ω0 i) = 0 := fun a => by
                  have h0 : coeffA (qfoldWedge ωE C₁) {a} = 0 := by rw [hC₁_syz]; rfl
                  unfold qfoldWedge at h0; rw [coeffA_sum] at h0
                  trans (∑ I : QSet s q, coeffA (C₁ I * ∏ i ∈ I.1, ωE i) {a})
                  · rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun I _ => ?_
                    rw [coeffA_mul_prod_leading ωE hA_om (r := 1) (fun S hS => hA₁ I S (by omega))
                      (fun T hT => by omega) I.1 {a} (Finset.card_singleton a),
                      Finset.sum_singleton, Finset.erase_singleton]
                    conv_rhs => rw [add_comm]
                    congr 1
                    · by_cases haI : a ∈ I.1
                      · simp only [haI, ↓reduceIte]; congr 1; exact Finset.prod_congr rfl fun i _ => (hB_om i).symm
                      · simp only [haI, ↓reduceIte]
                    · congr 1; exact Finset.prod_congr rfl fun i _ => (hB_om i).symm
                  · exact h0
                by_cases hq1 : q = 1
                · subst hq1; intro I
                  obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp I.2; have hIa : I = ⟨{a}, Finset.card_singleton a⟩ := Subtype.ext haEq; have heq := hEq_a a
                  have h1 : (∑ K : QSet s 1, if a ∈ K.1 then coeffB (C₁ K) ∅ * ∏ i ∈ K.1.erase a, ω0 i else 0) =
                      coeffB (C₁ I) ∅ := by
                    rw [Finset.sum_eq_single I]
                    · simp [hIa]
                    · intro K _ hKI
                      have hnot : a ∉ K.1 := fun hm => hKI (Subtype.ext (by
                        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp K.2
                        rw [hb, Finset.mem_singleton] at hm; subst hm; rw [hb, haEq]))
                      simp [hnot]
                    · intro hm; exact absurd (Finset.mem_univ I) hm
                  have h2 : (∑ K : QSet s 1, coeffA (C₁ K) {a} * ∏ i ∈ K.1, ω0 i) =
                      ∑ j : Fin s, coeffA (C₁ ⟨{j}, Finset.card_singleton j⟩) {a} * ω0 j := by
                    refine Finset.sum_bij (fun K _ => (Finset.card_eq_one.mp K.2).choose)
                      (fun _ _ => Finset.mem_univ _)
                      (fun K₁ _ K₂ _ hEq => Subtype.ext (by
                        rw [(Finset.card_eq_one.mp K₁.2).choose_spec, (Finset.card_eq_one.mp K₂.2).choose_spec, hEq]))
                      (fun j _ => ⟨⟨{j}, Finset.card_singleton j⟩, Finset.mem_univ _, Finset.singleton_injective (Finset.card_eq_one.mp (Finset.card_singleton j)).choose_spec.symm⟩)
                      (fun K _ => by
                        set j := (Finset.card_eq_one.mp K.2).choose; have hKj : K.1 = {j} := (Finset.card_eq_one.mp K.2).choose_spec
                        have hKeq : K = ⟨{j}, Finset.card_singleton j⟩ := Subtype.ext hKj
                        rw [hKeq, Finset.prod_singleton])
                  rw [h1, h2] at heq
                  refine ⟨fun j => coeffA (C₁ ⟨{j}, Finset.card_singleton j⟩) {a}, fun j => by
                    have h := (coeffA_isHomog (hC₁_hom ⟨{j}, Finset.card_singleton j⟩) {a}).2 (by simp; omega)
                    rwa [Finset.card_singleton, show m - 1 - 1 = m - 2 by omega] at h, ?_⟩
                  have hsum := congrArg (· + ∑ j : Fin s, coeffA (C₁ ⟨{j}, Finset.card_singleton j⟩) {a} * ω0 j) heq; simpa [add_assoc, ExtAlg.add_self_eq_zero] using hsum
                · -- `q ≥ 2`: reduce `hEq_a a` to a `(q - 1, m)` syzygy on `Fin (s - 1)` via `pushMin`!
                  have hq2 : 2 ≤ q := by omega
                  intro I; let a : Fin s := I.1.min' (Finset.card_pos.mp (by omega)); have haI : a ∈ I.1 := Finset.min'_mem I.1 _; obtain ⟨emb, hemb_ne, hemb_surj⟩ := exists_emb_avoiding a
                  let ω0_sub : Fin (s - 1) → ExtAlg M := fun j => ω0 (emb j)
                  let liftIns : QSet (s - 1) (q - 1) → QSet s q := fun I' =>
                    ⟨insert a (I'.1.map emb), by
                      have hnot : a ∉ I'.1.map emb := fun hm => by
                        rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact hemb_ne j hj
                      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, I'.2]; omega⟩
                  let liftAvoid : QSet (s - 1) ((q - 1) + 1) → QSet s q := fun K' => ⟨K'.1.map emb, by rw [Finset.card_map, K'.2]; omega⟩
                  let D_a : QSet (s - 1) (q - 1) → ExtAlg M := fun I' =>
                    coeffB (C₁ (liftIns I')) ∅ +
                    coeffA (C₁ (liftIns I')) {a} * ω0 a +
                    pushMin ω0_sub (fun K' => coeffA (C₁ (liftAvoid K')) {a}) I'
                  have hDa_hom : ∀ I', ExtAlg.IsHomog m (D_a I') := fun I' => by
                    have h1 : ExtAlg.IsHomog m (coeffB (C₁ (liftIns I')) ∅) := by simpa using (coeffB_isHomog (hC₁_hom _) ∅).2 (by simp)
                    have h2 : ExtAlg.IsHomog m (coeffA (C₁ (liftIns I')) {a} * ω0 a) := by
                      have ha' : ExtAlg.IsHomog (m - 2) (coeffA (C₁ (liftIns I')) {a}) := by
                        have h := (coeffA_isHomog (hC₁_hom (liftIns I')) {a}).2 (by simp; omega)
                        rwa [Finset.card_singleton, show m - 1 - 1 = m - 2 by omega] at h
                      have hm' := ExtAlg.isHomog_mul ha' (hω0_hom a); rw [show m - 2 + 2 = m by omega] at hm'; exact hm'
                    have h3 : ExtAlg.IsHomog m (pushMin ω0_sub (fun K' => coeffA (C₁ (liftAvoid K')) {a}) I') := by
                      unfold pushMin
                      refine ExtAlg.isHomog_sum _ _ fun K' _ => ?_
                      dsimp only; split_ifs
                      · have ha' : ExtAlg.IsHomog (m - 2) (coeffA (C₁ (liftAvoid K')) {a}) := by
                          have h := (coeffA_isHomog (hC₁_hom (liftAvoid K')) {a}).2 (by simp; omega)
                          rwa [Finset.card_singleton, show m - 1 - 1 = m - 2 by omega] at h
                        have hm' := ExtAlg.isHomog_mul ha' (hω0_hom (emb (K'.1.min' (Finset.card_pos.mp (by omega)))))
                        rw [show m - 2 + 2 = m by omega] at hm'; exact hm'
                      · exact ExtAlg.isHomog_zero m
                    exact ExtAlg.isHomog_add (ExtAlg.isHomog_add h1 h2) h3
                  have hDa_syz : qfoldWedge ω0_sub D_a = 0 := by
                    have h1 : qfoldWedge ω0_sub D_a = qfoldWedge ω0_sub (fun I' => coeffB (C₁ (liftIns I')) ∅) + qfoldWedge ω0_sub (fun I' => coeffA (C₁ (liftIns I')) {a} * ω0 a) +
                        qfoldWedge ω0_sub (fun K' => coeffA (C₁ (liftAvoid K')) {a}) := by
                      rw [← qfoldWedge_pushMin ω0_sub (fun K' => coeffA (C₁ (liftAvoid K')) {a})]; unfold qfoldWedge D_a; simp_rw [add_mul, Finset.sum_add_distrib]
                    -- Reindex each of the 3 pieces back to `QSet s q`!
                    have hbij_in : ∀ (f : QSet s q → ExtAlg M), (∑ I' : QSet (s - 1) (q - 1), f (liftIns I') * ∏ j ∈ I'.1, ω0_sub j) =
                        ∑ K : QSet s q, if a ∈ K.1 then f K * ∏ i ∈ K.1.erase a, ω0 i else 0 := fun f => by
                      rw [← Finset.sum_filter (p := fun K : QSet s q => a ∈ K.1)]
                      refine Finset.sum_bij (fun I' _ => liftIns I')
                        (fun I' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
                        (fun I₁ _ I₂ _ hEq => Subtype.ext (by
                          have h1 := congrArg Subtype.val hEq; dsimp only [liftIns] at h1
                          have hnot1 : a ∉ I₁.1.map emb := fun hm => by rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact hemb_ne j hj
                          have hnot2 : a ∉ I₂.1.map emb := fun hm => by rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact hemb_ne j hj
                          have hmap := congrArg (fun S => S.erase a) h1; rw [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at hmap; ext j; constructor <;> intro hj
                          · have : emb j ∈ I₂.1.map emb := hmap ▸ Finset.mem_map.mpr ⟨j, hj, rfl⟩
                            rcases Finset.mem_map.mp this with ⟨j', hj', he⟩; exact (emb.injective he) ▸ hj'
                          · have : emb j ∈ I₁.1.map emb := hmap.symm ▸ Finset.mem_map.mpr ⟨j, hj, rfl⟩
                            rcases Finset.mem_map.mp this with ⟨j', hj', he⟩; exact (emb.injective he) ▸ hj'))
                        (fun K hK => by
                          have haK := (Finset.mem_filter.mp hK).2; let S' : Finset (Fin (s - 1)) := Finset.univ.filter fun j => emb j ∈ K.1
                          have hmap : S'.map emb = K.1.erase a := by
                            ext i; simp only [Finset.mem_map, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                            constructor
                            · rintro ⟨j, hj, rfl⟩; exact ⟨hemb_ne j, hj⟩
                            · rintro ⟨hne, hiK⟩; obtain ⟨j, rfl⟩ := hemb_surj i hne; exact ⟨j, hiK, rfl⟩
                          have hcard : S'.card = q - 1 := by have := congrArg Finset.card hmap; rw [Finset.card_map, Finset.card_erase_of_mem haK, K.2] at this; exact this
                          exact ⟨⟨S', hcard⟩, Finset.mem_univ _, Subtype.ext (by dsimp only [liftIns]; rw [hmap, Finset.insert_erase haK])⟩)
                        (fun I' _ => by
                          have hnot : a ∉ I'.1.map emb := fun hm => by rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact hemb_ne j hj
                          dsimp only [liftIns]; rw [Finset.erase_insert hnot, Finset.prod_map])
                    have hbij_out : ∀ (f : QSet s q → ExtAlg M), (∑ K' : QSet (s - 1) ((q - 1) + 1), f (liftAvoid K') * ∏ j ∈ K'.1, ω0_sub j) =
                        ∑ K : QSet s q, if a ∉ K.1 then f K * ∏ i ∈ K.1, ω0 i else 0 := fun f => by
                      rw [← Finset.sum_filter (p := fun K : QSet s q => a ∉ K.1)]
                      refine Finset.sum_bij (fun K' _ => liftAvoid K')
                        (fun K' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm => by
                          rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact hemb_ne j hj⟩)
                        (fun K₁ _ K₂ _ hEq => Subtype.ext (by
                          have hmap := congrArg Subtype.val hEq; dsimp only [liftAvoid] at hmap; ext j; constructor <;> intro hj
                          · have : emb j ∈ K₂.1.map emb := hmap ▸ Finset.mem_map.mpr ⟨j, hj, rfl⟩
                            rcases Finset.mem_map.mp this with ⟨j', hj', he⟩; exact (emb.injective he) ▸ hj'
                          · have : emb j ∈ K₁.1.map emb := hmap.symm ▸ Finset.mem_map.mpr ⟨j, hj, rfl⟩
                            rcases Finset.mem_map.mp this with ⟨j', hj', he⟩; exact (emb.injective he) ▸ hj'))
                        (fun K hK => by
                          have hnaK := (Finset.mem_filter.mp hK).2; let S' : Finset (Fin (s - 1)) := Finset.univ.filter fun j => emb j ∈ K.1
                          have hmap : S'.map emb = K.1 := by
                            ext i; simp only [Finset.mem_map, S', Finset.mem_filter, Finset.mem_univ, true_and]
                            constructor
                            · rintro ⟨j, hj, rfl⟩; exact hj
                            · intro hiK; have hne : i ≠ a := fun h => hnaK (h ▸ hiK)
                              obtain ⟨j, rfl⟩ := hemb_surj i hne; exact ⟨j, hiK, rfl⟩
                          have hcard : S'.card = (q - 1) + 1 := by have := congrArg Finset.card hmap; rw [Finset.card_map, K.2] at this; omega
                          exact ⟨⟨S', hcard⟩, Finset.mem_univ _, Subtype.ext hmap⟩)
                        (fun K' _ => by dsimp only [liftAvoid]; rw [Finset.prod_map])
                    have hp1 : qfoldWedge ω0_sub (fun I' => coeffB (C₁ (liftIns I')) ∅) = ∑ K : QSet s q, if a ∈ K.1 then coeffB (C₁ K) ∅ * ∏ i ∈ K.1.erase a, ω0 i else 0 := hbij_in (fun K => coeffB (C₁ K) ∅)
                    have hp2 : qfoldWedge ω0_sub (fun I' => coeffA (C₁ (liftIns I')) {a} * ω0 a) =
                        ∑ K : QSet s q, if a ∈ K.1 then coeffA (C₁ K) {a} * ∏ i ∈ K.1, ω0 i else 0 := by
                      rw [show qfoldWedge ω0_sub (fun I' => coeffA (C₁ (liftIns I')) {a} * ω0 a) = ∑ K : QSet s q, if a ∈ K.1 then (coeffA (C₁ K) {a} * ω0 a) * ∏ i ∈ K.1.erase a, ω0 i else 0 from
                        hbij_in (fun K => coeffA (C₁ K) {a} * ω0 a)]
                      refine Finset.sum_congr rfl fun K _ => by
                        by_cases haK : a ∈ K.1
                        · simp only [haK, ↓reduceIte, mul_assoc, Finset.mul_prod_erase K.1 ω0 haK]
                        · simp [haK]
                    have hp3 : qfoldWedge ω0_sub (fun K' => coeffA (C₁ (liftAvoid K')) {a}) = ∑ K : QSet s q, if a ∉ K.1 then coeffA (C₁ K) {a} * ∏ i ∈ K.1, ω0 i else 0 := hbij_out (fun K => coeffA (C₁ K) {a})
                    have hp23 : qfoldWedge ω0_sub (fun I' => coeffA (C₁ (liftIns I')) {a} * ω0 a) + qfoldWedge ω0_sub (fun K' => coeffA (C₁ (liftAvoid K')) {a}) =
                        ∑ K : QSet s q, coeffA (C₁ K) {a} * ∏ i ∈ K.1, ω0 i := by
                      rw [hp2, hp3, ← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun K _ => by by_cases haK : a ∈ K.1 <;> simp [haK]
                    rw [h1, add_assoc, hp1, hp23]; exact hEq_a a
                  have hrk_sub : ∀ c' : Fin (s - 1) → ZMod 2, c' ≠ 0 →
                      2 * (q - 1 + m - 1) * (s - 1) + 2 ≤
                        finrank (ZMod 2) (LinearMap.range (∑ j : Fin (s - 1), c' j • (ω0_alt (emb j)).bilin)) := by
                    intro c' hc'; let c : Fin s → ZMod 2 := fun i => if h : i = a then 0 else c' (hemb_surj i h).choose
                    have hc_emb : ∀ j : Fin (s - 1), c (emb j) = c' j := fun j => by
                      dsimp only [c]; simp only [hemb_ne j, ↓reduceDIte]; congr 1; exact emb.injective (hemb_surj (emb j) (hemb_ne j)).choose_spec
                    have hc_ne : c ≠ 0 := fun h0 => hc' (funext fun j => by rw [← hc_emb j, h0]; rfl)
                    have hsum_eq : ∑ j : Fin (s - 1), c' j • (ω0_alt (emb j)).bilin =
                        ∑ i : Fin s, c i • (ω0_alt i).bilin := by
                      symm; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
                      · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ => by rw [hc_emb j]
                      · intro i _ hnot
                        have hia : i = a := by
                          by_contra hne; obtain ⟨j, rfl⟩ := hemb_surj i hne
                          exact hnot (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
                        subst hia; simp [c]
                    rw [hsum_eq]; have h1 := hrk_H0_all (q' := q - 1) (m'₀ := m) (by omega) (by omega) c hc_ne
                    have hbound : 2 * (q - 1 + m - 1) * (s - 1) + 2 ≤ 2 * (q - 1 + m - 1) * s + 2 := by
                      have := Nat.mul_le_mul_left (2 * (q - 1 + m - 1)) (show s - 1 ≤ s by omega); omega
                    omega
                  have hDa_triv := ih (by omega : 1 ≤ q - 1) (by omega : (q - 1) + m ≤ D)
                    (fun j => ω0_alt (emb j)) hrk_sub D_a hDa_hom hDa_syz
                  -- Now pick `I'` with `liftIns I' = I`!
                  let S' : Finset (Fin (s - 1)) := Finset.univ.filter fun j => emb j ∈ I.1
                  have hmap : S'.map emb = I.1.erase a := by
                    ext i; simp only [Finset.mem_map, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                    constructor
                    · rintro ⟨j, hj, rfl⟩; exact ⟨hemb_ne j, hj⟩
                    · rintro ⟨hne, hiI⟩; obtain ⟨j, rfl⟩ := hemb_surj i hne; exact ⟨j, hiI, rfl⟩
                  have hcard : S'.card = q - 1 := by have := congrArg Finset.card hmap; rw [Finset.card_map, Finset.card_erase_of_mem haI, I.2] at this; exact this
                  let I' : QSet (s - 1) (q - 1) := ⟨S', hcard⟩; have hliftI : liftIns I' = I := Subtype.ext (by dsimp only [liftIns, I']; rw [hmap, Finset.insert_erase haI])
                  obtain ⟨Esub, hEsub_hom, hEsub_eq⟩ := trivQFold_coord_mem_span_omega hm2 hDa_triv I'
                  -- Assemble `E : Fin s → ExtAlg M` combining `Esub`, `coeffA (C₁ I) {a}` at `a`, and `pushMin` terms!
                  let E : Fin s → ExtAlg M := fun i =>
                    if h : i = a then
                      coeffA (C₁ I) {a}
                    else
                      let j := (hemb_surj i h).choose
                      Esub j + ∑ K' : QSet (s - 1) ((q - 1) + 1),
                        if K'.1.erase (K'.1.min' (Finset.card_pos.mp (by omega))) = I'.1 ∧ K'.1.min' (Finset.card_pos.mp (by omega)) = j then
                          coeffA (C₁ (liftAvoid K')) {a}
                        else 0
                  refine ⟨E, fun i => ?_, ?_⟩
                  · dsimp only [E]; split_ifs with h
                    · have h1 := (coeffA_isHomog (hC₁_hom I) {a}).2 (by simp; omega)
                      rwa [Finset.card_singleton, show m - 1 - 1 = m - 2 by omega] at h1
                    · refine ExtAlg.isHomog_add (hEsub_hom _) (ExtAlg.isHomog_sum _ _ fun K' _ => ?_)
                      split_ifs
                      · have h1 := (coeffA_isHomog (hC₁_hom (liftAvoid K')) {a}).2 (by simp; omega)
                        rwa [Finset.card_singleton, show m - 1 - 1 = m - 2 by omega] at h1
                      · exact ExtAlg.isHomog_zero _
                  · -- Show `D_a I' + coeffA (C₁ I) {a} * ω0 a + pushMin ... = coeffB (C₁ I) ∅`!
                    have hchar2 : coeffB (C₁ I) ∅ = D_a I' + coeffA (C₁ I) {a} * ω0 a +
                        pushMin ω0_sub (fun K' => coeffA (C₁ (liftAvoid K')) {a}) I' := by
                      dsimp only [D_a]; rw [hliftI]
                      have hadd2 : ∀ x y z : ExtAlg M, (x + y + z) + y + z = x := fun x y z => by
                        calc (x + y + z) + y + z = x + (y + y) + (z + z) := by ring
                        _ = x := by rw [ExtAlg.add_self_eq_zero, ExtAlg.add_self_eq_zero, add_zero, add_zero]
                      exact (hadd2 _ _ _).symm
                    rw [hchar2, hEsub_eq]
                    -- Split `∑ i : Fin s, E i * ω0 i` into `i = a` and `i ∈ range emb`!
                    symm; rw [← Finset.add_sum_erase Finset.univ (fun i => E i * ω0 i) (Finset.mem_univ a)]
                    have hEa : E a * ω0 a = coeffA (C₁ I) {a} * ω0 a := by simp [E]
                    have hrest : (∑ i ∈ Finset.univ.erase a, E i * ω0 i) = (∑ j : Fin (s - 1), Esub j * ω0_sub j) +
                        pushMin ω0_sub (fun K' => coeffA (C₁ (liftAvoid K')) {a}) I' := by
                      have hmap_u : (Finset.univ : Finset (Fin (s - 1))).map emb = Finset.univ.erase a := by
                        ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; exact ⟨fun ⟨j, hj⟩ => hj ▸ hemb_ne j, fun hne => hemb_surj i hne⟩
                      rw [← hmap_u, Finset.sum_map]
                      have hE_emb : ∀ j : Fin (s - 1), E (emb j) * ω0 (emb j) = Esub j * ω0_sub j +
                          ∑ K' : QSet (s - 1) ((q - 1) + 1),
                            if K'.1.erase (K'.1.min' (Finset.card_pos.mp (by omega))) = I'.1 ∧ K'.1.min' (Finset.card_pos.mp (by omega)) = j then
                              coeffA (C₁ (liftAvoid K')) {a} * ω0_sub j
                            else 0 := fun j => by
                        dsimp only [E, ω0_sub]; simp only [hemb_ne j, ↓reduceDIte]; have hch : (hemb_surj (emb j) (hemb_ne j)).choose = j := emb.injective (hemb_surj (emb j) (hemb_ne j)).choose_spec
                        rw [hch, add_mul, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun K' _ => by split_ifs <;> simp
                      simp_rw [hE_emb, Finset.sum_add_distrib]
                      congr 1; rw [Finset.sum_comm]; unfold pushMin
                      refine Finset.sum_congr rfl fun K' _ => ?_
                      let mK := K'.1.min' (Finset.card_pos.mp (by omega)); rw [Finset.sum_eq_single mK]
                      · by_cases hK : K'.1.erase mK = I'.1 <;> simp [hK, mK]
                      · intro j _ hne; simp [Ne.symm hne, mK]
                      · intro hm; exact absurd (Finset.mem_univ mK) hm
                    rw [hEa, hrest]; ring
              -- Step 1b: shift `coeffB (C₁ ·) ∅` by `G_a ∈ trivQFold` into `pushMin ω0 F`!
              obtain ⟨Gb0, hGb0_triv, F, hF_hom, hpush_eq⟩ := exists_triv_shift_to_pushMin hm2 hB0_span
              -- Step 1c: take `coeffB (qfoldWedge ωE C₁) ∅ = 0` ⇒ `qfoldWedge ω0 F = 0`!
              have hF_syz : qfoldWedge ω0 F = 0 := by
                rw [← qfoldWedge_pushMin ω0 F, ← hpush_eq, qfoldWedge_add, (trivQFold_isHomog_and_syzygy hω0_hom hGb0_triv).2, add_zero]
                have h0 : coeffB (qfoldWedge ωE C₁) ∅ = 0 := by rw [hC₁_syz]; rfl
                unfold qfoldWedge at h0 ⊢; rw [coeffB_sum] at h0; rw [← h0]
                refine Finset.sum_congr rfl fun I _ => ?_
                rw [coeffB_mul, Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty, coeffB_prod_empty]; congr 1; exact Finset.prod_congr rfl fun i _ => (hB_om i).symm
              -- Step 1d: apply IH `Star(q + 1, m - 2)` to `F`, then `pushMin_mem_trivQFold`!
              have hF_triv : F ∈ trivQFoldSubmodule (q + 1) (m - 2) ω0 :=
                ih (by omega : 1 ≤ q + 1) (by omega : (q + 1) + (m - 2) ≤ D)
                  ω0_alt (hrk_H0_all (q' := q + 1) (m'₀ := m - 2) (by omega) (by omega)) F hF_hom hF_syz
              have hB0_triv : (fun I => coeffB (C₁ I) ∅) ∈ trivQFoldSubmodule q (m - 0) (fun i => coeffB (ωE i) ∅) := by
                rw [Nat.sub_zero, htriv_eq]; have hpush_triv : pushMin ω0 F ∈ trivQFoldSubmodule q m ω0 := pushMin_mem_trivQFold hm2 hω0_hom hF_triv
                have hEq : (fun I => coeffB (C₁ I) ∅) = pushMin ω0 F + Gb0 := by rw [← hpush_eq, add_assoc]; have h0 : Gb0 + Gb0 = 0 := funext fun I => ExtAlg.add_self_eq_zero _; rw [h0, add_zero]
                rw [hEq]; exact Submodule.add_mem _ hpush_triv hGb0_triv
              obtain ⟨G₂, hG₂, hG₂A, _, hG₂B⟩ := lift_trivQFold_B ωE hA_om ∅ Finset.card_empty (by omega) hB0_triv
              refine ⟨G₂, hG₂, fun I S hS => ?_, fun I T hT => ?_⟩
              · rw [Pi.add_apply, coeffA_add, hA₁ I S hS, hG₂A I S hS, add_zero]
              · have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
                subst hT0; simp only [Pi.add_apply, coeffB_add, hG₂B I ∅ Finset.card_empty, ↓reduceIte]; exact ExtAlg.add_self_eq_zero _
            · -- **`r' ≥ 1`:** For EVERY `T` with `|T| = r'`, `coeffB (qfoldWedge ωE C₁) T = 0` directly gives a `(q, m - r')` syzygy!
              have hr'_pos : 1 ≤ r' := by omega
              let Tset : Finset (Finset (Fin s)) := Finset.univ.filter fun T : Finset (Fin s) => T.card = r'
              have hLiftT : ∀ T ∈ Tset, ∃ GT ∈ trivQFoldSubmodule q m ωE, (∀ I S, S.card ≤ r' → coeffA (GT I) S = 0) ∧ (∀ I T', T'.card < r' → coeffB (GT I) T' = 0) ∧
                  (∀ I T', T'.card = r' → coeffB (GT I) T' = if T' = T then coeffB (C₁ I) T else 0) := fun T hT => by
                have hTc : T.card = r' := (Finset.mem_filter.mp hT).2
                by_cases hrm : m < r'
                · refine ⟨0, Submodule.zero_mem _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun I T' _ => ?_⟩
                  have h0 : coeffB (C₁ I) T = 0 := (coeffB_isHomog (hC₁_hom I) T).1 (by omega); simp [h0]
                · let BT : QSet s q → ExtAlg M := fun I => coeffB (C₁ I) T
                  have hBT_hom : ∀ I, ExtAlg.IsHomog (m - r') (BT I) := fun I => by simpa [hTc] using (coeffB_isHomog (hC₁_hom I) T).2 (by omega)
                  have hBT_syz : qfoldWedge ω0 BT = 0 := by
                    have h0 : coeffB (qfoldWedge ωE C₁) T = 0 := by rw [hC₁_syz]; rfl
                    unfold qfoldWedge at h0 ⊢; rw [coeffB_sum] at h0; rw [← h0]
                    refine Finset.sum_congr rfl fun I _ => ?_
                    rw [coeffB_mul_leading (fun T' hT' => hB₁ I T' hT') T hTc, coeffB_prod_empty]; congr 1; exact Finset.prod_congr rfl fun i _ => (hB_om i).symm
                  have hBT_triv : BT ∈ trivQFoldSubmodule q (m - r') (fun i => coeffB (ωE i) ∅) := by rw [htriv_eq]; exact ih hq (by omega) ω0_alt (hrk_H0_all hq (by omega)) BT hBT_hom hBT_syz
                  exact lift_trivQFold_B ωE hA_om T hTc (by omega) hBT_triv
              choose GT hGT_mem hGT_A hGT_B1 hGT_B2 using hLiftT; let G₂ : QSet s q → ExtAlg (1 + s + M) := ∑ T ∈ Tset.attach, GT T.1 T.2
              have hG₂_mem : G₂ ∈ trivQFoldSubmodule q m ωE := Submodule.sum_mem _ fun T _ => hGT_mem T.1 T.2
              refine ⟨G₂, hG₂_mem, fun I S hS => ?_, fun I T' hT' => ?_⟩
              · rw [Pi.add_apply, coeffA_add, hA₁ I S hS, zero_add]
                dsimp only [G₂]; rw [Finset.sum_apply, coeffA_sum]; exact Finset.sum_eq_zero fun T _ => hGT_A T.1 T.2 I S hS
              · by_cases hlt : T'.card < r'
                · rw [Pi.add_apply, coeffB_add, hB₁ I T' hlt, zero_add]
                  dsimp only [G₂]; rw [Finset.sum_apply, coeffB_sum]; exact Finset.sum_eq_zero fun T _ => hGT_B1 T.1 T.2 I T' hlt
                · have hEq : T'.card = r' := by omega
                  have hT'mem : T' ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
                  rw [Pi.add_apply, coeffB_add]; dsimp only [G₂]; rw [Finset.sum_apply, coeffB_sum]; rw [Finset.sum_eq_single ⟨T', hT'mem⟩]
                  · rw [hGT_B2 T' hT'mem I T' hEq]; simp only [↓reduceIte]; exact ExtAlg.add_self_eq_zero _
                  · intro T _ hne
                    have hne' : T' ≠ T.1 := fun h => hne (Subtype.ext h.symm); rw [hGT_B2 T.1 T.2 I T' hEq]; simp [hne']
                  · intro hm; exact absurd (Finset.mem_attach Tset ⟨T', hT'mem⟩) hm
          -- **Stage 2: now `coeffB (C₂ ·) T = 0` for ALL `|T| ≤ r'`, so kill `coeffA (C₂ ·) S` for ALL `|S| = r' + 1`!**
          obtain ⟨G₂, hG₂, hA₂, hB₂⟩ := hStage1; let C₂ := C₁ + G₂; have hC₂_hom : ∀ I, ExtAlg.IsHomog m (C₂ I) := fun I => ExtAlg.isHomog_add (hC₁_hom I) ((trivQFold_isHomog_and_syzygy hωE_hom hG₂).1 I)
          have hC₂_syz : qfoldWedge ωE C₂ = 0 := by rw [qfoldWedge_add, hC₁_syz, (trivQFold_isHomog_and_syzygy hωE_hom hG₂).2, add_zero]
          let Sset : Finset (Finset (Fin s)) := Finset.univ.filter fun S : Finset (Fin s) => S.card = r' + 1
          have hLiftS : ∀ S ∈ Sset, ∃ GS ∈ trivQFoldSubmodule q m ωE, (∀ I T, coeffB (GS I) T = 0) ∧ (∀ I S', S'.card < r' + 1 → coeffA (GS I) S' = 0) ∧
              (∀ I S', S'.card = r' + 1 → coeffA (GS I) S' = if S' = S then coeffA (C₂ I) S else 0) := fun S hS => by
            have hSc : S.card = r' + 1 := (Finset.mem_filter.mp hS).2
            by_cases hrm : m < r' + 2
            · refine ⟨0, Submodule.zero_mem _, fun _ _ => rfl, fun _ _ _ => rfl, fun I S' _ => ?_⟩
              have h0 : coeffA (C₂ I) S = 0 := (coeffA_isHomog (hC₂_hom I) S).1 (by omega); simp [h0]
            · let AS : QSet s q → ExtAlg M := fun I => coeffA (C₂ I) S
              have hAS_hom : ∀ I, ExtAlg.IsHomog (m - 1 - (r' + 1)) (AS I) := fun I => by simpa [hSc] using (coeffA_isHomog (hC₂_hom I) S).2 (by omega)
              have hAS_syz : qfoldWedge ω0 AS = 0 := by
                have h0 : coeffA (qfoldWedge ωE C₂) S = 0 := by rw [hC₂_syz]; rfl
                unfold qfoldWedge at h0 ⊢; rw [coeffA_sum] at h0; rw [← h0]
                refine Finset.sum_congr rfl fun I _ => ?_
                rw [coeffA_mul_prod_leading ωE hA_om (r := r' + 1)
                  (fun S' hS' => hA₂ I S' (by omega)) (fun T hT => hB₂ I T (by omega)) I.1 S hSc]
                have hsum0 : (∑ a ∈ S, if a ∈ I.1 then coeffB (C₂ I) (S.erase a) * ∏ i ∈ I.1.erase a, coeffB (ωE i) ∅ else 0) = 0 :=
                  Finset.sum_eq_zero fun a ha => by
                    have hcard : (S.erase a).card ≤ r' := by rw [Finset.card_erase_of_mem ha, hSc]; omega
                    rw [hB₂ I (S.erase a) hcard, zero_mul]; split_ifs <;> rfl
                rw [hsum0, add_zero]; congr 1; exact Finset.prod_congr rfl fun i _ => (hB_om i).symm
              have hAS_triv : AS ∈ trivQFoldSubmodule q (m - 1 - (r' + 1)) (fun i => coeffB (ωE i) ∅) := by rw [htriv_eq]; exact ih hq (by omega) ω0_alt (hrk_H0_all hq (by omega)) AS hAS_hom hAS_syz
              exact lift_trivQFold_A ωE S hSc (by omega) hAS_triv
          choose GS hGS_mem hGS_B hGS_A1 hGS_A2 using hLiftS; let G₃ : QSet s q → ExtAlg (1 + s + M) := ∑ S ∈ Sset.attach, GS S.1 S.2
          have hG₃_mem : G₃ ∈ trivQFoldSubmodule q m ωE := Submodule.sum_mem _ fun S _ => hGS_mem S.1 S.2
          refine ⟨G₁ + G₂ + G₃, Submodule.add_mem _ (Submodule.add_mem _ hG₁ hG₂) hG₃_mem, fun I S' hS' => ?_, fun I T' hT' => ?_⟩
          · have hCeq : C₀ + (G₁ + G₂ + G₃) = C₂ + G₃ := by dsimp only [C₂, C₁]; abel
            rw [hCeq, Pi.add_apply, coeffA_add]
            by_cases hlt : S'.card < r' + 1
            · rw [hA₂ I S' (by omega), zero_add]
              dsimp only [G₃]; rw [Finset.sum_apply, coeffA_sum]; exact Finset.sum_eq_zero fun S _ => hGS_A1 S.1 S.2 I S' hlt
            · have hEq : S'.card = r' + 1 := by omega
              have hS'mem : S' ∈ Sset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩; dsimp only [G₃]; rw [Finset.sum_apply, coeffA_sum, Finset.sum_eq_single ⟨S', hS'mem⟩]
              · rw [hGS_A2 S' hS'mem I S' hEq]; simp only [↓reduceIte]; exact ExtAlg.add_self_eq_zero _
              · intro S _ hne
                have hne' : S' ≠ S.1 := fun h => hne (Subtype.ext h.symm); rw [hGS_A2 S.1 S.2 I S' hEq]; simp [hne']
              · intro hm; exact absurd (Finset.mem_attach Sset ⟨S', hS'mem⟩) hm
          · have hCeq : C₀ + (G₁ + G₂ + G₃) = C₂ + G₃ := by dsimp only [C₂, C₁]; abel
            rw [hCeq, Pi.add_apply, coeffB_add, hB₂ I T' (by omega), zero_add]; dsimp only [G₃]; rw [Finset.sum_apply, coeffB_sum]; exact Finset.sum_eq_zero fun S _ => hGS_B S.1 S.2 I T'
      -- Apply `hInv (m + 1)`: then `(C₀ + G) I` vanishes on EVERY `coeffA` and `coeffB` ⇒ `C₀ = G`!
      obtain ⟨G, hG, hGA, hGB⟩ := hInv (m + 1); have hCG_hom : ∀ I, ExtAlg.IsHomog m ((C₀ + G) I) := fun I => ExtAlg.isHomog_add (hC₀_hom I) ((trivQFold_isHomog_and_syzygy hωE_hom hG).1 I)
      have hC₀_eq_G : C₀ = G := by
        have hzero : ∀ I, (C₀ + G) I = 0 := fun I =>
          extAlg_eq_zero_of_coeffA_coeffB
            (fun S => if hS : S.card ≤ m + 1 then hGA I S hS else (coeffA_isHomog (hCG_hom I) S).1 (by omega))
            (fun T => if hT : T.card < m + 1 then hGB I T hT else (coeffB_isHomog (hCG_hom I) T).1 (by omega))
        funext I
        have h0 := congrArg (· + G I) (hzero I); simpa [Pi.add_apply, add_assoc, ExtAlg.add_self_eq_zero] using h0
      have hC₀_triv : C₀ ∈ trivQFoldSubmodule q m ωE := hC₀_eq_G ▸ hG
      -- Transport `C₀ ∈ trivQFoldSubmodule q m ωE` back to `C ∈ trivQFoldSubmodule q m ωN` via `mapExt eAdapt.symm`!
      have hback := mapExt_trivQFold eAdapt.symm ωE hωE_hom hC₀_triv; have hC_back : (fun I => mapExt eAdapt.symm m (C₀ I)) = C := funext fun I => mapExt_symm_mapExt eAdapt (hChom I)
      have hω_back : (fun i => mapExt eAdapt.symm 2 (ωE i)) = ωN := funext fun i => by
        have h := mapExt_symm_mapExt eAdapt (hωN_hom i)
        have h1 : mapExt eAdapt 2 (ωN i) = ωE i := by dsimp only [ωN, ωE]; rw [mapExt_toExtAlg, alt2ToAltForm_pullAlt2]
        rwa [h1] at h
      rwa [hC_back, hω_back] at hback

/-- `toExtAlg` is invariant under `domDomCongr (finCongr h)`. -/
lemma toExtAlg_domDomCongr {N m₁ m₂ : ℕ} (h : m₁ = m₂) (f : AltFormOn (Fin N → ZMod 2) m₁) :
    toExtAlg (f.domDomCongr (finCongr h)) = toExtAlg f := by
  subst h; ext U; dsimp only [toExtAlg]; split_ifs with hU
  · simp [AlternatingMap.domDomCongr_apply, finCongr]
  · rfl

/-- `AltFormOn E m` is finite-dimensional whenever `E` is finite-dimensional over `𝔽₂`. -/
lemma finiteDimensional_altFormOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (m : ℕ) :
    FiniteDimensional (ZMod 2) (AltFormOn E m) := by
  let N := finrank (ZMod 2) E; let eE : E ≃ₗ[ZMod 2] (Fin N → ZMod 2) := (Module.finBasis (ZMod 2) E).equivFun
  let eAlt : AltFormOn E m ≃ₗ[ZMod 2] AltFormOn (Fin N → ZMod 2) m :=
    { toFun := fun τ => τ.compLinearMap eE.symm.toLinearMap
      invFun := fun σ => σ.compLinearMap eE.toLinearMap
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl
      left_inv := fun τ => by ext v; simp
      right_inv := fun σ => by ext v; simp }
  let S_m := { S : Finset (Fin N) // S.card = m }
  let eS : ExtAlg.homogSubmodule N m ≃ₗ[ZMod 2] (S_m → ZMod 2) :=
    { toFun := fun f S => f.1.coeff S.1
      invFun := fun g =>
        ⟨⟨fun S => if h : S.card = m then g ⟨S, h⟩ else 0⟩, fun S hS => by
          by_contra hne; exact hS (by simp [hne])⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; ext S
        change (if h : S.card = m then f.coeff S else 0) = f.coeff S
        by_cases hS : S.card = m
        · simp [hS]
        · simp only [hS, ↓reduceDIte]; symm; by_contra hne; exact hS (hf S hne)
      right_inv := fun g => funext fun ⟨S, hS⟩ => by simp [hS] }
  exact Module.Finite.equiv ((eAlt.trans (altFormEquivExtHomog N m)).trans eS).symm

/-- **Front A Master Theorem — Universal All-`(s, k)` Exterior Symplectic Koszul Rigidity (`2ks + 2`):**
Over `𝔽₂`, for EVERY `s ≥ 1`, EVERY `k ≥ 1`, and ANY `s` alternating 2-forms `ω_0, …, ω_{s-1}` on
a finite-dimensional `𝔽₂`-vector space `E` satisfying
`∀ c ≠ 0, 2 * k * s + 2 ≤ sympRank(∑ i, c i • ω_i)`:
every `k`-form syzygy `∑ i, ω_i ∧ τ_i = 0` in `Λ^{k+2}(E)` is **100% Koszul-trivial**:
- For `k = 1`: `τ_i = 0` for all `i`.
- For `k ≥ 2`: there exist symmetric `(k - 2)`-forms `A : Fin s → Fin s → AltFormOn E (k - 2)`
  (`A i j = A j i`) such that `τ_i = ∑ j, A i j ∧ ω_j` (with `A i j ∧ ω_j` transported along `k - 2 + 2 = k`). -/
theorem exterior_kform_koszul_rigidity_all_s_k
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s k : ℕ} (_hs : 1 ≤ s) (hk : 1 ≤ k)
    (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * k * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (τ : Fin s → AltFormOn E k)
    (hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) :
    (k = 1 → ∀ i, τ i = 0) ∧
    (∀ (hk2 : 2 ≤ k), ∃ A : Fin s → Fin s → AltFormOn E (k - 2), (∀ i j, A i j = A j i) ∧
      ∀ i : Fin s, τ i =
        (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j))).domDomCongr (finCongr (by omega))) := by
  let N := finrank (ZMod 2) E; let e : E ≃ₗ[ZMod 2] (Fin N → ZMod 2) := (Module.finBasis (ZMod 2) E).equivFun
  -- Transport `ω` and `τ` to `Fin N → ZMod 2` via `e.symm`.
  let ωF : Fin s → Alt2FormOn (Fin N → ZMod 2) := fun i => pullAlt2 e.symm.toLinearMap (ω i); let τF : Fin s → AltFormOn (Fin N → ZMod 2) k := fun i => (τ i).compLinearMap e.symm.toLinearMap
  have hrkF : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * (1 + k - 1) * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ωF i).bilin)) := by
    intro c hc; have h1 := hrk c hc
    have hfin : finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ωF i).bilin)) =
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) := by
      let eDual : (E →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] ((Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
        { toFun := fun φ => φ.comp e.symm.toLinearMap
          invFun := fun ψ => ψ.comp e.toLinearMap
          map_add' := fun _ _ => LinearMap.ext fun _ => rfl
          map_smul' := fun _ _ => LinearMap.ext fun _ => rfl
          left_inv := fun φ => LinearMap.ext fun x => by simp
          right_inv := fun ψ => LinearMap.ext fun y => by simp }
      have hrg : (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)).map eDual.toLinearMap =
          LinearMap.range (∑ i : Fin s, c i • (ωF i).bilin) := by
        ext ψ; simp only [Submodule.mem_map, LinearMap.mem_range]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨e x, LinearMap.ext fun y => by simp [eDual, ωF, pullAlt2]⟩
        · rintro ⟨x, rfl⟩
          exact ⟨(∑ i : Fin s, c i • (ω i).bilin) (e.symm x), ⟨e.symm x, rfl⟩,
            LinearMap.ext fun y => by simp [eDual, ωF, pullAlt2]⟩
      rw [← hrg, eDual.finrank_map_eq]
    rw [hfin]; simpa [show 1 + k - 1 = k by omega] using h1
  let ωN : Fin s → ExtAlg N := fun i => toExtAlg (alt2ToAltForm (ωF i)); let C : QSet s 1 → ExtAlg N := fun I => toExtAlg (τF (Finset.card_eq_one.mp I.2).choose)
  have hC_hom : ∀ I, ExtAlg.IsHomog k (C I) := fun I => toExtAlg_isHomog _
  have hC_syz : qfoldWedge ωN C = 0 := by
    have hsyzF : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ωF i)) (τF i) = 0 := by
      ext v; have h0 := congrArg (fun f : AltFormOn E (2 + k) => f (e.symm ∘ v)) hsyz; simp only [altFormOn_sum_apply, zero_apply] at h0 ⊢; rw [← h0]; refine Finset.sum_congr rfl fun i _ => ?_
      have hw := congrArg (fun f : AltFormOn (Fin N → ZMod 2) (2 + k) => f v)
        (wedgeAlt_compLinearMap e.symm.toLinearMap (alt2ToAltForm (ω i)) (τ i))
      simpa [ωF, τF, alt2ToAltForm_pullAlt2, Function.comp_def] using hw.symm
    have hsum_ext : ∑ i : Fin s, toExtAlg (τF i) * ωN i = 0 := by
      have h0 : toExtAlg (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ωF i)) (τF i)) = 0 := by rw [hsyzF]; ext U; simp [toExtAlg]
      rw [toExtAlg_sum] at h0; rw [← h0]
      refine Finset.sum_congr rfl fun i _ => by rw [toExtAlg_wedgeAlt, mul_comm]
    rw [← hsum_ext]; unfold qfoldWedge
    refine Finset.sum_bij (fun I _ => (Finset.card_eq_one.mp I.2).choose)
      (fun _ _ => Finset.mem_univ _)
      (fun I₁ _ I₂ _ hEq => Subtype.ext (by
        rw [(Finset.card_eq_one.mp I₁.2).choose_spec, (Finset.card_eq_one.mp I₂.2).choose_spec, hEq]))
      (fun i _ => ⟨⟨{i}, Finset.card_singleton i⟩, Finset.mem_univ _, Finset.singleton_injective (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec.symm⟩)
      (fun I _ => by
        set i := (Finset.card_eq_one.mp I.2).choose; have hIi : I.1 = {i} := (Finset.card_eq_one.mp I.2).choose_spec
        rw [hIi, Finset.prod_singleton])
  have hC_triv := exterior_qfold_koszul_rigidity_ext_fin (1 + k) (by omega) (le_refl _) ωF hrkF C hC_hom hC_syz
  have hC_sing : ∀ i : Fin s, C ⟨{i}, Finset.card_singleton i⟩ = toExtAlg (τF i) := fun i => by
    dsimp only [C]; have : (Finset.card_eq_one.mp (Finset.card_singleton i)).choose = i := Finset.singleton_injective (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec.symm; rw [this]
  refine ⟨fun hk1 i => ?_, fun hk2 => ?_⟩
  · subst hk1
    unfold trivQFoldSubmodule at hC_triv; simp only [show (1 : ℕ) < 2 by omega, ↓reduceIte, Submodule.mem_bot] at hC_triv
    have h0 : toExtAlg (τF i) = 0 := by rw [← hC_sing i, hC_triv]; rfl
    have hτF0 : τF i = 0 := by
      have := congrArg (ofExtAlg 1) h0; rw [ofExtAlg_toExtAlg] at this; have hof0 : ofExtAlg 1 (0 : ExtAlg N) = 0 := by simp [ofExtAlg]
      rwa [hof0] at this
    ext v; have h1 := congrArg (fun f : AltFormOn (Fin N → ZMod 2) 1 => f (e ∘ v)) hτF0; simpa [τF, Function.comp_def] using h1
  · -- Extract symmetric `A : Fin s → Fin s → AltFormOn E (k - 2)` from `C ∈ trivQFoldSubmodule 1 k ωN`!
    unfold trivQFoldSubmodule at hC_triv; simp only [show ¬ k < 2 by omega, ↓reduceIte] at hC_triv
    have hSym : ∀ g ∈ Submodule.span (ZMod 2)
        ({ g : QSet s 1 → ExtAlg N |
            ∃ (I : QSet s 1) (a : Fin s) (_ : a ∈ I.1) (α : ExtAlg N), ExtAlg.IsHomog (k - 2) α ∧ g = Pi.single I (α * ωN a) } ∪
         { g : QSet s 1 → ExtAlg N |
            ∃ (J : Finset (Fin s)) (hJ : J.card = 1 + 1) (u v : Fin s) (hu : u ∈ J) (hv : v ∈ J) (α : ExtAlg N), ExtAlg.IsHomog (k - 2) α ∧
              g = Pi.single (⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]⟩ : QSet s 1) (α * ωN u) +
                  Pi.single (⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]⟩ : QSet s 1) (α * ωN v) }),
        ∃ A : Fin s → Fin s → ExtAlg N, (∀ i j, ExtAlg.IsHomog (k - 2) (A i j)) ∧ (∀ i j, A i j = A j i) ∧
          ∀ i : Fin s, g ⟨{i}, Finset.card_singleton i⟩ = ∑ j : Fin s, A i j * ωN j := by
      intro g hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro g (⟨I, a, ha, α, hα, rfl⟩ | ⟨J, hJ, u, v, hu, hv, α, hα, rfl⟩)
        · have hIa : I = ⟨{a}, Finset.card_singleton a⟩ := Subtype.ext (by
            obtain ⟨b, hb⟩ := Finset.card_eq_one.mp I.2
            rw [hb, Finset.mem_singleton] at ha; subst ha; exact hb)
          let A0 : Fin s → Fin s → ExtAlg N := fun i j => if i = a ∧ j = a then α else 0
          refine ⟨A0, fun i j => ?_, fun i j => by dsimp only [A0]; split_ifs <;> tauto, fun i => ?_⟩
          · dsimp only [A0]; split_ifs
            · exact hα
            · exact ExtAlg.isHomog_zero _
          · rw [hIa]
            by_cases hia : i = a
            · rcases hia with rfl; simp only [Pi.single_eq_same]
              rw [Finset.sum_eq_single i]; · simp [A0]
              · intro j _ hja; simp [A0, hja]
              · intro hm; exact absurd (Finset.mem_univ i) hm
            · have hne : (⟨{i}, Finset.card_singleton i⟩ : QSet s 1) ≠ ⟨{a}, Finset.card_singleton a⟩ :=
                fun h => hia (Finset.singleton_injective (congrArg Subtype.val h))
              rw [Pi.single_eq_of_ne hne]; simp [A0, hia]
        · by_cases huv : u = v
          · rcases huv with rfl
            refine ⟨0, fun _ _ => ExtAlg.isHomog_zero _, fun _ _ => rfl, fun i => ?_⟩
            simp only [Pi.add_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero]; exact ExtAlg.add_self_eq_zero _
          · have hJuv : J = {u, v} := by
              have hsub : ({u, v} : Finset (Fin s)) ⊆ J := by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
              exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, hJ])).symm
            have hJu : (⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]⟩ : QSet s 1) = ⟨{v}, Finset.card_singleton v⟩ := by
              apply Subtype.ext; change J.erase u = {v}; rw [hJuv]
              exact Finset.erase_insert (by simp [huv])
            have hJv : (⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]⟩ : QSet s 1) = ⟨{u}, Finset.card_singleton u⟩ := by
              apply Subtype.ext; change J.erase v = {u}; rw [hJuv, Finset.pair_comm]
              exact Finset.erase_insert (by simp [Ne.symm huv])
            let A0 : Fin s → Fin s → ExtAlg N := fun i j => if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then α else 0
            refine ⟨A0, fun i j => ?_, fun i j => by dsimp only [A0]; split_ifs <;> tauto, fun i => ?_⟩
            · dsimp only [A0]; split_ifs
              · exact hα
              · exact ExtAlg.isHomog_zero _
            · simp only [Pi.add_apply, hJu, hJv]
              by_cases hiu : i = u
              · rcases hiu with rfl
                have hne : (⟨{i}, Finset.card_singleton i⟩ : QSet s 1) ≠ ⟨{v}, Finset.card_singleton v⟩ := fun h => huv (Finset.singleton_injective (congrArg Subtype.val h))
                rw [Pi.single_eq_of_ne hne, Pi.single_eq_same, zero_add, Finset.sum_eq_single v]
                · simp [A0]
                · intro j _ hjv; simp [A0, hjv, huv]
                · intro hm; exact absurd (Finset.mem_univ v) hm
              · by_cases hiv : i = v
                · rcases hiv with rfl
                  have hne : (⟨{i}, Finset.card_singleton i⟩ : QSet s 1) ≠ ⟨{u}, Finset.card_singleton u⟩ := fun h => hiu (Finset.singleton_injective (congrArg Subtype.val h))
                  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero, Finset.sum_eq_single u]
                  · simp [A0]
                  · intro j _ hju; simp [A0, hju, hiu]
                  · intro hm; exact absurd (Finset.mem_univ u) hm
                · have hne1 : (⟨{i}, Finset.card_singleton i⟩ : QSet s 1) ≠ ⟨{v}, Finset.card_singleton v⟩ :=
                    fun h => hiv (Finset.singleton_injective (congrArg Subtype.val h))
                  have hne2 : (⟨{i}, Finset.card_singleton i⟩ : QSet s 1) ≠ ⟨{u}, Finset.card_singleton u⟩ := fun h => hiu (Finset.singleton_injective (congrArg Subtype.val h))
                  rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, add_zero]; symm; exact Finset.sum_eq_zero fun j _ => by simp [A0, hiu, hiv]
      · exact ⟨0, fun _ _ => ExtAlg.isHomog_zero _, fun _ _ => rfl, fun _ => by simp⟩
      · rintro x y _ _ ⟨Ax, hAx1, hAx2, hAx3⟩ ⟨Ay, hAy1, hAy2, hAy3⟩
        exact ⟨fun i j => Ax i j + Ay i j,
          fun i j => ExtAlg.isHomog_add (hAx1 i j) (hAy1 i j),
          fun i j => by dsimp only; rw [hAx2 i j, hAy2 i j],
          fun i => by simp [Pi.add_apply, hAx3 i, hAy3 i, add_mul, Finset.sum_add_distrib]⟩
      · rintro c x _ ⟨Ax, hAx1, hAx2, hAx3⟩
        exact ⟨fun i j => c • Ax i j,
          fun i j => ExtAlg.isHomog_smul c (hAx1 i j),
          fun i j => by dsimp only; rw [hAx2 i j],
          fun i => by simp [Pi.smul_apply, hAx3 i, ExtAlg.smul_mul_assoc', Finset.smul_sum]⟩
    obtain ⟨Aext, hAext_hom, hAext_sym, hAext_eq⟩ := hSym C hC_triv; let AF : Fin s → Fin s → AltFormOn (Fin N → ZMod 2) (k - 2) := fun i j => ofExtAlg (k - 2) (Aext i j)
    let A : Fin s → Fin s → AltFormOn E (k - 2) := fun i j => (AF i j).compLinearMap e.toLinearMap
    refine ⟨A, fun i j => by simp only [A, AF, hAext_sym i j], fun i => ?_⟩
    have hk_eq : k - 2 + 2 = k := by omega
    have hEqF : τF i = (∑ j : Fin s, wedgeAlt (AF i j) (alt2ToAltForm (ωF j))).domDomCongr (finCongr hk_eq) := by
      have hEq_ext : toExtAlg (τF i) =
          toExtAlg ((∑ j : Fin s, wedgeAlt (AF i j) (alt2ToAltForm (ωF j))).domDomCongr (finCongr hk_eq)) := by
        rw [toExtAlg_domDomCongr hk_eq, toExtAlg_sum, ← hC_sing i, hAext_eq i]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [toExtAlg_wedgeAlt, toExtAlg_ofExtAlg (hAext_hom i j)]
      have hof := congrArg (ofExtAlg k) hEq_ext
      rwa [ofExtAlg_toExtAlg, ofExtAlg_toExtAlg] at hof
    ext v; have hv := congrArg (fun f : AltFormOn (Fin N → ZMod 2) k => f (e ∘ v)) hEqF
    simp only [τF, AlternatingMap.compLinearMap_apply, LinearEquiv.coe_coe, AlternatingMap.domDomCongr_apply, altFormOn_sum_apply, Function.comp_apply, LinearEquiv.symm_apply_apply] at hv ⊢; rw [hv]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw := congrArg (fun f : AltFormOn E (k - 2 + 2) => f (v ∘ (finCongr hk_eq)))
      (wedgeAlt_compLinearMap e.toLinearMap (AF i j) (alt2ToAltForm (ωF j)))
    have hcomp2 : (alt2ToAltForm (ωF j)).compLinearMap e.toLinearMap = alt2ToAltForm (ω j) := by ext w; simp [ωF, pullAlt2, alt2ToAltForm]
    simpa [A, hcomp2, Function.comp_def] using hw

/-! ### 2.4 Exact `s = 1` Koszul Complex Exactness & Alternating Kernel Dimension Formula -/


/-- Commutativity of `wedgeAlt` up to `domDomCongr (finCongr (add_comm p q))` over `𝔽₂`. -/
lemma wedgeAlt_comm_domDomCongr {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {p q : ℕ}
    (α : AltFormOn E p) (β : AltFormOn E q) :
    (wedgeAlt α β).domDomCongr (finCongr (add_comm p q)) = wedgeAlt β α := by
  let N := finrank (ZMod 2) E; let e : E ≃ₗ[ZMod 2] (Fin N → ZMod 2) := (Module.finBasis (ZMod 2) E).equivFun; let αF := α.compLinearMap e.symm.toLinearMap; let βF := β.compLinearMap e.symm.toLinearMap
  have hF : (wedgeAlt αF βF).domDomCongr (finCongr (add_comm p q)) = wedgeAlt βF αF := by
    have hext : toExtAlg ((wedgeAlt αF βF).domDomCongr (finCongr (add_comm p q))) = toExtAlg (wedgeAlt βF αF) := by rw [toExtAlg_domDomCongr (add_comm p q), toExtAlg_wedgeAlt, toExtAlg_wedgeAlt, mul_comm]
    have := congrArg (ofExtAlg (q + p)) hext
    rwa [ofExtAlg_toExtAlg, ofExtAlg_toExtAlg] at this
  ext v; have hv := congrArg (fun f : AltFormOn (Fin N → ZMod 2) (q + p) => f (e ∘ v)) hF; simp only [AlternatingMap.domDomCongr_apply] at hv ⊢
  have h1 := congrArg (fun f : AltFormOn E (p + q) => f (v ∘ finCongr (add_comm p q)))
    (wedgeAlt_compLinearMap e.toLinearMap αF βF)
  have h2 := congrArg (fun f : AltFormOn E (q + p) => f v) (wedgeAlt_compLinearMap e.toLinearMap βF αF)
  have hα : αF.compLinearMap e.toLinearMap = α := by ext w; simp [αF]
  have hβ : βF.compLinearMap e.toLinearMap = β := by ext w; simp [βF]
  rw [hα, hβ] at h1 h2
  have hL : (wedgeAlt αF βF) ((e ∘ v) ∘ finCongr (add_comm p q)) = (wedgeAlt α β) (v ∘ finCongr (add_comm p q)) := by simpa [Function.comp_def] using h1
  have hR : (wedgeAlt βF αF) (e ∘ v) = (wedgeAlt β α) v := by simpa [Function.comp_def] using h2
  rw [hL, hR] at hv; exact hv

/-- Exactness recurrence at `s = 1`: when `2 * (k + 2) + 2 ≤ sympRank ω`,
`dim ker(ω ∧ · on Λ^{k+2}) + dim ker(ω ∧ · on Λ^k) = C(dim E, k)`. -/
theorem finrank_ker_wedgeLeftAlt2_add_two
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (ω : Alt2FormOn E) (k : ℕ)
    (hrk : 2 * (k + 2) + 2 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin)) :
    finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt2 ω (k + 2))) +
    finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt2 ω k)) =
      Nat.choose (finrank (ZMod 2) E) k := by
  have : FiniteDimensional (ZMod 2) (AltFormOn E k) := finiteDimensional_altFormOn k
  let eDom : AltFormOn E (2 + k) ≃ₗ[ZMod 2] AltFormOn E (k + 2) :=
    { toFun := fun f => f.domDomCongr (finCongr (add_comm 2 k))
      invFun := fun f => f.domDomCongr (finCongr (add_comm k 2))
      map_add' := fun _ _ => by ext v; rfl
      map_smul' := fun _ _ => by ext v; rfl
      left_inv := fun f => by ext v; simp [AlternatingMap.domDomCongr_apply, Function.comp_def]
      right_inv := fun f => by ext v; simp [AlternatingMap.domDomCongr_apply, Function.comp_def] }
  have hker_eq : LinearMap.ker (wedgeLeftAlt2 ω (k + 2)) =
      (LinearMap.range (wedgeLeftAlt2 ω k)).map eDom.toLinearMap := by
    ext τ; simp only [LinearMap.mem_ker, Submodule.mem_map, LinearMap.mem_range]
    constructor
    · intro hτ
      have hrk1 : ∀ c : Fin 1 → ZMod 2, c ≠ 0 →
          2 * (k + 2) * 1 + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin 1, c i • ((fun _ : Fin 1 => ω) i).bilin)) := by
        intro c hc; have hc0 : c 0 = 1 := (zmod2_eq_zero_or_one (c 0)).resolve_left fun h0 => hc (funext fun i => by fin_cases i; exact h0)
        have hsum : (∑ i : Fin 1, c i • ((fun _ : Fin 1 => ω) i).bilin) = ω.bilin := by rw [Fin.sum_univ_one, hc0, one_smul]
        rw [hsum]; simpa using hrk
      have hsyz : ∑ i : Fin 1, wedgeAlt (alt2ToAltForm ((fun _ : Fin 1 => ω) i)) ((fun _ : Fin 1 => τ) i) = 0 := by simpa [wedgeLeftAlt2] using hτ
      have hrig := (exterior_kform_koszul_rigidity_all_s_k (by omega : 1 ≤ 1) (by omega : 1 ≤ k + 2)
        (fun _ : Fin 1 => ω) hrk1 (fun _ : Fin 1 => τ) hsyz).2 (by omega)
      obtain ⟨A, _, hA⟩ := hrig
      refine ⟨wedgeAlt (alt2ToAltForm ω) (A 0 0), ⟨A 0 0, rfl⟩, ?_⟩
      have h0 := hA 0; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h0
      rw [h0]; have hcomm := wedgeAlt_comm_domDomCongr (alt2ToAltForm ω) (A 0 0); ext v; have hEq := congrArg (fun f : AltFormOn E (k + 2) => f v) hcomm
      dsimp only [eDom, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; simpa [AlternatingMap.domDomCongr_apply, finCongr] using hEq
    · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
      -- Show `ω ∧ (ω ∧ α) = 0` via `toExtAlg`!
      let N := finrank (ZMod 2) E; let e : E ≃ₗ[ZMod 2] (Fin N → ZMod 2) := (Module.finBasis (ZMod 2) E).equivFun
      let ωF := (alt2ToAltForm ω).compLinearMap e.symm.toLinearMap; let αF := α.compLinearMap e.symm.toLinearMap
      have h0F : wedgeAlt ωF ((wedgeAlt ωF αF).domDomCongr (finCongr (add_comm 2 k))) = 0 := by
        have hext : toExtAlg (wedgeAlt ωF ((wedgeAlt ωF αF).domDomCongr (finCongr (add_comm 2 k)))) = 0 := by
          rw [toExtAlg_wedgeAlt, toExtAlg_domDomCongr (add_comm 2 k), toExtAlg_wedgeAlt, ← mul_assoc, ExtAlg.mul_self_of_isHomog_pos (by omega) (toExtAlg_isHomog ωF), zero_mul]
        have := congrArg (ofExtAlg (2 + (k + 2))) hext; rw [ofExtAlg_toExtAlg] at this; have hof0 : ofExtAlg (2 + (k + 2)) (0 : ExtAlg N) = 0 := by simp [ofExtAlg]
        rwa [hof0] at this
      ext v; have hv := congrArg (fun f : AltFormOn (Fin N → ZMod 2) (2 + (k + 2)) => f (e ∘ v)) h0F
      have hpull : (wedgeAlt ωF ((wedgeAlt ωF αF).domDomCongr (finCongr (add_comm 2 k)))).compLinearMap e.toLinearMap =
          wedgeAlt (alt2ToAltForm ω) ((wedgeAlt (alt2ToAltForm ω) α).domDomCongr (finCongr (add_comm 2 k))) := by
        rw [wedgeAlt_compLinearMap]; have hω : ωF.compLinearMap e.toLinearMap = alt2ToAltForm ω := by ext w; simp [ωF]
        have hα : αF.compLinearMap e.toLinearMap = α := by ext w; simp [αF]
        have hdomc : ((wedgeAlt ωF αF).domDomCongr (finCongr (add_comm 2 k))).compLinearMap e.toLinearMap =
            (wedgeAlt (alt2ToAltForm ω) α).domDomCongr (finCongr (add_comm 2 k)) := by
          ext w
          have hw := congrArg (fun f : AltFormOn E (2 + k) => f (w ∘ finCongr (add_comm 2 k)))
            (wedgeAlt_compLinearMap e.toLinearMap ωF αF)
          rw [hω, hα] at hw; simpa [AlternatingMap.domDomCongr_apply, Function.comp_def] using hw
        rw [hω, hdomc]
      have hLHS := congrArg (fun f : AltFormOn E (2 + (k + 2)) => f v) hpull; simpa [wedgeLeftAlt2, eDom, Function.comp_def] using hLHS.symm.trans hv
  rw [hker_eq, eDom.finrank_map_eq, LinearMap.finrank_range_add_finrank_ker, finrank_altFormOn]

/-- **Closed-Form All-`k` Alternating Kernel Dimension Formula (`s = 1`):**
Whenever `sympRank(ω) ≥ 2k + 2`, the `k`-form syzygy kernel `ker(τ ↦ ω ∧ τ)` has exact dimension
`∑_{j = 1}^{⌊k/2⌋} (-1)^{j - 1} C(dim E, k - 2j)`. -/
theorem finrank_ker_wedgeLeftAlt2_eq_alt_sum
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (ω : Alt2FormOn E) :
    ∀ k : ℕ, 2 * k + 2 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin) →
      (finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt2 ω k)) : ℤ) =
        ∑ j ∈ Finset.Icc 1 (k / 2), (-1 : ℤ) ^ (j - 1) * (Nat.choose (finrank (ZMod 2) E) (k - 2 * j) : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hrk; rcases k with _ | _ | k'
    · -- `k = 0`: `ω ≠ 0` so `ker = ⊥`, `Icc 1 0 = ∅`!
      have hker0 : LinearMap.ker (wedgeLeftAlt2 ω 0) = ⊥ := by
        rw [eq_bot_iff]; intro τ hτ; rw [Submodule.mem_bot]
        by_contra hne
        have hτ1 : τ Fin.elim0 = 1 := (zmod2_eq_zero_or_one (τ Fin.elim0)).resolve_left fun h0 => hne (by ext v; have : v = Fin.elim0 := funext fun i => Fin.elim0 i; rw [this, h0]; rfl)
        have hω0 : alt2ToAltForm ω = 0 := by
          ext v; have hv := congrArg (fun f : AltFormOn E (2 + 0) => f v) hτ; simp only [wedgeLeftAlt2, LinearMap.coe_mk, AddHom.coe_mk, wedgeAlt_apply, zero_apply] at hv
          let uS : { S // S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin (2 + 0))) } :=
            ⟨Finset.univ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩
          rw [Finset.sum_eq_single uS] at hv
          · have hcomp0 : (fun b : Fin 0 => v ((uS.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp uS.2).2)) b)) = Fin.elim0 := funext fun i => Fin.elim0 i
            have hord : uS.1.orderEmbOfFin (Finset.mem_powersetCard.mp uS.2).2 = OrderIso.refl (Fin 2) :=
              (Finset.orderEmbOfFin_unique' (f := (OrderIso.refl (Fin 2)).toOrderEmbedding) _ fun _ => Finset.mem_univ _).symm
            rw [hcomp0, hτ1, mul_one, hord] at hv; exact hv
          · intro S _ hne; exfalso; apply hne
            exact Subtype.ext (Finset.eq_univ_of_card S.1 (by simpa using (Finset.mem_powersetCard.mp S.2).2))
          · intro hm; exact absurd (Finset.mem_attach _ uS) hm
        have hbil0 : ω.bilin = 0 := LinearMap.ext fun x => LinearMap.ext fun y => by
          have := congrArg (fun f : AltFormOn E 2 => f ![x, y]) hω0; simpa [alt2ToAltForm] using this
        rw [hbil0, LinearMap.range_zero, finrank_bot] at hrk; omega
      rw [hker0]; simp
    · -- `k = 1`: `ker = ⊥` by `exterior_kform_koszul_rigidity_all_s_k` at `s = 1, k = 1`!
      have hker1 : LinearMap.ker (wedgeLeftAlt2 ω 1) = ⊥ := by
        rw [eq_bot_iff]; intro τ hτ; rw [Submodule.mem_bot]
        have hrk1 : ∀ c : Fin 1 → ZMod 2, c ≠ 0 →
            2 * 1 * 1 + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin 1, c i • ((fun _ : Fin 1 => ω) i).bilin)) := by
          intro c hc; have hc0 : c 0 = 1 := (zmod2_eq_zero_or_one (c 0)).resolve_left fun h0 => hc (funext fun i => by fin_cases i; exact h0)
          have hsum : (∑ i : Fin 1, c i • ((fun _ : Fin 1 => ω) i).bilin) = ω.bilin := by rw [Fin.sum_univ_one, hc0, one_smul]
          rw [hsum]; simpa using hrk
        exact (exterior_kform_koszul_rigidity_all_s_k (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)
          (fun _ : Fin 1 => ω) hrk1 (fun _ : Fin 1 => τ) (by simpa [wedgeLeftAlt2] using hτ)).1 rfl 0
      rw [hker1]; simp
    · -- `k = k' + 2`: recurrence + IH on `k'`!
      have hrec := finrank_ker_wedgeLeftAlt2_add_two ω k' hrk; have hih := ih k' (by omega) (by omega)
      have hrecZ : (finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt2 ω (k' + 2))) : ℤ) = (Nat.choose (finrank (ZMod 2) E) k' : ℤ) -
          (finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt2 ω k')) : ℤ) := by omega
      rw [hrecZ, hih]; have hdiv : (k' + 2) / 2 = k' / 2 + 1 := by omega
      rw [hdiv]
      have hsplit : Finset.Icc 1 (k' / 2 + 1) = insert 1 ((Finset.Icc 1 (k' / 2)).image (· + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hj1 : j = 1
          · exact Or.inl hj1
          · exact Or.inr ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨j', ⟨h1, h2⟩, rfl⟩) <;> omega
      have hnot : (1 : ℕ) ∉ (Finset.Icc 1 (k' / 2)).image (· + 1) := by simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]; omega
      rw [hsplit, Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h => by omega)]
      simp only [Nat.sub_self, pow_zero, one_mul, mul_one, Nat.add_sub_cancel, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_; have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1; have hsub : k' + 2 - 2 * (j + 1) = k' - 2 * j := by omega
      have hpow : (-1 : ℤ) ^ j = -((-1 : ℤ) ^ (j - 1)) := by
        have : j = (j - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      rw [hsub, hpow]; ring

/-! ### 2.5 Pointwise-Sharp Galois Obstruction Family `𝔽_{2^s}^{2k}` (`min_rank = 2ks`) & Exact Dichotomy -/

/-- Coordinate-free universal Galois obstruction on `K^{2k}` (`[K : 𝔽₂] = s`, `s ≥ 1, k ≥ 1`):
`Ω = ∑_{j=0}^{k-1} X_{2j} ∧ X_{2j+1}` (exact rank `2ks` on every nonzero `𝔽₂`-linear combination)
and `Τ = X_0 ∧ X_2 ∧ ⋯ ∧ X_{2k-2}` (`Matrix.detRowAlternating` on the `k` even coordinates) yield
a genuine NON-KOSZUL `k`-form syzygy `∑_i ω_i ∧ τ_i = 0`! -/
private lemma galois_kform_obstruction_on_field_space
    (K : Type*) [Field K] [CharP K 2] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) (hdim : finrank (ZMod 2) K = s) :
    ∃ (ωV : Fin s → Alt2FormOn (Fin (2 * k) → K)) (τV : Fin s → AltFormOn (Fin (2 * k) → K) k), (∀ c : Fin s → ZMod 2, c ≠ 0 → finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ωV i).bilin)) = 2 * k * s) ∧
      (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ωV i)) (τV i) = 0) ∧
      (k = 1 → ∃ i, τV i ≠ 0) ∧
      (∀ (hk2 : 2 ≤ k), ¬ ∃ A : Fin s → Fin s → AltFormOn (Fin (2 * k) → K) (k - 2),
        ∀ i : Fin s, τV i =
          (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ωV j))).domDomCongr (finCongr (by omega))) := by
  let V := Fin (2 * k) → K; let b : Module.Basis (Fin s) (ZMod 2) K := (Module.finBasis (ZMod 2) K).reindex (finCongr hdim); let k₀ : Fin s := ⟨0, hs⟩; let tr : K →ₗ[ZMod 2] ZMod 2 := b.coord k₀
  have hV_dim : finrank (ZMod 2) V = 2 * k * s := by rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hdim]
  -- Symplectic 2-form `Ω` over `K` on `V = K^{2k}`.
  let Ω : V → V → K := fun x y =>
    ∑ j : Fin k, (x ⟨2 * j.1, by omega⟩ * y ⟨2 * j.1 + 1, by omega⟩ +
                  x ⟨2 * j.1 + 1, by omega⟩ * y ⟨2 * j.1, by omega⟩)
  have hΩa1 : ∀ x₁ x₂ y, Ω (x₁ + x₂) y = Ω x₁ y + Ω x₂ y := fun x₁ x₂ y => by
    dsimp only [Ω]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by change (x₁ _ + x₂ _) * y _ + (x₁ _ + x₂ _) * y _ = _; ring
  have hΩa2 : ∀ x y₁ y₂, Ω x (y₁ + y₂) = Ω x y₁ + Ω x y₂ := fun x y₁ y₂ => by
    dsimp only [Ω]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by change x _ * (y₁ _ + y₂ _) + x _ * (y₁ _ + y₂ _) = _; ring
  have hΩs1 : ∀ (c : ZMod 2) x y, Ω (c • x) y = c • Ω x y := fun c _ _ => by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [zero_smul, Ω]; exact Finset.sum_eq_zero fun _ _ => by change (0 : K) * _ + (0 : K) * _ = 0; ring
    · simp [Ω]
  have hΩs2 : ∀ (c : ZMod 2) x y, Ω x (c • y) = c • Ω x y := fun c _ _ => by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [zero_smul, Ω]; exact Finset.sum_eq_zero fun _ _ => by change _ * (0 : K) + _ * (0 : K) = 0; ring
    · simp [Ω]
  have hΩ_alt : ∀ x, Ω x x = 0 := fun x =>
    Finset.sum_eq_zero fun j _ => by
      have h : x ⟨2 * j.1, by omega⟩ * x ⟨2 * j.1 + 1, by omega⟩ + x ⟨2 * j.1 + 1, by omega⟩ * x ⟨2 * j.1, by omega⟩ =
          x ⟨2 * j.1, by omega⟩ * x ⟨2 * j.1 + 1, by omega⟩ + x ⟨2 * j.1, by omega⟩ * x ⟨2 * j.1 + 1, by omega⟩ := by ring
      rw [h]; exact CharTwo.add_self_eq_zero _
  let ωV : Fin s → Alt2FormOn V := fun i =>
    { bilin :=
        { toFun := fun x =>
            { toFun := fun y => b.coord i (Ω x y)
              map_add' := fun _ _ => by rw [hΩa2, map_add]
              map_smul' := fun _ _ => by rw [hΩs2, map_smul]; rfl }
          map_add' := fun _ _ => LinearMap.ext fun _ => by change b.coord i (Ω _ _) = _; rw [hΩa1, map_add]; rfl
          map_smul' := fun _ _ => LinearMap.ext fun _ => by change b.coord i (Ω _ _) = _; rw [hΩs1, map_smul]; rfl }
      alt := fun x => by change b.coord i (Ω x x) = 0; rw [hΩ_alt, map_zero] }
  -- Primitive Lagrangian `k`-form `Τ_K = X_0 ∧ X_2 ∧ ⋯ ∧ X_{2k-2}` over `K` via `Matrix.detRowAlternating`!
  let projEven : V →ₗ[K] (Fin k → K) :=
    { toFun := fun v j => v ⟨2 * j.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Τ_K : AlternatingMap K V K (Fin k) := (Matrix.detRowAlternating (R := K) (n := Fin k)).compLinearMap projEven
  let τV : Fin s → AltFormOn V k := fun i =>
    { toFun := fun v => tr (b i * Τ_K v)
      map_update_add' := @fun inst v a x y => by
        cases Subsingleton.elim inst (instDecidableEqFin k)
        rw [Τ_K.map_update_add, mul_add, map_add]
      map_update_smul' := @fun inst v a r x => by
        cases Subsingleton.elim inst (instDecidableEqFin k)
        rcases zmod2_eq_zero_or_one r with rfl | rfl
        · have h0 : (0 : ZMod 2) • x = (0 : K) • x := by simp
          rw [h0, Τ_K.map_update_smul, zero_smul, mul_zero, map_zero]; simp
        · simp
      map_eq_zero_of_eq' := fun v a₁ a₂ hv hne => by
        rw [Τ_K.map_eq_zero_of_eq v hv hne, mul_zero, map_zero] }
  -- 1. Full symplectic rank `2ks` on every nonzero `𝔽₂`-linear combination!
  have hrkV : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ωV i).bilin)) = 2 * k * s := fun c hc => by
    let φ : K →ₗ[ZMod 2] ZMod 2 := ∑ i : Fin s, c i • b.coord i; have ⟨i₀, hi₀⟩ : ∃ i₀, c i₀ ≠ 0 := by by_contra h; push Not at h; exact hc (funext h)
    have hz : φ (b i₀) = 1 := by
      dsimp only [φ]; rw [LinearMap.sum_apply, Finset.sum_eq_single i₀]
      · simp [b.coord_apply, (zmod2_eq_zero_or_one (c i₀)).resolve_left hi₀]
      · intro j _ hji; simp [b.coord_apply, b.repr_self, Ne.symm hji]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    have hker_bot : LinearMap.ker (∑ i : Fin s, c i • (ωV i).bilin) = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
      have hx0 : ∀ y : V, φ (Ω x y) = 0 := fun y => by
        have h := LinearMap.congr_fun hx y; simpa [φ, ωV, LinearMap.sum_apply, LinearMap.smul_apply] using h
      let mate : Fin (2 * k) → Fin (2 * k) := fun idx => if h : idx.1 % 2 = 0 then ⟨idx.1 + 1, by omega⟩ else ⟨idx.1 - 1, by omega⟩
      have hΩ_single : ∀ (idx : Fin (2 * k)) (a : K), Ω x (Pi.single (mate idx) a) = x idx * a := fun idx a => by
        let j₀ : Fin k := ⟨idx.1 / 2, by omega⟩
        dsimp only [Ω]; rw [Finset.sum_eq_single j₀]
        · dsimp only [mate]; by_cases hev : idx.1 % 2 = 0
          · simp only [hev, ↓reduceDIte]
            have h0 : (⟨2 * j₀.1, by omega⟩ : Fin (2 * k)) = idx := Fin.ext (by dsimp only [j₀]; omega)
            have h1 : (⟨2 * j₀.1 + 1, by omega⟩ : Fin (2 * k)) = ⟨idx.1 + 1, by omega⟩ := Fin.ext (by dsimp only [j₀]; omega)
            have hne : (⟨2 * j₀.1, by omega⟩ : Fin (2 * k)) ≠ ⟨idx.1 + 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp only [j₀] at this; omega
            rw [h1, Pi.single_eq_same, Pi.single_eq_of_ne hne, h0, mul_zero, add_zero]
          · simp only [hev, ↓reduceDIte]
            have h0 : (⟨2 * j₀.1, by omega⟩ : Fin (2 * k)) = ⟨idx.1 - 1, by omega⟩ := Fin.ext (by dsimp only [j₀]; omega)
            have h1 : (⟨2 * j₀.1 + 1, by omega⟩ : Fin (2 * k)) = idx := Fin.ext (by dsimp only [j₀]; omega)
            have hne : (⟨2 * j₀.1 + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨idx.1 - 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp only [j₀] at this; omega
            rw [h0, Pi.single_eq_same, Pi.single_eq_of_ne hne, h1, mul_zero, zero_add]
        · intro j _ hj
          have hne1 : (⟨2 * j.1, by omega⟩ : Fin (2 * k)) ≠ mate idx := fun h => hj (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp only [mate] at hv; dsimp only [j₀]
            split_ifs at hv <;> (dsimp only at hv; omega)))
          have hne2 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k)) ≠ mate idx := fun h => hj (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp only [mate] at hv; dsimp only [j₀]
            split_ifs at hv <;> (dsimp only at hv; omega)))
          rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, mul_zero, mul_zero, add_zero]
        · intro hm; exact absurd (Finset.mem_univ j₀) hm
      funext idx; by_contra hne
      have h := hx0 (Pi.single (mate idx) ((x idx)⁻¹ * b i₀)); rw [hΩ_single idx, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, hz] at h; exact one_ne_zero h
    have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, c i • (ωV i).bilin); rw [hker_bot, finrank_bot, add_zero, hV_dim] at hrn; exact hrn
  -- 2. Exact `(2 + k)`-form syzygy `∑ i, ωV i ∧ τV i = 0` via repeated-column `(k + 1) × (k + 1)` determinant!
  have hprod_id : ∀ a d : K, ∑ i : Fin s, b.coord i a * tr (b i * d) = tr (a * d) := fun a d => by
    conv_rhs => rw [← b.sum_repr a, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]; rfl
  have hsyzV : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ωV i)) (τV i) = 0 := by
    ext v; simp only [altFormOn_sum_apply, wedgeAlt_apply, zero_apply]; rw [Finset.sum_comm]
    have hstep1' : (∑ S ∈ ((Finset.univ : Finset (Fin (2 + k))).powersetCard 2).attach,
        ∑ i : Fin s, (alt2ToAltForm (ωV i)) (fun a => v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 a)) *
          (τV i) (fun b => v (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp S.2).2) b))) =
        tr (∑ S ∈ ((Finset.univ : Finset (Fin (2 + k))).powersetCard 2).attach,
          Ω (v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 0))
            (v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 1)) *
          Τ_K (v ∘ S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp S.2).2))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun ⟨S, hS⟩ _ => hprod_id _ _
    rw [hstep1']
    suffices hK0 : (∑ S ∈ ((Finset.univ : Finset (Fin (2 + k))).powersetCard 2).attach,
        Ω (v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 0))
          (v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 1)) *
        Τ_K (v ∘ S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp S.2).2))) = 0 by
      rw [hK0, map_zero]
    -- Expand `Ω = ∑_{j : Fin k} Ω_j` and show EACH `j` vanishes via `(k + 1) × (k + 1)` determinant with column `0` = column `j.succ`!
    dsimp only [Ω]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    -- Re-express sum over unordered 2-sets `{a, b}` as sum over ordered pairs `a ≠ b`:
    let p : Fin (2 + k) → K := fun a => v a ⟨2 * j.1, by omega⟩
    let q : Fin (2 + k) → K := fun a => v a ⟨2 * j.1 + 1, by omega⟩
    have hpair_eq : (∑ S ∈ ((Finset.univ : Finset (Fin (2 + k))).powersetCard 2).attach,
        (p (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 0) * q (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 1) + q (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 0) *
         p (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 1)) *
        Τ_K (v ∘ S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp S.2).2))) =
        ∑ b : Fin (2 + k), q b *
          ∑ a ∈ (Finset.univ.erase b).attach,
            p a.1 * Τ_K (v ∘ ({a.1, b} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin
              (card_compl_of_card_eq (Finset.card_pair (Finset.ne_of_mem_erase a.2)))) := by
      -- Split ordered pairs `(a, b)` with `a ≠ b` into `a < b` and `b < a`!
      have hord_sum : (∑ b : Fin (2 + k), q b *
            ∑ a ∈ (Finset.univ.erase b).attach,
              p a.1 * Τ_K (v ∘ ({a.1, b} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin
                (card_compl_of_card_eq (Finset.card_pair (Finset.ne_of_mem_erase a.2))))) =
          (∑ S ∈ ((Finset.univ : Finset (Fin (2 + k))).powersetCard 2).attach, p (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 0) * q (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 1) *
            Τ_K (v ∘ S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp S.2).2))) +
          (∑ S ∈ ((Finset.univ : Finset (Fin (2 + k))).powersetCard 2).attach, q (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 0) * p (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 1) *
            Τ_K (v ∘ S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp S.2).2))) := by
        simp_rw [Finset.mul_sum]
        have hflat : (∑ b : Fin (2 + k), ∑ a ∈ (Finset.univ.erase b).attach,
              q b * (p a.1 * Τ_K (v ∘ ({a.1, b} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin
                (card_compl_of_card_eq (Finset.card_pair (Finset.ne_of_mem_erase a.2)))))) =
            ∑ ab ∈ ((Finset.univ : Finset (Fin (2 + k) × Fin (2 + k))).filter fun ab => ab.1 ≠ ab.2).attach,
              p ab.1.1 * q ab.1.2 * Τ_K (v ∘ ({ab.1.1, ab.1.2} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin
                (card_compl_of_card_eq (Finset.card_pair (Finset.mem_filter.mp ab.2).2))) := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij
            (fun ⟨b, a⟩ _ => ⟨(a.1, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.ne_of_mem_erase a.2⟩⟩)
            (fun _ _ => Finset.mem_attach _ _)
            (fun ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ hEq => by
              have h1 := congrArg (fun x => x.1.1) hEq; have h2 := congrArg (fun x => x.1.2) hEq
              dsimp only at h1 h2; subst h2; congr 1; exact Subtype.ext h1)
            (fun ⟨⟨a, b⟩, hab⟩ _ => ⟨⟨b, ⟨a, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hab).2, Finset.mem_univ _⟩⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩, Subtype.ext rfl⟩)
            (fun ⟨b, a⟩ _ => by ring)
        rw [hflat]; let P := (Finset.univ : Finset (Fin (2 + k) × Fin (2 + k))).filter fun ab => ab.1 ≠ ab.2
        have hsplitP : P.attach =
            (P.attach.filter fun ab => ab.1.1 < ab.1.2) ∪ (P.attach.filter fun ab => ab.1.2 < ab.1.1) := by
          ext ⟨⟨a, b⟩, hab⟩; simp only [Finset.mem_attach, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; exact lt_or_gt_of_ne (Finset.mem_filter.mp hab).2
        have hdisjP : Disjoint (P.attach.filter fun ab => ab.1.1 < ab.1.2) (P.attach.filter fun ab => ab.1.2 < ab.1.1) :=
          Finset.disjoint_left.mpr fun x h1 h2 => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        rw [hsplitP, Finset.sum_union hdisjP]; congr 1
        · refine Finset.sum_bij
            (fun ab hab => ⟨{ab.1.1, ab.1.2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp ab.2).2⟩⟩)
            (fun _ _ => Finset.mem_attach _ _)
            (fun ab₁ hab₁ ab₂ hab₂ hEq => by
              have hlt1 := (Finset.mem_filter.mp hab₁).2; have hlt2 := (Finset.mem_filter.mp hab₂).2; have hset : ({ab₁.1.1, ab₁.1.2} : Finset (Fin (2 + k))) = {ab₂.1.1, ab₂.1.2} := congrArg Subtype.val hEq
              have h1 : ab₁.1.1 ∈ ({ab₂.1.1, ab₂.1.2} : Finset (Fin (2 + k))) := hset ▸ Finset.mem_insert_self _ _
              have h2 : ab₁.1.2 ∈ ({ab₂.1.1, ab₂.1.2} : Finset (Fin (2 + k))) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _); simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              exact Subtype.ext (Prod.ext (by omega) (by omega)))
            (fun ⟨S, hS⟩ _ => by
              have hSc := (Finset.mem_powersetCard.mp hS).2; let a := S.orderEmbOfFin hSc 0; let b := S.orderEmbOfFin hSc 1
              have hlt : a < b := (S.orderEmbOfFin hSc).strictMono (by decide); have hne : a ≠ b := ne_of_lt hlt
              have hS_eq : ({a, b} : Finset (Fin (2 + k))) = S := by
                have hsub : ({a, b} : Finset (Fin (2 + k))) ⊆ S := by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> exact S.orderEmbOfFin_mem hSc _
                exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hSc])
              refine ⟨⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hlt⟩, Subtype.ext hS_eq⟩)
            (fun ab hab => by
              have hlt := (Finset.mem_filter.mp hab).2; have hcard := Finset.card_pair (ne_of_lt hlt)
              have h0 : ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 0 = ab.1.1 := by
                have hm0 := Finset.orderEmbOfFin_mem _ hcard 0; have hm1 := Finset.orderEmbOfFin_mem _ hcard 1
                have ho : ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 0 < ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 1 :=
                  (({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard).strictMono (by decide)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1; rcases hm0 with h | h <;> rcases hm1 with h' | h' <;> omega
              have h1 : ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 1 = ab.1.2 := by
                have hm1 := Finset.orderEmbOfFin_mem _ hcard 1
                have ho : ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 0 < ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 1 :=
                  (({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard).strictMono (by decide)
                rw [h0] at ho; simp only [Finset.mem_insert, Finset.mem_singleton] at hm1; rcases hm1 with h' | h' <;> omega
              simp only [h0, h1])
        · refine Finset.sum_bij
            (fun ab hab => ⟨{ab.1.1, ab.1.2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp ab.2).2⟩⟩)
            (fun _ _ => Finset.mem_attach _ _)
            (fun ab₁ hab₁ ab₂ hab₂ hEq => by
              have hlt1 := (Finset.mem_filter.mp hab₁).2; have hlt2 := (Finset.mem_filter.mp hab₂).2; have hset : ({ab₁.1.1, ab₁.1.2} : Finset (Fin (2 + k))) = {ab₂.1.1, ab₂.1.2} := congrArg Subtype.val hEq
              have h1 : ab₁.1.1 ∈ ({ab₂.1.1, ab₂.1.2} : Finset (Fin (2 + k))) := hset ▸ Finset.mem_insert_self _ _
              have h2 : ab₁.1.2 ∈ ({ab₂.1.1, ab₂.1.2} : Finset (Fin (2 + k))) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _); simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              exact Subtype.ext (Prod.ext (by omega) (by omega)))
            (fun ⟨S, hS⟩ _ => by
              have hSc := (Finset.mem_powersetCard.mp hS).2; let a := S.orderEmbOfFin hSc 0; let b := S.orderEmbOfFin hSc 1
              have hlt : a < b := (S.orderEmbOfFin hSc).strictMono (by decide); have hne : b ≠ a := (ne_of_lt hlt).symm
              have hS_eq : ({b, a} : Finset (Fin (2 + k))) = S := by
                have hsub : ({b, a} : Finset (Fin (2 + k))) ⊆ S := by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> exact S.orderEmbOfFin_mem hSc _
                exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hSc])
              refine ⟨⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hlt⟩, Subtype.ext hS_eq⟩)
            (fun ab hab => by
              have hlt := (Finset.mem_filter.mp hab).2; have hcard := Finset.card_pair (ne_of_lt hlt).symm
              have h0 : ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 0 = ab.1.2 := by
                have hm0 := Finset.orderEmbOfFin_mem _ hcard 0; have hm1 := Finset.orderEmbOfFin_mem _ hcard 1
                have ho : ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 0 < ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 1 :=
                  (({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard).strictMono (by decide)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1; rcases hm0 with h | h <;> rcases hm1 with h' | h' <;> omega
              have h1 : ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 1 = ab.1.1 := by
                have hm1 := Finset.orderEmbOfFin_mem _ hcard 1
                have ho : ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 0 < ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 1 :=
                  (({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard).strictMono (by decide)
                rw [h0] at ho; simp only [Finset.mem_insert, Finset.mem_singleton] at hm1; rcases hm1 with h' | h' <;> omega
              simp only [h0, h1]; ring)
      rw [hord_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hpair_eq]
    refine Finset.sum_eq_zero fun b _ => ?_
    -- Show `∑ a ≠ b, p a * Τ_K (v ∘ {a, b}ᶜ.orderEmb) = 0` via repeated-column `(k + 1) × (k + 1)` determinant!
    suffices hinner : (∑ a ∈ (Finset.univ.erase b).attach,
        p a.1 * Τ_K (v ∘ ({a.1, b} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin
          (card_compl_of_card_eq (Finset.card_pair (Finset.ne_of_mem_erase a.2))))) = 0 by
      rw [hinner, mul_zero]
    have hBcard : (Finset.univ.erase b : Finset (Fin (2 + k))).card = k + 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]; omega
    let embB : Fin (k + 1) ↪o Fin (2 + k) := (Finset.univ.erase b).orderEmbOfFin hBcard
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) K := Matrix.of fun r c => Fin.cases (p (embB r)) (fun c' => v (embB r) ⟨2 * c'.1, by omega⟩) c
    have hM_det : M.det = 0 := Matrix.det_zero_of_column_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm (fun r => rfl); rw [Matrix.det_succ_column_zero] at hM_det
    have hM_eq : (∑ r : Fin (k + 1), (-1 : K) ^ (r : ℕ) * M r 0 * (M.submatrix r.succAbove Fin.succ).det) =
        ∑ a ∈ (Finset.univ.erase b).attach,
          p a.1 * Τ_K (v ∘ ({a.1, b} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin
            (card_compl_of_card_eq (Finset.card_pair (Finset.ne_of_mem_erase a.2)))) := by
      refine Finset.sum_bij (fun r _ => ⟨embB r, (Finset.univ.erase b).orderEmbOfFin_mem hBcard r⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun r₁ _ r₂ _ hEq => embB.injective (congrArg Subtype.val hEq))
        (fun ⟨a, ha⟩ _ => ⟨((Finset.univ.erase b).orderIsoOfFin hBcard).symm ⟨a, ha⟩, Finset.mem_univ _,
          Subtype.ext (congrArg Subtype.val (((Finset.univ.erase b).orderIsoOfFin hBcard).apply_symm_apply ⟨a, ha⟩))⟩)
        (fun r _ => by
          have hneg1 : (-1 : K) = 1 := by have := CharTwo.neg_eq (1 : K); exact this
          rw [hneg1, one_pow, one_mul]; have hMr0 : M r 0 = p (embB r) := rfl; rw [hMr0]; congr 1; have hne_rb : embB r ≠ b := Finset.ne_of_mem_erase ((Finset.univ.erase b).orderEmbOfFin_mem hBcard r)
          have hEmb_eq : (Fin.succAboveOrderEmb r).trans embB =
              ({embB r, b} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.card_pair hne_rb)) := by
            refine Finset.orderEmbOfFin_unique' _ (fun r' => ?_)
            change embB (r.succAbove r') ∈ ({embB r, b} : Finset (Fin (2 + k)))ᶜ; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => r.succAbove_ne r' (embB.injective h), Finset.ne_of_mem_erase ((Finset.univ.erase b).orderEmbOfFin_mem hBcard _)⟩
          change (M.submatrix r.succAbove Fin.succ).det = (Matrix.of fun a c => v ((({embB r, b} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin _) a) ⟨2 * c.1, by omega⟩).det
          congr 1; ext a c
          have ha_eq : embB (r.succAbove a) = ({embB r, b} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin
              (card_compl_of_card_eq (Finset.card_pair hne_rb)) a :=
            congrArg (fun g : Fin k ↪o Fin (2 + k) => g a) hEmb_eq
          simp [M, ha_eq])
    rw [← hM_eq, hM_det]
  -- 3. Non-Koszulness via the Lagrangian `k`-tuple `lag a = e_{2a}`!
  let lag : Fin k → V := fun a => Pi.single ⟨2 * a.1, by omega⟩ (1 : K)
  have hΤ_lag : Τ_K lag = 1 := by
    change (Matrix.of fun a c : Fin k => lag a ⟨2 * c.1, by omega⟩).det = 1
    have h1 : (Matrix.of fun a c : Fin k => lag a ⟨2 * c.1, by omega⟩) = (1 : Matrix (Fin k) (Fin k) K) := by
      ext a c; simp only [Matrix.of_apply, Matrix.one_apply, lag]
      by_cases hac : a = c
      · subst hac; simp
      · have hne : (⟨2 * c.1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * a.1, by omega⟩ := fun h => hac (Fin.ext (by
          have := congrArg Fin.val h; dsimp only at this; omega))
        simp [hac, Pi.single_eq_of_ne hne]
    rw [h1, Matrix.det_one]
  have hτ_lag : τV k₀ lag = 1 := by change tr (b k₀ * Τ_K lag) = 1; rw [hΤ_lag, mul_one]; simp [tr]
  have hΩ_lag : ∀ a c : Fin k, Ω (lag a) (lag c) = 0 := fun a c =>
    Finset.sum_eq_zero fun r _ => by
      have hne1 : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * a.1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have hne2 : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * c.1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      dsimp only [lag]; rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, mul_zero, zero_mul, add_zero]
  refine ⟨ωV, τV, hrkV, hsyzV, fun _ => ⟨k₀, fun h0 => one_ne_zero (by rw [← hτ_lag, h0]; rfl)⟩, ?_⟩
  intro hk2 ⟨A, hA⟩; have heval := congrArg (fun f : AltFormOn V k => f lag) (hA k₀); rw [hτ_lag] at heval
  have hRHS0 : ((∑ j : Fin s, wedgeAlt (A k₀ j) (alt2ToAltForm (ωV j))).domDomCongr (finCongr (by omega))) lag = 0 := by
    simp only [AlternatingMap.domDomCongr_apply, altFormOn_sum_apply, wedgeAlt_apply]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun S _ => ?_
    exact mul_eq_zero_of_right _ (by change b.coord j (Ω (lag _) (lag _)) = 0; rw [hΩ_lag, map_zero])
  exact one_ne_zero (heval.trans hRHS0)

/-- **Universal Sharp Galois Obstruction Family for EVERY `s ≥ 1` AND EVERY `k ≥ 1` (`min_rank = 2ks`):**
On `𝔽₂^{2ks}`, there exist `s` alternating 2-forms `ω_i` whose EVERY nonzero `𝔽₂`-linear combination
has EXACT symplectic rank `2ks`, and `s` alternating `k`-forms `τ_i` forming a genuine NON-KOSZUL
`(k + 2)`-form syzygy `∑ i, ω_i ∧ τ_i = 0`! -/
theorem galois_kform_obstruction_family_all_s_k (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∃ (ω : Fin s → Alt2FormOn (Fin (2 * k * s) → ZMod 2))
      (τ : Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) k),
      (∀ c : Fin s → ZMod 2, c ≠ 0 → finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) = 2 * k * s) ∧
      (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) ∧
      (k = 1 → ∃ i, τ i ≠ 0) ∧
      (∀ (hk2 : 2 ≤ k), ¬ ∃ A : Fin s → Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) (k - 2),
        ∀ i : Fin s, τ i =
          (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j))).domDomCongr (finCongr (by omega))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have hK_dim : finrank (ZMod 2) (GaloisField 2 s) = s := GaloisField.finrank 2 (by omega)
  have hV_dim : finrank (ZMod 2) (Fin (2 * k) → GaloisField 2 s) = 2 * k * s := by rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hK_dim]
  obtain ⟨ωV, τV, hrkV, hsyzV, hnk1, hnk2⟩ := galois_kform_obstruction_on_field_space (GaloisField 2 s) s k hs hk hK_dim
  let eV : (Fin (2 * k) → GaloisField 2 s) ≃ₗ[ZMod 2] (Fin (2 * k * s) → ZMod 2) :=
    (Module.finBasis (ZMod 2) (Fin (2 * k) → GaloisField 2 s)).equivFun.trans
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hV_dim).symm)
  let ω : Fin s → Alt2FormOn (Fin (2 * k * s) → ZMod 2) := fun i => pullAlt2 eV.symm.toLinearMap (ωV i)
  let τ : Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) k := fun i => (τV i).compLinearMap eV.symm.toLinearMap
  refine ⟨ω, τ, ?_, ?_, ?_, ?_⟩
  · intro c hc
    let eDual : ((Fin (2 * k) → GaloisField 2 s) →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] ((Fin (2 * k * s) → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun φ => φ.comp eV.symm.toLinearMap
        invFun := fun ψ => ψ.comp eV.toLinearMap
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => LinearMap.ext fun _ => rfl
        left_inv := fun φ => LinearMap.ext fun x => by simp
        right_inv := fun ψ => LinearMap.ext fun y => by simp }
    have hrg : (LinearMap.range (∑ i : Fin s, c i • (ωV i).bilin)).map eDual.toLinearMap =
        LinearMap.range (∑ i : Fin s, c i • (ω i).bilin) := by
      ext ψ; simp only [Submodule.mem_map, LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨eV x, LinearMap.ext fun y => by simp [eDual, ω, pullAlt2]⟩
      · rintro ⟨x, rfl⟩
        exact ⟨(∑ i : Fin s, c i • (ωV i).bilin) (eV.symm x), ⟨eV.symm x, rfl⟩,
          LinearMap.ext fun y => by simp [eDual, ω, pullAlt2]⟩
    rw [← hrg, eDual.finrank_map_eq]; exact hrkV c hc
  · ext v
    have h0 := congrArg (fun f : AltFormOn (Fin (2 * k) → GaloisField 2 s) (2 + k) => f (eV.symm ∘ v)) hsyzV; simp only [altFormOn_sum_apply, zero_apply] at h0 ⊢
    rw [← h0]; refine Finset.sum_congr rfl fun i _ => ?_
    have hw := congrArg (fun f : AltFormOn (Fin (2 * k * s) → ZMod 2) (2 + k) => f v)
      (wedgeAlt_compLinearMap eV.symm.toLinearMap (alt2ToAltForm (ωV i)) (τV i))
    simpa [ω, τ, alt2ToAltForm_pullAlt2, Function.comp_def] using hw.symm
  · intro hk1; obtain ⟨i, hi⟩ := hnk1 hk1
    refine ⟨i, fun h0 => hi ?_⟩
    ext v; have := congrArg (fun f : AltFormOn (Fin (2 * k * s) → ZMod 2) k => f (eV ∘ v)) h0; simpa [τ, Function.comp_def] using this
  · intro hk2 ⟨A, hA⟩
    refine hnk2 hk2 ⟨fun i j => (A i j).compLinearMap eV.toLinearMap, fun i => ?_⟩
    ext v; have hv := congrArg (fun f : AltFormOn (Fin (2 * k * s) → ZMod 2) k => f (eV ∘ v)) (hA i)
    simp only [τ, AlternatingMap.compLinearMap_apply, LinearEquiv.coe_coe, AlternatingMap.domDomCongr_apply, altFormOn_sum_apply, Function.comp_apply, LinearEquiv.symm_apply_apply] at hv ⊢
    rw [hv]; refine Finset.sum_congr rfl fun j _ => ?_
    have hw := congrArg (fun f : AltFormOn (Fin (2 * k) → GaloisField 2 s) (k - 2 + 2) => f (v ∘ finCongr (by omega)))
      (wedgeAlt_compLinearMap eV.toLinearMap (A i j) (alt2ToAltForm (ω j)))
    have hωj : (alt2ToAltForm (ω j)).compLinearMap eV.toLinearMap = alt2ToAltForm (ωV j) := by ext w; simp [ω, pullAlt2, alt2ToAltForm]
    simpa [hωj, Function.comp_def] using hw

/-- **HEADLINE FRONT A — Universal Pointwise-Sharp All-`(s, k)` Exterior Symplectic Koszul Dichotomy (`2ks + 2` vs `2ks`):**
For EVERY `s ≥ 1` and EVERY `k ≥ 1`:
1. (**Positive Rigidity at `2ks + 2`**) On ANY finite-dimensional `𝔽₂`-space `E`, if every nonzero
   `𝔽₂`-linear combination of `ω_0, …, ω_{s-1}` has symplectic rank `≥ 2ks + 2`, then EVERY `k`-form
   syzygy `∑_i ω_i ∧ τ_i = 0` is 100% Koszul-trivial (`τ_i = 0` for `k = 1`; `τ_i = ∑_j A_{ij} ∧ ω_j`
   with symmetric `A_{ij} = A_{ji} ∈ Λ^{k-2}` for `k ≥ 2`).
2. (**Pointwise Sharpness at `2ks`**) At rank `2ks` (just `2` below `2ks + 2`, the smallest possible
   drop for an alternating 2-form!), there exists an explicit Galois obstruction on `(GaloisField 2 s)^{2k} ≅ 𝔽₂^{2ks}`
   whose every nonzero `𝔽₂`-linear combination has EXACT rank `2ks` with a genuine NON-KOSZUL syzygy! -/
theorem exterior_kform_koszul_exact_dichotomy_all_s_k (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (∀ {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
      (ω : Fin s → Alt2FormOn E)
      (_hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * k * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
      (τ : Fin s → AltFormOn E k)
      (_hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0),
      (k = 1 → ∀ i, τ i = 0) ∧
      (∀ (hk2 : 2 ≤ k), ∃ A : Fin s → Fin s → AltFormOn E (k - 2), (∀ i j, A i j = A j i) ∧ ∀ i : Fin s, τ i = (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j))).domDomCongr (finCongr (by omega)))) ∧
    (∃ (ω : Fin s → Alt2FormOn (Fin (2 * k * s) → ZMod 2))
      (τ : Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) k),
      (∀ c : Fin s → ZMod 2, c ≠ 0 → finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) = 2 * k * s) ∧
      (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) ∧
      (k = 1 → ∃ i, τ i ≠ 0) ∧
      (∀ (hk2 : 2 ≤ k), ¬ ∃ A : Fin s → Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) (k - 2),
        ∀ i : Fin s, τ i = (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j))).domDomCongr (finCongr (by omega)))) :=
  ⟨fun ω hrk τ hsyz => exterior_kform_koszul_rigidity_all_s_k hs hk ω hrk τ hsyz, galois_kform_obstruction_family_all_s_k s k hs hk⟩

end FrontAAllSKKoszul

end MultiformCubicKoszul.Proofs
