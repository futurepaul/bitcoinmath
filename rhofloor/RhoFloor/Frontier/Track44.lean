module

public import RhoFloor.Frontier.Track44UnstructuredDeg6MM
public import RhoFloor.Frontier.Track44QuarticPartitionRank

/-!
# Track 44. Exterior slice rank, cubic products and quartic partition rank

Each conjunct below repeats one public theorem of the four component modules
in source order. The quadratic multiplier theorem starts at exterior degree
three. The degree-two endpoint and the quartic slice-rank obstruction are
separate existence statements.
-/

@[expose] public section

namespace RhoFloor.Frontier.Track44

open scoped BigOperators Matrix
open Module Submodule
open RhoFloor.Frontier.Track23 RhoFloor.Frontier.Track30 RhoFloor.Frontier.Track35
open RhoFloor.Frontier.Track36 RhoFloor.Frontier.Track39 RhoFloor.Frontier.Track42

universe u
local notation "F" => ZMod 2
local notation "dim" => Module.finrank F

theorem track44_master_capstone :
    -- 1. hasSliceRankLe_iff_hasKillCodimLe
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        {m r : ℕ} (τ : AltFormOn E (1 + m)),
      HasSliceRankLe τ r ↔ HasKillCodimLe τ r) ∧
    -- 2. sliceRank_eq_minKillCodim
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        {m : ℕ} (τ : AltFormOn E (1 + m)),
      sInf {r | HasSliceRankLe τ r} = minKillCodim τ) ∧
    -- 3. sliceRank_spec
    (∀ {E : Type u} [AddCommGroup E] [Module F E]
        {k : ℕ} (_hk : 0 < k) (τ : AltFormOn E k),
      HasKillCodimLe τ (sliceRank τ)) ∧
    -- 4. sliceRank_le_codim_add_restrict
    (∀ {E : Type u} [AddCommGroup E] [Module F E]
        {k : ℕ} (_hk : 0 < k) (τ : AltFormOn E k)
      (U : Submodule F E),
      sliceRank τ ≤ dim E - dim U + sliceRank (τ.compLinearMap U.subtype)) ∧
    -- 5. sliceRank_le_codim_radical
    (∀ {E : Type u} [AddCommGroup E] [Module F E]
        {k : ℕ} (τ : AltFormOn E (k+1)),
      sliceRank τ ≤ dim E - dim (LinearMap.ker τ.curryLeft)) ∧
    -- 6. single_quad_wedge_cubic_sliceRank_rigidity_4
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        (τ : AltFormOn E 3)
      (_hsr : 4 ≤ sliceRank τ) (ω : Alt2FormOn E)
      (_h : wedgeAlt (alt2ToAltForm ω) τ = 0),
      ω.bilin = 0) ∧
    -- 7. multiform_lin_wedge_cubic_sliceRank_rigidity
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        {s : ℕ}
      (τ : Fin s → AltFormOn E 3)
      (_hsr : ∀ c : Fin s → F, c ≠ 0 → s + 1 ≤ sliceRank (∑ i, c i • τ i))
      (ℓ : Fin s → E →ₗ[F] F) (_h : ∑ i, wedgeAlt (linToAlt1 (ℓ i)) (τ i) = 0),
      ∀ i, ℓ i = 0) ∧
    -- 8. schur_complement_halving
    (∀ (r : ℕ),
      ∀ {D : Type u} [AddCommGroup D] [Module F D] [FiniteDimensional F D]
        (τ : AltFormOn D 3), (∀ v, dim (LinearMap.range (contractAlt3 τ v).bilin) ≤ 2*r) →
        sliceRank τ ≤ 4*r - 2) ∧
    -- 9. contraction_density
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        [Fintype E] (τ : AltFormOn E 3)
      (R : ℕ) (_hr : 1 ≤ R) (_ht : 12*R-1 ≤ sliceRank τ),
      2 * Fintype.card {v : E // dim (LinearMap.range (contractAlt3 τ v).bilin) ≤ 2*R} <
        Fintype.card E ∧
      ∃ x y : E, 2*R+2 ≤ dim (LinearMap.range (contractAlt3 τ x).bilin) ∧
        2*R+2 ≤ dim (LinearMap.range (contractAlt3 τ y).bilin) ∧
        2*R+2 ≤ dim (LinearMap.range (contractAlt3 τ (x+y)).bilin)) ∧
    -- 10. max_isotropic_vanish_collinear
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        (A B : Alt2FormOn E)
      (_h : ∀ U, Maximal (Isotropic A) U → Isotropic B U),
      B.bilin = 0 ∨ B.bilin = A.bilin) ∧
    -- 11. alt3_fin6_sliceRank_le_2
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        (τ : AltFormOn E 3) (_hd : dim E = 6),
      sliceRank τ ≤ 2) ∧
    -- 12. sharp_quad_wedge_cubic_witness_7
    (
      ∃ (A : Alt2FormOn (Fin 7 → F)) (τ : AltFormOn (Fin 7 → F) 3), dim (LinearMap.range A.bilin) = 6 ∧
        wedgeAlt (alt2ToAltForm A) τ = 0 ∧ sliceRank τ = 3) ∧
    -- 13. quad_wedge_cubic_linear_bound
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        {s : ℕ} (τ : Fin s → AltFormOn E 3)
      (_hsr : ∀ c : Fin s → F, c ≠ 0 → 3*s+1 ≤ sliceRank (∑ i, c i • τ i))
      (ω : Fin s → Alt2FormOn E)
      (_h : ∑ i, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0),
      ∀ i, (ω i).bilin = 0) ∧
    -- 14. multiform_quad_wedge_cubic_sliceRank_rigidity
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        {s : ℕ} (τ : Fin s → AltFormOn E 3)
      (_hsr : ∀ c : Fin s → F, c ≠ 0 → sliceRankQuadBound s ≤ sliceRank (∑ i, c i • τ i))
      (ω : Fin s → Alt2FormOn E)
      (_h : ∑ i, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0),
      ∀ i, (ω i).bilin = 0) ∧
    -- 15. multiform_wedge33_kill_bound
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        {s : ℕ} (τ u : Fin s → AltFormOn E 3)
      (_h : ∑ i, wedgeAlt (τ i) (u i) = 0) (_hu : u ≠ 0),
      ∃ c : Fin s → F, c ≠ 0 ∧ sliceRank (∑ i, c i • τ i) ≤ jointSliceRank u + 3*s) ∧
    -- 16. cubic_relation
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        {s : ℕ} (τ : Fin s → AltFormOn E 3)
      (_hsr : ∀ c : Fin s → F, c ≠ 0 → 6*s*(s+1)+1 ≤ sliceRank (∑ i, c i • τ i))
      (u : Fin s → AltFormOn E 3) (_h : ∑ i, wedgeAlt (τ i) (u i) = 0),
      ∃ C : Fin s → Fin s → F, (∀ i j, C i j = C j i) ∧
        ∀ i, u i = ∑ j, C i j • τ j) ∧
    -- 17. cubic_rigidity_quadratic_threshold
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        {s : ℕ} (τ : Fin s → AltFormOn E 3)
      (_hsr : ∀ c : Fin s → F, c ≠ 0 → 6*s*(s+1)+1 ≤ sliceRank (∑ i, c i • τ i)),
      (∀ u : Fin s → AltFormOn E 3, ∑ i, wedgeAlt (τ i) (u i) = 0 →
        ∃ C : Fin s → Fin s → F, (∀ i j, C i j = C j i) ∧
          ∀ i, u i = ∑ j, C i j • τ j) ∧
      dim (LinearMap.ker (multiWedgeAlt3 τ)) = s*(s+1)/2) ∧
    -- 18. multiform_cubic_wedge_cubic_sliceRank_rigidity
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        {s : ℕ} (_hs : 1 ≤ s)
      (τ : Fin s → AltFormOn E 3)
      (_hsr : ∀ c : Fin s → F, c ≠ 0 → sliceRankCubicBound s ≤ sliceRank (∑ i, c i • τ i)),
      (∀ u : Fin s → AltFormOn E 3, ∑ i, wedgeAlt (τ i) (u i) = 0 →
        ∃ C : Fin s → Fin s → F, (∀ i j, C i j = C j i) ∧
          ∀ i, u i = ∑ j, C i j • τ j) ∧
      dim (LinearMap.ker (multiWedgeAlt3 τ)) = s*(s+1)/2) ∧
    -- 19. galois_det3_and_rimWall42A_sliceRank_witness
    (∀ (s m : ℕ) (_hs : 1 ≤ s) (_hm : s ≤ m),
      (∃ τ : Fin s → AltFormOn (Fin (3*m) → F) 3,
        ∀ c : Fin s → F, c ≠ 0 → m ≤ sliceRank (∑ i, c i • τ i)) ∧
      (∃ (τ : AltFormOn (Fin (3+3*m) → F) 3) (v : Fin (3+3*m) → F),
        v ≠ 0 ∧ dim (LinearMap.range (contractAlt3 τ v).bilin) = 2 ∧ m ≤ sliceRank τ)) ∧
    -- 20. radical_extension
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        {s : ℕ} (τ : Fin s → AltFormOn E 3),
      ∃ (u : Fin s → AltFormOn (E × F) 3) (v : E × F), v ≠ 0 ∧
        ∀ c : Fin s → F, sliceRank (∑ i, c i • u i) = sliceRank (∑ i, c i • τ i) ∧
          (contractAlt3 (∑ i, c i • u i) v).bilin = 0) ∧
    -- 21. galois_lin_wedge_cubic_sharp_s
    (∀ (s : ℕ) (_hs : 1 ≤ s),
      ∃ (τ : Fin s → AltFormOn (Fin 3 → GaloisField 2 s) 3)
        (ℓ : Fin s → (Fin 3 → GaloisField 2 s) →ₗ[F] F),
        (∀ c : Fin s → F, c ≠ 0 → sliceRank (∑ i, c i • τ i) = s) ∧
        ℓ ≠ 0 ∧ ∑ i, wedgeAlt (linToAlt1 (ℓ i)) (τ i) = 0) ∧
    -- 22. galois_cubic_sliceRank_lower_bound_3s
    (∀ (s : ℕ) (_hs : 1 ≤ s),
      ∃ τ u : Fin s → AltFormOn (Fin (9*s) → F) 3,
        (∀ c : Fin s → F, c ≠ 0 → 3*s ≤ sliceRank (∑ i, c i • τ i)) ∧
        (∃ c : Fin s → F, c ≠ 0 ∧ sliceRank (∑ i, c i • τ i) = 3*s) ∧
        (∑ i, wedgeAlt (τ i) (u i) = 0) ∧
        ¬ ∃ C : Fin s → Fin s → F, ∀ i, u i = ∑ j, C i j • τ j) ∧
    -- 23. hybrid_quad_cubic_sliceRank_decoupling
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        {r s : ℕ}
      (ω : Fin r → Alt2FormOn E) (δ : Fin r → AltFormOn E 3)
      (η : Fin s → Alt2FormOn E) (τ : Fin s → AltFormOn E 3)
      (_hr : ∀ a : Fin r → F, a ≠ 0 → 2*r+2 ≤ dim (LinearMap.range (∑ i, a i • (ω i).bilin)))
      (_hs : ∀ c : Fin s → F, c ≠ 0 → 3*(r+s)+1 ≤ sliceRank (∑ j, c j • τ j))
      (_h : ∑ i, wedgeAlt (alt2ToAltForm (ω i)) (δ i) +
        ∑ j, wedgeAlt (alt2ToAltForm (η j)) (τ j) = 0),
      ∀ j, ∃ a : Fin r → F, (η j).bilin = ∑ i, a i • (ω i).bilin) ∧
    -- 24. hybrid_lin_cubic_plus_quad_quad_sliceRank_decoupling
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        {r s : ℕ}
      (ω : Fin r → Alt2FormOn E) (β : Fin r → AltFormOn E 2)
      (L : Fin s → E →ₗ[F] F) (τ : Fin s → AltFormOn E 3)
      (_hrk : ∀ a : Fin r → F, a ≠ 0 → 4*r+2*s+2 ≤ dim (LinearMap.range (∑ i, a i • (ω i).bilin)))
      (_hs : ∀ c : Fin s → F, c ≠ 0 → r+s+1 ≤ sliceRank (∑ i, c i • τ i))
      (_h : ∑ i, wedgeAlt (alt2ToAltForm (ω i)) (β i) +
        ∑ j, wedgeAlt (linToAlt1 (L j)) (τ j) = 0),
      ∀ j, L j = 0) ∧
    -- 25. cutBudget_le_stage1
    (∀ (t : ℕ),
      unstructuredDeg6CutBudget t ≤ 8*t^4 + 17*t^3 + 12*t^2 + 5*t) ∧
    -- 26. chronological_cubic_sliceRank_peeling
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        {n : ℕ}
      (R : Submodule F (E → F)) (_hR : ∀ f ∈ R, IsDegLe 3 f)
      (A B : Fin n → E → F) (_ha : ∀ i, A i ∈ R) (_hb : ∀ i, B i ∈ R)
      (_h : IsDegLe 3 (fun x => ∑ i, A i x * B i x)),
      ∃ (K : Submodule F E) (r : E → F), dim E - dim K ≤ 18*n^2+n ∧ r ∈ R ∧
        ∀ x : K, ∑ i, A i x.val * B i x.val = r x.val) ∧
    -- 27. unstructured_deg6_cubic_cubic_collapse_to_deg3
    (∀ {N m t₆ : ℕ}
      (P : MCProgram N m) (_hhyb : IsDeg3OrArbitraryCubicCubicProgram t₆ P),
      ∃ (W₂ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m),
        N - finrank (ZMod 2) W₂ ≤ unstructuredDeg6CutBudget t₆ ∧
        (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1)) ∧
        (∀ i : Fin (N + m), (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0)) ∧
        degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2 ∧
        (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
          IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
          ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
            ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 = c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1)) ∧
    -- 28. track44_unstructured_deg6_mm
    (∀ {n t₆ : ℕ}
      (C : MCCircuit (n * n + n * n) (n * n)) (_hcomp : C.computes (f2MM n))
      (_hhyb : IsDeg3OrArbitraryCubicCubicProgram t₆ C.program),
      f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (unstructuredDeg6CutBudget t₆))) ≤
        3150 * C.mcSize) ∧
    -- 29. track44_unstructured_deg6_matsq_quarter_nsq
    (∀ {n t₆ : ℕ}
      (C : MCCircuit (n * n) (n * n)) (_hcomp : C.computes (f2MatSq n))
      (_hhyb : IsDeg3OrArbitraryCubicCubicProgram t₆ C.program),
      f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + (unstructuredDeg6CutBudget t₆))) ≤
        3150 * C.mcSize) ∧
    -- 30. quad_wedge_partRank_linear
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        {s k : ℕ} (_hk : 3 ≤ k) (B : Fin s → AltFormOn E k)
      (_hr : ∀ c : Fin s → F, c ≠ 0 → 3*s+1 ≤ partRank (∑ i, c i • B i))
      (A : Fin s → Alt2FormOn E)
      (_h : ∑ i, wedgeAlt (alt2ToAltForm (A i)) (B i) = 0),
      ∀ i, (A i).bilin = 0) ∧
    -- 31. all_s_k_quad_wedge_kform_partRank_rigidity
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        {s k : ℕ} (_hk : 3 ≤ k)
      (B : Fin s → AltFormOn E k)
      (_hr : ∀ c : Fin s → F, c ≠ 0 → k*s*(s+1)/2+k+1 ≤ partRank (∑ i, c i • B i))
      (A : Fin s → Alt2FormOn E)
      (_h : ∑ i, wedgeAlt (alt2ToAltForm (A i)) (B i) = 0),
      ∀ i, (A i).bilin = 0) ∧
    -- 32. quad_endpoint_counterexample
    (∀ (r : ℕ) (_hr : 1 ≤ r),
      ∃ A : Alt2FormOn (Fin (2*r*1) → F), A.bilin ≠ 0 ∧
        r ≤ partRank (alt2ToAltForm A) ∧ wedgeAlt (alt2ToAltForm A) (alt2ToAltForm A) = 0) ∧
    -- 33. quad_endpoint_rank10
    (
      ∃ A : Alt2FormOn (Fin 10 → F), dim (LinearMap.range A.bilin) = 10 ∧
        A.bilin ≠ 0 ∧ partRank (alt2ToAltForm A) = 5 ∧
        wedgeAlt (alt2ToAltForm A) (alt2ToAltForm A) = 0) ∧
    -- 34. rim_wall_44B_quartic_sliceRank_unbounded_nonrigid
    (∀ (R : ℕ) (_hr : 2 ≤ R),
      ∃ (A B : Alt2FormOn (Fin (4*R) → F)),
        let w := wedgeAlt (alt2ToAltForm A) (alt2ToAltForm B)
        2*R-2 ≤ sliceRank w ∧ partRank w = 1 ∧
        Nat.choose (4*R) 2 - 1 ≤ dim (LinearMap.ker (wedgeBy w 4))) ∧
    -- 35. cubic_quartic_partRank_bound
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        (A : AltFormOn E 3) (B : AltFormOn E 4)
      (_ha : A ≠ 0) (_h : wedgeAlt A B = 0),
      partRank B ≤ 7) ∧
    -- 36. cubic_wedge_quartic_partRank_rigidity
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        (B : AltFormOn E 4)
      (_hb : 8 ≤ partRank B) (A : AltFormOn E 3) (_h : wedgeAlt A B = 0),
      A = 0) ∧
    -- 37. two_cubic_quartic_eval
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        (A C : AltFormOn E 3) (B D : AltFormOn E 4)
      (_h : wedgeAlt A B + wedgeAlt C D = 0) (x y z : E),
      partRank (A ![x,y,z] • B + C ![x,y,z] • D) ≤ 14) ∧
    -- 38. wl2a1
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        (A C : AltFormOn E 3) (B D : AltFormOn E 4)
      (_ha : A ≠ 0) (_h : wedgeAlt A B + wedgeAlt C D = 0),
      ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ partRank (a • B + b • D) ≤ 14) ∧
    -- 39. quartic_partition_rigidity
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        (B : AltFormOn E 4) (_hb : 15 ≤ partRank B)
      (D : AltFormOn E 4) (_h : wedgeAlt B D = 0),
      D = 0 ∨ D = B) ∧
    -- 40. quartic_wedge_kill_bound
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        (B D : AltFormOn E 4) (_hd : D ≠ 0)
      (_h : wedgeAlt B D = 0),
      partRank B ≤ max 14 (partRank D)) ∧
    -- 41. gammaTwo_rigidity
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
        (A : Alt2FormOn E) (_hr : 12 ≤ dim (LinearMap.range A.bilin)),
      gammaTwo A ≠ 0 ∧ LinearMap.ker (wedgeBy (gammaTwo A) 2) = ⊥ ∧
      LinearMap.ker (wedgeBy (gammaTwo A) 3) = ⊥ ∧
      dim (LinearMap.ker (wedgeBy (gammaTwo A) 4)) = 1) ∧
    -- 42. quartic_wedge_quartic_exact_min_dim_12
    (
      (∀ N : ℕ, 5 ≤ N → N ≤ 11 → ∀ w : AltFormOn (Fin N → F) 4,
        (if N < 8 then 5 else 69) ≤ dim (LinearMap.ker (wedgeBy w 4))) ∧
      (∀ m : ℕ, 6 ≤ m → ∃ A : Alt2FormOn (Fin (2*m) → F),
        dim (LinearMap.range A.bilin) = 2*m ∧ gammaTwo A ≠ 0 ∧
        LinearMap.ker (wedgeBy (gammaTwo A) 2) = ⊥ ∧ LinearMap.ker (wedgeBy (gammaTwo A) 3) = ⊥ ∧
        dim (LinearMap.ker (wedgeBy (gammaTwo A) 4)) = 1)) :=
  ⟨@hasSliceRankLe_iff_hasKillCodimLe,
   @sliceRank_eq_minKillCodim,
   @sliceRank_spec,
   @sliceRank_le_codim_add_restrict,
   @sliceRank_le_codim_radical,
   @single_quad_wedge_cubic_sliceRank_rigidity_4,
   @multiform_lin_wedge_cubic_sliceRank_rigidity,
   @schur_complement_halving,
   @contraction_density,
   @max_isotropic_vanish_collinear,
   @alt3_fin6_sliceRank_le_2,
   @sharp_quad_wedge_cubic_witness_7,
   @quad_wedge_cubic_linear_bound,
   @multiform_quad_wedge_cubic_sliceRank_rigidity,
   @multiform_wedge33_kill_bound,
   @cubic_relation,
   @cubic_rigidity_quadratic_threshold,
   @multiform_cubic_wedge_cubic_sliceRank_rigidity,
   @galois_det3_and_rimWall42A_sliceRank_witness,
   @radical_extension,
   @galois_lin_wedge_cubic_sharp_s,
   @galois_cubic_sliceRank_lower_bound_3s,
   @hybrid_quad_cubic_sliceRank_decoupling,
   @hybrid_lin_cubic_plus_quad_quad_sliceRank_decoupling,
   @cutBudget_le_stage1,
   @chronological_cubic_sliceRank_peeling,
   @unstructured_deg6_cubic_cubic_collapse_to_deg3,
   @track44_unstructured_deg6_mm,
   @track44_unstructured_deg6_matsq_quarter_nsq,
   @quad_wedge_partRank_linear,
   @all_s_k_quad_wedge_kform_partRank_rigidity,
   @quad_endpoint_counterexample,
   @quad_endpoint_rank10,
   @rim_wall_44B_quartic_sliceRank_unbounded_nonrigid,
   @cubic_quartic_partRank_bound,
   @cubic_wedge_quartic_partRank_rigidity,
   @two_cubic_quartic_eval,
   @wl2a1,
   @quartic_partition_rigidity,
   @quartic_wedge_kill_bound,
   @gammaTwo_rigidity,
   @quartic_wedge_quartic_exact_min_dim_12⟩

end RhoFloor.Frontier.Track44
