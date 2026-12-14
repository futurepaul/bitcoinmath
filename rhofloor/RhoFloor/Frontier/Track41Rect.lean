module

public import RhoFloor.Frontier.Track20
public import RhoFloor.Frontier.Track31
public import RhoFloor.Frontier.Track37Rect
public import RhoFloor.Frontier.Track41RectCore

/-!
# Track 41 — Part Ib (`Front A / Open Problem #6`):
# Universal Rectangular Codim-`(b - m + 3)` Surjectivity (`4 ≤ m < b`, Every Field `K`)
# & Exact Classification `minAvoidCodim(4, b, K) = b` (`b ≥ 5`, Closing `(4, 5) = 5`)

Imports `Track20`, `Track31`, `Track37Rect`, and `Track41RectCore`.
Re-exported by `RhoFloor.Frontier.Track41` under `namespace RhoFloor.Frontier.Track41`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track41

open scoped BigOperators Matrix
open Module Submodule
open RhoFloor.Frontier.Track20
open RhoFloor.Frontier.Track31
open RhoFloor.Frontier.Track37

section Section1FrontARectMatmulMain

/-! ### 1.4 Left-Split Closure (`codim < b`), Universal Finite-Difference Avoiding `d`-Subspaces, & Case 3 -/

private def matFrobPerp {K : Type*} [Field K] {m b : ℕ}
    (W : Submodule K (Matrix (Fin m) (Fin b) K)) : Submodule K (Matrix (Fin m) (Fin b) K) where
  carrier := { A | ∀ X ∈ W, matDot A X = 0 }
  zero_mem' X _ := matDot_zero_left X
  add_mem' hA hB X hX := by rw [matDot_add_left, hA X hX, hB X hX, add_zero]
  smul_mem' _ _ hA X hX := by rw [matDot_smul_left, hA X hX, mul_zero]

private lemma finrank_add_finrank_matFrobPerp {K : Type*} [Field K] {m b : ℕ}
    (W : Submodule K (Matrix (Fin m) (Fin b) K)) :
    finrank K W + finrank K (matFrobPerp W) = m * b := by
  classical
  let φ : Matrix (Fin m) (Fin b) K →ₗ[K] (W →ₗ[K] K) :=
    { toFun := fun A =>
        { toFun := fun X => matDot A X.1
          map_add' := fun X Y => matDot_add_right A X.1 Y.1
          map_smul' := fun c X => by simp [matDot_smul_right] }
      map_add' := fun A B => LinearMap.ext fun X => matDot_add_left A B X.1
      map_smul' := fun c A => LinearMap.ext fun X => by simp [matDot_smul_left] }
  have hker : LinearMap.ker φ = matFrobPerp W := by
    ext A; simp [φ, matFrobPerp, LinearMap.ext_iff]
  have hsurj : Function.Surjective φ := fun f => by
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (Submodule.subtype W)
      (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype W))
    let g : Matrix (Fin m) (Fin b) K →ₗ[K] K := f.comp L
    refine ⟨Matrix.of fun i j => g (Matrix.single i j 1), LinearMap.ext fun X => ?_⟩
    have hdec : X.1 = ∑ i : Fin m, ∑ j : Fin b, X.1 i j • Matrix.single i j (1 : K) := by
      ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro s _ hsj; simp [hsj]
        · intro hm'; exact absurd (Finset.mem_univ j) hm'
      · intro r _ hri; exact Finset.sum_eq_zero fun _ _ => by simp [hri]
      · intro hm'; exact absurd (Finset.mem_univ i) hm'
    have hgf : g X.1 = f X := by
      have hLX : L (W.subtype X) = X := LinearMap.congr_fun hL X
      change f (L (W.subtype X)) = f X; rw [hLX]
    rw [← hgf]; conv_rhs => rw [hdec]
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, matDot, Matrix.of_apply, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_linearMap, Module.finrank_self,
    mul_one, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self,
    mul_one, hker] at hrn
  exact hrn

/-- Left-split closure for ANY `codim < b` (`m ≤ b`, `d_Y = codim(K_Y) ≤ b - m`, EVERY field `K`!):
using `Track20.row_filtration_hitting_subspace` + `affine_sheet_full_row_rank_lt_b`! -/
private lemma matmul_surjective_from_left_split_lt_b {K : Type*} [Field K] {m b : ℕ}
    (hmb : m ≤ b)
    (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (k : ℕ) (hk_lt : k < b) (hW : 2 * m * b - k ≤ finrank K W)
    (hdy : m * b - finrank K (LinearMap.ker ((LinearMap.fst K (Matrix (Fin m) (Fin b) K) (Matrix (Fin m) (Fin b) K)).comp (Submodule.subtype W))) ≤ b - m)
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T := by
  classical
  let projX : (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) →ₗ[K] Matrix (Fin m) (Fin b) K :=
    LinearMap.fst K _ _
  let projY : (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) →ₗ[K] Matrix (Fin m) (Fin b) K :=
    LinearMap.snd K _ _
  let Wx : Submodule K (Matrix (Fin m) (Fin b) K) := W.map projX
  let Ky : Submodule K (Matrix (Fin m) (Fin b) K) :=
    (LinearMap.ker (projX.comp (Submodule.subtype W))).map (projY.comp (Submodule.subtype W))
  have hKy_mem : ∀ Y : Matrix (Fin m) (Fin b) K, Y ∈ Ky ↔ ((0 : Matrix (Fin m) (Fin b) K), Y) ∈ W := fun Y => by
    constructor
    · rintro ⟨⟨⟨X', Y'⟩, hW'⟩, hX0, hY'⟩
      change X' = 0 at hX0; change Y' = Y at hY'
      subst hX0; subst hY'; exact hW'
    · intro hW'; exact ⟨⟨(0, Y), hW'⟩, rfl, rfl⟩
  have hKy_dim_eq : finrank K Ky = finrank K (LinearMap.ker (projX.comp (Submodule.subtype W))) := by
    let f := (projY.comp (Submodule.subtype W)).domRestrict (LinearMap.ker (projX.comp (Submodule.subtype W)))
    have hinj : Function.Injective f := fun a b hab => by
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · exact a.2.trans b.2.symm
      · exact hab
    have hrf : LinearMap.range f = Ky := by ext Y; simp [f, Ky]
    rw [← hrf, LinearMap.finrank_range_of_inj hinj]
  have hWx_Ky : finrank K Wx + finrank K Ky = finrank K W := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (projX.comp (Submodule.subtype W))
    have hrange : LinearMap.range (projX.comp (Submodule.subtype W)) = Wx := by ext X; simp [Wx, projX]
    rw [hrange, ← hKy_dim_eq] at hrn; exact hrn
  let KyPerp := matFrobPerp Ky
  have hKy_le : finrank K Ky ≤ m * b := by
    have h1 := Submodule.finrank_le Ky
    rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one] at h1; exact h1
  have hWx_le : finrank K Wx ≤ m * b := by
    have h1 := Submodule.finrank_le Wx
    rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one] at h1; exact h1
  have hKyPerp_dim : finrank K KyPerp = m * b - finrank K Ky := by
    have h := finrank_add_finrank_matFrobPerp Ky; dsimp only [KyPerp]; omega
  obtain ⟨H, hH_dim, hH_hit⟩ := Track20.row_filtration_hitting_subspace KyPerp
  let b' := finrank K ((Fin b → K) ⧸ H)
  have hb'_eq : b' + finrank K H = b := by
    have h := Submodule.finrank_quotient_add_finrank H; rw [Module.finrank_fin_fun] at h; exact h
  have hdy' : m * b - finrank K Ky ≤ b - m := by rwa [← hKy_dim_eq] at hdy
  have hmb' : m ≤ b' := by omega
  let Bq := Module.finBasis K ((Fin b → K) ⧸ H)
  let piVec : (Fin b → K) →ₗ[K] (Fin b' → K) := Bq.equivFun.toLinearMap.comp H.mkQ
  have hpiVec_ker : ∀ v : Fin b → K, piVec v = 0 ↔ v ∈ H := fun v => by
    simp only [piVec, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hpiVec_surj : Function.Surjective piVec :=
    Bq.equivFun.surjective.comp (Submodule.mkQ_surjective H)
  let piMat : Matrix (Fin m) (Fin b) K →ₗ[K] Matrix (Fin m) (Fin b') K :=
    { toFun := fun X => Matrix.of fun i j => piVec (X i) j
      map_add' := fun X Y => Matrix.ext fun i j => by
        change piVec (X i + Y i) j = piVec (X i) j + piVec (Y i) j; rw [map_add]; rfl
      map_smul' := fun c X => Matrix.ext fun i j => by
        change piVec (c • X i) j = c * piVec (X i) j; rw [map_smul]; rfl }
  have hpiMat_surj : Function.Surjective piMat := fun Z => by
    choose r hr using fun i : Fin m => hpiVec_surj (Z i)
    refine ⟨Matrix.of fun i j => r i j, Matrix.ext fun i j => ?_⟩
    exact congrFun (hr i) j
  let WxProj : Submodule K (Matrix (Fin m) (Fin b') K) := Wx.map piMat
  have hWxProj_cod : m * b' - finrank K WxProj < b' := by
    have hcod_le : m * b' - finrank K WxProj ≤ m * b - finrank K Wx := by
      let qMap : (Matrix (Fin m) (Fin b) K ⧸ Wx) →ₗ[K] (Matrix (Fin m) (Fin b') K ⧸ WxProj) :=
        Submodule.mapQ Wx WxProj piMat (fun x hx => Submodule.mem_map_of_mem hx)
      have hq_surj : Function.Surjective qMap := fun q => by
        obtain ⟨Z, rfl⟩ := Submodule.mkQ_surjective WxProj q
        obtain ⟨X, rfl⟩ := hpiMat_surj Z
        exact ⟨Wx.mkQ X, rfl⟩
      have hle_q : finrank K (Matrix (Fin m) (Fin b') K ⧸ WxProj) ≤
          finrank K (Matrix (Fin m) (Fin b) K ⧸ Wx) :=
        LinearMap.finrank_le_finrank_of_surjective hq_surj
      have h1 := Submodule.finrank_quotient_add_finrank WxProj
      have h2 := Submodule.finrank_quotient_add_finrank Wx
      rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one] at h1 h2
      omega
    have h2mb : 2 * m * b = m * b + m * b := by ring
    omega
  obtain ⟨uProj, huProj_mem, hfull⟩ := affine_sheet_full_row_rank_lt_b hmb' (piMat z₀.1) WxProj hWxProj_cod
  rcases Submodule.mem_map.mp huProj_mem with ⟨uX, huX_mem, huX_eq⟩
  rcases Submodule.mem_map.mp huX_mem with ⟨w₁, hw₁_W, hw₁_X⟩
  let X := (z₀ + w₁).1
  let Y₀ := (z₀ + w₁).2
  have hpiX_li : LinearIndependent K (fun i : Fin m => piVec (X i)) := by
    convert hfull using 1
    funext i; ext j
    have h1 : (piMat z₀.1 + uProj) i j = piMat (z₀.1 + uX) i j := by rw [← huX_eq, map_add]
    have h2 : z₀.1 + uX = X := by rw [← hw₁_X]; rfl
    rw [h1, h2]; rfl
  let Φ : Ky →ₗ[K] Matrix (Fin m) (Fin m) K :=
    { toFun := fun Y => X * Y.1ᵀ
      map_add' := fun Y₁ Y₂ => by simp [Matrix.transpose_add, Matrix.mul_add]
      map_smul' := fun c Y => by simp [Matrix.transpose_smul, Matrix.mul_smul] }
  have hΦ_surj : Function.Surjective Φ := by
    by_contra hnot
    have hne_top : LinearMap.range Φ ≠ ⊤ := fun ht => hnot (LinearMap.range_eq_top.mp ht)
    have hlt_dim : finrank K (LinearMap.range Φ) < m * m := by
      have hle := Submodule.finrank_le (LinearMap.range Φ)
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hle
      by_contra hge
      have heq : finrank K (LinearMap.range Φ) = finrank K (Matrix (Fin m) (Fin m) K) := by
        rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]; omega
      exact hne_top (Submodule.eq_top_of_finrank_eq heq)
    let RPerp := matFrobPerp (LinearMap.range Φ)
    have hperp_pos : 0 < finrank K RPerp := by
      have h := finrank_add_finrank_matFrobPerp (LinearMap.range Φ)
      dsimp only [RPerp]; omega
    have ⟨M, hM_perp, hM_ne⟩ : ∃ M ∈ RPerp, M ≠ 0 := by
      by_contra hall; push Not at hall
      have hbot : RPerp = ⊥ := (Submodule.eq_bot_iff _).mpr fun M hM => hall M hM
      rw [hbot, finrank_bot] at hperp_pos; omega
    have hMTX_mem : Mᵀ * X ∈ KyPerp := fun Y hY => by
      have h0 : matDot M (X * Yᵀ) = 0 := hM_perp (X * Yᵀ) ⟨⟨Y, hY⟩, rfl⟩
      rw [← h0]
      simp only [matDot, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      calc ∑ j : Fin m, ∑ l : Fin b, ∑ i : Fin m, M i j * X i l * Y j l
          = ∑ j : Fin m, ∑ i : Fin m, ∑ l : Fin b, M i j * (X i l * Y j l) :=
            Finset.sum_congr rfl fun j _ => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin b, M i j * (X i l * Y j l) := Finset.sum_comm
    have hMTX_ne : Mᵀ * X ≠ 0 := fun h0 => hM_ne (Matrix.ext fun i j => by
      have hrow : ∑ r : Fin m, Mᵀ j r • piVec (X r) = 0 := by
        have hsum0 : ∑ r : Fin m, Mᵀ j r • X r = 0 := funext fun l => by
          have := congrFun (congrFun h0 j) l
          simpa [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
        have hlin : ∑ r : Fin m, Mᵀ j r • piVec (X r) = piVec (∑ r : Fin m, Mᵀ j r • X r) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => (map_smul _ _ _).symm
        rw [hlin, hsum0, map_zero]
      exact Fintype.linearIndependent_iff.mp hpiX_li (fun r => Mᵀ j r) hrow i)
    obtain ⟨j₁, hj₁_ne, hj₁_H⟩ := hH_hit (Mᵀ * X) hMTX_mem hMTX_ne
    have hrow_eq : (Mᵀ * X) j₁ = ∑ r : Fin m, Mᵀ j₁ r • X r := funext fun l => by
      simp [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hpi0 : ∑ r : Fin m, Mᵀ j₁ r • piVec (X r) = 0 := by
      have hlin : ∑ r : Fin m, Mᵀ j₁ r • piVec (X r) = piVec (∑ r : Fin m, Mᵀ j₁ r • X r) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => (map_smul _ _ _).symm
      rw [hlin, ← hrow_eq, hpiVec_ker]; exact hj₁_H
    have hcoeff0 := Fintype.linearIndependent_iff.mp hpiX_li (fun r => Mᵀ j₁ r) hpi0
    exact hj₁_ne (by rw [hrow_eq]; exact Finset.sum_eq_zero fun r _ => by rw [hcoeff0 r, zero_smul])
  obtain ⟨⟨Y₂, hY₂_Ky⟩, hY₂_eq⟩ := hΦ_surj (T - X * Y₀ᵀ)
  have hw_mem : w₁ + (0, Y₂) ∈ W := W.add_mem hw₁_W ((hKy_mem Y₂).mp hY₂_Ky)
  refine ⟨w₁ + (0, Y₂), hw_mem, ?_⟩
  have h1 : (z₀ + (w₁ + (0, Y₂))).1 = X := by simp [X]
  have h2 : (z₀ + (w₁ + (0, Y₂))).2 = Y₀ + Y₂ := by simp [Y₀, add_assoc]
  rw [h1, h2, Matrix.transpose_add, Matrix.mul_add]
  have h3 : X * Y₂ᵀ = T - X * Y₀ᵀ := hY₂_eq
  rw [h3, add_sub_cancel]


/-- Alternating finite-difference vanishing for `det(I_k + X) - det(X)` (`k ≥ 1`, EVERY field `K`!):
for ANY `k` matrices `M : Fin k → M_k(K)`, `∑_{S ⊆ Fin k} (-1)^{|S|} (det(I + ∑_{i ∈ S} M i) - det(∑_{i ∈ S} M i)) = 0`. -/
private lemma alt_sum_det_shift_eq_zero {K : Type*} [Field K] {k : ℕ} (_hk : 1 ≤ k)
    (M : Fin k → Matrix (Fin k) (Fin k) K) :
    ∑ S : Finset (Fin k), ((-1 : K) ^ S.card) *
      ((1 + ∑ i ∈ S, M i).det - (∑ i ∈ S, M i).det) = 0 := by
  classical
  -- Expand each `det` as `∑ σ, sign σ • ∏ r, ...`, then swap `∑ σ` outside!
  have hdet_diff : ∀ S : Finset (Fin k),
      (1 + ∑ i ∈ S, M i).det - (∑ i ∈ S, M i).det =
        ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : K) *
          (∏ r : Fin k, ((1 : Matrix (Fin k) (Fin k) K) (σ r) r + ∑ i ∈ S, M i (σ r) r) -
           ∏ r : Fin k, (∑ i ∈ S, M i (σ r) r)) := fun S => by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, ← Finset.sum_sub_distrib,
      ← mul_sub, Matrix.add_apply, Matrix.sum_apply]
  simp_rw [hdet_diff, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hpull : ∑ S : Finset (Fin k), (-1 : K) ^ S.card * ((Equiv.Perm.sign σ : K) *
        (∏ r : Fin k, ((1 : Matrix (Fin k) (Fin k) K) (σ r) r + ∑ i ∈ S, M i (σ r) r) -
         ∏ r : Fin k, (∑ i ∈ S, M i (σ r) r))) =
      (Equiv.Perm.sign σ : K) * ∑ S : Finset (Fin k), (-1 : K) ^ S.card *
        (∏ r : Fin k, ((1 : Matrix (Fin k) (Fin k) K) (σ r) r + ∑ i ∈ S, M i (σ r) r) -
         ∏ r : Fin k, (∑ i ∈ S, M i (σ r) r)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hpull]
  suffices hinner : ∑ S : Finset (Fin k), (-1 : K) ^ S.card *
      (∏ r : Fin k, ((1 : Matrix (Fin k) (Fin k) K) (σ r) r + ∑ i ∈ S, M i (σ r) r) -
       ∏ r : Fin k, (∑ i ∈ S, M i (σ r) r)) = 0 by
    rw [hinner, mul_zero]
  let a : Fin k → K := fun r => (1 : Matrix (Fin k) (Fin k) K) (σ r) r
  let b : Fin k → Fin k → K := fun r i => M i (σ r) r
  have hexpand : ∀ S : Finset (Fin k),
      (∏ r : Fin k, (a r + ∑ i ∈ S, b r i)) - (∏ r : Fin k, ∑ i ∈ S, b r i) =
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ,
          (∏ r ∈ Finset.univ \ T, a r) * (∏ r ∈ T, ∑ i ∈ S, b r i) := fun S => by
    have hprod : ∏ r : Fin k, (a r + ∑ i ∈ S, b r i) =
        ∑ T : Finset (Fin k), (∏ r ∈ Finset.univ \ T, a r) * (∏ r ∈ T, ∑ i ∈ S, b r i) := by
      have h1 := Finset.prod_add (fun r => ∑ i ∈ S, b r i) a (Finset.univ : Finset (Fin k))
      simp only [add_comm] at h1
      rw [h1, Finset.powerset_univ]
      exact Finset.sum_congr rfl fun T _ => mul_comm _ _
    rw [hprod]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin k)))
      (fun T => (∏ r ∈ Finset.univ \ T, a r) * (∏ r ∈ T, ∑ i ∈ S, b r i)) (Finset.mem_univ Finset.univ)
    rw [Finset.sdiff_self, Finset.prod_empty, one_mul] at hsplit
    rw [← hsplit, add_sub_cancel_left]
  change ∑ S : Finset (Fin k), (-1 : K) ^ S.card *
      ((∏ r : Fin k, (a r + ∑ i ∈ S, b r i)) - (∏ r : Fin k, ∑ i ∈ S, b r i)) = 0
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hT_lt : T.card < k := by
    have hne : T ≠ Finset.univ := (Finset.mem_erase.mp hT).1
    have hss : T ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
    simpa [Fintype.card_fin] using Finset.card_lt_card hss
  -- Expand `∏ r ∈ T, ∑ i ∈ S, b r i = ∑ g : T → Fin k, if (∀ r : T, g r ∈ S) then ∏ r : T, b r (g r) else 0`!
  have hTprod : ∀ S : Finset (Fin k),
      ∏ r ∈ T, ∑ i ∈ S, b r i =
        ∑ g : T → Fin k, if ∀ r : T, g r ∈ S then ∏ r : T, b r.1 (g r) else 0 := fun S => by
    have h1 : ∏ r ∈ T, ∑ i ∈ S, b r i = ∏ r : T, ∑ i : Fin k, if i ∈ S then b r.1 i else 0 := by
      rw [← Finset.prod_attach T]
      exact Finset.prod_congr rfl fun r _ => by rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with hall
    · refine Finset.prod_congr rfl fun r _ => ?_
      split_ifs with h
      · rfl
      · exact absurd (hall r) h
    · push Not at hall
      obtain ⟨r₀, hr₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
  simp_rw [hTprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun g _ => ?_
  -- `image g` has card `≤ T.card < k`, so `∃ i₀ ∉ range g`!
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, ∀ r : T, g r ≠ i₀ := by
    by_contra hall; push Not at hall
    have hsurj : Function.Surjective g := fun i => by obtain ⟨r, hr⟩ := hall i; exact ⟨r, hr⟩
    have hle : Fintype.card (Fin k) ≤ Fintype.card T := Fintype.card_le_of_surjective g hsurj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle; omega
  -- Pair every `S` with `symmDiff S {i₀}` (using `Finset.filter (i₀ ∈ ·)` vs `i₀ ∉ ·`)!
  let c : K := (∏ r ∈ Finset.univ \ T, a r) * (∏ r : T, b r.1 (g r))
  have hterm : ∀ S : Finset (Fin k),
      (-1 : K) ^ S.card * ((∏ r ∈ Finset.univ \ T, a r) *
        if ∀ r : T, g r ∈ S then ∏ r : T, b r.1 (g r) else 0) =
      if ∀ r : T, g r ∈ S then (-1 : K) ^ S.card * c else 0 := fun S => by
    split_ifs <;> simp [c]
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin k) => i₀ ∈ S)]
  have hbi : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => i₀ ∈ S),
        (if ∀ r : T, g r ∈ S then (-1 : K) ^ S.card * c else 0) =
      -(∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => i₀ ∉ S),
        (if ∀ r : T, g r ∈ S then (-1 : K) ^ S.card * c else 0)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun S => S.erase i₀)
      (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i₀ S⟩)
      (fun S₁ h₁ S₂ h₂ heq => by
        dsimp only at heq
        have h1 : i₀ ∈ S₁ := (Finset.mem_filter.mp h₁).2
        have h2 : i₀ ∈ S₂ := (Finset.mem_filter.mp h₂).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq])
      (fun S hS => by
        have hnot : i₀ ∉ S := (Finset.mem_filter.mp hS).2
        exact ⟨insert i₀ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i₀ S⟩,
          Finset.erase_insert hnot⟩)
      (fun S hS => by
        have hin : i₀ ∈ S := (Finset.mem_filter.mp hS).2
        have hiff : (∀ r : T, g r ∈ S) ↔ (∀ r : T, g r ∈ S.erase i₀) :=
          ⟨fun h r => Finset.mem_erase.mpr ⟨hi₀ r, h r⟩, fun h r => Finset.mem_of_mem_erase (h r)⟩
        have hcard : S.card = (S.erase i₀).card + 1 := (Finset.card_erase_add_one hin).symm
        split_ifs
        · rw [hcard, pow_succ]; ring
        · exact absurd (hiff.mp ‹_›) ‹_›
        · exact absurd (hiff.mpr ‹_›) ‹_›
        · exact neg_zero.symm)
  rw [hbi, neg_add_cancel]

/-- Consequence: if `A : H →ₗ M_k(K)` (`k ≥ 1`, `k ≤ finrank H`), then `∃ h ∈ H \ {0}` such that
EITHER `(A h).det ≠ 0` OR `(1 + A h).det ≠ 0`! -/
private lemma exists_det_or_det_shift_ne_zero {K H : Type*} [Field K] [AddCommGroup H] [Module K H]
    [Module.Finite K H] {k : ℕ} (hk : 1 ≤ k) (hdim : k ≤ finrank K H)
    (A : H →ₗ[K] Matrix (Fin k) (Fin k) K) :
    ∃ h : H, h ≠ 0 ∧ ((A h).det ≠ 0 ∨ (1 + A h).det ≠ 0) := by
  classical
  by_contra hall; push Not at hall
  let B := Module.finBasis K H
  let hvec : Fin k → H := fun i => B ⟨i.1, by omega⟩
  have hh_li : LinearIndependent K hvec :=
    B.linearIndependent.comp (fun i : Fin k => ⟨i.1, by omega⟩)
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  have hzero := alt_sum_det_shift_eq_zero hk (fun i => A (hvec i))
  rw [Finset.sum_eq_single (∅ : Finset (Fin k))] at hzero
  · simp only [Finset.card_empty, pow_zero, one_mul, Finset.sum_empty, add_zero, Matrix.det_one] at hzero
    have hdet0 : (0 : Matrix (Fin k) (Fin k) K).det = 0 := by
      rw [Matrix.det_apply]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin k)) (by simp), smul_zero]
    rw [hdet0, sub_zero] at hzero
    exact one_ne_zero hzero
  · intro S _ hSne
    have hS_ne0 : ∑ i ∈ S, hvec i ≠ 0 := fun h0 => by
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
      have hcomb : ∑ i : Fin k, (if i ∈ S then (1 : K) else 0) • hvec i = 0 := by
        rw [← h0]; simp [Finset.sum_ite_mem]
      have hc := Fintype.linearIndependent_iff.mp hh_li _ hcomb i₀
      simp [hi₀] at hc
    have hA_eq : ∑ i ∈ S, A (hvec i) = A (∑ i ∈ S, hvec i) := (map_sum A hvec S).symm
    rw [hA_eq, (hall _ hS_ne0).1, (hall _ hS_ne0).2, sub_zero, mul_zero]
  · intro hm'; exact absurd (Finset.mem_univ _) hm'

/-- Single-vector replacement avoiding a subspace `F` while preserving LI of `evalOnTuple`:
if `U : Fin r → K^{m × b}` is LI on `n : Fin d → K^b` (`d ≥ 1`), `K_rest = ker(eval on n_{1..d-1}) ∩ span U`
has `k₀ = finrank K_rest`, and `finrank (span(n) ⊔ F) + k₀ ≤ b`, then there exists `h` in a complement
`H` of `span(n) ⊔ F` (`h ≠ 0`) and `ε ∈ {0, 1}` such that replacing `n 0` by `ε • n 0 + h` preserves LI of `U`! -/
private lemma exists_replace_vec_avoiding {K : Type*} [Field K] {m b d r : ℕ} (hd : 1 ≤ d)
    (U : Fin r → Matrix (Fin m) (Fin b) K)
    (n : Fin d → (Fin b → K))
    (hli_U : LinearIndependent K (fun i : Fin r => evalOnTuple n (U i)))
    (F : Submodule K (Fin b → K))
    (hlt : finrank K (Submodule.span K (Set.range n) ⊔ F : Submodule K (Fin b → K)) < b)
    (hroom : finrank K (Submodule.span K (Set.range n) ⊔ F : Submodule K (Fin b → K)) +
        finrank K (Submodule.span K (Set.range U) ⊓
          LinearMap.ker (evalOnTuple (fun j : Fin (d - 1) => n ⟨j.1 + 1, by omega⟩)) :
            Submodule K (Matrix (Fin m) (Fin b) K)) ≤ b) :
    ∃ w : Fin b → K, w ∉ Submodule.span K (Set.range n) ⊔ F ∧
      (∀ (x : Fin b → K), x ∈ Submodule.span K (Set.range (fun j : Fin (d - 1) => n ⟨j.1 + 1, by omega⟩)) →
        ∀ c : K, c • w + x ∈ F → c = 0) ∧
      LinearIndependent K (fun i : Fin r => evalOnTuple
        (fun j : Fin d => if j.1 = 0 then w else n j) (U i)) := by
  classical
  let SU : Submodule K (Matrix (Fin m) (Fin b) K) := Submodule.span K (Set.range U)
  let nrest : Fin (d - 1) → (Fin b → K) := fun j => n ⟨j.1 + 1, by omega⟩
  let Krest : Submodule K (Matrix (Fin m) (Fin b) K) := SU ⊓ LinearMap.ker (evalOnTuple nrest)
  let k₀ := finrank K Krest
  let SpF : Submodule K (Fin b → K) := Submodule.span K (Set.range n) ⊔ F
  obtain ⟨H, hH⟩ := Submodule.exists_isCompl SpF
  have hH_dim : k₀ ≤ finrank K H := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq SpF H
    rw [hH.sup_eq_top, hH.inf_eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at hsum
    change finrank K SpF + k₀ ≤ b at hroom; omega
  have hcheck_w : ∀ (h : Fin b → K) (ε : K), h ∈ H → h ≠ 0 →
      (∀ M : Krest, M.1 *ᵥ (ε • n ⟨0, by omega⟩ + h) = 0 → M = 0) →
      ∃ w : Fin b → K, w ∉ SpF ∧
        (∀ x ∈ Submodule.span K (Set.range nrest), ∀ c : K, c • w + x ∈ F → c = 0) ∧
        LinearIndependent K (fun i : Fin r => evalOnTuple
          (fun j : Fin d => if j.1 = 0 then w else n j) (U i)) := by
    intro h ε hh_H hh_ne hinj
    let w := ε • n ⟨0, by omega⟩ + h
    have hw_not : w ∉ SpF := fun hw_in => by
      have hh_in : h ∈ SpF := by
        have h1 : ε • n ⟨0, by omega⟩ ∈ SpF :=
          Submodule.mem_sup_left (Submodule.smul_mem _ ε (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩))
        simpa [w, add_sub_cancel_left] using SpF.sub_mem hw_in h1
      have hbot : h ∈ SpF ⊓ H := ⟨hh_in, hh_H⟩
      rw [hH.inf_eq_bot, Submodule.mem_bot] at hbot
      exact hh_ne hbot
    refine ⟨w, hw_not, fun x hx c hcx => ?_, ?_⟩
    · by_contra hc0
      have hh_in : c • h ∈ SpF := by
        have h1 : c • (ε • n ⟨0, by omega⟩) ∈ SpF :=
          Submodule.mem_sup_left (Submodule.smul_mem _ c (Submodule.smul_mem _ ε (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)))
        have h2 : x ∈ SpF := Submodule.mem_sup_left (Submodule.span_mono (by
          rintro _ ⟨j, rfl⟩; exact ⟨⟨j.1 + 1, by omega⟩, rfl⟩) hx)
        have h3 : c • w + x ∈ SpF := Submodule.mem_sup_right hcx
        have h4 : c • h = (c • w + x) - (c • (ε • n ⟨0, by omega⟩) + x) := by
          simp only [w, smul_add]; abel
        rw [h4]; exact SpF.sub_mem h3 (SpF.add_mem h1 h2)
      have hbot : c • h ∈ SpF ⊓ H := ⟨hh_in, H.smul_mem c hh_H⟩
      rw [hH.inf_eq_bot, Submodule.mem_bot] at hbot
      exact hh_ne ((smul_eq_zero.mp hbot).resolve_left hc0)
    · rw [Fintype.linearIndependent_iff]; intro g hg
      let M : Matrix (Fin m) (Fin b) K := ∑ i : Fin r, g i • U i
      have hM_SU : M ∈ SU := SU.sum_mem fun i _ => SU.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
      have hM_eval : ∀ j : Fin d, M *ᵥ (if j.1 = 0 then w else n j) = 0 := fun j => by
        have hj := congrFun hg j
        simpa [M, evalOnTuple, Matrix.sum_mulVec, Matrix.smul_mulVec] using hj
      have hM_Krest : M ∈ Krest := ⟨hM_SU, funext fun j => by
        change M *ᵥ nrest j = 0
        have hj := hM_eval ⟨j.1 + 1, by omega⟩
        simpa [nrest] using hj⟩
      have hM0 : (⟨M, hM_Krest⟩ : Krest) = 0 :=
        hinj ⟨M, hM_Krest⟩ (by simpa [w] using hM_eval ⟨0, by omega⟩)
      have hM_eq0 : M = 0 := congrArg Subtype.val hM0
      have hU_li : LinearIndependent K U := by
        rw [Fintype.linearIndependent_iff]; intro g' hg'
        refine Fintype.linearIndependent_iff.mp hli_U g' ?_
        have hlin : ∑ i : Fin r, g' i • evalOnTuple n (U i) = evalOnTuple n (∑ i : Fin r, g' i • U i) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => (map_smul _ _ _).symm
        rw [hlin, hg', map_zero]
      exact Fintype.linearIndependent_iff.mp hU_li g hM_eq0
  by_cases hk0 : k₀ = 0
  · have hH_pos : 0 < finrank K H := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq SpF H
      rw [hH.sup_eq_top, hH.inf_eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at hsum
      change finrank K SpF < b at hlt; omega
    have ⟨h, hh_H, hh_ne⟩ : ∃ h ∈ H, h ≠ 0 := by
      by_contra hall; push Not at hall
      have hbot : H = ⊥ := (Submodule.eq_bot_iff _).mpr hall
      rw [hbot, finrank_bot] at hH_pos; omega
    have hKbot : Krest = ⊥ := Submodule.finrank_eq_zero.mp hk0
    exact hcheck_w h 0 hh_H hh_ne fun M _ => by
      have hM0 : M.1 = 0 := (Submodule.mem_bot K).mp (hKbot ▸ M.2)
      exact Subtype.ext hM0
  · have hk_pos : 1 ≤ k₀ := by omega
    let BK := Module.finBasis K Krest
    let B : Krest →ₗ[K] (Fin m → K) :=
      { toFun := fun M => M.1 *ᵥ n ⟨0, by omega⟩
        map_add' := fun M₁ M₂ => Matrix.add_mulVec _ _ _
        map_smul' := fun c M => Matrix.smul_mulVec _ _ _ }
    have hB_inj : Function.Injective B := by
      rw [injective_iff_map_eq_zero]; intro M hM0
      apply Subtype.ext
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp M.2.1
      have heval0 : ∑ i : Fin r, g i • evalOnTuple n (U i) = 0 := funext fun j => by
        have hM_j : M.1 *ᵥ n j = 0 := by
          by_cases hj0 : j.1 = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hjeq]; exact hM0
          · have hjeq : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hjeq]; exact congrFun M.2.2 ⟨j.1 - 1, by omega⟩
        have hlin : (∑ i : Fin r, g i • evalOnTuple n (U i)) j = (∑ i : Fin r, g i • U i) *ᵥ n j := by
          simp [evalOnTuple, Matrix.sum_mulVec, Matrix.smul_mulVec]
        rw [hlin, hg, hM_j]; rfl
      have hg0 := Fintype.linearIndependent_iff.mp hli_U g heval0
      rw [← hg]; exact Finset.sum_eq_zero fun i _ => by rw [hg0 i, zero_smul]
    obtain ⟨L, hLB⟩ := LinearMap.exists_leftInverse_of_injective B (LinearMap.ker_eq_bot.mpr hB_inj)
    let A : H →ₗ[K] Matrix (Fin k₀) (Fin k₀) K :=
      { toFun := fun h => Matrix.of fun p q => BK.repr (L ((BK q).1 *ᵥ h.1)) p
        map_add' := fun h₁ h₂ => Matrix.ext fun p q => by simp [Matrix.mulVec_add, map_add]
        map_smul' := fun c h => Matrix.ext fun p q => by simp [Matrix.mulVec_smul, map_smul] }
    obtain ⟨h, hh_ne, hdet⟩ := exists_det_or_det_shift_ne_zero hk_pos hH_dim A
    have hmat_mulVec : ∀ (h' : H) (M : Krest),
        A h' *ᵥ ⇑(BK.repr M) = ⇑(BK.repr (L (M.1 *ᵥ h'.1))) := fun h' M => funext fun p => by
      have hM_eq : M = ∑ q : Fin k₀, BK.repr M q • BK q := (BK.sum_repr M).symm
      have hval : M.1 = ∑ q : Fin k₀, BK.repr M q • (BK q).1 := by
        have h := congrArg Subtype.val hM_eq
        rw [Submodule.coe_sum] at h
        exact h
      let φ : (Fin m → K) →ₗ[K] K := (Finsupp.lapply p).comp (BK.repr.toLinearMap.comp L)
      change ∑ q : Fin k₀, (BK.repr (L ((BK q).1 *ᵥ h'.1)) p) * BK.repr M q = φ (M.1 *ᵥ h'.1)
      rw [hval, Matrix.sum_mulVec, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Matrix.smul_mulVec, map_smul, smul_eq_mul, mul_comm]; rfl
    rcases hdet with hA0 | hA1
    · refine hcheck_w h.1 0 h.2 (fun h0 => hh_ne (Subtype.ext h0)) fun M hM0 => ?_
      rw [zero_smul, zero_add] at hM0
      have hMv0 : A h *ᵥ ⇑(BK.repr M) = 0 := by rw [hmat_mulVec, hM0, map_zero, map_zero]; rfl
      have hunit : IsUnit (A h) := (Matrix.isUnit_iff_isUnit_det (A h)).mpr (isUnit_iff_ne_zero.mpr hA0)
      have hrepr0 : BK.repr M = 0 := by
        have hinv : (hunit.unit⁻¹).1 * A h = 1 := hunit.unit.inv_mul
        have h1 := congrArg ((hunit.unit⁻¹).1 *ᵥ ·) hMv0
        rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact Finsupp.ext fun p => congrFun h1 p
      exact BK.repr.injective (by rw [hrepr0, map_zero])
    · refine hcheck_w h.1 1 h.2 (fun h0 => hh_ne (Subtype.ext h0)) fun M hM0 => ?_
      rw [one_smul, Matrix.mulVec_add] at hM0
      have hLB_M : L (M.1 *ᵥ n ⟨0, by omega⟩) = M := LinearMap.congr_fun hLB M
      have hMv0 : (1 + A h) *ᵥ ⇑(BK.repr M) = 0 := funext fun p => by
        have h1 : ((1 + A h) *ᵥ ⇑(BK.repr M)) p = BK.repr M p + (A h *ᵥ ⇑(BK.repr M)) p := by
          simp [Matrix.add_mulVec, Matrix.one_mulVec]
        rw [h1, hmat_mulVec]
        have h2 : BK.repr M p + BK.repr (L (M.1 *ᵥ h.1)) p = BK.repr (M + L (M.1 *ᵥ h.1)) p := by
          rw [map_add]; rfl
        have hadd : M + L (M.1 *ᵥ h.1) = 0 := by
          calc M + L (M.1 *ᵥ h.1)
              = L (M.1 *ᵥ n ⟨0, by omega⟩) + L (M.1 *ᵥ h.1) := by rw [hLB_M]
            _ = L (M.1 *ᵥ n ⟨0, by omega⟩ + M.1 *ᵥ h.1) := (map_add _ _ _).symm
            _ = 0 := by rw [hM0, map_zero]
        rw [h2, hadd, map_zero]; rfl
      have hunit : IsUnit (1 + A h) := (Matrix.isUnit_iff_isUnit_det (1 + A h)).mpr (isUnit_iff_ne_zero.mpr hA1)
      have hrepr0 : BK.repr M = 0 := by
        have hinv : (hunit.unit⁻¹).1 * (1 + A h) = 1 := hunit.unit.inv_mul
        have h1 := congrArg ((hunit.unit⁻¹).1 *ᵥ ·) hMv0
        rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact Finsupp.ext fun p => congrFun h1 p
      exact BK.repr.injective (by rw [hrepr0, map_zero])


/-- Helper: LI of `evalOnTuple` on `U` is invariant under replacing `n` by any tuple with `span n ≤ span n'`. -/
private lemma evalOnTuple_li_of_span_le {K : Type*} [Field K] {m b d d' r : ℕ}
    {U : Fin r → Matrix (Fin m) (Fin b) K}
    {n : Fin d → (Fin b → K)} {n' : Fin d' → (Fin b → K)}
    (hli : LinearIndependent K (fun i : Fin r => evalOnTuple n (U i)))
    (hle : Submodule.span K (Set.range n) ≤ Submodule.span K (Set.range n')) :
    LinearIndependent K (fun i : Fin r => evalOnTuple n' (U i)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  refine Fintype.linearIndependent_iff.mp hli g (funext fun j => ?_)
  let M : Matrix (Fin m) (Fin b) K := ∑ i : Fin r, g i • U i
  have hM_n' : ∀ l : Fin d', M *ᵥ n' l = 0 := fun l => by
    have hl := congrFun hg l
    simpa [M, evalOnTuple, Matrix.sum_mulVec, Matrix.smul_mulVec] using hl
  have hnj : n j ∈ Submodule.span K (Set.range n') := hle (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hnj
  have hM_nj : M *ᵥ n j = 0 := by
    rw [← hα, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [Matrix.mulVec_smul, hM_n' l, smul_zero]
  simpa [M, evalOnTuple, Matrix.sum_mulVec, Matrix.smul_mulVec] using hM_nj

/-- Helper: given LI `n : Fin d → K^b` and nonzero `v₀ ∈ span(n)`, rotate to a basis `n_rot` of `span(n)`
with `n_rot 0 = v₀` (and `v₀ ∉ span(n_rot 1..d-1)`). -/
private lemma exists_basis_starting_with {K : Type*} [Field K] {b d : ℕ} (hd : 1 ≤ d)
    (n : Fin d → (Fin b → K)) (hn : LinearIndependent K n)
    (v₀ : Fin b → K) (hv₀_ne : v₀ ≠ 0) (hv₀_mem : v₀ ∈ Submodule.span K (Set.range n)) :
    ∃ n_rot : Fin d → (Fin b → K),
      LinearIndependent K n_rot ∧
      Submodule.span K (Set.range n_rot) = Submodule.span K (Set.range n) ∧
      n_rot ⟨0, by omega⟩ = v₀ := by
  classical
  let N := Submodule.span K (Set.range n)
  have hN_dim : finrank K N = d := by rw [finrank_span_eq_card hn, Fintype.card_fin]
  let V0 : Submodule K (Fin b → K) := Submodule.span K ({v₀} : Set (Fin b → K))
  have hV0_dim : finrank K V0 = 1 := finrank_span_singleton hv₀_ne
  obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl V0
  let C : Submodule K (Fin b → K) := N ⊓ C0
  have hC_dim : finrank K C = d - 1 := by
    have hV0_le_N : V0 ≤ N := (Submodule.span_singleton_le_iff_mem _ _).mpr hv₀_mem
    have hNC0_top : N ⊔ C0 = ⊤ := eq_top_iff.mpr (hC0.sup_eq_top ▸ sup_le_sup_right hV0_le_N C0)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq N C0
    have hsum0 := Submodule.finrank_sup_add_finrank_inf_eq V0 C0
    rw [hC0.sup_eq_top, hC0.inf_eq_bot, finrank_top, finrank_bot, add_zero, hV0_dim, Module.finrank_fin_fun] at hsum0
    rw [hNC0_top, finrank_top, Module.finrank_fin_fun, hN_dim] at hsum
    dsimp only [C]; omega
  let BC := (Module.finBasis K C).reindex (finCongr hC_dim)
  let n_rot : Fin d → (Fin b → K) := fun j =>
    if hj : j.1 = 0 then v₀ else (BC ⟨j.1 - 1, by omega⟩).1
  have hrot_li : LinearIndependent K n_rot := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg_split : g ⟨0, by omega⟩ • v₀ +
        ∑ j : Fin (d - 1), g ⟨j.1 + 1, by omega⟩ • (BC j).1 = 0 := by
      rw [← hg]; symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.1 = 0)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 = 0), g j • n_rot j =
          g ⟨0, by omega⟩ • v₀ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [n_rot]
        · intro j hj hne; exfalso; exact hne (Fin.ext (Finset.mem_filter.mp hj).2)
        · intro hm'; exfalso; exact hm' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      rw [h0]; congr 1; symm
      refine Finset.sum_nbij (fun j : Fin (d - 1) => (⟨j.1 + 1, by omega⟩ : Fin d))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j hj => by
          have hne : j.1 ≠ 0 := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun j _ => by
          have hne : j.1 + 1 ≠ 0 := by omega
          have hsub : j.1 + 1 - 1 = j.1 := by omega
          simp only [n_rot, hne, ↓reduceDIte, hsub, Fin.eta])
    have hV0_in : g ⟨0, by omega⟩ • v₀ ∈ V0 := Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hC_in : ∑ j : Fin (d - 1), g ⟨j.1 + 1, by omega⟩ • (BC j).1 ∈ C0 :=
      C0.sum_mem fun j _ => C0.smul_mem _ (BC j).2.2
    have hneg_in : -(g ⟨0, by omega⟩ • v₀) ∈ C0 := by
      have h1 : ∑ j : Fin (d - 1), g ⟨j.1 + 1, by omega⟩ • (BC j).1 = -(g ⟨0, by omega⟩ • v₀) :=
        eq_neg_of_add_eq_zero_right hg_split
      rwa [← h1]
    have hbot : g ⟨0, by omega⟩ • v₀ ∈ V0 ⊓ C0 := ⟨hV0_in, by simpa using C0.neg_mem hneg_in⟩
    rw [hC0.inf_eq_bot, Submodule.mem_bot] at hbot
    have hg0 : g ⟨0, by omega⟩ = 0 := (smul_eq_zero.mp hbot).resolve_right hv₀_ne
    rw [hbot, zero_add] at hg_split
    have hg_rest : ∀ j : Fin (d - 1), g ⟨j.1 + 1, by omega⟩ = 0 :=
      Fintype.linearIndependent_iff.mp BC.linearIndependent _ (Subtype.ext (by simpa using hg_split))
    intro j
    by_cases hj : j.1 = 0
    · have : j = ⟨0, by omega⟩ := Fin.ext hj; rwa [this]
    · have : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega); rw [this]; exact hg_rest ⟨j.1 - 1, by omega⟩
  have hspan_le : Submodule.span K (Set.range n_rot) ≤ N := by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    by_cases hj : j.1 = 0
    · simp only [n_rot, hj, ↓reduceDIte]; exact hv₀_mem
    · simp only [n_rot, hj, ↓reduceDIte]; exact (BC ⟨j.1 - 1, by omega⟩).2.1
  have hspan_eq : Submodule.span K (Set.range n_rot) = N :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_eq_card hrot_li, Fintype.card_fin, hN_dim])
  exact ⟨n_rot, hrot_li, hspan_eq, by simp [n_rot]⟩

/-- Universal 1-dimensional avoiding `d`-subspace theorem (ANY `r`, `1 ≤ m`, `1 ≤ d`, EVERY field `K`!):
given `U : Fin r → K^{m × (m + d)}` LI on a `d`-tuple `n` and ANY nonzero `v₀ ∈ K^{m+d}`, there exists
an LI `d`-tuple `n'` with `v₀ ∉ span(n')` AND `U` still LI on `n'`! -/
private lemma exists_avoiding_d_subspace_1d {K : Type*} [Field K] {m d r : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d)
    (U : Fin r → Matrix (Fin m) (Fin (m + d)) K)
    (n : Fin d → (Fin (m + d) → K)) (hn : LinearIndependent K n)
    (hli_U : LinearIndependent K (fun i : Fin r => evalOnTuple n (U i)))
    (v₀ : Fin (m + d) → K) (hv₀ : v₀ ≠ 0) :
    ∃ n' : Fin d → (Fin (m + d) → K),
      LinearIndependent K n' ∧
      v₀ ∉ Submodule.span K (Set.range n') ∧
      LinearIndependent K (fun i : Fin r => evalOnTuple n' (U i)) := by
  classical
  by_cases hmem : v₀ ∈ Submodule.span K (Set.range n)
  · obtain ⟨n_rot, hn_rot_li, hn_rot_span, hn_rot0⟩ := exists_basis_starting_with hd n hn v₀ hv₀ hmem
    have hli_rot : LinearIndependent K (fun i : Fin r => evalOnTuple n_rot (U i)) :=
      evalOnTuple_li_of_span_le hli_U hn_rot_span.ge
    let F := Submodule.span K ({v₀} : Set (Fin (m + d) → K))
    have hsup_eq : Submodule.span K (Set.range n_rot) ⊔ F = Submodule.span K (Set.range n_rot) :=
      sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr (by rw [← hn_rot0]; exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩))
    have hdim_sup : finrank K (Submodule.span K (Set.range n_rot) ⊔ F : Submodule K (Fin (m + d) → K)) = d := by
      rw [hsup_eq, finrank_span_eq_card hn_rot_li, Fintype.card_fin]
    let SU := Submodule.span K (Set.range U)
    let nrest : Fin (d - 1) → (Fin (m + d) → K) := fun j => n_rot ⟨j.1 + 1, by omega⟩
    let Krest : Submodule K (Matrix (Fin m) (Fin (m + d)) K) := SU ⊓ LinearMap.ker (evalOnTuple nrest)
    have hk0_le_m : finrank K Krest ≤ m := by
      let ev0 : Krest →ₗ[K] (Fin m → K) :=
        { toFun := fun M => M.1 *ᵥ n_rot ⟨0, by omega⟩
          map_add' := fun _ _ => Matrix.add_mulVec _ _ _
          map_smul' := fun _ _ => Matrix.smul_mulVec _ _ _ }
      have hinj : Function.Injective ev0 := by
        rw [injective_iff_map_eq_zero]; intro M hM0
        apply Subtype.ext
        obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp M.2.1
        have heval0 : ∑ i : Fin r, g i • evalOnTuple n_rot (U i) = 0 := funext fun j => by
          have hM_j : M.1 *ᵥ n_rot j = 0 := by
            by_cases hj0 : j.1 = 0
            · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]; exact hM0
            · rw [show j = ⟨(j.1 - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
              exact congrFun M.2.2 ⟨j.1 - 1, by omega⟩
          have hlin : (∑ i : Fin r, g i • evalOnTuple n_rot (U i)) j = (∑ i : Fin r, g i • U i) *ᵥ n_rot j := by
            simp [evalOnTuple, Matrix.sum_mulVec, Matrix.smul_mulVec]
          rw [hlin, hg, hM_j]; rfl
        have hg0 := Fintype.linearIndependent_iff.mp hli_rot g heval0
        rw [← hg]; exact Finset.sum_eq_zero fun i _ => by rw [hg0 i, zero_smul]
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_fin_fun] at hle; exact hle
    obtain ⟨w, hw_not, hw_avoid, hli_new⟩ := exists_replace_vec_avoiding hd U n_rot hli_rot F
      (by omega) (by change finrank K (Submodule.span K (Set.range n_rot) ⊔ F : Submodule K _) + finrank K Krest ≤ m + d; omega)
    let n' : Fin d → (Fin (m + d) → K) := fun j => if j.1 = 0 then w else n_rot j
    have hnrest_li : LinearIndependent K nrest :=
      hn_rot_li.comp (fun j : Fin (d - 1) => ⟨j.1 + 1, by omega⟩)
        (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    have hsum_split : ∀ (f : Fin d → (Fin (m + d) → K)),
        ∑ j : Fin d, f j = f ⟨0, by omega⟩ + ∑ j : Fin (d - 1), f ⟨j.1 + 1, by omega⟩ := fun f => by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.1 = 0)]
      congr 1
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
        · intro j hj hne; exfalso; exact hne (Fin.ext (Finset.mem_filter.mp hj).2)
        · intro hm'; exfalso; exact hm' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      · symm
        refine Finset.sum_nbij (fun j : Fin (d - 1) => (⟨j.1 + 1, by omega⟩ : Fin d))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j hj => ⟨⟨j.1 - 1, by have hne : j.1 ≠ 0 := (Finset.mem_filter.mp hj).2; omega⟩,
            Finset.mem_univ _, Fin.ext (by
              have hne : j.1 ≠ 0 := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
          (fun j _ => rfl)
    have hn'_li : LinearIndependent K n' := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hsplit : g ⟨0, by omega⟩ • w + ∑ j : Fin (d - 1), g ⟨j.1 + 1, by omega⟩ • nrest j = 0 := by
        have h1 := hsum_split (fun i => g i • n' i)
        rw [hg] at h1
        simpa [n', nrest] using h1.symm
      have hx_mem : ∑ j : Fin (d - 1), g ⟨j.1 + 1, by omega⟩ • nrest j ∈ Submodule.span K (Set.range nrest) :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hg0 : g ⟨0, by omega⟩ = 0 := hw_avoid _ hx_mem _ (by rw [hsplit]; exact F.zero_mem)
      rw [hg0, zero_smul, zero_add] at hsplit
      have hg_rest := Fintype.linearIndependent_iff.mp hnrest_li _ hsplit
      intro j
      by_cases hj : j.1 = 0
      · rw [show j = ⟨0, by omega⟩ from Fin.ext hj]; exact hg0
      · rw [show j = ⟨(j.1 - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hg_rest ⟨j.1 - 1, by omega⟩
    have hv₀_not : v₀ ∉ Submodule.span K (Set.range n') := fun hm' => by
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm'
      have hsplit : g ⟨0, by omega⟩ • w + ∑ j : Fin (d - 1), g ⟨j.1 + 1, by omega⟩ • nrest j = v₀ := by
        have h1 := hsum_split (fun i => g i • n' i)
        rw [hg] at h1
        simpa [n', nrest] using h1.symm
      have hx_mem : ∑ j : Fin (d - 1), g ⟨j.1 + 1, by omega⟩ • nrest j ∈ Submodule.span K (Set.range nrest) :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hg0 : g ⟨0, by omega⟩ = 0 := hw_avoid _ hx_mem _ (by rw [hsplit]; exact Submodule.subset_span rfl)
      rw [hg0, zero_smul, zero_add] at hsplit
      let coeff : Fin d → K := fun j => if j.1 = 0 then (-1 : K) else g j
      have hcomb : ∑ j : Fin d, coeff j • n_rot j = 0 := by
        rw [hsum_split]
        have h0 : coeff ⟨0, by omega⟩ • n_rot ⟨0, by omega⟩ = -v₀ := by simp [coeff, hn_rot0]
        have h1 : ∑ j : Fin (d - 1), coeff ⟨j.1 + 1, by omega⟩ • n_rot ⟨j.1 + 1, by omega⟩ = v₀ := by
          have hEq : ∑ j : Fin (d - 1), coeff ⟨j.1 + 1, by omega⟩ • n_rot ⟨j.1 + 1, by omega⟩ =
              ∑ j : Fin (d - 1), g ⟨j.1 + 1, by omega⟩ • nrest j :=
            Finset.sum_congr rfl fun j _ => by simp [coeff, nrest]
          exact hEq.trans hsplit
        rw [h0, h1, neg_add_cancel]
      have hc0 := Fintype.linearIndependent_iff.mp hn_rot_li coeff hcomb ⟨0, by omega⟩
      simp [coeff] at hc0
    exact ⟨n', hn'_li, hv₀_not, hli_new⟩
  · exact ⟨n, hn, hmem, hli_U⟩

/-- Greedy kernel-preserving subset extraction: given `U : Fin r → K^{m × b}` and `nrest : Fin s → K^b`,
there exists a subset of `t' ≤ finrank(span U) - finrank(Krest)` vectors from `nrest` with the SAME kernel! -/
private lemma exists_small_ker_preserving_tuple {K : Type*} [Field K] {m b r s : ℕ}
    (U : Fin r → Matrix (Fin m) (Fin b) K)
    (nrest : Fin s → (Fin b → K)) :
    let SU := Submodule.span K (Set.range U)
    let Krest : Submodule K (Matrix (Fin m) (Fin b) K) := SU ⊓ LinearMap.ker (evalOnTuple nrest)
    ∃ (t' : ℕ) (nkeep : Fin t' → (Fin b → K)),
      t' ≤ finrank K SU - finrank K Krest ∧
      LinearIndependent K nkeep ∧
      Submodule.span K (Set.range nkeep) ≤ Submodule.span K (Set.range nrest) ∧
      SU ⊓ LinearMap.ker (evalOnTuple nkeep) = Krest := by
  classical
  let SU := Submodule.span K (Set.range U)
  let Krest : Submodule K (Matrix (Fin m) (Fin b) K) := SU ⊓ LinearMap.ker (evalOnTuple nrest)
  suffices hrec : ∀ (q : ℕ) (t' : ℕ) (nkeep : Fin t' → (Fin b → K)),
      LinearIndependent K nkeep →
      Submodule.span K (Set.range nkeep) ≤ Submodule.span K (Set.range nrest) →
      t' + finrank K (SU ⊓ LinearMap.ker (evalOnTuple nkeep) : Submodule K _) ≤ finrank K SU →
      finrank K (SU ⊓ LinearMap.ker (evalOnTuple nkeep) : Submodule K _) - finrank K Krest ≤ q →
      ∃ (t'' : ℕ) (nk : Fin t'' → (Fin b → K)),
        t'' ≤ finrank K SU - finrank K Krest ∧
        LinearIndependent K nk ∧
        Submodule.span K (Set.range nk) ≤ Submodule.span K (Set.range nrest) ∧
        SU ⊓ LinearMap.ker (evalOnTuple nk) = Krest by
    have h0le : finrank K (SU ⊓ LinearMap.ker (evalOnTuple (Fin.elim0 : Fin 0 → (Fin b → K))) : Submodule K _) ≤ finrank K SU :=
      Submodule.finrank_mono inf_le_left
    exact hrec (finrank K SU) 0 Fin.elim0 (linearIndependent_empty_type) (by simp) (by omega) (by omega)
  intro q
  induction q with
  | zero =>
    intro t' nkeep hli hsub hsum hdiff
    have hK_le : Krest ≤ SU ⊓ LinearMap.ker (evalOnTuple nkeep) := fun M hM => ⟨hM.1, funext fun i => by
      have hi : nkeep i ∈ Submodule.span K (Set.range nrest) := hsub (Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hi
      change M *ᵥ nkeep i = 0
      rw [← hα, Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [Matrix.mulVec_smul]; have hj : M *ᵥ nrest j = 0 := congrFun hM.2 j; rw [hj, smul_zero]⟩
    have hK_fin_le : finrank K Krest ≤ finrank K (SU ⊓ LinearMap.ker (evalOnTuple nkeep) : Submodule K _) :=
      Submodule.finrank_mono hK_le
    have hK_eq : SU ⊓ LinearMap.ker (evalOnTuple nkeep) = Krest :=
      (Submodule.eq_of_le_of_finrank_eq hK_le (by omega)).symm
    exact ⟨t', nkeep, by omega, hli, hsub, hK_eq⟩
  | succ q' ih =>
    intro t' nkeep hli hsub hsum hdiff
    let Kcur : Submodule K (Matrix (Fin m) (Fin b) K) := SU ⊓ LinearMap.ker (evalOnTuple nkeep)
    have hK_le : Krest ≤ Kcur := fun M hM => ⟨hM.1, funext fun i => by
      have hi : nkeep i ∈ Submodule.span K (Set.range nrest) := hsub (Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hi
      change M *ᵥ nkeep i = 0
      rw [← hα, Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [Matrix.mulVec_smul]; have hj : M *ᵥ nrest j = 0 := congrFun hM.2 j; rw [hj, smul_zero]⟩
    by_cases heq : Kcur = Krest
    · have hfin_eq : finrank K Kcur = finrank K Krest := by rw [heq]
      dsimp only [Kcur] at hfin_eq; exact ⟨t', nkeep, by omega, hli, hsub, heq⟩
    · have ⟨M, hM_cur, hM_not_rest⟩ : ∃ M ∈ Kcur, M ∉ Krest := by
        by_contra hall; push Not at hall
        exact heq (le_antisymm hall hK_le)
      have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin s, M *ᵥ nrest j₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hM_not_rest ⟨hM_cur.1, funext hall⟩
      have hnot_sp : nrest j₀ ∉ Submodule.span K (Set.range nkeep) := fun hm' => by
        obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm'
        apply hj₀; rw [← hα, Matrix.mulVec_sum]
        exact Finset.sum_eq_zero fun i _ => by
          rw [Matrix.mulVec_smul]; have hi : M *ᵥ nkeep i = 0 := congrFun hM_cur.2 i; rw [hi, smul_zero]
      let nkeep' : Fin (t' + 1) → (Fin b → K) := Fin.snoc nkeep (nrest j₀)
      have hli' : LinearIndependent K nkeep' := li_snoc_of_not_mem_span hli hnot_sp
      have hsub' : Submodule.span K (Set.range nkeep') ≤ Submodule.span K (Set.range nrest) := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [nkeep', Fin.snoc_last]; exact Submodule.subset_span ⟨j₀, rfl⟩
        · simp only [nkeep', Fin.snoc_castSucc]; exact hsub (Submodule.subset_span ⟨i', rfl⟩)
      let Knew : Submodule K (Matrix (Fin m) (Fin b) K) := SU ⊓ LinearMap.ker (evalOnTuple nkeep')
      have hKnew_lt : Knew < Kcur := by
        refine lt_of_le_of_ne (fun M' hM' => ⟨hM'.1, funext fun i => ?_⟩) (fun hEq => hj₀ ?_)
        · change M' *ᵥ nkeep i = 0
          have hi : M' *ᵥ nkeep' i.castSucc = 0 := congrFun hM'.2 i.castSucc
          simpa [nkeep', Fin.snoc_castSucc] using hi
        · have hM_new : M ∈ Knew := hEq.symm ▸ hM_cur
          have hl : M *ᵥ nkeep' (Fin.last t') = 0 := congrFun hM_new.2 (Fin.last t')
          simpa [nkeep', Fin.snoc_last] using hl
      have hlt_dim : finrank K Knew < finrank K Kcur := Submodule.finrank_lt_finrank_of_lt hKnew_lt
      have hK_le_new : finrank K Krest ≤ finrank K Kcur := Submodule.finrank_mono hK_le
      dsimp only [Knew, Kcur] at hlt_dim hK_le_new
      exact ih (t' + 1) nkeep' hli' hsub' (by omega) (by omega)

/-- Universal 2-dimensional avoiding `d`-subspace theorem (`3 ≤ m`, `1 ≤ d`, `r = d + 1`, EVERY field `K`!):
given `U : Fin (d + 1) → K^{m × (m + d)}` LI on an LI `d`-tuple `n` and ANY subspace `F ≤ K^{m+d}` of
dimension `≤ 2`, there exists an LI `d`-tuple `n'` with `span(n') ⊓ F = ⊥` AND `U` still LI on `n'`! -/
private lemma exists_avoiding_d_subspace_2d {K : Type*} [Field K] {m d : ℕ}
    (hm : 3 ≤ m) (hd : 1 ≤ d)
    (U : Fin (d + 1) → Matrix (Fin m) (Fin (m + d)) K)
    (n : Fin d → (Fin (m + d) → K)) (hn : LinearIndependent K n)
    (hli_U : LinearIndependent K (fun i : Fin (d + 1) => evalOnTuple n (U i)))
    (F : Submodule K (Fin (m + d) → K)) (hF : finrank K F ≤ 2) :
    ∃ n' : Fin d → (Fin (m + d) → K),
      LinearIndependent K n' ∧
      Submodule.span K (Set.range n') ⊓ F = ⊥ ∧
      LinearIndependent K (fun i : Fin (d + 1) => evalOnTuple n' (U i)) := by
  classical
  have hsum_split : ∀ (f : Fin d → (Fin (m + d) → K)),
      ∑ j : Fin d, f j = f ⟨0, by omega⟩ + ∑ j : Fin (d - 1), f ⟨j.1 + 1, by omega⟩ := fun f => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.1 = 0)]
    congr 1
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
      · intro j hj hne; exfalso; exact hne (Fin.ext (Finset.mem_filter.mp hj).2)
      · intro hm'; exfalso; exact hm' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    · symm
      refine Finset.sum_nbij (fun j : Fin (d - 1) => (⟨j.1 + 1, by omega⟩ : Fin d))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j hj => ⟨⟨j.1 - 1, by have hne : j.1 ≠ 0 := (Finset.mem_filter.mp hj).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by
            have hne : j.1 ≠ 0 := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
        (fun j _ => rfl)
  suffices hrec : ∀ (q : ℕ) (n : Fin d → (Fin (m + d) → K)),
      LinearIndependent K n →
      LinearIndependent K (fun i : Fin (d + 1) => evalOnTuple n (U i)) →
      finrank K (Submodule.span K (Set.range n) ⊓ F : Submodule K (Fin (m + d) → K)) ≤ q →
      ∃ n' : Fin d → (Fin (m + d) → K),
        LinearIndependent K n' ∧
        Submodule.span K (Set.range n') ⊓ F = ⊥ ∧
        LinearIndependent K (fun i : Fin (d + 1) => evalOnTuple n' (U i)) by
    exact hrec 2 n hn hli_U ((Submodule.finrank_mono inf_le_right).trans hF)
  intro q
  induction q with
  | zero =>
    intro n hn hli hq
    exact ⟨n, hn, Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hq), hli⟩
  | succ q' ih =>
    intro n hn hli hq
    by_cases h0 : finrank K (Submodule.span K (Set.range n) ⊓ F : Submodule K (Fin (m + d) → K)) = 0
    · exact ⟨n, hn, Submodule.finrank_eq_zero.mp h0, hli⟩
    · have ⟨v₀, hv₀_in, hv₀_ne⟩ : ∃ v₀ ∈ Submodule.span K (Set.range n) ⊓ F, v₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have hbot : Submodule.span K (Set.range n) ⊓ F = ⊥ := (Submodule.eq_bot_iff _).mpr hall
        rw [hbot, finrank_bot] at h0; exact h0 rfl
      obtain ⟨n_rot, hn_rot_li, hn_rot_span, hn_rot0⟩ := exists_basis_starting_with hd n hn v₀ hv₀_ne hv₀_in.1
      have hli_rot : LinearIndependent K (fun i : Fin (d + 1) => evalOnTuple n_rot (U i)) :=
        evalOnTuple_li_of_span_le hli hn_rot_span.ge
      let SU := Submodule.span K (Set.range U)
      have hSU_dim : finrank K SU = d + 1 := by
        have hU_li : LinearIndependent K U := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          refine Fintype.linearIndependent_iff.mp hli_rot g ?_
          have hlin : ∑ i : Fin (d + 1), g i • evalOnTuple n_rot (U i) = evalOnTuple n_rot (∑ i : Fin (d + 1), g i • U i) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => (map_smul _ _ _).symm
          rw [hlin, hg, map_zero]
        rw [finrank_span_eq_card hU_li, Fintype.card_fin]
      let nrest : Fin (d - 1) → (Fin (m + d) → K) := fun j => n_rot ⟨j.1 + 1, by omega⟩
      let Krest : Submodule K (Matrix (Fin m) (Fin (m + d)) K) := SU ⊓ LinearMap.ker (evalOnTuple nrest)
      have hrest_lt : finrank K (Submodule.span K (Set.range nrest) ⊓ F : Submodule K (Fin (m + d) → K)) <
          finrank K (Submodule.span K (Set.range n_rot) ⊓ F : Submodule K (Fin (m + d) → K)) := by
        have hle : Submodule.span K (Set.range nrest) ⊓ F ≤ Submodule.span K (Set.range n_rot) ⊓ F :=
          inf_le_inf_right F (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨⟨j.1 + 1, by omega⟩, rfl⟩))
        have hne : Submodule.span K (Set.range nrest) ⊓ F ≠ Submodule.span K (Set.range n_rot) ⊓ F := fun hEq => by
          have hv₀_in_rest : v₀ ∈ Submodule.span K (Set.range nrest) := by
            have h1 : v₀ ∈ Submodule.span K (Set.range n_rot) ⊓ F := ⟨hn_rot_span.symm ▸ hv₀_in.1, hv₀_in.2⟩
            rw [← hEq] at h1; exact h1.1
          obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv₀_in_rest
          let coeff : Fin d → K := fun j => if hj : j.1 = 0 then (-1 : K) else g ⟨j.1 - 1, by omega⟩
          have hcomb : ∑ j : Fin d, coeff j • n_rot j = 0 := by
            rw [hsum_split]
            have hA : coeff ⟨0, by omega⟩ • n_rot ⟨0, by omega⟩ = -v₀ := by simp [coeff, hn_rot0]
            have hB : ∑ j : Fin (d - 1), coeff ⟨j.1 + 1, by omega⟩ • n_rot ⟨j.1 + 1, by omega⟩ = v₀ := by
              have hEq : ∑ j : Fin (d - 1), coeff ⟨j.1 + 1, by omega⟩ • n_rot ⟨j.1 + 1, by omega⟩ =
                  ∑ j : Fin (d - 1), g j • nrest j :=
                Finset.sum_congr rfl fun j _ => by
                  have hne : j.1 + 1 ≠ 0 := by omega
                  have hsub : j.1 + 1 - 1 = j.1 := by omega
                  simp only [coeff, nrest, hne, ↓reduceDIte, hsub, Fin.eta]
              exact hEq.trans hg
            rw [hA, hB, neg_add_cancel]
          have hc0 := Fintype.linearIndependent_iff.mp hn_rot_li coeff hcomb ⟨0, by omega⟩
          simp [coeff] at hc0
        exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
      have hsup_dim : finrank K (Submodule.span K (Set.range n_rot) ⊔ F : Submodule K (Fin (m + d) → K)) ≤ d + 1 := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K (Set.range n_rot)) F
        have h1 : finrank K (Submodule.span K (Set.range n_rot)) = d := by
          rw [finrank_span_eq_card hn_rot_li, Fintype.card_fin]
        have hinf_pos : 1 ≤ finrank K (Submodule.span K (Set.range n_rot) ⊓ F : Submodule K (Fin (m + d) → K)) := by
          rw [hn_rot_span]; omega
        omega
      have hk0_le_m : finrank K Krest ≤ m := by
        let ev0 : Krest →ₗ[K] (Fin m → K) :=
          { toFun := fun M => M.1 *ᵥ n_rot ⟨0, by omega⟩
            map_add' := fun _ _ => Matrix.add_mulVec _ _ _
            map_smul' := fun _ _ => Matrix.smul_mulVec _ _ _ }
        have hinj : Function.Injective ev0 := by
          rw [injective_iff_map_eq_zero]; intro M hM0
          apply Subtype.ext
          obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp M.2.1
          have heval0 : ∑ i : Fin (d + 1), g i • evalOnTuple n_rot (U i) = 0 := funext fun j => by
            have hM_j : M.1 *ᵥ n_rot j = 0 := by
              by_cases hj0 : j.1 = 0
              · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]; exact hM0
              · rw [show j = ⟨(j.1 - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
                exact congrFun M.2.2 ⟨j.1 - 1, by omega⟩
            have hlin : (∑ i : Fin (d + 1), g i • evalOnTuple n_rot (U i)) j = (∑ i : Fin (d + 1), g i • U i) *ᵥ n_rot j := by
              simp [evalOnTuple, Matrix.sum_mulVec, Matrix.smul_mulVec]
            rw [hlin, hg, hM_j]; rfl
          have hg0 := Fintype.linearIndependent_iff.mp hli_rot g heval0
          rw [← hg]; exact Finset.sum_eq_zero fun i _ => by rw [hg0 i, zero_smul]
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        rw [Module.finrank_fin_fun] at hle; exact hle
      by_cases hk0_lt : finrank K Krest ≤ m - 1
      · obtain ⟨w, hw_not, hw_avoid, hli_new⟩ := exists_replace_vec_avoiding hd U n_rot hli_rot F
          (by omega) (by change finrank K (Submodule.span K (Set.range n_rot) ⊔ F : Submodule K _) + finrank K Krest ≤ m + d; omega)
        let n₁ : Fin d → (Fin (m + d) → K) := fun j => if j.1 = 0 then w else n_rot j
        have hnrest_li : LinearIndependent K nrest :=
          hn_rot_li.comp (fun j : Fin (d - 1) => ⟨j.1 + 1, by omega⟩)
            (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        have hn₁_li : LinearIndependent K n₁ := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          have hsplit : g ⟨0, by omega⟩ • w + ∑ j : Fin (d - 1), g ⟨j.1 + 1, by omega⟩ • nrest j = 0 := by
            have h1 := hsum_split (fun i => g i • n₁ i)
            rw [hg] at h1; simpa [n₁, nrest] using h1.symm
          have hx_mem : ∑ j : Fin (d - 1), g ⟨j.1 + 1, by omega⟩ • nrest j ∈ Submodule.span K (Set.range nrest) :=
            Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
          have hg0 : g ⟨0, by omega⟩ = 0 := hw_avoid _ hx_mem _ (by rw [hsplit]; exact F.zero_mem)
          rw [hg0, zero_smul, zero_add] at hsplit
          have hg_rest := Fintype.linearIndependent_iff.mp hnrest_li _ hsplit
          intro j
          by_cases hj : j.1 = 0
          · rw [show j = ⟨0, by omega⟩ from Fin.ext hj]; exact hg0
          · rw [show j = ⟨(j.1 - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hg_rest ⟨j.1 - 1, by omega⟩
        have hinf_le : Submodule.span K (Set.range n₁) ⊓ F ≤ Submodule.span K (Set.range nrest) ⊓ F := fun y hy => by
          refine ⟨?_, hy.2⟩
          obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hy.1
          have hsplit : g ⟨0, by omega⟩ • w + ∑ j : Fin (d - 1), g ⟨j.1 + 1, by omega⟩ • nrest j = y := by
            have h1 := hsum_split (fun i => g i • n₁ i)
            rw [hg] at h1; simpa [n₁, nrest] using h1.symm
          have hx_mem : ∑ j : Fin (d - 1), g ⟨j.1 + 1, by omega⟩ • nrest j ∈ Submodule.span K (Set.range nrest) :=
            Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
          have hg0 : g ⟨0, by omega⟩ = 0 := hw_avoid _ hx_mem _ (by rw [hsplit]; exact hy.2)
          rw [hg0, zero_smul, zero_add] at hsplit; rwa [← hsplit]
        have hq' : finrank K (Submodule.span K (Set.range n₁) ⊓ F : Submodule K (Fin (m + d) → K)) ≤ q' := by
          have h1 := Submodule.finrank_mono hinf_le
          rw [hn_rot_span] at hrest_lt; omega
        exact ih n₁ hn₁_li hli_new hq'
      · have hk0_eq : finrank K Krest = m := by omega
        obtain ⟨t', nkeep, ht'_le, hnkeep_li, hnkeep_sub, hker_eq⟩ := exists_small_ker_preserving_tuple U nrest
        have ht'_bd : t' ≤ d + 1 - m := by dsimp only [SU, Krest] at hSU_dim hk0_eq; omega
        let mtup : Fin (t' + 1) → (Fin (m + d) → K) := fun j =>
          if hj : j.1 = 0 then v₀ else nkeep ⟨j.1 - 1, by omega⟩
        have hli_mtup : LinearIndependent K (fun i : Fin (d + 1) => evalOnTuple mtup (U i)) := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          let M : Matrix (Fin m) (Fin (m + d)) K := ∑ i : Fin (d + 1), g i • U i
          have hM_SU : M ∈ SU := SU.sum_mem fun i _ => SU.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
          have hM_keep : M ∈ SU ⊓ LinearMap.ker (evalOnTuple nkeep) := ⟨hM_SU, funext fun j => by
            change M *ᵥ nkeep j = 0
            have hj := congrFun hg ⟨j.1 + 1, by omega⟩
            have hne : j.1 + 1 ≠ 0 := by omega
            have hsub : j.1 + 1 - 1 = j.1 := by omega
            simpa [M, mtup, hne, hsub, Fin.eta, evalOnTuple, Matrix.sum_mulVec, Matrix.smul_mulVec] using hj⟩
          rw [hker_eq] at hM_keep
          have hM_v0 : M *ᵥ v₀ = 0 := by
            have h0' := congrFun hg ⟨0, by omega⟩
            simpa [M, mtup, evalOnTuple, Matrix.sum_mulVec, Matrix.smul_mulVec] using h0'
          have heval_rot : ∑ i : Fin (d + 1), g i • evalOnTuple n_rot (U i) = 0 := funext fun j => by
            have hMj : M *ᵥ n_rot j = 0 := by
              by_cases hj : j.1 = 0
              · rw [show j = ⟨0, by omega⟩ from Fin.ext hj, hn_rot0]; exact hM_v0
              · rw [show j = ⟨(j.1 - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
                exact congrFun hM_keep.2 ⟨j.1 - 1, by omega⟩
            have hlin : (∑ i : Fin (d + 1), g i • evalOnTuple n_rot (U i)) j = M *ᵥ n_rot j := by
              simp [M, evalOnTuple, Matrix.sum_mulVec, Matrix.smul_mulVec]
            rw [hlin, hMj]; rfl
          exact Fintype.linearIndependent_iff.mp hli_rot g heval_rot
        have hmtup_rest : (fun j : Fin (t' + 1 - 1) => mtup ⟨j.1 + 1, by omega⟩) =
            (fun j : Fin (t' + 1 - 1) => nkeep ⟨j.1, by omega⟩) := funext fun j => by
          have hne : j.1 + 1 ≠ 0 := by omega
          have hsub : j.1 + 1 - 1 = j.1 := by omega
          simp only [mtup, hne, ↓reduceDIte, hsub]
        have hker_mtup : finrank K (SU ⊓ LinearMap.ker (evalOnTuple (fun j : Fin (t' + 1 - 1) =>
            mtup ⟨j.1 + 1, by omega⟩)) : Submodule K _) = m := by
          have hEq : SU ⊓ LinearMap.ker (evalOnTuple (fun j : Fin (t' + 1 - 1) =>
              mtup ⟨j.1 + 1, by omega⟩)) = Krest := by
            dsimp only [SU, Krest]; rw [← hker_eq]; ext M; simp only [Submodule.mem_inf, LinearMap.mem_ker,
              funext_iff, Pi.zero_apply, hmtup_rest]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j => h2 ⟨j.1, by omega⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun j => h2 ⟨j.1, by omega⟩⟩⟩
          rw [hEq, hk0_eq]
        have hsup_mtup : finrank K (Submodule.span K (Set.range mtup) ⊔ F : Submodule K (Fin (m + d) → K)) ≤ t' + 2 := by
          have hle : Submodule.span K (Set.range mtup) ⊔ F ≤ Submodule.span K (Set.range nkeep) ⊔ F := by
            refine sup_le ?_ le_sup_right
            rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
            by_cases hj : j.1 = 0
            · simp only [mtup, hj, ↓reduceDIte]; exact Submodule.mem_sup_right hv₀_in.2
            · simp only [mtup, hj, ↓reduceDIte]; exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j.1 - 1, by omega⟩, rfl⟩)
          have h1 := Submodule.finrank_mono hle
          have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K (Set.range nkeep)) F
          have h3 : finrank K (Submodule.span K (Set.range nkeep)) = t' := by
            rw [finrank_span_eq_card hnkeep_li, Fintype.card_fin]
          omega
        have hm_le_d1 : m ≤ d + 1 := by
          have h := Submodule.finrank_mono (inf_le_left : Krest ≤ SU)
          dsimp only [SU, Krest] at h hSU_dim hk0_eq; omega
        have hroom_mtup : finrank K (Submodule.span K (Set.range mtup) ⊔ F : Submodule K _) +
            finrank K (Submodule.span K (Set.range U) ⊓ LinearMap.ker (evalOnTuple (fun j : Fin (t' + 1 - 1) =>
              mtup ⟨j.1 + 1, by omega⟩)) : Submodule K _) ≤ m + d := by
          dsimp only [SU] at hker_mtup; omega
        obtain ⟨w, hw_not, hw_avoid, hli_w⟩ := exists_replace_vec_avoiding (by omega : 1 ≤ t' + 1) U mtup hli_mtup F
          (by omega) hroom_mtup
        let wtup : Fin (t' + 1) → (Fin (m + d) → K) := fun j => if j.1 = 0 then w else mtup j
        have hsplit_t : ∀ (f : Fin (t' + 1) → (Fin (m + d) → K)),
            ∑ j : Fin (t' + 1), f j = f ⟨0, by omega⟩ + ∑ j : Fin t', f ⟨j.1 + 1, by omega⟩ := fun f => by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (t' + 1) => j.1 = 0)]
          congr 1
          · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (t' + 1))]
            · intro j hj hne'; exfalso; exact hne' (Fin.ext (Finset.mem_filter.mp hj).2)
            · intro hm'; exfalso; exact hm' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          · symm
            refine Finset.sum_nbij (fun j : Fin t' => (⟨j.1 + 1, by omega⟩ : Fin (t' + 1)))
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
              (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              (fun j hj => ⟨⟨j.1 - 1, by have hne' : j.1 ≠ 0 := (Finset.mem_filter.mp hj).2; omega⟩,
                Finset.mem_univ _, Fin.ext (by
                  have hne' : j.1 ≠ 0 := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
              (fun j _ => rfl)
        have hwtup_li : LinearIndependent K wtup := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          have hsplit : g ⟨0, by omega⟩ • w + ∑ j : Fin t', g ⟨j.1 + 1, by omega⟩ • nkeep j = 0 := by
            rw [← hg, hsplit_t]
            exact congrArg (g ⟨0, by omega⟩ • w + ·) (Finset.sum_congr rfl fun j _ => by
              have hsub : j.1 + 1 - 1 = j.1 := by omega
              simp [wtup, mtup, hsub])
          have hx_mem : ∑ j : Fin t', g ⟨j.1 + 1, by omega⟩ • nkeep j ∈
              Submodule.span K (Set.range (fun j : Fin (t' + 1 - 1) => mtup ⟨j.1 + 1, by omega⟩)) := by
            rw [hmtup_rest]
            exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, by omega⟩, rfl⟩)
          have hg0 : g ⟨0, by omega⟩ = 0 := hw_avoid _ hx_mem _ (by rw [hsplit]; exact F.zero_mem)
          rw [hg0, zero_smul, zero_add] at hsplit
          have hg_k := Fintype.linearIndependent_iff.mp hnkeep_li _ hsplit
          intro j
          by_cases hj : j.1 = 0
          · rw [show j = ⟨0, by omega⟩ from Fin.ext hj]; exact hg0
          · rw [show j = ⟨(j.1 - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hg_k ⟨j.1 - 1, by omega⟩
        -- Pad `wtup` (`t' + 1 ≤ d`) with `d - (t' + 1)` basis vectors from complement `C` of `span(wtup) ⊔ F`!
        let SpWF : Submodule K (Fin (m + d) → K) := Submodule.span K (Set.range wtup) ⊔ F
        obtain ⟨C, hC⟩ := Submodule.exists_isCompl SpWF
        have hC_dim : d - (t' + 1) ≤ finrank K C := by
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq SpWF C
          rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at hsum
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K (Set.range wtup)) F
          have h2 : finrank K (Submodule.span K (Set.range wtup)) = t' + 1 := by
            rw [finrank_span_eq_card hwtup_li, Fintype.card_fin]
          dsimp only [SpWF] at hsum; omega
        let BC := Module.finBasis K C
        let n₁ : Fin d → (Fin (m + d) → K) := fun j =>
          if hj : j.1 < t' + 1 then wtup ⟨j.1, hj⟩ else (BC ⟨j.1 - (t' + 1), by omega⟩).1
        have hsplit_n₁ : ∀ (g : Fin d → K),
            ∑ i : Fin d, g i • n₁ i =
              (∑ i : Fin (t' + 1), g ⟨i.1, by omega⟩ • wtup i) +
              (∑ i : Fin (d - (t' + 1)), g ⟨t' + 1 + i.1, by omega⟩ • (BC ⟨i.1, by omega⟩).1) := fun g => by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => j.1 < t' + 1)]
          congr 1
          · symm
            refine Finset.sum_nbij (fun i : Fin (t' + 1) => (⟨i.1, by omega⟩ : Fin d))
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun i _ => by simp only [n₁, i.isLt, ↓reduceDIte, Fin.eta])
          · symm
            refine Finset.sum_nbij (fun i : Fin (d - (t' + 1)) => (⟨t' + 1 + i.1, by omega⟩ : Fin d))
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
              (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              (fun j hj => ⟨⟨j.1 - (t' + 1), by have hge : ¬ j.1 < t' + 1 := (Finset.mem_filter.mp hj).2; omega⟩,
                Finset.mem_univ _, Fin.ext (by
                  have hge : ¬ j.1 < t' + 1 := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
              (fun i _ => by
                have hnot : ¬ t' + 1 + i.1 < t' + 1 := by omega
                have hsub : t' + 1 + i.1 - (t' + 1) = i.1 := by omega
                simp only [n₁, hnot, ↓reduceDIte, hsub])
        have hn₁_li : LinearIndependent K n₁ := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          have hsplit : (∑ i : Fin (t' + 1), g ⟨i.1, by omega⟩ • wtup i) +
              (∑ i : Fin (d - (t' + 1)), g ⟨t' + 1 + i.1, by omega⟩ • (BC ⟨i.1, by omega⟩).1) = 0 := by
            rw [← hsplit_n₁ g, hg]
          have hW_in : ∑ i : Fin (t' + 1), g ⟨i.1, by omega⟩ • wtup i ∈ SpWF :=
            Submodule.mem_sup_left (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
          have hC_in : ∑ i : Fin (d - (t' + 1)), g ⟨t' + 1 + i.1, by omega⟩ • (BC ⟨i.1, by omega⟩).1 ∈ C :=
            C.sum_mem fun i _ => C.smul_mem _ (BC ⟨i.1, by omega⟩).2
          have hneg : ∑ i : Fin (d - (t' + 1)), g ⟨t' + 1 + i.1, by omega⟩ • (BC ⟨i.1, by omega⟩).1 =
              -(∑ i : Fin (t' + 1), g ⟨i.1, by omega⟩ • wtup i) := eq_neg_of_add_eq_zero_right hsplit
          have hbot : ∑ i : Fin (d - (t' + 1)), g ⟨t' + 1 + i.1, by omega⟩ • (BC ⟨i.1, by omega⟩).1 ∈ SpWF ⊓ C :=
            ⟨by rw [hneg]; exact SpWF.neg_mem hW_in, hC_in⟩
          rw [hC.inf_eq_bot, Submodule.mem_bot] at hbot
          rw [hbot, add_zero] at hsplit
          have hgW := Fintype.linearIndependent_iff.mp hwtup_li _ hsplit
          have hliC : LinearIndependent K (fun i : Fin (d - (t' + 1)) => BC ⟨i.1, by omega⟩) :=
            BC.linearIndependent.comp (fun i : Fin (d - (t' + 1)) => ⟨i.1, by omega⟩)
              (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          have hgC := Fintype.linearIndependent_iff.mp hliC _ (Subtype.ext (by simpa using hbot))
          intro j
          by_cases hj : j.1 < t' + 1
          · exact hgW ⟨j.1, hj⟩
          · rw [show j = ⟨t' + 1 + (j.1 - (t' + 1)), by omega⟩ from Fin.ext (by dsimp; omega)]
            exact hgC ⟨j.1 - (t' + 1), by omega⟩
        have hli_n₁ : LinearIndependent K (fun i : Fin (d + 1) => evalOnTuple n₁ (U i)) :=
          evalOnTuple_li_of_span_le hli_w (by
            rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
            exact Submodule.subset_span ⟨⟨j.1, by omega⟩, by simp only [n₁, j.isLt, ↓reduceDIte, Fin.eta, wtup]⟩)
        have hinf_le : Submodule.span K (Set.range n₁) ⊓ F ≤ Submodule.span K (Set.range nrest) ⊓ F := fun y hy => by
          refine ⟨?_, hy.2⟩
          obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hy.1
          have hsplit : (∑ i : Fin (t' + 1), g ⟨i.1, by omega⟩ • wtup i) +
              (∑ i : Fin (d - (t' + 1)), g ⟨t' + 1 + i.1, by omega⟩ • (BC ⟨i.1, by omega⟩).1) = y := by
            rw [← hsplit_n₁ g, hg]
          have hC0 : ∑ i : Fin (d - (t' + 1)), g ⟨t' + 1 + i.1, by omega⟩ • (BC ⟨i.1, by omega⟩).1 = 0 := by
            have hmemC : ∑ i : Fin (d - (t' + 1)), g ⟨t' + 1 + i.1, by omega⟩ • (BC ⟨i.1, by omega⟩).1 ∈ C :=
              C.sum_mem fun i _ => C.smul_mem _ (BC ⟨i.1, by omega⟩).2
            have hmemSp : ∑ i : Fin (d - (t' + 1)), g ⟨t' + 1 + i.1, by omega⟩ • (BC ⟨i.1, by omega⟩).1 ∈ SpWF := by
              have hW_in : ∑ i : Fin (t' + 1), g ⟨i.1, by omega⟩ • wtup i ∈ SpWF :=
                Submodule.mem_sup_left (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
              have hy_in : y ∈ SpWF := Submodule.mem_sup_right hy.2
              have heq' : ∑ i : Fin (d - (t' + 1)), g ⟨t' + 1 + i.1, by omega⟩ • (BC ⟨i.1, by omega⟩).1 =
                  y - ∑ i : Fin (t' + 1), g ⟨i.1, by omega⟩ • wtup i := by rw [← hsplit]; abel
              rw [heq']; exact SpWF.sub_mem hy_in hW_in
            have hbot : _ ∈ SpWF ⊓ C := ⟨hmemSp, hmemC⟩
            rwa [hC.inf_eq_bot, Submodule.mem_bot] at hbot
          rw [hC0, add_zero] at hsplit
          have hsplit2 : g ⟨0, by omega⟩ • w + ∑ j : Fin t', g ⟨j.1 + 1, by omega⟩ • nkeep j = y := by
            rw [← hsplit, hsplit_t]
            exact congrArg (g ⟨0, by omega⟩ • w + ·) (Finset.sum_congr rfl fun j _ => by
              have hsub : j.1 + 1 - 1 = j.1 := by omega
              simp [wtup, mtup, hsub])
          have hx_mem : ∑ j : Fin t', g ⟨j.1 + 1, by omega⟩ • nkeep j ∈
              Submodule.span K (Set.range (fun j : Fin (t' + 1 - 1) => mtup ⟨j.1 + 1, by omega⟩)) := by
            rw [hmtup_rest]
            exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, by omega⟩, rfl⟩)
          have hg0 : g ⟨0, by omega⟩ = 0 := hw_avoid _ hx_mem _ (by rw [hsplit2]; exact hy.2)
          rw [hg0, zero_smul, zero_add] at hsplit2
          rw [← hsplit2]
          exact hnkeep_sub (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
        have hq' : finrank K (Submodule.span K (Set.range n₁) ⊓ F : Submodule K (Fin (m + d) → K)) ≤ q' := by
          have h1 := Submodule.finrank_mono hinf_le
          rw [hn_rot_span] at hrest_lt; omega
        exact ih n₁ hn₁_li hli_n₁ hq'

/-- For ANY `S ≤ K^{m × b}` of dimension `≤ 2`, there exists a subspace `H₂ ≤ K^b` of dimension `≤ 2`
such that EVERY subspace `N ≤ K^b` with `N ⊓ H₂ = ⊥` contains NO nonzero `M ∈ S` (all rows in `N`). -/
private lemma exists_two_dim_obstruction_for_le_two_dim {K : Type*} [Field K] {m b : ℕ}
    (S : Submodule K (Matrix (Fin m) (Fin b) K)) (hS : finrank K S ≤ 2) :
    ∃ H₂ : Submodule K (Fin b → K), finrank K H₂ ≤ 2 ∧
      ∀ N : Submodule K (Fin b → K), N ⊓ H₂ = ⊥ →
        ∀ M ∈ S, (∀ i : Fin m, M i ∈ N) → M = 0 := by
  classical
  let p := finrank K S
  by_cases hp0 : p = 0
  · refine ⟨⊥, by simp, fun N _ M hM _ => ?_⟩
    have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp hp0
    rwa [hbot, Submodule.mem_bot] at hM
  · let BS := Module.finBasis K S
    let M₀ : Matrix (Fin m) (Fin b) K := (BS ⟨0, by omega⟩).1
    have hM0_ne : M₀ ≠ 0 := fun h0 => BS.ne_zero ⟨0, by omega⟩ (Subtype.ext h0)
    have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, M₀ i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hM0_ne (Matrix.ext fun i j => congrFun (hall i) j)
    by_cases hp1 : p = 1
    · refine ⟨Submodule.span K ({M₀ i₀} : Set (Fin b → K)),
        (finrank_span_singleton_le1 (K := K) (M₀ i₀)).trans (by omega), fun N hN M hM hrows => ?_⟩
      let c0 := BS.repr ⟨M, hM⟩ ⟨0, by omega⟩
      have hM_eq : M = c0 • M₀ := by
        have h1 := congrArg Subtype.val (BS.sum_repr ⟨M, hM⟩)
        rw [Submodule.coe_sum, Finset.sum_eq_single ⟨0, by omega⟩] at h1
        · exact h1.symm
        · intro j _ hj; exfalso; exact hj (Fin.ext (by omega))
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      have hrow_in : c0 • M₀ i₀ ∈ N ⊓ Submodule.span K ({M₀ i₀} : Set _) := by
        have h0' : M i₀ = c0 • M₀ i₀ := by rw [hM_eq]; rfl
        exact ⟨by rw [← h0']; exact hrows i₀, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
      rw [hN, Submodule.mem_bot] at hrow_in
      have hc0 := (smul_eq_zero.mp hrow_in).resolve_right hi₀
      rw [hM_eq, hc0, zero_smul]
    · have hp2 : p = 2 := by omega
      let M₁ : Matrix (Fin m) (Fin b) K := (BS ⟨1, by omega⟩).1
      have hM01_li : LinearIndependent K ![M₀, M₁] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hS0 : ∑ i : Fin 2, g i • BS ⟨i.1, by omega⟩ = 0 := Subtype.ext (by
          rw [Submodule.coe_sum, Fin.sum_univ_two]
          simpa [Fin.sum_univ_two, M₀, M₁] using hg)
        have hli2 : LinearIndependent K (fun i : Fin 2 => BS ⟨i.1, by omega⟩) :=
          BS.linearIndependent.comp (fun i : Fin 2 => ⟨i.1, by omega⟩)
            (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        exact Fintype.linearIndependent_iff.mp hli2 g hS0
      by_cases hrow0 : M₁ i₀ ∈ Submodule.span K ({M₀ i₀} : Set (Fin b → K))
      · rcases Submodule.mem_span_singleton.mp hrow0 with ⟨lam, hlam⟩
        let M₁' : Matrix (Fin m) (Fin b) K := M₁ - lam • M₀
        have hM1'_ne : M₁' ≠ 0 := fun h0 =>
          one_ne_zero (Fintype.linearIndependent_iff.mp hM01_li ![-lam, 1] (by
            simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
            rw [← sub_eq_neg_add]; exact h0) 1)
        have ⟨i₁, hi₁⟩ : ∃ i₁ : Fin m, M₁' i₁ ≠ 0 := by
          by_contra hall; push Not at hall; exact hM1'_ne (Matrix.ext fun i j => congrFun (hall i) j)
        let H₂ : Submodule K (Fin b → K) := Submodule.span K ({M₀ i₀, M₁' i₁} : Set (Fin b → K))
        have hH₂_dim : finrank K H₂ ≤ 2 := by
          have heq : H₂ = Submodule.span K ({M₀ i₀} : Set _) ⊔ Submodule.span K ({M₁' i₁} : Set _) := by
            rw [← Submodule.span_union]; congr 1
          rw [heq]
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K ({M₀ i₀} : Set _))
            (Submodule.span K ({M₁' i₁} : Set _))
          have h1 := finrank_span_singleton_le1 (K := K) (M₀ i₀)
          have h2 := finrank_span_singleton_le1 (K := K) (M₁' i₁)
          omega
        refine ⟨H₂, hH₂_dim, fun N hN M hM hrows => ?_⟩
        let c₀ := BS.repr ⟨M, hM⟩ ⟨0, by omega⟩
        let c₁ := BS.repr ⟨M, hM⟩ ⟨1, by omega⟩
        have hM_lin : M = c₀ • M₀ + c₁ • M₁ := by
          have h1 := congrArg Subtype.val (BS.sum_repr ⟨M, hM⟩)
          rw [Submodule.coe_sum] at h1
          have h2 : ∑ i : Fin p, (BS.repr ⟨M, hM⟩ i • BS i).1 = c₀ • M₀ + c₁ • M₁ := by
            rw [← Equiv.sum_comp (finCongr hp2.symm), Fin.sum_univ_two]; rfl
          rw [h2] at h1; exact h1.symm
        have hM_eq : M = (c₀ + c₁ * lam) • M₀ + c₁ • M₁' := by
          rw [hM_lin]; simp only [M₁', smul_sub, add_smul, mul_smul]; abel
        have hM1'_i0 : M₁' i₀ = 0 := funext fun j => by
          have := congrFun hlam j; simp only [M₁', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            Pi.smul_apply, Pi.zero_apply] at this ⊢; rw [← this, sub_self]
        have hr0 : (c₀ + c₁ * lam) • M₀ i₀ ∈ N ⊓ H₂ := by
          refine ⟨?_, Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))⟩
          have h0' : M i₀ = (c₀ + c₁ * lam) • M₀ i₀ := funext fun j => by
            have h1 := congrFun (congrFun hM_eq i₀) j
            have h2 := congrFun hM1'_i0 j
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
            simpa [h2] using h1
          rw [← h0']; exact hrows i₀
        rw [hN, Submodule.mem_bot] at hr0
        have hc_top : c₀ + c₁ * lam = 0 := (smul_eq_zero.mp hr0).resolve_right hi₀
        rw [hc_top, zero_smul, zero_add] at hM_eq
        have hr1 : c₁ • M₁' i₁ ∈ N ⊓ H₂ := by
          refine ⟨?_, Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))⟩
          have h1' : M i₁ = c₁ • M₁' i₁ := by rw [hM_eq]; rfl
          rw [← h1']; exact hrows i₁
        rw [hN, Submodule.mem_bot] at hr1
        have hc1 : c₁ = 0 := (smul_eq_zero.mp hr1).resolve_right hi₁
        rw [hM_eq, hc1, zero_smul]
      · have hrow0_li : LinearIndependent K ![M₀ i₀, M₁ i₀] :=
          li_two_of_not_smul hi₀ fun k hk => hrow0 (Submodule.mem_span_singleton.mpr ⟨k, hk.symm⟩)
        let H₂ : Submodule K (Fin b → K) := Submodule.span K (Set.range ![M₀ i₀, M₁ i₀])
        have hH₂_dim : finrank K H₂ ≤ 2 := by rw [finrank_span_eq_card hrow0_li, Fintype.card_fin]
        refine ⟨H₂, hH₂_dim, fun N hN M hM hrows => ?_⟩
        let c₀ := BS.repr ⟨M, hM⟩ ⟨0, by omega⟩
        let c₁ := BS.repr ⟨M, hM⟩ ⟨1, by omega⟩
        have hM_eq : M = c₀ • M₀ + c₁ • M₁ := by
          have h1 := congrArg Subtype.val (BS.sum_repr ⟨M, hM⟩)
          rw [Submodule.coe_sum] at h1
          have h2 : ∑ i : Fin p, (BS.repr ⟨M, hM⟩ i • BS i).1 = c₀ • M₀ + c₁ • M₁ := by
            rw [← Equiv.sum_comp (finCongr hp2.symm), Fin.sum_univ_two]; rfl
          rw [h2] at h1; exact h1.symm
        have hr0 : c₀ • M₀ i₀ + c₁ • M₁ i₀ ∈ N ⊓ H₂ := by
          refine ⟨?_, H₂.add_mem (H₂.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
              (H₂.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))⟩
          have h0' : M i₀ = c₀ • M₀ i₀ + c₁ • M₁ i₀ := funext fun j => by
            have := congrFun (congrFun hM_eq i₀) j
            simpa [Matrix.add_apply, Matrix.smul_apply] using this
          rw [← h0']; exact hrows i₀
        rw [hN, Submodule.mem_bot] at hr0
        have hc := Fintype.linearIndependent_iff.mp hrow0_li ![c₀, c₁] (by simpa [Fin.sum_univ_two] using hr0)
        have hc0 : c₀ = 0 := hc 0
        have hc1 : c₁ = 0 := hc 1
        rw [hM_eq, hc0, hc1, zero_smul, zero_smul, add_zero]

/-- Greedy subspace separation: if `d + 1 ≤ finrank S` and `∃ v, 2 ≤ finrank(S *ᵥ v)`, then
there exists an LI `d`-tuple `n` with `d + 1 ≤ finrank(evalOnTuple n (S))`! -/
private lemma greedy_subspace_separation {K : Type*} [Field K] {m b d : ℕ}
    (hd : 1 ≤ d) (hdb : d ≤ b)
    (S : Submodule K (Matrix (Fin m) (Fin b) K))
    (hS : d + 1 ≤ finrank K S)
    (h2 : ∃ v : Fin b → K, 2 ≤ finrank K (S.map (evalMatRight v))) :
    ∃ n : Fin d → (Fin b → K), LinearIndependent K n ∧
      d + 1 ≤ finrank K (S.map (evalOnTuple n)) := by
  classical
  -- Induct on `t` from `1` to `d`: build LI `n : Fin t → K^b` with `t + 1 ≤ finrank(S.map (evalOnTuple n))`!
  suffices hrec : ∀ t : ℕ, 1 ≤ t → t ≤ d →
      ∃ n : Fin t → (Fin b → K), LinearIndependent K n ∧
        t + 1 ≤ finrank K (S.map (evalOnTuple n)) from hrec d hd (le_refl d)
  intro t
  induction t with
  | zero => intro h; omega
  | succ t' ih =>
    intro _ ht_le
    by_cases ht0 : t' = 0
    · subst ht0
      obtain ⟨v, hv2⟩ := h2
      have hv_ne : v ≠ 0 := fun h0 => by
        have hbot : S.map (evalMatRight v) = ⊥ := by
          rw [Submodule.eq_bot_iff]; rintro _ ⟨M, _, rfl⟩; simp [evalMatRight, h0]
        rw [hbot, finrank_bot] at hv2; omega
      refine ⟨![v], li_singleton hv_ne, ?_⟩
      have hdim_eq : finrank K (S.map (evalOnTuple ![v])) = finrank K (S.map (evalMatRight v)) := by
        let e : (Fin 1 → (Fin m → K)) ≃ₗ[K] (Fin m → K) :=
          { toFun := fun f => f 0, invFun := fun w _ => w,
            left_inv := fun f => funext fun i => by fin_cases i; rfl, right_inv := fun _ => rfl,
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        have hmap : (S.map (evalOnTuple ![v])).map e.toLinearMap = S.map (evalMatRight v) := by
          ext w; simp [e, evalOnTuple, evalMatRight]
        rw [← hmap]; exact LinearEquiv.finrank_eq (e.submoduleMap (S.map (evalOnTuple ![v])))
      rw [hdim_eq]; exact hv2
    · obtain ⟨n, hn_li, hn_dim⟩ := ih (by omega) (by omega)
      by_cases halready : t' + 2 ≤ finrank K (S.map (evalOnTuple n))
      · have ⟨w, hw_not⟩ : ∃ w : Fin b → K, w ∉ Submodule.span K (Set.range n) := by
          by_contra hall; push Not at hall
          have h1 : finrank K (Submodule.span K (Set.range n)) = t' := by
            rw [finrank_span_eq_card hn_li, Fintype.card_fin]
          rw [Submodule.eq_top_iff'.mpr hall, finrank_top, Module.finrank_fin_fun] at h1; omega
        refine ⟨Fin.snoc n w, li_snoc_of_not_mem_span hn_li hw_not, ?_⟩
        let proj : (Fin (t' + 1) → (Fin m → K)) →ₗ[K] (Fin t' → (Fin m → K)) :=
          { toFun := fun f i => f i.castSucc, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        have hmap : (S.map (evalOnTuple (Fin.snoc n w))).map proj = S.map (evalOnTuple n) := by
          ext g; simp only [Submodule.mem_map, proj, evalOnTuple, LinearMap.coe_mk, AddHom.coe_mk]
          constructor
          · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩; exact ⟨M, hM, funext fun i => by simp [Fin.snoc_castSucc]⟩
          · rintro ⟨M, hM, rfl⟩; exact ⟨_, ⟨M, hM, rfl⟩, funext fun i => by simp [Fin.snoc_castSucc]⟩
        have hle := Submodule.finrank_map_le proj (S.map (evalOnTuple (Fin.snoc n w)))
        rw [hmap] at hle; omega
      · -- Kernel of `evalOnTuple n` on `S` is nonzero since `finrank(map) < t' + 2 ≤ d + 1 ≤ finrank S`!
        let f := (evalOnTuple n).comp (Submodule.subtype S)
        have hker_pos : 0 < finrank K (LinearMap.ker f) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker f
          have hrf : LinearMap.range f = S.map (evalOnTuple n) := by ext y; simp [f]
          rw [hrf] at hrn; omega
        have ⟨M, hM_ker, hM_ne⟩ : ∃ M ∈ LinearMap.ker f, M ≠ 0 := by
          by_contra hall; push Not at hall
          have hbot : LinearMap.ker f = ⊥ := (Submodule.eq_bot_iff _).mpr hall
          rw [hbot, finrank_bot] at hker_pos; omega
        have hM1_ne : M.1 ≠ 0 := fun h0 => hM_ne (Subtype.ext h0)
        obtain ⟨w, hw_ne⟩ := exists_mulVec_ne_zero hM1_ne
        have hw_not : w ∉ Submodule.span K (Set.range n) := fun hm' => by
          obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm'
          apply hw_ne; rw [← hα, Matrix.mulVec_sum]
          exact Finset.sum_eq_zero fun i _ => by
            rw [Matrix.mulVec_smul]; have hi : M.1 *ᵥ n i = 0 := congrFun hM_ker i; rw [hi, smul_zero]
        refine ⟨Fin.snoc n w, li_snoc_of_not_mem_span hn_li hw_not, ?_⟩
        let f' := (evalOnTuple (Fin.snoc n w)).comp (Submodule.subtype S)
        have hker_lt : LinearMap.ker f' < LinearMap.ker f := by
          refine lt_of_le_of_ne (fun M' hM' => funext fun i => ?_) (fun hEq => hw_ne ?_)
          · change M'.1 *ᵥ n i = 0
            have hi : (f' M') i.castSucc = 0 := congrFun hM' i.castSucc
            simpa [f', evalOnTuple, Fin.snoc_castSucc] using hi
          · have hM' : M ∈ LinearMap.ker f' := hEq.symm ▸ hM_ker
            have hl : (f' M) (Fin.last t') = 0 := congrFun hM' (Fin.last t')
            simpa [f', evalOnTuple, Fin.snoc_last] using hl
        have hlt := Submodule.finrank_lt_finrank_of_lt hker_lt
        have hrn1 := LinearMap.finrank_range_add_finrank_ker f
        have hrn2 := LinearMap.finrank_range_add_finrank_ker f'
        have hrf1 : LinearMap.range f = S.map (evalOnTuple n) := by ext y; simp [f]
        have hrf2 : LinearMap.range f' = S.map (evalOnTuple (Fin.snoc n w)) := by ext y; simp [f']
        rw [hrf1] at hrn1; rw [hrf2] at hrn2; omega

/-- Pointwise rank-1 rigidity for any subspace `S ≤ K^{m × b}` of dimension `≥ 2` (`rank_one_rigidity_pair` lifted). -/
private lemma rank_one_rigidity_subspace {K : Type*} [Field K] {m b : ℕ}
    (S : Submodule K (Matrix (Fin m) (Fin b) K)) (hdim : 2 ≤ finrank K S)
    (hle1 : ∀ v : Fin b → K, finrank K (S.map (evalMatRight v)) ≤ 1) :
    ∃ a : Fin m → K, a ≠ 0 ∧ ∀ M ∈ S, ∃ w : Fin b → K, M = Matrix.of fun i j => a i * w j := by
  classical
  let BS := Module.finBasis K S
  let A₀ := (BS ⟨0, by omega⟩).1
  let A₁ := (BS ⟨1, by omega⟩).1
  have h01_li : LinearIndependent K ![A₀, A₁] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hS0 : ∑ i : Fin 2, g i • BS ⟨i.1, by omega⟩ = 0 := Subtype.ext (by
      rw [Submodule.coe_sum, Fin.sum_univ_two]
      simpa [Fin.sum_univ_two, A₀, A₁] using hg)
    have hli2 : LinearIndependent K (fun i : Fin 2 => BS ⟨i.1, by omega⟩) :=
      BS.linearIndependent.comp (fun i : Fin 2 => ⟨i.1, by omega⟩)
        (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    exact Fintype.linearIndependent_iff.mp hli2 g hS0
  have hdep_pair : ∀ (M₁ M₂ : Matrix (Fin m) (Fin b) K), M₁ ∈ S → M₂ ∈ S →
      ∀ u : Fin b → K, ¬ LinearIndependent K ![M₁ *ᵥ u, M₂ *ᵥ u] := fun M₁ M₂ h₁ h₂ u hli => by
    have hle : Submodule.span K (Set.range ![M₁ *ᵥ u, M₂ *ᵥ u]) ≤ S.map (evalMatRight u) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.mem_map.mpr ⟨M₁, h₁, rfl⟩
      · exact Submodule.mem_map.mpr ⟨M₂, h₂, rfl⟩
    have h1 := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli, Fintype.card_fin] at h1
    have h2 := hle1 u; omega
  obtain ⟨a, w₀, w₁, ha_ne, hw_li, hA0_eq, hA1_eq⟩ :=
    rank_one_rigidity_pair A₀ A₁ h01_li (hdep_pair A₀ A₁ (BS ⟨0, by omega⟩).2 (BS ⟨1, by omega⟩).2)
  refine ⟨a, ha_ne, fun M hM => ?_⟩
  by_cases hM_sp : M ∈ Submodule.span K ({A₀} : Set _)
  · rcases Submodule.mem_span_singleton.mp hM_sp with ⟨c, rfl⟩
    exact ⟨c • w₀, Matrix.ext fun i j => by simp [hA0_eq]; ring⟩
  · have hA0_ne : A₀ ≠ 0 := fun h0 => BS.ne_zero ⟨0, by omega⟩ (Subtype.ext h0)
    have hli_M : LinearIndependent K ![A₀, M] :=
      li_two_of_not_smul hA0_ne fun c hc => hM_sp (Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)
    obtain ⟨a', w₀', wM', ha'_ne, _, hA0_eq', hM_eq'⟩ :=
      rank_one_rigidity_pair A₀ M hli_M (hdep_pair A₀ M (BS ⟨0, by omega⟩).2 hM)
    have ⟨j0, hj0⟩ : ∃ j0 : Fin b, w₀ j0 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hA0_ne (by rw [hA0_eq]; ext i j; simp [hall j])
    have ha'_eq : ∃ c : K, a' = c • a := by
      have hcol : ∀ i : Fin m, a i * w₀ j0 = a' i * w₀' j0 := fun i => by
        have h1 := congrFun (congrFun hA0_eq i) j0
        have h2 := congrFun (congrFun hA0_eq' i) j0
        simpa using h1.symm.trans h2
      have hw0'_ne : w₀' j0 ≠ 0 := fun h0 => by
        have ⟨i0, hi0⟩ : ∃ i0, a i0 ≠ 0 := by by_contra ha; push Not at ha; exact ha_ne (funext ha)
        have := hcol i0; rw [h0, mul_zero] at this; exact mul_ne_zero hi0 hj0 this
      refine ⟨w₀ j0 * (w₀' j0)⁻¹, funext fun i => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      have := hcol i
      calc a' i = (a' i * w₀' j0) * (w₀' j0)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hw0'_ne, mul_one]
        _ = (a i * w₀ j0) * (w₀' j0)⁻¹ := by rw [← this]
        _ = w₀ j0 * (w₀' j0)⁻¹ * a i := by ring
    obtain ⟨c, rfl⟩ := ha'_eq
    exact ⟨c • wM', Matrix.ext fun i j => by rw [hM_eq']; simp; ring⟩

/-- Schur-complement extension (`1 ≤ m < b`, EVERY field `K`!):
for ANY nonzero `x₀, y₀ ∈ K^b` with `x₀ · y₀ = T 0 0`, there exist `X, Y ∈ K^{m × b}` with
row 0 equal to `(x₀, y₀)` and `X * Yᵀ = T`! -/
private lemma schur_extend_mb {K : Type*} [Field K] {m b : ℕ} (hm : 1 ≤ m) (hmb : m < b)
    (T : Matrix (Fin m) (Fin m) K) (x₀ y₀ : Fin b → K)
    (hx0 : x₀ ≠ 0) (hy0 : y₀ ≠ 0) (hdot : dotProduct x₀ y₀ = T ⟨0, by omega⟩ ⟨0, by omega⟩) :
    ∃ X Y : Matrix (Fin m) (Fin b) K,
      X ⟨0, by omega⟩ = x₀ ∧ Y ⟨0, by omega⟩ = y₀ ∧ X * Yᵀ = T := by
  classical
  let i0 : Fin m := ⟨0, by omega⟩
  change dotProduct x₀ y₀ = T i0 i0 at hdot
  by_cases hc : T i0 i0 ≠ 0
  · -- Non-isotropic case (`x₀ · y₀ = c ≠ 0`): dual orthogonal block of size `m - 1` inside `y₀^⊥ × x₀^⊥`!
    -- Wait: here `y₀^⊥` has dim `b - 1 ≥ m > m - 1`, and `x₀ ∉ y₀^⊥` (`x₀ · y₀ = c ≠ 0`)!
    let Wx : Submodule K (Fin b → K) := LinearMap.ker (dotLin ![y₀])
    have hWx_dim : m - 1 ≤ finrank K Wx := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin ![y₀])
      have hle : finrank K (LinearMap.range (dotLin ![y₀])) ≤ 1 := by
        have h1 := Submodule.finrank_le (LinearMap.range (dotLin ![y₀])); simpa using h1
      rw [Module.finrank_fin_fun] at hrn; dsimp only [Wx]; omega
    let BWx := Module.finBasis K Wx
    let e : Fin (m - 1) → (Fin b → K) := fun r => (BWx ⟨r.1, by omega⟩).1
    have he_li : LinearIndependent K e := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h1 : ∑ r : Fin (m - 1), g r • BWx ⟨r.1, by omega⟩ = 0 := Subtype.ext (by simpa [e] using hg)
      have hliW : LinearIndependent K (fun r : Fin (m - 1) => BWx ⟨r.1, by omega⟩) :=
        BWx.linearIndependent.comp (fun r : Fin (m - 1) => ⟨r.1, by omega⟩)
          (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      exact Fintype.linearIndependent_iff.mp hliW g h1
    have he_y0 : ∀ r : Fin (m - 1), dotProduct (e r) y₀ = 0 := fun r => by
      rw [dotProduct_comm]; exact congrFun (BWx ⟨r.1, by omega⟩).2 0
    have hx0_not_e : x₀ ∉ Submodule.span K (Set.range e) := fun hm' => by
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm'
      apply hc; rw [← hdot, ← hg, sum_dotProduct]
      exact Finset.sum_eq_zero fun r _ => by rw [smul_dotProduct, he_y0 r, smul_zero]
    have hli_snoc : LinearIndependent K (Fin.snoc e x₀) := li_snoc_of_not_mem_span he_li hx0_not_e
    have hf_ex : ∀ s : Fin (m - 1), ∃ f : Fin b → K,
        dotProduct f x₀ = 0 ∧ ∀ r : Fin (m - 1), dotProduct (e r) f = if r = s then 1 else 0 := fun s => by
      obtain ⟨f, hf⟩ := dot_surj_of_li (Fin.snoc e x₀) hli_snoc (Fin.snoc (fun r => if r = s then 1 else 0) 0)
      refine ⟨f, ?_, fun r => ?_⟩
      · rw [dotProduct_comm]; simpa [Fin.snoc_last] using hf (Fin.last (m - 1))
      · simpa [Fin.snoc_castSucc] using hf r.castSucc
    choose f hf_x0 hf_e using hf_ex
    let X : Matrix (Fin m) (Fin b) K := Matrix.of fun i l =>
      if hi : i.1 = 0 then x₀ l
      else (T i i0 * (T i0 i0)⁻¹) * x₀ l + ∑ r : Fin (m - 1),
        (T i ⟨r.1 + 1, by omega⟩ - T i i0 * (T i0 i0)⁻¹ * T i0 ⟨r.1 + 1, by omega⟩) * e r l
    let Y : Matrix (Fin m) (Fin b) K := Matrix.of fun j l =>
      if hj : j.1 = 0 then y₀ l
      else (T i0 j * (T i0 i0)⁻¹) * y₀ l + f ⟨j.1 - 1, by omega⟩ l
    refine ⟨X, Y, funext fun l => by simp [X, i0], funext fun l => by simp [Y, i0], Matrix.ext fun i j => ?_⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    change dotProduct (X i) (Y j) = T i j
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · have hi' : i = i0 := Fin.ext hi; have hj' : j = i0 := Fin.ext hj
      subst hi'; subst hj'
      have hX0 : X i0 = x₀ := funext fun l => by simp [X, i0]
      have hY0 : Y i0 = y₀ := funext fun l => by simp [Y, i0]
      rw [hX0, hY0, hdot]
    · have hi' : i = i0 := Fin.ext hi; subst hi'
      have hX0 : X i0 = x₀ := funext fun l => by simp [X, i0]
      have hYj : Y j = (T i0 j * (T i0 i0)⁻¹) • y₀ + f ⟨j.1 - 1, by omega⟩ := funext fun l => by simp [Y, hj]
      rw [hX0, hYj, dotProduct_add, dotProduct_smul, smul_eq_mul, hdot, dotProduct_comm x₀, hf_x0, add_zero]
      field_simp [hc]
    · have hj' : j = i0 := Fin.ext hj; subst hj'
      have hY0 : Y i0 = y₀ := funext fun l => by simp [Y, i0]
      have hXi : X i = (T i i0 * (T i0 i0)⁻¹) • x₀ + ∑ r : Fin (m - 1),
          (T i ⟨r.1 + 1, by omega⟩ - T i i0 * (T i0 i0)⁻¹ * T i0 ⟨r.1 + 1, by omega⟩) • e r := funext fun l => by
        simp [X, hi, Finset.sum_apply]
      rw [hXi, hY0, add_dotProduct, smul_dotProduct, smul_eq_mul, hdot, sum_dotProduct]
      have hsum0 : ∑ r : Fin (m - 1),
          ((T i ⟨r.1 + 1, by omega⟩ - T i i0 * (T i0 i0)⁻¹ * T i0 ⟨r.1 + 1, by omega⟩) • e r) ⬝ᵥ y₀ = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [smul_dotProduct, he_y0 r, smul_zero]
      rw [hsum0, add_zero]; field_simp [hc]
    · have hXi : X i = (T i i0 * (T i0 i0)⁻¹) • x₀ + ∑ r : Fin (m - 1),
          (T i ⟨r.1 + 1, by omega⟩ - T i i0 * (T i0 i0)⁻¹ * T i0 ⟨r.1 + 1, by omega⟩) • e r := funext fun l => by
        simp [X, hi, Finset.sum_apply]
      have hYj : Y j = (T i0 j * (T i0 i0)⁻¹) • y₀ + f ⟨j.1 - 1, by omega⟩ := funext fun l => by simp [Y, hj]
      rw [hXi, hYj, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, sum_dotProduct, sum_dotProduct]
      have hterm1 : (T i i0 * (T i0 i0)⁻¹) • (T i0 j * (T i0 i0)⁻¹) • dotProduct x₀ y₀ =
          T i i0 * (T i0 i0)⁻¹ * T i0 j := by
        simp only [smul_eq_mul, hdot]; field_simp [hc]
      have hterm2 : (T i i0 * (T i0 i0)⁻¹) • dotProduct x₀ (f ⟨j.1 - 1, by omega⟩) = 0 := by
        rw [dotProduct_comm, hf_x0, smul_zero]
      have hterm3 : ∑ r : Fin (m - 1),
          ((T i ⟨r.1 + 1, by omega⟩ - T i i0 * (T i0 i0)⁻¹ * T i0 ⟨r.1 + 1, by omega⟩) • e r) ⬝ᵥ
            ((T i0 j * (T i0 i0)⁻¹) • y₀) = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [smul_dotProduct, dotProduct_smul, he_y0 r, smul_zero, smul_zero]
      have hterm4 : ∑ r : Fin (m - 1),
          ((T i ⟨r.1 + 1, by omega⟩ - T i i0 * (T i0 i0)⁻¹ * T i0 ⟨r.1 + 1, by omega⟩) • e r) ⬝ᵥ
            f ⟨j.1 - 1, by omega⟩ =
          T i j - T i i0 * (T i0 i0)⁻¹ * T i0 j := by
        rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
        · rw [smul_dotProduct, hf_e]; simp only [↓reduceIte, smul_eq_mul, mul_one]
          have hjeq : (⟨(j.1 - 1) + 1, by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
          rw [hjeq]
        · intro r _ hr; rw [smul_dotProduct, hf_e]; simp [hr]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      rw [hterm1, hterm2, hterm3, hterm4]; ring
  · -- Isotropic case (`x₀ · y₀ = T 0 0 = 0`, `x₀ ≠ 0`, `y₀ ≠ 0`):
    push Not at hc
    have hxy0 : dotProduct x₀ y₀ = 0 := hdot.trans hc
    -- Build `u_x, u_y ∈ K^b` with `u_x · x₀ = 1, u_x · y₀ = 0` (Wait: if `y₀ = λ x₀`, `u_x · y₀ = λ ≠ 0` — handle both!)
    have ⟨ux, uy, hux_x, hux_y, huy_x, huy_y, hWX_nondeg⟩ : ∃ ux uy : Fin b → K,
        dotProduct x₀ ux = 1 ∧ dotProduct y₀ uy = 1 ∧
        (∀ e : Fin b → K, dotProduct e y₀ = 0 → dotProduct e ux = 0 →
          dotProduct x₀ e = 0 → False → True) ∧
        (∃ (EX EY : Matrix (Fin (m - 1)) (Fin b) K),
          EX * EYᵀ = 1 ∧
          (∀ r, dotProduct (EX r) y₀ = 0 ∧ dotProduct (EX r) ux = 0) ∧
          (∀ r, dotProduct (EY r) x₀ = 0 ∧ dotProduct (EY r) uy = 0)) ∧
        (dotProduct x₀ uy = 0 ∧ dotProduct y₀ ux = 0 ∨ ∃ lam : K, lam ≠ 0 ∧ y₀ = lam • x₀ ∧ uy = lam⁻¹ • ux) := by
      by_cases hdep : y₀ ∈ Submodule.span K ({x₀} : Set (Fin b → K))
      · rcases Submodule.mem_span_singleton.mp hdep with ⟨lam, hlam⟩
        have hlam_ne : lam ≠ 0 := fun h0 => hy0 (by rw [← hlam, h0, zero_smul])
        obtain ⟨u0, hu0⟩ := dot_surj_of_li ![x₀] (li_singleton hx0) ![1]
        have hu0_x : dotProduct x₀ u0 = 1 := hu0 0
        have hu0_y : dotProduct y₀ (lam⁻¹ • u0) = 1 := by
          rw [← hlam, smul_dotProduct, dotProduct_smul, hu0_x, smul_eq_mul, smul_eq_mul, mul_one,
            mul_inv_cancel₀ hlam_ne]
        let W : Submodule K (Fin b → K) := LinearMap.ker (dotLin ![x₀, u0])
        have hW_dim : m - 1 ≤ finrank K W := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin ![x₀, u0])
          have hle : finrank K (LinearMap.range (dotLin ![x₀, u0])) ≤ 2 := by
            have h1 := Submodule.finrank_le (LinearMap.range (dotLin ![x₀, u0])); simpa using h1
          rw [Module.finrank_fin_fun] at hrn; dsimp only [W]; omega
        let BW := Module.finBasis K W
        let e : Fin (m - 1) → (Fin b → K) := fun r => (BW ⟨r.1, by omega⟩).1
        have he_li : LinearIndependent K e := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          have h1 : ∑ r : Fin (m - 1), g r • BW ⟨r.1, by omega⟩ = 0 := Subtype.ext (by simpa [e] using hg)
          have hliW : LinearIndependent K (fun r : Fin (m - 1) => BW ⟨r.1, by omega⟩) :=
            BW.linearIndependent.comp (fun r : Fin (m - 1) => ⟨r.1, by omega⟩)
              (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          exact Fintype.linearIndependent_iff.mp hliW g h1
        have he_x : ∀ r, dotProduct (e r) x₀ = 0 := fun r => by rw [dotProduct_comm]; exact congrFun (BW ⟨r.1, by omega⟩).2 0
        have he_u : ∀ r, dotProduct (e r) u0 = 0 := fun r => by rw [dotProduct_comm]; exact congrFun (BW ⟨r.1, by omega⟩).2 1
        have hx0_x0 : dotProduct x₀ x₀ = 0 := by
          have := hxy0; rw [← hlam, dotProduct_smul, smul_eq_mul] at this
          exact (mul_eq_zero.mp this).resolve_left hlam_ne
        have hli_all : LinearIndependent K (Fin.snoc (Fin.snoc e x₀) u0) := by
          have h1 : x₀ ∉ Submodule.span K (Set.range e) := fun hm' => by
            obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm'
            apply (one_ne_zero : (1 : K) ≠ 0); rw [← hu0_x, ← hg, sum_dotProduct]
            exact Finset.sum_eq_zero fun r _ => by rw [smul_dotProduct, he_u r, smul_zero]
          have hli1 := li_snoc_of_not_mem_span he_li h1
          have h2 : u0 ∉ Submodule.span K (Set.range (Fin.snoc e x₀)) := fun hm' => by
            obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm'
            apply (one_ne_zero : (1 : K) ≠ 0); rw [← hu0_x, dotProduct_comm, ← hg, sum_dotProduct, Fin.sum_univ_castSucc]
            let v : Fin (m - 1 + 1) → (Fin b → K) := Fin.snoc e x₀
            have hA : ∑ r : Fin (m - 1), (g r.castSucc • v r.castSucc) ⬝ᵥ x₀ = 0 :=
              Finset.sum_eq_zero fun r _ => by simp only [v, Fin.snoc_castSucc, smul_dotProduct, he_x r, smul_zero]
            have hB : (g (Fin.last (m - 1)) • v (Fin.last (m - 1))) ⬝ᵥ x₀ = 0 := by
              simp only [v, Fin.snoc_last, smul_dotProduct, hx0_x0, smul_zero]
            change (∑ r : Fin (m - 1), (g r.castSucc • v r.castSucc) ⬝ᵥ x₀) +
              (g (Fin.last (m - 1)) • v (Fin.last (m - 1))) ⬝ᵥ x₀ = 0
            rw [hA, hB, add_zero]
          exact li_snoc_of_not_mem_span hli1 h2
        have hf_ex : ∀ s : Fin (m - 1), ∃ f : Fin b → K,
            dotProduct f x₀ = 0 ∧ dotProduct f u0 = 0 ∧
            ∀ r : Fin (m - 1), dotProduct (e r) f = if r = s then 1 else 0 := fun s => by
          obtain ⟨f, hf⟩ := dot_surj_of_li _ hli_all (Fin.snoc (Fin.snoc (fun r => if r = s then 1 else 0) 0) 0)
          refine ⟨f, ?_, ?_, fun r => ?_⟩
          · rw [dotProduct_comm]; simpa [Fin.snoc_castSucc, Fin.snoc_last] using hf (Fin.last (m - 1)).castSucc
          · rw [dotProduct_comm]; simpa [Fin.snoc_last] using hf (Fin.last (m - 1 + 1))
          · simpa [Fin.snoc_castSucc] using hf r.castSucc.castSucc
        choose f hf_x hf_u hf_e using hf_ex
        refine ⟨u0, lam⁻¹ • u0, hu0_x, hu0_y, fun _ _ _ _ h => h.elim,
          ⟨Matrix.of fun r l => e r l, Matrix.of fun s l => f s l, ?_, ?_, ?_⟩,
          Or.inr ⟨lam, hlam_ne, hlam.symm, rfl⟩⟩
        · ext r s; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
          exact hf_e s r
        · intro r; exact ⟨by change dotProduct (e r) y₀ = 0; rw [← hlam, dotProduct_smul, he_x r, smul_zero], he_u r⟩
        · intro s; exact ⟨hf_x s, by change dotProduct (f s) (lam⁻¹ • u0) = 0; rw [dotProduct_smul, hf_u s, smul_zero]⟩
      · have hxy_li : LinearIndependent K ![x₀, y₀] :=
          li_two_of_not_smul hx0 fun c hc => hdep (Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)
        obtain ⟨ux, hux⟩ := dot_surj_of_li ![x₀, y₀] hxy_li ![1, 0]
        obtain ⟨uy, huy⟩ := dot_surj_of_li ![x₀, y₀] hxy_li ![0, 1]
        have hux_x : dotProduct x₀ ux = 1 := hux 0
        have hux_y : dotProduct y₀ ux = 0 := hux 1
        have huy_x : dotProduct x₀ uy = 0 := huy 0
        have huy_y : dotProduct y₀ uy = 1 := huy 1
        let Wx : Submodule K (Fin b → K) := LinearMap.ker (dotLin ![y₀, ux])
        have hWx_dim : m - 1 ≤ finrank K Wx := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin ![y₀, ux])
          have hle : finrank K (LinearMap.range (dotLin ![y₀, ux])) ≤ 2 := by
            have h1 := Submodule.finrank_le (LinearMap.range (dotLin ![y₀, ux])); simpa using h1
          rw [Module.finrank_fin_fun] at hrn; dsimp only [Wx]; omega
        let BW := Module.finBasis K Wx
        let e : Fin (m - 1) → (Fin b → K) := fun r => (BW ⟨r.1, by omega⟩).1
        have he_li : LinearIndependent K e := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          have h1 : ∑ r : Fin (m - 1), g r • BW ⟨r.1, by omega⟩ = 0 := Subtype.ext (by simpa [e] using hg)
          have hliW : LinearIndependent K (fun r : Fin (m - 1) => BW ⟨r.1, by omega⟩) :=
            BW.linearIndependent.comp (fun r : Fin (m - 1) => ⟨r.1, by omega⟩)
              (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          exact Fintype.linearIndependent_iff.mp hliW g h1
        have he_y : ∀ r, dotProduct (e r) y₀ = 0 := fun r => by rw [dotProduct_comm]; exact congrFun (BW ⟨r.1, by omega⟩).2 0
        have he_ux : ∀ r, dotProduct (e r) ux = 0 := fun r => by rw [dotProduct_comm]; exact congrFun (BW ⟨r.1, by omega⟩).2 1
        have hli_all : LinearIndependent K (Fin.snoc (Fin.snoc e x₀) uy) := by
          have h1 : x₀ ∉ Submodule.span K (Set.range e) := fun hm' => by
            obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm'
            apply (one_ne_zero : (1 : K) ≠ 0); rw [← hux_x, ← hg, sum_dotProduct]
            exact Finset.sum_eq_zero fun r _ => by rw [smul_dotProduct, he_ux r, smul_zero]
          have hli1 := li_snoc_of_not_mem_span he_li h1
          have h2 : uy ∉ Submodule.span K (Set.range (Fin.snoc e x₀)) := fun hm' => by
            obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm'
            apply (one_ne_zero : (1 : K) ≠ 0); rw [← huy_y, dotProduct_comm, ← hg, sum_dotProduct, Fin.sum_univ_castSucc]
            let v : Fin (m - 1 + 1) → (Fin b → K) := Fin.snoc e x₀
            have hA : ∑ r : Fin (m - 1), (g r.castSucc • v r.castSucc) ⬝ᵥ y₀ = 0 :=
              Finset.sum_eq_zero fun r _ => by simp only [v, Fin.snoc_castSucc, smul_dotProduct, he_y r, smul_zero]
            have hB : (g (Fin.last (m - 1)) • v (Fin.last (m - 1))) ⬝ᵥ y₀ = 0 := by
              simp only [v, Fin.snoc_last, smul_dotProduct, hxy0, smul_zero]
            change (∑ r : Fin (m - 1), (g r.castSucc • v r.castSucc) ⬝ᵥ y₀) +
              (g (Fin.last (m - 1)) • v (Fin.last (m - 1))) ⬝ᵥ y₀ = 0
            rw [hA, hB, add_zero]
          exact li_snoc_of_not_mem_span hli1 h2
        have hf_ex : ∀ s : Fin (m - 1), ∃ f : Fin b → K,
            dotProduct f x₀ = 0 ∧ dotProduct f uy = 0 ∧
            ∀ r : Fin (m - 1), dotProduct (e r) f = if r = s then 1 else 0 := fun s => by
          obtain ⟨f, hf⟩ := dot_surj_of_li _ hli_all (Fin.snoc (Fin.snoc (fun r => if r = s then 1 else 0) 0) 0)
          refine ⟨f, ?_, ?_, fun r => ?_⟩
          · rw [dotProduct_comm]; simpa [Fin.snoc_castSucc, Fin.snoc_last] using hf (Fin.last (m - 1)).castSucc
          · rw [dotProduct_comm]; simpa [Fin.snoc_last] using hf (Fin.last (m - 1 + 1))
          · simpa [Fin.snoc_castSucc] using hf r.castSucc.castSucc
        choose f hf_x hf_uy hf_e using hf_ex
        refine ⟨ux, uy, hux_x, huy_y, fun _ _ _ _ h => h.elim,
          ⟨Matrix.of fun r l => e r l, Matrix.of fun s l => f s l, ?_, ?_, ?_⟩,
          Or.inl ⟨huy_x, hux_y⟩⟩
        · ext r s; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
          exact hf_e s r
        · intro r; exact ⟨he_y r, he_ux r⟩
        · intro s; exact ⟨hf_x s, hf_uy s⟩
    obtain ⟨EX, EY, hEXY, hEX_orth, hEY_orth⟩ := huy_y
    let α := dotProduct uy ux
    let X : Matrix (Fin m) (Fin b) K := Matrix.of fun i l =>
      if hi : i.1 = 0 then x₀ l
      else T i i0 * uy l + ∑ r : Fin (m - 1),
        (T i ⟨r.1 + 1, by omega⟩ - α * T i i0 * T i0 ⟨r.1 + 1, by omega⟩) * EX r l
    let Y : Matrix (Fin m) (Fin b) K := Matrix.of fun j l =>
      if hj : j.1 = 0 then y₀ l
      else T i0 j * ux l + EY ⟨j.1 - 1, by omega⟩ l
    refine ⟨X, Y, funext fun l => by simp [X, i0], funext fun l => by simp [Y, i0], Matrix.ext fun i j => ?_⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    change dotProduct (X i) (Y j) = T i j
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · have hi' : i = i0 := Fin.ext hi; have hj' : j = i0 := Fin.ext hj
      subst hi'; subst hj'
      have hX0 : X i0 = x₀ := funext fun l => by simp [X, i0]
      have hY0 : Y i0 = y₀ := funext fun l => by simp [Y, i0]
      rw [hX0, hY0, hdot]
    · have hi' : i = i0 := Fin.ext hi; subst hi'
      have hX0 : X i0 = x₀ := funext fun l => by simp [X, i0]
      have hYj : Y j = T i0 j • ux + EY ⟨j.1 - 1, by omega⟩ := funext fun l => by simp [Y, hj]
      rw [hX0, hYj, dotProduct_add, dotProduct_smul, smul_eq_mul, hux_x, mul_one,
        dotProduct_comm, (hEY_orth _).1, add_zero]
    · have hj' : j = i0 := Fin.ext hj; subst hj'
      have hY0 : Y i0 = y₀ := funext fun l => by simp [Y, i0]
      have hXi : X i = T i i0 • uy + ∑ r : Fin (m - 1),
          (T i ⟨r.1 + 1, by omega⟩ - α * T i i0 * T i0 ⟨r.1 + 1, by omega⟩) • EX r := funext fun l => by
        simp [X, hi, Finset.sum_apply]
      rw [hXi, hY0, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm uy y₀, hux_y, mul_one, sum_dotProduct]
      have hsum0 : ∑ r : Fin (m - 1),
          ((T i ⟨r.1 + 1, by omega⟩ - α * T i i0 * T i0 ⟨r.1 + 1, by omega⟩) • EX r) ⬝ᵥ y₀ = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [smul_dotProduct, (hEX_orth r).1, smul_zero]
      rw [hsum0, add_zero]
    · have hXi : X i = T i i0 • uy + ∑ r : Fin (m - 1),
          (T i ⟨r.1 + 1, by omega⟩ - α * T i i0 * T i0 ⟨r.1 + 1, by omega⟩) • EX r := funext fun l => by
        simp [X, hi, Finset.sum_apply]
      have hYj : Y j = T i0 j • ux + EY ⟨j.1 - 1, by omega⟩ := funext fun l => by simp [Y, hj]
      rw [hXi, hYj, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, sum_dotProduct, sum_dotProduct]
      have hterm1 : T i i0 • T i0 j • dotProduct uy ux = α * T i i0 * T i0 j := by
        simp only [smul_eq_mul, α]; ring
      have hterm2 : T i i0 • dotProduct uy (EY ⟨j.1 - 1, by omega⟩) = 0 := by
        rw [dotProduct_comm, (hEY_orth _).2, smul_zero]
      have hterm3 : ∑ r : Fin (m - 1),
          ((T i ⟨r.1 + 1, by omega⟩ - α * T i i0 * T i0 ⟨r.1 + 1, by omega⟩) • EX r) ⬝ᵥ (T i0 j • ux) = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [smul_dotProduct, dotProduct_smul, (hEX_orth r).2, smul_zero, smul_zero]
      have hterm4 : ∑ r : Fin (m - 1),
          ((T i ⟨r.1 + 1, by omega⟩ - α * T i i0 * T i0 ⟨r.1 + 1, by omega⟩) • EX r) ⬝ᵥ
            EY ⟨j.1 - 1, by omega⟩ =
          T i j - α * T i i0 * T i0 j := by
        rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
        · rw [smul_dotProduct]
          have h1 := congrFun (congrFun hEXY ⟨j.1 - 1, by omega⟩) ⟨j.1 - 1, by omega⟩
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
          change _ • (∑ l : Fin b, EX ⟨j.1 - 1, by omega⟩ l * EY ⟨j.1 - 1, by omega⟩ l) = _
          rw [h1, smul_eq_mul, mul_one, show (⟨(j.1 - 1) + 1, by omega⟩ : Fin m) = j from Fin.ext (by dsimp; omega)]
        · intro r _ hr
          rw [smul_dotProduct]
          have h1 := congrFun (congrFun hEXY r) ⟨j.1 - 1, by omega⟩
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hr] at h1
          change _ • (∑ l : Fin b, EX r l * EY ⟨j.1 - 1, by omega⟩ l) = 0
          rw [h1, smul_zero]
        · intro hm'; exact absurd (Finset.mem_univ _) hm'
      rw [hterm1, hterm2, hterm3, hterm4]; ring

/-- Case 3 (`1-row U` and `1-row V`): solves `w_r · x₀ + z_r · y₀ = c_r` (`k ≤ b - 1`, `d_X ≥ 2`, `d_Y ≥ 2`)
with `x₀ ≠ 0`, `y₀ ≠ 0`, and `x₀ · y₀ = t*` over EVERY field `K` (including `𝔽₂`)! -/
private lemma kb_hits_nonzero_target_of_codim_le_b_sub_1 {K : Type*} [Field K] {b k : ℕ}
    (hkb : k ≤ b - 1)
    (w z : Fin k → (Fin b → K)) (c : Fin k → K)
    (hli : LinearIndependent K (fun r : Fin k => (w r, z r)))
    (hdX : 2 ≤ finrank K (Submodule.span K (Set.range w)))
    (tstar : K) :
    ∃ x₀ y₀ : Fin b → K, x₀ ≠ 0 ∧ y₀ ≠ 0 ∧ dotProduct x₀ y₀ = tstar ∧
      ∀ r : Fin k, dotProduct (w r) x₀ + dotProduct (z r) y₀ = c r := by
  classical
  -- Row-reduce on `z`: first `t = d_Y` rows have LI `z'`, last `p_X = k - t` rows have `z' = 0` and LI `w'`!
  obtain ⟨E, t, ht_le, hEz_li, hEz_zero⟩ := exists_row_reduction_split (K := K) z
  let w' : Fin k → (Fin b → K) := fun r => ∑ s : Fin k, E.1 r s • w s
  let z' : Fin k → (Fin b → K) := fun r => ∑ s : Fin k, E.1 r s • z s
  let c' : Fin k → K := fun r => ∑ s : Fin k, E.1 r s * c s
  have hli' : LinearIndependent K (fun r : Fin k => (w' r, z' r)) := by
    convert li_of_unit_row_transform E (fun s => (w s, z s)) hli using 1
    funext r; ext l <;> simp [w', z', Prod.fst_sum, Prod.snd_sum]
  suffices hsolve : ∃ x₀ y₀ : Fin b → K, x₀ ≠ 0 ∧ y₀ ≠ 0 ∧ dotProduct x₀ y₀ = tstar ∧
      ∀ r : Fin k, dotProduct (w' r) x₀ + dotProduct (z' r) y₀ = c' r by
    obtain ⟨x₀, y₀, hx0, hy0, hdot, heq'⟩ := hsolve
    refine ⟨x₀, y₀, hx0, hy0, hdot, eq_of_unit_row_transform_eq E (fun s => dotProduct (w s) x₀ + dotProduct (z s) y₀) c fun r => ?_⟩
    have hlhs : ∑ s : Fin k, E.1 r s * (dotProduct (w s) x₀ + dotProduct (z s) y₀) =
        dotProduct (w' r) x₀ + dotProduct (z' r) y₀ := by
      simp only [w', z', sum_dotProduct, smul_dotProduct, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [hlhs]; exact heq' r
  let ztop : Fin t → (Fin b → K) := fun i => z' ⟨i.1, by omega⟩
  have hztop_li : LinearIndependent K ztop := hEz_li
  let wbot : Fin (k - t) → (Fin b → K) := fun j => w' ⟨t + j.1, by omega⟩
  have hwbot_li : LinearIndependent K wbot := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    let gfull : Fin k → K := fun r => if hr : t ≤ r.1 then g ⟨r.1 - t, by omega⟩ else 0
    have hsum0 : ∑ r : Fin k, gfull r • (w' r, z' r) = 0 := by
      apply Prod.ext
      · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, ← hg]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin k => t ≤ r.1)]
        have hA : ∑ r ∈ Finset.univ.filter (fun r : Fin k => ¬ t ≤ r.1), gfull r • w' r = 0 :=
          Finset.sum_eq_zero fun r hr => by simp [gfull, (Finset.mem_filter.mp hr).2]
        rw [hA, add_zero]; symm
        refine Finset.sum_nbij (fun j : Fin (k - t) => (⟨t + j.1, by omega⟩ : Fin k))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun r hr => ⟨⟨r.1 - t, by have hr' := (Finset.mem_filter.mp hr).2; omega⟩,
            Finset.mem_univ _, Fin.ext (by
              have hr' := (Finset.mem_filter.mp hr).2; dsimp; omega)⟩)
          (fun j _ => by
            have hge : t ≤ t + j.1 := by omega
            have hsub : t + j.1 - t = j.1 := by omega
            simp only [gfull, hge, ↓reduceDIte, hsub, Fin.eta, wbot])
      · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : t ≤ r.1
        · change gfull r • (∑ s : Fin k, E.1 r s • z s) = 0; rw [hEz_zero r hr, smul_zero]
        · simp [gfull, hr]
    intro j
    have h0 := Fintype.linearIndependent_iff.mp hli' gfull hsum0 ⟨t + j.1, by omega⟩
    have hge : t ≤ t + j.1 := by omega
    have hsub : t + j.1 - t = j.1 := by omega
    simpa [gfull, hge, hsub, Fin.eta] using h0
  let Hz : Submodule K (Fin b → K) := Submodule.span K (Set.range ztop)
  have hHz_dim : finrank K Hz = t := by rw [finrank_span_eq_card hztop_li, Fintype.card_fin]
  obtain ⟨x_base, hx_base⟩ := dot_surj_of_li wbot hwbot_li (fun j => c' ⟨t + j.1, by omega⟩)
  let Kx : Submodule K (Fin b → K) := LinearMap.ker (dotLin wbot)
  have hKx_dim : finrank K Kx = b - (k - t) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin wbot)
    have hsurj : Function.Surjective (dotLin wbot) := fun y => by
      obtain ⟨x, hx⟩ := dot_surj_of_li wbot hwbot_li y; exact ⟨x, funext hx⟩
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    dsimp only [Kx]; omega
  have hb_pos : 1 ≤ b := by
    have h1 : finrank K (Submodule.span K (Set.range w)) ≤ b := by
      have h := Submodule.finrank_le (Submodule.span K (Set.range w)); simpa using h
    omega
  have ⟨d₀, hd₀_Kx, hd₀_not_Hz⟩ : ∃ d₀ ∈ Kx, d₀ ∉ Hz := by
    by_contra hall; push Not at hall
    have hle : Kx ≤ Hz := hall
    have h1 := Submodule.finrank_mono hle; omega
  have hpick_x : ∃ x₀ : Fin b → K, (∀ j : Fin (k - t), dotProduct (wbot j) x₀ = c' ⟨t + j.1, by omega⟩) ∧
      x₀ ∉ Hz ∧ (tstar = 0 → t + 1 = b → ∃ i : Fin t, dotProduct (w' ⟨i.1, by omega⟩) x₀ ≠ c' ⟨i.1, by omega⟩) := by
    by_cases hspec : tstar = 0 ∧ t + 1 = b
    · have hkt0 : k - t = 0 := by omega
      have hkt_eq : k = t := by omega
      have hw'_dim : 2 ≤ finrank K (Submodule.span K (Set.range w')) := by
        have hsp_eq : Submodule.span K (Set.range w') = Submodule.span K (Set.range w) := by
          apply le_antisymm
          · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
            exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
          · rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩
            have hws : w s = ∑ r : Fin k, (E⁻¹).1 s r • w' r := funext fun l => by
              let vec : Fin k → K := fun u => w u l
              have hvec : E.1 *ᵥ vec = fun r => w' r l := funext fun r => by
                simp [vec, w', Matrix.mulVec, dotProduct, Finset.sum_apply]
              have hinv : (E⁻¹).1 * E.1 = 1 := E.inv_mul
              have h2 : ((E⁻¹).1 *ᵥ (fun r => w' r l)) s = vec s := by
                rw [← hvec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
              simpa [vec, Matrix.mulVec, dotProduct, Finset.sum_apply] using h2.symm
            rw [hws]; exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
        rwa [hsp_eq]
      obtain ⟨r₀, d₁, hd₁_Hz, hr₀_ne⟩ : ∃ (r₀ : Fin t) (d₁ : Fin b → K),
          d₁ ∈ Hz ∧ dotProduct (w' ⟨r₀.1, by omega⟩) d₁ ≠ 0 := by
        by_contra hall; push Not at hall
        let HzPerp : Submodule K (Fin b → K) :=
          { carrier := { u | ∀ v ∈ Hz, dotProduct u v = 0 }
            zero_mem' := fun _ _ => zero_dotProduct _
            add_mem' := fun h1 h2 v hv => by rw [add_dotProduct, h1 v hv, h2 v hv, add_zero]
            smul_mem' := fun c _ h1 v hv => by rw [smul_dotProduct, h1 v hv, smul_zero] }
        have hHzPerp_dim : finrank K HzPerp = 1 := by
          have hker : HzPerp = LinearMap.ker (dotLin ztop) := by
            ext u; simp only [HzPerp, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
              Set.mem_ofPred_eq, LinearMap.mem_ker, funext_iff, Pi.zero_apply]
            constructor
            · intro h i; change dotProduct (ztop i) u = 0; rw [dotProduct_comm]
              exact h (ztop i) (Submodule.subset_span ⟨i, rfl⟩)
            · intro h v hv
              obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hv
              rw [dotProduct_sum]; exact Finset.sum_eq_zero fun i _ => by
                have hi : dotProduct (ztop i) u = 0 := h i
                rw [dotProduct_smul, dotProduct_comm, hi, smul_zero]
          have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin ztop)
          have hsurj : Function.Surjective (dotLin ztop) := fun y => by
            obtain ⟨x, hx⟩ := dot_surj_of_li ztop hztop_li y; exact ⟨x, funext hx⟩
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
          rw [hker]; omega
        have hle : Submodule.span K (Set.range w') ≤ HzPerp := by
          rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩ v hv
          exact hall ⟨r.1, by omega⟩ v hv
        have h1 := Submodule.finrank_mono hle; omega
      by_cases hhit : dotProduct (w' ⟨r₀.1, by omega⟩) d₀ ≠ c' ⟨r₀.1, by omega⟩
      · exact ⟨d₀, fun j => absurd j.isLt (by omega), hd₀_not_Hz, fun _ _ => ⟨r₀, hhit⟩⟩
      · push Not at hhit
        refine ⟨d₀ + d₁, fun j => absurd j.isLt (by omega), fun hm' => hd₀_not_Hz (by
          simpa [add_sub_cancel_right] using Hz.sub_mem hm' hd₁_Hz), fun _ _ => ⟨r₀, ?_⟩⟩
        rw [dotProduct_add, hhit]; intro h0; exact hr₀_ne (add_left_cancel (h0.trans (add_zero _).symm))
    · by_cases hx_in : x_base ∈ Hz
      · refine ⟨x_base + d₀, fun j => by
          have hd0j : dotProduct (wbot j) d₀ = 0 := congrFun hd₀_Kx j
          rw [dotProduct_add, hx_base j, hd0j, add_zero],
          fun hm' => hd₀_not_Hz (by simpa [add_sub_cancel_left] using Hz.sub_mem hm' hx_in),
          fun h1 h2 => absurd ⟨h1, h2⟩ hspec⟩
      · exact ⟨x_base, hx_base, hx_in, fun h1 h2 => absurd ⟨h1, h2⟩ hspec⟩
  obtain ⟨x₀, hx₀_bot, hx₀_not_Hz, hx₀_spec⟩ := hpick_x
  have hx0_ne : x₀ ≠ 0 := fun h0 => hx₀_not_Hz (h0 ▸ Hz.zero_mem)
  have hli_zx : LinearIndependent K (Fin.snoc ztop x₀) := li_snoc_of_not_mem_span hztop_li hx₀_not_Hz
  obtain ⟨y_base, hy_base⟩ := dot_surj_of_li (Fin.snoc ztop x₀) hli_zx
    (Fin.snoc (fun i : Fin t => c' ⟨i.1, by omega⟩ - dotProduct (w' ⟨i.1, by omega⟩) x₀) tstar)
  have hy_eq : ∀ (y : Fin b → K),
      (∀ i : Fin t, dotProduct (ztop i) y = c' ⟨i.1, by omega⟩ - dotProduct (w' ⟨i.1, by omega⟩) x₀) →
      dotProduct x₀ y = tstar →
      ∀ r : Fin k, dotProduct (w' r) x₀ + dotProduct (z' r) y = c' r := fun y hy_t hy_dot r => by
    by_cases hr : r.1 < t
    · have h1 := hy_t ⟨r.1, hr⟩
      have hidx : (⟨r.1, by omega⟩ : Fin k) = r := Fin.ext rfl
      rw [hidx] at h1; change dotProduct (z' r) y = c' r - dotProduct (w' r) x₀ at h1; rw [h1]; ring
    · have hz0 : z' r = 0 := hEz_zero r (by omega)
      rw [hz0, zero_dotProduct, add_zero]
      have h1 : dotProduct (w' ⟨t + (r.1 - t), by omega⟩) x₀ = c' ⟨t + (r.1 - t), by omega⟩ := hx₀_bot ⟨r.1 - t, by omega⟩
      have hidx : (⟨t + (r.1 - t), by omega⟩ : Fin k) = r := Fin.ext (by dsimp; omega)
      rwa [hidx] at h1
  have hyb_t : ∀ i : Fin t, dotProduct (ztop i) y_base = c' ⟨i.1, by omega⟩ - dotProduct (w' ⟨i.1, by omega⟩) x₀ :=
    fun i => by simpa [Fin.snoc_castSucc] using hy_base i.castSucc
  have hyb_dot : dotProduct x₀ y_base = tstar := by simpa [Fin.snoc_last] using hy_base (Fin.last t)
  by_cases hyb_ne : y_base ≠ 0
  · exact ⟨x₀, y_base, hx0_ne, hyb_ne, hyb_dot, hy_eq y_base hyb_t hyb_dot⟩
  · push Not at hyb_ne
    have htstar0 : tstar = 0 := by rw [← hyb_dot, hyb_ne, dotProduct_zero]
    by_cases htb : t + 1 = b
    · obtain ⟨i₀, hi₀⟩ := hx₀_spec htstar0 htb
      exfalso; apply hi₀
      have h1 := hyb_t i₀; rw [hyb_ne, dotProduct_zero] at h1
      exact (sub_eq_zero.mp h1.symm).symm
    · have hlt : t + 1 < b := by omega
      have hker_pos : 0 < finrank K (LinearMap.ker (dotLin (Fin.snoc ztop x₀))) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin (Fin.snoc ztop x₀))
        have hle : finrank K (LinearMap.range (dotLin (Fin.snoc ztop x₀))) ≤ t + 1 := by
          have h1 := Submodule.finrank_le (LinearMap.range (dotLin (Fin.snoc ztop x₀))); simpa using h1
        rw [Module.finrank_fin_fun] at hrn; omega
      have ⟨dy, hdy_ker, hdy_ne⟩ : ∃ dy ∈ LinearMap.ker (dotLin (Fin.snoc ztop x₀)), dy ≠ 0 := by
        by_contra hall; push Not at hall
        have hbot : LinearMap.ker (dotLin (Fin.snoc ztop x₀)) = ⊥ := (Submodule.eq_bot_iff _).mpr hall
        rw [hbot, finrank_bot] at hker_pos; omega
      have hdy_t : ∀ i : Fin t, dotProduct (ztop i) dy = 0 := fun i => by
        have h1 : dotLin (Fin.snoc ztop x₀) dy i.castSucc = 0 := congrFun hdy_ker i.castSucc
        simpa [dotLin, Fin.snoc_castSucc] using h1
      have hdy_x : dotProduct x₀ dy = 0 := by
        have h1 : dotLin (Fin.snoc ztop x₀) dy (Fin.last t) = 0 := congrFun hdy_ker (Fin.last t)
        simpa [dotLin, Fin.snoc_last] using h1
      refine ⟨x₀, y_base + dy, hx0_ne, by rw [hyb_ne, zero_add]; exact hdy_ne,
        by rw [dotProduct_add, hyb_dot, hdy_x, add_zero],
        hy_eq (y_base + dy) (fun i => by rw [dotProduct_add, hyb_t i, hdy_t i, add_zero])
          (by rw [dotProduct_add, hyb_dot, hdy_x, add_zero])⟩


/-! ### Section 1.5: Unconditional `rank(T) = m - 1` Surjectivity at Codimension `b - m + 3` (`4 ≤ m < b`) -/

/-- Surjectivity of Frobenius inner products for any LI tuple of matrices `U : Fin q → K^{m × b}`. -/
private lemma matDot_surj_of_li {K : Type*} [Field K] {m b q : ℕ}
    (U : Fin q → Matrix (Fin m) (Fin b) K) (hli : LinearIndependent K U) (c : Fin q → K) :
    ∃ X : Matrix (Fin m) (Fin b) K, ∀ i : Fin q, matDot (U i) X = c i := by
  classical
  let φ : Matrix (Fin m) (Fin b) K →ₗ[K] (Fin q → K) :=
    { toFun := fun X i => matDot (U i) X
      map_add' := fun X₁ X₂ => funext fun i => matDot_add_right _ _ _
      map_smul' := fun r X => funext fun i => matDot_smul_right _ _ _ }
  suffices hsurj : Function.Surjective φ by
    obtain ⟨X, hX⟩ := hsurj c; exact ⟨X, fun i => congrFun hX i⟩
  rw [← LinearMap.range_eq_top]
  by_contra hne
  have hlt : finrank K (LinearMap.range φ) < q := by
    have hle := Submodule.finrank_le (LinearMap.range φ)
    rw [Module.finrank_fin_fun] at hle
    exact lt_of_le_of_ne hle fun heq => hne (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq))
  let RPerp : Submodule K (Fin q → K) :=
    { carrier := { g | ∀ y ∈ LinearMap.range φ, dotProduct g y = 0 }
      zero_mem' := fun _ _ => zero_dotProduct _
      add_mem' := fun h1 h2 y hy => by rw [add_dotProduct, h1 y hy, h2 y hy, add_zero]
      smul_mem' := fun r _ h1 y hy => by rw [smul_dotProduct, h1 y hy, smul_zero] }
  have hperp_pos : 0 < finrank K RPerp := by
    let B := Module.finBasis K (LinearMap.range φ)
    let ψ := dotLin (fun i => (B i).1)
    have hker : LinearMap.ker ψ ≤ RPerp := fun g hg y hy => by
      have hy_eq : (⟨y, hy⟩ : LinearMap.range φ) = ∑ i, B.repr ⟨y, hy⟩ i • B i := (B.sum_repr ⟨y, hy⟩).symm
      have hy_val : y = ∑ i, B.repr ⟨y, hy⟩ i • (B i).1 := by
        have h := congrArg Subtype.val hy_eq; rw [Submodule.coe_sum] at h; exact h
      rw [hy_val, dotProduct_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [dotProduct_smul, dotProduct_comm]
        have hi : dotProduct (B i).1 g = 0 := congrFun hg i
        rw [hi, smul_zero]
    have hker_dim := dotLin_ker_finrank_ge (fun i => (B i).1)
    have hmono := Submodule.finrank_mono hker
    dsimp only [ψ] at hmono; omega
  obtain ⟨g, hg_mem, hg_ne⟩ : ∃ g ∈ RPerp, g ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : RPerp = ⊥ := (Submodule.eq_bot_iff _).mpr hall
    rw [hbot, finrank_bot] at hperp_pos; omega
  have hU0 : ∑ i : Fin q, g i • U i = 0 := Matrix.ext fun a l => by
    have h0 := hg_mem (φ (Matrix.single a l 1)) ⟨Matrix.single a l 1, rfl⟩
    have hsingle : ∀ i : Fin q, matDot (U i) (Matrix.single a l 1) = U i a l := fun i => by
      simp only [matDot, Matrix.single]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single l]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hm'; exact absurd (Finset.mem_univ l) hm'
      · intro r _ hr; exact Finset.sum_eq_zero fun j _ => by simp [hr.symm]
      · intro hm'; exact absurd (Finset.mem_univ a) hm'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    simpa [dotProduct, φ, hsingle] using h0
  exact hg_ne (funext (Fintype.linearIndependent_iff.mp hli g hU0))

/-- Surjectivity of paired Frobenius inner products for any LI tuple `(U i, V i)`. -/
private lemma pair_frob_surj_of_li {K : Type*} [Field K] {m b q : ℕ}
    (U V : Fin q → Matrix (Fin m) (Fin b) K)
    (hli : LinearIndependent K (fun i : Fin q => (U i, V i))) (c : Fin q → K) :
    ∃ X Y : Matrix (Fin m) (Fin b) K, ∀ i : Fin q, matDot (U i) X + matDot (V i) Y = c i := by
  classical
  let φ : (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) →ₗ[K] (Fin q → K) :=
    { toFun := fun p i => matDot (U i) p.1 + matDot (V i) p.2
      map_add' := fun p₁ p₂ => funext fun i => by
        simp only [Prod.fst_add, Prod.snd_add, matDot_add_right, Pi.add_apply]; ring
      map_smul' := fun r p => funext fun i => by
        simp only [Prod.smul_fst, Prod.smul_snd, matDot_smul_right, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  suffices hsurj : Function.Surjective φ by
    obtain ⟨⟨X, Y⟩, hXY⟩ := hsurj c; exact ⟨X, Y, fun i => congrFun hXY i⟩
  rw [← LinearMap.range_eq_top]
  by_contra hne
  have hlt : finrank K (LinearMap.range φ) < q := by
    have hle := Submodule.finrank_le (LinearMap.range φ)
    rw [Module.finrank_fin_fun] at hle
    exact lt_of_le_of_ne hle fun heq => hne (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq))
  let B := Module.finBasis K (LinearMap.range φ)
  let ψ := dotLin (fun i => (B i).1)
  have hker_pos : 0 < finrank K (LinearMap.ker ψ) := by
    have h := dotLin_ker_finrank_ge (fun i => (B i).1); dsimp only [ψ]; omega
  obtain ⟨g, hg_ker, hg_ne⟩ : ∃ g ∈ LinearMap.ker ψ, g ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : LinearMap.ker ψ = ⊥ := (Submodule.eq_bot_iff _).mpr hall
    rw [hbot, finrank_bot] at hker_pos; omega
  have hg_orth : ∀ p, dotProduct g (φ p) = 0 := fun p => by
    have hp_eq : (⟨φ p, ⟨p, rfl⟩⟩ : LinearMap.range φ) = ∑ i, B.repr ⟨φ p, ⟨p, rfl⟩⟩ i • B i :=
      (B.sum_repr ⟨φ p, ⟨p, rfl⟩⟩).symm
    have hp_val : φ p = ∑ i, B.repr ⟨φ p, ⟨p, rfl⟩⟩ i • (B i).1 := by
      have h := congrArg Subtype.val hp_eq; rw [Submodule.coe_sum] at h; exact h
    rw [hp_val, dotProduct_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [dotProduct_smul, dotProduct_comm]
      have hi : dotProduct (B i).1 g = 0 := congrFun hg_ker i
      rw [hi, smul_zero]
  have hsingle : ∀ (M : Matrix (Fin m) (Fin b) K) (a : Fin m) (l : Fin b),
      matDot M (Matrix.single a l 1) = M a l := fun M a l => by
    simp only [matDot, Matrix.single]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro hm'; exact absurd (Finset.mem_univ l) hm'
    · intro r _ hr; exact Finset.sum_eq_zero fun j _ => by simp [hr.symm]
    · intro hm'; exact absurd (Finset.mem_univ a) hm'
  have hUV0 : ∑ i : Fin q, g i • (U i, V i) = 0 := by
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero]
      exact Matrix.ext fun a l => by
        have h0 := hg_orth (Matrix.single a l 1, 0)
        change ∑ i : Fin q, g i * (matDot (U i) (Matrix.single a l 1) + matDot (V i) 0) = 0 at h0
        have hV0 : ∀ i : Fin q, matDot (V i) 0 = 0 := fun i => by simp [matDot]
        simpa [hsingle, hV0, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h0
    · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero]
      exact Matrix.ext fun a l => by
        have h0 := hg_orth (0, Matrix.single a l 1)
        change ∑ i : Fin q, g i * (matDot (U i) 0 + matDot (V i) (Matrix.single a l 1)) = 0 at h0
        have hU0 : ∀ i : Fin q, matDot (U i) 0 = 0 := fun i => by simp [matDot]
        simpa [hsingle, hU0, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h0
  exact hg_ne (funext (Fintype.linearIndependent_iff.mp hli g hUV0))

/-- Constraint-form wrapper for `Track37.matmul_surjective_of_codim_le_b_sub_m_add_2` (`3 ≤ m < b`, `q ≤ b - m + 2`). -/
private lemma matmul_from_li_constraints_le_b_sub_m_add_2 {K : Type*} [Field K] {m b q : ℕ}
    (hm : 3 ≤ m) (hmb : m < b) (hq : q ≤ b - m + 2)
    (U V : Fin q → Matrix (Fin m) (Fin b) K)
    (hli : LinearIndependent K (fun i : Fin q => (U i, V i)))
    (c : Fin q → K) (T : Matrix (Fin m) (Fin m) K) :
    ∃ X Y : Matrix (Fin m) (Fin b) K, X * Yᵀ = T ∧
      ∀ i : Fin q, matDot (U i) X + matDot (V i) Y = c i := by
  classical
  let φ : (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) →ₗ[K] (Fin q → K) :=
    { toFun := fun p i => matDot (U i) p.1 + matDot (V i) p.2
      map_add' := fun p₁ p₂ => funext fun i => by
        simp only [Prod.fst_add, Prod.snd_add, matDot_add_right, Pi.add_apply]; ring
      map_smul' := fun r p => funext fun i => by
        simp only [Prod.smul_fst, Prod.smul_snd, matDot_smul_right, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  obtain ⟨X₀, Y₀, hXY₀⟩ := pair_frob_surj_of_li U V hli c
  have hker_dim : 2 * m * b - (b - m + 2) ≤ finrank K (LinearMap.ker φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hdom : finrank K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) = 2 * m * b := by
      rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self,
        Fintype.card_fin, Fintype.card_fin]; ring
    have hrle : finrank K (LinearMap.range φ) ≤ q := by
      have h := Submodule.finrank_le (LinearMap.range φ); simpa using h
    rw [hdom] at hrn; omega
  obtain ⟨w, hw_ker, hw_eq⟩ := Track37.matmul_surjective_of_codim_le_b_sub_m_add_2 hm hmb (X₀, Y₀) (LinearMap.ker φ) hker_dim T
  refine ⟨((X₀, Y₀) + w).1, ((X₀, Y₀) + w).2, hw_eq, fun i => ?_⟩
  have hw0 : matDot (U i) w.1 + matDot (V i) w.2 = 0 := congrFun hw_ker i
  simp only [Prod.fst_add, Prod.snd_add, matDot_add_right]
  calc matDot (U i) X₀ + matDot (U i) w.1 + (matDot (V i) Y₀ + matDot (V i) w.2)
      = (matDot (U i) X₀ + matDot (V i) Y₀) + (matDot (U i) w.1 + matDot (V i) w.2) := by ring
    _ = c i + 0 := by rw [hXY₀ i, hw0]
    _ = c i := add_zero _

/-- Constraint-form wrapper for square codim-`≤ 2` surjectivity on `1 : M_m(K)` (`3 ≤ m`, `q ≤ 2`). -/
private lemma matmul_mm_id_from_li_constraints_le_2 {K : Type*} [Field K] {m q : ℕ}
    (hm : 3 ≤ m) (hq : q ≤ 2)
    (U V : Fin q → Matrix (Fin m) (Fin m) K)
    (hli : LinearIndependent K (fun i : Fin q => (U i, V i)))
    (c : Fin q → K) :
    ∃ X Y : Matrix (Fin m) (Fin m) K, X * Yᵀ = 1 ∧
      ∀ i : Fin q, matDot (U i) X + matDot (V i) Y = c i := by
  by_cases hq0 : q = 0
  · refine ⟨1, 1, by simp, fun i => absurd i.isLt (by omega)⟩
  · by_cases hq1 : q = 1
    · subst hq1
      have hne : U 0 ≠ 0 ∨ V 0 ≠ 0 := by
        by_contra h0; push Not at h0
        have := hli.ne_zero 0; exact this (Prod.ext h0.1 h0.2)
      obtain ⟨X, Y, hXY, hc⟩ := matmul_mm_codim1_surjective hm (U 0) (V 0) 1 hne (c 0)
      exact ⟨X, Y, hXY, fun i => by fin_cases i; exact hc⟩
    · have hq2 : q = 2 := by omega
      subst hq2
      have hli2 : LinearIndependent K ![(U 0, V 0), (U 1, V 1)] := by
        convert hli using 1; funext i; fin_cases i <;> rfl
      obtain ⟨X, Y, hXY, hc0, hc1⟩ := matmul_mm_codim2_surjective_of_isUnit hm (U 0) (V 0) (U 1) (V 1) 1 hli2 (c 0) (c 1)
      exact ⟨X, Y, hXY, fun i => by fin_cases i <;> assumption⟩

/-- Dual orthogonal hyperplane pair for ANY nonzero `y ∈ K^b` (`1 ≤ b`):
constructs `E_X, E_Y ∈ K^{(b-1) × b}` with `E_X * E_Yᵀ = 1`, `E_X *ᵥ y = 0`,
and such that `span(E_X) = y^⊥` and `span(E_Y) ⊔ span{y} = K^b`. -/
private lemma exists_hyperplane_dual_pair {K : Type*} [Field K] {b : ℕ} (hb : 1 ≤ b)
    (y : Fin b → K) (hy : y ≠ 0) :
    ∃ (EX EY : Matrix (Fin (b - 1)) (Fin b) K),
      EX * EYᵀ = 1 ∧
      (∀ r : Fin (b - 1), dotProduct (EX r) y = 0) ∧
      (∀ u : Fin b → K, (∀ r : Fin (b - 1), dotProduct (EX r) u = 0) → u ∈ Submodule.span K ({y} : Set (Fin b → K))) ∧
      (∀ v : Fin b → K, (∀ r : Fin (b - 1), dotProduct (EY r) v = 0) → dotProduct y v = 0 → v = 0) := by
  classical
  let Wy : Submodule K (Fin b → K) := LinearMap.ker (dotLin ![y])
  have hWy_dim : finrank K Wy = b - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin ![y])
    have hsurj : Function.Surjective (dotLin ![y]) := fun z => by
      obtain ⟨x, hx⟩ := dot_surj_of_li ![y] (li_singleton hy) z; exact ⟨x, funext hx⟩
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    dsimp only [Wy]; omega
  let BW := (Module.finBasis K Wy).reindex (finCongr hWy_dim)
  let e : Fin (b - 1) → (Fin b → K) := fun r => (BW r).1
  have he_li : LinearIndependent K e := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    exact Fintype.linearIndependent_iff.mp BW.linearIndependent g (Subtype.ext (by simpa [e] using hg))
  have he_y : ∀ r : Fin (b - 1), dotProduct (e r) y = 0 := fun r => by
    rw [dotProduct_comm]; exact congrFun (BW r).2 0
  obtain ⟨v0, hv0⟩ := dot_surj_of_li ![y] (li_singleton hy) ![1]
  have hv0_y : dotProduct y v0 = 1 := hv0 0
  have hv0_not : v0 ∉ Submodule.span K (Set.range e) := fun hm' => by
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm'
    apply (one_ne_zero : (1 : K) ≠ 0)
    rw [← hv0_y, dotProduct_comm, ← hg, sum_dotProduct]
    exact Finset.sum_eq_zero fun r _ => by rw [smul_dotProduct, he_y r, smul_zero]
  have hli_all : LinearIndependent K (Fin.snoc e v0) := li_snoc_of_not_mem_span he_li hv0_not
  have hf_ex : ∀ s : Fin (b - 1), ∃ f : Fin b → K,
      dotProduct v0 f = 0 ∧ ∀ r : Fin (b - 1), dotProduct (e r) f = if r = s then 1 else 0 := fun s => by
    obtain ⟨f, hf⟩ := dot_surj_of_li (Fin.snoc e v0) hli_all (Fin.snoc (fun r => if r = s then 1 else 0) 0)
    refine ⟨f, ?_, fun r => ?_⟩
    · simpa [Fin.snoc_last] using hf (Fin.last (b - 1))
    · simpa [Fin.snoc_castSucc] using hf r.castSucc
  choose f hf_v0 hf_e using hf_ex
  let EX : Matrix (Fin (b - 1)) (Fin b) K := Matrix.of fun r l => e r l
  let EY : Matrix (Fin (b - 1)) (Fin b) K := Matrix.of fun s l => f s l
  refine ⟨EX, EY, ?_, he_y, ?_, ?_⟩
  · ext r s; simp only [EX, EY, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    exact hf_e s r
  · intro u hu
    let Uperp : Submodule K (Fin b → K) := LinearMap.ker (dotLin e)
    have hUperp_dim : finrank K Uperp = 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin e)
      have hsurj : Function.Surjective (dotLin e) := fun z => by
        obtain ⟨x, hx⟩ := dot_surj_of_li e he_li z; exact ⟨x, funext hx⟩
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
      dsimp only [Uperp]; omega
    have hle : Submodule.span K ({y} : Set (Fin b → K)) ≤ Uperp := by
      rw [Submodule.span_singleton_le_iff_mem]; exact funext fun r => he_y r
    have heq : Submodule.span K ({y} : Set (Fin b → K)) = Uperp :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hy, hUperp_dim])
    rw [heq]; exact funext hu
  · intro v hvf hvy
    have hsp_top : Submodule.span K (Set.range (Fin.snoc f y)) = ⊤ := by
      have hli_fy : LinearIndependent K (Fin.snoc f y) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hg_split : (∑ r : Fin (b - 1), g r.castSucc • f r) + g (Fin.last (b - 1)) • y = 0 := by
          rw [← hg, Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hglast : g (Fin.last (b - 1)) = 0 := by
          have h0 : dotProduct v0 ((∑ r : Fin (b - 1), g r.castSucc • f r) + g (Fin.last (b - 1)) • y) = 0 := by
            rw [hg_split, dotProduct_zero]
          rw [dotProduct_add, dotProduct_sum, dotProduct_smul, dotProduct_comm v0 y, hv0_y, smul_eq_mul, mul_one] at h0
          have hsum0 : ∑ r : Fin (b - 1), v0 ⬝ᵥ (g r.castSucc • f r) = 0 :=
            Finset.sum_eq_zero fun r _ => by rw [dotProduct_smul, hf_v0 r, smul_zero]
          rwa [hsum0, zero_add] at h0
        intro i
        refine Fin.lastCases hglast (fun r => ?_) i
        have h0 : dotProduct (e r) ((∑ s : Fin (b - 1), g s.castSucc • f s) + g (Fin.last (b - 1)) • y) = 0 := by
          rw [hg_split, dotProduct_zero]
        rw [dotProduct_add, dotProduct_sum, dotProduct_smul, he_y r, smul_zero, add_zero] at h0
        rw [Finset.sum_eq_single r] at h0
        · rw [dotProduct_smul, hf_e r r] at h0; simpa using h0
        · intro s _ hs; rw [dotProduct_smul, hf_e s r]; simp [Ne.symm hs]
        · intro hm'; exact absurd (Finset.mem_univ r) hm'
      exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli_fy, Fintype.card_fin, Module.finrank_fin_fun]; omega)
    have hdot_all : ∀ w : Fin b → K, dotProduct w v = 0 := fun w => by
      have hw : w ∈ Submodule.span K (Set.range (Fin.snoc f y)) := hsp_top ▸ Submodule.mem_top
      obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hw
      rw [sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by
        rw [smul_dotProduct]
        refine Fin.lastCases ?_ (fun r => ?_) i
        · simp only [Fin.snoc_last]; rw [hvy, smul_zero]
        · simp only [Fin.snoc_castSucc]; have hr : dotProduct (f r) v = 0 := hvf r; rw [hr, smul_zero]
    exact funext fun l => by
      have h1 := hdot_all (Pi.single l 1)
      simp only [dotProduct] at h1
      rw [Finset.sum_eq_single l] at h1
      · simpa using h1
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hm'; exact absurd (Finset.mem_univ l) hm'

/-- Dual orthogonal codim-2 pair for ANY nonzero `x, y ∈ K^b` with `x · y = 0` (`2 ≤ b`):
constructs `E_X, E_Y ∈ K^{(b-2) × b}` with `E_X * E_Yᵀ = 1`, `E_X *ᵥ y = 0`, `E_Y *ᵥ x = 0`,
and such that `span(E_X) ⊔ span{x} = y^⊥` and `span(E_Y) ⊔ span{y} = x^⊥`. -/
private lemma exists_orth_complement_dual_pair {K : Type*} [Field K] {b : ℕ} (hb : 2 ≤ b)
    (x y : Fin b → K) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : dotProduct x y = 0) :
    ∃ (EX EY : Matrix (Fin (b - 2)) (Fin b) K),
      EX * EYᵀ = 1 ∧
      (∀ r : Fin (b - 2), dotProduct (EX r) y = 0) ∧
      (∀ s : Fin (b - 2), dotProduct (EY s) x = 0) ∧
      (∀ u : Fin b → K, (∀ r : Fin (b - 2), dotProduct (EX r) u = 0) → dotProduct x u = 0 →
        u ∈ Submodule.span K ({y} : Set (Fin b → K))) ∧
      (∀ v : Fin b → K, (∀ s : Fin (b - 2), dotProduct (EY s) v = 0) → dotProduct y v = 0 →
        v ∈ Submodule.span K ({x} : Set (Fin b → K))) := by
  classical
  -- Unify Case I (`y = λ x`) and Case II (`x, y` LI) by finding `u_x, u_y` with `x · u_x = 1`, `y · u_y = 1`,
  -- `W_X = ker(dotLin ![y, u_x])` (dim `b - 2`), and dual basis `f` inside `ker(dotLin ![x, u_y])`!
  have hbuild : ∃ (e f : Fin (b - 2) → (Fin b → K)),
      LinearIndependent K e ∧ LinearIndependent K f ∧
      (∀ r, dotProduct (e r) y = 0) ∧ (∀ s, dotProduct (f s) x = 0) ∧
      (∀ s r, dotProduct (e r) (f s) = if r = s then 1 else 0) ∧
      (x ∉ Submodule.span K (Set.range e)) ∧ (y ∉ Submodule.span K (Set.range f)) := by
    by_cases hdep : y ∈ Submodule.span K ({x} : Set (Fin b → K))
    · rcases Submodule.mem_span_singleton.mp hdep with ⟨lam, hlam⟩
      have hlam_ne : lam ≠ 0 := fun h0 => hy (by rw [← hlam, h0, zero_smul])
      have hxx : dotProduct x x = 0 := by
        have := hxy; rw [← hlam, dotProduct_smul, smul_eq_mul] at this
        exact (mul_eq_zero.mp this).resolve_left hlam_ne
      obtain ⟨u0, hu0⟩ := dot_surj_of_li ![x] (li_singleton hx) ![1]
      have hu0_x : dotProduct x u0 = 1 := hu0 0
      have hxu_li : LinearIndependent K ![x, u0] := li_two_of_not_smul hx fun c hc =>
        (one_ne_zero : (1 : K) ≠ 0) (by rw [← hu0_x, hc, dotProduct_smul, hxx, smul_zero])
      let W : Submodule K (Fin b → K) := LinearMap.ker (dotLin ![x, u0])
      have hW_dim : finrank K W = b - 2 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin ![x, u0])
        have hsurj : Function.Surjective (dotLin ![x, u0]) := fun z => by
          obtain ⟨v, hv⟩ := dot_surj_of_li ![x, u0] hxu_li z; exact ⟨v, funext hv⟩
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
        dsimp only [W]; omega
      let BW := (Module.finBasis K W).reindex (finCongr hW_dim)
      let e : Fin (b - 2) → (Fin b → K) := fun r => (BW r).1
      have he_li : LinearIndependent K e := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        exact Fintype.linearIndependent_iff.mp BW.linearIndependent g (Subtype.ext (by simpa [e] using hg))
      have he_x : ∀ r, dotProduct (e r) x = 0 := fun r => by rw [dotProduct_comm]; exact congrFun (BW r).2 0
      have he_u : ∀ r, dotProduct (e r) u0 = 0 := fun r => by rw [dotProduct_comm]; exact congrFun (BW r).2 1
      have he_y : ∀ r, dotProduct (e r) y = 0 := fun r => by rw [← hlam, dotProduct_smul, he_x r, smul_zero]
      have hx_not : x ∉ Submodule.span K (Set.range e) := fun hm' => by
        obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm'
        apply (one_ne_zero : (1 : K) ≠ 0); rw [← hu0_x, ← hg, sum_dotProduct]
        exact Finset.sum_eq_zero fun r _ => by rw [smul_dotProduct, he_u r, smul_zero]
      have hli1 := li_snoc_of_not_mem_span he_li hx_not
      have hu_not : u0 ∉ Submodule.span K (Set.range (Fin.snoc e x)) := fun hm' => by
        obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm'
        apply (one_ne_zero : (1 : K) ≠ 0)
        rw [← hu0_x, dotProduct_comm, ← hg, sum_dotProduct, Fin.sum_univ_castSucc]
        let v : Fin (b - 2 + 1) → (Fin b → K) := Fin.snoc e x
        have hA : ∑ r : Fin (b - 2), (g r.castSucc • v r.castSucc) ⬝ᵥ x = 0 :=
          Finset.sum_eq_zero fun r _ => by simp only [v, Fin.snoc_castSucc, smul_dotProduct, he_x r, smul_zero]
        have hB : (g (Fin.last (b - 2)) • v (Fin.last (b - 2))) ⬝ᵥ x = 0 := by
          simp only [v, Fin.snoc_last, smul_dotProduct, hxx, smul_zero]
        change (∑ r : Fin (b - 2), (g r.castSucc • v r.castSucc) ⬝ᵥ x) +
          (g (Fin.last (b - 2)) • v (Fin.last (b - 2))) ⬝ᵥ x = 0
        rw [hA, hB, add_zero]
      have hli_all := li_snoc_of_not_mem_span hli1 hu_not
      have hf_ex : ∀ s : Fin (b - 2), ∃ f : Fin b → K,
          dotProduct f x = 0 ∧ dotProduct f u0 = 0 ∧
          ∀ r : Fin (b - 2), dotProduct (e r) f = if r = s then 1 else 0 := fun s => by
        obtain ⟨f, hf⟩ := dot_surj_of_li _ hli_all (Fin.snoc (Fin.snoc (fun r => if r = s then 1 else 0) 0) 0)
        refine ⟨f, ?_, ?_, fun r => ?_⟩
        · rw [dotProduct_comm]; simpa [Fin.snoc_castSucc, Fin.snoc_last] using hf (Fin.last (b - 2)).castSucc
        · rw [dotProduct_comm]; simpa [Fin.snoc_last] using hf (Fin.last (b - 2 + 1))
        · simpa [Fin.snoc_castSucc] using hf r.castSucc.castSucc
      choose f hf_x hf_u hf_e using hf_ex
      have hf_li : LinearIndependent K f := by
        rw [Fintype.linearIndependent_iff]; intro g hg s
        have h0 : dotProduct (e s) (∑ r : Fin (b - 2), g r • f r) = 0 := by rw [hg, dotProduct_zero]
        rw [dotProduct_sum, Finset.sum_eq_single s] at h0
        · rw [dotProduct_smul, hf_e s s] at h0; simpa using h0
        · intro r _ hr; rw [dotProduct_smul, hf_e r s]; simp [Ne.symm hr]
        · intro hm'; exact absurd (Finset.mem_univ s) hm'
      have hy_not : y ∉ Submodule.span K (Set.range f) := fun hm' => by
        obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm'
        have hu0_y : dotProduct y u0 = lam := by rw [← hlam, smul_dotProduct, hu0_x, smul_eq_mul, mul_one]
        apply hlam_ne; rw [← hu0_y, ← hg, sum_dotProduct]
        exact Finset.sum_eq_zero fun s _ => by rw [smul_dotProduct, hf_u s, smul_zero]
      exact ⟨e, f, he_li, hf_li, he_y, hf_x, hf_e, hx_not, hy_not⟩
    · have hxy_li : LinearIndependent K ![x, y] :=
        li_two_of_not_smul hx fun c hc => hdep (Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)
      obtain ⟨ux, hux⟩ := dot_surj_of_li ![x, y] hxy_li ![1, 0]
      obtain ⟨uy, huy⟩ := dot_surj_of_li ![x, y] hxy_li ![0, 1]
      have hux_x : dotProduct x ux = 1 := hux 0
      have hux_y : dotProduct y ux = 0 := hux 1
      have huy_y : dotProduct y uy = 1 := huy 1
      have hyux_li : LinearIndependent K ![y, ux] := li_two_of_not_smul hy fun c hc =>
        (one_ne_zero : (1 : K) ≠ 0) (by rw [← hux_x, hc, dotProduct_smul, hxy, smul_zero])
      let Wx : Submodule K (Fin b → K) := LinearMap.ker (dotLin ![y, ux])
      have hWx_dim : finrank K Wx = b - 2 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin ![y, ux])
        have hsurj : Function.Surjective (dotLin ![y, ux]) := fun z => by
          obtain ⟨v, hv⟩ := dot_surj_of_li ![y, ux] hyux_li z; exact ⟨v, funext hv⟩
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
        dsimp only [Wx]; omega
      let BW := (Module.finBasis K Wx).reindex (finCongr hWx_dim)
      let e : Fin (b - 2) → (Fin b → K) := fun r => (BW r).1
      have he_li : LinearIndependent K e := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        exact Fintype.linearIndependent_iff.mp BW.linearIndependent g (Subtype.ext (by simpa [e] using hg))
      have he_y : ∀ r, dotProduct (e r) y = 0 := fun r => by rw [dotProduct_comm]; exact congrFun (BW r).2 0
      have he_ux : ∀ r, dotProduct (e r) ux = 0 := fun r => by rw [dotProduct_comm]; exact congrFun (BW r).2 1
      have hx_not : x ∉ Submodule.span K (Set.range e) := fun hm' => by
        obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm'
        apply (one_ne_zero : (1 : K) ≠ 0); rw [← hux_x, ← hg, sum_dotProduct]
        exact Finset.sum_eq_zero fun r _ => by rw [smul_dotProduct, he_ux r, smul_zero]
      have hli1 := li_snoc_of_not_mem_span he_li hx_not
      have huy_not : uy ∉ Submodule.span K (Set.range (Fin.snoc e x)) := fun hm' => by
        obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm'
        apply (one_ne_zero : (1 : K) ≠ 0)
        rw [← huy_y, dotProduct_comm, ← hg, sum_dotProduct, Fin.sum_univ_castSucc]
        let v : Fin (b - 2 + 1) → (Fin b → K) := Fin.snoc e x
        have hA : ∑ r : Fin (b - 2), (g r.castSucc • v r.castSucc) ⬝ᵥ y = 0 :=
          Finset.sum_eq_zero fun r _ => by simp only [v, Fin.snoc_castSucc, smul_dotProduct, he_y r, smul_zero]
        have hB : (g (Fin.last (b - 2)) • v (Fin.last (b - 2))) ⬝ᵥ y = 0 := by
          simp only [v, Fin.snoc_last, smul_dotProduct, hxy, smul_zero]
        change (∑ r : Fin (b - 2), (g r.castSucc • v r.castSucc) ⬝ᵥ y) +
          (g (Fin.last (b - 2)) • v (Fin.last (b - 2))) ⬝ᵥ y = 0
        rw [hA, hB, add_zero]
      have hli_all := li_snoc_of_not_mem_span hli1 huy_not
      have hf_ex : ∀ s : Fin (b - 2), ∃ f : Fin b → K,
          dotProduct f x = 0 ∧ dotProduct f uy = 0 ∧
          ∀ r : Fin (b - 2), dotProduct (e r) f = if r = s then 1 else 0 := fun s => by
        obtain ⟨f, hf⟩ := dot_surj_of_li _ hli_all (Fin.snoc (Fin.snoc (fun r => if r = s then 1 else 0) 0) 0)
        refine ⟨f, ?_, ?_, fun r => ?_⟩
        · rw [dotProduct_comm]; simpa [Fin.snoc_castSucc, Fin.snoc_last] using hf (Fin.last (b - 2)).castSucc
        · rw [dotProduct_comm]; simpa [Fin.snoc_last] using hf (Fin.last (b - 2 + 1))
        · simpa [Fin.snoc_castSucc] using hf r.castSucc.castSucc
      choose f hf_x hf_uy hf_e using hf_ex
      have hf_li : LinearIndependent K f := by
        rw [Fintype.linearIndependent_iff]; intro g hg s
        have h0 : dotProduct (e s) (∑ r : Fin (b - 2), g r • f r) = 0 := by rw [hg, dotProduct_zero]
        rw [dotProduct_sum, Finset.sum_eq_single s] at h0
        · rw [dotProduct_smul, hf_e s s] at h0; simpa using h0
        · intro r _ hr; rw [dotProduct_smul, hf_e r s]; simp [Ne.symm hr]
        · intro hm'; exact absurd (Finset.mem_univ s) hm'
      have hy_not : y ∉ Submodule.span K (Set.range f) := fun hm' => by
        obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm'
        apply (one_ne_zero : (1 : K) ≠ 0); rw [← huy_y, ← hg, sum_dotProduct]
        exact Finset.sum_eq_zero fun s _ => by rw [smul_dotProduct, hf_uy s, smul_zero]
      exact ⟨e, f, he_li, hf_li, he_y, hf_x, hf_e, hx_not, hy_not⟩
  obtain ⟨e, f, he_li, hf_li, he_y, hf_x, hf_e, hx_not, hy_not⟩ := hbuild
  let EX : Matrix (Fin (b - 2)) (Fin b) K := Matrix.of fun r l => e r l
  let EY : Matrix (Fin (b - 2)) (Fin b) K := Matrix.of fun s l => f s l
  refine ⟨EX, EY, ?_, he_y, hf_x, ?_, ?_⟩
  · ext r s; simp only [EX, EY, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    exact hf_e s r
  · intro u hu hxu
    have hli_ex : LinearIndependent K (Fin.snoc e x) := li_snoc_of_not_mem_span he_li hx_not
    let K1 : Submodule K (Fin b → K) := LinearMap.ker (dotLin (Fin.snoc e x))
    have hK1_dim : finrank K K1 = 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin (Fin.snoc e x))
      have hsurj : Function.Surjective (dotLin (Fin.snoc e x)) := fun z => by
        obtain ⟨v, hv⟩ := dot_surj_of_li _ hli_ex z; exact ⟨v, funext hv⟩
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
      dsimp only [K1]; omega
    have hle : Submodule.span K ({y} : Set (Fin b → K)) ≤ K1 := by
      rw [Submodule.span_singleton_le_iff_mem]; ext i
      refine Fin.lastCases ?_ (fun r => ?_) i
      · simp only [dotLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, Pi.zero_apply]; exact hxy
      · simp only [dotLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Pi.zero_apply]; exact he_y r
    have heq : Submodule.span K ({y} : Set (Fin b → K)) = K1 :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hy, hK1_dim])
    rw [heq]; ext i
    refine Fin.lastCases ?_ (fun r => ?_) i
    · simp only [dotLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, Pi.zero_apply]; exact hxu
    · simp only [dotLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Pi.zero_apply]; exact hu r
  · intro v hv hyv
    have hli_fy : LinearIndependent K (Fin.snoc f y) := li_snoc_of_not_mem_span hf_li hy_not
    let K2 : Submodule K (Fin b → K) := LinearMap.ker (dotLin (Fin.snoc f y))
    have hK2_dim : finrank K K2 = 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin (Fin.snoc f y))
      have hsurj : Function.Surjective (dotLin (Fin.snoc f y)) := fun z => by
        obtain ⟨u, hu⟩ := dot_surj_of_li _ hli_fy z; exact ⟨u, funext hu⟩
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
      dsimp only [K2]; omega
    have hle : Submodule.span K ({x} : Set (Fin b → K)) ≤ K2 := by
      rw [Submodule.span_singleton_le_iff_mem]; ext i
      refine Fin.lastCases ?_ (fun s => ?_) i
      · simp only [dotLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, Pi.zero_apply]; rw [dotProduct_comm]; exact hxy
      · simp only [dotLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Pi.zero_apply]; exact hf_x s
    have heq : Submodule.span K ({x} : Set (Fin b → K)) = K2 :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hx, hK2_dim])
    rw [heq]; ext i
    refine Fin.lastCases ?_ (fun s => ?_) i
    · simp only [dotLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, Pi.zero_apply]; exact hyv
    · simp only [dotLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Pi.zero_apply]; exact hv s

/-- One-side-zero subcase of `rank(T) = m - 1` (`p_X = 0`, `k_bot ≥ 1`): solves `D = diag(I_{m-1}, 0_1)`
with `x = 0`, `y ∈ L_y \ H₁`, and `(X_1, Y_1) ∈ (y^⊥)^{m-1} × (K^b)^{m-1}`! -/
private lemma matmul_rank_m_sub_1_one_side_zero {K : Type*} [Field K] {m d q_top k_bot : ℕ}
    (hm : 4 ≤ m) (hd : 1 ≤ d) (hk_pos : 1 ≤ k_bot) (hqk : q_top + k_bot = d + 3)
    (U1 V1 : Fin q_top → Matrix (Fin (m - 1)) (Fin (m + d)) K)
    (_a_top b_top : Fin q_top → (Fin (m + d) → K)) (c_top : Fin q_top → K)
    (b_bot : Fin k_bot → (Fin (m + d) → K)) (c_bot : Fin k_bot → K)
    (hli_top : LinearIndependent K (fun i : Fin q_top => (U1 i, V1 i)))
    (hli_bot : LinearIndependent K b_bot) :
    ∃ (X1 Y1 : Matrix (Fin (m - 1)) (Fin (m + d)) K) (y : Fin (m + d) → K),
      X1 * Y1ᵀ = 1 ∧
      (∀ i : Fin (m - 1), dotProduct (X1 i) y = 0) ∧
      (∀ i : Fin q_top, matDot (U1 i) X1 + matDot (V1 i) Y1 + dotProduct (b_top i) y = c_top i) ∧
      (∀ j : Fin k_bot, dotProduct (b_bot j) y = c_bot j) := by
  classical
  let b := m + d
  let r₀ := m - 1
  -- Build hitting subspace `H₁` for `span(U1)` (`dim H₁ ≤ q_top`).
  let SU1 : Submodule K (Matrix (Fin r₀) (Fin b) K) := Submodule.span K (Set.range U1)
  have hSU1_le : finrank K SU1 ≤ q_top := by
    let φ : (Fin q_top → K) →ₗ[K] Matrix (Fin r₀) (Fin b) K :=
      { toFun := fun g => ∑ i, g i • U1 i
        map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
    have hrg : LinearMap.range φ = SU1 := by
      ext M; simp only [LinearMap.mem_range, φ, LinearMap.coe_mk, AddHom.coe_mk, SU1,
        Submodule.mem_span_range_iff_exists_fun]
    rw [← hrg]; have h := LinearMap.finrank_range_le φ; simpa using h
  obtain ⟨H₁, hH₁_dim, hH₁_hit⟩ := Track20.row_filtration_hitting_subspace SU1
  -- Pick `y ∈ L_y \ H₁` (`dim ker(dotLin b_bot) = b - k_bot ≥ q_top + 1 > dim H₁`).
  obtain ⟨y_base, hy_base⟩ := dot_surj_of_li b_bot hli_bot c_bot
  let Ky : Submodule K (Fin b → K) := LinearMap.ker (dotLin b_bot)
  have hKy_dim : finrank K Ky = b - k_bot := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin b_bot)
    have hsurj : Function.Surjective (dotLin b_bot) := fun z => by
      obtain ⟨v, hv⟩ := dot_surj_of_li b_bot hli_bot z; exact ⟨v, funext hv⟩
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    dsimp only [Ky, b] at hrn ⊢; omega
  obtain ⟨dy, hdy_Ky, hdy_not_H₁⟩ : ∃ dy ∈ Ky, dy ∉ H₁ := by
    by_contra hall; push Not at hall
    have h1 : finrank K Ky ≤ finrank K H₁ := Submodule.finrank_mono hall
    rw [hKy_dim] at h1
    have h2 : finrank K H₁ ≤ q_top := hH₁_dim.trans hSU1_le
    have h3 : m + d - k_bot ≤ q_top := h1.trans h2
    omega
  let y : Fin b → K := if y_base ∈ H₁ then y_base + dy else y_base
  have hy_not_H₁ : y ∉ H₁ := by
    change (if y_base ∈ H₁ then y_base + dy else y_base) ∉ H₁
    split_ifs with h
    · intro hm'; exact hdy_not_H₁ (by simpa [add_sub_cancel_left] using H₁.sub_mem hm' h)
    · exact h
  have hy_ne : y ≠ 0 := fun h0 => hy_not_H₁ (h0 ▸ H₁.zero_mem)
  have hy_bot : ∀ j : Fin k_bot, dotProduct (b_bot j) y = c_bot j := fun j => by
    by_cases h : y_base ∈ H₁
    · simp only [y, h, ↓reduceIte, dotProduct_add, hy_base j]
      have h0 : dotProduct (b_bot j) dy = 0 := congrFun hdy_Ky j
      rw [h0, add_zero]
    · simp only [y, h, ↓reduceIte]; exact hy_base j
  -- Decompose `y^⊥` and `K^b` via `exists_hyperplane_dual_pair`!
  obtain ⟨EX, EY, hEXY, hEX_y, hEX_orth, hEY_orth⟩ := exists_hyperplane_dual_pair (by omega : 1 ≤ b) y hy_ne
  -- Parameterize `X1 = X_tilde * EX`, `Y1 = Y_tilde * EY + Matrix.of (fun i l => y_hat i * y l)`.
  -- Check that the `q_top` transformed triples `(U1 i * EXᵀ, V1 i * EYᵀ, V1 i *ᵥ y)` are LI!
  have htriple_li : LinearIndependent K (fun i : Fin q_top =>
      ((U1 i * EXᵀ, V1 i * EYᵀ), V1 i *ᵥ y)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    let Ustar : Matrix (Fin r₀) (Fin b) K := ∑ i : Fin q_top, g i • U1 i
    let Vstar : Matrix (Fin r₀) (Fin b) K := ∑ i : Fin q_top, g i • V1 i
    have hUEX : Ustar * EXᵀ = 0 := by
      have h1 := congrArg (fun p => p.1.1) hg
      simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero] at h1
      simpa [Ustar, Matrix.sum_mul, Matrix.smul_mul] using h1
    have hVEY : Vstar * EYᵀ = 0 := by
      have h1 := congrArg (fun p => p.1.2) hg
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero] at h1
      simpa [Vstar, Matrix.sum_mul, Matrix.smul_mul] using h1
    have hVy : Vstar *ᵥ y = 0 := by
      have h1 := congrArg Prod.snd hg
      simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero] at h1
      simpa [Vstar, Matrix.sum_mulVec, Matrix.smul_mulVec] using h1
    have hV0 : Vstar = 0 := Matrix.ext fun a l => by
      have ha : Vstar a = 0 := hEY_orth (Vstar a)
        (fun r => by
          rw [dotProduct_comm]
          have h := congrFun (congrFun hVEY a) r
          simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h)
        (by
          rw [dotProduct_comm]
          have h := congrFun hVy a
          simpa [Matrix.mulVec, dotProduct] using h)
      exact congrFun ha l
    have hU0 : Ustar = 0 := by
      by_contra hne
      have hU_mem : Ustar ∈ SU1 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨j, hj_ne, hj_H₁⟩ := hH₁_hit Ustar hU_mem hne
      have hj_sp : Ustar j ∈ Submodule.span K ({y} : Set (Fin b → K)) := hEX_orth (Ustar j) fun r => by
        rw [dotProduct_comm]
        have h := congrFun (congrFun hUEX j) r
        simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h
      rcases Submodule.mem_span_singleton.mp hj_sp with ⟨lam, hlam⟩
      have hlam_ne : lam ≠ 0 := fun h0 => hj_ne (by rw [← hlam, h0, zero_smul])
      exact hy_not_H₁ (by
        have h1 : lam⁻¹ • (lam • y) ∈ H₁ := H₁.smul_mem lam⁻¹ (hlam ▸ hj_H₁)
        rwa [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul] at h1)
    exact Fintype.linearIndependent_iff.mp hli_top g (by
      apply Prod.ext
      · simpa [Ustar, Prod.fst_sum, Prod.smul_fst] using hU0
      · simpa [Vstar, Prod.snd_sum, Prod.smul_snd] using hV0)
  -- Row-reduce on the free vector `V1 i *ᵥ y : Fin r₀ → K`!
  obtain ⟨E, s_free, hs_le, hE_free_li, hE_free_zero⟩ := exists_row_reduction_split (K := K) (fun i => V1 i *ᵥ y)
  let U1' : Fin q_top → Matrix (Fin r₀) (Fin b) K := fun i => ∑ s : Fin q_top, E.1 i s • U1 s
  let V1' : Fin q_top → Matrix (Fin r₀) (Fin b) K := fun i => ∑ s : Fin q_top, E.1 i s • V1 s
  let rhs : Fin q_top → K := fun i => ∑ s : Fin q_top, E.1 i s * (c_top s - dotProduct (b_top s) y)
  let q_core := q_top - s_free
  let Ucore : Fin q_core → Matrix (Fin r₀) (Fin (b - 1)) K := fun j => U1' ⟨s_free + j.1, by omega⟩ * EXᵀ
  let Vcore : Fin q_core → Matrix (Fin r₀) (Fin (b - 1)) K := fun j => V1' ⟨s_free + j.1, by omega⟩ * EYᵀ
  have hcore_li : LinearIndependent K (fun j : Fin q_core => (Ucore j, Vcore j)) := by
    have hli_trans := li_of_unit_row_transform E (fun s => ((U1 s * EXᵀ, V1 s * EYᵀ), V1 s *ᵥ y)) htriple_li
    rw [Fintype.linearIndependent_iff]; intro g hg j
    let gfull : Fin q_top → K := fun i => if hi : s_free ≤ i.1 then g ⟨i.1 - s_free, by omega⟩ else 0
    have hsum0 : ∑ i : Fin q_top, gfull i • (∑ s : Fin q_top, E.1 i s • ((U1 s * EXᵀ, V1 s * EYᵀ), V1 s *ᵥ y)) = 0 := by
      apply Prod.ext
      · apply Prod.ext
        · have h1 : ∀ i : Fin q_top, (∑ s : Fin q_top, E.1 i s • (U1 s * EXᵀ)) = U1' i * EXᵀ :=
            fun i => by simp [U1', Matrix.sum_mul, Matrix.smul_mul]
          simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero]
          simp_rw [h1]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin q_top => s_free ≤ i.1)]
          have hA : ∑ i ∈ Finset.univ.filter (fun i : Fin q_top => ¬ s_free ≤ i.1), gfull i • (U1' i * EXᵀ) = 0 :=
            Finset.sum_eq_zero fun i hi => by simp [gfull, (Finset.mem_filter.mp hi).2]
          rw [hA, add_zero]
          have hB : ∑ i ∈ Finset.univ.filter (fun i : Fin q_top => s_free ≤ i.1), gfull i • (U1' i * EXᵀ) =
              ∑ l : Fin q_core, g l • Ucore l := by
            symm; refine Finset.sum_nbij (fun l : Fin q_core => (⟨s_free + l.1, by omega⟩ : Fin q_top))
              (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
              (fun a _ c _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              (fun i hi => ⟨⟨i.1 - s_free, by have h' := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _,
                Fin.ext (by have h' := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
              (fun l _ => by
                have hge : s_free ≤ s_free + l.1 := by omega
                have hsub : s_free + l.1 - s_free = l.1 := by omega
                simp only [gfull, hge, ↓reduceDIte, hsub, Fin.eta, Ucore])
          rw [hB]; simpa [Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst hg
        · have h1 : ∀ i : Fin q_top, (∑ s : Fin q_top, E.1 i s • (V1 s * EYᵀ)) = V1' i * EYᵀ :=
            fun i => by simp [V1', Matrix.sum_mul, Matrix.smul_mul]
          simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero]
          simp_rw [h1]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin q_top => s_free ≤ i.1)]
          have hA : ∑ i ∈ Finset.univ.filter (fun i : Fin q_top => ¬ s_free ≤ i.1), gfull i • (V1' i * EYᵀ) = 0 :=
            Finset.sum_eq_zero fun i hi => by simp [gfull, (Finset.mem_filter.mp hi).2]
          rw [hA, add_zero]
          have hB : ∑ i ∈ Finset.univ.filter (fun i : Fin q_top => s_free ≤ i.1), gfull i • (V1' i * EYᵀ) =
              ∑ l : Fin q_core, g l • Vcore l := by
            symm; refine Finset.sum_nbij (fun l : Fin q_core => (⟨s_free + l.1, by omega⟩ : Fin q_top))
              (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
              (fun a _ c _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              (fun i hi => ⟨⟨i.1 - s_free, by have h' := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _,
                Fin.ext (by have h' := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
              (fun l _ => by
                have hge : s_free ≤ s_free + l.1 := by omega
                have hsub : s_free + l.1 - s_free = l.1 := by omega
                simp only [gfull, hge, ↓reduceDIte, hsub, Fin.eta, Vcore])
          rw [hB]; simpa [Prod.snd_sum, Prod.smul_snd] using congrArg Prod.snd hg
      · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : s_free ≤ i.1
        · rw [hE_free_zero i hi, smul_zero]
        · simp [gfull, hi]
    have h0 := Fintype.linearIndependent_iff.mp hli_trans gfull hsum0 ⟨s_free + j.1, by omega⟩
    have hge : s_free ≤ s_free + j.1 := by omega
    have hsub : s_free + j.1 - s_free = j.1 := by omega
    simpa [gfull, hge, hsub, Fin.eta] using h0
  -- Solve core system (`r₀ = m - 1 ≥ 3`, `b - 1 = r₀ + d > r₀`, `q_core ≤ d + 2 = (b - 1) - r₀ + 2`)!
  obtain ⟨Xt, Yt, hXYt, hcore_eq⟩ := matmul_from_li_constraints_le_b_sub_m_add_2
    (m := r₀) (b := b - 1) (by omega) (by omega) (by omega) Ucore Vcore hcore_li
    (fun j => rhs ⟨s_free + j.1, by omega⟩) 1
  -- Solve free vector `y_hat : Fin r₀ → K` to absorb the first `s_free` rows!
  let freeVecs : Fin s_free → (Fin r₀ → K) := fun i => V1' ⟨i.1, by omega⟩ *ᵥ y
  have hfree_li : LinearIndependent K freeVecs := by
    convert hE_free_li using 1; funext i; simp [freeVecs, V1', Matrix.sum_mulVec, Matrix.smul_mulVec]
  obtain ⟨yhat, hyhat⟩ := dot_surj_of_li freeVecs hfree_li (fun i =>
    rhs ⟨i.1, by omega⟩ - matDot (U1' ⟨i.1, by omega⟩ * EXᵀ) Xt - matDot (V1' ⟨i.1, by omega⟩ * EYᵀ) Yt)
  -- Assemble `X1 = Xt * EX`, `Y1 = Yt * EY + yhat * yᵀ`!
  let X1 : Matrix (Fin r₀) (Fin b) K := Xt * EX
  let Y1 : Matrix (Fin r₀) (Fin b) K := Yt * EY + Matrix.of fun i l => yhat i * y l
  have hX1_y : ∀ i : Fin r₀, dotProduct (X1 i) y = 0 := fun i => by
    have h1 : X1 i = ∑ r : Fin (b - 1), Xt i r • EX r := funext fun l => by
      simp [X1, Matrix.mul_apply, Finset.sum_apply]
    rw [h1, sum_dotProduct]
    exact Finset.sum_eq_zero fun r _ => by rw [smul_dotProduct, hEX_y r, smul_zero]
  have hX1Y1 : X1 * Y1ᵀ = 1 := Matrix.ext fun i j => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    change dotProduct (X1 i) (Y1 j) = (1 : Matrix (Fin r₀) (Fin r₀) K) i j
    have hY1j : Y1 j = (Yt * EY) j + yhat j • y := funext fun l => by simp [Y1]
    rw [hY1j, dotProduct_add, dotProduct_smul, hX1_y i, smul_zero, add_zero]
    have hmul : (X1 * (Yt * EY)ᵀ) i j = (1 : Matrix (Fin r₀) (Fin r₀) K) i j := by
      calc (X1 * (Yt * EY)ᵀ) i j = (Xt * (EX * EYᵀ) * Ytᵀ) i j := by
            simp only [X1, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (Xt * Ytᵀ) i j := by rw [hEXY, Matrix.mul_one]
        _ = (1 : Matrix (Fin r₀) (Fin r₀) K) i j := by rw [hXYt]
    exact hmul
  -- Check all `q_top` transformed constraints, then invert `E`!
  have hdot_mul_right : ∀ (M : Matrix (Fin r₀) (Fin b) K) (A : Matrix (Fin r₀) (Fin (b - 1)) K)
      (P : Matrix (Fin (b - 1)) (Fin b) K), matDot M (A * P) = matDot (M * Pᵀ) A := fun M A P => by
    simp only [matDot, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => by ring
  have hdot_rank1 : ∀ (M : Matrix (Fin r₀) (Fin b) K),
      matDot M (Matrix.of fun i l => yhat i * y l) = dotProduct (M *ᵥ y) yhat := fun M => by
    simp only [matDot, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have htop_eq' : ∀ i : Fin q_top, matDot (U1' i) X1 + matDot (V1' i) Y1 = rhs i := fun i => by
    have h1 : matDot (U1' i) X1 = matDot (U1' i * EXᵀ) Xt := hdot_mul_right _ _ _
    have h2 : matDot (V1' i) Y1 = matDot (V1' i * EYᵀ) Yt + dotProduct (V1' i *ᵥ y) yhat := by
      rw [show Y1 = Yt * EY + Matrix.of fun i l => yhat i * y l from rfl, matDot_add_right,
        hdot_mul_right, hdot_rank1]
    rw [h1, h2]
    by_cases hi : i.1 < s_free
    · have h3 := hyhat ⟨i.1, hi⟩
      have hidx : (⟨i.1, by omega⟩ : Fin q_top) = i := Fin.ext rfl
      simp only [freeVecs, hidx] at h3; rw [h3]; ring
    · have hv0 : V1' i *ᵥ y = 0 := by
        simpa [V1', Matrix.sum_mulVec, Matrix.smul_mulVec] using hE_free_zero i (by omega)
      rw [hv0, zero_dotProduct, add_zero]
      have h3 := hcore_eq ⟨i.1 - s_free, by omega⟩
      have hidx : (⟨s_free + (i.1 - s_free), by omega⟩ : Fin q_top) = i := Fin.ext (by dsimp; omega)
      simpa [Ucore, Vcore, hidx] using h3
  have htop_orig := eq_of_unit_row_transform_eq E
    (fun s => matDot (U1 s) X1 + matDot (V1 s) Y1) (fun s => c_top s - dotProduct (b_top s) y) fun i => by
    have hlhs : ∑ s : Fin q_top, E.1 i s * (matDot (U1 s) X1 + matDot (V1 s) Y1) =
        matDot (U1' i) X1 + matDot (V1' i) Y1 := by
      simp only [U1', V1', matDot, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hlhs]; exact htop_eq' i
  exact ⟨X1, Y1, y, hX1Y1, hX1_y, fun i => (by rw [htop_orig i]; ring), hy_bot⟩

/-- Unconditional `rank(T) = m - 1` surjectivity theorem (`4 ≤ m`, `1 ≤ d`, `b = m + d`, codim `d + 3`,
EVERY field `K` including `𝔽₂`)! -/
private lemma matmul_rank_m_sub_1_codim_b_sub_m_add_3 {K : Type*} [Field K] {m d : ℕ}
    (hm : 4 ≤ m) (hd : 1 ≤ d)
    (U V : Fin (d + 3) → Matrix (Fin m) (Fin (m + d)) K) (c : Fin (d + 3) → K)
    (hli : LinearIndependent K (fun r : Fin (d + 3) => (U r, V r)))
    (T : Matrix (Fin m) (Fin m) K) (hker1 : finrank K (LinearMap.ker T.mulVecLin) = 1) :
    ∃ X Y : Matrix (Fin m) (Fin (m + d)) K, X * Yᵀ = T ∧
      ∀ r : Fin (d + 3), matDot (U r) X + matDot (V r) Y = c r := by
  classical
  let b := m + d
  let r₀ := m - 1
  -- Step 1: Diagonalize `L * T * Rᵀ = D = diag(I_{m-1}, 0_1)`!
  obtain ⟨L, R, hLTR⟩ := exists_diag_normal_form T
  have hrg_eq : finrank K (LinearMap.range T.mulVecLin) = r₀ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
    rw [Module.finrank_fin_fun] at hrn; dsimp only [r₀]; omega
  rw [hrg_eq] at hLTR
  let D : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => if i = j ∧ i.1 < r₀ then 1 else 0
  have hD_eq : L.1 * T * R.1ᵀ = D := hLTR
  -- Transform `(U, V)` by `(L⁻¹, R⁻¹)` so solving `X' * Y'ᵀ = D` gives `X = L⁻¹ X', Y = R⁻¹ Y'`!
  let Ut : Fin (d + 3) → Matrix (Fin m) (Fin b) K := fun r => (L⁻¹).1ᵀ * U r
  let Vt : Fin (d + 3) → Matrix (Fin m) (Fin b) K := fun r => (R⁻¹).1ᵀ * V r
  have hli_t : LinearIndependent K (fun r : Fin (d + 3) => (Ut r, Vt r)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    refine Fintype.linearIndependent_iff.mp hli g (Prod.ext ?_ ?_)
    · have h1 : (L⁻¹).1ᵀ * (∑ r : Fin (d + 3), g r • U r) = 0 := by
        simpa [Ut, Matrix.mul_sum, Matrix.mul_smul, Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst hg
      have h2 := congrArg (L.1ᵀ * ·) h1
      have hinv : L.1ᵀ * (L⁻¹).1ᵀ = 1 := by rw [← Matrix.transpose_mul, L.inv_mul, Matrix.transpose_one]
      rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.mul_zero] at h2
      simpa [Prod.fst_sum, Prod.smul_fst] using h2
    · have h1 : (R⁻¹).1ᵀ * (∑ r : Fin (d + 3), g r • V r) = 0 := by
        simpa [Vt, Matrix.mul_sum, Matrix.mul_smul, Prod.snd_sum, Prod.smul_snd] using congrArg Prod.snd hg
      have h2 := congrArg (R.1ᵀ * ·) h1
      have hinv : R.1ᵀ * (R⁻¹).1ᵀ = 1 := by rw [← Matrix.transpose_mul, R.inv_mul, Matrix.transpose_one]
      rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.mul_zero] at h2
      simpa [Prod.snd_sum, Prod.smul_snd] using h2
  suffices hD_sol : ∃ X' Y' : Matrix (Fin m) (Fin b) K, X' * Y'ᵀ = D ∧
      ∀ r : Fin (d + 3), matDot (Ut r) X' + matDot (Vt r) Y' = c r by
    obtain ⟨X', Y', hXY', hcon'⟩ := hD_sol
    refine ⟨(L⁻¹).1 * X', (R⁻¹).1 * Y', ?_, fun r => ?_⟩
    · calc (L⁻¹).1 * X' * ((R⁻¹).1 * Y')ᵀ
          = (L⁻¹).1 * (X' * Y'ᵀ) * (R⁻¹).1ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (L⁻¹).1 * (L.1 * T * R.1ᵀ) * (R⁻¹).1ᵀ := by rw [hXY', ← hD_eq]
        _ = ((L⁻¹).1 * L.1) * T * (R.1ᵀ * (R⁻¹).1ᵀ) := by simp only [Matrix.mul_assoc]
        _ = T := by
            have hL : (L⁻¹).1 * L.1 = 1 := L.inv_mul
            have hR : R.1ᵀ * (R⁻¹).1ᵀ = 1 := by rw [← Matrix.transpose_mul, R.inv_mul, Matrix.transpose_one]
            rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
    · have hmul_left : ∀ (A : Matrix (Fin m) (Fin m) K) (U' X'' : Matrix (Fin m) (Fin b) K),
          matDot U' (A * X'') = matDot (Aᵀ * U') X'' := fun A U' X'' => by
        simp only [matDot, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        calc ∑ j : Fin m, ∑ l : Fin b, ∑ i : Fin m, U' j l * (A j i * X'' i l)
            = ∑ j : Fin m, ∑ i : Fin m, ∑ l : Fin b, A j i * U' j l * X'' i l :=
              Finset.sum_congr rfl fun j _ => by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin b, A j i * U' j l * X'' i l := Finset.sum_comm
          _ = ∑ i : Fin m, ∑ l : Fin b, ∑ j : Fin m, A j i * U' j l * X'' i l :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hmul_left (L⁻¹).1 (U r) X', hmul_left (R⁻¹).1 (V r) Y']; exact hcon' r
  -- Step 2: Split each `(Ut r, Vt r)` into top `r₀ = m - 1` rows and bottom row `m - 1`!
  let topU : Fin (d + 3) → Matrix (Fin r₀) (Fin b) K := fun r => Matrix.of fun i l => Ut r ⟨i.1, by omega⟩ l
  let topV : Fin (d + 3) → Matrix (Fin r₀) (Fin b) K := fun r => Matrix.of fun i l => Vt r ⟨i.1, by omega⟩ l
  let botA : Fin (d + 3) → (Fin b → K) := fun r => Ut r ⟨r₀, by omega⟩
  let botB : Fin (d + 3) → (Fin b → K) := fun r => Vt r ⟨r₀, by omega⟩
  -- Helper: assemble `(X, Y)` from `(X1, Y1, x, y)` and verify `X * Yᵀ = D` and `matDot` decomposition!
  have hassemble : ∀ (X1 Y1 : Matrix (Fin r₀) (Fin b) K) (x y : Fin b → K),
      X1 * Y1ᵀ = 1 →
      (∀ i : Fin r₀, dotProduct (X1 i) y = 0) →
      (∀ j : Fin r₀, dotProduct x (Y1 j) = 0) →
      dotProduct x y = 0 →
      ∃ X Y : Matrix (Fin m) (Fin b) K, X * Yᵀ = D ∧
        ∀ r : Fin (d + 3), matDot (Ut r) X + matDot (Vt r) Y =
          matDot (topU r) X1 + matDot (topV r) Y1 + dotProduct (botA r) x + dotProduct (botB r) y :=
    fun X1 Y1 x y h1 hXy hxY hxy => by
      let X : Matrix (Fin m) (Fin b) K := Matrix.of fun i l => if hi : i.1 < r₀ then X1 ⟨i.1, hi⟩ l else x l
      let Y : Matrix (Fin m) (Fin b) K := Matrix.of fun j l => if hj : j.1 < r₀ then Y1 ⟨j.1, hj⟩ l else y l
      refine ⟨X, Y, Matrix.ext fun i j => ?_, fun r => ?_⟩
      · simp only [Matrix.mul_apply, Matrix.transpose_apply]
        change dotProduct (X i) (Y j) = D i j
        by_cases hi : i.1 < r₀ <;> by_cases hj : j.1 < r₀
        · have hXi : X i = X1 ⟨i.1, hi⟩ := funext fun l => by simp [X, hi]
          have hYj : Y j = Y1 ⟨j.1, hj⟩ := funext fun l => by simp [Y, hj]
          rw [hXi, hYj]
          have h := congrFun (congrFun h1 ⟨i.1, hi⟩) ⟨j.1, hj⟩
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
          change dotProduct (X1 ⟨i.1, hi⟩) (Y1 ⟨j.1, hj⟩) = _ at h
          rw [h]; simp only [D, Matrix.of_apply, hi, and_true]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (⟨i.1, hi⟩ : Fin r₀) ≠ ⟨j.1, hj⟩ := fun h' => hij (Fin.ext (congrArg (Fin.val : Fin r₀ → ℕ) h'))
            simp [hij, hne]
        · have hXi : X i = X1 ⟨i.1, hi⟩ := funext fun l => by simp [X, hi]
          have hYj : Y j = y := funext fun l => by simp [Y, hj]
          rw [hXi, hYj, hXy]; simp only [D, Matrix.of_apply]; split_ifs with h
          · exfalso; exact hj (h.1 ▸ h.2)
          · rfl
        · have hXi : X i = x := funext fun l => by simp [X, hi]
          have hYj : Y j = Y1 ⟨j.1, hj⟩ := funext fun l => by simp [Y, hj]
          rw [hXi, hYj, hxY]; simp only [D, Matrix.of_apply, hi, and_false, ↓reduceIte]
        · have hXi : X i = x := funext fun l => by simp [X, hi]
          have hYj : Y j = y := funext fun l => by simp [Y, hj]
          rw [hXi, hYj, hxy]; simp only [D, Matrix.of_apply, hi, and_false, ↓reduceIte]
      · have hsplit_mat : ∀ (M : Matrix (Fin m) (Fin b) K) (A1 : Matrix (Fin r₀) (Fin b) K) (v : Fin b → K),
            matDot M (Matrix.of fun i l => if hi : i.1 < r₀ then A1 ⟨i.1, hi⟩ l else v l) =
            matDot (Matrix.of fun i l => M ⟨i.1, by omega⟩ l) A1 + dotProduct (M ⟨r₀, by omega⟩) v := fun M A1 v => by
          simp only [matDot, dotProduct, Matrix.of_apply]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.1 < r₀)]
          congr 1
          · symm
            refine Finset.sum_nbij (fun i : Fin r₀ => (⟨i.1, by omega⟩ : Fin m))
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
              (fun a _ c _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun i _ => Finset.sum_congr rfl fun l _ => by simp only [i.isLt, ↓reduceDIte, Fin.eta])
          · rw [Finset.sum_eq_single (⟨r₀, by omega⟩ : Fin m)]
            · exact Finset.sum_congr rfl fun l _ => by simp
            · intro i hi hne; exfalso; have hge : ¬ i.1 < r₀ := (Finset.mem_filter.mp hi).2
              exact hne (Fin.ext (by dsimp; omega))
            · intro hm'; exfalso; exact hm' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        rw [hsplit_mat (Ut r) X1 x, hsplit_mat (Vt r) Y1 y]
        change matDot (topU r) X1 + dotProduct (botA r) x + (matDot (topV r) Y1 + dotProduct (botB r) y) = _
        ring
  -- Step 3: Row-reduce `(Ut, Vt)` on the top `r₀` rows `(topU, topV)`!
  obtain ⟨E1, q_top, hq_le, hE1_top_li, hE1_top_zero⟩ := exists_row_reduction_split (K := K) (fun r => (topU r, topV r))
  let U1_all : Fin (d + 3) → Matrix (Fin r₀) (Fin b) K := fun r => ∑ s, E1.1 r s • topU s
  let V1_all : Fin (d + 3) → Matrix (Fin r₀) (Fin b) K := fun r => ∑ s, E1.1 r s • topV s
  let a_all : Fin (d + 3) → (Fin b → K) := fun r => ∑ s, E1.1 r s • botA s
  let b_all : Fin (d + 3) → (Fin b → K) := fun r => ∑ s, E1.1 r s • botB s
  let c1 : Fin (d + 3) → K := fun r => ∑ s, E1.1 r s * c s
  have htop_zero_UV : ∀ r : Fin (d + 3), q_top ≤ r.1 → U1_all r = 0 ∧ V1_all r = 0 := fun r hr => by
    have h := hE1_top_zero r hr
    exact ⟨by simpa [U1_all, Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst h,
           by simpa [V1_all, Prod.snd_sum, Prod.smul_snd] using congrArg Prod.snd h⟩
  -- Helper: reducing `(X1, Y1, x, y)` equations to the E1-transformed system!
  have hreduce_E1 : ∀ (X1 Y1 : Matrix (Fin r₀) (Fin b) K) (x y : Fin b → K),
      (∀ r : Fin (d + 3), matDot (U1_all r) X1 + matDot (V1_all r) Y1 +
        dotProduct (a_all r) x + dotProduct (b_all r) y = c1 r) →
      (∀ r : Fin (d + 3), matDot (topU r) X1 + matDot (topV r) Y1 +
        dotProduct (botA r) x + dotProduct (botB r) y = c r) := fun X1 Y1 x y h =>
    eq_of_unit_row_transform_eq E1
      (fun s => matDot (topU s) X1 + matDot (topV s) Y1 + dotProduct (botA s) x + dotProduct (botB s) y) c fun r => by
      have hlhs : ∑ s : Fin (d + 3), E1.1 r s * (matDot (topU s) X1 + matDot (topV s) Y1 +
            dotProduct (botA s) x + dotProduct (botB s) y) =
          matDot (U1_all r) X1 + matDot (V1_all r) Y1 + dotProduct (a_all r) x + dotProduct (b_all r) y := by
        simp only [U1_all, V1_all, a_all, b_all, matDot, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · congr 1
          · congr 1
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by ring
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by ring
          · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by ring
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by ring
      rw [hlhs]; exact h r
  let k_bot := d + 3 - q_top
  let U1_top : Fin q_top → Matrix (Fin r₀) (Fin b) K := fun i => U1_all ⟨i.1, by omega⟩
  let V1_top : Fin q_top → Matrix (Fin r₀) (Fin b) K := fun i => V1_all ⟨i.1, by omega⟩
  have htop_li : LinearIndependent K (fun i : Fin q_top => (U1_top i, V1_top i)) := by
    convert hE1_top_li using 1; funext i
    apply Prod.ext <;> simp [U1_top, V1_top, U1_all, V1_all, Prod.fst_sum, Prod.snd_sum]
  -- Case `k_bot = 0`: set `x = 0, y = 0` and solve on `(r₀, b)` via Track 37!
  by_cases hk0 : k_bot = 0
  · have hq_eq : q_top = d + 3 := by omega
    obtain ⟨X1, Y1, hXY1, htop_eq⟩ := matmul_from_li_constraints_le_b_sub_m_add_2
      (m := r₀) (b := b) (by omega) (by omega) (by omega) U1_top V1_top htop_li (fun i => c1 ⟨i.1, by omega⟩) 1
    obtain ⟨X, Y, hXY, hdot⟩ := hassemble X1 Y1 0 0 hXY1 (fun _ => dotProduct_zero _) (fun _ => zero_dotProduct _) (dotProduct_zero _)
    refine ⟨X, Y, hXY, fun r => ?_⟩
    rw [hdot r]
    exact hreduce_E1 X1 Y1 0 0 (fun r' => by
      simp only [dotProduct_zero, add_zero]
      have h := htop_eq ⟨r'.1, by omega⟩
      simpa [U1_top, V1_top] using h) r
  · -- Case `k_bot ≥ 1`: pure-bottom pairs `(a_bot j, b_bot j)` are LI!
    have hk_pos : 1 ≤ k_bot := by omega
    let a_bot0 : Fin k_bot → (Fin b → K) := fun j => a_all ⟨q_top + j.1, by omega⟩
    let b_bot0 : Fin k_bot → (Fin b → K) := fun j => b_all ⟨q_top + j.1, by omega⟩
    have hbot0_li : LinearIndependent K (fun j : Fin k_bot => (a_bot0 j, b_bot0 j)) := by
      have hli_E1 := li_of_unit_row_transform E1 (fun s => (Ut s, Vt s)) hli_t
      rw [Fintype.linearIndependent_iff]; intro g hg j
      let gfull : Fin (d + 3) → K := fun r => if hr : q_top ≤ r.1 then g ⟨r.1 - q_top, by omega⟩ else 0
      have hsum0 : ∑ r : Fin (d + 3), gfull r • (∑ s, E1.1 r s • (Ut s, Vt s)) = 0 := by
        apply Prod.ext
        · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero]
          exact Matrix.ext fun i l => by
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
            by_cases hi : i.1 < r₀
            · exact Finset.sum_eq_zero fun r _ => by
                by_cases hr : q_top ≤ r.1
                · have h0 := congrFun (congrFun (htop_zero_UV r hr).1 ⟨i.1, hi⟩) l
                  simpa [U1_all, topU, Matrix.sum_apply, Matrix.smul_apply] using congrArg (gfull r * ·) h0
                · simp [gfull, hr]
            · have hi_eq : i = ⟨r₀, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi_eq]
              have hA := congrFun (congrArg Prod.fst hg) l
              simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                Pi.zero_apply] at hA
              rw [← hA, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (d + 3) => q_top ≤ r.1)]
              have hz : ∑ r ∈ Finset.univ.filter (fun r : Fin (d + 3) => ¬ q_top ≤ r.1),
                  gfull r * ∑ s, E1.1 r s * Ut s ⟨r₀, by omega⟩ l = 0 :=
                Finset.sum_eq_zero fun r hr => by simp [gfull, (Finset.mem_filter.mp hr).2]
              rw [hz, add_zero]; symm
              refine Finset.sum_nbij (fun j' : Fin k_bot => (⟨q_top + j'.1, by omega⟩ : Fin (d + 3)))
                (fun j' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
                (fun a _ c _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                (fun r hr => ⟨⟨r.1 - q_top, by have h' := (Finset.mem_filter.mp hr).2; omega⟩, Finset.mem_univ _,
                  Fin.ext (by have h' := (Finset.mem_filter.mp hr).2; dsimp; omega)⟩)
                (fun j' _ => by
                  have hge : q_top ≤ q_top + j'.1 := by omega
                  have hsub : q_top + j'.1 - q_top = j'.1 := by omega
                  simp [gfull, hge, hsub, a_bot0, a_all, botA, Finset.sum_apply])
        · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero]
          exact Matrix.ext fun i l => by
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
            by_cases hi : i.1 < r₀
            · exact Finset.sum_eq_zero fun r _ => by
                by_cases hr : q_top ≤ r.1
                · have h0 := congrFun (congrFun (htop_zero_UV r hr).2 ⟨i.1, hi⟩) l
                  simpa [V1_all, topV, Matrix.sum_apply, Matrix.smul_apply] using congrArg (gfull r * ·) h0
                · simp [gfull, hr]
            · have hi_eq : i = ⟨r₀, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hi_eq]
              have hB := congrFun (congrArg Prod.snd hg) l
              simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                Pi.zero_apply] at hB
              rw [← hB, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (d + 3) => q_top ≤ r.1)]
              have hz : ∑ r ∈ Finset.univ.filter (fun r : Fin (d + 3) => ¬ q_top ≤ r.1),
                  gfull r * ∑ s, E1.1 r s * Vt s ⟨r₀, by omega⟩ l = 0 :=
                Finset.sum_eq_zero fun r hr => by simp [gfull, (Finset.mem_filter.mp hr).2]
              rw [hz, add_zero]; symm
              refine Finset.sum_nbij (fun j' : Fin k_bot => (⟨q_top + j'.1, by omega⟩ : Fin (d + 3)))
                (fun j' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
                (fun a _ c _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                (fun r hr => ⟨⟨r.1 - q_top, by have h' := (Finset.mem_filter.mp hr).2; omega⟩, Finset.mem_univ _,
                  Fin.ext (by have h' := (Finset.mem_filter.mp hr).2; dsimp; omega)⟩)
                (fun j' _ => by
                  have hge : q_top ≤ q_top + j'.1 := by omega
                  have hsub : q_top + j'.1 - q_top = j'.1 := by omega
                  simp [gfull, hge, hsub, b_bot0, b_all, botB, Finset.sum_apply])
      have h0 := Fintype.linearIndependent_iff.mp hli_E1 gfull hsum0 ⟨q_top + j.1, by omega⟩
      have hge : q_top ≤ q_top + j.1 := by omega
      have hsub : q_top + j.1 - q_top = j.1 := by omega
      simpa [gfull, hge, hsub, Fin.eta] using h0
    -- Row-reduce the `k_bot` pure-bottom constraints on `b_bot0`: first `t` have LI `b`, last `p_X = k_bot - t` have `b = 0` and LI `a`!
    obtain ⟨E2, t, ht_le, hE2_b_li, hE2_b_zero⟩ := exists_row_reduction_split (K := K) b_bot0
    let a_bot1 : Fin k_bot → (Fin b → K) := fun j => ∑ s : Fin k_bot, E2.1 j s • a_bot0 s
    let b_bot1 : Fin k_bot → (Fin b → K) := fun j => ∑ s : Fin k_bot, E2.1 j s • b_bot0 s
    let c_bot1 : Fin k_bot → K := fun j => ∑ s : Fin k_bot, E2.1 j s * c1 ⟨q_top + s.1, by omega⟩
    have hbot_reduce : ∀ (x y : Fin b → K),
        (∀ j : Fin k_bot, dotProduct (a_bot1 j) x + dotProduct (b_bot1 j) y = c_bot1 j) →
        ∀ j : Fin k_bot, dotProduct (a_bot0 j) x + dotProduct (b_bot0 j) y = c1 ⟨q_top + j.1, by omega⟩ := fun x y h =>
      eq_of_unit_row_transform_eq E2 (fun s => dotProduct (a_bot0 s) x + dotProduct (b_bot0 s) y)
        (fun s => c1 ⟨q_top + s.1, by omega⟩) fun j => by
        have hlhs : ∑ s : Fin k_bot, E2.1 j s * (dotProduct (a_bot0 s) x + dotProduct (b_bot0 s) y) =
            dotProduct (a_bot1 j) x + dotProduct (b_bot1 j) y := by
          simp only [a_bot1, b_bot1, sum_dotProduct, smul_dotProduct, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        rw [hlhs]; exact h j
    let p_X := k_bot - t
    let b_mix : Fin t → (Fin b → K) := fun l => b_bot1 ⟨l.1, by omega⟩
    let a_mix : Fin t → (Fin b → K) := fun l => a_bot1 ⟨l.1, by omega⟩
    let a_pure : Fin p_X → (Fin b → K) := fun s => a_bot1 ⟨t + s.1, by omega⟩
    have hbmix_li : LinearIndependent K b_mix := hE2_b_li
    have hapure_li : LinearIndependent K a_pure := by
      have hli_E2 := li_of_unit_row_transform E2 (fun s => (a_bot0 s, b_bot0 s)) hbot0_li
      rw [Fintype.linearIndependent_iff]; intro g hg s
      let gfull : Fin k_bot → K := fun j => if hj : t ≤ j.1 then g ⟨j.1 - t, by omega⟩ else 0
      have hsum0 : ∑ j : Fin k_bot, gfull j • (∑ u : Fin k_bot, E2.1 j u • (a_bot0 u, b_bot0 u)) = 0 := by
        apply Prod.ext
        · have h1 : ∀ j : Fin k_bot, (∑ u : Fin k_bot, E2.1 j u • (a_bot0 u, b_bot0 u)).1 = a_bot1 j :=
            fun j => by simp [a_bot1, Prod.fst_sum]
          simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, h1]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k_bot => t ≤ j.1)]
          have hA : ∑ j ∈ Finset.univ.filter (fun j : Fin k_bot => ¬ t ≤ j.1), gfull j • a_bot1 j = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [gfull, (Finset.mem_filter.mp hj).2]
          rw [hA, add_zero, ← hg]; symm
          refine Finset.sum_nbij (fun s' : Fin p_X => (⟨t + s'.1, by omega⟩ : Fin k_bot))
            (fun s' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun a _ c _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun j hj => ⟨⟨j.1 - t, by have h' := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _,
              Fin.ext (by have h' := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
            (fun s' _ => by
              have hge : t ≤ t + s'.1 := by omega
              have hsub : t + s'.1 - t = s'.1 := by omega
              simp only [gfull, hge, ↓reduceDIte, hsub, Fin.eta, a_pure])
        · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : t ≤ j.1
          · rw [hE2_b_zero j hj, smul_zero]
          · simp [gfull, hj]
      have h0 := Fintype.linearIndependent_iff.mp hli_E2 gfull hsum0 ⟨t + s.1, by omega⟩
      have hge : t ≤ t + s.1 := by omega
      have hsub : t + s.1 - t = s.1 := by omega
      simpa [gfull, hge, hsub, Fin.eta] using h0
    -- Now branch on `(p_X = 0)`, `(t = 0)`, and `(p_X ≥ 1 ∧ t ≥ 1)`!
    by_cases hp0 : p_X = 0
    · -- Subcase 2a (`p_X = 0`, `t = k_bot ≥ 1`): set `x = 0` and call `matmul_rank_m_sub_1_one_side_zero`!
      have ht_eq : t = k_bot := by omega
      have hbot_b_li : LinearIndependent K b_bot1 := by
        have h := hbmix_li.comp (fun j : Fin k_bot => (⟨j.1, by omega⟩ : Fin t))
          (fun a c h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        have hfun : (b_mix ∘ fun j : Fin k_bot => (⟨j.1, by omega⟩ : Fin t)) = b_bot1 := funext fun j =>
          congrArg b_bot1 (Fin.ext rfl)
        rwa [hfun] at h
      obtain ⟨X1, Y1, y, hXY1, hXy, htop_sol, hbot_sol⟩ := matmul_rank_m_sub_1_one_side_zero hm hd hk_pos (by omega)
        U1_top V1_top (fun i => a_all ⟨i.1, by omega⟩) (fun i => b_all ⟨i.1, by omega⟩) (fun i => c1 ⟨i.1, by omega⟩)
        b_bot1 c_bot1 htop_li hbot_b_li
      obtain ⟨X, Y, hXY, hdot⟩ := hassemble X1 Y1 0 y hXY1 hXy (fun _ => zero_dotProduct _) (zero_dotProduct _)
      refine ⟨X, Y, hXY, fun r => ?_⟩
      rw [hdot r]
      refine hreduce_E1 X1 Y1 0 y (fun r' => ?_) r
      by_cases hr' : r'.1 < q_top
      · simp only [dotProduct_zero, add_zero]
        have h := htop_sol ⟨r'.1, hr'⟩
        simpa [U1_top, V1_top] using h
      · have ⟨hU0, hV0⟩ := htop_zero_UV r' (by omega)
        rw [hU0, hV0, matDot_comm 0, matDot_comm 0]
        simp only [matDot, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
        have hbot_orig := hbot_reduce 0 y (fun j => by rw [dotProduct_zero, zero_add]; exact hbot_sol j) ⟨r'.1 - q_top, by omega⟩
        have hidx : (⟨q_top + (r'.1 - q_top), by omega⟩ : Fin (d + 3)) = r' := Fin.ext (by dsimp; omega)
        simpa [a_bot0, b_bot0, hidx] using hbot_orig
    · by_cases ht0 : t = 0
      · -- Subcase 2b (`t = 0`, `p_X = k_bot ≥ 1`): exact `(X, Y)` swap of Subcase 2a!
        have hp_eq : p_X = k_bot := by omega
        have hbot_a_li : LinearIndependent K a_bot1 := by
          have h := hapure_li.comp (fun j : Fin k_bot => (⟨j.1, by omega⟩ : Fin p_X))
            (fun a c h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          have hfun : (a_pure ∘ fun j : Fin k_bot => (⟨j.1, by omega⟩ : Fin p_X)) = a_bot1 := funext fun j => by
            simp only [Function.comp, a_pure]
            exact congrArg a_bot1 (Fin.ext (by dsimp; omega))
          rwa [hfun] at h
        have htop_swap_li : LinearIndependent K (fun i : Fin q_top => (V1_top i, U1_top i)) := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          refine Fintype.linearIndependent_iff.mp htop_li g (Prod.ext ?_ ?_)
          · simpa [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd] using congrArg Prod.snd hg
          · simpa [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd] using congrArg Prod.fst hg
        obtain ⟨Y1, X1, x, hYX1, hYx, htop_sol, hbot_sol⟩ := matmul_rank_m_sub_1_one_side_zero hm hd hk_pos (by omega)
          V1_top U1_top (fun i => b_all ⟨i.1, by omega⟩) (fun i => a_all ⟨i.1, by omega⟩) (fun i => c1 ⟨i.1, by omega⟩)
          a_bot1 c_bot1 htop_swap_li hbot_a_li
        have hXY1 : X1 * Y1ᵀ = 1 := by
          have h := congrArg Matrix.transpose hYX1
          simpa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using h
        obtain ⟨X, Y, hXY, hdot⟩ := hassemble X1 Y1 x 0 hXY1 (fun _ => dotProduct_zero _)
          (fun j => by rw [dotProduct_comm]; exact hYx j) (dotProduct_zero _)
        refine ⟨X, Y, hXY, fun r => ?_⟩
        rw [hdot r]
        refine hreduce_E1 X1 Y1 x 0 (fun r' => ?_) r
        by_cases hr' : r'.1 < q_top
        · simp only [dotProduct_zero, add_zero]
          have h := htop_sol ⟨r'.1, hr'⟩
          have h1 : matDot (V1_all r') Y1 + matDot (U1_all r') X1 + dotProduct (a_all r') x = c1 r' := by
            simpa [U1_top, V1_top] using h
          rw [add_comm (matDot (U1_all r') X1)]; exact h1
        · have ⟨hU0, hV0⟩ := htop_zero_UV r' (by omega)
          rw [hU0, hV0, matDot_comm 0, matDot_comm 0]
          simp only [matDot, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
          have hbot_orig := hbot_reduce x 0 (fun j => by rw [dotProduct_zero, add_zero]; exact hbot_sol j) ⟨r'.1 - q_top, by omega⟩
          have hidx : (⟨q_top + (r'.1 - q_top), by omega⟩ : Fin (d + 3)) = r' := Fin.ext (by dsimp; omega)
          simpa [a_bot0, b_bot0, hidx] using hbot_orig
      · -- Subcase 2c (`p_X ≥ 1` and `t ≥ 1`, hence `k_bot ≥ 2` and `q_top ≤ d + 1`)!
        have hp_pos : 1 ≤ p_X := by omega
        have ht_pos : 1 ≤ t := by omega
        -- Build `H₁` hitting `S_U := proj_1(S_top)` and `H₂` hitting `S_V0 := { V : (0, V) ∈ S_top }`.
        let S_top : Submodule K (Matrix (Fin r₀) (Fin b) K × Matrix (Fin r₀) (Fin b) K) :=
          Submodule.span K (Set.range (fun i : Fin q_top => (U1_top i, V1_top i)))
        have hStop_dim : finrank K S_top = q_top := by
          rw [finrank_span_eq_card htop_li, Fintype.card_fin]
        let S_U : Submodule K (Matrix (Fin r₀) (Fin b) K) := S_top.map (LinearMap.fst K _ _)
        let S_V0 : Submodule K (Matrix (Fin r₀) (Fin b) K) :=
          { carrier := { V | (0, V) ∈ S_top }
            zero_mem' := S_top.zero_mem
            add_mem' := fun h1 h2 => by simpa using S_top.add_mem h1 h2
            smul_mem' := fun c _ h => by simpa using S_top.smul_mem c h }
        have hSU_SV0_sum : finrank K S_U + finrank K S_V0 = q_top := by
          have hrn := LinearMap.finrank_range_add_finrank_ker ((LinearMap.fst K _ _).comp S_top.subtype)
          have hrg : LinearMap.range ((LinearMap.fst K _ _).comp S_top.subtype) = S_U := by ext M; simp [S_U]
          let eSV : LinearMap.ker ((LinearMap.fst K _ _).comp S_top.subtype) ≃ₗ[K] S_V0 :=
            { toFun := fun p => ⟨p.1.1.2, by
                change (0, p.1.1.2) ∈ S_top
                have hp0 : p.1.1.1 = 0 := p.2
                have hpair : (0, p.1.1.2) = p.1.1 := Prod.ext hp0.symm rfl
                rw [hpair]; exact p.1.2⟩
              invFun := fun V => ⟨⟨(0, V.1), V.2⟩, rfl⟩
              left_inv := fun ⟨⟨⟨u, v⟩, hp⟩, hu⟩ => by apply Subtype.ext; apply Subtype.ext; exact Prod.ext hu.symm rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have hSV0_dim : finrank K (LinearMap.ker ((LinearMap.fst K _ _).comp S_top.subtype)) = finrank K S_V0 :=
            LinearEquiv.finrank_eq eSV
          rw [hrg, hStop_dim, hSV0_dim] at hrn; exact hrn
        obtain ⟨H₁, hH₁_dim, hH₁_hit⟩ := Track20.row_filtration_hitting_subspace S_U
        obtain ⟨H₂, hH₂_dim, hH₂_hit⟩ := Track20.row_filtration_hitting_subspace S_V0
        -- Step 2c.1: Pick `x ∈ L_x \ (H_b ⊔ H₂)` (`dim(H_b ⊔ H₂) ≤ t + q_top = d + 3 - p_X < b - p_X`).
        let Hb : Submodule K (Fin b → K) := Submodule.span K (Set.range b_mix)
        have hHb_dim : finrank K Hb = t := by rw [finrank_span_eq_card hbmix_li, Fintype.card_fin]
        have hbadX_dim : finrank K (Hb ⊔ H₂ : Submodule K (Fin b → K)) ≤ t + finrank K S_V0 := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq Hb H₂; omega
        obtain ⟨x_base, hx_base⟩ := dot_surj_of_li a_pure hapure_li (fun s => c_bot1 ⟨t + s.1, by omega⟩)
        let Kx : Submodule K (Fin b → K) := LinearMap.ker (dotLin a_pure)
        have hKx_dim : finrank K Kx = b - p_X := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin a_pure)
          have hsurj : Function.Surjective (dotLin a_pure) := fun z => by
            obtain ⟨v, hv⟩ := dot_surj_of_li a_pure hapure_li z; exact ⟨v, funext hv⟩
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
          dsimp only [Kx]; omega
        obtain ⟨dx, hdx_Kx, hdx_not⟩ : ∃ dx ∈ Kx, dx ∉ Hb ⊔ H₂ := by
          by_contra hall; push Not at hall
          have h1 := Submodule.finrank_mono (hall : Kx ≤ Hb ⊔ H₂); omega
        let x : Fin b → K := if x_base ∈ Hb ⊔ H₂ then x_base + dx else x_base
        have hx_not_bad : x ∉ Hb ⊔ H₂ := by
          change (if x_base ∈ Hb ⊔ H₂ then x_base + dx else x_base) ∉ Hb ⊔ H₂
          split_ifs with h
          · intro hm'; exact hdx_not (by simpa [add_sub_cancel_left] using (Hb ⊔ H₂).sub_mem hm' h)
          · exact h
        have hx_ne : x ≠ 0 := fun h0 => hx_not_bad (h0 ▸ (Hb ⊔ H₂).zero_mem)
        have hx_not_Hb : x ∉ Hb := fun hm' => hx_not_bad (Submodule.mem_sup_left hm')
        have hx_not_H₂ : x ∉ H₂ := fun hm' => hx_not_bad (Submodule.mem_sup_right hm')
        have hx_pure : ∀ s : Fin p_X, dotProduct (a_pure s) x = c_bot1 ⟨t + s.1, by omega⟩ := fun s => by
          by_cases h : x_base ∈ Hb ⊔ H₂
          · simp only [x, h, ↓reduceIte, dotProduct_add, hx_base s]
            have h0 : dotProduct (a_pure s) dx = 0 := congrFun hdx_Kx s; rw [h0, add_zero]
          · simp only [x, h, ↓reduceIte]; exact hx_base s
        -- Step 2c.2: Pick `y ∈ L_y(x) \ H₁` (`Fin.snoc b_mix x` is LI, `dim K_y = b - (t + 1) > q_top ≥ dim H₁`)!
        have hbx_li : LinearIndependent K (Fin.snoc b_mix x) := li_snoc_of_not_mem_span hbmix_li hx_not_Hb
        obtain ⟨y_base, hy_base⟩ := dot_surj_of_li (Fin.snoc b_mix x) hbx_li
          (Fin.snoc (fun l : Fin t => c_bot1 ⟨l.1, by omega⟩ - dotProduct (a_mix l) x) 0)
        let Ky : Submodule K (Fin b → K) := LinearMap.ker (dotLin (Fin.snoc b_mix x))
        have hKy_dim : finrank K Ky = b - (t + 1) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin (Fin.snoc b_mix x))
          have hsurj : Function.Surjective (dotLin (Fin.snoc b_mix x)) := fun z => by
            obtain ⟨v, hv⟩ := dot_surj_of_li _ hbx_li z; exact ⟨v, funext hv⟩
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
          dsimp only [Ky]; omega
        obtain ⟨dy, hdy_Ky, hdy_not_H₁⟩ : ∃ dy ∈ Ky, dy ∉ H₁ := by
          by_contra hall; push Not at hall
          have h1 := Submodule.finrank_mono (hall : Ky ≤ H₁); omega
        let y : Fin b → K := if y_base ∈ H₁ then y_base + dy else y_base
        have hy_not_H₁ : y ∉ H₁ := by
          change (if y_base ∈ H₁ then y_base + dy else y_base) ∉ H₁
          split_ifs with h
          · intro hm'; exact hdy_not_H₁ (by simpa [add_sub_cancel_left] using H₁.sub_mem hm' h)
          · exact h
        have hy_ne : y ≠ 0 := fun h0 => hy_not_H₁ (h0 ▸ H₁.zero_mem)
        have hxy0 : dotProduct x y = 0 := by
          have hb0 : dotProduct x y_base = 0 := by simpa [Fin.snoc_last] using hy_base (Fin.last t)
          by_cases h : y_base ∈ H₁
          · simp only [y, h, ↓reduceIte, dotProduct_add, hb0, zero_add]
            have h0 : dotLin (Fin.snoc b_mix x) dy (Fin.last t) = 0 := congrFun hdy_Ky (Fin.last t)
            simpa [dotLin, Fin.snoc_last] using h0
          · simp only [y, h, ↓reduceIte]; exact hb0
        have hy_mix : ∀ l : Fin t, dotProduct (a_mix l) x + dotProduct (b_mix l) y = c_bot1 ⟨l.1, by omega⟩ := fun l => by
          have hb1 : dotProduct (b_mix l) y_base = c_bot1 ⟨l.1, by omega⟩ - dotProduct (a_mix l) x := by
            simpa [Fin.snoc_castSucc] using hy_base l.castSucc
          by_cases h : y_base ∈ H₁
          · simp only [y, h, ↓reduceIte, dotProduct_add, hb1]
            have h0 : dotLin (Fin.snoc b_mix x) dy l.castSucc = 0 := congrFun hdy_Ky l.castSucc
            have h0' : dotProduct (b_mix l) dy = 0 := by simpa [dotLin, Fin.snoc_castSucc] using h0
            rw [h0', add_zero]; ring
          · simp only [y, h, ↓reduceIte, hb1]; ring
        -- Step 2c.3: Build dual codim-2 block `EX, EY ∈ K^{(b-2) × b}`!
        obtain ⟨EX, EY, hEXY, hEX_y, hEY_x, hEX_orth, hEY_orth⟩ :=
          exists_orth_complement_dual_pair (by omega : 2 ≤ b) x y hx_ne hy_ne hxy0
        -- Verify the `q_top` transformed constraints `((U1_top i * EXᵀ, V1_top i * EYᵀ), (U1_top i *ᵥ x, V1_top i *ᵥ y))` are LI!
        have hquad_li : LinearIndependent K (fun i : Fin q_top =>
            ((U1_top i * EXᵀ, V1_top i * EYᵀ), (U1_top i *ᵥ x, V1_top i *ᵥ y))) := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          let Ustar : Matrix (Fin r₀) (Fin b) K := ∑ i : Fin q_top, g i • U1_top i
          let Vstar : Matrix (Fin r₀) (Fin b) K := ∑ i : Fin q_top, g i • V1_top i
          have hUV_mem : (Ustar, Vstar) ∈ S_top := by
            have heq : (Ustar, Vstar) = ∑ i : Fin q_top, g i • (U1_top i, V1_top i) :=
              Prod.ext (by simp [Ustar, Prod.fst_sum]) (by simp [Vstar, Prod.snd_sum])
            rw [heq]; exact S_top.sum_mem fun i _ => S_top.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
          have hUEX : Ustar * EXᵀ = 0 := by
            have h1 := congrArg (fun p => p.1.1) hg
            simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero] at h1
            simpa [Ustar, Matrix.sum_mul, Matrix.smul_mul] using h1
          have hVEY : Vstar * EYᵀ = 0 := by
            have h1 := congrArg (fun p => p.1.2) hg
            simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero] at h1
            simpa [Vstar, Matrix.sum_mul, Matrix.smul_mul] using h1
          have hUx : Ustar *ᵥ x = 0 := by
            have h1 := congrArg (fun p => p.2.1) hg
            simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero] at h1
            simpa [Ustar, Matrix.sum_mulVec, Matrix.smul_mulVec] using h1
          have hVy : Vstar *ᵥ y = 0 := by
            have h1 := congrArg (fun p => p.2.2) hg
            simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero] at h1
            simpa [Vstar, Matrix.sum_mulVec, Matrix.smul_mulVec] using h1
          have hU0 : Ustar = 0 := by
            by_contra hne
            have hU_mem : Ustar ∈ S_U := ⟨(Ustar, Vstar), hUV_mem, rfl⟩
            obtain ⟨j, hj_ne, hj_H₁⟩ := hH₁_hit Ustar hU_mem hne
            have hj_sp : Ustar j ∈ Submodule.span K ({y} : Set (Fin b → K)) := hEX_orth (Ustar j)
              (fun r => by
                rw [dotProduct_comm]
                have h := congrFun (congrFun hUEX j) r
                simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h)
              (by
                rw [dotProduct_comm]
                have h := congrFun hUx j
                simpa [Matrix.mulVec, dotProduct] using h)
            rcases Submodule.mem_span_singleton.mp hj_sp with ⟨lam, hlam⟩
            have hlam_ne : lam ≠ 0 := fun h0 => hj_ne (by rw [← hlam, h0, zero_smul])
            exact hy_not_H₁ (by
              have h1 : lam⁻¹ • (lam • y) ∈ H₁ := H₁.smul_mem lam⁻¹ (hlam ▸ hj_H₁)
              rwa [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul] at h1)
          have hV0 : Vstar = 0 := by
            by_contra hne
            have hV_mem : Vstar ∈ S_V0 := by change (0, Vstar) ∈ S_top; rwa [← hU0]
            obtain ⟨j, hj_ne, hj_H₂⟩ := hH₂_hit Vstar hV_mem hne
            have hj_sp : Vstar j ∈ Submodule.span K ({x} : Set (Fin b → K)) := hEY_orth (Vstar j)
              (fun s => by
                rw [dotProduct_comm]
                have h := congrFun (congrFun hVEY j) s
                simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h)
              (by
                rw [dotProduct_comm]
                have h := congrFun hVy j
                simpa [Matrix.mulVec, dotProduct] using h)
            rcases Submodule.mem_span_singleton.mp hj_sp with ⟨lam, hlam⟩
            have hlam_ne : lam ≠ 0 := fun h0 => hj_ne (by rw [← hlam, h0, zero_smul])
            exact hx_not_H₂ (by
              have h1 : lam⁻¹ • (lam • x) ∈ H₂ := H₂.smul_mem lam⁻¹ (hlam ▸ hj_H₂)
              rwa [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul] at h1)
          exact Fintype.linearIndependent_iff.mp htop_li g (by
            apply Prod.ext
            · simpa [Ustar, Prod.fst_sum, Prod.smul_fst] using hU0
            · simpa [Vstar, Prod.snd_sum, Prod.smul_snd] using hV0)
        -- Step 2c.4: Row-reduce on the free pair `(U1_top i *ᵥ x, V1_top i *ᵥ y)`!
        obtain ⟨E3, s_free, hs_le, hE3_free_li, hE3_free_zero⟩ :=
          exists_row_reduction_split (K := K) (fun i : Fin q_top => (U1_top i *ᵥ x, V1_top i *ᵥ y))
        let U1' : Fin q_top → Matrix (Fin r₀) (Fin b) K := fun i => ∑ s : Fin q_top, E3.1 i s • U1_top s
        let V1' : Fin q_top → Matrix (Fin r₀) (Fin b) K := fun i => ∑ s : Fin q_top, E3.1 i s • V1_top s
        let rhs : Fin q_top → K := fun i => ∑ s : Fin q_top,
          E3.1 i s * (c1 ⟨s.1, by omega⟩ - dotProduct (a_all ⟨s.1, by omega⟩) x - dotProduct (b_all ⟨s.1, by omega⟩) y)
        let q_core := q_top - s_free
        let Ucore : Fin q_core → Matrix (Fin r₀) (Fin (b - 2)) K := fun j => U1' ⟨s_free + j.1, by omega⟩ * EXᵀ
        let Vcore : Fin q_core → Matrix (Fin r₀) (Fin (b - 2)) K := fun j => V1' ⟨s_free + j.1, by omega⟩ * EYᵀ
        have hcore_li : LinearIndependent K (fun j : Fin q_core => (Ucore j, Vcore j)) := by
          have hli_trans := li_of_unit_row_transform E3
            (fun s => ((U1_top s * EXᵀ, V1_top s * EYᵀ), (U1_top s *ᵥ x, V1_top s *ᵥ y))) hquad_li
          rw [Fintype.linearIndependent_iff]; intro g hg j
          let gfull : Fin q_top → K := fun i => if hi : s_free ≤ i.1 then g ⟨i.1 - s_free, by omega⟩ else 0
          have hsum0 : ∑ i : Fin q_top, gfull i • (∑ s, E3.1 i s •
              ((U1_top s * EXᵀ, V1_top s * EYᵀ), (U1_top s *ᵥ x, V1_top s *ᵥ y))) = 0 := by
            apply Prod.ext
            · apply Prod.ext
              · have h1 : ∀ i, (∑ s, E3.1 i s • (U1_top s * EXᵀ)) = U1' i * EXᵀ :=
                  fun i => by simp [U1', Matrix.sum_mul, Matrix.smul_mul]
                simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero]
                simp_rw [h1]
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin q_top => s_free ≤ i.1)]
                have hA : ∑ i ∈ Finset.univ.filter (fun i : Fin q_top => ¬ s_free ≤ i.1), gfull i • (U1' i * EXᵀ) = 0 :=
                  Finset.sum_eq_zero fun i hi => by simp [gfull, (Finset.mem_filter.mp hi).2]
                rw [hA, add_zero]
                have hB : ∑ i ∈ Finset.univ.filter (fun i : Fin q_top => s_free ≤ i.1), gfull i • (U1' i * EXᵀ) =
                    ∑ l : Fin q_core, g l • Ucore l := by
                  symm; refine Finset.sum_nbij (fun l : Fin q_core => (⟨s_free + l.1, by omega⟩ : Fin q_top))
                    (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
                    (fun a _ c _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                    (fun i hi => ⟨⟨i.1 - s_free, by have h' := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _,
                      Fin.ext (by have h' := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
                    (fun l _ => by
                      have hge : s_free ≤ s_free + l.1 := by omega
                      have hsub : s_free + l.1 - s_free = l.1 := by omega
                      simp only [gfull, hge, ↓reduceDIte, hsub, Fin.eta, Ucore])
                rw [hB]; simpa [Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst hg
              · have h1 : ∀ i, (∑ s, E3.1 i s • (V1_top s * EYᵀ)) = V1' i * EYᵀ :=
                  fun i => by simp [V1', Matrix.sum_mul, Matrix.smul_mul]
                simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero]
                simp_rw [h1]
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin q_top => s_free ≤ i.1)]
                have hA : ∑ i ∈ Finset.univ.filter (fun i : Fin q_top => ¬ s_free ≤ i.1), gfull i • (V1' i * EYᵀ) = 0 :=
                  Finset.sum_eq_zero fun i hi => by simp [gfull, (Finset.mem_filter.mp hi).2]
                rw [hA, add_zero]
                have hB : ∑ i ∈ Finset.univ.filter (fun i : Fin q_top => s_free ≤ i.1), gfull i • (V1' i * EYᵀ) =
                    ∑ l : Fin q_core, g l • Vcore l := by
                  symm; refine Finset.sum_nbij (fun l : Fin q_core => (⟨s_free + l.1, by omega⟩ : Fin q_top))
                    (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
                    (fun a _ c _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                    (fun i hi => ⟨⟨i.1 - s_free, by have h' := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _,
                      Fin.ext (by have h' := (Finset.mem_filter.mp hi).2; dsimp; omega)⟩)
                    (fun l _ => by
                      have hge : s_free ≤ s_free + l.1 := by omega
                      have hsub : s_free + l.1 - s_free = l.1 := by omega
                      simp only [gfull, hge, ↓reduceDIte, hsub, Fin.eta, Vcore])
                rw [hB]; simpa [Prod.snd_sum, Prod.smul_snd] using congrArg Prod.snd hg
            · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero]
              refine Finset.sum_eq_zero fun i _ => ?_
              by_cases hi : s_free ≤ i.1
              · rw [hE3_free_zero i hi, smul_zero]
              · simp [gfull, hi]
          have h0 := Fintype.linearIndependent_iff.mp hli_trans gfull hsum0 ⟨s_free + j.1, by omega⟩
          have hge : s_free ≤ s_free + j.1 := by omega
          have hsub : s_free + j.1 - s_free = j.1 := by omega
          simpa [gfull, hge, hsub, Fin.eta] using h0
        -- Step 2c.5: Solve core system on `(r₀, b - 2)` (`q_core ≤ d + 1`): `d = 1` via square codim-2, `d ≥ 2` via Track 37!
        have hcore_sol : ∃ Xt Yt : Matrix (Fin r₀) (Fin (b - 2)) K, Xt * Ytᵀ = 1 ∧
            ∀ j : Fin q_core, matDot (Ucore j) Xt + matDot (Vcore j) Yt = rhs ⟨s_free + j.1, by omega⟩ := by
          by_cases hd1 : d = 1
          · have hb2_eq : b - 2 = r₀ := by omega
            let e : Fin (b - 2) ≃ Fin r₀ := finCongr hb2_eq
            let Ueq : Fin q_core → Matrix (Fin r₀) (Fin r₀) K := fun j => Matrix.of fun a l => Ucore j a (e.symm l)
            let Veq : Fin q_core → Matrix (Fin r₀) (Fin r₀) K := fun j => Matrix.of fun a l => Vcore j a (e.symm l)
            have hli_eq : LinearIndependent K (fun j : Fin q_core => (Ueq j, Veq j)) := by
              rw [Fintype.linearIndependent_iff]; intro g hg
              refine Fintype.linearIndependent_iff.mp hcore_li g (Prod.ext ?_ ?_)
              · exact Matrix.ext fun a l => by
                  have h := congrFun (congrFun (congrArg Prod.fst hg) a) (e l)
                  simpa [Ueq, Prod.fst_sum, Matrix.sum_apply, Matrix.smul_apply] using h
              · exact Matrix.ext fun a l => by
                  have h := congrFun (congrFun (congrArg Prod.snd hg) a) (e l)
                  simpa [Veq, Prod.snd_sum, Matrix.sum_apply, Matrix.smul_apply] using h
            obtain ⟨Xsq, Ysq, hsq, hsq_c⟩ := matmul_mm_id_from_li_constraints_le_2 (m := r₀) (by omega) (by omega)
              Ueq Veq hli_eq (fun j => rhs ⟨s_free + j.1, by omega⟩)
            let Xt : Matrix (Fin r₀) (Fin (b - 2)) K := Matrix.of fun a l => Xsq a (e l)
            let Yt : Matrix (Fin r₀) (Fin (b - 2)) K := Matrix.of fun a l => Ysq a (e l)
            refine ⟨Xt, Yt, Matrix.ext fun i j => ?_, fun j => ?_⟩
            · simp only [Xt, Yt, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
              rw [Equiv.sum_comp e (fun l => Xsq i l * Ysq j l)]
              simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hsq i) j
            · have hdot_re : ∀ (M : Matrix (Fin r₀) (Fin (b - 2)) K) (A : Matrix (Fin r₀) (Fin r₀) K),
                  matDot M (Matrix.of fun a l => A a (e l)) = matDot (Matrix.of fun a l => M a (e.symm l)) A := fun M A => by
                simp only [matDot, Matrix.of_apply]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [← Equiv.sum_comp e.symm (fun l => M a l * A a (e l))]
                exact Finset.sum_congr rfl fun l _ => by simp
              rw [hdot_re (Ucore j) Xsq, hdot_re (Vcore j) Ysq]; exact hsq_c j
          · exact matmul_from_li_constraints_le_b_sub_m_add_2 (m := r₀) (b := b - 2)
              (by omega) (by omega) (by omega) Ucore Vcore hcore_li (fun j => rhs ⟨s_free + j.1, by omega⟩) 1
        obtain ⟨Xt, Yt, hXYt, hcore_eq⟩ := hcore_sol
        -- Step 2c.6: Absorb the `s_free` rows via free vectors `(xhat, yhat) : (Fin r₀ → K) × (Fin r₀ → K)`!
        let freePairs : Fin s_free → (Fin (r₀ + r₀) → K) := fun i =>
          Fin.append (U1' ⟨i.1, by omega⟩ *ᵥ x) (V1' ⟨i.1, by omega⟩ *ᵥ y)
        have hfree_li : LinearIndependent K freePairs := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          refine Fintype.linearIndependent_iff.mp hE3_free_li g (Prod.ext ?_ ?_)
          · exact funext fun a => by
              have h := congrFun hg (Fin.castAdd r₀ a)
              simp only [freePairs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
                Fin.append_left, U1', Matrix.sum_mulVec, Matrix.smul_mulVec] at h
              simpa [Prod.fst_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
          · exact funext fun a => by
              have h := congrFun hg (Fin.natAdd r₀ a)
              simp only [freePairs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
                Fin.append_right, V1', Matrix.sum_mulVec, Matrix.smul_mulVec] at h
              simpa [Prod.snd_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
        obtain ⟨zhat, hzhat⟩ := dot_surj_of_li freePairs hfree_li (fun i =>
          rhs ⟨i.1, by omega⟩ - matDot (U1' ⟨i.1, by omega⟩ * EXᵀ) Xt - matDot (V1' ⟨i.1, by omega⟩ * EYᵀ) Yt)
        let xhat : Fin r₀ → K := fun a => zhat (Fin.castAdd r₀ a)
        let yhat : Fin r₀ → K := fun a => zhat (Fin.natAdd r₀ a)
        -- Step 2c.7: Assemble `X1 = Xt * EX + xhat * xᵀ`, `Y1 = Yt * EY + yhat * yᵀ`!
        let X1 : Matrix (Fin r₀) (Fin b) K := Xt * EX + Matrix.of fun a l => xhat a * x l
        let Y1 : Matrix (Fin r₀) (Fin b) K := Yt * EY + Matrix.of fun a l => yhat a * y l
        have hX1_y : ∀ a : Fin r₀, dotProduct (X1 a) y = 0 := fun a => by
          have h1 : X1 a = (∑ r : Fin (b - 2), Xt a r • EX r) + xhat a • x := funext fun l => by
            simp [X1, Matrix.mul_apply, Finset.sum_apply]
          rw [h1, add_dotProduct, sum_dotProduct, smul_dotProduct, hxy0, smul_zero, add_zero]
          exact Finset.sum_eq_zero fun r _ => by rw [smul_dotProduct, hEX_y r, smul_zero]
        have hx_Y1 : ∀ a : Fin r₀, dotProduct x (Y1 a) = 0 := fun a => by
          have h1 : Y1 a = (∑ s : Fin (b - 2), Yt a s • EY s) + yhat a • y := funext fun l => by
            simp [Y1, Matrix.mul_apply, Finset.sum_apply]
          rw [h1, dotProduct_add, dotProduct_sum, dotProduct_smul, hxy0, smul_zero, add_zero]
          exact Finset.sum_eq_zero fun s _ => by rw [dotProduct_smul, dotProduct_comm, hEY_x s, smul_zero]
        have hX1Y1 : X1 * Y1ᵀ = 1 := Matrix.ext fun i j => by
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          change dotProduct (X1 i) (Y1 j) = (1 : Matrix (Fin r₀) (Fin r₀) K) i j
          have hXi : X1 i = (Xt * EX) i + xhat i • x := funext fun l => by simp [X1]
          have hYj : Y1 j = (Yt * EY) j + yhat j • y := funext fun l => by simp [Y1]
          rw [hXi, hYj, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
            dotProduct_smul, dotProduct_smul, hxy0, smul_zero, smul_zero, add_zero]
          have hA : dotProduct ((Xt * EX) i) y = 0 := by
            have h1 : (Xt * EX) i = ∑ r : Fin (b - 2), Xt i r • EX r := funext fun l => by
              simp [Matrix.mul_apply, Finset.sum_apply]
            rw [h1, sum_dotProduct]; exact Finset.sum_eq_zero fun r _ => by rw [smul_dotProduct, hEX_y r, smul_zero]
          have hB : dotProduct x ((Yt * EY) j) = 0 := by
            have h1 : (Yt * EY) j = ∑ s : Fin (b - 2), Yt j s • EY s := funext fun l => by
              simp [Matrix.mul_apply, Finset.sum_apply]
            rw [h1, dotProduct_sum]; exact Finset.sum_eq_zero fun s _ => by
              rw [dotProduct_smul, dotProduct_comm, hEY_x s, smul_zero]
          rw [hA, hB, smul_zero, smul_zero, add_zero, add_zero]
          have hmul : ((Xt * EX) * (Yt * EY)ᵀ) i j = (1 : Matrix (Fin r₀) (Fin r₀) K) i j := by
            calc ((Xt * EX) * (Yt * EY)ᵀ) i j = (Xt * (EX * EYᵀ) * Ytᵀ) i j := by
                  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
              _ = (Xt * Ytᵀ) i j := by rw [hEXY, Matrix.mul_one]
              _ = (1 : Matrix (Fin r₀) (Fin r₀) K) i j := by rw [hXYt]
          exact hmul
        have hdot_mul_right : ∀ (M : Matrix (Fin r₀) (Fin b) K) (A : Matrix (Fin r₀) (Fin (b - 2)) K)
            (P : Matrix (Fin (b - 2)) (Fin b) K), matDot M (A * P) = matDot (M * Pᵀ) A := fun M A P => by
          simp only [matDot, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => by ring
        have hdot_rank1 : ∀ (M : Matrix (Fin r₀) (Fin b) K) (u : Fin r₀ → K) (v : Fin b → K),
            matDot M (Matrix.of fun a l => u a * v l) = dotProduct (M *ᵥ v) u := fun M u v => by
          simp only [matDot, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
        have htop_eq' : ∀ i : Fin q_top, matDot (U1' i) X1 + matDot (V1' i) Y1 = rhs i := fun i => by
          have h1 : matDot (U1' i) X1 = matDot (U1' i * EXᵀ) Xt + dotProduct (U1' i *ᵥ x) xhat := by
            rw [show X1 = Xt * EX + Matrix.of fun a l => xhat a * x l from rfl, matDot_add_right,
              hdot_mul_right, hdot_rank1]
          have h2 : matDot (V1' i) Y1 = matDot (V1' i * EYᵀ) Yt + dotProduct (V1' i *ᵥ y) yhat := by
            rw [show Y1 = Yt * EY + Matrix.of fun a l => yhat a * y l from rfl, matDot_add_right,
              hdot_mul_right, hdot_rank1]
          rw [h1, h2]
          by_cases hi : i.1 < s_free
          · have h3 := hzhat ⟨i.1, hi⟩
            have hidx : (⟨i.1, by omega⟩ : Fin q_top) = i := Fin.ext rfl
            have hsum_app : dotProduct (freePairs ⟨i.1, hi⟩) zhat =
                dotProduct (U1' i *ᵥ x) xhat + dotProduct (V1' i *ᵥ y) yhat := by
              simp only [freePairs, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right, xhat, yhat, hidx]
            rw [hsum_app, hidx] at h3
            calc matDot (U1' i * EXᵀ) Xt + dotProduct (U1' i *ᵥ x) xhat +
                  (matDot (V1' i * EYᵀ) Yt + dotProduct (V1' i *ᵥ y) yhat)
                = matDot (U1' i * EXᵀ) Xt + matDot (V1' i * EYᵀ) Yt +
                  (dotProduct (U1' i *ᵥ x) xhat + dotProduct (V1' i *ᵥ y) yhat) := by ring
              _ = rhs i := by rw [h3]; ring
          · have h0 := hE3_free_zero i (by omega)
            have hu0 : U1' i *ᵥ x = 0 := by
              simpa [U1', Matrix.sum_mulVec, Matrix.smul_mulVec, Prod.fst_sum] using congrArg Prod.fst h0
            have hv0 : V1' i *ᵥ y = 0 := by
              simpa [V1', Matrix.sum_mulVec, Matrix.smul_mulVec, Prod.snd_sum] using congrArg Prod.snd h0
            rw [hu0, hv0, zero_dotProduct, zero_dotProduct, add_zero, add_zero]
            have h3 := hcore_eq ⟨i.1 - s_free, by omega⟩
            have hidx : (⟨s_free + (i.1 - s_free), by omega⟩ : Fin q_top) = i := Fin.ext (by dsimp; omega)
            simpa [Ucore, Vcore, hidx] using h3
        have htop_orig := eq_of_unit_row_transform_eq E3
          (fun s => matDot (U1_top s) X1 + matDot (V1_top s) Y1)
          (fun s => c1 ⟨s.1, by omega⟩ - dotProduct (a_all ⟨s.1, by omega⟩) x - dotProduct (b_all ⟨s.1, by omega⟩) y)
          fun i => by
            have hlhs : ∑ s : Fin q_top, E3.1 i s * (matDot (U1_top s) X1 + matDot (V1_top s) Y1) =
                matDot (U1' i) X1 + matDot (V1' i) Y1 := by
              simp only [U1', V1', matDot, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
                Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
              congr 1
              · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by ring
              · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by ring
            rw [hlhs]; exact htop_eq' i
        obtain ⟨X, Y, hXY, hdot⟩ := hassemble X1 Y1 x y hX1Y1 hX1_y hx_Y1 hxy0
        refine ⟨X, Y, hXY, fun r => ?_⟩
        rw [hdot r]
        refine hreduce_E1 X1 Y1 x y (fun r' => ?_) r
        by_cases hr' : r'.1 < q_top
        · have h := htop_orig ⟨r'.1, hr'⟩
          have hidx : (⟨r'.1, by omega⟩ : Fin (d + 3)) = r' := Fin.ext rfl
          simp only [U1_top, V1_top, hidx] at h
          rw [h]; ring
        · have ⟨hU0, hV0⟩ := htop_zero_UV r' (by omega)
          rw [hU0, hV0, matDot_comm 0, matDot_comm 0]
          simp only [matDot, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
          have hbot_all : ∀ j : Fin k_bot, dotProduct (a_bot1 j) x + dotProduct (b_bot1 j) y = c_bot1 j := fun j => by
            by_cases hj : j.1 < t
            · have h := hy_mix ⟨j.1, hj⟩
              have hidx : (⟨j.1, by omega⟩ : Fin k_bot) = j := Fin.ext rfl
              change dotProduct (a_bot1 ⟨j.1, by omega⟩) x + dotProduct (b_bot1 ⟨j.1, by omega⟩) y =
                c_bot1 ⟨j.1, by omega⟩ at h
              rwa [hidx] at h
            · have hb0 : b_bot1 j = 0 := hE2_b_zero j (by omega)
              rw [hb0, zero_dotProduct, add_zero]
              have h := hx_pure ⟨j.1 - t, by omega⟩
              have hidx : (⟨t + (j.1 - t), by omega⟩ : Fin k_bot) = j := Fin.ext (by dsimp; omega)
              change dotProduct (a_bot1 ⟨t + (j.1 - t), by omega⟩) x = c_bot1 ⟨t + (j.1 - t), by omega⟩ at h
              rwa [hidx] at h
          have hbot_orig := hbot_reduce x y hbot_all ⟨r'.1 - q_top, by omega⟩
          have hidx : (⟨q_top + (r'.1 - q_top), by omega⟩ : Fin (d + 3)) = r' := Fin.ext (by dsimp; omega)
          change dotProduct (a_all ⟨q_top + (r'.1 - q_top), by omega⟩) x +
            dotProduct (b_all ⟨q_top + (r'.1 - q_top), by omega⟩) y = c1 ⟨q_top + (r'.1 - q_top), by omega⟩ at hbot_orig
          rwa [hidx] at hbot_orig


/-! ### Section 1.6: Universal Codimension `b - m + 3` Surjectivity (`4 ≤ m < b`, Every Field `K`) & Flagship Corollaries -/

/-- Exact Frobenius constraint basis for any codimension-`k` subspace `W ≤ M_{m×b}(K) × M_{m×b}(K)`. -/
private lemma exists_pair_frob_constraints {K : Type*} [Field K] {m b k : ℕ}
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (hk : k ≤ 2 * m * b) (hW : finrank K W = 2 * m * b - k) :
    ∃ (U V : Fin k → Matrix (Fin m) (Fin b) K),
      LinearIndependent K (fun r : Fin k => (U r, V r)) ∧
      ∀ w : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K,
        w ∈ W ↔ ∀ r : Fin k, matDot (U r) w.1 + matDot (V r) w.2 = 0 := by
  classical
  let Wperp : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) :=
    { carrier := { p | ∀ w ∈ W, matDot p.1 w.1 + matDot p.2 w.2 = 0 }
      zero_mem' := fun _ _ => by simp [matDot]
      add_mem' := fun {a b'} h1 h2 w hw => by
        have hA := h1 w hw; have hB := h2 w hw
        rw [Prod.fst_add, Prod.snd_add, matDot_add_left, matDot_add_left]
        calc matDot a.1 w.1 + matDot b'.1 w.1 + (matDot a.2 w.2 + matDot b'.2 w.2)
            = (matDot a.1 w.1 + matDot a.2 w.2) + (matDot b'.1 w.1 + matDot b'.2 w.2) := by ring
          _ = 0 + 0 := by rw [hA, hB]
          _ = 0 := add_zero _
      smul_mem' := fun c _ h1 w hw => by
        rw [Prod.smul_fst, Prod.smul_snd, matDot_smul_left, matDot_smul_left, ← mul_add, h1 w hw, mul_zero] }
  let φ : (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) →ₗ[K] (W →ₗ[K] K) :=
    { toFun := fun p =>
        { toFun := fun w => matDot p.1 w.1.1 + matDot p.2 w.1.2
          map_add' := fun w₁ w₂ => by
            simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, matDot_add_right]; ring
          map_smul' := fun r w => by
            simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, matDot_smul_right,
              smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun p₁ p₂ => LinearMap.ext fun w => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
          matDot_comm (_ + _), matDot_add_right]
        rw [matDot_comm w.1.1, matDot_comm w.1.1, matDot_comm w.1.2, matDot_comm w.1.2]; ring
      map_smul' := fun r p => LinearMap.ext fun w => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
          matDot_comm (r • _), matDot_smul_right, smul_eq_mul, RingHom.id_apply]
        rw [matDot_comm w.1.1, matDot_comm w.1.2]; ring }
  have hker : LinearMap.ker φ = Wperp := by
    ext p; simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, Subtype.forall,
      φ, LinearMap.coe_mk, AddHom.coe_mk, Wperp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  have hsurj : Function.Surjective φ := fun f => by
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
    let g := f.comp L
    let A : Matrix (Fin m) (Fin b) K := Matrix.of fun i j => g (Matrix.single i j 1, 0)
    let B : Matrix (Fin m) (Fin b) K := Matrix.of fun i j => g (0, Matrix.single i j 1)
    refine ⟨(A, B), LinearMap.ext fun w => ?_⟩
    have hdec1 : w.1.1 = ∑ i : Fin m, ∑ j : Fin b, w.1.1 i j • Matrix.single i j 1 := by
      ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [Matrix.single]
        · intro j' _ hj'; simp [Matrix.single, hj']
        · intro hm'; exact absurd (Finset.mem_univ j) hm'
      · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ => by simp [Matrix.single, hi']
      · intro hm'; exact absurd (Finset.mem_univ i) hm'
    have hdec2 : w.1.2 = ∑ i : Fin m, ∑ j : Fin b, w.1.2 i j • Matrix.single i j 1 := by
      ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [Matrix.single]
        · intro j' _ hj'; simp [Matrix.single, hj']
        · intro hm'; exact absurd (Finset.mem_univ j) hm'
      · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ => by simp [Matrix.single, hi']
      · intro hm'; exact absurd (Finset.mem_univ i) hm'
    have hpair : w.1 = (∑ i : Fin m, ∑ j : Fin b, w.1.1 i j • (Matrix.single i j 1, (0 : Matrix (Fin m) (Fin b) K))) +
        (∑ i : Fin m, ∑ j : Fin b, w.1.2 i j • ((0 : Matrix (Fin m) (Fin b) K), Matrix.single i j 1)) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]; exact hdec1
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add]; exact hdec2
    have hLw : L w.1 = w := LinearMap.congr_fun hL w
    have hgw : g w.1 = f w := by simp only [g, LinearMap.comp_apply, hLw]
    change matDot A w.1.1 + matDot B w.1.2 = f w
    conv_rhs => rw [← hgw, hpair]
    rw [map_add, map_sum, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul, matDot, A, B, Matrix.of_apply]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hWperp_dim : finrank K Wperp = k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hdom : finrank K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) = 2 * m * b := by
      rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self,
        Fintype.card_fin, Fintype.card_fin]; ring
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_linearMap_self, hker, hdom] at hrn
    omega
  let B := (Module.finBasis K Wperp).reindex (finCongr hWperp_dim)
  let U : Fin k → Matrix (Fin m) (Fin b) K := fun r => (B r).1.1
  let V : Fin k → Matrix (Fin m) (Fin b) K := fun r => (B r).1.2
  have hli : LinearIndependent K (fun r : Fin k => (U r, V r)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    exact Fintype.linearIndependent_iff.mp B.linearIndependent g (Subtype.ext (by
      rw [Submodule.coe_sum]; simpa [U, V] using hg))
  let ψ : (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) →ₗ[K] (Fin k → K) :=
    { toFun := fun w r => matDot (U r) w.1 + matDot (V r) w.2
      map_add' := fun w₁ w₂ => funext fun r => by simp only [Prod.fst_add, Prod.snd_add, matDot_add_right, Pi.add_apply]; ring
      map_smul' := fun c w => funext fun r => by
        simp only [Prod.smul_fst, Prod.smul_snd, matDot_smul_right, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hW_le : W ≤ LinearMap.ker ψ := fun w hw => funext fun r => (B r).2 w hw
  have hψ_surj : Function.Surjective ψ := fun c => by
    obtain ⟨X, Y, hXY⟩ := pair_frob_surj_of_li U V hli c; exact ⟨(X, Y), funext hXY⟩
  have hker_dim : finrank K (LinearMap.ker ψ) = 2 * m * b - k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hdom : finrank K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) = 2 * m * b := by
      rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self,
        Fintype.card_fin, Fintype.card_fin]; ring
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Module.finrank_fin_fun, hdom] at hrn; omega
  have hW_eq : W = LinearMap.ker ψ := Submodule.eq_of_le_of_finrank_eq hW_le (by omega)
  refine ⟨U, V, hli, fun w => ?_⟩
  rw [hW_eq, LinearMap.mem_ker, funext_iff]; rfl

/-- Case 1 (and by symmetry Case 2) of codim `d + 3`: whenever `d_X ≥ d + 1`, `finrank ker T ≠ 1`,
and `∃ v, 2 ≤ finrank ((span U) *ᵥ v)`, the system is surjective over EVERY field `K`! -/
private lemma matmul_case_rank_ge_d_add_1_U {K : Type*} [Field K] {m d : ℕ}
    (hm : 4 ≤ m) (hd : 1 ≤ d)
    (U V : Fin (d + 3) → Matrix (Fin m) (Fin (m + d)) K) (c : Fin (d + 3) → K)
    (hli : LinearIndependent K (fun r : Fin (d + 3) => (U r, V r)))
    (T : Matrix (Fin m) (Fin m) K) (hker_ne1 : finrank K (LinearMap.ker T.mulVecLin) ≠ 1)
    (hdX : d + 1 ≤ finrank K (Submodule.span K (Set.range U)))
    (h2 : ∃ v : Fin (m + d) → K, 2 ≤ finrank K ((Submodule.span K (Set.range U)).map (evalMatRight v))) :
    ∃ X Y : Matrix (Fin m) (Fin (m + d)) K, X * Yᵀ = T ∧
      ∀ r : Fin (d + 3), matDot (U r) X + matDot (V r) Y = c r := by
  classical
  let b := m + d
  let S_UV : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) :=
    Submodule.span K (Set.range (fun r : Fin (d + 3) => (U r, V r)))
  have hSUV_dim : finrank K S_UV = d + 3 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  let S_U : Submodule K (Matrix (Fin m) (Fin b) K) := Submodule.span K (Set.range U)
  have hSU_eq : S_UV.map (LinearMap.fst K _ _) = S_U := by
    apply le_antisymm
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hp
      simp only [LinearMap.fst_apply, Prod.fst_sum, Prod.smul_fst]
      exact S_U.sum_mem fun r _ => S_U.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
      exact ⟨(U r, V r), Submodule.subset_span ⟨r, rfl⟩, rfl⟩
  let S_pureY : Submodule K (Matrix (Fin m) (Fin b) K) :=
    { carrier := { W | (0, W) ∈ S_UV }
      zero_mem' := S_UV.zero_mem
      add_mem' := fun h1 h2 => by simpa using S_UV.add_mem h1 h2
      smul_mem' := fun r _ h => by simpa using S_UV.smul_mem r h }
  have hpureY_le2 : finrank K S_pureY ≤ 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ((LinearMap.fst K _ _).comp S_UV.subtype)
    have hrg : LinearMap.range ((LinearMap.fst K _ _).comp S_UV.subtype) = S_U := by
      rw [← hSU_eq]; ext M; simp
    let eSV : LinearMap.ker ((LinearMap.fst K _ _).comp S_UV.subtype) ≃ₗ[K] S_pureY :=
      { toFun := fun p => ⟨p.1.1.2, by
          change (0, p.1.1.2) ∈ S_UV
          have hp0 : p.1.1.1 = 0 := p.2
          have hpair : (0, p.1.1.2) = p.1.1 := Prod.ext hp0.symm rfl
          rw [hpair]; exact p.1.2⟩
        invFun := fun W => ⟨⟨(0, W.1), W.2⟩, rfl⟩
        left_inv := fun ⟨⟨⟨u, v⟩, hp⟩, hu⟩ => by apply Subtype.ext; apply Subtype.ext; exact Prod.ext hu.symm rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hSU_ge : d + 1 ≤ finrank K S_U := hdX
    rw [hrg, hSUV_dim, LinearEquiv.finrank_eq eSV] at hrn; omega
  -- Obstruction subspace `H₂` (`dim H₂ ≤ 2`) for `S_pureY`, and avoiding `d`-tuple `n`!
  obtain ⟨H₂, hH₂_dim, hH₂_kill⟩ := exists_two_dim_obstruction_for_le_two_dim S_pureY hpureY_le2
  obtain ⟨n₀, hn₀_li, hn₀_rk⟩ := greedy_subspace_separation hd (by omega : d ≤ b) S_U hdX h2
  let Bimg := Module.finBasis K (S_U.map (evalOnTuple n₀))
  have hsub_ex : ∀ i : Fin (d + 1), ∃ M : Matrix (Fin m) (Fin b) K, M ∈ S_U ∧ evalOnTuple n₀ M = (Bimg ⟨i.1, by omega⟩).1 :=
    fun i => (Bimg ⟨i.1, by omega⟩).2
  choose U_sub hUsub_mem hUsub_eq using hsub_ex
  have hUsub_li0 : LinearIndependent K (fun i : Fin (d + 1) => evalOnTuple n₀ (U_sub i)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 : ∑ i : Fin (d + 1), g i • Bimg ⟨i.1, by omega⟩ = 0 := Subtype.ext (by
      rw [Submodule.coe_sum]; simpa [hUsub_eq] using hg)
    have hliB : LinearIndependent K (fun i : Fin (d + 1) => Bimg ⟨i.1, by omega⟩) :=
      Bimg.linearIndependent.comp (fun i : Fin (d + 1) => ⟨i.1, by omega⟩)
        (fun a c h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    exact Fintype.linearIndependent_iff.mp hliB g h0
  obtain ⟨n, hn_li, hn_avoid, hUsub_li⟩ :=
    exists_avoiding_d_subspace_2d (by omega : 3 ≤ m) hd U_sub n₀ hn₀_li hUsub_li0 H₂ hH₂_dim
  -- Complete `n` to `P ∈ GL_{m+d}(K)` whose first `d` rows are `n`!
  obtain ⟨P, hP_rows⟩ := exists_unit_first_rows (by omega : d ≤ b) n hn_li
  let U' : Fin (d + 3) → Matrix (Fin m) (Fin b) K := fun r => U r * P.1ᵀ
  let V' : Fin (d + 3) → Matrix (Fin m) (Fin b) K := fun r => V r * (P⁻¹).1
  let UL : Fin (d + 3) → Matrix (Fin m) (Fin d) K := fun r => Matrix.of fun i j => U' r i ⟨j.1, by omega⟩
  let UR : Fin (d + 3) → Matrix (Fin m) (Fin m) K := fun r => Matrix.of fun i l => U' r i ⟨d + l.1, by omega⟩
  let VR : Fin (d + 3) → Matrix (Fin m) (Fin m) K := fun r => Matrix.of fun i l => V' r i ⟨d + l.1, by omega⟩
  -- Verify `d + 1 ≤ finrank (span UL)` using `U_sub`!
  have hUL_rk : d + 1 ≤ finrank K (Submodule.span K (Set.range UL)) := by
    let eFlip : (Fin d → (Fin m → K)) ≃ₗ[K] Matrix (Fin m) (Fin d) K :=
      { toFun := fun f => Matrix.of fun i j => f j i
        invFun := fun M j i => M i j
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hUL_eq : ∀ r : Fin (d + 3), UL r = eFlip (evalOnTuple n (U r)) := fun r => Matrix.ext fun i j => by
      simp only [UL, U', eFlip, evalOnTuple, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun l _ => by rw [congrFun (hP_rows j) l]
    have hle : Submodule.span K (Set.range (fun i : Fin (d + 1) => eFlip (evalOnTuple n (U_sub i)))) ≤
        Submodule.span K (Set.range UL) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hUsub_mem i)
      dsimp only
      rw [← hg, map_sum, map_sum]
      exact Submodule.sum_mem _ fun r _ => by
        rw [map_smul, map_smul, ← hUL_eq r]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hli_flip : LinearIndependent K (fun i : Fin (d + 1) => eFlip (evalOnTuple n (U_sub i))) :=
      hUsub_li.map' eFlip.toLinearMap eFlip.ker
    have h1 := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli_flip, Fintype.card_fin] at h1; exact h1
  -- Row-reduce on `UL`!
  obtain ⟨E, rk, hrk_le, hE_UL_li, hE_UL_zero⟩ := exists_row_reduction_split (K := K) UL
  have hrk_ge : d + 1 ≤ rk := by
    have hle : Submodule.span K (Set.range UL) ≤
        Submodule.span K (Set.range (fun i : Fin rk => ∑ s : Fin (d + 3), E.1 ⟨i.1, by omega⟩ s • UL s)) := by
      rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩
      have hrec : UL s = ∑ r : Fin (d + 3), (E⁻¹).1 s r • (∑ u : Fin (d + 3), E.1 r u • UL u) := by
        ext i j
        let vec : Fin (d + 3) → K := fun u => UL u i j
        have h1 : ((E⁻¹).1 *ᵥ (E.1 *ᵥ vec)) s = vec s := by
          rw [Matrix.mulVec_mulVec, show (E⁻¹).1 * E.1 = 1 from E.inv_mul, Matrix.one_mulVec]
        simpa [vec, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply] using h1.symm
      rw [hrec]
      refine Submodule.sum_mem _ fun r _ => ?_
      by_cases hr : r.1 < rk
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨r.1, hr⟩, rfl⟩)
      · rw [hE_UL_zero r (by omega), smul_zero]; exact Submodule.zero_mem _
    have h1 := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hE_UL_li, Fintype.card_fin] at h1; omega
  let UL' : Fin (d + 3) → Matrix (Fin m) (Fin d) K := fun r => ∑ s, E.1 r s • UL s
  let UR' : Fin (d + 3) → Matrix (Fin m) (Fin m) K := fun r => ∑ s, E.1 r s • UR s
  let VR' : Fin (d + 3) → Matrix (Fin m) (Fin m) K := fun r => ∑ s, E.1 r s • VR s
  let c' : Fin (d + 3) → K := fun r => ∑ s, E.1 r s * c s
  let q := d + 3 - rk
  let UR_bot : Fin q → Matrix (Fin m) (Fin m) K := fun s => UR' ⟨rk + s.1, by omega⟩
  let VR_bot : Fin q → Matrix (Fin m) (Fin m) K := fun s => VR' ⟨rk + s.1, by omega⟩
  -- Prove `(UR_bot s, VR_bot s)` are LI using `span(n) ⊓ H₂ = ⊥`!
  have hbot_li : LinearIndependent K (fun s : Fin q => (UR_bot s, VR_bot s)) := by
    have hli_E := li_of_unit_row_transform E (fun u => (U u, V u)) hli
    rw [Fintype.linearIndependent_iff]; intro g hg s
    let gfull : Fin (d + 3) → K := fun r => if hr : rk ≤ r.1 then g ⟨r.1 - rk, by omega⟩ else 0
    let Ustar : Matrix (Fin m) (Fin b) K := ∑ r : Fin (d + 3), gfull r • (∑ u, E.1 r u • U u)
    let Vstar : Matrix (Fin m) (Fin b) K := ∑ r : Fin (d + 3), gfull r • (∑ u, E.1 r u • V u)
    have hUV_mem : (Ustar, Vstar) ∈ S_UV := by
      have heq : (Ustar, Vstar) = ∑ r : Fin (d + 3), gfull r • (∑ u, E.1 r u • (U u, V u)) :=
        Prod.ext (by simp [Ustar, Prod.fst_sum]) (by simp [Vstar, Prod.snd_sum])
      rw [heq]; exact S_UV.sum_mem fun r _ => S_UV.smul_mem _ (S_UV.sum_mem fun u _ =>
        S_UV.smul_mem _ (Submodule.subset_span ⟨u, rfl⟩))
    have hUstarP : Ustar * P.1ᵀ = 0 := Matrix.ext fun i l => by
      have hdecomp : (Ustar * P.1ᵀ) i l = ∑ r : Fin (d + 3), gfull r * (∑ u, E.1 r u * U' u i l) := by
        simp only [Ustar, U', Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hdecomp]
      by_cases hl : l.1 < d
      · refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : rk ≤ r.1
        · have h0 := congrFun (congrFun (hE_UL_zero r hr) i) ⟨l.1, hl⟩
          simp only [UL, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.zero_apply] at h0
          rw [h0, mul_zero]
        · simp [gfull, hr]
      · have hR := congrFun (congrFun (congrArg Prod.fst hg) i) ⟨l.1 - d, by omega⟩
        simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply] at hR
        simp only [Matrix.zero_apply]
        rw [← hR, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (d + 3) => rk ≤ r.1)]
        have hz : ∑ r ∈ Finset.univ.filter (fun r : Fin (d + 3) => ¬ rk ≤ r.1),
            gfull r * ∑ u, E.1 r u * U' u i l = 0 :=
          Finset.sum_eq_zero fun r hr => by simp [gfull, (Finset.mem_filter.mp hr).2]
        rw [hz, add_zero]; symm
        refine Finset.sum_nbij (fun s' : Fin q => (⟨rk + s'.1, by omega⟩ : Fin (d + 3)))
          (fun s' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun a _ c _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun r hr => ⟨⟨r.1 - rk, by have h' := (Finset.mem_filter.mp hr).2; omega⟩, Finset.mem_univ _,
            Fin.ext (by have h' := (Finset.mem_filter.mp hr).2; dsimp; omega)⟩)
          (fun s' _ => by
            have hge : rk ≤ rk + s'.1 := by omega
            have hsub : rk + s'.1 - rk = s'.1 := by omega
            have hl_eq : (⟨d + (l.1 - d), by omega⟩ : Fin b) = l := Fin.ext (by dsimp; omega)
            simp [gfull, hge, hsub, UR_bot, UR', UR, Matrix.sum_apply, hl_eq])
    have hUstar0 : Ustar = 0 := by
      have h1 := congrArg (· * (P⁻¹).1ᵀ) hUstarP
      have hinv : P.1ᵀ * (P⁻¹).1ᵀ = 1 := by rw [← Matrix.transpose_mul, P.inv_mul, Matrix.transpose_one]
      rw [Matrix.mul_assoc, hinv, Matrix.mul_one, Matrix.zero_mul] at h1; exact h1
    have hVstar_pure : Vstar ∈ S_pureY := by change (0, Vstar) ∈ S_UV; rwa [← hUstar0]
    have hVstarR : ∀ (i : Fin m) (l : Fin m), (Vstar * (P⁻¹).1) i ⟨d + l.1, by omega⟩ = 0 := fun i l => by
      have hdecomp : (Vstar * (P⁻¹).1) i ⟨d + l.1, by omega⟩ =
          ∑ r : Fin (d + 3), gfull r * (∑ u, E.1 r u * V' u i ⟨d + l.1, by omega⟩) := by
        simp only [Vstar, V', Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hdecomp]
      have hR := congrFun (congrFun (congrArg Prod.snd hg) i) l
      simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at hR
      rw [← hR, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (d + 3) => rk ≤ r.1)]
      have hz : ∑ r ∈ Finset.univ.filter (fun r : Fin (d + 3) => ¬ rk ≤ r.1),
          gfull r * ∑ u, E.1 r u * V' u i ⟨d + l.1, by omega⟩ = 0 :=
        Finset.sum_eq_zero fun r hr => by simp [gfull, (Finset.mem_filter.mp hr).2]
      rw [hz, add_zero]; symm
      refine Finset.sum_nbij (fun s' : Fin q => (⟨rk + s'.1, by omega⟩ : Fin (d + 3)))
        (fun s' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun a _ c _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun r hr => ⟨⟨r.1 - rk, by have h' := (Finset.mem_filter.mp hr).2; omega⟩, Finset.mem_univ _,
          Fin.ext (by have h' := (Finset.mem_filter.mp hr).2; dsimp; omega)⟩)
        (fun s' _ => by
          have hge : rk ≤ rk + s'.1 := by omega
          have hsub : rk + s'.1 - rk = s'.1 := by omega
          simp [gfull, hge, hsub, VR_bot, VR', VR, Matrix.sum_apply])
    have hVstar_rows : ∀ i : Fin m, Vstar i ∈ Submodule.span K (Set.range n) := fun i => by
      let Q : Matrix (Fin m) (Fin b) K := Vstar * (P⁻¹).1
      have hrec : Vstar i = ∑ j : Fin d, Q i ⟨j.1, by omega⟩ • n j := funext fun col => by
        have hVP : Vstar = Q * P.1 := by
          dsimp only [Q]; rw [Matrix.mul_assoc, show (P⁻¹).1 * P.1 = 1 from P.inv_mul, Matrix.mul_one]
        conv_lhs => rw [hVP]
        simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin b => t.1 < d)]
        have hz : ∑ t ∈ Finset.univ.filter (fun t : Fin b => ¬ t.1 < d), Q i t * P.1 t col = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have hge : ¬ t.1 < d := (Finset.mem_filter.mp ht).2
            have ht_eq : (⟨d + (t.1 - d), by omega⟩ : Fin b) = t := Fin.ext (by dsimp; omega)
            rw [← ht_eq]; dsimp only [Q]; rw [hVstarR i ⟨t.1 - d, by omega⟩, zero_mul]
        rw [hz, add_zero]; symm
        refine Finset.sum_nbij (fun j : Fin d => (⟨j.1, by omega⟩ : Fin b))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun a _ c _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun t ht => ⟨⟨t.1, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun j _ => by rw [congrFun (hP_rows j) col])
      rw [hrec]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hVstar0 : Vstar = 0 := hH₂_kill (Submodule.span K (Set.range n)) hn_avoid Vstar hVstar_pure hVstar_rows
    have h0 := Fintype.linearIndependent_iff.mp hli_E gfull (Prod.ext
      (by simpa [Ustar, Prod.fst_sum] using hUstar0)
      (by simpa [Vstar, Prod.snd_sum] using hVstar0)) ⟨rk + s.1, by omega⟩
    have hge : rk ≤ rk + s.1 := by omega
    have hsub : rk + s.1 - rk = s.1 := by omega
    simpa [gfull, hge, hsub, Fin.eta] using h0
  -- Solve the `q ≤ 2` constraints on `(XR, YR) ∈ M_m(K) × M_m(K)` for target `T`!
  have hsq_sol : ∃ XR YR : Matrix (Fin m) (Fin m) K, XR * YRᵀ = T ∧
      ∀ s : Fin q, matDot (UR_bot s) XR + matDot (VR_bot s) YR = c' ⟨rk + s.1, by omega⟩ := by
    by_cases hq0 : q = 0
    · exact ⟨T, 1, by simp, fun s => absurd s.isLt (by omega)⟩
    · by_cases hq1 : q = 1
      · have hne : UR_bot ⟨0, by omega⟩ ≠ 0 ∨ VR_bot ⟨0, by omega⟩ ≠ 0 := by
          by_contra h0; push Not at h0
          exact hbot_li.ne_zero ⟨0, by omega⟩ (Prod.ext h0.1 h0.2)
        obtain ⟨XR, YR, hXY, hc⟩ := matmul_mm_codim1_surjective (by omega)
          (UR_bot ⟨0, by omega⟩) (VR_bot ⟨0, by omega⟩) T hne (c' ⟨rk, by omega⟩)
        exact ⟨XR, YR, hXY, fun s => by
          have hs : s = ⟨0, by omega⟩ := Fin.ext (by omega)
          subst hs; simpa using hc⟩
      · have hq2 : q = 2 := by omega
        have hli2 : LinearIndependent K ![(UR_bot ⟨0, by omega⟩, VR_bot ⟨0, by omega⟩),
            (UR_bot ⟨1, by omega⟩, VR_bot ⟨1, by omega⟩)] := by
          have h := hbot_li.comp (fun s : Fin 2 => (⟨s.1, by omega⟩ : Fin q))
            (fun a c h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          convert h using 1; funext s; fin_cases s <;> rfl
        obtain ⟨XR, YR, hXY, hc0, hc1⟩ := matmul_mm_codim2_surjective_unless_rank_m_sub_1 (by omega)
          (UR_bot ⟨0, by omega⟩) (VR_bot ⟨0, by omega⟩) (UR_bot ⟨1, by omega⟩) (VR_bot ⟨1, by omega⟩)
          T hker_ne1 hli2 (c' ⟨rk, by omega⟩) (c' ⟨rk + 1, by omega⟩)
        exact ⟨XR, YR, hXY, fun s => by
          by_cases hs0 : s.1 = 0
          · have hs : s = ⟨0, by omega⟩ := Fin.ext hs0; rw [hs]; simpa using hc0
          · have hlt2 : s.1 < 2 := hq2 ▸ s.isLt
            have hs : s = ⟨1, hq2.symm ▸ (by decide : 1 < 2)⟩ := Fin.ext (by dsimp; omega)
            rw [hs]; exact hc1⟩
  obtain ⟨XR, YR, hXYR, hbot_eq⟩ := hsq_sol
  -- Absorb the first `rk` rows via `XL ∈ K^{m × d}`!
  let UL_top : Fin rk → Matrix (Fin m) (Fin d) K := fun i => UL' ⟨i.1, by omega⟩
  obtain ⟨XL, hXL⟩ := matDot_surj_of_li UL_top hE_UL_li (fun i =>
    c' ⟨i.1, by omega⟩ - matDot (UR' ⟨i.1, by omega⟩) XR - matDot (VR' ⟨i.1, by omega⟩) YR)
  -- Assemble `X' = [XL | XR]`, `Y' = [0 | YR]`, `X = X' * P`, `Y = Y' * (P⁻¹)ᵀ`!
  let X' : Matrix (Fin m) (Fin b) K := Matrix.of fun i l =>
    if hl : l.1 < d then XL i ⟨l.1, hl⟩ else XR i ⟨l.1 - d, by omega⟩
  let Y' : Matrix (Fin m) (Fin b) K := Matrix.of fun i l =>
    if hl : l.1 < d then 0 else YR i ⟨l.1 - d, by omega⟩
  let X : Matrix (Fin m) (Fin b) K := X' * P.1
  let Y : Matrix (Fin m) (Fin b) K := Y' * (P⁻¹).1ᵀ
  have hXY' : X' * Y'ᵀ = T := Matrix.ext fun i j => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin b => l.1 < d)]
    have hz : ∑ l ∈ Finset.univ.filter (fun l : Fin b => l.1 < d), X' i l * Y' j l = 0 :=
      Finset.sum_eq_zero fun l hl => by simp [Y', (Finset.mem_filter.mp hl).2]
    rw [hz, zero_add]
    have hR : ∑ l ∈ Finset.univ.filter (fun l : Fin b => ¬ l.1 < d), X' i l * Y' j l = (XR * YRᵀ) i j := by
      symm; simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_nbij (fun l : Fin m => (⟨d + l.1, by omega⟩ : Fin b))
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun a _ c _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun l hl => ⟨⟨l.1 - d, by have h' := (Finset.mem_filter.mp hl).2; omega⟩, Finset.mem_univ _,
          Fin.ext (by have h' := (Finset.mem_filter.mp hl).2; dsimp; omega)⟩)
        (fun l _ => by
          have hnot : ¬ d + l.1 < d := by omega
          have hsub : d + l.1 - d = l.1 := by omega
          simp only [X', Y', Matrix.of_apply, hnot, ↓reduceDIte, hsub, Fin.eta])
    rw [hR, hXYR]
  have hXY : X * Yᵀ = T := by
    calc X * Yᵀ = X' * (P.1 * (P⁻¹).1) * Y'ᵀ := by
          simp only [X, Y, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = X' * Y'ᵀ := by rw [show P.1 * (P⁻¹).1 = 1 from P.mul_inv, Matrix.mul_one]
      _ = T := hXY'
  have hdot_right : ∀ (M A : Matrix (Fin m) (Fin b) K) (Q : Matrix (Fin b) (Fin b) K),
      matDot M (A * Q) = matDot (M * Qᵀ) A := fun M A Q => by
    simp only [matDot, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => by ring
  have hdot_split : ∀ r : Fin (d + 3),
      matDot (U r) X + matDot (V r) Y = matDot (UL r) XL + matDot (UR r) XR + matDot (VR r) YR := fun r => by
    have hU : matDot (U r) X = matDot (U' r) X' := hdot_right (U r) X' P.1
    have hV : matDot (V r) Y = matDot (V' r) Y' := by
      change matDot (V r) (Y' * (P⁻¹).1ᵀ) = matDot (V' r) Y'
      have h := hdot_right (V r) Y' (P⁻¹).1ᵀ; simpa [V', Matrix.transpose_transpose] using h
    have hU_sp : matDot (U' r) X' = matDot (UL r) XL + matDot (UR r) XR := by
      simp only [matDot]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin b => l.1 < d)]
      congr 1
      · symm; refine Finset.sum_nbij (fun j : Fin d => (⟨j.1, by omega⟩ : Fin b))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
          (fun a _ c _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun l hl => ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun j _ => by simp only [UL, X', Matrix.of_apply, j.isLt, ↓reduceDIte, Fin.eta])
      · symm; refine Finset.sum_nbij (fun l : Fin m => (⟨d + l.1, by omega⟩ : Fin b))
          (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun a _ c _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun l hl => ⟨⟨l.1 - d, by have h' := (Finset.mem_filter.mp hl).2; omega⟩, Finset.mem_univ _,
            Fin.ext (by have h' := (Finset.mem_filter.mp hl).2; dsimp; omega)⟩)
          (fun l _ => by
            have hnot : ¬ d + l.1 < d := by omega
            have hsub : d + l.1 - d = l.1 := by omega
            simp only [UR, X', Matrix.of_apply, hnot, ↓reduceDIte, hsub, Fin.eta])
    have hV_sp : matDot (V' r) Y' = matDot (VR r) YR := by
      simp only [matDot]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin b => l.1 < d)]
      have hz : ∑ l ∈ Finset.univ.filter (fun l : Fin b => l.1 < d), V' r i l * Y' i l = 0 :=
        Finset.sum_eq_zero fun l hl => by simp [Y', (Finset.mem_filter.mp hl).2]
      rw [hz, zero_add]; symm
      refine Finset.sum_nbij (fun l : Fin m => (⟨d + l.1, by omega⟩ : Fin b))
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun a _ c _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun l hl => ⟨⟨l.1 - d, by have h' := (Finset.mem_filter.mp hl).2; omega⟩, Finset.mem_univ _,
          Fin.ext (by have h' := (Finset.mem_filter.mp hl).2; dsimp; omega)⟩)
        (fun l _ => by
          have hnot : ¬ d + l.1 < d := by omega
          have hsub : d + l.1 - d = l.1 := by omega
          simp only [VR, Y', Matrix.of_apply, hnot, ↓reduceDIte, hsub, Fin.eta])
    rw [hU, hV, hU_sp, hV_sp]
  have hcon_E : ∀ r : Fin (d + 3),
      matDot (UL' r) XL + matDot (UR' r) XR + matDot (VR' r) YR = c' r := fun r => by
    by_cases hr : r.1 < rk
    · have h := hXL ⟨r.1, hr⟩
      have hidx : (⟨r.1, by omega⟩ : Fin (d + 3)) = r := Fin.ext rfl
      simp only [UL_top, hidx] at h; rw [h]; ring
    · have hUL0 : UL' r = 0 := hE_UL_zero r (by omega)
      rw [hUL0, matDot_comm 0]
      simp only [matDot, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      have h := hbot_eq ⟨r.1 - rk, by omega⟩
      have hidx : (⟨rk + (r.1 - rk), by omega⟩ : Fin (d + 3)) = r := Fin.ext (by dsimp; omega)
      change matDot (UR' ⟨rk + (r.1 - rk), by omega⟩) XR + matDot (VR' ⟨rk + (r.1 - rk), by omega⟩) YR =
        c' ⟨rk + (r.1 - rk), by omega⟩ at h
      rwa [hidx] at h
  have hcon_orig := eq_of_unit_row_transform_eq E (fun s => matDot (U s) X + matDot (V s) Y) c fun r => by
    have hlhs : ∑ s : Fin (d + 3), E.1 r s * (matDot (U s) X + matDot (V s) Y) =
        matDot (UL' r) XL + matDot (UR' r) XR + matDot (VR' r) YR := by
      simp_rw [hdot_split]
      simp only [UL', UR', VR', matDot, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · congr 1
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by ring
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hlhs]; exact hcon_E r
  exact ⟨X, Y, hXY, hcon_orig⟩

/-- **Track 41 Front A Flagship Theorem:** Universal codimension-`(b - m + 3)` surjectivity of
rectangular matrix multiplication `(X, Y) ↦ X * Yᵀ` for ALL `4 ≤ m < b` over EVERY field `K`
(characteristic-free, including `𝔽₂`)! -/
theorem matmul_surjective_of_codim_le_b_sub_m_add_3 {K : Type*} [Field K] {m b : ℕ}
    (hm : 4 ≤ m) (hmb : m < b)
    (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (hW : 2 * m * b - (b - m + 3) ≤ finrank K W)
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T := by
  classical
  -- Step 1: If codim ≤ b - m + 2, delegate immediately to Track 37!
  by_cases hle2 : 2 * m * b - (b - m + 2) ≤ finrank K W
  · exact Track37.matmul_surjective_of_codim_le_b_sub_m_add_2 (by omega) hmb z₀ W hle2 T
  -- Step 2: Exact codimension `b - m + 3 = d + 3`; write `b = m + d` (`1 ≤ d`).
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = m + d := ⟨b - m, by omega⟩
  have hd : 1 ≤ d := by omega
  have hW_eq : finrank K W = 2 * m * (m + d) - (d + 3) := by
    have hdom : finrank K W ≤ 2 * m * (m + d) := by
      have h := Submodule.finrank_le W
      rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self,
        Fintype.card_fin, Fintype.card_fin] at h
      calc finrank K W ≤ m * (m + d) * 1 + m * (m + d) * 1 := h
        _ = 2 * m * (m + d) := by ring
    have hsub : m + d - m = d := by omega
    rw [hsub] at hW hle2; omega
  have hk_le : d + 3 ≤ 2 * m * (m + d) := by nlinarith
  obtain ⟨U, V, hli, hW_iff⟩ := exists_pair_frob_constraints W hk_le hW_eq
  let c : Fin (d + 3) → K := fun r => matDot (U r) z₀.1 + matDot (V r) z₀.2
  have hfinish : (∃ X Y : Matrix (Fin m) (Fin (m + d)) K, X * Yᵀ = T ∧
      ∀ r : Fin (d + 3), matDot (U r) X + matDot (V r) Y = c r) →
      ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T := fun ⟨X, Y, hXY, hcon⟩ => by
    refine ⟨(X - z₀.1, Y - z₀.2), (hW_iff _).mpr fun r => ?_, ?_⟩
    · have h1 : matDot (U r) (X - z₀.1) = matDot (U r) X - matDot (U r) z₀.1 := by
        rw [sub_eq_add_neg, matDot_add_right, show -z₀.1 = (-1 : K) • z₀.1 by simp,
          matDot_smul_right]; ring
      have h2 : matDot (V r) (Y - z₀.2) = matDot (V r) Y - matDot (V r) z₀.2 := by
        rw [sub_eq_add_neg, matDot_add_right, show -z₀.2 = (-1 : K) • z₀.2 by simp,
          matDot_smul_right]; ring
      rw [h1, h2]; have hr := hcon r; dsimp only [c] at hr
      calc matDot (U r) X - matDot (U r) z₀.1 + (matDot (V r) Y - matDot (V r) z₀.2)
          = (matDot (U r) X + matDot (V r) Y) - (matDot (U r) z₀.1 + matDot (V r) z₀.2) := by ring
        _ = 0 := by rw [hr, sub_self]
    · simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel]; exact hXY
  -- Step 3: If `rank(T) = m - 1` (`finrank ker T = 1`), close unconditionally via Section 1.5!
  by_cases hker1 : finrank K (LinearMap.ker T.mulVecLin) = 1
  · exact hfinish (matmul_rank_m_sub_1_codim_b_sub_m_add_3 hm hd U V c hli T hker1)
  -- Step 4: Check split dimensions `d_X = finrank (span U)`, `d_Y = finrank (span V)`!
  let SU := Submodule.span K (Set.range U)
  let SV := Submodule.span K (Set.range V)
  by_cases hdY_le : finrank K SV ≤ d
  · -- `m * b - finrank (ker (projX|_{W})) = finrank SV ≤ d = b - m`: delegate to `matmul_surjective_from_left_split_lt_b`!
    have hkerX_dim : m * (m + d) - finrank K (LinearMap.ker ((LinearMap.fst K _ _).comp W.subtype)) ≤ m + d - m := by
      let eK : LinearMap.ker ((LinearMap.fst K _ _).comp W.subtype) ≃ₗ[K] matFrobPerp SV :=
        { toFun := fun p => ⟨p.1.1.2, fun M hM => by
            obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hM
            have hw : ∀ r : Fin (d + 3), matDot (V r) p.1.1.2 = 0 := fun r => by
              have h := (hW_iff p.1.1).mp p.1.2 r
              have hp0 : p.1.1.1 = 0 := p.2
              rw [hp0] at h; simpa [matDot] using h
            rw [matDot_comm]
            have hlin : matDot (∑ r, g r • V r) p.1.1.2 = ∑ r, g r * matDot (V r) p.1.1.2 := by
              simp only [matDot, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
              calc ∑ i : Fin m, ∑ l : Fin (m + d), ∑ r : Fin (d + 3), g r * V r i l * p.1.1.2 i l
                  = ∑ i : Fin m, ∑ r : Fin (d + 3), ∑ l : Fin (m + d), g r * (V r i l * p.1.1.2 i l) :=
                    Finset.sum_congr rfl fun i _ => by
                      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
                _ = ∑ r : Fin (d + 3), ∑ i : Fin m, ∑ l : Fin (m + d), g r * (V r i l * p.1.1.2 i l) := Finset.sum_comm
            rw [hlin]; exact Finset.sum_eq_zero fun r _ => by rw [hw r, mul_zero]⟩
          invFun := fun Y => ⟨⟨(0, Y.1), (hW_iff (0, Y.1)).mpr fun r => by
            have h0 : matDot (V r) Y.1 = 0 := by rw [matDot_comm]; exact Y.2 (V r) (Submodule.subset_span ⟨r, rfl⟩)
            change matDot (U r) 0 + matDot (V r) Y.1 = 0
            rw [matDot_comm _ 0, matDot_zero_left, zero_add, h0]⟩, rfl⟩
          left_inv := fun ⟨⟨⟨u, v⟩, hw⟩, hu⟩ => by apply Subtype.ext; apply Subtype.ext; exact Prod.ext hu.symm rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hperp := finrank_add_finrank_matFrobPerp SV
      rw [LinearEquiv.finrank_eq eK]; omega
    exact matmul_surjective_from_left_split_lt_b (by omega) z₀ W (d + 3) (by omega) (by omega) hkerX_dim T
  · by_cases hdX_le : finrank K SU ≤ d
    · -- Exact `(X, Y, T) ↦ (Y, X, Tᵀ)` symmetry of the `d_Y ≤ d` branch!
      let swapMap : (Matrix (Fin m) (Fin (m + d)) K × Matrix (Fin m) (Fin (m + d)) K) ≃ₗ[K]
          (Matrix (Fin m) (Fin (m + d)) K × Matrix (Fin m) (Fin (m + d)) K) :=
        { toFun := fun p => (p.2, p.1), invFun := fun p => (p.2, p.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let Wswap := W.map swapMap.toLinearMap
      have hWswap_dim : 2 * m * (m + d) - (d + 3) ≤ finrank K Wswap := by
        rw [← LinearEquiv.finrank_eq (swapMap.submoduleMap W)]; omega
      have hkerX_dim : m * (m + d) - finrank K (LinearMap.ker ((LinearMap.fst K _ _).comp Wswap.subtype)) ≤ m + d - m := by
        let eK : LinearMap.ker ((LinearMap.fst K _ _).comp Wswap.subtype) ≃ₗ[K] matFrobPerp SU :=
          { toFun := fun p => ⟨p.1.1.2, fun M hM => by
              obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hM
              have hwW : (p.1.1.2, p.1.1.1) ∈ W := by
                rcases p.1.2 with ⟨q, hq, hEq⟩
                have : q = (p.1.1.2, p.1.1.1) := by
                  have h1 : q.2 = p.1.1.1 := congrArg Prod.fst hEq
                  have h2 : q.1 = p.1.1.2 := congrArg Prod.snd hEq
                  exact Prod.ext h2 h1
                rwa [← this]
              have hw : ∀ r : Fin (d + 3), matDot (U r) p.1.1.2 = 0 := fun r => by
                have h := (hW_iff _).mp hwW r
                have hp0 : p.1.1.1 = 0 := p.2
                rw [hp0] at h; simpa [matDot] using h
              rw [matDot_comm]
              have hlin : matDot (∑ r, g r • U r) p.1.1.2 = ∑ r, g r * matDot (U r) p.1.1.2 := by
                simp only [matDot, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
                calc ∑ i : Fin m, ∑ l : Fin (m + d), ∑ r : Fin (d + 3), g r * U r i l * p.1.1.2 i l
                    = ∑ i : Fin m, ∑ r : Fin (d + 3), ∑ l : Fin (m + d), g r * (U r i l * p.1.1.2 i l) :=
                      Finset.sum_congr rfl fun i _ => by
                        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
                  _ = ∑ r : Fin (d + 3), ∑ i : Fin m, ∑ l : Fin (m + d), g r * (U r i l * p.1.1.2 i l) := Finset.sum_comm
              rw [hlin]; exact Finset.sum_eq_zero fun r _ => by rw [hw r, mul_zero]⟩
            invFun := fun X => ⟨⟨(0, X.1), ⟨(X.1, 0), (hW_iff (X.1, 0)).mpr fun r => by
              have h0 : matDot (U r) X.1 = 0 := by rw [matDot_comm]; exact X.2 (U r) (Submodule.subset_span ⟨r, rfl⟩)
              change matDot (U r) X.1 + matDot (V r) 0 = 0
              rw [h0, matDot_comm _ 0, matDot_zero_left, add_zero], rfl⟩⟩, rfl⟩
            left_inv := fun ⟨⟨⟨u, v⟩, hw⟩, hu⟩ => by apply Subtype.ext; apply Subtype.ext; exact Prod.ext hu.symm rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hperp := finrank_add_finrank_matFrobPerp SU
        rw [LinearEquiv.finrank_eq eK]; omega
      obtain ⟨w', hw', hprod'⟩ :=
        matmul_surjective_from_left_split_lt_b (by omega) (z₀.2, z₀.1) Wswap (d + 3) (by omega) hWswap_dim hkerX_dim Tᵀ
      rcases hw' with ⟨w, hwW, rfl⟩
      refine ⟨w, hwW, ?_⟩
      have h1 := congrArg Matrix.transpose hprod'
      simpa [swapMap, Matrix.transpose_mul, Matrix.transpose_transpose] using h1
    · -- Step 5: `d_X ≥ d + 1`, `d_Y ≥ d + 1`, `finrank ker T ≠ 1`!
      have hdX : d + 1 ≤ finrank K SU := by omega
      have hdY : d + 1 ≤ finrank K SV := by omega
      by_cases hCase1 : ∃ v : Fin (m + d) → K, 2 ≤ finrank K (SU.map (evalMatRight v))
      · exact hfinish (matmul_case_rank_ge_d_add_1_U hm hd U V c hli T hker1 hdX hCase1)
      · by_cases hCase2 : ∃ v : Fin (m + d) → K, 2 ≤ finrank K (SV.map (evalMatRight v))
        · have hli_swap : LinearIndependent K (fun r : Fin (d + 3) => (V r, U r)) := by
            rw [Fintype.linearIndependent_iff]; intro g hg
            refine Fintype.linearIndependent_iff.mp hli g (Prod.ext ?_ ?_)
            · simpa [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd] using congrArg Prod.snd hg
            · simpa [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd] using congrArg Prod.fst hg
          have hkerT_ne1 : finrank K (LinearMap.ker Tᵀ.mulVecLin) ≠ 1 := by
            have h1 := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
            have h2 := LinearMap.finrank_range_add_finrank_ker Tᵀ.mulVecLin
            have hrk : finrank K (LinearMap.range Tᵀ.mulVecLin) = finrank K (LinearMap.range T.mulVecLin) :=
              Matrix.rank_transpose T
            rw [Module.finrank_fin_fun] at h1 h2; omega
          obtain ⟨Y, X, hYX, hcon⟩ := matmul_case_rank_ge_d_add_1_U hm hd V U c hli_swap Tᵀ hkerT_ne1 hdY hCase2
          refine hfinish ⟨X, Y, ?_, fun r => by rw [add_comm]; exact hcon r⟩
          have h1 := congrArg Matrix.transpose hYX
          simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h1
        · -- Step 6 (Case 3): Both `SU` and `SV` have pointwise rank `≤ 1`!
          push Not at hCase1 hCase2
          have hU_le1 : ∀ v : Fin (m + d) → K, finrank K (SU.map (evalMatRight v)) ≤ 1 := fun v => by
            have := hCase1 v; omega
          have hV_le1 : ∀ v : Fin (m + d) → K, finrank K (SV.map (evalMatRight v)) ≤ 1 := fun v => by
            have := hCase2 v; omega
          obtain ⟨a, ha_ne, ha_U⟩ := rank_one_rigidity_subspace SU (by omega) hU_le1
          obtain ⟨bv, hbv_ne, hbv_V⟩ := rank_one_rigidity_subspace SV (by omega) hV_le1
          have hw_ex : ∀ r : Fin (d + 3), ∃ w : Fin (m + d) → K, U r = Matrix.of fun i j => a i * w j :=
            fun r => ha_U (U r) (Submodule.subset_span ⟨r, rfl⟩)
          have hz_ex : ∀ r : Fin (d + 3), ∃ z : Fin (m + d) → K, V r = Matrix.of fun i j => bv i * z j :=
            fun r => hbv_V (V r) (Submodule.subset_span ⟨r, rfl⟩)
          choose w hw_eq using hw_ex
          choose z hz_eq using hz_ex
          have hli_wz : LinearIndependent K (fun r : Fin (d + 3) => (w r, z r)) := by
            rw [Fintype.linearIndependent_iff]; intro g hg
            refine Fintype.linearIndependent_iff.mp hli g (Prod.ext ?_ ?_)
            · exact Matrix.ext fun i l => by
                have h := congrFun (congrArg Prod.fst hg) l
                simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                  Pi.zero_apply] at h
                simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
                  hw_eq, Matrix.of_apply, Matrix.zero_apply]
                calc ∑ r, g r * (a i * w r l) = a i * ∑ r, g r * w r l := by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                  _ = 0 := by rw [h, mul_zero]
            · exact Matrix.ext fun i l => by
                have h := congrFun (congrArg Prod.snd hg) l
                simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                  Pi.zero_apply] at h
                simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
                  hz_eq, Matrix.of_apply, Matrix.zero_apply]
                calc ∑ r, g r * (bv i * z r l) = bv i * ∑ r, g r * z r l := by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                  _ = 0 := by rw [h, mul_zero]
          have hdX_w : 2 ≤ finrank K (Submodule.span K (Set.range w)) := by
            let rank1Map : (Fin (m + d) → K) →ₗ[K] Matrix (Fin m) (Fin (m + d)) K :=
              { toFun := fun u => Matrix.of fun i j => a i * u j
                map_add' := fun _ _ => Matrix.ext fun _ _ => by simp [mul_add]
                map_smul' := fun _ _ => Matrix.ext fun _ _ => by simp; ring }
            have hmap : (Submodule.span K (Set.range w)).map rank1Map = SU := by
              apply le_antisymm
              · rintro _ ⟨u, hu, rfl⟩
                obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hu
                rw [map_sum]; exact SU.sum_mem fun r _ => by
                  rw [map_smul]; change g r • (Matrix.of fun i j => a i * w r j) ∈ SU
                  rw [← hw_eq r]; exact SU.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
              · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
                exact ⟨w r, Submodule.subset_span ⟨r, rfl⟩, (hw_eq r).symm⟩
            have hle := Submodule.finrank_map_le rank1Map (Submodule.span K (Set.range w))
            rw [hmap] at hle; omega
          obtain ⟨L, hL0⟩ := exists_unit_row0 (by omega : 0 < m) a ha_ne
          obtain ⟨R, hR0⟩ := exists_unit_row0 (by omega : 0 < m) bv hbv_ne
          let T' : Matrix (Fin m) (Fin m) K := L.1 * T * R.1ᵀ
          obtain ⟨x₀, y₀, hx0, hy0, hdot, hcon_wz⟩ :=
            kb_hits_nonzero_target_of_codim_le_b_sub_1 (by omega : d + 3 ≤ m + d - 1) w z c hli_wz hdX_w
              (T' ⟨0, by omega⟩ ⟨0, by omega⟩)
          obtain ⟨X', Y', hX'0, hY'0, hX'Y'⟩ := schur_extend_mb (by omega : 1 ≤ m) (by omega : m < m + d) T' x₀ y₀ hx0 hy0 hdot
          refine hfinish ⟨(L⁻¹).1 * X', (R⁻¹).1 * Y', ?_, fun r => ?_⟩
          · calc (L⁻¹).1 * X' * ((R⁻¹).1 * Y')ᵀ
                = (L⁻¹).1 * (X' * Y'ᵀ) * (R⁻¹).1ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
              _ = (L⁻¹).1 * (L.1 * T * R.1ᵀ) * (R⁻¹).1ᵀ := by rw [hX'Y']
              _ = ((L⁻¹).1 * L.1) * T * (R.1ᵀ * (R⁻¹).1ᵀ) := by simp only [Matrix.mul_assoc]
              _ = T := by
                  have hL : (L⁻¹).1 * L.1 = 1 := L.inv_mul
                  have hR : R.1ᵀ * (R⁻¹).1ᵀ = 1 := by rw [← Matrix.transpose_mul, R.inv_mul, Matrix.transpose_one]
                  rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
          · have hdot_rank1 : ∀ (P : Units (Matrix (Fin m) (Fin m) K)) (u : Fin m → K)
                (hP : P.1 ⟨0, by omega⟩ = u) (v : Fin (m + d) → K) (Z : Matrix (Fin m) (Fin (m + d)) K),
                matDot (Matrix.of fun i l => u i * v l) ((P⁻¹).1 * Z) = dotProduct v (Z ⟨0, by omega⟩) :=
              fun P u hP v Z => by
                simp only [matDot, Matrix.of_apply, Matrix.mul_apply, dotProduct, Finset.mul_sum]
                have h1 : ∑ i : Fin m, ∑ l : Fin (m + d), ∑ j : Fin m, u i * v l * ((P⁻¹).1 i j * Z j l) =
                    ∑ l : Fin (m + d), v l * ∑ j : Fin m, (∑ i : Fin m, P.1 ⟨0, by omega⟩ i * (P⁻¹).1 i j) * Z j l := by
                  calc ∑ i : Fin m, ∑ l : Fin (m + d), ∑ j : Fin m, u i * v l * ((P⁻¹).1 i j * Z j l)
                      = ∑ l : Fin (m + d), ∑ i : Fin m, ∑ j : Fin m, u i * v l * ((P⁻¹).1 i j * Z j l) := Finset.sum_comm
                    _ = ∑ l : Fin (m + d), v l * ∑ j : Fin m, (∑ i : Fin m, P.1 ⟨0, by omega⟩ i * (P⁻¹).1 i j) * Z j l :=
                        Finset.sum_congr rfl fun l _ => by
                          rw [Finset.sum_comm, Finset.mul_sum]
                          refine Finset.sum_congr rfl fun j _ => ?_
                          rw [Finset.sum_mul, Finset.mul_sum]
                          exact Finset.sum_congr rfl fun i _ => by rw [congrFun hP i]; ring
                rw [h1]
                refine Finset.sum_congr rfl fun l _ => ?_
                have hPinv : ∀ j : Fin m, ∑ i : Fin m, P.1 ⟨0, by omega⟩ i * (P⁻¹).1 i j =
                    if (⟨0, by omega⟩ : Fin m) = j then 1 else 0 := fun j => by
                  have h := congrFun (congrFun P.mul_inv ⟨0, by omega⟩) j
                  simpa [Matrix.mul_apply, Matrix.one_apply] using h
                simp_rw [hPinv]
                rw [Finset.sum_eq_single ⟨0, by omega⟩]
                · simp
                · intro j _ hj; simp [hj.symm]
                · intro hm'; exact absurd (Finset.mem_univ _) hm'
            rw [hw_eq r, hz_eq r, hdot_rank1 L a hL0 (w r) X', hdot_rank1 R bv hR0 (z r) Y', hX'0, hY'0]
            exact hcon_wz r

/-- **Exact Minimal Avoiding Codimension for ALL `4 × b` Rectangular Matrices (`b ≥ 5`, Every Field `K`):**
`minAvoidCodim(4, b, K) = b`! Every codim `≤ b - 1` affine subspace is surjective, while Track 20's
codim-`b` zero-row witness avoids `I_4`! -/
theorem matmul_m4_rect_exact_min_avoid_codim {K : Type*} [Field K] {b : ℕ} (hb : 5 ≤ b) :
    (∀ (z₀ : Matrix (Fin 4) (Fin b) K × Matrix (Fin 4) (Fin b) K)
       (W : Submodule K (Matrix (Fin 4) (Fin b) K × Matrix (Fin 4) (Fin b) K)),
       2 * 4 * b - (b - 1) ≤ finrank K W →
       ∀ T : Matrix (Fin 4) (Fin 4) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 4) (Fin b) K × Matrix (Fin 4) (Fin b) K)
       (W : Submodule K (Matrix (Fin 4) (Fin b) K × Matrix (Fin 4) (Fin b) K))
       (T : Matrix (Fin 4) (Fin 4) K),
       finrank K W + b = 2 * 4 * b ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) :=
  ⟨fun z₀ W hW T => matmul_surjective_of_codim_le_b_sub_m_add_3 (le_refl 4) (by omega) z₀ W
      (by have hsub : b - 4 + 3 = b - 1 := by omega
          rw [hsub]; exact hW) T,
   Track20.matmul_rect_zero_row_avoiding_witness (by omega) (by omega)⟩

/-- **Flagship `OPEN_PROBLEMS.md #6` Closure at `(4, 5)`:** `minAvoidCodim(4, 5, K) = 5` over EVERY field `K`! -/
theorem matmul_45_exact_min_avoid_codim {K : Type*} [Field K] :
    (∀ (z₀ : Matrix (Fin 4) (Fin 5) K × Matrix (Fin 4) (Fin 5) K)
       (W : Submodule K (Matrix (Fin 4) (Fin 5) K × Matrix (Fin 4) (Fin 5) K)),
       36 ≤ finrank K W →
       ∀ T : Matrix (Fin 4) (Fin 4) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 4) (Fin 5) K × Matrix (Fin 4) (Fin 5) K)
       (W : Submodule K (Matrix (Fin 4) (Fin 5) K × Matrix (Fin 4) (Fin 5) K))
       (T : Matrix (Fin 4) (Fin 4) K),
       finrank K W + 5 = 40 ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) :=
  matmul_m4_rect_exact_min_avoid_codim (le_refl 5)

/-- **Tightened Bracket at `(5, 6)` (`OPEN_PROBLEMS.md #6`):** `minAvoidCodim(5, 6, K) ∈ [5, 6]` over EVERY field `K`
(upgraded from `[4, 6]` in Track 37)! -/
theorem matmul_56_min_avoid_codim_bracket_5_6 {K : Type*} [Field K] :
    (∀ (z₀ : Matrix (Fin 5) (Fin 6) K × Matrix (Fin 5) (Fin 6) K)
       (W : Submodule K (Matrix (Fin 5) (Fin 6) K × Matrix (Fin 5) (Fin 6) K)),
       56 ≤ finrank K W →
       ∀ T : Matrix (Fin 5) (Fin 5) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 5) (Fin 6) K × Matrix (Fin 5) (Fin 6) K)
       (W : Submodule K (Matrix (Fin 5) (Fin 6) K × Matrix (Fin 5) (Fin 6) K))
       (T : Matrix (Fin 5) (Fin 5) K),
       finrank K W + 6 = 60 ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) :=
  ⟨fun z₀ W hW T => matmul_surjective_of_codim_le_b_sub_m_add_3 (by omega) (by omega) z₀ W hW T,
   Track20.matmul_rect_zero_row_avoiding_witness (by omega) (by omega)⟩

/-- **Tightened Bracket at `(6, 7)` (`OPEN_PROBLEMS.md #6`):** `minAvoidCodim(6, 7, K) ∈ [5, 6]` over EVERY field `K`
(upgraded from `[4, 6]` in Track 37, combining universal codim-4 surjectivity with Track 20's sub-`b` codim-6 witness)! -/
theorem matmul_67_min_avoid_codim_bracket_5_6 {K : Type*} [Field K] :
    (∀ (z₀ : Matrix (Fin 6) (Fin 7) K × Matrix (Fin 6) (Fin 7) K)
       (W : Submodule K (Matrix (Fin 6) (Fin 7) K × Matrix (Fin 6) (Fin 7) K)),
       80 ≤ finrank K W →
       ∀ T : Matrix (Fin 6) (Fin 6) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 6) (Fin 7) K × Matrix (Fin 6) (Fin 7) K)
       (W : Submodule K (Matrix (Fin 6) (Fin 7) K × Matrix (Fin 6) (Fin 7) K))
       (T : Matrix (Fin 6) (Fin 6) K),
       finrank K W + 6 = 84 ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) :=
  ⟨fun z₀ W hW T => matmul_surjective_of_codim_le_b_sub_m_add_3 (by omega) (by omega) z₀ W hW T,
   Track20.matmul_rect_upper_triangular_avoiding_witness (by omega) (by omega) (by omega)⟩

/-- **Finite-Field Avoiding-Cover Lower Bound (`4 ≤ m < b`):**
every avoiding affine cover of `M_{m×b}(K) × M_{m×b}(K)` has size `≥ |K|^{b - m + 4}`
(strictly upgrading Track 37's `|K|^{b - m + 3}` across all `4 ≤ m < b`, and yielding the induced `|K|^b`
cover lower bound at `m = 4, b ≥ 5` from exact `minAvoidCodim(4, b, K) = b`; lower bound only). -/
theorem matmul_rect_sheet_cover_lb_m4 {K : Type*} [Field K] [Fintype K] {m b : ℕ}
    (hm : 4 ≤ m) (hmb : m < b)
    {ι : Type*} (I : Finset ι)
    (z : ι → Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : ι → Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (havoid : ∀ α ∈ I, ∃ T : Matrix (Fin m) (Fin m) K, ∀ w ∈ W α, (z α + w).1 * (z α + w).2ᵀ ≠ T)
    (hcover : ∀ p : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K, ∃ α ∈ I, p - z α ∈ W α) :
    Fintype.card K ^ (b - m + 4) ≤ I.card := by
  classical
  set q := Fintype.card K
  have hq_pos : 0 < q := Fintype.card_pos
  have hcard_amb : Fintype.card (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) = q ^ (2 * m * b) := by
    rw [Fintype.card_prod]
    have hmat : Fintype.card (Matrix (Fin m) (Fin b) K) = q ^ (m * b) := by
      change Fintype.card (Fin m → Fin b → K) = q ^ (m * b)
      simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, q, ← pow_mul, mul_comm]
    rw [hmat, ← pow_add]; congr 1; ring
  have hbm_le : b - m + 4 ≤ 2 * m * b := by
    have h1 : b ≤ m * b := Nat.le_mul_of_pos_left b (by omega)
    have h2 : 2 * m * b = m * b + m * b := by ring
    omega
  have hsheet_le : ∀ α ∈ I, Fintype.card (W α) * q ^ (b - m + 4) ≤ q ^ (2 * m * b) := fun α hα => by
    have hdim : finrank K (W α) ≤ 2 * m * b - (b - m + 4) := by
      by_contra hgt; push Not at hgt
      obtain ⟨T, hT⟩ := havoid α hα
      obtain ⟨w, hw, hEq⟩ := matmul_surjective_of_codim_le_b_sub_m_add_3 hm hmb (z α) (W α) (by omega) T
      exact hT w hw hEq
    rw [Module.card_eq_pow_finrank (K := K) (V := W α), ← pow_add]
    exact Nat.pow_le_pow_right hq_pos (by omega)
  let S : ι → Finset (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) :=
    fun α => Finset.univ.filter fun p => p - z α ∈ W α
  have hunion : q ^ (2 * m * b) ≤ ∑ α ∈ I, Fintype.card (W α) := by
    have hsub : Finset.univ ⊆ I.biUnion S := fun p _ => by
      obtain ⟨α, hα, hp⟩ := hcover p
      exact Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    have hcardS : ∀ α, (S α).card = Fintype.card (W α) := fun α => by
      have heq : S α = Finset.univ.image (fun w : W α => z α + w.1) := by
        ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hp => ⟨⟨p - z α, hp⟩, add_sub_cancel (z α) p⟩, fun ⟨w, hw⟩ => by rw [← hw]; simp [w.2]⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (add_left_cancel h))]; simp
    calc q ^ (2 * m * b) = Finset.univ.card := by rw [Finset.card_univ, hcard_amb]
      _ ≤ (I.biUnion S).card := Finset.card_le_card hsub
      _ ≤ ∑ α ∈ I, (S α).card := Finset.card_biUnion_le
      _ = ∑ α ∈ I, Fintype.card (W α) := Finset.sum_congr rfl fun α _ => hcardS α
  have hmul_le : q ^ (2 * m * b) * q ^ (b - m + 4) ≤ I.card * q ^ (2 * m * b) := by
    calc q ^ (2 * m * b) * q ^ (b - m + 4)
        ≤ (∑ α ∈ I, Fintype.card (W α)) * q ^ (b - m + 4) := Nat.mul_le_mul_right _ hunion
      _ = ∑ α ∈ I, Fintype.card (W α) * q ^ (b - m + 4) := Finset.sum_mul ..
      _ ≤ ∑ _α ∈ I, q ^ (2 * m * b) := Finset.sum_le_sum hsheet_le
      _ = I.card * q ^ (2 * m * b) := by simp
  have hpos : 0 < q ^ (2 * m * b) := pow_pos hq_pos _
  rw [mul_comm I.card] at hmul_le
  exact Nat.le_of_mul_le_mul_left hmul_le hpos

end Section1FrontARectMatmulMain

end RhoFloor.Frontier.Track41
