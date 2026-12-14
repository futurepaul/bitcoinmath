module

public import RhoFloor.Frontier.Track52SuperLogF2Rigidity
public import RhoFloor.Frontier.Track52SquareFreeDetMinDeg

/-! The two Track 52 packages and their joint statement. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

open RhoFloor.RangeAvoidanceDeepFloor RhoFloor.Frontier.Track23 RhoFloor.Frontier.Track48
open Module Reduction
open scoped Classical
local notation "F" => ZMod 2
local notation "T" => ZMod 3

theorem track52_master_capstone :
    -- f4OmegaPow_units
    (∀ (z : F4),
      (∃ e, f4OmegaPow e = z) ↔ z ≠ 0) ∧
    -- f4OmegaPow_add
    (∀ (v w : ZMod 3),
      f4OmegaPow (v+w) = f4OmegaPow v * f4OmegaPow w) ∧
    -- psiF4_add
    (∀ (x y : F4),
      psiF4 (x+y) = psiF4 x * psiF4 y) ∧
    -- psiF4_unit_sum
    (∀ (z : F4),
      ∑ e : ZMod 3, psiF4 (f4OmegaPow e * z) = if z = 0 then 3 else -1) ∧
    -- eisenstein_three_point_dft
    (∀ (v : ZMod 3),
      ofRat (psiF4 (f4OmegaPow v)) =
      ofRat (-1/3) + ofRat (2/3) * zetaPow v + ofRat (2/3) * zetaPow (2*v)) ∧
    -- dft_weights
    (∀ (u v : ZMod 3),
      normSq (ofRat (coeff3 u) * zetaPow v) = coeff3 u ^ 2 ∧
      coeff3 u ^ 2 = if u = 0 then 1/9 else 4/9) ∧
    -- trace16_subfield_collapse
    (∀ {K : Type*} [Field K] [Fintype K]
      (_h : Fintype.card K = 16) (ι : F4 →+* K) (z : F4),
      ι z + ι z ^ 2 + ι z ^ 4 + ι z ^ 8 = 0) ∧
    -- f16_card
    (Fintype.card F16 = 16) ∧
    -- trace16_constant_phase
    (∀ (e : ZMod 3),
      psi16 (algebraMap F4 F16 (f4OmegaPow e)) = 1) ∧
    -- rat_even_pow_tangent
    (∀ (q : ℕ) (_hq : 1 ≤ q) (x μ : ℚ),
      μ ^ (2*q) + (2*q : ℚ) * μ ^ (2*q-1) * (x-μ) ≤ x ^ (2*q)) ∧
    -- small_output_overlap_rat
    (∀ {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [DecidableEq (B → ℚ)]
      (p q : A → B → ℚ) (M s : ℕ) (_hs : 1 ≤ s)
      (_hp : ∀ i, normInnerG (p i) (p i) = 1)
      (_hq : ∀ i, normInnerG (q i) (q i) = 1)
      (_hM : (univ.image q).card ≤ M),
      |avg A (fun i => normInnerG (q i) (p i))| ^ (2*s) ≤
      M * (univ.sup' univ_nonempty fun i => avg A fun j => |normInnerG (p i) (p j)| ^ s)) ∧
    -- correlation_lower_bound_f4
    (∀ {m q : ℕ} (_hq : 1 ≤ q) (_hm : 4*(2*q) ≤ m)
      (L S : Matrix (V3 m) (V3 m) F4) (_hEq : dftF3F4 m = L + S)
    {c : ℚ} (_hc : 13/15 ≤ c)
      (_hS : c ≤ 1 - 4/3 * rectSparsity S / ((3:ℚ)^m)^2),
      9/10 * c^(2*q) < avg (ProbeF4 m (2*q)) (fun a =>
      normInnerG (probeVec L a) (probeVec (dftF3F4 m) a))) ∧
    -- subspace_fourier_weight_f4
    (∀ {m k : ℕ} (a : Good m k) (W : Submodule T (V3 m)),
      (∑ u : V3 k, if a.val u ∈ W then amplitude u ^ 2 else 0) ≤
      (4/9 : ℚ) ^ (k - finrank T W)) ∧
    -- overlap_bound_f4
    (∀ {m k : ℕ} (a b : ProbeF4 m k),
      |normInnerG (probeVec (dftF3F4 m) a) (probeVec (dftF3F4 m) b)| ≤
      (4/9 : ℚ) ^ (k - finrank T ↥(probeSpan a ⊓ probeSpan b))) ∧
    -- subspace_intersection_tail_f3
    (∀ {m k : ℕ} (_hk : 2*k < m) (a : ProbeF4 m k) (t : ℕ),
      avg (ProbeF4 m k) (fun b =>
      indic (t ≤ finrank T ↥(probeSpan a ⊓ probeSpan b))) ≤
      (3:ℚ)⁻¹ ^ ((m-2*k)*t)) ∧
    -- high_moment_overlap_f4
    (∀ {m k : ℕ} (_hk : 2*k < m) (a : ProbeF4 m k),
      avg (ProbeF4 m k) (fun b =>
      |normInnerG (probeVec (dftF3F4 m) a) (probeVec (dftF3F4 m) b)| ^ (2*(m-2*k))) <
      3 * (3:ℚ)⁻¹ ^ ((m-2*k)*k)) ∧
    -- hasRectRankLe_iff_rank_le
    (∀ {r : ℕ} {I J : Type*} [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] {K : Type*} [Field K] (A : Matrix I J K),
      HasRectRankLe r A ↔ A.rank ≤ r) ∧
    -- fieldExtension_rigidity_lower
    (∀ {m r s : ℕ} (A : Matrix (V3 m) (V3 m) F4)
      (_h : ∀ L S, A = L + S → HasRectRankLe r L → s < rectSparsity S),
      IsRigidMatrix (2*3^m) r (2*s+1) (regLift A)) ∧
    -- dftF3F4_superlog_rigid_f4
    (∀ (m : ℕ) (_hm : 24 ≤ m)
      (L S : Matrix (V3 m) (V3 m) F4) (_hEq : dftF3F4 m = L + S)
      (_hL : HasRectRankLe (m^2/16) L) (_hS : 50 * rectSparsity S ≤ (3^m)^2),
      False) ∧
    -- dftF3F4_rank_floor
    (∀ (m : ℕ) (_hm : 24 ≤ m) (L : Matrix (V3 m) (V3 m) F4)
      (_he : rectSparsity (dftF3F4 m - L) ≤ (3^m)^2/50),
      m^2/16 < L.rank) ∧
    -- dftF3F4_high_error
    (∀ (m : ℕ) (_hm : 48 ≤ m)
      (L S : Matrix (V3 m) (V3 m) F4) (_hEq : dftF3F4 m = L + S)
      (_hL : HasRectRankLe (m^2/30) L) (_hS : 10 * rectSparsity S ≤ (3^m)^2),
      False) ∧
    -- regLiftDftF3F4_isRigidMatrix_f2
    (∀ (m : ℕ) (_hm : 24 ≤ m),
      IsRigidMatrix (2*3^m) (m^2/16) ((2*3^m)^2/100) (regLiftDftF3F4 m)) ∧
    -- regLiftDftF3F4_high_error
    (∀ (m : ℕ) (_hm : 48 ≤ m),
      IsRigidMatrix (2*3^m) (m^2/30) ((2*3^m)^2/20) (regLiftDftF3F4 m)) ∧
    -- paddedDft_isRigidMatrix_f2
    (∀ (N : ℕ) (_hN : 2*3^24 ≤ N),
      IsRigidMatrix N ((Nat.log 3 (N/2))^2/16) (N^2/900) (paddedDft N)) ∧
    -- sfMinorIdeal_top_implies_detMinDeg
    (∀ {m n k : ℕ} (_hmn : m ≤ n) (_hk : k < m)
      (_hSF : ∀ E : Edges m n, E.card = k*n+1 → sfMonomial F E ∈ sfMinorIdeal F m n k),
      ExactDegree (detSet m n k) (n*(m-k))) ∧
    -- sfMinorIdeal_rect_lift
    (∀ {m n k : ℕ} {R : Type*} [CommRing R] (_hmn : m < n) (_hk : k < m) (_ht : SFTop R m (n-1) k),
      SFTop R m n k) ∧
    -- sfMinorIdeal_k_eq_0
    (∀ {R : Type*} [CommRing R] (m n : ℕ),
      SFTop R m n 0) ∧
    -- sfMinorIdeal_k_eq_m_sub_1
    (∀ {m n : ℕ} {R : Type*} [CommRing R] (_hm : 1 ≤ m) (_hmn : m ≤ n),
      SFTop R m n (m-1)) ∧
    -- sfMinorIdeal_k_eq_1
    (∀ {m n : ℕ} {R : Type*} [CommRing R] (_hm : 2 ≤ m) (_hmn : m ≤ n),
      SFTop R m n 1) ∧
    -- sfMinorIdeal_zrow_or_col
    (∀ {n k : ℕ} {R : Type*} [CommRing R] (_hk : k+2 < n) (_ht : SFTop R (n-1) (n-1) k)
      (E : Edges n n) (_hd : (k+1)*n < E.card)
      (_he : (∃ i, n ≤ (neighbors E i).card+1) ∨
      (∃ j, n ≤ (neighbors (E.image Prod.swap) j).card+1)),
      sfMonomial R E ∈ sfMinorIdeal R n n (k+1)) ∧
    -- sfMinorIdeal_k_eq_m_sub_2
    (∀ {R : Type*} [CommRing R] (m n : ℕ) (_hm : 2 ≤ m) (_hmn : m ≤ n)
      (E : Edges m n) (_hE : (m-2)*n+1 ≤ E.card),
      sfMonomial R E ∈ sfMinorIdeal R m n (m-2)) ∧
    -- detMinDeg_m_sub_1
    (∀ {m n : ℕ} (_hm : 1 ≤ m) (_hmn : m ≤ n),
      ExactDegree (detSet m n (m-1)) n) ∧
    -- detMinDeg_k_eq_1
    (∀ {m n : ℕ} (_hm : 2 ≤ m) (_hmn : m ≤ n),
      ExactDegree (detSet m n 1) (n*(m-1))) ∧
    -- detMinDeg_m_sub_2
    (∀ {m n : ℕ} (_hm : 2 ≤ m) (_hmn : m ≤ n),
      ExactDegree (detSet m n (m-2)) (2*n)) ∧
    -- detMinDeg_four_all_k
    (∀ (k : ℕ) (_hk : k < 4),
      ExactDegree (detSet 4 4 k) (4*(4-k))) ∧
    -- variety_cut_mm_output_non_erasure_sharp_le4
    (∀ {n : ℕ} {r : ℕ} (_hn : n ≤ 4)
      (q : Fin r → MMInput n → F) (d : Fin r → ℕ) (_hd : ∀ i, IsDegLe (d i) (q i))
      (V : Set (MMInput n)) (_hV : V = {x | ∀ i, q i x = 0}) (_hne : V.Nonempty),
      n*n ≤ outputDim V + ∑ i, d i) ∧
    -- variety_cut_mm_output_non_erasure_sharp_four
    (∀ {r : ℕ}
      (q : Fin r → MMInput 4 → F) (d : Fin r → ℕ) (_hd : ∀ i, IsDegLe (d i) (q i))
      (V : Set (MMInput 4)) (_hV : V = {x | ∀ i, q i x = 0}) (_hne : V.Nonempty),
      16 - ∑ i, d i ≤ outputDim V) ∧
    -- affineAvoidCodim1_rect
    (∀ {r n : ℕ} (c : Fin (r+1) ↪ Fin n),
      AffineRankAvoid (fun W => stack (codimTop c W) W) (1*n)) ∧
    -- affineAvoidCodim1_rank
    (∀ {r : ℕ} (w : Fin r → F) (x : F),
      (affineAvoidCodim1 w x).rank = if w = 0 ∧ x = 0 then r else r+1) ∧
    -- affineAvoidRank1_rank
    (∀ {s n : ℕ} (_h : s ≤ n),
      AffineRankAvoid (@affineAvoidRank1 s n) (s*(n+1))) ∧
    -- ut44_avoid
    (AffineRankAvoid (fun W => stack (ut44 W) W) 8) ∧
    -- ut45_avoid
    (AffineRankAvoid (fun W => stack (ut45 W) W) 10) ∧
    -- ut55_avoid
    (AffineRankAvoid (fun W => stack (ut55 W) W) 10) ∧
    -- row_col_span_deficit
    (∀ (n k : ℕ),
      finrank F (rowColSpan n k) ≤ 2*qBinom2 n k - 1) ∧
    -- indicator_gap_332_exact
    (finrank F (rowColSpan 3 2) = 13 ∧
      finrank F singularCubics = 14 ∧ rowColSpan 3 2 < singularCubics) :=
  ⟨@f4OmegaPow_units,
   @f4OmegaPow_add,
   @psiF4_add,
   @psiF4_unit_sum,
   @eisenstein_three_point_dft,
   @dft_weights,
   @trace16_subfield_collapse,
   @f16_card,
   @trace16_constant_phase,
   @rat_even_pow_tangent,
   @small_output_overlap_rat,
   @correlation_lower_bound_f4,
   @subspace_fourier_weight_f4,
   @overlap_bound_f4,
   @subspace_intersection_tail_f3,
   @high_moment_overlap_f4,
   @hasRectRankLe_iff_rank_le,
   @fieldExtension_rigidity_lower,
   @dftF3F4_superlog_rigid_f4,
   @dftF3F4_rank_floor,
   @dftF3F4_high_error,
   @regLiftDftF3F4_isRigidMatrix_f2,
   @regLiftDftF3F4_high_error,
   @paddedDft_isRigidMatrix_f2,
   @sfMinorIdeal_top_implies_detMinDeg,
   @sfMinorIdeal_rect_lift,
   @sfMinorIdeal_k_eq_0,
   @sfMinorIdeal_k_eq_m_sub_1,
   @sfMinorIdeal_k_eq_1,
   @sfMinorIdeal_zrow_or_col,
   @sfMinorIdeal_k_eq_m_sub_2,
   @detMinDeg_m_sub_1,
   @detMinDeg_k_eq_1,
   @detMinDeg_m_sub_2,
   @detMinDeg_four_all_k,
   @variety_cut_mm_output_non_erasure_sharp_le4,
   @variety_cut_mm_output_non_erasure_sharp_four,
   @affineAvoidCodim1_rect,
   @affineAvoidCodim1_rank,
   @affineAvoidRank1_rank,
   @ut44_avoid,
   @ut45_avoid,
   @ut55_avoid,
   @row_col_span_deficit,
   @indicator_gap_332_exact⟩
