module

public import RhoFloor.Secp256k1
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Lattice geometry, modular kernels and the secp256k1 scalar lattice -/

@[expose] public section

namespace RhoFloor.LatticeHardnessFloor

open scoped BigOperators
open Module MeasureTheory

abbrev LatticeBasis (n : ℕ) := Basis (Fin n) ℝ (Fin n → ℝ)

open scoped Pointwise in
/-- Blichfeldt for the fundamental domain of an explicit full-rank lattice. -/
theorem blichfeldt {n : ℕ} (L : Submodule ℤ (Fin n → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin n) ℤ L) (s : Set (Fin n → ℝ)) (hs : NullMeasurableSet s volume)
    (h : ENNReal.ofReal |(Matrix.of ((↑) ∘ b) : Matrix (Fin n) (Fin n) ℝ).det| < volume s) :
    ∃ x y : L, x ≠ y ∧ ¬Disjoint (x +ᵥ s) (y +ᵥ s) := by
  have hf := ZLattice.isAddFundamentalDomain b volume
  have : MeasurableVAdd L (Fin n → ℝ) := (inferInstance : MeasurableVAdd L.toAddSubgroup _)
  have : VAddInvariantMeasure L (Fin n → ℝ) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup _ volume)
  apply exists_pair_mem_lattice_not_disjoint_vadd hf hs
  rw [← ZLattice.covolume_eq_det L b,
    ZLattice.covolume_eq_measure_fundamentalDomain L volume hf] at h
  simpa only [Measure.real,ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded
    (b.ofZLatticeBasis ℝ)).measure_lt_top.ne] using h

/-- The closed cube attains the determinant bound in positive dimension. The sum
of squares is the squared Euclidean norm of the same witness. -/
theorem minkowski_first_theorem {n : ℕ} [NeZero n]
    (L : Submodule ℤ (Fin n → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin n) ℤ L) :
    let r := |(Matrix.of ((↑) ∘ b) : Matrix (Fin n) (Fin n) ℝ).det| ^ (n : ℝ)⁻¹
    ∃ v : L, v ≠ 0 ∧ ‖(v : Fin n → ℝ)‖ ≤ r ∧ ∑ i, (v.val i)^2 ≤ n*r^2 := by
  classical
  let r := (ZLattice.covolume L) ^ (n : ℝ)⁻¹
  rw [← ZLattice.covolume_eq_det L b]
  have hr : 0 ≤ r := Real.rpow_nonneg (ZLattice.covolume_pos L).le _
  have hpow : r ^ n = ZLattice.covolume L :=
    Real.rpow_inv_natCast_pow (ZLattice.covolume_pos L).le (NeZero.ne n)
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hf := ZLattice.isAddFundamentalDomain b volume
  have hvol : volume F = ENNReal.ofReal (ZLattice.covolume L) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hf]
    exact (ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne).symm
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne n))
  have : Countable L.toAddSubgroup := (inferInstance : Countable L)
  have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
  obtain ⟨v,hv,hin⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (L := L.toAddSubgroup) (s := Metric.closedBall 0 r) hf
    (by intro x hx; simpa using hx) (convex_closedBall _ _) (isCompact_closedBall _ _) (by
      change volume F * 2^finrank ℝ (Fin n → ℝ) ≤ _
      rw [hvol, Real.volume_pi_closedBall _ hr, Fintype.card_fin, finrank_pi, Fintype.card_fin,
        mul_pow, hpow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_num [mul_comm])
  have hnorm : ‖(v.val : Fin n → ℝ)‖ ≤ r := by simpa using hin
  refine ⟨v,hv,hnorm,?_⟩
  calc
    ∑ i, (v.val i)^2 ≤ ∑ _ : Fin n, r^2 := Finset.sum_le_sum fun i _ => by
      have hi := (norm_le_pi_norm v.val i).trans hnorm
      simpa using (sq_le_sq₀ (abs_nonneg _) hr).mpr hi
    _ = _ := by simp [r]

/-- Short integer solutions measured in the coordinate maximum norm. -/
def SIS {q m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod q)) (β : ℝ) (x : Fin n → ℤ) : Prop :=
  x ≠ 0 ∧ A.mulVec (fun i => (x i : ZMod q)) = 0 ∧ ∀ i, |(x i : ℝ)| ≤ β

def syndrome {q m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod q)) :
    (Fin n → ℤ) →+ (Fin m → ZMod q) where
  toFun x := A.mulVec (fun i => (x i : ZMod q))
  map_zero' := by simpa only [Pi.zero_apply,Int.cast_zero,Pi.zero_def] using A.mulVec_zero
  map_add' x y := by simpa only [Pi.add_apply,Int.cast_add,Pi.add_def] using A.mulVec_add (fun i => (x i : ZMod q)) (fun i => (y i : ZMod q))

theorem sis_iff_kernel {q m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod q))
    (β : ℝ) (x : Fin n → ℤ) : SIS A β x ↔
    x ≠ 0 ∧ x ∈ (syndrome A).ker ∧ ∀ i, |(x i : ℝ)| ≤ β := Iff.rfl

theorem modular_kernel_index {q m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod q)) :
    (syndrome A).ker.index = Nat.card (syndrome A).range := AddSubgroup.index_ker _

theorem modular_kernel_index_of_surjective {q m n : ℕ} [NeZero q]
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (h : Function.Surjective (syndrome A)) :
    (syndrome A).ker.index = q^m := by
  rw [modular_kernel_index, AddMonoidHom.range_eq_top.mpr h]
  simp [Nat.card_eq_fintype_card]

theorem modular_kernel_det {q m n : ℕ} [NeZero q]
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (h : Function.Surjective (syndrome A))
    (b : Basis (Fin n) ℤ (syndrome A).ker) :
    ((Pi.basisFun ℤ (Fin n)).det (fun i => (b i : Fin n → ℤ))).natAbs = q^m := by
  rw [← AddSubgroup.index_eq_natAbs_det,modular_kernel_index_of_surjective A h]

theorem pigeonhole_mod_lattice_short_vector {q m n : ℕ} [NeZero q]
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (hmn : m < n) :
    ∃ x, SIS A ((q : ℝ) ^ ((m : ℝ) / n)) x := by
  classical
  let r := (q : ℝ) ^ ((m : ℝ) / n)
  let k := ⌊r⌋₊
  have hn : 0 < n := by omega
  have hq : 0 ≤ (q : ℝ) := by positivity
  have hr : 0 ≤ r := Real.rpow_nonneg hq _
  have hpow : r ^ n = (q : ℝ) ^ m := by
    rw [← Real.rpow_natCast r, ← Real.rpow_mul hq]
    rw [div_mul_cancel₀ _ (by exact_mod_cast hn.ne'), Real.rpow_natCast]
  have hk : r < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcard : q ^ m < (k + 1) ^ n := by
    have h := pow_lt_pow_left₀ hk hr hn.ne'
    rw [hpow] at h
    exact_mod_cast h
  let f (u : Fin n → Fin (k+1)) := A.mulVec (fun i => ((u i).val : ZMod q))
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hcard)
  let x (i : Fin n) : ℤ := ((u i).val : ℤ) - (v i).val
  refine ⟨x, ?_, ?_, ?_⟩
  · intro h
    apply huv
    funext i
    apply Fin.ext
    have hi := congrFun h i
    change ((u i).val : ℤ) - (v i).val = 0 at hi
    omega
  · simp only [x, Int.cast_sub, Int.cast_natCast]
    exact (Matrix.mulVec_sub ..).trans (sub_eq_zero.mpr he)
  · intro i
    have hu : (u i).val ≤ k := Nat.lt_succ_iff.mp (u i).isLt
    have hv : (v i).val ≤ k := Nat.lt_succ_iff.mp (v i).isLt
    have hk' : (k : ℝ) ≤ r := Nat.floor_le hr
    change |((x i : ℤ) : ℝ)| ≤ r
    simp only [x, Int.cast_sub, Int.cast_natCast, abs_le]
    constructor <;> linarith [show ((u i).val : ℝ) ≤ k by exact_mod_cast hu,
      show ((v i).val : ℝ) ≤ k by exact_mod_cast hv,
      Nat.cast_nonneg (α := ℝ) (u i).val, Nat.cast_nonneg (α := ℝ) (v i).val]

/-- Integral maximum norm, including the zero-dimensional convention. -/
def height {n : ℕ} (x : Fin n → ℤ) := Finset.univ.sup fun i => (x i).natAbs

def SVP {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (x : Fin n → ℤ) : Prop :=
  x ∈ L ∧ x ≠ 0 ∧ ∀ y ∈ L, y ≠ 0 → height x ≤ height y

/-- YES and NO sides of the maximum-norm GapSVP promise problem. -/
def gapSVPYes {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (r : ℕ) : Prop :=
  ∃ x ∈ L, x ≠ 0 ∧ height x ≤ r

def gapSVPNo {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (r : ℕ) (γ : ℝ) : Prop :=
  ∀ x ∈ L, x ≠ 0 → γ*r < height x

theorem gapSVP_disjoint {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (r : ℕ) {γ : ℝ} (hγ : 1 ≤ γ) :
    gapSVPYes L r → ¬gapSVPNo L r γ := by
  rintro ⟨x,hx,hn,hr⟩ h
  have hh := h x hx hn
  have hle : (height x : ℝ) ≤ r := by exact_mod_cast hr
  linarith [mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) r)]

theorem sis_iff_bounded_svp {q m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod q)) (r : ℕ) :
    (∃ x, SIS A r x) ↔ ∃ x, SVP (syndrome A).ker x ∧ height x ≤ r := by
  classical
  have hcoord (x : Fin n → ℤ) : (∀ i, |(x i : ℝ)| ≤ r) ↔ height x ≤ r := by
    simp only [height,Finset.sup_le_iff,Finset.mem_univ, forall_const]
    apply forall_congr'; intro i
    rw [← Int.cast_abs]
    exact_mod_cast (show |x i| ≤ (r : ℤ) ↔ (x i).natAbs ≤ r by rw [Int.abs_eq_natAbs]; exact_mod_cast Iff.rfl)
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hn,hk,hr⟩ := (sis_iff_kernel ..).mp hx
    let P (k : ℕ) := ∃ y ∈ (syndrome A).ker, y ≠ 0 ∧ height y = k
    have hex : ∃ k,P k := ⟨_,x,hk,hn,rfl⟩
    obtain ⟨y,hy,hyn,he⟩ := Nat.find_spec hex
    refine ⟨y,⟨hy,hyn,fun z hz hnz => he.le.trans (Nat.find_min' hex ⟨z,hz,hnz,rfl⟩)⟩,?_⟩
    exact he.le.trans ((Nat.find_min' hex ⟨x,hk,hn,rfl⟩).trans ((hcoord x).mp hr))
  · rintro ⟨x,⟨hk,hn,_⟩,hr⟩
    exact ⟨x,(sis_iff_kernel ..).mpr ⟨hn,hk,(hcoord x).mpr hr⟩⟩

section Orthogonalization
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable abbrev gsOrtho (b : Fin n → E) := InnerProductSpace.gramSchmidt ℝ b

noncomputable def gsMu (b : Fin n → E) (i j : Fin n) : ℝ :=
  inner ℝ (gsOrtho b j) (b i) / ‖gsOrtho b j‖ ^ 2

theorem gs_orthogonal (b : Fin n → E) {i j : Fin n} (h : i ≠ j) :
    inner ℝ (gsOrtho b i) (gsOrtho b j) = 0 :=
  InnerProductSpace.gramSchmidt_orthogonal ℝ b h

theorem gs_expansion (b : Fin n → E) (i : Fin n) :
    b i = gsOrtho b i + ∑ j ∈ Finset.Iio i, gsMu b i j • gsOrtho b j :=
  InnerProductSpace.gramSchmidt_def'' ℝ b i

structure IsLLLReduced (δ : ℝ) (b : Fin n → E) : Prop where
  independent : LinearIndependent ℝ b
  quarter_lt : 1/4 < δ
  lt_one : δ < 1
  size : ∀ i j, j < i → |gsMu b i j| ≤ 1/2
  lovasz : ∀ i j : Fin n, j.val + 1 = i.val →
    δ * ‖gsOrtho b j‖^2 ≤ ‖gsOrtho b i‖^2 + gsMu b i j ^ 2 * ‖gsOrtho b j‖^2

theorem lll_gs_ratio {δ : ℝ} {b : Fin n → E} (h : IsLLLReduced δ b)
    (j i : Fin n) (hji : j ≤ i) :
    (δ - 1/4) ^ (i.val - j.val) * ‖gsOrtho b j‖^2 ≤ ‖gsOrtho b i‖^2 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j.val ≤ i.val from hji)
  suffices ∀ k (i : Fin n), i.val = j.val + k →
      (δ - 1/4)^k * ‖gsOrtho b j‖^2 ≤ ‖gsOrtho b i‖^2 by
    simpa [hk] using this k i hk
  intro k
  induction k with
  | zero => intro i hi; obtain rfl : i = j := Fin.ext (by omega); simp
  | succ k ih =>
    intro i hi
    let t : Fin n := ⟨j.val+k, by omega⟩
    have ht : t.val + 1 = i.val := by dsimp [t]; omega
    have hs := h.size i t (show t.val < i.val by omega)
    have hs' : gsMu b i t ^ 2 ≤ (1/2 : ℝ)^2 := by
      simpa using (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mpr hs
    have hl := h.lovasz i t ht
    have hh := mul_le_mul_of_nonneg_right hs' (sq_nonneg ‖gsOrtho b t‖)
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih t rfl) (sub_nonneg.mpr h.quarter_lt.le)).trans (by linarith)

variable [FiniteDimensional ℝ E]

noncomputable abbrev gsFrame (b : Basis (Fin n) ℝ E) :=
  InnerProductSpace.gramSchmidtOrthonormalBasis (finrank_eq_card_basis b) b

private theorem gs_diag (b : Basis (Fin n) ℝ E) (i : Fin n) :
    inner ℝ (gsFrame b i) (b i) = ‖gsOrtho b i‖ := by
  have h := InnerProductSpace.gramSchmidt_ne_zero (𝕜 := ℝ) i b.linearIndependent
  have hnorm : ‖gsOrtho b i‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hinner : inner ℝ (gsOrtho b i) (b i) = ‖gsOrtho b i‖^2 := by
    conv_lhs => arg 3; rw [gs_expansion b i]
    rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
    simp only [real_inner_smul_right]
    rw [Finset.sum_eq_zero (fun j hj => by
      rw [gs_orthogonal b (Finset.mem_Iio.mp hj).ne', mul_zero]), add_zero]
  rw [gsFrame, InnerProductSpace.gramSchmidtOrthonormalBasis_apply,
    InnerProductSpace.gramSchmidtNormed, real_inner_smul_left]
  · change ‖gsOrtho b i‖⁻¹ * inner ℝ (gsOrtho b i) (b i) = _
    rw [hinner]
    field_simp
  · simp [InnerProductSpace.gramSchmidtNormed,h]

/-- The determinant in orthonormal Gram–Schmidt coordinates. -/
theorem gs_det (b : Basis (Fin n) ℝ E) :
    (gsFrame b).toBasis.det b = ∏ i, ‖gsOrtho b i‖ := by
  rw [gsFrame, InnerProductSpace.gramSchmidtOrthonormalBasis_det]
  exact Finset.prod_congr rfl fun i _ => gs_diag b i

theorem gs_det_sq (b : Basis (Fin n) ℝ E) (e : OrthonormalBasis (Fin n) ℝ E) :
    |e.toBasis.det b|^2 = ∏ i, ‖gsOrtho b i‖^2 := by
  rw [← Basis.det_mul_det e.toBasis (gsFrame b).toBasis b, abs_mul]
  have hh : |e.toBasis.det (gsFrame b)| = 1 := e.det_to_matrix_orthonormalBasis _
  change (|e.toBasis.det (gsFrame b)| * |(gsFrame b).toBasis.det b|)^2 = _
  rw [hh, one_mul, gs_det, sq_abs, Finset.prod_pow]

noncomputable def latticePoint (b : Basis (Fin n) ℝ E) (z : Fin n → ℤ) : E :=
  ∑ i, (z i : ℝ) • b i

private theorem coord_latticePoint (b : Basis (Fin n) ℝ E) (z : Fin n → ℤ) (i : Fin n) :
    inner ℝ (gsFrame b i) (latticePoint b z) =
      (z i : ℝ)*‖gsOrtho b i‖ +
        ∑ j, if i < j then (z j : ℝ)*inner ℝ (gsFrame b i) (b j) else 0 := by
  simp only [latticePoint, inner_sum, real_inner_smul_right]
  have hsingle : (z i : ℝ)*‖gsOrtho b i‖ =
      ∑ j : Fin n, if j = i then (z j : ℝ)*‖gsOrtho b j‖ else 0 := by simp
  rw [hsingle, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j i with hj | rfl | hj
  · simp [hj.ne, hj.not_gt,
      InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular (finrank_eq_card_basis b) b hj,
      gsFrame]
  · simp [gs_diag]
  · simp [hj, hj.ne']

/-- Integer coefficients obtained by reverse nearest-plane substitution. -/
noncomputable def babaiCoeff (b : Basis (Fin n) ℝ E) (t : E) (i : Fin n) : ℤ :=
  round ((inner ℝ (gsFrame b i) t - ∑ j, if _h : i < j then
    (babaiCoeff b t j : ℝ)*inner ℝ (gsFrame b i) (b j) else 0) / ‖gsOrtho b i‖)
termination_by n-i.val
decreasing_by omega

noncomputable def babaiNearestPlane (b : Basis (Fin n) ℝ E) (t : E) :=
  latticePoint b (babaiCoeff b t)

theorem babai_coordinate_error (b : Basis (Fin n) ℝ E) (t : E) (i : Fin n) :
    |inner ℝ (gsFrame b i) (t-babaiNearestPlane b t)| ≤ ‖gsOrtho b i‖/2 := by
  rw [inner_sub_right, babaiNearestPlane, coord_latticePoint]
  let d := ‖gsOrtho b i‖
  have hd : 0 < d := norm_pos_iff.mpr
    (InnerProductSpace.gramSchmidt_ne_zero (𝕜 := ℝ) i b.linearIndependent)
  let u := inner ℝ (gsFrame b i) t - ∑ j, if i < j then
    (babaiCoeff b t j : ℝ)*inner ℝ (gsFrame b i) (b j) else 0
  have hc : babaiCoeff b t i = round (u/d) := by
    rw [babaiCoeff]; rfl
  have hh := mul_le_mul_of_nonneg_right (abs_sub_round (u/d)) hd.le
  rw [← abs_of_nonneg hd.le, ← abs_mul] at hh
  rw [abs_of_nonneg hd.le, sub_mul, div_mul_cancel₀ _ hd.ne'] at hh
  rw [hc, abs_le] 
  rw [abs_le] at hh
  dsimp [u,d] at hh ⊢
  constructor <;> linarith

theorem babai_nearest_plane_bound (b : Basis (Fin n) ℝ E) (t : E) :
    ‖t-babaiNearestPlane b t‖^2 ≤ (1/4 : ℝ) * ∑ i, ‖gsOrtho b i‖^2 := by
  rw [← (gsFrame b).sum_sq_inner_right, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (babai_coordinate_error b t i)
  rw [sq_abs, div_pow, show (2:ℝ)^2 = 4 by norm_num, div_eq_inv_mul] at h
  simpa [one_div] using h

private theorem last_difference {z w : Fin n → ℤ} (hne : z ≠ w) :
    ∃ i, z i ≠ w i ∧ ∀ j, i < j → z j = w j := by
  classical
  let S := Finset.univ.filter (fun i => z i ≠ w i)
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  refine ⟨S.max' hs,(Finset.mem_filter.mp (S.max'_mem hs)).2,?_⟩
  intro j hj
  by_contra h
  exact hj.not_ge (S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

private theorem coord_sub_points (b : Basis (Fin n) ℝ E) (z w : Fin n → ℤ)
    (i : Fin n) (hi : ∀ j, i < j → z j = w j) :
    inner ℝ (gsFrame b i) (latticePoint b z - latticePoint b w) =
      ((z i : ℝ)-w i)*‖gsOrtho b i‖ := by
  rw [inner_sub_right, coord_latticePoint, coord_latticePoint]
  have he : (∑ j, if i < j then (z j : ℝ)*inner ℝ (gsFrame b i) (b j) else 0) =
      ∑ j, if i < j then (w j : ℝ)*inner ℝ (gsFrame b i) (b j) else 0 :=
    Finset.sum_congr rfl fun j _ => by split_ifs with h <;> simp_all
  rw [he]; ring

private theorem coord_le_norm (b : Basis (Fin n) ℝ E) (i : Fin n) (v : E) :
    |inner ℝ (gsFrame b i) v| ≤ ‖v‖ := by
  simpa using abs_real_inner_le_norm (gsFrame b i) v

private theorem one_le_diff {a b : ℤ} (h : a ≠ b) : 1 ≤ |(a : ℝ)-b| := by
  have hh : 1 ≤ |a-b| := by have := abs_pos.mpr (sub_ne_zero.mpr h); omega
  exact_mod_cast hh

theorem lll_svp_approx {b : Basis (Fin n) ℝ E} {δ : ℝ} (h : IsLLLReduced δ b)
    [NeZero n] (z : Fin n → ℤ) (hz : latticePoint b z ≠ 0) :
    ‖b 0‖^2 ≤ ((δ-1/4)⁻¹)^(n-1)*‖latticePoint b z‖^2 := by
  have hn : z ≠ 0 := by rintro rfl; simp [latticePoint] at hz
  obtain ⟨i,hi,ht⟩ := last_difference hn
  have hc := coord_sub_points b z 0 i ht
  have hzero : latticePoint b 0 = 0 := by simp [latticePoint]
  rw [hzero,sub_zero] at hc
  have ha := coord_le_norm b i (latticePoint b z)
  rw [hc, abs_mul, abs_of_nonneg (norm_nonneg _)] at ha
  have hh := mul_le_mul_of_nonneg_right (one_le_diff hi) (norm_nonneg (gsOrtho b i))
  rw [one_mul] at hh
  have hv := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hh.trans ha)
  have hr := lll_gs_ratio h 0 i (Fin.zero_le _)
  have hbot : gsOrtho b 0 = b 0 := by
    rw [gsOrtho, InnerProductSpace.gramSchmidt_def, Finset.sum_eq_zero (fun j hj => ?_),sub_zero]
    exact False.elim (Nat.not_lt_zero j.val (show j < (0 : Fin n) from Finset.mem_Iio.mp hj))
  simp only [Fin.val_zero, Nat.sub_zero, hbot] at hr
  have hp : 0 < δ-1/4 := sub_pos.mpr h.quarter_lt
  have hi' : i.val ≤ n-1 := by omega
  have hmono := pow_le_pow_of_le_one hp.le (by linarith [h.lt_one] : δ-1/4 ≤ 1) hi'
  have hh' := (mul_le_mul_of_nonneg_right hmono (sq_nonneg ‖b 0‖)).trans (hr.trans hv)
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hp _), mul_comm]
  exact hh'

private theorem babai_half_lower (b : Basis (Fin n) ℝ E) (t : E) (w : Fin n → ℤ)
    (i : Fin n) (hi : babaiCoeff b t i ≠ w i)
    (ht : ∀ j, i < j → babaiCoeff b t j = w j) :
    ‖gsOrtho b i‖/2 ≤ ‖t-latticePoint b w‖ := by
  have hc := coord_sub_points b (babaiCoeff b t) w i ht
  have he := babai_coordinate_error b t i
  have hw := coord_le_norm b i (t-latticePoint b w)
  have htriangle := abs_sub (inner ℝ (gsFrame b i) (t-latticePoint b w))
    (inner ℝ (gsFrame b i) (t-babaiNearestPlane b t))
  rw [← inner_sub_right, show (t-latticePoint b w)-(t-babaiNearestPlane b t) =
      babaiNearestPlane b t-latticePoint b w by abel, babaiNearestPlane, hc, abs_mul,
      abs_of_nonneg (norm_nonneg _)] at htriangle
  have hh := mul_le_mul_of_nonneg_right (one_le_diff hi) (norm_nonneg (gsOrtho b i))
  unfold babaiNearestPlane at he
  linarith

theorem babai_exact_decoding (b : Basis (Fin n) ℝ E) (t : E) (w : Fin n → ℤ)
    (h : ∀ i, ‖t-latticePoint b w‖ < ‖gsOrtho b i‖/2) :
    babaiNearestPlane b t = latticePoint b w := by
  by_cases he : babaiCoeff b t = w
  · simp [babaiNearestPlane,he]
  obtain ⟨i,hi,ht⟩ := last_difference he
  exact False.elim ((h i).not_ge (babai_half_lower b t w i hi ht))

omit [FiniteDimensional ℝ E] in
private theorem lll_ratio_two {b : Basis (Fin n) ℝ E} (h : IsLLLReduced (3/4) b)
    {i j : Fin n} (hij : i ≤ j) :
    ‖gsOrtho b i‖^2 ≤ 2^(j.val-i.val)*‖gsOrtho b j‖^2 := by
  have hh := lll_gs_ratio h i j hij
  rw [show (3/4-1/4 : ℝ) = 2⁻¹ by norm_num, inv_pow, ← div_eq_inv_mul] at hh
  exact (div_le_iff₀ (by positivity)).mp hh |>.trans_eq (mul_comm ..)

theorem babai_lll_cvp_sq {b : Basis (Fin n) ℝ E} (h : IsLLLReduced (3/4) b)
    (t : E) (w : Fin n → ℤ) :
    ‖t-babaiNearestPlane b t‖^2 ≤ 2^n * ‖t-latticePoint b w‖^2 := by
  let D := ‖t-latticePoint b w‖
  have hm (i : Fin n) : (1:ℝ) ≤ 2^(n-1-i.val) := one_le_pow₀ (by norm_num)
  by_cases he : babaiCoeff b t = w
  · rw [babaiNearestPlane,he]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num))
  obtain ⟨j,hj,ht⟩ := last_difference he
  have hl := babai_half_lower b t w j hj ht
  have hl' : ‖gsOrtho b j‖^2 ≤ 4*D^2 := by
    have := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hl
    dsimp [D]; linarith
  have hc (i : Fin n) : inner ℝ (gsFrame b i) (t-babaiNearestPlane b t)^2 ≤
      2^(n-1-i.val)*D^2 := by
    by_cases hij : i ≤ j
    · have h₁ := babai_coordinate_error b t i
      have h₂ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h₁
      rw [sq_abs] at h₂
      have h₃ := lll_ratio_two h hij
      have h₄ := mul_le_mul_of_nonneg_left hl' (show (0:ℝ) ≤ 2^(j.val-i.val) by positivity)
      have hp : (2:ℝ)^(j.val-i.val) ≤ 2^(n-1-i.val) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h₅ := mul_le_mul_of_nonneg_right hp (sq_nonneg D)
      linarith
    · have hji := lt_of_not_ge hij
      have hh := coord_sub_points b (babaiCoeff b t) w i (fun k hk => ht k (hji.trans hk))
      rw [ht i hji, sub_self,zero_mul,inner_sub_right,sub_eq_zero] at hh
      rw [inner_sub_right,babaiNearestPlane,hh,← inner_sub_right]
      have hle := coord_le_norm b i (t-latticePoint b w)
      have hh' := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hle
      rw [sq_abs] at hh'
      exact hh'.trans (le_mul_of_one_le_left (sq_nonneg D) (hm i))
  have hsum : (∑ i : Fin n, (2:ℝ)^(n-1-i.val)) ≤ 2^n := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (2:ℝ)^(n-1-k)), Finset.sum_range_reflect (fun k => (2:ℝ)^k)]
    have hh := geom_sum_mul (2:ℝ) n
    linarith
  rw [← (gsFrame b).sum_sq_inner_right]
  exact (Finset.sum_le_sum (fun i _ => hc i)).trans (by
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum (sq_nonneg D))

/-- The Hermite estimate raised to the power 2n. -/
theorem lll_hermite_pow [NeZero n] {b : Basis (Fin n) ℝ E} (h : IsLLLReduced (3/4) b)
    (e : OrthonormalBasis (Fin n) ℝ E) :
    (‖b 0‖^2)^n ≤ 2^(n*(n-1)/2)*|e.toBasis.det b|^2 := by
  have hb : gsOrtho b 0 = b 0 := by
    rw [gsOrtho, InnerProductSpace.gramSchmidt_def, Finset.sum_eq_zero (fun j hj => ?_),sub_zero]
    exact False.elim (Nat.not_lt_zero j.val (show j < (0 : Fin n) from Finset.mem_Iio.mp hj))
  have hi (i : Fin n) : ‖b 0‖^2 ≤ (2:ℝ)^i.val*‖gsOrtho b i‖^2 := by
    simpa only [hb,Fin.val_zero,Nat.sub_zero] using lll_ratio_two h (Fin.zero_le i)
  have hh := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => sq_nonneg ‖b 0‖)
    (fun i _ => hi i)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id,
    ← gs_det_sq b e] at hh
  exact hh

noncomputable def prefixGram (b : Fin n → E) (k : Fin n) :=
  Matrix.gram ℝ (fun j : ↥(Finset.Iic k) => b j)

/-- The Gram determinant of every prefix is the product of its squared heights. -/
theorem prefixGram_det (b : Basis (Fin n) ℝ E) (k : Fin n) :
    (prefixGram b k).det = ∏ j ∈ Finset.Iic k, ‖gsOrtho b j‖^2 := by
  classical
  let S := Finset.Iic k
  let R : Matrix S S ℝ := Matrix.of fun i j => inner ℝ (gsFrame b i) (b j)
  have htri : R.IsUpperTriangular := fun _ _ hij =>
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular (finrank_eq_card_basis b) b hij
  have hgram : prefixGram b k = R.transpose * R := by
    ext i j
    rw [Matrix.mul_apply]
    change inner ℝ (b i) (b j) = ∑ l : S, inner ℝ (gsFrame b l) (b i) * inner ℝ (gsFrame b l) (b j)
    rw [← (gsFrame b).sum_inner_mul_inner (b i) (b j)]
    conv_lhs => enter [2,l,1]; rw [real_inner_comm]
    rw [Finset.sum_coe_sort S (fun l => inner ℝ (gsFrame b l) (b i) * inner ℝ (gsFrame b l) (b j))]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro l _ hl
    have hil : (i : Fin n) < l := (Finset.mem_Iic.mp i.prop).trans_lt
      (lt_of_not_ge (fun h => hl (Finset.mem_Iic.mpr h)))
    rw [show inner ℝ (gsFrame b l) (b i) = 0 from
      InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular (finrank_eq_card_basis b) b hil,
      zero_mul]
  rw [hgram,Matrix.det_mul,Matrix.det_transpose,← sq, Matrix.det_of_isUpperTriangular htri,
    Finset.prod_pow, ← Finset.prod_coe_sort (Finset.Iic k) (fun j => ‖gsOrtho b j‖)]
  exact congrArg (· ^ 2) (Finset.prod_congr rfl fun (j : S) _ => gs_diag b j.val)

noncomputable def lovaszPotential (b : Fin n → E) := ∏ k, (prefixGram b k).det

omit [FiniteDimensional ℝ E] in
private theorem gs_agree (b c : Fin n → E) (i : Fin n) (h : ∀ j ≤ i, b j = c j) :
    gsOrtho b i = gsOrtho c i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [gsOrtho, gsOrtho, InnerProductSpace.gramSchmidt_def ℝ b, InnerProductSpace.gramSchmidt_def ℝ c,
      h i le_rfl]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [show InnerProductSpace.gramSchmidt ℝ b j = InnerProductSpace.gramSchmidt ℝ c j from
      ih j (Finset.mem_Iio.mp hj) (fun l hl => h l (hl.trans (Finset.mem_Iio.mp hj).le))]

omit [FiniteDimensional ℝ E] in
private theorem swap_first_height (b : Fin n → E) (p q : Fin n) (hadj : p.val+1=q.val) :
    ‖gsOrtho (b ∘ Equiv.swap p q) p‖^2 = ‖gsOrtho b q‖^2 + gsMu b q p ^2*‖gsOrtho b p‖^2 := by
  classical
  have hpq : p < q := (show p.val < q.val by omega)
  have hset : Finset.Iio q = insert p (Finset.Iio p) := by
    ext j; simp only [Finset.mem_Iio,Finset.mem_insert,Fin.ext_iff,Fin.lt_def]; omega
  have heq (j : Fin n) (hj : j < p) : gsOrtho (b ∘ Equiv.swap p q) j = gsOrtho b j := by
    apply gs_agree; intro l hl
    exact congrArg b (Equiv.swap_apply_of_ne_of_ne (hl.trans_lt hj).ne ((hl.trans_lt hj).trans hpq).ne)
  have hh : gsOrtho (b ∘ Equiv.swap p q) p = gsOrtho b q + gsMu b q p • gsOrtho b p := by
    change InnerProductSpace.gramSchmidt ℝ _ _ = InnerProductSpace.gramSchmidt ℝ _ _ + _
    rw [InnerProductSpace.gramSchmidt_def ℝ _ p, InnerProductSpace.gramSchmidt_def ℝ b q,
      hset, Finset.sum_insert (by simp)]
    simp only [Function.comp_apply,Equiv.swap_apply_left,Submodule.starProjection_singleton]
    have hs := Finset.sum_congr (s₁ := Finset.Iio p) rfl (fun j hj =>
      congrArg (fun g : E => (inner ℝ g (b q) / ‖g‖^2) • g) (heq j (Finset.mem_Iio.mp hj)))
    simp only [RCLike.ofReal_real_eq_id, id_eq] 
    change b q - _ = b q - _ + _
    rw [show (∑ j ∈ Finset.Iio p, (inner ℝ (gsOrtho (b ∘ Equiv.swap p q) j) (b q) /
      ‖gsOrtho (b ∘ Equiv.swap p q) j‖^2) • gsOrtho (b ∘ Equiv.swap p q) j) = _ from hs]
    unfold gsMu
    abel
  rw [hh,norm_add_sq_real,real_inner_smul_right,gs_orthogonal b hpq.ne',norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs]
  ring

private theorem prefix_pos (b : Basis (Fin n) ℝ E) (k : Fin n) : 0 < (prefixGram b k).det := by
  rw [prefixGram_det]
  exact Finset.prod_pos fun j _ => pow_pos (norm_pos_iff.mpr
    (InnerProductSpace.gramSchmidt_ne_zero (𝕜 := ℝ) j b.linearIndependent)) _

theorem lll_potential_swap_drop (b : Basis (Fin n) ℝ E) (p q : Fin n)
    (hadj : p.val+1=q.val) (δ : ℝ) (hfail :
      ‖gsOrtho b q‖^2 + gsMu b q p ^2*‖gsOrtho b p‖^2 < δ*‖gsOrtho b p‖^2) :
    lovaszPotential (b ∘ Equiv.swap p q) < δ*lovaszPotential b := by
  classical
  let σ := Equiv.swap p q
  have hpq : p < q := (show p.val < q.val by omega)
  have hrest (k : Fin n) (hk : k ≠ p) :
      (prefixGram (b ∘ σ) k).det = (prefixGram b k).det := by
    let e : Equiv.Perm ↥(Finset.Iic k) := σ.subtypePerm (fun j => by
      simp only [σ,Finset.mem_Iic,Equiv.swap_apply_def]
      split_ifs <;> subst_vars <;> simp_all only [Fin.le_def,Fin.ext_iff] <;> omega)
    exact Matrix.det_submatrix_equiv_self e (prefixGram b k)
  let b' := b.reindex σ
  have hb' : (b' : Fin n → E) = b ∘ σ := by ext j; simp [b',σ,Basis.reindex_apply]
  have hs (j : Fin n) (hj : j < p) : gsOrtho b' j = gsOrtho b j := by
    rw [hb']; apply gs_agree; intro l hl
    exact congrArg b (Equiv.swap_apply_of_ne_of_ne (hl.trans_lt hj).ne ((hl.trans_lt hj).trans hpq).ne)
  have hlocal : (prefixGram (b ∘ σ) p).det < δ*(prefixGram b p).det := by
    rw [← hb', prefixGram_det, prefixGram_det, ← Finset.insert_Iio p,
      Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have he : (∏ j ∈ Finset.Iio p, ‖gsOrtho b' j‖^2) = ∏ j ∈ Finset.Iio p, ‖gsOrtho b j‖^2 :=
      Finset.prod_congr rfl fun j hj => by rw [hs j (Finset.mem_Iio.mp hj)]
    rw [he,← mul_assoc,hb',swap_first_height b p q hadj]
    exact mul_lt_mul_of_pos_right hfail (Finset.prod_pos fun j _ => pow_pos
      (norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero (𝕜 := ℝ) j b.linearIndependent)) _)
  unfold lovaszPotential
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p),
    ← Finset.mul_prod_erase Finset.univ (fun k => (prefixGram b k).det) (Finset.mem_univ p),
    ← mul_assoc]
  rw [Finset.prod_congr rfl (fun i hi => hrest i (Finset.ne_of_mem_erase hi))]
  exact mul_lt_mul_of_pos_right hlocal (Finset.prod_pos fun i _ => prefix_pos b i)

omit [FiniteDimensional ℝ E] in
/-- An elementary size reduction preserves every leading Gram determinant. -/
theorem potential_shear (b : Fin n → E) {p q : Fin n} (hpq : p < q) (c : ℤ) :
    lovaszPotential (Function.update b q (b q + (c : ℝ) • b p)) = lovaszPotential b := by
  classical
  unfold lovaszPotential
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : q ≤ k
  · let S := Finset.Iic k
    let P : S := ⟨p,Finset.mem_Iic.mpr (hpq.le.trans hk)⟩
    let Q : S := ⟨q,Finset.mem_Iic.mpr hk⟩
    have hne : P ≠ Q := fun h => hpq.ne (congrArg Subtype.val h)
    let G := prefixGram b k
    have hentry : prefixGram (Function.update b q (b q+(c:ℝ) • b p)) k =
        Matrix.transvection Q P (c:ℝ) * G * Matrix.transvection P Q (c:ℝ) := by
      let T := Matrix.transvection Q P (c:ℝ)
      have hr (i j : S) : (T*G) i j = if i.val=q then G i j+(c:ℝ)*G P j else G i j := by
        by_cases h : i=Q
        · subst i; simp [T,Q]
        · have hn : i.val ≠ q := fun he => h (Subtype.ext he)
          simp [T,h,hn]
      have hc (i j : S) : (T*G*Matrix.transvection P Q (c:ℝ)) i j =
          if j.val=q then (T*G) i j+(c:ℝ)*(T*G) i P else (T*G) i j := by
        by_cases h : j=Q
        · subst j; simp [Q]
        · have hn : j.val ≠ q := fun he => h (Subtype.ext he)
          simp [h,hn]
      ext i j
      change inner ℝ _ _ = (T*G*Matrix.transvection P Q (c:ℝ)) i j
      rw [hc]; simp only [hr]
      by_cases hi : i.val=q <;> by_cases hj : j.val=q <;>
        simp only [G,P,prefixGram,Matrix.gram_apply,Function.update_apply,hi,hj,
          ↓reduceIte,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]; ring
    rw [hentry,Matrix.det_mul,Matrix.det_mul,Matrix.det_transvection_of_ne Q P hne.symm,
      Matrix.det_transvection_of_ne P Q hne,one_mul,mul_one]
  · congr 1
    ext i j
    have hne (x : ↥(Finset.Iic k)) : x.val ≠ q := fun h =>
      hk (h ▸ Finset.mem_Iic.mp x.prop)
    simp [prefixGram,Function.update_of_ne (hne i),Function.update_of_ne (hne j)]

def IntegralGram (b : Fin n → E) : Prop :=
  ∀ i j, ∃ z : ℤ, inner ℝ (b i) (b j) = z

theorem one_le_potential_of_integral (b : Basis (Fin n) ℝ E) (h : IntegralGram b) :
    1 ≤ lovaszPotential b := by
  classical
  apply Finset.one_le_prod₀
  intro k _
  choose Z hZ using h
  let M : Matrix (Finset.Iic k) (Finset.Iic k) ℤ := Matrix.of fun i j => Z i j
  have he : (prefixGram b k).det = (M.det : ℝ) := by
    rw [Int.cast_det]
    congr 1
    ext i j
    exact hZ i j
  have hp := prefix_pos b k
  rw [he] at hp ⊢
  have hz : 0 < M.det := by exact_mod_cast hp
  exact_mod_cast (show 1 ≤ M.det by omega)

/-- Finite executions with arbitrary interleaving of integer shears and failed
Lovász tests. Only the second operation increments the swap counter. -/
inductive LLLTrace (δ : ℝ) (start : Basis (Fin n) ℝ E) : Basis (Fin n) ℝ E → ℕ → Prop
  | nil : LLLTrace δ start start 0
  | shear {b b' : Basis (Fin n) ℝ E} {s : ℕ} (prev : LLLTrace δ start b s) {p q : Fin n} (hpq : p < q) (c : ℤ)
      (step : (b' : Fin n → E) = Function.update (b : Fin n → E) q (b q+(c:ℝ) • b p)) :
      LLLTrace δ start b' s
  | swap {b s} (prev : LLLTrace δ start b s) (p q : Fin n) (hadj : p.val+1=q.val)
      (failed : ‖gsOrtho b q‖^2 + gsMu b q p^2*‖gsOrtho b p‖^2 < δ*‖gsOrtho b p‖^2) :
      LLLTrace δ start (b.reindex (Equiv.swap p q)) (s+1)

theorem LLLTrace.bound {δ : ℝ} (hd : 0 < δ) {b b' : Basis (Fin n) ℝ E} {s : ℕ}
    (t : LLLTrace δ b b' s) : lovaszPotential b' ≤ δ^s * lovaszPotential b := by
  induction t with
  | nil => simp
  | shear prev hpq c step ih => rwa [step,potential_shear _ hpq]
  | swap prev p q hadj failed ih =>
    rw [Basis.coe_reindex,Equiv.symm_swap,pow_succ',mul_assoc]
    exact (lll_potential_swap_drop _ p q hadj δ failed).le.trans (mul_le_mul_of_nonneg_left ih hd.le)

omit [FiniteDimensional ℝ E] in
theorem LLLTrace.integral {δ : ℝ} {b b' : Basis (Fin n) ℝ E} {s : ℕ}
    (t : LLLTrace δ b b' s) (h : IntegralGram b) : IntegralGram b' := by
  induction t with
  | nil => exact h
  | swap prev p q _ _ ih => intro i j; simp only [Basis.reindex_apply]; exact ih _ _
  | @shear a a' _ prev p q hpq c step ih =>
    choose Z hZ using ih
    intro i j
    rw [step]
    by_cases hi : i=q <;> by_cases hj : j=q <;>
      simp only [Function.update_apply, hi, hj, ite_true, ite_false, inner_add_left,
        inner_add_right, real_inner_smul_left, real_inner_smul_right, hZ] <;>
      norm_cast <;> exact ⟨_,rfl⟩

theorem lll_swap_count_le {δ : ℝ} (hpos : 0 < δ) (hlt : δ < 1)
    {b b' : Basis (Fin n) ℝ E} {s : ℕ} (t : LLLTrace δ b b' s) (h : IntegralGram b) :
    (s : ℝ) ≤ Real.logb δ⁻¹ (lovaszPotential b) := by
  have hb := one_le_potential_of_integral b h
  apply (Real.le_logb_iff_rpow_le ((one_lt_inv₀ hpos).mpr hlt) (by linarith)).mpr
  rw [Real.rpow_natCast, inv_pow,inv_eq_one_div,div_le_iff₀ (pow_pos hpos _),mul_comm]
  exact (one_le_potential_of_integral b' (t.integral h)).trans (t.bound hpos)

theorem lll_swap_count_polynomial {δ : ℝ} (hpos : 0 < δ) (hlt : δ < 1)
    {b b' : Basis (Fin n) ℝ E} {s : ℕ} (t : LLLTrace δ b b' s) (h : IntegralGram b)
    (M : ℝ) (hM : 1 ≤ M) (hm : ∀ i, ‖b i‖^2 ≤ M) :
    (s : ℝ) ≤ (n : ℝ)^2 * Real.logb δ⁻¹ M := by
  have hp (i : Fin n) : ‖gsOrtho b i‖^2 ≤ M := by
    have hl := coord_le_norm b i (b i)
    rw [gs_diag, abs_of_nonneg (norm_nonneg _)] at hl
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hl).trans (hm i)
  have hmax (k : Fin n) : (prefixGram b k).det ≤ M^n := by
    rw [prefixGram_det]
    calc
      _ ≤ ∏ _ ∈ Finset.Iic k, M := Finset.prod_le_prod₀ (fun j _ => sq_nonneg _) (fun j _ => hp j)
      _ = M^(Finset.Iic k).card := Finset.prod_const _
      _ ≤ M^n := pow_le_pow_right₀ hM (by simp)
  have hu := Finset.prod_le_prod₀ (s := Finset.univ) (fun k _ => (prefix_pos b k).le)
    (fun k _ => hmax k)
  change lovaszPotential b ≤ _ at hu
  simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin] at hu
  have hh := Real.logb_le_logb_of_le ((one_lt_inv₀ hpos).mpr hlt)
    (lt_of_lt_of_le zero_lt_one (one_le_potential_of_integral b h)) hu
  rw [Real.logb_pow,Real.logb_pow] at hh
  exact (lll_swap_count_le hpos hlt t h).trans (by linarith)

private theorem two_half_sq (s : ℕ) : ((2:ℝ)^((s:ℝ)/2))^2 = 2^s := by
  rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
    Real.rpow_natCast]

theorem babai_lll_cvp {b : Basis (Fin n) ℝ E} (h : IsLLLReduced (3/4) b) (t : E) :
    ‖t-babaiNearestPlane b t‖ ≤ (2:ℝ)^((n:ℝ)/2) * Metric.infDist t (Set.range (latticePoint b)) := by
  have hp : 0 < (2:ℝ)^((n:ℝ)/2) := by positivity
  rw [mul_comm, ← div_le_iff₀ hp, Metric.le_infDist (Set.range_nonempty _)]
  rintro _ ⟨w,rfl⟩
  rw [div_le_iff₀ hp, dist_eq_norm, mul_comm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,two_half_sq]
  exact babai_lll_cvp_sq h t w

theorem lll_svp_three_quarters [NeZero n] {b : Basis (Fin n) ℝ E} (h : IsLLLReduced (3/4) b)
    (z : Fin n → ℤ) (hz : latticePoint b z ≠ 0) :
    ‖b 0‖ ≤ (2:ℝ)^(((n-1 : ℕ):ℝ)/2)*‖latticePoint b z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,two_half_sq]
  simpa only [show ((3/4-1/4 : ℝ)⁻¹) = 2 by norm_num] using lll_svp_approx h z hz

theorem lll_hermite [NeZero n] {b : Basis (Fin n) ℝ E} (h : IsLLLReduced (3/4) b)
    (e : OrthonormalBasis (Fin n) ℝ E) :
    ‖b 0‖ ≤ (2:ℝ)^(((n-1:ℕ):ℝ)/4)*|e.toBasis.det b|^(n:ℝ)⁻¹ := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have htri := Finset.sum_range_id_mul_two n
  rw [Finset.sum_range_id] at htri
  have he : (((n*(n-1)/2:ℕ):ℝ))*2 = (n:ℝ)*((n-1:ℕ):ℝ) := by exact_mod_cast htri
  apply le_of_pow_le_pow_left₀ (n := 2*n) (Nat.mul_ne_zero (by decide) (NeZero.ne n)) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (abs_nonneg _),Nat.cast_mul,Nat.cast_ofNat,
    show (((n-1:ℕ):ℝ)/4)*(2*n) = ((n*(n-1)/2:ℕ):ℝ) by linarith,
    show (n:ℝ)⁻¹*(2*n) = (2:ℝ) by field_simp, Real.rpow_natCast,Real.rpow_two, pow_mul]
  exact lll_hermite_pow h e

end Orthogonalization

/-- A separation bound gives strict uniqueness throughout the open half-radius ball. -/
theorem unique_closest_of_lt_half {E : Type*} [SeminormedAddCommGroup E]
    (L : AddSubgroup E) {v t : E} (hv : v ∈ L) {s : ℝ}
    (hs : ∀ x ∈ L, x ≠ 0 → s ≤ ‖x‖) (ht : dist t v < s / 2) :
    ∀ w ∈ L, w ≠ v → dist t v < dist t w := by
  intro w hw hne
  have h := hs _ (L.sub_mem hw hv) (sub_ne_zero.mpr hne)
  rw [← dist_eq_norm] at h
  have hh := dist_triangle w t v
  rw [dist_comm w t] at hh
  linarith

/-- Unique closest points also determine their scalar labels uniquely. The label
map can identify several representatives of a scalar. -/
theorem unique_scalar_of_lt_half {E : Type*} [NormedAddCommGroup E] (L : AddSubgroup E)
    (label : L → ZMod Secp256k1.n) (v : L) (t : E) {s : ℝ}
    (hs : ∀ w ∈ L, w ≠ 0 → s ≤ ‖w‖) (ht : dist t v.val < s/2) :
    ∃! x : ZMod Secp256k1.n, ∃ w : L, label w = x ∧
      ∀ u : L, dist t w.val ≤ dist t u.val := by
  have h := unique_closest_of_lt_half L v.prop hs ht
  refine ⟨label v, ⟨v,rfl,?_⟩,?_⟩
  · intro u
    by_cases he : u.val = v.val
    · rw [he]
    · exact (h u.val u.prop he).le
  · rintro x ⟨w,rfl,hw⟩
    congr 1
    apply Subtype.ext
    by_contra he
    exact (h w.val w.prop he).not_ge (hw v)

/-- Uniform additive masks give exactly one preimage of each observation for
each fixed scalar, including for a vector of independent uniform masks. -/
theorem secp256k1_uniform_mask_fiber {d : ℕ}
    (offset : ZMod Secp256k1.n → Fin d → ZMod Secp256k1.n) (x : ZMod Secp256k1.n)
    (obs : Fin d → ZMod Secp256k1.n) :
    ∃! mask : Fin d → ZMod Secp256k1.n, mask + offset x = obs :=
  ⟨obs-offset x,sub_add_cancel _ _,fun _ h => eq_sub_of_add_eq h⟩

namespace GLV

open Secp256k1

theorem lambda_cyclotomic : (lam : ZMod n)^2 + lam + 1 = 0 := by
  have h : n ∣ lam^2+lam+1 := by decide
  simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ _).mpr h

def a₁ : ℤ := 0x3086d221a7d46bcde86c90e49284eb15
def b₁ : ℤ := -0xe4437ed6010e88286f547fa90abfe4c3
def a₂ : ℤ := 0x114ca50f7a8e2f3f657c1108d9d44cfd8
def b₂ : ℤ := a₁

/-- Successive Euclidean remainders paired with the negative coefficient of λ. -/
def euclidPair : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((n,0),(lam,-1))
  | k+1 =>
    let (u,v) := euclidPair k
    let q := u.1/v.1
    (v,(u.1-q*v.1,u.2-q*v.2))

set_option maxRecDepth 4096 in
theorem euclid_basis : euclidPair 70 = ((a₂,b₂),(a₁,b₁)) := by decide

def memKernel (u v : ℤ) : Prop := (n : ℤ) ∣ u + (lam : ℤ)*v

theorem kernel_iff (u v : ℤ) : memKernel u v ↔
    (u : ZMod n) + (v : ZMod n) * (lam : ZMod n) = 0 := by
  rw [memKernel, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [mul_comm]

theorem basis_in_kernel : memKernel a₁ b₁ ∧ memKernel a₂ b₂ := by
  change (_ ∣ _) ∧ (_ ∣ _)
  decide

theorem basis_det : a₁*b₂-a₂*b₁ = (n : ℤ) := by decide

theorem kernel_iff_basis_span (u v : ℤ) : memKernel u v ↔
    ∃ x y : ℤ, u = a₁*x+a₂*y ∧ v = b₁*x+b₂*y := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨b₂*z+(-21011179226632705335158493575954588082)*v, -b₁*z+(-98834128363575826231712400374302886273)*v, ?_, ?_⟩ <;>
      norm_num [a₁,b₁,a₂,b₂,n,lam] at hz ⊢ <;> linarith
  · rintro ⟨x,y,rfl,rfl⟩
    obtain ⟨c,hc⟩ := basis_in_kernel.1
    obtain ⟨d,hd⟩ := basis_in_kernel.2
    refine ⟨c*x+d*y, ?_⟩
    linear_combination x*hc+y*hd

theorem basis_coordinate_bounds :
    |a₁| < 2^128 ∧ |b₁| < 2^128 ∧ 2^128 < |a₂| ∧ |a₂| < 2^129 ∧ |b₂| < 2^128 := by decide

def gram₁ := a₁^2 + b₁^2
def dot₁₂ := a₁*a₂+b₁*b₂

/-- Gauss reduction in dimension two, with the inequalities cleared of denominators. -/
theorem gauss_reduced : 2*|dot₁₂| ≤ gram₁ ∧ gram₁ ≤ a₂^2+b₂^2 := by decide

noncomputable def vectors : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[(a₁ : ℝ),(b₁ : ℝ)],!₂[(a₂ : ℝ),(b₂ : ℝ)]]

theorem vectors_lll : IsLLLReduced (3/4) vectors := by
  have h₀ : gsOrtho vectors 0 = vectors 0 := InnerProductSpace.gramSchmidt_bot ℝ vectors
  have hnorm (i : Fin 2) : ‖vectors i‖^2 = (vectors i 0)^2+(vectors i 1)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  have hinner : inner ℝ (vectors 0) (vectors 1) = (dot₁₂ : ℝ) := by
    simp [PiLp.inner_apply,Fin.sum_univ_two,vectors,dot₁₂,
      RCLike.inner_apply, mul_comm]
  have hmu : gsMu vectors 1 0 = (dot₁₂:ℝ)/gram₁ := by
    rw [gsMu,h₀,hinner,hnorm]; simp [vectors,gram₁]
  have hsize : |gsMu vectors 1 0| ≤ 1/2 := by
    rw [hmu]; norm_num [dot₁₂,gram₁,a₁,b₁,a₂,b₂]
  have hexp : vectors 1 = gsOrtho vectors 1 + gsMu vectors 1 0 • gsOrtho vectors 0 := by
    convert gs_expansion vectors (1 : Fin 2) using 2
    rw [show Finset.Iio (1:Fin 2) = {0} by decide, Finset.sum_singleton]
  have hpyth := congrArg (fun x => ‖x‖^2) hexp
  simp only [norm_add_sq_real,real_inner_smul_right,gs_orthogonal vectors (by decide : (1:Fin 2) ≠ 0),
    mul_zero,add_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hpyth
  refine ⟨?_,by norm_num,by norm_num,?_,?_⟩
  · rw [linearIndependent_fin2]
    constructor
    · intro h
      have hh := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
      norm_num [vectors,a₂] at hh
    · intro c h
      have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
      have h₂ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
      norm_num [vectors,a₁,b₁,a₂,b₂] at h₁ h₂
      linarith
  · intro i j hj
    have hi : i = 1 := Fin.ext (show i.val = 1 by omega)
    have hj' : j = 0 := Fin.ext (show j.val = 0 by omega)
    rw [hi,hj']; exact hsize
  · intro i j hj
    have hi : i = 1 := Fin.ext (show i.val = 1 by omega)
    have hj' : j = 0 := Fin.ext (show j.val = 0 by omega)
    subst i; subst j
    rw [← hpyth,h₀,hnorm,hnorm]
    norm_num [vectors,a₁,b₁,a₂,b₂]

/-- Integer nearest rounding with upward tie breaking. -/
def nearest (x d : ℤ) := (2*x+d)/(2*d)

private theorem nearest_bounds (x d : ℤ) (hd : 0 < d) :
    -d ≤ 2*(x-d*nearest x d) ∧ 2*(x-d*nearest x d) ≤ d := by
  have hp : 0 < 2*d := by omega
  have h := Int.emod_add_mul_ediv (2*x+d) (2*d)
  have h₀ := Int.emod_nonneg (2*x+d) hp.ne'
  have h₁ := Int.emod_lt_of_pos (2*x+d) hp
  unfold nearest
  constructor <;> nlinarith

/-- Reverse Gram–Schmidt back-substitution at target (k,0). -/
def decompose (k : ℤ) : ℤ × ℤ :=
  let y := nearest (-b₁*k) n
  let x := nearest (a₁*k-dot₁₂*y) gram₁
  (k-a₁*x-a₂*y, -b₁*x-b₂*y)

theorem secp256k1_glv_babai_decomposition (k : ZMod n) :
    let p := decompose k.val
    (p.1 : ZMod n) + (p.2 : ZMod n) * (lam : ZMod n) = k ∧
      |p.1| < 2^128 ∧ |p.2| < 2^128 := by
  let u : ℤ := k.val
  let y := nearest (-b₁*u) n
  let x := nearest (a₁*u-dot₁₂*y) gram₁
  change (((u-a₁*x-a₂*y : ℤ) : ZMod n) + ((-b₁*x-b₂*y : ℤ) : ZMod n) * lam = k) ∧ _
  constructor
  · have h₁ := (kernel_iff ..).mp basis_in_kernel.1
    have h₂ := (kernel_iff ..).mp basis_in_kernel.2
    have hu : (u : ZMod n) = k := by simp [u]
    push_cast
    linear_combination hu - (x : ZMod n) * h₁ - (y : ZMod n) * h₂
  · change |u-a₁*x-a₂*y| < 2^128 ∧ |-b₁*x-b₂*y| < 2^128
    have hy := nearest_bounds (-b₁*u) (n : ℤ) (by decide)
    have hx := nearest_bounds (a₁*u-dot₁₂*y) gram₁ (by decide)
    change -↑n ≤ 2*(-b₁*u-(n:ℤ)*y) ∧ 2*(-b₁*u-(n:ℤ)*y) ≤ ↑n at hy
    change -gram₁ ≤ 2*(a₁*u-dot₁₂*y-gram₁*x) ∧ 2*(a₁*u-dot₁₂*y-gram₁*x) ≤ gram₁ at hx
    norm_num [gram₁, dot₁₂, a₁, b₁, a₂, b₂, n, abs_lt] at hy hx ⊢
    constructor <;> constructor <;> linarith

theorem decomposition_smul (k : ZMod n) (P : Secp256k1.Subgroup) :
    k • P = (decompose k.val).1 • P + (decompose k.val).2 • ((lam : ZMod n) • P) := by
  have h := (secp256k1_glv_babai_decomposition k).1
  simpa only [add_smul,mul_smul,Int.cast_smul_eq_zsmul] using
    (congrArg (fun a : ZMod n => a • P) h).symm

end GLV
end RhoFloor.LatticeHardnessFloor
