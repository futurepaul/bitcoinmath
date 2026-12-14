module

public import RhoFloor.Frontier.Track55DegDAnalyticRank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.MvPolynomial.Funext

/-! Alternating matrices, the second Koszul map and Boolean wire spaces. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track55
open Matrix Module
variable {s : ℕ} {R : Type} [CommRing R]
abbrev Mat (s : ℕ) (R : Type) := Matrix (Fin s) (Fin s) R
def adj3 (A B : Mat s R) :=
  A*B+B*A-trace A • B-trace B • A+(trace A * trace B-trace (A*B)) • (1 : Mat s R)
def comm (A B : Mat s R) := A*B-B*A
def partner (A C : Mat s R) := trace A • C - (A*C+C*A)

lemma trace_comm (A B : Mat s R) : trace (comm A B) = 0 := by
  rw [comm,trace_sub,trace_mul_comm,sub_self]

lemma trace_left_comm (A B : Mat s R) : trace (A * comm A B) = 0 := by
  rw [comm,mul_sub,trace_sub,← mul_assoc,trace_mul_comm (A*A),← mul_assoc B A A,
    trace_mul_comm (B*A),sub_self]

lemma trace_right_comm (A B : Mat s R) : trace (B * comm A B) = 0 := by
  rw [show comm A B = -comm B A by unfold comm; abel,mul_neg,trace_neg,trace_left_comm,neg_zero]

lemma trace_partner {A C : Mat s R} (h : trace C = 0) (g : trace (A*C) = 0) :
    trace (partner A C) = 0 := by
  simp [partner,trace_mul_comm C A,h,g]

lemma adj3_one {A C : Mat s R} (h : trace C = 0) (g : trace (A*C) = 0) :
    adj3 1 (partner A C) = adj3 A (((s : R)-2) • C) := by
  simp only [adj3,trace_partner h g,one_mul,mul_one,trace_one,Fintype.card_fin,
    trace_smul,h,mul_smul_comm,smul_mul_assoc,g,smul_zero,mul_zero,sub_zero,zero_smul]
  unfold partner
  module

lemma adj3_cross (A B : Mat s R) :
    adj3 A (partner B (comm A B)) = adj3 B (partner A (comm A B)) := by
  let C := comm A B
  have h : trace (A * partner B C) = trace (B * partner A C) := by
    simp only [partner,mul_sub,mul_smul_comm,mul_add,trace_sub,trace_smul,
      trace_add,show trace (A*C) = 0 from trace_left_comm A B,
      show trace (B*C) = 0 from trace_right_comm A B,smul_zero]
    rw [← mul_assoc A C B,trace_mul_comm (A*C) B,← mul_assoc B C A,trace_mul_comm (B*C) A,
      add_comm (trace (A*(B*C)))]
  have g : A * (B*C)+C*(B*A) = B*(A*C)+C*(A*B) := by
    unfold C comm; noncomm_ring
  unfold adj3
  rw [trace_partner (trace_comm A B) (trace_right_comm A B),
    trace_partner (trace_comm A B) (trace_left_comm A B),h]
  simp only [partner,mul_sub,sub_mul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    mul_assoc,zero_smul,mul_zero]
  linear_combination (norm := module) -g

theorem adj3_commutator_kernel_universal (hs : 3 ≤ s) (A B : Mat s R) :
    let C := comm A B
    let U := (s-2) • C
    adj3 1 (partner A C) = adj3 A U ∧ adj3 1 (partner B C) = adj3 B U ∧
      adj3 A (partner B C) = adj3 B (partner A C) := by
  dsimp only
  rw [← Nat.cast_smul_eq_nsmul R,Nat.cast_sub (by omega),Nat.cast_ofNat]
  exact ⟨adj3_one (trace_comm A B) (trace_left_comm A B),
    adj3_one (trace_comm A B) (trace_right_comm A B),adj3_cross A B⟩

theorem deep_chain (h x₁ x₂ x₃ x₄ z₁ z₂ z₃ : R) :
    h^3*z₃-x₁*x₂*x₃*x₄ = h^2*(h*z₃-z₂*x₄)+h*x₄*(h*z₂-z₁*x₃)+x₃*x₄*(h*z₁-x₁*x₂) := by ring

def parameterBits (n s : ℕ) := (2*s+1)*n+s^2+2*s+1

theorem parameter_count : parameterBits 6 5 = 102 ∧ 2^6 < parameterBits 6 5 ∧
    parameterBits 8 7 = 184 ∧ parameterBits 8 7 < 2^8 := by decide


section Skew
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

lemma rank_factor (M : Matrix I I K) :
    ∃ (D : Matrix I (Fin M.rank) K) (L : Matrix (Fin M.rank) I K), M * D * L = M := by
  let f := M.mulVecLin
  let e := (finBasis K f.range).equivFun
  let l := e.toLinearMap.comp f.rangeRestrict
  obtain ⟨u,hu⟩ := l.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (e.surjective.comp f.surjective_rangeRestrict))
  unfold Matrix.rank
  refine ⟨LinearMap.toMatrix' u, LinearMap.toMatrix' l, ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, ← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  exact congrArg Subtype.val (e.injective (DFunLike.congr_fun hu (l (Pi.single i 1))))

theorem skewSymm_rank_even [CharZero K] (M : Matrix I I K) (h : Mᵀ = -M) :
    Even M.rank := by
  obtain ⟨D,L,hD⟩ := rank_factor M
  let B := Dᵀ * M * D
  have e : Lᵀ * B * L = M := by
    have g := congrArg Matrix.transpose hD
    simp only [transpose_mul,h,Matrix.mul_neg,neg_inj] at g
    unfold B
    rw [← Matrix.mul_assoc,g,hD]
  have r : B.rank = Fintype.card (Fin M.rank) := by
    refine le_antisymm B.rank_le_card_width ?_
    rw [Fintype.card_fin]
    exact (congrArg Matrix.rank e).ge.trans
      ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  have hn : B.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det B).mp
    (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr r)))
  have ht : Bᵀ = -B := by simp [B,h,Matrix.mul_assoc]
  rcases Nat.even_or_odd M.rank with a|a
  · exact a
  · have he := det_transpose B
    rw [ht,det_neg,Fintype.card_fin,a.neg_one_pow,neg_one_mul] at he
    exact (hn (by linear_combination -he/2)).elim
end Skew

section Koszul
abbrev Five := Fin 5
abbrev TenIdx := Fin 10
abbrev Three := Fin 3
abbrev Nine := Three × Three
abbrev Block := TenIdx × Three
abbrev Full := Block × Three
abbrev Coords (I : Type) := I × I × I
abbrev Tensor (I R : Type) := Coords I → R

def pairs : TenIdx → Five × Five :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def triples : TenIdx → Five × Five × Five :=
  ![(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)]
def faces : TenIdx → TenIdx × TenIdx × TenIdx :=
  ![(4,1,0),(5,2,0),(6,3,0),(7,2,1),(8,3,1),(9,3,2),(7,5,4),(8,6,4),(9,6,5),(9,8,7)]

def wedge (a : Five → R) : Mat 10 R := of fun i j =>
  (if j = (faces i).1 then a (triples i).1 else 0) -
  (if j = (faces i).2.1 then a (triples i).2.1 else 0) +
  (if j = (faces i).2.2 then a (triples i).2.2 else 0)

def wedgeOne (a : Five → R) : Matrix TenIdx Five R := of fun i j =>
  (if j = (pairs i).2 then a (pairs i).1 else 0) -
  (if j = (pairs i).1 then a (pairs i).2 else 0)

lemma wedge_zero (a : Five → R) : wedge a * wedgeOne a = 0 := by
  have hf : ∀ i, pairs (faces i).1 = (triples i).2 ∧
      pairs (faces i).2.1 = ((triples i).1,(triples i).2.2) ∧
      pairs (faces i).2.2 = ((triples i).1,(triples i).2.1) := by decide +kernel
  ext i j
  simp [Matrix.mul_apply,wedge,add_mul,sub_mul,ite_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp only [wedgeOne,of_apply,(hf i).1,(hf i).2.1,(hf i).2.2]
  split_ifs <;> ring

lemma wedge_rank {K : Type} [Field K] (a : Five → K) : (wedge a).rank ≤ 6 := by
  by_cases h : a = 0
  · have he : wedge a = 0 := by ext; simp [wedge,h]
    simp [he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let W := LinearMap.ker (wedgeOne a).mulVecLin
  have eq (x : W) (j : Five) : a i * x.val j = a j * x.val i := by
    have hp (b : TenIdx) : a (pairs b).1 * x.val (pairs b).2 =
        a (pairs b).2 * x.val (pairs b).1 := by
      have := congrFun (show wedgeOne a *ᵥ x.val = 0 from x.property) b
      simpa [mulVec,dotProduct,wedgeOne,sub_mul,ite_mul,Finset.sum_sub_distrib,sub_eq_zero]
        using this
    have hall : ∀ u v : Five, u = v ∨ ∃ b, pairs b = (u,v) ∨ pairs b = (v,u) := by decide +kernel
    rcases hall i j with h|⟨b,h|h⟩
    · rw [h]
    · simpa only [h] using hp b
    · simpa only [h] using (hp b).symm
  let l : W →ₗ[K] K := (LinearMap.proj i).comp W.subtype
  have inj : Function.Injective l := by
    intro x y hxy
    ext j
    exact mul_left_cancel₀ hi ((eq x j).trans ((congrArg (a j * ·) hxy).trans (eq y j).symm))
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  have h2 : (wedgeOne a).rank + finrank K W = 5 := by
    simpa [Five,Matrix.rank,W] using (wedgeOne a).mulVecLin.finrank_range_add_finrank_ker
  have h3 := rank_add_rank_le_card_of_mul_eq_zero (wedge_zero a)
  rw [finrank_self] at h1
  rw [Fintype.card_fin] at h3
  omega


def rankOne {I : Type} (a b c : I → R) : Tensor I R :=
  fun z => a z.1 * b z.2.1 * c z.2.2

def K2 (T : Tensor Nine R) (P : Five → Nine → R) : Matrix Full Full R :=
  of fun i j => wedge (fun t => ∑ a, P t a * T (a,(j.1.2,j.2),(i.1.2,i.2))) i.1.1 j.1.1

lemma wedge_scale (u : Five → R) (b c : R) (i j : TenIdx) :
    wedge (fun t => u t*b*c) i j = c * wedge u i j * b := by
  simp only [wedge,of_apply]; split_ifs <;> ring

theorem rank_K2_rank1_le_6 {K : Type} [Field K] (P : Five → Nine → K) (a b c : Nine → K) :
    (K2 (rankOne a b c) P).rank ≤ 6 := by
  let v (t) := ∑ i, P t i * a i
  let U : Matrix Full TenIdx K := of fun i t => if t = i.1.1 then c (i.1.2,i.2) else 0
  let V' : Matrix TenIdx Full K := of fun t j => if t = j.1.1 then b (j.1.2,j.2) else 0
  have he : K2 (rankOne a b c) P = U * wedge v * V' := by
    ext i j
    simp only [K2,rankOne,of_apply,← mul_assoc,← Finset.sum_mul]
    rw [wedge_scale]
    simp [U,V',Matrix.mul_apply,mul_ite,ite_mul,v]
  rw [he]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (wedge_rank v))

def mm3 (R : Type) [CommRing R] : Tensor Nine R :=
  fun ⟨a,b,c⟩ => if a = (c.1,b.1) ∧ c.2 = b.2 then 1 else 0

def P5 (R : Type) [CommRing R] : Five → Nine → R :=
  fun t a => (!![0,0,1,0,0,1,0,0,1; 1,0,-1,0,0,-1,-1,0,0; 0,1,0,1,0,0,0,0,0;
    0,0,0,0,0,0,-1,-1,1; 0,-1,-1,-1,-1,0,0,0,0] : Matrix Five (Fin 9) R)
      t ⟨3*a.1.val+a.2.val,by omega⟩

def core30 (R : Type) [CommRing R] : Matrix Block Block R :=
  of fun i j => wedge (fun t => P5 R t (i.2,j.2)) i.1 j.1

open scoped Kronecker
lemma mm3_decompose : K2 (mm3 R) (P5 R) = core30 R ⊗ₖ (1 : Mat 3 R) := by
  ext i j
  have he (t : Five) : (∑ a, P5 R t a * mm3 R (a,(j.1.2,j.2),(i.1.2,i.2))) =
      if i.2 = j.2 then P5 R t (i.1.2,j.1.2) else 0 := by
    by_cases h : i.2 = j.2 <;> simp [mm3,h,mul_ite]
  simp only [K2,of_apply,he,kroneckerMap_apply,core30,Matrix.one_apply]
  by_cases h : i.2 = j.2 <;> simp [h,wedge]

def TensorSize {I : Type} (r : ℕ) (T : Tensor I ℚ) : Prop :=
  ∃ a b c : Fin r → I → ℚ, T = ∑ i, rankOne (a i) (b i) (c i)

open MvPolynomial
def BorderTensor {I : Type} (r : ℕ) (T : Tensor I ℚ) : Prop :=
  ∀ p : MvPolynomial (Coords I) ℚ, (∀ U, TensorSize r U → eval U p = 0) → eval T p = 0
def borderTensorRank {I : Type} (T : Tensor I ℚ) : ℕ∞ :=
  ⨅ r : ℕ, ⨅ _ : BorderTensor r T, (r : ℕ∞)

lemma K2_subadd (T U : Tensor Nine ℚ) (P : Five → Nine → ℚ) :
    (K2 (T+U) P).rank ≤ (K2 T P).rank + (K2 U P).rank := by
  have e : K2 (T+U) P = K2 T P + K2 U P := by
    ext
    simp only [K2,of_apply,Pi.add_apply,mul_add,Finset.sum_add_distrib,wedge,Matrix.add_apply]
    split_ifs <;> ring
  rw [e,Matrix.rank,mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma K2_bound {r : ℕ} {T : Tensor Nine ℚ} (h : TensorSize r T) (P : Five → Nine → ℚ) :
    (K2 T P).rank ≤ 6*r := by
  obtain ⟨a,b,c,rfl⟩ := h
  suffices ∀ S : Finset (Fin r),
      (K2 (∑ i ∈ S, rankOne (a i) (b i) (c i)) P).rank ≤ 6*S.card by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have hz : K2 0 P = 0 := by ext; simp [K2,wedge]
    simp [hz]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.mul_succ,add_comm (6*S.card)]
    exact (K2_subadd ..).trans (Nat.add_le_add (rank_K2_rank1_le_6 ..) ih)

def flat30 (i : Block) : Fin 30 := ⟨3*i.1.val+i.2.val,by omega⟩
def inverse30 : Matrix Block Block ℤ :=
  (!![-1,2,-1,-1,2,-1,-1,1,0,0,1,-1,0,1,-1,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0;
    0,-1,1,-2,3,-1,-1,0,1,-1,1,0,-1,1,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0;
    -1,1,0,-3,3,0,-2,1,1,-1,2,-1,-1,2,-1,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0;
    -1,-1,2,-1,1,0,0,-1,1,-1,0,1,-1,0,1,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0;
    1,0,-1,-1,0,1,1,-1,0,0,1,-1,0,-1,1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0;
    0,-1,1,0,-1,1,1,-2,1,-1,-1,2,-1,-1,2,-1,2,-1,0,0,0,0,0,0,0,0,0,0,0,0;
    0,0,0,-2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
    0,0,0,-2,2,0,0,0,0,-2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
    0,0,0,-2,2,0,0,0,0,0,0,0,0,0,0,-2,2,0,0,0,0,0,0,0,0,0,0,0,0,0;
    0,1,-1,2,-1,-1,-1,2,-1,1,-1,0,1,-1,0,1,-2,1,0,0,0,0,0,0,0,0,0,0,0,0;
    -1,1,0,1,1,-2,-2,3,-1,1,0,-1,-1,2,-1,2,-3,1,0,0,0,0,0,0,0,0,0,0,0,0;
    -1,2,-1,-1,4,-3,-3,5,-2,0,1,-1,0,1,-1,3,-3,0,0,0,0,0,0,0,0,0,0,0,0,0;
    3,2,1,1,0,1,1,1,0,-2,-1,-3,2,1,1,1,1,2,-4,-2,-4,2,2,2,2,2,2,0,0,0;
    -2,-1,-1,0,-1,-1,-1,0,-1,1,-1,2,-1,-1,-2,-1,0,-1,2,0,2,-2,-2,-2,-2,0,-2,0,0,0;
    1,1,0,1,-1,0,0,1,-1,1,0,-1,1,0,-1,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0;
    0,0,0,2,-2,0,0,0,0,0,-2,0,0,0,0,0,0,0,0,-2,0,0,0,0,0,0,0,0,0,0;
    0,0,0,2,-2,0,0,0,0,2,0,0,0,0,0,0,-2,0,0,2,0,0,0,0,0,-2,0,0,0,0;
    0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,2,-2,0,0,0,0,0,0,0,0,0,0,0,0,0;
    -1,-1,0,-1,1,0,0,-1,1,1,2,1,-1,0,-1,0,-1,-1,2,2,2,0,-2,0,0,-2,0,0,0,0;
    1,0,1,-1,2,1,1,-1,2,-2,1,-1,0,1,1,1,1,0,-2,0,-2,0,2,0,2,0,2,0,0,0;
    0,-1,1,-2,1,1,1,-2,3,-1,1,0,-1,1,0,-1,2,-1,0,0,0,0,0,0,0,0,0,0,0,0;
    0,0,0,0,0,0,0,0,0,2,2,0,0,0,0,0,-2,0,2,2,0,0,0,0,0,-2,0,0,0,0;
    0,0,0,0,2,0,0,0,0,-2,0,0,0,0,0,2,0,0,-2,0,0,0,0,0,2,0,0,0,-2,0;
    0,0,0,-2,2,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,0,0,0,0,0,0;
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,2,0,0,0,0,0,2;
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
    0,0,0,0,2,0,0,0,0,0,2,0,0,0,0,2,-2,0,0,2,0,0,0,0,2,-2,0,0,0,0;
    0,0,0,-2,4,0,0,0,0,-2,2,0,0,0,0,2,0,0,-2,0,0,0,0,0,2,0,0,2,-2,0;
    0,0,0,-4,4,0,0,0,0,-2,2,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0] : Mat 30 ℤ).submatrix flat30 flat30

theorem core_inverse : core30 ℤ * inverse30 = (2:ℤ) • (1 : Matrix Block Block ℤ) := by
  ext i j
  revert j i
  decide +kernel

theorem core_nonzero : (core30 ℚ).det ≠ 0 := by
  have h := congrArg Matrix.det core_inverse
  rw [det_mul,det_smul,det_one,mul_one] at h
  have hz : (core30 ℤ).det ≠ 0 := left_ne_zero_of_mul
    (h.trans_ne (pow_ne_zero _ (by decide)))
  have he : core30 ℚ = (Int.castRingHom ℚ).mapMatrix (core30 ℤ) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    have castP (t : Five) (a : Nine) : (P5 ℤ t a : ℚ) = P5 ℚ t a := by
      obtain ⟨a,b⟩ := a
      fin_cases t <;> fin_cases a <;> fin_cases b <;> norm_num [P5]
    simp only [core30,wedge,of_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
    split_ifs <;> simp [castP]
  rw [he,← RingHom.map_det]
  simpa using hz

lemma K2_mm3_nonzero : (K2 (mm3 ℚ) (P5 ℚ)).det ≠ 0 := by
  rw [mm3_decompose,det_kronecker,det_one,one_pow,mul_one]
  exact pow_ne_zero _ core_nonzero

lemma K2_eval (T : Tensor Nine ℚ) (P : Five → Nine → ℚ) :
    eval T (K2 X (fun i j => C (P i j))).det = (K2 T P).det := by
  rw [RingHom.map_det]
  congr 1
  ext
  simp only [K2,wedge,of_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
  split_ifs <;> simp

theorem koszul_K2_mm3_rank_90_lb_15 :
    (K2 (mm3 ℚ) (P5 ℚ)).rank = 90 ∧ 15 ≤ borderTensorRank (mm3 ℚ) := by
  have card : Fintype.card Full = 90 := by simp [Full,Block,TenIdx,Three]
  refine ⟨(rank_of_det_ne_zero K2_mm3_nonzero).trans card,
    le_iInf fun r => le_iInf fun hr => ?_⟩
  suffices 15 ≤ r by exact_mod_cast this
  by_contra! hh
  have hv := hr (K2 X (fun i j => C (P5 ℚ i j))).det (by
    intro U hu
    rw [K2_eval]
    by_contra hdet
    have hb := K2_bound hu (P5 ℚ)
    rw [rank_of_det_ne_zero hdet,card] at hb
    omega)
  rw [K2_eval] at hv
  exact K2_mm3_nonzero hv

end Koszul

abbrev M := Mat 3 ℚ
def det3 (A B C : M) := trace (adj3 A B * C)
lemma polar_det (A B C : M) :
    det3 A B C = (A+B+C).det - (A+B).det - (B+C).det - (A+C).det +
      A.det + B.det + C.det := by
  simp [det3,adj3,trace,Fin.sum_univ_three,det_fin_three,Matrix.mul_apply,Matrix.one_apply]
  ring

abbrev Idx := Three × Nine
abbrev Frame := (Nine → ℚ) ≃ₗ[ℚ] M

def unitFrame : Frame where
  toFun v := of fun i j => v (i,j)
  invFun m i := m i.1 i.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def crossMat (u : Three → R) : Mat 3 R :=
  !![0,u 2,-u 1; -u 2,0,u 0; u 1,-u 0,0]

def makeK (H : Three → Nine → Nine → R) : Matrix Idx Idx R :=
  of fun i j => crossMat (fun t => H t i.2 j.2) i.1 j.1

lemma makeK_skew (H : Three → Nine → Nine → R) (h : ∀ t i j, H t i j = H t j i) :
    (makeK H)ᵀ = -makeK H := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> simp [makeK,crossMat,h _ b a]

def unitVec (i : Nine) : Nine → ℚ := Pi.single i 1

def detH (V : Three → M) (E : Frame) (t : Three) (i j : Nine) :=
  det3 (V t) (E (unitVec i)) (E (unitVec j))

lemma det_swap (A B C : M) : det3 A B C = det3 A C B := by
  simp only [polar_det,add_comm B C,add_right_comm A B C]
  ring

lemma det_scale (S A B C : M) : det3 (S*A) (S*B) (S*C) = S.det * det3 A B C := by
  simp only [polar_det,← mul_add,det_mul]
  ring

lemma det_sum (A B : M) (E : Frame) (x : Nine → ℚ) :
    ∑ j, det3 A B (E (unitVec j)) * x j = det3 A B (E x) := by
  have he : ∑ j, x j • E (unitVec j) = E x := by
    rw [← show E (∑ j, x j • unitVec j) = ∑ j, x j • E (unitVec j) by simp]
    congr 1
    ext i
    simp [unitVec,Pi.single_apply]
  unfold det3
  rw [← he,Finset.mul_sum,trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm,trace_smul,smul_eq_mul,mul_comm]

def pack (E : Frame) (U : Three → M) (i : Idx) := E.symm (U i.1) i.2

lemma det_kernel (E : Frame) (V U : Three → M)
    (h : ∀ i j Y, det3 (V i) (U j) Y = det3 (V j) (U i) Y) :
    makeK (detH V E) *ᵥ pack E U = 0 := by
  have he (i j : Three) (a : Nine) :
      ∑ b, detH V E i a b * E.symm (U j) b = det3 (V i) (U j) (E (unitVec a)) := by
    unfold detH
    rw [det_sum,LinearEquiv.apply_symm_apply,det_swap]
  ext ⟨i,a⟩
  rw [mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three]
  fin_cases i <;> simp [makeK,crossMat,pack,he,Finset.sum_neg_distrib] <;> grind

lemma two_kernel {I : Type} [Fintype I] (K : Matrix I I ℚ) (x y : I → ℚ)
    (hx : K *ᵥ x = 0) (hy : K *ᵥ y = 0)
    (h : ∀ a b : ℚ, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    K.rank + 2 ≤ Fintype.card I := by
  let L : Matrix I (Fin 2) ℚ := of fun i j => ![x i,y i] j
  have e (a : Fin 2 → ℚ) : L *ᵥ a = a 0 • x + a 1 • y := by
    ext i; simp [L,mulVec,dotProduct,Fin.sum_univ_two,mul_comm]
  have inj : Function.Injective L.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    rw [mulVecLin_apply,e] at ha
    ext i; fin_cases i
    · exact (h _ _ ha).1
    · exact (h _ _ ha).2
  have hz : K*L = 0 := by
    ext i j
    fin_cases j
    · exact congrFun hx i
    · exact congrFun hy i
  have := rank_add_rank_le_card_of_mul_eq_zero hz
  have r : L.rank = 2 := by
    rw [Matrix.rank,LinearMap.finrank_range_of_inj inj,finrank_fintype_fun_eq_card,Fintype.card_fin]
  rwa [r] at this

def kernelPartner (A B : M) : Three → M :=
  ![comm A B,partner A (comm A B),partner B (comm A B)]

lemma kernelPartner_eq (A B : M) (i j : Three) :
    adj3 (![1,A,B] i) (kernelPartner A B j) =
      adj3 (![1,A,B] j) (kernelPartner A B i) := by
  have h := adj3_commutator_kernel_universal (by decide) A B
  simp only [show 3-2 = (1:ℕ) by decide,one_smul] at h
  fin_cases i <;> fin_cases j <;> simp [kernelPartner] <;> grind

lemma det_generic (E : Frame) (S A B : M) (hs : S.det ≠ 0) (hc : comm A B ≠ 0) :
    (makeK (detH (fun i => S * ![1,A,B] i) E)).rank ≤ 24 := by
  let V := fun i => S * ![1,A,B] i
  let U := fun i => S * kernelPartner A B i
  have h0 (i j : Three) (Y : M) : det3 (V i) (V j) Y = det3 (V j) (V i) Y := by
    have he (X Z : M) : adj3 X Z = adj3 Z X := by
      unfold adj3
      rw [trace_mul_comm X Z,mul_comm (trace X)]; abel
    rw [det3,he]; rfl
  have h1 (i j : Three) (Y : M) : det3 (V i) (U j) Y = det3 (V j) (U i) Y := by
    obtain ⟨Z,rfl⟩ : ∃ Z, Y = S*Z := ⟨S⁻¹ * Y,by rw [← mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs),one_mul]⟩
    unfold V U
    rw [det_scale,det_scale,det3,kernelPartner_eq]; rfl
  have hind (a b : ℚ) (h : a • pack E V + b • pack E U = 0) : a = 0 ∧ b = 0 := by
    have he : a • E.symm S + b • E.symm (S * comm A B) = 0 := by
      ext i
      simpa [pack,V,U,kernelPartner] using congrFun h (0,i)
    rw [← map_smul,← map_smul,← map_add,map_eq_zero_iff _ E.symm.injective] at he
    have he' := congrArg (S⁻¹ * ·) he
    simp only [mul_add,mul_smul_comm,← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs),one_mul,mul_zero] at he'
    have ht := congrArg Matrix.trace he'
    simp [trace_comm,trace_one] at ht
    have ha : a = 0 := by linarith
    rw [ha,zero_smul,zero_add] at he'
    exact ⟨ha,(smul_eq_zero.mp he').resolve_right hc⟩
  have hle := two_kernel _ _ _ (det_kernel E V V h0) (det_kernel E V U h1) hind
  have hev := skewSymm_rank_even _ (makeK_skew (detH V E) (fun _ _ _ => det_swap ..))
  rw [show Fintype.card Idx = 27 by simp [Idx,Nine,Three]] at hle
  change (makeK (detH V E)).rank ≤ 24
  obtain ⟨_,h⟩ := hev
  omega


section Density
open MvPolynomial
variable {σ : Type}

lemma makeK_eval (A : Three → Nine → Nine → MvPolynomial σ ℚ) (x : σ → ℚ) :
    (eval x).mapMatrix (makeK A) = makeK (fun t i j => eval x (A t i j)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> simp [makeK,crossMat]

lemma rank_transport (P : Matrix Idx Idx (MvPolynomial σ ℚ))
    (x : σ → ℚ) (S : (σ → ℚ) → Prop)
    (hx : ∀ p : MvPolynomial σ ℚ, (∀ y, S y → eval y p = 0) → eval x p = 0)
    (hs : ∀ y, S y → ((eval y).mapMatrix P).rank ≤ 24)
    (ht : ((eval x).mapMatrix P)ᵀ = -(eval x).mapMatrix P) :
    ((eval x).mapMatrix P).rank ≤ 24 := by
  let N := (eval x).mapMatrix P
  by_contra! hn
  obtain ⟨D,L,hD⟩ := rank_factor N
  let B := Dᵀ * N * D
  have e : Lᵀ * B * L = N := by
    have g := congrArg Matrix.transpose hD
    change Nᵀ = -N at ht
    simp only [transpose_mul,ht,Matrix.mul_neg,neg_inj] at g
    unfold B
    rw [← Matrix.mul_assoc,g,hD]
  have r : B.rank = Fintype.card (Fin N.rank) := by
    refine le_antisymm B.rank_le_card_width ?_
    rw [Fintype.card_fin]
    exact (congrArg Matrix.rank e).ge.trans
      ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  have nz : B.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det B).mp
    (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr r)))
  let Q : Matrix Idx (Fin N.rank) (MvPolynomial σ ℚ) := D.map C
  have ev (y : σ → ℚ) : eval y (Qᵀ * P * Q).det = (Dᵀ * (eval y).mapMatrix P * D).det := by
    have ha : Q.map (eval y) = D := by ext; simp [Q]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,Matrix.map_mul,
      Matrix.transpose_map,ha,RingHom.mapMatrix_apply]
  apply nz
  change (Dᵀ * (eval x).mapMatrix P * D).det = 0
  rw [← ev]
  apply hx
  intro y hy
  rw [ev]
  by_contra hz
  have h := (rank_mul_le_left (Dᵀ * (eval y).mapMatrix P) D).trans
    ((rank_mul_le_right _ _).trans (hs y hy))
  rw [rank_of_det_ne_zero hz,Fintype.card_fin] at h
  exact hn.not_ge h

def triple (x : Idx → R) (i : Three) := of fun a b => x (i,a,b)

def denseTest (V : Three → Mat 3 R) :=
  (V 0).det * comm ((V 0).adjugate * V 1) ((V 0).adjugate * V 2) 0 0

lemma denseTest_open (p : MvPolynomial Idx ℚ)
    (hp : ∀ y, denseTest (triple y) ≠ 0 → eval y p = 0) : p = 0 := by
  let q := denseTest (triple (X : Idx → MvPolynomial Idx ℚ))
  have ev (y : Idx → ℚ) : eval y q = denseTest (triple y) := by
    have he (i) : (eval y).mapMatrix (triple X i) = triple y i := by ext; simp [triple]
    unfold q denseTest comm
    rw [map_mul,RingHom.map_det,he]
    simp only [← Matrix.map_apply (f := eval y),← RingHom.mapMatrix_apply,map_sub,map_mul,
      RingHom.map_adjugate,he]
  have hq : q ≠ 0 := by
    let W : Three → M := ![1,!![0,1,0;0,0,0;0,0,0],!![0,0,0;1,0,0;0,0,0]]
    let x : Idx → ℚ := fun i => W i.1 i.2.1 i.2.2
    intro he
    have h := ev x
    rw [he,map_zero,show triple x = W from rfl] at h
    norm_num [denseTest,W,comm,Matrix.mul_apply,Fin.sum_univ_three] at h
  apply (mul_eq_zero.mp (show q*p = 0 from ?_)).resolve_left hq
  apply MvPolynomial.funext
  intro y
  rw [map_mul,ev,map_zero]
  by_cases hy : denseTest (triple y) = 0
  · rw [hy,zero_mul]
  · rw [hp y hy,mul_zero]

lemma det_open_bound (E : Frame) (V : Three → M) (h : denseTest V ≠ 0) :
    (makeK (detH V E)).rank ≤ 24 := by
  let S := V 0
  have hs : S.det ≠ 0 := left_ne_zero_of_mul h
  let A := S⁻¹ * V 1
  let B := S⁻¹ * V 2
  have he : (fun i => S * ![1,A,B] i) = V := by
    funext i
    fin_cases i <;> simp [A,B,← Matrix.mul_assoc,mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hs)]
    rfl
  have hc : comm A B ≠ 0 := by
    have hh : S.adjugate = S.det • S⁻¹ := by
      calc
        S.adjugate = S⁻¹ * (S * S.adjugate) := by
          rw [← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs),one_mul]
        _ = _ := by rw [mul_adjugate,mul_smul_comm,mul_one]
    intro hz
    have hz' : comm (S.adjugate * V 1) (S.adjugate * V 2) = 0 := by
      rw [hh,smul_mul_assoc,smul_mul_assoc]
      change comm (S.det • A) (S.det • B) = 0
      simp only [comm,smul_mul_assoc,mul_smul_comm,← smul_sub,show A*B-B*A = 0 from hz,smul_zero]
    exact h (by unfold denseTest; rw [hz']; simp)
  simpa only [he] using det_generic E S A B hs hc

lemma det_rotate (A B C : M) : det3 A B C = det3 B C A := by
  rw [polar_det,polar_det,show A+B+C = B+C+A by abel,add_comm C A,add_comm B A]
  ring

theorem symK1_det3_rank_le_24 (V : Three → M) (E : Frame) :
    (makeK (detH V E)).rank ≤ 24 := by
  let H (t : Three) (i j : Nine) : MvPolynomial Idx ℚ :=
    ∑ a, C (det3 (E (unitVec i)) (E (unitVec j)) (unitFrame (unitVec a))) * X (t,a)
  have he (x : Idx → ℚ) : (eval x).mapMatrix (makeK H) = makeK (detH (triple x) E) := by
    rw [makeK_eval]
    congr 1
    funext t i j
    simp only [H,map_sum,map_mul,eval_C,eval_X,detH]
    rw [det_rotate (triple x t),det_sum _ _ _ (fun a => x (t,a))]
    rfl
  let x : Idx → ℚ := fun i => V i.1 i.2.1 i.2.2
  change (makeK (detH (triple x) E)).rank ≤ 24
  rw [← he]
  apply rank_transport _ _ (fun y => denseTest (triple y) ≠ 0)
  · intro p hp; rw [denseTest_open p hp,map_zero]
  · intro y hy; rw [he]; exact det_open_bound E _ hy
  · rw [he]; exact makeK_skew _ (fun _ _ _ => det_swap ..)
end Density


section Separation
open MvPolynomial

def P_wit (R : Type) [CommRing R] : Three → Mat 3 R := ![
  !![1,0,0; -1,0,1; 1,0,1], !![0,1,1; 1,0,0; 1,0,0], !![0,0,1; 0,0,0; 0,1,0]]

def remaining (a b : Three) : Three := ⟨(3-a.val-b.val)%3,by omega⟩

/-- Polarized cubic in Hessian coordinates. -/
abbrev HCubic := M × Nine × Nine → ℚ

def permH (U : Mat 3 R) (i j : Nine) : R :=
  if i.1 = j.1 ∨ i.2 = j.2 then 0 else U (remaining i.1 j.1) (remaining i.2 j.2)

def perm3 : HCubic := fun z => permH z.1 z.2.1 z.2.2
def permK (R : Type) [CommRing R] := makeK (fun t => permH (P_wit R t))

def sel : Fin 26 → Idx :=
  ![(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,2,2),(1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,2,2),(2,0,0),(2,0,1),(2,0,2),(2,1,0),(2,1,1),(2,1,2),(2,2,0),(2,2,1),(2,2,2)]
def inverse26 : Mat 26 ℤ :=
  !![0,4,-2,-1,0,2,-5,4,4,-1,2,0,-3,0,4,3,0,-1,-1,-1,1,-1,-2,5,1,4;
    -4,0,4,2,0,4,2,0,4,2,0,-2,2,0,2,-2,0,4,2,0,-2,2,0,2,-2,0;
    2,-4,0,0,0,-4,4,-4,-4,0,-2,0,2,-2,-4,-2,-2,-2,0,0,0,0,2,-4,0,-2;
    1,-2,0,0,0,-2,2,-2,-2,0,0,0,1,0,-4,-1,-2,-1,0,0,0,0,1,-2,0,-1;
    0,0,0,0,0,0,0,0,-2,0,0,0,0,2,0,0,2,0,0,0,0,0,0,0,0,0;
    -2,-4,4,2,0,0,6,-4,-4,2,-2,0,4,2,-4,-4,2,2,2,2,-2,2,4,-6,-2,-4;
    5,-2,-4,-2,0,-6,0,-2,-6,-2,0,0,-1,0,-4,1,-2,-5,-2,0,2,-2,1,-4,2,-1;
    -4,0,4,2,0,4,2,0,2,2,0,0,2,2,0,-2,2,4,2,0,0,2,0,0,-2,0;
    -4,-4,4,2,2,4,6,-2,0,4,0,0,4,0,0,-4,0,4,2,2,-2,2,2,-2,-2,-2;
    1,-2,0,0,0,-2,2,-2,-4,0,0,0,1,2,-4,-1,0,-1,0,0,0,0,1,-4,0,-1;
    -2,0,2,0,0,2,0,0,0,0,0,0,0,2,0,0,2,2,0,0,0,0,0,0,0,0;
    0,2,0,0,0,0,0,0,0,0,0,0,0,2,0,0,2,0,0,0,0,0,0,0,0,0;
    3,-2,-2,-1,0,-4,1,-2,-4,-1,0,0,0,0,-4,0,-2,-4,-1,-1,1,-1,1,-3,1,-1;
    0,0,2,0,-2,-2,0,-2,0,-2,-2,-2,0,0,-2,0,0,0,0,-2,0,0,0,0,-2,0;
    -4,-2,4,4,0,4,4,0,0,4,0,0,4,2,0,-4,2,4,2,2,-2,2,2,-2,-2,-2;
    -3,2,2,1,0,4,-1,2,4,1,0,0,0,0,4,0,2,2,1,1,-1,1,-1,3,-1,1;
    0,0,2,2,-2,-2,2,-2,0,0,-2,-2,2,0,-2,-2,0,0,2,0,-2,0,2,-2,-2,-2;
    1,-4,2,1,0,-2,5,-4,-4,1,-2,0,4,0,-4,-2,0,0,1,1,-1,1,3,-5,-1,-3;
    1,-2,0,0,0,-2,2,-2,-2,0,0,0,1,0,-2,-1,-2,-1,0,0,0,0,1,-2,0,-1;
    1,0,0,0,0,-2,0,0,-2,0,0,0,1,2,-2,-1,0,-1,0,0,0,0,1,-2,0,-1;
    -1,2,0,0,0,2,-2,0,2,0,0,0,-1,0,2,1,2,1,0,0,0,0,-1,2,0,1;
    1,-2,0,0,0,-2,2,-2,-2,0,0,0,1,0,-2,-1,0,-1,0,0,0,0,1,-2,0,-1;
    2,0,-2,-1,0,-4,-1,0,-2,-1,0,0,-1,0,-2,1,-2,-3,-1,-1,1,-1,0,-1,1,0;
    -5,-2,4,2,0,6,4,0,2,4,0,0,3,0,2,-3,2,5,2,2,-2,2,1,0,-2,-1;
    -1,2,0,0,0,2,-2,2,2,0,0,0,-1,2,2,1,2,1,0,0,0,0,-1,2,0,1;
    -4,0,2,1,0,4,1,0,2,1,0,0,1,0,2,-1,2,3,1,1,-1,1,0,1,-1,0]
theorem perm_inverse : (permK ℤ).submatrix sel sel * inverse26 = (2:ℤ) • (1 : Mat 26 ℤ) := by
  ext i j; revert j i; decide +kernel

lemma perm_minor : ((permK ℚ).submatrix sel sel).det ≠ 0 := by
  have h := congrArg Matrix.det perm_inverse
  rw [det_mul,det_smul,det_one,mul_one] at h
  have hz : ((permK ℤ).submatrix sel sel).det ≠ 0 := left_ne_zero_of_mul
    (h.trans_ne (pow_ne_zero _ (by decide)))
  have he : (permK ℚ).submatrix sel sel =
      (Int.castRingHom ℚ).mapMatrix ((permK ℤ).submatrix sel sel) := by
    have he' : (Int.castRingHom ℚ).mapMatrix (permK ℤ) = permK ℚ := by
      have castP (t a b : Three) : (P_wit ℤ t a b : ℚ) = P_wit ℚ t a b := by
        fin_cases t <;> fin_cases a <;> fin_cases b <;> norm_num [P_wit]
      have castH (t : Three) (i j : Nine) : ((permH (P_wit ℤ t) i j : ℤ) : ℚ) =
          permH (P_wit ℚ t) i j := by unfold permH; split <;> simp [castP]
      ext ⟨i,a⟩ ⟨j,b⟩
      fin_cases i <;> fin_cases j <;> simp [permK,makeK,crossMat,castH]
    rw [← he']; rfl
  rw [he,← RingHom.map_det]; simpa using hz

def symK1 (f : HCubic) (V : Three → M) := makeK (fun t i j => f (V t,i,j))

lemma perm_symmetric (V : M) (i j : Nine) : perm3 (V,i,j) = perm3 (V,j,i) := by
  have e (a b : Three) : remaining a b = remaining b a := by
    unfold remaining; congr 1; omega
  simp only [perm3,permH,e i.1 j.1,e i.2 j.2,eq_comm (a := i.1),eq_comm (a := i.2)]

theorem symK1_perm3_witness_rank_26 : (symK1 perm3 (P_wit ℚ)).rank = 26 := by
  have h := (rank_of_det_ne_zero perm_minor).ge.trans (rank_submatrix_le (permK ℚ) sel sel)
  have ht := skewSymm_rank_even (permK ℚ) (makeK_skew _ (fun _ _ _ => perm_symmetric ..))
  have hw := (permK ℚ).rank_le_card_width
  rw [show Fintype.card Idx = 27 by simp [Idx,Nine,Three]] at hw
  rw [Fintype.card_fin] at h
  change (permK ℚ).rank = 26
  obtain ⟨_,he⟩ := ht
  omega

def detOrbit (f : HCubic) := ∃ A : M ≃ₗ[ℚ] M,
  ∀ V i j, f (V,i,j) = det3 (A V) (A (unitFrame (unitVec i))) (A (unitFrame (unitVec j)))

def orbitClosureDet3 (f : HCubic) :=
  ∀ p : MvPolynomial (M × Nine × Nine) ℚ,
    (∀ g, detOrbit g → eval g p = 0) → eval f p = 0

theorem orbitClosure_rank (f : HCubic) (hf : orbitClosureDet3 f) (V : Three → M) :
    (symK1 f V).rank ≤ 24 := by
  let H (t : Three) (i j : Nine) : MvPolynomial (M × Nine × Nine) ℚ := X (V t,i,j)
  have ev (g : HCubic) : (eval g).mapMatrix (makeK H) = symK1 g V := by
    rw [makeK_eval]; simp [H,symK1]
  rw [← ev]
  apply rank_transport _ _ detOrbit hf
  · rintro g ⟨A,hA⟩
    rw [ev,symK1]
    simp_rw [hA]
    exact symK1_det3_rank_le_24 (fun i => A (V i)) (unitFrame.trans A)
  · rw [ev]
    apply makeK_skew
    intro t i j
    have h := hf (X (V t,i,j) - X (V t,j,i)) (by
      rintro g ⟨A,hA⟩
      simp only [map_sub,eval_X,hA,sub_eq_zero]
      exact det_swap ..)
    simpa [sub_eq_zero] using h

theorem perm3_notin_orbitClosure_det3 : ¬ orbitClosureDet3 perm3 := by
  intro h
  have := orbitClosure_rank perm3 h (P_wit ℚ)
  rw [symK1_perm3_witness_rank_26] at this
  omega
end Separation


section Absorption
open scoped Classical
variable {X : Type} {W : Submodule F (X → F)} {f w : X → F}
def WW (W : Submodule F (X → F)) :=
  Submodule.span F {p | ∃ u ∈ W, ∃ v ∈ W, p = u*v}

lemma prod_mem {u v : X → F} (hu : u ∈ W) (hv : v ∈ W) : u*v ∈ WW W :=
  Submodule.subset_span ⟨u,hu,v,hv,rfl⟩

abbrev absorbed (W : Submodule F (X → F)) (f w : X → F) :=
  {a : X → F // a ∈ W ∧ (f+w)*a ∈ extend W f}

def absF [Fintype X] (W : Submodule F (X → F)) (f : X → F) : ℕ :=
  Finset.univ.sup (fun w : W => Nat.log 2 (Nat.card (absorbed W f w)) - 1)

lemma sub_log {r t : ℕ} (h : r+1 ≤ Nat.log 2 t) : r ≤ Nat.log 2 t - 1 := by omega

lemma sup_point {Y : Type} [Fintype Y] (g : Y → ℕ) (y : Y) {r} (hr : r ≤ g y) :
    r ≤ Finset.univ.sup g := hr.trans (Finset.le_sup (f := g) (Finset.mem_univ y))

lemma absorb_lower [Fintype X] (hw : w ∈ W) {r : ℕ} (g : V (r+1) → absorbed W f w)
    (hg : Function.Injective g) : r ≤ absF W f := by
  unfold absF
  refine sup_point _ (⟨w,hw⟩ : W) ?_
  have h := Nat.card_le_card_of_injective g hg
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin] at h
  have he := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  exact sub_log he

lemma boolean_sq (u : X → F) : u*u = u := by
  funext x; rw [Pi.mul_apply]; rcases bit (u x) with h|h <;> simp [h]

lemma last_gate [Fintype X] {u v : X → F} (ho : (1 : X → F) ∈ W)
    (hu : u ∈ W) (hv : v ∈ W) (hout : f ∈ extend W (u*v)) (hn : f ∉ W) :
    f ∈ WW W ∧ 2 ≤ absF W f := by
  let z := f + u*v
  have hz : z ∈ W := (show f ∈ W ∨ z ∈ W from hout).resolve_left hn
  have he : f+z = u*v := by unfold z; rw [← add_assoc,cancel_bit,zero_add]
  have hne : u*v ∉ W := by
    intro h
    apply hn
    simpa [z,add_assoc,cancel_bit] using W.add_mem hz h
  constructor
  · simpa [z,add_assoc,cancel_bit] using
      (WW W).add_mem (prod_mem hz ho) (prod_mem hu hv)
  have hp : u*v ∈ extend W f := Or.inr (by rw [add_comm]; exact hz)
  let p (c : V 3) := c 0 • (1 : X → F) + c 1 • u + c 2 • v
  have hm (c : V 3) : p c ∈ W :=
    W.add_mem (W.add_mem (W.smul_mem _ ho) (W.smul_mem _ hu)) (W.smul_mem _ hv)
  have e1 : u*v*u = u*v := by rw [mul_right_comm,boolean_sq]
  have e2 : u*v*v = u*v := by rw [mul_assoc,boolean_sq]
  have hs (c : V 3) : (f+z)*p c ∈ extend W f := by
    rw [he]
    simp only [p,mul_add,mul_smul_comm,mul_one,e1,e2]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hp)
      (Submodule.smul_mem _ _ hp)) (Submodule.smul_mem _ _ hp)
  refine absorb_lower hz (fun c => ⟨p c,hm c,hs c⟩) ?_
  intro a b hab
  have heq : p a = p b := congrArg Subtype.val hab
  have hc : p (a+b) = 0 := by
    have h : p (a+b) = p a+p b := by simp only [p,Pi.add_apply,add_smul]; abel
    rw [h,heq,cancel_bit]
  let c := a+b
  have aux (t : F) (y : X → F) (hy : y ∈ W) (h : y + t • (u*v) = 0) : t = 0 := by
    rcases bit t with h'|h'
    · exact h'
    rw [h',one_smul] at h
    exact (hne (by simpa [eq_neg_of_add_eq_zero_left h] using W.neg_mem hy)).elim
  have h2 : c 2 = 0 := by
    apply aux _ _ (W.add_mem (W.smul_mem (c 0) hu) (W.smul_mem (c 1) hu))
    simpa only [p,mul_add,mul_smul_comm,mul_one,boolean_sq,mul_zero] using congrArg (u * ·) hc
  have h1 : c 1 = 0 := by
    change p c = 0 at hc
    apply aux _ _ (W.smul_mem (c 0) hv)
    simpa only [p,h2,zero_smul,add_zero,mul_add,mul_smul_comm,mul_one,mul_comm v u,mul_zero]
      using congrArg (v * ·) hc
  have h0 : c 0 = 0 := by
    change p c = 0 at hc
    simp only [p,h1,h2,zero_smul,add_zero] at hc
    have hone : (1 : X → F) ≠ 0 := fun h => hne (by
      rw [← mul_one (u*v),h,mul_zero]; exact W.zero_mem)
    exact (smul_eq_zero.mp hc).resolve_right hone
  have h : a+b = 0 := by
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  simpa [add_assoc,cancel_bit] using congrArg (· + b) h

theorem minimal_mcCircuit_absF_ge_two [Fintype X] [AddCommGroup X] {d m : ℕ}
    (h : Gates d m W) {u v : X → F} (hu : u ∈ W) (hv : v ∈ W)
    (hout : f ∈ extend W (u*v)) (hmin : ∀ U, Gates d m U → f ∉ U) :
    f ∈ WW W ∧ 2 ≤ absF W f := by
  apply last_gate _ hu hv hout (hmin W h)
  clear hmin hu hv hout
  induction h with
  | start => exact (deg_of_killed (killed (show Deg 0 (1 : X → F) from fun _ _ => rfl)
      (by decide : 0 < 1))).1
  | gate _ _ _ _ ih => exact Or.inl ih


abbrev SixBits := V 3 × V 3

/-- All Boolean functions of the first three bits, plus linear forms in the last three. -/
def inflated : Submodule F (SixBits → F) where
  carrier := {a | ∀ x y z, a (x,y+z) = a (x,y) + a (0,z) + a (0,0)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x y z
    simp only [Pi.add_apply,ha x y z,hb x y z]
    abel
  smul_mem' := by
    intro c a ha x y z
    simp [ha x y z,mul_add]

def killTarget (p : SixBits) : F := if p.1 ≠ 0 ∧ (p.2 = 0 ∨ p.2 = p.1) then 1 else 0

def faceSum (g : SixBits → F) (x y z : V 3) :=
  g (x,y+z) + g (x,y) + g (x,z) + g (x,0)

lemma mixed_constant {g : SixBits → F} (hg : g ∈ WW inflated) (x y z : V 3) :
    faceSum g x y z = faceSum g 0 y z := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hg
    have he (f : SixBits → F) (h : f ∈ inflated) (x y : V 3) :
        f (x,y) = f (x,0) + f (0,y) + f (0,0) := by simpa using h x 0 y
    simp only [faceSum,Pi.mul_apply,ha x y z,hb x y z,ha 0 y z,hb 0 y z]
    rw [he a ha x y,he a ha x z,he b hb x y,he b hb x z]
    grind
  | zero => simp [faceSum]
  | add a b _ _ ha hb =>
    simp only [faceSum,Pi.add_apply] at *
    grind
  | smul c a _ ha =>
    simp only [faceSum,Pi.smul_apply,smul_eq_mul,← mul_add] at *
    rw [ha]

lemma fibre_zero (a : SixBits → F) (h : killTarget*a ∈ WW inflated) (x : V 3)
    (hx : x ≠ 0) : a (x,0) = 0 ∧ a (x,x) = 0 := by
  obtain ⟨v,hv,hvx⟩ : ∃ v : V 3, v ≠ 0 ∧ v ≠ x := by
    by_cases he : x = 1
    · exact ⟨![0,1,0],by decide +kernel,by rw [he]; decide +kernel⟩
    · exact ⟨1,one_ne_zero,Ne.symm he⟩
  have hz : v+x ≠ 0 := fun hh => hvx (by
    simpa [add_assoc,cancel_bit] using congrArg (· + x) hh)
  have hz' : v+x ≠ x := fun hh => hv (add_right_cancel (hh.trans (zero_add x).symm))
  obtain ⟨b,c,hb,hc,hbc⟩ : ∃ b c : V 3, (b ≠ 0 ∧ b ≠ x) ∧ (c ≠ 0 ∧ c ≠ x) ∧
      (b+c ≠ 0 ∧ b+c ≠ x) := by
    have all : ∀ t : V 3, ∃ b c : V 3, (b ≠ 0 ∧ b ≠ t) ∧ (c ≠ 0 ∧ c ≠ t) ∧
        (b+c ≠ 0 ∧ b+c ≠ t) := by decide +kernel
    exact all x
  have hu := mixed_constant h x b c
  have ht := mixed_constant h x v x
  simp [faceSum,killTarget,hx,hv,hvx,hz,hz',hb.1,hb.2,hc.1,hc.2,hbc.1,hbc.2] at hu ht
  grind

lemma kill_not_WW : killTarget ∉ WW inflated := by
  intro h
  have := (fibre_zero 1 (by simpa using h) 1 one_ne_zero).1
  exact one_ne_zero this

lemma inflated_absorbed {z : SixBits → F} (hz : z ∈ inflated)
    (a : absorbed inflated killTarget z) :
    ∃ c : F, ∀ x y, a.val (x,y) = if x = 0 then a.val (0,0) else c := by
  have ho : (1 : SixBits → F) ∈ inflated := by
    intro x y z; simp
  have hp : ∃ c : F, (killTarget+z)*a.val + c • killTarget ∈ inflated := by
    rcases a.property.2 with h|h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩
  obtain ⟨c,hc⟩ := hp
  have hw : killTarget*(a.val+c • 1) ∈ WW inflated := by
    have e := (WW inflated).add_mem (prod_mem hc ho) (prod_mem hz a.property.1)
    rw [mul_one,add_mul,add_right_comm _ (c • killTarget),add_assoc (killTarget*a.val) (z*a.val) (z*a.val),cancel_bit,add_zero] at e
    simpa [mul_add,mul_smul_comm] using e
  have eq (x) (hx : x ≠ (0:V 3)) : a.val (x,0) = c ∧ a.val (x,x) = c := by
    have h := fibre_zero _ hw x hx
    simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at h
    grind
  have ha := a.property.1
  have hy (y : V 3) : a.val (0,y) = a.val (0,0) := by
    by_cases h : y = 0
    · rw [h]
    have h1 := ha y 0 y
    rw [zero_add,(eq y h).1,(eq y h).2] at h1
    grind
  refine ⟨c,fun x y => ?_⟩
  split_ifs with h
  · rw [h,hy]
  · simpa [hy,(eq x h).1,add_assoc] using ha x 0 y

theorem B3_inflation_kill : killTarget ∉ WW inflated ∧ absF inflated killTarget = 1 := by
  refine ⟨kill_not_WW,le_antisymm ?_ ?_⟩
  · apply Finset.sup_le
    intro z _
    let g (a : absorbed inflated killTarget z) := (a.val (0,0),a.val (1,0))
    have inj : Function.Injective g := by
      intro a b h
      obtain ⟨c,hc⟩ := inflated_absorbed z.property a
      obtain ⟨d,hd⟩ := inflated_absorbed z.property b
      have he := congrArg Prod.fst h
      have hg := congrArg Prod.snd h
      simp only [g,hc 1 0,hd 1 0,one_ne_zero,↓reduceIte] at he hg
      apply Subtype.ext
      funext ⟨x,y⟩
      rw [hc,hd,he,hg]
    have h := Nat.log_mono_right (b := 2) (Nat.card_le_card_of_injective _ inj)
    rw [Nat.card_eq_fintype_card (α := F × F),show Fintype.card (F × F) = 2^2 by simp [F,ZMod.card],Nat.log_pow (by decide)] at h
    omega
  · let p (c : V 2) (i : SixBits) := if i.1 = 0 then c 0 else c 1
    have hp (c) : p c ∈ inflated := by
      intro x y z
      simp [p,add_assoc]
    have hh (c) : (killTarget+0)*p c ∈ extend inflated killTarget := by
      have e : (killTarget+0)*p c = c 1 • killTarget := by
        ext ⟨x,y⟩
        by_cases hx : x = 0 <;> simp [killTarget,hx,p,mul_comm]
      rw [e]
      exact Submodule.smul_mem _ _ (show killTarget ∈ extend inflated killTarget from
        Or.inr (by rw [cancel_bit]; exact inflated.zero_mem))
    apply absorb_lower inflated.zero_mem (fun c => ⟨p c,hp c,hh c⟩)
    intro a b h
    have e : p a = p b := congrArg Subtype.val h
    ext i
    fin_cases i
    · simpa [p] using congrFun e (0,0)
    · simpa [p] using congrFun e (1,0)
end Absorption
end RhoFloor.Frontier.Track55
