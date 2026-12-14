module
public import RhoFloor.Frontier.Track65Diagonal

@[expose] public section
namespace RhoFloor.Track65
open AlmanSuperlogRigidityFloor Finset Matrix
noncomputable section

def validScaleWindow (N B l u : ℕ) (a : ℝ) (K : ℕ) :=
  0 < B ∧ 1 ≤ K ∧ 1 ≤ l ∧ l < u ∧ ∃ d : ℝ, 1 ≤ d ∧
    2 * (a*B) * N / u ≤ d ∧ d*2^K ≤ (a*B) * N / l

theorem singleBox_dyadic_twoSweepCnot_lb {N B r_min r_max K : ℕ} {c0 a0 : ℝ}
    (A : BinarySquare N) (P Q : Equiv.Perm (Fin N)) (L U : BinarySquare N)
    (hPLU : L * U = A.submatrix P Q)
    (ha0 : 0 < a0) (hsq : a0 ^ 2 ≤ c0)
    (hrig : ∀ r, r_min ≤ r → r ≤ r_max →
      c0 * (N : ℝ) ^ 2 * (B : ℝ) ^ 2 ≤ (r : ℝ) * (matrixRigidity A r : ℝ))
    (hK : validScaleWindow N B r_min r_max a0 K) :
    a0 * K * N * B < (matNnz L:ℝ) + matNnz U := by
  obtain ⟨hb,hk,hl,hu,d,hd,hd1,hd2⟩ := hK
  let C : Depth2LinearCircuit (Fin N) (Fin N) (ZMod 2) N := ⟨L,U,0⟩
  have hs : Real.sqrt ((a0*B)^2) = a0*B := Real.sqrt_sq (by positivity)
  have h := Track60.dyadic_rigidity_to_depth2_wire_lb (A := A.submatrix P Q)
    (C := (a0*B)^2) (d0 := d) (by positivity) hk hl hu hd
    (by rwa [hs,Fintype.card_fin]) (by rwa [hs,Fintype.card_fin]) (by
      intro r hr hr'
      have : 0 < r := by omega
      rw [Fintype.card_fin,matrixRigidity_submatrix_equiv,div_le_iff₀ (by positivity),mul_comm _ (r:ℝ)]
      apply le_trans _ (hrig r hr hr')
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ (N:ℝ)^2*B^2)])
    C (by simp [Depth2LinearCircuit.toMatrix,C,hPLU])
  have hz : matNnz (0 : BinarySquare N) = 0 := by simp [matNnz]
  simp only [C,hz,hs,Fintype.card_fin,Nat.add_zero,Nat.cast_add] at h
  linarith

def lowerScale (B : ℕ) := B/16
def upperScale (B : ℕ) := B/3-1
def testRank (B t : ℕ) := B * 2^(t-2)

lemma scale_spec {B : ℕ} (hb : 127 ≤ B) :
    2 ≤ lowerScale B ∧ lowerScale B + 2 ≤ upperScale B ∧
    B ≤ 2^lowerScale B ∧ 4*(upperScale B + 1) + (B - upperScale B - 1) ≤ 2*B := by
  unfold lowerScale upperScale
  refine ⟨by omega,by omega,?_,by omega⟩
  have h (t : ℕ) (ht : 7 ≤ t) : 16*(t+1) ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih => rw [pow_succ]; omega
  exact le_trans (by omega) (h (B/16) (by omega))

lemma rank_scale {B t : ℕ} (ht : 2 ≤ t) : 4 * testRank B t = B*2^t := by
  unfold testRank
  conv_rhs => rw [show t = (t-2)+2 by omega,pow_add]
  ring

lemma box_window {B N : ℕ} (hb : 127 ≤ B) (hn : 2^B ≤ N) :
    validScaleWindow N B (testRank B (lowerScale B)) (testRank B (upperScale B))
      (1/32) (upperScale B-lowerScale B-1) := by
  let l := lowerScale B
  let u := upperScale B
  obtain ⟨hl,hu,_,_⟩ := scale_spec hb
  have hb' : 0 < B := by omega
  have ht : 2 ≤ u := by unfold u; omega
  have he (t : ℕ) (h : 2 ≤ t) :
      (testRank B t:ℝ) = B*(2:ℝ)^t / 4 := by
    have he : (4:ℝ)*testRank B t = B*(2:ℝ)^t := by exact_mod_cast rank_scale h
    linarith
  have ha : 4 * 2^u ≤ N := by
    rw [show 4 * 2^u = 2^(u+2) by rw [pow_add]; ring]
    exact (Nat.pow_le_pow_right (by decide) (by unfold u upperScale; omega)).trans hn
  refine ⟨hb',by omega,by unfold testRank; exact Nat.one_le_iff_ne_zero.mpr (by positivity),?_,
    (N:ℝ)/(4*2^u),?_,?_,?_⟩
  · unfold testRank
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) (by omega)) hb'
  · rw [one_le_div (by positivity)]; exact_mod_cast ha
  · rw [he _ ht]
    unfold u
    field_simp
    linarith
  · rw [he _ hl]
    change N / (4*(2:ℝ)^u) * 2^(u-l-1) ≤ (1/32*B)*N/(B*(2:ℝ)^l/4)
    have hpow : (2:ℝ)^(u-l-1)*2^l*2 = 2^u := by
      rw [← pow_add,← pow_succ,show u-l-1+l+1 = u by unfold u l; omega]
    field_simp
    nlinarith [congrArg (fun z => z * (N:ℝ)) hpow]

theorem singleBox_plu_gt_150 {N B : ℕ} (hb : 128 ≤ B) (hn : 2^B ≤ N)
    (A : BinarySquare N) (P Q : Equiv.Perm (Fin N)) (L U : BinarySquare N)
    (hPLU : L * U = A.submatrix P Q)
    (hrig : ∀ r, testRank B (lowerScale B) ≤ r → r ≤ testRank B (upperScale B) →
      (1/32:ℝ)^2 * N^2 * B^2 ≤ (r : ℝ) * (matrixRigidity A r : ℝ)) :
    (N:ℝ)*B^2/150 < (matNnz L:ℝ) + matNnz U - 2*N := by
  have h := singleBox_dyadic_twoSweepCnot_lb A P Q L U hPLU (by norm_num)
    le_rfl hrig (box_window (by omega : 127 ≤ B) hn)
  have hv : (B:ℝ) ≤ 4*(upperScale B-lowerScale B-1 : ℕ)+10 := by
    exact_mod_cast (show B ≤ 4*(upperScale B-lowerScale B-1)+10 by
      unfold upperScale lowerScale; omega)
  have hc : (128:ℝ) ≤ B := by exact_mod_cast hb
  have hw : (B:ℝ)^2/150 + 2 ≤ 1/32 * (upperScale B-lowerScale B-1 : ℕ) * B := by
    nlinarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg B)]
  linarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg N)]

end
end RhoFloor.Track65
