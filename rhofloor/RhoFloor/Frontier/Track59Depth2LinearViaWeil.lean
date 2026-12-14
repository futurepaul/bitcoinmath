module

public import RhoFloor.Frontier.Track57PolyRankWeilAndKernelWalls
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic

@[expose] public section
namespace RhoFloor.Track59
open AlmanSuperlogRigidityFloor Track57 Finset Matrix
noncomputable section

section Paley
variable {p : ℕ} [Fact p.Prime]

def residueBit (x : ZMod p) : ZMod 2 := if quadraticChar (ZMod p) x = -1 then 1 else 0

private theorem twice_zero (x : ZMod 2) : x+x = 0 := by revert x; decide

private theorem row_weight (hp : p % 8 = 3) : ∑ u : ZMod p, residueBit u = 1 := by
  let c := quadraticChar (ZMod p)
  let w := fun x => if c x = -1 then (1:ℤ) else 0
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h (x : ZMod p) : 2 * w x + c x = 1 - (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0
    · simp [w,c,hx]
    have := quadraticChar_eq_neg_one_iff_not_one hx
    unfold w c; split_ifs <;> grind
  have t := Finset.sum_congr (s₁ := univ) rfl (fun i _ => h i)
  have e : ∑ x, c x = 0 := quadraticChar_sum_zero hc
  rw [Finset.sum_add_distrib,← Finset.mul_sum,e,Finset.sum_sub_distrib] at t
  simp [ZMod.card] at t
  have f : ∑ x, w x = 4 * (p / 8 : ℕ) + 1 := by omega
  have g := congrArg (fun x : ℤ => (x : ZMod 2)) f
  push_cast at g
  simpa [w,c,residueBit,show (4:ZMod 2) = 0 by decide] using g

private theorem paley_pair (hp : p % 8 = 3) (d : ZMod p) :
    (∑ u : ZMod p, residueBit u * residueBit (d-u)) = residueBit (-d) := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h₂ := Ring.two_ne_zero hc
  have h : quadraticChar (ZMod p) (-2) = 1 := by
    rw [show (-2:ZMod p) = -1*2 by ring,map_mul,quadraticChar_neg_one hc,quadraticChar_two hc,
      ZMod.card,ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  let t := d/2
  have ht : d-t = t := by dsimp [t]; field_simp; ring
  have off : ∑ u ∈ univ.erase t, residueBit u * residueBit (d-u) = 0 := by
    apply Finset.sum_involution (fun u _ => d-u)
    · intro u _; rw [sub_sub_cancel,mul_comm (residueBit (d-u)),twice_zero]
    · intro u hu _ he
      exact (mem_erase.mp hu).1 ((eq_div_iff h₂).mpr (by linear_combination -he))
    · intro u hu
      exact mem_erase.mpr ⟨fun he => (mem_erase.mp hu).1 (by rw [← ht] at he; exact sub_right_inj.mp he),
        mem_univ _⟩
    · intro u _; simp
  rw [← add_sum_erase _ _ (mem_univ t),off,add_zero,ht]
  have e : -d = -2*t := by dsimp [t]; field_simp
  simp only [residueBit,e,map_mul,h,one_mul]
  split <;> simp

theorem legendreHankelF2_sq_eq_one_of_mod_eight_eq_three (hp : p % 8 = 3) :
    legendreHankelF2 p * legendreHankelF2 p = 1 := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hm : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hc,ZMod.card,ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega
  have opposite (u : ZMod p) :
      residueBit u + residueBit (-u) = 1 - (if u = 0 then 1 else 0) := by
    by_cases h : u = 0
    · simp [residueBit,h]
    unfold residueBit
    rw [show -u = -1*u by ring,map_mul,hm]
    have := quadraticChar_eq_neg_one_iff_not_one h
    simp only [neg_one_mul,neg_inj,ite_eq_right h,sub_zero]
    split_ifs <;> grind
  have corr (d : ZMod p) : (∑ u : ZMod p, residueBit u * residueBit (u-d)) =
      if d = 0 then 1 else 0 := by
    have e (u : ZMod p) : residueBit (u-d) + residueBit (d-u) = 1 - (if u = d then 1 else 0) := by
      simpa [sub_eq_zero] using opposite (u-d)
    have t := Finset.sum_congr (s₁ := univ) rfl (fun u _ => congrArg (residueBit u * ·) (e u))
    simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,paley_pair hp,
      mul_one,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,↓reduceIte,row_weight hp] at t
    have r := opposite d
    linear_combination t - r
  ext x y
  rw [Matrix.mul_apply,Matrix.one_apply]
  refine Eq.trans ?_ (show _ = if x = y then (1:ZMod 2) else 0 by simpa only [sub_eq_zero] using corr (x-y))
  rw [
    ← Equiv.sum_comp (Equiv.addLeft x) (fun u => residueBit u * residueBit (u-(x-y)))]
  apply Finset.sum_congr rfl
  intro u _
  simp [legendreHankelF2,polyLegendreMatrix,residueBit,show x+u-(x-y) = u+y by ring]

theorem paley_determinants (hp : p % 8 = 3) :
    IsUnit (legendreHankelF2 p).det ∧ IsUnit (circulantLegendreToeplitzF2 p).det := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp
    (IsUnit.of_mul_eq_one _ (legendreHankelF2_sq_eq_one_of_mod_eight_eq_three hp))
  refine ⟨h,?_⟩
  have e : circulantLegendreToeplitzF2 p =
      (legendreHankelF2 p).submatrix id (Equiv.neg (ZMod p)) := by
    ext i j; simp [circulantLegendreToeplitzF2,legendreHankelF2,polyLegendreMatrix,sub_eq_add_neg]
  rw [e,det_permute']
  exact IsUnit.mul ((Equiv.Perm.sign (Equiv.neg (ZMod p))).isUnit.map (Int.castRingHom _)) h

end Paley
structure Depth2LinearCircuit (N : ℕ) where
  m : ℕ
  A : Matrix (ZMod N) (Fin m) (ZMod 2)
  B : Matrix (Fin m) (ZMod N) (ZMod 2)
  D : Matrix (ZMod N) (ZMod N) (ZMod 2)

namespace Depth2LinearCircuit
variable {N : ℕ} [NeZero N] (C : Depth2LinearCircuit N)

def eval := C.A * C.B + C.D
def wireSize := matNnz C.A + matNnz C.B + matNnz C.D
def fanOut (v : Fin C.m) := (univ.filter fun i => C.A i v ≠ 0).card
def fanIn (v : Fin C.m) := (univ.filter fun i => C.B v i ≠ 0).card
def degree (v : Fin C.m) := C.fanOut v + C.fanIn v
def heavy (j : ℕ) := univ.filter fun v => 2^j ≤ C.degree v
def light (j : ℕ) := univ.filter fun v => C.degree v < 2^j
def budget (j : ℕ) := matNnz C.D + ∑ v ∈ C.light j, C.fanOut v * C.fanIn v
def charge (j : ℕ) : ℝ := 2^j * ((C.heavy j).card:ℝ) + (C.budget j:ℝ) / 2^j

theorem wire_eq : C.wireSize = matNnz C.D + ∑ v, C.degree v := by
  simp only [wireSize,degree,fanOut,fanIn,matNnz,Finset.card_filter,Fintype.sum_prod_type,
    sum_add_distrib]
  rw [Finset.sum_comm,add_comm]
  congr 2 <;> apply Finset.sum_congr rfl <;> intro i _ <;> apply Finset.sum_congr rfl <;>
    intro j _ <;> split_ifs <;> rfl

private theorem sparse {ι κ : Type} [Fintype ι] [Fintype κ] (A B : Matrix ι κ (ZMod 2)) :
    matNnz (A+B) ≤ matNnz A + matNnz B := by
  classical
  unfold matNnz
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  simp only [subset_iff,mem_filter,mem_union,mem_univ,true_and,Matrix.add_apply]
  grind

def piece (v : Fin C.m) : Matrix (ZMod N) (ZMod N) (ZMod 2) :=
  Matrix.of fun i j => C.A i v * C.B v j

private theorem cost (S : Finset (Fin C.m)) :
    matNnz (∑ v ∈ S, C.piece v) ≤ ∑ v ∈ S, C.fanOut v * C.fanIn v := by
  induction S using Finset.induction_on with
  | empty => simp [matNnz]
  | @insert v S hv ih =>
    rw [sum_insert hv,sum_insert hv]
    apply (sparse _ _).trans
    refine Nat.add_le_add ?_ ih
    unfold fanOut fanIn matNnz
    rw [← card_product]
    apply card_le_card
    simp [subset_iff,piece]

theorem split_rigidity (j : ℕ) : matrixRigidity C.eval (C.heavy j).card ≤ C.budget j := by
  let A := C.A.submatrix id (fun v : C.heavy j => v.val)
  let B := C.B.submatrix (fun v : C.heavy j => v.val) id
  have h : (A*B).rank ≤ (C.heavy j).card := by
    simpa using (rank_mul_le_left A B).trans (rank_le_card_width A)
  have e : C.eval = A*B + (C.D + ∑ v ∈ C.light j, C.piece v) := by
    ext i k
    have t := Finset.sum_filter_add_sum_filter_not univ (fun v => 2^j ≤ C.degree v)
      (fun v => C.A i v * C.B v k)
    simp only [eval,Matrix.add_apply,Matrix.mul_apply,A,B,submatrix_apply,id_eq,
      Matrix.sum_apply,piece,Matrix.of_apply]
    rw [Finset.sum_coe_sort (C.heavy j) (fun v => C.A i v * C.B v k)]
    simp only [not_le] at t
    unfold heavy light
    rw [← t]; abel
  apply (matrixRigidity_le_of_rank_le (A := C.eval) h).trans
  rw [e,matHammingDist_add_left]
  exact (sparse _ _).trans (Nat.add_le_add_left (C.cost _) _)

end Depth2LinearCircuit
private theorem high_geometric (S : Finset ℕ) (d : ℕ) (h : ∀ i ∈ S, 2^i ≤ d) :
    ∑ i ∈ S, (2:ℝ)^i ≤ 2*d := by
  by_cases ne : S.Nonempty
  · let k := S.max' ne
    have hs : S ⊆ Finset.range (k+1) :=
      fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hi))
    apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1),pow_succ]
    have hk : (2:ℝ)^k ≤ d := by exact_mod_cast h k (max'_mem _ ne)
    linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

private theorem low_geometric (S : Finset ℕ) (c y : ℝ) (hc : 0 ≤ c) (hy : 0 ≤ y)
    (h : ∀ i ∈ S, 2*c ≤ y*2^i) : ∑ i ∈ S, c/2^i ≤ y := by
  by_cases ne : S.Nonempty
  · let k := S.min' ne
    let m := S.max' ne + 1
    have hs : S ⊆ Ico k m := fun i hi =>
      mem_Ico.mpr ⟨min'_le _ _ hi,Nat.lt_succ_of_le (le_max' _ _ hi)⟩
    have hkm : k ≤ m := (mem_Ico.mp (hs (min'_mem _ ne))).2.le
    have ht : (∑ i ∈ Ico k m, ((2:ℝ)⁻¹)^i) ≤ 2/2^k := by
      rw [geom_sum_Ico (by norm_num : (2:ℝ)⁻¹ ≠ 1) hkm,inv_pow,inv_pow,div_eq_mul_inv (2:ℝ)]
      rw [show (2:ℝ)⁻¹ - 1 = -1/2 by norm_num, div_eq_mul_inv]
      norm_num
      linarith [show 0 ≤ ((2:ℝ)^m)⁻¹ by positivity]
    apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    simp only [div_eq_mul_inv,← inv_pow,← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left ht hc).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [h k (min'_mem _ ne)]
  · simpa [Finset.not_nonempty_iff_eq_empty.mp ne] using hy

private theorem node_charge (S : Finset ℕ) (a b : ℕ) :
    ∑ j ∈ S, ((if 2^j ≤ a+b then (2:ℝ)^j else 0) +
      if a+b < 2^j then (a:ℝ)*b/2^j else 0) ≤ (5/2:ℝ)*(a+b) := by
  rw [sum_add_distrib,← sum_filter,← sum_filter]
  have h := high_geometric (S.filter (fun j => 2^j ≤ a+b)) (a+b)
    (fun _ hj => (mem_filter.mp hj).2)
  push_cast at h
  have l := low_geometric (S.filter (fun j => a+b < 2^j)) ((a:ℝ)*b) ((a+b:ℝ)/2)
    (by positivity) (by positivity) (by
      intro j hj
      have e : (a:ℝ)+b < 2^j := by exact_mod_cast (mem_filter.mp hj).2
      nlinarith [sq_nonneg ((a:ℝ)-b)])
  linarith

theorem depth2_dyadic_bucketing_telescoping {N : ℕ} [NeZero N]
    (C : Depth2LinearCircuit N) {lo hi : ℕ} (hlo : 1 ≤ lo) :
    ∑ j ∈ Icc lo hi, C.charge j ≤ (5/2:ℝ)*C.wireSize := by
  let S := Icc lo hi
  let term (v : Fin C.m) (j : ℕ) :=
    (if 2^j ≤ C.degree v then (2:ℝ)^j else 0) +
    if C.degree v < 2^j then (C.fanOut v:ℝ)*C.fanIn v/2^j else 0
  have e (j : ℕ) : C.charge j = (matNnz C.D:ℝ)/2^j + ∑ v, term v j := by
    unfold Depth2LinearCircuit.charge Depth2LinearCircuit.budget
    push_cast
    rw [add_div,Finset.sum_div]
    simp only [term,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
      Depth2LinearCircuit.heavy,Depth2LinearCircuit.light]
    ring
  have h := low_geometric S (matNnz C.D) (matNnz C.D) (by positivity) (by positivity) (by
    intro i hi
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hlo.trans (mem_Icc.mp hi).1))
  have l : (∑ v, ∑ j ∈ S, term v j) ≤ ∑ v, (5/2:ℝ)*C.degree v := by
    apply sum_le_sum
    intro v _
    unfold term Depth2LinearCircuit.degree
    rw [Nat.cast_add]
    exact node_charge S (C.fanOut v) (C.fanIn v)
  rw [← Finset.mul_sum] at l
  simp_rw [e]
  rw [sum_add_distrib,Finset.sum_comm (f := fun j v => term v j),C.wire_eq]
  push_cast
  dsimp [S] at h l
  linarith [show (0:ℝ) ≤ matNnz C.D by positivity]
section Window
variable {p B : ℕ}

private theorem scale_aux (m : ℕ) (hm : 8 ≤ m) : 16*(m+1) ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m _ ih => rw [pow_succ]; omega

/-- Interpolate directly at the circuit threshold. The probe count is even. -/
theorem dyadic_probe (hb : 128 ≤ B) (lo : 2^B ≤ p) (hi : p < 2^(B+1))
    {j : ℕ} (hj : j ∈ Icc (B - width B 2) (B - B/16)) :
    ∃ k : ℕ, Even k ∧ B ≤ 16*2*k ∧ k ≤ 2^width B 2 ∧
      p < 4*k*2^j ∧ 3*k*2^j ≤ p := by
  obtain ⟨l,u⟩ := mem_Icc.mp hj
  have big : B*2^j ≤ p := by
    calc
      B*2^j ≤ 2^(B/16)*2^j := Nat.mul_le_mul_right _ (by
        have := scale_aux (B/16) (by omega); omega)
      _ ≤ p := by rw [← pow_add]; exact (Nat.pow_le_pow_right (by decide) (by omega)).trans lo
  have small : p < 2*(2^(width B 2)*2^j) := by
    rw [← pow_add,mul_comm,← pow_succ]
    exact hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let q := p / (8*2^j)
  have ql : p < (q+1)*(8*2^j) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self q)
  have qu : q*(8*2^j) ≤ p := Nat.div_mul_le_self _ _
  have e : 128*2^j ≤ p := (Nat.mul_le_mul_right _ hb).trans big
  have t : 0 < 2^j := by positivity
  refine ⟨2*(q+1),even_two_mul _,Nat.le_of_mul_le_mul_right ?_ t,
    Nat.le_of_mul_le_mul_right ?_ t,?_,?_⟩ <;> nlinarith

private theorem cost_of_probe {r s k : ℕ} (j : ℕ)
    (hl : p < 4*k*2^j) (hu : 3*k*2^j ≤ p) (hb : 0 < B)
    (h : r ≤ k*B/16 → fraction B 2 k * (p:ℝ)^2 < s) :
    (B:ℝ)*p/90 < 2^j*(r:ℝ) + (s:ℝ)/2^j := by
  have hk : 0 < k := by
    by_contra! e
    have : k = 0 := by omega
    simp [this] at hl
  have bp : 0 < (B:ℝ) := by positivity
  have tp : 0 < (2:ℝ)^j := by positivity
  by_cases hr : r ≤ k*B/16
  · apply lt_add_of_nonneg_of_lt (by positivity)
    apply (lt_div_iff₀ tp).mpr
    refine lt_of_le_of_lt ?_ (h hr)
    unfold fraction
    push_cast
    have e : 3*(k:ℝ)*2^j ≤ p := by exact_mod_cast hu
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) tp.le]
  · apply lt_add_of_lt_of_nonneg _ (by positivity)
    have l : (p:ℝ) < 4*k*2^j := by exact_mod_cast hl
    have t : (k:ℝ)*B < 16*r := by exact_mod_cast (show k*B < 16*r by omega)
    linarith [mul_lt_mul_of_pos_right l bp,mul_lt_mul_of_pos_right t tp,
      show 0 ≤ (2:ℝ)^j * r by positivity]

theorem depth2_wireSize_gt_logSq [Fact p.Prime] (hB : 128 ≤ B)
    (hp_lo : 2^B ≤ p) (hp_hi : p < 2^(B+1)) (C : Depth2LinearCircuit p)
    (hC : ∀ r, matrixRigidity C.eval r = matrixRigidity (legendreHankelF2 p) r) :
    (p:ℝ)*(B:ℝ)^2/1000 < C.wireSize := by
  let l := B - width B 2
  let u := B - B/16
  have hw : width B 2 = B/3-3 := by simp [width]
  have hl : 1 ≤ l := by dsimp [l]; omega
  have count : 6*B < 25*(Icc l u).card := by rw [Nat.card_Icc]; dsimp [l,u]; omega
  have h : ∑ _j ∈ Icc l u, (B:ℝ)*p/90 ≤ ∑ j ∈ Icc l u, C.charge j := by
    apply sum_le_sum
    intro j hj
    obtain ⟨k,hk,lo,hi,a,b⟩ := dyadic_probe hB hp_lo hp_hi hj
    apply le_of_lt
    apply cost_of_probe j a b (by omega)
    intro r
    have t := C.split_rigidity j
    rw [hC] at t
    exact (legendreHankelF2_polyRank_logSq_rigidity (by decide : 2 ≤ 2) hB hp_lo
      hk lo hi r).trans_le (Nat.cast_le.mpr t)
  have t := h.trans (depth2_dyadic_bucketing_telescoping C hl)
  rw [sum_const,nsmul_eq_mul] at t
  have c : 6*(B:ℝ) < 25*(Icc l u).card := by exact_mod_cast count
  have h₁ := (Fact.out : Nat.Prime p).pos
  have h₂ : 0 < B := by omega
  linarith [mul_lt_mul_of_pos_right c (show 0 < (B:ℝ)*p by positivity),
    show 0 ≤ (p:ℝ)*B^2 by positivity]

theorem legendreHankelF2_depth2_wireSize_gt_logSq [Fact p.Prime] (hB : 128 ≤ B)
    (hp_lo : 2^B ≤ p) (hp_hi : p < 2^(B+1)) (C : Depth2LinearCircuit p)
    (hC : C.eval = legendreHankelF2 p) : (p:ℝ)*(B:ℝ)^2/1000 < C.wireSize :=
  depth2_wireSize_gt_logSq hB hp_lo hp_hi C (by simp [hC])

theorem circulantLegendreToeplitzF2_depth2_wireSize_gt_logSq [Fact p.Prime] (hB : 128 ≤ B)
    (hp_lo : 2^B ≤ p) (hp_hi : p < 2^(B+1)) (C : Depth2LinearCircuit p)
    (hC : C.eval = circulantLegendreToeplitzF2 p) : (p:ℝ)*(B:ℝ)^2/1000 < C.wireSize :=
  depth2_wireSize_gt_logSq hB hp_lo hp_hi C (by simp [hC,circulantLegendreToeplitzF2_rigidity_eq])
end Window
end
end RhoFloor.Track59
