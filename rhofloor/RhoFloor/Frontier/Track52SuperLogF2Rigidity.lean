module

public import RhoFloor.Frontier.Track52Signal
public import RhoFloor.RangeAvoidanceDeepFloor
public import Mathlib.Data.Nat.Log

/-! Regular representation over the binary field, two independent column decoders, padding,
and the concrete trace-collapse control. The lift uses ternary indices and one binary digit. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

open RhoFloor.RangeAvoidanceDeepFloor
local notation "B" => ZMod 2
variable {m N r s : ℕ}

def phi2Entry (z : F4) (i j : Fin 2) : B :=
  if i = 0 then (if j = 0 then z.re else z.im)
  else if j = 0 then z.im else z.re + z.im

def blockIndex (m : ℕ) : V3 m × Fin 2 ≃ Fin (2*3^m) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv).trans finProdFinEquiv)

def regLift (A : Matrix (V3 m) (V3 m) F4) :
    Matrix (Fin (2*3^m)) (Fin (2*3^m)) B :=
  Matrix.of fun i j =>
    phi2Entry (A ((blockIndex m).symm i).1 ((blockIndex m).symm j).1)
      ((blockIndex m).symm i).2 ((blockIndex m).symm j).2

def regLiftDftF3F4 (m : ℕ) := regLift (dftF3F4 m)

private def decode (j : Fin 2) : B × B →+ F4 where
  toFun v := if j = 0 then ⟨v.1,v.2⟩ else ⟨v.2 + v.1,v.1⟩
  map_zero' := by revert j; decide
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    revert j a b c d; decide +kernel

private lemma decode_mul (j : Fin 2) (x y v : B) :
    decode j (x*v,y*v) = decode j (x,y) * (⟨v,0⟩ : F4) := by
  revert j x y v; decide +kernel

private def slice (j : Fin 2) (A : Matrix (Fin (2*3^m)) (Fin (2*3^m)) B) :
    Matrix (V3 m) (V3 m) F4 :=
  Matrix.of fun x y => decode j
    (A (blockIndex m (x,0)) (blockIndex m (y,j)),A (blockIndex m (x,1)) (blockIndex m (y,j)))

private lemma slice_lift (A : Matrix (V3 m) (V3 m) F4) (j : Fin 2) :
    slice j (regLift A) = A := by
  ext x y : 1
  simp only [slice,regLift,Matrix.of_apply,Equiv.symm_apply_apply]
  generalize A x y = z
  rcases z with ⟨a,b⟩
  revert j a b; decide +kernel

private lemma slice_rank (j : Fin 2) (L : Matrix (Fin (2*3^m)) (Fin (2*3^m)) B)
    (h : HasRankLe r L) : HasRectRankLe r (slice j L) := by
  obtain ⟨U,V,rfl⟩ := h
  refine ⟨Matrix.of fun x i => decode j (U (blockIndex m (x,0)) i,U (blockIndex m (x,1)) i),
    Matrix.of fun i y => ⟨V i (blockIndex m (y,j)),0⟩,?_⟩
  ext x y : 1
  simp only [slice,Matrix.of_apply,Matrix.mul_apply,← decode_mul,← map_sum]
  congr 1
  ext
  · rw [Prod.fst_sum]
  · rw [Prod.snd_sum]

private lemma slice_errors (S : Matrix (Fin (2*3^m)) (Fin (2*3^m)) B) :
    (∑ j : Fin 2, rectSparsity (slice j S)) ≤ matrixSparsity S := by
  let f (p : Fin (2*3^m) × Fin (2*3^m)) : ℕ := if S p.1 p.2 ≠ 0 then 1 else 0
  let e := (Equiv.prodProdProdComm (V3 m) (V3 m) (Fin 2) (Fin 2)).trans
    (Equiv.prodCongr (blockIndex m) (blockIndex m))
  have h : matrixSparsity S = ∑ p, f p := by simp only [matrixSparsity,f,sum_boole,Nat.cast_id]
  rw [h,← Equiv.sum_comp e f,Fintype.sum_prod_type]
  have hg (j : Fin 2) : rectSparsity (slice j S) =
      ∑ p : V3 m × V3 m, if slice j S p.1 p.2 ≠ 0 then 1 else 0 := by
    simp only [rectSparsity,sum_boole,Nat.cast_id]
  simp only [hg]
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  rw [Fintype.sum_prod_type,sum_comm (f := fun i j => f (e (p,i,j)))]
  refine sum_le_sum fun j _ => ?_
  rw [Fin.sum_univ_two]
  change (if decode j (S (blockIndex m (p.1,0)) (blockIndex m (p.2,j)),
      S (blockIndex m (p.1,1)) (blockIndex m (p.2,j))) ≠ 0 then 1 else 0) ≤
    (if S (blockIndex m (p.1,0)) (blockIndex m (p.2,j)) ≠ 0 then 1 else 0) +
    (if S (blockIndex m (p.1,1)) (blockIndex m (p.2,j)) ≠ 0 then 1 else 0)
  generalize S _ _ = x
  split_ifs <;> first | omega | simp_all [Prod.mk_zero_zero]

theorem fieldExtension_rigidity_lower (A : Matrix (V3 m) (V3 m) F4)
    (h : ∀ L S, A = L + S → HasRectRankLe r L → s < rectSparsity S) :
    IsRigidMatrix (2*3^m) r (2*s+1) (regLift A) := by
  apply (isRigidMatrix_iff_no_decomp _).mpr
  intro L S hl hs he
  have hb (j : Fin 2) : s < rectSparsity (slice j S) := by
    apply h (slice j L) _ _ (slice_rank _ _ hl)
    rw [← slice_lift A j,he]
    ext x y : 1
    exact map_add (decode j) (_,_) (_,_)
  have hh := slice_errors S
  rw [Fin.sum_univ_two] at hh
  have := hb 0
  have := hb 1
  omega

theorem regLiftDftF3F4_isRigidMatrix_f2 (m : ℕ) (hm : 24 ≤ m) :
    IsRigidMatrix (2*3^m) (m^2/16) ((2*3^m)^2/100) (regLiftDftF3F4 m) := by
  have h := fieldExtension_rigidity_lower (r := m^2/16) (s := (3^m)^2/50) (dftF3F4 m)
    (fun L S he hl => by
      by_contra! hh
      exact dftF3F4_superlog_rigid_f4 m hm L S he hl (by omega))
  intro L hl
  refine lt_of_le_of_lt ?_ (h L hl)
  rw [mul_pow]
  omega

theorem regLiftDftF3F4_high_error (m : ℕ) (hm : 48 ≤ m) :
    IsRigidMatrix (2*3^m) (m^2/30) ((2*3^m)^2/20) (regLiftDftF3F4 m) := by
  have h := fieldExtension_rigidity_lower (r := m^2/30) (s := (3^m)^2/10) (dftF3F4 m)
    (fun L S he hl => by
      by_contra! hh
      exact dftF3F4_high_error m hm L S he hl (by omega))
  intro L hl
  refine lt_of_le_of_lt ?_ (h L hl)
  rw [mul_pow]
  omega

def padBinary (N : ℕ) (A : Matrix (Fin m) (Fin m) B) : Matrix (Fin N) (Fin N) B :=
  Matrix.of fun i j => if hi : i.val < m then
    if hj : j.val < m then A ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0 else 0

private lemma pad_rigid (hm : m ≤ N) (A : Matrix (Fin m) (Fin m) B)
    (h : IsRigidMatrix m r s A) : IsRigidMatrix N r s (padBinary N A) := by
  intro L hL
  let i := Fin.castLE hm
  have hl := (hasRankLe_iff_rank_le _ _).mpr
    ((L.rank_submatrix_le i i).trans ((hasRankLe_iff_rank_le _ _).mp hL))
  refine (h _ hl).trans_le ?_
  unfold matrixHammingDist
  apply card_le_card_of_injOn (fun p => (i p.1,i p.2))
  · rintro ⟨x,y⟩ hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simpa [i,padBinary] using (mem_filter.mp hx).2
  · rintro ⟨x,y⟩ _ ⟨z,w⟩ _ he
    exact Prod.ext (Fin.castLE_injective hm (congrArg Prod.fst he))
      (Fin.castLE_injective hm (congrArg Prod.snd he))

def paddedDft (N : ℕ) := padBinary N (regLiftDftF3F4 (Nat.log 3 (N/2)))

theorem paddedDft_isRigidMatrix_f2 (N : ℕ) (hN : 2*3^24 ≤ N) :
    IsRigidMatrix N ((Nat.log 3 (N/2))^2/16) (N^2/900) (paddedDft N) := by
  let m := Nat.log 3 (N/2)
  have hm : 24 ≤ m := Nat.le_log_of_pow_le (by decide) (by omega)
  have h0 : 2*3^m ≤ N := by
    have : 3^m ≤ N/2 := Nat.pow_log_le_self _ (by omega)
    omega
  have h1 : N ≤ 3*(2*3^m) := by
    have : N/2 < 3^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at this
    omega
  have hh := Nat.pow_le_pow_left h1 2
  rw [mul_pow] at hh
  intro L hl
  refine lt_of_le_of_lt ?_ (pad_rigid h0 _ (regLiftDftF3F4_isRigidMatrix_f2 m hm) L hl)
  omega

theorem hasRectRankLe_iff_rank_le {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {K : Type*} [Field K] (A : Matrix I J K) :
    HasRectRankLe r A ↔ A.rank ≤ r := by
  constructor
  · rintro ⟨U,V,rfl⟩
    exact (Matrix.rank_mul_le_left U V).trans (U.rank_le_card_width.trans_eq (Fintype.card_fin r))
  intro h
  let f := A.mulVecLin
  have hd : Module.finrank K (LinearMap.range f) ≤ Module.finrank K (Fin r → K) := by
    rw [Module.finrank_pi,Fintype.card_fin]
    exact h
  obtain ⟨e,hi⟩ := finrank_le_iff_exists_linearMap.mp hd
  obtain ⟨g,hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let b := (LinearMap.range f).subtype.comp g
  let c := e.comp f.rangeRestrict
  have hbc : b.comp c = f := by
    apply LinearMap.ext
    intro x
    funext i
    have h' := LinearMap.congr_fun hg (f.rangeRestrict x)
    exact congrArg (fun z : LinearMap.range f => z.val i) h'
  refine ⟨b.toMatrix',c.toMatrix',?_⟩
  rw [← LinearMap.toMatrix'_comp,hbc]
  exact (LinearMap.toMatrix'_toLin' A).symm

theorem dftF3F4_rank_floor (m : ℕ) (hm : 24 ≤ m) (L : Matrix (V3 m) (V3 m) F4)
    (he : rectSparsity (dftF3F4 m - L) ≤ (3^m)^2/50) : m^2/16 < L.rank := by
  by_contra! h
  exact dftF3F4_superlog_rigid_f4 m hm L _ (add_sub_cancel ..).symm
    ((hasRectRankLe_iff_rank_le L).mpr h) (by omega)

theorem f4OmegaPow_units (z : F4) : (∃ e, f4OmegaPow e = z) ↔ z ≠ 0 := by
  rcases z with ⟨a,b⟩
  revert a b; decide +kernel

abbrev F16 := QuadraticAlgebra F4 f4Omega 1

instance f16Irred : Fact (∀ r : F4, r^2 ≠ f4Omega + 1*r) := ⟨by
  rintro ⟨a,b⟩
  revert a b; decide +kernel⟩

instance f16Finite : Fintype F16 :=
  Fintype.ofEquiv _ (QuadraticAlgebra.equivProd f4Omega 1).symm

lemma f16_card : Fintype.card F16 = 16 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd f4Omega 1), Fintype.card_prod, f4_card]

def psi16 (z : F16) : ℚ := if z + z^2 + z^4 + z^8 = 0 then 1 else -1

theorem trace16_constant_phase (e : ZMod 3) :
    psi16 (algebraMap F4 F16 (f4OmegaPow e)) = 1 := by
  have h := trace16_subfield_collapse f16_card (algebraMap F4 F16) (f4OmegaPow e)
  unfold psi16
  rw [h,ite_eq_left rfl]
