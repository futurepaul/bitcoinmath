module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
noncomputable section
namespace RhoFloor.Track101
open Real Filter Topology Finset

private theorem axis {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (a b : V →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0) (hne : a ≠ b) :
    ∃ x, a x = 1 ∧ b x = 0 := by
  have binary : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  by_contra! h
  have hb (x) (hx : a x = 1) := (binary (b x)).resolve_left (h x hx)
  obtain ⟨x,hx⟩ : ∃ x, a x = 1 := by
    by_contra! hall
    exact ha (LinearMap.ext fun x => (binary _).resolve_right (hall x))
  apply hne
  refine LinearMap.ext fun y => ?_
  rcases binary (a y) with hy|hy
  · have he := hb (x+y) (by rw [map_add,hx,hy,add_zero])
    rw [map_add,hb x hx] at he
    rw [hy,add_left_cancel (he.trans (add_zero _).symm)]
  · rw [hy,hb y hy]

theorem linear_marks {f : ℕ} (a b : (Fin f → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b) (τ : Fin f → ZMod 2) (t : ZMod 2 × ZMod 2) :
    4*Fintype.card {x : Fin f → ZMod 2 // (a x,b (x+τ)) = t} = 2^f := by
  obtain ⟨u,hu,hu'⟩ := axis a b ha hne
  obtain ⟨v,hv,hv'⟩ := axis b a hb (Ne.symm hne)
  let g (x : Fin f → ZMod 2) := (a x,b (x+τ))
  have eq (s : ZMod 2 × ZMod 2) :
      Fintype.card {x // g x = s} = Fintype.card {x // g x = t} := by
    let d := (t.1-s.1) • u + (t.2-s.2) • v
    have e (x) : g (x+d) = g x + (t-s) := by
      ext <;> simp [g,d,map_add,hu,hu',hv,hv']; abel
    let E : {x // g x = s} ≃ {x // g x = t} :=
      ⟨fun x => ⟨x.val+d,by rw [e,x.property]; abel⟩,
       fun y => ⟨y.val-d,by
         have k := e (y.val-d)
         rw [sub_add_cancel,y.property] at k
         exact add_right_cancel (k.symm.trans (by abel : t = s+(t-s)))⟩,
       fun x => by ext; simp,fun y => by ext; simp⟩
    exact Fintype.card_congr E
  have h := Fintype.sum_fiberwise g (fun _ => (1:ℕ))
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at h
  simp_rw [eq] at h
  simpa [g,Fintype.card_fun,ZMod.card] using h

def colorForm {f : ℕ} (v : Fin f → ZMod 2) : (Fin f → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i, v i*x i
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' a x := by simp [mul_sum,mul_left_comm]

private theorem color_read {f : ℕ} (v : Fin f → ZMod 2) (i : Fin f) :
    colorForm v (fun j => if j = i then 1 else 0) = v i := by
  simp [colorForm,mul_ite]

theorem seed_family (d : ℕ) :
    let f := Nat.clog 2 (2*d+2)
    ∃ v : Fin (2*d+1) → Fin f → ZMod 2, Function.Injective v ∧ (∀ i, v i ≠ 0) ∧
      ∀ i j, i ≠ j → ∀ τ : Fin f → ZMod 2, ∀ t : ZMod 2 × ZMod 2,
        4*Fintype.card {x // (colorForm (v i) x,colorForm (v j) (x+τ)) = t} = 2^f := by
  intro f
  have bound : Fintype.card (Fin (2*d+1)) ≤
      Fintype.card {x : Fin f → ZMod 2 // ¬x = 0} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fun,ZMod.card,
      Fintype.card_fin,Fintype.card_fin]
    have h : 2*d+2 ≤ 2^f := Nat.le_pow_clog (by decide) _
    omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le bound
  let v := fun i => (u i).val
  have inj : Function.Injective v := fun _ _ h => u.injective (Subtype.ext h)
  have nz (i) : colorForm (v i) ≠ 0 := by
    intro h
    apply (u i).property
    apply funext
    intro j
    change v i j = 0
    rw [← color_read (v i) j,h]; rfl
  refine ⟨v,inj,fun i => (u i).property,?_⟩
  intro i j ne τ t
  apply linear_marks _ _ (nz i) (nz j) _ τ t
  intro h
  exact ne (inj (funext fun k => by rw [← color_read (v i),h,color_read]))

theorem dyadic_pack {d m : ℕ} (hd : d = 2^m) (h : 4 ≤ d) :
    let f := Nat.clog 2 (2*d+2)
    let K := d*2^f
    f = m+2 ∧ 2^f = 4*d ∧ K = 4*d^2 ∧ K/2+K/4 = 3*K/4 ∧ 2*d+1 < 2^f := by
  intro f K
  have h1 : 2^(m+1) = d*2 := by rw [pow_succ,hd]
  have h2 : 2^(m+2) = 4*d := by rw [pow_succ,h1]; omega
  have e : f = m+2 := by
    have hi : f ≤ m+2 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
    have lo : m+1 < f := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
    omega
  have hK : K = 4*d^2 := by unfold K; rw [e,h2]; ring
  exact ⟨e,e ▸ h2,hK,by omega,by rw [e,h2]; omega⟩

theorem mark_instance :
    ∃ a b : (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
  refine ⟨LinearMap.proj 0,LinearMap.proj 1,?_,?_,?_⟩
  · intro e; have h := LinearMap.congr_fun e (fun _ => 1); simp at h
  · intro e; have h := LinearMap.congr_fun e (fun _ => 1); simp at h
  · intro e; have h := LinearMap.congr_fun e (fun i => if i = 0 then 1 else 0); simp at h

private theorem rank_subadd {N : ℕ} (a b : Matrix (Fin N) (Fin N) (ZMod 2)) :
    (a+b).rank ≤ a.rank+b.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add, Matrix.rank, Matrix.rank]
  have h := Submodule.finrank_mono (LinearMap.range_add_le a.mulVecLin b.mulVecLin)
  have e := Submodule.finrank_sup_add_finrank_inf_eq (K := ZMod 2) (V := Fin N → ZMod 2) a.mulVecLin.range b.mulVecLin.range
  omega

private theorem sum_rank {N J : ℕ} (M : Fin J → Matrix (Fin N) (Fin N) (ZMod 2))
    (s : Finset (Fin J)) : (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (rank_subadd _ _).trans (Nat.add_le_add_left ih _)

theorem balanced_term {y J : ℕ} (M : Fin J → Matrix (Fin (2^y)) (Fin (2^y)) (ZMod 2))
    (exactSum : ∑ i, M i = 1) (width : Fin J → Bool → ℕ)
    (layouts : ∀ i b, (M i).rank ≤ 2^(width i b)) :
    ∃ i, M i ≠ 0 ∧ 2^y ≤ J*(M i).rank ∧ ∀ b, 2^y ≤ J*2^(width i b) := by
  have e := sum_rank M univ
  rw [exactSum,Matrix.rank_one,Fintype.card_fin] at e
  have p : 0 < J := by
    by_contra! h
    have he : J = 0 := by omega
    subst J
    simp at e
  have : NeZero J := ⟨p.ne'⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (M i).rank) univ_nonempty
  have h : 2^y ≤ J*(M i).rank := by
    simpa using e.trans (sum_le_sum hi)
  refine ⟨i,?_,h,fun b => h.trans (Nat.mul_le_mul_left J (layouts i b))⟩
  intro h0
  rw [h0,Matrix.rank_zero,mul_zero] at h
  exact (by positivity : 0 < (2:ℕ)^y).not_ge h

theorem protected_cut {w Z J : ℕ}
    (U : Fin J → Matrix (Fin (2^w)) (Fin (2^Z)) (ZMod 2))
    (V : Fin J → Matrix (Fin (2^Z)) (Fin (2^w)) (ZMod 2))
    (exactSum : ∑ j, U j * V j = 1) :
    2^w ≤ J*2^Z ∧ w ≤ Nat.log 2 J+Z := by
  obtain ⟨i,_,_,hi⟩ := balanced_term (fun j => U j * V j) exactSum (fun _ _ => Z)
    (fun j _ => (Matrix.rank_mul_le_left _ _).trans (by simpa using (U j).rank_le_card_width))
  have h := hi true
  refine ⟨h,?_⟩
  have q := Nat.lt_pow_succ_log_self (by decide : 1 < 2) J
  have ht := h.trans_lt (Nat.mul_lt_mul_of_pos_right q (by positivity))
  rw [← pow_add] at ht
  by_contra! bad
  exact ht.not_ge (Nat.pow_le_pow_right (by decide) (by omega))

end RhoFloor.Track101
