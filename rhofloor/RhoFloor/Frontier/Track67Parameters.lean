module

public import RhoFloor.Frontier.Track67Tags

/-!
# Exact arithmetic and allocation for both families

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

variable {n r k m a : ℕ}

def width (n : ℕ) := 2 ^ Nat.clog 2 n
abbrev Row (n k : ℕ) := Finset (Fin (2*k)) × Fin (width n)
abbrev Col (n k : ℕ) := ↥(ball n (k+1))
abbrev Label (n k : ℕ) := Row n k × Col n k × Fin 3

structure Layout (n r k : ℕ) where
  row : Row n k ↪ Layer (Fin n) r
  t : ℕ
  code : TagCode (Label n k) t (k+1)
  room : t + (k+1) + 2 * width (r+k+2) ≤ n
  rank : r ≤ k+1
  pos : 0 < k
  window : r + k + 1 < n

theorem width_ge (n : ℕ) : n ≤ width n := Nat.le_pow_clog (by decide) _
theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity
theorem width_lt (hn : 1 < n) : width n < 2*n := by
  have h := Nat.clog_pos (by decide : 1 < 2) hn
  have he : width n = 2 * 2^(Nat.clog 2 n).pred := by
    unfold width; rw [← pow_succ',show (Nat.clog 2 n).pred + 1 = Nat.clog 2 n from Nat.succ_pred_eq_of_pos h]
  rw [he]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self _ hn) (by decide)

theorem log_bound {a t : ℕ} (_ht : 0 < t) (h : (t+1)*a ≤ 2^t)
    (hn : t*a ≤ n) (ha : 0 < a) : Nat.clog 2 n * a ≤ n := by
  have step (j) (hj : t ≤ j) : (j+1)*a ≤ 2^j := by
    induction hj with
    | refl => exact h
    | @step j hj ih =>
      rw [pow_succ]
      have : a ≤ (j+1)*a := Nat.le_mul_of_pos_left _ (by omega)
      rw [Nat.add_mul  _ 1,one_mul]
      omega
  have he := step (n/a) ((Nat.le_div_iff_mul_le ha).mpr hn)
  have hle := Nat.lt_mul_div_succ n ha
  rw [mul_comm] at hle
  exact (Nat.le_div_iff_mul_le ha).mp ((Nat.clog_le_iff_le_pow (by decide)).mpr
    (hle.le.trans he))

theorem many_rows (a r : ℕ) (ha : 0 < a) : a^r ≤ (a*r).choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    let z := a*(r+1)-1
    have hz : z+1 = a*(r+1) := Nat.sub_add_cancel (Nat.mul_pos ha (Nat.succ_pos _))
    have hs : a*r ≤ z := by unfold z; rw [Nat.mul_succ]; omega
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r+1)
    conv_rhs => lhs; lhs; rw [← hz]
    rw [← Nat.add_one_mul_choose_eq,hz,pow_succ,mul_assoc,mul_comm (a^r)]
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.choose_le_choose _ hs))

theorem window_ball (hn : n ≤ 129*k) : (ball n (k+1)).card ≤ 2^(9*k+7) := by
  have hmono (j : ℕ) (hj : n ≤ j) :
      (ball n (k+1)).card * 128^j ≤ 128^(k+1)*129^j := by
    induction hj with
    | refl => exact ball_bound _ _ _ (by decide)
    | step _ ih =>
      rw [pow_succ,pow_succ 129,← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul ih (by decide)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (128:ℕ)^(129*k))
  apply (hmono _ hn).trans
  have h : (129:ℕ)^129 ≤ 4*128^129 := by decide
  calc
    _ ≤ 128^(k+1)*(4*128^129)^k := by rw [pow_mul]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)
    _ = _ := by
      rw [mul_pow,← pow_mul,← mul_assoc,show (128:ℕ) = 2^7 by decide,
        show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_mul,← pow_add]
      rw [show 7*(k+1)+2*k = 9*k+7 by omega]

theorem small_ball (n : ℕ) : (ball n 6).card ≤ 7 * n^6 ∨ n = 0 := by
  by_cases hn : n = 0
  · exact .inr hn
  left
  have hs : ball n 6 ⊆ (range 7).biUnion (fun i => powersetCard i univ) := by
    intro s h
    exact mem_biUnion.mpr ⟨s.card,mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp h).2),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  apply (card_le_card hs).trans (card_biUnion_le.trans _)
  apply le_trans (b := ∑ _i ∈ range 7, n^6)
  · apply sum_le_sum
    intro j hj
    rw [card_powersetCard,card_univ,Fintype.card_fin]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn)
      (Nat.le_of_lt_succ (mem_range.mp hj)))
  · simp

def layout_of_room (m b : ℕ) (stage : Stage m) (hm : 0 < m) (hpt : 2*b ≤ 2^m)
    (hfar : 4*(k+1) < m*b) (hrows : 2^(2*k)*width n ≤ n.choose r)
    (htags : 2^(2*k)*width n*((ball n (k+1)).card*3) ≤ 2^(m*b))
    (hroom : 8*(m*b)+(k+1)+2*width (r+k+2) ≤ n)
    (hr : r ≤ k+1) (hk : 0 < k) (hw : r+k+1 < n) : Layout n r k := by
  let rowKey := pairIndex (setIndex (2*k)) (Function.Embedding.refl (Fin (width n)))
  let colKey : Col n k ↪ Fin (2^n) :=
    (Function.Embedding.subtype _).trans (setIndex n)
  let tagKey := pairIndex rowKey (pairIndex colKey (Function.Embedding.refl (Fin 3)))
  let outKey : Layer (Fin n) r ↪ Fin (2^n) :=
    (Function.Embedding.subtype _).trans (setIndex n)
  let e := ordered rowKey outKey
    (by rw [← Nat.card_eq_fintype_card (α := Layer _ _),Set.powersetCard.card,Nat.card_fin]
        simpa [Row] using hrows)
  let c := concat_code (T := Label n k) stage (number tagKey) hm
    (by simpa [Label,Row,Col] using htags) hpt hfar
  exact ⟨e,_,c,by rw [show 2*b*(4*m) = 8*(m*b) by ring]; exact hroom,hr,hk,hw⟩

def uniform_layout (hn : 65536 ≤ n) : Layout n (n/512) (4*(n/512)) := by
  let r := n/512
  let k := 4*r
  let l := Nat.clog 2 n
  let m := width l
  let b := 13*k/m + 1
  have hn' : 1 < n := by omega
  have hm : 0 < m := width_pos _
  have hl : 1 < l := by
    have h := width_ge n
    change n ≤ 2^l at h
    by_contra! hn''
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hn''
    omega
  have hm0 : m < 2*l := width_lt hl
  have hr : 128 ≤ r := by unfold r; omega
  have hnk : 128*k ≤ n ∧ n ≤ 129*k := by unfold k r; omega
  have hm' : l*2048 ≤ n := log_bound (t := 32) (by decide) (by decide) hn (by decide)
  have hmb : 13*k < m*b := Nat.lt_mul_div_succ _ hm
  have hmb' : m*b ≤ 13*k+m := by unfold b; rw [Nat.mul_succ]; exact Nat.add_le_add_right (Nat.mul_div_le ..) _
  have hb : b ≤ m*b := Nat.le_mul_of_pos_left _ hm
  have h2 : n ≤ 2^m := (width_ge n).trans (Nat.pow_le_pow_right (by decide) (width_ge l))
  have hw := width_lt (show 1 < r+k+2 by omega)
  have hsmall : width n ≤ 2^r := by
    apply (width_lt hn').le.trans
    have hlog : m ≤ r-1 := by unfold k at *; omega
    apply (Nat.mul_le_mul_left 2 h2).trans
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
  change Layout n r k
  refine layout_of_room m b (tower (Nat.clog 2 l)) hm (by omega) (by omega) ?_ ?_ (by omega) (by unfold k; omega)
    (by unfold k; omega) (by unfold k at *; omega)
  · apply (Nat.mul_le_mul_left _ hsmall).trans
    rw [← pow_add,show 2*k+r = 9*r by unfold k; omega,pow_mul]
    exact (many_rows 512 r (by decide)).trans (Nat.choose_le_choose _ (by unfold k at *; omega))
  · apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsmall)
      (Nat.mul_le_mul (window_ball hnk.2) (show 3 ≤ 2^2 by decide))).trans
    rw [← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold k at *; omega)

def polynomial_layout (hn : 4097 ≤ n) : Layout n 2 5 := by
  let l := Nat.clog 2 n
  let m := width l
  have h2 : n ≤ 2^m := (width_ge n).trans (Nat.pow_le_pow_right (by decide) (width_ge l))
  have hm : 13 ≤ m := by
    by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m ≤ 12); omega
  have hl : 13 ≤ l := by
    have h2' : n ≤ 2^l := width_ge n
    by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : l ≤ 12); omega
  have hm0 : m < 2*l := width_lt (by omega : 1 < l)
  have hlog : l*256 ≤ n := log_bound (t := 16) (by decide) (by decide) (by omega) (by decide)
  have hw : width n ≤ 2^m := Nat.pow_le_pow_right (by decide) (width_ge l)
  have hww := width_lt (show 1 < n by omega)
  refine layout_of_room m 10 (tower (Nat.clog 2 l)) (by omega) (by omega) (by omega) ?_ ?_
    (by have := width_lt (show 1 < 2+5+2 by decide); omega) (by decide) (by decide) (by omega)
  · rw [Nat.choose_two_right]
    have h := Nat.mul_le_mul_left n (by omega : 4096 ≤ n-1)
    omega
  · have hb := (small_ball n).resolve_right (by omega)
    have ht : (ball n 6).card ≤ 2^(3+m*6) := by
      rw [pow_add,pow_mul]; exact hb.trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h2 _))
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left (2^(2*5)) hw) (Nat.mul_le_mul ht
      (show 3 ≤ 2^2 by decide))).trans
    rw [← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end RhoFloor.Track67
