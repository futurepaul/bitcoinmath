module

public import RhoFloor.Frontier.Track82Decoder
public import RhoFloor.Frontier.Track82Capacity
public import RhoFloor.Frontier.Track82Code

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

variable {n q k m b L w d : ℕ}

def allocate (hm : 0 < m) (hpt : L ≤ 2^m)
    (gv : 2^m * (ball w d).card < 2^w) (hd : 2*(k+1) < (L-b)*(d+1))
    (hrows : 2^(2*k)*width n ≤ n.choose (3*q))
    (htags : 2^(2*k)*width n*((ball n (k+1)).card*3) ≤ 2^(m*b))
    (hroom : L*w+(k+1)+2*(3*q+k+2) ≤ n)
    (hr : 3*q ≤ k+1) (hk : 0 < k) : Plan n (3*q) k := by
  let rowKey := pairIndex (setIndex (2*k)) (Function.Embedding.refl (Fin (width n)))
  let colKey : Col n k ↪ Fin (2^n) :=
    (Function.Embedding.subtype _).trans (setIndex n)
  let tagKey := pairIndex rowKey (pairIndex colKey (Function.Embedding.refl (Fin 3)))
  let outKey : Layer (Fin n) (3*q) ↪ Fin (2^n) :=
    (Function.Embedding.subtype _).trans (setIndex n)
  let e := ordered rowKey outKey
    (by rw [← Nat.card_eq_fintype_card (α := Layer _ _),Set.powersetCard.card,Nat.card_fin]
        simpa [Row] using hrows)
  let c := highCode (T := Label n k) (b := b) (number tagKey) hm
    (by simpa [Label,Row,Col] using htags) hpt gv hd
  exact ⟨e,_,c,hroom,hr,hk,by omega⟩

theorem strong_parameters (hq : 128 ≤ q) (hm : 18 ≤ m)
    (hl : 5*(m-2) ≤ q) (hb : 107*q + m + 28 < m*b)
    (hu : m*b ≤ 107*q + 2*m + 28) (hL : L = (50*b+28)/29) (hw : w = (5*m+1)/2) :
    2*(12*q+1) < (L-b)*(w/7+1) ∧ L*w + 42*q + 5 ≤ 512*q := by
  have ha := Nat.mul_le_mul (show 21*b ≤ 29*(L-b) by omega) (show 5*m ≤ 14*(w/7+1) by omega)
  have hc : 105*(m*b) ≤ 406*((L-b)*(w/7+1)) := by
    convert ha using 1 <;> ring
  have he : 19*w ≤ 48*m := by omega
  have hd := Nat.mul_le_mul (show 29*L ≤ 50*b+28 by omega) he
  have hf : 551*(L*w) ≤ 2400*(m*b)+1344*m := by
    convert hd using 1 <;> ring
  omega

theorem first_parameters (hq : 128 ≤ q) (hm : 18 ≤ m)
    (hl : 5*(m-2) ≤ q) (hb : 107*q + m + 28 < m*b)
    (hu : m*b ≤ 107*q + 2*m + 28) (hL : L = (20*b+10)/11) (hw : w = (11*m+4)/5) :
    2*(11*q+1) < (L-b)*(w/8+1) ∧ L*w + 39*q + 5 ≤ 512*q := by
  have ha := Nat.mul_le_mul (show 9*b ≤ 11*(L-b) by omega) (show 11*m ≤ 40*(w/8+1) by omega)
  have hc : 99*(m*b) ≤ 440*((L-b)*(w/8+1)) := by
    convert ha using 1 <;> ring
  have hd := Nat.mul_le_mul (show 11*L ≤ 20*b+10 by omega) (show 4*w ≤ 9*m by omega)
  have hf : 44*(L*w) ≤ 180*(m*b)+90*m := by
    convert hd using 1 <;> ring
  omega

def highPlan (hn : 65536 ≤ n) (second : Bool) :
    Plan n (3*(n/512)) ((if second then 12 else 11)*(n/512)) := by
  let q := n/512
  let l := Nat.clog 2 n
  let m := l+2
  let b := (107*q+m+28)/m + 1
  have hq : 128 ≤ q := by unfold q; omega
  have hqn : 512*q ≤ n ∧ n ≤ 512*(q+1) := by unfold q; omega
  have hl : 5*l ≤ q := by
    have h : l*2560 ≤ n := log_bound (t := 25) (by decide) (by decide) (by omega) (by decide)
    unfold q; omega
  have hp : n ≤ 2^l := width_ge _
  have hm : 18 ≤ m := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show l ≤ 15 by unfold m at h; omega)
    omega
  have hm' : 0 < m := by omega
  have hb : 107*q+m+28 < m*b := Nat.lt_mul_div_succ _ hm'
  have hu : m*b ≤ 107*q+2*m+28 := by
    unfold b; rw [Nat.mul_succ]; have := Nat.mul_div_le (107*q+m+28) m; omega
  have hb' : b ≤ m*b := Nat.le_mul_of_pos_left _ hm'
  have hs : 4*n ≤ 2^m := by unfold m; rw [pow_add,mul_comm]; exact Nat.mul_le_mul_right _ hp
  have htag (k : ℕ) (hk : k ≤ 12*q) :
      2^(2*k)*width n*((ball n (k+1)).card*3) ≤ 2^(m*b) := by
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul (message_ball hqn.2 hk)
      (show 3 ≤ 2^2 by decide))).trans
    change 2^(2*k)*2^l*(2^(83*q+28)*2^2) ≤ _
    rw [← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have : m = l+2 := rfl; omega)
  have hl' : 5*(m-2) ≤ q := by unfold m; omega
  cases second
  · obtain ⟨hd,hr⟩ := first_parameters hq hm hl' hb hu rfl rfl
    exact allocate (k := 11*q) hm' (by omega) (gv_eight hm' (by omega)) hd
      (row_budget_first hqn.1 hl) (htag _ (by omega)) (by omega) (by omega) (by omega)
  · obtain ⟨hd,hr⟩ := strong_parameters hq hm hl' hb hu rfl rfl
    exact allocate (k := 12*q) hm' (by omega) (gv_seven hm' (by omega)) hd
      (row_budget hqn.1 (by change 4*l ≤ q; omega)) (htag _ le_rfl) (by omega) (by omega) (by omega)

theorem uniform_family (hn : 65536 ≤ n) (second : Bool) :
    let L := highPlan hn second
    L.backward = L.family⁻¹ ∧ Equiv.Perm.sign L.family = 1 ∧
    2*n + (if second then 9 else 8)*(n/512) - 2 ≤ Tclean L.family ∧
    ∀ C : CleanToffoliCircuit n, C.computes L.family →
      2*n + (if second then 9 else 8)*(n/512) - 2 ≤ C.toffolis := by
  let L := highPlan hn second
  have h (C : CleanToffoliCircuit n) (hc : C.computes L.family) :=
    (moment_bound L.window (L.detects (by omega)) C hc).2
  obtain ⟨C,hc,ht⟩ := Tclean_spec L.family
  refine ⟨Plan.inverse_eq ..,Plan.even ..,?_,?_⟩
  · refine le_trans ?_ ht.le
    have := h _ hc
    split_ifs at * <;> omega
  · intro D hd
    have := h D hd
    split_ifs at * <;> omega

theorem endpoint :
    2*65536+9*(65536/512)-2 = 132222 ∧ 2*65536+8*(65536/512)-2 = 132094 ∧
    2*65536+3*(65536/512)-2 = 131454 := by decide

end RhoFloor.Track82
