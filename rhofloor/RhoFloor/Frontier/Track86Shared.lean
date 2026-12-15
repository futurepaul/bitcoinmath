module

public import RhoFloor.Frontier.Track86Cycles

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

def cycleCost (l : ℕ) (a t : ℚ) := l*a/2 + t/a

def CycleRate (l : ℕ) (w : Rate) (a : ℚ) :=
  1 < l ∧ 0 < a ∧ 0 < w.u ∧ 0 ≤ w.m ∧ 0 < w.h ∧
  w.m / w.u < (4*l-1)*w.h ∧ Envelope w (cycleCost l a 2) 2 ∧
    Envelope w (cycleCost l a (2*l)) (2*l)

private theorem shared_env {l : ℕ} {w : Rate} {a t : ℚ} (h : CycleRate l w a)
    (ht : 2 ≤ t) (ht' : t ≤ 2*l) : Envelope w (cycleCost l a t) t := by
  obtain ⟨hl,_,_,_,_,_,h1,h2⟩ := h
  intro P q hq hp
  have he : (1:ℚ) < l := by exact_mod_cast hl
  apply le_of_mul_le_mul_left _ (show 0 < 2*(l:ℚ)-2 by linarith)
  have hu := mul_le_mul_of_nonneg_left (h1 P q hq hp) (sub_nonneg.mpr ht')
  have hv := mul_le_mul_of_nonneg_left (h2 P q hq hp) (sub_nonneg.mpr ht)
  simp only [cycleCost,div_eq_mul_inv] at hu hv ⊢
  linarith only [hu,hv]

private theorem cert (l : ℕ) (w : Rate) (a r s : ℚ)
    (h : 1 < l ∧ 0 < a ∧ 0 < w.u ∧ 0 ≤ w.m ∧ 0 < w.h ∧
      w.m / w.u < (4*l-1)*w.h ∧ Cubic w (cycleCost l a 2) 2 r ∧
      Cubic w (cycleCost l a (2*l)) (2*l) s) : CycleRate l w a := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6,cubic_bound h7,cubic_bound h8⟩

theorem shared_rates :
    CycleRate 3 ⟨13/50,64/25,896/1000⟩ (29/25) ∧
    CycleRate 5 ⟨21/100,189/50,949/1000⟩ (9/10) ∧
    CycleRate 7 ⟨185/1000,474/100,949/1000⟩ (19/25) :=
  ⟨cert _ _ _ (63/200) (3/5) (by norm_num [Cubic,cycleCost,mesh]),
   cert _ _ _ (59/250) (3/5) (by norm_num [Cubic,cycleCost,mesh]),
   cert _ _ _ (191/1000) (33/50) (by norm_num [Cubic,cycleCost,mesh])⟩

variable {I J : Type} [Fintype I] [Fintype J] {l : ℕ}

theorem shared_cycles (s b d : J × Fin l → I) (h : Odd l) (hm : 0 < Fintype.card I)
    (w : Rate) (a : ℚ) (hw : CycleRate l w a)
    (hn : (4*l-1)*Fintype.card I ≤ Fintype.card J) :
    ∃ y : Cube J, ∀ x, ¬∀ j k, cycleMap s b d x (j,k) = y j := by
  classical
  let U := fun (j : J) k => unitV (d (j,k))
  let V := fun (j : J) k => unitV (b (j,k)) + unitV (b (nextEdge (j,k)))
  let B := fun j => ∑ k, dom a (U j k) (V j k)
  let E := fun j => ∑ k, cross (U j k) (V j k)
  have budget : w.m*(Fintype.card I/w.u) < Fintype.card J * w.h := by
    obtain ⟨hl,_,_,_,hp,hc,_⟩ := hw
    have ht : (4*(l:ℚ)-1)*Fintype.card I ≤ Fintype.card J := by
      have he := Nat.cast_le (α := ℚ) |>.mpr hn
      rw [Nat.cast_mul,Nat.cast_sub (by omega)] at he; push_cast at he; exact he
    have hi : (0:ℚ) < Fintype.card I := by exact_mod_cast hm
    rw [show w.m*(Fintype.card I/w.u) = (w.m/w.u)*Fintype.card I by ring]
    linarith only [mul_lt_mul_of_pos_right hc hi,mul_le_mul_of_nonneg_right ht hp.le]
  refine blocks B E w (fun j => cycle_major hw.2.1 (U j) (V j)) hw.2.2.1 hw.2.2.2.1
    budget spin spin_norm (fun x j y => ∀ k, cycleMap s b d x (j,k) = y) ?_
  intro x j y hy
  let t (k : Fin l) := reward x (b (j,k)) (b (nextEdge (j,k)))
  have bounds : 2 ≤ ∑ k, t k ∧ ∑ k, t k ≤ 2*l := by
    simpa only [Fintype.card_fin,t,nextEdge] using odd_reward (fun k => b (j,k)) (finRotate l)
      (by rwa [Fintype.card_fin]) x
  have he (k) : spin x ⬝ᵥ dom a (U j k) (V j k) *ᵥ spin x = a/2+t k/a ∧
      sign y * (spin x ⬝ᵥ cross (U j k) (V j k) *ᵥ spin x) = t k := by
    rw [← hy k]
    exact edge_eval a (s (j,k)) (b (j,k)) (b (nextEdge (j,k))) (d (j,k)) x
  simp only [Valid,B,E,sum_mulVec,dotProduct_sum,Finset.mul_sum,fun k => (he k).1,
    fun k => (he k).2,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    div_eq_mul_inv,← Finset.sum_mul]
  simpa only [cycleCost,div_eq_mul_inv,mul_assoc] using shared_env hw bounds.1 bounds.2
