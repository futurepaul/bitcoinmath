module
public import RhoFloor.Frontier.Track105Dual

@[expose] public section
namespace RhoFloor.Track105
open Finset Module

def w (b : Bit) : ℤ := if b = 0 then 2 else 1

def blockValue (j : ℕ) : ℤ :=
  (if j%2 = 0 then 10 - 6 * (-1:ℤ)^(j.choose 2) else 0) +
  (if j = 0 then 60 else 0) - (if j = 6 then 15 else 0)

theorem block_values :
    [blockValue 0,blockValue 2,blockValue 4,blockValue 6] = [64,16,4,1] := by decide

theorem six_port (j : ℕ) (h : j ≤ 6) :
    blockValue j = if j%2 = 0 then (2:ℤ)^(6-j) else 0 := by
  interval_cases j <;> decide

theorem port_weights (x : Fin 6 → Bit) :
    (if #{i | ¬ x i = 0}%2 = 0 then ∏ i, w (x i) else 0) =
      blockValue #{i | ¬ x i = 0} := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => x i = 0)
  rw [card_univ,Fintype.card_fin] at h
  rw [six_port _ (by omega), show 6 - #{i | ¬ x i = 0} = #{i | x i = 0} by omega]
  simp only [w,← prod_filter,prod_const]

theorem complement : ∀ v : Bit, w v * w (1-v) = 2 := by unfold w Bit; decide

/-- Each block with incoming parity a and local parity t forces its outgoing bit.
The last block forces the endpoint. This is triangular over arbitrary inputs. -/
theorem links_unique {n : ℕ} (p : Cube (n+1)) :
    ∃! z : Cube (n+1), ∀ i, z i =
      p i + if h : 0 < i.val then 1 - z ⟨i.val-1,by omega⟩ else 0 := by
  apply trace_unique
  intro i z u e
  split
  · rw [e _ (show (⟨i.val-1,by omega⟩ : Fin (n+1)) < i by rw [Fin.lt_def]; dsimp; omega)]
  rfl

/-- Division is performed separately at the two endpoints. No independence
or distinctness of the port functions is needed. -/
theorem chain_normalization {X : Type} [Fintype X] (m n p : ℕ)
    (form : X → Cube m) (link : X → Cube n) (endpoint : X → Bit) (phase : X → ℤ) :
    (∑ b : Bit, (∑ x, if endpoint x = b then
      phase x * (∏ i, w (form x i)) * (∏ j, w (link x j) * w (1-link x j)) *
        2^p * w b else 0) / (2^(n+p)*w b)) =
      ∑ x, phase x * ∏ i, w (form x i) := by
  have div (b : Bit) : (∑ x, if endpoint x = b then
      phase x * (∏ i, w (form x i)) * (∏ j, w (link x j) * w (1-link x j)) *
        2^p * w b else 0) / (2^(n+p)*w b) =
      ∑ x, if endpoint x = b then phase x * (∏ i, w (form x i)) else 0 := by
    have ne : w b ≠ 0 := by unfold w; split <;> decide
    let h := ∑ x, if endpoint x = b then phase x * (∏ i, w (form x i)) else 0
    have eq : (∑ x, if endpoint x = b then
        phase x * (∏ i, w (form x i)) * (∏ j, w (link x j) * w (1-link x j)) *
          2^p * w b else 0) = h * (2^(n+p)*w b) := by
      unfold h
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      split <;> simp [complement,pow_add,mul_assoc]
    rw [eq,Int.mul_ediv_cancel _ (by positivity)]
  simp_rw [div]
  rw [sum_comm]
  simp

theorem expansion_size (m l : ℕ) (positive : 0 < m) (cover : m+1 ≤ 4*l+2) (tight : l = 1 ∨ 4*l ≤ m+2) :
    m ≤ 4*l+1 ∧ 4*l+1-m ≤ 4 ∧ ((4:ℕ)^l)^2 ≤ 16*2^m := by
  refine ⟨by omega,by omega,?_⟩
  rw [show (4:ℕ) = 2^2 by rfl,← pow_mul,← pow_mul,show (16:ℕ) = 2^4 by rfl,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cross_elimination : ∀ u v c : Bit,
    (∑ a : Bit, ∑ b : Bit, signBit (a*b+a*u+b*v+c)) = 2 * signBit (c+u*v) := by
  unfold signBit Bit
  decide +kernel

def quadratic {V : Type} [AddCommGroup V] [Module Bit V] (q : V → Bit) : Prop :=
  ∀ a b x y, q (x+a+b)-q (x+a)-q (x+b)+q x = q (y+a+b)-q (y+a)-q (y+b)+q y

variable {V : Type} [AddCommGroup V] [Module Bit V]

theorem residual_quadratic (q : V → Bit) (hq : quadratic q) (U W : Dual Bit V) (u v : Bit) :
    quadratic (fun x => q x + (U x+u)*(W x+v)) := by
  intro a b x y
  dsimp
  simp only [map_add]
  linear_combination hq a b x y

theorem eliminate_pair [Fintype V] (q : V → Bit) (hq : quadratic q)
    (U W : Dual Bit V) (u v : Bit) :
    let R := fun x => q x + (U x+u)*(W x+v)
    quadratic R ∧
    (∑ x, ∑ a : Bit, ∑ b : Bit, signBit (a*b+a*(U x+u)+b*(W x+v)+q x)) =
      2 * ∑ x, signBit (R x) ∧
    Fintype.card (V × Bit × Bit) = 4 * Fintype.card V := by
  refine ⟨residual_quadratic q hq U W u v,?_,?_⟩
  · simp_rw [cross_elimination,← mul_sum]
  · simp [Bit,ZMod.card]; ring

end RhoFloor.Track105
