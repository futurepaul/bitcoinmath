module
public import RhoFloor.Frontier.Track114Base

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

def bracket (u p : ℕ) : Prop :=
  (u-1)^20000*2^p < 1000000000^20000 ∧ 1000000000^20000 ≤ u^20000*2^p

theorem rounding : bracket 672427206 11451 ∧ bracket 748176212 8371 := by
  unfold bracket
  decide +kernel

theorem powers :
    let q : ℕ := 1000000000
    (672427206*(q+672427206))^20000 < 2^3388*q^40000 ∧
    (748176212*(q^2+748176212*672427206))^20000 < 2^3388*q^60000 ∧
    3^8549 < 2^13552 ∧
    (618030525-1)^4000*2^2777 < q^4000 ∧ q^4000 ≤ 618030525^4000*2^2777 ∧
    618030525*(q+618030525) < q^2 := by decide +kernel

def price (k m f : ℝ) := (8371*k + 3080*(m+f) + 3388*m)/20000

theorem forced_move (k m f k' m' f' : ℝ) (hk : k' ≤ k) (hm : m' ≤ m)
    (hf : m'+f' ≤ m+f) : price k' m' f' ≤ price k m f := by unfold price; linarith

theorem split_prices (k m f : ℝ) :
    price k m f - price (k-3) (m-1) f = (2*8371+11451+3388)/20000 ∧
    price k m f - price (k-1) (m-1) (f+1) = (8371+3388)/20000 ∧
    price k m f - price (k-2) (m-1) (f+1) = (2*8371+3388)/20000 := by
  unfold price
  constructor
  · ring
  constructor <;> ring

theorem support_choice (k m f t d : ℕ) (width : d ≤ 2*m) (rank : t ≤ d) :
    min k (min t (d-t+2*f)) ≤ min k (m+f) := by omega

theorem interpolate (k m f K : ℝ) (chosen : K ≤ min k (m+f)) :
    (11451*K+3388*m)/20000 ≤ price k m f := by
  unfold price
  linarith [le_min_iff.mp chosen]

theorem unary_convex (k m L : ℝ) (hm : 0 ≤ m) (base : (2:ℝ)^L = 3) :
    min k (m*L/4) ≤ (11451*k+3388*m)/20000 := by
  have h : (2:ℝ)^(L*8549) < (2:ℝ)^(13552:ℝ) := by
    rw [Real.rpow_mul (by norm_num),base,Real.rpow_ofNat,Real.rpow_ofNat]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).mpr powers.2.2.1
  have e : L*8549 < 13552 := lt_of_not_ge fun he => h.not_ge (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
  rw [min_le_iff]
  by_cases t : 8549*k ≤ 3388*m
  · left; linarith
  right; linarith [mul_le_mul_of_nonneg_left e.le hm]

theorem dual_line (s D r : ℝ) :
    price (3*s-D) s 0 = (31581*s-8371*D)/20000 ∧
    price (2*s-r) s 0 = (23210*s-8371*r)/20000 := by
  unfold price
  constructor <;> ring

theorem dispatch (s r : ℝ) :
    min r ((23210*s-8371*r)/20000) ≤ 23210*s/28371 ∧ (23210:ℝ)/28371 < 2287/2766 ∧ (2287:ℝ)/2766 < 643/762 := by
  constructor
  · rw [min_le_iff]; by_cases h : 28371*r ≤ 23210*s <;> first | left; linarith | right; linarith
  norm_num

theorem crossing (c : ℝ) (hc : c < 28371/23210) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n s r : ℝ, s ≤ c*n →
      min r ((23210*s-8371*r)/20000) ≤ (1-ε)*n := by
  refine ⟨1-23210*c/28371,by linarith,fun n s r hs => (dispatch s r).1.trans ?_⟩
  linarith

def cycleRow {r : ℕ} (hr : 0 < r) (i : ℕ) : Fin r := ⟨i%r,Nat.mod_lt _ hr⟩

def chain {r : ℕ} (hr : 0 < r) (x : Cube r) : ℕ → Bit :=
  Nat.rec (motive := fun _ => Bit) 0
    (fun i prev => (prev + x (cycleRow hr i))*x (cycleRow hr (i+1)))

theorem tight_dispatch (j : ℕ) (pos : 0 < j) :
    let r := 23210*j
    let s := 28371*j
    let hr : 0 < r := by unfold r; omega
    (∀ x : Cube r, ∀ i < s, chain hr x (i+1) =
      (chain hr x i + x (cycleRow hr i))*x (cycleRow hr (i+1))) ∧
    Function.Injective (fun x : Cube r => fun i : Fin s => x (cycleRow hr i.val)) ∧
    Fintype.card (Cube r) = 2^r ∧ 28371*r = 23210*s ∧
    price (2*(s:ℝ)-r) s 0 = r := by
  intro r s hr
  refine ⟨fun _ _ _ => rfl,?_,by simp [Cube,Bit,ZMod.card],by unfold r s; omega,?_⟩
  · intro x y h
    funext i
    have hi : i.val < s := by unfold s; have := i.isLt; unfold r at this; omega
    have e : cycleRow hr i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simpa only [e] using congrFun h ⟨i.val,hi⟩
  unfold price s r
  push_cast
  ring

end
end RhoFloor.Track114
