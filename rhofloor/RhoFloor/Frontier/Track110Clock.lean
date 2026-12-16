module
public import RhoFloor.Frontier.Track110Base

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

def bracket (u p : ℕ) : Prop :=
  (u-1)^2000*2^p < 100000000^2000 ∧ 100000000^2000 ≤ u^2000*2^p

theorem rounding : bracket 67245052 1145 ∧ bracket 74820215 837 := by
  unfold bracket
  decide +kernel

theorem powers :
    let q : ℕ := 100000000
    (67245052*(q+67245052))^2000 < 2^339*q^4000 ∧
    (74820215*(q^2+74820215*67245052))^2000 < 2^339*q^6000 ∧
    3^855 < 2^1356 ∧
    (61796628-1)^625*2^434 < q^625 ∧ q^625 ≤ 61796628^625*2^434 ∧
    61796628*(q+61796628) < q^2 := by decide +kernel

def price (k m f : ℝ) := (837*k + 308*(m+f) + 339*m)/2000

theorem forced_move (k m f k' m' f' : ℝ) (hk : k' ≤ k) (hm : m' ≤ m)
    (hf : m'+f' ≤ m+f) : price k' m' f' ≤ price k m f := by unfold price; linarith

theorem split_prices (k m f : ℝ) :
    price k m f - price (k-3) (m-1) f = (2*837+1145+339)/2000 ∧
    price k m f - price (k-1) (m-1) (f+1) = (837+339)/2000 ∧
    price k m f - price (k-2) (m-1) (f+1) = (2*837+339)/2000 := by
  unfold price
  constructor
  · ring
  constructor <;> ring

theorem support_choice (k m f t d : ℕ) (width : d ≤ 2*m) (rank : t ≤ d) :
    min k (min t (d-t+2*f)) ≤ min k (m+f) := by omega

theorem interpolate (k m f K : ℝ) (chosen : K ≤ min k (m+f)) :
    (1145*K+339*m)/2000 ≤ price k m f := by
  unfold price
  linarith [le_min_iff.mp chosen]

theorem unary_convex (k m L : ℝ) (hm : 0 ≤ m) (base : (2:ℝ)^L = 3) :
    min k (m*L/4) ≤ (1145*k+339*m)/2000 := by
  have h : (2:ℝ)^(L*855) < (2:ℝ)^(1356:ℝ) := by
    rw [Real.rpow_mul (by norm_num),base,Real.rpow_ofNat,Real.rpow_ofNat]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).mpr powers.2.2.1
  have e : L*855 < 1356 := lt_of_not_ge fun he => h.not_ge (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
  rw [min_le_iff]
  by_cases t : 855*k ≤ 339*m
  · left; linarith
  right; linarith [mul_le_mul_of_nonneg_left e.le hm]

theorem dual_line (s D r : ℝ) :
    price (3*s-D) s 0 = (3158*s-837*D)/2000 ∧
    price (2*s-r) s 0 = (2321*s-837*r)/2000 := by
  unfold price
  constructor <;> ring

theorem dispatch (s r : ℝ) :
    min r ((2321*s-837*r)/2000) ≤ 2321*s/2837 ∧ (2321:ℝ)/2837 < 2287/2766 ∧ (2287:ℝ)/2766 < 643/762 := by
  constructor
  · rw [min_le_iff]; by_cases h : 2837*r ≤ 2321*s <;> first | left; linarith | right; linarith
  norm_num

theorem crossing (c : ℝ) (hc : c < 2837/2321) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n s r : ℝ, s ≤ c*n →
      min r ((2321*s-837*r)/2000) ≤ (1-ε)*n := by
  refine ⟨1-2321*c/2837,by linarith,fun n s r hs => (dispatch s r).1.trans ?_⟩
  linarith

def cycleRow {r : ℕ} (hr : 0 < r) (i : ℕ) : Fin r := ⟨i%r,Nat.mod_lt _ hr⟩

def chain {r : ℕ} (hr : 0 < r) (x : Cube r) : ℕ → Bit :=
  Nat.rec (motive := fun _ => Bit) 0
    (fun i prev => (prev + x (cycleRow hr i))*x (cycleRow hr (i+1)))

theorem tight_dispatch (j : ℕ) (pos : 0 < j) :
    let r := 2321*j
    let s := 2837*j
    let hr : 0 < r := by unfold r; omega
    (∀ x : Cube r, ∀ i < s, chain hr x (i+1) =
      (chain hr x i + x (cycleRow hr i))*x (cycleRow hr (i+1))) ∧
    Function.Injective (fun x : Cube r => fun i : Fin s => x (cycleRow hr i.val)) ∧
    Fintype.card (Cube r) = 2^r ∧ 2837*r = 2321*s ∧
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
end RhoFloor.Track110
