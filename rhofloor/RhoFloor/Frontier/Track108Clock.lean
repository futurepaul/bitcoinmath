module
public import RhoFloor.Frontier.Track108Base

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

def bracket (u p : ℕ) : Prop :=
  (u-1)^2000*2^p < 10000000^2000 ∧ 10000000^2000 ≤ u^2000*2^p

theorem rounding : bracket 6935155 1056 ∧ bracket 7668414 766 ∧
    bracket 6155723 1400 ∧ bracket 7071068 1000 := by
  unfold bracket
  decide +kernel

theorem powers :
    let q : ℕ := 10000000
    (6935155*(q+6935155))^2000 < 2^465*q^4000 ∧
    (7668414*(q^2+7668414*6935155))^2000 < 2^465*q^6000 ∧
    (2*(q+7071068))^1000 < 2^1772*q^1000 ∧
    6155723*(q+6155723) < q^2 := by decide +kernel

def price (k m f : ℝ) := (766*k + 290*(m+f) + 465*m)/2000

theorem forced_move (k m f k' m' f' : ℝ) (hk : k' ≤ k) (hm : m' ≤ m)
    (hf : m'+f' ≤ m+f) : price k' m' f' ≤ price k m f := by unfold price; linarith

theorem split_prices (k m f : ℝ) :
    price k m f - price (k-3) (m-1) f = (2*766+1056+465)/2000 ∧
    price k m f - price (k-1) (m-1) (f+1) = (766+465)/2000 ∧
    price k m f - price (k-2) (m-1) (f+1) = (2*766+465)/2000 := by
  unfold price
  constructor
  · ring
  constructor <;> ring

theorem support_choice (k m f t d : ℕ) (width : d ≤ 2*m) (rank : t ≤ d) :
    min k (min t (d-t+2*f)) ≤ min k (m+f) := by omega

theorem interpolate (k m f K : ℝ) (chosen : K ≤ min k (m+f)) :
    (1056*K+465*m)/2000 ≤ price k m f := by
  unfold price
  linarith [le_min_iff.mp chosen]

theorem unary_convex (k m : ℝ) (hm : 0 ≤ m) :
    min k (k/10+443*m/1000) ≤ (1056*k+465*m)/2000 := by
  rw [min_le_iff]
  by_cases h : 900*k ≤ 443*m
  · left; linarith
  right; linarith

theorem dual_line (s D r : ℝ) :
    price (3*s-D) s 0 = (3053*s-766*D)/2000 ∧
    price (2*s-r) s 0 = (2287*s-766*r)/2000 := by
  unfold price
  constructor <;> ring

theorem dispatch (s r : ℝ) :
    min r ((2287*s-766*r)/2000) ≤ 2287*s/2766 ∧ (2287:ℝ)/2766 < 643/762 := by
  constructor
  · rw [min_le_iff]; by_cases h : 2766*r ≤ 2287*s <;> first | left; linarith | right; linarith
  norm_num

theorem crossing (c : ℝ) (hc : c < 2766/2287) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n s r : ℝ, s ≤ c*n →
      min r ((2287*s-766*r)/2000) ≤ (1-ε)*n := by
  refine ⟨1-2287*c/2766,by linarith,fun n s r hs => (dispatch s r).1.trans ?_⟩
  linarith

def cycleRow {r : ℕ} (hr : 0 < r) (i : ℕ) : Fin r := ⟨i%r,Nat.mod_lt _ hr⟩

def chain {r : ℕ} (hr : 0 < r) (x : Cube r) : ℕ → Bit :=
  Nat.rec (motive := fun _ => Bit) 0
    (fun i prev => (prev + x (cycleRow hr i))*x (cycleRow hr (i+1)))

theorem tight_dispatch (j : ℕ) (pos : 0 < j) :
    let r := 2287*j
    let s := 2766*j
    let hr : 0 < r := by unfold r; omega
    (∀ x : Cube r, ∀ i < s, chain hr x (i+1) =
      (chain hr x i + x (cycleRow hr i))*x (cycleRow hr (i+1))) ∧
    Function.Injective (fun x : Cube r => fun i : Fin s => x (cycleRow hr i.val)) ∧
    Fintype.card (Cube r) = 2^r ∧ 2766*r = 2287*s ∧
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
end RhoFloor.Track108
