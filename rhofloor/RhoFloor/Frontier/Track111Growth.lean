module
public import RhoFloor.Frontier.Track111Recursion

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

/-- Split off the sole term of order M/d from the two charged lookups.
J is a ceiling, hence J L ≤ B+L. -/
theorem lookup_split (A B v J L k h d : ℕ) (packet : J*L ≤ B+L) :
    L*(2*lookupG A B v J L k + extra h d v k) ≤
      2*k*A*B + L*(2*lookupX A B k + extra h d v k + 2*(v+J*L*2^L+k*A)) := by
  unfold lookupG lookupX
  linarith [Nat.mul_le_mul_left (2*k*A) packet]

theorem packet_scale {A B k h d L s M : ℕ} (len : d ≤ 10*L)
    (mass : M = h*A*B) (upper : M ≤ 16*s*d) {R : ℕ} (rate : R*k ≤ h) :
    R*(2*k*A*B) ≤ 320*s*L := by
  calc
    _ = 2*(R*k)*A*B := by ring
    _ ≤ 2*h*A*B := by gcongr
    _ = 2*M := by rw [mass]; ring
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left s len]

def LittlePrice (cost budget : ℕ → ℕ) : Prop :=
  ∀ K : ℕ, ∀ᶠ n in atTop, K*cost n ≤ budget n

theorem exponential_slack (cost bill : ℕ → ℕ) {p b C : ℝ} (gap : p < b)
    (k : ℕ) (pos : 0 < C)
    (poly : ∀ᶠ d in atTop, (cost d:ℝ) ≤ C*(d:ℝ)^k*(2:ℝ)^(p*d))
    (lower : ∀ᶠ d : ℕ in atTop, (2:ℝ)^(b*d) ≤ bill d) :
    LittlePrice cost bill := by
  intro K
  filter_upwards [poly,lower,poly_absorb ((K+1:ℝ)*C) (by positivity) k
    (sub_pos.mpr gap)] with d a h c
  have e : (K:ℝ)*cost d ≤ bill d := by
    calc
      _ ≤ (K+1:ℝ)*(C*(d:ℝ)^k*2^(p*d)) := by gcongr; linarith
      _ = (K+1:ℝ)*C*(d:ℝ)^k*2^(p*d) := by ring
      _ ≤ (2:ℝ)^((b-p)*d)*2^(p*d) := mul_le_mul_of_nonneg_right c (by positivity)
      _ = (2:ℝ)^(b*d) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ _ := h
  exact_mod_cast e

def remainder (A B v J L k h d : ℕ) :=
  2*lookupX A B k + extra h d v k + 2*(v+J*L*2^L+k*A)

theorem lookup_little (A B v J L k h s : ℕ → ℕ)
    (cap : ∀ᶠ d in atTop, h d*A d*B d ≤ 16*s d*d)
    (length : ∀ᶠ d in atTop, d ≤ 10*L d)
    (rounding : ∀ᶠ d in atTop, J d*L d ≤ B d+L d)
    (shrinks : LittlePrice k h)
    (sub : LittlePrice (fun d => remainder (A d) (B d) (v d) (J d) (L d) (k d) (h d) d) s) :
    LittlePrice (fun d => 2*lookupG (A d) (B d) (v d) (J d) (L d) (k d) +
      extra (h d) d (v d) (k d)) s := by
  intro K
  filter_upwards [cap,length,rounding,shrinks (640*K),sub (2*K),eventually_gt_atTop 0]
    with d mass len r rate other pos
  have e := packet_scale len rfl mass rate
  have a := lookup_split (A d) (B d) (v d) (J d) (L d) (k d) (h d) d r
  unfold remainder at other
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 320*L d by omega)
  linarith [Nat.mul_le_mul_left (320*K) a, Nat.mul_le_mul_left (160*L d) other]

theorem nonlinear_little (A B v J L k h N a : ℕ → ℕ) {C : ℝ} (pos : 0 < C) (m : ℕ)
    (poly : ∀ᶠ d in atTop,
      (remainder (A d) (B d) (v d) (J d) (L d) (k d) (h d) d : ℝ) ≤
      C*(d:ℝ)^m * (2:ℝ)^((3/4:ℝ)*d))
    (budget : ∀ᶠ d : ℕ in atTop, (2:ℝ)^((7/8:ℝ)*d) ≤ (↑(N d/a d : ℕ):ℝ)) :
    LittlePrice (fun d => 2*lookupX (A d) (B d) (k d)+extra (h d) d (v d) (k d))
      (fun d => N d/a d) := by
  intro K
  have o := exponential_slack
    (fun d => remainder (A d) (B d) (v d) (J d) (L d) (k d) (h d) d)
    (fun d => N d/a d) (by norm_num : (3/4:ℝ) < 7/8) m pos poly budget K
  filter_upwards [o] with d h₁
  exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans h₁

theorem eventual_separation (M price states : ℕ → ℕ) (T : ℕ)
    (positive : ∀ᶠ n in atTop, 0 < M n)
    (saving : ∀ᶠ n in atTop, 5*price n ≤ 4*M n)
    (fixed : LittlePrice states M) :
    ∀ᶠ n in atTop, T*states n < M n-price n := by
  filter_upwards [positive,saving,fixed (10*T)] with n p h w
  rw [mul_assoc] at w
  omega

end RhoFloor.Track111
