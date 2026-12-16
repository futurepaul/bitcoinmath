module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

/-- Fourier coordinates after removing the trivial character. -/
theorem spectral_edges {I : Type} [Fintype I] (x y eig : I → ℝ) {p q δ e : ℝ}
    (hp : (∑ i, x i ^ 2) ≤ p) (hq : (∑ i, y i ^ 2) ≤ q)
    (hd : 0 ≤ δ) (gap : ∀ i, |eig i| ≤ δ / 2)
    (diag : e - p*q = ∑ i, eig i * x i * y i) :
    e ≤ p*q + δ/2 * √(p*q) := by
  have hp' : 0 ≤ p := (sum_nonneg fun i _ => sq_nonneg (x i)).trans hp
  rw [← sub_le_iff_le_add', diag]
  calc
    _ ≤ ∑ i, δ/2 * (|x i| * |y i|) := by
      apply sum_le_sum
      intro i _
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (gap i) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sqrt_mul hp']
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
      simp only [sq_abs]
      exact mul_le_mul (sqrt_le_sqrt hp) (sqrt_le_sqrt hq) (sqrt_nonneg _) (sqrt_nonneg _)

theorem density_threshold {e p q δ : ℝ} (he : 0 < e) (hd : 0 < δ)
    (_hp : 0 ≤ p) (hq : 0 ≤ q) (left : p*δ ≤ e) (right : q*δ ≤ e)
    (mix : e ≤ p*q + δ/2 * √(p*q)) :
    e ≤ (e/δ)^2 + e/2 ∧ δ^2/2 ≤ e := by
  have h : p*q ≤ (e/δ)^2 := by
    rw [sq]
    exact mul_le_mul ((le_div_iff₀ hd).2 left) ((le_div_iff₀ hd).2 right) hq (by positivity)
  have k := sqrt_le_sqrt h
  rw [sqrt_sq (by positivity : 0 ≤ e/δ)] at k
  have eq : δ/2 * (e/δ) = e/2 := by field_simp
  have m : e ≤ (e/δ)^2 + e/2 := by
    rw [← eq]
    exact mix.trans (add_le_add h (mul_le_mul_of_nonneg_left k (by positivity)))
  refine ⟨m, ?_⟩
  field_simp at m
  apply le_of_mul_le_mul_left _ he
  nlinarith

theorem absolute_strength :
    ((1:ℝ)/2^20)^2/4 = 1/2^42 ∧ 2 * (1/2^42 : ℝ) = ((1:ℝ)/2^20)^2/2 := by
  norm_num

abbrev Bit := ZMod 2

def edgeLabel {V I K : Type} (shift : I → V → V) (col : I → Module.Dual Bit (K → Bit))
    (z z' : V → K → Bit) (e : V × I) : Bit :=
  col e.2 (z e.1 + z' (shift e.2 e.1))

theorem edge_superposition {V I K : Type} (shift : I → V → V)
    (col : I → Module.Dual Bit (K → Bit)) (z z' : V → K → Bit) (e : V × I) :
    edgeLabel shift col z z' e = col e.2 (z e.1) + col e.2 (z' (shift e.2 e.1)) :=
  map_add _ _ _

theorem equal_fibers {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module Bit X] [Module Bit Y] (A : X →ₗ[Bit] Y) (onto : Function.Surjective A)
    (b c : Y) : Nonempty ({x // A x = b} ≃ {x // A x = c}) := by
  obtain ⟨z,hz⟩ := onto (c-b)
  refine ⟨⟨fun x => ⟨x.val+z, by rw [map_add,x.property,hz]; abel⟩,
    fun y => ⟨y.val-z, by rw [map_sub,y.property,hz]; abel⟩,?_,?_⟩⟩
  · intro x
    exact Subtype.ext (add_sub_cancel_right _ _)
  intro y
  exact Subtype.ext (sub_add_cancel _ _)

/-- A dependency on the selected rows induces two touched sets.
The incidence and mixing tests apply before conditioning on any path. -/
theorem uniform_projection {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module Bit X] [Module Bit Y] (A : X →ₗ[Bit] Y) {δ : ℝ} (hd : 0 < δ)
    (touch : ∀ φ : Module.Dual Bit Y, φ ≠ 0 → A.dualMap φ = 0 →
      ∃ e p q : ℝ, 0 < e ∧ e ≤ δ^2/4 ∧ 0 ≤ p ∧ 0 ≤ q ∧
        p*δ ≤ e ∧ q*δ ≤ e ∧ e ≤ p*q + δ/2 * √(p*q)) :
    Function.Surjective A ∧ ∀ b c : Y,
      Nat.card {x // A x = b} = Nat.card {x // A x = c} := by
  have onto : Function.Surjective A := by
    apply (LinearMap.dualMap_injective_iff (f := A)).mp
    intro f g h
    by_contra ne
    obtain ⟨e,p,q,he,small,hp,hq,l,r,m⟩ :=
      touch (f-g) (sub_ne_zero.mpr ne) (by rw [map_sub,h,sub_self])
    have high := (density_threshold he hd hp hq l r m).2
    nlinarith
  exact ⟨onto, fun b c => Nat.card_congr (equal_fibers A onto b c).some⟩

def lookupG (A B v J L k : ℕ) := 2*(A+B)+v+J*L*2^L+k*A*(J+1)
def lookupX (A B k : ℕ) := 2*(A+B)+k*A
def extra (h d v k : ℕ) := 2*h+d+(v+k)*h+v+3*k+1

theorem lookup_price (A B v J L k h d : ℕ) (p : 1 ≤ J) :
    2*(2*(A+B)+v+J*L*2^L+k*(A*(J-1)+A+(A-1))) + extra h d v k ≤
      2*lookupG A B v J L k + extra h d v k ∧
    2*(2*(A+B)+k*A) + extra h d v k = 2*lookupX A B k + extra h d v k := by
  refine ⟨?_,rfl⟩
  unfold lookupG
  rw [mul_assoc k A (J+1)]
  have hA : A*(J-1)+A+(A-1) ≤ A*(J+1) := by
    rw [Nat.mul_sub, Nat.mul_add, mul_one]
    have := Nat.mul_le_mul_left A p
    omega
  have := Nat.mul_le_mul_left k hA
  omega

theorem label_dimension {h R k M : ℕ} (size : M = h*R) (rate : 4096*k ≤ h) :
    2*k*R ≤ M/2048 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2048)).mpr
  calc
    _ = 4096*k*R := by ring
    _ ≤ M := size ▸ Nat.mul_le_mul_right _ rate

/-- Separate the packet term from the lookup and the extra bill. -/
theorem vanishing_bill (head packet tail scale : ℕ → ℝ)
    (a : head =o[atTop] scale) (b : packet =o[atTop] scale) (c : tail =o[atTop] scale) :
    (fun i => 2 * (head i + packet i) + tail i) =o[atTop] scale := by
  exact ((a.add b).const_mul_left 2).add c

end RhoFloor.Track111
