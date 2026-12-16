module
public import RhoFloor.Frontier.Track105Degree
public import RhoFloor.Frontier.Track105Terminal
public import RhoFloor.Frontier.Track105Tensor
-- Directional predicate and cubic example adapted from Track 102.
@[expose] public section
namespace RhoFloor.Track105
open Finset Module
variable {V : Type} [AddCommGroup V] [Module Bit V]

def Star (r : ℕ) (f : V → Bit) : Prop :=
  ∀ v : V, v ≠ 0 → ∀ (x : V) (W : Submodule Bit V), r ≤ finrank Bit W →
    ∀ (L : Dual Bit V) (c : Bit), ∃ u ∈ W, derivBit f v (x+u) ≠ L u + c

def cubic (x : Port) : Bit := x.1*x.2.1*x.2.2
theorem cubic_star : Star 3 cubic := by
  intro v ne x W dim L c
  have eq : W = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm W.finrank_le (by simpa [Port,finrank_prod] using dim))
  subst W
  by_contra! h
  have e (z : Port) : derivBit cubic v z = L (z-x)+c := by
    simpa using h (z-x) Submodule.mem_top
  have cross (u w : Port) : derivBit cubic v (u+w) - derivBit cubic v u -
      derivBit cubic v w + derivBit cubic v 0 = 0 := by
    simp only [e,map_sub,map_add,map_zero]
    abel
  let a : Port := (1,0,0)
  let b : Port := (0,1,0)
  let d : Port := (0,0,1)
  have test : ∀ z : Port,
      (derivBit cubic z (a+b)-derivBit cubic z a-derivBit cubic z b+derivBit cubic z 0 = 0) →
      (derivBit cubic z (a+d)-derivBit cubic z a-derivBit cubic z d+derivBit cubic z 0 = 0) →
      (derivBit cubic z (b+d)-derivBit cubic z b-derivBit cubic z d+derivBit cubic z 0 = 0) →
      z = 0 := by unfold a b d; decide
  exact ne (test v (cross _ _) (cross _ _) (cross _ _))

theorem adaptive_witness :
    Star 3 cubic ∧ (∃ (Z : Port → Bit) (Q : Bit → Port → Bit),
      quadratic Z ∧ (∀ b, quadratic (Q b)) ∧ ∀ x, cubic x = Q (Z x) x) := by
  refine ⟨cubic_star, fun x => x.1*x.2.1, fun b x => b*x.2.2, ?_, ?_, fun _ => rfl⟩
  · intro a b x y
    simp only [Prod.fst_add,Prod.snd_add]
    ring
  intro c a b x y
  simp only [Prod.snd_add]
  ring

theorem adaptive_layout {h : ℕ} (Z : V → Cube h) (A : Cube h → V → Bit)
    (U W : Cube h → Bit) (fixed : ∀ z, quadratic (A z)) :
    ∃ Q : Cube h → V → Bit, (∀ z, quadratic (Q z)) ∧
      ∀ x, A (Z x) x * U (Z x) * W (Z x) = Q (Z x) x := by
  refine ⟨fun z x => A z x * U z * W z, ?_,fun _ => rfl⟩
  intro z a b x y
  dsimp
  linear_combination (U z * W z) * fixed z a b x y

theorem all_shifts {C A T : Type} [DecidableEq C] [DecidableEq T]
    (pool failed : Finset C) (tests : Finset A) (q : C → A → T)
    (target : A → T) (m : A → ℕ) (word : C → V → Bit) (r : ℕ)
    (point : ∀ a ∈ tests, #{c ∈ pool \ failed | q c a = target a} ≤ m a)
    (small : failed.card + ∑ a ∈ tests, m a < pool.card)
    (covers : ∀ v : V, v ≠ 0 → ∀ (x : V) (W : Submodule Bit V), r ≤ finrank Bit W →
      ∀ (L : Dual Bit V) (b : Bit), ∃ a ∈ tests, ∀ c ∈ pool,
        (∀ u ∈ W, derivBit (word c) v (x+u) = L u + b) → q c a = target a) :
    ∃ c ∈ pool, Star r (word c) := by
  obtain ⟨c,hc,_,ok⟩ := simultaneous_avoidance pool failed tests q target m point small
  refine ⟨c,hc,?_⟩
  intro v hv x W dim L b
  obtain ⟨a,ha,e⟩ := covers v hv x W dim L b
  by_contra! h
  exact ok a ha (e c hc h)

theorem endpoint_isolation : ∀ x y u v : Bit,
    x*(1+y) = 1 → x*u+y*v = u := by unfold Bit; decide

variable {E : Type} [AddCommGroup E] [Module Bit E]

theorem residual_character (Z : V → E) (Q : V → Bit) (hZ : Quad Z)
    (hQ : quadratic Q) (φ : Dual Bit E) :
    quadratic (fun x => Q x + φ (Z x)) := by
  obtain ⟨B,h⟩ := hZ
  have pair (a b x : V) :
      φ (Z (x+a+b)) - φ (Z (x+a)) - φ (Z (x+b)) + φ (Z x) = φ (B a b) := by
    have i := congrArg φ (h (x+a) b)
    have j := congrArg φ (h x b)
    simp only [map_add,map_sub,LinearMap.add_apply] at i j
    linear_combination i - j
  intro a b x y
  dsimp
  linear_combination hQ a b x y + pair a b x - pair a b y

open scoped Classical in
theorem lookup_count {X : Type} [Fintype X] [Fintype E] [Fintype (Dual Bit E)]
    (Z : X → E) (Q : E → X → Bit) :
    (∑ z, ∑ φ : Dual Bit E, signBit (φ z) * ∑ x, signBit (Q z x + φ (Z x))) =
      Fintype.card (Dual Bit E) * ∑ x, signBit (Q (Z x) x) := by
  have one (z : E) : (∑ φ : Dual Bit E, signBit (φ z) * ∑ x, signBit (Q z x + φ (Z x))) =
      ∑ x, if z = Z x then Fintype.card (Dual Bit E) * signBit (Q z x) else 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    have reorder (φ : Dual Bit E) : signBit (φ z) * signBit (Q z x + φ (Z x)) =
        signBit (Q z x) * (signBit (φ z)*signBit (φ (Z x))) := by rw [sign_sum,mul_left_comm]
    simp_rw [reorder,← mul_sum,fourier_indicator]
    split <;> ring
  simp_rw [one]
  rw [sum_comm]
  simp [mul_sum]

theorem paired_index {X : Type} [Fintype X] (h : ℕ) (Z W : X → Cube h)
    (P Q : Cube h → X → Bit) [Fintype (Dual Bit (Cube h × Cube h))] :
    (∑ z : Cube h × Cube h, ∑ φ : Dual Bit (Cube h × Cube h), signBit (φ z) *
      ∑ x, signBit (P z.1 x + Q z.2 x + φ (Z x,W x))) =
      Fintype.card (Dual Bit (Cube h × Cube h)) * ∑ x, signBit (P (Z x) x + Q (W x) x) :=
  lookup_count (fun x => (Z x,W x)) (fun z x => P z.1 x + Q z.2 x)

theorem lookup_cost (h : ℕ) :
    Fintype.card (Cube h × Cube h) = 2^(2*h) ∧
    Fintype.card ((Cube h × Cube h) × (Cube h × Cube h)) = 2^(4*h) := by
  simp [Cube,Bit,ZMod.card,← pow_add,show h+h = 2*h by omega,show 2*h+2*h = 4*h by omega]

theorem prefix_savings (h n r A k : ℕ) (bank : h*r ≤ A*n+r) (large : 8*k*A ≤ r)
    (size : 8*k ≤ n) (pos : 0 < r) : 4*h*k ≤ n := by
  apply Nat.le_of_mul_le_mul_right _ pos
  nlinarith [Nat.mul_le_mul_left (8*k) bank,Nat.mul_le_mul_right n large,
    Nat.mul_le_mul_right r size]
end RhoFloor.Track105
