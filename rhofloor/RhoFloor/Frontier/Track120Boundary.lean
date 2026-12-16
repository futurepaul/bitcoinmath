module
public import RhoFloor.Frontier.Track120Cuts
public import RhoFloor.Frontier.Track120Weights

@[expose] public section
namespace RhoFloor.Track120
open Track113 Finset

abbrev Mat := Bool → Bool → ℚ

theorem rank_one (M : Mat) (nn : ∀ i j, 0 ≤ M i j)
    (minor : M false false * M true true = M false true * M true false)
    (p q : Bool) (pivot : 0 < M p q) :
    ∃ a b : Bool → ℚ, (∀ i, 0 ≤ a i ∧ 0 ≤ b i) ∧ ∀ i j, M i j = a i * b j := by
  refine ⟨fun i => M i q,fun j => M p j / M p q,
    fun i => ⟨nn _ _,div_nonneg (nn _ _) pivot.le⟩,fun i j => ?_⟩
  rw [← mul_div_assoc,eq_div_iff pivot.ne']
  cases i <;> cases j <;> cases p <;> cases q <;> first | rfl | ring1 | nlinarith

def joinTip (G : Bool → ℚ) (M : Mat) (R : Bool → ℚ) :=
  overBit fun i => overBit fun j => G i * M i j * R j

theorem absorb_rank_one (G R a b : Bool → ℚ) :
    joinTip G (fun i j => a i*b j) R =
      overBit (fun i => G i*a i) * overBit (fun j => b j*R j) := by
  simp only [joinTip,overBit]; ring

theorem opposite_zero (G R : Bool → ℚ) (M : Mat)
    (g : ∀ i, 0 ≤ G i) (r : ∀ i, 0 ≤ R i) (m : ∀ i j, 0 ≤ M i j)
    (off : joinTip G M R = 0) (i j : Bool) (pos : 0 < M i j) (out : 0 < R j) :
    G i = 0 := by
  have n (a b) := mul_nonneg (mul_nonneg (g a) (m a b)) (r b)
  by_contra ne
  have gt := mul_pos (mul_pos (lt_of_le_of_ne (g i) (Ne.symm ne)) pos) out
  unfold joinTip overBit at off
  cases i <;> cases j <;> linarith [n false false,n false true,n true false,n true true]

-- Fix i,j,d first. The replacement scalar must work simultaneously for every
-- promised majority input, not just on its support.
theorem rational_transfer {X : Type} (G : X → Bool → ℚ) (R : Bool → ℚ) (on off : Mat)
    (g : ∀ x i, 0 ≤ G x i) (r : ∀ i, 0 ≤ R i)
    (m : ∀ i j, 0 ≤ on i j) (n : ∀ i j, 0 ≤ off i j)
    (columns : ∀ j, ∃ i, 0 < off i j) (zeros : ∀ x, joinTip (G x) off R = 0) :
    ∃ q : ℚ, 0 ≤ q ∧ ∀ x, joinTip (G x) on R = overBit (G x) * q := by
  by_cases empty : ∀ j, R j = 0
  · exact ⟨0,le_rfl,fun x => by simp [joinTip,overBit,empty]⟩
  push Not at empty
  obtain ⟨j,h⟩ := empty
  obtain ⟨i,p⟩ := columns j
  have kill (x : X) := opposite_zero (G x) R off (g x) r n (zeros x) i j p
    (lt_of_le_of_ne (r j) (Ne.symm h))
  refine ⟨overBit (fun w => on (!i) w * R w),add_nonneg (mul_nonneg (m ..) (r _))
    (mul_nonneg (m ..) (r _)),fun x => ?_⟩
  cases i <;> simp [joinTip,overBit,kill,mul_add,mul_assoc]

theorem nonsingular_columns (M : Mat) (nn : ∀ i j, 0 ≤ M i j)
    (ne : M false false * M true true ≠ M false true * M true false)
    (j : Bool) : ∃ i, 0 < M i j := by
  by_contra! h
  have z (i) := le_antisymm (h i) (nn i j)
  cases j <;> simp [z] at ne

-- Prefix lists are ordered from the center outwards. A foreign inner site
-- becomes a tip by removing its own arm's majority tip.
abbrev Color := Fin 5

def light (a b c d : Color) :=
  (a != b || b != c) && (a != b || b != d) && (a != c || c != d) && (b != c || c != d)

def dropOK (a b c d e : Color) :=
  light a c d e || light a b c e || light a b c d ||
  (b == c && c == d && d == e && a != b) ||
  (a == b && b == d && d == e && c != b) ||
  (a == c && c == d && d == e && b != a) ||
  (a == b && b == c && c == e && d != a) ||
  (a == b && b == c && c == d && e != a)

theorem five_colors : ∀ a b c d e : Color, (a = b ∧ b = c ∧ c = d ∧ d = e) ∨
    dropOK a b c d e := by decide +kernel

-- The first deletion exposes a boundary wire. Only the second deletion
-- disconnects a wire, and only at the vertex incident to the foreign site.
def afterForeign (armLength : ℕ) :=
  (if armLength = 1 then 2 else 3, if armLength = 2 then 2 else 3)

theorem shortened_double : afterForeign 1 = (2,3) ∧ afterForeign 2 = (3,2) ∧
    3 + 2 - 2 = 3 := by decide

theorem incidence_witness :
    let a := false
    let b := true
    let arms := ([a,a],[a,b],[a])
    let first := (arms.1,arms.2.1,arms.2.2.dropLast)
    let final := (first.1,first.2.1.dropLast,first.2.2)
    final = ([a,a],[a],[]) ∧
    afterForeign first.2.1.length = (3,2) ∧
    (arms.1.dropLast,arms.2.1.dropLast,arms.2.2) = ([a],[a],[a]) := by decide +kernel

def MixedCut (need wires : ℕ) :=
  ∃ (X : Type) (f : X → ℕ) (s : X → Prop) (l : X → X → X)
    (a : Fin need → X) (R : Fin (2^wires) → X → Prop), Fool f s l a ∧
    (∀ x, s x → f x = 1 → ∃ j, R j x) ∧
    ∀ j x y, R j x → R j y → s (l x y) → f (l x y) ≠ 0

theorem mixed_cut {need wires} (h : MixedCut need wires) : need ≤ 2^wires := by
  obtain ⟨X,f,s,l,a,R,w,cover,rect⟩ := h
  simpa using fool_count w R cover rect

theorem mixed_chains : ¬MixedCut 4 1 ∧ ¬MixedCut 6 2 ∧ ¬MixedCut 8 2 ∧ ¬MixedCut 9 3 :=
  ⟨fun h => (by decide : ¬4 ≤ 2^1) (mixed_cut h),fun h => (by decide : ¬6 ≤ 2^2) (mixed_cut h),
   fun h => (by decide : ¬8 ≤ 2^2) (mixed_cut h),fun h => (by decide : ¬9 ≤ 2^3) (mixed_cut h)⟩

theorem power_floor (t r e : ℕ) (ports : 2*e+4*t = 3*(4*t+r))
    (inc : Fin r → ℕ) (twice : ∑ i, inc i = 8*t)
    (high : ∀ i, 5 ≤ inc i → RatCycle ∨ MixedCut 9 3) :
    17*t ≤ volume (4*t+r) e (4*t) := by
  have small (i : Fin r) : inc i ≤ 4 := by
    by_contra! h
    exact no_rational_cycle ((high i h).resolve_right mixed_chains.2.2.2)
  have s := sum_le_sum (s := univ) (fun i _ => small i)
  rw [twice,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at s
  unfold volume
  omega

def PowerPrice (t v : ℕ) (rat : Bool) :=
  ∃ r e : ℕ, 2*e+4*t = 3*(4*t+r) ∧ volume (4*t+r) e (4*t) ≤ v ∧
    (rat → ∃ inc : Fin r → ℕ, (∑ i, inc i) = 8*t ∧ ∀ i, 5 ≤ inc i → RatCycle ∨ MixedCut 9 3)

theorem power_minima (t : ℕ) (realPrices rationalPrices unitPrices : Set ℕ)
    (upper : 12*t ∈ realPrices) (unit : 17*t ∈ unitPrices)
    (incl : unitPrices ⊆ rationalPrices)
    (realReduction : ∀ v ∈ realPrices, PowerPrice t v false)
    (rationalReduction : ∀ v ∈ rationalPrices, PowerPrice t v true) :
    IsLeast realPrices (12*t) ∧ IsLeast rationalPrices (17*t) ∧ IsLeast unitPrices (17*t) := by
  have lower : ∀ v ∈ rationalPrices, 17*t ≤ v := by
    intro v hv
    obtain ⟨r,e,ports,h,a⟩ := rationalReduction v hv
    obtain ⟨inc,twice,cap⟩ := a rfl
    exact (power_floor t r e ports inc twice cap).trans h
  refine ⟨⟨upper,fun v hv => ?_⟩,⟨incl unit,fun _ => lower _⟩,⟨unit,fun v hv => lower v (incl hv)⟩⟩
  obtain ⟨r,e,ports,h,_⟩ := realReduction v hv
  unfold volume at h; omega

end RhoFloor.Track120
