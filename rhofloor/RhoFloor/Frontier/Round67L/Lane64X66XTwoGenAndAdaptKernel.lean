import Mathlib

/-!
# Round 67L-X · Seams 64X, 65X & 66X: Two-Generator Binary Codes, Guard-Charged Deletion,
Dense-Group Envelope Variance, Adaptive Full-Kernel Simulation, and `cert_or_sep`

Self-contained Lean 4.36.0 formalization of the algebraic, spectral, combinatorial, and
probabilistic-moment cores of Seams 64X, 65X, and 66X.
-/

namespace RhoFloor.Round67L.Lane64X66X

open Finset BigOperators

/-! ## §1 Truncated alternating-word algebra on two square-zero generators (`64X (16)`) -/

section AltAlgebra

/-- Basis words of the truncated alternating-word algebra of max length `a`:
`none` is the empty word `ε`, and `some (startY, len)` is the alternating word of length
`len.val + 1 ∈ {1, ..., a}` starting with `y` if `startY = true`, else `x`. -/
abbrev AltWord (a : ℕ) : Type := Option (Bool × Fin a)

/-- The last letter (`true` for `y`, `false` for `x`) of a nonempty alternating word. -/
def lastY {a : ℕ} (startY : Bool) (len : Fin a) : Bool :=
  Bool.xor startY (decide (len.val % 2 = 1))

/-- Concatenation of two alternating words, returning `none` if adjacent letters repeat
or total length exceeds `a`. -/
def mulWord {a : ℕ} : AltWord a → AltWord a → Option (AltWord a)
  | none, w => some w
  | w, none => some w
  | some (s1, l1), some (s2, l2) =>
      if h : lastY s1 l1 ≠ s2 ∧ l1.val + l2.val + 1 < a then
        some (some (s1, ⟨l1.val + l2.val + 1, h.2⟩))
      else
        none

lemma card_AltWord (a : ℕ) : Fintype.card (AltWord a) = 2 * a + 1 := by
  simp [AltWord]

lemma lastY_concat {a : ℕ} (s1 s2 : Bool) (l1 l2 : Fin a)
    (h1 : lastY s1 l1 ≠ s2) (h2 : l1.val + l2.val + 1 < a) :
    lastY s1 ⟨l1.val + l2.val + 1, h2⟩ = lastY s2 l2 := by
  unfold lastY at h1 ⊢
  dsimp only
  cases s1 <;> cases s2 <;> by_cases hl2 : l2.val % 2 = 1 <;> simp_all
  · have h : (l1.val + l2.val + 1) % 2 = 1 := by omega
    rw [h]
  · have h : (l1.val + l2.val + 1) % 2 = 0 := by omega
    rw [h]
  · have h : (l1.val + l2.val + 1) % 2 = 0 := by omega
    rw [h]
  · have h : (l1.val + l2.val + 1) % 2 = 1 := by omega
    rw [h]
  · have h : (l1.val + l2.val + 1) % 2 = 0 := by omega
    rw [h]
  · have h : (l1.val + l2.val + 1) % 2 = 1 := by omega
    rw [h]
  · have h : (l1.val + l2.val + 1) % 2 = 1 := by omega
    rw [h]
  · have h : (l1.val + l2.val + 1) % 2 = 0 := by omega
    rw [h]

lemma mulWord_none_left {a : ℕ} (w : AltWord a) : mulWord none w = some w := rfl

lemma mulWord_none_right {a : ℕ} (w : AltWord a) : mulWord w none = some w := by
  cases w <;> rfl

/-- Word multiplication is strictly associative as an option-valued magma operation. -/
theorem mulWord_assoc {a : ℕ} (u v w : AltWord a) :
    Option.bind (mulWord u v) (fun uv => mulWord uv w) =
      Option.bind (mulWord v w) (fun vw => mulWord u vw) := by
  cases u with
  | none =>
      simp only [mulWord_none_left, Option.bind_some]
      cases mulWord v w <;> rfl
  | some p1 =>
      rcases p1 with ⟨s1, l1⟩
      cases v with
      | none =>
          simp only [mulWord_none_right, mulWord_none_left, Option.bind_some]
      | some p2 =>
          rcases p2 with ⟨s2, l2⟩
          cases w with
          | none =>
              simp only [mulWord_none_right, Option.bind_some]
              cases mulWord (some (s1, l1)) (some (s2, l2)) <;> simp
          | some p3 =>
              rcases p3 with ⟨s3, l3⟩
              by_cases h12 : lastY s1 l1 ≠ s2 ∧ l1.val + l2.val + 1 < a
              · have hmul12 : mulWord (some (s1, l1)) (some (s2, l2)) =
                    some (some (s1, ⟨l1.val + l2.val + 1, h12.2⟩)) := by
                  simp [mulWord, h12]
                rw [hmul12, Option.bind_some]
                have hlast : lastY s1 ⟨l1.val + l2.val + 1, h12.2⟩ = lastY s2 l2 :=
                  lastY_concat s1 s2 l1 l2 h12.1 h12.2
                by_cases h23 : lastY s2 l2 ≠ s3 ∧ l2.val + l3.val + 1 < a
                · have hmul23 : mulWord (some (s2, l2)) (some (s3, l3)) =
                      some (some (s2, ⟨l2.val + l3.val + 1, h23.2⟩)) := by
                    simp [mulWord, h23]
                  rw [hmul23, Option.bind_some]
                  by_cases htot : l1.val + l2.val + 1 + l3.val + 1 < a
                  · have hL : lastY s1 ⟨l1.val + l2.val + 1, h12.2⟩ ≠ s3 ∧
                        (l1.val + l2.val + 1) + l3.val + 1 < a := ⟨by rw [hlast]; exact h23.1, htot⟩
                    have hR : lastY s1 l1 ≠ s2 ∧ l1.val + (l2.val + l3.val + 1) + 1 < a :=
                      ⟨h12.1, by omega⟩
                    have hLHS : mulWord (some (s1, ⟨l1.val + l2.val + 1, h12.2⟩)) (some (s3, l3)) =
                        some (some (s1, ⟨(l1.val + l2.val + 1) + l3.val + 1, hL.2⟩)) := by
                      simp [mulWord, hL]
                    have hRHS : mulWord (some (s1, l1)) (some (s2, ⟨l2.val + l3.val + 1, h23.2⟩)) =
                        some (some (s1, ⟨l1.val + (l2.val + l3.val + 1) + 1, hR.2⟩)) := by
                      simp [mulWord, hR]
                    rw [hLHS, hRHS]
                    congr 3; ext; simp; omega
                  · have hL : ¬ (lastY s1 ⟨l1.val + l2.val + 1, h12.2⟩ ≠ s3 ∧
                        (l1.val + l2.val + 1) + l3.val + 1 < a) := fun h => htot h.2
                    have hR : ¬ (lastY s1 l1 ≠ s2 ∧ l1.val + (l2.val + l3.val + 1) + 1 < a) :=
                      fun h => htot (by omega)
                    have hLHS : mulWord (some (s1, ⟨l1.val + l2.val + 1, h12.2⟩)) (some (s3, l3)) = none := by
                      simp [mulWord, hL]
                    have hRHS : mulWord (some (s1, l1)) (some (s2, ⟨l2.val + l3.val + 1, h23.2⟩)) = none := by
                      simp [mulWord, hR]
                    rw [hLHS, hRHS]
                · have hmul23 : mulWord (some (s2, l2)) (some (s3, l3)) = none := by
                    simp [mulWord, h23]
                  rw [hmul23, Option.bind_none]
                  have hL : ¬ (lastY s1 ⟨l1.val + l2.val + 1, h12.2⟩ ≠ s3 ∧
                      (l1.val + l2.val + 1) + l3.val + 1 < a) := by
                    intro h; apply h23
                    exact ⟨by rw [← hlast]; exact h.1, by omega⟩
                  simp [mulWord, hL]
              · have hmul12 : mulWord (some (s1, l1)) (some (s2, l2)) = none := by
                  simp [mulWord, h12]
                rw [hmul12, Option.bind_none]
                by_cases h23 : lastY s2 l2 ≠ s3 ∧ l2.val + l3.val + 1 < a
                · have hmul23 : mulWord (some (s2, l2)) (some (s3, l3)) =
                      some (some (s2, ⟨l2.val + l3.val + 1, h23.2⟩)) := by
                    simp [mulWord, h23]
                  rw [hmul23, Option.bind_some]
                  have hR : ¬ (lastY s1 l1 ≠ s2 ∧ l1.val + (l2.val + l3.val + 1) + 1 < a) := by
                    intro h; exact h12 ⟨h.1, by omega⟩
                  simp [mulWord, hR]
                · have hmul23 : mulWord (some (s2, l2)) (some (s3, l3)) = none := by
                    simp [mulWord, h23]
                  rw [hmul23, Option.bind_none]

/-- The truncated alternating-word algebra over a commutative ring `Q` of max length `a`. -/
@[ext]
structure AltAlg (Q : Type*) (a : ℕ) : Type _ where
  coeff : AltWord a → Q

namespace AltAlg

section Basic

variable {Q : Type*} {a : ℕ}

instance [DecidableEq Q] : DecidableEq (AltAlg Q a) := fun x y =>
  decidable_of_iff (x.coeff = y.coeff) ⟨fun h => AltAlg.ext h, fun h => by rw [h]⟩

instance [Fintype Q] : Fintype (AltAlg Q a) :=
  Fintype.ofEquiv (AltWord a → Q) ⟨AltAlg.mk, AltAlg.coeff, fun _ => rfl, fun _ => rfl⟩

lemma card_AltAlg [Fintype Q] : Fintype.card (AltAlg Q a) = Fintype.card Q ^ (2 * a + 1) := by
  have he : AltAlg Q a ≃ (AltWord a → Q) :=
    ⟨AltAlg.coeff, AltAlg.mk, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr he, Fintype.card_fun, card_AltWord]

end Basic

variable {Q : Type*} [CommRing Q] {a : ℕ}

instance : Zero (AltAlg Q a) := ⟨⟨0⟩⟩
instance : One (AltAlg Q a) := ⟨⟨fun w => if w = none then 1 else 0⟩⟩
instance : Add (AltAlg Q a) := ⟨fun f g => ⟨fun w => f.coeff w + g.coeff w⟩⟩
instance : Neg (AltAlg Q a) := ⟨fun f => ⟨fun w => -f.coeff w⟩⟩
instance : Sub (AltAlg Q a) := ⟨fun f g => ⟨fun w => f.coeff w - g.coeff w⟩⟩
instance : SMul Q (AltAlg Q a) := ⟨fun c f => ⟨fun w => c * f.coeff w⟩⟩

instance : Mul (AltAlg Q a) :=
  ⟨fun f g => ⟨fun w =>
    ∑ u : AltWord a, ∑ v : AltWord a, if mulWord u v = some w then f.coeff u * g.coeff v else 0⟩⟩

@[simp] lemma zero_coeff (w : AltWord a) : (0 : AltAlg Q a).coeff w = 0 := rfl
@[simp] lemma one_coeff (w : AltWord a) : (1 : AltAlg Q a).coeff w = if w = none then 1 else 0 := rfl
@[simp] lemma add_coeff (f g : AltAlg Q a) (w : AltWord a) :
    (f + g).coeff w = f.coeff w + g.coeff w := rfl
@[simp] lemma neg_coeff (f : AltAlg Q a) (w : AltWord a) : (-f).coeff w = -f.coeff w := rfl
@[simp] lemma sub_coeff (f g : AltAlg Q a) (w : AltWord a) :
    (f - g).coeff w = f.coeff w - g.coeff w := rfl
@[simp] lemma smul_coeff (c : Q) (f : AltAlg Q a) (w : AltWord a) :
    (c • f).coeff w = c * f.coeff w := rfl
@[simp] lemma mul_coeff (f g : AltAlg Q a) (w : AltWord a) :
    (f * g).coeff w =
      ∑ u : AltWord a, ∑ v : AltWord a, if mulWord u v = some w then f.coeff u * g.coeff v else 0 :=
  rfl

private lemma mul_assoc_aux (f g h : AltAlg Q a) (w : AltWord a) :
    ((f * g) * h).coeff w =
      ∑ u : AltWord a, ∑ v : AltWord a, ∑ z : AltWord a,
        if Option.bind (mulWord u v) (fun x => mulWord x z) = some w then
          f.coeff u * g.coeff v * h.coeff z
        else 0 := by
  simp only [mul_coeff]
  have h1 : ∀ x z : AltWord a,
      (if mulWord x z = some w then
          (∑ u : AltWord a, ∑ v : AltWord a,
            if mulWord u v = some x then f.coeff u * g.coeff v else 0) * h.coeff z
        else 0) =
      ∑ u : AltWord a, ∑ v : AltWord a,
        if mulWord x z = some w ∧ mulWord u v = some x then
          f.coeff u * g.coeff v * h.coeff z
        else 0 := by
    intro x z
    by_cases hxz : mulWord x z = some w
    · simp only [hxz, ↓reduceIte, true_and, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    · simp [hxz]
  simp_rw [h1]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  cases huv : mulWord u v with
  | none => simp
  | some x0 =>
      simp only [Option.bind_some]
      rw [Finset.sum_eq_single x0]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · simp

private lemma mul_assoc_aux_right (f g h : AltAlg Q a) (w : AltWord a) :
    (f * (g * h)).coeff w =
      ∑ u : AltWord a, ∑ v : AltWord a, ∑ z : AltWord a,
        if Option.bind (mulWord v z) (fun x => mulWord u x) = some w then
          f.coeff u * g.coeff v * h.coeff z
        else 0 := by
  simp only [mul_coeff]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : ∀ x : AltWord a,
      (if mulWord u x = some w then
          f.coeff u * (∑ v : AltWord a, ∑ z : AltWord a,
            if mulWord v z = some x then g.coeff v * h.coeff z else 0)
        else 0) =
      ∑ v : AltWord a, ∑ z : AltWord a,
        if mulWord u x = some w ∧ mulWord v z = some x then
          f.coeff u * g.coeff v * h.coeff z
        else 0 := by
    intro x
    by_cases hux : mulWord u x = some w
    · simp only [hux, ↓reduceIte, true_and, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    · simp [hux]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  cases hvz : mulWord v z with
  | none => simp
  | some x0 =>
      simp only [Option.bind_some]
      rw [Finset.sum_eq_single x0]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · simp

instance : Ring (AltAlg Q a) where
  add := (· + ·)
  add_assoc f g h := by ext w; simp [add_assoc]
  zero := 0
  zero_add f := by ext w; simp
  add_zero f := by ext w; simp
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg f g := by ext w; simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel f := by ext w; simp
  add_comm f g := by ext w; simp [add_comm]
  mul := (· * ·)
  left_distrib f g h := by
    ext w; simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  right_distrib f g h := by
    ext w; simp only [mul_coeff, add_coeff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  zero_mul f := by ext w; simp
  mul_zero f := by ext w; simp
  mul_assoc f g h := by
    ext w
    rw [mul_assoc_aux, mul_assoc_aux_right]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun z _ => ?_
    rw [mulWord_assoc]
  one := 1
  one_mul f := by
    ext w; simp only [mul_coeff, one_coeff]
    rw [Finset.sum_eq_single none]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single w]
      · simp [mulWord_none_left]
      · intro v _ hv; simp [mulWord_none_left, hv]
      · simp
    · intro u _ hu; simp [hu]
    · simp
  mul_one f := by
    ext w; simp only [mul_coeff, one_coeff]
    rw [Finset.sum_eq_single w]
    · rw [Finset.sum_eq_single none]
      · simp [mulWord_none_right]
      · intro v _ hv; simp [hv]
      · simp
    · intro u _ hu
      rw [Finset.sum_eq_single none]
      · simp [mulWord_none_right, hu]
      · intro v _ hv; simp [hv]
      · simp
    · simp

instance : Module Q (AltAlg Q a) where
  smul := (· • ·)
  one_smul f := by ext w; simp
  mul_smul c d f := by ext w; simp [mul_assoc]
  smul_zero c := by ext w; simp
  smul_add c f g := by ext w; simp [mul_add]
  add_smul c d f := by ext w; simp [add_mul]
  zero_smul f := by ext w; simp

/-- Basis element corresponding to a single alternating word `w`. -/
def basis (w : AltWord a) : AltAlg Q a :=
  ⟨fun u => if u = w then 1 else 0⟩

@[simp] lemma basis_coeff (w u : AltWord a) :
    (basis (Q := Q) w).coeff u = if u = w then 1 else 0 := rfl

lemma basis_mul_basis (u v : AltWord a) :
    (basis (Q := Q) u) * (basis (Q := Q) v) =
      match mulWord u v with
      | some w => basis w
      | none => 0 := by
  ext w
  simp only [mul_coeff, basis_coeff]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · cases h : mulWord u v with
      | none => simp
      | some w0 =>
          by_cases hw : w = w0
          · subst hw; simp
          · simp [hw, Ne.symm hw]
    · intro v' _ hv'; simp [hv']
    · simp
  · intro u' _ hu'; simp [hu']
  · simp

lemma smul_mul_assoc (c : Q) (f g : AltAlg Q a) : (c • f) * g = c • (f * g) := by
  ext w; simp only [mul_coeff, smul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

lemma mul_smul_comm (c : Q) (f g : AltAlg Q a) : f * (c • g) = c • (f * g) := by
  ext w; simp only [mul_coeff, smul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

instance : Algebra Q (AltAlg Q a) :=
  Algebra.ofModule (fun c f g => smul_mul_assoc c f g) (fun c f g => mul_smul_comm c f g)

/-- Generator `x` (alternating word of length 1 starting with `x`). -/
def genX {a : ℕ} (ha : 1 ≤ a) : AltAlg Q a := basis (some (false, ⟨0, ha⟩))

/-- Generator `y` (alternating word of length 1 starting with `y`). -/
def genY {a : ℕ} (ha : 1 ≤ a) : AltAlg Q a := basis (some (true, ⟨0, ha⟩))

/-- Sum generator `c = x + y` (`64X` Loop 5). -/
def genC {a : ℕ} (ha : 1 ≤ a) : AltAlg Q a := genX ha + genY ha

/-- Square-zero law: `x² = 0`. -/
theorem genX_sq (ha : 1 ≤ a) : (genX (Q := Q) ha) * (genX ha) = 0 := by
  unfold genX; rw [basis_mul_basis]; simp [mulWord, lastY]

/-- Square-zero law: `y² = 0`. -/
theorem genY_sq (ha : 1 ≤ a) : (genY (Q := Q) ha) * (genY ha) = 0 := by
  unfold genY; rw [basis_mul_basis]; simp [mulWord, lastY]

/-- Non-vanishing and non-commutativity of `xy` and `yx` for `a ≥ 2`. -/
theorem genX_mul_genY (ha : 2 ≤ a) :
    (genX (Q := Q) (a := a) (by omega)) * (genY (a := a) (by omega)) =
      basis (some (false, ⟨1, ha⟩)) := by
  have ha1 : 1 ≤ a := by omega
  unfold genX genY; rw [basis_mul_basis]
  have h : lastY false ⟨0, ha1⟩ ≠ true ∧ 0 + 0 + 1 < a := ⟨by simp [lastY], by omega⟩
  have hm : mulWord (some (false, ⟨0, ha1⟩)) (some (true, ⟨0, ha1⟩)) =
      some (some (false, ⟨1, ha⟩)) := by
    dsimp only [mulWord]; exact dite_eq_left h
  rw [hm]

theorem genY_mul_genX (ha : 2 ≤ a) :
    (genY (Q := Q) (a := a) (by omega)) * (genX (a := a) (by omega)) =
      basis (some (true, ⟨1, ha⟩)) := by
  have ha1 : 1 ≤ a := by omega
  unfold genX genY; rw [basis_mul_basis]
  have h : lastY true ⟨0, ha1⟩ ≠ false ∧ 0 + 0 + 1 < a := ⟨by simp [lastY], by omega⟩
  have hm : mulWord (some (true, ⟨0, ha1⟩)) (some (false, ⟨0, ha1⟩)) =
      some (some (true, ⟨1, ha⟩)) := by
    dsimp only [mulWord]; exact dite_eq_left h
  rw [hm]

theorem genX_mul_genY_ne_zero [Nontrivial Q] (ha : 2 ≤ a) :
    (genX (Q := Q) (a := a) (by omega)) * (genY (a := a) (by omega)) ≠ 0 := by
  rw [genX_mul_genY ha]
  intro h
  have := congrArg (fun f => f.coeff (some (false, ⟨1, ha⟩))) h
  simp at this

/-- Exact powers of `c = x + y`: for `1 ≤ j ≤ a`, `c^j` is the sum of the two alternating words
of length `j` (`64X` Loop 5). -/
theorem genC_pow_eq (ha : 1 ≤ a) :
    ∀ (j : ℕ) (hj1 : 1 ≤ j) (hja : j ≤ a),
      (genC (Q := Q) ha) ^ j =
        basis (some (false, ⟨j - 1, by omega⟩)) + basis (some (true, ⟨j - 1, by omega⟩)) := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ k ih =>
      intro _ hka
      cases k with
      | zero =>
          simp [genC, genX, genY]
      | succ m =>
          rw [pow_succ, ih (by omega) (by omega)]
          have hm : m < a := by omega
          have hm1 : m + 1 < a := by omega
          have hfx : (basis (Q := Q) (some (false, ⟨m, hm⟩))) * genX ha =
              if m % 2 = 1 then basis (some (false, ⟨m + 1, hm1⟩)) else 0 := by
            unfold genX; rw [basis_mul_basis]; simp only [mulWord, lastY]
            by_cases hpar : m % 2 = 1 <;> simp [hpar, hm1]
          have hfy : (basis (Q := Q) (some (false, ⟨m, hm⟩))) * genY ha =
              if m % 2 = 1 then 0 else basis (some (false, ⟨m + 1, hm1⟩)) := by
            unfold genY; rw [basis_mul_basis]; simp only [mulWord, lastY]
            by_cases hpar : m % 2 = 1 <;> simp [hpar, hm1]
          have htx : (basis (Q := Q) (some (true, ⟨m, hm⟩))) * genX ha =
              if m % 2 = 1 then 0 else basis (some (true, ⟨m + 1, hm1⟩)) := by
            unfold genX; rw [basis_mul_basis]; simp only [mulWord, lastY]
            by_cases hpar : m % 2 = 1 <;> simp [hpar, hm1]
          have hty : (basis (Q := Q) (some (true, ⟨m, hm⟩))) * genY ha =
              if m % 2 = 1 then basis (some (true, ⟨m + 1, hm1⟩)) else 0 := by
            unfold genY; rw [basis_mul_basis]; simp only [mulWord, lastY]
            by_cases hpar : m % 2 = 1 <;> simp [hpar, hm1]
          change (basis (some (false, ⟨m, hm⟩)) + basis (some (true, ⟨m, hm⟩))) *
              (genX ha + genY ha) = _
          rw [mul_add, add_mul, add_mul, hfx, hfy, htx, hty]
          by_cases hpar : m % 2 = 1
          · simp [hpar]
          · simp [hpar, add_comm]

/-- Truncation annihilates `c^{a+1} = 0`. -/
theorem genC_pow_succ_eq_zero (ha : 1 ≤ a) : (genC (Q := Q) ha) ^ (a + 1) = 0 := by
  rw [pow_succ, genC_pow_eq ha a ha (le_refl a)]
  have h1 : ∀ (s1 s2 : Bool),
      (basis (Q := Q) (some (s1, ⟨a - 1, by omega⟩))) *
        (basis (Q := Q) (some (s2, ⟨0, ha⟩))) = 0 := by
    intro s1 s2
    rw [basis_mul_basis]
    have hlen : ¬ (a - 1 + 0 + 1 < a) := by omega
    simp [mulWord, hlen]
  change (basis (some (false, ⟨a - 1, by omega⟩)) + basis (some (true, ⟨a - 1, by omega⟩))) *
      (basis (some (false, ⟨0, ha⟩)) + basis (some (true, ⟨0, ha⟩))) = 0
  rw [mul_add, add_mul, add_mul, h1, h1, h1, h1]; simp

/-- Embed `AltWord a` into `AltWord (a + 1)` by casting lengths. -/
def embedWord {a : ℕ} : AltWord a → AltWord (a + 1)
  | none => none
  | some (s, l) => some (s, l.castSucc)

lemma embedWord_injective {a : ℕ} : Function.Injective (embedWord (a := a)) := by
  intro u v h
  cases u with
  | none => cases v <;> simp [embedWord] at h ⊢
  | some p =>
      cases v with
      | none => simp [embedWord] at h
      | some q =>
          simp only [embedWord, Option.some.injEq, Prod.mk.injEq] at h
          exact congrArg some (Prod.ext h.1 (Fin.castSucc_injective a h.2))

lemma mulWord_embed_iff {a : ℕ} (u' v' w : AltWord a) :
    mulWord (embedWord u') (embedWord v') = some (embedWord w) ↔ mulWord u' v' = some w := by
  cases u' with
  | none =>
      simp only [embedWord, mulWord_none_left, Option.some.injEq]
      exact embedWord_injective.eq_iff
  | some p1 =>
      cases v' with
      | none =>
          change mulWord (embedWord (some p1)) none = some (embedWord w) ↔
            mulWord (some p1) none = some w
          rw [mulWord_none_right, mulWord_none_right, Option.some.injEq, Option.some.injEq]
          exact embedWord_injective.eq_iff
      | some p2 =>
          rcases p1 with ⟨s1, l1⟩; rcases p2 with ⟨s2, l2⟩
          by_cases h2 : lastY s1 l1 ≠ s2 ∧ l1.val + l2.val + 1 < a
          · have h1 : lastY s1 l1.castSucc ≠ s2 ∧ l1.castSucc.val + l2.castSucc.val + 1 < a + 1 :=
              ⟨h2.1, by simp; omega⟩
            have hm1 : mulWord (embedWord (some (s1, l1))) (embedWord (some (s2, l2))) =
                some (embedWord (some (s1, ⟨l1.val + l2.val + 1, h2.2⟩))) := by
              change mulWord (some (s1, l1.castSucc)) (some (s2, l2.castSucc)) = _
              dsimp only [mulWord]; rw [dite_eq_left h1]; rfl
            have hm2 : mulWord (some (s1, l1)) (some (s2, l2)) =
                some (some (s1, ⟨l1.val + l2.val + 1, h2.2⟩)) := by
              dsimp only [mulWord]; exact dite_eq_left h2
            rw [hm1, hm2, Option.some.injEq, Option.some.injEq]
            exact embedWord_injective.eq_iff
          · have hm2 : mulWord (some (s1, l1)) (some (s2, l2)) = none := by
              dsimp only [mulWord]; exact dite_eq_right h2
            rw [hm2]
            simp only [reduceCtorEq, iff_false]
            intro heq
            by_cases h1 : lastY s1 l1.castSucc ≠ s2 ∧ l1.castSucc.val + l2.castSucc.val + 1 < a + 1
            · have hm1 : mulWord (embedWord (some (s1, l1))) (embedWord (some (s2, l2))) =
                  some (some (s1, ⟨l1.castSucc.val + l2.castSucc.val + 1, h1.2⟩)) := by
                change mulWord (some (s1, l1.castSucc)) (some (s2, l2.castSucc)) = _
                dsimp only [mulWord]; exact dite_eq_left h1
              rw [hm1] at heq
              cases w with
              | none => simp [embedWord] at heq
              | some pw =>
                  simp only [embedWord, Option.some.injEq, Prod.mk.injEq] at heq
                  have hlt : l1.val + l2.val + 1 < a := by
                    have : l1.val + l2.val + 1 = pw.2.val := by
                      simpa using congrArg Fin.val heq.2
                    omega
                  exact h2 ⟨h1.1, hlt⟩
            · have hm1 : mulWord (embedWord (some (s1, l1))) (embedWord (some (s2, l2))) = none := by
                change mulWord (some (s1, l1.castSucc)) (some (s2, l2.castSucc)) = none
                dsimp only [mulWord]; exact dite_eq_right h1
              rw [hm1] at heq
              cases heq

lemma mulWord_eq_embed_exists {a : ℕ} (u v : AltWord (a + 1)) (w : AltWord a)
    (huv : mulWord u v = some (embedWord w)) :
    ∃ u' v' : AltWord a, u = embedWord u' ∧ v = embedWord v' := by
  cases u with
  | none =>
      rw [mulWord_none_left, Option.some.injEq] at huv
      exact ⟨none, w, rfl, huv⟩
  | some p1 =>
      cases v with
      | none =>
          rw [mulWord_none_right, Option.some.injEq] at huv
          exact ⟨w, none, huv, rfl⟩
      | some p2 =>
          rcases p1 with ⟨s1, l1⟩; rcases p2 with ⟨s2, l2⟩
          by_cases hcond : lastY s1 l1 ≠ s2 ∧ l1.val + l2.val + 1 < a + 1
          · have hm : mulWord (some (s1, l1)) (some (s2, l2)) =
                some (some (s1, ⟨l1.val + l2.val + 1, hcond.2⟩)) := by
              dsimp only [mulWord]; exact dite_eq_left hcond
            rw [hm] at huv
            cases w with
            | none => simp [embedWord] at huv
            | some pw =>
                simp only [embedWord, Option.some.injEq, Prod.mk.injEq] at huv
                have hval : l1.val + l2.val + 1 = pw.2.val := congrArg Fin.val huv.2
                have hlt1 : l1.val < a := by omega
                have hlt2 : l2.val < a := by omega
                exact ⟨some (s1, ⟨l1.val, hlt1⟩), some (s2, ⟨l2.val, hlt2⟩),
                  by simp [embedWord], by simp [embedWord]⟩
          · have hm : mulWord (some (s1, l1)) (some (s2, l2)) = none := by
              dsimp only [mulWord]; exact dite_eq_right hcond
            rw [hm] at huv; cases huv

/-- Truncation ring homomorphism `AltAlg Q (a + 1) →+* AltAlg Q a` (`64X` Loop 5). -/
def truncHom (Q : Type*) [CommRing Q] (a : ℕ) : AltAlg Q (a + 1) →+* AltAlg Q a where
  toFun f := ⟨fun w => f.coeff (embedWord w)⟩
  map_one' := by
    ext w; cases w <;> simp [embedWord]
  map_mul' f g := by
    ext w
    simp only [mul_coeff]
    have hsum1 :
        ∑ u : AltWord (a + 1),
          ∑ v : AltWord (a + 1),
            (if mulWord u v = some (embedWord w) then f.coeff u * g.coeff v else 0) =
        ∑ u ∈ Finset.univ.image (embedWord (a := a)),
          ∑ v : AltWord (a + 1),
            (if mulWord u v = some (embedWord w) then f.coeff u * g.coeff v else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
      refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs with huv
      · exfalso; obtain ⟨u', _, rfl, _⟩ := mulWord_eq_embed_exists u v w huv
        exact hu (Finset.mem_image.2 ⟨u', Finset.mem_univ _, rfl⟩)
      · rfl
    rw [hsum1, Finset.sum_image (by intro x _ y _ h; exact embedWord_injective h)]
    refine Finset.sum_congr rfl fun u' _ => ?_
    have hsum2 :
        ∑ v : AltWord (a + 1),
          (if mulWord (embedWord u') v = some (embedWord w) then
            f.coeff (embedWord u') * g.coeff v else 0) =
        ∑ v ∈ Finset.univ.image (embedWord (a := a)),
          (if mulWord (embedWord u') v = some (embedWord w) then
            f.coeff (embedWord u') * g.coeff v else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      split_ifs with huv
      · exfalso; obtain ⟨_, v', _, rfl⟩ := mulWord_eq_embed_exists (embedWord u') v w huv
        exact hv (Finset.mem_image.2 ⟨v', Finset.mem_univ _, rfl⟩)
      · rfl
    rw [hsum2, Finset.sum_image (by intro x _ y _ h; exact embedWord_injective h)]
    refine Finset.sum_congr rfl fun v' _ => ?_
    simp only [mulWord_embed_iff]
  map_zero' := by ext w; rfl
  map_add' f g := by ext w; rfl

/-- `truncHom` is surjective: every truncated element lifts by zero-padding length `a + 1`. -/
theorem truncHom_surjective (Q : Type*) [CommRing Q] (a : ℕ) :
    Function.Surjective (truncHom Q a) := by
  intro g
  refine ⟨⟨fun w => match w with
    | none => g.coeff none
    | some (s, l) => if h : l.val < a then g.coeff (some (s, ⟨l.val, h⟩)) else 0⟩, ?_⟩
  ext w
  cases w with
  | none => rfl
  | some p => simp [truncHom, embedWord]

/-- The kernel of `truncHom` has exact cardinality `|Q|²` (the two length-`a+1` coefficients). -/
theorem card_ker_truncHom [Fintype Q] [DecidableEq Q] :
    Fintype.card {f : AltAlg Q (a + 1) // truncHom Q a f = 0} = Fintype.card Q ^ 2 := by
  have he : {f : AltAlg Q (a + 1) // truncHom Q a f = 0} ≃ (Q × Q) :=
    { toFun := fun f => (f.1.coeff (some (false, Fin.last a)), f.1.coeff (some (true, Fin.last a)))
      invFun := fun p =>
        ⟨⟨fun w => match w with
          | none => 0
          | some (false, l) => if l = Fin.last a then p.1 else 0
          | some (true, l) => if l = Fin.last a then p.2 else 0⟩, by
          ext w
          cases w with
          | none => rfl
          | some q =>
              rcases q with ⟨s, l⟩
              have hne : l.castSucc ≠ Fin.last a := Fin.castSucc_ne_last l
              cases s <;> simp [truncHom, embedWord, hne]⟩
      left_inv := by
        rintro ⟨f, hf⟩
        ext w
        cases w with
        | none =>
            have h0 := congrArg (fun g => g.coeff none) hf
            simpa [truncHom, embedWord] using h0.symm
        | some q =>
            rcases q with ⟨s, l⟩
            by_cases hl : l = Fin.last a
            · subst hl; cases s <;> simp
            · have hlt : l.val < a := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ l.isLt) (by
                intro heq; apply hl; exact Fin.ext heq)
              have h0 := congrArg (fun g => g.coeff (some (s, ⟨l.val, hlt⟩))) hf
              have hcast : (⟨l.val, hlt⟩ : Fin a).castSucc = l := Fin.ext rfl
              cases s <;> simp [truncHom, embedWord, hcast, hl] at h0 ⊢ <;> exact h0.symm
      right_inv := by rintro ⟨c1, c2⟩; simp }
  rw [Fintype.card_congr he, Fintype.card_prod, sq]

end AltAlg

end AltAlgebra

/-! ## §2 `3 × 3` matrix-unit group, length growth, and quotient-planting normal form (`64X (16), (18)`) -/

section MatrixGroupAndNormalForm

variable {R : Type*} [Ring R]

lemma zmod3_ne_add_one (i : ZMod 3) : i ≠ i + 1 := by
  revert i; decide

lemma zmod3_ne_sub_one (i : ZMod 3) : i ≠ i - 1 := by
  revert i; decide

lemma zmod3_add_one_ne_sub_one (i : ZMod 3) : i + 1 ≠ i - 1 := by
  revert i; decide

/-- Elementary `3 × 3` matrix `e_{ij}(b) = I + b E_{ij}` indexed cyclically by `ZMod 3`. -/
def elemMat (i j : ZMod 3) (b : R) : Matrix (ZMod 3) (ZMod 3) R :=
  1 + Matrix.single i j b

lemma elemMat_zero (i j : ZMod 3) : elemMat i j (0 : R) = 1 := by
  simp [elemMat]

theorem elemMat_add {i j : ZMod 3} (hij : i ≠ j) (b d : R) :
    elemMat i j b * elemMat i j d = elemMat i j (b + d) := by
  unfold elemMat
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
  simp only [add_zero, add_assoc]
  congr 1
  ext r c
  simp [Matrix.single]
  split_ifs <;> simp

/-- `elemMat i j b` as a unit in `GL_3(R)` whenever `i ≠ j`. -/
def elemMatUnit {i j : ZMod 3} (hij : i ≠ j) (b : R) : (Matrix (ZMod 3) (ZMod 3) R)ˣ where
  val := elemMat i j b
  inv := elemMat i j (-b)
  val_inv := by rw [elemMat_add hij, add_neg_cancel, elemMat_zero]
  inv_val := by rw [elemMat_add hij, neg_add_cancel, elemMat_zero]

/-- Exact Steinberg commutator identity `[e_{ij}(b), e_{jk}(d)] = e_{ik}(bd)` for distinct
indices `i, j, k ∈ ZMod 3`. -/
theorem elemMat_comm {i j k : ZMod 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (b d : R) :
    elemMat i j b * elemMat j k d * elemMat i j (-b) * elemMat j k (-d) = elemMat i k (b * d) := by
  have h1 : elemMat i j b * elemMat j k d =
      1 + Matrix.single i j b + Matrix.single j k d + Matrix.single i k (b * d) := by
    unfold elemMat
    rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, Matrix.single_mul_single_same]
    abel
  have h2 : elemMat i j (-b) * elemMat j k (-d) =
      1 + Matrix.single i j (-b) + Matrix.single j k (-d) + Matrix.single i k (b * d) := by
    unfold elemMat
    rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, Matrix.single_mul_single_same,
      neg_mul_neg]
    abel
  have hsneg : ∀ (r c : ZMod 3) (x : R), Matrix.single r c (-x) = -Matrix.single r c x := by
    intro r c x; ext p q; simp [Matrix.single]; split_ifs <;> simp
  rw [mul_assoc, h1, h2]
  simp only [add_mul, mul_add, one_mul, mul_one,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hjk.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hik.symm,
    Matrix.single_mul_single_same]
  simp only [mul_neg, hsneg, add_zero]
  unfold elemMat
  abel

theorem elemMatUnit_comm {i j k : ZMod 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (b d : R) :
    elemMatUnit hij b * elemMatUnit hjk d * (elemMatUnit hij b)⁻¹ * (elemMatUnit hjk d)⁻¹ =
      elemMatUnit hik (b * d) := by
  apply Units.ext
  exact elemMat_comm hij hjk hik b d

/-- The subgroup `G_a = ⟨U₀, U₁, U₂⟩` of `GL_3(AltAlg Q a)` (`64X (16)`). -/
def genGroup (Q : Type*) [CommRing Q] (a : ℕ) (ha : 1 ≤ a) :
    Subgroup (Matrix (ZMod 3) (ZMod 3) (AltAlg Q a))ˣ :=
  Subgroup.closure
    { g | ∃ (i : ZMod 3) (α β : Q),
        g = elemMatUnit (zmod3_ne_add_one i) (α • AltAlg.genX ha + β • AltAlg.genY ha) }

lemma elemMatUnit_genC_mem (Q : Type*) [CommRing Q] (a : ℕ) (ha : 1 ≤ a) (i : ZMod 3) (σ : Q) :
    elemMatUnit (zmod3_ne_add_one i) (σ • AltAlg.genC ha) ∈ genGroup Q a ha := by
  refine Subgroup.subset_closure ⟨i, σ, σ, ?_⟩
  simp [AltAlg.genC, smul_add]

/-- Commutator length growth (`64X` Loop 5): `e_{0,1}(σ c^{1 + 3k}) ∈ G_a` for all `k : ℕ`. -/
theorem elemMatUnit_c_pow_mem (Q : Type*) [CommRing Q] (a : ℕ) (ha : 1 ≤ a) (σ : Q) :
    ∀ k : ℕ, elemMatUnit (by decide : (0 : ZMod 3) ≠ 1) (σ • (AltAlg.genC ha) ^ (1 + 3 * k)) ∈
      genGroup Q a ha := by
  have hc2 : elemMatUnit (by decide : (2 : ZMod 3) ≠ 1) ((AltAlg.genC (Q := Q) ha) ^ 2) ∈
      genGroup Q a ha := by
    have h20 : elemMatUnit (by decide : (2 : ZMod 3) ≠ 0) (AltAlg.genC (Q := Q) ha) ∈
        genGroup Q a ha := by
      simpa using elemMatUnit_genC_mem Q a ha 2 1
    have h01 : elemMatUnit (by decide : (0 : ZMod 3) ≠ 1) (AltAlg.genC (Q := Q) ha) ∈
        genGroup Q a ha := by
      simpa using elemMatUnit_genC_mem Q a ha 0 1
    have hcomm := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ h20 h01)
      (Subgroup.inv_mem _ h20)) (Subgroup.inv_mem _ h01)
    rwa [elemMatUnit_comm (by decide : (2 : ZMod 3) ≠ 0) (by decide : (0 : ZMod 3) ≠ 1)
      (by decide : (2 : ZMod 3) ≠ 1), ← sq] at hcomm
  have hc12 : elemMatUnit (by decide : (1 : ZMod 3) ≠ 2) (AltAlg.genC (Q := Q) ha) ∈
      genGroup Q a ha := by
    simpa using elemMatUnit_genC_mem Q a ha 1 1
  intro k
  induction k with
  | zero =>
      simpa using elemMatUnit_genC_mem Q a ha 0 σ
  | succ m ih =>
      have hstep1 := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ih hc12)
        (Subgroup.inv_mem _ ih)) (Subgroup.inv_mem _ hc12)
      rw [elemMatUnit_comm (by decide : (0 : ZMod 3) ≠ 1) (by decide : (1 : ZMod 3) ≠ 2)
        (by decide : (0 : ZMod 3) ≠ 2)] at hstep1
      have hstep2 := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hstep1 hc2)
        (Subgroup.inv_mem _ hstep1)) (Subgroup.inv_mem _ hc2)
      rw [elemMatUnit_comm (by decide : (0 : ZMod 3) ≠ 2) (by decide : (2 : ZMod 3) ≠ 1)
        (by decide : (0 : ZMod 3) ≠ 1)] at hstep2
      have hpow : σ • (AltAlg.genC (Q := Q) ha) ^ (1 + 3 * m) * AltAlg.genC ha * AltAlg.genC ha ^ 2 =
          σ • (AltAlg.genC ha) ^ (1 + 3 * (m + 1)) := by
        rw [AltAlg.smul_mul_assoc, AltAlg.smul_mul_assoc, mul_assoc, ← pow_succ', ← pow_add]
        congr 2
      rwa [hpow] at hstep2

/-- **Unbounded length growth (`64X` Loop 5):** `|G_a| ≥ |Q|^{⌊(a+2)/3⌋}` for every `a ≥ 1`. -/
theorem card_genGroup_ge (Q : Type*) [CommRing Q] [Fintype Q] (a : ℕ) (ha : 1 ≤ a) :
    Fintype.card Q ^ ((a + 2) / 3) ≤ Nat.card (genGroup Q a ha) := by
  let m := (a + 2) / 3
  let φ : (Fin m → Q) → genGroup Q a ha := fun σ =>
    ⟨elemMatUnit (by decide : (0 : ZMod 3) ≠ 1)
        (∑ k : Fin m, σ k • (AltAlg.genC ha) ^ (1 + 3 * k.val)), by
      have hprod : ∀ (s : Finset (Fin m)),
          elemMatUnit (by decide : (0 : ZMod 3) ≠ 1)
            (∑ k ∈ s, σ k • (AltAlg.genC (Q := Q) ha) ^ (1 + 3 * k.val)) ∈ genGroup Q a ha := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
            have h1 : elemMatUnit (by decide : (0 : ZMod 3) ≠ 1) (0 : AltAlg Q a) = 1 := by
              apply Units.ext; exact elemMat_zero 0 1
            simp [h1]
        | @insert k s hks ih =>
            rw [Finset.sum_insert hks]
            have hadd : elemMatUnit (by decide : (0 : ZMod 3) ≠ 1)
                (σ k • (AltAlg.genC (Q := Q) ha) ^ (1 + 3 * k.val) +
                  ∑ x ∈ s, σ x • (AltAlg.genC (Q := Q) ha) ^ (1 + 3 * x.val)) =
                elemMatUnit (by decide : (0 : ZMod 3) ≠ 1)
                  (σ k • (AltAlg.genC (Q := Q) ha) ^ (1 + 3 * k.val)) *
                elemMatUnit (by decide : (0 : ZMod 3) ≠ 1)
                  (∑ x ∈ s, σ x • (AltAlg.genC (Q := Q) ha) ^ (1 + 3 * x.val)) := by
              apply Units.ext; exact (elemMat_add (by decide : (0 : ZMod 3) ≠ 1) _ _).symm
            rw [hadd]
            exact Subgroup.mul_mem _ (elemMatUnit_c_pow_mem Q a ha (σ k) k.val) ih
      exact hprod Finset.univ⟩
  have hinj : Function.Injective φ := by
    intro σ₁ σ₂ hEq
    have hmat := congrArg (fun g => ((g.1 : Matrix (ZMod 3) (ZMod 3) (AltAlg Q a)) 0 1)) hEq
    simp only [φ, elemMatUnit, elemMat, Matrix.add_apply,
      Matrix.one_apply_ne (by decide : (0 : ZMod 3) ≠ 1),
      Matrix.single_apply, true_and, ↓reduceIte, zero_add] at hmat
    ext k
    have hklt : 3 * k.val < a := by
      have : k.val < (a + 2) / 3 := k.isLt; omega
    have hcoeff := congrArg (fun x => x.coeff (some (false, ⟨3 * k.val, hklt⟩))) hmat
    have heval : ∀ (σ : Fin m → Q),
        (∑ j : Fin m, σ j • (AltAlg.genC (Q := Q) ha) ^ (1 + 3 * j.val)).coeff
          (some (false, ⟨3 * k.val, hklt⟩)) = σ k := by
      intro σ
      have hsum_coeff : ∀ (s : Finset (Fin m)) (f : Fin m → AltAlg Q a) (w : AltWord a),
          (∑ j ∈ s, f j).coeff w = ∑ j ∈ s, (f j).coeff w := by
        intro s f w
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hjs ih => rw [Finset.sum_insert hjs, Finset.sum_insert hjs, AltAlg.add_coeff, ih]
      rw [hsum_coeff]
      rw [Finset.sum_eq_single k]
      · have hle : 1 + 3 * k.val ≤ a := by omega
        rw [AltAlg.smul_coeff, AltAlg.genC_pow_eq ha (1 + 3 * k.val) (by omega) hle]
        simp [AltAlg.basis_coeff]
      · intro j _ hjk
        have hjle : 1 + 3 * j.val ≤ a := by have := j.isLt; omega
        rw [AltAlg.smul_coeff, AltAlg.genC_pow_eq ha (1 + 3 * j.val) (by omega) hjle]
        have hne : k.val ≠ j.val := fun heq => hjk (Fin.ext heq.symm)
        simp [AltAlg.basis_coeff, hne]
      · simp
    rw [heval σ₁, heval σ₂] at hcoeff
    exact hcoeff
  have hfin : Finite (genGroup Q a ha) := Subtype.finite
  let _ : Fintype (genGroup Q a ha) := Fintype.ofFinite (genGroup Q a ha)
  rw [← Fintype.card_eq_nat_card]
  have hcard_fun : Fintype.card (Fin m → Q) = Fintype.card Q ^ ((a + 2) / 3) := by
    simp [m]
  rw [← hcard_fun]
  exact Fintype.card_le_of_injective φ hinj

/-! ### Planting normal form `(I + Z)(I + Y)` (`64X (18)`) -/

section PlantingNormalForm

variable {Q : Type*} [CommRing Q]

/-- Matrix `Y_j = y E_{j, j+1}` for `j : ZMod 3`. -/
def Ymat {a : ℕ} (ha : 1 ≤ a) (j : ZMod 3) : Matrix (ZMod 3) (ZMod 3) (AltAlg Q a) :=
  Matrix.single j (j + 1) (AltAlg.genY ha)

/-- Matrix `X_i = x E_{i, i+1}` for fixed type `i : ZMod 3`. -/
def Xmat {a : ℕ} (ha : 1 ≤ a) (i : ZMod 3) : Matrix (ZMod 3) (ZMod 3) (AltAlg Q a) :=
  Matrix.single i (i + 1) (AltAlg.genX ha)

/-- Linear combination `Y(β) = ∑_j β_j Y_j`. -/
def Ylin {a : ℕ} (ha : 1 ≤ a) (β : ZMod 3 → Q) : Matrix (ZMod 3) (ZMod 3) (AltAlg Q a) :=
  ∑ j : ZMod 3, Matrix.single j (j + 1) (β j • AltAlg.genY ha)

/-- Every product `Y_j Y_k = 0` because `y² = 0`. -/
theorem Ymat_mul_Ymat {a : ℕ} (ha : 1 ≤ a) (j k : ZMod 3) :
    Ymat (Q := Q) ha j * Ymat ha k = 0 := by
  unfold Ymat
  by_cases h : j + 1 = k
  · subst h
    rw [Matrix.single_mul_single_same, AltAlg.genY_sq]
    simp
  · exact Matrix.single_mul_single_of_ne _ _ _ _ h _

theorem Ylin_mul_Ylin {a : ℕ} (ha : 1 ≤ a) (β₁ β₂ : ZMod 3 → Q) :
    Ylin (Q := Q) ha β₁ * Ylin ha β₂ = 0 := by
  unfold Ylin
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : j + 1 = k
  · subst h
    rw [Matrix.single_mul_single_same, AltAlg.smul_mul_assoc, AltAlg.mul_smul_comm,
      AltAlg.genY_sq, smul_zero, smul_zero]
    simp
  · exact Matrix.single_mul_single_of_ne _ _ _ _ h _

/-- The 4 basis matrices of `W_i = span_Q {X, Y_{i-1} X, X Y_{i+1}, Y_{i-1} X Y_{i+1}}` (`64X (18)`). -/
def Zbasis {a : ℕ} (ha : 1 ≤ a) (i : ZMod 3) : Fin 4 → Matrix (ZMod 3) (ZMod 3) (AltAlg Q a)
  | ⟨0, _⟩ => Xmat ha i
  | ⟨1, _⟩ => Ymat ha (i - 1) * Xmat ha i
  | ⟨2, _⟩ => Xmat ha i * Ymat ha (i + 1)
  | ⟨3, _⟩ => Ymat ha (i - 1) * Xmat ha i * Ymat ha (i + 1)

@[simp] lemma Zbasis_zero {a : ℕ} (ha : 1 ≤ a) (i : ZMod 3) :
    Zbasis (Q := Q) ha i 0 = Xmat ha i := rfl
@[simp] lemma Zbasis_one {a : ℕ} (ha : 1 ≤ a) (i : ZMod 3) :
    Zbasis (Q := Q) ha i 1 = Ymat ha (i - 1) * Xmat ha i := rfl
@[simp] lemma Zbasis_two {a : ℕ} (ha : 1 ≤ a) (i : ZMod 3) :
    Zbasis (Q := Q) ha i 2 = Xmat ha i * Ymat ha (i + 1) := rfl
@[simp] lemma Zbasis_three {a : ℕ} (ha : 1 ≤ a) (i : ZMod 3) :
    Zbasis (Q := Q) ha i 3 = Ymat ha (i - 1) * Xmat ha i * Ymat ha (i + 1) := rfl

lemma Zbasis_eq_single {a : ℕ} (ha : 3 ≤ a) (i : ZMod 3) :
    let ha1 : 1 ≤ a := by omega
    Zbasis (Q := Q) ha1 i 0 = Matrix.single i (i + 1) (AltAlg.basis (some (false, ⟨0, ha1⟩))) ∧
    Zbasis (Q := Q) ha1 i 1 = Matrix.single (i - 1) (i + 1) (AltAlg.basis (some (true, ⟨1, by omega⟩))) ∧
    Zbasis (Q := Q) ha1 i 2 = Matrix.single i (i - 1) (AltAlg.basis (some (false, ⟨1, by omega⟩))) ∧
    Zbasis (Q := Q) ha1 i 3 = Matrix.single (i - 1) (i - 1) (AltAlg.basis (some (true, ⟨2, by omega⟩))) := by
  intro ha1
  have ha2 : 2 ≤ a := by omega
  have h1 : (i - 1) + 1 = i := sub_add_cancel i 1
  have h2 : (i + 1) + 1 = i - 1 := by revert i; decide
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [Zbasis_one]; unfold Ymat Xmat
    rw [h1, Matrix.single_mul_single_same, AltAlg.genY_mul_genX ha2]
  · rw [Zbasis_two]; unfold Ymat Xmat
    rw [h2, Matrix.single_mul_single_same, AltAlg.genX_mul_genY ha2]
  · rw [Zbasis_three]; unfold Ymat Xmat
    rw [h1, h2, Matrix.single_mul_single_same, AltAlg.genY_mul_genX ha2,
      Matrix.single_mul_single_same]
    congr 1
    unfold AltAlg.genY
    rw [AltAlg.basis_mul_basis]
    have hcond : lastY true ⟨1, ha2⟩ ≠ true ∧ 1 + 0 + 1 < a := ⟨by simp [lastY], by omega⟩
    have hm : mulWord (some (true, ⟨1, ha2⟩)) (some (true, ⟨0, ha1⟩)) =
        some (some (true, ⟨2, ha⟩)) := by
      dsimp only [mulWord]; exact dite_eq_left hcond
    rw [hm]

/-- **All 16 pairwise products of `W_i` basis elements vanish (`64X` Loop 5 after `(18)`).** -/
theorem Zbasis_mul_Zbasis {a : ℕ} (ha : 3 ≤ a) (i : ZMod 3) (u v : Fin 4) :
    Zbasis (Q := Q) (a := a) (by omega) i u * Zbasis (a := a) (by omega) i v = 0 := by
  have ha1 : 1 ≤ a := by omega
  have ha2 : 2 ≤ a := by omega
  obtain ⟨h0, h1, h2, h3⟩ := Zbasis_eq_single (Q := Q) ha i
  have hne1 : i + 1 ≠ i := (zmod3_ne_add_one i).symm
  have hne2 : i + 1 ≠ i - 1 := zmod3_add_one_ne_sub_one i
  have hne3 : i - 1 ≠ i := (zmod3_ne_sub_one i).symm
  have hxy_yx : (AltAlg.basis (Q := Q) (a := a) (some (false, ⟨1, ha2⟩))) *
      (AltAlg.basis (some (true, ⟨1, ha2⟩))) = 0 := by
    rw [AltAlg.basis_mul_basis]; simp [mulWord, lastY]
  have hxy_yxy : (AltAlg.basis (Q := Q) (a := a) (some (false, ⟨1, ha2⟩))) *
      (AltAlg.basis (some (true, ⟨2, ha⟩))) = 0 := by
    rw [AltAlg.basis_mul_basis]; simp [mulWord, lastY]
  have hyxy_yx : (AltAlg.basis (Q := Q) (a := a) (some (true, ⟨2, ha⟩))) *
      (AltAlg.basis (some (true, ⟨1, ha2⟩))) = 0 := by
    rw [AltAlg.basis_mul_basis]; simp [mulWord, lastY]
  have hyxy_yxy : (AltAlg.basis (Q := Q) (a := a) (some (true, ⟨2, ha⟩))) *
      (AltAlg.basis (some (true, ⟨2, ha⟩))) = 0 := by
    rw [AltAlg.basis_mul_basis]; simp [mulWord, lastY]
  fin_cases u <;> fin_cases v
  · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, h0]
    exact Matrix.single_mul_single_of_ne _ _ _ _ hne1 _
  · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, h0, h1]
    exact Matrix.single_mul_single_of_ne _ _ _ _ hne2 _
  · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, h0, h2]
    exact Matrix.single_mul_single_of_ne _ _ _ _ hne1 _
  · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, h0, h3]
    exact Matrix.single_mul_single_of_ne _ _ _ _ hne2 _
  · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, h1, h0]
    exact Matrix.single_mul_single_of_ne _ _ _ _ hne1 _
  · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, h1]
    exact Matrix.single_mul_single_of_ne _ _ _ _ hne2 _
  · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, h1, h2]
    exact Matrix.single_mul_single_of_ne _ _ _ _ hne1 _
  · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, h1, h3]
    exact Matrix.single_mul_single_of_ne _ _ _ _ hne2 _
  · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, h2, h0]
    exact Matrix.single_mul_single_of_ne _ _ _ _ hne3 _
  · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, h2, h1,
      Matrix.single_mul_single_same, hxy_yx]; simp
  · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, h2]
    exact Matrix.single_mul_single_of_ne _ _ _ _ hne3 _
  · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, h2, h3,
      Matrix.single_mul_single_same, hxy_yxy]; simp
  · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, h3, h0]
    exact Matrix.single_mul_single_of_ne _ _ _ _ hne3 _
  · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, h3, h1,
      Matrix.single_mul_single_same, hyxy_yx]; simp
  · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, h3, h2]
    exact Matrix.single_mul_single_of_ne _ _ _ _ hne3 _
  · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, h3, Matrix.single_mul_single_same, hyxy_yxy]; simp

/-- Linear combination `Z(ζ) = ∑_{u : Fin 4} ζ_u Z_u ∈ W_i`. -/
def Zlin {a : ℕ} (ha : 1 ≤ a) (i : ZMod 3) (ζ : Fin 4 → Q) :
    Matrix (ZMod 3) (ZMod 3) (AltAlg Q a) :=
  ∑ u : Fin 4, ζ u • Zbasis ha i u

theorem Zlin_mul_Zlin {a : ℕ} (ha : 3 ≤ a) (i : ZMod 3) (ζ₁ ζ₂ : Fin 4 → Q) :
    Zlin (Q := Q) (a := a) (by omega) i ζ₁ * Zlin (a := a) (by omega) i ζ₂ = 0 := by
  unfold Zlin
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Zbasis_mul_Zbasis ha i u v, smul_zero, smul_zero]

/-- Conjugation direction `conjDir i β = (1, β_{i-1}, -β_{i+1}, -β_{i-1} β_{i+1})`. -/
def conjDir (i : ZMod 3) (β : ZMod 3 → Q) : Fin 4 → Q
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => β (i - 1)
  | ⟨2, _⟩ => -β (i + 1)
  | ⟨3, _⟩ => -(β (i - 1) * β (i + 1))

@[simp] lemma conjDir_zero (i : ZMod 3) (β : ZMod 3 → Q) : conjDir i β 0 = 1 := rfl
@[simp] lemma conjDir_one (i : ZMod 3) (β : ZMod 3 → Q) : conjDir i β 1 = β (i - 1) := rfl
@[simp] lemma conjDir_two (i : ZMod 3) (β : ZMod 3 → Q) : conjDir i β 2 = -β (i + 1) := rfl
@[simp] lemma conjDir_three (i : ZMod 3) (β : ZMod 3 → Q) :
    conjDir i β 3 = -(β (i - 1) * β (i + 1)) := rfl

theorem conj_Xmat {a : ℕ} (ha : 3 ≤ a) (i : ZMod 3) (β : ZMod 3 → Q) :
    let ha1 : 1 ≤ a := by omega
    (1 + Ylin (Q := Q) ha1 β) * Xmat ha1 i * (1 - Ylin ha1 β) = Zlin ha1 i (conjDir i β) := by
  intro ha1
  have hYX : Ylin (Q := Q) ha1 β * Xmat ha1 i = β (i - 1) • Zbasis ha1 i 1 := by
    rw [Zbasis_one]
    unfold Ylin Xmat Ymat
    rw [Finset.sum_mul, Finset.sum_eq_single (i - 1)]
    · rw [sub_add_cancel, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
        AltAlg.smul_mul_assoc]
      ext r c; simp [Matrix.single]
    · intro j _ hji
      have hne : j + 1 ≠ i := fun h => hji (eq_sub_of_add_eq h)
      exact Matrix.single_mul_single_of_ne _ _ _ _ hne _
    · simp
  have hXY : Xmat (Q := Q) ha1 i * Ylin ha1 β = β (i + 1) • Zbasis ha1 i 2 := by
    rw [Zbasis_two]
    unfold Ylin Xmat Ymat
    rw [Finset.mul_sum, Finset.sum_eq_single (i + 1)]
    · rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, AltAlg.mul_smul_comm]
      ext r c; simp [Matrix.single]
    · intro j _ hji
      exact Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hji) _
    · simp
  have hYXY : Ylin (Q := Q) ha1 β * Xmat ha1 i * Ylin ha1 β =
      (β (i - 1) * β (i + 1)) • Zbasis ha1 i 3 := by
    rw [hYX, Zbasis_one, Zbasis_three, Matrix.smul_mul, Matrix.mul_assoc, hXY, Zbasis_two,
      Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  calc (1 + Ylin (Q := Q) ha1 β) * Xmat ha1 i * (1 - Ylin ha1 β)
      = Xmat ha1 i + Ylin ha1 β * Xmat ha1 i - Xmat ha1 i * Ylin ha1 β -
          Ylin ha1 β * Xmat ha1 i * Ylin ha1 β := by noncomm_ring
    _ = (1 : Q) • Zbasis ha1 i 0 + β (i - 1) • Zbasis ha1 i 1 +
          (-β (i + 1)) • Zbasis ha1 i 2 + (-(β (i - 1) * β (i + 1))) • Zbasis ha1 i 3 := by
        rw [hYXY, hYX, hXY, Zbasis_zero]
        simp only [one_smul, neg_smul, sub_eq_add_neg]
    _ = Zlin ha1 i (conjDir i β) := by
        unfold Zlin; rw [Fin.sum_univ_four]
        simp [conjDir_zero, conjDir_one, conjDir_two, conjDir_three]

/-- Normal form element `(1 + Z(ζ))(1 + Y(β))` in `H_i` (`64X (18)`). -/
def normalForm {a : ℕ} (ha : 1 ≤ a) (i : ZMod 3) (ζ : Fin 4 → Q) (β : ZMod 3 → Q) :
    Matrix (ZMod 3) (ZMod 3) (AltAlg Q a) :=
  (1 + Zlin ha i ζ) * (1 + Ylin ha β)

/-- **Uniqueness of the planting normal form (`64X (18)`):** for `a ≥ 3`,
`(1 + Z(ζ))(1 + Y(β)) = (1 + Z(ζ'))(1 + Y(β')) ↔ ζ = ζ' ∧ β = β'`. -/
theorem normalForm_injective {a : ℕ} (ha : 3 ≤ a) (i : ZMod 3)
    {ζ₁ ζ₂ : Fin 4 → Q} {β₁ β₂ : ZMod 3 → Q}
    (h : normalForm (Q := Q) (a := a) (by omega) i ζ₁ β₁ =
         normalForm (a := a) (by omega) i ζ₂ β₂) :
    ζ₁ = ζ₂ ∧ β₁ = β₂ := by
  have ha1 : 1 ≤ a := by omega
  have ha2 : 2 ≤ a := by omega
  obtain ⟨hz0, hz1, hz2, hz3⟩ := Zbasis_eq_single (Q := Q) ha i
  have hZY_deg : ∀ (ζ : Fin 4 → Q) (β : ZMod 3 → Q) (r c : ZMod 3),
      ((Zlin (Q := Q) ha1 i ζ * Ylin ha1 β) r c).coeff (some (true, ⟨0, ha1⟩)) = 0 ∧
      ((Zlin (Q := Q) ha1 i ζ) r c).coeff (some (true, ⟨0, ha1⟩)) = 0 := by
    intro ζ β r c
    have hZ0 : ((Zlin (Q := Q) ha1 i ζ) r c).coeff (some (true, ⟨0, ha1⟩)) = 0 := by
      unfold Zlin
      rw [Fin.sum_univ_four]
      simp only [Matrix.add_apply, Matrix.smul_apply, AltAlg.add_coeff, AltAlg.smul_coeff,
        hz0, hz1, hz2, hz3, Matrix.single_apply]
      split_ifs <;> simp [AltAlg.basis_coeff]
    refine ⟨?_, hZ0⟩
    have hlen : ∀ (s1 : Bool) (l1 : Fin a) (c0 : Q),
        ((AltAlg.basis (Q := Q) (some (s1, l1)) * (c0 • AltAlg.genY ha1)).coeff
          (some (true, ⟨0, ha1⟩))) = 0 := by
      intro s1 l1 c0
      rw [AltAlg.mul_smul_comm, AltAlg.smul_coeff]
      unfold AltAlg.genY
      rw [AltAlg.basis_mul_basis]
      by_cases hc : lastY s1 l1 ≠ true ∧ l1.val + 0 + 1 < a
      · have hm : mulWord (some (s1, l1)) (some (true, ⟨0, ha1⟩)) =
            some (some (s1, ⟨l1.val + 0 + 1, hc.2⟩)) := by simp [mulWord, hc]
        rw [hm]; simp only [AltAlg.basis_coeff]
        have hne : (some (true, ⟨0, ha1⟩) : AltWord a) ≠ some (s1, ⟨l1.val + 0 + 1, hc.2⟩) := by
          intro heq
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          have := congrArg Fin.val heq.2
          simp at this
        simp [hne]
      · have hm : mulWord (some (s1, l1)) (some (true, ⟨0, ha1⟩)) = none := by
          dsimp only [mulWord]; exact dite_eq_right hc
        rw [hm]; simp
    have hmul : ∀ (u : Fin 4) (j : ZMod 3),
        (((Zbasis (Q := Q) ha1 i u * Matrix.single j (j + 1) (β j • AltAlg.genY ha1)) :
            Matrix (ZMod 3) (ZMod 3) (AltAlg Q a)) r c).coeff
          (some (true, ⟨0, ha1⟩)) = 0 := by
      intro u j
      fin_cases u
      · rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, hz0]
        by_cases hmatch : i + 1 = j
        · subst hmatch; rw [Matrix.single_mul_single_same]; simp only [Matrix.single_apply]
          split_ifs
          · exact hlen _ _ _
          · simp
        · rw [Matrix.single_mul_single_of_ne _ _ _ _ hmatch]; simp
      · rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, hz1]
        by_cases hmatch : i + 1 = j
        · subst hmatch; rw [Matrix.single_mul_single_same]; simp only [Matrix.single_apply]
          split_ifs
          · exact hlen _ _ _
          · simp
        · rw [Matrix.single_mul_single_of_ne _ _ _ _ hmatch]; simp
      · rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, hz2]
        by_cases hmatch : i - 1 = j
        · subst hmatch; rw [Matrix.single_mul_single_same]; simp only [Matrix.single_apply]
          split_ifs
          · exact hlen _ _ _
          · simp
        · rw [Matrix.single_mul_single_of_ne _ _ _ _ hmatch]; simp
      · rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, hz3]
        by_cases hmatch : i - 1 = j
        · subst hmatch; rw [Matrix.single_mul_single_same]; simp only [Matrix.single_apply]
          split_ifs
          · exact hlen _ _ _
          · simp
        · rw [Matrix.single_mul_single_of_ne _ _ _ _ hmatch]; simp
    have hsum_coeff : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (ZMod 3) (ZMod 3) (AltAlg Q a)),
        ((∑ x ∈ s, f x) r c).coeff (some (true, ⟨0, ha1⟩)) =
        ∑ x ∈ s, (f x r c).coeff (some (true, ⟨0, ha1⟩)) := by
      intro ι s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hxs ih =>
          rw [Finset.sum_insert hxs, Finset.sum_insert hxs, Matrix.add_apply, AltAlg.add_coeff, ih]
    have hprod_sum : (Zlin (Q := Q) ha1 i ζ * Ylin ha1 β) =
        ∑ u : Fin 4, ζ u • ∑ j : ZMod 3,
          (Zbasis (Q := Q) ha1 i u * Matrix.single j (j + 1) (β j • AltAlg.genY ha1)) := by
      unfold Zlin Ylin
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by rw [Matrix.smul_mul, Finset.mul_sum]
    rw [hprod_sum, hsum_coeff]
    refine Finset.sum_eq_zero fun u _ => ?_
    simp only [Matrix.smul_apply, AltAlg.smul_coeff]
    rw [hsum_coeff]
    have hzero : ∑ j : ZMod 3, (((Zbasis (Q := Q) ha1 i u *
        Matrix.single j (j + 1) (β j • AltAlg.genY ha1)) :
          Matrix (ZMod 3) (ZMod 3) (AltAlg Q a)) r c).coeff
          (some (true, ⟨0, ha1⟩)) = 0 :=
      Finset.sum_eq_zero fun j _ => hmul u j
    rw [hzero, mul_zero]
  have hβ : β₁ = β₂ := by
    ext j
    have he := congrArg (fun M => (M j (j + 1)).coeff (some (true, ⟨0, ha1⟩))) h
    have hexp : ∀ (ζ : Fin 4 → Q) (β : ZMod 3 → Q),
        ((normalForm (Q := Q) ha1 i ζ β) j (j + 1)).coeff (some (true, ⟨0, ha1⟩)) = β j := by
      intro ζ β
      have hne : j ≠ j + 1 := zmod3_ne_add_one j
      have hdecomp : normalForm (Q := Q) ha1 i ζ β =
          1 + Ylin ha1 β + Zlin ha1 i ζ + Zlin ha1 i ζ * Ylin ha1 β := by
        unfold normalForm; noncomm_ring
      rw [hdecomp]
      simp only [Matrix.add_apply, AltAlg.add_coeff, Matrix.one_apply_ne hne,
        zero_add, (hZY_deg ζ β j (j + 1)).1, (hZY_deg ζ β j (j + 1)).2, add_zero]
      unfold Ylin
      have hsum_apply : ∀ (s : Finset (ZMod 3)) (f : ZMod 3 → Matrix (ZMod 3) (ZMod 3) (AltAlg Q a)),
          ((∑ k ∈ s, f k) j (j + 1)).coeff (some (true, ⟨0, ha1⟩)) =
          ∑ k ∈ s, (f k j (j + 1)).coeff (some (true, ⟨0, ha1⟩)) := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert k s hks ih =>
            rw [Finset.sum_insert hks, Finset.sum_insert hks, Matrix.add_apply, AltAlg.add_coeff, ih]
      rw [hsum_apply, Finset.sum_eq_single j]
      · simp [AltAlg.genY, AltAlg.basis_coeff]
      · intro k _ hkj; simp [hkj]
      · simp
    rw [hexp ζ₁ β₁, hexp ζ₂ β₂] at he
    exact he
  subst hβ
  refine ⟨?_, rfl⟩
  have hZ : Zlin (Q := Q) ha1 i ζ₁ = Zlin ha1 i ζ₂ := by
    have hmul : normalForm (Q := Q) ha1 i ζ₁ β₁ * (1 - Ylin ha1 β₁) =
        normalForm ha1 i ζ₂ β₁ * (1 - Ylin ha1 β₁) := by rw [h]
    unfold normalForm at hmul
    have hr : (1 + Ylin (Q := Q) ha1 β₁) * (1 - Ylin ha1 β₁) = 1 := by
      calc (1 + Ylin ha1 β₁) * (1 - Ylin ha1 β₁)
          = 1 - Ylin ha1 β₁ * Ylin ha1 β₁ := by noncomm_ring
        _ = 1 := by rw [Ylin_mul_Ylin, sub_zero]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hr, Matrix.mul_one, Matrix.mul_one] at hmul
    exact add_left_cancel hmul
  have hne_i_im1 : i ≠ i - 1 := zmod3_ne_sub_one i
  have hne_ip1_im1 : i + 1 ≠ i - 1 := zmod3_add_one_ne_sub_one i
  ext u
  fin_cases u
  · have := congrArg (fun M => (M i (i + 1)).coeff (some (false, ⟨0, ha1⟩))) hZ
    unfold Zlin at this; rw [Fin.sum_univ_four, Fin.sum_univ_four] at this
    simp only [hz0, hz1, hz2, hz3, Matrix.add_apply, Matrix.smul_apply, AltAlg.add_coeff,
      AltAlg.smul_coeff, Matrix.single_apply, hne_i_im1.symm, hne_ip1_im1.symm,
      and_self, and_false, false_and, ↓reduceIte, AltAlg.basis_coeff,
      AltAlg.zero_coeff, mul_one, mul_zero, add_zero] at this
    exact this
  · have := congrArg (fun M => (M (i - 1) (i + 1)).coeff (some (true, ⟨1, ha2⟩))) hZ
    unfold Zlin at this; rw [Fin.sum_univ_four, Fin.sum_univ_four] at this
    simp only [hz0, hz1, hz2, hz3, Matrix.add_apply, Matrix.smul_apply, AltAlg.add_coeff,
      AltAlg.smul_coeff, Matrix.single_apply, hne_i_im1, hne_ip1_im1.symm,
      and_self, and_false, false_and, ↓reduceIte, AltAlg.basis_coeff,
      AltAlg.zero_coeff, mul_one, mul_zero, add_zero, zero_add] at this
    exact this
  · have := congrArg (fun M => (M i (i - 1)).coeff (some (false, ⟨1, ha2⟩))) hZ
    unfold Zlin at this; rw [Fin.sum_univ_four, Fin.sum_univ_four] at this
    simp only [hz0, hz1, hz2, hz3, Matrix.add_apply, Matrix.smul_apply, AltAlg.add_coeff,
      AltAlg.smul_coeff, Matrix.single_apply, hne_i_im1.symm, hne_ip1_im1,
      and_self, and_false, false_and, ↓reduceIte, AltAlg.basis_coeff,
      AltAlg.zero_coeff, mul_one, mul_zero, add_zero, zero_add] at this
    exact this
  · have := congrArg (fun M => (M (i - 1) (i - 1)).coeff (some (true, ⟨2, ha⟩))) hZ
    unfold Zlin at this; rw [Fin.sum_univ_four, Fin.sum_univ_four] at this
    simp only [hz0, hz1, hz2, hz3, Matrix.add_apply, Matrix.smul_apply, AltAlg.add_coeff,
      AltAlg.smul_coeff, Matrix.single_apply, hne_i_im1, hne_ip1_im1,
      and_self, and_false, false_and, ↓reduceIte, AltAlg.basis_coeff,
      AltAlg.zero_coeff, mul_one, mul_zero, add_zero, zero_add] at this
    exact this

/-- **Right action of `U_i` on the planting normal form (`64X` Loop 5 after `(18)`):**
multiplying `(1 + Z(ζ))(1 + Y(β))` on the right by `e_{i, i+1}(α x + γ y)` translates `ζ`
linearly in `α` along `conjDir i β` and translates `β_i` by `γ` independently of `α`. -/
theorem normalForm_right_action_Ui {a : ℕ} (ha : 3 ≤ a) (i : ZMod 3)
    (ζ : Fin 4 → Q) (β : ZMod 3 → Q) (α γ : Q) :
    let ha1 : 1 ≤ a := by omega
    normalForm (Q := Q) ha1 i ζ β *
      elemMat i (i + 1) (α • AltAlg.genX ha1 + γ • AltAlg.genY ha1) =
    normalForm ha1 i (fun u => ζ u + α * conjDir i β u) (Function.update β i (β i + γ)) := by
  intro ha1
  have hYγ : Ylin (Q := Q) ha1 β + Matrix.single i (i + 1) (γ • AltAlg.genY ha1) =
      Ylin ha1 (Function.update β i (β i + γ)) := by
    unfold Ylin
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i,
        Matrix.single j (j + 1) (Function.update β i (β i + γ) j • AltAlg.genY (Q := Q) ha1) =
        ∑ j ∈ Finset.univ.erase i,
        Matrix.single j (j + 1) (β j • AltAlg.genY ha1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self]
    have hadd : Matrix.single i (i + 1) (β i • AltAlg.genY (Q := Q) ha1) +
        Matrix.single i (i + 1) (γ • AltAlg.genY ha1) =
        Matrix.single i (i + 1) ((β i + γ) • AltAlg.genY ha1) := by
      ext r c; simp [Matrix.single_apply, add_smul]; split_ifs <;> simp
    rw [← hadd]; abel
  have hsplit : elemMat i (i + 1) (α • AltAlg.genX (Q := Q) ha1 + γ • AltAlg.genY ha1) =
      (1 + α • Xmat ha1 i) * (1 + Matrix.single i (i + 1) (γ • AltAlg.genY ha1)) := by
    have hXY0 : (α • Xmat (Q := Q) ha1 i) *
        Matrix.single i (i + 1) (γ • AltAlg.genY ha1) = 0 := by
      unfold Xmat
      rw [Matrix.smul_mul, Matrix.single_mul_single_of_ne _ _ _ _ (zmod3_ne_add_one i).symm,
        smul_zero]
    have hXsingle : α • Xmat (Q := Q) ha1 i =
        Matrix.single i (i + 1) (α • AltAlg.genX ha1) := by
      ext r c; simp [Xmat, Matrix.single_apply]
    have hadd : Matrix.single i (i + 1) (α • AltAlg.genX (Q := Q) ha1 + γ • AltAlg.genY ha1) =
        α • Xmat ha1 i + Matrix.single i (i + 1) (γ • AltAlg.genY ha1) := by
      rw [hXsingle]; ext r c; simp [Matrix.single_apply]; split_ifs <;> simp
    unfold elemMat
    rw [hadd]
    set Xα : Matrix (ZMod 3) (ZMod 3) (AltAlg Q a) := α • Xmat ha1 i
    set Yγ : Matrix (ZMod 3) (ZMod 3) (AltAlg Q a) := Matrix.single i (i + 1) (γ • AltAlg.genY ha1)
    calc (1 : Matrix (ZMod 3) (ZMod 3) (AltAlg Q a)) + (Xα + Yγ)
        = 1 + Xα + Yγ + Xα * Yγ := by rw [hXY0, add_zero, add_assoc]
      _ = (1 + Xα) * (1 + Yγ) := by noncomm_ring
  have hmove : (1 + Ylin (Q := Q) ha1 β) * (1 + α • Xmat ha1 i) =
      (1 + Zlin ha1 i (fun u => α * conjDir i β u)) * (1 + Ylin ha1 β) := by
    have hinv : (1 - Ylin (Q := Q) ha1 β) * (1 + Ylin ha1 β) = 1 := by
      calc (1 - Ylin ha1 β) * (1 + Ylin ha1 β)
          = 1 - Ylin ha1 β * Ylin ha1 β := by noncomm_ring
        _ = 1 := by rw [Ylin_mul_Ylin, sub_zero]
    have hconj : (1 + Ylin (Q := Q) ha1 β) * (α • Xmat ha1 i) * (1 - Ylin ha1 β) =
        Zlin ha1 i (fun u => α * conjDir i β u) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, conj_Xmat ha i β]
      unfold Zlin; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun u _ => by rw [mul_smul]
    set Yb : Matrix (ZMod 3) (ZMod 3) (AltAlg Q a) := Ylin ha1 β
    set Xα : Matrix (ZMod 3) (ZMod 3) (AltAlg Q a) := α • Xmat ha1 i
    calc (1 + Yb) * (1 + Xα)
        = (1 + Yb) + ((1 + Yb) * Xα) * ((1 - Yb) * (1 + Yb)) := by
          rw [hinv, Matrix.mul_one, mul_add, mul_one]
      _ = (1 + Yb) + ((1 + Yb) * Xα * (1 - Yb)) * (1 + Yb) := by noncomm_ring
      _ = (1 + Zlin ha1 i (fun u => α * conjDir i β u)) * (1 + Yb) := by
          rw [hconj]; noncomm_ring
  have hYprod : (1 + Ylin (Q := Q) ha1 β) *
      (1 + Matrix.single i (i + 1) (γ • AltAlg.genY ha1)) =
      1 + Ylin ha1 (Function.update β i (β i + γ)) := by
    have hYY0 : Ylin (Q := Q) ha1 β *
        Matrix.single i (i + 1) (γ • AltAlg.genY ha1) = 0 := by
      unfold Ylin
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j + 1 = i
      · rw [hj, Matrix.single_mul_single_same, AltAlg.smul_mul_assoc, AltAlg.mul_smul_comm,
          AltAlg.genY_sq, smul_zero, smul_zero]; simp
      · exact Matrix.single_mul_single_of_ne _ _ _ _ hj _
    rw [← hYγ]
    calc (1 + Ylin ha1 β) * (1 + Matrix.single i (i + 1) (γ • AltAlg.genY ha1))
        = 1 + (Ylin ha1 β + Matrix.single i (i + 1) (γ • AltAlg.genY ha1)) +
            Ylin ha1 β * Matrix.single i (i + 1) (γ • AltAlg.genY ha1) := by noncomm_ring
      _ = 1 + (Ylin ha1 β + Matrix.single i (i + 1) (γ • AltAlg.genY ha1)) := by
          rw [hYY0, add_zero]
  have hZprod : (1 + Zlin (Q := Q) ha1 i ζ) *
      (1 + Zlin ha1 i (fun u => α * conjDir i β u)) =
      1 + Zlin ha1 i (fun u => ζ u + α * conjDir i β u) := by
    have hZadd : Zlin (Q := Q) ha1 i ζ + Zlin ha1 i (fun u => α * conjDir i β u) =
        Zlin ha1 i (fun u => ζ u + α * conjDir i β u) := by
      unfold Zlin; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by rw [add_smul]
    calc (1 + Zlin ha1 i ζ) * (1 + Zlin ha1 i (fun u => α * conjDir i β u))
        = 1 + (Zlin ha1 i ζ + Zlin ha1 i (fun u => α * conjDir i β u)) +
            Zlin ha1 i ζ * Zlin ha1 i (fun u => α * conjDir i β u) := by noncomm_ring
      _ = 1 + Zlin ha1 i (fun u => ζ u + α * conjDir i β u) := by
          rw [Zlin_mul_Zlin ha, add_zero, hZadd]
  unfold normalForm
  rw [hsplit, ← Matrix.mul_assoc, Matrix.mul_assoc (1 + Zlin ha1 i ζ),
    hmove, ← Matrix.mul_assoc, hZprod, Matrix.mul_assoc, hYprod]

end PlantingNormalForm

end MatrixGroupAndNormalForm

/-! ## §3 Binary line-sum codes `D_d`, rate & distance, local/global mixing (`64X (15), (17), (19)–(23)`) -/

section LineSumCodesAndMixing

/-- The binary line-sum code `D_d`: binary functions on `K^d` summing to `0` along every
affine `K`-line (`64X (15)`). -/
def lineSumCode (K : Type*) [Field K] [Fintype K] (d : ℕ) :
    Submodule (ZMod 2) ((Fin d → K) → ZMod 2) where
  carrier := { f | ∀ (x v : Fin d → K), v ≠ 0 → ∑ t : K, f (x + t • v) = 0 }
  zero_mem' := by intro _ _ _; simp
  add_mem' := by
    intro f g hf hg x v hv
    simp only [Pi.add_apply, Finset.sum_add_distrib, hf x v hv, hg x v hv, add_zero]
  smul_mem' := by
    intro c f hf x v hv
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf x v hv, mul_zero]

/-- In characteristic 2, the all-ones word `1` belongs to `D_d`. -/
theorem one_mem_lineSumCode (K : Type*) [Field K] [Fintype K] [CharP K 2] (d : ℕ) :
    (fun _ : Fin d → K => (1 : ZMod 2)) ∈ lineSumCode K d := by
  intro _ _ _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  obtain ⟨m, _, hcard⟩ := FiniteField.card K 2
  rw [hcard]
  have hm : 1 ≤ (m : ℕ) := m.pos
  exact (ZMod.natCast_eq_zero_iff _ 2).2 (dvd_pow_self 2 (by omega))

/-- **Relative distance of `D_d` (`64X (15)`):** every nonzero `f ∈ D_d` satisfies
`|K| · |supp(f)| ≥ |K|^d`, i.e., `dist_rel(D_d) ≥ 1 / |K|`. -/
theorem lineSumCode_distance (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : ℕ)
    (f : (Fin d → K) → ZMod 2) (hf : f ∈ lineSumCode K d) (hne : f ≠ 0) :
    Fintype.card K ^ d ≤ Fintype.card K * (Finset.univ.filter fun x => f x ≠ 0).card := by
  have hx0 : ∃ x0 : Fin d → K, f x0 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨x0, hx0⟩ := hx0
  set supp := Finset.univ.filter fun x : Fin d → K => f x ≠ 0
  set rest := supp.erase x0
  have hx0_mem : x0 ∈ supp := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0⟩
  have hcard_supp : supp.card = rest.card + 1 := (Finset.card_erase_add_one hx0_mem).symm
  have hdir : ∀ v : Fin d → K, v ≠ 0 → ∃ t : K, t ≠ 0 ∧ x0 + t • v ∈ rest := by
    intro v hv
    have hsum := hf x0 v hv
    by_contra hnone
    push Not at hnone
    have hzero : ∀ t : K, t ≠ 0 → f (x0 + t • v) = 0 := by
      intro t ht
      by_contra hft
      have hmem : x0 + t • v ∈ rest := by
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hft⟩⟩
        intro heq
        have htv : t • v = 0 := by
          have := congrArg (fun z => z - x0) heq
          simpa using this
        rcases smul_eq_zero.1 htv with rfl | rfl
        · exact ht rfl
        · exact hv rfl
      exact hnone t ht hmem
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))] at hsum
    have htail : ∑ t ∈ Finset.univ.erase (0 : K), f (x0 + t • v) = 0 :=
      Finset.sum_eq_zero fun t ht => hzero t (Finset.ne_of_mem_erase ht)
    rw [htail, add_zero, zero_smul, add_zero] at hsum
    exact hx0 hsum
  let φ : Kˣ × {y : Fin d → K // y ∈ rest} → Fin d → K := fun p => (p.1 : K) • (p.2.1 - x0)
  have hcover : Finset.univ.erase (0 : Fin d → K) ⊆ Finset.univ.image φ := by
    intro v hv
    have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hv
    obtain ⟨t, ht, hmem⟩ := hdir v hv0
    refine Finset.mem_image.2 ⟨((Units.mk0 t ht)⁻¹, ⟨x0 + t • v, hmem⟩), Finset.mem_univ _, ?_⟩
    simp [φ, ht]
  have hcard_le : (Finset.univ.erase (0 : Fin d → K)).card ≤ Fintype.card Kˣ * rest.card := by
    calc (Finset.univ.erase (0 : Fin d → K)).card
        ≤ (Finset.univ.image φ).card := Finset.card_le_card hcover
      _ ≤ (Finset.univ : Finset (Kˣ × {y : Fin d → K // y ∈ rest})).card := Finset.card_image_le
      _ = Fintype.card Kˣ * rest.card := by simp
  have hcard_erase : (Finset.univ.erase (0 : Fin d → K)).card + 1 = Fintype.card K ^ d := by
    rw [Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hu : Fintype.card Kˣ = Fintype.card K - 1 := Fintype.card_units K
  rw [hu] at hcard_le
  have hkpos : 1 ≤ Fintype.card K := Fintype.card_pos
  have h1 : Fintype.card K ^ d ≤ (Fintype.card K - 1) * rest.card + 1 := by omega
  rw [hcard_supp]
  zify [hkpos] at h1 ⊢
  nlinarith

/-- **Power-sum vanishing over a finite field of characteristic 2 (`64X` Loop 5):**
if `b = 0` or `¬ (|K| - 1 ∣ b)`, then `∑ t : K, t ^ b = 0`. -/
theorem sum_pow_eq_zero_of_not_dvd (K : Type*) [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (b : ℕ) (hb : b = 0 ∨ ¬ (Fintype.card K - 1 ∣ b)) :
    ∑ t : K, t ^ b = 0 := by
  rcases hb with rfl | hndvd
  · simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    obtain ⟨m, _, hcard⟩ := FiniteField.card K 2
    rw [hcard]
    have hm : 1 ≤ (m : ℕ) := m.pos
    exact (CharP.cast_eq_zero_iff K 2 _).2 (dvd_pow_self 2 (by omega))
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hgb : (g : K) ^ b ≠ 1 := by
      intro heq
      have hgu : g ^ b = 1 := Units.ext (by simpa using heq)
      have hord : orderOf g ∣ b := orderOf_dvd_of_pow_eq_one hgu
      have hord_eq : orderOf g = Fintype.card K - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units K]
      exact hndvd (hord_eq ▸ hord)
    have hshift : ∑ t : K, ((g : K) * t) ^ b = ∑ t : K, t ^ b :=
      Fintype.sum_equiv (Equiv.mulLeft₀ (g : K) g.ne_zero) _ _ (fun _ => rfl)
    have hfac : (g : K) ^ b * (∑ t : K, t ^ b) = ∑ t : K, t ^ b := by
      rw [Finset.mul_sum]
      calc ∑ t : K, (g : K) ^ b * t ^ b = ∑ t : K, ((g : K) * t) ^ b :=
            Finset.sum_congr rfl fun t _ => (mul_pow _ _ _).symm
        _ = ∑ t : K, t ^ b := hshift
    have h0 : ((g : K) ^ b - 1) * (∑ t : K, t ^ b) = 0 := by
      rw [sub_mul, one_mul, hfac, sub_self]
    exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hgb)

/-- Bitwise submask relation `m &&& e = m` (decidable). -/
def isSubmask (m e : ℕ) : Bool := decide (m &&& e = m)

lemma isSubmask_iff_testBit (m e : ℕ) :
    isSubmask m e = true ↔ ∀ r : ℕ, m.testBit r = true → e.testBit r = true := by
  unfold isSubmask
  rw [decide_eq_true_eq]
  constructor
  · intro h r hr
    have hbit := congrArg (fun n => n.testBit r) h
    rw [Nat.testBit_and, hr, Bool.true_and] at hbit
    exact hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and]
    cases hm : m.testBit r
    · simp
    · simp [h r hm]

lemma isSubmask_le {m e : ℕ} (h : isSubmask m e = true) : m ≤ e := by
  have hbit := (isSubmask_iff_testBit m e).1 h
  have aux : ∀ n m e, m < 2 ^ n → e < 2 ^ n →
      (∀ r, m.testBit r = true → e.testBit r = true) → m ≤ e := by
    intro n
    induction n with
    | zero => intro m e hm he _; omega
    | succ k ih =>
        intro m e hm he hsub
        have hsub' : ∀ r, (m / 2).testBit r = true → (e / 2).testBit r = true := by
          intro r hr
          have := hsub (r + 1)
          simp only [Nat.testBit_succ] at this
          exact this hr
        have hdiv : m / 2 ≤ e / 2 := ih (m / 2) (e / 2) (by omega) (by omega) hsub'
        have h0 : m % 2 ≤ e % 2 := by
          by_cases hm0 : m % 2 = 1
          · have : e.testBit 0 = true := hsub 0 (by simp [Nat.testBit_zero, hm0])
            simp [Nat.testBit_zero] at this
            omega
          · omega
        omega
  exact aux (max m e + 1) m e
    (Nat.lt_of_le_of_lt (le_max_left _ _) (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self))
    (Nat.lt_of_le_of_lt (le_max_right _ _) (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self))
    hbit

/-- Cyclic bit-rotation modulo `2^h - 1` (`64X` Loop 5): if all `d < 2^b` exponents `< 2^h` share
an aligned block of `b` zero bits, then any positive sum of their bitwise submasks is not divisible
by `2^h - 1`. -/
theorem aligned_zero_block_not_dvd {h b k d : ℕ} (hb : 1 ≤ b) (hkb : k + b ≤ h)
    (hd : d < 2 ^ b) (e e' : Fin d → ℕ)
    (he : ∀ j, e j < 2 ^ h)
    (hzero : ∀ j, ∀ r, k ≤ r → r < k + b → (e j).testBit r = false)
    (hsub : ∀ j, isSubmask (e' j) (e j) = true)
    (hpos : 0 < ∑ j : Fin d, e' j) :
    ¬ (2 ^ h - 1 ∣ ∑ j : Fin d, e' j) := by
  set s := h - (k + b)
  have hrot : ∀ j : Fin d, ∃ rj : ℕ, rj < 2 ^ (h - b) ∧
      2 ^ s * e' j ≡ rj [MOD (2 ^ h - 1)] := by
    intro j
    have he'_lt : e' j < 2 ^ h := Nat.lt_of_le_of_lt (isSubmask_le (hsub j)) (he j)
    have hzero' : ∀ r, k ≤ r → r < k + b → (e' j).testBit r = false := by
      intro r hr1 hr2
      by_contra ht
      have htrue : (e' j).testBit r = true := Bool.eq_true_of_not_eq_false ht
      have := (isSubmask_iff_testBit _ _).1 (hsub j) r htrue
      rw [hzero j r hr1 hr2] at this
      cases this
    set lo := e' j % 2 ^ k
    set hi := e' j / 2 ^ (k + b)
    have hmid_zero : (e' j / 2 ^ k) % 2 ^ b = 0 := by
      apply Nat.eq_of_testBit_eq
      intro r
      rw [Nat.zero_testBit, Nat.testBit_mod_two_pow]
      by_cases hr : r < b
      · simp only [hr, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
        rw [add_comm]
        exact hzero' (k + r) (by omega) (by omega)
      · simp [hr]
    have hdecomp : e' j = lo + hi * 2 ^ (k + b) := by
      have h1 : e' j = lo + 2 ^ k * (e' j / 2 ^ k) := (Nat.mod_add_div (e' j) (2 ^ k)).symm
      have h2 : e' j / 2 ^ k = 2 ^ b * ((e' j / 2 ^ k) / 2 ^ b) := by
        have := (Nat.mod_add_div (e' j / 2 ^ k) (2 ^ b)).symm
        rw [hmid_zero, zero_add] at this
        exact this
      have h3 : (e' j / 2 ^ k) / 2 ^ b = hi := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]
      rw [h1, h2, h3, ← mul_assoc, ← pow_add, mul_comm (2 ^ (k + b))]
    have hhi_lt : hi < 2 ^ s := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      have hsk : s + (k + b) = h := by omega
      rwa [hsk]
    have hlo_lt : lo < 2 ^ k := Nat.mod_lt _ (by positivity)
    refine ⟨2 ^ s * lo + hi, ?_, ?_⟩
    · have hks : s + k = h - b := by omega
      calc 2 ^ s * lo + hi < 2 ^ s * lo + 2 ^ s := by omega
        _ = 2 ^ s * (lo + 1) := by ring
        _ ≤ 2 ^ s * 2 ^ k := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (h - b) := by rw [← pow_add, hks]
    · have hmod2h : 2 ^ h ≡ 1 [MOD (2 ^ h - 1)] := by
        have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
        have heq : 2 ^ h = (2 ^ h - 1) * 1 + 1 := by omega
        change 2 ^ h % (2 ^ h - 1) = 1 % (2 ^ h - 1)
        conv_lhs => arg 1; rw [heq]
        rw [Nat.mul_add_mod]
      have hmul : 2 ^ s * e' j = 2 ^ s * lo + hi * 2 ^ h := by
        rw [hdecomp, mul_add]
        have hsk : s + (k + b) = h := by omega
        calc 2 ^ s * lo + 2 ^ s * (hi * 2 ^ (k + b))
            = 2 ^ s * lo + hi * (2 ^ s * 2 ^ (k + b)) := by ring
          _ = 2 ^ s * lo + hi * 2 ^ h := by rw [← pow_add, hsk]
      rw [hmul]
      simpa using (Nat.ModEq.refl (2 ^ s * lo)).add (Nat.ModEq.mul_left hi hmod2h)
  choose rj hrj_lt hrj_mod using hrot
  intro hdvd
  have hsum_mod : 2 ^ s * (∑ j : Fin d, e' j) ≡ ∑ j : Fin d, rj j [MOD (2 ^ h - 1)] := by
    rw [Finset.mul_sum]
    have hsum_aux : ∀ (t : Finset (Fin d)),
        ∑ j ∈ t, 2 ^ s * e' j ≡ ∑ j ∈ t, rj j [MOD (2 ^ h - 1)] := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp [Nat.ModEq]
      | @insert j t hjt ih =>
          rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
          exact (hrj_mod j).add ih
    exact hsum_aux Finset.univ
  have h0_mod : 2 ^ s * (∑ j : Fin d, e' j) ≡ 0 [MOD (2 ^ h - 1)] := by
    rw [Nat.modEq_zero_iff_dvd]
    exact dvd_mul_of_dvd_right hdvd _
  have hdiv_r : 2 ^ h - 1 ∣ ∑ j : Fin d, rj j := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact hsum_mod.symm.trans h0_mod
  have hr_sum_lt : ∑ j : Fin d, rj j < 2 ^ h - 1 := by
    have hle1 : ∑ j : Fin d, rj j ≤ ∑ _j : Fin d, (2 ^ (h - b) - 1) :=
      Finset.sum_le_sum fun j _ => Nat.le_sub_one_of_lt (hrj_lt j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle1
    have h2hb : 1 ≤ 2 ^ (h - b) := Nat.one_le_two_pow
    have h2b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have h2h : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have h2b2 : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    have hprod : 2 ^ b * 2 ^ (h - b) = 2 ^ h := by rw [← pow_add]; congr 1; omega
    have hmul_le : d * (2 ^ (h - b) - 1) ≤ (2 ^ b - 1) * (2 ^ (h - b) - 1) :=
      Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hd)
    have hstrict : (2 ^ b - 1) * (2 ^ (h - b) - 1) < 2 ^ h - 1 := by
      zify [h2hb, h2b, h2h] at hprod h2b2 h2hb ⊢
      nlinarith
    exact lt_of_le_of_lt (le_trans hle1 hmul_le) hstrict
  have hr_zero : ∑ j : Fin d, rj j = 0 := by
    rcases Nat.eq_zero_or_pos (∑ j : Fin d, rj j) with h0 | hgt
    · exact h0
    · exact absurd (Nat.le_of_dvd hgt hdiv_r) hr_sum_lt.not_ge
  have he'_zero : ∀ j : Fin d, e' j = 0 := by
    intro j
    have hrj0 : rj j = 0 := (Finset.sum_eq_zero_iff.1 hr_zero) j (Finset.mem_univ j)
    have hmod0 : 2 ^ h - 1 ∣ 2 ^ s * e' j := by
      rw [← Nat.modEq_zero_iff_dvd, ← hrj0]; exact hrj_mod j
    have hcop : Nat.Coprime (2 ^ h - 1) (2 ^ s) := by
      refine Nat.Coprime.pow_right s ?_
      have hodd : (2 ^ h - 1) % 2 = 1 := by
        have h2h : 2 ∣ 2 ^ h := dvd_pow_self 2 (by omega)
        have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
        omega
      exact Nat.coprime_two_right.2 (Nat.odd_iff.2 hodd)
    have hdvd_ej : 2 ^ h - 1 ∣ e' j := hcop.dvd_of_dvd_mul_left hmod0
    have hej_le : e' j < 2 ^ h := Nat.lt_of_le_of_lt (isSubmask_le (hsub j)) (he j)
    have hej_ne : e' j ≠ 2 ^ h - 1 := by
      intro heq
      have hbit : (e' j).testBit k = true := by
        rw [heq, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
      have := (isSubmask_iff_testBit _ _).1 (hsub j) k hbit
      rw [hzero j k (le_refl k) (by omega)] at this
      cases this
    rcases Nat.eq_zero_or_pos (e' j) with h0 | hgt
    · exact h0
    · have := Nat.le_of_dvd hgt hdvd_ej; omega
  have : ∑ j : Fin d, e' j = 0 := Finset.sum_eq_zero fun j _ => he'_zero j
  omega

/-- Frobenius submask expansion in characteristic 2:
`(x + y)^e = ∑_{m ≤ e, m ⊆_bit e} x^(e - m) * y^m`. -/
theorem add_pow_eq_sum_submask {K : Type*} [CommRing K] [CharP K 2] :
    ∀ (e : ℕ) (x y : K), (x + y) ^ e =
      ∑ m ∈ (Finset.range (e + 1)).filter (fun m => isSubmask m e = true),
        x ^ (e - m) * y ^ m := by
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
      intro x y
      by_cases he0 : e = 0
      · subst he0
        have hset : (Finset.range 1).filter (fun m => isSubmask m 0 = true) = {0} := by
          ext m; simp [isSubmask, eq_comm]
        rw [hset]; simp
      · have hhalf : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by norm_num)
        have hsq : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
          rw [add_sq]; have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
          calc x ^ 2 + 2 * x * y + y ^ 2 = x ^ 2 + (2 : K) * (x * y) + y ^ 2 := by ring
            _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]
        set S := (Finset.range (e / 2 + 1)).filter (fun m => isSubmask m (e / 2) = true)
        set T := (Finset.range (e + 1)).filter (fun m => isSubmask m e = true)
        have hpow_ih : (x + y) ^ (2 * (e / 2)) =
            ∑ m ∈ S, x ^ (2 * (e / 2 - m)) * y ^ (2 * m) := by
          rw [pow_mul, hsq, ih (e / 2) hhalf (x ^ 2) (y ^ 2)]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← pow_mul, ← pow_mul]
        have hbit_succ : ∀ m r, (2 * m).testBit (r + 1) = m.testBit r := by
          intro m r; rw [Nat.testBit_succ]; simp
        have hbit_succ1 : ∀ m r, (2 * m + 1).testBit (r + 1) = m.testBit r := by
          intro m r; rw [Nat.testBit_succ]; congr 1; omega
        by_cases hpar : e % 2 = 0
        · have he_eq : e = 2 * (e / 2) := by omega
          conv_lhs => rw [he_eq]
          rw [hpow_ih]
          have hT : T = S.image (fun m => 2 * m) := by
            ext k
            simp only [T, S, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
              isSubmask_iff_testBit]
            constructor
            · rintro ⟨hk_lt, hk_sub⟩
              have hk0 : k % 2 = 0 := by
                by_contra hne
                have hkt : k.testBit 0 = true := by simp [Nat.testBit_zero]; omega
                have het : e.testBit 0 = true := hk_sub 0 hkt
                simp [Nat.testBit_zero, hpar] at het
              refine ⟨k / 2, ⟨by omega, ?_⟩, by omega⟩
              intro r hr
              have := hk_sub (r + 1) (by rw [Nat.testBit_succ]; exact hr)
              rwa [Nat.testBit_succ] at this
            · rintro ⟨m, ⟨hm_lt, hm_sub⟩, rfl⟩
              refine ⟨by omega, ?_⟩
              intro r hr
              cases r with
              | zero => simp [Nat.testBit_zero] at hr
              | succ r' =>
                  rw [hbit_succ] at hr
                  rw [Nat.testBit_succ]
                  exact hm_sub r' hr
          rw [hT, Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
          refine Finset.sum_congr rfl fun m _ => ?_
          congr 2; omega
        · have he_eq : e = 2 * (e / 2) + 1 := by omega
          have he_mod : e % 2 = 1 := by omega
          conv_lhs => rw [he_eq]
          rw [pow_succ, hpow_ih, Finset.sum_mul]
          have hsplit_sum :
              ∑ m ∈ S, x ^ (2 * (e / 2 - m)) * y ^ (2 * m) * (x + y) =
              (∑ m ∈ S, x ^ (2 * (e / 2 - m)) * y ^ (2 * m) * x) +
              (∑ m ∈ S, x ^ (2 * (e / 2 - m)) * y ^ (2 * m) * y) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ => by ring
          rw [hsplit_sum]
          have hT : T = S.image (fun m => 2 * m) ∪ S.image (fun m => 2 * m + 1) := by
            ext k
            simp only [T, S, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
              Finset.mem_image, isSubmask_iff_testBit]
            constructor
            · rintro ⟨hk_lt, hk_sub⟩
              have hsub_half : ∀ r, (k / 2).testBit r = true → (e / 2).testBit r = true := by
                intro r hr
                have := hk_sub (r + 1) (by rw [Nat.testBit_succ]; exact hr)
                rwa [Nat.testBit_succ] at this
              by_cases hk0 : k % 2 = 0
              · left; exact ⟨k / 2, ⟨by omega, hsub_half⟩, by omega⟩
              · right; exact ⟨k / 2, ⟨by omega, hsub_half⟩, by omega⟩
            · rintro (⟨m, ⟨hm_lt, hm_sub⟩, rfl⟩ | ⟨m, ⟨hm_lt, hm_sub⟩, rfl⟩)
              · refine ⟨by omega, ?_⟩
                intro r hr
                cases r with
                | zero => simp [Nat.testBit_zero] at hr
                | succ r' => rw [hbit_succ] at hr; rw [Nat.testBit_succ]; exact hm_sub r' hr
              · refine ⟨by omega, ?_⟩
                intro r hr
                cases r with
                | zero => simp [Nat.testBit_zero, he_mod]
                | succ r' => rw [hbit_succ1] at hr; rw [Nat.testBit_succ]; exact hm_sub r' hr
          have hdisj : Disjoint (S.image (fun m => 2 * m)) (S.image (fun m => 2 * m + 1)) := by
            rw [Finset.disjoint_left]
            intro k hk1 hk2
            obtain ⟨m1, _, rfl⟩ := Finset.mem_image.1 hk1
            obtain ⟨m2, _, hEq⟩ := Finset.mem_image.1 hk2
            omega
          rw [hT, Finset.sum_union hdisj,
            Finset.sum_image (by intro a _ b _ h; dsimp at h; omega),
            Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
          congr 1
          · refine Finset.sum_congr rfl fun m hm => ?_
            have hm_le : m ≤ e / 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hm).1)
            have hexp : e - 2 * m = 2 * (e / 2 - m) + 1 := by omega
            rw [hexp, pow_succ]; ring
          · refine Finset.sum_congr rfl fun m hm => ?_
            have hm_le : m ≤ e / 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hm).1)
            have hexp : e - (2 * m + 1) = 2 * (e / 2 - m) := by omega
            rw [hexp, pow_succ]; ring

/-- **Monomial line-sum vanishing (`64X (15)`):** over a finite field `K` of cardinality `2^h`
(characteristic 2), any monomial `∏ j, (x j)^(e j)` whose `d < 2^b` exponents share an aligned
block of `b` zero bits sums to `0` on every affine `K`-line. -/
theorem monomial_lineSum_eq_zero (K : Type*) [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {h b k d : ℕ} (hcard : Fintype.card K = 2 ^ h) (hb : 1 ≤ b) (hkb : k + b ≤ h)
    (hd : d < 2 ^ b) (e : Fin d → ℕ)
    (he : ∀ j, e j < 2 ^ h)
    (hzero : ∀ j, ∀ r, k ≤ r → r < k + b → (e j).testBit r = false)
    (x v : Fin d → K) :
    ∑ t : K, ∏ j : Fin d, (x j + t * v j) ^ (e j) = 0 := by
  have hterm : ∀ t : K, ∏ j : Fin d, (x j + t * v j) ^ (e j) =
      ∑ e' ∈ Fintype.piFinset (fun j : Fin d =>
          (Finset.range (e j + 1)).filter (fun m => isSubmask m (e j) = true)),
        (∏ j : Fin d, (x j) ^ (e j - e' j) * (v j) ^ (e' j)) * t ^ (∑ j : Fin d, e' j) := by
    intro t
    have hexp : ∀ j : Fin d, (x j + t * v j) ^ (e j) =
        ∑ m ∈ (Finset.range (e j + 1)).filter (fun m => isSubmask m (e j) = true),
          (x j) ^ (e j - m) * (t * v j) ^ m := fun j => add_pow_eq_sum_submask (e j) (x j) (t * v j)
    simp_rw [hexp]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    have hpow : ∀ j : Fin d, (x j) ^ (e j - e' j) * (t * v j) ^ (e' j) =
        ((x j) ^ (e j - e' j) * (v j) ^ (e' j)) * t ^ (e' j) := fun j => by rw [mul_pow]; ring
    simp_rw [hpow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e' he' => ?_
  rw [← Finset.mul_sum]
  have hsub : ∀ j : Fin d, isSubmask (e' j) (e j) = true := by
    intro j
    exact (Finset.mem_filter.1 ((Fintype.mem_piFinset.1 he') j)).2
  have hnotdvd : (∑ j : Fin d, e' j) = 0 ∨ ¬ (Fintype.card K - 1 ∣ ∑ j : Fin d, e' j) := by
    by_cases h0 : ∑ j : Fin d, e' j = 0
    · exact Or.inl h0
    · right
      rw [hcard]
      exact aligned_zero_block_not_dvd hb hkb hd e e' he hzero hsub (Nat.pos_of_ne_zero h0)
  rw [sum_pow_eq_zero_of_not_dvd K _ hnotdvd, mul_zero]

/-- **Linear independence of low-degree monomials over any finite field `K` (`64X` Loop 5):**
the `|K|^d` functions `x ↦ ∏ j, (x j)^(e j)` with `e : Fin d → Fin |K|` are linearly independent. -/
theorem monomials_linearIndependent (K : Type*) [Field K] [Fintype K] :
    ∀ d : ℕ, LinearIndependent K
      (fun (e : Fin d → Fin (Fintype.card K)) (x : Fin d → K) => ∏ j : Fin d, (x j) ^ (e j).val) := by
  intro d
  induction d with
  | zero =>
      rw [Fintype.linearIndependent_iff]
      intro c hc e
      have h0 := congrFun hc Fin.elim0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      rw [Finset.sum_eq_single e] at h0
      · simpa using h0
      · intro e' _ he'; exact absurd (Subsingleton.elim e' e) he'
      · intro he; exact absurd (Finset.mem_univ e) he
  | succ d ih =>
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcoeff : ∀ (a : Fin (Fintype.card K)) (x' : Fin d → K),
          ∑ e' : Fin d → Fin (Fintype.card K),
            c (Fin.snoc e' a) * ∏ j : Fin d, (x' j) ^ (e' j).val = 0 := by
        intro a x'
        let P : Polynomial K := ∑ r : Fin (Fintype.card K),
          Polynomial.C (∑ e' : Fin d → Fin (Fintype.card K),
            c (Fin.snoc e' r) * ∏ j : Fin d, (x' j) ^ (e' j).val) * Polynomial.X ^ r.val
        have hP_eval : ∀ t : K, P.eval t = 0 := by
          intro t
          have h0 := congrFun hc (Fin.snoc x' t)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
          let equiv : (Fin (d + 1) → Fin (Fintype.card K)) ≃
              (Fin d → Fin (Fintype.card K)) × Fin (Fintype.card K) :=
            { toFun := fun e => (Fin.init e, e (Fin.last d))
              invFun := fun p => Fin.snoc p.1 p.2
              left_inv := fun e => Fin.snoc_init_self e
              right_inv := fun p => Prod.ext (by simp) (by simp) }
          have hreind : ∑ e : Fin (d + 1) → Fin (Fintype.card K),
              c e * ∏ j : Fin (d + 1), (Fin.snoc x' t j) ^ (e j).val =
              ∑ r : Fin (Fintype.card K),
                (∑ e' : Fin d → Fin (Fintype.card K),
                  c (Fin.snoc e' r) * ∏ j : Fin d, (x' j) ^ (e' j).val) * t ^ r.val := by
            rw [Fintype.sum_equiv equiv _ (fun p =>
                c (Fin.snoc p.1 p.2) * ((∏ j : Fin d, (x' j) ^ (p.1 j).val) * t ^ p.2.val))]
            · rw [Fintype.sum_prod_type_right]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun e' _ => by ring
            · intro e
              have hsnoc : Fin.snoc (Fin.init e) (e (Fin.last d)) = e := Fin.snoc_init_self e
              simp only [equiv, Equiv.coe_fn_mk, hsnoc, Fin.prod_univ_castSucc,
                Fin.snoc_castSucc, Fin.snoc_last]
              rfl
          rw [hreind] at h0
          have heval : P.eval t =
              ∑ r : Fin (Fintype.card K),
                (∑ e' : Fin d → Fin (Fintype.card K),
                  c (Fin.snoc e' r) * ∏ j : Fin d, (x' j) ^ (e' j).val) * t ^ r.val := by
            change (Polynomial.evalRingHom t) P = _
            simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
              Polynomial.eval_C, Polynomial.eval_X]
          rw [heval]; exact h0
        have hP_zero : P = 0 := by
          by_contra hPne
          have hdeg : P.natDegree < Fintype.card K := by
            refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
            have hle : ∀ r ∈ (Finset.univ : Finset (Fin (Fintype.card K))),
                (Polynomial.C (∑ e' : Fin d → Fin (Fintype.card K),
                  c (Fin.snoc e' r) * ∏ j : Fin d, (x' j) ^ (e' j).val) *
                  Polynomial.X ^ r.val).natDegree < Fintype.card K := by
              intro r _
              calc (Polynomial.C _ * Polynomial.X ^ r.val).natDegree
                  ≤ (Polynomial.C (∑ e' : Fin d → Fin (Fintype.card K),
                      c (Fin.snoc e' r) * ∏ j : Fin d, (x' j) ^ (e' j).val)).natDegree +
                      (Polynomial.X ^ r.val : Polynomial K).natDegree := Polynomial.natDegree_mul_le
                _ = 0 + r.val := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
                _ < Fintype.card K := by simp [r.isLt]
            exact (Finset.sup_lt_iff Fintype.card_pos).2 (fun r hr => hle r hr)
          have hsub : (Finset.univ : Finset K).val ⊆ P.roots := by
            intro t _
            exact (Polynomial.mem_roots hPne).2 (hP_eval t)
          have hcard_le : Fintype.card K ≤ P.roots.card := by
            have hle : (Finset.univ : Finset K).val ≤ P.roots :=
              (Multiset.le_iff_subset Finset.univ.nodup).2 hsub
            simpa using Multiset.card_le_card hle
          exact absurd (le_trans hcard_le (Polynomial.card_roots' P)) hdeg.not_ge
        have hca : (Polynomial.lcoeff K a.val) P = 0 := by rw [hP_zero, map_zero]
        dsimp only [P] at hca
        rw [map_sum] at hca
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hca
        rw [Finset.sum_eq_single a] at hca
        · simpa using hca
        · intro r _ hra
          have hne : a.val ≠ r.val := fun heq => hra (Fin.ext heq.symm)
          simp [hne]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      intro e
      have hih := (Fintype.linearIndependent_iff.1 ih)
        (fun e' => c (Fin.snoc e' (e (Fin.last d))))
        (funext fun x' => by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcoeff (e (Fin.last d)) x')
        (Fin.init e)
      simpa [Fin.snoc_init_self] using hih

/-- **Rank invariance of binary linear equations under field extension `ZMod 2 →+* K` (`64X` Loop 5):**
for any `m × n` binary matrix `A` and any field `K` of characteristic 2, the kernel over `ZMod 2`
and the kernel of `A` cast to `K` have the exact same dimension. -/
theorem ker_finrank_map_eq (K : Type*) [Field K] [CharP K 2] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin A)) =
      Module.finrank K (LinearMap.ker (Matrix.mulVecLin (A.map (ZMod.castHom (dvd_refl 2) K)))) := by
  let φ : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  let L := Matrix.mulVecLin A
  let LK := Matrix.mulVecLin (A.map φ)
  set k := Module.finrank (ZMod 2) (LinearMap.ker L)
  set r := Module.finrank (ZMod 2) (LinearMap.range L)
  have hkr : r + k = n := by
    have := LinearMap.finrank_range_add_finrank_ker L
    simpa [Module.finrank_fin_fun] using this
  -- Choose a `ZMod 2`-basis of `ker L` (`k` vectors) and a complement `C` (`r` vectors).
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker L)
  have hCr : Module.finrank (ZMod 2) C = r := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker L) C
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at hsum
    omega
  let bKer : Module.Basis (Fin k) (ZMod 2) (LinearMap.ker L) :=
    Module.finBasisOfFinrankEq (ZMod 2) (LinearMap.ker L) rfl
  let bComp : Module.Basis (Fin r) (ZMod 2) C :=
    Module.finBasisOfFinrankEq (ZMod 2) C hCr
  -- Left-inverse for the injective map `j ↦ (bKer j).1` (columns in `ker L`) gives `k ≤ finrank ker LK`.
  have hinjKer : LinearMap.ker (LinearMap.lsum (ZMod 2) (fun _ : Fin k => ZMod 2) (ZMod 2)
      (fun j => LinearMap.toSpanSingleton (ZMod 2) (Fin n → ZMod 2) (bKer j).1)) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro v₁ v₂ hv
    have h1 : ∑ j : Fin k, v₁ j • (bKer j).1 = ∑ j : Fin k, v₂ j • (bKer j).1 := by
      simpa using hv
    have hsub : ∑ j : Fin k, (v₁ j - v₂ j) • bKer j = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, sub_smul, Finset.sum_sub_distrib,
        ZeroMemClass.coe_zero, sub_eq_zero]
      exact h1
    ext j
    have h0 := Fintype.linearIndependent_iff.1 bKer.linearIndependent (fun j => v₁ j - v₂ j) hsub j
    exact sub_eq_zero.1 h0
  let fKer : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun v => ∑ j : Fin k, v j • (bKer j).1
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum, mul_smul] }
  have hfKer_ker : LinearMap.ker fKer = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro v₁ v₂ hv
    have hsub : ∑ j : Fin k, (v₁ j - v₂ j) • bKer j = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, sub_smul, Finset.sum_sub_distrib,
        ZeroMemClass.coe_zero, sub_eq_zero]
      exact hv
    ext j
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 bKer.linearIndependent _ hsub j)
  obtain ⟨gKer, hgKer⟩ := LinearMap.exists_leftInverse_of_injective fKer hfKer_ker
  let M_ker : Matrix (Fin n) (Fin k) (ZMod 2) := Matrix.of fun i j => (bKer j).1 i
  let M_gKer : Matrix (Fin k) (Fin n) (ZMod 2) := LinearMap.toMatrix' gKer
  have hMK_left : M_gKer * M_ker = 1 := by
    ext j₁ j₂
    have := LinearMap.congr_fun hgKer (Pi.single j₂ 1)
    have h1 := congrFun this j₁
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    have hmul : (M_gKer * M_ker) j₁ j₂ = gKer (fKer (Pi.single j₂ 1)) j₁ := by
      rw [Matrix.mul_apply]
      have hf : fKer (Pi.single j₂ 1) = (bKer j₂).1 := by
        simp [fKer, Pi.single_apply]
      rw [hf]
      have hg : gKer (bKer j₂).1 = M_gKer.mulVec (bKer j₂).1 := by
        simp [M_gKer]
      rw [hg, Matrix.mulVec, dotProduct]
      rfl
    rw [hmul, h1, Matrix.one_apply, Pi.single_apply]
  have hAM_ker : A * M_ker = 0 := by
    ext i j
    have hmem : A.mulVec (bKer j).1 = 0 := (bKer j).2
    have hi := congrFun hmem i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, M_ker] using hi
  let fImg : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun v => L (∑ j : Fin r, v j • (bComp j).1)
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum, mul_smul] }
  have hfImg_ker : LinearMap.ker fImg = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro v₁ v₂ hv
    have hker : ∑ j : Fin r, (v₁ j - v₂ j) • (bComp j).1 ∈ LinearMap.ker L := by
      simp only [LinearMap.mem_ker, sub_smul, Finset.sum_sub_distrib, map_sub, sub_eq_zero]
      exact hv
    have hCmem : ∑ j : Fin r, (v₁ j - v₂ j) • (bComp j).1 ∈ C :=
      Submodule.sum_mem C fun j _ => Submodule.smul_mem C _ (bComp j).2
    have hbot : ∑ j : Fin r, (v₁ j - v₂ j) • (bComp j).1 = 0 := by
      have hmem : ∑ j : Fin r, (v₁ j - v₂ j) • (bComp j).1 ∈ LinearMap.ker L ⊓ C := ⟨hker, hCmem⟩
      rwa [hC.inf_eq_bot, Submodule.mem_bot] at hmem
    have hsub : ∑ j : Fin r, (v₁ j - v₂ j) • bComp j = 0 := by
      apply Subtype.ext; simpa using hbot
    ext j
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 bComp.linearIndependent _ hsub j)
  obtain ⟨gImg, hgImg⟩ := LinearMap.exists_leftInverse_of_injective fImg hfImg_ker
  let M_comp : Matrix (Fin n) (Fin r) (ZMod 2) := Matrix.of fun i j => (bComp j).1 i
  let M_gImg : Matrix (Fin r) (Fin m) (ZMod 2) := LinearMap.toMatrix' gImg
  have hMG_left : M_gImg * (A * M_comp) = 1 := by
    ext j₁ j₂
    have := LinearMap.congr_fun hgImg (Pi.single j₂ 1)
    have h1 := congrFun this j₁
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    have hmul : (M_gImg * (A * M_comp)) j₁ j₂ = gImg (fImg (Pi.single j₂ 1)) j₁ := by
      have hf : fImg (Pi.single j₂ 1) = A.mulVec (bComp j₂).1 := by
        simp [fImg, L, Pi.single_apply]
      rw [hf]
      have hg : gImg (A.mulVec (bComp j₂).1) = M_gImg.mulVec (A.mulVec (bComp j₂).1) := by
        exact (LinearMap.toMatrix'_mulVec gImg (A.mulVec (bComp j₂).1)).symm
      rw [hg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rfl
    rw [hmul, h1, Matrix.one_apply, Pi.single_apply]
  have hker_le : k ≤ Module.finrank K (LinearMap.ker LK) := by
    let ψK : (Fin k → K) →ₗ[K] LinearMap.ker LK :=
      { toFun := fun v => ⟨(M_ker.map φ).mulVec v, by
          simp only [LinearMap.mem_ker, LK, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
          have h0 : A.map φ * M_ker.map φ = 0 := by
            rw [← Matrix.map_mul, hAM_ker, Matrix.map_zero φ (map_zero φ)]
          rw [h0, Matrix.zero_mulVec]⟩
        map_add' := fun u v => by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c v => by ext i; simp [Matrix.mulVec_smul] }
    have hψ_inj : Function.Injective ψK := by
      intro u v huv
      have heq : (M_ker.map φ).mulVec u = (M_ker.map φ).mulVec v := congrArg Subtype.val huv
      have hmul := congrArg (Matrix.mulVec (M_gKer.map φ)) heq
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, hMK_left,
        Matrix.map_one φ (map_zero φ) (map_one φ), Matrix.one_mulVec, Matrix.one_mulVec] at hmul
      exact hmul
    have := LinearMap.finrank_le_finrank_of_injective hψ_inj
    simpa [Module.finrank_fin_fun] using this
  have hrange_le : r ≤ Module.finrank K (LinearMap.range LK) := by
    let ψR : (Fin r → K) →ₗ[K] LinearMap.range LK :=
      { toFun := fun v => ⟨LK ((M_comp.map φ).mulVec v), ⟨_, rfl⟩⟩
        map_add' := fun u v => by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c v => by ext i; simp [Matrix.mulVec_smul] }
    have hψ_inj : Function.Injective ψR := by
      intro u v huv
      have heq : (A.map φ).mulVec ((M_comp.map φ).mulVec u) =
          (A.map φ).mulVec ((M_comp.map φ).mulVec v) := congrArg Subtype.val huv
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at heq
      have hmul := congrArg (Matrix.mulVec (M_gImg.map φ)) heq
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul,
        hMG_left, Matrix.map_one φ (map_zero φ) (map_one φ),
        Matrix.one_mulVec, Matrix.one_mulVec] at hmul
      exact hmul
    have := LinearMap.finrank_le_finrank_of_injective hψ_inj
    simpa [Module.finrank_fin_fun] using this
  have hkrK : Module.finrank K (LinearMap.range LK) + Module.finrank K (LinearMap.ker LK) = n := by
    have := LinearMap.finrank_range_add_finrank_ker LK
    simpa [Module.finrank_fin_fun] using this
  change k = Module.finrank K (LinearMap.ker LK)
  omega

/-- Bernoulli reciprocal bound (`64X` Loop 5 / `probe_seam64x.py` line 312):
for `0 ≤ p ≤ 1` and `m : ℕ`, `(1 - p)^m * (1 + m * p) ≤ 1`. -/
theorem bernoulli_recip_bound {p : ℝ} (hp1 : p ≤ 1) (m : ℕ) :
    (1 - p) ^ m * (1 + (m : ℝ) * p) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1mp : 0 ≤ 1 - p := by linarith
      have hstep : (1 - p) * (1 + ((k : ℝ) + 1) * p) ≤ 1 + (k : ℝ) * p := by
        have : (1 + (k : ℝ) * p) - (1 - p) * (1 + ((k : ℝ) + 1) * p) = ((k : ℝ) + 1) * p ^ 2 := by
          ring
        nlinarith [sq_nonneg p]
      calc (1 - p) ^ k * (1 - p) * (1 + ((k : ℝ) + 1) * p)
          = (1 - p) ^ k * ((1 - p) * (1 + ((k : ℝ) + 1) * p)) := by ring
        _ ≤ (1 - p) ^ k * (1 + (k : ℝ) * p) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg h1mp k)
        _ ≤ 1 := ih

/-- Explicit numeric rate certificate (`64X (15)`): if `m ≥ 12 * 2^120` then
`1 - (1 - 2^{-120})^m ≥ 11/12`. -/
theorem rate_certificate_11_12 (m : ℕ) (hm : 12 * 2 ^ 120 ≤ m) :
    (11 : ℝ) / 12 ≤ 1 - (1 - (2 : ℝ)⁻¹ ^ 120) ^ m := by
  set p : ℝ := (2 : ℝ)⁻¹ ^ 120
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
  have hbern := bernoulli_recip_bound hp1 m
  have hmp : (12 : ℝ) ≤ (m : ℝ) * p := by
    have hmR : (12 : ℝ) * (2 : ℝ) ^ 120 ≤ (m : ℝ) := by exact_mod_cast hm
    have hinv : (2 : ℝ) ^ 120 * p = 1 := by
      simp only [p, ← mul_pow]
      have h2 : (2 : ℝ) * (2 : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
      rw [h2, one_pow]
    calc (12 : ℝ) = (12 : ℝ) * ((2 : ℝ) ^ 120 * p) := by rw [hinv, mul_one]
      _ = ((12 : ℝ) * (2 : ℝ) ^ 120) * p := by ring
      _ ≤ (m : ℝ) * p := mul_le_mul_of_nonneg_right hmR hp0
  have hle : (1 - p) ^ m ≤ 1 / 12 := by
    have h12 : (12 : ℝ) ≤ 1 + (m : ℝ) * p := by linarith
    have h0 : 0 ≤ (1 - p) ^ m := pow_nonneg (by linarith) m
    have hprod : (1 - p) ^ m * 12 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left h12 h0) hbern
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
    exact hprod
  linarith

/-- Exact cardinality of exponent tuples `e : Fin d → Fin (2^h)` avoiding an aligned zero block
of width `b` across the first `m = h / b` disjoint blocks (`64X (15)`). -/
theorem card_bad_exponents (d b h : ℕ) (_hb : 1 ≤ b) :
    ((Finset.univ : Finset (Fin d → Fin (2 ^ h))).filter (fun e =>
      ∀ t : Fin (h / b), ∃ j : Fin d, ∃ r : Fin b,
        (e j).val.testBit (t.val * b + r.val) = true)).card =
      (2 ^ (d * b) - 1) ^ (h / b) * (2 ^ (h - (h / b) * b)) ^ d := by
  set m := h / b
  set rem := h - m * b
  have hm_le : m * b ≤ h := Nat.div_mul_le_self h b
  -- Decompose a single `x : Fin (2^h)` into `(digits : Fin m → Fin (2^b), top : Fin (2^rem))`.
  have hsplit_one : ∀ (n : ℕ), Fin (2 ^ (n * b + rem)) ≃ (Fin n → Fin (2 ^ b)) × Fin (2 ^ rem) := by
    intro n
    induction n with
    | zero =>
        simp only [zero_mul, zero_add]
        exact
          { toFun := fun x => (Fin.elim0, x)
            invFun := fun p => p.2
            left_inv := fun _ => rfl
            right_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl }
    | succ k ih =>
        have hpow : 2 ^ ((k + 1) * b + rem) = 2 ^ b * 2 ^ (k * b + rem) := by
          rw [← pow_add]; congr 1; ring
        have e1 : Fin (2 ^ ((k + 1) * b + rem)) ≃ Fin (2 ^ b) × Fin (2 ^ (k * b + rem)) :=
          (finCongr hpow).trans finProdFinEquiv.symm
        have e2 : Fin (2 ^ b) × Fin (2 ^ (k * b + rem)) ≃
            Fin (2 ^ b) × ((Fin k → Fin (2 ^ b)) × Fin (2 ^ rem)) :=
          Equiv.prodCongr (Equiv.refl _) ih
        have e3 : Fin (2 ^ b) × ((Fin k → Fin (2 ^ b)) × Fin (2 ^ rem)) ≃
            (Fin (k + 1) → Fin (2 ^ b)) × Fin (2 ^ rem) :=
          { toFun := fun p => (Fin.cons p.1 p.2.1, p.2.2)
            invFun := fun q => (q.1 0, (Fin.tail q.1, q.2))
            left_inv := fun p => by ext <;> simp
            right_inv := fun q => Prod.ext (Fin.cons_self_tail q.1) rfl }
        exact e1.trans (e2.trans e3)
  -- Explicit digit extraction matching `testBit (t * b + r)`.
  have hmb_rem : m * b + rem = h := by omega
  let extract : (Fin d → Fin (2 ^ h)) → (Fin m → Fin d → Fin (2 ^ b)) × (Fin d → Fin (2 ^ rem)) :=
    fun e =>
      (fun t j => ⟨((e j).val / 2 ^ (t.val * b)) % 2 ^ b, Nat.mod_lt _ (by positivity)⟩,
       fun j => ⟨(e j).val / 2 ^ (m * b), by
         rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm, hmb_rem]
         exact (e j).isLt⟩)
  -- Show `extract` is a bijection by constructing its explicit inverse (base-`2^b` reconstruction).
  let recons : (Fin m → Fin d → Fin (2 ^ b)) × (Fin d → Fin (2 ^ rem)) → (Fin d → Fin (2 ^ h)) :=
    fun p j =>
      ⟨(∑ t : Fin m, (p.1 t j).val * 2 ^ (t.val * b)) + (p.2 j).val * 2 ^ (m * b), by
        have hsum_lt : ∑ t : Fin m, (p.1 t j).val * 2 ^ (t.val * b) < 2 ^ (m * b) := by
          clear hsplit_one
          have aux : ∀ (k : ℕ) (f : Fin k → Fin (2 ^ b)),
              ∑ t : Fin k, (f t).val * 2 ^ (t.val * b) < 2 ^ (k * b) := by
            intro k
            induction k with
            | zero => intro _; simp
            | succ k ih =>
                intro f
                rw [Fin.sum_univ_castSucc]
                have h1 := ih (fun t => f t.castSucc)
                have h2 : (f (Fin.last k)).val ≤ 2 ^ b - 1 := Nat.le_sub_one_of_lt (f _).isLt
                have h2b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
                calc (∑ t : Fin k, (f t.castSucc).val * 2 ^ (t.val * b)) +
                      (f (Fin.last k)).val * 2 ^ (k * b)
                    < 2 ^ (k * b) + (f (Fin.last k)).val * 2 ^ (k * b) := by omega
                  _ = ((f (Fin.last k)).val + 1) * 2 ^ (k * b) := by ring
                  _ ≤ 2 ^ b * 2 ^ (k * b) := Nat.mul_le_mul_right _ (by omega)
                  _ = 2 ^ ((k + 1) * b) := by rw [← pow_add]; congr 1; ring
          exact aux m (fun t => p.1 t j)
        have htop_le : (p.2 j).val + 1 ≤ 2 ^ rem := (p.2 j).isLt
        calc (∑ t : Fin m, (p.1 t j).val * 2 ^ (t.val * b)) + (p.2 j).val * 2 ^ (m * b)
            < 2 ^ (m * b) + (p.2 j).val * 2 ^ (m * b) := by omega
          _ = ((p.2 j).val + 1) * 2 ^ (m * b) := by ring
          _ ≤ 2 ^ rem * 2 ^ (m * b) := Nat.mul_le_mul_right _ htop_le
          _ = 2 ^ h := by rw [← pow_add, add_comm, hmb_rem]⟩
  have hleft : Function.LeftInverse recons extract := by
    intro e
    ext j
    simp only [recons, extract]
    have haux : ∀ (k : ℕ) (x : ℕ),
        (∑ t : Fin k, ((x / 2 ^ (t.val * b)) % 2 ^ b) * 2 ^ (t.val * b)) +
          (x / 2 ^ (k * b)) * 2 ^ (k * b) = x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
          intro x
          rw [Fin.sum_univ_castSucc]
          have hstep : ((x / 2 ^ (k * b)) % 2 ^ b) * 2 ^ (k * b) +
              (x / 2 ^ ((k + 1) * b)) * 2 ^ ((k + 1) * b) = (x / 2 ^ (k * b)) * 2 ^ (k * b) := by
            have hpow : 2 ^ ((k + 1) * b) = 2 ^ (k * b) * 2 ^ b := by
              rw [← pow_add]; congr 1; ring
            have hdiv : x / 2 ^ ((k + 1) * b) = (x / 2 ^ (k * b)) / 2 ^ b := by
              rw [hpow, Nat.div_div_eq_div_mul]
            rw [hdiv, hpow]
            have hmd := Nat.mod_add_div (x / 2 ^ (k * b)) (2 ^ b)
            calc ((x / 2 ^ (k * b)) % 2 ^ b) * 2 ^ (k * b) +
                  ((x / 2 ^ (k * b)) / 2 ^ b) * (2 ^ (k * b) * 2 ^ b)
                = (((x / 2 ^ (k * b)) % 2 ^ b) + 2 ^ b * ((x / 2 ^ (k * b)) / 2 ^ b)) *
                    2 ^ (k * b) := by ring
              _ = (x / 2 ^ (k * b)) * 2 ^ (k * b) := by rw [hmd]
          calc (∑ t : Fin k, ((x / 2 ^ (t.val * b)) % 2 ^ b) * 2 ^ (t.val * b)) +
                ((x / 2 ^ (k * b)) % 2 ^ b) * 2 ^ (k * b) +
                (x / 2 ^ ((k + 1) * b)) * 2 ^ ((k + 1) * b)
              = (∑ t : Fin k, ((x / 2 ^ (t.val * b)) % 2 ^ b) * 2 ^ (t.val * b)) +
                  (x / 2 ^ (k * b)) * 2 ^ (k * b) := by rw [add_assoc, hstep]
            _ = x := ih x
    exact haux m (e j).val
  have hbij : Function.Bijective extract := by
    have hcard_eq : Fintype.card (Fin d → Fin (2 ^ h)) =
        Fintype.card ((Fin m → Fin d → Fin (2 ^ b)) × (Fin d → Fin (2 ^ rem))) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; nlinarith
    exact (Fintype.bijective_iff_injective_and_card extract).2 ⟨hleft.injective, hcard_eq⟩
  let eqv := Equiv.ofBijective extract hbij
  -- Match the bad-tuple predicate under `eqv`: digit `t` of `e j` is nonzero iff some bit `r < b` is true.
  have hpred : ∀ e : Fin d → Fin (2 ^ h),
      (∀ t : Fin m, ∃ j : Fin d, ∃ r : Fin b, (e j).val.testBit (t.val * b + r.val) = true) ↔
      (∀ t : Fin m, (eqv e).1 t ≠ fun _ => ⟨0, by positivity⟩) := by
    intro e
    constructor
    · intro hall t hzero
      obtain ⟨j, r, hr⟩ := hall t
      have hj0 : ((e j).val / 2 ^ (t.val * b)) % 2 ^ b = 0 := by
        have := congrFun hzero j
        exact congrArg Fin.val this
      have hbit : (((e j).val / 2 ^ (t.val * b)) % 2 ^ b).testBit r.val = true := by
        rw [Nat.testBit_mod_two_pow, decide_eq_true r.isLt, Bool.true_and,
          Nat.testBit_div_two_pow, add_comm]
        exact hr
      rw [hj0, Nat.zero_testBit] at hbit
      cases hbit
    · intro hall t
      have hne : ∃ j : Fin d, ((e j).val / 2 ^ (t.val * b)) % 2 ^ b ≠ 0 := by
        by_contra h0
        push Not at h0
        apply hall t
        ext j
        exact h0 j
      obtain ⟨j, hj⟩ := hne
      have hbit : ∃ r : Fin b, (((e j).val / 2 ^ (t.val * b)) % 2 ^ b).testBit r.val = true := by
        by_contra hnone
        push Not at hnone
        apply hj
        apply Nat.eq_of_testBit_eq
        intro r
        rw [Nat.zero_testBit, Nat.testBit_mod_two_pow]
        by_cases hrb : r < b
        · have := hnone ⟨r, hrb⟩
          rw [Nat.testBit_mod_two_pow, decide_eq_true hrb, Bool.true_and] at this
          simp [hrb, this]
        · simp [hrb]
      obtain ⟨r, hr⟩ := hbit
      rw [Nat.testBit_mod_two_pow, decide_eq_true r.isLt, Bool.true_and,
        Nat.testBit_div_two_pow, add_comm] at hr
      exact ⟨j, r, hr⟩
  -- Transfer the filtered cardinality along `eqv`.
  let S := (Finset.univ : Finset (Fin m → Fin d → Fin (2 ^ b))).filter
    (fun f => ∀ t : Fin m, f t ≠ fun _ => ⟨0, by positivity⟩)
  have hcard_filt :
      ((Finset.univ : Finset (Fin d → Fin (2 ^ h))).filter (fun e =>
        ∀ t : Fin m, ∃ j : Fin d, ∃ r : Fin b, (e j).val.testBit (t.val * b + r.val) = true)).card =
      (S ×ˢ (Finset.univ : Finset (Fin d → Fin (2 ^ rem)))).card := by
    refine Finset.card_bij (fun e _ => eqv e) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_product, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, (hpred e).1 (Finset.mem_filter.1 he).2⟩, Finset.mem_univ _⟩
    · intro e₁ _ e₂ _ h; exact eqv.injective h
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter] at hp
      refine ⟨eqv.symm p, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, eqv.apply_symm_apply p⟩
      rw [hpred, eqv.apply_symm_apply]
      exact hp.1.2
  rw [hcard_filt, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  congr 1
  -- Compute `S.card = (2^(d*b) - 1)^m`.
  have hS : S = Fintype.piFinset (fun _ : Fin m =>
      (Finset.univ : Finset (Fin d → Fin (2 ^ b))).erase (fun _ => ⟨0, by positivity⟩)) := by
    ext f
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_erase, and_true]
  rw [hS, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm b d]

/-- **Rate lower bound for the binary line-sum code `D_d` (`64X (15)`):**
for `|K| = 2^h` (char 2), `b ≥ 1`, `d < 2^b`,
`dim_{𝔽₂}(D_d) ≥ |K|^d - (2^(d*b) - 1)^(h/b) * (2^(h - (h/b)*b))^d`,
giving `rate(D_d) ≥ 1 - (1 - 2^{-db})^{⌊h/b⌋}`! -/
theorem lineSumCode_dim_ge (K : Type*) [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {h b d : ℕ} (hcard : Fintype.card K = 2 ^ h) (hb : 1 ≤ b) (hd : d < 2 ^ b) :
    (2 ^ h) ^ d - (2 ^ (d * b) - 1) ^ (h / b) * (2 ^ (h - (h / b) * b)) ^ d ≤
      Module.finrank (ZMod 2) (lineSumCode K d) := by
  let φ : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  let N := Fintype.card (Fin d → K)
  let eqP : (Fin d → K) ≃ Fin N := Fintype.equivFin (Fin d → K)
  let lines := {p : (Fin d → K) × (Fin d → K) // p.2 ≠ 0}
  let M := Fintype.card lines
  let eqL : lines ≃ Fin M := Fintype.equivFin lines
  -- Binary incidence matrix `A` of affine `K`-lines on `K^d`.
  let A : Matrix (Fin M) (Fin N) (ZMod 2) :=
    Matrix.of fun i j =>
      let line := eqL.symm i
      let pt := eqP.symm j
      if ∃ t : K, line.1.1 + t • line.1.2 = pt then 1 else 0
  have hline_sum : ∀ (f : (Fin d → K) → ZMod 2) (i : Fin M),
      (A.mulVec (f ∘ eqP.symm)) i = ∑ t : K, f ((eqL.symm i).1.1 + t • (eqL.symm i).1.2) := by
    intro f i
    set x := (eqL.symm i).1.1
    set v := (eqL.symm i).1.2
    have hv : v ≠ 0 := (eqL.symm i).2
    have hinj : Function.Injective (fun t : K => eqP (x + t • v)) := by
      intro t₁ t₂ ht
      have h1 := eqP.injective ht
      have h2 : (t₁ - t₂) • v = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact add_left_cancel h1
      exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv)
    rw [Matrix.mulVec, dotProduct]
    change ∑ j : Fin N, A i j * f (eqP.symm j) = _
    have hrew : ∑ j : Fin N, A i j * f (eqP.symm j) =
        ∑ j ∈ (Finset.univ : Finset K).image (fun t => eqP (x + t • v)),
          A i j * f (eqP.symm j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have hno : ¬ ∃ t : K, x + t • v = eqP.symm j := by
        rintro ⟨t, ht⟩
        apply hj
        exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, by rw [ht, eqP.apply_symm_apply]⟩
      simp [A, x, v, hno]
    rw [hrew, Finset.sum_image (fun t₁ _ t₂ _ h => hinj h)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [A, x, v]
  have hdim_eq : Module.finrank (ZMod 2) (lineSumCode K d) =
      Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin A)) := by
    let eSub : lineSumCode K d ≃ₗ[ZMod 2] LinearMap.ker (Matrix.mulVecLin A) :=
      { toFun := fun f => ⟨f.1 ∘ eqP.symm, by
          rw [LinearMap.mem_ker]; ext i
          rw [Matrix.mulVecLin_apply, hline_sum]
          exact f.2 (eqL.symm i).1.1 (eqL.symm i).1.2 (eqL.symm i).2⟩
        invFun := fun v => ⟨v.1 ∘ eqP, by
          intro x v0 hv0
          let i := eqL ⟨(x, v0), hv0⟩
          have h0 := congrFun v.2 i
          have hv1 : v.1 = (v.1 ∘ eqP) ∘ eqP.symm := by ext j; simp
          rw [Matrix.mulVecLin_apply, hv1, hline_sum] at h0
          simpa [i] using h0⟩
        left_inv := fun f => by ext x; simp
        right_inv := fun v => by ext j; simp
        map_add' := fun f g => by ext j; rfl
        map_smul' := fun c f => by ext j; rfl }
    exact eSub.finrank_eq
  rw [hdim_eq, ker_finrank_map_eq K A]
  have hline_sum_K : ∀ (g : (Fin d → K) → K) (i : Fin M),
      ((A.map φ).mulVec (g ∘ eqP.symm)) i = ∑ t : K, g ((eqL.symm i).1.1 + t • (eqL.symm i).1.2) := by
    intro g i
    set x := (eqL.symm i).1.1
    set v := (eqL.symm i).1.2
    have hv : v ≠ 0 := (eqL.symm i).2
    have hinj : Function.Injective (fun t : K => eqP (x + t • v)) := by
      intro t₁ t₂ ht
      have h1 := eqP.injective ht
      have h2 : (t₁ - t₂) • v = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel h1
      exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv)
    rw [Matrix.mulVec, dotProduct]
    change ∑ j : Fin N, (A.map φ) i j * g (eqP.symm j) = _
    have hrew : ∑ j : Fin N, (A.map φ) i j * g (eqP.symm j) =
        ∑ j ∈ (Finset.univ : Finset K).image (fun t => eqP (x + t • v)),
          (A.map φ) i j * g (eqP.symm j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have hno : ¬ ∃ t : K, x + t • v = eqP.symm j := by
        rintro ⟨t, ht⟩
        apply hj
        exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, by rw [ht, eqP.apply_symm_apply]⟩
      simp [A, x, v, hno]
    rw [hrew, Finset.sum_image (fun t₁ _ t₂ _ h => hinj h)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [A, x, v]
  let Good := (Finset.univ : Finset (Fin d → Fin (2 ^ h))).filter (fun e =>
    ∃ t : Fin (h / b), ∀ j : Fin d, ∀ r : Fin b, (e j).val.testBit (t.val * b + r.val) = false)
  let Bad := (Finset.univ : Finset (Fin d → Fin (2 ^ h))).filter (fun e =>
    ∀ t : Fin (h / b), ∃ j : Fin d, ∃ r : Fin b, (e j).val.testBit (t.val * b + r.val) = true)
  have hGood_card : Good.card =
      (2 ^ h) ^ d - (2 ^ (d * b) - 1) ^ (h / b) * (2 ^ (h - (h / b) * b)) ^ d := by
    have hcompl : Good.card + Bad.card = (2 ^ h) ^ d := by
      have hdisj : Disjoint Good Bad := by
        rw [Finset.disjoint_left]
        intro e hg hb'
        obtain ⟨t, ht⟩ := (Finset.mem_filter.1 hg).2
        obtain ⟨j, r, hr⟩ := (Finset.mem_filter.1 hb').2 t
        rw [ht j r] at hr; cases hr
      have hunion : Good ∪ Bad = Finset.univ := by
        ext e
        simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        by_cases h1 : ∃ t : Fin (h / b), ∀ j : Fin d, ∀ r : Fin b,
            (e j).val.testBit (t.val * b + r.val) = false
        · exact Or.inl h1
        · right
          intro t
          push Not at h1
          obtain ⟨j, r, hr⟩ := h1 t
          exact ⟨j, r, Bool.eq_true_of_not_eq_false hr⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    have hBad_eq : Bad.card = (2 ^ (d * b) - 1) ^ (h / b) * (2 ^ (h - (h / b) * b)) ^ d :=
      card_bad_exponents d b h hb
    omega
  let monK : {e // e ∈ Good} → LinearMap.ker (Matrix.mulVecLin (A.map φ)) := fun e =>
    ⟨fun j => ∏ i : Fin d, (eqP.symm j i) ^ (e.1 i).val, by
      rw [LinearMap.mem_ker]; ext l
      rw [Matrix.mulVecLin_apply]
      have hcomp : (fun j => ∏ i : Fin d, (eqP.symm j i) ^ (e.1 i).val) =
          (fun x : Fin d → K => ∏ i : Fin d, (x i) ^ (e.1 i).val) ∘ eqP.symm := rfl
      rw [hcomp, hline_sum_K]
      obtain ⟨t, ht⟩ := (Finset.mem_filter.1 e.2).2
      have htb : t.val * b + b ≤ h := by
        have ht1 : t.val + 1 ≤ h / b := t.isLt
        calc t.val * b + b = (t.val + 1) * b := by ring
          _ ≤ (h / b) * b := Nat.mul_le_mul_right b ht1
          _ ≤ h := Nat.div_mul_le_self h b
      have hzero : ∀ j : Fin d, ∀ r, t.val * b ≤ r → r < t.val * b + b →
          (e.1 j).val.testBit r = false := by
        intro j r hr1 hr2
        have := ht j ⟨r - t.val * b, by omega⟩
        rwa [Nat.add_sub_of_le hr1] at this
      exact monomial_lineSum_eq_zero K hcard hb htb hd (fun j => (e.1 j).val)
        (fun j => (e.1 j).isLt) hzero (eqL.symm l).1.1 (eqL.symm l).1.2⟩
  have hli : LinearIndependent K monK := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hli0 := monomials_linearIndependent K d
    let eCast : (Fin d → Fin (Fintype.card K)) ≃ (Fin d → Fin (2 ^ h)) :=
      { toFun := fun e j => Fin.cast hcard (e j)
        invFun := fun e' j => Fin.cast hcard.symm (e' j)
        left_inv := fun e => by ext j; simp
        right_inv := fun e' => by ext j; simp }
    let cFull : (Fin d → Fin (Fintype.card K)) → K := fun e =>
      if he : eCast e ∈ Good then c ⟨eCast e, he⟩ else 0
    have hfull0 : ∑ e : Fin d → Fin (Fintype.card K),
        cFull e • (fun x : Fin d → K => ∏ j : Fin d, (x j) ^ (e j).val) = 0 := by
      ext x
      have hx := congrFun (congrArg Subtype.val hc) (eqP x)
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, monK, eqP.symm_apply_apply] at hx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hx]
      rw [Fintype.sum_equiv eCast _ (fun e' =>
          (if he : e' ∈ Good then c ⟨e', he⟩ else 0) * ∏ j : Fin d, (x j) ^ (e' j).val)]
      · calc ∑ e' : Fin d → Fin (2 ^ h),
              (if he : e' ∈ Good then c ⟨e', he⟩ else 0) * ∏ j : Fin d, (x j) ^ (e' j).val
            = ∑ e' ∈ Good, (if he : e' ∈ Good then c ⟨e', he⟩ else 0) *
                ∏ j : Fin d, (x j) ^ (e' j).val := by
              symm
              refine Finset.sum_subset (Finset.subset_univ Good) fun e' _ he' => by simp [he']
          _ = ∑ e' : {e // e ∈ Good}, c e' * ∏ j : Fin d, (x j) ^ (e'.1 j).val := by
              rw [← Finset.sum_attach Good]
              refine Finset.sum_congr rfl fun e' _ => by simp [e'.2]
      · intro e; simp [cFull, eCast]
    have hall0 := Fintype.linearIndependent_iff.1 hli0 cFull hfull0
    intro e
    have := hall0 (eCast.symm e.1)
    simpa [cFull, e.2] using this
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, hGood_card] at hle
  exact hle

/-! ### Local `C`-view distance (`64X (17)`), Schur inclusion, and quotient-planting dimension (`(19)`) -/

/-- The tensor line-sum code `C_local` on `K^d × K^d`: every row and every column belongs to `D_d`
(`64X` Loop 5, `(17)`). -/
def tensorLineCode (K : Type*) [Field K] [Fintype K] (d : ℕ) :
    Submodule (ZMod 2) ((Fin d → K) × (Fin d → K) → ZMod 2) where
  carrier := { c | (∀ β, (fun α => c (α, β)) ∈ lineSumCode K d) ∧
                   (∀ α, (fun β => c (α, β)) ∈ lineSumCode K d) }
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  add_mem' := fun hf hg =>
    ⟨fun β => Submodule.add_mem _ (hf.1 β) (hg.1 β),
     fun α => Submodule.add_mem _ (hf.2 α) (hg.2 α)⟩
  smul_mem' := fun r _ hf =>
    ⟨fun β => Submodule.smul_mem _ r (hf.1 β),
     fun α => Submodule.smul_mem _ r (hf.2 α)⟩

/-- **Schur product inclusion on every coset (`64X` Loop 5):** if `f(α, β) = f₀(α)` with `f₀ ∈ D_d`
and `g(α, β) = g₀(β)` with `g₀ ∈ D_d`, then the coordinatewise product `f * g` lies in `C_local`. -/
theorem schur_prod_mem_tensorLineCode (K : Type*) [Field K] [Fintype K] (d : ℕ)
    (f₀ g₀ : (Fin d → K) → ZMod 2) (hf₀ : f₀ ∈ lineSumCode K d) (hg₀ : g₀ ∈ lineSumCode K d) :
    (fun p : (Fin d → K) × (Fin d → K) => f₀ p.1 * g₀ p.2) ∈ tensorLineCode K d := by
  refine ⟨fun β => ?_, fun α => ?_⟩
  · have : (fun α => f₀ α * g₀ β) = g₀ β • f₀ := by ext α; simp [mul_comm]
    rw [this]; exact Submodule.smul_mem _ _ hf₀
  · have : (fun β => f₀ α * g₀ β) = f₀ α • g₀ := by ext β; rfl
    rw [this]; exact Submodule.smul_mem _ _ hg₀

/-- **Local `C`-view distance (`64X (17)`):** every nonzero `c ∈ tensorLineCode K d` has support
fraction at least `δ₀ = |K|⁻²`, i.e., `|K|² · |supp(c)| ≥ |K|^{2d}`. -/
theorem tensorLineCode_distance (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : ℕ)
    (c : (Fin d → K) × (Fin d → K) → ZMod 2) (hc : c ∈ tensorLineCode K d) (hne : c ≠ 0) :
    Fintype.card K ^ (2 * d) ≤
      Fintype.card K ^ 2 * (Finset.univ.filter fun p : (Fin d → K) × (Fin d → K) => c p ≠ 0).card := by
  have hex : ∃ p : (Fin d → K) × (Fin d → K), c p ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨⟨α₀, β₀⟩, hα₀β₀⟩ := hex
  have hrow_ne : (fun α => c (α, β₀)) ≠ 0 := fun h => hα₀β₀ (congrFun h α₀)
  have hrow_dist := lineSumCode_distance K d (fun α => c (α, β₀)) (hc.1 β₀) hrow_ne
  set S_row := (Finset.univ : Finset (Fin d → K)).filter (fun α => c (α, β₀) ≠ 0)
  have hcol_dist : ∀ α ∈ S_row,
      Fintype.card K ^ d ≤
        Fintype.card K * ((Finset.univ : Finset (Fin d → K)).filter (fun β => c (α, β) ≠ 0)).card := by
    intro α hα
    have hne' : (fun β => c (α, β)) ≠ 0 := fun h => (Finset.mem_filter.1 hα).2 (congrFun h β₀)
    exact lineSumCode_distance K d (fun β => c (α, β)) (hc.2 α) hne'
  have hsum_le : ∑ α ∈ S_row,
      ((Finset.univ : Finset (Fin d → K)).filter (fun β => c (α, β) ≠ 0)).card ≤
      (Finset.univ.filter fun p : (Fin d → K) × (Fin d → K) => c p ≠ 0).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2)) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_sigma] at hx
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx.2).2⟩)
    · intro x _ y _ hxy
      exact Sigma.ext (congrArg Prod.fst hxy) (heq_of_eq (congrArg Prod.snd hxy))
  have h1 : S_row.card * Fintype.card K ^ d ≤
      Fintype.card K * ∑ α ∈ S_row,
        ((Finset.univ : Finset (Fin d → K)).filter (fun β => c (α, β) ≠ 0)).card := by
    rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hcol_dist
  have h2 : Fintype.card K ^ d * Fintype.card K ^ d ≤
      Fintype.card K * (S_row.card * Fintype.card K ^ d) := by
    calc Fintype.card K ^ d * Fintype.card K ^ d
        ≤ (Fintype.card K * S_row.card) * Fintype.card K ^ d := Nat.mul_le_mul_right _ hrow_dist
      _ = Fintype.card K * (S_row.card * Fintype.card K ^ d) := by ring
  calc Fintype.card K ^ (2 * d)
      = Fintype.card K ^ d * Fintype.card K ^ d := by rw [two_mul, pow_add]
    _ ≤ Fintype.card K * (Fintype.card K * ∑ α ∈ S_row,
          ((Finset.univ : Finset (Fin d → K)).filter (fun β => c (α, β) ≠ 0)).card) :=
        le_trans h2 (Nat.mul_le_mul_left _ h1)
    _ ≤ Fintype.card K ^ 2 *
          (Finset.univ.filter fun p : (Fin d → K) × (Fin d → K) => c p ≠ 0).card := by
        rw [← mul_assoc, ← sq]
        exact Nat.mul_le_mul_left _ hsum_le

/-- **Quotient-planting intersection dimension bound (`64X (19)`):**
intersecting three subspaces `V₁, V₂, V₃` inside an ambient quotient space `W`, each of codimension
at most `dim W / 12` (i.e. `12 * codim V_i ≤ dim W`), leaves dimension at least `(3/4) dim W`. -/
theorem quotient_planting_dim_ge {F : Type*} [Field F] {W : Type*} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (V₁ V₂ V₃ : Submodule F W)
    (h1 : 12 * (Module.finrank F W - Module.finrank F V₁) ≤ Module.finrank F W)
    (h2 : 12 * (Module.finrank F W - Module.finrank F V₂) ≤ Module.finrank F W)
    (h3 : 12 * (Module.finrank F W - Module.finrank F V₃) ≤ Module.finrank F W) :
    3 * Module.finrank F W ≤ 4 * Module.finrank F ↥(V₁ ⊓ V₂ ⊓ V₃) := by
  have h12 : Module.finrank F V₁ + Module.finrank F V₂ ≤
      Module.finrank F W + Module.finrank F ↥(V₁ ⊓ V₂) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    have htop : Module.finrank F ↥(V₁ ⊔ V₂) ≤ Module.finrank F W := Submodule.finrank_le _
    omega
  have h123 : Module.finrank F ↥(V₁ ⊓ V₂) + Module.finrank F V₃ ≤
      Module.finrank F W + Module.finrank F ↥(V₁ ⊓ V₂ ⊓ V₃) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (V₁ ⊓ V₂) V₃
    have htop : Module.finrank F ↥((V₁ ⊓ V₂) ⊔ V₃) ≤ Module.finrank F W := Submodule.finrank_le _
    omega
  have hle1 : Module.finrank F V₁ ≤ Module.finrank F W := Submodule.finrank_le _
  have hle2 : Module.finrank F V₂ ≤ Module.finrank F W := Submodule.finrank_le _
  have hle3 : Module.finrank F V₃ ≤ Module.finrank F W := Submodule.finrank_le _
  omega

/-! ### Link local mixing (`64X (20)`), global spectral bound (`(21)`), and global distance (`(22)`–`(23)`) -/

section LinkAndGlobalMixing

/-- Additive sign character `χ_ψ(x) = (-1)^{ψ(x)} ∈ {±1}` for an additive functional `ψ : Q →+ ZMod 2`. -/
def addSign {Q : Type*} [AddCommGroup Q] (ψ : Q →+ ZMod 2) (x : Q) : ℝ :=
  (-1 : ℝ) ^ (ψ x).val

lemma addSign_sq {Q : Type*} [AddCommGroup Q] (ψ : Q →+ ZMod 2) (x : Q) :
    addSign ψ x * addSign ψ x = 1 := by
  unfold addSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma addSign_add {Q : Type*} [AddCommGroup Q] (ψ : Q →+ ZMod 2) (x y : Q) :
    addSign ψ (x + y) = addSign ψ x * addSign ψ y := by
  unfold addSign
  rw [map_add]
  have hz : ∀ a b : ZMod 2, (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
    intro a b
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
    · norm_num [show (0 + 0 : ZMod 2).val = 0 from rfl, show (0 : ZMod 2).val = 0 from rfl]
    · norm_num [show (0 + 1 : ZMod 2).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl,
        show (1 : ZMod 2).val = 1 from rfl]
    · norm_num [show (1 + 0 : ZMod 2).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl,
        show (1 : ZMod 2).val = 1 from rfl]
    · rw [show (1 + 1 : ZMod 2) = 0 from rfl, show (0 : ZMod 2).val = 0 from rfl,
          show (1 : ZMod 2).val = 1 from rfl]
      norm_num
  exact hz (ψ x) (ψ y)

lemma sum_addSign_mul {Q : Type*} [Field Q] [Fintype Q] (ψ : Q →+ ZMod 2)
    (hψ : ∃ u : Q, ψ u = 1) (a : Q) (ha : a ≠ 0) :
    ∑ x : Q, addSign ψ (a * x) = 0 := by
  obtain ⟨u, hu⟩ := hψ
  have hshift : ∑ x : Q, addSign ψ (a * (x + a⁻¹ * u)) = ∑ x : Q, addSign ψ (a * x) :=
    Fintype.sum_equiv (Equiv.addRight (a⁻¹ * u)) _ _ (fun _ => rfl)
  have hu_sign : addSign ψ u = -1 := by
    unfold addSign; rw [hu, show (1 : ZMod 2).val = 1 from rfl]; norm_num
  have hflip : ∀ x : Q, addSign ψ (a * (x + a⁻¹ * u)) = -addSign ψ (a * x) := by
    intro x
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, addSign_add, hu_sign]; ring
  simp_rw [hflip, Finset.sum_neg_distrib] at hshift
  linarith

/-- Bilinear link phase kernel `M_c(A, B) = (-1)^{ψ(c₁ A₁ B₂ + c₂ A₂ B₁)}` (`64X (20)`). -/
def linkKernel {Q : Type*} [CommRing Q] (ψ : Q →+ ZMod 2) (c A B : Q × Q) : ℝ :=
  addSign ψ (c.1 * A.1 * B.2 + c.2 * A.2 * B.1)

/-- **Exact row Gram matrix of the link kernel (`64X (20)`):**
`∑_B M_c(A, B) M_c(A', B) = q²` if `A` and `A'` agree on all active coordinates of `c`, else `0`. -/
theorem linkKernel_gram {Q : Type*} [Field Q] [Fintype Q] [DecidableEq Q] [CharP Q 2]
    (ψ : Q →+ ZMod 2) (hψ : ∃ u : Q, ψ u = 1) (c A A' : Q × Q) :
    ∑ B : Q × Q, linkKernel ψ c A B * linkKernel ψ c A' B =
      if (c.1 = 0 ∨ A.1 = A'.1) ∧ (c.2 = 0 ∨ A.2 = A'.2) then (Fintype.card Q : ℝ) ^ 2 else 0 := by
  have hchar2 : ∀ x y : Q, x + y = 0 ↔ x = y := by
    intro x y
    have h2 : ∀ z : Q, z + z = 0 := fun z => by
      have h20 : (2 : Q) = 0 := by simpa using CharP.cast_eq_zero Q 2
      calc z + z = (2 : Q) * z := by ring
        _ = 0 := by rw [h20, zero_mul]
    constructor
    · intro h
      calc x = x + (y + y) := by rw [h2, add_zero]
        _ = (x + y) + y := by rw [add_assoc]
        _ = y := by rw [h, zero_add]
    · rintro rfl; exact h2 x
  have hfact : ∀ B : Q × Q, linkKernel ψ c A B * linkKernel ψ c A' B =
      addSign ψ ((c.2 * (A.2 + A'.2)) * B.1) * addSign ψ ((c.1 * (A.1 + A'.1)) * B.2) := by
    intro B
    unfold linkKernel
    rw [← addSign_add, ← addSign_add]
    congr 1; ring
  simp_rw [hfact]
  rw [Fintype.sum_prod_type]
  have hprod : ∑ b₁ : Q, ∑ b₂ : Q,
      addSign ψ (c.2 * (A.2 + A'.2) * b₁) * addSign ψ (c.1 * (A.1 + A'.1) * b₂) =
      (∑ b₁ : Q, addSign ψ (c.2 * (A.2 + A'.2) * b₁)) *
      (∑ b₂ : Q, addSign ψ (c.1 * (A.1 + A'.1) * b₂)) := (Finset.sum_mul_sum _ _ _ _).symm
  rw [hprod]
  have h1 : ∑ b₂ : Q, addSign ψ (c.1 * (A.1 + A'.1) * b₂) =
      if c.1 = 0 ∨ A.1 = A'.1 then (Fintype.card Q : ℝ) else 0 := by
    by_cases h : c.1 = 0 ∨ A.1 = A'.1
    · rw [ite_eq_left h]
      have hz : c.1 * (A.1 + A'.1) = 0 := by
        rcases h with h0 | hEq
        · rw [h0, zero_mul]
        · rw [(hchar2 _ _).2 hEq, mul_zero]
      simp [hz, addSign]
    · rw [ite_eq_right h]
      push Not at h
      have hne : c.1 * (A.1 + A'.1) ≠ 0 := mul_ne_zero h.1 (fun hz => h.2 ((hchar2 _ _).1 hz))
      exact sum_addSign_mul ψ hψ _ hne
  have h2 : ∑ b₁ : Q, addSign ψ (c.2 * (A.2 + A'.2) * b₁) =
      if c.2 = 0 ∨ A.2 = A'.2 then (Fintype.card Q : ℝ) else 0 := by
    by_cases h : c.2 = 0 ∨ A.2 = A'.2
    · rw [ite_eq_left h]
      have hz : c.2 * (A.2 + A'.2) = 0 := by
        rcases h with h0 | hEq
        · rw [h0, zero_mul]
        · rw [(hchar2 _ _).2 hEq, mul_zero]
      simp [hz, addSign]
    · rw [ite_eq_right h]
      push Not at h
      have hne : c.2 * (A.2 + A'.2) ≠ 0 := mul_ne_zero h.1 (fun hz => h.2 ((hchar2 _ _).1 hz))
      exact sum_addSign_mul ψ hψ _ hne
  rw [h1, h2]
  by_cases hc1 : c.1 = 0 ∨ A.1 = A'.1 <;> by_cases hc2 : c.2 = 0 ∨ A.2 = A'.2 <;>
    simp [hc1, hc2, sq]

/-- **Operator-norm bound for nonzero link modes (`64X (20)`):**
for every `c ≠ 0` and any `u, v : Q² → ℝ`,
`(∑_{A, B} u(A) M_c(A, B) v(B))² ≤ q³ (∑_A u(A)²) (∑_B v(B)²)`. -/
theorem linkKernel_operator_norm_sq {Q : Type*} [Field Q] [Fintype Q] [DecidableEq Q] [CharP Q 2]
    (ψ : Q →+ ZMod 2) (hψ : ∃ u : Q, ψ u = 1) (c : Q × Q) (hc : c ≠ 0)
    (u v : Q × Q → ℝ) :
    (∑ A : Q × Q, ∑ B : Q × Q, u A * linkKernel ψ c A B * v B) ^ 2 ≤
      (Fintype.card Q : ℝ) ^ 3 * (∑ A : Q × Q, u A ^ 2) * (∑ B : Q × Q, v B ^ 2) := by
  set q : ℝ := (Fintype.card Q : ℝ)
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hcs : (∑ B : Q × Q, (∑ A : Q × Q, u A * linkKernel ψ c A B) * v B) ^ 2 ≤
      (∑ B : Q × Q, (∑ A : Q × Q, u A * linkKernel ψ c A B) ^ 2) * (∑ B : Q × Q, v B ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hlhs : ∑ A : Q × Q, ∑ B : Q × Q, u A * linkKernel ψ c A B * v B =
      ∑ B : Q × Q, (∑ A : Q × Q, u A * linkKernel ψ c A B) * v B := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => by rw [Finset.sum_mul]
  rw [hlhs]
  have hgram_sum : ∑ B : Q × Q, (∑ A : Q × Q, u A * linkKernel ψ c A B) ^ 2 =
      ∑ A : Q × Q, ∑ A' : Q × Q, u A * u A' *
        (∑ B : Q × Q, linkKernel ψ c A B * linkKernel ψ c A' B) := by
    have hsq : ∀ B : Q × Q, (∑ A : Q × Q, u A * linkKernel ψ c A B) ^ 2 =
        ∑ A : Q × Q, ∑ A' : Q × Q, u A * u A' * (linkKernel ψ c A B * linkKernel ψ c A' B) := by
      intro B
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun A' _ => by ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A' _ => by rw [← Finset.mul_sum]
  -- Bound the Gram quadratic form by `q³ * ∑_A u(A)²`.
  have hquad : ∑ B : Q × Q, (∑ A : Q × Q, u A * linkKernel ψ c A B) ^ 2 ≤
      q ^ 3 * ∑ A : Q × Q, u A ^ 2 := by
    rw [hgram_sum]
    simp_rw [linkKernel_gram ψ hψ c]
    by_cases hc1 : c.1 = 0
    · have hc2 : c.2 ≠ 0 := fun h2 => hc (Prod.ext hc1 h2)
      have hsimp : ∀ A A' : Q × Q,
          (if (c.1 = 0 ∨ A.1 = A'.1) ∧ (c.2 = 0 ∨ A.2 = A'.2) then (Fintype.card Q : ℝ) ^ 2 else 0) =
          if A.2 = A'.2 then q ^ 2 else 0 := by
        intro A A'; simp [hc1, hc2, q]
      simp_rw [hsimp]
      have hcol : ∑ A : Q × Q, ∑ A' : Q × Q, u A * u A' * (if A.2 = A'.2 then q ^ 2 else 0) =
          q ^ 2 * ∑ a₂ : Q, (∑ a₁ : Q, u (a₁, a₂)) ^ 2 := by
        rw [Fintype.sum_prod_type_right]
        simp_rw [Fintype.sum_prod_type_right]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        have hinner : ∑ a₁ : Q, ∑ a₂' : Q, ∑ a₁' : Q,
            u (a₁, a₂) * u (a₁', a₂') * (if a₂ = a₂' then q ^ 2 else 0) =
            ∑ a₁ : Q, ∑ a₁' : Q, u (a₁, a₂) * u (a₁', a₂) * q ^ 2 := by
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_eq_single a₂]
          · simp
          · intro a₂' _ hne; exact Finset.sum_eq_zero fun a₁' _ => by rw [ite_eq_right (Ne.symm hne), mul_zero]
          · intro ha₂; exact absurd (Finset.mem_univ a₂) ha₂
        rw [hinner, sq (∑ a₁ : Q, u (a₁, a₂)), Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₁' _ => by ring
      rw [hcol]
      have hcs2 : ∑ a₂ : Q, (∑ a₁ : Q, u (a₁, a₂)) ^ 2 ≤
          q * ∑ a₂ : Q, ∑ a₁ : Q, u (a₁, a₂) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun a₂ _ => ?_
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Q)
          (fun _ => (1 : ℝ)) (fun a₁ => u (a₁, a₂))
        simpa [q] using this
      calc q ^ 2 * ∑ a₂ : Q, (∑ a₁ : Q, u (a₁, a₂)) ^ 2
          ≤ q ^ 2 * (q * ∑ a₂ : Q, ∑ a₁ : Q, u (a₁, a₂) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs2 (by positivity)
        _ = q ^ 3 * ∑ A : Q × Q, u A ^ 2 := by
            rw [Fintype.sum_prod_type_right (fun A : Q × Q => u A ^ 2)]; ring
    · by_cases hc2 : c.2 = 0
      · have hsimp : ∀ A A' : Q × Q,
            (if (c.1 = 0 ∨ A.1 = A'.1) ∧ (c.2 = 0 ∨ A.2 = A'.2) then (Fintype.card Q : ℝ) ^ 2 else 0) =
            if A.1 = A'.1 then q ^ 2 else 0 := by
          intro A A'; simp [hc1, hc2, q]
        simp_rw [hsimp]
        have hrow : ∑ A : Q × Q, ∑ A' : Q × Q, u A * u A' * (if A.1 = A'.1 then q ^ 2 else 0) =
            q ^ 2 * ∑ a₁ : Q, (∑ a₂ : Q, u (a₁, a₂)) ^ 2 := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          have hinner : ∑ a₂ : Q, ∑ a₁' : Q, ∑ a₂' : Q,
              u (a₁, a₂) * u (a₁', a₂') * (if a₁ = a₁' then q ^ 2 else 0) =
              ∑ a₂ : Q, ∑ a₂' : Q, u (a₁, a₂) * u (a₁, a₂') * q ^ 2 := by
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.sum_eq_single a₁]
            · simp
            · intro a₁' _ hne; exact Finset.sum_eq_zero fun a₂' _ => by rw [ite_eq_right (Ne.symm hne), mul_zero]
            · intro ha₁; exact absurd (Finset.mem_univ a₁) ha₁
          rw [hinner, sq (∑ a₂ : Q, u (a₁, a₂)), Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂' _ => by ring
        rw [hrow]
        have hcs2 : ∑ a₁ : Q, (∑ a₂ : Q, u (a₁, a₂)) ^ 2 ≤
            q * ∑ a₁ : Q, ∑ a₂ : Q, u (a₁, a₂) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun a₁ _ => ?_
          have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Q)
            (fun _ => (1 : ℝ)) (fun a₂ => u (a₁, a₂))
          simpa [q] using this
        calc q ^ 2 * ∑ a₁ : Q, (∑ a₂ : Q, u (a₁, a₂)) ^ 2
            ≤ q ^ 2 * (q * ∑ a₁ : Q, ∑ a₂ : Q, u (a₁, a₂) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs2 (by positivity)
          _ = q ^ 3 * ∑ A : Q × Q, u A ^ 2 := by
              rw [Fintype.sum_prod_type (fun A : Q × Q => u A ^ 2)]; ring
      · have hsimp : ∀ A A' : Q × Q,
            (if (c.1 = 0 ∨ A.1 = A'.1) ∧ (c.2 = 0 ∨ A.2 = A'.2) then (Fintype.card Q : ℝ) ^ 2 else 0) =
            if A = A' then q ^ 2 else 0 := by
          intro A A'; simp [hc1, hc2, Prod.ext_iff, q]
        simp_rw [hsimp]
        have hdiag : ∑ A : Q × Q, ∑ A' : Q × Q, u A * u A' * (if A = A' then q ^ 2 else 0) =
            q ^ 2 * ∑ A : Q × Q, u A ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.sum_eq_single A]
          · simp; ring
          · intro A' _ hne; rw [ite_eq_right (Ne.symm hne), mul_zero]
          · intro hA; exact absurd (Finset.mem_univ A) hA
        rw [hdiag]
        have hq1 : (1 : ℝ) ≤ q := by
          have : 1 ≤ Fintype.card Q := Fintype.card_pos
          dsimp [q]
          exact_mod_cast this
        have hq23 : q ^ 2 ≤ q ^ 3 := by nlinarith [sq_nonneg q]
        exact mul_le_mul_of_nonneg_right hq23 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc (∑ B : Q × Q, (∑ A : Q × Q, u A * linkKernel ψ c A B) * v B) ^ 2
      ≤ (∑ B : Q × Q, (∑ A : Q × Q, u A * linkKernel ψ c A B) ^ 2) * (∑ B : Q × Q, v B ^ 2) := hcs
    _ ≤ (q ^ 3 * ∑ A : Q × Q, u A ^ 2) * (∑ B : Q × Q, v B ^ 2) :=
        mul_le_mul_of_nonneg_right hquad (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Full link local mixing (`64X` Loop 6):** for centered functions `f, g : Q² × Q² → ℝ` on the
two right-orbit labels `(B, C)` and `(A, C + bilin(A, B))` inside `K₃`,
`(∑_{A, B, C} f(B, C) g(A, C + bilin(A, B)))² ≤ q³ (∑_{B, C} f²) (∑_{A, C} g²)`,
which in uniform-average normalization is `|𝔼[f · g]| ≤ q^{-1/2} ‖f‖₂ ‖g‖₂`! -/
theorem link_local_mixing_sq {Q : Type*} [Field Q] [Fintype Q] [DecidableEq Q] [CharP Q 2]
    (ψ : Q →+ ZMod 2) (hψ : ∃ u : Q, ψ u = 1)
    (f g : (Q × Q) × (Q × Q) → ℝ)
    (hf0 : ∑ x : (Q × Q) × (Q × Q), f x = 0) :
    (∑ A : Q × Q, ∑ B : Q × Q, ∑ C : Q × Q,
      f (B, C) * g (A, (C.1 + A.1 * B.2, C.2 + A.2 * B.1))) ^ 2 ≤
      (Fintype.card Q : ℝ) ^ 3 *
        (∑ x : (Q × Q) × (Q × Q), f x ^ 2) *
        (∑ x : (Q × Q) × (Q × Q), g x ^ 2) := by
  set q : ℝ := (Fintype.card Q : ℝ)
  have hqpos : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have hchar2 : ∀ x y : Q, x + y = 0 ↔ x = y := by
    intro x y
    have h2 : ∀ z : Q, z + z = 0 := fun z => by
      have h20 : (2 : Q) = 0 := by simpa using CharP.cast_eq_zero Q 2
      calc z + z = (2 : Q) * z := by ring
        _ = 0 := by rw [h20, zero_mul]
    constructor
    · intro h
      calc x = x + (y + y) := by rw [h2, add_zero]
        _ = (x + y) + y := by rw [add_assoc]
        _ = y := by rw [h, zero_add]
    · rintro rfl; exact h2 x
  let fhat : (Q × Q) → (Q × Q) → ℝ := fun c B =>
    ∑ C : Q × Q, f (B, C) * addSign ψ (c.1 * C.1 + c.2 * C.2)
  let ghat : (Q × Q) → (Q × Q) → ℝ := fun c A =>
    ∑ C : Q × Q, g (A, C) * addSign ψ (c.1 * C.1 + c.2 * C.2)
  have hortho : ∀ w : Q × Q, ∑ c : Q × Q, addSign ψ (c.1 * w.1 + c.2 * w.2) =
      if w = 0 then q ^ 2 else 0 := by
    intro w
    have hsep : ∀ c : Q × Q, addSign ψ (c.1 * w.1 + c.2 * w.2) =
        addSign ψ (w.1 * c.1) * addSign ψ (w.2 * c.2) := by
      intro c; rw [addSign_add, mul_comm c.1, mul_comm c.2]
    simp_rw [hsep, Fintype.sum_prod_type]
    have hprod : ∑ c₁ : Q, ∑ c₂ : Q, addSign ψ (w.1 * c₁) * addSign ψ (w.2 * c₂) =
        (∑ c₁ : Q, addSign ψ (w.1 * c₁)) * (∑ c₂ : Q, addSign ψ (w.2 * c₂)) :=
      (Finset.sum_mul_sum _ _ _ _).symm
    rw [hprod]
    have h1 : ∑ c₁ : Q, addSign ψ (w.1 * c₁) = if w.1 = 0 then q else 0 := by
      by_cases hw : w.1 = 0
      · simp [hw, addSign, q]
      · rw [ite_eq_right hw]; exact sum_addSign_mul ψ hψ w.1 hw
    have h2 : ∑ c₂ : Q, addSign ψ (w.2 * c₂) = if w.2 = 0 then q else 0 := by
      by_cases hw : w.2 = 0
      · simp [hw, addSign, q]
      · rw [ite_eq_right hw]; exact sum_addSign_mul ψ hψ w.2 hw
    rw [h1, h2]
    by_cases h10 : w.1 = 0 <;> by_cases h20 : w.2 = 0 <;>
      simp [h10, h20, Prod.ext_iff, sq]
  have hexpand : q ^ 2 * (∑ A : Q × Q, ∑ B : Q × Q, ∑ C : Q × Q,
      f (B, C) * g (A, (C.1 + A.1 * B.2, C.2 + A.2 * B.1))) =
      ∑ c : Q × Q, ∑ A : Q × Q, ∑ B : Q × Q, ghat c A * linkKernel ψ c A B * fhat c B := by
    have hrhs_c : ∀ (c A B : Q × Q), ghat c A * linkKernel ψ c A B * fhat c B =
        ∑ C : Q × Q, ∑ C' : Q × Q, f (B, C) * g (A, C') *
          addSign ψ (c.1 * (C.1 + A.1 * B.2 + C'.1) + c.2 * (C.2 + A.2 * B.1 + C'.2)) := by
      intro c A B
      have h1 : ghat c A * linkKernel ψ c A B * fhat c B =
          ∑ C : Q × Q, ∑ C' : Q × Q,
            (g (A, C') * addSign ψ (c.1 * C'.1 + c.2 * C'.2)) * linkKernel ψ c A B *
              (f (B, C) * addSign ψ (c.1 * C.1 + c.2 * C.2)) := by
        simp only [ghat, fhat, Finset.sum_mul, Finset.mul_sum]
      rw [h1]
      refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun C' _ => ?_
      have hsign : addSign ψ (c.1 * C'.1 + c.2 * C'.2) *
          linkKernel ψ c A B * addSign ψ (c.1 * C.1 + c.2 * C.2) =
          addSign ψ (c.1 * (C.1 + A.1 * B.2 + C'.1) + c.2 * (C.2 + A.2 * B.1 + C'.2)) := by
        unfold linkKernel
        rw [← addSign_add, ← addSign_add]
        congr 1; ring
      calc g (A, C') * addSign ψ (c.1 * C'.1 + c.2 * C'.2) * linkKernel ψ c A B *
              (f (B, C) * addSign ψ (c.1 * C.1 + c.2 * C.2))
          = f (B, C) * g (A, C') * (addSign ψ (c.1 * C'.1 + c.2 * C'.2) *
              linkKernel ψ c A B * addSign ψ (c.1 * C.1 + c.2 * C.2)) := by ring
        _ = _ := by rw [hsign]
    have hreord : ∑ c : Q × Q, ∑ A : Q × Q, ∑ B : Q × Q,
        ghat c A * linkKernel ψ c A B * fhat c B =
        ∑ A : Q × Q, ∑ B : Q × Q, ∑ C : Q × Q, ∑ C' : Q × Q, ∑ c : Q × Q,
          f (B, C) * g (A, C') *
            addSign ψ (c.1 * (C.1 + A.1 * B.2 + C'.1) + c.2 * (C.2 + A.2 * B.1 + C'.2)) := by
      simp_rw [hrhs_c]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C _ => ?_
      rw [Finset.sum_comm]
    rw [hreord, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    have hfact : ∀ C' : Q × Q,
        ∑ c : Q × Q, f (B, C) * g (A, C') *
          addSign ψ (c.1 * (C.1 + A.1 * B.2 + C'.1) + c.2 * (C.2 + A.2 * B.1 + C'.2)) =
        f (B, C) * g (A, C') *
          (if (C.1 + A.1 * B.2 + C'.1, C.2 + A.2 * B.1 + C'.2) = (0 : Q × Q) then q ^ 2 else 0) := by
      intro C'
      rw [← Finset.mul_sum]
      exact congrArg (f (B, C) * g (A, C') * ·) (hortho (C.1 + A.1 * B.2 + C'.1, C.2 + A.2 * B.1 + C'.2))
    simp_rw [hfact]
    symm
    rw [Finset.sum_eq_single (C.1 + A.1 * B.2, C.2 + A.2 * B.1)]
    · have h01 : C.1 + A.1 * B.2 + (C.1 + A.1 * B.2) = 0 := (hchar2 _ _).2 rfl
      have h02 : C.2 + A.2 * B.1 + (C.2 + A.2 * B.1) = 0 := (hchar2 _ _).2 rfl
      simp [Prod.ext_iff, h01, h02]; ring
    · intro C' _ hne
      have hne0 : (C.1 + A.1 * B.2 + C'.1, C.2 + A.2 * B.1 + C'.2) ≠ (0 : Q × Q) := by
        intro h0
        apply hne
        exact Prod.ext ((hchar2 _ _).1 (congrArg Prod.fst h0)).symm
          ((hchar2 _ _).1 (congrArg Prod.snd h0)).symm
      simp [hne0]
    · simp
  have hmode0 : ∑ A : Q × Q, ∑ B : Q × Q, ghat 0 A * linkKernel ψ 0 A B * fhat 0 B = 0 := by
    have hfsum : ∑ B : Q × Q, fhat 0 B = 0 := by
      simpa [fhat, addSign, Fintype.sum_prod_type] using hf0
    have h0 : ∀ A B : Q × Q, ghat 0 A * linkKernel ψ 0 A B * fhat 0 B = ghat 0 A * fhat 0 B := by
      intro A B; simp [linkKernel, addSign]
    simp_rw [h0, ← Finset.mul_sum, hfsum, mul_zero, Finset.sum_const_zero]
  have hparseval : ∀ (h : (Q × Q) × (Q × Q) → ℝ),
      ∑ c : Q × Q, ∑ X : Q × Q, (∑ C : Q × Q, h (X, C) * addSign ψ (c.1 * C.1 + c.2 * C.2)) ^ 2 =
      q ^ 2 * ∑ x : (Q × Q) × (Q × Q), h x ^ 2 := by
    intro h
    rw [Finset.sum_comm]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    have hsq : ∀ c : Q × Q, (∑ C : Q × Q, h (X, C) * addSign ψ (c.1 * C.1 + c.2 * C.2)) ^ 2 =
        ∑ C : Q × Q, ∑ C' : Q × Q, h (X, C) * h (X, C') *
          addSign ψ (c.1 * (C.1 + C'.1) + c.2 * (C.2 + C'.2)) := by
      intro c
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun C' _ => ?_
      have hs : addSign ψ (c.1 * C.1 + c.2 * C.2) * addSign ψ (c.1 * C'.1 + c.2 * C'.2) =
          addSign ψ (c.1 * (C.1 + C'.1) + c.2 * (C.2 + C'.2)) := by
        rw [← addSign_add]; congr 1; ring
      calc h (X, C) * addSign ψ (c.1 * C.1 + c.2 * C.2) *
              (h (X, C') * addSign ψ (c.1 * C'.1 + c.2 * C'.2))
          = h (X, C) * h (X, C') *
              (addSign ψ (c.1 * C.1 + c.2 * C.2) * addSign ψ (c.1 * C'.1 + c.2 * C'.2)) := by ring
        _ = _ := by rw [hs]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext C; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    have hC' : ∀ C' : Q × Q,
        ∑ c : Q × Q, h (X, C) * h (X, C') * addSign ψ (c.1 * (C.1 + C'.1) + c.2 * (C.2 + C'.2)) =
        h (X, C) * h (X, C') * (if (C.1 + C'.1, C.2 + C'.2) = (0 : Q × Q) then q ^ 2 else 0) := by
      intro C'
      rw [← Finset.mul_sum]
      exact congrArg (h (X, C) * h (X, C') * ·) (hortho (C.1 + C'.1, C.2 + C'.2))
    simp_rw [hC']
    rw [Finset.sum_eq_single C]
    · have h1 : C.1 + C.1 = 0 := (hchar2 _ _).2 rfl
      have h2 : C.2 + C.2 = 0 := (hchar2 _ _).2 rfl
      simp [Prod.ext_iff, h1, h2]; ring
    · intro C' _ hne
      have hne0 : (C.1 + C'.1, C.2 + C'.2) ≠ (0 : Q × Q) := by
        intro h0; apply hne
        exact Prod.ext ((hchar2 _ _).1 (congrArg Prod.fst h0)).symm
          ((hchar2 _ _).1 (congrArg Prod.snd h0)).symm
      simp [hne0]
    · simp
  -- Bound the sum over `c ≠ 0` via per-mode operator norm and Cauchy–Schwarz across modes.
  set S_tot := ∑ A : Q × Q, ∑ B : Q × Q, ∑ C : Q × Q,
    f (B, C) * g (A, (C.1 + A.1 * B.2, C.2 + A.2 * B.1))
  have hS_eq : q ^ 2 * S_tot =
      ∑ c ∈ Finset.univ.erase (0 : Q × Q),
        ∑ A : Q × Q, ∑ B : Q × Q, ghat c A * linkKernel ψ c A B * fhat c B := by
    rw [hexpand, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Q × Q)), hmode0, zero_add]
  have habs_le : |q ^ 2 * S_tot| ≤
      ∑ c ∈ Finset.univ.erase (0 : Q × Q),
        Real.sqrt (q ^ 3) * Real.sqrt (∑ A : Q × Q, ghat c A ^ 2) *
          Real.sqrt (∑ B : Q × Q, fhat c B ^ 2) := by
    rw [hS_eq]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c hc => ?_)
    have hsq := linkKernel_operator_norm_sq ψ hψ c (Finset.ne_of_mem_erase hc) (ghat c) (fhat c)
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt ((∑ A, ∑ B, ghat c A * linkKernel ψ c A B * fhat c B) ^ 2)
        ≤ Real.sqrt (q ^ 3 * (∑ A, ghat c A ^ 2) * (∑ B, fhat c B ^ 2)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (q ^ 3) * Real.sqrt (∑ A, ghat c A ^ 2) *
            Real.sqrt (∑ B, fhat c B ^ 2) := by
          rw [Real.sqrt_mul (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
            Real.sqrt_mul (by positivity)]
  have hcs_modes :
      (∑ c ∈ Finset.univ.erase (0 : Q × Q),
        Real.sqrt (∑ A : Q × Q, ghat c A ^ 2) * Real.sqrt (∑ B : Q × Q, fhat c B ^ 2)) ^ 2 ≤
      (∑ c ∈ Finset.univ.erase (0 : Q × Q), ∑ A : Q × Q, ghat c A ^ 2) *
      (∑ c ∈ Finset.univ.erase (0 : Q × Q), ∑ B : Q × Q, fhat c B ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase (0 : Q × Q))
      (fun c => Real.sqrt (∑ A : Q × Q, ghat c A ^ 2))
      (fun c => Real.sqrt (∑ B : Q × Q, fhat c B ^ 2))
    refine le_trans h ?_
    refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · exact Finset.sum_le_sum fun c _ => le_of_eq (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · exact Finset.sum_le_sum fun c _ => le_of_eq (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsub_g : ∑ c ∈ Finset.univ.erase (0 : Q × Q), ∑ A : Q × Q, ghat c A ^ 2 ≤
      q ^ 2 * ∑ x : (Q × Q) × (Q × Q), g x ^ 2 := by
    rw [← hparseval g]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsub_f : ∑ c ∈ Finset.univ.erase (0 : Q × Q), ∑ B : Q × Q, fhat c B ^ 2 ≤
      q ^ 2 * ∑ x : (Q × Q) × (Q × Q), f x ^ 2 := by
    rw [← hparseval f]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hq4_sq : (q ^ 2 * S_tot) ^ 2 ≤
      q ^ 4 * (q ^ 3 * (∑ x, f x ^ 2) * (∑ x, g x ^ 2)) := by
    have hfac : ∑ c ∈ Finset.univ.erase (0 : Q × Q),
        Real.sqrt (q ^ 3) * Real.sqrt (∑ A, ghat c A ^ 2) * Real.sqrt (∑ B, fhat c B ^ 2) =
        Real.sqrt (q ^ 3) * ∑ c ∈ Finset.univ.erase (0 : Q × Q),
          Real.sqrt (∑ A, ghat c A ^ 2) * Real.sqrt (∑ B, fhat c B ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hfac] at habs_le
    have hsq1 : (q ^ 2 * S_tot) ^ 2 ≤
        (Real.sqrt (q ^ 3) * ∑ c ∈ Finset.univ.erase (0 : Q × Q),
          Real.sqrt (∑ A, ghat c A ^ 2) * Real.sqrt (∑ B, fhat c B ^ 2)) ^ 2 := by
      rw [← sq_abs (q ^ 2 * S_tot)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    rw [mul_pow (Real.sqrt (q ^ 3)), Real.sq_sqrt (by positivity)] at hsq1
    have hprod_le : (∑ c ∈ Finset.univ.erase (0 : Q × Q), ∑ A, ghat c A ^ 2) *
        (∑ c ∈ Finset.univ.erase (0 : Q × Q), ∑ B, fhat c B ^ 2) ≤
        (q ^ 2 * ∑ x, g x ^ 2) * (q ^ 2 * ∑ x, f x ^ 2) :=
      mul_le_mul hsub_g hsub_f
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    calc (q ^ 2 * S_tot) ^ 2
        ≤ q ^ 3 * ((q ^ 2 * ∑ x, g x ^ 2) * (q ^ 2 * ∑ x, f x ^ 2)) :=
          le_trans hsq1 (mul_le_mul_of_nonneg_left (le_trans hcs_modes hprod_le) (by positivity))
      _ = q ^ 4 * (q ^ 3 * (∑ x, f x ^ 2) * (∑ x, g x ^ 2)) := by ring
  have hq4_pos : 0 < q ^ 4 := by positivity
  rw [mul_pow] at hq4_sq
  have hq4_eq : (q ^ 2) ^ 2 = q ^ 4 := by ring
  rw [hq4_eq] at hq4_sq
  exact le_of_mul_le_mul_left hq4_sq hq4_pos

/-- **Global mixing spectral bound (`64X (21)`):**
for a self-adjoint operator `P` on a finite-dimensional real inner product space `E` satisfying
`⟨g₀, P g₀⟩ ≤ (1 - η) ‖P g₀‖² + η ‖g₀‖²` (with `0 ≤ η < 1`), every eigenvalue `λ < 1` satisfies
`λ ≤ η / (1 - η)`, and every `g₀` orthogonal to the `1`-eigenspace satisfies
`⟨g₀, P g₀⟩ ≤ (η / (1 - η)) ‖g₀‖²`. -/
theorem global_mixing_eigenvalue_le {η lam : ℝ} (hη1 : η < 1) (hlam : lam < 1)
    (hineq : lam ≤ (1 - η) * lam ^ 2 + η) :
    lam ≤ η / (1 - η) := by
  have h1m : 0 < 1 - η := by linarith
  have hfac : (1 - lam) * ((1 - η) * lam - η) ≤ 0 := by nlinarith
  have h1mlam : 0 < 1 - lam := by linarith
  have hle : (1 - η) * lam - η ≤ 0 := by nlinarith
  rw [le_div_iff₀ h1m]; linarith

theorem global_mixing_quadratic_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : E →ₗ[ℝ] E) (hP : P.IsSymmetric)
    (hcontr : ∀ v : E, ‖P v‖ ≤ ‖v‖)
    {η : ℝ} (hη1 : η < 1)
    (hquad : ∀ g : E, inner ℝ g (P g) ≤ (1 - η) * ‖P g‖ ^ 2 + η * ‖g‖ ^ 2)
    (g : E) (hg : ∀ v : E, P v = v → inner ℝ v g = 0) :
    inner ℝ g (P g) ≤ (η / (1 - η)) * ‖g‖ ^ 2 := by
  set n := Module.finrank ℝ E
  let b := hP.eigenvectorBasis (rfl : Module.finrank ℝ E = n)
  have hdecomp : inner ℝ g (P g) = ∑ i : Fin n, hP.eigenvalues rfl i * (inner ℝ (b i) g) ^ 2 := by
    rw [← b.sum_inner_mul_inner g (P g)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsym : inner ℝ (b i) (P g) = inner ℝ (P (b i)) g := (hP (b i) g).symm
    rw [hsym, hP.apply_eigenvectorBasis rfl i, inner_smul_left, real_inner_comm g (b i)]
    simp only [RCLike.conj_to_real, RCLike.ofReal_real_eq_id, id_eq]; ring
  have hnorm : ‖g‖ ^ 2 = ∑ i : Fin n, (inner ℝ (b i) g) ^ 2 := by
    have := b.sum_sq_norm_inner_right g
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  rw [hdecomp, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hev1 : hP.eigenvalues rfl i = 1
  · have hfix : P (b i) = b i := by
      have h := hP.apply_eigenvectorBasis rfl i
      simp only [RCLike.ofReal_real_eq_id, id_eq] at h
      rw [hev1, one_smul] at h
      exact h
    rw [hg (b i) hfix]; simp
  · have hbi_norm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hev_le_one : hP.eigenvalues rfl i ≤ 1 := by
      have hc := hcontr (b i)
      rw [hP.apply_eigenvectorBasis rfl i, norm_smul, hbi_norm, mul_one, Real.norm_eq_abs] at hc
      exact le_trans (le_abs_self _) hc
    have hev_lt : hP.eigenvalues rfl i < 1 := lt_of_le_of_ne hev_le_one hev1
    have hineq := hquad (b i)
    rw [hP.apply_eigenvectorBasis rfl i, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, hbi_norm, mul_one, Real.norm_eq_abs, sq_abs] at hineq
    simp only [one_pow, mul_one] at hineq
    have hlam := global_mixing_eigenvalue_le hη1 hev_lt hineq
    exact mul_le_mul_of_nonneg_right hlam (sq_nonneg _)

/-- **Marked-vertex local density bound (`64X (22)`):**
if `0 ≤ u, v ≤ 1`, `max u v > 0`, and `δ₀ * max u v ≤ w ≤ u * v + η * √(u * v)`,
then `min u v ≥ δ₀ - η` and `w ≥ δ₀ * (δ₀ - η)`. -/
theorem marked_vertex_density {δ₀ η u v w : ℝ}
    (hδ0 : 0 ≤ δ₀) (hη0 : 0 ≤ η) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hmax : 0 < max u v)
    (hw1 : δ₀ * max u v ≤ w) (hw2 : w ≤ u * v + η * Real.sqrt (u * v)) :
    δ₀ - η ≤ min u v ∧ δ₀ * (δ₀ - η) ≤ w := by
  have hmin : δ₀ - η ≤ min u v := by
    rcases le_total v u with hvu | huv
    · have hmax_eq : max u v = u := max_eq_left hvu
      have hmin_eq : min u v = v := min_eq_right hvu
      rw [hmax_eq] at hmax hw1
      rw [hmin_eq]
      have hsqrt : Real.sqrt (u * v) ≤ u := by
        calc Real.sqrt (u * v) ≤ Real.sqrt (u * u) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvu hu0)
          _ = u := Real.sqrt_mul_self hu0
      have hle : δ₀ * u ≤ u * (v + η) := by nlinarith
      nlinarith
    · have hmax_eq : max u v = v := max_eq_right huv
      have hmin_eq : min u v = u := min_eq_left huv
      rw [hmax_eq] at hmax hw1
      rw [hmin_eq]
      have hsqrt : Real.sqrt (u * v) ≤ v := by
        calc Real.sqrt (u * v) ≤ Real.sqrt (v * v) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right huv hv0)
          _ = v := Real.sqrt_mul_self hv0
      have hle : δ₀ * v ≤ v * (u + η) := by nlinarith
      nlinarith
  refine ⟨hmin, ?_⟩
  have hle : δ₀ - η ≤ max u v := le_trans hmin min_le_max
  exact le_trans (mul_le_mul_of_nonneg_left hle hδ0) hw1

/-- **Global minimum distance bound (`64X (23)`):**
if the marked-vertex density `α > 0` satisfies the spectral expansion inequality
`α * γ - α² ≤ (η / (1 - η)) * α * (1 - α)` with `γ = δ₀ - η`, and every marked vertex has point
density at least `δ₀ * (δ₀ - η)`, then `α ≥ δ₀ - η - η / (1 - η)` and the global support fraction
is at least `Δ = δ₀ * (δ₀ - η) * (δ₀ - η - η / (1 - η))`. Moreover, for `δ₀ = s⁻²`, `η = s⁻³`
and `s ≥ 4`, `Δ > 0`! -/
theorem global_distance_bound {δ₀ η α d_rel : ℝ}
    (hδ0 : 0 ≤ δ₀) (hη0 : 0 ≤ η) (hη1 : η < 1) (hηδ : η ≤ δ₀) (hα0 : 0 < α)
    (hspec : α * (δ₀ - η) - α ^ 2 ≤ (η / (1 - η)) * (α * (1 - α)))
    (havg : α * (δ₀ * (δ₀ - η)) ≤ d_rel) :
    δ₀ - η - η / (1 - η) ≤ α ∧
      δ₀ * (δ₀ - η) * (δ₀ - η - η / (1 - η)) ≤ d_rel := by
  have h1m : 0 < 1 - η := by linarith
  have hlam : 0 ≤ η / (1 - η) := div_nonneg hη0 h1m.le
  have hα_ge : δ₀ - η - η / (1 - η) ≤ α := by
    have h1 : (δ₀ - η) - α ≤ (η / (1 - η)) * (1 - α) := by
      have : α * ((δ₀ - η) - α) ≤ α * ((η / (1 - η)) * (1 - α)) := by linarith
      exact le_of_mul_le_mul_left this hα0
    have h2 : (η / (1 - η)) * (1 - α) ≤ η / (1 - η) := by nlinarith
    linarith
  refine ⟨hα_ge, ?_⟩
  have hδη : 0 ≤ δ₀ - η := by linarith
  calc δ₀ * (δ₀ - η) * (δ₀ - η - η / (1 - η))
      = (δ₀ - η - η / (1 - η)) * (δ₀ * (δ₀ - η)) := by ring
    _ ≤ α * (δ₀ * (δ₀ - η)) := mul_le_mul_of_nonneg_right hα_ge (mul_nonneg hδ0 hδη)
    _ ≤ d_rel := havg

theorem global_distance_pos_of_s_ge_4 {s : ℝ} (hs : 4 ≤ s) :
    let δ₀ := s⁻¹ ^ 2
    let η := s⁻¹ ^ 3
    0 < δ₀ * (δ₀ - η) * (δ₀ - η - η / (1 - η)) := by
  intro δ₀ η
  have hs0 : 0 < s := by linarith
  have hδ0 : 0 < δ₀ := by positivity
  have hη : 0 < η := by positivity
  have h1 : η < δ₀ := by
    simp only [δ₀, η]
    have hinv : s⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    have : s⁻¹ ^ 3 = s⁻¹ ^ 2 * s⁻¹ := by ring
    nlinarith [sq_pos_of_pos (inv_pos.2 hs0)]
  have hη1 : η < 1 := by
    have hinv : s⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    exact pow_lt_one₀ (inv_pos.2 hs0).le hinv (by norm_num)
  have h2 : η / (1 - η) < δ₀ - η := by
    rw [div_lt_iff₀ (by linarith)]
    have hclear : (δ₀ - η) * (1 - η) - η = s⁻¹ ^ 6 * ((s - 1) * (s ^ 3 - 1) - s ^ 3) := by
      simp only [δ₀, η]
      field_simp
    have hs2 : 16 ≤ s ^ 2 := by nlinarith
    have hs3 : 64 ≤ s ^ 3 := by nlinarith
    have hpoly : 0 < (s - 1) * (s ^ 3 - 1) - s ^ 3 := by
      have : (s - 1) * (s ^ 3 - 1) - s ^ 3 = (s - 2) * s ^ 3 - s + 1 := by ring
      nlinarith
    have hpos : 0 < s⁻¹ ^ 6 * ((s - 1) * (s ^ 3 - 1) - s ^ 3) := mul_pos (by positivity) hpoly
    linarith
  exact mul_pos (mul_pos hδ0 (by linarith)) (by linarith)

end LinkAndGlobalMixing

end LineSumCodesAndMixing

/-! ## §4 Unique-trace selector, adaptive full-witness privacy, and simultaneous upgrades (`64X (24)`) -/

section SelectorAndPrivacy

/-- Inner product (dot product) over `ZMod 2`. -/
def dot2 {N : ℕ} (u v : Fin N → ZMod 2) : ZMod 2 := ∑ i : Fin N, u i * v i

/-- Dual (orthogonal complement) binary linear code `C⊥`. -/
def dualCode {N : ℕ} (C : Submodule (ZMod 2) (Fin N → ZMod 2)) :
    Submodule (ZMod 2) (Fin N → ZMod 2) where
  carrier := { h | ∀ c ∈ C, dot2 h c = 0 }
  zero_mem' := by intro c _; simp [dot2]
  add_mem' := by
    intro h₁ h₂ hh₁ hh₂ c hc
    have e1 : dot2 h₁ c = 0 := hh₁ c hc
    have e2 : dot2 h₂ c = 0 := hh₂ c hc
    unfold dot2 at e1 e2 ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, e1, e2, add_zero]
  smul_mem' := by
    intro r h hh c hc
    have e1 : dot2 h c = 0 := hh c hc
    unfold dot2 at e1 ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, e1, mul_zero]

/-- Hamming weight of a binary vector. -/
def hammingWt {N : ℕ} (v : Fin N → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin N => v i ≠ 0).card

/-- Coordinatewise (Schur) product of two binary vectors. -/
def schurProd {N : ℕ} (u v : Fin N → ZMod 2) : Fin N → ZMod 2 := fun i => u i * v i

/-- **Dual Schur containment (`64X` Loop 6 after `(24)`):**
if `A₀ * B₀ ⊆ C₀`, then for every `a ∈ A₀` and `h ∈ C₀⊥`, `a * h ∈ B₀⊥`. -/
theorem schur_dual_mem {N : ℕ} {A₀ B₀ C₀ : Submodule (ZMod 2) (Fin N → ZMod 2)}
    (hschur : ∀ a ∈ A₀, ∀ b ∈ B₀, schurProd a b ∈ C₀)
    {a h : Fin N → ZMod 2} (ha : a ∈ A₀) (hh : h ∈ dualCode C₀) :
    schurProd a h ∈ dualCode B₀ := by
  intro b hb
  have hab : schurProd a b ∈ C₀ := hschur a ha b hb
  have h0 := hh (schurProd a b) hab
  unfold dot2 schurProd at h0 ⊢
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Distance-duality surjectivity (`64X` Loop 6):**
if every nonzero codeword of `C₀` has Hamming weight `≥ d_min`, then for any coordinate subset `S`
of size `< d_min`, the coordinate projection `dualCode C₀ → (S → ZMod 2)` is surjective! -/
theorem dual_proj_surjective_of_dist {N d_min : ℕ} (C₀ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hdist : ∀ c ∈ C₀, c ≠ 0 → d_min ≤ hammingWt c)
    (S : Finset (Fin N)) (hS : S.card < d_min) :
    Function.Surjective (fun (h : dualCode C₀) (i : S) => h.1 i.1) := by
  -- Define the restriction linear map `proj : dualCode C₀ →ₗ (S → ZMod 2)` and the zero-extension
  -- map `extS : (S → ZMod 2) →ₗ (Fin N → ZMod 2)`.
  let proj : dualCode C₀ →ₗ[ZMod 2] (S → ZMod 2) :=
    { toFun := fun h i => h.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Step 1: `finrank C₀ + finrank (dualCode C₀) = N` via `dot2` evaluation map.
  let bC := Module.finBasis (ZMod 2) C₀
  let evalC : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) C₀) → ZMod 2) :=
    { toFun := fun h j => dot2 h (bC j).1
      map_add' := fun h₁ h₂ => by
        ext j; simp [dot2, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r h => by
        ext j; simp [dot2, mul_assoc, ← Finset.mul_sum] }
  have hker_evalC : LinearMap.ker evalC = dualCode C₀ := by
    ext h
    simp only [LinearMap.mem_ker, evalC, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro h0 c hc
      have hrep := bC.sum_repr ⟨c, hc⟩
      have hc_eq : c = ∑ j, (bC.repr ⟨c, hc⟩ j) • (bC j).1 := by
        have hv : c = (∑ j, (bC.repr ⟨c, hc⟩ j) • bC j : C₀).1 := congrArg Subtype.val hrep.symm
        rw [Submodule.coe_sum] at hv
        exact hv
      rw [hc_eq]
      simp only [dot2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : dot2 h (bC j).1 = 0 := congrFun h0 j
      have : ∑ i : Fin N, h i * (bC.repr ⟨c, hc⟩ j * (bC j).1 i) =
          bC.repr ⟨c, hc⟩ j * dot2 h (bC j).1 := by
        rw [dot2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hj, mul_zero]
    · intro hh; ext j; exact hh (bC j).1 (bC j).2
  have hevalC_surj : Function.Surjective evalC := by
    let M : Matrix (Fin (Module.finrank (ZMod 2) C₀)) (Fin N) (ZMod 2) :=
      Matrix.of fun j i => (bC j).1 i
    have hMT_inj : LinearMap.ker (Matrix.mulVecLin M.transpose) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro v₁ v₂ hv
      have hsub : ∑ j, (v₁ j - v₂ j) • bC j = 0 := by
        apply Subtype.ext; ext i
        have hi := congrFun hv i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          M, Matrix.of_apply] at hi
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib,
          sub_eq_zero]
        simpa [mul_comm] using hi
      ext j
      exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 bC.linearIndependent _ hsub j)
    have hrank_eq : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin M)) =
        Module.finrank (ZMod 2) C₀ := by
      have h1 : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin M)) = M.rank := rfl
      rw [h1, ← Matrix.rank_transpose]
      have h2 : M.transpose.rank =
          Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin M.transpose)) := rfl
      rw [h2]
      have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M.transpose)
      rw [hMT_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
      exact hrn
    have heval_eq : evalC = Matrix.mulVecLin M := by
      ext h j; simp [evalC, dot2, Matrix.mulVec, dotProduct, M, mul_comm]
    rw [heval_eq]
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (by rw [hrank_eq, Module.finrank_fin_fun])
  have hdouble : dualCode (dualCode C₀) = C₀ := by
    have hle : C₀ ≤ dualCode (dualCode C₀) := by
      intro c hc h hh
      simpa [dot2, mul_comm] using hh c hc
    have hdim_dual : Module.finrank (ZMod 2) (dualCode C₀) + Module.finrank (ZMod 2) C₀ = N := by
      have hrn := LinearMap.finrank_range_add_finrank_ker evalC
      rw [LinearMap.range_eq_top.2 hevalC_surj, finrank_top, Module.finrank_fin_fun,
        Module.finrank_fin_fun, hker_evalC] at hrn
      omega
    let bD := Module.finBasis (ZMod 2) (dualCode C₀)
    let evalD : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) (dualCode C₀)) → ZMod 2) :=
      { toFun := fun c j => dot2 c (bD j).1
        map_add' := fun c₁ c₂ => by ext j; simp [dot2, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => by ext j; simp [dot2, mul_assoc, ← Finset.mul_sum] }
    have hker_evalD : LinearMap.ker evalD = dualCode (dualCode C₀) := by
      ext c
      simp only [LinearMap.mem_ker, evalD, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro h0 h hh
        have hc_eq : h = ∑ j, (bD.repr ⟨h, hh⟩ j) • (bD j).1 := by
          have hv : h = (∑ j, (bD.repr ⟨h, hh⟩ j) • bD j : dualCode C₀).1 :=
            congrArg Subtype.val (bD.sum_repr ⟨h, hh⟩).symm
          rw [Submodule.coe_sum] at hv
          exact hv
        rw [hc_eq]
        simp only [dot2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : dot2 c (bD j).1 = 0 := congrFun h0 j
        have : ∑ i : Fin N, c i * (bD.repr ⟨h, hh⟩ j * (bD j).1 i) =
            bD.repr ⟨h, hh⟩ j * dot2 c (bD j).1 := by
          rw [dot2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, hj, mul_zero]
      · intro hc; ext j; exact hc (bD j).1 (bD j).2
    let MD : Matrix (Fin (Module.finrank (ZMod 2) (dualCode C₀))) (Fin N) (ZMod 2) :=
      Matrix.of fun j i => (bD j).1 i
    have hMDT_inj : LinearMap.ker (Matrix.mulVecLin MD.transpose) = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro v₁ v₂ hv
      have hsub : ∑ j, (v₁ j - v₂ j) • bD j = 0 := by
        apply Subtype.ext; ext i
        have hi := congrFun hv i
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          MD, Matrix.of_apply] at hi
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib,
          sub_eq_zero]
        simpa [mul_comm] using hi
      ext j
      exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 bD.linearIndependent _ hsub j)
    have hrankD : Module.finrank (ZMod 2) (LinearMap.range evalD) =
        Module.finrank (ZMod 2) (dualCode C₀) := by
      have heq : evalD = Matrix.mulVecLin MD := by
        ext c j; simp [evalD, dot2, Matrix.mulVec, dotProduct, MD, mul_comm]
      rw [heq]
      have h1 : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin MD)) = MD.rank := rfl
      rw [h1, ← Matrix.rank_transpose]
      have h2 : MD.transpose.rank =
          Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin MD.transpose)) := rfl
      rw [h2]
      have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin MD.transpose)
      rw [hMDT_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
      exact hrn
    have hdim_dd : Module.finrank (ZMod 2) (dualCode (dualCode C₀)) = Module.finrank (ZMod 2) C₀ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker evalD
      rw [hrankD, hker_evalD, Module.finrank_fin_fun] at hrn
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hle hdim_dd.symm).symm
  -- If `proj` were not surjective, there would exist a nonzero annihilator `w : S → ZMod 2` of
  -- `proj.range`, whose zero-extension to `Fin N` would lie in `dualCode (dualCode C₀) = C₀`
  -- with Hamming weight `≤ |S| < d_min`, contradiction!
  by_contra hnsurj
  have hlt : LinearMap.range proj < ⊤ := lt_top_iff_ne_top.2 (fun h => hnsurj (LinearMap.range_eq_top.1 h))
  have hdim_lt : Module.finrank (ZMod 2) (LinearMap.range proj) < S.card := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    simpa [Module.finrank_fintype_fun_eq_card] using this
  -- Find a nonzero vector `w : S → ZMod 2` orthogonal to `proj.range`.
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.range proj)
  have hU_pos : 0 < Module.finrank (ZMod 2) U := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range proj) U
    rw [hU.sup_eq_top, hU.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hsum
    omega
  -- Take a linear functional vanishing on `proj.range` and nonzero on `U`, represented by `w : S → ZMod 2`.
  let bU := Module.finBasis (ZMod 2) U
  let projU : (S → ZMod 2) →ₗ[ZMod 2] U := Submodule.projectionOnto U (LinearMap.range proj) hU.symm
  let φ_func : (S → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => bU.repr (projU v) ⟨0, hU_pos⟩
      map_add' := fun u v => by simp [map_add]
      map_smul' := fun r v => by simp [map_smul] }
  let w : Fin N → ZMod 2 := fun i =>
    if hi : i ∈ S then φ_func (Pi.single (⟨i, hi⟩ : S) 1) else 0
  have hw_eval : ∀ v : S → ZMod 2, ∑ i : S, w i.1 * v i = φ_func v := by
    intro v
    have hv : v = ∑ i : S, v i • Pi.single i (1 : ZMod 2) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    simp [w, i.2]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hzero : φ_func (bU ⟨0, hU_pos⟩).1 = 0 := by
      rw [← hw_eval]; simp [hw0]
    have hone : φ_func (bU ⟨0, hU_pos⟩).1 = 1 := by
      have hp : projU (bU ⟨0, hU_pos⟩).1 = bU ⟨0, hU_pos⟩ :=
        Submodule.projectionOnto_apply_left hU.symm (bU ⟨0, hU_pos⟩)
      simp [φ_func, hp]
    rw [hzero] at hone
    exact zero_ne_one hone
  have hw_in_C : w ∈ C₀ := by
    rw [← hdouble]
    intro h hh
    have hdot : dot2 w h = ∑ i : S, w i.1 * proj ⟨h, hh⟩ i := by
      unfold dot2
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · rw [← Finset.sum_coe_sort S]; rfl
      · intro i _ hi; simp [w, hi]
    rw [hdot, hw_eval (proj ⟨h, hh⟩)]
    have hp0 : projU (proj ⟨h, hh⟩) = 0 :=
      Submodule.projectionOnto_apply_right hU.symm ⟨proj ⟨h, hh⟩, ⟨⟨h, hh⟩, rfl⟩⟩
    simp [φ_func, hp0]
  have hwt_le : hammingWt w ≤ S.card := by
    refine Finset.card_le_card ?_
    intro i hi
    have hwi := (Finset.mem_filter.1 hi).2
    by_contra hni
    exact hwi (by simp [w, hni])
  have hge := hdist w hw_in_C hw_ne
  omega

/-- **Uniform fiber count for small dual projections (`64X` Loop 6):**
under the hypotheses of `dual_proj_surjective_of_dist`, every output pattern `y : S → ZMod 2`
has the EXACT same number of preimages in `dualCode C₀` (specifically independent of `y`)! -/
theorem dual_proj_uniform_fibers {N d_min : ℕ} (C₀ : Submodule (ZMod 2) (Fin N → ZMod 2))
    [Fintype (dualCode C₀)]
    (hdist : ∀ c ∈ C₀, c ≠ 0 → d_min ≤ hammingWt c)
    (S : Finset (Fin N)) (hS : S.card < d_min) (y₁ y₂ : S → ZMod 2) :
    ((Finset.univ : Finset (dualCode C₀)).filter (fun h => (fun i : S => h.1 i.1) = y₁)).card =
    ((Finset.univ : Finset (dualCode C₀)).filter (fun h => (fun i : S => h.1 i.1) = y₂)).card := by
  obtain ⟨h₁, hh₁⟩ := dual_proj_surjective_of_dist C₀ hdist S hS y₁
  obtain ⟨h₂, hh₂⟩ := dual_proj_surjective_of_dist C₀ hdist S hS y₂
  refine Finset.card_bij (fun h _ => h + (h₂ - h₁)) ?_ ?_ ?_
  · intro h hh
    rw [Finset.mem_filter] at hh ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    ext i
    have h1 : h.1 i.1 = y₁ i := congrFun hh.2 i
    have h2 : h₁.1 i.1 = y₁ i := congrFun hh₁ i
    have h3 : h₂.1 i.1 = y₂ i := congrFun hh₂ i
    change h.1 i.1 + (h₂.1 i.1 - h₁.1 i.1) = y₂ i
    rw [h1, h2, h3]; ring
  · intro a _ b _ hab
    exact add_right_cancel hab
  · intro h hh
    rw [Finset.mem_filter] at hh
    refine ⟨h + (h₁ - h₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by abel⟩
    ext i
    have h1 : h.1 i.1 = y₂ i := congrFun hh.2 i
    have h2 : h₁.1 i.1 = y₁ i := congrFun hh₁ i
    have h3 : h₂.1 i.1 = y₂ i := congrFun hh₂ i
    change h.1 i.1 + (h₁.1 i.1 - h₂.1 i.1) = y₁ i
    rw [h1, h2, h3]; ring

/-- Code triple `(A₀, B₀, C₀)` with Schur product inclusion, common independent information set,
and independent check basis (`64X (24)`). -/
structure CodeTriple (N M rB d_min : ℕ) where
  A₀ : Submodule (ZMod 2) (Fin N → ZMod 2)
  B₀ : Submodule (ZMod 2) (Fin N → ZMod 2)
  C₀ : Submodule (ZMod 2) (Fin N → ZMod 2)
  schur_mem : ∀ a ∈ A₀, ∀ b ∈ B₀, schurProd a b ∈ C₀
  C₀_dist : ∀ c ∈ C₀, c ≠ 0 → d_min ≤ hammingWt c
  infoIdx : Fin M ↪ Fin N
  B₀_perp_indep : ∀ v ∈ dualCode B₀, (∀ i : Fin N, i ∉ Set.range infoIdx → v i = 0) → v = 0
  extA : (Fin M → ZMod 2) →ₗ[ZMod 2] A₀
  extA_info : ∀ (x : Fin M → ZMod 2) (j : Fin M), (extA x).1 (infoIdx j) = x j
  checkBasisB : (Fin rB → ZMod 2) ≃ₗ[ZMod 2] dualCode B₀

namespace CodeTriple

variable {N M rB d_min : ℕ} (T : CodeTriple N M rB d_min)

/-- Zero extension `J : (Fin M → ZMod 2) → (Fin N → ZMod 2)` supported on `infoIdx`. -/
noncomputable def zeroExt (y : Fin M → ZMod 2) : Fin N → ZMod 2 := fun i =>
  if h : ∃ j : Fin M, T.infoIdx j = i then y h.choose else 0

lemma zeroExt_info (y : Fin M → ZMod 2) (j : Fin M) :
    T.zeroExt y (T.infoIdx j) = y j := by
  unfold zeroExt
  have hex : ∃ k : Fin M, T.infoIdx k = T.infoIdx j := ⟨j, rfl⟩
  rw [dite_eq_left hex]
  congr 1
  exact T.infoIdx.injective hex.choose_spec

lemma zeroExt_off (y : Fin M → ZMod 2) {i : Fin N} (hi : i ∉ Set.range T.infoIdx) :
    T.zeroExt y i = 0 := by
  unfold zeroExt
  exact dite_eq_right hi

lemma zeroExt_add (y₁ y₂ : Fin M → ZMod 2) :
    T.zeroExt (y₁ + y₂) = T.zeroExt y₁ + T.zeroExt y₂ := by
  ext i
  by_cases hi : ∃ j : Fin M, T.infoIdx j = i
  · obtain ⟨j, rfl⟩ := hi
    simp [zeroExt_info]
  · simp [zeroExt_off T _ hi]

lemma zeroExt_sub (y₁ y₂ : Fin M → ZMod 2) :
    T.zeroExt (y₁ - y₂) = T.zeroExt y₁ - T.zeroExt y₂ := by
  ext i
  by_cases hi : ∃ j : Fin M, T.infoIdx j = i
  · obtain ⟨j, rfl⟩ := hi
    simp [zeroExt_info]
  · simp [zeroExt_off T _ hi]

/-- Printed record `z_c = a₀ + c · h₀ + J d_c` (`64X (24)`). -/
noncomputable def printedRecord (a₀ h₀ : Fin N → ZMod 2) (d₀ d₁ : Fin M → ZMod 2) (c : ZMod 2) :
    Fin N → ZMod 2 :=
  a₀ + c • h₀ + T.zeroExt (if c = 0 then d₀ else d₁)

/-- Selected wire `v_i = z_{X_i, i}` (`64X (24)`). -/
noncomputable def selectedWire (x : Fin M → ZMod 2) (a₀ h₀ : Fin N → ZMod 2)
    (d₀ d₁ : Fin M → ZMod 2) : Fin N → ZMod 2 :=
  fun i => T.printedRecord a₀ h₀ d₀ d₁ ((T.extA x).1 i) i

/-- Opposite (unselected) wire `v̄_i = z_{1 + X_i, i}`. -/
noncomputable def oppositeWire (x : Fin M → ZMod 2) (a₀ h₀ : Fin N → ZMod 2)
    (d₀ d₁ : Fin M → ZMod 2) : Fin N → ZMod 2 :=
  fun i => T.printedRecord a₀ h₀ d₀ d₁ (1 + (T.extA x).1 i) i

/-- Selected logical data `y(x, d₀, d₁) = d₀ + (d₀ + d₁) * x` (`64X (24)`). -/
def selectedData (x d₀ d₁ : Fin M → ZMod 2) : Fin M → ZMod 2 :=
  fun j => d₀ j + (d₀ j + d₁ j) * x j

/-- **Unique-trace existence and uniqueness (`64X (24)`):**
for every selector tag `x`, data `(d₀, d₁)`, and masks `a₀ ∈ B₀⊥, h₀ ∈ C₀⊥`, there is a UNIQUE
pair `(y, w)` satisfying `H_Bᵀ w = v + J y`, namely `y = d₀ + (d₀ + d₁) * x` and
`w = H_B⁻¹(a₀ + X * h₀)`! -/
theorem selector_trace_exists_unique (x d₀ d₁ : Fin M → ZMod 2)
    (a₀ : dualCode T.B₀) (h₀ : dualCode T.C₀) :
    ∃! p : (Fin M → ZMod 2) × (Fin rB → ZMod 2),
      (T.checkBasisB p.2).1 = T.selectedWire x a₀.1 h₀.1 d₀ d₁ + T.zeroExt p.1 := by
  let X := (T.extA x).1
  let y := selectedData x d₀ d₁
  have hXh : schurProd X h₀.1 ∈ dualCode T.B₀ :=
    schur_dual_mem T.schur_mem (T.extA x).2 h₀.2
  have hv_eq : T.selectedWire x a₀.1 h₀.1 d₀ d₁ + T.zeroExt y = a₀.1 + schurProd X h₀.1 := by
    ext i
    unfold selectedWire printedRecord schurProd
    by_cases hi : ∃ j : Fin M, T.infoIdx j = i
    · obtain ⟨j, rfl⟩ := hi
      have hXj : X (T.infoIdx j) = x j := T.extA_info x j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, X] at hXj ⊢
      rw [hXj, zeroExt_info, zeroExt_info]
      have hx_cases : ∀ (xj d0j d1j : ZMod 2),
          (if xj = 0 then d0j else d1j) + (d0j + (d0j + d1j) * xj) = 0 := by
        intro xj d0j d1j; fin_cases xj <;> fin_cases d0j <;> fin_cases d1j <;> decide
      have hsub : (if x j = 0 then d₀ else d₁) j + y j = 0 := by
        simp only [y, selectedData]
        have hite : (if x j = 0 then d₀ else d₁) j = if x j = 0 then d₀ j else d₁ j := by
          split_ifs <;> rfl
        rw [hite]
        exact hx_cases (x j) (d₀ j) (d₁ j)
      calc a₀.1 (T.infoIdx j) + x j * h₀.1 (T.infoIdx j) +
              (if x j = 0 then d₀ else d₁) j + y j
          = a₀.1 (T.infoIdx j) + x j * h₀.1 (T.infoIdx j) +
              ((if x j = 0 then d₀ else d₁) j + y j) := by ring
        _ = a₀.1 (T.infoIdx j) + x j * h₀.1 (T.infoIdx j) := by rw [hsub, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zeroExt_off T _ hi, add_zero, X]
  let w := T.checkBasisB.symm ⟨a₀.1 + schurProd X h₀.1, Submodule.add_mem _ a₀.2 hXh⟩
  refine ⟨(y, w), ?_, ?_⟩
  · simp [w, hv_eq]
  · rintro ⟨y', w'⟩ hEq
    have hdiff_mem : T.zeroExt (y' - y) ∈ dualCode T.B₀ := by
      rw [zeroExt_sub]
      have h1 : T.zeroExt y' - T.zeroExt y = (T.checkBasisB w').1 - (a₀.1 + schurProd X h₀.1) := by
        rw [hEq, ← hv_eq]; abel
      rw [h1]
      exact Submodule.sub_mem _ (T.checkBasisB w').2 (Submodule.add_mem _ a₀.2 hXh)
    have hzero : T.zeroExt (y' - y) = 0 :=
      T.B₀_perp_indep _ hdiff_mem (fun i hi => T.zeroExt_off _ hi)
    have hy' : y' = y := by
      ext j
      have hj := congrFun hzero (T.infoIdx j)
      rw [zeroExt_info] at hj
      exact sub_eq_zero.1 hj
    subst hy'
    have hw' : w' = w := by
      apply T.checkBasisB.injective
      apply Subtype.ext
      rw [hEq, hv_eq]
      simp [w]
    exact Prod.ext rfl hw'

/-- Exact relation between opposite wire and selected wire:
`v̄ = v + h₀ + J(d₀ + d₁)` (`64X` Loop 6). -/
lemma oppositeWire_eq (x d₀ d₁ : Fin M → ZMod 2) (a₀ h₀ : Fin N → ZMod 2) :
    T.oppositeWire x a₀ h₀ d₀ d₁ =
      T.selectedWire x a₀ h₀ d₀ d₁ + h₀ + T.zeroExt (d₀ + d₁) := by
  ext i
  unfold oppositeWire selectedWire printedRecord
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ c : ZMod 2, (1 + c) * h₀ i = c * h₀ i + h₀ i := fun c => by ring
  rw [h1]
  by_cases hi : ∃ j : Fin M, T.infoIdx j = i
  · obtain ⟨j, rfl⟩ := hi
    rw [zeroExt_info, zeroExt_info, zeroExt_info]
    have hbit : ∀ (c a b : ZMod 2),
        (if 1 + c = 0 then a else b) = (if c = 0 then a else b) + (a + b) := by
      intro c a b; fin_cases c <;> fin_cases a <;> fin_cases b <;> decide
    have hswap : (if 1 + (T.extA x).1 (T.infoIdx j) = 0 then d₀ else d₁) j =
        (if (T.extA x).1 (T.infoIdx j) = 0 then d₀ else d₁) j + (d₀ j + d₁ j) := by
      rcases zmod2_eq_zero_or_one ((T.extA x).1 (T.infoIdx j)) with hc | hc
      · rw [hc]
        simp only [add_zero, one_ne_zero, ↓reduceIte]
        have := hbit 0 (d₀ j) (d₁ j)
        simpa using this
      · rw [hc]
        simp only [(by decide : (1 : ZMod 2) + 1 = 0), one_ne_zero, ↓reduceIte]
        have := hbit 1 (d₀ j) (d₁ j)
        simpa [(by decide : (1 : ZMod 2) + 1 = 0)] using this
    simp only [Pi.add_apply]
    rw [hswap]; ring
  · simp only [zeroExt_off T _ hi, add_zero]; ring

/-- Deterministic adaptive `q`-query reader on opposite records, given the full selected wire `v`
(which uniquely determines the full witness `(X, v, y, w)`). At step `t < q`, it chooses the next
coordinate `i_t ∈ Fin N` as an arbitrary function of `(v, prior answers)` and receives `v̄_{i_t}`. -/
def AdaptOppositeReader (N q : ℕ) : Type :=
  (t : Fin q) → (Fin N → ZMod 2) → (Fin t.val → ZMod 2) → Fin N

/-- Execute an adaptive `q`-query reader on `(v, v̄)`, returning the tuple of `(index, answer)` pairs. -/
def runAdaptReader {N : ℕ} :
    ∀ {q : ℕ}, AdaptOppositeReader N q → (Fin N → ZMod 2) → (Fin N → ZMod 2) →
      (Fin q → Fin N × ZMod 2)
  | 0, _, _, _ => Fin.elim0
  | q + 1, R, v, vbar =>
      let prev := runAdaptReader (fun t => R t.castSucc) v vbar
      let idx := R (Fin.last q) v (fun t => (prev t).2)
      Fin.snoc prev (idx, vbar idx)

/-- **Full-witness adaptive privacy (`64X` Loop 6):**
for any fixed selector tag `x`, any deterministic adaptive reader `R` making `q < d_min` queries
to the opposite records (allowing arbitrary repeats and full dependence on the entire selected
witness `v`), and ANY two data pairs `(d₀, d₁)` and `(d₀', d₁')` agreeing on the selected word
`y(x, d₀, d₁) = y(x, d₀', d₁')`, the joint distribution of `(selected wire v, adaptive transcript)`
over uniform `(a₀, h₀) ∈ B₀⊥ × C₀⊥` is **strictly identical** (exact preimage-count equality)! -/
theorem adaptive_full_witness_privacy [Fintype (dualCode T.B₀)] [Fintype (dualCode T.C₀)]
    {q : ℕ} (hq : q < d_min)
    (R : AdaptOppositeReader N q) (x d₀ d₁ d₀' d₁' : Fin M → ZMod 2)
    (hy_eq : selectedData x d₀ d₁ = selectedData x d₀' d₁')
    (v₀ : Fin N → ZMod 2) (τ : Fin q → Fin N × ZMod 2) :
    ((Finset.univ : Finset (dualCode T.B₀ × dualCode T.C₀)).filter (fun m =>
      T.selectedWire x m.1.1 m.2.1 d₀ d₁ = v₀ ∧
      runAdaptReader R (T.selectedWire x m.1.1 m.2.1 d₀ d₁)
        (T.oppositeWire x m.1.1 m.2.1 d₀ d₁) = τ)).card =
    ((Finset.univ : Finset (dualCode T.B₀ × dualCode T.C₀)).filter (fun m =>
      T.selectedWire x m.1.1 m.2.1 d₀' d₁' = v₀ ∧
      runAdaptReader R (T.selectedWire x m.1.1 m.2.1 d₀' d₁')
        (T.oppositeWire x m.1.1 m.2.1 d₀' d₁') = τ)).card := by
  let X := (T.extA x).1
  let y := selectedData x d₀ d₁
  set S : Finset (Fin N) := Finset.univ.image (fun t : Fin q => (τ t).1)
  have hS_lt : S.card < d_min := lt_of_le_of_lt (le_trans Finset.card_image_le (by simp)) hq
  let ΔD : Fin N → ZMod 2 := T.zeroExt (d₀ + d₁) - T.zeroExt (d₀' + d₁')
  obtain ⟨δh, hδh⟩ := dual_proj_surjective_of_dist T.C₀ T.C₀_dist S hS_lt (fun i : S => ΔD i.1)
  let δa : dualCode T.B₀ := ⟨schurProd X δh.1, schur_dual_mem T.schur_mem (T.extA x).2 δh.2⟩
  have hrun_eq : ∀ (vbar₁ vbar₂ : Fin N → ZMod 2),
      (∀ i ∈ S, vbar₁ i = vbar₂ i) →
      (runAdaptReader R v₀ vbar₁ = τ ↔ runAdaptReader R v₀ vbar₂ = τ) := by
    have haux : ∀ {k : ℕ} (R' : AdaptOppositeReader N k) (τ' : Fin k → Fin N × ZMod 2)
        (vb₁ vb₂ : Fin N → ZMod 2),
        (∀ t : Fin k, vb₁ (τ' t).1 = vb₂ (τ' t).1) →
        (runAdaptReader R' v₀ vb₁ = τ' ↔ runAdaptReader R' v₀ vb₂ = τ') := by
      intro k
      induction k with
      | zero =>
          intro R' τ' vb₁ vb₂ _
          simp [runAdaptReader, Subsingleton.elim _ τ']
      | succ k ih =>
          intro R' τ' vb₁ vb₂ hagree
          simp only [runAdaptReader]
          have hsnoc : ∀ (p : Fin k → Fin N × ZMod 2) (a : Fin N × ZMod 2),
              Fin.snoc p a = τ' ↔ p = Fin.init τ' ∧ a = τ' (Fin.last k) := by
            intro p a
            constructor
            · intro h; subst h; exact ⟨(by simp), (by simp)⟩
            · rintro ⟨hp, ha⟩; rw [hp, ha, Fin.snoc_init_self]
          rw [hsnoc, hsnoc]
          have hih := ih (fun t => R' t.castSucc) (Fin.init τ') vb₁ vb₂
            (fun t => by simpa [Fin.init] using hagree t.castSucc)
          constructor
          · rintro ⟨hp, ha⟩
            have hp2 : runAdaptReader (fun t => R' t.castSucc) v₀ vb₂ = Fin.init τ' := hih.1 hp
            refine ⟨hp2, ?_⟩
            rw [hp] at ha
            rw [hp2]
            have hidx : R' (Fin.last k) v₀ (fun t => (Fin.init τ' t).2) = (τ' (Fin.last k)).1 :=
              congrArg Prod.fst ha
            have hval : vb₁ (R' (Fin.last k) v₀ (fun t => (Fin.init τ' t).2)) =
                (τ' (Fin.last k)).2 := congrArg Prod.snd ha
            apply Prod.ext hidx
            rw [← hval, hidx]
            exact (hagree (Fin.last k)).symm
          · rintro ⟨hp, ha⟩
            have hp1 : runAdaptReader (fun t => R' t.castSucc) v₀ vb₁ = Fin.init τ' := hih.2 hp
            refine ⟨hp1, ?_⟩
            rw [hp] at ha
            rw [hp1]
            have hidx : R' (Fin.last k) v₀ (fun t => (Fin.init τ' t).2) = (τ' (Fin.last k)).1 :=
              congrArg Prod.fst ha
            have hval : vb₂ (R' (Fin.last k) v₀ (fun t => (Fin.init τ' t).2)) =
                (τ' (Fin.last k)).2 := congrArg Prod.snd ha
            apply Prod.ext hidx
            rw [← hval, hidx]
            exact hagree (Fin.last k)
    intro vb₁ vb₂ hS_ag
    exact haux R τ vb₁ vb₂ (fun t => hS_ag _ (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩))
  have hsel_eq : ∀ (a₀ : dualCode T.B₀) (h₀ : dualCode T.C₀),
      T.selectedWire x (a₀ - δa).1 (h₀ + δh).1 d₀' d₁' = T.selectedWire x a₀.1 h₀.1 d₀ d₁ := by
    intro a₀ h₀
    have h1 : T.selectedWire x a₀.1 h₀.1 d₀ d₁ + T.zeroExt y = a₀.1 + schurProd X h₀.1 := by
      ext i
      unfold selectedWire printedRecord schurProd
      by_cases hi : ∃ j : Fin M, T.infoIdx j = i
      · obtain ⟨j, rfl⟩ := hi
        have hXj : X (T.infoIdx j) = x j := T.extA_info x j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, X] at hXj ⊢
        rw [hXj, zeroExt_info, zeroExt_info]
        have hx_cases : ∀ (xj a b : ZMod 2), (if xj = 0 then a else b) + (a + (a + b) * xj) = 0 := by
          intro xj a b; fin_cases xj <;> fin_cases a <;> fin_cases b <;> decide
        have hsub : (if x j = 0 then d₀ else d₁) j + y j = 0 := by
          simp only [y, selectedData]
          have hite : (if x j = 0 then d₀ else d₁) j = if x j = 0 then d₀ j else d₁ j := by
            split_ifs <;> rfl
          rw [hite]
          exact hx_cases (x j) (d₀ j) (d₁ j)
        calc a₀.1 (T.infoIdx j) + x j * h₀.1 (T.infoIdx j) +
              (if x j = 0 then d₀ else d₁) j + y j
            = a₀.1 (T.infoIdx j) + x j * h₀.1 (T.infoIdx j) +
              ((if x j = 0 then d₀ else d₁) j + y j) := by ring
          _ = a₀.1 (T.infoIdx j) + x j * h₀.1 (T.infoIdx j) := by rw [hsub, add_zero]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zeroExt_off T _ hi, add_zero, X]
    have h2 : T.selectedWire x (a₀ - δa).1 (h₀ + δh).1 d₀' d₁' + T.zeroExt y =
        (a₀ - δa).1 + schurProd X (h₀ + δh).1 := by
      ext i
      unfold selectedWire printedRecord schurProd
      by_cases hi : ∃ j : Fin M, T.infoIdx j = i
      · obtain ⟨j, rfl⟩ := hi
        have hXj : X (T.infoIdx j) = x j := T.extA_info x j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, X] at hXj ⊢
        rw [hXj, zeroExt_info, zeroExt_info]
        have hyj : y j = selectedData x d₀' d₁' j := congrFun hy_eq j
        have hx_cases : ∀ (xj a b : ZMod 2), (if xj = 0 then a else b) + (a + (a + b) * xj) = 0 := by
          intro xj a b; fin_cases xj <;> fin_cases a <;> fin_cases b <;> decide
        have hsub : (if x j = 0 then d₀' else d₁') j + y j = 0 := by
          rw [hyj]; simp only [selectedData]
          have hite : (if x j = 0 then d₀' else d₁') j = if x j = 0 then d₀' j else d₁' j := by
            split_ifs <;> rfl
          rw [hite]
          exact hx_cases (x j) (d₀' j) (d₁' j)
        calc (a₀ - δa).1 (T.infoIdx j) + x j * (h₀ + δh).1 (T.infoIdx j) +
              (if x j = 0 then d₀' else d₁') j + y j
            = (a₀ - δa).1 (T.infoIdx j) + x j * (h₀ + δh).1 (T.infoIdx j) +
              ((if x j = 0 then d₀' else d₁') j + y j) := by ring
          _ = (a₀ - δa).1 (T.infoIdx j) + x j * (h₀ + δh).1 (T.infoIdx j) := by rw [hsub, add_zero]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zeroExt_off T _ hi, add_zero, X]
    have hcancel : (a₀ - δa).1 + schurProd X (h₀ + δh).1 = a₀.1 + schurProd X h₀.1 := by
      ext i
      change (a₀.1 i - X i * δh.1 i) + X i * (h₀.1 i + δh.1 i) = a₀.1 i + X i * h₀.1 i
      ring
    rw [hcancel, ← h1] at h2
    exact add_right_cancel h2
  have hopp_eq : ∀ (a₀ : dualCode T.B₀) (h₀ : dualCode T.C₀) (i : Fin N), i ∈ S →
      T.oppositeWire x (a₀ - δa).1 (h₀ + δh).1 d₀' d₁' i =
        T.oppositeWire x a₀.1 h₀.1 d₀ d₁ i := by
    intro a₀ h₀ i hi
    rw [T.oppositeWire_eq, T.oppositeWire_eq, hsel_eq a₀ h₀]
    simp only [Pi.add_apply]
    have hδi : δh.1 i = T.zeroExt (d₀ + d₁) i - T.zeroExt (d₀' + d₁') i :=
      congrFun hδh ⟨i, hi⟩
    change T.selectedWire x a₀.1 h₀.1 d₀ d₁ i + (h₀.1 i + δh.1 i) + T.zeroExt (d₀' + d₁') i =
      T.selectedWire x a₀.1 h₀.1 d₀ d₁ i + h₀.1 i + T.zeroExt (d₀ + d₁) i
    rw [hδi]; ring
  refine Finset.card_bij (fun m _ => (m.1 - δa, m.2 + δh)) ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hsel_eq m.1 m.2]
    refine ⟨hm.2.1, ?_⟩
    rw [hm.2.1]
    exact (hrun_eq _ _ (fun i hi => (hopp_eq m.1 m.2 i hi).symm)).1 (by simpa [hm.2.1] using hm.2.2)
  · intro m₁ _ m₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (sub_left_inj.1 h.1) (add_right_cancel h.2)
  · intro m hm
    rw [Finset.mem_filter] at hm
    refine ⟨(m.1 + δa, m.2 - δh), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      Prod.ext (add_sub_cancel_right _ _) (sub_add_cancel _ _)⟩
    have h1 : T.selectedWire x (m.1 + δa).1 (m.2 - δh).1 d₀ d₁ = v₀ := by
      have := hsel_eq (m.1 + δa) (m.2 - δh)
      rw [add_sub_cancel_right, sub_add_cancel] at this
      rw [← this, hm.2.1]
    refine ⟨h1, ?_⟩
    rw [h1]
    have h2 : ∀ i ∈ S, T.oppositeWire x (m.1 + δa).1 (m.2 - δh).1 d₀ d₁ i =
        T.oppositeWire x m.1.1 m.2.1 d₀' d₁' i := by
      intro i hi
      have := hopp_eq (m.1 + δa) (m.2 - δh) i hi
      rw [add_sub_cancel_right, sub_add_cancel] at this
      exact this.symm
    exact (hrun_eq _ _ h2).2 (by simpa [hm.2.1] using hm.2.2)

/-- **`R₀`-share secret-sharing privacy (`64X` Loop 6):**
for any secret bit `s : ZMod 2`, any `R₀ ≥ 1`, and any strict subset `U ⊊ Fin R₀` of shares,
every tuple of share values on `U` occurs in the EXACT same number `2^{R₀ - 1 - |U|}` of
zero-sum-padded `R₀`-sharings of `s` (independent of `s`)! -/
theorem partial_share_split_uniform {R₀ : ℕ} (U : Finset (Fin R₀)) (hU : U ≠ Finset.univ)
    (s₁ s₂ : ZMod 2) (pat : U → ZMod 2) :
    ((Finset.univ : Finset (Fin R₀ → ZMod 2)).filter
      (fun sh => (∑ r : Fin R₀, sh r) = s₁ ∧ (fun r : U => sh r.1) = pat)).card =
    ((Finset.univ : Finset (Fin R₀ → ZMod 2)).filter
      (fun sh => (∑ r : Fin R₀, sh r) = s₂ ∧ (fun r : U => sh r.1) = pat)).card := by
  have hex : ∃ r₀ : Fin R₀, r₀ ∉ U := by
    by_contra hall; push Not at hall
    exact hU (Finset.eq_univ_iff_forall.2 hall)
  obtain ⟨r₀, hr₀⟩ := hex
  refine Finset.card_bij (fun sh _ => Function.update sh r₀ (sh r₀ + (s₂ - s₁))) ?_ ?_ ?_
  · intro sh hsh
    rw [Finset.mem_filter] at hsh ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), Function.update_self]
      have hrest : ∑ r ∈ Finset.univ.erase r₀, Function.update sh r₀ (sh r₀ + (s₂ - s₁)) r =
          ∑ r ∈ Finset.univ.erase r₀, sh r :=
        Finset.sum_congr rfl fun r hr => Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
      rw [hrest]
      have hsum : sh r₀ + ∑ r ∈ Finset.univ.erase r₀, sh r = s₁ := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
        exact hsh.2.1
      calc sh r₀ + (s₂ - s₁) + ∑ r ∈ Finset.univ.erase r₀, sh r
          = (sh r₀ + ∑ r ∈ Finset.univ.erase r₀, sh r) + (s₂ - s₁) := by ring
        _ = s₂ := by rw [hsum]; ring
    · ext r
      have hne : r.1 ≠ r₀ := fun heq => hr₀ (heq ▸ r.2)
      rw [Function.update_of_ne hne]
      exact congrFun hsh.2.2 r
  · intro a _ b _ hab
    ext r
    by_cases hr : r = r₀
    · rw [hr]
      have := congrFun hab r₀
      simp only [Function.update_self] at this
      exact add_right_cancel this
    · have := congrFun hab r
      simpa [Function.update_of_ne hr] using this
  · intro sh hsh
    rw [Finset.mem_filter] at hsh
    refine ⟨Function.update sh r₀ (sh r₀ + (s₁ - s₂)),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), Function.update_self]
      have hrest : ∑ r ∈ Finset.univ.erase r₀, Function.update sh r₀ (sh r₀ + (s₁ - s₂)) r =
          ∑ r ∈ Finset.univ.erase r₀, sh r :=
        Finset.sum_congr rfl fun r hr => Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
      rw [hrest]
      have hsum : sh r₀ + ∑ r ∈ Finset.univ.erase r₀, sh r = s₂ := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
        exact hsh.2.1
      calc sh r₀ + (s₁ - s₂) + ∑ r ∈ Finset.univ.erase r₀, sh r
          = (sh r₀ + ∑ r ∈ Finset.univ.erase r₀, sh r) + (s₁ - s₂) := by ring
        _ = s₁ := by rw [hsum]; ring
    · ext r
      have hne : r.1 ≠ r₀ := fun heq => hr₀ (heq ▸ r.2)
      rw [Function.update_of_ne hne]
      exact congrFun hsh.2.2 r
    · ext r
      by_cases hr : r = r₀
      · rw [hr]; simp; ring
      · simp [Function.update_of_ne hr]

/-- **Simultaneous-upgrade trace-preservation & sibling-activation invariant (`64X` Loop 6, `(24)`):**
holding masks `(a₀, h₀)` fixed, upgrading the inactive label on coordinate `j₀` (replacing the
unselected data vector on bit `j₀` while keeping every selected bit of old legal tags unchanged):
1. Preserves BOTH gated active product wires (`(1 - X_i) * z₀_i` and `X_i * z₁_i`) AND the entire
   selected wire `v` (hence the entire unique trace `(X, v, y, w)`) of EVERY old tag `x` with
   `x j₀ = b_old` simultaneously!
2. Changes ONLY the opposite printed record at coordinate `infoIdx j₀`!
3. Activates every formerly illegal sibling `x_sib = update x j₀ (1 + b_old)` so that it now
   decodes the fresh upgraded data bit `newBit` at `j₀` while preserving all other decoded bits! -/
theorem simultaneous_upgrade_invariant (a₀ : dualCode T.B₀) (h₀ : dualCode T.C₀)
    (d₀ d₁ : Fin M → ZMod 2) (j₀ : Fin M) (b_old newBit : ZMod 2) :
    let d₀' := if b_old = 0 then d₀ else Function.update d₀ j₀ newBit
    let d₁' := if b_old = 0 then Function.update d₁ j₀ newBit else d₁
    (∀ x : Fin M → ZMod 2, x j₀ = b_old →
      (∀ i : Fin N,
        (1 + (T.extA x).1 i) * T.printedRecord a₀.1 h₀.1 d₀' d₁' 0 i =
          (1 + (T.extA x).1 i) * T.printedRecord a₀.1 h₀.1 d₀ d₁ 0 i ∧
        (T.extA x).1 i * T.printedRecord a₀.1 h₀.1 d₀' d₁' 1 i =
          (T.extA x).1 i * T.printedRecord a₀.1 h₀.1 d₀ d₁ 1 i) ∧
      T.selectedWire x a₀.1 h₀.1 d₀' d₁' = T.selectedWire x a₀.1 h₀.1 d₀ d₁) ∧
    (∀ (c : ZMod 2) (i : Fin N), (c = b_old ∨ i ≠ T.infoIdx j₀) →
      T.printedRecord a₀.1 h₀.1 d₀' d₁' c i = T.printedRecord a₀.1 h₀.1 d₀ d₁ c i) ∧
    (∀ x : Fin M → ZMod 2, x j₀ = b_old →
      let x_sib := Function.update x j₀ (1 + b_old)
      selectedData x_sib d₀' d₁' j₀ = newBit ∧
      ∀ j : Fin M, j ≠ j₀ → selectedData x_sib d₀' d₁' j = selectedData x d₀ d₁ j) := by
  intro d₀' d₁'
  have hrec_unchanged : ∀ (c : ZMod 2) (i : Fin N), (c = b_old ∨ i ≠ T.infoIdx j₀) →
      T.printedRecord a₀.1 h₀.1 d₀' d₁' c i = T.printedRecord a₀.1 h₀.1 d₀ d₁ c i := by
    intro c i hci
    unfold printedRecord
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    by_cases hi : ∃ j : Fin M, T.infoIdx j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [zeroExt_info, zeroExt_info]
      rcases hci with rfl | hne
      · by_cases hb : c = 0 <;> simp [d₀', d₁', hb]
      · have hjj : j ≠ j₀ := fun heq => hne (congrArg T.infoIdx heq)
        by_cases hc : c = 0 <;> by_cases hb : b_old = 0 <;>
          simp [d₀', d₁', hc, hb, Function.update_of_ne hjj]
    · rw [zeroExt_off T _ hi, zeroExt_off T _ hi]
  refine ⟨?_, hrec_unchanged, ?_⟩
  · intro x hx
    have hgate : ∀ i : Fin N,
        (1 + (T.extA x).1 i) * T.printedRecord a₀.1 h₀.1 d₀' d₁' 0 i =
          (1 + (T.extA x).1 i) * T.printedRecord a₀.1 h₀.1 d₀ d₁ 0 i ∧
        (T.extA x).1 i * T.printedRecord a₀.1 h₀.1 d₀' d₁' 1 i =
          (T.extA x).1 i * T.printedRecord a₀.1 h₀.1 d₀ d₁ 1 i := by
      intro i
      by_cases hi : i = T.infoIdx j₀
      · subst hi
        rw [T.extA_info x j₀, hx]
        rcases zmod2_eq_zero_or_one b_old with rfl | rfl
        · refine ⟨by rw [hrec_unchanged 0 _ (Or.inl rfl)], by simp⟩
        · refine ⟨by simp [(by decide : (1 : ZMod 2) + 1 = 0)],
            by rw [hrec_unchanged 1 _ (Or.inl rfl)]⟩
      · exact ⟨by rw [hrec_unchanged 0 i (Or.inr hi)], by rw [hrec_unchanged 1 i (Or.inr hi)]⟩
    refine ⟨hgate, ?_⟩
    ext i
    unfold selectedWire
    by_cases hi : i = T.infoIdx j₀
    · subst hi; rw [T.extA_info x j₀, hx]
      exact hrec_unchanged b_old _ (Or.inl rfl)
    · exact hrec_unchanged _ i (Or.inr hi)
  · intro x _ x_sib
    refine ⟨?_, ?_⟩
    · simp only [selectedData, x_sib, Function.update_self]
      rcases zmod2_eq_zero_or_one b_old with rfl | rfl
      · simp only [↓reduceIte, d₀', d₁', Function.update_self, add_zero, mul_one]
        rcases zmod2_eq_zero_or_one (d₀ j₀) with h0 | h0 <;>
          rcases zmod2_eq_zero_or_one newBit with h1 | h1 <;> simp [h0, h1] <;> decide
      · simp [d₀', d₁', (by decide : (1 : ZMod 2) + 1 = 0)]
    · intro j hj
      simp only [selectedData, x_sib, Function.update_of_ne hj]
      by_cases hb : b_old = 0 <;> simp [d₀', d₁', hb, Function.update_of_ne hj]

end CodeTriple

end SelectorAndPrivacy

/-! ## §5 Guard-Charged Deletion Expansion & Random-Order Frontier Bound (`65X (2)–(4)`) -/

section GuardDeletion

/-- Real `{0, 1}` indicator of a decidable predicate. -/
def ind {Ω : Type*} (P : Ω → Prop) [DecidablePred P] (ω : Ω) : ℝ :=
  if P ω then 1 else 0

lemma ind_congr_dec {Ω : Type*} (P : Ω → Prop) (d₁ d₂ : DecidablePred P) (ω : Ω) :
    @ind Ω P d₁ ω = @ind Ω P d₂ ω := by
  unfold ind; by_cases h : P ω <;> simp [h]

lemma ind_nonneg {Ω : Type*} (P : Ω → Prop) [DecidablePred P] (ω : Ω) : 0 ≤ ind P ω := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le_one {Ω : Type*} (P : Ω → Prop) [DecidablePred P] (ω : Ω) : ind P ω ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma ind_mul_ind {Ω : Type*} (P Q : Ω → Prop) [DecidablePred P] [DecidablePred Q] (ω : Ω) :
    ind P ω * ind Q ω = ind (fun x => P x ∧ Q x) ω := by
  unfold ind; by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [hP, hQ]

lemma ind_sq {Ω : Type*} (P : Ω → Prop) [DecidablePred P] (ω : Ω) :
    ind P ω ^ 2 = ind P ω := by
  unfold ind; split_ifs <;> norm_num

lemma one_sub_ind_nonneg {Ω : Type*} (P : Ω → Prop) [DecidablePred P] (ω : Ω) :
    0 ≤ 1 - ind P ω := by
  unfold ind; split_ifs <;> norm_num

lemma ind_compl_or_eq_prod {Ω : Type*} {m : ℕ}
    (U : Ω → Prop) [DecidablePred U]
    (E : Fin m → Ω → Prop) [∀ i, DecidablePred (E i)] (ω : Ω) :
    1 - ind (fun x => U x ∨ ∃ i : Fin m, E i x) ω =
      (1 - ind U ω) * ∏ i : Fin m, (1 - ind (E i) ω) := by
  unfold ind
  by_cases hU : U ω
  · simp [hU]
  · by_cases hE : ∃ i : Fin m, E i ω
    · obtain ⟨i₀, hi₀⟩ := hE
      have hprod0 : ∏ i : Fin m, (1 - if E i ω then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      simp [hU, show ∃ i, E i ω from ⟨i₀, hi₀⟩, hprod0]
    · push Not at hE
      simp [hU, hE]

/-- Pure first-hit telescoping identity over any commutative ring `R`:
`∏_{i < m} (1 - E_i) = 1 - ∑_{i < m} E_i ∏_{j < i} (1 - E_j)`. -/
theorem one_sub_prod_eq_sum_first_hit {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (E : Fin m → R),
      ∏ i : Fin m, (1 - E i) =
        1 - ∑ i : Fin m, E i * ∏ j ∈ Finset.univ.filter (fun j : Fin m => j < i), (1 - E j)
  | 0, _ => by simp
  | m + 1, E => by
    rw [Fin.prod_univ_castSucc]
    have hstep : (∏ i : Fin m, (1 - E i.castSucc)) * (1 - E (Fin.last m)) =
        (∏ i : Fin m, (1 - E i.castSucc)) -
          E (Fin.last m) * (∏ i : Fin m, (1 - E i.castSucc)) := by ring
    have hlast : ∏ i : Fin m, (1 - E i.castSucc) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < Fin.last m), (1 - E j) := by
      refine Finset.prod_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
      · intro j _
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Fin.castSucc_lt_last j⟩
      · intro j₁ _ j₂ _ h; exact Fin.castSucc_inj.1 h
      · intro k hk
        rw [Finset.mem_filter] at hk
        exact ⟨⟨k.val, hk.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _; rfl
    have hih := one_sub_prod_eq_sum_first_hit (fun i : Fin m => E i.castSucc)
    rw [hstep]
    conv_lhs => arg 1; rw [hih]
    rw [hlast, Fin.sum_univ_castSucc]
    have hpref : ∀ i : Fin m,
        ∏ j ∈ Finset.univ.filter (fun j : Fin m => j < i), (1 - E j.castSucc) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < i.castSucc), (1 - E j) := by
      intro i
      refine Finset.prod_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.2 hj.2⟩
      · intro j₁ _ j₂ _ h; exact Fin.castSucc_inj.1 h
      · intro k hk
        rw [Finset.mem_filter] at hk
        have hkm : k.val < m := lt_trans hk.2 i.isLt
        refine ⟨⟨k.val, hkm⟩, ?_, Fin.ext rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hk.2⟩
      · intro j _; rfl
    simp_rw [hpref]
    ring

/-- **Guard-charged deletion expansion (`65X (2)`), ring form:**
exact algebraic identity over ANY commutative ring `R`. -/
theorem guard_deletion_expansion_ring {R : Type*} [CommRing R] {m : ℕ}
    (F U : R) (E : Fin m → R) :
    F * (1 - U) * ∏ i : Fin m, (1 - E i) =
      F * (1 - U) -
        ∑ i : Fin m, (F * E i) * (1 - U) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin m => j < i), (1 - E j) := by
  rw [one_sub_prod_eq_sum_first_hit E, mul_sub, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Guard-charged deletion expansion (`65X (2)`), finite-space indicator form:**
pointwise identity `[F](1 - U) ∏_i (1 - E_i) = [F](1 - U) - ∑_i [F ∩ E_i](1 - U) ∏_{j < i} (1 - E_j)`. -/
theorem guard_deletion_expansion_indicator {Ω : Type*} {m : ℕ}
    (F U : Ω → Prop) [DecidablePred F] [DecidablePred U]
    (E : Fin m → Ω → Prop) [∀ i, DecidablePred (E i)] (ω : Ω) :
    ind F ω * (1 - ind U ω) * ∏ i : Fin m, (1 - ind (E i) ω) =
      ind F ω * (1 - ind U ω) -
        ∑ i : Fin m, ind (fun x => F x ∧ E i x) ω * (1 - ind U ω) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin m => j < i), (1 - ind (E j) ω) := by
  have h := guard_deletion_expansion_ring (ind F ω) (ind U ω) (fun i => ind (E i) ω)
  simpa only [ind_mul_ind] using h

/-- Inductive deletion tree representing an arbitrary-depth guard-charged expansion (`65X (2)–(3)`).
Each `frontier` leaf holds an unexpanded remainder bounded in `[0, F]`, while each `expand` node
holds cell indicator `F`, absorbed easy-OR `U`, per-node extra error `e_node`, and children
whose avoidance functions satisfy the exact identity `(2)`. -/
inductive DeletionTree (Ω : Type*) where
  | frontier (F rem : Ω → ℝ) : DeletionTree Ω
  | expand (F U avoid : Ω → ℝ) (eNode : ℝ) {m : ℕ} (child : Fin m → DeletionTree Ω) :
      DeletionTree Ω

/-- The root avoidance function represented by a `DeletionTree`. -/
def DeletionTree.rootAvoid {Ω : Type*} : DeletionTree Ω → Ω → ℝ
  | .frontier _ rem => rem
  | .expand _ _ avoid _ _ => avoid

/-- Sum of positive cell masses `Pr(F_v)` over all expanded nodes (`∑_{h < H} b_h`). -/
def DeletionTree.expandedMass {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) : DeletionTree Ω → ℝ
  | .frontier _ _ => 0
  | .expand F _ _ _ child =>
      (∑ ω : Ω, μ ω * F ω) + ∑ i, (child i).expandedMass μ

/-- Sum of per-node extra errors `∑_v e_v` over all expanded nodes. -/
def DeletionTree.extraErr {Ω : Type*} : DeletionTree Ω → ℝ
  | .frontier _ _ => 0
  | .expand _ _ _ eNode child => eNode + ∑ i, (child i).extraErr

/-- Sum of frontier cell masses `Pr(F_v)` over all frontier leaves (`b_H`, counting multiplicities). -/
def DeletionTree.frontierMass {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) : DeletionTree Ω → ℝ
  | .frontier F _ => ∑ ω : Ω, μ ω * F ω
  | .expand _ _ _ _ child => ∑ i, (child i).frontierMass μ

/-- Structural validity of a `DeletionTree` relative to weights `μ`, test sign `χ`, and relative
bias bound `η`:
- At every `frontier` leaf: `0 ≤ rem ω ≤ F ω` pointwise.
- At every `expand` node: `avoid ω = F ω * (1 - U ω) - ∑ i, (child i).rootAvoid ω`,
  `|𝔼[χ · F · (1 - U)]| ≤ η · Pr(F) + eNode`, and every child is valid. -/
def DeletionTree.IsValid {Ω : Type*} [Fintype Ω] (μ χ : Ω → ℝ) (η : ℝ) : DeletionTree Ω → Prop
  | .frontier F rem => ∀ ω, 0 ≤ rem ω ∧ rem ω ≤ F ω
  | .expand F U avoid eNode child =>
      (∀ ω, avoid ω = F ω * (1 - U ω) - ∑ i, (child i).rootAvoid ω) ∧
      |∑ ω : Ω, μ ω * χ ω * (F ω * (1 - U ω))| ≤ η * (∑ ω : Ω, μ ω * F ω) + eNode ∧
      ∀ i, (child i).IsValid μ χ η

/-- **Iterated guard-charged deletion bound (`65X (3)`):**
`|𝔼[χ (1 - T)]| ≤ η ∑_{h < H} b_h + ∑_v e_v + b_H`. -/
theorem iterated_deletion_bound {Ω : Type*} [Fintype Ω] (μ χ : Ω → ℝ) (η : ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (hχ : ∀ ω, |χ ω| ≤ 1)
    (T : DeletionTree Ω) (hT : T.IsValid μ χ η) :
    |∑ ω : Ω, μ ω * χ ω * T.rootAvoid ω| ≤
      η * T.expandedMass μ + T.extraErr + T.frontierMass μ := by
  induction T with
  | frontier F rem =>
    simp only [DeletionTree.rootAvoid, DeletionTree.expandedMass, DeletionTree.extraErr,
      DeletionTree.frontierMass, mul_zero, zero_add]
    calc |∑ ω : Ω, μ ω * χ ω * rem ω|
        ≤ ∑ ω : Ω, |μ ω * χ ω * rem ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω : Ω, μ ω * F ω := by
          refine Finset.sum_le_sum fun ω _ => ?_
          have hrem := hT ω
          rw [abs_mul, abs_mul, abs_of_nonneg (hμ ω), abs_of_nonneg hrem.1]
          calc μ ω * |χ ω| * rem ω
              ≤ μ ω * 1 * rem ω := by
                have := mul_le_mul_of_nonneg_left (hχ ω) (hμ ω)
                exact mul_le_mul_of_nonneg_right this hrem.1
            _ = μ ω * rem ω := by ring
            _ ≤ μ ω * F ω := mul_le_mul_of_nonneg_left hrem.2 (hμ ω)
  | expand F U avoid eNode child ih =>
    rcases hT with ⟨havoid, hnode, hchild⟩
    have hsplit : ∑ ω : Ω, μ ω * χ ω * avoid ω =
        (∑ ω : Ω, μ ω * χ ω * (F ω * (1 - U ω))) -
          ∑ i, ∑ ω : Ω, μ ω * χ ω * (child i).rootAvoid ω := by
      simp_rw [havoid, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
    have htri : |∑ ω : Ω, μ ω * χ ω * avoid ω| ≤
        |∑ ω : Ω, μ ω * χ ω * (F ω * (1 - U ω))| +
          ∑ i, |∑ ω : Ω, μ ω * χ ω * (child i).rootAvoid ω| := by
      rw [hsplit]
      calc |(∑ ω : Ω, μ ω * χ ω * (F ω * (1 - U ω))) -
              ∑ i, ∑ ω : Ω, μ ω * χ ω * (child i).rootAvoid ω|
          ≤ |∑ ω : Ω, μ ω * χ ω * (F ω * (1 - U ω))| +
              |∑ i, ∑ ω : Ω, μ ω * χ ω * (child i).rootAvoid ω| := abs_sub _ _
        _ ≤ |∑ ω : Ω, μ ω * χ ω * (F ω * (1 - U ω))| +
              ∑ i, |∑ ω : Ω, μ ω * χ ω * (child i).rootAvoid ω| := by
            linarith [Finset.abs_sum_le_sum_abs (fun i => ∑ ω : Ω, μ ω * χ ω * (child i).rootAvoid ω) Finset.univ]
    have hch_sum : ∑ i, |∑ ω : Ω, μ ω * χ ω * (child i).rootAvoid ω| ≤
        ∑ i, (η * (child i).expandedMass μ + (child i).extraErr + (child i).frontierMass μ) :=
      Finset.sum_le_sum fun i _ => ih i (hchild i)
    simp only [DeletionTree.rootAvoid, DeletionTree.expandedMass, DeletionTree.extraErr,
      DeletionTree.frontierMass]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hch_sum
    linarith

/-- Two strictly antitone maps `Fin h → Fin m` with equal image sets are equal. -/
lemma strictAnti_eq_of_image_eq {h m : ℕ} {f g : Fin h → Fin m}
    (hf : StrictAnti f) (hg : StrictAnti g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hrank : ∀ (φ : Fin h → Fin m), StrictAnti φ → ∀ i : Fin h,
      ((Finset.univ.image φ).filter (fun x => φ i < x)).card = i.val := by
    intro φ hφ i
    have hbij : ((Finset.univ : Finset (Fin h)).filter (fun j => j < i)).card =
        ((Finset.univ.image φ).filter (fun x => φ i < x)).card := by
      refine Finset.card_bij (fun j _ => φ j) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_image_of_mem φ (Finset.mem_univ j), hφ hj.2⟩
      · intro j₁ _ j₂ _ hEq; exact hφ.injective hEq
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_image] at hx
        rcases hx.1 with ⟨j, _, rfl⟩
        refine ⟨j, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ j, hφ.lt_iff_gt.1 hx.2⟩
    rw [← hbij]
    have hlt : ((Finset.univ : Finset (Fin h)).filter (fun j => j < i)).card = i.val := by
      have hsub : (Finset.univ : Finset (Fin h)).filter (fun j => j < i) =
          (Finset.range i.val).attach.image (fun k => ⟨k.1, lt_trans (Finset.mem_range.1 k.2) i.isLt⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hj; exact ⟨j.val, hj, Fin.ext rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact hk
      rw [hsub, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (Fin.mk.inj hab)
    exact hlt
  funext i
  have hmem : g i ∈ Finset.univ.image f := by rw [him]; exact Finset.mem_image_of_mem g (Finset.mem_univ i)
  rcases Finset.mem_image.1 hmem with ⟨j, _, hfj⟩
  have hij : j.val = i.val := by
    calc j.val = ((Finset.univ.image f).filter (fun x => f j < x)).card := (hrank f hf j).symm
      _ = ((Finset.univ.image g).filter (fun x => g i < x)).card := by rw [him, hfj]
      _ = i.val := hrank g hg i
  have hji : j = i := Fin.ext hij
  rw [← hfj, hji]

/-- **Exact decreasing-flag permutation count (`65X (4)`):**
for any injective `h`-tuple `t : Fin h → Fin m`, exactly `m! / h!` permutations `σ` of `Fin m`
satisfy `StrictAnti (σ ∘ t)`, i.e. `h! · |{σ | StrictAnti (σ ∘ t)}| = m!`. -/
theorem perm_decreasing_count {h m : ℕ} (t : Fin h → Fin m) (ht : Function.Injective t) :
    h.factorial * ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
      (fun σ : Equiv.Perm (Fin m) => StrictAnti (σ ∘ t))).card = m.factorial := by
  let img : Finset (Fin m) := Finset.univ.image t
  let tEquiv : Fin h ≃ img :=
    Equiv.ofBijective (fun i => ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩)
      ⟨fun i j hij => ht (Subtype.mk.inj hij),
       fun ⟨y, hy⟩ => by rcases Finset.mem_image.1 hy with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  have htEquiv_apply : ∀ i : Fin h, (tEquiv i : Fin m) = t i := fun _ => rfl
  have htEquiv_symm_t : ∀ i : Fin h,
      tEquiv.symm ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩ = i := fun i =>
    tEquiv.symm_apply_apply i
  let extPerm : Equiv.Perm (Fin h) → Equiv.Perm (Fin m) := fun τ =>
    { toFun := fun x => if hx : x ∈ img then t (τ (tEquiv.symm ⟨x, hx⟩)) else x
      invFun := fun x => if hx : x ∈ img then t (τ.symm (tEquiv.symm ⟨x, hx⟩)) else x
      left_inv := fun x => by
        dsimp only
        by_cases hx : x ∈ img
        · have hx' : t (τ (tEquiv.symm ⟨x, hx⟩)) ∈ img :=
            Finset.mem_image_of_mem t (Finset.mem_univ _)
          rw [dite_eq_left hx, dite_eq_left hx', htEquiv_symm_t, Equiv.symm_apply_apply]
          exact congrArg Subtype.val (tEquiv.apply_symm_apply ⟨x, hx⟩)
        · rw [dite_eq_right hx, dite_eq_right hx]
      right_inv := fun x => by
        dsimp only
        by_cases hx : x ∈ img
        · have hx' : t (τ.symm (tEquiv.symm ⟨x, hx⟩)) ∈ img :=
            Finset.mem_image_of_mem t (Finset.mem_univ _)
          rw [dite_eq_left hx, dite_eq_left hx', htEquiv_symm_t, Equiv.apply_symm_apply]
          exact congrArg Subtype.val (tEquiv.apply_symm_apply ⟨x, hx⟩)
        · rw [dite_eq_right hx, dite_eq_right hx] }
  have hext_t : ∀ (τ : Equiv.Perm (Fin h)) (i : Fin h), extPerm τ (t i) = t (τ i) := by
    intro τ i
    have hi : t i ∈ img := Finset.mem_image_of_mem t (Finset.mem_univ i)
    simp only [extPerm, Equiv.coe_fn_mk, dite_eq_left hi, htEquiv_symm_t]
  have hext_mul : ∀ τ₁ τ₂ : Equiv.Perm (Fin h), extPerm (τ₁ * τ₂) = extPerm τ₁ * extPerm τ₂ := by
    intro τ₁ τ₂
    ext x
    by_cases hx : x ∈ img
    · have hx2 : t (τ₂ (tEquiv.symm ⟨x, hx⟩)) ∈ img :=
        Finset.mem_image_of_mem t (Finset.mem_univ _)
      simp only [Equiv.Perm.mul_apply, extPerm, Equiv.coe_fn_mk, dite_eq_left hx,
        dite_eq_left hx2, htEquiv_symm_t]
    · simp only [Equiv.Perm.mul_apply, extPerm, Equiv.coe_fn_mk, dite_eq_right hx]
  have hext_one : extPerm 1 = 1 := by
    refine Equiv.ext fun x => ?_
    by_cases hx : x ∈ img
    · simp only [extPerm, Equiv.coe_fn_mk, dite_eq_left hx, Equiv.Perm.one_apply]
      exact congrArg Subtype.val (tEquiv.apply_symm_apply ⟨x, hx⟩)
    · simp only [extPerm, Equiv.coe_fn_mk, dite_eq_right hx, Equiv.Perm.one_apply]
  let DecSet := {σ : Equiv.Perm (Fin m) // StrictAnti (σ ∘ t)}
  let Ψ : Equiv.Perm (Fin h) × DecSet → Equiv.Perm (Fin m) :=
    fun p => p.2.1 * extPerm p.1
  have hΨ_bij : Function.Bijective Ψ := by
    constructor
    · rintro ⟨τ₁, ⟨σ₁, hσ₁⟩⟩ ⟨τ₂, ⟨σ₂, hσ₂⟩⟩ hEq
      have hpoint : ∀ i : Fin h, σ₁ (t (τ₁ i)) = σ₂ (t (τ₂ i)) := by
        intro i
        have := congrArg (fun π : Equiv.Perm (Fin m) => π (t i)) hEq
        simpa [Ψ, Equiv.Perm.mul_apply, hext_t] using this
      have him : Finset.univ.image (σ₁ ∘ t) = Finset.univ.image (σ₂ ∘ t) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨τ₂ (τ₁.symm i), by rw [← hpoint (τ₁.symm i), Equiv.apply_symm_apply]⟩
        · rintro ⟨i, rfl⟩
          exact ⟨τ₁ (τ₂.symm i), by rw [hpoint (τ₂.symm i), Equiv.apply_symm_apply]⟩
      have hcomp : σ₁ ∘ t = σ₂ ∘ t := strictAnti_eq_of_image_eq hσ₁ hσ₂ him
      have hτ : τ₁ = τ₂ := by
        refine Equiv.ext fun i => ?_
        have hi : σ₁ (t (τ₁ i)) = σ₁ (t (τ₂ i)) := by
          rw [hpoint i]; exact (congrFun hcomp (τ₂ i)).symm
        exact ht (σ₁.injective hi)
      subst hτ
      have hσ : σ₁ = σ₂ := mul_right_cancel hEq
      subst hσ
      rfl
    · intro π
      let A : Finset (Fin m) := Finset.univ.image (π ∘ t)
      have hA : A.card = h := by
        rw [Finset.card_image_of_injective _ (π.injective.comp ht), Finset.card_univ, Fintype.card_fin]
      let g : Fin h → Fin m := fun i => (A.orderEmbOfFin hA) i.rev
      have hg_anti : StrictAnti g := by
        intro i j hij
        exact (A.orderEmbOfFin hA).strictMono (Fin.rev_lt_rev.2 hij)
      have hg_mem : ∀ i : Fin h, g i ∈ A := fun i => Finset.orderEmbOfFin_mem A hA i.rev
      let gEquiv : Fin h ≃ A :=
        Equiv.ofBijective (fun i => ⟨g i, hg_mem i⟩)
          ⟨fun i j hij => hg_anti.injective (Subtype.mk.inj hij),
           fun ⟨y, hy⟩ => by
             have hrange : y ∈ Set.range (A.orderEmbOfFin hA) := by
               rw [Finset.range_orderEmbOfFin]; exact hy
             rcases hrange with ⟨k, rfl⟩
             exact ⟨k.rev, Subtype.ext (by simp [g])⟩⟩
      let ptEquiv : Fin h ≃ A :=
        Equiv.ofBijective (fun i => ⟨π (t i), Finset.mem_image_of_mem (π ∘ t) (Finset.mem_univ i)⟩)
          ⟨fun i j hij => ht (π.injective (Subtype.mk.inj hij)),
           fun ⟨y, hy⟩ => by rcases Finset.mem_image.1 hy with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
      let τ : Equiv.Perm (Fin h) := ptEquiv.trans gEquiv.symm
      have hτ_eq : ∀ i : Fin h, π (t i) = g (τ i) := by
        intro i
        have := congrArg Subtype.val (gEquiv.apply_symm_apply (ptEquiv i))
        exact this.symm
      let σ : Equiv.Perm (Fin m) := π * extPerm τ⁻¹
      have hσ_anti : StrictAnti (σ ∘ t) := by
        have hcomp : σ ∘ t = g := by
          funext i
          simp only [Function.comp_apply, σ, Equiv.Perm.mul_apply, hext_t, hτ_eq]
          change g (τ (τ.symm i)) = g i
          rw [Equiv.apply_symm_apply]
        rw [hcomp]; exact hg_anti
      refine ⟨(τ, ⟨σ, hσ_anti⟩), ?_⟩
      simp only [Ψ, σ, mul_assoc, ← hext_mul, inv_mul_cancel, hext_one, mul_one]
  have hcard := Fintype.card_of_bijective hΨ_bij
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype] at hcard
  exact hcard

/-- Recursive predicate defining an ordered eligible distinct `h`-tuple of event indices
for an order-independent eligibility rule `elig` (`65X (4)`). -/
def IsEligibleHist {m : ℕ} (elig : ∀ {k : ℕ}, (Fin k → Fin m) → Fin m → Prop) :
    ∀ {h : ℕ}, (Fin h → Fin m) → Prop
  | 0, _ => True
  | k + 1, t =>
      IsEligibleHist elig (fun i : Fin k => t i.castSucc) ∧
      elig (fun i : Fin k => t i.castSucc) (t (Fin.last k)) ∧
      ∀ i : Fin k, t i.castSucc ≠ t (Fin.last k)

lemma isEligibleHist_injective {m : ℕ} (elig : ∀ {k : ℕ}, (Fin k → Fin m) → Fin m → Prop) :
    ∀ {h : ℕ} {t : Fin h → Fin m}, IsEligibleHist elig t → Function.Injective t
  | 0, _, _ => fun i => Fin.elim0 i
  | k + 1, t, ⟨ht_prev, _, hfresh⟩ => by
    have hinj := isEligibleHist_injective elig ht_prev
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
      exact absurd hij.symm (hfresh j')
    · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
      · exact absurd hij (hfresh i')
      · exact congrArg Fin.castSucc (hinj hij)

instance instDecidablePredIsEligibleHist {m : ℕ}
    (elig : ∀ {k : ℕ}, (Fin k → Fin m) → Fin m → Prop)
    [∀ k (t : Fin k → Fin m), DecidablePred (elig t)] :
    ∀ {h : ℕ}, DecidablePred (@IsEligibleHist m elig h)
  | 0 => fun _ => isTrue trivial
  | k + 1 => fun _ =>
      letI : DecidablePred (@IsEligibleHist m elig k) :=
        @instDecidablePredIsEligibleHist m elig _ k
      instDecidableAnd

/-- Probability mass of the positive intersection `⋂_{r < h} E_{t(r)}` under weights `μ`. -/
def histMass {Ω : Type*} [Fintype Ω] {m h : ℕ} (μ : Ω → ℝ)
    (E : Fin m → Ω → Prop) [∀ i, DecidablePred (E i)] (t : Fin h → Fin m) : ℝ :=
  ∑ ω : Ω, μ ω * ind (fun x => ∀ r : Fin h, E (t r) x) ω

/-- **Random-order frontier mass expectation bound (`65X (4)`):**
if at every eligible history `t` of length `k < H`, the sum of conditional probabilities of fresh
eligible next events is at most `Λ` (i.e., `∑_{i eligible fresh} Pr(F_t ∩ E_i) ≤ Λ · Pr(F_t)`),
then for every `h ≤ H`:
1. The total mass of all ordered eligible `h`-tuples is at most `Λ ^ h`;
2. Averaged over a uniformly random ordering `σ : Equiv.Perm (Fin m)`, the decreasing-path
   frontier mass `b_h(σ)` satisfies `𝔼_σ[b_h(σ)] ≤ Λ ^ h / h!`. -/
theorem random_order_frontier_bound {Ω : Type*} [Fintype Ω] {m H : ℕ}
    (μ : Ω → ℝ) (hμ1 : ∑ ω : Ω, μ ω = 1)
    (E : Fin m → Ω → Prop) [∀ i, DecidablePred (E i)]
    (elig : ∀ {k : ℕ}, (Fin k → Fin m) → Fin m → Prop)
    [∀ k (t : Fin k → Fin m), DecidablePred (elig t)]
    (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hstep : ∀ {k : ℕ}, k < H → ∀ t : Fin k → Fin m, IsEligibleHist elig t →
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => elig t i ∧ ∀ r : Fin k, t r ≠ i),
        histMass μ E (Fin.snoc t i) ≤ Λ * histMass μ E t) :
    ∀ h : ℕ, h ≤ H →
      (∑ t ∈ (Finset.univ : Finset (Fin h → Fin m)).filter (IsEligibleHist elig),
          histMass μ E t ≤ Λ ^ h) ∧
      ((∑ σ : Equiv.Perm (Fin m),
          ∑ t ∈ (Finset.univ : Finset (Fin h → Fin m)).filter
            (fun t => IsEligibleHist elig t ∧ StrictAnti (σ ∘ t)),
            histMass μ E t) / (m.factorial : ℝ) ≤ Λ ^ h / (h.factorial : ℝ)) := by
  have hord : ∀ h : ℕ, h ≤ H →
      ∑ t ∈ (Finset.univ : Finset (Fin h → Fin m)).filter (IsEligibleHist elig),
        histMass μ E t ≤ Λ ^ h := by
    intro h
    induction h with
    | zero =>
      intro _
      have huniq : (Finset.univ : Finset (Fin 0 → Fin m)).filter (IsEligibleHist elig) =
          {Fin.elim0} := by
        ext t
        rw [Finset.mem_filter, Finset.mem_singleton]
        simp only [Finset.mem_univ, true_and, IsEligibleHist, true_iff]
        funext i; exact Fin.elim0 i
      rw [huniq, Finset.sum_singleton, pow_zero]
      unfold histMass ind
      simp [hμ1]
    | succ k ih =>
      intro hkH
      let hsplitEquiv : (Fin (k + 1) → Fin m) ≃ (Fin k → Fin m) × Fin m :=
        { toFun := fun t => (fun i => t i.castSucc, t (Fin.last k))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun t => by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [Fin.snoc]
            · simp [Fin.snoc]
          right_inv := fun ⟨t, a⟩ => by
            ext i
            · simp [Fin.snoc]
            · simp [Fin.snoc] }
      have hsum_eq :
          ∑ t ∈ (Finset.univ : Finset (Fin (k + 1) → Fin m)).filter (IsEligibleHist elig),
            histMass μ E t =
          ∑ t ∈ (Finset.univ : Finset (Fin k → Fin m)).filter (IsEligibleHist elig),
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => elig t i ∧ ∀ r : Fin k, t r ≠ i),
              histMass μ E (Fin.snoc t i) := by
        rw [Finset.sum_filter]
        rw [Fintype.sum_equiv hsplitEquiv _
          (fun p => if IsEligibleHist elig (Fin.snoc p.1 p.2) then histMass μ E (Fin.snoc p.1 p.2) else 0)
          (fun t => by
            have : hsplitEquiv.symm (hsplitEquiv t) = t := hsplitEquiv.symm_apply_apply t
            dsimp [hsplitEquiv] at this ⊢
            simp [this])]
        rw [Fintype.sum_prod_type, Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : IsEligibleHist elig t
        · rw [ite_eq_left ht, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hiff : IsEligibleHist elig (Fin.snoc t i) ↔
              elig t i ∧ ∀ r : Fin k, t r ≠ i := by
            simp only [IsEligibleHist, Fin.snoc_castSucc, Fin.snoc_last, ht, true_and]
          by_cases hi : elig t i ∧ ∀ r : Fin k, t r ≠ i
          · rw [ite_eq_left (hiff.2 hi), ite_eq_left hi]
          · rw [ite_eq_right (mt hiff.1 hi), ite_eq_right hi]
        · rw [ite_eq_right ht]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hnot : ¬ IsEligibleHist elig (Fin.snoc t i) := by
            intro hsnoc
            exact ht (by simpa only [IsEligibleHist, Fin.snoc_castSucc] using hsnoc.1)
          rw [ite_eq_right hnot]
      rw [hsum_eq]
      calc ∑ t ∈ (Finset.univ : Finset (Fin k → Fin m)).filter (IsEligibleHist elig),
              ∑ i ∈ Finset.univ.filter (fun i : Fin m => elig t i ∧ ∀ r : Fin k, t r ≠ i),
                histMass μ E (Fin.snoc t i)
          ≤ ∑ t ∈ (Finset.univ : Finset (Fin k → Fin m)).filter (IsEligibleHist elig),
              Λ * histMass μ E t :=
            Finset.sum_le_sum fun t ht => hstep (by omega) t (Finset.mem_filter.1 ht).2
        _ = Λ * ∑ t ∈ (Finset.univ : Finset (Fin k → Fin m)).filter (IsEligibleHist elig),
              histMass μ E t := (Finset.mul_sum _ _ _).symm
        _ ≤ Λ * Λ ^ k := mul_le_mul_of_nonneg_left (ih (by omega)) hΛ
        _ = Λ ^ (k + 1) := by ring
  intro h hh
  have h1 := hord h hh
  refine ⟨h1, ?_⟩
  have hswap :
      ∑ σ : Equiv.Perm (Fin m),
        ∑ t ∈ (Finset.univ : Finset (Fin h → Fin m)).filter
          (fun t => IsEligibleHist elig t ∧ StrictAnti (σ ∘ t)),
          histMass μ E t =
      ∑ t ∈ (Finset.univ : Finset (Fin h → Fin m)).filter (IsEligibleHist elig),
        (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
          (fun σ : Equiv.Perm (Fin m) => StrictAnti (σ ∘ t))).card : ℝ) *
          histMass μ E t := by
    have hrewrite : ∀ σ : Equiv.Perm (Fin m),
        ∑ t ∈ (Finset.univ : Finset (Fin h → Fin m)).filter
          (fun t => IsEligibleHist elig t ∧ StrictAnti (σ ∘ t)), histMass μ E t =
        ∑ t ∈ (Finset.univ : Finset (Fin h → Fin m)).filter (IsEligibleHist elig),
          if StrictAnti (σ ∘ t) then histMass μ E t else 0 := by
      intro σ
      rw [← Finset.sum_filter, Finset.filter_filter]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hmpos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos m)
  have hhpos : (0 : ℝ) < (h.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos h)
  have hcount : ∀ t ∈ (Finset.univ : Finset (Fin h → Fin m)).filter (IsEligibleHist elig),
      (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
          (fun σ : Equiv.Perm (Fin m) => StrictAnti (σ ∘ t))).card : ℝ) =
        (m.factorial : ℝ) / (h.factorial : ℝ) := by
    intro t ht
    have hinj := isEligibleHist_injective elig (Finset.mem_filter.1 ht).2
    have hc : (h.factorial : ℝ) *
        (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
          (fun σ : Equiv.Perm (Fin m) => StrictAnti (σ ∘ t))).card : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast perm_decreasing_count t hinj
    field_simp [hhpos.ne']
    linarith
  rw [hswap]
  have hfactor :
      ∑ t ∈ (Finset.univ : Finset (Fin h → Fin m)).filter (IsEligibleHist elig),
        (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
          (fun σ : Equiv.Perm (Fin m) => StrictAnti (σ ∘ t))).card : ℝ) *
          histMass μ E t =
      ((m.factorial : ℝ) / (h.factorial : ℝ)) *
        ∑ t ∈ (Finset.univ : Finset (Fin h → Fin m)).filter (IsEligibleHist elig),
          histMass μ E t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => by rw [hcount t ht]
  rw [hfactor]
  have hdiv : ((m.factorial : ℝ) / (h.factorial : ℝ) *
      ∑ t ∈ (Finset.univ : Finset (Fin h → Fin m)).filter (IsEligibleHist elig), histMass μ E t) /
      (m.factorial : ℝ) =
      (∑ t ∈ (Finset.univ : Finset (Fin h → Fin m)).filter (IsEligibleHist elig), histMass μ E t) /
        (h.factorial : ℝ) := by
    field_simp [hmpos.ne', hhpos.ne']
  rw [hdiv]
  exact div_le_div_of_nonneg_right h1 hhpos.le

end GuardDeletion

/-! ## §6 Singleton Telescope & Dense-Group Envelope Variance (`66X (1)–(2)`) -/

section EnvelopeVariance

/-- **Upgrade singleton-vs-nonemptiness telescope (`65X (1)` / `66X (1)`):**
from `s 0 = q 0`, `q t ≤ 1`, and `s (j+1) ≤ 2 (q (j+1) - q'_j)` for all `j < t`,
`2 s_0 + ∑_{j=1}^t s_j ≤ 2 + 2 ∑_{j < t} (q_j - q'_j)`. -/
theorem upgrade_singleton_telescope {t : ℕ}
    (s q : Fin (t + 1) → ℝ) (q' : Fin t → ℝ)
    (hs0 : s 0 = q 0) (hqt : q (Fin.last t) ≤ 1)
    (hstep : ∀ j : Fin t, s j.succ ≤ 2 * (q j.succ - q' j)) :
    2 * s 0 + ∑ j : Fin t, s j.succ ≤ 2 + 2 * ∑ j : Fin t, (q j.castSucc - q' j) := by
  have htele : ∑ j : Fin t, (q j.succ - q j.castSucc) = q (Fin.last t) - q 0 := by
    clear hs0 hqt hstep s q'
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have hsub := ih (fun i : Fin (k + 1) => q i.castSucc)
      have hcast : ∀ j : Fin k, q j.castSucc.succ - q j.castSucc.castSucc =
          q j.succ.castSucc - q j.castSucc.castSucc := fun j => rfl
      simp_rw [hcast]
      rw [hsub]
      change (q (Fin.last k).castSucc - q 0) +
        (q (Fin.last (k + 1)) - q (Fin.last k).castSucc) = q (Fin.last (k + 1)) - q 0
      ring
  have hsum_le : ∑ j : Fin t, s j.succ ≤ 2 * ∑ j : Fin t, (q j.succ - q' j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hstep j
  have hdiff : ∑ j : Fin t, (q j.succ - q' j) =
      (∑ j : Fin t, (q j.succ - q j.castSucc)) + ∑ j : Fin t, (q j.castSucc - q' j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Averaged value corollary of `66X (1)`: if every level satisfies `q_j - q'_j ≤ δ`,
then `min_j s_j ≤ (2 + 2 t δ) / (t + 2)`. -/
theorem upgrade_min_value_bound {t : ℕ}
    (s q : Fin (t + 1) → ℝ) (q' : Fin t → ℝ) (smin δ : ℝ)
    (hs0 : s 0 = q 0) (hqt : q (Fin.last t) ≤ 1)
    (hstep : ∀ j : Fin t, s j.succ ≤ 2 * (q j.succ - q' j))
    (hmin : ∀ j : Fin (t + 1), smin ≤ s j)
    (hδ : ∀ j : Fin t, q j.castSucc - q' j ≤ δ) :
    smin ≤ (2 + 2 * (t : ℝ) * δ) / ((t : ℝ) + 2) := by
  have htele := upgrade_singleton_telescope s q q' hs0 hqt hstep
  have hlow : ((t : ℝ) + 2) * smin ≤ 2 * s 0 + ∑ j : Fin t, s j.succ := by
    have hsum : (t : ℝ) * smin ≤ ∑ j : Fin t, s j.succ := by
      calc (t : ℝ) * smin = ∑ _j : Fin t, smin := by simp
        _ ≤ ∑ j : Fin t, s j.succ := Finset.sum_le_sum fun j _ => hmin j.succ
    linarith [hmin 0]
  have hup : ∑ j : Fin t, (q j.castSucc - q' j) ≤ (t : ℝ) * δ := by
    calc ∑ j : Fin t, (q j.castSucc - q' j)
        ≤ ∑ _j : Fin t, δ := Finset.sum_le_sum fun j _ => hδ j
      _ = (t : ℝ) * δ := by simp
  have hpos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  rw [le_div_iff₀ hpos]
  nlinarith

/-- **Exact matching reverse bound (`66X` Loop 1):**
the prefix strategy putting mass `1 / (t + 2)` on each `i < t` and mass `2 / (t + 2)` on `i = t`
achieves exact payoff `2 / (t + 2)` at every level `0 ≤ j ≤ t`. -/
theorem prefix_lower_strategy_exact (t : ℕ) (j : Fin (t + 1)) :
    (∑ i : Fin t,
        (if j.val ≤ i.val then ((2 : ℝ) ^ (i.val - j.val))⁻¹ else 0) * (1 / ((t : ℝ) + 2))) +
      ((2 : ℝ) ^ (t - j.val))⁻¹ * (2 / ((t : ℝ) + 2)) = 2 / ((t : ℝ) + 2) := by
  have hgeom : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, ((2 : ℝ) ^ k)⁻¹) + 2 * ((2 : ℝ) ^ n)⁻¹ = 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hpow : ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ / 2 := by
        rw [pow_succ, mul_inv]; ring
      linarith
  have hsum_eq : ∑ i : Fin t, (if j.val ≤ i.val then ((2 : ℝ) ^ (i.val - j.val))⁻¹ else 0) =
      ∑ k ∈ Finset.range (t - j.val), ((2 : ℝ) ^ k)⁻¹ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => i.val - j.val) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ hEq
      rw [Finset.mem_filter] at hi₁ hi₂
      exact Fin.ext (by omega)
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨j.val + k, by omega⟩, ?_, by simp⟩
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro i _; rfl
  rw [← Finset.sum_mul, hsum_eq]
  have hg := hgeom (t - j.val)
  calc (∑ k ∈ Finset.range (t - j.val), ((2 : ℝ) ^ k)⁻¹) * (1 / ((t : ℝ) + 2)) +
        ((2 : ℝ) ^ (t - j.val))⁻¹ * (2 / ((t : ℝ) + 2))
      = ((∑ k ∈ Finset.range (t - j.val), ((2 : ℝ) ^ k)⁻¹) + 2 * ((2 : ℝ) ^ (t - j.val))⁻¹) *
          (1 / ((t : ℝ) + 2)) := by ring
    _ = 2 * (1 / ((t : ℝ) + 2)) := by rw [hg]
    _ = 2 / ((t : ℝ) + 2) := by ring

/-- **Joint `L¹` approximation transfer (`66X` Loop 1):**
an `L¹` indicator error `η` shifts the fiber gap `2 |𝔼[χ T]|` by at most `2 η`,
and adds at most `4 t η / (t + 2)` to the averaged value bound of `(1)`. -/
theorem simulation_gap_transfer {Ω : Type*} [Fintype Ω]
    (μ χ T T' : Ω → ℝ) (η : ℝ)
    (hμ : ∀ ω, 0 ≤ μ ω) (hχ : ∀ ω, |χ ω| ≤ 1)
    (hL1 : ∑ ω : Ω, μ ω * |T ω - T' ω| ≤ η) :
    |2 * (∑ ω : Ω, μ ω * χ ω * T ω) - 2 * (∑ ω : Ω, μ ω * χ ω * T' ω)| ≤ 2 * η := by
  have hdiff : 2 * (∑ ω : Ω, μ ω * χ ω * T ω) - 2 * (∑ ω : Ω, μ ω * χ ω * T' ω) =
      2 * ∑ ω : Ω, μ ω * χ ω * (T ω - T' ω) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hbound : |∑ ω : Ω, μ ω * χ ω * (T ω - T' ω)| ≤ η := by
    calc |∑ ω : Ω, μ ω * χ ω * (T ω - T' ω)|
        ≤ ∑ ω : Ω, |μ ω * χ ω * (T ω - T' ω)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω : Ω, μ ω * |T ω - T' ω| := by
          refine Finset.sum_le_sum fun ω _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hμ ω)]
          calc μ ω * |χ ω| * |T ω - T' ω|
              ≤ μ ω * 1 * |T ω - T' ω| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hχ ω) (hμ ω)) (abs_nonneg _)
            _ = μ ω * |T ω - T' ω| := by ring
      _ ≤ η := hL1
  linarith

/-- **Pointwise uncovered-point charging (`66X (2)`):**
for groups `E_{v,i} ⊆ B_v`, a disjoint designation `D_v ⊆ B_v` covering `⋃_v B_v`,
nonnegative weighted counts `Y_v = ∑_i w_{v,i} [E_{v,i}]`, any unchanged residual `R`,
and any scales `c_v > 0`:
- every uncovered point in `(⋃ B_v ∪ R) △ (⋃ E_{v,i} ∪ R)` pays exactly `1` on its designated `D_v`,
- every covered point pays `(1 - Y_v / c_v)² ≥ 0`,
so pointwise `[symmDiff] ≤ ∑_v [D_v](1 - Y_v / c_v)² ≤ ∑_v [B_v](1 - Y_v / c_v)²`. -/
theorem dense_group_pointwise_charge {Ω V : Type*} [Fintype V]
    {I : V → Type*} [∀ v, Fintype (I v)]
    (B D : V → Ω → Prop) [∀ v, DecidablePred (B v)] [∀ v, DecidablePred (D v)]
    (E : (v : V) → I v → Ω → Prop) [∀ v i, DecidablePred (E v i)]
    (R : Ω → Prop) [DecidablePred R]
    (w : (v : V) → I v → ℝ) (c : V → ℝ)
    (hE_sub : ∀ v i ω, E v i ω → B v ω)
    (hD_sub : ∀ v ω, D v ω → B v ω)
    (hD_cover : ∀ ω, (∃ v, B v ω) → ∃ v, D v ω)
    (ω : Ω) :
    let Y : V → ℝ := fun v => ∑ i : I v, w v i * ind (E v i) ω
    ind (fun x => ((∃ v, B v x) ∨ R x) ≠ ((∃ v, ∃ i, E v i x) ∨ R x)) ω ≤
      ∑ v : V, ind (D v) ω * (1 - Y v / c v) ^ 2 ∧
    ∑ v : V, ind (D v) ω * (1 - Y v / c v) ^ 2 ≤
      ∑ v : V, ind (B v) ω * (1 - Y v / c v) ^ 2 := by
  intro Y
  have hterm_nonneg : ∀ (P : V → Ω → Prop) [∀ v, DecidablePred (P v)] (v : V),
      0 ≤ ind (P v) ω * (1 - Y v / c v) ^ 2 :=
    fun P _ v => mul_nonneg (ind_nonneg (P v) ω) (sq_nonneg _)
  constructor
  · by_cases hdiff : ((∃ v, B v ω) ∨ R ω) ≠ ((∃ v, ∃ i, E v i ω) ∨ R ω)
    · have hB : ∃ v, B v ω := by
        by_contra hnoB
        apply hdiff
        have hnoE : ¬ ∃ v, ∃ i, E v i ω := by
          rintro ⟨v, i, hE⟩; exact hnoB ⟨v, hE_sub v i ω hE⟩
        simp [hnoB, hnoE]
      have hnoE : ¬ ∃ v, ∃ i, E v i ω := by
        rintro ⟨v, i, hE⟩
        apply hdiff
        have hB' : ∃ v, B v ω := ⟨v, hE_sub v i ω hE⟩
        simp [hB', show ∃ v, ∃ i, E v i ω from ⟨v, i, hE⟩]
      obtain ⟨v₀, hv₀⟩ := hD_cover ω hB
      have hYv₀ : Y v₀ = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hni : ¬ E v₀ i ω := fun hi => hnoE ⟨v₀, i, hi⟩
        simp [ind, hni]
      have hval : ind (D v₀) ω * (1 - Y v₀ / c v₀) ^ 2 = 1 := by
        simp [ind, hv₀, hYv₀]
      have hind1 : ind (fun x => ((∃ v, B v x) ∨ R x) ≠ ((∃ v, ∃ i, E v i x) ∨ R x)) ω = 1 := by
        simp [ind, hdiff]
      calc ind (fun x => ((∃ v, B v x) ∨ R x) ≠ ((∃ v, ∃ i, E v i x) ∨ R x)) ω
          = ind (D v₀) ω * (1 - Y v₀ / c v₀) ^ 2 := by rw [hind1, hval]
        _ ≤ ∑ v : V, ind (D v) ω * (1 - Y v / c v) ^ 2 :=
          Finset.single_le_sum (f := fun v => ind (D v) ω * (1 - Y v / c v) ^ 2)
            (fun v _ => hterm_nonneg D v) (Finset.mem_univ v₀)
    · have hind0 : ind (fun x => ((∃ v, B v x) ∨ R x) ≠ ((∃ v, ∃ i, E v i x) ∨ R x)) ω = 0 := by
        simp [ind, hdiff]
      rw [hind0]
      exact Finset.sum_nonneg fun v _ => hterm_nonneg D v
  · refine Finset.sum_le_sum fun v _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    unfold ind
    by_cases hDv : D v ω
    · simp [hDv, hD_sub v ω hDv]
    · by_cases hBv : B v ω <;> simp [hDv, hBv]

/-- **Dense-group envelope variance theorem (`66X (2)`):**
enlarging `E_{v,i} ⊆ B_v` to `B_v` (leaving any residual `R` unchanged) incurs symmetric-difference
error bounded both by the designated-region variance sum and by the whole-envelope sum:
`Pr[(⋃ B_v ∪ R) △ (⋃ E_{v,i} ∪ R)] ≤ ∑_v Pr(D_v) E[(1 - Y_v/c_v)² | D_v] ≤ ∑_v Pr(B_v) E[(1 - Y_v/c_v)² | B_v]`. -/
theorem dense_group_envelope_variance {Ω V : Type*} [Fintype Ω] [Fintype V]
    {I : V → Type*} [∀ v, Fintype (I v)]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (B D : V → Ω → Prop) [∀ v, DecidablePred (B v)] [∀ v, DecidablePred (D v)]
    (E : (v : V) → I v → Ω → Prop) [∀ v i, DecidablePred (E v i)]
    (R : Ω → Prop) [DecidablePred R]
    (w : (v : V) → I v → ℝ) (c : V → ℝ)
    (hE_sub : ∀ v i ω, E v i ω → B v ω)
    (hD_sub : ∀ v ω, D v ω → B v ω)
    (hD_cover : ∀ ω, (∃ v, B v ω) → ∃ v, D v ω) :
    let Y : V → Ω → ℝ := fun v ω => ∑ i : I v, w v i * ind (E v i) ω
    (∑ ω : Ω, μ ω * ind (fun x => ((∃ v, B v x) ∨ R x) ≠ ((∃ v, ∃ i, E v i x) ∨ R x)) ω) ≤
      (∑ v : V, ∑ ω : Ω, μ ω * ind (D v) ω * (1 - Y v ω / c v) ^ 2) ∧
    (∑ v : V, ∑ ω : Ω, μ ω * ind (D v) ω * (1 - Y v ω / c v) ^ 2) ≤
      (∑ v : V, ∑ ω : Ω, μ ω * ind (B v) ω * (1 - Y v ω / c v) ^ 2) := by
  intro Y
  have hpt := fun ω => dense_group_pointwise_charge B D E R w c hE_sub hD_sub hD_cover ω
  constructor
  · calc ∑ ω : Ω, μ ω * ind (fun x => ((∃ v, B v x) ∨ R x) ≠ ((∃ v, ∃ i, E v i x) ∨ R x)) ω
        ≤ ∑ ω : Ω, μ ω * ∑ v : V, ind (D v) ω * (1 - Y v ω / c v) ^ 2 :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω).1 (hμ ω)
      _ = ∑ ω : Ω, ∑ v : V, μ ω * ind (D v) ω * (1 - Y v ω / c v) ^ 2 := by
          refine Finset.sum_congr rfl fun ω _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ v : V, ∑ ω : Ω, μ ω * ind (D v) ω * (1 - Y v ω / c v) ^ 2 := Finset.sum_comm
  · refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun ω _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (hμ ω)
    unfold ind
    by_cases hDv : D v ω
    · simp [hDv, hD_sub v ω hDv]
    · by_cases hBv : B v ω <;> simp [hDv, hBv]

/-- **Relative-variance specialization of `66X (2)`:**
when `c = E[Y | D] > 0`, `Pr(D) · E[(1 - Y / c)² | D] = (∑ μ [D] Y²) / (∑ μ [D] Y)² · Pr(D)² - Pr(D)`,
i.e., `E[(1 - Y / c)² | D] = E[Y² | D] / (E[Y | D])² - 1`. -/
theorem dense_group_rel_var_eq {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (D : Ω → Prop) [DecidablePred D] (Y : Ω → ℝ)
    (hpD : 0 < ∑ ω : Ω, μ ω * ind D ω)
    (hEY : 0 < ∑ ω : Ω, μ ω * ind D ω * Y ω) :
    let pD := ∑ ω : Ω, μ ω * ind D ω
    let c := (∑ ω : Ω, μ ω * ind D ω * Y ω) / pD
    (∑ ω : Ω, μ ω * ind D ω * (1 - Y ω / c) ^ 2) / pD =
      ((∑ ω : Ω, μ ω * ind D ω * Y ω ^ 2) / pD) / c ^ 2 - 1 := by
  intro pD c
  have hpD_ne : pD ≠ 0 := hpD.ne'
  have hc : c ≠ 0 := (div_pos hEY hpD).ne'
  have hexp : ∑ ω : Ω, μ ω * ind D ω * (1 - Y ω / c) ^ 2 =
      pD - 2 * (∑ ω : Ω, μ ω * ind D ω * Y ω) / c +
        (∑ ω : Ω, μ ω * ind D ω * Y ω ^ 2) / c ^ 2 := by
    have hpt : ∀ ω : Ω, μ ω * ind D ω * (1 - Y ω / c) ^ 2 =
        μ ω * ind D ω - (2 / c) * (μ ω * ind D ω * Y ω) +
          (1 / c ^ 2) * (μ ω * ind D ω * Y ω ^ 2) := fun ω => by field_simp [hc]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change pD - 2 / c * (∑ ω, μ ω * ind D ω * Y ω) +
        1 / c ^ 2 * (∑ ω, μ ω * ind D ω * Y ω ^ 2) = _
    ring
  rw [hexp]
  have hY_eq : ∑ ω : Ω, μ ω * ind D ω * Y ω = c * pD := by
    dsimp [c]; field_simp [hpD_ne]
  rw [hY_eq]
  field_simp [hpD_ne, hc]
  ring

/-- **Approximate `p`-ary pair-control bound (`66X` Loop 1):**
for `N` events `E_i ⊆ B` with conditional marginal probabilities in `[(1 - δ) q, (1 + δ) q]`
and conditional pair probabilities `≤ (1 + δ) q²` (`δ ≥ 0`, `q > 0`, `N ≥ 1`),
`Pr(B \ ⋃ E_i) ≤ Pr(B) · ((1 + δ) / (N q) + 3 δ)`. -/
theorem approx_pary_pair_bound {Ω : Type*} [Fintype Ω] {N : ℕ} (hN : 1 ≤ N)
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (B : Ω → Prop) [DecidablePred B]
    (E : Fin N → Ω → Prop) [∀ i, DecidablePred (E i)]
    (hE_sub : ∀ i ω, E i ω → B ω)
    (q δ : ℝ) (hq : 0 < q) (hδ : 0 ≤ δ)
    (h1_lo : ∀ i : Fin N, (1 - δ) * q * (∑ ω : Ω, μ ω * ind B ω) ≤
        ∑ ω : Ω, μ ω * ind (E i) ω)
    (h1_hi : ∀ i : Fin N, ∑ ω : Ω, μ ω * ind (E i) ω ≤
        (1 + δ) * q * (∑ ω : Ω, μ ω * ind B ω))
    (h2_hi : ∀ i j : Fin N, i ≠ j →
        ∑ ω : Ω, μ ω * ind (E i) ω * ind (E j) ω ≤
          (1 + δ) * q ^ 2 * (∑ ω : Ω, μ ω * ind B ω)) :
    ∑ ω : Ω, μ ω * ind (fun x => B x ∧ ¬ ∃ i : Fin N, E i x) ω ≤
      (∑ ω : Ω, μ ω * ind B ω) * ((1 + δ) / ((N : ℝ) * q) + 3 * δ) := by
  set pB : ℝ := ∑ ω : Ω, μ ω * ind B ω
  have hpB0 : 0 ≤ pB := Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (ind_nonneg B ω)
  set c : ℝ := (N : ℝ) * q
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hcpos : 0 < c := mul_pos hNpos hq
  let Y : Ω → ℝ := fun ω => ∑ i : Fin N, ind (E i) ω
  have hcharge : ∑ ω : Ω, μ ω * ind (fun x => B x ∧ ¬ ∃ i : Fin N, E i x) ω ≤
      ∑ ω : Ω, μ ω * ind B ω * (1 - Y ω / c) ^ 2 := by
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : B ω ∧ ¬ ∃ i : Fin N, E i ω
    · have hY0 : Y ω = 0 := Finset.sum_eq_zero fun i _ => by
        have hni : ¬ E i ω := fun hi => h.2 ⟨i, hi⟩
        simp [ind, hni]
      simp [ind, h, hY0]
    · have hind0 : ind (fun x => B x ∧ ¬ ∃ i : Fin N, E i x) ω = 0 := by
        unfold ind; rw [ite_eq_right h]
      rw [hind0, mul_zero]
      exact mul_nonneg (mul_nonneg (hμ ω) (ind_nonneg B ω)) (sq_nonneg _)
  have hBE : ∀ i : Fin N, ∀ ω : Ω, ind B ω * ind (E i) ω = ind (E i) ω := by
    intro i ω; unfold ind
    by_cases hi : E i ω
    · simp [hi, hE_sub i ω hi]
    · simp [hi]
  have hEY_lo : (1 - δ) * c * pB ≤ ∑ ω : Ω, μ ω * ind B ω * Y ω := by
    have hEq : ∑ ω : Ω, μ ω * ind B ω * Y ω = ∑ i : Fin N, ∑ ω : Ω, μ ω * ind (E i) ω := by
      simp_rw [Y, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => by
        rw [mul_assoc, hBE i ω]
    rw [hEq]
    calc (1 - δ) * c * pB = ∑ _i : Fin N, (1 - δ) * q * pB := by simp [c]; ring
      _ ≤ ∑ i : Fin N, ∑ ω : Ω, μ ω * ind (E i) ω := Finset.sum_le_sum fun i _ => h1_lo i
  have hEY2_hi : ∑ ω : Ω, μ ω * ind B ω * Y ω ^ 2 ≤
      ((1 + δ) * c + (1 + δ) * c ^ 2) * pB := by
    have hY2 : ∀ ω : Ω, ind B ω * Y ω ^ 2 =
        (∑ i : Fin N, ind (E i) ω) +
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), ind (E i) ω * ind (E j) ω := by
      intro ω
      have hsq : Y ω ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ind (E i) ω * ind (E j) ω := by
        rw [sq, Finset.sum_mul_sum]
      rw [hsq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · rw [← mul_assoc, hBE i ω, ← sq, ind_sq]
      · rw [Finset.erase_eq, Finset.sdiff_singleton_eq_erase]
        refine Finset.sum_congr ?_ fun j _ => by rw [← mul_assoc, hBE i ω]
        ext j; simp [Finset.mem_erase, Finset.mem_filter]
    have hsplit : ∑ ω : Ω, μ ω * ind B ω * Y ω ^ 2 =
        (∑ i : Fin N, ∑ ω : Ω, μ ω * ind (E i) ω) +
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
            ∑ ω : Ω, μ ω * ind (E i) ω * ind (E j) ω := by
      simp_rw [mul_assoc, hY2, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]
    rw [hsplit]
    have hdiag : ∑ i : Fin N, ∑ ω : Ω, μ ω * ind (E i) ω ≤ (1 + δ) * c * pB := by
      calc ∑ i : Fin N, ∑ ω : Ω, μ ω * ind (E i) ω
          ≤ ∑ _i : Fin N, (1 + δ) * q * pB := Finset.sum_le_sum fun i _ => h1_hi i
        _ = (1 + δ) * c * pB := by simp [c]; ring
    have hoff : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          ∑ ω : Ω, μ ω * ind (E i) ω * ind (E j) ω ≤ (1 + δ) * c ^ 2 * pB := by
      calc ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
              ∑ ω : Ω, μ ω * ind (E i) ω * ind (E j) ω
          ≤ ∑ i : Fin N, ∑ _j ∈ Finset.univ.filter (fun j => j ≠ i),
              (1 + δ) * q ^ 2 * pB := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
            exact h2_hi i j (Ne.symm (Finset.mem_filter.1 hj).2)
        _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 + δ) * q ^ 2 * pB := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => mul_nonneg (mul_nonneg (by linarith) (sq_nonneg q)) hpB0
        _ = (1 + δ) * c ^ 2 * pB := by simp [c]; ring
    linarith
  have hexp : ∑ ω : Ω, μ ω * ind B ω * (1 - Y ω / c) ^ 2 =
      pB - (2 / c) * (∑ ω : Ω, μ ω * ind B ω * Y ω) +
        (1 / c ^ 2) * (∑ ω : Ω, μ ω * ind B ω * Y ω ^ 2) := by
    have hpt : ∀ ω : Ω, μ ω * ind B ω * (1 - Y ω / c) ^ 2 =
        μ ω * ind B ω - (2 / c) * (μ ω * ind B ω * Y ω) +
          (1 / c ^ 2) * (μ ω * ind B ω * Y ω ^ 2) := fun ω => by field_simp [hcpos.ne']; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  calc ∑ ω : Ω, μ ω * ind (fun x => B x ∧ ¬ ∃ i : Fin N, E i x) ω
      ≤ ∑ ω : Ω, μ ω * ind B ω * (1 - Y ω / c) ^ 2 := hcharge
    _ = pB - (2 / c) * (∑ ω : Ω, μ ω * ind B ω * Y ω) +
          (1 / c ^ 2) * (∑ ω : Ω, μ ω * ind B ω * Y ω ^ 2) := hexp
    _ ≤ pB - (2 / c) * ((1 - δ) * c * pB) +
          (1 / c ^ 2) * (((1 + δ) * c + (1 + δ) * c ^ 2) * pB) := by
        have h1 : (2 / c) * ((1 - δ) * c * pB) ≤ (2 / c) * (∑ ω : Ω, μ ω * ind B ω * Y ω) :=
          mul_le_mul_of_nonneg_left hEY_lo (by positivity)
        have h2 : (1 / c ^ 2) * (∑ ω : Ω, μ ω * ind B ω * Y ω ^ 2) ≤
            (1 / c ^ 2) * (((1 + δ) * c + (1 + δ) * c ^ 2) * pB) :=
          mul_le_mul_of_nonneg_left hEY2_hi (by positivity)
        linarith
    _ = pB * ((1 + δ) / c + 3 * δ) := by
        field_simp [hcpos.ne']; ring

/-- **Pairwise-independent bad-prefix corollary (`66X` Loop 1, `65X` Loop 3):**
for `N` pairwise-independent events `E_i ⊆ B` of exact conditional probability `p ∈ (0, 1]`,
`Pr(B \ ⋃ E_i) ≤ Pr(B) · (1 - p) / (N p)` (giving `≤ 2^{-(u+1)}` for `Pr(B) = 1/2, N = 2^{2u}, p = 2^{-u}`). -/
theorem bad_prefix_pairwise_indep_bound {Ω : Type*} [Fintype Ω] {N : ℕ} (hN : 1 ≤ N)
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (B : Ω → Prop) [DecidablePred B]
    (E : Fin N → Ω → Prop) [∀ i, DecidablePred (E i)]
    (hE_sub : ∀ i ω, E i ω → B ω)
    (p : ℝ) (hp : 0 < p)
    (h1 : ∀ i : Fin N, ∑ ω : Ω, μ ω * ind (E i) ω = p * (∑ ω : Ω, μ ω * ind B ω))
    (h2 : ∀ i j : Fin N, i ≠ j →
        ∑ ω : Ω, μ ω * ind (E i) ω * ind (E j) ω ≤ p ^ 2 * (∑ ω : Ω, μ ω * ind B ω)) :
    ∑ ω : Ω, μ ω * ind (fun x => B x ∧ ¬ ∃ i : Fin N, E i x) ω ≤
      (∑ ω : Ω, μ ω * ind B ω) * ((1 - p) / ((N : ℝ) * p)) := by
  set pB : ℝ := ∑ ω : Ω, μ ω * ind B ω
  have hpB0 : 0 ≤ pB := Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (ind_nonneg B ω)
  set c : ℝ := (N : ℝ) * p
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hcpos : 0 < c := mul_pos hNpos hp
  let Y : Ω → ℝ := fun ω => ∑ i : Fin N, ind (E i) ω
  have hcharge : ∑ ω : Ω, μ ω * ind (fun x => B x ∧ ¬ ∃ i : Fin N, E i x) ω ≤
      ∑ ω : Ω, μ ω * ind B ω * (1 - Y ω / c) ^ 2 := by
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : B ω ∧ ¬ ∃ i : Fin N, E i ω
    · have hY0 : Y ω = 0 := Finset.sum_eq_zero fun i _ => by
        have hni : ¬ E i ω := fun hi => h.2 ⟨i, hi⟩
        simp [ind, hni]
      simp [ind, h, hY0]
    · have hind0 : ind (fun x => B x ∧ ¬ ∃ i : Fin N, E i x) ω = 0 := by
        unfold ind; rw [ite_eq_right h]
      rw [hind0, mul_zero]
      exact mul_nonneg (mul_nonneg (hμ ω) (ind_nonneg B ω)) (sq_nonneg _)
  have hBE : ∀ i : Fin N, ∀ ω : Ω, ind B ω * ind (E i) ω = ind (E i) ω := by
    intro i ω; unfold ind
    by_cases hi : E i ω
    · simp [hi, hE_sub i ω hi]
    · simp [hi]
  have hEY : ∑ ω : Ω, μ ω * ind B ω * Y ω = c * pB := by
    have hEq : ∑ ω : Ω, μ ω * ind B ω * Y ω = ∑ i : Fin N, ∑ ω : Ω, μ ω * ind (E i) ω := by
      simp_rw [Y, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => by
        rw [mul_assoc, hBE i ω]
    rw [hEq]; simp [h1, c]; ring
  have hEY2 : ∑ ω : Ω, μ ω * ind B ω * Y ω ^ 2 ≤ (c + ((N : ℝ) * ((N : ℝ) - 1)) * p ^ 2) * pB := by
    have hY2 : ∀ ω : Ω, ind B ω * Y ω ^ 2 =
        (∑ i : Fin N, ind (E i) ω) +
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), ind (E i) ω * ind (E j) ω := by
      intro ω
      have hsq : Y ω ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ind (E i) ω * ind (E j) ω := by
        rw [sq, Finset.sum_mul_sum]
      rw [hsq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · rw [← mul_assoc, hBE i ω, ← sq, ind_sq]
      · rw [Finset.erase_eq, Finset.sdiff_singleton_eq_erase]
        refine Finset.sum_congr ?_ fun j _ => by rw [← mul_assoc, hBE i ω]
        ext j; simp [Finset.mem_erase, Finset.mem_filter]
    have hsplit : ∑ ω : Ω, μ ω * ind B ω * Y ω ^ 2 =
        (∑ i : Fin N, ∑ ω : Ω, μ ω * ind (E i) ω) +
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
            ∑ ω : Ω, μ ω * ind (E i) ω * ind (E j) ω := by
      simp_rw [mul_assoc, hY2, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]
    rw [hsplit]
    have hdiag : ∑ i : Fin N, ∑ ω : Ω, μ ω * ind (E i) ω = c * pB := by
      simp [h1, c]; ring
    have hoff : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          ∑ ω : Ω, μ ω * ind (E i) ω * ind (E j) ω ≤ (N : ℝ) * ((N : ℝ) - 1) * p ^ 2 * pB := by
      have hcard_f : ∀ i : Fin N,
          ((Finset.univ.filter (fun j : Fin N => j ≠ i)).card : ℝ) = (N : ℝ) - 1 := by
        intro i
        have hfeq : Finset.univ.filter (fun j : Fin N => j ≠ i) = Finset.univ.erase i := by
          ext j; simp [Finset.mem_erase, Finset.mem_filter]
        rw [hfeq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rw [Nat.cast_sub hN, Nat.cast_one]
      calc ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
              ∑ ω : Ω, μ ω * ind (E i) ω * ind (E j) ω
          ≤ ∑ i : Fin N, ∑ _j ∈ Finset.univ.filter (fun j => j ≠ i), p ^ 2 * pB :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
              h2 i j (Ne.symm (Finset.mem_filter.1 hj).2)
        _ = (N : ℝ) * ((N : ℝ) - 1) * p ^ 2 * pB := by
            simp only [Finset.sum_const, nsmul_eq_mul, hcard_f]
            simp; ring
    linarith
  have hexp : ∑ ω : Ω, μ ω * ind B ω * (1 - Y ω / c) ^ 2 =
      pB - (2 / c) * (∑ ω : Ω, μ ω * ind B ω * Y ω) +
        (1 / c ^ 2) * (∑ ω : Ω, μ ω * ind B ω * Y ω ^ 2) := by
    have hpt : ∀ ω : Ω, μ ω * ind B ω * (1 - Y ω / c) ^ 2 =
        μ ω * ind B ω - (2 / c) * (μ ω * ind B ω * Y ω) +
          (1 / c ^ 2) * (μ ω * ind B ω * Y ω ^ 2) := fun ω => by field_simp [hcpos.ne']; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  calc ∑ ω : Ω, μ ω * ind (fun x => B x ∧ ¬ ∃ i : Fin N, E i x) ω
      ≤ ∑ ω : Ω, μ ω * ind B ω * (1 - Y ω / c) ^ 2 := hcharge
    _ = pB - (2 / c) * (c * pB) +
          (1 / c ^ 2) * (∑ ω : Ω, μ ω * ind B ω * Y ω ^ 2) := by rw [hexp, hEY]
    _ ≤ pB - (2 / c) * (c * pB) +
          (1 / c ^ 2) * ((c + (N : ℝ) * ((N : ℝ) - 1) * p ^ 2) * pB) := by
        linarith [mul_le_mul_of_nonneg_left hEY2 (by positivity : (0 : ℝ) ≤ 1 / c ^ 2)]
    _ = pB * ((1 - p) / ((N : ℝ) * p)) := by
        dsimp [c]
        field_simp [hNpos.ne', hp.ne']
        ring

/-- **Multi-depth dense-group replacement tree bound (`66X` Loop 1):**
if a sequence of `D` replacement stages replaces `T_d` by `T_{d+1}` via designated regions of
total probability mass `≤ 1` and conditional variance error `≤ ν_d` at stage `d`,
then the cumulative `L¹` replacement error between `T_0` and `T_D` is at most `∑_{d < D} ν_d`. -/
theorem dense_group_tree_bound {Ω : Type*} [Fintype Ω] {D : ℕ}
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (T : Fin (D + 1) → Ω → ℝ) (ν : Fin D → ℝ)
    (hstage : ∀ d : Fin D,
      ∑ ω : Ω, μ ω * |T d.castSucc ω - T d.succ ω| ≤ ν d) :
    ∑ ω : Ω, μ ω * |T 0 ω - T (Fin.last D) ω| ≤ ∑ d : Fin D, ν d := by
  have htri : ∀ ω : Ω, |T 0 ω - T (Fin.last D) ω| ≤
      ∑ d : Fin D, |T d.castSucc ω - T d.succ ω| := by
    intro ω
    have htele : T 0 ω - T (Fin.last D) ω = ∑ d : Fin D, (T d.castSucc ω - T d.succ ω) := by
      clear hstage ν
      induction D with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        have hsub := ih (fun i : Fin (k + 1) => T i.castSucc)
        rw [Fin.castSucc_zero] at hsub
        change T 0 ω - T (Fin.last (k + 1)) ω =
          (∑ d : Fin k, (T d.castSucc.castSucc ω - T d.succ.castSucc ω)) +
            (T (Fin.last k).castSucc ω - T (Fin.last (k + 1)) ω)
        rw [← hsub]
        ring
    rw [htele]
    exact Finset.abs_sum_le_sum_abs _ _
  calc ∑ ω : Ω, μ ω * |T 0 ω - T (Fin.last D) ω|
      ≤ ∑ ω : Ω, μ ω * ∑ d : Fin D, |T d.castSucc ω - T d.succ ω| :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (htri ω) (hμ ω)
    _ = ∑ d : Fin D, ∑ ω : Ω, μ ω * |T d.castSucc ω - T d.succ ω| := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ d : Fin D, ν d := Finset.sum_le_sum fun d _ => hstage d

end EnvelopeVariance

/-! ## §7 Adaptive Full-Kernel Simulation & Pure-System Correlation (`66X` Loops 2–3, `(3)–(5)`) -/

section AdaptKernel

open scoped Classical

/-- Gaussian binomial coefficient `N_p(b, k)` counting `k`-dimensional subspaces of `𝔽_p^b`,
defined by the `q`-Pascal recurrence (`66X` Loop 2). -/
def qBinom (p : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | b + 1, k + 1 => qBinom p b (k + 1) + p ^ (b - k) * qBinom p b k

lemma qBinom_zero_right (p b : ℕ) : qBinom p b 0 = 1 := by
  cases b <;> rfl

lemma qBinom_eq_zero_of_gt (p : ℕ) : ∀ {b k : ℕ}, b < k → qBinom p b k = 0
  | 0, _ + 1, _ => rfl
  | b + 1, k + 1, h => by
    simp only [qBinom, qBinom_eq_zero_of_gt p (by omega : b < k + 1),
      qBinom_eq_zero_of_gt p (by omega : b < k), mul_zero, add_zero]

lemma qBinom_self (p : ℕ) : ∀ b : ℕ, qBinom p b b = 1
  | 0 => rfl
  | b + 1 => by
    simp only [qBinom, qBinom_eq_zero_of_gt p (Nat.lt_succ_self b), Nat.sub_self, pow_zero,
      one_mul, zero_add, qBinom_self p b]

/-- Real `q`-factorial `∏_{j=0}^{n-1} (p^{j+1} - 1)`. -/
def qFact (p n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, ((p : ℝ) ^ (j + 1) - 1)

lemma qFact_pos {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : 0 < qFact p n := by
  unfold qFact
  refine Finset.prod_pos fun j _ => ?_
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : (2 : ℝ) ≤ (p : ℝ) ^ (j + 1) := by
    calc (2 : ℝ) ≤ (p : ℝ) ^ 1 := by simpa using hpR
      _ ≤ (p : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ (Nat.zero_le j))
  linarith

/-- Exact `q`-factorial identity: `N_p(b, k) · [k]_p! · [b-k]_p! = [b]_p!` for `k ≤ b`. -/
theorem qBinom_qFact_eq (p : ℕ) : ∀ {b k : ℕ}, k ≤ b →
    (qBinom p b k : ℝ) * qFact p k * qFact p (b - k) = qFact p b
  | 0, 0, _ => by simp [qBinom, qFact]
  | b + 1, 0, _ => by simp [qBinom, qFact]
  | b + 1, k + 1, hkb => by
    by_cases hEq : k = b
    · subst hEq; simp [qBinom_self, qFact]
    · have hklt : k < b := by omega
      have hsub1 : b + 1 - (k + 1) = b - k := by omega
      have hsub2 : b - k = (b - (k + 1)) + 1 := by omega
      have ih1 := qBinom_qFact_eq p (b := b) (k := k + 1) (by omega)
      have ih2 := qBinom_qFact_eq p (b := b) (k := k) (by omega)
      have hqF_bk : qFact p (b - k) = qFact p (b - (k + 1)) * ((p : ℝ) ^ (b - k) - 1) := by
        conv_lhs => rw [hsub2]
        unfold qFact
        rw [Finset.prod_range_succ, ← hsub2]
      have hqF_k1 : qFact p (k + 1) = qFact p k * ((p : ℝ) ^ (k + 1) - 1) := by
        unfold qFact; rw [Finset.prod_range_succ]
      have hqF_b1 : qFact p (b + 1) = qFact p b * ((p : ℝ) ^ (b + 1) - 1) := by
        unfold qFact; rw [Finset.prod_range_succ]
      have hpow : (p : ℝ) ^ (b - k) * (p : ℝ) ^ (k + 1) = (p : ℝ) ^ (b + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hsub1, qBinom, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, add_mul, add_mul]
      calc (qBinom p b (k + 1) : ℝ) * qFact p (k + 1) * qFact p (b - k) +
              (p : ℝ) ^ (b - k) * (qBinom p b k : ℝ) * qFact p (k + 1) * qFact p (b - k)
          = ((qBinom p b (k + 1) : ℝ) * qFact p (k + 1) * qFact p (b - (k + 1))) *
                ((p : ℝ) ^ (b - k) - 1) +
              (p : ℝ) ^ (b - k) * ((qBinom p b k : ℝ) * qFact p k * qFact p (b - k)) *
                ((p : ℝ) ^ (k + 1) - 1) := by
            conv_lhs => arg 1; rw [hqF_bk]
            conv_lhs => arg 2; rw [hqF_k1]
            ring
        _ = qFact p b * ((p : ℝ) ^ (b - k) - 1) +
              (p : ℝ) ^ (b - k) * qFact p b * ((p : ℝ) ^ (k + 1) - 1) := by rw [ih1, ih2]
        _ = qFact p b * ((p : ℝ) ^ (b - k) * (p : ℝ) ^ (k + 1) - 1) := by ring
        _ = qFact p (b + 1) := by rw [hpow, hqF_b1]

/-- Symmetry of Gaussian binomials: `N_p(b, b - k) = N_p(b, k)` for `2 ≤ p` and `k ≤ b`. -/
theorem qBinom_symm {p : ℕ} (hp : 2 ≤ p) {b k : ℕ} (hkb : k ≤ b) :
    qBinom p b (b - k) = qBinom p b k := by
  have h1 := qBinom_qFact_eq p (b := b) (k := b - k) (Nat.sub_le b k)
  have h2 := qBinom_qFact_eq p hkb
  rw [Nat.sub_sub_self hkb] at h1
  have hne : qFact p k * qFact p (b - k) ≠ 0 :=
    mul_ne_zero (qFact_pos hp k).ne' (qFact_pos hp (b - k)).ne'
  have hR : (qBinom p b (b - k) : ℝ) = (qBinom p b k : ℝ) := by
    apply mul_right_cancel₀ hne
    calc (qBinom p b (b - k) : ℝ) * (qFact p k * qFact p (b - k))
        = (qBinom p b (b - k) : ℝ) * qFact p (b - k) * qFact p k := by ring
      _ = qFact p b := h1
      _ = (qBinom p b k : ℝ) * qFact p k * qFact p (b - k) := h2.symm
      _ = (qBinom p b k : ℝ) * (qFact p k * qFact p (b - k)) := by ring
  exact_mod_cast hR

/-- Ordered-basis product formula (`66X` Loop 2):
`N_p(b, k) · ∏_{j < k} (p^k - p^j) = ∏_{j < k} (p^b - p^j)` for `k ≤ b`. -/
theorem qBinom_prod_eq (p : ℕ) : ∀ {b k : ℕ}, k ≤ b →
    (qBinom p b k : ℝ) * (∏ j ∈ Finset.range k, ((p : ℝ) ^ k - (p : ℝ) ^ j)) =
      ∏ j ∈ Finset.range k, ((p : ℝ) ^ b - (p : ℝ) ^ j)
  | 0, 0, _ => by simp [qBinom]
  | b + 1, 0, _ => by simp [qBinom]
  | b + 1, k + 1, hkb => by
    have hshift : ∀ m n : ℕ,
        ∏ j ∈ Finset.range (n + 1), ((p : ℝ) ^ (m + 1) - (p : ℝ) ^ j) =
          ((p : ℝ) ^ (m + 1) - 1) * (p : ℝ) ^ n *
            ∏ j ∈ Finset.range n, ((p : ℝ) ^ m - (p : ℝ) ^ j) := by
      intro m n
      rw [Finset.prod_range_succ']
      simp only [pow_zero]
      have hfac : ∏ j ∈ Finset.range n, ((p : ℝ) ^ (m + 1) - (p : ℝ) ^ (j + 1)) =
          (p : ℝ) ^ n * ∏ j ∈ Finset.range n, ((p : ℝ) ^ m - (p : ℝ) ^ j) := by
        have hpt : ∀ j : ℕ, (p : ℝ) ^ (m + 1) - (p : ℝ) ^ (j + 1) =
            (p : ℝ) * ((p : ℝ) ^ m - (p : ℝ) ^ j) := fun j => by rw [pow_succ, pow_succ]; ring
        simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [hfac]; ring
    by_cases hEq : k = b
    · subst hEq; simp [qBinom_self]
    · have ih1 := qBinom_prod_eq p (b := b) (k := k + 1) (by omega)
      have ih2 := qBinom_prod_eq p (b := b) (k := k) (by omega)
      have hPk1 := hshift k k
      have hPb1 := hshift b k
      have hPbk1 : ∏ j ∈ Finset.range (k + 1), ((p : ℝ) ^ b - (p : ℝ) ^ j) =
          (∏ j ∈ Finset.range k, ((p : ℝ) ^ b - (p : ℝ) ^ j)) * ((p : ℝ) ^ b - (p : ℝ) ^ k) :=
        Finset.prod_range_succ _ k
      have hpow : (p : ℝ) ^ (b - k) * (p : ℝ) ^ k = (p : ℝ) ^ b := by
        rw [← pow_add]; congr 1; omega
      rw [qBinom, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, add_mul, ih1, hPbk1, hPb1]
      calc (∏ j ∈ Finset.range k, ((p : ℝ) ^ b - (p : ℝ) ^ j)) * ((p : ℝ) ^ b - (p : ℝ) ^ k) +
              (p : ℝ) ^ (b - k) * (qBinom p b k : ℝ) *
                ∏ j ∈ Finset.range (k + 1), ((p : ℝ) ^ (k + 1) - (p : ℝ) ^ j)
          = (∏ j ∈ Finset.range k, ((p : ℝ) ^ b - (p : ℝ) ^ j)) * ((p : ℝ) ^ b - (p : ℝ) ^ k) +
              (p : ℝ) ^ (b - k) * ((p : ℝ) ^ (k + 1) - 1) * (p : ℝ) ^ k *
                ((qBinom p b k : ℝ) * ∏ j ∈ Finset.range k, ((p : ℝ) ^ k - (p : ℝ) ^ j)) := by
            rw [hPk1]; ring
        _ = (∏ j ∈ Finset.range k, ((p : ℝ) ^ b - (p : ℝ) ^ j)) * ((p : ℝ) ^ b - (p : ℝ) ^ k) +
              (p : ℝ) ^ (b - k) * (p : ℝ) ^ k * ((p : ℝ) ^ (k + 1) - 1) *
                (∏ j ∈ Finset.range k, ((p : ℝ) ^ b - (p : ℝ) ^ j)) := by rw [ih2]; ring
        _ = (∏ j ∈ Finset.range k, ((p : ℝ) ^ b - (p : ℝ) ^ j)) *
              (((p : ℝ) ^ b - (p : ℝ) ^ k) + (p : ℝ) ^ b * ((p : ℝ) ^ (k + 1) - 1)) := by
            rw [hpow]; ring
        _ = ((p : ℝ) ^ (b + 1) - 1) * (p : ℝ) ^ k *
              ∏ j ∈ Finset.range k, ((p : ℝ) ^ b - (p : ℝ) ^ j) := by
            rw [pow_succ (p : ℝ) b, pow_succ (p : ℝ) k]; ring

/-- Weierstrass product lower bound `∏_{j < n} (1 - a_j) ≥ 1 - ∑_{j < n} a_j` for `a_j ∈ [0, 1]`. -/
lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := h1 x (Finset.mem_insert_self x s)
    have hs := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hsum0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    nlinarith [mul_nonneg hx0 hsum0]

/-- Normalized denominator product lower bound (`66X` Loop 2):
for `2 ≤ p`, `∏_{r=1}^k (1 - p^{-r}) ≥ 1 / 4`. -/
lemma prod_one_sub_inv_pow_ge_quarter {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (1 / 4 : ℝ) ≤ ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (j + 1))⁻¹) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hppos : (0 : ℝ) < (p : ℝ) := by linarith
  cases k with
  | zero => norm_num
  | succ m =>
    rw [Finset.prod_range_succ']
    simp only [zero_add, pow_one]
    have hfirst : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
      have hinv : (p : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [inv_le_comm₀ hppos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      linarith
    have htail : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range m, (1 - ((p : ℝ) ^ (j + 2))⁻¹) := by
      have hweier := prod_one_sub_ge_one_sub_sum (Finset.range m)
        (fun j => ((p : ℝ) ^ (j + 2))⁻¹)
        (fun j _ => by positivity)
        (fun j _ => by
          have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ (j + 2) := one_le_pow₀ (by linarith)
          exact inv_le_one_of_one_le₀ hge1)
      have hsum_le : ∑ j ∈ Finset.range m, ((p : ℝ) ^ (j + 2))⁻¹ ≤ 1 / 2 := by
        have hgeom : ∀ n : ℕ,
            ∑ j ∈ Finset.range n, ((2 : ℝ) ^ (j + 2))⁻¹ + ((2 : ℝ) ^ (n + 1))⁻¹ = 1 / 2 := by
          intro n
          induction n with
          | zero => norm_num
          | succ n ih =>
            rw [Finset.sum_range_succ]
            have hstep : ((2 : ℝ) ^ (n + 2))⁻¹ + ((2 : ℝ) ^ (n + 2))⁻¹ = ((2 : ℝ) ^ (n + 1))⁻¹ := by
              rw [pow_succ, mul_inv]; ring
            linarith
        calc ∑ j ∈ Finset.range m, ((p : ℝ) ^ (j + 2))⁻¹
            ≤ ∑ j ∈ Finset.range m, ((2 : ℝ) ^ (j + 2))⁻¹ := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hpR (j + 2))
          _ ≤ 1 / 2 := by linarith [hgeom m, (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (m + 1))⁻¹)]
      linarith
    have htail_eq : ∏ j ∈ Finset.range m, (1 - ((p : ℝ) ^ (j + 1 + 1))⁻¹) =
        ∏ j ∈ Finset.range m, (1 - ((p : ℝ) ^ (j + 2))⁻¹) := rfl
    rw [htail_eq]
    nlinarith

/-- **Two-sided Gaussian binomial bounds (`66X` Loop 2):**
for `2 ≤ p` and `k ≤ b`, `p^{k(b-k)} ≤ N_p(b, k) ≤ 4 · p^{k(b-k)}`. -/
theorem qBinom_bounds {p : ℕ} (hp : 2 ≤ p) {b k : ℕ} (hkb : k ≤ b) :
    (p : ℝ) ^ (k * (b - k)) ≤ (qBinom p b k : ℝ) ∧
    (qBinom p b k : ℝ) ≤ 4 * (p : ℝ) ^ (k * (b - k)) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hppos : (0 : ℝ) < (p : ℝ) := by linarith
  have hprod := qBinom_prod_eq p hkb
  have hfactor : ∀ n : ℕ, k ≤ n →
      ∏ j ∈ Finset.range k, ((p : ℝ) ^ n - (p : ℝ) ^ j) =
        (p : ℝ) ^ (k * n) * ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (n - j))⁻¹) := by
    intro n hkn
    have hpt : ∀ j ∈ Finset.range k, (p : ℝ) ^ n - (p : ℝ) ^ j =
        (p : ℝ) ^ n * (1 - ((p : ℝ) ^ (n - j))⁻¹) := by
      intro j hj
      have hjlt : j < k := Finset.mem_range.1 hj
      have hpow : (p : ℝ) ^ n * ((p : ℝ) ^ (n - j))⁻¹ = (p : ℝ) ^ j := by
        have hadd : (p : ℝ) ^ n = (p : ℝ) ^ j * (p : ℝ) ^ (n - j) := by
          rw [← pow_add]; congr 1; omega
        rw [hadd, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hppos.ne'), mul_one]
      rw [mul_sub, mul_one, hpow]
    rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← pow_mul, mul_comm n k]
  rw [hfactor k le_rfl, hfactor b hkb] at hprod
  have hden_eq : ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (k - j))⁻¹) =
      ∏ r ∈ Finset.range k, (1 - ((p : ℝ) ^ (r + 1))⁻¹) := by
    refine Finset.prod_bij (fun j _ => k - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ hEq; rw [Finset.mem_range] at hj₁ hj₂; omega
    · intro r hr; rw [Finset.mem_range] at hr
      refine ⟨k - 1 - r, Finset.mem_range.2 (by omega), by omega⟩
    · intro j hj; rw [Finset.mem_range] at hj; congr 3; omega
  have hden_ge : (1 / 4 : ℝ) ≤ ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (k - j))⁻¹) := by
    rw [hden_eq]; exact prod_one_sub_inv_pow_ge_quarter hp k
  have hden_pos : 0 < ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (k - j))⁻¹) := by linarith
  have hpow_split : (p : ℝ) ^ (k * b) = (p : ℝ) ^ (k * (b - k)) * (p : ℝ) ^ (k * k) := by
    rw [← pow_add]; congr 1; rw [← mul_add, Nat.sub_add_cancel hkb]
  have hcancel : (qBinom p b k : ℝ) * ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (k - j))⁻¹) =
      (p : ℝ) ^ (k * (b - k)) * ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (b - j))⁻¹) := by
    apply mul_right_cancel₀ (pow_ne_zero (k * k) hppos.ne')
    calc (qBinom p b k : ℝ) * (∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (k - j))⁻¹)) * (p : ℝ) ^ (k * k)
        = (qBinom p b k : ℝ) * ((p : ℝ) ^ (k * k) * ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (k - j))⁻¹)) := by ring
      _ = (p : ℝ) ^ (k * b) * ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (b - j))⁻¹) := hprod
      _ = (p : ℝ) ^ (k * (b - k)) * (∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (b - j))⁻¹)) * (p : ℝ) ^ (k * k) := by
          rw [hpow_split]; ring
  have hprod_le : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
      (∀ i ∈ s, 0 ≤ f i ∧ f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro s f g hfg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      have hxs := hfg x (Finset.mem_insert_self x s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => (hfg i (Finset.mem_insert_of_mem hi)).1
      exact mul_le_mul hxs.2 (ih fun i hi => hfg i (Finset.mem_insert_of_mem hi))
        hs0 (le_trans hxs.1 hxs.2)
  have hnum_ge : ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (k - j))⁻¹) ≤
      ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (b - j))⁻¹) := by
    refine hprod_le (Finset.range k) _ _ (fun j hj => ?_)
    have hjlt : j < k := Finset.mem_range.1 hj
    have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ (k - j) := one_le_pow₀ (by linarith)
    have hle : (p : ℝ) ^ (k - j) ≤ (p : ℝ) ^ (b - j) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hinv := inv_anti₀ (pow_pos hppos (k - j)) hle
    exact ⟨by linarith [inv_le_one_of_one_le₀ hge1], by linarith⟩
  have hnum_le : ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (b - j))⁻¹) ≤ 1 := by
    calc ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (b - j))⁻¹)
        ≤ ∏ _j ∈ Finset.range k, (1 : ℝ) := by
          refine hprod_le (Finset.range k) _ _ (fun j _ => ?_)
          have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ (b - j) := one_le_pow₀ (by linarith)
          have hinv0 : (0 : ℝ) ≤ ((p : ℝ) ^ (b - j))⁻¹ := by positivity
          exact ⟨by linarith [inv_le_one_of_one_le₀ hge1], by linarith⟩
      _ = 1 := by simp
  constructor
  · have h1 : (p : ℝ) ^ (k * (b - k)) * ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (k - j))⁻¹) ≤
        (qBinom p b k : ℝ) * ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (k - j))⁻¹) := by
      rw [hcancel]; exact mul_le_mul_of_nonneg_left hnum_ge (by positivity)
    exact le_of_mul_le_mul_right h1 hden_pos
  · have h2 : (qBinom p b k : ℝ) * (1 / 4 : ℝ) ≤ (p : ℝ) ^ (k * (b - k)) := by
      calc (qBinom p b k : ℝ) * (1 / 4 : ℝ)
          ≤ (qBinom p b k : ℝ) * ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (k - j))⁻¹) :=
            mul_le_mul_of_nonneg_left hden_ge (Nat.cast_nonneg _)
        _ = (p : ℝ) ^ (k * (b - k)) * ∏ j ∈ Finset.range k, (1 - ((p : ℝ) ^ (b - j))⁻¹) := hcancel
        _ ≤ (p : ℝ) ^ (k * (b - k)) * 1 := mul_le_mul_of_nonneg_left hnum_le (by positivity)
        _ = (p : ℝ) ^ (k * (b - k)) := mul_one _
    linarith

/-- Subspace-lattice Möbius coefficient `μ_j = (-1)^j p^{C(j, 2)}` (`66X` Loop 2). -/
def mobiusCoeff (p j : ℕ) : ℤ :=
  (-1 : ℤ) ^ j * (p : ℤ) ^ (j.choose 2)

lemma abs_mobiusCoeff (p j : ℕ) :
    |(mobiusCoeff p j : ℝ)| = (p : ℝ) ^ (j.choose 2) := by
  unfold mobiusCoeff
  push_cast
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]

/-- **Cauchy `q`-binomial polynomial identity (`66X` Loop 2):**
`∏_{i=0}^{b-1} (1 - p^i X) = ∑_{j=0}^b N_p(b, j) μ_j X^j` over `ℤ[X]`. -/
theorem cauchy_qBinom_identity (p : ℕ) : ∀ b : ℕ,
    ∏ i ∈ Finset.range b, (1 - Polynomial.C ((p : ℤ) ^ i) * Polynomial.X) =
      ∑ j ∈ Finset.range (b + 1),
        Polynomial.C ((qBinom p b j : ℤ) * mobiusCoeff p j) * Polynomial.X ^ j
  | 0 => by simp [qBinom, mobiusCoeff]
  | b + 1 => by
    rw [Finset.prod_range_succ, cauchy_qBinom_identity p b]
    rw [mul_sub, mul_one]
    have hmulX :
        (∑ j ∈ Finset.range (b + 1),
            Polynomial.C ((qBinom p b j : ℤ) * mobiusCoeff p j) * Polynomial.X ^ j) *
          (Polynomial.C ((p : ℤ) ^ b) * Polynomial.X) =
        ∑ j ∈ Finset.range (b + 1),
          Polynomial.C ((p : ℤ) ^ b * (qBinom p b j : ℤ) * mobiusCoeff p j) *
            Polynomial.X ^ (j + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, pow_succ]; ring
    rw [hmulX]
    -- Compare coefficient-by-coefficient via `Polynomial.ext`!
    ext n
    have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℤ),
        (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := fun s f =>
      map_sum (Polynomial.lcoeff ℤ n) f s
    rw [Polynomial.coeff_sub, hcoeff_sum, hcoeff_sum, hcoeff_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    have hsum_single : ∀ (m : ℕ) (f : ℕ → ℤ) (k : ℕ),
        ∑ j ∈ Finset.range m, (if k = j then f j else 0) = if k < m then f k else 0 := by
      intro m f k
      by_cases hk : k < m
      · rw [ite_eq_left hk, Finset.sum_eq_single k]
        · simp
        · intro j _ hj; rw [ite_eq_right (Ne.symm hj)]
        · intro hmem; exact absurd (Finset.mem_range.2 hk) hmem
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : k ≠ j := fun h => hk (h ▸ Finset.mem_range.1 hj)
        rw [ite_eq_right hne]
    have hsum_shift : ∀ (m : ℕ) (f : ℕ → ℤ) (k : ℕ),
        ∑ j ∈ Finset.range m, (if k = j + 1 then f j else 0) =
          if 1 ≤ k ∧ k - 1 < m then f (k - 1) else 0 := by
      intro m f k
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_right_cancel_iff, Nat.succ_le_succ_iff, Nat.zero_le, true_and,
          Nat.add_sub_cancel]
        exact hsum_single m f k'
    rw [hsum_single, hsum_shift, hsum_single]
    cases n with
    | zero =>
      simp [qBinom, mobiusCoeff]
    | succ k =>
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, true_and, Nat.add_sub_cancel]
      by_cases hkb : k + 1 < b + 2
      · have hkb' : k < b + 1 := by omega
        rw [ite_eq_left hkb, ite_eq_left hkb']
        by_cases hEq : k = b
        · subst hEq
          have hnot : ¬ (k + 1 < k + 1) := Nat.lt_irrefl _
          rw [ite_eq_right hnot, zero_sub, qBinom_self, qBinom_self]
          have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
          simp only [mobiusCoeff, Nat.cast_one, one_mul, mul_one, hchoose, pow_add, pow_succ]
          ring
        · have hklt : k + 1 < b + 1 := by omega
          rw [ite_eq_left hklt, qBinom, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
          have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
          have hpow : (p : ℤ) ^ b * (p : ℤ) ^ (k.choose 2) =
              (p : ℤ) ^ (b - k) * (p : ℤ) ^ ((k + 1).choose 2) := by
            rw [← pow_add, ← pow_add]; congr 1; rw [hchoose]; omega
          simp only [mobiusCoeff]
          calc (qBinom p b (k + 1) : ℤ) * ((-1) ^ (k + 1) * (p : ℤ) ^ ((k + 1).choose 2)) -
                  (p : ℤ) ^ b * (qBinom p b k : ℤ) * ((-1) ^ k * (p : ℤ) ^ (k.choose 2))
              = (qBinom p b (k + 1) : ℤ) * ((-1) ^ (k + 1) * (p : ℤ) ^ ((k + 1).choose 2)) +
                  (qBinom p b k : ℤ) * (-1) ^ (k + 1) * ((p : ℤ) ^ b * (p : ℤ) ^ (k.choose 2)) := by
                rw [pow_succ (-1 : ℤ) k]; ring
            _ = ((qBinom p b (k + 1) : ℤ) + (p : ℤ) ^ (b - k) * (qBinom p b k : ℤ)) *
                  ((-1) ^ (k + 1) * (p : ℤ) ^ ((k + 1).choose 2)) := by
                rw [hpow]; ring
      · have hnot1 : ¬ (k + 1 < b + 1) := by omega
        have hnot2 : ¬ (k < b + 1) := by omega
        rw [ite_eq_right hkb, ite_eq_right hnot1, ite_eq_right hnot2, sub_zero]

/-- **Subspace-lattice Möbius inversion (`66X` Loop 2):**
`∑_{j=0}^b N_p(b, j) μ_j = [b = 0]`. -/
theorem subspace_mobius_inversion (p b : ℕ) :
    ∑ j ∈ Finset.range (b + 1), (qBinom p b j : ℤ) * mobiusCoeff p j = if b = 0 then 1 else 0 := by
  have heval := congrArg (Polynomial.evalRingHom (1 : ℤ)) (cauchy_qBinom_identity p b)
  simp only [map_prod, map_sum, map_sub, map_one, map_mul, map_pow, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X, mul_one, one_pow] at heval
  rw [← heval]
  cases b with
  | zero => simp
  | succ b' =>
    have h0 : 0 ∈ Finset.range (b' + 1) := Finset.mem_range.2 (Nat.succ_pos b')
    have hprod0 : ∏ i ∈ Finset.range (b' + 1), (1 - (p : ℤ) ^ i) = 0 :=
      Finset.prod_eq_zero h0 (by simp)
    simpa using hprod0

/-- All subspaces of a finite `F`-vector space `V` as a `Finset` (avoiding `Fintype` diamonds). -/
noncomputable def allSubspaces (F V : Type*) [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] : Finset (Submodule F V) :=
  (Set.toFinite (Set.univ : Set (Submodule F V))).toFinset

lemma mem_allSubspaces {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] (W : Submodule F V) :
    W ∈ allSubspaces F V := by
  simp [allSubspaces]

/-- Exact count of linearly independent `k`-tuples in a finite `F`-vector space `V`. -/
lemma card_linearIndependent_tuples {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] :
    ∀ (k : ℕ), k ≤ Module.finrank F V →
      ((Finset.univ : Finset (Fin k → V)).filter
        (fun v => @Decidable.decide (LinearIndependent F v) (Classical.propDecidable _))).card =
        ∏ j ∈ Finset.range k, (Fintype.card F ^ Module.finrank F V - Fintype.card F ^ j) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    have hEq : (Finset.univ : Finset (Fin 0 → V)).filter
        (fun v => @Decidable.decide (LinearIndependent F v) (Classical.propDecidable _)) =
        Finset.univ := by
      ext v; simp
    rw [hEq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, Finset.prod_range_zero]
  | succ k ih =>
    intro hk
    set p := Fintype.card F
    set b := Module.finrank F V
    have hVcard : Fintype.card V = p ^ b := Module.card_eq_pow_finrank (K := F) (V := V)
    let hsplit : (Fin (k + 1) → V) ≃ (Fin k → V) × V :=
      { toFun := fun v => (fun i => v i.castSucc, v (Fin.last k))
        invFun := fun q => Fin.snoc q.1 q.2
        left_inv := fun v => by
          funext i; refine Fin.lastCases (by simp [Fin.snoc]) (fun j => by simp [Fin.snoc]) i
        right_inv := fun ⟨v, w⟩ => by ext i <;> simp [Fin.snoc] }
    have hmem_span_fin : ∀ (v : Fin k → V) (w : V),
        w ∈ Submodule.span F (Set.range v) ↔ ∃ c : Fin k → F, ∑ i : Fin k, c i • v i = w := by
      intro v w
      rw [Finsupp.mem_span_range_iff_exists_finsupp]
      constructor
      · rintro ⟨f, hf⟩
        exact ⟨f, by simpa [Finsupp.sum_fintype] using hf⟩
      · rintro ⟨c, hc⟩
        exact ⟨Finsupp.equivFunOnFinite.symm c, by simpa [Finsupp.sum_fintype] using hc⟩
    have hiff : ∀ (v : Fin k → V) (w : V),
        LinearIndependent F (Fin.snoc v w) ↔
          LinearIndependent F v ∧ w ∉ Submodule.span F (Set.range v) := by
      intro v w
      constructor
      · intro hli
        have hv : LinearIndependent F v := by
          have hcomp : v = Fin.snoc v w ∘ Fin.castSucc := by funext i; simp [Fin.snoc]
          rw [hcomp]; exact hli.comp Fin.castSucc (Fin.castSucc_injective k)
        refine ⟨hv, fun hw => ?_⟩
        rw [hmem_span_fin] at hw
        obtain ⟨c, hc⟩ := hw
        let g : Fin (k + 1) → F := Fin.snoc c (-1)
        have hsum0 : ∑ i : Fin (k + 1), g i • (Fin.snoc (α := fun _ => V) v w) i = 0 := by
          rw [Fin.sum_univ_castSucc]
          simp only [g, Fin.snoc_castSucc, Fin.snoc_last, neg_smul, one_smul, hc, add_neg_cancel]
        have hg0 := Fintype.linearIndependent_iff.1 hli g hsum0 (Fin.last k)
        simp only [g, Fin.snoc_last] at hg0
        exact neg_ne_zero.2 one_ne_zero hg0
      · rintro ⟨hv, hw⟩
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_castSucc] at hg
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
        have hlast : g (Fin.last k) = 0 := by
          by_contra hne
          have hmem : w ∈ Submodule.span F (Set.range v) := by
            rw [hmem_span_fin]
            refine ⟨fun i => -(g (Fin.last k))⁻¹ * g i.castSucc, ?_⟩
            have h1 : g (Fin.last k) • w = -∑ i : Fin k, g i.castSucc • v i :=
              eq_neg_of_add_eq_zero_right hg
            calc ∑ i : Fin k, (-(g (Fin.last k))⁻¹ * g i.castSucc) • v i
                = -(g (Fin.last k))⁻¹ • ∑ i : Fin k, g i.castSucc • v i := by
                  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [mul_smul]
              _ = (g (Fin.last k))⁻¹ • (g (Fin.last k) • w) := by rw [h1, smul_neg, neg_smul]
              _ = w := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          exact hw hmem
        rw [hlast, zero_smul, add_zero] at hg
        have hprev := Fintype.linearIndependent_iff.1 hv (fun i => g i.castSucc) hg
        intro i
        refine Fin.lastCases hlast (fun j => hprev j) i
    have hcard_eq :
        ((Finset.univ : Finset (Fin (k + 1) → V)).filter
          (fun v => @Decidable.decide (LinearIndependent F v) (Classical.propDecidable _))).card =
        ∑ v ∈ (Finset.univ : Finset (Fin k → V)).filter
          (fun v => @Decidable.decide (LinearIndependent F v) (Classical.propDecidable _)),
          ((Finset.univ : Finset V).filter
            (fun w => @Decidable.decide (w ∉ Submodule.span F (Set.range v))
              (Classical.propDecidable _))).card := by
      have h1 : ((Finset.univ : Finset (Fin (k + 1) → V)).filter
          (fun v => @Decidable.decide (LinearIndependent F v) (Classical.propDecidable _))).card =
          ∑ v : Fin (k + 1) → V, if LinearIndependent F v then 1 else 0 := by
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun v _ => by simp
      rw [h1, Fintype.sum_equiv hsplit _
        (fun q => if LinearIndependent F (Fin.snoc q.1 q.2) then 1 else 0)
        (fun v => by
          have : hsplit.symm (hsplit v) = v := hsplit.symm_apply_apply v
          dsimp [hsplit] at this ⊢; simp [this])]
      rw [Fintype.sum_prod_type]
      simp_rw [hiff]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : LinearIndependent F v
      · simp only [hv, decide_true, ↓reduceIte, true_and]
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun w _ => by simp
      · simp [hv]
    rw [hcard_eq]
    have hfiber : ∀ v ∈ (Finset.univ : Finset (Fin k → V)).filter
        (fun v => @Decidable.decide (LinearIndependent F v) (Classical.propDecidable _)),
        ((Finset.univ : Finset V).filter
          (fun w => @Decidable.decide (w ∉ Submodule.span F (Set.range v))
            (Classical.propDecidable _))).card = p ^ b - p ^ k := by
      intro v hv
      have hli : LinearIndependent F v := by
        simpa [Finset.mem_filter] using hv
      let W : Submodule F V := Submodule.span F (Set.range v)
      have hfinW : Module.finrank F W = k := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hcardW : Fintype.card W = p ^ k := by
        rw [Module.card_eq_pow_finrank (K := F) (V := W), hfinW]
      have hcomp : ((Finset.univ : Finset V).filter (fun w => w ∉ W)).card +
          ((Finset.univ : Finset V).filter (fun w => w ∈ W)).card = Fintype.card V := by
        rw [← Finset.card_union_of_disjoint]
        · convert Finset.card_univ
          ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Classical.em (w ∈ W) |>.symm
        · rw [Finset.disjoint_filter]; intro w _ h1 h2; exact h1 h2
      have hmemW : ((Finset.univ : Finset V).filter (fun w => w ∈ W)).card = Fintype.card W := by
        rw [← Fintype.card_subtype]
      have hsub : ((Finset.univ : Finset V).filter (fun w => w ∉ W)).card = p ^ b - p ^ k := by
        omega
      simpa [W] using hsub
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, ih (by omega),
      Finset.prod_range_succ, mul_comm]

/-- **Exact Grassmannian subspace count (`66X` Loop 2):**
the number of `k`-dimensional subspaces of a finite `F`-vector space `V` is `N_p(dim V, k)`. -/
theorem card_subspaces_eq_qBinom {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V] (k : ℕ) :
    ((allSubspaces F V).filter (fun W : Submodule F V => Module.finrank F W = k)).card =
      qBinom (Fintype.card F) (Module.finrank F V) k := by
  classical
  set p := Fintype.card F
  set b := Module.finrank F V
  by_cases hkb : k ≤ b
  · let linTuples : Finset (Fin k → V) :=
      Finset.univ.filter (fun v => @Decidable.decide (LinearIndependent F v) (Classical.propDecidable _))
    let S_k : Finset (Submodule F V) :=
      (allSubspaces F V).filter (fun W : Submodule F V => Module.finrank F W = k)
    have hmaps : ∀ v ∈ linTuples, Submodule.span F (Set.range v) ∈ S_k := by
      intro v hv
      have hli : LinearIndependent F v := by simpa [linTuples] using hv
      rw [Finset.mem_filter]
      exact ⟨mem_allSubspaces _, by rw [finrank_span_eq_card hli, Fintype.card_fin]⟩
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun v : Fin k → V => Submodule.span F (Set.range v))
      (s := linTuples) (t := S_k) hmaps
    have hfiber : ∀ W ∈ S_k,
        (linTuples.filter (fun v => Submodule.span F (Set.range v) = W)).card =
          ∏ j ∈ Finset.range k, (p ^ k - p ^ j) := by
      intro W hW
      have hdimW : Module.finrank F W = k := (Finset.mem_filter.1 hW).2
      let linW : Finset (Fin k → W) :=
        Finset.univ.filter (fun v => @Decidable.decide (LinearIndependent F v) (Classical.propDecidable _))
      have hbij : (linTuples.filter (fun v => Submodule.span F (Set.range v) = W)).card = linW.card := by
        refine Finset.card_bij (fun v hv => fun i => ⟨v i, by
            have hEq := (Finset.mem_filter.1 hv).2
            rw [← hEq]; exact Submodule.subset_span ⟨i, rfl⟩⟩) ?_ ?_ ?_
        · intro v hv
          have hli : LinearIndependent F v := by
            have := (Finset.mem_filter.1 hv).1; simpa [linTuples] using this
          have hliW : LinearIndependent F (fun i : Fin k => (⟨v i, by
              have hEq := (Finset.mem_filter.1 hv).2
              rw [← hEq]; exact Submodule.subset_span ⟨i, rfl⟩⟩ : W)) := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            apply Fintype.linearIndependent_iff.1 hli g
            have hval := congrArg Subtype.val hg
            simpa using hval
          simpa [linW] using hliW
        · intro v₁ _ v₂ _ hEq
          funext i; exact congrArg Subtype.val (congrFun hEq i)
        · intro u hu
          have hliW : LinearIndependent F u := by simpa [linW] using hu
          let v : Fin k → V := fun i => (u i).1
          have hliV : LinearIndependent F v := hliW.map' W.subtype (Submodule.ker_subtype W)
          have hle : Submodule.span F (Set.range v) ≤ W :=
            Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (u i).2)
          have hspanEq : Submodule.span F (Set.range v) = W :=
            Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hliV, Fintype.card_fin, hdimW])
          refine ⟨v, ?_, by funext i; exact Subtype.ext rfl⟩
          rw [Finset.mem_filter]
          exact ⟨by simpa [linTuples] using hliV, hspanEq⟩
      rw [hbij]
      simpa [linW, hdimW, p] using card_linearIndependent_tuples (F := F) (V := W) k (by omega)
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hpart
    have hlin := card_linearIndependent_tuples (F := F) (V := V) k hkb
    have hnat : S_k.card * ∏ j ∈ Finset.range k, (p ^ k - p ^ j) =
        ∏ j ∈ Finset.range k, (p ^ b - p ^ j) := by
      rw [← hpart]; simpa [linTuples, p, b] using hlin
    have hreal : (S_k.card : ℝ) * ∏ j ∈ Finset.range k, ((p : ℝ) ^ k - (p : ℝ) ^ j) =
        ∏ j ∈ Finset.range k, ((p : ℝ) ^ b - (p : ℝ) ^ j) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hcast
      have hsub_cast : ∀ m : ℕ, k ≤ m →
          ∏ j ∈ Finset.range k, ((p ^ m - p ^ j : ℕ) : ℝ) =
            ∏ j ∈ Finset.range k, ((p : ℝ) ^ m - (p : ℝ) ^ j) := by
        intro m hkm
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjlt : j < k := Finset.mem_range.1 hj
        have hle : p ^ j ≤ p ^ m := Nat.pow_le_pow_right Fintype.card_pos (by omega)
        rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
      rw [hsub_cast k le_rfl, hsub_cast b hkb] at hcast
      exact hcast
    have hp2 : 2 ≤ p := Fintype.one_lt_card
    have hden_pos : (0 : ℝ) < ∏ j ∈ Finset.range k, ((p : ℝ) ^ k - (p : ℝ) ^ j) := by
      refine Finset.prod_pos fun j hj => ?_
      have hjlt : j < k := Finset.mem_range.1 hj
      have hlt : (p : ℝ) ^ j < (p : ℝ) ^ k := pow_lt_pow_right₀ (by exact_mod_cast hp2) hjlt
      linarith
    have hEqR : (S_k.card : ℝ) = (qBinom p b k : ℝ) := by
      apply mul_right_cancel₀ hden_pos.ne'
      rw [hreal, qBinom_prod_eq p hkb]
    exact_mod_cast hEqR
  · have hgt : b < k := by omega
    rw [qBinom_eq_zero_of_gt p hgt]
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun W _ hdim => ?_)
    have hle : Module.finrank F W ≤ b := Submodule.finrank_le W
    omega

/-- **Exact interval subspace count (`66X` Loop 2):**
for `U ≤ K` in a finite `F`-vector space `V` and `l ≥ dim U`, the number of `l`-dimensional
subspaces `W` with `U ≤ W ≤ K` equals `N_p(dim K - dim U, l - dim U)`. -/
theorem card_interval_subspaces_eq_qBinom {F V : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [Fintype V]
    (U K : Submodule F V) (hUK : U ≤ K) (l : ℕ) (hl : Module.finrank F U ≤ l) :
    ((allSubspaces F V).filter
      (fun W : Submodule F V => U ≤ W ∧ W ≤ K ∧ Module.finrank F W = l)).card =
      qBinom (Fintype.card F) (Module.finrank F K - Module.finrank F U)
        (l - Module.finrank F U) := by
  classical
  let U_in_K : Submodule F K := U.comap K.subtype
  let Q := K ⧸ U_in_K
  let _ : Fintype Q := Fintype.ofFinite Q
  have hfinU : Module.finrank F U_in_K = Module.finrank F U := by
    have e : U_in_K ≃ₗ[F] U :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨⟨x.1, hUK x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hfinQ : Module.finrank F Q = Module.finrank F K - Module.finrank F U := by
    have hadd : Module.finrank F Q + Module.finrank F U_in_K = Module.finrank F K :=
      Submodule.finrank_quotient_add_finrank U_in_K
    have hle := Submodule.finrank_mono hUK
    omega
  have hbij :
      ((allSubspaces F V).filter
        (fun W : Submodule F V => U ≤ W ∧ W ≤ K ∧ Module.finrank F W = l)).card =
      ((allSubspaces F Q).filter
        (fun W' : Submodule F Q => Module.finrank F W' = l - Module.finrank F U)).card := by
    refine Finset.card_bij
      (fun W _ => (W.comap K.subtype).map U_in_K.mkQ) ?_ ?_ ?_
    · intro W hW
      rcases (Finset.mem_filter.1 hW).2 with ⟨hUW, hWK, hdimW⟩
      rw [Finset.mem_filter]
      refine ⟨mem_allSubspaces _, ?_⟩
      let W_in_K : Submodule F K := W.comap K.subtype
      have hfinW : Module.finrank F W_in_K = l := by
        have e : W_in_K ≃ₗ[F] W :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun x => ⟨⟨x.1, hWK x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [e.finrank_eq, hdimW]
      have hUleW : U_in_K ≤ W_in_K := fun x hx => hUW hx
      let f : W_in_K →ₗ[F] Q := U_in_K.mkQ.comp W_in_K.subtype
      have hrange : LinearMap.range f = W_in_K.map U_in_K.mkQ := by
        ext q
        simp only [f, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
          Submodule.mem_map, Subtype.exists, exists_prop]
      have hker : Module.finrank F (LinearMap.ker f) = Module.finrank F U := by
        have e : LinearMap.ker f ≃ₗ[F] U :=
          { toFun := fun x => ⟨x.1.1.1, (Submodule.Quotient.mk_eq_zero U_in_K).1 x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun x => ⟨⟨⟨x.1, hUK x.2⟩, hUW x.2⟩, (Submodule.Quotient.mk_eq_zero U_in_K).2 x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact e.finrank_eq
      have hnull := LinearMap.finrank_range_add_finrank_ker f
      have hdim_eq : Module.finrank F (W_in_K.map U_in_K.mkQ) + Module.finrank F U = l := by
        rw [← hrange, ← hker, ← hfinW]; exact hnull
      change Module.finrank F (W_in_K.map U_in_K.mkQ) = l - Module.finrank F U
      omega
    · intro W₁ hW₁ W₂ hW₂ hEq
      rcases (Finset.mem_filter.1 hW₁).2 with ⟨hUW₁, hWK₁, _⟩
      rcases (Finset.mem_filter.1 hW₂).2 with ⟨hUW₂, hWK₂, _⟩
      ext x
      constructor
      · intro hx₁
        have hmem : U_in_K.mkQ ⟨x, hWK₁ hx₁⟩ ∈ (W₂.comap K.subtype).map U_in_K.mkQ := by
          rw [← hEq]; exact ⟨⟨x, hWK₁ hx₁⟩, hx₁, rfl⟩
        rcases hmem with ⟨⟨y, hyK⟩, hyW₂, hq⟩
        have hdiff : (⟨y, hyK⟩ : K) - ⟨x, hWK₁ hx₁⟩ ∈ U_in_K :=
          (Submodule.Quotient.eq U_in_K).1 hq
        have hxy : y - x ∈ U := hdiff
        have hxy2 : y - x ∈ W₂ := hUW₂ hxy
        have : x = y - (y - x) := by abel
        rw [this]; exact W₂.sub_mem hyW₂ hxy2
      · intro hx₂
        have hmem : U_in_K.mkQ ⟨x, hWK₂ hx₂⟩ ∈ (W₁.comap K.subtype).map U_in_K.mkQ := by
          rw [hEq]; exact ⟨⟨x, hWK₂ hx₂⟩, hx₂, rfl⟩
        rcases hmem with ⟨⟨y, hyK⟩, hyW₁, hq⟩
        have hdiff : (⟨y, hyK⟩ : K) - ⟨x, hWK₂ hx₂⟩ ∈ U_in_K :=
          (Submodule.Quotient.eq U_in_K).1 hq
        have hxy : y - x ∈ U := hdiff
        have hxy1 : y - x ∈ W₁ := hUW₁ hxy
        have : x = y - (y - x) := by abel
        rw [this]; exact W₁.sub_mem hyW₁ hxy1
    · intro W' hW'
      have hdimW' : Module.finrank F W' = l - Module.finrank F U := (Finset.mem_filter.1 hW').2
      let W_in_K : Submodule F K := W'.comap U_in_K.mkQ
      let W : Submodule F V := W_in_K.map K.subtype
      have hUW : U ≤ W := fun x hx =>
        ⟨⟨x, hUK hx⟩, by
          show U_in_K.mkQ ⟨x, hUK hx⟩ ∈ W'
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U_in_K).2 hx]
          exact W'.zero_mem, rfl⟩
      have hWK : W ≤ K := fun _ ⟨y, _, hy⟩ => hy ▸ y.2
      have hcomap : W.comap K.subtype = W_in_K := by
        ext ⟨x, hx⟩
        simp only [Submodule.mem_comap, Submodule.coe_subtype, W, Submodule.mem_map]
        constructor
        · rintro ⟨⟨y, hy⟩, hyW, hxy⟩; cases hxy; exact hyW
        · intro hxW; exact ⟨⟨x, hx⟩, hxW, rfl⟩
      have hmap : W_in_K.map U_in_K.mkQ = W' :=
        Submodule.map_comap_eq_self (by rw [Submodule.range_mkQ]; exact le_top)
      have hdimW : Module.finrank F W = l := by
        have eW : W_in_K ≃ₗ[F] W :=
          { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun x => ⟨⟨x.1, hWK x.2⟩, by
              rcases x.2 with ⟨y, hy, hyx⟩
              have hy_eq : y = ⟨x.1, hWK x.2⟩ := Subtype.ext hyx
              exact hy_eq ▸ hy⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let f : W_in_K →ₗ[F] Q := U_in_K.mkQ.comp W_in_K.subtype
        have hrange : LinearMap.range f = W' := by
          rw [← hmap]; ext q
          simp only [f, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
            Submodule.mem_map, Subtype.exists, exists_prop]
        have hker : Module.finrank F (LinearMap.ker f) = Module.finrank F U := by
          have eK : LinearMap.ker f ≃ₗ[F] U :=
            { toFun := fun x => ⟨x.1.1.1, (Submodule.Quotient.mk_eq_zero U_in_K).1 x.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              invFun := fun x => ⟨⟨⟨x.1, hUK x.2⟩, by
                show U_in_K.mkQ ⟨x.1, hUK x.2⟩ ∈ W'
                rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U_in_K).2 x.2]
                exact W'.zero_mem⟩,
                (Submodule.Quotient.mk_eq_zero U_in_K).2 x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact eK.finrank_eq
        have hnull := LinearMap.finrank_range_add_finrank_ker f
        rw [hrange, hker, hdimW'] at hnull
        rw [← eW.finrank_eq]; omega
      refine ⟨W, ?_, by rw [hcomap, hmap]⟩
      rw [Finset.mem_filter]
      exact ⟨mem_allSubspaces _, hUW, hWK, hdimW⟩
  rw [hbij, card_subspaces_eq_qBinom, hfinQ]

/-- **Truncated signed kernel answer vector `W_U(K)` (`66X (4)`):**
for `g ≤ dim U < g + h`, `W_U(K) = ∑_{U ≤ V ≤ K, dim V < g + h} μ_{dim V - dim U}`,
and `0` otherwise. -/
noncomputable def truncKernelWeight {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (g h : ℕ) (U K : Submodule F (Fin d → F)) : ℝ := by
  classical
  exact if g ≤ Module.finrank F U ∧ Module.finrank F U < g + h then
    ∑ V ∈ (allSubspaces F (Fin d → F)).filter
        (fun V => U ≤ V ∧ V ≤ K ∧ Module.finrank F V < g + h),
      (mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)
  else 0

/-- **Exactness of the truncated signed kernel below the cutoff (`66X (4)`):**
whenever `g ≤ dim K < g + h`, `W_U(K) = [U = K]` for every subspace `U`. -/
theorem truncated_kernel_exact_below_cut {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (g h : ℕ) (U K : Submodule F (Fin d → F))
    (hgK : g ≤ Module.finrank F K) (hKlt : Module.finrank F K < g + h) :
    truncKernelWeight g h U K = if U = K then 1 else 0 := by
  classical
  unfold truncKernelWeight
  by_cases hUK : U ≤ K
  · by_cases hgU : g ≤ Module.finrank F U
    · have hUlt : Module.finrank F U < g + h := lt_of_le_of_lt (Submodule.finrank_mono hUK) hKlt
      rw [ite_eq_left ⟨hgU, hUlt⟩]
      have hfilt : (allSubspaces F (Fin d → F)).filter
          (fun V => U ≤ V ∧ V ≤ K ∧ Module.finrank F V < g + h) =
          (allSubspaces F (Fin d → F)).filter (fun V => U ≤ V ∧ V ≤ K) := by
        ext V
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        constructor
        · rintro ⟨h2, _⟩; exact h2
        · intro h2; exact ⟨h2, lt_of_le_of_lt (Submodule.finrank_mono h2) hKlt⟩
      rw [hfilt]
      set b := Module.finrank F K - Module.finrank F U
      have hpart :
          ∑ V ∈ (allSubspaces F (Fin d → F)).filter (fun V => U ≤ V ∧ V ≤ K),
            (mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ) =
          ∑ j ∈ Finset.range (b + 1),
            (((allSubspaces F (Fin d → F)).filter
              (fun V => U ≤ V ∧ V ≤ K ∧ Module.finrank F V = Module.finrank F U + j)).card : ℝ) *
              (mobiusCoeff (Fintype.card F) j : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun V : Submodule F (Fin d → F) => Module.finrank F V - Module.finrank F U)
          (t := Finset.range (b + 1))
          (fun V hV => by
            rcases (Finset.mem_filter.1 hV).2 with ⟨_, hVK⟩
            rw [Finset.mem_range]
            have hle : Module.finrank F V ≤ Module.finrank F K := Submodule.finrank_mono hVK
            omega)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hfib : ((allSubspaces F (Fin d → F)).filter (fun V => U ≤ V ∧ V ≤ K)).filter
            (fun V : Submodule F (Fin d → F) => Module.finrank F V - Module.finrank F U = j) =
            (allSubspaces F (Fin d → F)).filter
              (fun V : Submodule F (Fin d → F) => U ≤ V ∧ V ≤ K ∧ Module.finrank F V = Module.finrank F U + j) := by
          ext V
          simp only [Finset.mem_filter, and_assoc]
          refine and_congr_right fun _ => and_congr_right fun hUV => and_congr_right fun _ => ?_
          have hle : Module.finrank F U ≤ Module.finrank F V := Submodule.finrank_mono hUV
          omega
        rw [hfib]
        have hconst : ∀ V ∈ (allSubspaces F (Fin d → F)).filter
            (fun V => U ≤ V ∧ V ≤ K ∧ Module.finrank F V = Module.finrank F U + j),
            (mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ) =
              (mobiusCoeff (Fintype.card F) j : ℝ) := by
          intro V hV
          have hdim := (Finset.mem_filter.1 hV).2.2.2
          rw [hdim, Nat.add_sub_cancel_left]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hpart]
      have hcards : ∀ j ∈ Finset.range (b + 1),
          (((allSubspaces F (Fin d → F)).filter
            (fun V => U ≤ V ∧ V ≤ K ∧ Module.finrank F V = Module.finrank F U + j)).card : ℝ) =
            (qBinom (Fintype.card F) b j : ℝ) := by
        intro j _
        have hc := card_interval_subspaces_eq_qBinom U K hUK (Module.finrank F U + j) (Nat.le_add_right _ _)
        rw [Nat.add_sub_cancel_left] at hc
        exact_mod_cast hc
      have hsum_eq :
          ∑ j ∈ Finset.range (b + 1),
            (((allSubspaces F (Fin d → F)).filter
              (fun V => U ≤ V ∧ V ≤ K ∧ Module.finrank F V = Module.finrank F U + j)).card : ℝ) *
              (mobiusCoeff (Fintype.card F) j : ℝ) =
          ∑ j ∈ Finset.range (b + 1),
            ((qBinom (Fintype.card F) b j : ℤ) * mobiusCoeff (Fintype.card F) j : ℝ) := by
        refine Finset.sum_congr rfl fun j hj => by rw [hcards j hj]; push_cast; rfl
      rw [hsum_eq]
      have hmob := congrArg (Int.cast (R := ℝ)) (subspace_mobius_inversion (Fintype.card F) b)
      push_cast at hmob
      have hcast_sum :
          ∑ j ∈ Finset.range (b + 1),
            ((qBinom (Fintype.card F) b j : ℝ) * (mobiusCoeff (Fintype.card F) j : ℝ)) =
          if b = 0 then (1 : ℝ) else 0 := by
        simpa using hmob
      rw [show (∑ j ∈ Finset.range (b + 1),
          ((qBinom (Fintype.card F) b j : ℤ) * mobiusCoeff (Fintype.card F) j : ℝ)) =
          ∑ j ∈ Finset.range (b + 1),
            ((qBinom (Fintype.card F) b j : ℝ) * (mobiusCoeff (Fintype.card F) j : ℝ)) from by
            refine Finset.sum_congr rfl fun j _ => by push_cast; rfl]
      rw [hcast_sum]
      have hb0 : b = 0 ↔ U = K := by
        have hle : Module.finrank F U ≤ Module.finrank F K := Submodule.finrank_mono hUK
        constructor
        · intro hb; exact Submodule.eq_of_le_of_finrank_eq hUK (by omega)
        · rintro rfl; simp [b]
      by_cases hEq : U = K
      · rw [ite_eq_left (hb0.2 hEq), ite_eq_left hEq]
      · rw [ite_eq_right (mt hb0.1 hEq), ite_eq_right hEq]
    · have hne : U ≠ K := fun h => hgU (h ▸ hgK)
      rw [ite_eq_right (fun hc => hgU hc.1), ite_eq_right hne]
  · have hne : U ≠ K := fun h => hUK (h ▸ le_rfl)
    rw [ite_eq_right hne]
    split_ifs
    · refine Finset.sum_eq_zero fun V hV => ?_
      rcases (Finset.mem_filter.1 hV).2 with ⟨hUV, hVK, _⟩
      exact absurd (le_trans hUV hVK) hUK
    · rfl

/-- Column absolute weight `C_e = ∑_{j=0}^e N_p(g + e, j) p^{C(j, 2)}` (`66X` Loop 2). -/
def colWeight (p g e : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (e + 1), (qBinom p (g + e) j : ℝ) * (p : ℝ) ^ (j.choose 2)

/-- Exact identity: for any `(g + e)`-dimensional subspace `V`, summing `|μ_{dim V - dim U}|` over
all `U ≤ V` with `g ≤ dim U` equals `colWeight p g e`. -/
lemma sum_abs_mobius_subspaces_eq_colWeight {F V_sp : Type*} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V_sp] [Module F V_sp] [Fintype V_sp]
    (g e : ℕ) (V : Submodule F V_sp) (hV : Module.finrank F V = g + e) :
    ∑ U ∈ (allSubspaces F V_sp).filter (fun U => U ≤ V ∧ g ≤ Module.finrank F U),
      |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| =
      colWeight (Fintype.card F) g e := by
  classical
  have hp2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun U : Submodule F V_sp => Module.finrank F V - Module.finrank F U)
    (t := Finset.range (e + 1))
    (fun U hU => by
      rcases (Finset.mem_filter.1 hU).2 with ⟨hUV, hgU⟩
      rw [Finset.mem_range]; omega)]
  unfold colWeight
  refine Finset.sum_congr rfl fun j hj => ?_
  have hje : j ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hfib : ((allSubspaces F V_sp).filter (fun U : Submodule F V_sp => U ≤ V ∧ g ≤ Module.finrank F U)).filter
      (fun U : Submodule F V_sp => Module.finrank F V - Module.finrank F U = j) =
      (allSubspaces F V_sp).filter (fun U : Submodule F V_sp => U ≤ V ∧ Module.finrank F U = g + e - j) := by
    ext U
    simp only [Finset.mem_filter, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun hUV => ?_
    have hle : Module.finrank F U ≤ g + e := hV ▸ Submodule.finrank_mono hUV
    omega
  rw [hfib]
  have hconst : ∀ U ∈ (allSubspaces F V_sp).filter (fun U => U ≤ V ∧ Module.finrank F U = g + e - j),
      |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| =
        (Fintype.card F : ℝ) ^ (j.choose 2) := by
    intro U hU
    have hdim := (Finset.mem_filter.1 hU).2.2
    rw [abs_mobiusCoeff, hV, hdim, Nat.sub_sub_self (by omega)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hbot := card_interval_subspaces_eq_qBinom (⊥ : Submodule F V_sp) V bot_le (g + e - j) (by simp)
  simp only [finrank_bot, Nat.sub_zero, bot_le, true_and, hV] at hbot
  rw [hbot, ← Nat.sub_sub_self (show j ≤ g + e by omega), qBinom_symm hp2 (by omega),
    Nat.sub_sub_self (by omega)]

/-- **Column absolute weight bound (`66X` Loop 2):**
for `2 ≤ p`, `C_e ≤ 4 (e + 1) p^{g e + e(e - 1)/2}`. -/
theorem colWeight_le {p : ℕ} (hp : 2 ≤ p) (g e : ℕ) :
    colWeight p g e ≤ 4 * ((e : ℝ) + 1) * (p : ℝ) ^ (g * e + e * (e - 1) / 2) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  unfold colWeight
  calc ∑ j ∈ Finset.range (e + 1), (qBinom p (g + e) j : ℝ) * (p : ℝ) ^ (j.choose 2)
      ≤ ∑ _j ∈ Finset.range (e + 1), 4 * (p : ℝ) ^ (g * e + e * (e - 1) / 2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hje : j ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hqb := (qBinom_bounds hp (show j ≤ g + e by omega)).2
        have hexp : j * (g + e - j) + j.choose 2 ≤ g * e + e * (e - 1) / 2 := by
          rw [Nat.choose_two_right]
          have h2j : 2 * (j * (j - 1) / 2) = j * (j - 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd
          have h2e : 2 * (e * (e - 1) / 2) = e * (e - 1) :=
            Nat.mul_div_cancel' (Nat.even_mul_pred_self e).two_dvd
          suffices h2 : 2 * (j * (g + e - j) + j * (j - 1) / 2) ≤
              2 * (g * e + e * (e - 1) / 2) by omega
          rw [mul_add, mul_add, h2j, h2e]
          zify [show j ≤ g + e by omega, show 0 ≤ j by omega]
          have hsub_j : ((j - 1 : ℕ) : ℤ) = if j = 0 then 0 else (j : ℤ) - 1 := by
            cases j <;> simp
          have hsub_e : ((e - 1 : ℕ) : ℤ) = if e = 0 then 0 else (e : ℤ) - 1 := by
            cases e <;> simp
          rw [hsub_j, hsub_e]
          split_ifs with hj0 he0
          · subst hj0 he0; simp
          · subst hj0
            simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero, mul_zero]
            have he1 : (1 : ℤ) ≤ e := by omega
            have hg0 : (0 : ℤ) ≤ g := by omega
            nlinarith
          · omega
          · have hdiff : (e : ℤ) - (j : ℤ) ≥ 0 := by omega
            have hsq : ((e : ℤ) - (j : ℤ)) * ((e : ℤ) - (j : ℤ) - 1) ≥ 0 := by
              by_cases hEq : (e : ℤ) = (j : ℤ)
              · rw [hEq]; simp
              · have : (e : ℤ) - (j : ℤ) ≥ 1 := by omega
                nlinarith
            nlinarith
        calc (qBinom p (g + e) j : ℝ) * (p : ℝ) ^ (j.choose 2)
            ≤ 4 * (p : ℝ) ^ (j * (g + e - j)) * (p : ℝ) ^ (j.choose 2) :=
              mul_le_mul_of_nonneg_right hqb (by positivity)
          _ = 4 * (p : ℝ) ^ (j * (g + e - j) + j.choose 2) := by rw [mul_assoc, ← pow_add]
          _ ≤ 4 * (p : ℝ) ^ (g * e + e * (e - 1) / 2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp1 hexp) (by norm_num)
    _ = 4 * ((e : ℝ) + 1) * (p : ℝ) ^ (g * e + e * (e - 1) / 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

/-- **Expanded `ℓ¹`-mass bound (`66X (5)`):**
if `2 ≤ p` and `A_{g+e}(F) ≤ 8 p^{-(g+e)e}` for all `e < h` (`66X (3)`), then
`∑_{e < h} A_{g+e}(F) · C_e ≤ 128`. -/
theorem expanded_l1_mass_le_128 {p : ℕ} (hp : 2 ≤ p) (g h : ℕ)
    (A : ℕ → ℝ) (hA : ∀ e < h, A e ≤ 8 * ((p : ℝ) ^ ((g + e) * e))⁻¹) :
    ∑ e ∈ Finset.range h, A e * colWeight p g e ≤ 128 := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hppos : (0 : ℝ) < (p : ℝ) := by linarith
  have hgeom_sum : ∀ n : ℕ,
      (∑ e ∈ Finset.range n, ((e : ℝ) + 1) * ((2 : ℝ) ^ e)⁻¹) +
        (2 * (n : ℝ) + 4) * ((2 : ℝ) ^ n)⁻¹ = 4 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have hpow : ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ / 2 := by
        rw [pow_succ, mul_inv]; ring
      rw [hpow]; linarith
  have hterm : ∀ e ∈ Finset.range h,
      A e * colWeight p g e ≤ 32 * (((e : ℝ) + 1) * ((2 : ℝ) ^ e)⁻¹) := by
    intro e he
    have heh : e < h := Finset.mem_range.1 he
    have hAe := hA e heh
    have hCe := colWeight_le hp g e
    have hCe0 : 0 ≤ colWeight p g e := by
      unfold colWeight; exact Finset.sum_nonneg fun _ _ => by positivity
    have hexp_eq : (g + e) * e = (g * e + e * (e - 1) / 2) + e * (e + 1) / 2 := by
      have h2a : 2 * (e * (e - 1) / 2) = e * (e - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self e).two_dvd
      have h2b : 2 * (e * (e + 1) / 2) = e * (e + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self e).two_dvd
      suffices h2 : 2 * ((g + e) * e) = 2 * ((g * e + e * (e - 1) / 2) + e * (e + 1) / 2) by omega
      rw [mul_add, mul_add, h2a, h2b]
      cases e with
      | zero => simp
      | succ e' => simp only [Nat.add_sub_cancel]; ring
    have hinv_le : ((p : ℝ) ^ (e * (e + 1) / 2))⁻¹ ≤ ((2 : ℝ) ^ e)⁻¹ := by
      have he_le : e ≤ e * (e + 1) / 2 := by
        have h2b : 2 * (e * (e + 1) / 2) = e * (e + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self e).two_dvd
        have hsq : 2 * e ≤ e * (e + 1) := by cases e <;> nlinarith
        omega
      refine inv_anti₀ (by positivity) ?_
      calc (2 : ℝ) ^ e ≤ (p : ℝ) ^ e := pow_le_pow_left₀ (by norm_num) hpR e
        _ ≤ (p : ℝ) ^ (e * (e + 1) / 2) := pow_le_pow_right₀ (by linarith) he_le
    calc A e * colWeight p g e
        ≤ (8 * ((p : ℝ) ^ ((g + e) * e))⁻¹) * colWeight p g e :=
          mul_le_mul_of_nonneg_right hAe hCe0
      _ ≤ (8 * ((p : ℝ) ^ ((g + e) * e))⁻¹) * (4 * ((e : ℝ) + 1) * (p : ℝ) ^ (g * e + e * (e - 1) / 2)) :=
          mul_le_mul_of_nonneg_left hCe (by positivity)
      _ = 32 * ((e : ℝ) + 1) * ((p : ℝ) ^ (e * (e + 1) / 2))⁻¹ := by
          rw [hexp_eq, pow_add, mul_inv]
          field_simp [pow_ne_zero _ hppos.ne']
          ring
      _ ≤ 32 * ((e : ℝ) + 1) * ((2 : ℝ) ^ e)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = 32 * (((e : ℝ) + 1) * ((2 : ℝ) ^ e)⁻¹) := by ring
  calc ∑ e ∈ Finset.range h, A e * colWeight p g e
      ≤ ∑ e ∈ Finset.range h, 32 * (((e : ℝ) + 1) * ((2 : ℝ) ^ e)⁻¹) := Finset.sum_le_sum hterm
    _ = 32 * ∑ e ∈ Finset.range h, ((e : ℝ) + 1) * ((2 : ℝ) ^ e)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ 32 * 4 := by
        have hsum4 : ∑ e ∈ Finset.range h, ((e : ℝ) + 1) * ((2 : ℝ) ^ e)⁻¹ ≤ 4 := by
          linarith [hgeom_sum h, (by positivity : (0 : ℝ) ≤ (2 * (h : ℝ) + 4) * ((2 : ℝ) ^ h)⁻¹)]
        linarith
    _ = 128 := by norm_num

/-- **Overflow weight constant (`66X` Loop 2):**
`1 + ∑_{e < h} N_p(g + h, g + e) · C_e ≤ 32 (h + 1)² p^{g h + h(h - 1)/2}`. -/
theorem overflow_factor_le {p : ℕ} (hp : 2 ≤ p) (g h : ℕ) :
    1 + ∑ e ∈ Finset.range h, (qBinom p (g + h) (g + e) : ℝ) * colWeight p g e ≤
      32 * ((h : ℝ) + 1) ^ 2 * (p : ℝ) ^ (g * h + h * (h - 1) / 2) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hpow1 : (1 : ℝ) ≤ (p : ℝ) ^ (g * h + h * (h - 1) / 2) := one_le_pow₀ hp1
  have hsum_le : ∑ e ∈ Finset.range h, (qBinom p (g + h) (g + e) : ℝ) * colWeight p g e ≤
      16 * ((h : ℝ) + 1) ^ 2 * (p : ℝ) ^ (g * h + h * (h - 1) / 2) := by
    calc ∑ e ∈ Finset.range h, (qBinom p (g + h) (g + e) : ℝ) * colWeight p g e
        ≤ ∑ _e ∈ Finset.range h, 16 * ((h : ℝ) + 1) * (p : ℝ) ^ (g * h + h * (h - 1) / 2) := by
          refine Finset.sum_le_sum fun e he => ?_
          have heh : e < h := Finset.mem_range.1 he
          have hqb := (qBinom_bounds hp (show g + e ≤ g + h by omega)).2
          have hCe := colWeight_le hp g e
          have hsub : g + h - (g + e) = h - e := by omega
          rw [hsub] at hqb
          have hexp : (g + e) * (h - e) + (g * e + e * (e - 1) / 2) ≤ g * h + h * (h - 1) / 2 := by
            have h2e : 2 * (e * (e - 1) / 2) = e * (e - 1) :=
              Nat.mul_div_cancel' (Nat.even_mul_pred_self e).two_dvd
            have h2h : 2 * (h * (h - 1) / 2) = h * (h - 1) :=
              Nat.mul_div_cancel' (Nat.even_mul_pred_self h).two_dvd
            suffices h2 : 2 * ((g + e) * (h - e) + (g * e + e * (e - 1) / 2)) ≤
                2 * (g * h + h * (h - 1) / 2) by omega
            rw [mul_add, mul_add, mul_add, h2e, h2h]
            zify [show e ≤ h by omega]
            have hsub_e : ((e - 1 : ℕ) : ℤ) = if e = 0 then 0 else (e : ℤ) - 1 := by
              cases e <;> simp
            have hsub_h : ((h - 1 : ℕ) : ℤ) = if h = 0 then 0 else (h : ℤ) - 1 := by
              cases h <;> simp
            rw [hsub_e, hsub_h]
            split_ifs with he0 hh0
            · omega
            · subst he0
              simp only [Nat.cast_zero, add_zero, sub_zero, mul_zero]
              have hh1 : (1 : ℤ) ≤ h := by omega
              have hg0 : (0 : ℤ) ≤ g := by omega
              nlinarith
            · omega
            · have hd : ((h : ℤ) - (e : ℤ)) ≥ 1 := by omega
              have hsq : ((h : ℤ) - (e : ℤ)) * ((h : ℤ) - (e : ℤ) - 1) ≥ 0 := by nlinarith
              nlinarith
          have he1 : (e : ℝ) + 1 ≤ (h : ℝ) + 1 := by exact_mod_cast (by omega : e + 1 ≤ h + 1)
          have hCe0 : 0 ≤ colWeight p g e := by
            unfold colWeight; exact Finset.sum_nonneg fun _ _ => by positivity
          calc (qBinom p (g + h) (g + e) : ℝ) * colWeight p g e
              ≤ (4 * (p : ℝ) ^ ((g + e) * (h - e))) *
                  (4 * ((e : ℝ) + 1) * (p : ℝ) ^ (g * e + e * (e - 1) / 2)) :=
                mul_le_mul hqb hCe hCe0 (by positivity)
            _ = 16 * ((e : ℝ) + 1) * (p : ℝ) ^ ((g + e) * (h - e) + (g * e + e * (e - 1) / 2)) := by
                rw [pow_add]; ring
            _ ≤ 16 * ((h : ℝ) + 1) * (p : ℝ) ^ (g * h + h * (h - 1) / 2) := by
                have h1 := mul_le_mul_of_nonneg_left he1 (by norm_num : (0 : ℝ) ≤ 16)
                have h2 := pow_le_pow_right₀ hp1 hexp
                exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 16 * (h : ℝ) * ((h : ℝ) + 1) * (p : ℝ) ^ (g * h + h * (h - 1) / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ 16 * ((h : ℝ) + 1) ^ 2 * (p : ℝ) ^ (g * h + h * (h - 1) / 2) := by
          have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
          have hsq : 16 * (h : ℝ) * ((h : ℝ) + 1) ≤ 16 * ((h : ℝ) + 1) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have h1_le : (1 : ℝ) ≤ 16 * ((h : ℝ) + 1) ^ 2 * (p : ℝ) ^ (g * h + h * (h - 1) / 2) := by
    have hsq1 : (1 : ℝ) ≤ ((h : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) h]
    nlinarith
  linarith

/-- **Pointwise overflow `ℓ¹` error bound (`66X` Loop 2):**
for any subspace `K` with `dim K ≥ g`,
`∑_U |W_U(K) - [U = K]| ≤ (#{S ≤ K | dim S = g + h}) · (1 + ∑_{e < h} N_p(g+h, g+e) C_e)`.
In particular, when `dim K < g + h`, both sides vanish by `truncated_kernel_exact_below_cut`. -/
theorem overflow_pointwise_l1_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (g h : ℕ) (K : Submodule F (Fin d → F)) (hgK : g ≤ Module.finrank F K) :
    ∑ U ∈ allSubspaces F (Fin d → F),
      |truncKernelWeight g h U K - (if U = K then 1 else 0)| ≤
      (((allSubspaces F (Fin d → F)).filter
          (fun S => S ≤ K ∧ Module.finrank F S = g + h)).card : ℝ) *
        (1 + ∑ e ∈ Finset.range h,
          (qBinom (Fintype.card F) (g + h) (g + e) : ℝ) * colWeight (Fintype.card F) g e) := by
  classical
  by_cases hKlt : Module.finrank F K < g + h
  · have hzero : ∀ U ∈ allSubspaces F (Fin d → F),
        |truncKernelWeight g h U K - (if U = K then 1 else 0)| = 0 := by
      intro U _
      rw [truncated_kernel_exact_below_cut g h U K hgK hKlt, sub_self, abs_zero]
    rw [Finset.sum_eq_zero hzero]
    have hRHS0 : 0 ≤ 1 + ∑ e ∈ Finset.range h,
        (qBinom (Fintype.card F) (g + h) (g + e) : ℝ) * colWeight (Fintype.card F) g e := by
      refine add_nonneg zero_le_one (Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) ?_)
      unfold colWeight; exact Finset.sum_nonneg fun _ _ => by positivity
    exact mul_nonneg (Nat.cast_nonneg _) hRHS0
  · have hKge : g + h ≤ Module.finrank F K := by omega
    let Sset := (allSubspaces F (Fin d → F)).filter (fun S => S ≤ K ∧ Module.finrank F S = g + h)
    have hSpos : (1 : ℝ) ≤ (Sset.card : ℝ) := by
      have hbot := card_interval_subspaces_eq_qBinom (⊥ : Submodule F (Fin d → F)) K bot_le (g + h) (by simp)
      simp only [finrank_bot, Nat.sub_zero] at hbot
      have hcard_eq : Sset.card = qBinom (Fintype.card F) (Module.finrank F K) (g + h) := by
        convert hbot using 2; ext S; simp [Sset]
      rw [hcard_eq]
      have hp2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hlo := (qBinom_bounds hp2 hKge).1
      have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((g + h) * (Module.finrank F K - (g + h))) :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Fintype.card F))
      linarith
    -- Every `V ≤ K` with `dim V < g + h` is contained in at least one `S ∈ Sset`.
    have hexists_S : ∀ V : Submodule F (Fin d → F), V ≤ K → Module.finrank F V < g + h →
        ∃ S ∈ Sset, V ≤ S := by
      intro V hVK hVlt
      have hc := card_interval_subspaces_eq_qBinom V K hVK (g + h) (by omega)
      have hp2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hpos : 0 < qBinom (Fintype.card F) (Module.finrank F K - Module.finrank F V)
          (g + h - Module.finrank F V) := by
        have hlo := (qBinom_bounds hp2 (show g + h - Module.finrank F V ≤
            Module.finrank F K - Module.finrank F V by omega)).1
        have hppos : (0 : ℝ) < (Fintype.card F : ℝ) ^
            ((g + h - Module.finrank F V) *
              (Module.finrank F K - Module.finrank F V - (g + h - Module.finrank F V))) := by
          positivity
        have hposR : (0 : ℝ) < (qBinom (Fintype.card F) (Module.finrank F K - Module.finrank F V)
            (g + h - Module.finrank F V) : ℝ) := lt_of_lt_of_le hppos hlo
        exact_mod_cast hposR
      rw [← hc] at hpos
      obtain ⟨S, hS⟩ := Finset.card_pos.1 hpos
      rcases (Finset.mem_filter.1 hS).2 with ⟨hVS, hSK, hdimS⟩
      exact ⟨S, Finset.mem_filter.2 ⟨mem_allSubspaces S, hSK, hdimS⟩, hVS⟩
    -- Triangle inequality: `|W_U(K) - [U=K]| ≤ [U=K] + |W_U(K)|`, sum `[U=K]` is `1 ≤ |Sset|`.
    have hsplit : ∑ U ∈ allSubspaces F (Fin d → F),
        |truncKernelWeight g h U K - (if U = K then 1 else 0)| ≤
        1 + ∑ U ∈ allSubspaces F (Fin d → F), |truncKernelWeight g h U K| := by
      calc ∑ U ∈ allSubspaces F (Fin d → F), |truncKernelWeight g h U K - (if U = K then 1 else 0)|
          ≤ ∑ U ∈ allSubspaces F (Fin d → F),
              (|truncKernelWeight g h U K| + |(if U = K then (1 : ℝ) else 0)|) :=
            Finset.sum_le_sum fun U _ => abs_sub _ _
        _ = (∑ U ∈ allSubspaces F (Fin d → F), |truncKernelWeight g h U K|) +
              ∑ U ∈ allSubspaces F (Fin d → F), |(if U = K then (1 : ℝ) else 0)| :=
            Finset.sum_add_distrib
        _ = 1 + ∑ U ∈ allSubspaces F (Fin d → F), |truncKernelWeight g h U K| := by
            have hK1 : ∑ U ∈ allSubspaces F (Fin d → F), |(if U = K then (1 : ℝ) else 0)| = 1 := by
              rw [Finset.sum_eq_single K]
              · simp
              · intro U _ hne; simp [hne]
              · intro hmem; exact absurd (mem_allSubspaces K) hmem
            rw [hK1]; ring
    -- Bound `∑_U |W_U(K)|` by double-counting `(V, U)` and charging each `V` to every `S ∈ Sset` containing it.
    have hW_bound : ∑ U ∈ allSubspaces F (Fin d → F), |truncKernelWeight g h U K| ≤
        (Sset.card : ℝ) * ∑ e ∈ Finset.range h,
          (qBinom (Fintype.card F) (g + h) (g + e) : ℝ) * colWeight (Fintype.card F) g e := by
      let Vset := (allSubspaces F (Fin d → F)).filter
        (fun V => V ≤ K ∧ g ≤ Module.finrank F V ∧ Module.finrank F V < g + h)
      have h1 : ∑ U ∈ allSubspaces F (Fin d → F), |truncKernelWeight g h U K| ≤
          ∑ V ∈ Vset, ∑ U ∈ (allSubspaces F (Fin d → F)).filter
            (fun U => U ≤ V ∧ g ≤ Module.finrank F U),
            |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| := by
        calc ∑ U ∈ allSubspaces F (Fin d → F), |truncKernelWeight g h U K|
            ≤ ∑ U ∈ (allSubspaces F (Fin d → F)).filter
                (fun U : Submodule F (Fin d → F) => g ≤ Module.finrank F U ∧ Module.finrank F U < g + h),
                ∑ V ∈ (allSubspaces F (Fin d → F)).filter
                  (fun V : Submodule F (Fin d → F) => U ≤ V ∧ V ≤ K ∧ Module.finrank F V < g + h),
                  |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| := by
              rw [Finset.sum_filter]
              refine Finset.sum_le_sum fun U _ => ?_
              unfold truncKernelWeight
              split_ifs with hU
              · exact Finset.abs_sum_le_sum_abs _ _
              · simp
          _ = ∑ U ∈ allSubspaces F (Fin d → F), ∑ V ∈ allSubspaces F (Fin d → F),
                if (g ≤ Module.finrank F U ∧ U ≤ V ∧ V ≤ K ∧ Module.finrank F V < g + h) then
                  |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)|
                else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun U _ => ?_
              by_cases hU : g ≤ Module.finrank F U ∧ Module.finrank F U < g + h
              · rw [ite_eq_left hU, Finset.sum_filter]
                refine Finset.sum_congr rfl fun V _ => ?_
                by_cases hV : U ≤ V ∧ V ≤ K ∧ Module.finrank F V < g + h
                · rw [ite_eq_left hV, ite_eq_left ⟨hU.1, hV⟩]
                · rw [ite_eq_right hV, ite_eq_right (fun hc => hV hc.2)]
              · rw [ite_eq_right hU]
                refine (Finset.sum_eq_zero fun V _ => ?_).symm
                have hnot : ¬ (g ≤ Module.finrank F U ∧ U ≤ V ∧ V ≤ K ∧ Module.finrank F V < g + h) := by
                  rintro ⟨hgU, hUV, _, hVlt⟩
                  exact hU ⟨hgU, lt_of_le_of_lt (Submodule.finrank_mono hUV) hVlt⟩
                rw [ite_eq_right hnot]
          _ = ∑ V ∈ allSubspaces F (Fin d → F), ∑ U ∈ allSubspaces F (Fin d → F),
                if (g ≤ Module.finrank F U ∧ U ≤ V ∧ V ≤ K ∧ Module.finrank F V < g + h) then
                  |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)|
                else 0 := Finset.sum_comm
          _ = ∑ V ∈ Vset, ∑ U ∈ (allSubspaces F (Fin d → F)).filter
                (fun U => U ≤ V ∧ g ≤ Module.finrank F U),
                |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun V _ => ?_
              by_cases hV : V ≤ K ∧ g ≤ Module.finrank F V ∧ Module.finrank F V < g + h
              · rw [ite_eq_left hV, Finset.sum_filter]
                refine Finset.sum_congr rfl fun U _ => ?_
                by_cases hU : U ≤ V ∧ g ≤ Module.finrank F U
                · rw [ite_eq_left ⟨hU.2, hU.1, hV.1, hV.2.2⟩, ite_eq_left hU]
                · rw [ite_eq_right (fun hc => hU ⟨hc.2.1, hc.1⟩), ite_eq_right hU]
              · rw [ite_eq_right hV]
                refine Finset.sum_eq_zero fun U _ => ?_
                have hnot : ¬ (g ≤ Module.finrank F U ∧ U ≤ V ∧ V ≤ K ∧ Module.finrank F V < g + h) := by
                  rintro ⟨hgU, hUV, hVK, hVlt⟩
                  exact hV ⟨hVK, le_trans hgU (Submodule.finrank_mono hUV), hVlt⟩
                rw [ite_eq_right hnot]
      have h2 : ∑ V ∈ Vset, ∑ U ∈ (allSubspaces F (Fin d → F)).filter
            (fun U => U ≤ V ∧ g ≤ Module.finrank F U),
            |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| ≤
          ∑ S ∈ Sset, ∑ V ∈ (allSubspaces F (Fin d → F)).filter
            (fun V => V ≤ S ∧ g ≤ Module.finrank F V ∧ Module.finrank F V < g + h),
            colWeight (Fintype.card F) g (Module.finrank F V - g) := by
        have hVcol : ∀ V ∈ Vset,
            ∑ U ∈ (allSubspaces F (Fin d → F)).filter (fun U => U ≤ V ∧ g ≤ Module.finrank F U),
              |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| =
              colWeight (Fintype.card F) g (Module.finrank F V - g) := by
          intro V hV
          have hgV := (Finset.mem_filter.1 hV).2.2.1
          exact sum_abs_mobius_subspaces_eq_colWeight g (Module.finrank F V - g) V (by omega)
        rw [Finset.sum_congr rfl hVcol]
        calc ∑ V ∈ Vset, colWeight (Fintype.card F) g (Module.finrank F V - g)
            ≤ ∑ V ∈ Vset, ∑ S ∈ Sset,
                if V ≤ S then colWeight (Fintype.card F) g (Module.finrank F V - g) else 0 := by
              refine Finset.sum_le_sum fun V hV => ?_
              rcases (Finset.mem_filter.1 hV).2 with ⟨hVK, _, hVlt⟩
              obtain ⟨S₀, hS₀, hVS₀⟩ := hexists_S V hVK hVlt
              have hc0 : 0 ≤ colWeight (Fintype.card F) g (Module.finrank F V - g) := by
                unfold colWeight; exact Finset.sum_nonneg fun _ _ => by positivity
              calc colWeight (Fintype.card F) g (Module.finrank F V - g)
                  = if V ≤ S₀ then colWeight (Fintype.card F) g (Module.finrank F V - g) else 0 :=
                    (ite_eq_left hVS₀).symm
                _ ≤ ∑ S ∈ Sset,
                      if V ≤ S then colWeight (Fintype.card F) g (Module.finrank F V - g) else 0 :=
                    Finset.single_le_sum
                      (f := fun S => if V ≤ S then colWeight (Fintype.card F) g (Module.finrank F V - g) else 0)
                      (fun S _ => by split_ifs <;> [exact hc0; exact le_rfl]) hS₀
          _ = ∑ S ∈ Sset, ∑ V ∈ Vset,
                if V ≤ S then colWeight (Fintype.card F) g (Module.finrank F V - g) else 0 :=
              Finset.sum_comm
          _ = ∑ S ∈ Sset, ∑ V ∈ (allSubspaces F (Fin d → F)).filter
                (fun V => V ≤ S ∧ g ≤ Module.finrank F V ∧ Module.finrank F V < g + h),
                colWeight (Fintype.card F) g (Module.finrank F V - g) := by
              refine Finset.sum_congr rfl fun S hS => ?_
              have hSK := (Finset.mem_filter.1 hS).2.1
              rw [← Finset.sum_filter, Finset.filter_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext V
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hmem, ⟨_, hgV, hVlt⟩, hVS⟩; exact ⟨hmem, hVS, hgV, hVlt⟩
              · rintro ⟨hmem, hVS, hgV, hVlt⟩; exact ⟨hmem, ⟨le_trans hVS hSK, hgV, hVlt⟩, hVS⟩
      have h3 : ∀ S ∈ Sset,
          ∑ V ∈ (allSubspaces F (Fin d → F)).filter
            (fun V => V ≤ S ∧ g ≤ Module.finrank F V ∧ Module.finrank F V < g + h),
            colWeight (Fintype.card F) g (Module.finrank F V - g) =
          ∑ e ∈ Finset.range h,
            (qBinom (Fintype.card F) (g + h) (g + e) : ℝ) * colWeight (Fintype.card F) g e := by
        intro S hS
        have hdimS : Module.finrank F S = g + h := (Finset.mem_filter.1 hS).2.2
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun V : Submodule F (Fin d → F) => Module.finrank F V - g)
          (t := Finset.range h)
          (fun V hV => by
            rcases (Finset.mem_filter.1 hV).2 with ⟨_, hgV, hVlt⟩
            rw [Finset.mem_range]; omega)]
        refine Finset.sum_congr rfl fun e he => ?_
        have heh : e < h := Finset.mem_range.1 he
        have hfib : ((allSubspaces F (Fin d → F)).filter
            (fun V : Submodule F (Fin d → F) => V ≤ S ∧ g ≤ Module.finrank F V ∧ Module.finrank F V < g + h)).filter
            (fun V : Submodule F (Fin d → F) => Module.finrank F V - g = e) =
            (allSubspaces F (Fin d → F)).filter
              (fun V : Submodule F (Fin d → F) => V ≤ S ∧ Module.finrank F V = g + e) := by
          ext V; simp only [Finset.mem_filter, and_assoc]
          refine and_congr_right fun _ => and_congr_right fun _ => ?_; omega
        rw [hfib]
        have hconst : ∀ V ∈ (allSubspaces F (Fin d → F)).filter
            (fun V => V ≤ S ∧ Module.finrank F V = g + e),
            colWeight (Fintype.card F) g (Module.finrank F V - g) = colWeight (Fintype.card F) g e := by
          intro V hV; rw [(Finset.mem_filter.1 hV).2.2, Nat.add_sub_cancel_left]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hbot := card_interval_subspaces_eq_qBinom (⊥ : Submodule F (Fin d → F)) S bot_le (g + e) (by simp)
        simp only [finrank_bot, Nat.sub_zero, bot_le, true_and, hdimS] at hbot
        exact_mod_cast hbot
      calc ∑ U ∈ allSubspaces F (Fin d → F), |truncKernelWeight g h U K|
          ≤ ∑ S ∈ Sset, ∑ V ∈ (allSubspaces F (Fin d → F)).filter
              (fun V => V ≤ S ∧ g ≤ Module.finrank F V ∧ Module.finrank F V < g + h),
              colWeight (Fintype.card F) g (Module.finrank F V - g) := le_trans h1 h2
        _ = (Sset.card : ℝ) * ∑ e ∈ Finset.range h,
              (qBinom (Fintype.card F) (g + h) (g + e) : ℝ) * colWeight (Fintype.card F) g e := by
            rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    calc ∑ U ∈ allSubspaces F (Fin d → F), |truncKernelWeight g h U K - (if U = K then 1 else 0)|
        ≤ 1 + ∑ U ∈ allSubspaces F (Fin d → F), |truncKernelWeight g h U K| := hsplit
      _ ≤ (Sset.card : ℝ) + (Sset.card : ℝ) * ∑ e ∈ Finset.range h,
            (qBinom (Fintype.card F) (g + h) (g + e) : ℝ) * colWeight (Fintype.card F) g e := by
          linarith
      _ = (Sset.card : ℝ) * (1 + ∑ e ∈ Finset.range h,
            (qBinom (Fintype.card F) (g + h) (g + e) : ℝ) * colWeight (Fintype.card F) g e) := by ring

/-- **Expected overflow `ℓ¹` error bound (`66X` Loop 2, `ξ`):**
under `66X (3)` at `e = h` (`A_{g+h}(F) ≤ 8 p^{-(g+h)h}`), the expected `ℓ¹` error of the
truncated signed kernel vector `W_U(K)` on `F` is at most
`ξ · Pr(F)` with `ξ = 256 (h + 1)² p^{-h(h+1)/2}`. -/
theorem overflow_expected_l1_bound {Ω F : Type*} [Fintype Ω] [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (g h : ℕ) (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (E_ev : Ω → Prop) [DecidablePred E_ev]
    (K : Ω → Submodule F (Fin d → F)) (hgK : ∀ ω, g ≤ Module.finrank F (K ω))
    (hA : ∑ S ∈ (allSubspaces F (Fin d → F)).filter
        (fun S : Submodule F (Fin d → F) => Module.finrank F S = g + h),
        (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ S ≤ K x) ω) ≤
        8 * ((Fintype.card F : ℝ) ^ ((g + h) * h))⁻¹ * (∑ ω : Ω, μ ω * ind E_ev ω)) :
    ∑ ω : Ω, μ ω * ind E_ev ω *
      (∑ U ∈ allSubspaces F (Fin d → F),
        |truncKernelWeight g h U (K ω) - (if U = K ω then 1 else 0)|) ≤
      (256 * ((h : ℝ) + 1) ^ 2 * ((Fintype.card F : ℝ) ^ (h * (h + 1) / 2))⁻¹) *
        (∑ ω : Ω, μ ω * ind E_ev ω) := by
  classical
  set p := Fintype.card F
  have hp2 : 2 ≤ p := Fintype.one_lt_card
  have hppos : (0 : ℝ) < (p : ℝ) := by positivity
  set C_ov : ℝ := 1 + ∑ e ∈ Finset.range h,
    (qBinom p (g + h) (g + e) : ℝ) * colWeight p g e
  have hC_ov_nonneg : 0 ≤ C_ov := by
    refine add_nonneg zero_le_one (Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) ?_)
    unfold colWeight; exact Finset.sum_nonneg fun _ _ => by positivity
  have hC_ov_le : C_ov ≤ 32 * ((h : ℝ) + 1) ^ 2 * (p : ℝ) ^ (g * h + h * (h - 1) / 2) :=
    overflow_factor_le hp2 g h
  have hswap :
      ∑ ω : Ω, μ ω * ind E_ev ω *
        (((allSubspaces F (Fin d → F)).filter
          (fun S : Submodule F (Fin d → F) => S ≤ K ω ∧ Module.finrank F S = g + h)).card : ℝ) =
      ∑ S ∈ (allSubspaces F (Fin d → F)).filter
          (fun S : Submodule F (Fin d → F) => Module.finrank F S = g + h),
        ∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ S ≤ K x) ω := by
    have hcard : ∀ ω : Ω,
        (((allSubspaces F (Fin d → F)).filter
          (fun S : Submodule F (Fin d → F) => S ≤ K ω ∧ Module.finrank F S = g + h)).card : ℝ) =
        ∑ S ∈ (allSubspaces F (Fin d → F)).filter
            (fun S : Submodule F (Fin d → F) => Module.finrank F S = g + h),
          if S ≤ K ω then (1 : ℝ) else 0 := by
      intro ω
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext S; simp [and_comm]
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun ω _ => ?_
    unfold ind; by_cases hE : E_ev ω <;> by_cases hSK : S ≤ K ω <;> simp [hE, hSK]
  have hexp_eq : (g + h) * h = (g * h + h * (h - 1) / 2) + h * (h + 1) / 2 := by
    have h2a : 2 * (h * (h - 1) / 2) = h * (h - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self h).two_dvd
    have h2b : 2 * (h * (h + 1) / 2) = h * (h + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self h).two_dvd
    suffices h2 : 2 * ((g + h) * h) = 2 * ((g * h + h * (h - 1) / 2) + h * (h + 1) / 2) by omega
    rw [mul_add, mul_add, h2a, h2b]
    cases h with
    | zero => simp
    | succ h' => simp only [Nat.add_sub_cancel]; ring
  have hpE0 : 0 ≤ ∑ ω : Ω, μ ω * ind E_ev ω :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (ind_nonneg E_ev ω)
  calc ∑ ω : Ω, μ ω * ind E_ev ω *
          (∑ U ∈ allSubspaces F (Fin d → F),
            |truncKernelWeight g h U (K ω) - (if U = K ω then 1 else 0)|)
      ≤ ∑ ω : Ω, μ ω * ind E_ev ω *
          ((((allSubspaces F (Fin d → F)).filter
            (fun S => S ≤ K ω ∧ Module.finrank F S = g + h)).card : ℝ) * C_ov) := by
        refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (overflow_pointwise_l1_bound g h (K ω) (hgK ω)) (mul_nonneg (hμ ω) (ind_nonneg E_ev ω))
    _ = (∑ ω : Ω, μ ω * ind E_ev ω *
          (((allSubspaces F (Fin d → F)).filter
            (fun S => S ≤ K ω ∧ Module.finrank F S = g + h)).card : ℝ)) * C_ov := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ => by ring
    _ = (∑ S ∈ (allSubspaces F (Fin d → F)).filter
            (fun S : Submodule F (Fin d → F) => Module.finrank F S = g + h),
          ∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ S ≤ K x) ω) * C_ov := by rw [hswap]
    _ ≤ (8 * ((p : ℝ) ^ ((g + h) * h))⁻¹ * (∑ ω : Ω, μ ω * ind E_ev ω)) * C_ov :=
        mul_le_mul_of_nonneg_right hA hC_ov_nonneg
    _ ≤ (8 * ((p : ℝ) ^ ((g + h) * h))⁻¹ * (∑ ω : Ω, μ ω * ind E_ev ω)) *
          (32 * ((h : ℝ) + 1) ^ 2 * (p : ℝ) ^ (g * h + h * (h - 1) / 2)) :=
        mul_le_mul_of_nonneg_left hC_ov_le (by positivity)
    _ = (256 * ((h : ℝ) + 1) ^ 2 * ((p : ℝ) ^ (h * (h + 1) / 2))⁻¹) *
          (∑ ω : Ω, μ ω * ind E_ev ω) := by
        rw [hexp_eq, pow_add, mul_inv]
        field_simp [pow_ne_zero _ hppos.ne']
        ring

/-- **Adaptive depth-`L` kernel-observation decision tree (`66X` Loop 2):**
at each internal query node, the tree observes an affine kernel `K : Ω → Submodule F (Fin d → F)`
with dimension floor `g ≤ dim (K ω)` and truncation gap `h`, then branches adaptively on the
declared subspace `U`. Continuations are specified for ALL subspaces `U`, including incorrect
declarations reached along signed expansions (Referee `P3-6`). -/
inductive AdaptKernelTree (Ω F : Type*) [Field F] [Fintype F] [DecidableEq F] : ℕ → Type _ where
  | leaf {L : ℕ} (val : Ω → ℝ) : AdaptKernelTree Ω F L
  | query {L : ℕ} (d g h : ℕ) (K : Ω → Submodule F (Fin d → F))
      (hdim : ∀ ω, g ≤ Module.finrank F (K ω))
      (child : Submodule F (Fin d → F) → AdaptKernelTree Ω F L) :
      AdaptKernelTree Ω F (L + 1)

/-- Exact evaluation of an `AdaptKernelTree` following the true kernel `K ω` at each node. -/
def AdaptKernelTree.evalExact {Ω F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    {L : ℕ} → AdaptKernelTree Ω F L → Ω → ℝ
  | _, .leaf val, ω => val ω
  | _, .query _ _ _ K _ child, ω => (child (K ω)).evalExact ω

/-- Signed-kernel simulated evaluation of an `AdaptKernelTree`, replacing `[U = K ω]` at every
query node by the truncated signed weight `W_U(K ω)` of `66X (4)`. -/
noncomputable def AdaptKernelTree.evalSim {Ω F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    {L : ℕ} → AdaptKernelTree Ω F L → Ω → ℝ
  | _, .leaf val, ω => val ω
  | _, .query d g h K _ child, ω => by
      classical
      exact ∑ U ∈ (allSubspaces F (Fin d → F)).filter
          (fun U : Submodule F (Fin d → F) => g ≤ Module.finrank F U ∧ Module.finrank F U < g + h),
        ∑ V ∈ (allSubspaces F (Fin d → F)).filter
          (fun V : Submodule F (Fin d → F) => U ≤ V ∧ Module.finrank F V < g + h),
          (mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ) *
            (if V ≤ K ω then 1 else 0) * (child U).evalSim ω

/-- Total expanded absolute leaf mass of an `AdaptKernelTree` under measure `μ` on event `E_ev`. -/
noncomputable def AdaptKernelTree.expandedAbsMass {Ω F : Type*} [Fintype Ω]
    [Field F] [Fintype F] [DecidableEq F] (μ : Ω → ℝ) :
    {L : ℕ} → AdaptKernelTree Ω F L → (Ω → Prop) → ℝ
  | _, .leaf _, E_ev => by
      classical
      exact ∑ ω : Ω, μ ω * ind E_ev ω
  | _, .query d g h K _ child, E_ev => by
      classical
      exact ∑ U ∈ (allSubspaces F (Fin d → F)).filter
          (fun U : Submodule F (Fin d → F) => g ≤ Module.finrank F U ∧ Module.finrank F U < g + h),
        ∑ V ∈ (allSubspaces F (Fin d → F)).filter
          (fun V : Submodule F (Fin d → F) => U ≤ V ∧ Module.finrank F V < g + h),
          |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| *
            (child U).expandedAbsMass μ (fun ω => E_ev ω ∧ V ≤ K ω)

/-- Boundedness of all leaf values in `[-1, 1]` (e.g. Boolean `{0, 1}` or `±1` predicates). -/
def AdaptKernelTree.LeavesBounded {Ω F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    {L : ℕ} → AdaptKernelTree Ω F L → Prop
  | _, .leaf val => ∀ ω, |val ω| ≤ 1
  | _, .query _ _ _ _ _ child => ∀ U, (child U).LeavesBounded

lemma AdaptKernelTree.abs_evalExact_le_one {Ω F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    {L : ℕ} → (T : AdaptKernelTree Ω F L) → T.LeavesBounded → ∀ ω, |T.evalExact ω| ≤ 1
  | _, .leaf _, hb, ω => hb ω
  | _, .query _ _ _ K _ child, hb, ω => (child (K ω)).abs_evalExact_le_one (hb (K ω)) ω

/-- Short subspace-containment hypothesis `66X (3)` quantified along EVERY positive reached event
`E_ev ∩ [V ≤ K]` of the signed expansion, including branches on incorrect declarations `U ≠ K`
and negative Möbius terms (explicitly capturing Referee `P3-6`). -/
def AdaptKernelTree.SatisfiesKernelBounds {Ω F : Type*} [Fintype Ω]
    [Field F] [Fintype F] [DecidableEq F] (μ : Ω → ℝ) (M ξ : ℝ) :
    {L : ℕ} → AdaptKernelTree Ω F L → (Ω → Prop) → Prop
  | _, .leaf _, _ => True
  | _, .query d g h K _ child, E_ev => by
      classical
      exact
        (∑ U ∈ (allSubspaces F (Fin d → F)).filter
            (fun U : Submodule F (Fin d → F) => g ≤ Module.finrank F U ∧ Module.finrank F U < g + h),
          ∑ V ∈ (allSubspaces F (Fin d → F)).filter
            (fun V : Submodule F (Fin d → F) => U ≤ V ∧ Module.finrank F V < g + h),
            |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| *
              (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω) ≤
          M * (∑ ω : Ω, μ ω * ind E_ev ω)) ∧
        (∑ ω : Ω, μ ω * ind E_ev ω *
          (∑ U ∈ allSubspaces F (Fin d → F),
            |truncKernelWeight g h U (K ω) - (if U = K ω then 1 else 0)|) ≤
          ξ * (∑ ω : Ω, μ ω * ind E_ev ω)) ∧
        (∀ U ∈ (allSubspaces F (Fin d → F)).filter
            (fun U : Submodule F (Fin d → F) => g ≤ Module.finrank F U ∧ Module.finrank F U < g + h),
          ∀ V ∈ (allSubspaces F (Fin d → F)).filter
            (fun V : Submodule F (Fin d → F) => U ≤ V ∧ Module.finrank F V < g + h),
            (0 < ∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω) →
            (child U).SatisfiesKernelBounds μ M ξ (fun x => E_ev x ∧ V ≤ K x))

/-- **Adaptive depth-`L` kernel simulation telescope (`66X` Loop 2, Referee `P3-6`):**
for any depth-`L` adaptive kernel tree with `[-1, 1]`-bounded leaves satisfying the local expanded
mass bound `M ≥ 0` and local overflow error `ξ ≥ 0` on EVERY positive reached signed-expansion
event `F' = F ∩ [V ≤ K]`:
1. The `L¹` mean absolute simulation error satisfies
   `𝔼[1_F · |evalExact - evalSim|] ≤ ξ · (∑_{i < L} M^i) · Pr(F)`.
2. The total expanded absolute leaf mass satisfies
   `expandedAbsMass μ T F ≤ M^L · Pr(F)` (for `M ≥ 1`, accounting for early-stopping leaves). -/
theorem adaptive_kernel_telescope {Ω F : Type*} [Fintype Ω]
    [Field F] [Fintype F] [DecidableEq F]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (M ξ : ℝ) (hM1 : 1 ≤ M) (hξ : 0 ≤ ξ) :
    ∀ {L : ℕ} (T : AdaptKernelTree Ω F L) (E_ev : Ω → Prop),
      T.LeavesBounded → T.SatisfiesKernelBounds μ M ξ E_ev →
      (∑ ω : Ω, μ ω * ind E_ev ω * |T.evalExact ω - T.evalSim ω| ≤
         ξ * (∑ i ∈ Finset.range L, M ^ i) * (∑ ω : Ω, μ ω * ind E_ev ω)) ∧
      (T.expandedAbsMass μ E_ev ≤ M ^ L * (∑ ω : Ω, μ ω * ind E_ev ω)) := by
  classical
  have hM0 : 0 ≤ M := by linarith
  intro L T
  induction T with
  | @leaf L val =>
    intro E_ev _ _
    have hPr0 : 0 ≤ ∑ ω : Ω, μ ω * ind E_ev ω :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (ind_nonneg E_ev ω)
    constructor
    · simp only [AdaptKernelTree.evalExact, AdaptKernelTree.evalSim, sub_self, abs_zero, mul_zero,
        Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg hξ (Finset.sum_nonneg fun _ _ => pow_nonneg hM0 _)) hPr0
    · simp only [AdaptKernelTree.expandedAbsMass]
      have h1M : 1 ≤ M ^ L := one_le_pow₀ hM1
      nlinarith
  | @query L d g h K hdim child ih =>
    intro E_ev hbd hsat
    rcases hsat with ⟨hL1_step, hov_step, hrec⟩
    let Uset := (allSubspaces F (Fin d → F)).filter
      (fun U : Submodule F (Fin d → F) => g ≤ Module.finrank F U ∧ Module.finrank F U < g + h)
    let Vset := fun U : Submodule F (Fin d → F) =>
      (allSubspaces F (Fin d → F)).filter
        (fun V : Submodule F (Fin d → F) => U ≤ V ∧ Module.finrank F V < g + h)
    -- One-step hybrid: simulate ONLY the root query using `W_U(K ω)` while leaving children exact.
    let evalOne : Ω → ℝ := fun ω =>
      ∑ U ∈ Uset, ∑ V ∈ Vset U,
        (mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ) *
          (if V ≤ K ω then 1 else 0) * (child U).evalExact ω
    have hone_eq : ∀ ω : Ω, evalOne ω =
        ∑ U ∈ allSubspaces F (Fin d → F), truncKernelWeight g h U (K ω) * (child U).evalExact ω := by
      intro ω
      rw [show (∑ U ∈ allSubspaces F (Fin d → F), truncKernelWeight g h U (K ω) * (child U).evalExact ω) =
          ∑ U ∈ Uset, truncKernelWeight g h U (K ω) * (child U).evalExact ω from by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun U _ => ?_
            unfold truncKernelWeight
            split_ifs <;> simp]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hUcond : g ≤ Module.finrank F U ∧ Module.finrank F U < g + h := (Finset.mem_filter.1 hU).2
      unfold truncKernelWeight
      rw [ite_eq_left hUcond, Finset.sum_mul]
      have hVfilt :
          ∑ V ∈ (allSubspaces F (Fin d → F)).filter
              (fun V => U ≤ V ∧ V ≤ K ω ∧ Module.finrank F V < g + h),
            (mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ) *
              (child U).evalExact ω =
          ∑ V ∈ Vset U,
            (mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ) *
              (if V ≤ K ω then 1 else 0) * (child U).evalExact ω := by
        rw [Finset.sum_filter]
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun V _ => ?_
        by_cases h1 : U ≤ V ∧ Module.finrank F V < g + h <;> by_cases h2 : V ≤ K ω <;>
          simp [h1, h2]
      exact hVfilt.symm
    have hlocal_pt : ∀ ω : Ω,
        |(AdaptKernelTree.query d g h K hdim child).evalExact ω - evalOne ω| ≤
          ∑ U ∈ allSubspaces F (Fin d → F),
            |truncKernelWeight g h U (K ω) - (if U = K ω then 1 else 0)| := by
      intro ω
      have hex : (AdaptKernelTree.query d g h K hdim child).evalExact ω =
          ∑ U ∈ allSubspaces F (Fin d → F), (if U = K ω then (1 : ℝ) else 0) * (child U).evalExact ω := by
        rw [Finset.sum_eq_single (K ω)]
        · simp [AdaptKernelTree.evalExact]
        · intro U _ hne; simp [hne]
        · intro hmem; exact absurd (mem_allSubspaces (K ω)) hmem
      rw [hex, hone_eq, ← Finset.sum_sub_distrib]
      calc |∑ U ∈ allSubspaces F (Fin d → F),
              ((if U = K ω then 1 else 0) * (child U).evalExact ω -
                truncKernelWeight g h U (K ω) * (child U).evalExact ω)|
          ≤ ∑ U ∈ allSubspaces F (Fin d → F),
              |((if U = K ω then 1 else 0) - truncKernelWeight g h U (K ω)) * (child U).evalExact ω| := by
            calc _ ≤ ∑ U ∈ allSubspaces F (Fin d → F),
                    |(if U = K ω then 1 else 0) * (child U).evalExact ω -
                      truncKernelWeight g h U (K ω) * (child U).evalExact ω| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = _ := Finset.sum_congr rfl fun U _ => by congr 1; ring
        _ ≤ ∑ U ∈ allSubspaces F (Fin d → F),
              |truncKernelWeight g h U (K ω) - (if U = K ω then 1 else 0)| := by
            refine Finset.sum_le_sum fun U _ => ?_
            rw [abs_mul, abs_sub_comm]
            have h1 := (child U).abs_evalExact_le_one (hbd U) ω
            calc |truncKernelWeight g h U (K ω) - (if U = K ω then 1 else 0)| * |(child U).evalExact ω|
                ≤ |truncKernelWeight g h U (K ω) - (if U = K ω then 1 else 0)| * 1 :=
                  mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
              _ = |truncKernelWeight g h U (K ω) - (if U = K ω then 1 else 0)| := mul_one _
    have htail_pt : ∀ ω : Ω,
        |evalOne ω - (AdaptKernelTree.query d g h K hdim child).evalSim ω| ≤
          ∑ U ∈ Uset, ∑ V ∈ Vset U,
            |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| *
              (if V ≤ K ω then 1 else 0) * |(child U).evalExact ω - (child U).evalSim ω| := by
      intro ω
      have hsub : evalOne ω - (AdaptKernelTree.query d g h K hdim child).evalSim ω =
          ∑ U ∈ Uset, ∑ V ∈ Vset U,
            (mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ) *
              (if V ≤ K ω then 1 else 0) * ((child U).evalExact ω - (child U).evalSim ω) := by
        simp only [evalOne, AdaptKernelTree.evalSim, Uset, Vset, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => by ring
      rw [hsub]
      calc |∑ U ∈ Uset, ∑ V ∈ Vset U,
              (mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ) *
                (if V ≤ K ω then 1 else 0) * ((child U).evalExact ω - (child U).evalSim ω)|
          ≤ ∑ U ∈ Uset, |∑ V ∈ Vset U,
              (mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ) *
                (if V ≤ K ω then 1 else 0) * ((child U).evalExact ω - (child U).evalSim ω)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ U ∈ Uset, ∑ V ∈ Vset U,
              |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ) *
                (if V ≤ K ω then 1 else 0) * ((child U).evalExact ω - (child U).evalSim ω)| :=
            Finset.sum_le_sum fun U _ => Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
            refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
            have h01 : |(if V ≤ K ω then (1 : ℝ) else 0)| = if V ≤ K ω then 1 else 0 :=
              abs_of_nonneg (by split_ifs <;> norm_num)
            rw [abs_mul, abs_mul, h01]
    -- Helper: if a reached event `E_ev ∧ V ≤ K` has probability `0`, every nonnegative sum on it is `0`.
    have hzero_ev : ∀ (P : Ω → Prop) [DecidablePred P] (f : Ω → ℝ),
        (∀ ω, 0 ≤ f ω) →
        (∑ ω : Ω, μ ω * ind P ω = 0) →
        ∑ ω : Ω, μ ω * ind P ω * f ω = 0 := by
      intro P _ f _ hP0
      have hterm0 : ∀ ω ∈ (Finset.univ : Finset Ω), μ ω * ind P ω = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => mul_nonneg (hμ ω) (ind_nonneg P ω)).1 hP0
      exact Finset.sum_eq_zero fun ω hω => by rw [hterm0 ω hω, zero_mul]
    have hzero_mass : ∀ {L' : ℕ} (T' : AdaptKernelTree Ω F L') (P : Ω → Prop) [DecidablePred P],
        (∑ ω : Ω, μ ω * ind P ω = 0) → T'.expandedAbsMass μ P = 0 := by
      intro L' T'
      induction T' with
      | leaf _ =>
        intro P _ hP0
        simp only [AdaptKernelTree.expandedAbsMass]
        convert hP0 using 1
        refine Finset.sum_congr rfl fun ω _ => by rw [ind_congr_dec]
      | query d' g' h' K' _ child' ih' =>
        intro P _ hP0
        simp only [AdaptKernelTree.expandedAbsMass]
        refine Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun V _ => ?_
        have hsub0 : ∑ ω : Ω, μ ω * ind (fun x => P x ∧ V ≤ K' x) ω = 0 := by
          have hle : ∑ ω : Ω, μ ω * ind (fun x => P x ∧ V ≤ K' x) ω ≤
              ∑ ω : Ω, μ ω * ind P ω := by
            refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ ω)
            unfold ind; by_cases hP : P ω <;> by_cases hV : V ≤ K' ω <;> simp [hP, hV]
          have hge : 0 ≤ ∑ ω : Ω, μ ω * ind (fun x => P x ∧ V ≤ K' x) ω :=
            Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (ind_nonneg _ ω)
          linarith
        rw [ih' U (fun x => P x ∧ V ≤ K' x) hsub0, mul_zero]
    constructor
    · -- Part 1: `L¹` mean absolute error telescoping.
      have htail_sum :
          ∑ ω : Ω, μ ω * ind E_ev ω *
            |evalOne ω - (AdaptKernelTree.query d g h K hdim child).evalSim ω| ≤
          ξ * (∑ i ∈ Finset.range L, M ^ i) * M * (∑ ω : Ω, μ ω * ind E_ev ω) := by
        calc ∑ ω : Ω, μ ω * ind E_ev ω *
                |evalOne ω - (AdaptKernelTree.query d g h K hdim child).evalSim ω|
            ≤ ∑ ω : Ω, μ ω * ind E_ev ω *
                (∑ U ∈ Uset, ∑ V ∈ Vset U,
                  |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| *
                    (if V ≤ K ω then 1 else 0) * |(child U).evalExact ω - (child U).evalSim ω|) :=
              Finset.sum_le_sum fun ω _ =>
                mul_le_mul_of_nonneg_left (htail_pt ω) (mul_nonneg (hμ ω) (ind_nonneg E_ev ω))
          _ = ∑ U ∈ Uset, ∑ V ∈ Vset U,
                |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| *
                  (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω *
                    |(child U).evalExact ω - (child U).evalSim ω|) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun U _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun V _ => ?_
              refine Finset.sum_congr rfl fun ω _ => ?_
              unfold ind
              by_cases hE : E_ev ω <;> by_cases hV : V ≤ K ω
              · simp [hE, hV]; ring
              · simp [hE, hV]
              · simp [hE, hV]
              · simp [hE, hV]
          _ ≤ ∑ U ∈ Uset, ∑ V ∈ Vset U,
                |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| *
                  (ξ * (∑ i ∈ Finset.range L, M ^ i) *
                    (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω)) := by
              refine Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun V hV => ?_
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hPr0 : 0 ≤ ∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω :=
                Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (ind_nonneg _ ω)
              by_cases hpos : 0 < ∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω
              · convert (ih U (fun x => E_ev x ∧ V ≤ K x) (hbd U) (hrec U hU V hV hpos)).1 using 1
                · refine Finset.sum_congr rfl fun ω _ => by rw [ind_congr_dec]
                · congr 1; refine Finset.sum_congr rfl fun ω _ => by rw [ind_congr_dec]
              · have hz : ∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω = 0 := by linarith
                rw [hzero_ev (fun x => E_ev x ∧ V ≤ K x) _ (fun _ => abs_nonneg _) hz, hz, mul_zero]
          _ = ξ * (∑ i ∈ Finset.range L, M ^ i) *
                (∑ U ∈ Uset, ∑ V ∈ Vset U,
                  |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| *
                    (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω)) := by
              conv_rhs => rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun U _ => ?_
              conv_rhs => rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun V _ => by ring
          _ ≤ ξ * (∑ i ∈ Finset.range L, M ^ i) * (M * (∑ ω : Ω, μ ω * ind E_ev ω)) :=
              mul_le_mul_of_nonneg_left hL1_step
                (mul_nonneg hξ (Finset.sum_nonneg fun _ _ => pow_nonneg hM0 _))
          _ = ξ * (∑ i ∈ Finset.range L, M ^ i) * M * (∑ ω : Ω, μ ω * ind E_ev ω) := by ring
      have hgeom : ∑ i ∈ Finset.range (L + 1), M ^ i = 1 + (∑ i ∈ Finset.range L, M ^ i) * M := by
        rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.sum_mul]
        congr 1
      calc ∑ ω : Ω, μ ω * ind E_ev ω *
              |(AdaptKernelTree.query d g h K hdim child).evalExact ω -
                (AdaptKernelTree.query d g h K hdim child).evalSim ω|
          ≤ ∑ ω : Ω, μ ω * ind E_ev ω *
              (|(AdaptKernelTree.query d g h K hdim child).evalExact ω - evalOne ω| +
                |evalOne ω - (AdaptKernelTree.query d g h K hdim child).evalSim ω|) := by
            refine Finset.sum_le_sum fun ω _ =>
              mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (mul_nonneg (hμ ω) (ind_nonneg E_ev ω))
        _ = (∑ ω : Ω, μ ω * ind E_ev ω *
              |(AdaptKernelTree.query d g h K hdim child).evalExact ω - evalOne ω|) +
            (∑ ω : Ω, μ ω * ind E_ev ω *
              |evalOne ω - (AdaptKernelTree.query d g h K hdim child).evalSim ω|) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ ≤ ξ * (∑ ω : Ω, μ ω * ind E_ev ω) +
              ξ * (∑ i ∈ Finset.range L, M ^ i) * M * (∑ ω : Ω, μ ω * ind E_ev ω) := by
            have hloc : ∑ ω : Ω, μ ω * ind E_ev ω *
                |(AdaptKernelTree.query d g h K hdim child).evalExact ω - evalOne ω| ≤
                ξ * (∑ ω : Ω, μ ω * ind E_ev ω) :=
              le_trans (Finset.sum_le_sum fun ω _ =>
                mul_le_mul_of_nonneg_left (hlocal_pt ω) (mul_nonneg (hμ ω) (ind_nonneg E_ev ω))) hov_step
            linarith
        _ = ξ * (∑ i ∈ Finset.range (L + 1), M ^ i) * (∑ ω : Ω, μ ω * ind E_ev ω) := by
            rw [hgeom]; ring
    · -- Part 2: total expanded absolute leaf mass `≤ M^{L+1} Pr(F)`.
      simp only [AdaptKernelTree.expandedAbsMass]
      calc ∑ U ∈ Uset, ∑ V ∈ Vset U,
              |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| *
                (child U).expandedAbsMass μ (fun x => E_ev x ∧ V ≤ K x)
          ≤ ∑ U ∈ Uset, ∑ V ∈ Vset U,
              |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| *
                (M ^ L * (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω)) := by
            refine Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun V hV => ?_
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hPr0 : 0 ≤ ∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω :=
              Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (ind_nonneg _ ω)
            by_cases hpos : 0 < ∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω
            · convert (ih U (fun x => E_ev x ∧ V ≤ K x) (hbd U) (hrec U hU V hV hpos)).2 using 1
              congr 1; refine Finset.sum_congr rfl fun ω _ => by rw [ind_congr_dec]
            · have hz : ∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω = 0 := by linarith
              rw [hzero_mass (child U) (fun x => E_ev x ∧ V ≤ K x) hz, hz, mul_zero]
        _ = M ^ L * ∑ U ∈ Uset, ∑ V ∈ Vset U,
              |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| *
                (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun V _ => by ring
        _ ≤ M ^ L * (M * (∑ ω : Ω, μ ω * ind E_ev ω)) :=
            mul_le_mul_of_nonneg_left hL1_step (pow_nonneg hM0 L)
        _ = M ^ (L + 1) * (∑ ω : Ω, μ ω * ind E_ev ω) := by rw [pow_succ]; ring

/-- Bridge from `66X (3)` (`A_{g+e}(F) ≤ 8 p^{-(g+e)e}` for `0 ≤ e < h`) to the local
`M = 128` expanded-mass hypothesis of `adaptive_kernel_telescope`. -/
theorem local_expanded_mass_le_128 {Ω F : Type*} [Fintype Ω] [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (g h : ℕ) (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (E_ev : Ω → Prop) [DecidablePred E_ev]
    (K : Ω → Submodule F (Fin d → F))
    (hA : ∀ e < h,
      ∑ V ∈ (allSubspaces F (Fin d → F)).filter
          (fun V : Submodule F (Fin d → F) => Module.finrank F V = g + e),
        (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω) ≤
      8 * ((Fintype.card F : ℝ) ^ ((g + e) * e))⁻¹ * (∑ ω : Ω, μ ω * ind E_ev ω)) :
    ∑ U ∈ (allSubspaces F (Fin d → F)).filter
        (fun U : Submodule F (Fin d → F) => g ≤ Module.finrank F U ∧ Module.finrank F U < g + h),
      ∑ V ∈ (allSubspaces F (Fin d → F)).filter
        (fun V : Submodule F (Fin d → F) => U ≤ V ∧ Module.finrank F V < g + h),
        |(mobiusCoeff (Fintype.card F) (Module.finrank F V - Module.finrank F U) : ℝ)| *
          (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω) ≤
      128 * (∑ ω : Ω, μ ω * ind E_ev ω) := by
  classical
  set p := Fintype.card F
  have hp2 : 2 ≤ p := Fintype.one_lt_card
  set pE : ℝ := ∑ ω : Ω, μ ω * ind E_ev ω
  have hpE_nonneg : 0 ≤ pE :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (ind_nonneg E_ev ω)
  have hsum_swap :
      ∑ U ∈ (allSubspaces F (Fin d → F)).filter
          (fun U : Submodule F (Fin d → F) => g ≤ Module.finrank F U ∧ Module.finrank F U < g + h),
        ∑ V ∈ (allSubspaces F (Fin d → F)).filter
          (fun V : Submodule F (Fin d → F) => U ≤ V ∧ Module.finrank F V < g + h),
          |(mobiusCoeff p (Module.finrank F V - Module.finrank F U) : ℝ)| *
            (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω) =
      ∑ e ∈ Finset.range h,
        (∑ V ∈ (allSubspaces F (Fin d → F)).filter
            (fun V : Submodule F (Fin d → F) => Module.finrank F V = g + e),
          (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω)) * colWeight p g e := by
    have h1 :
        ∑ U ∈ (allSubspaces F (Fin d → F)).filter
            (fun U : Submodule F (Fin d → F) => g ≤ Module.finrank F U ∧ Module.finrank F U < g + h),
          ∑ V ∈ (allSubspaces F (Fin d → F)).filter
            (fun V : Submodule F (Fin d → F) => U ≤ V ∧ Module.finrank F V < g + h),
            |(mobiusCoeff p (Module.finrank F V - Module.finrank F U) : ℝ)| *
              (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω) =
        ∑ V ∈ (allSubspaces F (Fin d → F)).filter
            (fun V : Submodule F (Fin d → F) => g ≤ Module.finrank F V ∧ Module.finrank F V < g + h),
          (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω) *
            colWeight p g (Module.finrank F V - g) := by
      calc _ = ∑ U ∈ allSubspaces F (Fin d → F), ∑ V ∈ allSubspaces F (Fin d → F),
              if (g ≤ Module.finrank F U ∧ U ≤ V ∧ Module.finrank F V < g + h) then
                |(mobiusCoeff p (Module.finrank F V - Module.finrank F U) : ℝ)| *
                  (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω) else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun U _ => ?_
              by_cases hU : g ≤ Module.finrank F U ∧ Module.finrank F U < g + h
              · rw [ite_eq_left hU, Finset.sum_filter]
                refine Finset.sum_congr rfl fun V _ => ?_
                by_cases hV : U ≤ V ∧ Module.finrank F V < g + h
                · rw [ite_eq_left hV, ite_eq_left ⟨hU.1, hV⟩]
                · rw [ite_eq_right hV, ite_eq_right (fun hc => hV hc.2)]
              · rw [ite_eq_right hU]
                refine (Finset.sum_eq_zero fun V _ => ?_).symm
                have hnot : ¬ (g ≤ Module.finrank F U ∧ U ≤ V ∧ Module.finrank F V < g + h) := by
                  rintro ⟨hgU, hUV, hVlt⟩
                  exact hU ⟨hgU, lt_of_le_of_lt (Submodule.finrank_mono hUV) hVlt⟩
                rw [ite_eq_right hnot]
        _ = ∑ V ∈ allSubspaces F (Fin d → F), ∑ U ∈ allSubspaces F (Fin d → F),
              if (g ≤ Module.finrank F U ∧ U ≤ V ∧ Module.finrank F V < g + h) then
                |(mobiusCoeff p (Module.finrank F V - Module.finrank F U) : ℝ)| *
                  (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω) else 0 := Finset.sum_comm
        _ = ∑ V ∈ (allSubspaces F (Fin d → F)).filter
              (fun V : Submodule F (Fin d → F) => g ≤ Module.finrank F V ∧ Module.finrank F V < g + h),
              (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω) *
                colWeight p g (Module.finrank F V - g) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun V _ => ?_
              by_cases hV : g ≤ Module.finrank F V ∧ Module.finrank F V < g + h
              · rw [ite_eq_left hV]
                have hinner : ∑ U ∈ allSubspaces F (Fin d → F),
                    (if g ≤ Module.finrank F U ∧ U ≤ V ∧ Module.finrank F V < g + h then
                      |(mobiusCoeff p (Module.finrank F V - Module.finrank F U) : ℝ)| *
                        (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω) else 0) =
                    (∑ U ∈ (allSubspaces F (Fin d → F)).filter
                        (fun U : Submodule F (Fin d → F) => U ≤ V ∧ g ≤ Module.finrank F U),
                      |(mobiusCoeff p (Module.finrank F V - Module.finrank F U) : ℝ)|) *
                      (∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω) := by
                  rw [Finset.sum_mul, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun U _ => ?_
                  by_cases hU : U ≤ V ∧ g ≤ Module.finrank F U
                  · rw [ite_eq_left ⟨hU.2, hU.1, hV.2⟩, ite_eq_left hU]
                  · rw [ite_eq_right (fun hc => hU ⟨hc.2.1, hc.1⟩), ite_eq_right hU]
                rw [hinner, sum_abs_mobius_subspaces_eq_colWeight g (Module.finrank F V - g) V
                  (by omega), mul_comm]
              · rw [ite_eq_right hV]
                refine Finset.sum_eq_zero fun U _ => ?_
                have hnot : ¬ (g ≤ Module.finrank F U ∧ U ≤ V ∧ Module.finrank F V < g + h) := by
                  rintro ⟨hgU, hUV, hVlt⟩
                  exact hV ⟨le_trans hgU (Submodule.finrank_mono hUV), hVlt⟩
                rw [ite_eq_right hnot]
    rw [h1, ← Finset.sum_fiberwise_of_maps_to
      (g := fun V : Submodule F (Fin d → F) => Module.finrank F V - g)
      (t := Finset.range h)
      (fun V hV => by rcases (Finset.mem_filter.1 hV).2 with ⟨h1, h2⟩; rw [Finset.mem_range]; omega)]
    refine Finset.sum_congr rfl fun e he => ?_
    have heh : e < h := Finset.mem_range.1 he
    have hfib : ((allSubspaces F (Fin d → F)).filter
        (fun V : Submodule F (Fin d → F) => g ≤ Module.finrank F V ∧ Module.finrank F V < g + h)).filter
        (fun V : Submodule F (Fin d → F) => Module.finrank F V - g = e) =
        (allSubspaces F (Fin d → F)).filter
          (fun V : Submodule F (Fin d → F) => Module.finrank F V = g + e) := by
      ext V; simp only [Finset.mem_filter, and_assoc]
      refine and_congr_right fun _ => ?_; omega
    rw [hfib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun V hV => by
      rw [(Finset.mem_filter.1 hV).2, Nat.add_sub_cancel_left]
  rw [hsum_swap]
  have h128 := expanded_l1_mass_le_128 hp2 g h (fun e => 8 * ((p : ℝ) ^ ((g + e) * e))⁻¹)
    (fun _ _ => le_rfl)
  calc ∑ e ∈ Finset.range h,
          (∑ V ∈ (allSubspaces F (Fin d → F)).filter
              (fun V : Submodule F (Fin d → F) => Module.finrank F V = g + e),
            ∑ ω : Ω, μ ω * ind (fun x => E_ev x ∧ V ≤ K x) ω) * colWeight p g e
      ≤ ∑ e ∈ Finset.range h, (8 * ((p : ℝ) ^ ((g + e) * e))⁻¹ * pE) * colWeight p g e := by
        refine Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (hA e (Finset.mem_range.1 he)) ?_
        unfold colWeight; exact Finset.sum_nonneg fun _ _ => by positivity
    _ = (∑ e ∈ Finset.range h, 8 * ((p : ℝ) ^ ((g + e) * e))⁻¹ * colWeight p g e) * pE := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => by ring
    _ ≤ 128 * pE := mul_le_mul_of_nonneg_right h128 hpE_nonneg

/-! ### §7b Self-contained pure-system inner-product correlation bound (`66X` Loop 3) -/

/-- Additive complex character `e_p(x) = exp(2π i x / p)` on `ZMod p`. -/
noncomputable def eMod (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp ((2 * Real.pi * (x.val : ℝ) / (p : ℝ) : ℝ) * Complex.I)

lemma norm_eMod (p : ℕ) (x : ZMod p) : ‖eMod p x‖ = 1 := by
  unfold eMod
  exact Complex.norm_exp_ofReal_mul_I _

lemma eMod_zero (p : ℕ) [NeZero p] : eMod p 0 = 1 := by
  unfold eMod; simp

lemma eMod_add (p : ℕ) [NeZero p] (x y : ZMod p) :
    eMod p (x + y) = eMod p x * eMod p y := by
  unfold eMod
  rw [← Complex.exp_add]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (NeZero.pos p)
  have hval : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ) -
      (p : ℤ) * (((x.val + y.val) / p : ℕ) : ℤ) := by
    have hmod : (x + y).val = (x.val + y.val) % p := ZMod.val_add x y
    have hdiv := Nat.div_add_mod (x.val + y.val) p
    omega
  set q : ℤ := -(((x.val + y.val) / p : ℕ) : ℤ)
  have hdiff : ((2 * Real.pi * ((x + y).val : ℝ) / (p : ℝ) : ℝ) * Complex.I) =
      ((2 * Real.pi * (x.val : ℝ) / (p : ℝ) : ℝ) * Complex.I +
        (2 * Real.pi * (y.val : ℝ) / (p : ℝ) : ℝ) * Complex.I) +
      (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have hvalZ : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ) + q * (p : ℤ) := by
      rw [hval]; dsimp [q]; ring
    have hvalC : ((x + y).val : ℂ) = (x.val : ℂ) + (y.val : ℂ) + (q : ℂ) * (p : ℂ) := by
      exact_mod_cast hvalZ
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    push_cast
    rw [hvalC]
    field_simp [hpC]
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma sum_eMod_mul (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) :
    ∑ a : ZMod p, eMod p (a * x) = if x = 0 then (p : ℂ) else 0 := by
  have hp_prime : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, eMod_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, ↓reduceIte]
  · rw [ite_eq_right hx]
    have hshift : ∑ a : ZMod p, eMod p ((a + x⁻¹) * x) = ∑ a : ZMod p, eMod p (a * x) :=
      Fintype.sum_equiv (Equiv.addRight x⁻¹) _ _ (fun _ => rfl)
    have hstep : ∀ a : ZMod p, eMod p ((a + x⁻¹) * x) = eMod p 1 * eMod p (a * x) := by
      intro a
      rw [add_mul, inv_mul_cancel₀ hx, eMod_add, mul_comm]
    simp_rw [hstep, ← Finset.mul_sum] at hshift
    have hne1 : eMod p 1 ≠ 1 := by
      unfold eMod
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
      rw [hval1] at hn
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp_prime.pos
      have hre : (2 * Real.pi / (p : ℝ)) = (n : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hn
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul,
          Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
          Nat.cast_one] at him
        linarith
      have hnp : (n : ℝ) * (p : ℝ) = 1 := by
        have h2' : (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) * (p : ℝ) :=
          (div_eq_iff hp_pos.ne').1 hre
        nlinarith [Real.pi_pos]
      have hnpZ : n * (p : ℤ) = 1 := by exact_mod_cast hnp
      have hp2 : 2 ≤ p := hp_prime.two_le
      have : (p : ℤ) ∣ 1 := ⟨n, by linarith⟩
      have hp1 : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) this
      omega
    have hzero : (eMod p 1 - 1) * (∑ a : ZMod p, eMod p (a * x)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.1 hzero).resolve_left (sub_ne_zero.2 hne1)

/-- Single-pair `2 × 2` inner-product phase bound (`66X` Loop 3):
`‖∑_{u, z ∈ 𝔽₂} (-1)^{uz} α(u) β(z)‖ ≤ 2 √2` for any unit-modulus phases `α, β : 𝔽₂ → ℂ`. -/
lemma pair_phase_inner_prod_le (α β : ZMod 2 → ℂ)
    (hα : ∀ b, ‖α b‖ = 1) (hβ : ∀ b, ‖β b‖ = 1) :
    ‖∑ u : ZMod 2, ∑ z : ZMod 2, ((-1 : ℂ) ^ (u * z).val) * α u * β z‖ ≤ 2 * Real.sqrt 2 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum : ∑ u : ZMod 2, ∑ z : ZMod 2, ((-1 : ℂ) ^ (u * z).val) * α u * β z =
      α 0 * (β 0 + β 1) + α 1 * (β 0 - β 1) := by
    rw [huniv]
    simp only [Finset.sum_pair (show (0 : ZMod 2) ≠ 1 by decide), mul_zero, mul_one,
      show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl, pow_zero, pow_one]
    ring
  rw [hsum]
  have hpar : ‖β 0 + β 1‖ ^ 2 + ‖β 0 - β 1‖ ^ 2 = 2 * (‖β 0‖ ^ 2 + ‖β 1‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have hpar4 : ‖β 0 + β 1‖ ^ 2 + ‖β 0 - β 1‖ ^ 2 = 4 := by
    rw [hpar, hβ 0, hβ 1]; norm_num
  have htri : ‖α 0 * (β 0 + β 1) + α 1 * (β 0 - β 1)‖ ≤ ‖β 0 + β 1‖ + ‖β 0 - β 1‖ := by
    calc ‖α 0 * (β 0 + β 1) + α 1 * (β 0 - β 1)‖
        ≤ ‖α 0 * (β 0 + β 1)‖ + ‖α 1 * (β 0 - β 1)‖ := norm_add_le _ _
      _ = ‖α 0‖ * ‖β 0 + β 1‖ + ‖α 1‖ * ‖β 0 - β 1‖ := by rw [norm_mul, norm_mul]
      _ = ‖β 0 + β 1‖ + ‖β 0 - β 1‖ := by rw [hα 0, hα 1, one_mul, one_mul]
  have hsq : ‖α 0 * (β 0 + β 1) + α 1 * (β 0 - β 1)‖ ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
    have h1 : (‖β 0 + β 1‖ + ‖β 0 - β 1‖) ^ 2 ≤ 2 * (‖β 0 + β 1‖ ^ 2 + ‖β 0 - β 1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖β 0 + β 1‖ - ‖β 0 - β 1‖)]
    have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    nlinarith [norm_nonneg (α 0 * (β 0 + β 1) + α 1 * (β 0 - β 1))]
  nlinarith [norm_nonneg (α 0 * (β 0 + β 1) + α 1 * (β 0 - β 1)),
    Real.sqrt_nonneg 2, hsq]

/-- Product over `m` inner-product pairs:
`‖∑_{u, z ∈ 𝔽₂^m} (-1)^{∑ u_j z_j} ∏_j α_j(u_j) β_j(z_j)‖ ≤ (2 √2)^m`. -/
lemma product_phase_inner_prod_le :
    ∀ (m : ℕ) (α β : Fin m → ZMod 2 → ℂ),
      (∀ j b, ‖α j b‖ = 1) → (∀ j b, ‖β j b‖ = 1) →
      ‖∑ u : Fin m → ZMod 2, ∑ z : Fin m → ZMod 2,
        ((-1 : ℂ) ^ (∑ j : Fin m, (u j * z j).val)) *
          (∏ j : Fin m, α j (u j)) * (∏ j : Fin m, β j (z j))‖ ≤
        (2 * Real.sqrt 2) ^ m
  | 0, _, _, _, _ => by simp
  | m + 1, α, β, hα, hβ => by
    let hsplit : (Fin (m + 1) → ZMod 2) ≃ (Fin m → ZMod 2) × ZMod 2 :=
      { toFun := fun v => (fun i => v i.castSucc, v (Fin.last m))
        invFun := fun q => Fin.snoc q.1 q.2
        left_inv := fun v => by
          funext i; refine Fin.lastCases (by simp [Fin.snoc]) (fun j => by simp [Fin.snoc]) i
        right_inv := fun ⟨v, w⟩ => by ext i <;> simp [Fin.snoc] }
    have hfact :
        ∑ u : Fin (m + 1) → ZMod 2, ∑ z : Fin (m + 1) → ZMod 2,
          ((-1 : ℂ) ^ (∑ j : Fin (m + 1), (u j * z j).val)) *
            (∏ j : Fin (m + 1), α j (u j)) * (∏ j : Fin (m + 1), β j (z j)) =
        (∑ u : Fin m → ZMod 2, ∑ z : Fin m → ZMod 2,
          ((-1 : ℂ) ^ (∑ j : Fin m, (u j * z j).val)) *
            (∏ j : Fin m, α j.castSucc (u j)) * (∏ j : Fin m, β j.castSucc (z j))) *
        (∑ u₀ : ZMod 2, ∑ z₀ : ZMod 2,
          ((-1 : ℂ) ^ (u₀ * z₀).val) * α (Fin.last m) u₀ * β (Fin.last m) z₀) := by
      rw [Fintype.sum_equiv hsplit _
        (fun pu => ∑ z : Fin (m + 1) → ZMod 2,
          ((-1 : ℂ) ^ (∑ j : Fin (m + 1), ((Fin.snoc (α := fun _ => ZMod 2) pu.1 pu.2) j * z j).val)) *
            (∏ j : Fin (m + 1), α j ((Fin.snoc (α := fun _ => ZMod 2) pu.1 pu.2) j)) *
            (∏ j : Fin (m + 1), β j (z j)))
        (fun u => by
          have : hsplit.symm (hsplit u) = u := hsplit.symm_apply_apply u
          dsimp [hsplit] at this ⊢; simp [this])]
      have hinner : ∀ pu : (Fin m → ZMod 2) × ZMod 2,
          ∑ z : Fin (m + 1) → ZMod 2,
            ((-1 : ℂ) ^ (∑ j : Fin (m + 1), ((Fin.snoc (α := fun _ => ZMod 2) pu.1 pu.2) j * z j).val)) *
              (∏ j : Fin (m + 1), α j ((Fin.snoc (α := fun _ => ZMod 2) pu.1 pu.2) j)) *
              (∏ j : Fin (m + 1), β j (z j)) =
          ∑ pz : (Fin m → ZMod 2) × ZMod 2,
            ((-1 : ℂ) ^ (∑ j : Fin (m + 1),
              ((Fin.snoc (α := fun _ => ZMod 2) pu.1 pu.2) j *
                (Fin.snoc (α := fun _ => ZMod 2) pz.1 pz.2) j).val)) *
              (∏ j : Fin (m + 1), α j ((Fin.snoc (α := fun _ => ZMod 2) pu.1 pu.2) j)) *
              (∏ j : Fin (m + 1), β j ((Fin.snoc (α := fun _ => ZMod 2) pz.1 pz.2) j)) := by
        intro pu
        exact Fintype.sum_equiv hsplit _ _ (fun z => by
          have : hsplit.symm (hsplit z) = z := hsplit.symm_apply_apply z
          dsimp [hsplit] at this ⊢; simp [this])
      simp_rw [hinner, Fintype.sum_prod_type, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, pow_add]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.sum_congr rfl fun u₀ _ => ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z₀ _ => by ring
    rw [hfact, norm_mul, pow_succ]
    exact mul_le_mul
      (product_phase_inner_prod_le m (fun j => α j.castSucc) (fun j => β j.castSucc)
        (fun j b => hα j.castSucc b) (fun j b => hβ j.castSucc b))
      (pair_phase_inner_prod_le (α (Fin.last m)) (β (Fin.last m))
        (hα (Fin.last m)) (hβ (Fin.last m)))
      (norm_nonneg _) (by positivity)

/-- **Self-contained pure-system inner-product correlation bound (`66X` Loop 3):**
over ANY prime `p`, for `m` bit pairs `(u, z)` plus fair pad `e`, and ANY `k` affine modular
equations `c_e r · e + ∑_j (c_u r j · u_j + c_z r j · z_j) = b r` in `𝔽_p`, the uniform
correlation of `(-1)^{e + u·z}` with the conjunction indicator is at most `2^{-m/2} = (√2)^{-m}`,
**regardless of the number of equations `k`**. -/
theorem pure_system_inner_product_gap (p : ℕ) [Fact (Nat.Prime p)] (m k : ℕ)
    (c_e : Fin k → ZMod p) (c_u c_z : Fin k → Fin m → ZMod p) (b : Fin k → ZMod p) :
    let bitP : ZMod 2 → ZMod p := fun x => (x.val : ZMod p)
    let sys : ZMod 2 × (Fin m → ZMod 2) × (Fin m → ZMod 2) → Prop :=
      fun ⟨e, u, z⟩ => ∀ r : Fin k,
        c_e r * bitP e + (∑ j : Fin m, (c_u r j * bitP (u j) + c_z r j * bitP (z j))) = b r
    |(∑ e : ZMod 2, ∑ u : Fin m → ZMod 2, ∑ z : Fin m → ZMod 2,
        ((-1 : ℝ) ^ (e.val + ∑ j : Fin m, (u j * z j).val)) *
          ind sys (e, u, z)) / (2 * (4 : ℝ) ^ m)| ≤
      (Real.sqrt 2)⁻¹ ^ m := by
  classical
  intro bitP sys
  have hp_prime : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp_prime.pos
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
  -- Lift the real sum to `ℂ` via `Complex.norm_real`.
  let Rsum : ℝ := ∑ e : ZMod 2, ∑ u : Fin m → ZMod 2, ∑ z : Fin m → ZMod 2,
    ((-1 : ℝ) ^ (e.val + ∑ j : Fin m, (u j * z j).val)) * ind sys (e, u, z)
  have hC_ind : ∀ (e : ZMod 2) (u z : Fin m → ZMod 2),
      ((ind sys (e, u, z) : ℝ) : ℂ) =
        ((p : ℂ) ^ k)⁻¹ * ∑ lam : Fin k → ZMod p,
          eMod p (∑ r : Fin k, lam r *
            (c_e r * bitP e + (∑ j : Fin m, (c_u r j * bitP (u j) + c_z r j * bitP (z j))) - b r)) := by
    intro e u z
    let res : Fin k → ZMod p := fun r =>
      c_e r * bitP e + (∑ j : Fin m, (c_u r j * bitP (u j) + c_z r j * bitP (z j))) - b r
    have hprod_sum : ∑ lam : Fin k → ZMod p, eMod p (∑ r : Fin k, lam r * res r) =
        ∏ r : Fin k, ∑ a : ZMod p, eMod p (a * res r) := by
      have he_sum : ∀ lam : Fin k → ZMod p,
          eMod p (∑ r : Fin k, lam r * res r) = ∏ r : Fin k, eMod p (lam r * res r) := by
        intro lam
        have : ∀ (s : Finset (Fin k)),
            eMod p (∑ r ∈ s, lam r * res r) = ∏ r ∈ s, eMod p (lam r * res r) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [eMod_zero]
          | @insert r s hr ih => rw [Finset.sum_insert hr, Finset.prod_insert hr, eMod_add, ih]
        exact this Finset.univ
      simp_rw [he_sum]
      exact (Fintype.prod_sum fun r a => eMod p (a * res r)).symm
    rw [hprod_sum]
    simp_rw [sum_eMod_mul p]
    by_cases hsys : sys (e, u, z)
    · have hres0 : ∀ r : Fin k, res r = 0 := fun r => sub_eq_zero.2 (hsys r)
      have hprod_val : ∏ r : Fin k, (if res r = 0 then (p : ℂ) else 0) = (p : ℂ) ^ k := by
        simp [hres0]
      rw [hprod_val, inv_mul_cancel₀ (pow_ne_zero k (by exact_mod_cast hp_pos.ne'))]
      simp [ind, hsys]
    · have hex : ∃ r : Fin k, res r ≠ 0 := by
        by_contra hall; push Not at hall
        exact hsys (fun r => sub_eq_zero.1 (hall r))
      obtain ⟨r₀, hr₀⟩ := hex
      have hprod0 : ∏ r : Fin k, (if res r = 0 then (p : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [ite_eq_right hr₀])
      rw [hprod0, mul_zero]
      simp [ind, hsys]
  have hCsum : (Rsum : ℂ) = ((p : ℂ) ^ k)⁻¹ * ∑ lam : Fin k → ZMod p,
      (eMod p (-∑ r : Fin k, lam r * b r)) *
      (∑ e : ZMod 2, ((-1 : ℂ) ^ e.val) * eMod p ((∑ r : Fin k, lam r * c_e r) * bitP e)) *
      (∑ u : Fin m → ZMod 2, ∑ z : Fin m → ZMod 2,
        ((-1 : ℂ) ^ (∑ j : Fin m, (u j * z j).val)) *
          (∏ j : Fin m, eMod p ((∑ r : Fin k, lam r * c_u r j) * bitP (u j))) *
          (∏ j : Fin m, eMod p ((∑ r : Fin k, lam r * c_z r j) * bitP (z j)))) := by
    have hcast : (Rsum : ℂ) = ∑ e : ZMod 2, ∑ u : Fin m → ZMod 2, ∑ z : Fin m → ZMod 2,
        ((-1 : ℂ) ^ (e.val + ∑ j : Fin m, (u j * z j).val)) * ((ind sys (e, u, z) : ℝ) : ℂ) := by
      unfold Rsum; push_cast; rfl
    rw [hcast]
    simp_rw [hC_ind]
    have hpull : ∀ (e : ZMod 2) (u z : Fin m → ZMod 2),
        ((-1 : ℂ) ^ (e.val + ∑ j : Fin m, (u j * z j).val)) *
          (((p : ℂ) ^ k)⁻¹ * ∑ lam : Fin k → ZMod p,
            eMod p (∑ r : Fin k, lam r *
              (c_e r * bitP e + (∑ j : Fin m, (c_u r j * bitP (u j) + c_z r j * bitP (z j))) - b r))) =
        ((p : ℂ) ^ k)⁻¹ * ∑ lam : Fin k → ZMod p,
          (eMod p (-∑ r : Fin k, lam r * b r)) *
          (((-1 : ℂ) ^ e.val) * eMod p ((∑ r : Fin k, lam r * c_e r) * bitP e)) *
          (((-1 : ℂ) ^ (∑ j : Fin m, (u j * z j).val)) *
            (∏ j : Fin m, eMod p ((∑ r : Fin k, lam r * c_u r j) * bitP (u j))) *
            (∏ j : Fin m, eMod p ((∑ r : Fin k, lam r * c_z r j) * bitP (z j)))) := by
      intro e u z
      rw [← mul_assoc, mul_comm _ (((p : ℂ) ^ k)⁻¹), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun lam _ => ?_
      have he_prod : ∀ (f : Fin m → ZMod p),
          eMod p (∑ j : Fin m, f j) = ∏ j : Fin m, eMod p (f j) := by
        intro f
        have : ∀ (s : Finset (Fin m)), eMod p (∑ j ∈ s, f j) = ∏ j ∈ s, eMod p (f j) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [eMod_zero]
          | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, eMod_add, ih]
        exact this Finset.univ
      have harg : ∑ r : Fin k, lam r *
            (c_e r * bitP e + (∑ j : Fin m, (c_u r j * bitP (u j) + c_z r j * bitP (z j))) - b r) =
          (-∑ r : Fin k, lam r * b r) +
          ((∑ r : Fin k, lam r * c_e r) * bitP e) +
          (∑ j : Fin m, (∑ r : Fin k, lam r * c_u r j) * bitP (u j)) +
          (∑ j : Fin m, (∑ r : Fin k, lam r * c_z r j) * bitP (z j)) := by
        simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib,
          Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun r j => lam r * (c_u r j * bitP (u j)))]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun r j => lam r * (c_z r j * bitP (z j)))]
        have h1 : ∑ r : Fin k, lam r * (c_e r * bitP e) = ∑ r : Fin k, lam r * c_e r * bitP e :=
          Finset.sum_congr rfl fun r _ => by ring
        have h2 : ∑ j : Fin m, ∑ r : Fin k, lam r * (c_u r j * bitP (u j)) =
            ∑ j : Fin m, ∑ r : Fin k, lam r * c_u r j * bitP (u j) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
        have h3 : ∑ j : Fin m, ∑ r : Fin k, lam r * (c_z r j * bitP (z j)) =
            ∑ j : Fin m, ∑ r : Fin k, lam r * c_z r j * bitP (z j) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
        rw [h1, h2, h3]; abel
      rw [harg, eMod_add, eMod_add, eMod_add, he_prod, he_prod, pow_add]
      ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    -- Swap the 3 outer sums `(e, u, z)` inside the `lam` sum and factor each `lam`-summand.
    have hswap1 :
        ∀ (F_fn : ZMod 2 → (Fin m → ZMod 2) → (Fin m → ZMod 2) → (Fin k → ZMod p) → ℂ),
        ∑ e : ZMod 2, ∑ u : Fin m → ZMod 2, ∑ z : Fin m → ZMod 2, ∑ lam : Fin k → ZMod p,
          F_fn e u z lam =
        ∑ lam : Fin k → ZMod p, ∑ e : ZMod 2, ∑ u : Fin m → ZMod 2, ∑ z : Fin m → ZMod 2,
          F_fn e u z lam := by
      intro F_fn
      calc ∑ e, ∑ u, ∑ z, ∑ lam, F_fn e u z lam
          = ∑ e, ∑ u, ∑ lam, ∑ z, F_fn e u z lam := by
            refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ e, ∑ lam, ∑ u, ∑ z, F_fn e u z lam := by
            refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
        _ = ∑ lam, ∑ e, ∑ u, ∑ z, F_fn e u z lam := Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_congr rfl fun lam _ => ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
  -- Bound `‖(Rsum : ℂ)‖`!
  have hnorm_le : ‖(Rsum : ℂ)‖ ≤ 2 * (2 * Real.sqrt 2) ^ m := by
    rw [hCsum, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hsum_lam : ‖∑ lam : Fin k → ZMod p,
        (eMod p (-∑ r : Fin k, lam r * b r)) *
        (∑ e : ZMod 2, ((-1 : ℂ) ^ e.val) * eMod p ((∑ r : Fin k, lam r * c_e r) * bitP e)) *
        (∑ u : Fin m → ZMod 2, ∑ z : Fin m → ZMod 2,
          ((-1 : ℂ) ^ (∑ j : Fin m, (u j * z j).val)) *
            (∏ j : Fin m, eMod p ((∑ r : Fin k, lam r * c_u r j) * bitP (u j))) *
            (∏ j : Fin m, eMod p ((∑ r : Fin k, lam r * c_z r j) * bitP (z j))))‖ ≤
        ((p : ℝ) ^ k) * (2 * (2 * Real.sqrt 2) ^ m) := by
      calc _ ≤ ∑ lam : Fin k → ZMod p,
              ‖(eMod p (-∑ r : Fin k, lam r * b r)) *
              (∑ e : ZMod 2, ((-1 : ℂ) ^ e.val) * eMod p ((∑ r : Fin k, lam r * c_e r) * bitP e)) *
              (∑ u : Fin m → ZMod 2, ∑ z : Fin m → ZMod 2,
                ((-1 : ℂ) ^ (∑ j : Fin m, (u j * z j).val)) *
                  (∏ j : Fin m, eMod p ((∑ r : Fin k, lam r * c_u r j) * bitP (u j))) *
                  (∏ j : Fin m, eMod p ((∑ r : Fin k, lam r * c_z r j) * bitP (z j))))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _lam : Fin k → ZMod p, (2 * (2 * Real.sqrt 2) ^ m) := by
            refine Finset.sum_le_sum fun lam _ => ?_
            rw [norm_mul, norm_mul, norm_eMod, one_mul]
            have he_le : ‖∑ e : ZMod 2, ((-1 : ℂ) ^ e.val) *
                eMod p ((∑ r : Fin k, lam r * c_e r) * bitP e)‖ ≤ 2 := by
              calc _ ≤ ∑ e : ZMod 2, ‖((-1 : ℂ) ^ e.val) *
                      eMod p ((∑ r : Fin k, lam r * c_e r) * bitP e)‖ := norm_sum_le _ _
                _ = ∑ _e : ZMod 2, (1 : ℝ) := by
                    refine Finset.sum_congr rfl fun e _ => by
                      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_eMod, one_mul]
                _ = 2 := by simp
            have huz_le := product_phase_inner_prod_le m
              (fun j b => eMod p ((∑ r : Fin k, lam r * c_u r j) * bitP b))
              (fun j b => eMod p ((∑ r : Fin k, lam r * c_z r j) * bitP b))
              (fun _ _ => norm_eMod _ _) (fun _ _ => norm_eMod _ _)
            exact mul_le_mul he_le huz_le (norm_nonneg _) (by norm_num)
        _ = ((p : ℝ) ^ k) * (2 * (2 * Real.sqrt 2) ^ m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]
    calc ((p : ℝ) ^ k)⁻¹ * ‖_‖
        ≤ ((p : ℝ) ^ k)⁻¹ * (((p : ℝ) ^ k) * (2 * (2 * Real.sqrt 2) ^ m)) :=
          mul_le_mul_of_nonneg_left hsum_lam (by positivity)
      _ = 2 * (2 * Real.sqrt 2) ^ m := by field_simp [hpk_pos.ne']
  have habs : |Rsum| ≤ 2 * (2 * Real.sqrt 2) ^ m := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm_le
  have hden_pos : (0 : ℝ) < 2 * (4 : ℝ) ^ m := by positivity
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hrhs : (Real.sqrt 2)⁻¹ ^ m * (2 * (4 : ℝ) ^ m) = 2 * (2 * Real.sqrt 2) ^ m := by
    have hsq2 : (Real.sqrt 2)⁻¹ * 4 = 2 * Real.sqrt 2 := by
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hne]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc (Real.sqrt 2)⁻¹ ^ m * (2 * (4 : ℝ) ^ m)
        = 2 * ((Real.sqrt 2)⁻¹ * 4) ^ m := by rw [mul_pow]; ring
      _ = 2 * (2 * Real.sqrt 2) ^ m := by rw [hsq2]
  linarith

end AdaptKernel

/-! ## §8 Shared-Score Certificate Obstruction, Majority Evasion & Multi-Bank Bounds (`66X` Loop 4, `(8)`) -/

section CertObstruction

/-- Index set of all squarefree monomials of degree `≤ g` on `R` Boolean scores. -/
abbrev MonomIdx (R g : ℕ) : Type := {S : Finset (Fin R) // S.card ≤ g}

/-- Evaluation of a squarefree monomial `m : MonomIdx R g` on a binary score vector `s : Fin R → ZMod 2`. -/
def monomEval {R g : ℕ} (s : Fin R → ZMod 2) (m : MonomIdx R g) : ZMod 2 :=
  ∏ i ∈ m.1, s i

/-- Evaluation of a `(w, g)`-certificate `(J, val, coeff)` on a score bank `B : Ω → Fin R → ZMod 2`:
pins every coordinate `i ∈ J` to `val i` and tests a degree-`≤ g` polynomial `≠ 0`. -/
def certEval {Ω : Type*} {R g : ℕ} (B : Ω → Fin R → ZMod 2)
    (J : Finset (Fin R)) (val : Fin R → ZMod 2) (coeff : MonomIdx R g → ZMod 2) (a : Ω) : Prop :=
  (∀ i ∈ J, B a i = val i) ∧ (∑ m : MonomIdx R g, coeff m * monomEval (B a) m) ≠ 0

/-- Existence of a sound `(w, g)`-certificate accepting `a` for positive set `P` on bank `B`. -/
def HasSoundCert {Ω : Type*} {R : ℕ} (B : Ω → Fin R → ZMod 2) (w g : ℕ)
    (P : Ω → Prop) (a : Ω) : Prop :=
  ∃ (J : Finset (Fin R)) (val : Fin R → ZMod 2) (coeff : MonomIdx R g → ZMod 2),
    J.card ≤ w ∧ certEval B J val coeff a ∧ ∀ b : Ω, ¬ P b → ¬ certEval B J val coeff b

/-- **Exact dual-span obstruction criterion (`66X (8)`):**
on ANY score bank `B : Ω → Fin R → ZMod 2` (possibly repeated, correlated, or non-separating),
a point `a` admits a sound `(w, g)`-certificate for `P` if and only if for some pin set `J` of
size `≤ w`, the monomial vector `u(a)` lies outside the `𝔽₂`-span of `{u(b) : b ∉ P, B_J(b) = B_J(a)}`. -/
theorem cert_iff_not_mem_span {Ω : Type*} {R : ℕ} (B : Ω → Fin R → ZMod 2) (w g : ℕ)
    (P : Ω → Prop) (a : Ω) :
    HasSoundCert B w g P a ↔
      ∃ J : Finset (Fin R), J.card ≤ w ∧
        monomEval (B a) ∉ Submodule.span (ZMod 2)
          {v : MonomIdx R g → ZMod 2 |
            ∃ b : Ω, ¬ P b ∧ (∀ i ∈ J, B b i = B a i) ∧ v = monomEval (B b)} := by
  classical
  constructor
  · rintro ⟨J, val, coeff, hJw, ⟨hpin_a, hpoly_a⟩, hsound⟩
    refine ⟨J, hJw, fun hmem => ?_⟩
    let φ : (MonomIdx R g → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => ∑ m : MonomIdx R g, coeff m * v m
        map_add' := fun u v => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring }
    have hvanish : ∀ v ∈ Submodule.span (ZMod 2)
        {v : MonomIdx R g → ZMod 2 |
          ∃ b : Ω, ¬ P b ∧ (∀ i ∈ J, B b i = B a i) ∧ v = monomEval (B b)},
        φ v = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ (map_zero φ)
        (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hv
      rintro _ ⟨b, hnb, hJb, rfl⟩
      by_contra hne
      apply hsound b hnb
      refine ⟨fun i hi => by rw [hJb i hi, hpin_a i hi], hne⟩
    exact hpoly_a (hvanish _ hmem)
  · rintro ⟨J, hJw, hnotmem⟩
    let S : Submodule (ZMod 2) (MonomIdx R g → ZMod 2) :=
      Submodule.span (ZMod 2)
        {v : MonomIdx R g → ZMod 2 |
          ∃ b : Ω, ¬ P b ∧ (∀ i ∈ J, B b i = B a i) ∧ v = monomEval (B b)}
    let Q := (MonomIdx R g → ZMod 2) ⧸ S
    let q : Q := S.mkQ (monomEval (B a))
    have hq_ne : q ≠ 0 := by
      intro h0
      exact hnotmem ((Submodule.Quotient.mk_eq_zero S).1 h0)
    have hqq : q + q = 0 := by
      have h1 : (1 + 1 : ZMod 2) • q = 0 := by
        rw [show (1 + 1 : ZMod 2) = 0 from rfl, zero_smul]
      simpa [add_smul] using h1
    let L : Submodule (ZMod 2) Q := Submodule.span (ZMod 2) {q}
    have hL_mem : ∀ x : L, x.1 = 0 ∨ x.1 = q := by
      intro x
      rcases Submodule.mem_span_singleton.1 x.2 with ⟨c, hc⟩
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · left; simpa using hc.symm
      · right; simpa using hc.symm
    let coordL : L →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => if x.1 = 0 then 0 else 1
        map_add' := fun x y => by
          rcases hL_mem x with hx | hx <;> rcases hL_mem y with hy | hy
          · simp [hx, hy]
          · simp [hx, hy, hq_ne]
          · simp [hx, hy, hq_ne]
          · have hxy : (x + y).1 = 0 := by change x.1 + y.1 = 0; rw [hx, hy, hqq]
            simp [hxy, hx, hy, hq_ne, (by decide : (1 : ZMod 2) + 1 = 0)]
        map_smul' := fun c x => by
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · simp
          · simp }
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl L
    let projL : Q →ₗ[ZMod 2] L := L.projectionOnto W hW
    let φ : (MonomIdx R g → ZMod 2) →ₗ[ZMod 2] ZMod 2 := coordL.comp (projL.comp S.mkQ)
    let coeff : MonomIdx R g → ZMod 2 := fun m => φ (Pi.single m 1)
    have hφ_eval : ∀ v : MonomIdx R g → ZMod 2, ∑ m : MonomIdx R g, coeff m * v m = φ v := by
      intro v
      have hv : v = ∑ m : MonomIdx R g, v m • Pi.single m (1 : ZMod 2) := by
        ext m; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hφ_a : φ (monomEval (B a)) = 1 := by
      have hqL : q ∈ L := Submodule.mem_span_singleton_self q
      have hproj : projL q = ⟨q, hqL⟩ :=
        Submodule.projectionOnto_apply_left hW ⟨q, hqL⟩
      change coordL (projL q) = 1
      rw [hproj]
      simp [coordL, hq_ne]
    refine ⟨J, B a, coeff, hJw, ?_, ?_⟩
    · refine ⟨fun _ _ => rfl, ?_⟩
      rw [hφ_eval, hφ_a]; decide
    · intro b hnb ⟨hJb, hne⟩
      have hmemS : monomEval (B b) ∈ S :=
        Submodule.subset_span ⟨b, hnb, hJb, rfl⟩
      have hq0 : S.mkQ (monomEval (B b)) = 0 := (Submodule.Quotient.mk_eq_zero S).2 hmemS
      have hφ0 : φ (monomEval (B b)) = 0 := by
        change coordL (projL (S.mkQ (monomEval (B b)))) = 0
        rw [hq0, map_zero, map_zero]
      rw [hφ_eval] at hne
      exact hne hφ0

/-- **Majority / threshold evasion on identity scores (`65X` Loop 4):**
for threshold `k_thr > w + g`, no point `a : Fin R → ZMod 2` of exact weight `k_thr` admits ANY
sound `(w, g)`-certificate for `P(b) := (k_thr ≤ hammingWt b)` on the identity score bank. -/
theorem majority_evades_identity_certs {R : ℕ} (w g k_thr : ℕ) (hgap : w + g < k_thr)
    (a : Fin R → ZMod 2) (ha : hammingWt a = k_thr) :
    ¬ HasSoundCert (id : (Fin R → ZMod 2) → Fin R → ZMod 2) w g (fun b => k_thr ≤ hammingWt b) a := by
  classical
  rw [cert_iff_not_mem_span]
  rintro ⟨J, hJw, hnotmem⟩
  apply hnotmem
  let suppA : Finset (Fin R) := Finset.univ.filter (fun i : Fin R => a i ≠ 0)
  have hsuppA : suppA.card = k_thr := ha
  let F1 : Finset (Fin R) := suppA \ J
  have hF1_gt : g < F1.card := by
    have hle : suppA.card ≤ F1.card + J.card := by
      calc suppA.card ≤ (F1 ∪ J).card := Finset.card_le_card (fun i hi => by
              by_cases hj : i ∈ J
              · exact Finset.mem_union_right _ hj
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hi, hj⟩))
        _ ≤ F1.card + J.card := Finset.card_union_le F1 J
    omega
  let C : Finset (Fin R → ZMod 2) := Finset.univ.filter (fun b => ∀ i : Fin R, i ∉ F1 → b i = a i)
  have haC : a ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  -- For every squarefree monomial `m` of degree `≤ g`, `∑ b ∈ C, monomEval b m = 0` in `ZMod 2`.
  have hsum_zero : ∀ m : MonomIdx R g, ∑ b ∈ C, monomEval b m = 0 := by
    intro m
    by_cases hsub : m.1 ⊆ suppA
    · have hnonempty : (F1 \ m.1).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hle : F1.card ≤ m.1.card := by
          refine Finset.card_le_card fun i hi => ?_
          by_contra hm
          have : i ∈ F1 \ m.1 := Finset.mem_sdiff.2 ⟨hi, hm⟩
          rw [hemp] at this; exact Finset.notMem_empty i this
        have hmle : m.1.card ≤ g := m.2
        omega
      obtain ⟨i₀, hi₀⟩ := hnonempty
      have hi₀F : i₀ ∈ F1 := (Finset.mem_sdiff.1 hi₀).1
      have hi₀m : i₀ ∉ m.1 := (Finset.mem_sdiff.1 hi₀).2
      let C0 := C.filter (fun b => b i₀ = 0)
      let C1 := C.filter (fun b => b i₀ ≠ 0)
      have hsplitC : ∑ b ∈ C, monomEval b m = (∑ b ∈ C0, monomEval b m) + ∑ b ∈ C1, monomEval b m := by
        rw [← Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h0 h1 => h1 h0)]
        congr 1; ext b
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h : b i₀ = 0 <;> simp [h]
      have hbijC : ∑ b ∈ C0, monomEval b m = ∑ b ∈ C1, monomEval b m := by
        refine Finset.sum_bij (fun b _ => Function.update b i₀ 1) ?_ ?_ ?_ ?_
        · intro b hb
          rcases Finset.mem_filter.1 hb with ⟨hbC, hbi0⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => ?_⟩, by simp⟩
          have hne : i ≠ i₀ := fun h => hi (h ▸ hi₀F)
          rw [Function.update_of_ne hne]
          exact (Finset.mem_filter.1 hbC).2 i hi
        · intro b₁ hb₁ b₂ hb₂ hEq
          have h1 := (Finset.mem_filter.1 hb₁).2
          have h2 := (Finset.mem_filter.1 hb₂).2
          funext i
          by_cases hi : i = i₀
          · subst hi; rw [h1, h2]
          · have := congrFun hEq i
            simpa [Function.update_of_ne hi] using this
        · intro b hb
          rcases Finset.mem_filter.1 hb with ⟨hbC, hbi1⟩
          have hbi_eq1 : b i₀ = 1 := by
            rcases zmod2_eq_zero_or_one (b i₀) with h0 | h1
            · exact absurd h0 hbi1
            · exact h1
          refine ⟨Function.update b i₀ 0, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => ?_⟩, by simp⟩
            have hne : i ≠ i₀ := fun h => hi (h ▸ hi₀F)
            rw [Function.update_of_ne hne]
            exact (Finset.mem_filter.1 hbC).2 i hi
          · funext i
            by_cases hi : i = i₀
            · subst hi; simp [hbi_eq1]
            · simp [Function.update_of_ne hi]
        · intro b _
          unfold monomEval
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ := fun h => hi₀m (h ▸ hi)
          rw [Function.update_of_ne hne]
      rw [hsplitC, hbijC]
      have h2 : ∀ z : ZMod 2, z + z = 0 := fun z => by
        rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide
      exact h2 _
    · rw [Finset.not_subset] at hsub
      obtain ⟨i₀, hi₀m, hi₀n⟩ := hsub
      have ha0 : a i₀ = 0 := by
        by_contra hne
        exact hi₀n (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
      have hi₀nF : i₀ ∉ F1 := fun hF => hi₀n (Finset.mem_sdiff.1 hF).1
      refine Finset.sum_eq_zero fun b hb => ?_
      have hb0 : b i₀ = 0 := by rw [(Finset.mem_filter.1 hb).2 i₀ hi₀nF, ha0]
      exact Finset.prod_eq_zero hi₀m hb0
  have hsum_vec : monomEval (g := g) a = ∑ b ∈ C.erase a, monomEval (g := g) b := by
    ext m
    rw [Finset.sum_apply]
    have h0 := hsum_zero m
    rw [← Finset.add_sum_erase C (fun b => monomEval b m) haC] at h0
    have hadd : ∀ x y : ZMod 2, x + y = 0 → x = y := by
      intro x y; rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one y with rfl | rfl <;> decide
    exact hadd _ _ h0
  dsimp only [id_eq]
  rw [hsum_vec]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hba : b ≠ a := (Finset.mem_erase.1 hb).1
  have hbC : b ∈ C := (Finset.mem_erase.1 hb).2
  have hJb : ∀ i ∈ J, b i = a i := fun i hi =>
    (Finset.mem_filter.1 hbC).2 i (fun hF => (Finset.mem_sdiff.1 hF).2 hi)
  have hlt : hammingWt b < k_thr := by
    rw [← ha]
    unfold hammingWt
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
    · intro i hi
      have hbi : b i ≠ 0 := (Finset.mem_filter.1 hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hiF : i ∈ F1
      · exact (Finset.mem_filter.1 (Finset.mem_sdiff.1 hiF).1).2
      · rw [← (Finset.mem_filter.1 hbC).2 i hiF]; exact hbi
    · intro hEq
      apply hba; funext i
      by_cases hi : a i = 0
      · have hnot : i ∉ Finset.univ.filter (fun j : Fin R => b j ≠ 0) := by
          rw [hEq, Finset.mem_filter]; simp [hi]
        rw [Finset.mem_filter] at hnot; push Not at hnot
        rw [hi, hnot (Finset.mem_univ i)]
      · have hmem : i ∈ Finset.univ.filter (fun j : Fin R => b j ≠ 0) := by
          rw [hEq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hi⟩
        have hbi : b i ≠ 0 := (Finset.mem_filter.1 hmem).2
        rcases zmod2_eq_zero_or_one (a i) with h0 | h1
        · exact absurd h0 hi
        · rcases zmod2_eq_zero_or_one (b i) with hb0 | hb1
          · exact absurd hb0 hbi
          · rw [h1, hb1]
  exact Submodule.subset_span ⟨b, by omega, hJb, rfl⟩

/-- **OR-to-linear-combination identity (`65X (15)` / `66X` Loop 4):**
the avoidance indicator `[∀ i, P_i(ω) = 0]` equals the uniform average over `λ ∈ 𝔽₂^m` of
`(-1)^{∑_i λ_i P_i(ω)}`. -/
lemma avoid_ind_eq_avg_sign {Ω : Type*} {m : ℕ} (P : Fin m → Ω → ZMod 2) (ω : Ω) :
    ind (fun x => ∀ i : Fin m, P i x = 0) ω =
      ((2 : ℝ) ^ m)⁻¹ * ∑ lam : Fin m → ZMod 2,
        (-1 : ℝ) ^ (∑ i : Fin m, lam i * P i ω).val := by
  have hmul : ∀ a b : ZMod 2,
      (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := fun a b =>
    addSign_add (AddMonoidHom.id (ZMod 2)) a b
  have hprod : ∀ lam : Fin m → ZMod 2,
      (-1 : ℝ) ^ (∑ i : Fin m, lam i * P i ω).val =
        ∏ i : Fin m, (-1 : ℝ) ^ (lam i * P i ω).val := by
    intro lam
    have : ∀ s : Finset (Fin m),
        (-1 : ℝ) ^ (∑ i ∈ s, lam i * P i ω).val = ∏ i ∈ s, (-1 : ℝ) ^ (lam i * P i ω).val := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [show (0 : ZMod 2).val = 0 from rfl]
      | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, hmul, ih]
    exact this Finset.univ
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun i c => (-1 : ℝ) ^ (c * P i ω).val)]
  have hbit : ∀ i : Fin m,
      ∑ c : ZMod 2, (-1 : ℝ) ^ (c * P i ω).val = if P i ω = 0 then (2 : ℝ) else 0 := by
    intro i
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    rcases zmod2_eq_zero_or_one (P i ω) with h0 | h1
    · rw [h0, ite_eq_left rfl, mul_zero, mul_zero, show (0 : ZMod 2).val = 0 from rfl]; norm_num
    · rw [h1, ite_eq_right (by decide : (1 : ZMod 2) ≠ 0), zero_mul, one_mul,
        show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]; norm_num
  simp_rw [hbit]
  by_cases hall : ∀ i : Fin m, P i ω = 0
  · unfold ind
    rw [ite_eq_left hall]
    simp only [hall, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (inv_mul_cancel₀ (pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0))).symm
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hprod0 : ∏ i : Fin m, (if P i ω = 0 then (2 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [ite_eq_right hi₀])
    rw [hprod0, mul_zero]
    unfold ind; rw [ite_eq_right (fun h => hi₀ (h i₀))]

/-- **OR linear-combination compression (`65X (15)` / `66X` Loop 4):**
if every linear combination `∑_i λ_i P_i` has correlation at most `B_max ≥ 0` with `σ` under `μ`,
then the Boolean OR `⋁_i [P_i ≠ 0]` has correlation at most `3 · B_max`. -/
theorem or_linear_compression {Ω : Type*} [Fintype Ω] {m : ℕ}
    (μ σ : Ω → ℝ) (P : Fin m → Ω → ZMod 2) (B_max : ℝ) (_hB : 0 ≤ B_max)
    (hcomb : ∀ lam : Fin m → ZMod 2,
      |∑ ω : Ω, μ ω * σ ω * (-1 : ℝ) ^ (∑ i : Fin m, lam i * P i ω).val| ≤ B_max) :
    |∑ ω : Ω, μ ω * σ ω * (1 - 2 * ind (fun x => ∃ i : Fin m, P i x ≠ 0) ω)| ≤ 3 * B_max := by
  have hsign : ∀ ω : Ω,
      1 - 2 * ind (fun x => ∃ i : Fin m, P i x ≠ 0) ω =
        2 * ind (fun x => ∀ i : Fin m, P i x = 0) ω - 1 := by
    intro ω; unfold ind
    by_cases h : ∀ i : Fin m, P i ω = 0
    · simp [h]; norm_num
    · have hex : ∃ i : Fin m, P i ω ≠ 0 := by push Not at h; exact h
      simp [h, hex]; norm_num
  simp_rw [hsign, avoid_ind_eq_avg_sign]
  have hrewrite :
      ∑ ω : Ω, μ ω * σ ω *
        (2 * (((2 : ℝ) ^ m)⁻¹ * ∑ lam : Fin m → ZMod 2,
          (-1 : ℝ) ^ (∑ i : Fin m, lam i * P i ω).val) - 1) =
      2 * (((2 : ℝ) ^ m)⁻¹ * ∑ lam : Fin m → ZMod 2,
          ∑ ω : Ω, μ ω * σ ω * (-1 : ℝ) ^ (∑ i : Fin m, lam i * P i ω).val) -
        ∑ ω : Ω, μ ω * σ ω := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    congr 1
    have h1 : ∀ ω : Ω,
        μ ω * σ ω * (2 * (((2 : ℝ) ^ m)⁻¹ * ∑ lam : Fin m → ZMod 2,
          (-1 : ℝ) ^ (∑ i : Fin m, lam i * P i ω).val)) =
        (2 * ((2 : ℝ) ^ m)⁻¹) * ∑ lam : Fin m → ZMod 2,
          μ ω * σ ω * (-1 : ℝ) ^ (∑ i : Fin m, lam i * P i ω).val := by
      intro ω
      calc μ ω * σ ω * (2 * (((2 : ℝ) ^ m)⁻¹ * ∑ lam : Fin m → ZMod 2,
              (-1 : ℝ) ^ (∑ i : Fin m, lam i * P i ω).val))
          = (2 * ((2 : ℝ) ^ m)⁻¹) * (μ ω * σ ω * ∑ lam : Fin m → ZMod 2,
              (-1 : ℝ) ^ (∑ i : Fin m, lam i * P i ω).val) := by ring
        _ = (2 * ((2 : ℝ) ^ m)⁻¹) * ∑ lam : Fin m → ZMod 2,
              μ ω * σ ω * (-1 : ℝ) ^ (∑ i : Fin m, lam i * P i ω).val := by rw [Finset.mul_sum]
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]; ring
  rw [hrewrite]
  have hzero_lam : |∑ ω : Ω, μ ω * σ ω| ≤ B_max := by
    have h0 := hcomb 0
    simpa [show (0 : ZMod 2).val = 0 from rfl] using h0
  have havg : |((2 : ℝ) ^ m)⁻¹ * ∑ lam : Fin m → ZMod 2,
      ∑ ω : Ω, μ ω * σ ω * (-1 : ℝ) ^ (∑ i : Fin m, lam i * P i ω).val| ≤ B_max := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹)]
    calc ((2 : ℝ) ^ m)⁻¹ * |∑ lam : Fin m → ZMod 2, _|
        ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ lam : Fin m → ZMod 2, |∑ ω : Ω, μ ω * σ ω *
            (-1 : ℝ) ^ (∑ i : Fin m, lam i * P i ω).val| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ _lam : Fin m → ZMod 2, B_max :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun lam _ => hcomb lam) (by positivity)
      _ = B_max := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp [pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)]
  calc |2 * (((2 : ℝ) ^ m)⁻¹ * ∑ lam : Fin m → ZMod 2,
            ∑ ω : Ω, μ ω * σ ω * (-1 : ℝ) ^ (∑ i : Fin m, lam i * P i ω).val) -
          ∑ ω : Ω, μ ω * σ ω|
      ≤ |2 * (((2 : ℝ) ^ m)⁻¹ * ∑ lam : Fin m → ZMod 2,
            ∑ ω : Ω, μ ω * σ ω * (-1 : ℝ) ^ (∑ i : Fin m, lam i * P i ω).val)| +
          |∑ ω : Ω, μ ω * σ ω| := abs_sub _ _
    _ = 2 * |((2 : ℝ) ^ m)⁻¹ * ∑ lam : Fin m → ZMod 2,
            ∑ ω : Ω, μ ω * σ ω * (-1 : ℝ) ^ (∑ i : Fin m, lam i * P i ω).val| +
          |∑ ω : Ω, μ ω * σ ω| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * B_max + B_max := by linarith
    _ = 3 * B_max := by ring

/-- **Distance, sound-subset mass, and multi-bank union lower bound (`66X` Loop 4):**
under any finite probability distribution `μ` (`μ ≥ 0, ∑ μ = 1`) and target `V`:
1. Correlation `≤ δ` with `U` implies Hamming distance `Pr(V ≠ U) ≥ 1/2 - δ/2`;
2. Every sound subset `U ⊆ V` (when both `U` and `False` have correlation `≤ δ` with `V`)
   has mass `Pr(U) ≤ δ`;
3. Any `M`-bank union `W = ⋃_{j < M} U_j` approximating `V` within symmetric difference `η`
   (with `|𝔼[(-1)^V]| ≤ δ` and `|𝔼[(-1)^{V ≠ U_j}]| ≤ δ` for all `j`) obeys
   `1/2 - δ/2 - η ≤ M · (η + δ)`. -/
theorem cert_distance_and_multibank_lower_bound {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω : Ω, μ ω = 1)
    (V : Ω → Prop) [DecidablePred V] (δ : ℝ)
    (hV0 : |∑ ω : Ω, μ ω * (1 - 2 * ind V ω)| ≤ δ) :
    (∀ (U : Ω → Prop) [DecidablePred U],
      |∑ ω : Ω, μ ω * (1 - 2 * ind (fun x => V x ≠ U x) ω)| ≤ δ →
      (1 / 2 - δ / 2 ≤ ∑ ω : Ω, μ ω * ind (fun x => V x ≠ U x) ω) ∧
      ((∀ ω, U ω → V ω) → ∑ ω : Ω, μ ω * ind U ω ≤ δ)) ∧
    (∀ {M : ℕ} (U : Fin M → Ω → Prop) [∀ j, DecidablePred (U j)] (η : ℝ),
      (∀ j : Fin M, |∑ ω : Ω, μ ω * (1 - 2 * ind (fun x => V x ≠ U j x) ω)| ≤ δ) →
      (∑ ω : Ω, μ ω * ind (fun x => V x ≠ ∃ j : Fin M, U j x) ω ≤ η) →
      1 / 2 - δ / 2 - η ≤ (M : ℝ) * (η + δ)) := by
  have hcorr_eq : ∀ (P : Ω → Prop) [DecidablePred P],
      ∑ ω : Ω, μ ω * (1 - 2 * ind P ω) = 1 - 2 * ∑ ω : Ω, μ ω * ind P ω := by
    intro P _
    have hpt : ∀ ω : Ω, μ ω * (1 - 2 * ind P ω) = μ ω - 2 * (μ ω * ind P ω) := fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hμ1]
  have hV_bounds : 1 / 2 - δ / 2 ≤ ∑ ω : Ω, μ ω * ind V ω ∧
      ∑ ω : Ω, μ ω * ind V ω ≤ 1 / 2 + δ / 2 := by
    rw [hcorr_eq V, abs_le] at hV0
    constructor <;> linarith
  constructor
  · intro U _ hU
    rw [hcorr_eq (fun x => V x ≠ U x), abs_le] at hU
    refine ⟨by linarith, fun hsub => ?_⟩
    have hdiff : ∑ ω : Ω, μ ω * ind V ω - ∑ ω : Ω, μ ω * ind (fun x => V x ≠ U x) ω =
        ∑ ω : Ω, μ ω * ind U ω := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← mul_sub]; congr 1
      unfold ind
      by_cases hVω : V ω <;> by_cases hUω : U ω
      · simp [hVω, hUω]
      · simp [hVω, hUω]
      · exact absurd (hsub ω hUω) hVω
      · simp [hVω, hUω]
    linarith
  · intro M U _ η hU hW
    let W : Ω → Prop := fun x => ∃ j : Fin M, U j x
    have hUj_tp : ∀ j : Fin M,
        ∑ ω : Ω, μ ω * ind (fun x => V x ∧ U j x) ω ≤ η + δ := by
      intro j
      have hUj := hU j
      rw [hcorr_eq (fun x => V x ≠ U j x), abs_le] at hUj
      have hdecomp :
          ∑ ω : Ω, μ ω * ind V ω - ∑ ω : Ω, μ ω * ind (fun x => V x ≠ U j x) ω =
          ∑ ω : Ω, μ ω * ind (fun x => V x ∧ U j x) ω -
            ∑ ω : Ω, μ ω * ind (fun x => ¬ V x ∧ U j x) ω := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← mul_sub, ← mul_sub]; congr 1
        unfold ind
        by_cases hVω : V ω <;> by_cases hUω : U j ω <;> simp [hVω, hUω]
      have hfp : ∑ ω : Ω, μ ω * ind (fun x => ¬ V x ∧ U j x) ω ≤ η := by
        calc ∑ ω : Ω, μ ω * ind (fun x => ¬ V x ∧ U j x) ω
            ≤ ∑ ω : Ω, μ ω * ind (fun x => V x ≠ W x) ω := by
              refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ0 ω)
              unfold ind
              by_cases h1 : ¬ V ω ∧ U j ω
              · have hWω : W ω := ⟨j, h1.2⟩
                simp [h1, hWω]
              · simp only [ite_eq_right h1]; split_ifs <;> norm_num
          _ ≤ η := hW
      linarith
    have hW_tp_ub : ∑ ω : Ω, μ ω * ind (fun x => V x ∧ W x) ω ≤ (M : ℝ) * (η + δ) := by
      calc ∑ ω : Ω, μ ω * ind (fun x => V x ∧ W x) ω
          ≤ ∑ ω : Ω, μ ω * ∑ j : Fin M, ind (fun x => V x ∧ U j x) ω := by
            refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ0 ω)
            by_cases hVW : V ω ∧ W ω
            · obtain ⟨j₀, hj₀⟩ := hVW.2
              have h1 : ind (fun x => V x ∧ W x) ω = 1 := by simp [ind, hVW]
              have hj1 : ind (fun x => V x ∧ U j₀ x) ω = 1 := by simp [ind, hVW.1, hj₀]
              rw [h1, ← hj1]
              exact Finset.single_le_sum (f := fun j => ind (fun x => V x ∧ U j x) ω)
                (fun j _ => ind_nonneg _ ω) (Finset.mem_univ j₀)
            · have h0 : ind (fun x => V x ∧ W x) ω = 0 := by unfold ind; rw [ite_eq_right hVW]
              rw [h0]; exact Finset.sum_nonneg fun j _ => ind_nonneg _ ω
        _ = ∑ j : Fin M, ∑ ω : Ω, μ ω * ind (fun x => V x ∧ U j x) ω := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ ≤ ∑ _j : Fin M, (η + δ) := Finset.sum_le_sum fun j _ => hUj_tp j
        _ = (M : ℝ) * (η + δ) := by simp; ring
    have hW_tp_lb : 1 / 2 - δ / 2 - η ≤ ∑ ω : Ω, μ ω * ind (fun x => V x ∧ W x) ω := by
      have hfn : ∑ ω : Ω, μ ω * ind V ω - ∑ ω : Ω, μ ω * ind (fun x => V x ∧ W x) ω ≤ η := by
        calc ∑ ω : Ω, μ ω * ind V ω - ∑ ω : Ω, μ ω * ind (fun x => V x ∧ W x) ω
            = ∑ ω : Ω, μ ω * ind (fun x => V x ∧ ¬ W x) ω := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [← mul_sub]; congr 1
              unfold ind; by_cases hVω : V ω <;> by_cases hWω : W ω <;> simp [hVω, hWω]
          _ ≤ ∑ ω : Ω, μ ω * ind (fun x => V x ≠ W x) ω := by
              refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ0 ω)
              unfold ind
              by_cases h1 : V ω ∧ ¬ W ω
              · simp [h1]
              · simp only [ite_eq_right h1]; split_ifs <;> norm_num
          _ ≤ η := hW
      linarith
    linarith

end CertObstruction

/-! ## §9 Random Affine Graphs on Arbitrary Bijection `Φ`, Cell Moments & Deletion (`66X (10)–(11)`) -/

section AffineGraphMoments

/-- Affine map `x ↦ L x + c` from `𝔽₂^{d_x}` to `𝔽₂^b`. -/
abbrev AffMap (d_x b : ℕ) : Type := Matrix (Fin b) (Fin d_x) (ZMod 2) × (Fin b → ZMod 2)

/-- Graph event `[y = L x + c]` pulled back through an arbitrary bijection `Φ : (Fin r → 𝔽₂) ≃ 𝔽₂^{d_x} × 𝔽₂^b`. -/
def graphPred {r d_x b : ℕ}
    (Φ : (Fin r → ZMod 2) ≃ (Fin d_x → ZMod 2) × (Fin b → ZMod 2))
    (H : AffMap d_x b) (a : Fin r → ZMod 2) : Prop :=
  (Φ a).2 = H.1.mulVec (Φ a).1 + H.2

instance instDecidableGraphPred {r d_x b : ℕ}
    (Φ : (Fin r → ZMod 2) ≃ (Fin d_x → ZMod 2) × (Fin b → ZMod 2))
    (H : AffMap d_x b) : DecidablePred (graphPred Φ H) := fun a =>
  inferInstanceAs (Decidable ((Φ a).2 = H.1.mulVec (Φ a).1 + H.2))

/-- Exact graph cardinality (`66X` Loop 4): every affine graph on `Φ` has exactly `2^{d_x}` points
(hence uniform mass `q = 2^{-b}`). -/
theorem card_affine_graph {r d_x b : ℕ}
    (Φ : (Fin r → ZMod 2) ≃ (Fin d_x → ZMod 2) × (Fin b → ZMod 2))
    (H : AffMap d_x b) :
    ((Finset.univ : Finset (Fin r → ZMod 2)).filter (graphPred Φ H)).card = 2 ^ d_x := by
  have hbij : ((Finset.univ : Finset (Fin r → ZMod 2)).filter (graphPred Φ H)).card =
      (Finset.univ : Finset (Fin d_x → ZMod 2)).card := by
    refine Finset.card_bij (fun a _ => (Φ a).1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ hEq
      have h1 : (Φ a₁).2 = H.1.mulVec (Φ a₁).1 + H.2 := (Finset.mem_filter.1 ha₁).2
      have h2 : (Φ a₂).2 = H.1.mulVec (Φ a₂).1 + H.2 := (Finset.mem_filter.1 ha₂).2
      apply Φ.injective
      exact Prod.ext hEq (by rw [h1, h2, hEq])
    · intro x _
      refine ⟨Φ.symm (x, H.1.mulVec x + H.2), ?_, by simp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [graphPred]⟩
  rw [hbij, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Exact single-point hitting probability (`66X` Loop 4): `Pr_H[a ∈ graph(H)] = 2^{-b}`. -/
theorem affine_graph_point_prob {r d_x b : ℕ}
    (Φ : (Fin r → ZMod 2) ≃ (Fin d_x → ZMod 2) × (Fin b → ZMod 2))
    (a : Fin r → ZMod 2) :
    ((Finset.univ : Finset (AffMap d_x b)).filter (fun H => graphPred Φ H a)).card * 2 ^ b =
      Fintype.card (AffMap d_x b) := by
  have hbij : ((Finset.univ : Finset (AffMap d_x b)).filter (fun H => graphPred Φ H a)).card =
      Fintype.card (Matrix (Fin b) (Fin d_x) (ZMod 2)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun H _ => H.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro H₁ h₁ H₂ h₂ hL
      have he1 : (Φ a).2 = H₁.1.mulVec (Φ a).1 + H₁.2 := (Finset.mem_filter.1 h₁).2
      have he2 : (Φ a).2 = H₂.1.mulVec (Φ a).1 + H₂.2 := (Finset.mem_filter.1 h₂).2
      refine Prod.ext hL ?_
      rw [hL] at he1
      exact add_left_cancel (he1.symm.trans he2)
    · intro L _
      refine ⟨(L, (Φ a).2 - L.mulVec (Φ a).1), ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [graphPred]⟩
  rw [hbij, Fintype.card_prod]
  congr 1
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **Exact distinct-pair hitting probability (`66X` Loop 4):**
for `a₁ ≠ a₂`:
- if `(Φ a₁).1 = (Φ a₂).1`, the pair count is `0` (impossible for a function graph);
- if `(Φ a₁).1 ≠ (Φ a₂).1`, the pair probability is exact `q² = 2^{-2b}`. -/
theorem affine_graph_pair_prob {r d_x b : ℕ}
    (Φ : (Fin r → ZMod 2) ≃ (Fin d_x → ZMod 2) × (Fin b → ZMod 2))
    (a₁ a₂ : Fin r → ZMod 2) (hne : a₁ ≠ a₂) :
    ((Finset.univ : Finset (AffMap d_x b)).filter
        (fun H => graphPred Φ H a₁ ∧ graphPred Φ H a₂)).card * (2 ^ b) ^ 2 ≤
      Fintype.card (AffMap d_x b) ∧
    ((Φ a₁).1 = (Φ a₂).1 →
      ((Finset.univ : Finset (AffMap d_x b)).filter
        (fun H => graphPred Φ H a₁ ∧ graphPred Φ H a₂)).card = 0) ∧
    ((Φ a₁).1 ≠ (Φ a₂).1 →
      ((Finset.univ : Finset (AffMap d_x b)).filter
        (fun H => graphPred Φ H a₁ ∧ graphPred Φ H a₂)).card * (2 ^ b) ^ 2 =
        Fintype.card (AffMap d_x b)) := by
  have hsame : (Φ a₁).1 = (Φ a₂).1 →
      ((Finset.univ : Finset (AffMap d_x b)).filter
        (fun H => graphPred Φ H a₁ ∧ graphPred Φ H a₂)).card = 0 := by
    intro hx
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun H _ ⟨h1, h2⟩ => ?_)
    have hy : (Φ a₁).2 = (Φ a₂).2 := by rw [h1, h2, hx]
    exact hne (Φ.injective (Prod.ext hx hy))
  have hdiff : (Φ a₁).1 ≠ (Φ a₂).1 →
      ((Finset.univ : Finset (AffMap d_x b)).filter
        (fun H => graphPred Φ H a₁ ∧ graphPred Φ H a₂)).card * (2 ^ b) ^ 2 =
        Fintype.card (AffMap d_x b) := by
    intro hx
    have hex : ∃ j₀ : Fin d_x, (Φ a₁).1 j₀ ≠ (Φ a₂).1 j₀ := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hdiff_j0 : (Φ a₁).1 j₀ - (Φ a₂).1 j₀ = 1 := by
      rcases zmod2_eq_zero_or_one ((Φ a₁).1 j₀) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one ((Φ a₂).1 j₀) with h2 | h2
      · exact absurd (h1.trans h2.symm) hj₀
      · rw [h1, h2]; decide
      · rw [h1, h2]; decide
      · exact absurd (h1.trans h2.symm) hj₀
    let Rest := {j : Fin d_x // j ≠ j₀}
    let RestMat := Fin b → Rest → ZMod 2
    have hcard_rest : Fintype.card RestMat * 2 ^ b =
        Fintype.card (Matrix (Fin b) (Fin d_x) (ZMod 2)) := by
      have hRest_card : Fintype.card Rest + 1 = d_x := by
        have h1 : Fintype.card Rest = ((Finset.univ : Finset (Fin d_x)).erase j₀).card := by
          rw [Fintype.card_subtype]
          congr 1; ext j; simp [Finset.mem_erase, Finset.mem_filter]
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
        have hd : 1 ≤ d_x := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
        omega
      have hmat : Fintype.card (Matrix (Fin b) (Fin d_x) (ZMod 2)) = 2 ^ (b * d_x) := by
        change Fintype.card (Fin b → Fin d_x → ZMod 2) = 2 ^ (b * d_x)
        rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
          ← pow_mul, mul_comm]
      have hrm : Fintype.card RestMat = 2 ^ (b * Fintype.card Rest) := by
        dsimp only [RestMat]
        rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]
      rw [hmat, hrm, ← pow_add]
      congr 1
      have : b * Fintype.card Rest + b = b * (Fintype.card Rest + 1) := by ring
      rw [this, hRest_card]
    have hbij : ((Finset.univ : Finset (AffMap d_x b)).filter
        (fun H => graphPred Φ H a₁ ∧ graphPred Φ H a₂)).card = Fintype.card RestMat := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun H _ i j => H.1 i j.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro H₁ h₁ H₂ h₂ hrest
        rcases (Finset.mem_filter.1 h₁).2 with ⟨h11, h12⟩
        rcases (Finset.mem_filter.1 h₂).2 with ⟨h21, h22⟩
        have hsub1 : ∀ i : Fin b,
            H₁.1.mulVec (Φ a₁).1 i - H₁.1.mulVec (Φ a₂).1 i = (Φ a₁).2 i - (Φ a₂).2 i := by
          intro i
          have e1 := congrFun h11 i
          have e2 := congrFun h12 i
          simp only [Pi.add_apply] at e1 e2
          rw [e1, e2]; ring
        have hsub2 : ∀ i : Fin b,
            H₂.1.mulVec (Φ a₁).1 i - H₂.1.mulVec (Φ a₂).1 i = (Φ a₁).2 i - (Φ a₂).2 i := by
          intro i
          have e1 := congrFun h21 i
          have e2 := congrFun h22 i
          simp only [Pi.add_apply] at e1 e2
          rw [e1, e2]; ring
        have hL : H₁.1 = H₂.1 := by
          ext i j
          by_cases hj : j = j₀
          · rw [hj]
            have hdecomp : ∀ (L : Matrix (Fin b) (Fin d_x) (ZMod 2)),
                L.mulVec (Φ a₁).1 i - L.mulVec (Φ a₂).1 i =
                  L i j₀ + ∑ k ∈ Finset.univ.erase j₀, L i k * ((Φ a₁).1 k - (Φ a₂).1 k) := by
              intro L
              simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              congr 1
              · rw [← mul_sub, hdiff_j0, mul_one]
              · refine Finset.sum_congr rfl fun k _ => by ring
            have heq_sum : ∑ k ∈ Finset.univ.erase j₀, H₁.1 i k * ((Φ a₁).1 k - (Φ a₂).1 k) =
                ∑ k ∈ Finset.univ.erase j₀, H₂.1 i k * ((Φ a₁).1 k - (Φ a₂).1 k) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkne : k ≠ j₀ := (Finset.mem_erase.1 hk).1
              have hLk : H₁.1 i k = H₂.1 i k := congrFun (congrFun hrest i) ⟨k, hkne⟩
              rw [hLk]
            have hE1 := hsub1 i; rw [hdecomp H₁.1] at hE1
            have hE2 := hsub2 i; rw [hdecomp H₂.1] at hE2
            rw [heq_sum] at hE1
            exact add_right_cancel (hE1.trans hE2.symm)
          · exact congrFun (congrFun hrest i) ⟨j, hj⟩
        refine Prod.ext hL ?_
        unfold graphPred at h11 h21
        rw [hL] at h11
        exact add_left_cancel (h11.symm.trans h21)
      · intro R _
        let L : Matrix (Fin b) (Fin d_x) (ZMod 2) := fun i j =>
          if hj : j = j₀ then
            ((Φ a₁).2 i - (Φ a₂).2 i) -
              ∑ k : Rest, R i k * ((Φ a₁).1 k.1 - (Φ a₂).1 k.1)
          else R i ⟨j, hj⟩
        let c : Fin b → ZMod 2 := (Φ a₁).2 - L.mulVec (Φ a₁).1
        refine ⟨(L, c), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · simp [graphPred, c]
          · unfold graphPred
            ext i
            simp only [c, Pi.add_apply, Pi.sub_apply]
            have hdiff_i : L.mulVec (Φ a₁).1 i - L.mulVec (Φ a₂).1 i = (Φ a₁).2 i - (Φ a₂).2 i := by
              simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              have hfirst : L i j₀ * (Φ a₁).1 j₀ - L i j₀ * (Φ a₂).1 j₀ =
                  ((Φ a₁).2 i - (Φ a₂).2 i) - ∑ k : Rest, R i k * ((Φ a₁).1 k.1 - (Φ a₂).1 k.1) := by
                rw [← mul_sub, hdiff_j0, mul_one]; simp [L]
              have hsecond : ∑ k ∈ Finset.univ.erase j₀, (L i k * (Φ a₁).1 k - L i k * (Φ a₂).1 k) =
                  ∑ k : Rest, R i k * ((Φ a₁).1 k.1 - (Φ a₂).1 k.1) := by
                refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_erase.1 hk).1⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro _ _ _ _ h; exact congrArg Subtype.val h
                · intro k _; exact ⟨k.1, Finset.mem_erase.2 ⟨k.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
                · intro k hk
                  have hne : k ≠ j₀ := (Finset.mem_erase.1 hk).1
                  simp only [L, dite_eq_right hne]; ring
              rw [hfirst, hsecond]; ring
            have : (Φ a₂).2 i = (Φ a₁).2 i - (L.mulVec (Φ a₁).1 i - L.mulVec (Φ a₂).1 i) := by
              rw [hdiff_i]; ring
            rw [this]; ring
        · funext i ⟨j, hj⟩
          simp [L, hj]
    rw [hbij, Fintype.card_prod, sq, ← mul_assoc, hcard_rest, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  refine ⟨?_, hsame, hdiff⟩
  by_cases hx : (Φ a₁).1 = (Φ a₂).1
  · rw [hsame hx, zero_mul]; exact Nat.zero_le _
  · exact le_of_eq (hdiff hx)

/-- **Cell first and second moments of a random affine graph (`66X` Loop 4):**
for any nonempty cell `D ⊆ 𝔽₂^r`, letting `X(H) = |D ∩ graph(H)| / |D|` and `q = 2^{-b}`:
`𝔼_H[X] = q` and `𝔼_H[X²] ≤ q² + q / |D|`. -/
theorem cell_second_moment {r d_x b : ℕ}
    (Φ : (Fin r → ZMod 2) ≃ (Fin d_x → ZMod 2) × (Fin b → ZMod 2))
    (D : Finset (Fin r → ZMod 2)) (hD : D.Nonempty) :
    let q : ℝ := ((2 : ℝ) ^ b)⁻¹
    let X : AffMap d_x b → ℝ := fun H => ((D.filter (graphPred Φ H)).card : ℝ) / (D.card : ℝ)
    (∑ H : AffMap d_x b, X H) / (Fintype.card (AffMap d_x b) : ℝ) = q ∧
    (∑ H : AffMap d_x b, (X H) ^ 2) / (Fintype.card (AffMap d_x b) : ℝ) ≤
      q ^ 2 + q / (D.card : ℝ) := by
  intro q X
  have hDpos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.2 hD.card_pos
  have hMpos : (0 : ℝ) < (Fintype.card (AffMap d_x b) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hpt_prob : ∀ a : Fin r → ZMod 2,
      (∑ H : AffMap d_x b, ind (fun H' => graphPred Φ H' a) H) =
        q * (Fintype.card (AffMap d_x b) : ℝ) := by
    intro a
    have hsum : ∑ H : AffMap d_x b, ind (fun H' => graphPred Φ H' a) H =
        (((Finset.univ : Finset (AffMap d_x b)).filter (fun H' => graphPred Φ H' a)).card : ℝ) := by
      unfold ind; simp
    rw [hsum]
    have hc : (((Finset.univ : Finset (AffMap d_x b)).filter (fun H' => graphPred Φ H' a)).card : ℝ) *
        (2 : ℝ) ^ b = (Fintype.card (AffMap d_x b) : ℝ) := by
      exact_mod_cast affine_graph_point_prob Φ a
    dsimp [q]
    field_simp [h2b_pos.ne']
    linarith
  have hpair_prob : ∀ a₁ a₂ : Fin r → ZMod 2, a₁ ≠ a₂ →
      (∑ H : AffMap d_x b, ind (fun H' => graphPred Φ H' a₁) H *
          ind (fun H' => graphPred Φ H' a₂) H) ≤
        q ^ 2 * (Fintype.card (AffMap d_x b) : ℝ) := by
    intro a₁ a₂ hne
    have hsum : ∑ H : AffMap d_x b, ind (fun H' => graphPred Φ H' a₁) H *
        ind (fun H' => graphPred Φ H' a₂) H =
        (((Finset.univ : Finset (AffMap d_x b)).filter
          (fun H' => graphPred Φ H' a₁ ∧ graphPred Φ H' a₂)).card : ℝ) := by
      simp_rw [ind_mul_ind]; unfold ind; simp
    rw [hsum]
    have hc : (((Finset.univ : Finset (AffMap d_x b)).filter
        (fun H' => graphPred Φ H' a₁ ∧ graphPred Φ H' a₂)).card : ℝ) * ((2 : ℝ) ^ b) ^ 2 ≤
        (Fintype.card (AffMap d_x b) : ℝ) := by
      exact_mod_cast (affine_graph_pair_prob Φ a₁ a₂ hne).1
    dsimp [q]
    rw [inv_pow]
    have hden : (0 : ℝ) < ((2 : ℝ) ^ b) ^ 2 := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ hden]
    exact hc
  have hX_eq : ∀ H : AffMap d_x b,
      X H = (∑ a ∈ D, ind (fun H' => graphPred Φ H' a) H) / (D.card : ℝ) := by
    intro H; dsimp [X]; congr 1; unfold ind; simp
  constructor
  · simp_rw [hX_eq]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [hpt_prob, Finset.sum_const, nsmul_eq_mul]
    field_simp [hDpos.ne', hMpos.ne']
  · have hsum_sq : ∑ H : AffMap d_x b, (∑ a ∈ D, ind (fun H' => graphPred Φ H' a) H) ^ 2 ≤
        ((D.card : ℝ) * q + (D.card : ℝ) ^ 2 * q ^ 2) * (Fintype.card (AffMap d_x b) : ℝ) := by
      have hexp : ∀ H : AffMap d_x b, (∑ a ∈ D, ind (fun H' => graphPred Φ H' a) H) ^ 2 =
          (∑ a ∈ D, ind (fun H' => graphPred Φ H' a) H) +
            ∑ a₁ ∈ D, ∑ a₂ ∈ D.erase a₁,
              ind (fun H' => graphPred Φ H' a₁) H * ind (fun H' => graphPred Φ H' a₂) H := by
        intro H
        rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
        rw [← Finset.add_sum_erase D (fun a₂ => ind (fun H' => graphPred Φ H' a₁) H *
          ind (fun H' => graphPred Φ H' a₂) H) ha₁]
        congr 1; rw [← sq, ind_sq]
      simp_rw [hexp, Finset.sum_add_distrib]
      have h1 : ∑ H : AffMap d_x b, ∑ a ∈ D, ind (fun H' => graphPred Φ H' a) H =
          (D.card : ℝ) * q * (Fintype.card (AffMap d_x b) : ℝ) := by
        rw [Finset.sum_comm]; simp_rw [hpt_prob, Finset.sum_const, nsmul_eq_mul]; ring
      have h2 : ∑ H : AffMap d_x b, ∑ a₁ ∈ D, ∑ a₂ ∈ D.erase a₁,
            ind (fun H' => graphPred Φ H' a₁) H * ind (fun H' => graphPred Φ H' a₂) H ≤
          (D.card : ℝ) ^ 2 * q ^ 2 * (Fintype.card (AffMap d_x b) : ℝ) := by
        rw [Finset.sum_comm]
        have hswap2 : ∀ a₁ ∈ D,
            ∑ H : AffMap d_x b, ∑ a₂ ∈ D.erase a₁,
              ind (fun H' => graphPred Φ H' a₁) H * ind (fun H' => graphPred Φ H' a₂) H =
            ∑ a₂ ∈ D.erase a₁, ∑ H : AffMap d_x b,
              ind (fun H' => graphPred Φ H' a₁) H * ind (fun H' => graphPred Φ H' a₂) H :=
          fun _ _ => Finset.sum_comm
        rw [Finset.sum_congr rfl hswap2]
        calc ∑ a₁ ∈ D, ∑ a₂ ∈ D.erase a₁, ∑ H : AffMap d_x b,
                ind (fun H' => graphPred Φ H' a₁) H * ind (fun H' => graphPred Φ H' a₂) H
            ≤ ∑ a₁ ∈ D, ∑ _a₂ ∈ D.erase a₁, q ^ 2 * (Fintype.card (AffMap d_x b) : ℝ) :=
              Finset.sum_le_sum fun a₁ _ => Finset.sum_le_sum fun a₂ ha₂ =>
                hpair_prob a₁ a₂ (Ne.symm (Finset.mem_erase.1 ha₂).1)
          _ ≤ ∑ _a₁ ∈ D, ∑ _a₂ ∈ D, q ^ 2 * (Fintype.card (AffMap d_x b) : ℝ) := by
              refine Finset.sum_le_sum fun a₁ _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a₁ D)
                  fun _ _ _ => by positivity
          _ = (D.card : ℝ) ^ 2 * q ^ 2 * (Fintype.card (AffMap d_x b) : ℝ) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
      linarith
    have hX2 : ∀ H : AffMap d_x b,
        (X H) ^ 2 = (∑ a ∈ D, ind (fun H' => graphPred Φ H' a) H) ^ 2 / (D.card : ℝ) ^ 2 := by
      intro H; rw [hX_eq, div_pow]
    simp_rw [hX2]
    rw [← Finset.sum_div, div_div]
    rw [div_le_iff₀ (mul_pos (pow_pos hDpos 2) hMpos)]
    calc ∑ H : AffMap d_x b, (∑ a ∈ D, ind (fun H' => graphPred Φ H' a) H) ^ 2
        ≤ ((D.card : ℝ) * q + (D.card : ℝ) ^ 2 * q ^ 2) * (Fintype.card (AffMap d_x b) : ℝ) := hsum_sq
      _ = (q ^ 2 + q / (D.card : ℝ)) * ((D.card : ℝ) ^ 2 * (Fintype.card (AffMap d_x b) : ℝ)) := by
          field_simp [hDpos.ne']; ring

/-- **Heavy-graph truncation loss (`66X (10)`):**
replacing each graph exceeding density `τ > 0` on a nonempty cell `D` by `∅` loses expected fraction
at most `K · 𝔼[X²] / τ ≤ K q (q + 1 / |D|) / τ` across `K` graphs. -/
theorem heavy_graph_truncation_loss {r d_x b : ℕ}
    (Φ : (Fin r → ZMod 2) ≃ (Fin d_x → ZMod 2) × (Fin b → ZMod 2))
    (D : Finset (Fin r → ZMod 2)) (hD : D.Nonempty) (K : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    let q : ℝ := ((2 : ℝ) ^ b)⁻¹
    let X : AffMap d_x b → ℝ := fun H => ((D.filter (graphPred Φ H)).card : ℝ) / (D.card : ℝ)
    (K : ℝ) * ((∑ H : AffMap d_x b, if X H > τ then X H else 0) /
        (Fintype.card (AffMap d_x b) : ℝ)) ≤
      (K : ℝ) * q * (q + 1 / (D.card : ℝ)) / τ := by
  intro q X
  have hMpos : (0 : ℝ) < (Fintype.card (AffMap d_x b) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hpt : ∀ H : AffMap d_x b, (if X H > τ then X H else 0) ≤ (X H) ^ 2 / τ := by
    intro H
    by_cases hgt : X H > τ
    · rw [ite_eq_left hgt, le_div_iff₀ hτ]
      have hX0 : 0 ≤ X H := by dsimp [X]; positivity
      nlinarith
    · rw [ite_eq_right hgt]; positivity
  have h2 := (cell_second_moment Φ D hD).2
  have hstep : (∑ H : AffMap d_x b, if X H > τ then X H else 0) /
      (Fintype.card (AffMap d_x b) : ℝ) ≤ (q ^ 2 + q / (D.card : ℝ)) / τ := by
    calc (∑ H : AffMap d_x b, if X H > τ then X H else 0) / (Fintype.card (AffMap d_x b) : ℝ)
        ≤ (∑ H : AffMap d_x b, (X H) ^ 2 / τ) / (Fintype.card (AffMap d_x b) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun H _ => hpt H) hMpos.le
      _ = ((∑ H : AffMap d_x b, (X H) ^ 2) / (Fintype.card (AffMap d_x b) : ℝ)) / τ := by
          rw [← Finset.sum_div, div_right_comm]
      _ ≤ (q ^ 2 + q / (D.card : ℝ)) / τ := div_le_div_of_nonneg_right h2 hτ.le
  calc (K : ℝ) * ((∑ H : AffMap d_x b, if X H > τ then X H else 0) /
          (Fintype.card (AffMap d_x b) : ℝ))
      ≤ (K : ℝ) * ((q ^ 2 + q / (D.card : ℝ)) / τ) :=
        mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg K)
    _ = (K : ℝ) * q * (q + 1 / (D.card : ℝ)) / τ := by ring

/-- **Certificate-deletion reduction to cell maxima (`66X (11)`):**
for any target `V`, certified OR `U`, and distribution `ν` over live subsets `L` whose retained OR
`U_L ⊆ U` drops each positive of `U` with probability `≤ ε_del` and partitions into cells `D` on
which `U_L` is an OR of degree-`≤ 2g` polynomials with cell correlation bound `cellMax L D`:
`|𝔼[(-1)^{V ≠ U}]| ≤ 3 · 𝔼_L[∑_D Pr(D) · cellMax L D] + 2 · ε_del`. -/
theorem certificate_deletion_to_cell_max {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : Ω → ℝ) (hμ0 : ∀ ω, 0 ≤ μ ω)
    (ν : ι → ℝ) (hν0 : ∀ l, 0 ≤ ν l) (hν1 : ∑ l : ι, ν l = 1)
    (V U : Ω → Prop) [DecidablePred V] [DecidablePred U]
    (U_ret : ι → Ω → Prop) [∀ l, DecidablePred (U_ret l)]
    (hsub : ∀ l ω, U_ret l ω → U ω)
    (ε_del : ℝ)
    (hdel : ∑ l : ι, ν l * (∑ ω : Ω, μ ω * ind (fun x => U x ∧ ¬ U_ret l x) ω) ≤ ε_del)
    (cellBound : ι → ℝ)
    (hcell : ∀ l : ι,
      |∑ ω : Ω, μ ω * (1 - 2 * ind (fun x => V x ≠ U_ret l x) ω)| ≤ 3 * cellBound l) :
    |∑ ω : Ω, μ ω * (1 - 2 * ind (fun x => V x ≠ U x) ω)| ≤
      3 * (∑ l : ι, ν l * cellBound l) + 2 * ε_del := by
  have hstep : ∀ l : ι,
      |∑ ω : Ω, μ ω * (1 - 2 * ind (fun x => V x ≠ U x) ω)| ≤
        3 * cellBound l + 2 * ∑ ω : Ω, μ ω * ind (fun x => U x ∧ ¬ U_ret l x) ω := by
    intro l
    have hdiff :
        (∑ ω : Ω, μ ω * (1 - 2 * ind (fun x => V x ≠ U x) ω)) -
        (∑ ω : Ω, μ ω * (1 - 2 * ind (fun x => V x ≠ U_ret l x) ω)) =
        ∑ ω : Ω, μ ω * (2 * (ind (fun x => V x ≠ U_ret l x) ω - ind (fun x => V x ≠ U x) ω)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => by ring
    have hpt : ∀ ω : Ω,
        |ind (fun x => V x ≠ U_ret l x) ω - ind (fun x => V x ≠ U x) ω| ≤
          ind (fun x => U x ∧ ¬ U_ret l x) ω := by
      intro ω; unfold ind
      by_cases hV : V ω <;> by_cases hU : U ω <;> by_cases hR : U_ret l ω
      · simp [hV, hU, hR]
      · simp [hV, hU, hR]
      · exact absurd (hsub l ω hR) hU
      · simp [hV, hU, hR]
      · simp [hV, hU, hR]
      · simp [hV, hU, hR]
      · exact absurd (hsub l ω hR) hU
      · simp [hV, hU, hR]
    have hgap :
        |(∑ ω : Ω, μ ω * (1 - 2 * ind (fun x => V x ≠ U x) ω)) -
         (∑ ω : Ω, μ ω * (1 - 2 * ind (fun x => V x ≠ U_ret l x) ω))| ≤
        2 * ∑ ω : Ω, μ ω * ind (fun x => U x ∧ ¬ U_ret l x) ω := by
      rw [hdiff, Finset.mul_sum]
      calc |∑ ω : Ω, _| ≤ ∑ ω : Ω, |μ ω * (2 * (ind (fun x => V x ≠ U_ret l x) ω -
              ind (fun x => V x ≠ U x) ω))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ω : Ω, 2 * (μ ω * ind (fun x => U x ∧ ¬ U_ret l x) ω) := by
            refine Finset.sum_le_sum fun ω _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hμ0 ω), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have := mul_le_mul_of_nonneg_left (hpt ω) (mul_nonneg (hμ0 ω) (by norm_num : (0 : ℝ) ≤ 2))
            linarith
    have htri := abs_sub_le (∑ ω : Ω, μ ω * (1 - 2 * ind (fun x => V x ≠ U x) ω))
      (∑ ω : Ω, μ ω * (1 - 2 * ind (fun x => V x ≠ U_ret l x) ω)) 0
    simp only [sub_zero] at htri
    linarith [hcell l]
  calc |∑ ω : Ω, μ ω * (1 - 2 * ind (fun x => V x ≠ U x) ω)|
      = ∑ l : ι, ν l * |∑ ω : Ω, μ ω * (1 - 2 * ind (fun x => V x ≠ U x) ω)| := by
        rw [← Finset.sum_mul, hν1, one_mul]
    _ ≤ ∑ l : ι, ν l * (3 * cellBound l + 2 * ∑ ω : Ω, μ ω * ind (fun x => U x ∧ ¬ U_ret l x) ω) :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hstep l) (hν0 l)
    _ = 3 * (∑ l : ι, ν l * cellBound l) +
          2 * (∑ l : ι, ν l * ∑ ω : Ω, μ ω * ind (fun x => U x ∧ ¬ U_ret l x) ω) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun l _ => by ring
    _ ≤ 3 * (∑ l : ι, ν l * cellBound l) + 2 * ε_del := by linarith

end AffineGraphMoments

/-! ## §10 Nonlinear Mixed-Residue Bijection, Saturation & `cert_or_sep` (`66X` Loop 5, `(12)`) -/

section NonlinearVirtResAndCertOrSep

/-- Ternary virtual residue `z = ∑_{j ∈ J} a_j mod 3` (`66X (12)`). -/
def virtZ {r : ℕ} (J : Finset (Fin r)) (a : Fin r → ZMod 2) : ZMod 3 :=
  ∑ j ∈ J, ((a j).val : ZMod 3)

/-- Binary indicator `[z = 0] mod 2` of the ternary virtual residue (`66X (12)`). -/
def virtIndZ {r : ℕ} (J : Finset (Fin r)) (a : Fin r → ZMod 2) : ZMod 2 :=
  if virtZ J a = 0 then 1 else 0

/-- Distinguished nonlinear binary scores `y_i = P_i a + [z = 0] mod 2` (`66X (12)`). -/
def virtY {r ℓ : ℕ} (P : Matrix (Fin ℓ) (Fin r) (ZMod 2)) (J : Finset (Fin r))
    (a : Fin r → ZMod 2) : Fin ℓ → ZMod 2 :=
  fun i => P.mulVec a i + virtIndZ J a

/-- Non-pivot raw coordinates `{k : Fin r // k ∉ Set.range piv}`. -/
abbrev NonPiv {r ℓ : ℕ} (piv : Fin ℓ ↪ Fin r) : Type :=
  {k : Fin r // ∀ i : Fin ℓ, piv i ≠ k}

/-- Pivot submatrix `(P_piv)_{i, j} = P_{i, piv(j)}`. -/
def pivSubmatrix {r ℓ : ℕ} (P : Matrix (Fin ℓ) (Fin r) (ZMod 2)) (piv : Fin ℓ ↪ Fin r) :
    Matrix (Fin ℓ) (Fin ℓ) (ZMod 2) :=
  fun i j => P i (piv j)

/-- **Invertible nonlinear mixed-residue bijection `Φ(a) = (y, a_{\bar I})` (`66X (12)`):**
given pivot columns `piv` with invertible pivot block `P_piv` (`P_piv_inv * P_piv = 1`,
`P_piv * P_piv_inv = 1`) disjoint from `J`, `virtPhi` is an explicit bijection preserving all
triangular defining equations `(12)` uniquely. -/
noncomputable def virtPhi {r ℓ : ℕ} (P : Matrix (Fin ℓ) (Fin r) (ZMod 2))
    (piv : Fin ℓ ↪ Fin r) (P_piv_inv : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2))
    (hinvL : P_piv_inv * pivSubmatrix P piv = 1)
    (hinvR : pivSubmatrix P piv * P_piv_inv = 1)
    (J : Finset (Fin r)) (hJ : ∀ i : Fin ℓ, piv i ∉ J) :
    (Fin r → ZMod 2) ≃ (Fin ℓ → ZMod 2) × (NonPiv piv → ZMod 2) :=
  let toFun : (Fin r → ZMod 2) → (Fin ℓ → ZMod 2) × (NonPiv piv → ZMod 2) :=
    fun a => (virtY P J a, fun k => a k.1)
  let nonPivZ : (NonPiv piv → ZMod 2) → ZMod 2 := fun u =>
    if (∑ j ∈ J.attach, ((u ⟨j.1, fun i hi => hJ i (hi ▸ j.2)⟩).val : ZMod 3)) = 0 then 1 else 0
  { toFun := toFun
    invFun := fun ⟨y, u⟩ =>
      let rhs : Fin ℓ → ZMod 2 := fun i =>
        y i - (∑ k : NonPiv piv, P i k.1 * u k) - nonPivZ u
      let apiv : Fin ℓ → ZMod 2 := P_piv_inv.mulVec rhs
      fun k =>
        if hk : ∃ i : Fin ℓ, piv i = k then apiv (Classical.choose hk)
        else u ⟨k, fun i hi => hk ⟨i, hi⟩⟩
    left_inv := fun a => by
      dsimp only [toFun]
      have hZ : nonPivZ (fun k : NonPiv piv => a k.1) = virtIndZ J a := by
        dsimp only [nonPivZ, virtIndZ, virtZ]
        congr 2
        exact Finset.sum_attach J (fun j => ((a j).val : ZMod 3))
      have hmul_split : ∀ i : Fin ℓ,
          P.mulVec a i = (pivSubmatrix P piv).mulVec (fun j => a (piv j)) i +
            ∑ k : NonPiv piv, P i k.1 * a k.1 := by
        intro i
        simp only [Matrix.mulVec, dotProduct, pivSubmatrix]
        have hpart : (Finset.univ : Finset (Fin r)) =
            (Finset.univ.image piv) ∪ (Finset.univ.filter (fun k : Fin r => ∀ j : Fin ℓ, piv j ≠ k)) := by
          ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and,
            Finset.mem_filter, true_iff]
          by_cases hk : ∃ j : Fin ℓ, piv j = k
          · exact Or.inl hk
          · push Not at hk; exact Or.inr hk
        have hdisj : Disjoint (Finset.univ.image piv)
            (Finset.univ.filter (fun k : Fin r => ∀ j : Fin ℓ, piv j ≠ k)) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          rcases Finset.mem_image.1 hk1 with ⟨j, _, rfl⟩
          exact (Finset.mem_filter.1 hk2).2 j rfl
        conv_lhs => rw [hpart]
        rw [Finset.sum_union hdisj]
        congr 1
        · rw [Finset.sum_image (fun j₁ _ j₂ _ h => piv.injective h)]
        · refine (Finset.sum_bij (fun (k : NonPiv piv) _ => k.1) ?_ ?_ ?_ ?_).symm
          · intro k _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, k.2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro k hk; exact ⟨⟨k, (Finset.mem_filter.1 hk).2⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
      have hrhs : (fun i => virtY P J a i - (∑ k : NonPiv piv, P i k.1 * a k.1) -
            nonPivZ (fun k => a k.1)) =
          (pivSubmatrix P piv).mulVec (fun j => a (piv j)) := by
        funext i
        rw [hZ]; unfold virtY; rw [hmul_split i]; ring
      have hapiv : P_piv_inv.mulVec
          (fun i => virtY P J a i - (∑ k : NonPiv piv, P i k.1 * a k.1) -
            nonPivZ (fun k => a k.1)) = fun j => a (piv j) := by
        rw [hrhs, Matrix.mulVec_mulVec, hinvL, Matrix.one_mulVec]
      funext k
      by_cases hk : ∃ i : Fin ℓ, piv i = k
      · rw [dite_eq_left hk, hapiv]
        exact congrArg a (Classical.choose_spec hk)
      · rw [dite_eq_right hk]
    right_inv := fun ⟨y, u⟩ => by
      dsimp only [toFun]
      let rhs : Fin ℓ → ZMod 2 := fun i =>
        y i - (∑ k : NonPiv piv, P i k.1 * u k) - nonPivZ u
      let apiv : Fin ℓ → ZMod 2 := P_piv_inv.mulVec rhs
      let a : Fin r → ZMod 2 := fun k =>
        if hk : ∃ i : Fin ℓ, piv i = k then apiv (Classical.choose hk)
        else u ⟨k, fun i hi => hk ⟨i, hi⟩⟩
      have ha_piv : ∀ j : Fin ℓ, a (piv j) = apiv j := by
        intro j
        have hj : ∃ i : Fin ℓ, piv i = piv j := ⟨j, rfl⟩
        simp only [a, dite_eq_left hj]
        exact congrArg apiv (piv.injective (Classical.choose_spec hj))
      have ha_nonpiv : ∀ k : NonPiv piv, a k.1 = u k := by
        intro k
        have hnk : ¬ ∃ i : Fin ℓ, piv i = k.1 := fun ⟨i, hi⟩ => k.2 i hi
        simp only [a, dite_eq_right hnk]
      have hZ : virtIndZ J a = nonPivZ u := by
        dsimp only [virtIndZ, virtZ, nonPivZ]
        congr 2
        rw [← Finset.sum_attach J (fun j => ((a j).val : ZMod 3))]
        refine Finset.sum_congr rfl fun j _ => ?_
        have := ha_nonpiv ⟨j.1, fun i hi => hJ i (hi ▸ j.2)⟩
        rw [this]
      have hmul_split : ∀ i : Fin ℓ,
          P.mulVec a i = (pivSubmatrix P piv).mulVec apiv i +
            ∑ k : NonPiv piv, P i k.1 * u k := by
        intro i
        simp only [Matrix.mulVec, dotProduct, pivSubmatrix]
        have hpart : (Finset.univ : Finset (Fin r)) =
            (Finset.univ.image piv) ∪ (Finset.univ.filter (fun k : Fin r => ∀ j : Fin ℓ, piv j ≠ k)) := by
          ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and,
            Finset.mem_filter, true_iff]
          by_cases hk : ∃ j : Fin ℓ, piv j = k
          · exact Or.inl hk
          · push Not at hk; exact Or.inr hk
        have hdisj : Disjoint (Finset.univ.image piv)
            (Finset.univ.filter (fun k : Fin r => ∀ j : Fin ℓ, piv j ≠ k)) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          rcases Finset.mem_image.1 hk1 with ⟨j, _, rfl⟩
          exact (Finset.mem_filter.1 hk2).2 j rfl
        conv_lhs => rw [hpart]
        rw [Finset.sum_union hdisj]
        congr 1
        · rw [Finset.sum_image (fun j₁ _ j₂ _ h => piv.injective h)]
          refine Finset.sum_congr rfl fun j _ => by rw [ha_piv j]
        · refine (Finset.sum_bij (fun (k : NonPiv piv) _ => k.1) ?_ ?_ ?_ ?_).symm
          · intro k _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, k.2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro k hk; exact ⟨⟨k, (Finset.mem_filter.1 hk).2⟩, Finset.mem_univ _, rfl⟩
          · intro k _; rw [ha_nonpiv k]
      refine Prod.ext ?_ (funext ha_nonpiv)
      funext i
      change virtY P J a i = y i
      unfold virtY
      rw [hmul_split i, hZ]
      have hback : (pivSubmatrix P piv).mulVec apiv i = rhs i := by
        dsimp only [apiv]
        rw [Matrix.mulVec_mulVec, hinvR, Matrix.one_mulVec]
      rw [hback]; dsimp only [rhs]; ring }

/-- **Coordinatewise genuine nonlinearity of `66X (12)`:**
for any two distinct raw coordinates `j₁ ≠ j₂` in `J`, the second finite difference of every
virtual binary score `virtY P J · i` at `0` along `(e_{j₁}, e_{j₂})` equals `1 ≠ 0` (whereas
every affine function over `𝔽₂` has second finite difference `0`). -/
theorem virtY_nonlinear {r ℓ : ℕ} (P : Matrix (Fin ℓ) (Fin r) (ZMod 2))
    (J : Finset (Fin r)) {j₁ j₂ : Fin r} (hj₁ : j₁ ∈ J) (hj₂ : j₂ ∈ J) (hne : j₁ ≠ j₂)
    (i : Fin ℓ) :
    virtY P J 0 i + virtY P J (Pi.single j₁ 1) i +
      virtY P J (Pi.single j₂ 1) i + virtY P J (Pi.single j₁ 1 + Pi.single j₂ 1) i = 1 ∧
    ∀ (L : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2),
      ∃ a : Fin r → ZMod 2, virtY P J a i ≠ L a + c := by
  have hz0 : virtZ J 0 = 0 := by
    unfold virtZ; simp [show (0 : ZMod 2).val = 0 from rfl]
  have hz1 : virtZ J (Pi.single j₁ 1) = 1 := by
    unfold virtZ
    rw [Finset.sum_eq_single j₁]
    · simp [show (1 : ZMod 2).val = 1 from rfl]
    · intro j _ hne'; simp [Pi.single_eq_of_ne hne', show (0 : ZMod 2).val = 0 from rfl]
    · intro h; exact absurd hj₁ h
  have hz2 : virtZ J (Pi.single j₂ 1) = 1 := by
    unfold virtZ
    rw [Finset.sum_eq_single j₂]
    · simp [show (1 : ZMod 2).val = 1 from rfl]
    · intro j _ hne'; simp [Pi.single_eq_of_ne hne', show (0 : ZMod 2).val = 0 from rfl]
    · intro h; exact absurd hj₂ h
  have hz12 : virtZ J (Pi.single j₁ 1 + Pi.single j₂ 1) = 2 := by
    unfold virtZ
    have hpair : ({j₁, j₂} : Finset (Fin r)) ⊆ J := by
      intro j hj; rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact hj₁
      · rw [Finset.mem_singleton.1 hj']; exact hj₂
    rw [← Finset.sum_subset hpair]
    · rw [Finset.sum_pair hne]
      simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm,
        show (1 : ZMod 2).val = 1 from rfl]
      decide
    · intro j _ hjnot
      have h1 : j ≠ j₁ := fun h => hjnot (by simp [h])
      have h2 : j ≠ j₂ := fun h => hjnot (by simp [h])
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, show (0 : ZMod 2).val = 0 from rfl]
  have hi0 : virtIndZ J 0 = 1 := by unfold virtIndZ; rw [hz0]; simp
  have hi1 : virtIndZ J (Pi.single j₁ 1) = 0 := by
    unfold virtIndZ; rw [hz1]; rw [ite_eq_right (by decide : (1 : ZMod 3) ≠ 0)]
  have hi2 : virtIndZ J (Pi.single j₂ 1) = 0 := by
    unfold virtIndZ; rw [hz2]; rw [ite_eq_right (by decide : (1 : ZMod 3) ≠ 0)]
  have hi12 : virtIndZ J (Pi.single j₁ 1 + Pi.single j₂ 1) = 0 := by
    unfold virtIndZ; rw [hz12]; rw [ite_eq_right (by decide : (2 : ZMod 3) ≠ 0)]
  have h2z : ∀ z : ZMod 2, z + z = 0 := fun z => by
    rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide
  have hdiff : virtY P J 0 i + virtY P J (Pi.single j₁ 1) i +
      virtY P J (Pi.single j₂ 1) i + virtY P J (Pi.single j₁ 1 + Pi.single j₂ 1) i = 1 := by
    unfold virtY
    rw [Matrix.mulVec_zero, Matrix.mulVec_add, Pi.zero_apply, Pi.add_apply, hi0, hi1, hi2, hi12]
    set u₁ := P.mulVec (Pi.single j₁ 1) i
    set u₂ := P.mulVec (Pi.single j₂ 1) i
    calc 0 + 1 + (u₁ + 0) + (u₂ + 0) + (u₁ + u₂ + 0)
        = (u₁ + u₁) + (u₂ + u₂) + 1 := by ring
      _ = 1 := by rw [h2z u₁, h2z u₂, zero_add, zero_add]
  refine ⟨hdiff, fun L c => ?_⟩
  by_contra hall
  push Not at hall
  have h0 := hall 0
  have h1 := hall (Pi.single j₁ 1)
  have h2 := hall (Pi.single j₂ 1)
  have h12 := hall (Pi.single j₁ 1 + Pi.single j₂ 1)
  rw [h0, h1, h2, h12, map_zero, map_add] at hdiff
  set l₁ := L (Pi.single j₁ 1)
  set l₂ := L (Pi.single j₂ 1)
  have hzero : (0 + c) + (l₁ + c) + (l₂ + c) + (l₁ + l₂ + c) = 0 := by
    calc (0 + c) + (l₁ + c) + (l₂ + c) + (l₁ + l₂ + c)
        = (l₁ + l₁) + (l₂ + l₂) + (c + c) + (c + c) := by ring
      _ = 0 := by rw [h2z l₁, h2z l₂, h2z c]; simp
  rw [hzero] at hdiff
  exact (by decide : (0 : ZMod 2) ≠ 1) hdiff

/-- **Transcript refinement affine dimension (`66X` Loop 5):**
fixing any `m_eq` binary linear equations `M a = rhs` on `𝔽₂^r` leaves every nonempty realized
fiber as a coset of `W = ker M` with `r - m_eq ≤ dim W` and cardinality `2^{dim W} ≥ 2^{r - m_eq}`. -/
theorem transcript_refinement_affine_dim {r m_eq : ℕ}
    (M : Matrix (Fin m_eq) (Fin r) (ZMod 2)) (rhs : Fin m_eq → ZMod 2)
    (a₀ : Fin r → ZMod 2) (ha₀ : M.mulVec a₀ = rhs) :
    let W := LinearMap.ker (Matrix.mulVecLin M)
    r - m_eq ≤ Module.finrank (ZMod 2) W ∧
    ((Finset.univ : Finset (Fin r → ZMod 2)).filter (fun a => M.mulVec a = rhs)).card =
      2 ^ Module.finrank (ZMod 2) W ∧
    2 ^ (r - m_eq) ≤
      ((Finset.univ : Finset (Fin r → ZMod 2)).filter (fun a => M.mulVec a = rhs)).card := by
  intro W
  have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
  have hdom : Module.finrank (ZMod 2) (Fin r → ZMod 2) = r := by simp
  have hrng : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin M)) ≤ m_eq := by
    calc Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin M))
        ≤ Module.finrank (ZMod 2) (Fin m_eq → ZMod 2) := Submodule.finrank_le _
      _ = m_eq := by simp
  have hdim : r - m_eq ≤ Module.finrank (ZMod 2) W := by
    change r - m_eq ≤ Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin M))
    omega
  have hcard : ((Finset.univ : Finset (Fin r → ZMod 2)).filter (fun a => M.mulVec a = rhs)).card =
      2 ^ Module.finrank (ZMod 2) W := by
    let _ : Fintype W := Fintype.ofFinite W
    have hbij : ((Finset.univ : Finset (Fin r → ZMod 2)).filter (fun a => M.mulVec a = rhs)).card =
        Fintype.card W := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun a ha => ⟨a - a₀, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
          (Finset.mem_filter.1 ha).2, ha₀, sub_self]⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ hEq
        have h := congrArg Subtype.val hEq
        dsimp only at h
        exact sub_left_inj.1 h
      · intro w _
        refine ⟨a₀ + w.1, ?_, Subtype.ext (add_sub_cancel_left a₀ w.1)⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hw : M.mulVec w.1 = 0 := w.2
        rw [Matrix.mulVec_add, ha₀, hw, add_zero]
    rw [hbij, Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card]
  refine ⟨hdim, hcard, ?_⟩
  rw [hcard]
  exact Nat.pow_le_pow_right (by norm_num) hdim

/-- **Short-transcript saturation from refinement cell bias (`66X` Loop 5):**
if a transcript event `T` partitions into disjoint cells `D_c` on each of which the label sign
`(-1)^F` has bias `≤ ε < 1`, and the global label bias is also `≤ ε`, then BOTH labels realize `T`
with conditional probability ratio sandwiched between `(1 - ε)/(1 + ε)` and `(1 + ε)/(1 - ε)`. -/
theorem short_transcript_saturation {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq Ω]
    (F : Ω → ZMod 2) (T : Finset Ω) (cells : Finset ι) (D : ι → Finset Ω)
    (hpart : T = cells.biUnion D)
    (hdisj : (cells : Set ι).PairwiseDisjoint D)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hcell_bias : ∀ c ∈ cells,
      |∑ a ∈ D c, (-1 : ℝ) ^ (F a).val| ≤ ε * (D c).card)
    (hglob_bias : |∑ a : Ω, (-1 : ℝ) ^ (F a).val| ≤ ε * (Fintype.card Ω : ℝ))
    (hΩ_pos : 0 < Fintype.card Ω)
    (σ : ZMod 2) :
    ((1 - ε) / (1 + ε)) * ((T.card : ℝ) / (Fintype.card Ω : ℝ)) ≤
      (((T.filter (fun a => F a = σ)).card : ℝ) /
        (((Finset.univ : Finset Ω).filter (fun a => F a = σ)).card : ℝ)) ∧
    (((T.filter (fun a => F a = σ)).card : ℝ) /
        (((Finset.univ : Finset Ω).filter (fun a => F a = σ)).card : ℝ)) ≤
      ((1 + ε) / (1 - ε)) * ((T.card : ℝ) / (Fintype.card Ω : ℝ)) := by
  have hT_bias : |∑ a ∈ T, (-1 : ℝ) ^ (F a).val| ≤ ε * (T.card : ℝ) := by
    rw [hpart, Finset.sum_biUnion hdisj, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.mul_sum]
    calc |∑ c ∈ cells, ∑ a ∈ D c, (-1 : ℝ) ^ (F a).val|
        ≤ ∑ c ∈ cells, |∑ a ∈ D c, (-1 : ℝ) ^ (F a).val| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ cells, ε * (D c).card := Finset.sum_le_sum hcell_bias
  have hfiber_bounds : ∀ (S : Finset Ω),
      |∑ a ∈ S, (-1 : ℝ) ^ (F a).val| ≤ ε * (S.card : ℝ) →
      ((1 - ε) / 2) * (S.card : ℝ) ≤ ((S.filter (fun a => F a = σ)).card : ℝ) ∧
      ((S.filter (fun a => F a = σ)).card : ℝ) ≤ ((1 + ε) / 2) * (S.card : ℝ) := by
    intro S hS
    have hsplit : ∑ a ∈ S, (-1 : ℝ) ^ (F a).val =
        ((S.filter (fun a => F a = 0)).card : ℝ) - ((S.filter (fun a => F a = 1)).card : ℝ) := by
      have hunion : S = S.filter (fun a => F a = 0) ∪ S.filter (fun a => F a = 1) := by
        ext a; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro ha; rcases zmod2_eq_zero_or_one (F a) with h0 | h1
          · exact Or.inl ⟨ha, h0⟩
          · exact Or.inr ⟨ha, h1⟩
        · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      have hdj : Disjoint (S.filter (fun a => F a = 0)) (S.filter (fun a => F a = 1)) :=
        Finset.disjoint_filter.2 fun _ _ h0 h1 => (by decide : (0 : ZMod 2) ≠ 1) (h0.symm.trans h1)
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdj]
      have h0 : ∑ a ∈ S.filter (fun a => F a = 0), (-1 : ℝ) ^ (F a).val =
          ((S.filter (fun a => F a = 0)).card : ℝ) := by
        calc _ = ∑ _a ∈ S.filter (fun a => F a = 0), (1 : ℝ) :=
              Finset.sum_congr rfl fun a ha => by
                rw [(Finset.mem_filter.1 ha).2, show (0 : ZMod 2).val = 0 from rfl]; norm_num
          _ = _ := by simp
      have h1 : ∑ a ∈ S.filter (fun a => F a = 1), (-1 : ℝ) ^ (F a).val =
          -((S.filter (fun a => F a = 1)).card : ℝ) := by
        calc _ = ∑ _a ∈ S.filter (fun a => F a = 1), (-1 : ℝ) :=
              Finset.sum_congr rfl fun a ha => by
                rw [(Finset.mem_filter.1 ha).2, show (1 : ZMod 2).val = 1 from rfl]; norm_num
          _ = _ := by simp
      rw [h0, h1]; ring
    have hcard_sum : ((S.filter (fun a => F a = 0)).card : ℝ) +
        ((S.filter (fun a => F a = 1)).card : ℝ) = (S.card : ℝ) := by
      have hunion : S = S.filter (fun a => F a = 0) ∪ S.filter (fun a => F a = 1) := by
        ext a; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro ha; rcases zmod2_eq_zero_or_one (F a) with h0 | h1
          · exact Or.inl ⟨ha, h0⟩
          · exact Or.inr ⟨ha, h1⟩
        · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      have hdj : Disjoint (S.filter (fun a => F a = 0)) (S.filter (fun a => F a = 1)) :=
        Finset.disjoint_filter.2 fun _ _ h0 h1 => (by decide : (0 : ZMod 2) ≠ 1) (h0.symm.trans h1)
      have hnat : (S.filter (fun a => F a = 0)).card + (S.filter (fun a => F a = 1)).card = S.card := by
        rw [← Finset.card_union_of_disjoint hdj, ← hunion]
      exact_mod_cast hnat
    rw [hsplit, abs_le] at hS
    rcases zmod2_eq_zero_or_one σ with rfl | rfl <;> constructor <;> linarith
  have hT_f := hfiber_bounds T hT_bias
  have hΩ_f := hfiber_bounds Finset.univ (by simpa [Finset.card_univ] using hglob_bias)
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hΩR : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.2 hΩ_pos
  have hden_pos : (0 : ℝ) < (((Finset.univ : Finset Ω).filter (fun a => F a = σ)).card : ℝ) := by
    have : 0 < ((1 - ε) / 2) * (Fintype.card Ω : ℝ) := by positivity
    simpa [Finset.card_univ] using lt_of_lt_of_le this hΩ_f.1
  simp only [Finset.card_univ] at hΩ_f
  constructor
  · rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h1p hΩR) hden_pos]
    nlinarith [hT_f.1, hΩ_f.2]
  · rw [div_mul_div_comm, div_le_div_iff₀ hden_pos (mul_pos h1m hΩR)]
    nlinarith [hT_f.2, hΩ_f.1]

/-- **Headline Theorem `cert_or_sep` (`66X` Loops 4–5):**
Unified algebraic separation core combining:
1. Invertible nonlinear mixed-residue change of variables `virtPhi` preserving `(12)` uniquely;
2. Genuine coordinatewise nonlinearity of every distinguished score `virtY P J · i`;
3. Affine refinement dimension `≥ r - m_eq` and `((1-ε)/(1+ε), (1+ε)/(1-ε))` short-transcript
   saturation for any table with cell bias `≤ ε < 1`;
4. Distance `≥ 1/2 - δ/2` from every `(w, g)`-certified OR, sound-subset mass `≤ δ`, and
   multi-bank union bound `M (η + δ) ≥ 1/2 - δ/2 - η` for any residual OR `V` with correlation
   `≤ δ` against the certified bank (as supplied by `(10)–(11)` on random affine graphs over `virtPhi`). -/
theorem cert_or_sep {r ℓ : ℕ}
    (P : Matrix (Fin ℓ) (Fin r) (ZMod 2))
    (piv : Fin ℓ ↪ Fin r) (P_piv_inv : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2))
    (hinvL : P_piv_inv * pivSubmatrix P piv = 1)
    (hinvR : pivSubmatrix P piv * P_piv_inv = 1)
    (J : Finset (Fin r)) (hJ : ∀ i : Fin ℓ, piv i ∉ J)
    {j₁ j₂ : Fin r} (hj₁ : j₁ ∈ J) (hj₂ : j₂ ∈ J) (hne : j₁ ≠ j₂)
    (V : (Fin r → ZMod 2) → Prop) [DecidablePred V]
    (δ : ℝ)
    (hV0 : |∑ a : Fin r → ZMod 2, ((2 : ℝ) ^ r)⁻¹ * (1 - 2 * ind V a)| ≤ δ) :
    let Φ := virtPhi P piv P_piv_inv hinvL hinvR J hJ
    (Function.Bijective Φ) ∧
    (∀ i : Fin ℓ, ∀ (L : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2) (c : ZMod 2),
      ∃ a : Fin r → ZMod 2, virtY P J a i ≠ L a + c) ∧
    (∀ {m_eq : ℕ} (M : Matrix (Fin m_eq) (Fin r) (ZMod 2)) (rhs : Fin m_eq → ZMod 2)
      (a₀ : Fin r → ZMod 2), M.mulVec a₀ = rhs →
      2 ^ (r - m_eq) ≤
        ((Finset.univ : Finset (Fin r → ZMod 2)).filter (fun a => M.mulVec a = rhs)).card) ∧
    (∀ (U : (Fin r → ZMod 2) → Prop) [DecidablePred U],
      |∑ a : Fin r → ZMod 2, ((2 : ℝ) ^ r)⁻¹ * (1 - 2 * ind (fun x => V x ≠ U x) a)| ≤ δ →
      (1 / 2 - δ / 2 ≤ ∑ a : Fin r → ZMod 2, ((2 : ℝ) ^ r)⁻¹ * ind (fun x => V x ≠ U x) a) ∧
      ((∀ a, U a → V a) → ∑ a : Fin r → ZMod 2, ((2 : ℝ) ^ r)⁻¹ * ind U a ≤ δ)) ∧
    (∀ {M_b : ℕ} (U : Fin M_b → (Fin r → ZMod 2) → Prop) [∀ j, DecidablePred (U j)] (η : ℝ),
      (∀ j : Fin M_b,
        |∑ a : Fin r → ZMod 2, ((2 : ℝ) ^ r)⁻¹ * (1 - 2 * ind (fun x => V x ≠ U j x) a)| ≤ δ) →
      (∑ a : Fin r → ZMod 2, ((2 : ℝ) ^ r)⁻¹ * ind (fun x => V x ≠ ∃ j : Fin M_b, U j x) a ≤ η) →
      1 / 2 - δ / 2 - η ≤ (M_b : ℝ) * (η + δ)) := by
  intro Φ
  have hμ0 : ∀ _a : Fin r → ZMod 2, (0 : ℝ) ≤ ((2 : ℝ) ^ r)⁻¹ := fun _ => by positivity
  have hμ1 : ∑ _a : Fin r → ZMod 2, ((2 : ℝ) ^ r)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  have hdist := cert_distance_and_multibank_lower_bound (fun _ => ((2 : ℝ) ^ r)⁻¹) hμ0 hμ1 V δ hV0
  refine ⟨Φ.bijective, fun i => (virtY_nonlinear P J hj₁ hj₂ hne i).2,
    fun M rhs a₀ ha₀ => (transcript_refinement_affine_dim M rhs a₀ ha₀).2.2, hdist.1, hdist.2⟩

/-- **Exact parity-block saturation conditioned on all virtual equations `(12)` + raw probes (`66X` Loop 5):**
if `B₀` is a parity block of size `d₀ + 1` disjoint from the pivot columns `piv` and from `J`,
then conditioned on ANY fixed assignment to `J`, ANY virtual outputs `y = virtY P J a`, AND ANY
set `Q` of at most `d₀` raw coordinate probes, the parity bit `L(a) = ∑_{k ∈ B₀} a_k` is
**EXACTLY balanced** (`#{a in fiber | L a = 0} = #{a in fiber | L a = 1}`). -/
theorem parity_block_exact_saturation_with_or_gap {r ℓ : ℕ}
    (P : Matrix (Fin ℓ) (Fin r) (ZMod 2))
    (piv : Fin ℓ ↪ Fin r) (P_piv_inv : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2))
    (hinvR : pivSubmatrix P piv * P_piv_inv = 1)
    (J B₀ Q : Finset (Fin r))
    (hJ_piv : ∀ i : Fin ℓ, piv i ∉ J)
    (hB_piv : ∀ i : Fin ℓ, piv i ∉ B₀)
    (hQ_piv : ∀ i : Fin ℓ, piv i ∉ Q)
    (hB_J : Disjoint B₀ J)
    (hQ_lt : Q.card < B₀.card)
    (a_J : Fin r → ZMod 2) (y_fix : Fin ℓ → ZMod 2) (a_Q : Fin r → ZMod 2) :
    let fiber : Finset (Fin r → ZMod 2) := Finset.univ.filter fun a =>
      (∀ j ∈ J, a j = a_J j) ∧ virtY P J a = y_fix ∧ (∀ q ∈ Q, a q = a_Q q)
    let L : (Fin r → ZMod 2) → ZMod 2 := fun a => ∑ k ∈ B₀, a k
    (fiber.filter (fun a => L a = 0)).card = (fiber.filter (fun a => L a = 1)).card := by
  classical
  intro fiber L
  -- Pick a free bit `k₀ ∈ B₀ \ Q`, which is automatically outside `J` and outside `range piv`.
  have hfree : (B₀ \ Q).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle : B₀.card ≤ Q.card := Finset.card_le_card fun x hx => by
      by_contra hq
      have : x ∈ B₀ \ Q := Finset.mem_sdiff.2 ⟨hx, hq⟩
      rw [hemp] at this; exact Finset.notMem_empty x this
    omega
  obtain ⟨k₀, hk₀⟩ := hfree
  have hk₀B : k₀ ∈ B₀ := (Finset.mem_sdiff.1 hk₀).1
  have hk₀Q : k₀ ∉ Q := (Finset.mem_sdiff.1 hk₀).2
  have hk₀J : k₀ ∉ J := Finset.disjoint_left.1 hB_J hk₀B
  have hk₀piv : ∀ i : Fin ℓ, piv i ≠ k₀ := fun i h => hB_piv i (h ▸ hk₀B)
  -- Define compensation vector `δ ∈ ker P` with `δ k₀ = 1` and `δ` supported ONLY on `{k₀} ∪ range piv`.
  let col_k0 : Fin ℓ → ZMod 2 := fun i => P i k₀
  let comp : Fin ℓ → ZMod 2 := P_piv_inv.mulVec col_k0
  let δ : Fin r → ZMod 2 := fun k =>
    if k = k₀ then 1
    else if hk : ∃ i : Fin ℓ, piv i = k then comp (Classical.choose hk)
    else 0
  have hδ_k0 : δ k₀ = 1 := by simp [δ]
  have hδ_piv : ∀ j : Fin ℓ, δ (piv j) = comp j := by
    intro j
    have hne : piv j ≠ k₀ := hk₀piv j
    have hex : ∃ i : Fin ℓ, piv i = piv j := ⟨j, rfl⟩
    simp only [δ, ite_eq_right hne, dite_eq_left hex]
    exact congrArg comp (piv.injective (Classical.choose_spec hex))
  have hδ_off : ∀ k : Fin r, k ≠ k₀ → (∀ i : Fin ℓ, piv i ≠ k) → δ k = 0 := by
    intro k h1 h2
    have hnot : ¬ ∃ i : Fin ℓ, piv i = k := fun ⟨i, hi⟩ => h2 i hi
    simp [δ, h1, hnot]
  have hPδ : P.mulVec δ = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    let S_piv : Finset (Fin r) := Finset.univ.image piv
    have hk₀_not_piv : k₀ ∉ S_piv := by
      intro hm; rcases Finset.mem_image.1 hm with ⟨j, _, hj⟩; exact hk₀piv j hj
    have hsub : insert k₀ S_piv ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert hk₀_not_piv, hδ_k0, mul_one,
        Finset.sum_image (fun j₁ _ j₂ _ h => piv.injective h)]
      have hcomp_sum : ∑ j : Fin ℓ, P i (piv j) * δ (piv j) = col_k0 i := by
        have : ∑ j : Fin ℓ, P i (piv j) * δ (piv j) = (pivSubmatrix P piv).mulVec comp i := by
          simp only [Matrix.mulVec, dotProduct, pivSubmatrix]
          exact Finset.sum_congr rfl fun j _ => by rw [hδ_piv j]
        rw [this]; dsimp only [comp]
        rw [Matrix.mulVec_mulVec, hinvR, Matrix.one_mulVec]
      rw [hcomp_sum]; dsimp only [col_k0]
      rcases zmod2_eq_zero_or_one (P i k₀) with h | h <;> rw [h] <;> decide
    · intro k _ hnot
      have h1 : k ≠ k₀ := fun h => hnot (h ▸ Finset.mem_insert_self k₀ S_piv)
      have h2 : ∀ j : Fin ℓ, piv j ≠ k := fun j hj =>
        hnot (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩))
      rw [hδ_off k h1 h2, mul_zero]
  have hδ_J : ∀ j ∈ J, δ j = 0 := fun j hj =>
    hδ_off j (fun h => hk₀J (h ▸ hj)) (fun i hi => hJ_piv i (hi ▸ hj))
  have hδ_Q : ∀ q ∈ Q, δ q = 0 := fun q hq =>
    hδ_off q (fun h => hk₀Q (h ▸ hq)) (fun i hi => hQ_piv i (hi ▸ hq))
  have hLδ : L δ = 1 := by
    unfold L
    rw [Finset.sum_eq_single k₀]
    · exact hδ_k0
    · intro k hkB hne
      exact hδ_off k hne (fun i hi => hB_piv i (hi ▸ hkB))
    · intro h; exact absurd hk₀B h
  have hL_add : ∀ a : Fin r → ZMod 2, L (a + δ) = L a + 1 := by
    intro a; simp only [L, Pi.add_apply, Finset.sum_add_distrib, hLδ]
  have hfiber_pres : ∀ a : Fin r → ZMod 2, a ∈ fiber → a + δ ∈ fiber := by
    intro a ha
    rcases (Finset.mem_filter.1 ha).2 with ⟨haJ, haY, haQ⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro j hj; simp [Pi.add_apply, hδ_J j hj, haJ j hj]
    · funext i
      unfold virtY
      have hZ_eq : virtIndZ J (a + δ) = virtIndZ J a := by
        unfold virtIndZ virtZ
        congr 2
        refine Finset.sum_congr rfl fun j hj => by simp [Pi.add_apply, hδ_J j hj]
      rw [Matrix.mulVec_add, hPδ, add_zero, hZ_eq]
      exact congrFun haY i
    · intro q hq; simp [Pi.add_apply, hδ_Q q hq, haQ q hq]
  have hδ_inv : ∀ a : Fin r → ZMod 2, (a + δ) + δ = a := by
    intro a; funext k; simp only [Pi.add_apply, add_assoc]
    have h2 : δ k + δ k = 0 := by rcases zmod2_eq_zero_or_one (δ k) with h | h <;> rw [h] <;> decide
    rw [h2, add_zero]
  -- `a ↦ a + δ` is a fixed-point-free involution on `fiber` swapping `L a = 0` and `L a = 1`!
  refine Finset.card_bij (fun a _ => a + δ) ?_ ?_ ?_
  · intro a ha
    rcases Finset.mem_filter.1 ha with ⟨haf, haL⟩
    exact Finset.mem_filter.2 ⟨hfiber_pres a haf, by rw [hL_add, haL, zero_add]⟩
  · intro a₁ _ a₂ _ hEq; exact add_right_cancel hEq
  · intro b hb
    rcases Finset.mem_filter.1 hb with ⟨hbf, hbL⟩
    refine ⟨b + δ, ?_, hδ_inv b⟩
    refine Finset.mem_filter.2 ⟨hfiber_pres b hbf, ?_⟩
    rw [hL_add, hbL]; decide

end NonlinearVirtResAndCertOrSep

end RhoFloor.Round67L.Lane64X66X
