module

public import RhoFloor.Frontier.Track76Vamos

@[expose] public section
noncomputable section
namespace RhoFloor.Track76.Matus

abbrev Mask := BitVec 4
abbrev Table := Mask → ℤ

/-- Integral rays, ordered as the Shannon endpoint and the two
Ingleton endpoints multiplied by 16 and 10. -/
def ray (t : Fin 3) (x : Mask) : ℤ :=
  let n : ℤ := if t = 0 then 1 else if t = 1 then 16 else 10
  let r := if t = 0 then 1 else n-1
  match x.toNat with
  | 0 => 0
  | 1 | 2 | 4 | 8 => 2*r
  | 5 => if t = 2 then 6*r-3*n else 3*n
  | 3 | 6 | 9 | 10 => 3*n
  | _ => 4*r

def ic (f : Table) (a b c : Mask) :=
  f (a ||| c) + f (b ||| c) - f c - f (a ||| b ||| c)

def singleton (i : Fin 4) : Mask := 1 <<< i.val

abbrev intRows (f : Table) (a b c d : Mask) :=
  let z := ic f 2 4 1 + ic f 1 2 4
  let u := ic f b c a + ic f a b c
  let g := ic f a b c + ic f a b d + ic f c d 0 - ic f a b 0
  let g₀ := ic f 1 2 4 + ic f 1 2 8 + ic f 4 8 0 - ic f 1 2 0
  g₀ ≤ g ∧ z ≤ u ∧ ic f 1 4 2 + z ≤ ic f a c b + u

theorem ray_poly : ∀ t : Fin 3, ray t 0 = 0 ∧
    (∀ a b, ray t a ≤ ray t (a ||| b)) ∧ (∀ a b c, 0 ≤ ic (ray t) a b c) := by
  decide +kernel

theorem ray_orders : ∀ t : Fin 3, ∀ i j k l : Fin 4,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    intRows (ray t) (singleton i) (singleton j) (singleton k) (singleton l) := by
  decide +kernel

def mix (t : Fin 3) (x y : ℝ) : Rank 4 := fun i => x * ray 0 i + y * ray t i

theorem mix_info (t : Fin 3) (x y : ℝ) (a b c : Mask) :
    cmi (mix t x y) a b c = x * ic (ray 0) a b c + y * ic (ray t) a b c := by
  unfold cmi mix ic
  push_cast
  ring

theorem mix_poly (t : Fin 3) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Poly (mix t x y) := by
  constructor
  · unfold mix; rw [(ray_poly 0).1,(ray_poly t).1]; simp
  · intro a b
    exact add_le_add (mul_le_mul_of_nonneg_left (Int.cast_le.mpr ((ray_poly 0).2.1 a b)) hx)
      (mul_le_mul_of_nonneg_left (Int.cast_le.mpr ((ray_poly t).2.1 a b)) hy)
  intro a b c
  rw [mix_info]
  exact add_nonneg (mul_nonneg hx (by exact_mod_cast (ray_poly 0).2.2 a b c))
    (mul_nonneg hy (by exact_mod_cast (ray_poly t).2.2 a b c))

def test (f : Rank 4) (s : ℕ) (a b c d : Mask) :=
  s * (cmi f a b c + cmi f a b d + cmi f c d 0 - cmi f a b 0) +
    cmi f a c b + s*((s:ℝ)+1)/2*(cmi f b c a + cmi f a b c)

theorem order_minimum (t : Fin 3) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (s : ℕ) (hs : 1 ≤ s) (a b c d : Mask)
    (h0 : intRows (ray 0) a b c d) (ht : intRows (ray t) a b c d) :
    test (mix t x y) s 1 2 4 8 ≤ test (mix t x y) s a b c d := by
  have h : (1:ℝ) ≤ s := by exact_mod_cast hs
  have ht' : 0 ≤ s*((s:ℝ)+1)/2 - 1 := by nlinarith
  have row (u : Fin 3) (hu : intRows (ray u) a b c d) :
      let g := fun a b c d => ((ic (ray u) a b c + ic (ray u) a b d +
        ic (ray u) c d 0 - ic (ray u) a b 0 : ℤ) : ℝ)
      let z := fun a b c => ((ic (ray u) b c a + ic (ray u) a b c : ℤ) : ℝ)
      (s:ℝ)*g 1 2 4 8 + ic (ray u) 1 4 2 + s*((s:ℝ)+1)/2*z 1 2 4 ≤
        (s:ℝ)*g a b c d + ic (ray u) a c b + s*((s:ℝ)+1)/2*z a b c := by
    obtain ⟨hg,hz,hu⟩ := hu
    have p := mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ) |>.mpr hg) (by linarith : 0 ≤ (s:ℝ))
    have q := mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ) |>.mpr hz) ht'
    have r := Int.cast_le (R := ℝ) |>.mpr hu
    dsimp
    push_cast at p q r ⊢
    linarith
  have u := mul_le_mul_of_nonneg_left (row 0 h0) hx
  have v := mul_le_mul_of_nonneg_left (row t ht) hy
  unfold test
  simp only [mix_info]
  push_cast at u v ⊢
  linarith only [add_le_add u v]

end RhoFloor.Track76.Matus
