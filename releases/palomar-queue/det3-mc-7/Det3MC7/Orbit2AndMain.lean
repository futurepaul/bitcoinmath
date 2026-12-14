module

public import Det3MC7.CubicAndOrbits13

/-!
# Orbit 2 (`a + e = 1`) Lower Bound and Flagship Theorem `MC(det₃) ≥ 7`

Proves:
- Orbit 2 lower bound `Internal.mc_det3_rk2_a1_ge_6`: `MC(det₃|_{a+e=1}) ≥ 6`,
  closing all 5 branches of `penultimate_gate_kernel_dichotomy` via 12-orbit
  symmetry compression, dual cubic witnesses, rank-triple `(2, 4, 6)`/`(2, 4, 4)`
  analysis, and the pure-algebra 5-variable refutation `no_3gate_F0_and_Q1`.
- Flagship Theorem `Internal.mc_det3_ge_7`: `MC(det₃) ≥ 7` over unrestricted
  arbitrary-depth Boolean XOR–AND circuits via `GL₃(𝔽₂) × GL₃(𝔽₂)` Gate-0
  normalization into the three canonical hyperplane orbits.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Det3MC7

open scoped BigOperators Matrix

/-! ## Section 4.3: Orbit 2 Lower Bound (`mc_det3_rk2_a1_ge_6`) — `6 ≤ MC(det₃|_{a+e=1}) ≤ 7` -/

/-- `Bool` truth-table evaluator for `det3_rk2_a1` (`![a, b, c, d, f, g, h, i]`, `e = a + 1`). -/
def rk2Bool (m : Nat) : Bool :=
  let a := bit8 m 0; let b := bit8 m 1; let c := bit8 m 2; let d := bit8 m 3
  let f := bit8 m 4; let g := bit8 m 5; let h := bit8 m 6; let i := bit8 m 7
  xor (xor (b && d && i) (a && f && h))
      (xor (b && f && g) (xor (c && d && h) ((!a) && c && g)))

lemma det3_rk2_a1_eq_rk2Bool (x : Vec 8) :
    det3_rk2_a1 x = boolToZ2 (rk2Bool (vecToFin256 x).val) := by
  have hb0 : boolToZ2 (bit8 (vecToFin256 x).val 0) = x 0 := vecToFin256_bit8 x 0
  have hb1 : boolToZ2 (bit8 (vecToFin256 x).val 1) = x 1 := vecToFin256_bit8 x 1
  have hb2 : boolToZ2 (bit8 (vecToFin256 x).val 2) = x 2 := vecToFin256_bit8 x 2
  have hb3 : boolToZ2 (bit8 (vecToFin256 x).val 3) = x 3 := vecToFin256_bit8 x 3
  have hb4 : boolToZ2 (bit8 (vecToFin256 x).val 4) = x 4 := vecToFin256_bit8 x 4
  have hb5 : boolToZ2 (bit8 (vecToFin256 x).val 5) = x 5 := vecToFin256_bit8 x 5
  have hb6 : boolToZ2 (bit8 (vecToFin256 x).val 6) = x 6 := vecToFin256_bit8 x 6
  have hb7 : boolToZ2 (bit8 (vecToFin256 x).val 7) = x 7 := vecToFin256_bit8 x 7
  have hnot : ∀ b : Bool, boolToZ2 (!b) = boolToZ2 b + 1 := fun b => by cases b <;> decide
  simp only [rk2Bool, boolToZ2_xor, boolToZ2_and, hnot]
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  simp only [det3_rk2_a1]
  have ha0 : x 0 * (x 0 + 1) = 0 := by
    calc x 0 * (x 0 + 1) = x 0 * x 0 + x 0 := by ring
      _ = x 0 + x 0 := by rw [zmod2_mul_self]
      _ = 0 := zmod2_add_self _
  calc x 0 * ((x 0 + 1) * x 7 + x 4 * x 6) + x 1 * (x 3 * x 7 + x 4 * x 5) +
        x 2 * (x 3 * x 6 + (x 0 + 1) * x 5)
      = (x 0 * (x 0 + 1)) * x 7 + (x 1 * x 3 * x 7 + x 0 * x 4 * x 6 +
        (x 1 * x 4 * x 5 + (x 2 * x 3 * x 6 + (x 0 + 1) * x 2 * x 5))) := by ring
    _ = _ := by rw [ha0, zero_mul, zero_add]

def rk2DerivBool (h x : Nat) : Bool := xor (rk2Bool (x ^^^ h)) (rk2Bool x)

lemma rk2_f2Deriv_eq_bool (h x : Vec 8) :
    f2Deriv h det3_rk2_a1 x = boolToZ2 (rk2DerivBool (vecToFin256 h).val (vecToFin256 x).val) := by
  have hadd : vecToFin256 (x + h) = fin256Xor (vecToFin256 x) (vecToFin256 h) := by
    have h1 := fin256ToVec_xor (vecToFin256 x) (vecToFin256 h)
    rw [fin256ToVec_vecToFin256, fin256ToVec_vecToFin256] at h1
    rw [← h1, vecToFin256_fin256ToVec]
  simp only [f2Deriv, rk2DerivBool, boolToZ2_xor, det3_rk2_a1_eq_rk2Bool, hadd, fin256Xor]

def rk2DerivPolarBool (h : Fin 256) (i j : Fin 8) : Bool :=
  xor (xor (rk2DerivBool h.val ((1 <<< i.val) ^^^ (1 <<< j.val))) (rk2DerivBool h.val (1 <<< i.val)))
      (xor (rk2DerivBool h.val (1 <<< j.val)) (rk2DerivBool h.val 0))

lemma rk2_polarMat_eq_bool (h : Fin 256) (i j : Fin 8) :
    polarMat (f2Deriv (fin256ToVec h) det3_rk2_a1) i j = boolToZ2 (rk2DerivPolarBool h i j) := by
  have hsingle : ∀ k : Fin 8, (vecToFin256 (Pi.single k 1)).val = 1 <<< k.val := fun k => by
    fin_cases k <;> decide
  have hzero : (vecToFin256 0).val = 0 := by decide
  have hadd : (vecToFin256 (Pi.single i 1 + Pi.single j 1)).val = (1 <<< i.val) ^^^ (1 <<< j.val) := by
    have h1 := fin256ToVec_xor (vecToFin256 (Pi.single i 1)) (vecToFin256 (Pi.single j 1))
    rw [fin256ToVec_vecToFin256, fin256ToVec_vecToFin256] at h1
    have h2 : vecToFin256 (Pi.single i 1 + Pi.single j 1) =
        fin256Xor (vecToFin256 (Pi.single i 1)) (vecToFin256 (Pi.single j 1)) := by
      rw [← h1, vecToFin256_fin256ToVec]
    rw [h2]; simp only [fin256Xor, hsingle]
  simp only [polarMat, polarForm, rk2_f2Deriv_eq_bool, vecToFin256_fin256ToVec, hsingle, hzero,
    hadd, rk2DerivPolarBool, boolToZ2_xor]
  ring

lemma isCubic_det3_rk2_a1 : IsCubic det3_rk2_a1 := by
  have heq : det3_rk2_a1 =
      (fun x : Vec 8 => x 1 * x 3 * x 7) + (fun x => x 0 * x 4 * x 6) +
      (fun x => x 1 * x 4 * x 5) + (fun x => x 2 * x 3 * x 6) +
      (fun x => x 0 * x 2 * x 5) + (fun x => x 2 * x 5) := by
    ext x; simp only [det3_rk2_a1, Pi.add_apply]
    have ha0 : x 0 * (x 0 + 1) = 0 := by
      calc x 0 * (x 0 + 1) = x 0 * x 0 + x 0 := by ring
        _ = x 0 + x 0 := by rw [zmod2_mul_self]
        _ = 0 := zmod2_add_self _
    calc x 0 * ((x 0 + 1) * x 7 + x 4 * x 6) + x 1 * (x 3 * x 7 + x 4 * x 5) +
          x 2 * (x 3 * x 6 + (x 0 + 1) * x 5)
        = (x 0 * (x 0 + 1)) * x 7 + (x 1 * x 3 * x 7 + x 0 * x 4 * x 6 +
          x 1 * x 4 * x 5 + x 2 * x 3 * x 6 + x 0 * x 2 * x 5 + x 2 * x 5) := by ring
      _ = _ := by rw [ha0, zero_mul, zero_add]
  rw [heq]
  exact isCubic_add (isCubic_add (isCubic_add (isCubic_add (isCubic_add
    (isCubic_coord_mul3 1 3 7) (isCubic_coord_mul3 0 4 6))
    (isCubic_coord_mul3 1 4 5)) (isCubic_coord_mul3 2 3 6))
    (isCubic_coord_mul3 0 2 5))
    (isCubic_of_isQuad (isQuad_mul_of_isAffine (isAffine_coord 2) (isAffine_coord 5)))

/-- Five affine involution generators of `Aut(det3_rk2_a1)` (order 192). -/
def rk2GenShift (g : Fin 5) : Vec 8 :=
  match g.val with
  | 0 => Pi.single 0 1
  | 1 => Pi.single 1 1
  | _ => 0

def rk2GenFun (g : Fin 5) (x : Vec 8) : Vec 8 :=
  match g.val with
  | 0 => ![x 0, x 3, x 4, x 1, x 2, x 6, x 5, x 7]
  | 1 => ![x 0 + x 3, x 1 + x 3, x 2 + x 4, x 3, x 4, x 5, x 5 + x 6, x 7]
  | 2 => ![x 0, x 1, x 2, x 3, x 4, x 0 + x 5, x 1 + x 6, x 2 + x 7]
  | 3 => ![x 0, x 1, x 0 + x 2, x 3, x 3 + x 4, x 5, x 6, x 5 + x 7]
  | _ => ![x 0, x 3, x 5, x 1, x 6, x 2, x 4, x 7]

def rk2GenLin (g : Fin 5) : Vec 8 →ₗ[ZMod 2] Vec 8 where
  toFun := rk2GenFun g
  map_add' x y := by fin_cases g <;> (ext i; fin_cases i <;> simp [rk2GenFun] <;> ring)
  map_smul' r x := by fin_cases g <;> (ext i; fin_cases i <;> simp [rk2GenFun] <;> ring)

lemma rk2GenLin_invol (g : Fin 5) (x : Vec 8) : rk2GenLin g (rk2GenLin g x) = x := by
  fin_cases g
  · ext i; fin_cases i <;> simp [rk2GenLin, rk2GenFun]
  · ext i; fin_cases i <;> simp [rk2GenLin, rk2GenFun, add_assoc, zmod2_add_self]
    rw [← add_assoc, zmod2_add_self, zero_add]
  · ext i; fin_cases i <;> simp [rk2GenLin, rk2GenFun, ← add_assoc, zmod2_add_self]
  · ext i; fin_cases i <;> simp [rk2GenLin, rk2GenFun, ← add_assoc, zmod2_add_self]
  · ext i; fin_cases i <;> simp [rk2GenLin, rk2GenFun]

lemma rk2GenLin_shift_fix (g : Fin 5) : rk2GenLin g (rk2GenShift g) = rk2GenShift g := by
  fin_cases g <;> (ext i; fin_cases i <;> decide)

lemma rk2GenAff_invol (g : Fin 5) (x : Vec 8) :
    rk2GenShift g + rk2GenLin g (rk2GenShift g + rk2GenLin g x) = x := by
  rw [map_add, rk2GenLin_shift_fix, rk2GenLin_invol, ← add_assoc, vec_add_self, zero_add]

def rk2DirFin (g : Fin 5) (m : Fin 256) : Fin 256 :=
  let b0 := bit8 m.val 0; let b1 := bit8 m.val 1; let b2 := bit8 m.val 2; let b3 := bit8 m.val 3
  let b4 := bit8 m.val 4; let b5 := bit8 m.val 5; let b6 := bit8 m.val 6; let b7 := bit8 m.val 7
  match g.val with
  | 0 => pack8 b0 b3 b4 b1 b2 b6 b5 b7
  | 1 => pack8 (xor b0 b3) (xor b1 b3) (xor b2 b4) b3 b4 b5 (xor b5 b6) b7
  | 2 => pack8 b0 b1 b2 b3 b4 (xor b0 b5) (xor b1 b6) (xor b2 b7)
  | 3 => pack8 b0 b1 (xor b0 b2) b3 (xor b3 b4) b5 b6 (xor b5 b7)
  | _ => pack8 b0 b3 b5 b1 b6 b2 b4 b7

def rk2GenFin (g : Fin 5) (m : Fin 256) : Fin 256 :=
  let s : Fin 256 := match g.val with | 0 => 1 | 1 => 2 | _ => 0
  fin256Xor s (rk2DirFin g m)

lemma rk2GenLin_fin256ToVec (g : Fin 5) (m : Fin 256) :
    rk2GenLin g (fin256ToVec m) = fin256ToVec (rk2DirFin g m) := by
  fin_cases g <;>
    (simp only [rk2GenLin, LinearMap.coe_mk, AddHom.coe_mk, rk2GenFun, rk2DirFin,
      fin256ToVec_pack8, boolToZ2_xor]
     ext i; fin_cases i <;> simp [fin256ToVec])

lemma rk2GenAff_fin256ToVec (g : Fin 5) (m : Fin 256) :
    rk2GenShift g + rk2GenLin g (fin256ToVec m) = fin256ToVec (rk2GenFin g m) := by
  rw [rk2GenLin_fin256ToVec, rk2GenFin, fin256ToVec_xor]
  congr 1
  fin_cases g <;> (ext i; fin_cases i <;> decide)

lemma rk2GenAff_preserves (g : Fin 5) (x : Vec 8) :
    det3_rk2_a1 (rk2GenShift g + rk2GenLin g x) = det3_rk2_a1 x := by
  have hdec : ∀ (g : Fin 5), ∀ m : Fin 256, rk2Bool (rk2GenFin g m).val = rk2Bool m.val :=
    fun g => forall_fin256_of_16x16 _ (by revert g; decide)
  rw [← fin256ToVec_vecToFin256 x, rk2GenAff_fin256ToVec, det3_rk2_a1_eq_rk2Bool,
    det3_rk2_a1_eq_rk2Bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec, hdec g]

def rk2DirWordFin (w : List (Fin 5)) (m : Fin 256) : Fin 256 :=
  w.foldl (fun acc g => rk2DirFin g acc) m

def rk2WordAff (w : List (Fin 5)) (x : Vec 8) : Vec 8 :=
  w.foldl (fun acc g => rk2GenShift g + rk2GenLin g acc) x

def rk2WordLin (w : List (Fin 5)) : Vec 8 →ₗ[ZMod 2] Vec 8 :=
  w.foldl (fun acc g => (rk2GenLin g).comp acc) LinearMap.id

def rk2WordShift (w : List (Fin 5)) : Vec 8 := rk2WordAff w 0

lemma rk2WordAff_append (w₁ w₂ : List (Fin 5)) (x : Vec 8) :
    rk2WordAff (w₁ ++ w₂) x = rk2WordAff w₂ (rk2WordAff w₁ x) := by
  simp only [rk2WordAff, List.foldl_append]

lemma rk2WordAff_cons (g : Fin 5) (w : List (Fin 5)) (x : Vec 8) :
    rk2WordAff (g :: w) x = rk2WordAff w (rk2GenShift g + rk2GenLin g x) := rfl

lemma rk2WordLin_append (w₁ w₂ : List (Fin 5)) (x : Vec 8) :
    rk2WordLin (w₁ ++ w₂) x = rk2WordLin w₂ (rk2WordLin w₁ x) := by
  have haux : ∀ (w : List (Fin 5)) (A : Vec 8 →ₗ[ZMod 2] Vec 8) (y : Vec 8),
      (w.foldl (fun acc g => (rk2GenLin g).comp acc) A) y = rk2WordLin w (A y) := by
    intro w; induction w with
    | nil => intro A y; rfl
    | cons g rest ih =>
      intro A y; simp only [rk2WordLin, List.foldl_cons]
      rw [ih ((rk2GenLin g).comp A) y, ih ((rk2GenLin g).comp LinearMap.id) (A y)]; rfl
  simp only [rk2WordLin, List.foldl_append]
  exact haux w₂ (w₁.foldl (fun acc g => (rk2GenLin g).comp acc) LinearMap.id) x

lemma rk2WordLin_cons (g : Fin 5) (w : List (Fin 5)) (x : Vec 8) :
    rk2WordLin (g :: w) x = rk2WordLin w (rk2GenLin g x) := by
  simpa [rk2WordLin] using rk2WordLin_append [g] w x

lemma rk2WordAff_eq (w : List (Fin 5)) (x : Vec 8) :
    rk2WordAff w x = rk2WordShift w + rk2WordLin w x := by
  induction w generalizing x with
  | nil => simp [rk2WordAff, rk2WordShift, rk2WordLin]
  | cons g rest ih =>
    rw [rk2WordAff_cons, rk2WordShift, rk2WordAff_cons, map_zero, add_zero,
      ih (rk2GenShift g + rk2GenLin g x), ih (rk2GenShift g), rk2WordLin_cons, map_add,
      ← add_assoc]

lemma rk2WordAff_preserves (w : List (Fin 5)) (x : Vec 8) :
    det3_rk2_a1 (rk2WordAff w x) = det3_rk2_a1 x := by
  induction w generalizing x with
  | nil => rfl
  | cons g rest ih => rw [rk2WordAff_cons, ih, rk2GenAff_preserves]

lemma rk2WordAff_inv (w : List (Fin 5)) (x : Vec 8) :
    rk2WordAff w.reverse (rk2WordAff w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons g rest ih =>
    rw [List.reverse_cons, rk2WordAff_cons, rk2WordAff_append, ih]
    exact rk2GenAff_invol g x

lemma rk2WordLin_inv (w : List (Fin 5)) (x : Vec 8) :
    rk2WordLin w.reverse (rk2WordLin w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons g rest ih =>
    rw [List.reverse_cons, rk2WordLin_cons, rk2WordLin_append, ih]
    exact rk2GenLin_invol g x

lemma rk2WordLin_fin256ToVec (w : List (Fin 5)) (m : Fin 256) :
    rk2WordLin w (fin256ToVec m) = fin256ToVec (rk2DirWordFin w m) := by
  induction w generalizing m with
  | nil => rfl
  | cons g rest ih => rw [rk2WordLin_cons, rk2GenLin_fin256ToVec, ih]; rfl

lemma rk2_f2Deriv_transport (w : List (Fin 5)) (h : Vec 8) :
    f2Deriv (rk2WordLin w h) det3_rk2_a1 = fun y => f2Deriv h det3_rk2_a1 (rk2WordAff w.reverse y) := by
  ext y; simp only [f2Deriv]
  have hadd : rk2WordAff w.reverse (y + rk2WordLin w h) = rk2WordAff w.reverse y + h := by
    rw [rk2WordAff_eq, rk2WordAff_eq, map_add, rk2WordLin_inv, add_assoc]
  rw [← rk2WordAff_preserves w.reverse (y + rk2WordLin w h), hadd, rk2WordAff_preserves w.reverse y]

def rk2NormWord (m : Fin 256) : List (Fin 5) :=
  match m.val with
  | 0 => []  | 1 => []  | 2 => []  | 3 => []
  | 4 => []  | 5 => [3]  | 6 => [0, 3, 0]  | 7 => [3]
  | 8 => [0]  | 9 => [0]  | 10 => [1, 0]  | 11 => [1, 0]
  | 12 => []  | 13 => [4, 1, 2]  | 14 => [0, 3, 1, 0]  | 15 => [1]
  | 16 => [0]  | 17 => [0, 3]  | 18 => [0]  | 19 => [1, 0, 3, 0]
  | 20 => [1, 0]  | 21 => [4, 1, 2]  | 22 => [1, 0]  | 23 => [0, 3, 0]
  | 24 => [3, 0]  | 25 => [0, 3]  | 26 => [3, 1, 0]  | 27 => [0, 1]
  | 28 => [3]  | 29 => [3, 0]  | 30 => [1, 0, 3]  | 31 => [3, 1, 0]
  | 32 => [4]  | 33 => [2]  | 34 => [4]  | 35 => [1, 2]
  | 36 => []  | 37 => []  | 38 => [4, 0, 2, 0]  | 39 => []
  | 40 => [0, 2]  | 41 => [2, 0]  | 42 => [1, 0, 2]  | 43 => [4, 1]
  | 44 => [0, 2, 0]  | 45 => [4]  | 46 => [0, 3, 2, 1, 0]  | 47 => []
  | 48 => []  | 49 => [2, 0, 3]  | 50 => [2, 0, 1]  | 51 => [0, 3, 0]
  | 52 => [4, 1]  | 53 => [4, 1]  | 54 => [4, 1]  | 55 => [2, 0, 3, 2, 0]
  | 56 => []  | 57 => [2, 0, 3]  | 58 => [0, 3, 1, 0]  | 59 => [2, 0]
  | 60 => [0, 1, 2, 0]  | 61 => [4, 1]  | 62 => [0, 1, 0]  | 63 => [4, 2, 1, 2]
  | 64 => [4, 0]  | 65 => [0, 2]  | 66 => [2]  | 67 => [0, 2, 0]
  | 68 => [0]  | 69 => [3, 0, 2]  | 70 => [0]  | 71 => [3, 0, 2, 0]
  | 72 => [4, 0]  | 73 => [2, 0, 2]  | 74 => [2, 1, 0]  | 75 => [1, 4, 0]
  | 76 => [3, 1, 0]  | 77 => [3, 0]  | 78 => [3, 1, 0]  | 79 => [3, 0]
  | 80 => [0]  | 81 => [0]  | 82 => [2, 0]  | 83 => [4, 0]
  | 84 => [1, 0]  | 85 => [1, 0]  | 86 => [1, 2, 0]  | 87 => [4, 2, 0]
  | 88 => [4, 2, 0]  | 89 => [0]  | 90 => [3, 2, 1, 0]  | 91 => [0]
  | 92 => [1, 0]  | 93 => [3, 2, 0, 2]  | 94 => [1, 0]  | 95 => [1, 4, 2, 0]
  | 96 => [1, 4]  | 97 => [1, 2]  | 98 => [4, 3]  | 99 => [2]
  | 100 => [1]  | 101 => [1]  | 102 => [1, 4, 0, 2, 0]  | 103 => [1]
  | 104 => [4, 1, 0]  | 105 => [0, 2]  | 106 => [1, 2, 0]  | 107 => [2, 1, 0]
  | 108 => [1]  | 109 => [3, 0, 3, 2]  | 110 => [1, 4]  | 111 => [2, 1, 2]
  | 112 => [0, 1]  | 113 => [2, 0]  | 114 => [0, 1]  | 115 => [2, 1, 0, 3, 0]
  | 116 => [1]  | 117 => [1, 2, 0, 3]  | 118 => [0, 1, 2, 0]  | 119 => [1, 0, 3, 0]
  | 120 => [4, 1, 2, 0]  | 121 => [2, 0]  | 122 => [4, 1, 0]  | 123 => [2, 0, 1]
  | 124 => [1, 2, 0]  | 125 => [3, 0, 3, 1]  | 126 => [1, 2, 0, 3]  | 127 => [1]
  | 128 => []  | 129 => [3, 2]  | 130 => [2, 0, 3]  | 131 => [3, 2, 1]
  | 132 => [2]  | 133 => [2]  | 134 => [2, 0]  | 135 => [2, 1]
  | 136 => [3, 0, 2, 0]  | 137 => [0, 3, 2, 1]  | 138 => [2, 1, 0, 3]  | 139 => [3, 2, 1]
  | 140 => [2]  | 141 => [4, 3]  | 142 => [1, 4, 3]  | 143 => [1, 2]
  | 144 => [0, 2]  | 145 => [0, 2]  | 146 => [0, 2]  | 147 => [4, 0, 3]
  | 148 => [2, 1, 0]  | 149 => [4, 3, 1]  | 150 => [1, 0, 2]  | 151 => [4, 0, 3, 1]
  | 152 => [0, 2, 0]  | 153 => [0, 2, 1]  | 154 => [1, 4, 3, 1]  | 155 => [0, 1, 2]
  | 156 => [3, 2]  | 157 => [4, 3, 1]  | 158 => [2, 1, 0]  | 159 => [2, 1]
  | 160 => [4, 2]  | 161 => [3]  | 162 => [4, 2]  | 163 => [3]
  | 164 => [2]  | 165 => [3, 2]  | 166 => [4, 1, 2, 1]  | 167 => [3, 1, 2]
  | 168 => [3]  | 169 => [4, 2, 1]  | 170 => [1, 0, 3, 1]  | 171 => [4, 1, 2]
  | 172 => [1, 2, 1]  | 173 => [4, 3, 1, 2]  | 174 => [2, 1, 4]  | 175 => [3, 2, 0]
  | 176 => [3]  | 177 => [0, 2, 1]  | 178 => [0, 1, 2]  | 179 => [1, 2, 0, 3, 0]
  | 180 => [4, 2, 1]  | 181 => [4, 3, 1, 2]  | 182 => [4, 2, 1]  | 183 => [4, 3, 2, 0]
  | 184 => [3, 0, 2]  | 185 => [0, 2]  | 186 => [3, 1, 0, 2]  | 187 => [3]
  | 188 => [0, 2, 1, 0]  | 189 => [3, 2, 0]  | 190 => [1, 0, 3, 2]  | 191 => [4, 2, 1]
  | 192 => [4, 0, 2]  | 193 => [0, 3]  | 194 => [0, 3]  | 195 => [3, 2]
  | 196 => [2, 0]  | 197 => [2, 1]  | 198 => [2, 0, 3, 0]  | 199 => [2]
  | 200 => [4, 0, 2]  | 201 => [0, 3]  | 202 => [1, 0, 3]  | 203 => [1, 4, 0, 2]
  | 204 => [1, 2]  | 205 => [3, 0, 3, 1, 2]  | 206 => [2, 0, 3, 1, 0]  | 207 => [2]
  | 208 => [0, 2]  | 209 => [0, 3, 2]  | 210 => [2, 0, 2]  | 211 => [1, 0, 3, 2, 0]
  | 212 => [2, 1, 0]  | 213 => [1, 0, 3, 2]  | 214 => [2, 1, 0]  | 215 => [0, 3, 2, 0]
  | 216 => [4, 2, 0, 2]  | 217 => [0, 3, 1, 2]  | 218 => [3, 1, 0, 3]  | 219 => [3, 2]
  | 220 => [2, 1, 0]  | 221 => [3, 0, 3]  | 222 => [2, 1, 0, 3]  | 223 => [4, 0, 2, 1]
  | 224 => [1, 4, 2]  | 225 => [3, 1]  | 226 => [4, 3, 2]  | 227 => [3, 1]
  | 228 => [2, 1]  | 229 => [3, 1, 2]  | 230 => [4, 0, 2, 1, 0]  | 231 => [3, 2]
  | 232 => [4, 1, 0, 2]  | 233 => [0, 3, 1]  | 234 => [4, 2, 1, 0]  | 235 => [3, 1]
  | 236 => [2, 1]  | 237 => [3, 2, 0]  | 238 => [0, 3, 1, 2, 0]  | 239 => [2, 1]
  | 240 => [3, 0, 1]  | 241 => [0, 3, 1, 2]  | 242 => [3, 0, 1]  | 243 => [0, 3, 2, 0]
  | 244 => [2, 1]  | 245 => [2, 1, 0]  | 246 => [0, 3, 1]  | 247 => [2, 0, 3, 0]
  | 248 => [4, 2, 1, 0]  | 249 => [0, 3, 2]  | 250 => [3, 1, 2, 0]  | 251 => [0, 2, 1]
  | 252 => [3, 1]  | 253 => [3, 0, 2]  | 254 => [1, 0, 2]  | _ => [3, 2, 1, 0]

lemma rk2NormWord_spec : ∀ m : Fin 256, m ≠ 0 →
    let r := rk2DirWordFin (rk2NormWord m) m
    r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 12 ∨ r = 36 ∨ r = 37 ∨ r = 39 ∨
    r = 47 ∨ r = 48 ∨ r = 56 ∨ r = 128 :=
  forall_fin256_of_16x16 _ (by decide)

lemma rk2DirWordFin_fix_128 (w : List (Fin 5)) : rk2DirWordFin w 128 = 128 := by
  induction w with
  | nil => rfl
  | cons g rest ih =>
    change rk2DirWordFin rest (rk2DirFin g 128) = 128
    have hg : rk2DirFin g 128 = 128 := by revert g; decide
    rw [hg, ih]

lemma rk2_rep_rank_ge_4 (r : Fin 256)
    (hr : r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 48 ∨ r = 56) :
    4 ≤ quadRank (f2Deriv (fin256ToVec r) det3_rk2_a1) := by
  have hpf : ∀ (r : Fin 256) (i j k l : Fin 8),
      (xor (xor (and (rk2DerivPolarBool r i j) (rk2DerivPolarBool r k l))
                (and (rk2DerivPolarBool r i k) (rk2DerivPolarBool r j l)))
           (and (rk2DerivPolarBool r i l) (rk2DerivPolarBool r j k)) = true) →
      4 ≤ quadRank (f2Deriv (fin256ToVec r) det3_rk2_a1) := by
    intro r i j k l hdec
    refine pf4_eq_one_imp_rank_ge_4 (polarMat (f2Deriv (fin256ToVec r) det3_rk2_a1))
      (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) i j k l ?_
    simp only [pf4, rk2_polarMat_eq_bool, ← boolToZ2_and, ← boolToZ2_xor, hdec]; rfl
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact hpf 1 2 4 5 6 (by decide)
  · exact hpf 2 3 4 5 7 (by decide)
  · exact hpf 4 0 3 5 6 (by decide)
  · exact hpf 48 0 1 2 4 (by decide)
  · exact hpf 56 0 1 2 4 (by decide)

lemma rk2_rep_rank_ge_6 (r : Fin 256)
    (hr : r = 3 ∨ r = 12 ∨ r = 36 ∨ r = 37 ∨ r = 39 ∨ r = 47) :
    6 ≤ quadRank (f2Deriv (fin256ToVec r) det3_rk2_a1) := by
  have h6 : ∀ (r : Fin 256) (idx : Fin 6 → Fin 8) (L : Matrix (Fin 6) (Fin 6) (ZMod 2)),
      (∀ a b : Fin 6, (∑ k : Fin 6, L a k * boolToZ2 (rk2DerivPolarBool r (idx k) (idx b))) =
        if a = b then 1 else 0) →
      6 ≤ quadRank (f2Deriv (fin256ToVec r) det3_rk2_a1) := by
    intro r idx L hL
    refine matrix_rank_ge_of_submatrix_left_inv _ idx L ?_
    ext a b; simp only [Matrix.mul_apply, Matrix.one_apply, rk2_polarMat_eq_bool]
    exact hL a b
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h6 3 ![2,3,4,5,6,7] ![![0,0,0,1,1,0],![0,0,0,0,0,1],![0,0,0,0,1,0],![1,0,0,0,0,0],![1,0,1,0,0,0],![0,1,0,0,0,0]] (by decide)
  · exact h6 12 ![0,1,3,5,6,7] ![![0,0,0,1,0,0],![0,0,0,0,0,1],![0,0,0,0,1,0],![1,0,0,0,0,0],![0,0,1,0,0,0],![0,1,0,0,0,0]] (by decide)
  · exact h6 36 ![0,1,3,4,5,6] ![![0,0,0,0,1,0],![0,0,0,1,0,0],![0,0,0,0,0,1],![0,1,0,0,0,0],![1,0,0,0,0,0],![0,0,1,0,0,0]] (by decide)
  · exact h6 37 ![1,2,3,4,5,6] ![![0,0,1,1,0,0],![0,0,0,0,1,0],![1,0,0,0,0,1],![1,0,0,0,0,0],![0,1,0,0,0,0],![0,0,1,0,0,0]] (by decide)
  · exact h6 39 ![2,3,4,5,6,7] ![![0,0,0,1,1,1],![0,0,0,0,0,1],![0,0,0,0,1,1],![1,0,0,0,0,0],![1,0,1,0,0,0],![1,1,1,0,0,0]] (by decide)
  · exact h6 47 ![1,3,4,5,6,7] ![![0,0,0,1,1,1],![0,0,0,1,1,0],![0,0,0,1,0,0],![1,1,1,0,1,1],![1,1,0,1,0,0],![1,0,0,1,0,0]] (by decide)

lemma rk2_quadRank_transport (w : List (Fin 5)) (h : Vec 8) :
    quadRank (f2Deriv (rk2WordLin w h) det3_rk2_a1) = quadRank (f2Deriv h det3_rk2_a1) := by
  rw [rk2_f2Deriv_transport w h]
  have hfn : (fun y => f2Deriv h det3_rk2_a1 (rk2WordAff w.reverse y)) =
      fun y => f2Deriv h det3_rk2_a1 (rk2WordShift w.reverse + rk2WordLin w.reverse y) := by
    ext y; rw [rk2WordAff_eq]
  rw [hfn]
  exact quadRank_comp_affine_eq (isCubic_det3_rk2_a1 h) (rk2WordShift w.reverse)
    (rk2WordLin w.reverse) (rk2WordLin w)
    (fun x => by simpa [List.reverse_reverse] using rk2WordLin_inv w.reverse x)
    (rk2WordLin_inv w)

lemma rk2_all_deriv_ne_128_rank_ge_4 (h : Vec 8) (hh : h ≠ 0) (hne128 : h ≠ fin256ToVec 128) :
    4 ≤ quadRank (f2Deriv h det3_rk2_a1) := by
  let m := vecToFin256 h
  have hm : m ≠ 0 := fun h0 => hh ((vecToFin256_eq_zero_iff h).mp h0)
  let w := rk2NormWord m
  let r := rk2DirWordFin w m
  have hr_vec : fin256ToVec r = rk2WordLin w h := by
    rw [← rk2WordLin_fin256ToVec, fin256ToVec_vecToFin256]
  have hqr : quadRank (f2Deriv (fin256ToVec r) det3_rk2_a1) = quadRank (f2Deriv h det3_rk2_a1) := by
    rw [hr_vec]; exact rk2_quadRank_transport w h
  have hrne128 : r ≠ 128 := by
    intro h128; apply hne128
    have h1 : rk2WordLin w h = rk2WordLin w (fin256ToVec 128) := by
      rw [← hr_vec, h128, rk2WordLin_fin256ToVec, rk2DirWordFin_fix_128]
    rw [← rk2WordLin_inv w h, h1, rk2WordLin_inv]
  rcases rk2NormWord_spec m hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
  · have := rk2_rep_rank_ge_4 r (Or.inl h1); omega
  · have := rk2_rep_rank_ge_4 r (Or.inr (Or.inl h1)); omega
  · have := rk2_rep_rank_ge_6 r (Or.inl h1); omega
  · have := rk2_rep_rank_ge_4 r (Or.inr (Or.inr (Or.inl h1))); omega
  · have := rk2_rep_rank_ge_6 r (Or.inr (Or.inl h1)); omega
  · have := rk2_rep_rank_ge_6 r (Or.inr (Or.inr (Or.inl h1))); omega
  · have := rk2_rep_rank_ge_6 r (Or.inr (Or.inr (Or.inr (Or.inl h1)))); omega
  · have := rk2_rep_rank_ge_6 r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))); omega
  · have := rk2_rep_rank_ge_6 r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))); omega
  · have := rk2_rep_rank_ge_4 r (Or.inr (Or.inr (Or.inr (Or.inl h1)))); omega
  · have := rk2_rep_rank_ge_4 r (Or.inr (Or.inr (Or.inr (Or.inr h1)))); omega
  · exact (hrne128 h1).elim

lemma rk2_128_deriv_eq (x : Vec 8) :
    f2Deriv (fin256ToVec 128) det3_rk2_a1 x = x 1 * x 3 := by
  have he : fin256ToVec 128 = Pi.single (7 : Fin 8) (1 : ZMod 2) := by ext i; fin_cases i <;> decide
  rw [he]; simp only [f2Deriv, det3_rk2_a1, Pi.add_apply, Pi.single_apply]
  have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
  have ha0 : x 0 * (x 0 + 1) = 0 := by
    calc x 0 * (x 0 + 1) = x 0 * x 0 + x 0 := by ring
      _ = x 0 + x 0 := by rw [zmod2_mul_self]
      _ = 0 := zmod2_add_self _
  have hsimp : ∀ i : Fin 8, i ≠ 7 → (if i = 7 then (1 : ZMod 2) else 0) = 0 := fun i hi => by simp [hi]
  simp only [hsimp 0 (by decide), hsimp 1 (by decide), hsimp 2 (by decide), hsimp 3 (by decide),
    hsimp 4 (by decide), hsimp 5 (by decide), hsimp 6 (by decide), ↓reduceIte, add_zero]
  calc x 0 * ((x 0 + 1) * (x 7 + 1) + x 4 * x 6) + x 1 * (x 3 * (x 7 + 1) + x 4 * x 5) +
        x 2 * (x 3 * x 6 + (x 0 + 1) * x 5) +
        (x 0 * ((x 0 + 1) * x 7 + x 4 * x 6) + x 1 * (x 3 * x 7 + x 4 * x 5) +
         x 2 * (x 3 * x 6 + (x 0 + 1) * x 5))
      = x 1 * x 3 + x 0 * (x 0 + 1) +
        2 * (x 0 * ((x 0 + 1) * x 7 + x 4 * x 6) + x 1 * (x 3 * x 7 + x 4 * x 5) +
             x 2 * (x 3 * x 6 + (x 0 + 1) * x 5)) := by ring
    _ = x 1 * x 3 := by rw [ha0, h2, zero_mul, add_zero, add_zero]

lemma hasNoLinStruct_det3_rk2_a1 : HasNoLinStruct det3_rk2_a1 := by
  intro h hh haff
  by_cases h128 : h = fin256ToVec 128
  · rw [h128] at haff
    have hpm := ((isAffine_iff_isQuad_polarMat_zero _).mp haff).2
    have h13 := congr_fun (congr_fun hpm 1) 3
    rw [rk2_polarMat_eq_bool] at h13
    have h1 : boolToZ2 (rk2DerivPolarBool 128 1 3) = 1 := by decide
    rw [h1] at h13; exact one_ne_zero h13
  · have h4 := rk2_all_deriv_ne_128_rank_ge_4 h hh h128
    have h0 : quadRank (f2Deriv h det3_rk2_a1) = 0 := by
      unfold quadRank; rw [((isAffine_iff_isQuad_polarMat_zero _).mp haff).2, Matrix.rank_zero]
    omega

/-- Fast 2-level Bool witness finder for Case B1 on `det3_rk2_a1` (max recursion depth 16). -/
def rk2B1Step (r b x : Nat) (st : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool :=
  let (s00, s01, s10, s11) := st
  if s00 && s01 && s10 && s11 then st
  else
    let d1 := rk2DerivBool r x
    let d2 := rk2DerivBool b x
    (s00 || (!d1 && !d2), s01 || (!d1 && d2), s10 || (d1 && !d2), s11 || (d1 && d2))

def rk2B1PairOk (r b : Nat) : Bool :=
  let st := (List.finRange 16).foldl (fun acc hi =>
    if acc.1 && acc.2.1 && acc.2.2.1 && acc.2.2.2 then acc
    else (List.finRange 8).foldl (fun acc2 lo => rk2B1Step r b (hi.val * 8 + lo.val) acc2) acc)
    (false, false, false, false)
  st.1 && st.2.1 && st.2.2.1 && st.2.2.2

lemma rk2B1PairOk_sound (r b : Nat) (hok : rk2B1PairOk r b = true) (c1 c2 : Bool) :
    ∃ x : Fin 256, rk2DerivBool r x.val = c1 ∧ rk2DerivBool b x.val = c2 := by
  let flag : Bool × Bool × Bool × Bool → Bool := fun st =>
    match c1, c2 with
    | false, false => st.1
    | false, true => st.2.1
    | true, false => st.2.2.1
    | true, true => st.2.2.2
  have hstep : ∀ (x : Nat), x < 256 → ∀ st, flag (rk2B1Step r b x st) = true →
      flag st = true ∨ (rk2DerivBool r x = c1 ∧ rk2DerivBool b x = c2) := by
    intro x _ ⟨s00, s01, s10, s11⟩ h
    unfold rk2B1Step at h
    by_cases hall : (s00 && s01 && s10 && s11) = true
    · left; cases c1 <;> cases c2 <;> simp_all [flag]
    · simp only [hall, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hhit : rk2DerivBool r x = c1 ∧ rk2DerivBool b x = c2
      · exact Or.inr hhit
      · left
        cases c1 <;> cases c2 <;> cases hd1 : rk2DerivBool r x <;> cases hd2 : rk2DerivBool b x <;>
          simp_all [flag]
  have hlo : ∀ (l : List (Fin 8)) (hi : Fin 16) (st : Bool × Bool × Bool × Bool),
      flag (l.foldl (fun acc2 lo => rk2B1Step r b (hi.val * 8 + lo.val) acc2) st) = true →
      flag st = true ∨ ∃ x : Fin 256, rk2DerivBool r x.val = c1 ∧ rk2DerivBool b x.val = c2 := by
    intro l hi; induction l with
    | nil => intro st h; exact Or.inl h
    | cons lo rest ih =>
      intro st h; simp only [List.foldl_cons] at h
      rcases ih _ h with h1 | hex
      · rcases hstep (hi.val * 8 + lo.val) (by omega) st h1 with hst | hhit
        · exact Or.inl hst
        · exact Or.inr ⟨⟨hi.val * 8 + lo.val, by omega⟩, hhit⟩
      · exact Or.inr hex
  have h4 : ∀ st : Bool × Bool × Bool × Bool, (st.1 && st.2.1 && st.2.2.1 && st.2.2.2) = true → flag st = true := by
    rintro ⟨a, b, c, d⟩ h; cases c1 <;> cases c2 <;> simp_all [flag]
  have hhi : ∀ (l : List (Fin 16)) (st : Bool × Bool × Bool × Bool),
      flag (l.foldl (fun acc hi =>
        if acc.1 && acc.2.1 && acc.2.2.1 && acc.2.2.2 then acc
        else (List.finRange 8).foldl (fun acc2 lo => rk2B1Step r b (hi.val * 8 + lo.val) acc2) acc) st) = true →
      flag st = true ∨ ∃ x : Fin 256, rk2DerivBool r x.val = c1 ∧ rk2DerivBool b x.val = c2 := by
    intro l; induction l with
    | nil => intro st h; exact Or.inl h
    | cons hi rest ih =>
      intro st h; simp only [List.foldl_cons] at h
      rcases ih _ h with h1 | hex
      · by_cases hall : (st.1 && st.2.1 && st.2.2.1 && st.2.2.2) = true
        · exact Or.inl (h4 st hall)
        · simp only [hall, Bool.false_eq_true, ↓reduceIte] at h1
          exact hlo (List.finRange 8) hi st h1
      · exact Or.inr hex
  unfold rk2B1PairOk at hok
  have hflag : flag ((List.finRange 16).foldl (fun acc hi =>
      if acc.1 && acc.2.1 && acc.2.2.1 && acc.2.2.2 then acc
      else (List.finRange 8).foldl (fun acc2 lo => rk2B1Step r b (hi.val * 8 + lo.val) acc2) acc)
      (false, false, false, false)) = true := h4 _ hok
  rcases hhi (List.finRange 16) (false, false, false, false) hflag with hfalse | hex
  · cases c1 <;> cases c2 <;> simp [flag] at hfalse
  · exact hex

private lemma rk2_B1_ok_r1 : ∀ b : Fin 256, b ≠ 0 → b ≠ 1 → rk2B1PairOk 1 b.val = true := forall_fin256_of_16x16 _ (by decide)
private lemma rk2_B1_ok_r2 : ∀ b : Fin 256, b ≠ 0 → b ≠ 2 → rk2B1PairOk 2 b.val = true := forall_fin256_of_16x16 _ (by decide)
private lemma rk2_B1_ok_r3 : ∀ b : Fin 256, b ≠ 0 → b ≠ 3 → rk2B1PairOk 3 b.val = true := forall_fin256_of_16x16 _ (by decide)
private lemma rk2_B1_ok_r4 : ∀ b : Fin 256, b ≠ 0 → b ≠ 4 → rk2B1PairOk 4 b.val = true := forall_fin256_of_16x16 _ (by decide)
private lemma rk2_B1_ok_r12 : ∀ b : Fin 256, b ≠ 0 → b ≠ 12 → rk2B1PairOk 12 b.val = true := forall_fin256_of_16x16 _ (by decide)
private lemma rk2_B1_ok_r36 : ∀ b : Fin 256, b ≠ 0 → b ≠ 36 → rk2B1PairOk 36 b.val = true := forall_fin256_of_16x16 _ (by decide)
private lemma rk2_B1_ok_r37 : ∀ b : Fin 256, b ≠ 0 → b ≠ 37 → rk2B1PairOk 37 b.val = true := forall_fin256_of_16x16 _ (by decide)
private lemma rk2_B1_ok_r39 : ∀ b : Fin 256, b ≠ 0 → b ≠ 39 → rk2B1PairOk 39 b.val = true := forall_fin256_of_16x16 _ (by decide)
private lemma rk2_B1_ok_r47 : ∀ b : Fin 256, b ≠ 0 → b ≠ 47 → rk2B1PairOk 47 b.val = true := forall_fin256_of_16x16 _ (by decide)
private lemma rk2_B1_ok_r48 : ∀ b : Fin 256, b ≠ 0 → b ≠ 48 → rk2B1PairOk 48 b.val = true := forall_fin256_of_16x16 _ (by decide)
private lemma rk2_B1_ok_r56 : ∀ b : Fin 256, b ≠ 0 → b ≠ 56 → rk2B1PairOk 56 b.val = true := forall_fin256_of_16x16 _ (by decide)
private lemma rk2_B1_ok_r128 : ∀ b : Fin 256, b ≠ 0 → b ≠ 128 → rk2B1PairOk 128 b.val = true := forall_fin256_of_16x16 _ (by decide)

lemma rk2_B1_all_ok :
    ∀ r ∈ ([1, 2, 3, 4, 12, 36, 37, 39, 47, 48, 56, 128] : List (Fin 256)),
    ∀ b : Fin 256, b ≠ 0 → b ≠ r → rk2B1PairOk r.val b.val = true := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rk2_B1_ok_r1
  · exact rk2_B1_ok_r2
  · exact rk2_B1_ok_r3
  · exact rk2_B1_ok_r4
  · exact rk2_B1_ok_r12
  · exact rk2_B1_ok_r36
  · exact rk2_B1_ok_r37
  · exact rk2_B1_ok_r39
  · exact rk2_B1_ok_r47
  · exact rk2_B1_ok_r48
  · exact rk2_B1_ok_r56
  · exact rk2_B1_ok_r128

/-- Second derivative constant check on the 9 affine-spanning test points `0, 2^0, ..., 2^7`. -/
def rk2SecondDerivConst (h1 h2 : Nat) (c : Bool) : Bool :=
  ([0, 1, 2, 4, 8, 16, 32, 64, 128] : List Nat).all fun x =>
    xor (rk2DerivBool h1 (x ^^^ h2)) (rk2DerivBool h1 x) == c

lemma rk2_c1_only_47_48 : ∀ r ∈ ([1, 2, 3, 4, 12, 36, 37, 39, 56, 128] : List (Fin 256)),
    ∀ h2 : Fin 256, rk2SecondDerivConst r.val h2.val true = false := by
  have hdec : ([1, 2, 3, 4, 12, 36, 37, 39, 56, 128] : List (Fin 256)).all (fun r =>
      (List.finRange 16).all fun hi => (List.finRange 16).all fun lo =>
        !rk2SecondDerivConst r.val (hi.val * 16 + lo.val) true) = true := by decide
  intro r hr h2
  have h1 := List.all_eq_true.mp hdec r hr
  have h2a := List.all_eq_true.mp h1 ⟨h2.val / 16, by omega⟩ (List.mem_finRange _)
  have h2b := List.all_eq_true.mp h2a ⟨h2.val % 16, by omega⟩ (List.mem_finRange _)
  have hbv : h2.val / 16 * 16 + h2.val % 16 = h2.val := by omega
  dsimp only at h2b; rw [hbv] at h2b; simpa using h2b

/-- 8-bit dot-product parity in `Bool`. -/
def bitParity8 (m : Nat) : Bool :=
  xor (xor (xor (bit8 m 0) (bit8 m 1)) (xor (bit8 m 2) (bit8 m 3)))
      (xor (xor (bit8 m 4) (bit8 m 5)) (xor (bit8 m 6) (bit8 m 7)))

lemma dotProduct_fin256ToVec_eq_bitParity8 (u x : Fin 256) :
    fin256ToVec u ⬝ᵥ fin256ToVec x = boolToZ2 (bitParity8 (u.val &&& x.val)) := by
  have hbit : ∀ k : Nat, bit8 (u.val &&& x.val) k = (bit8 u.val k && bit8 x.val k) :=
    fun k => by simp [bit8, Nat.testBit_and]
  have hfv : (0 : Fin 8).val = 0 ∧ (1 : Fin 8).val = 1 ∧ (2 : Fin 8).val = 2 ∧ (3 : Fin 8).val = 3 ∧
      (4 : Fin 8).val = 4 ∧ (5 : Fin 8).val = 5 ∧ (6 : Fin 8).val = 6 ∧ (7 : Fin 8).val = 7 := by decide
  simp only [dotProduct, Fin.sum_univ_eight, fin256ToVec, bitParity8, hbit, hfv, boolToZ2_xor, boolToZ2_and]
  ring

/-- Dual-witness refutation on `{D_r det3_rk2_a1 = c}`! -/
lemma rk2_dual_witness_refutes (r : Fin 256) (c : Bool) (L : List (Fin 256))
    (hmem : L.all (fun x => rk2DerivBool r.val x.val == c) = true)
    (h0 : L.length % 2 = 0)
    (h1 : (List.finRange 8).all (fun i => (L.filter fun x => bit8 x.val i.val).length % 2 == 0) = true)
    (h2 : (List.finRange 8).all (fun i => (List.finRange 8).all fun j =>
            (L.filter fun x => bit8 x.val i.val && bit8 x.val j.val).length % 2 == 0) = true)
    (hf : (L.filter fun x => rk2Bool x.val).length % 2 = 1) :
    ¬ ∃ Q : BFun 8, IsQuad Q ∧ ∀ x : Vec 8, f2Deriv (fin256ToVec r) det3_rk2_a1 x = boolToZ2 c →
        det3_rk2_a1 x = Q x := by
  have hsum_bool : ∀ (p : Fin 256 → Bool) (l : List (Fin 256)),
      (l.map fun x => boolToZ2 (p x)).sum = if (l.filter p).length % 2 = 1 then 1 else 0 := by
    intro p l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases hp : p a
      · simp [boolToZ2]
      · simp only [boolToZ2, ↓reduceIte, List.length_cons]
        have hmod : (List.filter p t).length % 2 = 0 ∨ (List.filter p t).length % 2 = 1 := by omega
        rcases hmod with h | h
        · simp [h, Nat.add_mod]
        · simp [h, Nat.add_mod]; decide
  refine dual_witness_refutes_quad_on (fun x => f2Deriv (fin256ToVec r) det3_rk2_a1 x = boolToZ2 c)
    det3_rk2_a1 (L.map fin256ToVec) ?_ ?_ ?_ ?_ ?_
  · intro x hx; rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
    rw [rk2_f2Deriv_eq_bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec]
    have hmc := List.all_eq_true.mp hmem m hm
    simp only [beq_iff_eq] at hmc; rw [hmc]
  · rw [List.map_map]
    have hsum := hsum_bool (fun _ => true) L
    have hf1 : L.filter (fun _ => true) = L := List.filter_eq_self.mpr fun _ _ => rfl
    simp only [hf1, h0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at hsum
    rw [← hsum]; congr 1
  · intro i; rw [List.map_map]
    have hi := List.all_eq_true.mp h1 i (List.mem_finRange i)
    simp only [beq_iff_eq] at hi
    have hsum := hsum_bool (fun x => bit8 x.val i.val) L
    simp only [hi, show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at hsum
    rw [← hsum]; congr 1
  · intro i j; rw [List.map_map]
    have hij := List.all_eq_true.mp (List.all_eq_true.mp h2 i (List.mem_finRange i)) j (List.mem_finRange j)
    simp only [beq_iff_eq] at hij
    have hsum := hsum_bool (fun x => bit8 x.val i.val && bit8 x.val j.val) L
    simp only [hij, show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at hsum
    rw [← hsum]; congr 1
    exact List.map_congr_left fun x _ => by simp [Function.comp, fin256ToVec, boolToZ2_and]
  · rw [List.map_map]
    have := hsum_bool (fun x => rk2Bool x.val) L
    rw [hf] at this
    have hmap : L.map (det3_rk2_a1 ∘ fin256ToVec) = L.map (fun x => boolToZ2 (rk2Bool x.val)) :=
      List.map_congr_left fun x _ => by simp [Function.comp, det3_rk2_a1_eq_rk2Bool, vecToFin256_fin256ToVec]
    rw [hmap]; simpa using this

/-- Half-slice dual-witness checker on `{D_48 det3_rk2_a1 = c ∧ u ⬝ᵥ x = eps}`! -/
def rk2HalfWitOk (c : Bool) (u : Fin 256) (eps : Bool) (L : List (Fin 256)) : Bool :=
  L.all (fun x => rk2DerivBool 48 x.val == c && bitParity8 (u.val &&& x.val) == eps) &&
  (L.length % 2 == 0) &&
  ((List.finRange 8).all fun i => (L.filter fun x => bit8 x.val i.val).length % 2 == 0) &&
  ((List.finRange 8).all fun i => (List.finRange 8).all fun j =>
    (L.filter fun x => bit8 x.val i.val && bit8 x.val j.val).length % 2 == 0) &&
  ((L.filter fun x => rk2Bool x.val).length % 2 == 1)

lemma rk2_half_witness_refutes (c : Bool) (u : Fin 256) (eps : Bool) (L : List (Fin 256))
    (hok : rk2HalfWitOk c u eps L = true) :
    ¬ ∃ Q : BFun 8, IsQuad Q ∧
        ∀ x : Vec 8, f2Deriv (fin256ToVec 48) det3_rk2_a1 x = boolToZ2 c →
          fin256ToVec u ⬝ᵥ x = boolToZ2 eps → det3_rk2_a1 x = Q x := by
  dsimp only [rk2HalfWitOk] at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨hmem, h0⟩, h1⟩, h2⟩, hf⟩
  have hsum_bool : ∀ (p : Fin 256 → Bool) (l : List (Fin 256)),
      (l.map fun x => boolToZ2 (p x)).sum = if (l.filter p).length % 2 = 1 then 1 else 0 := by
    intro p l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases hp : p a
      · simp [boolToZ2]
      · simp only [boolToZ2, ↓reduceIte, List.length_cons]
        have hmod : (List.filter p t).length % 2 = 0 ∨ (List.filter p t).length % 2 = 1 := by omega
        rcases hmod with h | h
        · simp [h, Nat.add_mod]
        · simp [h, Nat.add_mod]; decide
  rintro ⟨Q, hQq, hQeq⟩
  refine dual_witness_refutes_quad_on
    (fun x => f2Deriv (fin256ToVec 48) det3_rk2_a1 x = boolToZ2 c ∧ fin256ToVec u ⬝ᵥ x = boolToZ2 eps)
    det3_rk2_a1 (L.map fin256ToVec) ?_ ?_ ?_ ?_ ?_ ⟨Q, hQq, fun x hx => hQeq x hx.1 hx.2⟩
  · intro x hx; rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
    have hmc := List.all_eq_true.mp hmem m hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hmc
    refine ⟨?_, ?_⟩
    · rw [rk2_f2Deriv_eq_bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec]
      change boolToZ2 (rk2DerivBool 48 m.val) = boolToZ2 c
      rw [hmc.1]
    · rw [dotProduct_fin256ToVec_eq_bitParity8, hmc.2]
  · rw [List.map_map]
    have hsum := hsum_bool (fun _ => true) L
    have hf1 : L.filter (fun _ => true) = L := List.filter_eq_self.mpr fun _ _ => rfl
    simp only [hf1, h0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at hsum
    rw [← hsum]; congr 1
  · intro i; rw [List.map_map]
    have hi := List.all_eq_true.mp h1 i (List.mem_finRange i)
    simp only [beq_iff_eq] at hi
    have hsum := hsum_bool (fun x => bit8 x.val i.val) L
    simp only [hi, show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at hsum
    rw [← hsum]; congr 1
  · intro i j; rw [List.map_map]
    have hij := List.all_eq_true.mp (List.all_eq_true.mp h2 i (List.mem_finRange i)) j (List.mem_finRange j)
    simp only [beq_iff_eq] at hij
    have hsum := hsum_bool (fun x => bit8 x.val i.val && bit8 x.val j.val) L
    simp only [hij, show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at hsum
    rw [← hsum]; congr 1
    exact List.map_congr_left fun x _ => by simp [Function.comp, fin256ToVec, boolToZ2_and]
  · rw [List.map_map]
    have := hsum_bool (fun x => rk2Bool x.val) L
    rw [hf] at this
    have hmap : L.map (det3_rk2_a1 ∘ fin256ToVec) = L.map (fun x => boolToZ2 (rk2Bool x.val)) :=
      List.map_congr_left fun x _ => by simp [Function.comp, det3_rk2_a1_eq_rk2Bool, vecToFin256_fin256ToVec]
    rw [hmap]; simpa using this

def rk2Mc2Wit0 (u : Fin 256) : Bool × List (Fin 256) :=
  match u.val with
  | 1 => (true, [1,5,9,13,67,71,75,79])
  | 2 => (true, [14,18,23,26,47,62,70,75,78,82,98,115])
  | 3 => (false, [23,24,32,47,71,72,112,127])
  | 4 => (true, [5,6,13,14,133,134,141,142])
  | 5 => (true, [1,6,9,14,17,19,25,27,67,70,75,78])
  | 6 => (true, [5,13,18,26,133,141,146,154])
  | 7 => (true, [1,9,17,23,25,31,34,42,71,79,98,106])
  | 9 => (false, [0,6,27,29,32,34,41,47,57,61,64,70,75,79,80,82])
  | 11 => (true, [1,5,6,8,17,27,129,133,134,136,145,155])
  | 12 => (true, [6,9,21,26,134,137,149,154])
  | 13 => (false, [0,5,18,23,32,37,41,43,57,62,64,71,75,78,80,82])
  | 14 => (true, [9,14,18,21,137,142,146,149])
  | 15 => (false, [5,9,16,25,26,31,35,37,48,54,64,67,70,79,80,90])
  | 16 => (true, [18,26,54,62,82,90,118,126])
  | 17 => (false, [0,6,8,14,64,70,72,78])
  | 18 => (false, [18,26,54,62,82,90,118,126])
  | 19 => (false, [0,8,18,26,35,43,54,62,64,71,72,79])
  | 20 => (false, [0,8,53,61,67,75,118,126])
  | 21 => (true, [16,18,21,24,26,29,33,41,70,78,112,120])
  | 22 => (false, [1,6,9,14,64,71,72,79])
  | 23 => (false, [6,14,32,40,70,78,96,104])
  | 24 => (false, [0,24,25,31,32,33,39,56,70,88,96,126])
  | 25 => (false, [6,17,41,62,79,88,96,119])
  | 26 => (false, [0,5,14,29,32,33,42,43,47,57,64,75,79,82,96,118])
  | 27 => (false, [0,9,13,17,18,31,32,35,45,54,67,71,78,82,96,120])
  | 28 => (true, [6,16,40,62,70,80,104,126])
  | 29 => (false, [14,24,32,54,78,88,96,118])
  | 30 => (false, [13,21,25,31,32,42,43,56,57,62,64,71,75,82,96,126])
  | 31 => (false, [0,6,9,17,27,29,32,42,47,61,67,70,79,82,96,120])
  | 32 => (true, [34,42,54,62,98,106,118,126])
  | 33 => (false, [8,14,16,18,33,35,39,45,49,61,64,78,82,88,115,119])
  | 34 => (false, [34,42,54,62,98,106,118,126])
  | 35 => (false, [8,23,24,27,33,34,37,49,54,61,67,71,72,80,98,126])
  | 36 => (false, [0,8,54,62,64,72,118,126])
  | 37 => (false, [18,21,26,29,64,71,72,79])
  | 38 => (false, [0,6,8,14,64,70,72,78])
  | 39 => (false, [5,6,8,16,27,29,33,34,39,57,67,70,72,80,98,127])
  | 40 => (false, [5,17,41,61,70,82,106,126])
  | 41 => (false, [0,9,13,31,33,35,37,40,42,62,64,70,79,82,104,115])
  | 42 => (false, [1,21,45,57,78,90,98,118])
  | 43 => (false, [14,26,34,54,78,90,98,118])
  | 44 => (false, [0,16,17,31,37,42,43,53,54,57,64,67,79,82,104,118])
  | 45 => (false, [0,9,14,18,21,27,33,40,47,61,64,71,78,82,104,115])
  | 46 => (false, [6,16,17,27,35,40,41,62,70,90,98,126])
  | 47 => (false, [9,19,21,26,34,43,45,49,79,90,98,119])
  | 48 => (false, [6,8,48,62,70,72,112,126])
  | 49 => (false, [0,6,27,29,35,37,48,54,64,70,72,78])
  | 50 => (false, [0,8,18,26,128,136,146,154])
  | 51 => (false, [17,21,25,29,67,71,75,79])
  | 52 => (false, [1,9,21,29,64,67,72,75,128,136,151,159])
  | 53 => (false, [0,5,8,13,17,19,25,27,64,71,72,79])
  | 54 => (true, [16,17,24,25,67,75,80,88,133,141,151,159])
  | 55 => (true, [1,19,21,24,32,43,45,57,71,88,96,127])
  | 56 => (false, [0,1,5,6,24,26,128,129,133,134,152,154])
  | 57 => (false, [0,6,9,13,17,19,21,23,24,26,64,70,75,79,88,90])
  | 58 => (false, [0,1,18,19,35,40,53,62,128,129,133,142,146,152])
  | 59 => (false, [13,14,17,18,141,142,145,146])
  | 60 => (true, [6,9,16,31,134,137,144,159])
  | 61 => (false, [0,5,9,14,17,19,128,133,137,142,145,147])
  | 62 => (false, [0,13,18,31,128,141,146,159])
  | 63 => (false, [0,5,6,9,17,27,128,133,134,137,145,155])
  | 64 => (true, [64,67,72,75,192,195,200,203])
  | 65 => (false, [0,8,18,26,32,40,54,62,67,71,75,79])
  | 66 => (true, [6,14,64,72,134,142,192,200])
  | 67 => (true, [1,6,9,14,64,71,72,79])
  | 68 => (false, [0,8,18,26,128,136,146,154])
  | 69 => (false, [0,5,16,21,32,37,56,61,67,70,75,78])
  | 70 => (false, [0,6,8,14,128,134,136,142])
  | 71 => (true, [17,23,25,31,64,70,72,78])
  | 72 => (false, [5,6,72,75,133,134,200,203])
  | 73 => (false, [6,13,18,27,29,31,32,41,48,57,67,71,72,78,88,90])
  | 74 => (false, [5,14,67,72,133,142,195,200])
  | 75 => (false, [9,13,25,29,32,35,39,42,48,62,70,72,75,79,82,88])
  | 76 => (true, [6,9,21,26,134,137,149,154])
  | 77 => (false, [5,9,23,27,32,34,37,41,48,62,67,70,72,79,88,90])
  | 78 => (true, [9,14,18,21,137,142,146,149])
  | 79 => (false, [0,5,6,9,19,25,32,37,42,47,71,72,75,78,82,88])
  | 80 => (true, [16,18,24,26,144,146,152,154])
  | 81 => (false, [17,21,25,29,67,71,75,79])
  | 82 => (true, [6,14,16,17,24,25,35,43,82,90,118,126])
  | 83 => (false, [0,8,54,62,70,78,112,120])
  | 84 => (false, [1,9,32,34,40,42,53,61,70,78,112,120])
  | 85 => (false, [32,37,40,45,67,70,75,78])
  | 86 => (false, [6,14,32,40,80,88,118,126])
  | 87 => (false, [23,31,32,40,71,79,112,120])
  | 88 => (false, [6,24,32,62,78,80,104,118])
  | 89 => (true, [14,25,33,54,79,88,96,119])
  | 90 => (false, [0,5,14,23,32,33,37,42,43,57,67,71,72,80,98,126])
  | 91 => (false, [9,13,14,17,18,27,32,39,45,56,70,75,79,80,98,112])
  | 92 => (true, [6,16,40,62,78,88,96,118])
  | 93 => (true, [6,16,40,62,78,88,96,118])
  | 94 => (false, [0,6,13,31,32,33,42,43,45,57,67,72,79,80,98,118])
  | 95 => (false, [0,6,9,17,23,27,32,37,42,61,71,75,78,80,98,112])
  | 96 => (true, [32,34,40,42,160,162,168,170])
  | 97 => (false, [33,37,41,45,67,71,75,79])
  | 98 => (true, [33,41,53,61,98,106,118,126])
  | 99 => (false, [0,19,23,24,33,34,37,49,54,61,70,90,96,112,115,127])
  | 100 => (false, [0,8,54,62,70,78,112,120])
  | 101 => (false, [0,5,16,26,29,31,33,43,57,62,70,75,96,98,112,127])
  | 102 => (true, [48,54,56,62,64,70,72,78])
  | 103 => (false, [5,6,8,16,27,29,33,39,42,49,71,90,96,112,115,126])
  | 104 => (false, [5,17,41,61,78,90,98,118])
  | 105 => (false, [0,9,13,18,25,31,35,37,40,62,67,71,78,90,96,112])
  | 106 => (false, [5,27,35,61,70,88,96,126])
  | 107 => (false, [0,23,47,56,79,88,96,119])
  | 108 => (false, [0,16,17,31,37,42,43,53,54,57,71,72,75,90,96,126])
  | 109 => (false, [0,5,9,18,21,27,33,40,47,54,67,70,79,90,96,112])
  | 110 => (false, [6,16,40,62,78,88,96,118])
  | 111 => (false, [5,19,43,61,78,88,96,118])
  | 112 => (false, [1,5,9,13,80,82,88,90,128,134,136,142])
  | 113 => (true, [1,9,18,26,32,40,53,61,64,70,72,78])
  | 114 => (true, [6,14,16,24,134,142,144,152])
  | 115 => (true, [1,6,9,14,64,71,72,79])
  | 116 => (false, [1,9,39,47,70,78,96,104])
  | 117 => (false, [0,5,8,19,35,61,67,70,75,80,96,126])
  | 118 => (false, [35,37,43,45,128,134,136,142])
  | 119 => (false, [39,47,48,56,71,79,80,88])
  | 120 => (false, [0,1,5,6,24,26,128,129,133,134,152,154])
  | 121 => (false, [0,6,9,13,17,19,21,23,24,26,67,71,72,78,80,82])
  | 122 => (false, [0,1,18,19,35,40,53,62,128,129,133,142,146,152])
  | 123 => (false, [13,14,17,18,141,142,145,146])
  | 124 => (true, [6,9,16,31,134,137,144,159])
  | 125 => (false, [0,5,9,14,17,19,128,133,137,142,145,147])
  | 126 => (false, [0,13,18,31,128,141,146,159])
  | 127 => (false, [0,5,6,9,17,27,128,133,134,137,145,155])
  | 128 => (false, [0,5,8,13,17,18,25,26,64,70,72,78])
  | 129 => (false, [0,6,8,14,64,70,72,78])
  | 130 => (false, [0,8,64,72,134,142,198,206])
  | 131 => (false, [67,71,75,79,129,133,137,141])
  | 132 => (true, [5,13,23,31,128,136,146,154])
  | 133 => (true, [6,9,19,25,33,43,49,62,67,70,123,126])
  | 134 => (false, [1,6,9,14,32,33,40,41,64,70,72,78])
  | 135 => (true, [17,23,25,31,128,134,136,142])
  | 136 => (false, [0,6,64,70,136,142,200,206])
  | 137 => (false, [6,9,13,27,29,31,32,34,41,48,64,70,79,82,96,123])
  | 138 => (false, [0,5,75,78,136,141,195,198])
  | 139 => (false, [0,9,13,19,25,29,32,39,42,62,64,71,78,90,96,115])
  | 140 => (true, [5,6,8,9,24,26,128,129,141,142,144,146])
  | 141 => (false, [5,9,14,23,25,27,32,34,37,48,64,75,78,82,96,119])
  | 142 => (false, [17,27,32,39,48,61,64,70,71,75,96,106,137,142,146,149])
  | 143 => (false, [0,5,6,19,25,26,32,37,47,57,64,70,79,90,96,115])
  | 144 => (false, [34,37,42,45,64,71,72,79])
  | 145 => (false, [6,14,34,42,70,78,98,106])
  | 146 => (false, [1,5,9,13,18,26,32,40,64,72,118,126])
  | 147 => (true, [5,13,19,27,70,78,80,88])
  | 148 => (false, [23,31,34,42,67,75,118,126])
  | 149 => (false, [5,13,32,40,71,79,98,106])
  | 150 => (true, [5,13,35,43,80,88,118,126])
  | 151 => (true, [1,9,19,21,27,29,34,42,71,79,98,106])
  | 152 => (false, [6,24,29,31,32,37,39,62,70,90,98,126])
  | 153 => (false, [6,26,34,62,70,90,98,126])
  | 154 => (false, [1,29,37,57,78,82,106,118])
  | 155 => (true, [16,23,40,47,72,79,112,119])
  | 156 => (false, [0,13,14,21,25,27,32,34,47,57,64,67,79,88,98,118])
  | 157 => (false, [0,9,14,17,24,31,34,37,43,61,64,71,78,88,98,115])
  | 158 => (false, [6,18,42,62,70,82,106,126])
  | 159 => (false, [5,24,32,61,79,82,106,119])
  | 160 => (false, [0,6,8,14,64,70,72,78])
  | 161 => (true, [17,25,54,62,71,79,96,104])
  | 162 => (true, [6,14,32,40,70,78,96,104])
  | 163 => (true, [1,9,32,39,40,47,48,56,70,78,112,120])
  | 164 => (false, [1,9,37,45,82,90,118,126])
  | 165 => (false, [35,43,54,62,71,79,82,90])
  | 166 => (true, [32,40,54,62,96,104,118,126])
  | 167 => (false, [0,5,6,24,27,29,33,39,42,49,64,70,75,80,98,127])
  | 168 => (false, [1,23,47,57,70,80,104,126])
  | 169 => (true, [14,24,32,54,78,88,96,118])
  | 170 => (false, [1,5,14,16,17,31,34,35,45,56,64,75,79,80,98,118])
  | 171 => (false, [0,9,13,16,19,29,33,34,47,54,67,71,78,80,98,120])
  | 172 => (false, [14,16,40,54,78,80,104,118])
  | 173 => (false, [14,16,40,54,78,80,104,118])
  | 174 => (true, [14,18,42,54,78,82,106,118])
  | 175 => (false, [6,19,43,62,79,90,98,119])
  | 176 => (false, [0,5,6,8,53,62,64,67,70,78,115,120])
  | 177 => (false, [23,25,33,47,70,72,112,126])
  | 178 => (true, [17,29,37,41,67,79,119,123])
  | 179 => (false, [21,29,33,41,67,75,119,127])
  | 180 => (false, [23,31,48,56,67,75,115,123,133,141,146,154])
  | 181 => (false, [0,5,19,25,33,43,56,61,64,79,119,120])
  | 182 => (false, [1,9,18,26,35,43,54,62,64,70,72,78])
  | 183 => (true, [19,21,27,29,128,134,136,142])
  | 184 => (false, [0,1,24,25,41,42,53,54,136,137,141,142,144,146])
  | 185 => (false, [0,6,9,13,17,19,21,23,24,26,64,70,75,79,88,90])
  | 186 => (true, [8,9,16,17,33,42,54,61,128,129,133,142,146,152])
  | 187 => (false, [0,13,17,18,21,27,40,47,57,62,64,67,71,78,82,88])
  | 188 => (false, [1,14,21,26,37,39,40,42,134,137,144,159])
  | 189 => (false, [5,14,17,26,33,35,40,42,134,141,144,155])
  | 190 => (false, [1,6,18,19,25,31,34,35,40,41,137,142,144,151])
  | 191 => (true, [8,14,25,31,35,47,49,61,128,133,134,137,145,155])
  | 192 => (false, [17,18,25,26,192,195,200,203])
  | 193 => (false, [0,6,18,24,32,42,56,62,71,75,115,127])
  | 194 => (false, [0,1,8,9,49,53,57,61,67,70,75,78])
  | 195 => (true, [1,6,9,14,64,71,72,79])
  | 196 => (true, [64,72,82,90,128,136,146,154])
  | 197 => (false, [16,18,21,26,32,37,39,47,70,75,115,126])
  | 198 => (true, [5,18,19,26,34,42,43,61,70,88,96,126])
  | 199 => (false, [5,13,32,40,71,79,98,106])
  | 200 => (false, [5,6,72,75,141,142,192,195])
  | 201 => (false, [6,13,18,27,29,31,32,41,48,57,67,71,72,78,88,90])
  | 202 => (false, [5,14,67,72,134,141,192,203])
  | 203 => (false, [9,13,25,29,32,35,39,42,48,62,70,72,75,79,82,88])
  | 204 => (false, [1,14,18,29,134,137,149,154])
  | 205 => (false, [5,9,23,27,32,34,37,41,48,62,67,70,72,79,88,90])
  | 206 => (false, [0,1,6,13,17,27,33,42,43,45,48,61,137,142,146,149])
  | 207 => (false, [0,5,6,9,19,25,32,37,42,47,71,72,75,78,82,88])
  | 208 => (false, [0,1,5,8,9,13,34,42,80,88,118,126])
  | 209 => (false, [17,21,25,29,67,71,75,79])
  | 210 => (true, [6,14,16,17,24,25,35,43,82,90,118,126])
  | 211 => (false, [0,8,54,62,70,78,112,120])
  | 212 => (false, [1,9,32,34,40,42,53,61,70,78,112,120])
  | 213 => (false, [32,37,40,45,67,70,75,78])
  | 214 => (false, [6,14,32,40,80,88,118,126])
  | 215 => (false, [23,31,32,40,71,79,112,120])
  | 216 => (false, [6,24,32,62,78,80,104,118])
  | 217 => (true, [14,25,33,54,79,88,96,119])
  | 218 => (false, [0,5,14,23,32,33,37,42,43,57,67,71,72,80,98,126])
  | 219 => (false, [9,13,14,17,18,27,32,39,45,56,70,75,79,80,98,112])
  | 220 => (true, [6,16,40,62,78,88,96,118])
  | 221 => (true, [6,16,40,62,78,88,96,118])
  | 222 => (false, [0,6,13,31,32,33,42,43,45,57,67,72,79,80,98,118])
  | 223 => (false, [0,6,9,17,23,27,32,37,42,61,71,75,78,80,98,112])
  | 224 => (true, [48,54,56,62,128,134,136,142])
  | 225 => (false, [33,37,41,45,67,71,75,79])
  | 226 => (true, [33,41,53,61,98,106,118,126])
  | 227 => (false, [0,19,23,24,33,34,37,49,54,61,70,90,96,112,115,127])
  | 228 => (false, [0,8,54,62,70,78,112,120])
  | 229 => (false, [0,5,16,26,29,31,33,43,57,62,70,75,96,98,112,127])
  | 230 => (true, [48,54,56,62,64,70,72,78])
  | 231 => (false, [5,6,8,16,27,29,33,39,42,49,71,90,96,112,115,126])
  | 232 => (false, [5,17,41,61,78,90,98,118])
  | 233 => (false, [0,9,13,18,25,31,35,37,40,62,67,71,78,90,96,112])
  | 234 => (false, [5,27,35,61,70,88,96,126])
  | 235 => (false, [0,23,47,56,79,88,96,119])
  | 236 => (false, [0,16,17,31,37,42,43,53,54,57,71,72,75,90,96,126])
  | 237 => (false, [0,5,9,18,21,27,33,40,47,54,67,70,79,90,96,112])
  | 238 => (false, [6,16,40,62,78,88,96,118])
  | 239 => (false, [5,19,43,61,78,88,96,118])
  | 240 => (false, [80,82,88,90,144,146,152,154])
  | 241 => (true, [1,5,9,13,16,18,24,26,64,70,72,78])
  | 242 => (true, [64,72,82,90,128,136,146,154])
  | 243 => (true, [1,6,9,14,64,71,72,79])
  | 244 => (false, [1,29,37,57,78,82,106,118])
  | 245 => (false, [5,25,33,61,70,90,98,126])
  | 246 => (true, [5,16,17,25,32,61,70,71,78,82,106,119])
  | 247 => (false, [5,13,34,42,71,79,96,104])
  | 248 => (false, [0,1,5,6,24,26,136,137,141,142,144,146])
  | 249 => (false, [0,6,9,13,17,19,21,23,24,26,67,71,72,78,80,82])
  | 250 => (false, [0,1,18,19,35,40,53,62,134,136,137,141,144,154])
  | 251 => (false, [9,13,17,21,33,34,37,40,48,62,129,133,134,136,144,154])
  | 252 => (false, [1,14,21,26,37,39,40,42,134,137,144,159])
  | 253 => (false, [5,14,19,24,134,141,144,155])
  | 254 => (true, [8,14,17,23,33,42,53,62,128,141,146,159])
  | 255 => (false, [5,6,17,18,33,34,40,43,141,142,144,147])
  | _ => (false, [])

def rk2Mc2Wit1 (u : Fin 256) : Bool × List (Fin 256) :=
  match u.val with
  | 1 => (false, [2,10,36,44,66,74,100,108])
  | 2 => (true, [2,15,55,58,86,91,99,110])
  | 3 => (false, [3,11,36,44,68,76,99,107])
  | 4 => (false, [2,10,65,73,130,138,193,201])
  | 5 => (false, [7,15,50,58,66,69,74,77,87,95,101,109])
  | 6 => (true, [36,44,51,59,68,76,83,91])
  | 7 => (false, [3,11,22,30,69,77,83,85,86,91,93,94])
  | 9 => (false, [4,22,36,50,59,63,66,73,77,84,89,91,93,95,102,116])
  | 11 => (false, [3,4,20,30,55,58,68,73,74,77,84,87,89,93,99,110])
  | 12 => (false, [12,15,65,66,140,143,193,194])
  | 13 => (false, [2,7,12,30,44,59,66,69,73,91,92,94,101,103,105,124])
  | 14 => (false, [7,12,65,74,135,140,193,202])
  | 15 => (false, [10,12,15,28,38,51,69,74,76,83,85,86,89,95,108,121])
  | 16 => (true, [20,28,51,59,86,94,113,121])
  | 17 => (false, [36,44,51,59,66,74,85,93])
  | 18 => (false, [22,30,51,59,65,73,100,108])
  | 19 => (false, [81,85,89,93,131,135,139,143])
  | 20 => (false, [2,10,20,28,65,73,87,95])
  | 21 => (false, [51,52,59,60,81,86,89,94])
  | 22 => (true, [2,10,36,44,66,74,100,108])
  | 23 => (false, [11,20,38,50,52,63,69,81,84,95,101,102,107,113,114,116])
  | 24 => (false, [2,4,58,60,91,93,99,101])
  | 25 => (true, [3,20,44,59,76,91,99,116])
  | 26 => (false, [11,28,36,51,74,93,101,114])
  | 27 => (true, [2,30,38,58,65,93,101,121])
  | 28 => (true, [7,10,50,63,81,93,94,95,101,102,103,105])
  | 29 => (false, [2,20,44,58,73,95,103,113])
  | 30 => (true, [3,15,55,59,69,73,113,125])
  | 31 => (false, [10,12,50,52,91,93,99,101])
  | 32 => (true, [36,44,51,59,102,110,113,121])
  | 33 => (false, [2,10,20,28,66,74,84,92])
  | 34 => (false, [20,28,51,59,65,73,102,110])
  | 35 => (true, [22,30,51,59,65,73,100,108])
  | 36 => (false, [2,10,52,60,83,91,101,109])
  | 37 => (false, [51,52,59,60,66,69,74,77])
  | 38 => (false, [7,15,50,58,86,94,99,107])
  | 39 => (false, [3,11,52,60,86,94,97,105])
  | 40 => (false, [2,22,44,59,60,63,66,68,69,84,85,86,105,107,111,121])
  | 41 => (false, [11,15,51,55,73,77,113,117])
  | 42 => (true, [3,28,36,59,76,83,107,116])
  | 43 => (true, [2,28,36,58,65,95,103,121])
  | 44 => (true, [4,11,51,60,84,91,99,108])
  | 45 => (false, [2,11,12,30,36,63,66,69,76,85,91,94,97,100,111,113])
  | 46 => (false, [11,28,36,51,74,93,101,114])
  | 47 => (false, [3,28,36,59,74,85,109,114])
  | 48 => (false, [7,10,50,63,68,73,113,124])
  | 49 => (false, [10,12,50,52,81,85,89,91,97,99,105,109])
  | 50 => (false, [4,12,22,30,132,140,150,158])
  | 51 => (true, [2,10,20,28,69,77,83,91])
  | 52 => (true, [4,7,12,15,132,135,140,143])
  | 53 => (false, [2,10,20,28,69,77,83,91])
  | 54 => (false, [7,15,20,28,135,143,148,156])
  | 55 => (false, [11,20,44,51,77,84,89,95,97,103,108,117])
  | 56 => (false, [2,3,4,7,28,30,130,131,132,135,156,158])
  | 57 => (false, [4,30,44,50,59,63,66,73,77,81,83,85,87,92,110,116])
  | 58 => (false, [4,10,11,15,22,28,132,138,139,143,150,156])
  | 59 => (false, [4,10,22,28,51,55,68,73,74,77,86,91,92,95,97,101])
  | 60 => (false, [2,3,12,15,20,22,130,131,140,143,148,150])
  | 61 => (false, [2,7,11,12,20,22,66,69,73,76,81,83,84,86,93,95])
  | 62 => (false, [7,10,11,12,20,30,135,138,139,140,148,158])
  | 63 => (false, [3,12,20,30,58,63,69,74,81,84,87,91,93,94,121,124])
  | 64 => (false, [2,4,10,12,130,132,138,140])
  | 65 => (false, [38,46,50,58,69,77,81,89])
  | 66 => (false, [4,12,66,74,132,140,194,202])
  | 67 => (false, [51,55,59,63,65,69,73,77])
  | 68 => (false, [3,11,69,77,130,138,196,204])
  | 69 => (false, [50,55,58,63,65,68,73,76])
  | 70 => (false, [7,22,46,55,68,85,109,116,135,143,196,204])
  | 71 => (true, [2,10,36,44,69,77,99,107])
  | 72 => (false, [4,7,73,74,132,135,201,202])
  | 73 => (false, [4,11,15,22,36,50,65,74,76,81,85,87,92,94,99,117])
  | 74 => (false, [4,15,66,73,132,143,194,201])
  | 75 => (false, [4,10,20,30,51,55,65,66,69,76,86,91,92,95,97,101])
  | 76 => (false, [2,15,68,73,130,143,196,201])
  | 77 => (false, [2,11,12,30,44,55,68,74,77,83,86,93,97,100,111,113])
  | 78 => (true, [2,15,65,76,130,143,193,204])
  | 79 => (false, [3,12,22,28,58,63,65,66,68,77,87,91,93,94,97,100])
  | 80 => (false, [3,11,38,46,81,83,86,89,91,94,113,121])
  | 81 => (true, [3,7,11,15,83,87,91,95])
  | 82 => (true, [3,11,38,46,65,73,100,108])
  | 83 => (true, [20,28,51,59,86,94,113,121])
  | 84 => (false, [3,11,55,63,81,89,101,109])
  | 85 => (false, [2,7,10,15,65,68,73,76])
  | 86 => (true, [3,11,36,44,85,93,114,122])
  | 87 => (true, [2,10,36,44,87,95,113,121])
  | 88 => (false, [3,28,36,59,73,86,110,113])
  | 89 => (false, [11,28,36,51,76,91,99,116])
  | 90 => (false, [11,28,36,51,73,94,102,113])
  | 91 => (false, [3,28,36,59,76,83,107,116])
  | 92 => (false, [3,20,44,59,73,94,102,113])
  | 93 => (false, [2,20,44,58,77,91,99,117])
  | 94 => (false, [7,11,51,63,69,73,113,125])
  | 95 => (false, [10,15,50,55,89,92,97,100])
  | 96 => (false, [3,11,22,30,100,108,113,121])
  | 97 => (false, [51,55,59,63,81,85,89,93])
  | 98 => (true, [3,11,36,44,65,73,102,110])
  | 99 => (true, [22,30,51,59,84,92,113,121])
  | 100 => (false, [2,10,55,63,84,92,97,105])
  | 101 => (false, [51,52,59,60,81,86,89,94])
  | 102 => (true, [3,11,38,46,87,95,114,122])
  | 103 => (false, [22,30,50,58,65,73,101,109])
  | 104 => (false, [2,22,44,59,60,63,74,76,77,92,93,94,97,99,103,113])
  | 105 => (false, [2,15,55,58,83,94,102,107])
  | 106 => (false, [11,30,38,51,76,89,97,116])
  | 107 => (false, [3,30,38,59,76,81,105,116])
  | 108 => (false, [3,12,15,30,36,58,68,69,74,84,86,87,97,99,109,113])
  | 109 => (false, [2,7,11,30,36,52,65,68,77,83,86,93,103,105,108,114])
  | 110 => (false, [7,10,50,63,83,94,102,107])
  | 111 => (true, [7,11,51,63,83,95,103,107])
  | 112 => (false, [2,4,10,12,83,85,91,93])
  | 113 => (true, [36,44,51,59,68,76,83,91])
  | 114 => (false, [4,12,38,46,81,89,97,105,132,140,150,158])
  | 115 => (false, [51,55,59,63,65,69,73,77])
  | 116 => (true, [65,66,73,74,132,135,140,143])
  | 117 => (false, [2,10,20,22,38,44,65,73,85,87,101,111])
  | 118 => (false, [66,74,81,89,135,143,148,156])
  | 119 => (true, [2,10,55,63,81,89,100,108])
  | 120 => (false, [2,3,4,7,28,30,130,131,132,135,156,158])
  | 121 => (false, [2,4,11,30,44,63,65,74,76,84,89,91,93,95,102,117])
  | 122 => (false, [4,10,11,15,22,28,132,138,139,143,150,156])
  | 123 => (false, [7,10,22,28,51,52,65,66,69,76,87,89,93,94,99,100])
  | 124 => (false, [2,3,12,15,20,22,130,131,140,143,148,150])
  | 125 => (false, [2,7,11,12,20,22,65,68,74,77,85,87,89,91,92,94])
  | 126 => (false, [7,10,11,12,20,30,135,138,139,140,148,158])
  | 127 => (false, [3,10,12,15,20,30,65,66,68,77,83,85,86,89,92,95])
  | 128 => (false, [2,7,10,15,65,68,73,76])
  | 129 => (false, [2,10,22,30,66,74,86,94])
  | 130 => (false, [65,68,73,76,130,135,138,143])
  | 131 => (true, [10,30,38,50,73,93,101,113])
  | 132 => (false, [65,73,83,91,132,140,150,158])
  | 133 => (true, [11,22,46,51,65,92,100,121])
  | 134 => (true, [50,52,58,60,83,85,91,93])
  | 135 => (true, [50,55,58,63,81,84,89,92])
  | 136 => (false, [2,4,36,38,50,51,66,69,81,83,84,87,101,102,138,143,201,204])
  | 137 => (false, [2,4,11,22,36,63,66,73,77,84,86,95,105,107,109,116])
  | 138 => (true, [7,12,50,60,66,73,114,124,138,143,193,196])
  | 139 => (false, [3,7,10,30,36,52,68,73,77,83,93,94,100,103,105,122])
  | 140 => (true, [10,11,36,38,68,69,84,85,86,87,105,107,140,143,193,194])
  | 141 => (false, [2,7,11,30,44,60,66,69,73,85,87,89,91,94,108,124])
  | 142 => (true, [4,15,66,73,135,140,193,202])
  | 143 => (false, [12,28,38,51,58,63,69,73,74,83,85,86,89,95,108,124])
  | 144 => (false, [2,10,36,44,69,77,99,107])
  | 145 => (false, [38,46,51,59,68,76,81,89])
  | 146 => (false, [22,30,51,59,65,73,100,108])
  | 147 => (false, [3,7,11,15,81,85,89,93])
  | 148 => (false, [2,10,55,63,86,94,99,107])
  | 149 => (true, [3,11,36,44,68,76,99,107])
  | 150 => (true, [2,10,36,44,69,77,99,107])
  | 151 => (true, [4,12,51,59,65,68,73,76,83,91,97,105])
  | 152 => (false, [2,28,36,58,65,95,103,121])
  | 153 => (true, [3,20,44,59,74,93,101,114])
  | 154 => (false, [4,10,15,22,36,51,65,68,69,83,86,87,89,92,101,114])
  | 155 => (false, [3,4,59,60,81,86,105,110])
  | 156 => (false, [3,20,44,59,76,91,99,116])
  | 157 => (false, [11,20,44,51,73,86,110,113])
  | 158 => (false, [10,12,50,52,83,85,107,109])
  | 159 => (false, [10,12,50,52,81,87,105,111])
  | 160 => (false, [2,7,10,15,81,84,89,92])
  | 161 => (false, [51,55,59,63,97,101,105,109])
  | 162 => (false, [50,55,58,63,99,102,107,110])
  | 163 => (false, [38,46,50,58,102,110,114,122])
  | 164 => (false, [2,10,55,63,83,91,102,110])
  | 165 => (false, [2,7,10,15,97,100,105,108])
  | 166 => (false, [50,52,58,60,114,116,122,124])
  | 167 => (true, [4,12,51,59,81,89,102,110])
  | 168 => (false, [2,4,7,22,44,59,66,68,69,81,83,84,85,87,110,121])
  | 169 => (false, [2,4,58,60,91,93,99,101])
  | 170 => (true, [3,28,36,59,76,87,89,93,97,101,111,116])
  | 171 => (false, [4,7,10,30,38,50,60,63,73,94,102,113])
  | 172 => (false, [2,12,52,58,81,95,103,105])
  | 173 => (false, [7,11,51,63,69,73,113,125])
  | 174 => (false, [10,28,36,50,77,91,99,117])
  | 175 => (false, [10,28,36,50,73,95,103,113])
  | 176 => (false, [2,10,55,63,68,76,113,121])
  | 177 => (false, [2,12,52,58,83,93,101,107])
  | 178 => (false, [83,86,91,94,130,135,138,143])
  | 179 => (true, [2,10,36,44,87,95,113,121])
  | 180 => (false, [36,44,51,59,65,73,86,94])
  | 181 => (false, [2,7,10,15,81,84,89,92])
  | 182 => (false, [101,109,113,121,130,138,150,158])
  | 183 => (false, [97,105,117,125,130,138,150,158])
  | 184 => (false, [2,3,4,7,44,46,92,94,108,110,138,139,140,143,148,150])
  | 185 => (false, [2,4,15,28,46,59,66,68,77,81,83,85,87,94,108,121])
  | 186 => (false, [4,10,38,44,59,63,83,93,99,109,130,131,135,140,148,158])
  | 187 => (false, [3,4,7,22,44,58,68,73,77,81,85,86,91,95,108,122])
  | 188 => (false, [3,12,36,38,50,63,86,89,102,105,132,135,138,139,156,158])
  | 189 => (false, [2,11,12,20,38,55,66,69,73,81,83,84,86,95,109,124])
  | 190 => (false, [10,12,36,46,55,59,83,85,99,101,130,131,132,143,150,156])
  | 191 => (false, [3,10,12,20,46,63,69,73,74,81,84,87,91,94,109,124])
  | 192 => (true, [83,86,91,94,130,135,138,143])
  | 193 => (false, [38,46,50,58,69,77,81,89])
  | 194 => (false, [66,74,83,91,102,110,114,122,130,135,138,143])
  | 195 => (false, [36,44,55,63,66,69,74,77,130,138,150,158])
  | 196 => (true, [4,12,36,44,55,63,65,73,81,83,89,91,130,138,214,222])
  | 197 => (true, [11,20,44,51,66,93,101,122])
  | 198 => (true, [4,11,51,60,86,89,97,110])
  | 199 => (false, [38,46,51,59,65,73,84,92])
  | 200 => (false, [4,7,73,74,140,143,193,194])
  | 201 => (false, [4,11,15,22,36,50,65,74,76,81,85,87,92,94,99,117])
  | 202 => (false, [10,15,73,76,130,135,193,196])
  | 203 => (false, [4,10,20,30,51,55,65,66,69,76,86,91,92,95,97,101])
  | 204 => (false, [3,28,73,86,139,148,193,222])
  | 205 => (false, [2,11,12,30,44,55,68,74,77,83,86,93,97,100,111,113])
  | 206 => (false, [11,28,73,94,131,148,193,214])
  | 207 => (false, [3,12,22,28,58,63,65,66,68,77,87,91,93,94,97,100])
  | 208 => (false, [3,11,38,46,81,83,86,89,91,94,113,121])
  | 209 => (true, [3,7,11,15,83,87,91,95])
  | 210 => (true, [3,11,38,46,65,73,100,108])
  | 211 => (true, [20,28,51,59,86,94,113,121])
  | 212 => (false, [3,11,55,63,81,89,101,109])
  | 213 => (false, [2,7,10,15,65,68,73,76])
  | 214 => (true, [3,11,36,44,85,93,114,122])
  | 215 => (true, [2,10,36,44,87,95,113,121])
  | 216 => (false, [3,28,36,59,73,86,110,113])
  | 217 => (false, [11,28,36,51,76,91,99,116])
  | 218 => (false, [11,28,36,51,73,94,102,113])
  | 219 => (false, [3,28,36,59,76,83,107,116])
  | 220 => (false, [3,20,44,59,73,94,102,113])
  | 221 => (false, [2,20,44,58,77,91,99,117])
  | 222 => (false, [7,11,51,63,69,73,113,125])
  | 223 => (false, [3,12,52,59,83,92,100,107])
  | 224 => (false, [3,11,22,30,100,108,113,121])
  | 225 => (false, [51,55,59,63,81,85,89,93])
  | 226 => (true, [3,11,36,44,65,73,102,110])
  | 227 => (true, [22,30,51,59,84,92,113,121])
  | 228 => (false, [2,10,55,63,84,92,97,105])
  | 229 => (false, [51,52,59,60,81,86,89,94])
  | 230 => (true, [3,11,38,46,87,95,114,122])
  | 231 => (false, [22,30,50,58,65,73,101,109])
  | 232 => (false, [2,22,44,59,60,63,74,76,77,92,93,94,97,99,103,113])
  | 233 => (false, [2,15,55,58,83,94,102,107])
  | 234 => (false, [11,30,38,51,76,89,97,116])
  | 235 => (false, [3,30,38,59,76,81,105,116])
  | 236 => (false, [3,12,15,30,36,58,68,69,74,84,86,87,97,99,109,113])
  | 237 => (false, [2,7,11,30,36,52,65,68,77,83,86,93,103,105,108,114])
  | 238 => (false, [7,10,50,63,83,94,102,107])
  | 239 => (true, [7,11,51,63,83,95,103,107])
  | 240 => (false, [2,4,10,12,83,85,91,93])
  | 241 => (false, [65,73,84,92,131,139,150,158])
  | 242 => (true, [2,3,10,15,51,55,65,68,73,76,83,87,99,103])
  | 243 => (false, [3,4,11,12,52,55,60,63,65,69,73,77])
  | 244 => (true, [66,74,86,94,130,138,150,158])
  | 245 => (false, [10,20,44,50,65,95,103,121])
  | 246 => (false, [66,74,86,94,130,138,150,158])
  | 247 => (false, [3,11,36,44,65,73,102,110])
  | 248 => (false, [2,3,4,7,28,30,138,139,140,143,148,150])
  | 249 => (false, [2,4,11,30,44,63,65,74,76,84,89,91,93,95,102,117])
  | 250 => (false, [4,10,11,15,22,28,130,131,135,140,148,158])
  | 251 => (false, [7,10,22,28,51,52,65,66,69,76,87,89,93,94,99,100])
  | 252 => (false, [2,3,12,15,20,22,132,135,138,139,156,158])
  | 253 => (false, [2,7,11,12,20,22,65,68,74,77,85,87,89,91,92,94])
  | 254 => (false, [7,10,11,12,20,30,130,131,132,143,150,156])
  | 255 => (false, [3,10,12,15,20,30,65,66,68,77,83,85,86,89,92,95])
  | _ => (false, [])

private lemma rk2_mc2_c0_q0 : (List.finRange 64).all (fun k =>
    let u : Fin 256 := ⟨k.val, by omega⟩
    if u.val == 0 || u.val == 8 || u.val == 10 then true else
      let p := rk2Mc2Wit0 u; rk2HalfWitOk false u p.1 p.2) = true := by decide
private lemma rk2_mc2_c0_q1 : (List.finRange 64).all (fun k =>
    let u : Fin 256 := ⟨64 + k.val, by omega⟩
    let p := rk2Mc2Wit0 u; rk2HalfWitOk false u p.1 p.2) = true := by decide
private lemma rk2_mc2_c0_q2 : (List.finRange 64).all (fun k =>
    let u : Fin 256 := ⟨128 + k.val, by omega⟩
    let p := rk2Mc2Wit0 u; rk2HalfWitOk false u p.1 p.2) = true := by decide
private lemma rk2_mc2_c0_q3 : (List.finRange 64).all (fun k =>
    let u : Fin 256 := ⟨192 + k.val, by omega⟩
    let p := rk2Mc2Wit0 u; rk2HalfWitOk false u p.1 p.2) = true := by decide

private lemma rk2_mc2_c1_q0 : (List.finRange 64).all (fun k =>
    let u : Fin 256 := ⟨k.val, by omega⟩
    if u.val == 0 || u.val == 8 || u.val == 10 then true else
      let p := rk2Mc2Wit1 u; rk2HalfWitOk true u p.1 p.2) = true := by decide
private lemma rk2_mc2_c1_q1 : (List.finRange 64).all (fun k =>
    let u : Fin 256 := ⟨64 + k.val, by omega⟩
    let p := rk2Mc2Wit1 u; rk2HalfWitOk true u p.1 p.2) = true := by decide
private lemma rk2_mc2_c1_q2 : (List.finRange 64).all (fun k =>
    let u : Fin 256 := ⟨128 + k.val, by omega⟩
    let p := rk2Mc2Wit1 u; rk2HalfWitOk true u p.1 p.2) = true := by decide
private lemma rk2_mc2_c1_q3 : (List.finRange 64).all (fun k =>
    let u : Fin 256 := ⟨192 + k.val, by omega⟩
    let p := rk2Mc2Wit1 u; rk2HalfWitOk true u p.1 p.2) = true := by decide

lemma rk2_mc2_u_kills (c : Bool) (u : Fin 256) (hu0 : u ≠ 0) (hu8 : u ≠ 8) (hu10 : u ≠ 10) :
    ∃ eps : Bool, ¬ ∃ Q : BFun 8, IsQuad Q ∧
        ∀ x : Vec 8, f2Deriv (fin256ToVec 48) det3_rk2_a1 x = boolToZ2 c →
          fin256ToVec u ⬝ᵥ x = boolToZ2 eps → det3_rk2_a1 x = Q x := by
  have hne0 : u.val ≠ 0 := fun h => hu0 (Fin.ext h)
  have hne8 : u.val ≠ 8 := fun h => hu8 (Fin.ext h)
  have hne10 : u.val ≠ 10 := fun h => hu10 (Fin.ext h)
  cases c
  · refine ⟨(rk2Mc2Wit0 u).1, rk2_half_witness_refutes false u (rk2Mc2Wit0 u).1 (rk2Mc2Wit0 u).2 ?_⟩
    by_cases h64 : u.val < 64
    · have h := List.all_eq_true.mp rk2_mc2_c0_q0 ⟨u.val, h64⟩ (List.mem_finRange _)
      have heq : (⟨u.val, by omega⟩ : Fin 256) = u := Fin.ext rfl
      have hc : (u.val == 0 || u.val == 8 || u.val == 10) = false := by
        simp [Bool.or_eq_false_iff, hne0, hne8, hne10]
      dsimp only at h; rw [hc] at h; simpa [heq] using h
    · by_cases h128 : u.val < 128
      · have h := List.all_eq_true.mp rk2_mc2_c0_q1 ⟨u.val - 64, by omega⟩ (List.mem_finRange _)
        have heq : (⟨64 + (u.val - 64), by omega⟩ : Fin 256) = u := Fin.ext (by dsimp; omega)
        dsimp only at h; rw [heq] at h; exact h
      · by_cases h192 : u.val < 192
        · have h := List.all_eq_true.mp rk2_mc2_c0_q2 ⟨u.val - 128, by omega⟩ (List.mem_finRange _)
          have heq : (⟨128 + (u.val - 128), by omega⟩ : Fin 256) = u := Fin.ext (by dsimp; omega)
          dsimp only at h; rw [heq] at h; exact h
        · have h := List.all_eq_true.mp rk2_mc2_c0_q3 ⟨u.val - 192, by omega⟩ (List.mem_finRange _)
          have heq : (⟨192 + (u.val - 192), by omega⟩ : Fin 256) = u := Fin.ext (by dsimp; omega)
          dsimp only at h; rw [heq] at h; exact h
  · refine ⟨(rk2Mc2Wit1 u).1, rk2_half_witness_refutes true u (rk2Mc2Wit1 u).1 (rk2Mc2Wit1 u).2 ?_⟩
    by_cases h64 : u.val < 64
    · have h := List.all_eq_true.mp rk2_mc2_c1_q0 ⟨u.val, h64⟩ (List.mem_finRange _)
      have heq : (⟨u.val, by omega⟩ : Fin 256) = u := Fin.ext rfl
      have hc : (u.val == 0 || u.val == 8 || u.val == 10) = false := by
        simp [Bool.or_eq_false_iff, hne0, hne8, hne10]
      dsimp only at h; rw [hc] at h; simpa [heq] using h
    · by_cases h128 : u.val < 128
      · have h := List.all_eq_true.mp rk2_mc2_c1_q1 ⟨u.val - 64, by omega⟩ (List.mem_finRange _)
        have heq : (⟨64 + (u.val - 64), by omega⟩ : Fin 256) = u := Fin.ext (by dsimp; omega)
        dsimp only at h; rw [heq] at h; exact h
      · by_cases h192 : u.val < 192
        · have h := List.all_eq_true.mp rk2_mc2_c1_q2 ⟨u.val - 128, by omega⟩ (List.mem_finRange _)
          have heq : (⟨128 + (u.val - 128), by omega⟩ : Fin 256) = u := Fin.ext (by dsimp; omega)
          dsimp only at h; rw [heq] at h; exact h
        · have h := List.all_eq_true.mp rk2_mc2_c1_q3 ⟨u.val - 192, by omega⟩ (List.mem_finRange _)
          have heq : (⟨192 + (u.val - 192), by omega⟩ : Fin 256) = u := Fin.ext (by dsimp; omega)
          dsimp only at h; rw [heq] at h; exact h

/-- No nonconstant affine function (other than `0` or `m`) vanishes on `{D_48 det3_rk2_a1 = c ∧ m = 0}`! -/
private lemma rk2_d48_aff_vanish_dec :
    ([false, true] : List Bool).all (fun c =>
      ([false, true] : List Bool).all fun isBD =>
      ([false, true] : List Bool).all fun cm =>
      (List.finRange 16).all fun hi => (List.finRange 16).all fun lo =>
        let w : Nat := hi.val * 16 + lo.val
        let target : Nat := if isBD then 10 else 8
        if w == 0 || w == target then true
        else
          -- There exist TWO points in `{D_48 = c, m = cm}` with different `bitParity8 (w &&& x)`!
          let has0 := (List.finRange 256).any fun x =>
            rk2DerivBool 48 x.val == c &&
            (if isBD then xor (bit8 x.val 1) (bit8 x.val 3) else bit8 x.val 3) == cm &&
            bitParity8 (w &&& x.val) == false
          let has1 := (List.finRange 256).any fun x =>
            rk2DerivBool 48 x.val == c &&
            (if isBD then xor (bit8 x.val 1) (bit8 x.val 3) else bit8 x.val 3) == cm &&
            bitParity8 (w &&& x.val) == true
          has0 && has1) = true := by decide

/-- Micro-corner #2 algebraic kill for the two surviving linear forms `u ∈ {8, 10}` (`d` or `b + d`)! -/
private lemma rk2_mc2_kill_u8_u10 (c : Bool) (isBD : Bool) (cm : ZMod 2)
    (u₀ v₀ Q : BFun 8) (hu₀ : IsAffine u₀) (hv₀ : IsAffine v₀) (hQq : IsQuad Q)
    (hfeq : ∀ x : Vec 8, f2Deriv (fin256ToVec 48) det3_rk2_a1 x = boolToZ2 c →
      det3_rk2_a1 x = ((if isBD then x 1 + x 3 else x 3) + cm) * (u₀ x * v₀ x) + Q x) :
    False := by
  let ed : Vec 8 := Pi.single 3 1
  let ei : Vec 8 := Pi.single 7 1
  have h48_ed : ∀ x : Vec 8, f2Deriv (fin256ToVec 48) det3_rk2_a1 (x + ed) =
      f2Deriv (fin256ToVec 48) det3_rk2_a1 x := by
    have hdec : ∀ m : Fin 256, rk2DerivBool 48 (m.val ^^^ 8) = rk2DerivBool 48 m.val :=
      forall_fin256_of_16x16 _ (by decide)
    intro x
    have hed : fin256ToVec 8 = ed := by ext i; fin_cases i <;> decide
    have hadd : vecToFin256 (x + ed) = fin256Xor (vecToFin256 x) 8 := by
      have h1 : fin256ToVec (fin256Xor (vecToFin256 x) 8) = x + ed := by
        rw [fin256ToVec_xor, fin256ToVec_vecToFin256, hed]
      rw [← h1, vecToFin256_fin256ToVec]
    rw [rk2_f2Deriv_eq_bool, rk2_f2Deriv_eq_bool, hadd, vecToFin256_fin256ToVec]
    change boolToZ2 (rk2DerivBool 48 ((vecToFin256 x).val ^^^ 8)) = boolToZ2 (rk2DerivBool 48 (vecToFin256 x).val)
    rw [hdec]
  have h48_ei : ∀ x : Vec 8, f2Deriv (fin256ToVec 48) det3_rk2_a1 (x + ei) =
      f2Deriv (fin256ToVec 48) det3_rk2_a1 x := by
    have hdec : ∀ m : Fin 256, rk2DerivBool 48 (m.val ^^^ 128) = rk2DerivBool 48 m.val :=
      forall_fin256_of_16x16 _ (by decide)
    intro x
    have hei : fin256ToVec 128 = ei := by ext i; fin_cases i <;> decide
    have hadd : vecToFin256 (x + ei) = fin256Xor (vecToFin256 x) 128 := by
      have h1 : fin256ToVec (fin256Xor (vecToFin256 x) 128) = x + ei := by
        rw [fin256ToVec_xor, fin256ToVec_vecToFin256, hei]
      rw [← h1, vecToFin256_fin256ToVec]
    rw [rk2_f2Deriv_eq_bool, rk2_f2Deriv_eq_bool, hadd, vecToFin256_fin256ToVec]
    change boolToZ2 (rk2DerivBool 48 ((vecToFin256 x).val ^^^ 128)) = boolToZ2 (rk2DerivBool 48 (vecToFin256 x).val)
    rw [hdec]
  let m : BFun 8 := fun x => (if isBD then x 1 + x 3 else x 3) + cm
  have hm_ed : ∀ x, m (x + ed) = m x + 1 := fun x => by
    dsimp only [m, ed]; cases isBD <;> simp <;> ring
  have hm_ei : ∀ x, m (x + ei) = m x := fun x => by
    dsimp only [m, ei]; cases isBD <;> simp
  have hf_ed : ∀ x : Vec 8, f2Deriv ed det3_rk2_a1 x = x 1 * x 7 + x 2 * x 6 := fun x => by
    simp only [f2Deriv, det3_rk2_a1, ed, Pi.add_apply, Pi.single_apply]
    have hsimp : ∀ i : Fin 8, i ≠ 3 → (if i = 3 then (1 : ZMod 2) else 0) = 0 := fun i hi => by simp [hi]
    simp only [hsimp 0 (by decide), hsimp 1 (by decide), hsimp 2 (by decide),
      hsimp 4 (by decide), hsimp 5 (by decide), hsimp 6 (by decide), hsimp 7 (by decide), ↓reduceIte, add_zero]
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc x 0 * ((x 0 + 1) * x 7 + x 4 * x 6) + x 1 * ((x 3 + 1) * x 7 + x 4 * x 5) +
          x 2 * ((x 3 + 1) * x 6 + (x 0 + 1) * x 5) +
          (x 0 * ((x 0 + 1) * x 7 + x 4 * x 6) + x 1 * (x 3 * x 7 + x 4 * x 5) +
           x 2 * (x 3 * x 6 + (x 0 + 1) * x 5))
        = x 1 * x 7 + x 2 * x 6 +
          2 * (x 0 * ((x 0 + 1) * x 7 + x 4 * x 6) + x 1 * (x 3 * x 7 + x 4 * x 5) +
               x 2 * (x 3 * x 6 + (x 0 + 1) * x 5)) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  let u₀' : BFun 8 := fun x => u₀ (x + ed)
  let v₀' : BFun 8 := fun x => v₀ (x + ed)
  let affQ : BFun 8 := f2Deriv ed Q
  have hu₀' : IsAffine u₀' := by
    rcases hu₀ with ⟨c0, w0, hw0⟩
    exact ⟨c0 + w0 ⬝ᵥ ed, w0, fun x => by simp [u₀', hw0, dotProduct_add]; ring⟩
  have hv₀' : IsAffine v₀' := by
    rcases hv₀ with ⟨c0, w0, hw0⟩
    exact ⟨c0 + w0 ⬝ᵥ ed, w0, fun x => by simp [v₀', hw0, dotProduct_add]; ring⟩
  have haffQ : IsAffine affQ := isQuad_f2Deriv_isAffine hQq ed
  have hslice : ∀ x : Vec 8, f2Deriv (fin256ToVec 48) det3_rk2_a1 x = boolToZ2 c → m x = 0 →
      x 1 * x 7 + x 2 * x 6 = u₀' x * v₀' x + affQ x := by
    intro x h48 hmx
    have h0 := hfeq x h48
    have h1 := hfeq (x + ed) ((h48_ed x).trans h48)
    have h0' : det3_rk2_a1 x = Q x := by simpa [m, hmx] using h0
    have h1' : det3_rk2_a1 (x + ed) = u₀' x * v₀' x + Q (x + ed) := by
      have hm1 : ((if isBD then (x + ed) 1 + (x + ed) 3 else (x + ed) 3) + cm) = 1 := by
        change m (x + ed) = 1; rw [hm_ed, hmx, zero_add]
      rw [h1, hm1, one_mul]
    have hed_eq : f2Deriv ed det3_rk2_a1 x = u₀' x * v₀' x + affQ x := by
      change det3_rk2_a1 (x + ed) + det3_rk2_a1 x = u₀' x * v₀' x + (Q (x + ed) + Q x)
      rw [h1', h0']; ring
    rw [← hf_ed x, hed_eq]
  rcases hu₀' with ⟨cu, wu, hwu⟩
  rcases hv₀' with ⟨cv, wv, hwv⟩
  rcases haffQ with ⟨cq, wq, hwq⟩
  let au : ZMod 2 := wu ⬝ᵥ ei
  let av : ZMod 2 := wv ⬝ᵥ ei
  let aq : ZMod 2 := wq ⬝ᵥ ei
  -- Take `f2Deriv ei` of `hslice` on `{D_48 = c, m = 0}`!
  let wL : Vec 8 := Pi.single 1 1 + au • wv + av • wu
  let cL : ZMod 2 := au * cv + av * cu + au * av + aq
  have hL_zero : ∀ x : Vec 8, f2Deriv (fin256ToVec 48) det3_rk2_a1 x = boolToZ2 c → m x = 0 →
      wL ⬝ᵥ x = cL := by
    intro x h48 hmx
    have s0 := hslice x h48 hmx
    have s1 := hslice (x + ei) ((h48_ei x).trans h48) ((hm_ei x).trans hmx)
    have hlhs : ((x + ei) 1 * (x + ei) 7 + (x + ei) 2 * (x + ei) 6) + (x 1 * x 7 + x 2 * x 6) = x 1 := by
      simp only [ei, Pi.add_apply, Pi.single_apply]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      have h1 : (if (1 : Fin 8) = 7 then (1 : ZMod 2) else 0) = 0 := by decide
      have h2' : (if (2 : Fin 8) = 7 then (1 : ZMod 2) else 0) = 0 := by decide
      have h6 : (if (6 : Fin 8) = 7 then (1 : ZMod 2) else 0) = 0 := by decide
      simp only [h1, h2', h6, ↓reduceIte, add_zero]
      calc x 1 * (x 7 + 1) + x 2 * x 6 + (x 1 * x 7 + x 2 * x 6)
          = x 1 + 2 * (x 1 * x 7 + x 2 * x 6) := by ring
        _ = x 1 := by rw [h2, zero_mul, add_zero]
    have hrhs : (u₀' (x + ei) * v₀' (x + ei) + affQ (x + ei)) + (u₀' x * v₀' x + affQ x) =
        au * (cv + wv ⬝ᵥ x) + av * (cu + wu ⬝ᵥ x) + au * av + aq := by
      rw [hwu, hwu, hwv, hwv, hwq, hwq, dotProduct_add, dotProduct_add, dotProduct_add]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      dsimp only [au, av, aq]
      calc (cu + (wu ⬝ᵥ x + wu ⬝ᵥ ei)) * (cv + (wv ⬝ᵥ x + wv ⬝ᵥ ei)) + (cq + (wq ⬝ᵥ x + wq ⬝ᵥ ei)) +
            ((cu + wu ⬝ᵥ x) * (cv + wv ⬝ᵥ x) + (cq + wq ⬝ᵥ x))
          = (wu ⬝ᵥ ei) * (cv + wv ⬝ᵥ x) + (wv ⬝ᵥ ei) * (cu + wu ⬝ᵥ x) + (wu ⬝ᵥ ei) * (wv ⬝ᵥ ei) + wq ⬝ᵥ ei +
            2 * ((cu + wu ⬝ᵥ x) * (cv + wv ⬝ᵥ x) + (cq + wq ⬝ᵥ x)) := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
    have hcomb : x 1 = au * (cv + wv ⬝ᵥ x) + av * (cu + wu ⬝ᵥ x) + au * av + aq := by
      rw [← hlhs, s1, s0, hrhs]
    have hdot : wL ⬝ᵥ x = x 1 + au * (wv ⬝ᵥ x) + av * (wu ⬝ᵥ x) := by
      simp [wL, add_dotProduct, smul_dotProduct, single_dotProduct]
    rw [hdot, hcomb]
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc au * (cv + wv ⬝ᵥ x) + av * (cu + wu ⬝ᵥ x) + au * av + aq + au * (wv ⬝ᵥ x) + av * (wu ⬝ᵥ x)
        = cL + 2 * (au * (wv ⬝ᵥ x) + av * (wu ⬝ᵥ x)) := by dsimp only [cL]; ring
      _ = cL := by rw [h2, zero_mul, add_zero]
  -- By `rk2_d48_aff_vanish_dec`, `vecToFin256 wL ∈ {0, target}`!
  let wm : Fin 256 := vecToFin256 wL
  let target : Fin 256 := if isBD then 10 else 8
  have hwm_cases : wm = 0 ∨ wm = target := by
    by_contra hne; push Not at hne
    have hne0 : wm.val ≠ 0 := fun h => hne.1 (Fin.ext h)
    have hnet : wm.val ≠ target.val := fun h => hne.2 (Fin.ext h)
    let cmb : Bool := if cm = 0 then false else true
    have hcmb : boolToZ2 cmb = cm := by rcases zmod2_eq_zero_or_one cm with rfl | rfl <;> rfl
    have h1 := List.all_eq_true.mp rk2_d48_aff_vanish_dec c (by cases c <;> simp)
    have h2 := List.all_eq_true.mp h1 isBD (by cases isBD <;> simp)
    have h3 := List.all_eq_true.mp h2 cmb (by cases cmb <;> simp)
    have h4 := List.all_eq_true.mp h3 ⟨wm.val / 16, by omega⟩ (List.mem_finRange _)
    have h5 := List.all_eq_true.mp h4 ⟨wm.val % 16, by omega⟩ (List.mem_finRange _)
    have hbv : wm.val / 16 * 16 + wm.val % 16 = wm.val := by omega
    dsimp only at h5; rw [hbv] at h5
    have htval : (if isBD then (10 : Nat) else 8) = target.val := by cases isBD <;> rfl
    rw [htval] at h5
    have hcond : (wm.val == 0 || wm.val == target.val) = false := by
      simp [Bool.or_eq_false_iff, hne0, hnet]
    rw [hcond] at h5
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h5
    rcases h5 with ⟨⟨x0, _, hx0⟩, ⟨x1, _, hx1⟩⟩
    have hcheck_m : ∀ x : Fin 256,
        (if isBD then xor (bit8 x.val 1) (bit8 x.val 3) else bit8 x.val 3) = cmb →
        m (fin256ToVec x) = 0 := fun x hx => by
      dsimp only [m]
      have h1' : (if isBD then fin256ToVec x 1 + fin256ToVec x 3 else fin256ToVec x 3) = boolToZ2 cmb := by
        rw [← hx]; cases isBD <;> simp [fin256ToVec, boolToZ2_xor]
      rw [h1', hcmb, zmod2_add_self]
    have h0' := hL_zero (fin256ToVec x0)
      (by rw [rk2_f2Deriv_eq_bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec];
          change boolToZ2 (rk2DerivBool 48 x0.val) = boolToZ2 c; rw [hx0.1.1])
      (hcheck_m x0 hx0.1.2)
    have h1' := hL_zero (fin256ToVec x1)
      (by rw [rk2_f2Deriv_eq_bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec];
          change boolToZ2 (rk2DerivBool 48 x1.val) = boolToZ2 c; rw [hx1.1.1])
      (hcheck_m x1 hx1.1.2)
    rw [← fin256ToVec_vecToFin256 wL] at h0' h1'
    change fin256ToVec wm ⬝ᵥ fin256ToVec x0 = cL at h0'
    change fin256ToVec wm ⬝ᵥ fin256ToVec x1 = cL at h1'
    rw [dotProduct_fin256ToVec_eq_bitParity8, hx0.2] at h0'
    rw [dotProduct_fin256ToVec_eq_bitParity8, hx1.2] at h1'
    have h01 : boolToZ2 false = boolToZ2 true := h0'.trans h1'.symm
    exact zero_ne_one h01
  -- Therefore `au * v₀' x + av * u₀' x = x 1 + const` on `{m x = 0}`!
  have hrel : ∃ c_rel : ZMod 2, ∀ x : Vec 8, m x = 0 →
      au * v₀' x + av * u₀' x = x 1 + c_rel := by
    have htarget_dot : ∀ x : Vec 8, fin256ToVec target ⬝ᵥ x = if isBD then x 1 + x 3 else x 3 := fun x => by
      cases isBD <;> simp only [target, Bool.false_eq_true, ↓reduceIte, dotProduct, Fin.sum_univ_eight]
      · have hd : ∀ i : Fin 8, fin256ToVec 8 i = if i = 3 then 1 else 0 := by decide
        simp [hd]
      · have hd : ∀ i : Fin 8, fin256ToVec 10 i = if i = 1 ∨ i = 3 then 1 else 0 := by decide
        simp [hd]
    rcases hwm_cases with h0 | ht
    · have hwL0 : wL = 0 := (vecToFin256_eq_zero_iff wL).mp h0
      refine ⟨au * cv + av * cu, fun x _ => ?_⟩
      have hdot : wL ⬝ᵥ x = 0 := by rw [hwL0, zero_dotProduct]
      have hdot' : wL ⬝ᵥ x = x 1 + au * (wv ⬝ᵥ x) + av * (wu ⬝ᵥ x) := by
        simp [wL, add_dotProduct, smul_dotProduct, single_dotProduct]
      rw [hdot'] at hdot
      rw [hwu, hwv]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc au * (cv + wv ⬝ᵥ x) + av * (cu + wu ⬝ᵥ x)
          = au * (cv + wv ⬝ᵥ x) + av * (cu + wu ⬝ᵥ x) + 2 * x 1 := by rw [h2, zero_mul, add_zero]
        _ = (x 1 + au * (wv ⬝ᵥ x) + av * (wu ⬝ᵥ x)) + x 1 + (au * cv + av * cu) := by ring
        _ = x 1 + (au * cv + av * cu) := by rw [hdot, zero_add]
    · have hwLt : wL = fin256ToVec target := by rw [← fin256ToVec_vecToFin256 wL]; exact congrArg fin256ToVec ht
      refine ⟨cm + au * cv + av * cu, fun x hmx => ?_⟩
      have hdot : wL ⬝ᵥ x = cm := by
        rw [hwLt, htarget_dot]
        dsimp only [m] at hmx
        calc (if isBD then x 1 + x 3 else x 3)
            = ((if isBD then x 1 + x 3 else x 3) + cm) + cm := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = cm := by rw [hmx, zero_add]
      have hdot' : wL ⬝ᵥ x = x 1 + au * (wv ⬝ᵥ x) + av * (wu ⬝ᵥ x) := by
        simp [wL, add_dotProduct, smul_dotProduct, single_dotProduct]
      rw [hdot'] at hdot
      rw [hwu, hwv]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc au * (cv + wv ⬝ᵥ x) + av * (cu + wu ⬝ᵥ x)
          = au * (cv + wv ⬝ᵥ x) + av * (cu + wu ⬝ᵥ x) + 2 * x 1 := by rw [h2, zero_mul, add_zero]
        _ = (x 1 + au * (wv ⬝ᵥ x) + av * (wu ⬝ᵥ x)) + x 1 + (au * cv + av * cu) := by ring
        _ = x 1 + (cm + au * cv + av * cu) := by rw [hdot]; ring
  -- Hence on `{D_48 = c, m = 0, x 1 = 1}`, `x 1 * x 7 + x 2 * x 6` agrees with an AFFINE function!
  rcases hrel with ⟨c_rel, hrel⟩
  have haff_on : ∃ A : BFun 8, IsAffine A ∧ ∀ x : Vec 8,
      f2Deriv (fin256ToVec 48) det3_rk2_a1 x = boolToZ2 c → m x = 0 → x 1 = 1 →
      x 1 * x 7 + x 2 * x 6 = A x := by
    rcases zmod2_eq_zero_or_one au with hau | hau <;> rcases zmod2_eq_zero_or_one av with hav | hav
    · exfalso
      -- `x 1 + c_rel = 0` on `{m x = 0}`, contradicting points with `x 1 = 0` and `x 1 = 1`!
      let x0 : Vec 8 := if cm = 0 then 0 else Pi.single 3 1
      let x1 : Vec 8 := Pi.single 1 1 + if (isBD && (cm == 0)) || (!isBD && (cm == 1)) then Pi.single 3 1 else 0
      have hm0 : m x0 = 0 := by
        dsimp only [m, x0]; cases isBD <;> rcases zmod2_eq_zero_or_one cm with rfl | rfl <;> decide
      have hm1 : m x1 = 0 := by
        dsimp only [m, x1]; cases isBD <;> rcases zmod2_eq_zero_or_one cm with rfl | rfl <;> decide
      have h0 := hrel x0 hm0; have h1 := hrel x1 hm1
      rw [hau, hav] at h0 h1
      have hx0 : x0 1 = 0 := by dsimp only [x0]; rcases zmod2_eq_zero_or_one cm with rfl | rfl <;> decide
      have hx1 : x1 1 = 1 := by dsimp only [x1]; cases isBD <;> rcases zmod2_eq_zero_or_one cm with rfl | rfl <;> decide
      rw [hx0] at h0; rw [hx1] at h1
      simp only [zero_mul, add_zero, zero_add] at h0 h1
      rw [← h0, add_zero] at h1; exact one_ne_zero h1.symm
    · refine ⟨(1 + c_rel) • v₀' + affQ, isAffine_add (isAffine_smul _ ⟨cv, wv, hwv⟩) ⟨cq, wq, hwq⟩, ?_⟩
      intro x h48 hmx hb1
      have hu : u₀' x = 1 + c_rel := by
        have h := hrel x hmx; rw [hau, hav, hb1] at h; simpa using h
      rw [hslice x h48 hmx, hu]; rfl
    · refine ⟨(1 + c_rel) • u₀' + affQ, isAffine_add (isAffine_smul _ ⟨cu, wu, hwu⟩) ⟨cq, wq, hwq⟩, ?_⟩
      intro x h48 hmx hb1
      have hv : v₀' x = 1 + c_rel := by
        have h := hrel x hmx; rw [hau, hav, hb1] at h; simpa using h
      rw [hslice x h48 hmx, hv]; simp [mul_comm]
    · refine ⟨c_rel • u₀' + affQ, isAffine_add (isAffine_smul _ ⟨cu, wu, hwu⟩) ⟨cq, wq, hwq⟩, ?_⟩
      intro x h48 hmx hb1
      have hv : v₀' x = u₀' x + (1 + c_rel) := by
        have h := hrel x hmx; rw [hau, hav, hb1] at h
        simp only [one_mul] at h
        calc v₀' x = (v₀' x + u₀' x) + u₀' x := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = (1 + c_rel) + u₀' x := by rw [h]
          _ = u₀' x + (1 + c_rel) := add_comm _ _
      rw [hslice x h48 hmx, hv]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsq : u₀' x * u₀' x = u₀' x := zmod2_mul_self _
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc u₀' x * (u₀' x + (1 + c_rel)) + affQ x
          = (u₀' x * u₀' x) + u₀' x + c_rel * u₀' x + affQ x := by ring
        _ = c_rel * u₀' x + affQ x + 2 * u₀' x := by rw [hsq]; ring
        _ = c_rel * u₀' x + affQ x := by rw [h2, zero_mul, add_zero]
  -- Refute `haff_on` with the 4-point square for `(c, d_val)`!
  rcases haff_on with ⟨A, ⟨cA, wA, hwA⟩, hAeq⟩
  have hsq_refute : ∀ (p0 p1 p2 p3 : Fin 256),
      fin256ToVec p0 + fin256ToVec p1 + fin256ToVec p2 + fin256ToVec p3 = 0 →
      (∀ p ∈ ([p0, p1, p2, p3] : List (Fin 256)),
        f2Deriv (fin256ToVec 48) det3_rk2_a1 (fin256ToVec p) = boolToZ2 c ∧
        m (fin256ToVec p) = 0 ∧ fin256ToVec p 1 = 1) →
      (fin256ToVec p0 1 * fin256ToVec p0 7 + fin256ToVec p0 2 * fin256ToVec p0 6) +
      (fin256ToVec p1 1 * fin256ToVec p1 7 + fin256ToVec p1 2 * fin256ToVec p1 6) +
      (fin256ToVec p2 1 * fin256ToVec p2 7 + fin256ToVec p2 2 * fin256ToVec p2 6) +
      (fin256ToVec p3 1 * fin256ToVec p3 7 + fin256ToVec p3 2 * fin256ToVec p3 6) = 1 → False := by
    intro p0 p1 p2 p3 hsum hmem h1
    have h0' := hAeq (fin256ToVec p0) (hmem p0 (by simp)).1 (hmem p0 (by simp)).2.1 (hmem p0 (by simp)).2.2
    have h1' := hAeq (fin256ToVec p1) (hmem p1 (by simp)).1 (hmem p1 (by simp)).2.1 (hmem p1 (by simp)).2.2
    have h2' := hAeq (fin256ToVec p2) (hmem p2 (by simp)).1 (hmem p2 (by simp)).2.1 (hmem p2 (by simp)).2.2
    have h3' := hAeq (fin256ToVec p3) (hmem p3 (by simp)).1 (hmem p3 (by simp)).2.1 (hmem p3 (by simp)).2.2
    rw [h0', h1', h2', h3', hwA, hwA, hwA, hwA] at h1
    have hA0 : (cA + wA ⬝ᵥ fin256ToVec p0) + (cA + wA ⬝ᵥ fin256ToVec p1) +
        (cA + wA ⬝ᵥ fin256ToVec p2) + (cA + wA ⬝ᵥ fin256ToVec p3) = 0 := by
      have h4 : (4 : ZMod 2) = 0 := by decide
      calc (cA + wA ⬝ᵥ fin256ToVec p0) + (cA + wA ⬝ᵥ fin256ToVec p1) +
            (cA + wA ⬝ᵥ fin256ToVec p2) + (cA + wA ⬝ᵥ fin256ToVec p3)
          = 4 * cA + wA ⬝ᵥ (fin256ToVec p0 + fin256ToVec p1 + fin256ToVec p2 + fin256ToVec p3) := by
            simp only [dotProduct_add]; ring
        _ = 0 := by rw [h4, zero_mul, hsum, dotProduct_zero, add_zero]
    rw [hA0] at h1; exact zero_ne_one h1
  have hchk : ∀ (p : Fin 256) (dv : Bool),
      rk2DerivBool 48 p.val = c → bit8 p.val 1 = true → bit8 p.val 3 = dv →
      (if isBD then (1 : ZMod 2) + boolToZ2 dv else boolToZ2 dv) + cm = 0 →
      f2Deriv (fin256ToVec 48) det3_rk2_a1 (fin256ToVec p) = boolToZ2 c ∧
      m (fin256ToVec p) = 0 ∧ fin256ToVec p 1 = 1 := by
    intro p dv h48 hb hd hmeq
    refine ⟨?_, ?_, ?_⟩
    · rw [rk2_f2Deriv_eq_bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec]
      change boolToZ2 (rk2DerivBool 48 p.val) = boolToZ2 c; rw [h48]
    · dsimp only [m]; have hb' : fin256ToVec p 1 = 1 := by simp [fin256ToVec, hb, boolToZ2]
      have hd' : fin256ToVec p 3 = boolToZ2 dv := by simp [fin256ToVec, hd]
      rw [hb', hd']; exact hmeq
    · simp [fin256ToVec, hb, boolToZ2]
  cases c <;> cases isBD <;> rcases zmod2_eq_zero_or_one cm with rfl | rfl
  · exact hsq_refute 6 18 70 82 (by ext i; fin_cases i <;> decide)
      (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 6 false (by decide) (by decide) (by decide) (by decide)
                      rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 18 false (by decide) (by decide) (by decide) (by decide)
                      rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 70 false (by decide) (by decide) (by decide) (by decide)
                      have rfl' := List.mem_singleton.mp hp; subst rfl'; exact hchk 82 false (by decide) (by decide) (by decide) (by decide))
      (by decide)
  · exact hsq_refute 14 26 78 90 (by ext i; fin_cases i <;> decide)
      (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 14 true (by decide) (by decide) (by decide) (by decide)
                      rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 26 true (by decide) (by decide) (by decide) (by decide)
                      rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 78 true (by decide) (by decide) (by decide) (by decide)
                      have rfl' := List.mem_singleton.mp hp; subst rfl'; exact hchk 90 true (by decide) (by decide) (by decide) (by decide))
      (by decide)
  · exact hsq_refute 14 26 78 90 (by ext i; fin_cases i <;> decide)
      (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 14 true (by decide) (by decide) (by decide) (by decide)
                      rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 26 true (by decide) (by decide) (by decide) (by decide)
                      rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 78 true (by decide) (by decide) (by decide) (by decide)
                      have rfl' := List.mem_singleton.mp hp; subst rfl'; exact hchk 90 true (by decide) (by decide) (by decide) (by decide))
      (by decide)
  · exact hsq_refute 6 18 70 82 (by ext i; fin_cases i <;> decide)
      (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 6 false (by decide) (by decide) (by decide) (by decide)
                      rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 18 false (by decide) (by decide) (by decide) (by decide)
                      rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 70 false (by decide) (by decide) (by decide) (by decide)
                      have rfl' := List.mem_singleton.mp hp; subst rfl'; exact hchk 82 false (by decide) (by decide) (by decide) (by decide))
      (by decide)
  · exact hsq_refute 2 7 83 86 (by ext i; fin_cases i <;> decide)
      (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 2 false (by decide) (by decide) (by decide) (by decide)
                      rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 7 false (by decide) (by decide) (by decide) (by decide)
                      rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 83 false (by decide) (by decide) (by decide) (by decide)
                      have rfl' := List.mem_singleton.mp hp; subst rfl'; exact hchk 86 false (by decide) (by decide) (by decide) (by decide))
      (by decide)
  · exact hsq_refute 10 15 91 94 (by ext i; fin_cases i <;> decide)
      (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 10 true (by decide) (by decide) (by decide) (by decide)
                      rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 15 true (by decide) (by decide) (by decide) (by decide)
                      rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 91 true (by decide) (by decide) (by decide) (by decide)
                      have rfl' := List.mem_singleton.mp hp; subst rfl'; exact hchk 94 true (by decide) (by decide) (by decide) (by decide))
      (by decide)
  · exact hsq_refute 10 15 91 94 (by ext i; fin_cases i <;> decide)
      (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 10 true (by decide) (by decide) (by decide) (by decide)
                      rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 15 true (by decide) (by decide) (by decide) (by decide)
                      rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 91 true (by decide) (by decide) (by decide) (by decide)
                      have rfl' := List.mem_singleton.mp hp; subst rfl'; exact hchk 94 true (by decide) (by decide) (by decide) (by decide))
      (by decide)
  · exact hsq_refute 2 7 83 86 (by ext i; fin_cases i <;> decide)
      (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 2 false (by decide) (by decide) (by decide) (by decide)
                      rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 7 false (by decide) (by decide) (by decide) (by decide)
                      rcases List.mem_cons.mp hp with rfl | hp; · exact hchk 83 false (by decide) (by decide) (by decide) (by decide)
                      have rfl' := List.mem_singleton.mp hp; subst rfl'; exact hchk 86 false (by decide) (by decide) (by decide) (by decide))
      (by decide)

/-- Universal 3-gate decomposition on `{D = c}` when `D ∈ wireSpan P 3` is a rank-4 quadratic! -/
private lemma three_gate_on_rk4_slice {n : ℕ} (P : MCProgram n 3) {D Q : BFun n}
    (hD_mem : D ∈ wireSpan P 3) (hDq : IsQuad D) (hDrk : 4 ≤ quadRank D)
    (hQ_mem : Q ∈ wireSpan P 3) (c : ZMod 2) :
    (∃ Qq : BFun n, IsQuad Qq ∧ ∀ x, D x = c → Q x = Qq x) ∨
    (∃ (u : Vec n) (cu : ZMod 2) (u₀ v₀ Qq : BFun n),
      u ≠ 0 ∧ IsAffine u₀ ∧ IsAffine v₀ ∧ IsQuad Qq ∧
      ∀ x, D x = c → Q x = (u ⬝ᵥ x + cu) * (u₀ x * v₀ x) + Qq x) := by
  have hwa0 : ∀ g ∈ wireSpan P 0, IsAffine g := wireSpan_zero_isAffine P
  have hL0 : IsAffine (P.gateLhs 0) := hwa0 _ (gateLhs_mem_wireSpan P 0)
  have hR0 : IsAffine (P.gateRhs 0) := hwa0 _ (gateRhs_mem_wireSpan P 0)
  have hg0eq : P.gateFun 0 = P.gateLhs 0 * P.gateRhs 0 := P.gateFun_eq_mul 0
  have hg0q : IsQuad (P.gateFun 0) := hg0eq ▸ isAffine_mul_isQuad hL0 hR0
  have hg0rk : quadRank (P.gateFun 0) ≤ 2 := hg0eq ▸ quadRank_aff_mul_le_two hL0 hR0
  have hws1 : ∀ g ∈ wireSpan P 1, ∃ (a' : BFun n) (d : ZMod 2), IsAffine a' ∧ g = a' + d • P.gateFun 0 := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    refine ⟨a', c' 0, ha', ?_⟩
    rw [Fin.sum_univ_three, hc' 1 (by decide), hc' 2 (by decide), zero_smul, zero_smul, add_zero, add_zero]
  have hws2 : ∀ g ∈ wireSpan P 2, ∃ (a' : BFun n) (d0 d1 : ZMod 2),
      IsAffine a' ∧ g = a' + d0 • P.gateFun 0 + d1 • P.gateFun 1 := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    refine ⟨a', c' 0, c' 1, ha', ?_⟩
    rw [Fin.sum_univ_three, hc' 2 (by decide), zero_smul, add_zero, add_assoc]
  have hreduce : ∀ (m : BFun n) (Qq : BFun n), IsAffine m → IsQuad Qq →
      (∀ x, D x = c → Q x = m x * P.gateFun 0 x + Qq x) →
      (∃ Qq' : BFun n, IsQuad Qq' ∧ ∀ x, D x = c → Q x = Qq' x) ∨
      (∃ (u : Vec n) (cu : ZMod 2) (u₀ v₀ Qq' : BFun n),
        u ≠ 0 ∧ IsAffine u₀ ∧ IsAffine v₀ ∧ IsQuad Qq' ∧
        ∀ x, D x = c → Q x = (u ⬝ᵥ x + cu) * (u₀ x * v₀ x) + Qq' x) := by
    intro m Qq hm hQqq hrel
    rcases hm with ⟨cm, um, hum⟩
    by_cases hum0 : um = 0
    · left; refine ⟨cm • P.gateFun 0 + Qq, isQuad_add (isQuad_smul _ hg0q) hQqq, fun x hx => ?_⟩
      rw [hrel x hx, hum, hum0, zero_dotProduct, add_zero]; rfl
    · right; refine ⟨um, cm, P.gateLhs 0, P.gateRhs 0, Qq, hum0, hL0, hR0, hQqq, fun x hx => ?_⟩
      rw [hrel x hx, hum, hg0eq, add_comm cm]; rfl
  rw [wireSpan_mem_iff_exists_comb] at hD_mem hQ_mem
  rcases hD_mem with ⟨aD, cD, haD, _, hDeq⟩
  rcases hQ_mem with ⟨aQ, cQ, haQ, _, hQeq⟩
  by_cases hq1 : IsQuad (P.gateFun 1)
  · by_cases hq2 : IsQuad (P.gateFun 2)
    · left; refine ⟨Q, ?_, fun _ _ => rfl⟩
      rw [hQeq, Fin.sum_univ_three]
      exact isQuad_add (isQuad_of_isAffine haQ)
        (isQuad_add (isQuad_add (isQuad_smul _ hg0q) (isQuad_smul _ hq1)) (isQuad_smul _ hq2))
    · -- IsQuad g1, ¬ IsQuad g2!
      have hcD2 : cD 2 = 0 := by
        rcases zmod2_eq_zero_or_one (cD 2) with h | h; exact h
        exfalso; apply hq2
        have heq : P.gateFun 2 = D + (aD + cD 0 • P.gateFun 0 + cD 1 • P.gateFun 1) := by
          rw [hDeq, Fin.sum_univ_three, h, one_smul]; ext x
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc P.gateFun 2 x = P.gateFun 2 x + 2 * (aD x + cD 0 * P.gateFun 0 x + cD 1 * P.gateFun 1 x) := by
                rw [h2, zero_mul, add_zero]
            _ = _ := by ring
        rw [heq]; exact isQuad_add hDq (isQuad_add (isQuad_add (isQuad_of_isAffine haD) (isQuad_smul _ hg0q)) (isQuad_smul _ hq1))
      have hcD1 : cD 1 = 1 := by
        rcases zmod2_eq_zero_or_one (cD 1) with h | h
        · exfalso
          have heq : D = cD 0 • P.gateFun 0 + aD := by
            rw [hDeq, Fin.sum_univ_three, hcD2, h]; simp [add_comm]
          rw [heq, quadRank_add_affine _ _ haD] at hDrk
          have := le_trans (quadRank_smul_le (cD 0) (P.gateFun 0)) hg0rk; omega
        · exact h
      -- On `{D x = c}`, `g1 x = c + aD x + cD 0 * g0 x`!
      have hg1_sl : ∀ x, D x = c → P.gateFun 1 x = (c + aD x) + cD 0 * P.gateFun 0 x := by
        intro x hx
        have hd := congr_fun hDeq x; rw [hx, Fin.sum_univ_three, hcD2, hcD1] at hd
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul] at hd
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc P.gateFun 1 x
            = P.gateFun 1 x + 2 * (aD x + cD 0 * P.gateFun 0 x) := by rw [h2, zero_mul, add_zero]
          _ = (aD x + (cD 0 * P.gateFun 0 x + P.gateFun 1 x)) + aD x + cD 0 * P.gateFun 0 x := by ring
          _ = (c + aD x) + cD 0 * P.gateFun 0 x := by rw [← hd]
      rcases hws2 _ (gateLhs_mem_wireSpan P 2) with ⟨l2, α0, α1, hl2, hL2⟩
      rcases hws2 _ (gateRhs_mem_wireSpan P 2) with ⟨r2, β0, β1, hr2, hR2⟩
      let l2' : BFun n := l2 + α1 • (aD + fun _ => c)
      let r2' : BFun n := r2 + β1 • (aD + fun _ => c)
      let a2 : ZMod 2 := α0 + α1 * cD 0
      let b2 : ZMod 2 := β0 + β1 * cD 0
      have hl2' : IsAffine l2' := isAffine_add hl2 (isAffine_smul _ (isAffine_add haD (isAffine_const c)))
      have hr2' : IsAffine r2' := isAffine_add hr2 (isAffine_smul _ (isAffine_add haD (isAffine_const c)))
      let m2 : BFun n := a2 • r2' + b2 • l2' + fun _ => a2 * b2
      have hm2 : IsAffine m2 := isAffine_add (isAffine_add (isAffine_smul _ hr2') (isAffine_smul _ hl2')) (isAffine_const _)
      have hg2_sl : ∀ x, D x = c → P.gateFun 2 x = m2 x * P.gateFun 0 x + l2' x * r2' x := by
        intro x hx
        rw [P.gateFun_eq_mul 2, Pi.mul_apply, hL2, hR2]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg1_sl x hx]
        have hgsq : P.gateFun 0 x * P.gateFun 0 x = P.gateFun 0 x := zmod2_mul_self _
        dsimp only [m2, l2', r2', a2, b2]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc (l2 x + α0 * P.gateFun 0 x + α1 * (c + aD x + cD 0 * P.gateFun 0 x)) *
              (r2 x + β0 * P.gateFun 0 x + β1 * (c + aD x + cD 0 * P.gateFun 0 x))
            = (l2 x + α1 * (aD x + c)) * (r2 x + β1 * (aD x + c)) +
              ((α0 + α1 * cD 0) * (r2 x + β1 * (aD x + c)) +
               (β0 + β1 * cD 0) * (l2 x + α1 * (aD x + c))) * P.gateFun 0 x +
              ((α0 + α1 * cD 0) * (β0 + β1 * cD 0)) * (P.gateFun 0 x * P.gateFun 0 x) := by ring
          _ = _ := by rw [hgsq]; ring
      refine hreduce (cQ 2 • m2) (aQ + cQ 0 • P.gateFun 0 + cQ 1 • P.gateFun 1 + cQ 2 • (l2' * r2'))
        (isAffine_smul _ hm2)
        (isQuad_add (isQuad_add (isQuad_add (isQuad_of_isAffine haQ) (isQuad_smul _ hg0q)) (isQuad_smul _ hq1))
          (isQuad_smul _ (isAffine_mul_isQuad hl2' hr2'))) fun x hx => ?_
      rw [hQeq, Fin.sum_univ_three]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, hg2_sl x hx]; ring
  · -- ¬ IsQuad g1! Write `g1 = m1 * g0 + l1 * r1` and `g2 = cD 1 * g1 + quad`!
    rcases hws1 _ (gateLhs_mem_wireSpan P 1) with ⟨l1, d1, hl1, hL1⟩
    rcases hws1 _ (gateRhs_mem_wireSpan P 1) with ⟨r1, d2, hr1, hR1⟩
    let m1 : BFun n := d1 • r1 + d2 • l1 + fun _ => d1 * d2
    have hm1 : IsAffine m1 := isAffine_add (isAffine_add (isAffine_smul _ hr1) (isAffine_smul _ hl1)) (isAffine_const _)
    have hg1_exp : P.gateFun 1 = m1 * P.gateFun 0 + l1 * r1 := by
      rw [P.gateFun_eq_mul 1, hL1, hR1]; ext x
      simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m1]
      have hgsq : P.gateFun 0 x * P.gateFun 0 x = P.gateFun 0 x := zmod2_mul_self _
      calc (l1 x + d1 * P.gateFun 0 x) * (r1 x + d2 * P.gateFun 0 x)
          = l1 x * r1 x + (d1 * r1 x + d2 * l1 x) * P.gateFun 0 x +
            (d1 * d2) * (P.gateFun 0 x * P.gateFun 0 x) := by ring
        _ = _ := by rw [hgsq]; ring
    have hcD2 : cD 2 = 1 := by
      rcases zmod2_eq_zero_or_one (cD 2) with h | h
      · exfalso
        have hcD1 : cD 1 = 0 := by
          rcases zmod2_eq_zero_or_one (cD 1) with h1 | h1; exact h1
          exfalso; apply hq1
          have heq : P.gateFun 1 = D + (aD + cD 0 • P.gateFun 0) := by
            rw [hDeq, Fin.sum_univ_three, h, h1]; ext x
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc P.gateFun 1 x = P.gateFun 1 x + 2 * (aD x + cD 0 * P.gateFun 0 x) := by rw [h2, zero_mul, add_zero]
              _ = _ := by ring
          rw [heq]; exact isQuad_add hDq (isQuad_add (isQuad_of_isAffine haD) (isQuad_smul _ hg0q))
        have heq : D = cD 0 • P.gateFun 0 + aD := by
          rw [hDeq, Fin.sum_univ_three, h, hcD1]; simp [add_comm]
        rw [heq, quadRank_add_affine _ _ haD] at hDrk
        have := le_trans (quadRank_smul_le (cD 0) (P.gateFun 0)) hg0rk; omega
      · exact h
    have hg2_eq : P.gateFun 2 = cD 1 • P.gateFun 1 + (D + aD + cD 0 • P.gateFun 0) := by
      rw [hDeq, Fin.sum_univ_three, hcD2]; ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc P.gateFun 2 x = P.gateFun 2 x + 2 * (aD x + cD 0 * P.gateFun 0 x + cD 1 * P.gateFun 1 x) := by
            rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    let coeff1 : ZMod 2 := cQ 1 + cQ 2 * cD 1
    refine hreduce (coeff1 • m1)
      (aQ + cQ 0 • P.gateFun 0 + cQ 2 • (D + aD + cD 0 • P.gateFun 0) + coeff1 • (l1 * r1))
      (isAffine_smul _ hm1)
      (isQuad_add (isQuad_add (isQuad_add (isQuad_of_isAffine haQ) (isQuad_smul _ hg0q))
        (isQuad_smul _ (isQuad_add (isQuad_add hDq (isQuad_of_isAffine haD)) (isQuad_smul _ hg0q))))
        (isQuad_smul _ (isAffine_mul_isQuad hl1 hr1))) fun x _ => ?_
    rw [hQeq, Fin.sum_univ_three, hg2_eq, hg1_exp]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, coeff1]; ring

/-- Complete refutation of Case B2 on `det3_rk2_a1` (both orbit `47` and orbit `48` incl. Micro-corner #2)! -/
private lemma rk2_caseB2_kill (P3 : MCProgram 8 3) (h₁ h₂ : Vec 8) (hh1ne : h₁ ≠ 0)
    (hD12 : ∀ x, f2Deriv h₂ (f2Deriv h₁ det3_rk2_a1) x = 1)
    (hD1_mem : f2Deriv h₁ det3_rk2_a1 ∈ wireSpan P3 3)
    (c : ZMod 2) (Q : BFun 8) (hQ_mem : Q ∈ wireSpan P3 3)
    (hQeq : ∀ x, f2Deriv h₁ det3_rk2_a1 x = c → det3_rk2_a1 x = Q x) : False := by
  let m1 := vecToFin256 h₁
  have hm1 : m1 ≠ 0 := fun h0 => hh1ne ((vecToFin256_eq_zero_iff h₁).mp h0)
  let w := rk2NormWord m1
  let r1 := rk2DirWordFin w m1
  let r2 := rk2DirWordFin w (vecToFin256 h₂)
  have hr1_v : fin256ToVec r1 = rk2WordLin w h₁ := by
    simp only [r1, ← rk2WordLin_fin256ToVec, m1, fin256ToVec_vecToFin256]
  have hr2_v : fin256ToVec r2 = rk2WordLin w h₂ := by
    simp only [r2, ← rk2WordLin_fin256ToVec, fin256ToVec_vecToFin256]
  have hD12_bool : rk2SecondDerivConst r1.val r2.val true = true := by
    rw [rk2SecondDerivConst, List.all_eq_true]
    intro x hxm
    have hlt : x < 256 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm; omega
    have hx : f2Deriv (fin256ToVec r2) (f2Deriv (fin256ToVec r1) det3_rk2_a1) (fin256ToVec ⟨x, hlt⟩) = 1 := by
      rw [hr1_v, hr2_v, rk2_f2Deriv_transport w h₁]
      have h1 : f2Deriv (rk2WordLin w h₂) (fun z => f2Deriv h₁ det3_rk2_a1 (rk2WordAff w.reverse z))
          (fin256ToVec ⟨x, hlt⟩) =
          f2Deriv h₂ (f2Deriv h₁ det3_rk2_a1) (rk2WordAff w.reverse (fin256ToVec ⟨x, hlt⟩)) := by
        simp only [f2Deriv]
        have hadd : rk2WordAff w.reverse (fin256ToVec ⟨x, hlt⟩ + rk2WordLin w h₂) =
            rk2WordAff w.reverse (fin256ToVec ⟨x, hlt⟩) + h₂ := by
          rw [rk2WordAff_eq, rk2WordAff_eq, map_add, rk2WordLin_inv, add_assoc]
        rw [hadd]
      rw [h1]; exact hD12 _
    have h1 : f2Deriv (fin256ToVec r2) (f2Deriv (fin256ToVec r1) det3_rk2_a1) (fin256ToVec ⟨x, hlt⟩) =
        boolToZ2 (xor (rk2DerivBool r1.val (x ^^^ r2.val)) (rk2DerivBool r1.val x)) := by
      change f2Deriv (fin256ToVec r1) det3_rk2_a1 (fin256ToVec ⟨x, hlt⟩ + fin256ToVec r2) +
             f2Deriv (fin256ToVec r1) det3_rk2_a1 (fin256ToVec ⟨x, hlt⟩) = _
      have hadd : vecToFin256 (fin256ToVec ⟨x, hlt⟩ + fin256ToVec r2) = fin256Xor ⟨x, hlt⟩ r2 := by
        rw [← fin256ToVec_xor, vecToFin256_fin256ToVec]
      rw [rk2_f2Deriv_eq_bool, rk2_f2Deriv_eq_bool, hadd, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec,
        boolToZ2_xor]; rfl
    rw [h1] at hx
    simp only [beq_iff_eq]
    cases hL : xor (rk2DerivBool r1.val (x ^^^ r2.val)) (rk2DerivBool r1.val x)
    · rw [hL] at hx; simp [boolToZ2] at hx
    · rfl
  have hr1_47_48 : r1 = 47 ∨ r1 = 48 := by
    have hkill : ∀ rr : Fin 256, rr ∈ ([1, 2, 3, 4, 12, 36, 37, 39, 56, 128] : List (Fin 256)) → r1 ≠ rr := by
      intro rr hrr heq; rw [heq] at hD12_bool
      have hfalse := rk2_c1_only_47_48 rr hrr r2
      rw [hfalse] at hD12_bool; exact Bool.noConfusion hD12_bool
    rcases rk2NormWord_spec m1 hm1 with h | h | h | h | h | h | h | h | h | h | h | h
    · exact (hkill 1 (by simp) h).elim
    · exact (hkill 2 (by simp) h).elim
    · exact (hkill 3 (by simp) h).elim
    · exact (hkill 4 (by simp) h).elim
    · exact (hkill 12 (by simp) h).elim
    · exact (hkill 36 (by simp) h).elim
    · exact (hkill 37 (by simp) h).elim
    · exact (hkill 39 (by simp) h).elim
    · exact Or.inl h
    · exact Or.inr h
    · exact (hkill 56 (by simp) h).elim
    · exact (hkill 128 (by simp) h).elim
  -- Transport `P3`, `D`, and `Q` via `rk2WordAff w.reverse`!
  let P3' := P3.substAffine (rk2WordShift w.reverse) (rk2WordLin w.reverse)
  have hws_tr : ∀ g ∈ wireSpan P3 3, (fun y => g (rk2WordAff w.reverse y)) ∈ wireSpan P3' 3 := by
    intro g hg
    have h1 := P3.substAffine_wireSpan (rk2WordShift w.reverse) (rk2WordLin w.reverse) hg
    have heq : (fun y => g (rk2WordShift w.reverse + rk2WordLin w.reverse y)) =
        fun y => g (rk2WordAff w.reverse y) := funext fun y => by rw [rk2WordAff_eq]
    rwa [heq] at h1
  have hDr1_mem : f2Deriv (fin256ToVec r1) det3_rk2_a1 ∈ wireSpan P3' 3 := by
    rw [hr1_v, rk2_f2Deriv_transport w h₁]; exact hws_tr _ hD1_mem
  let Q' : BFun 8 := fun y => Q (rk2WordAff w.reverse y)
  have hQ'_mem : Q' ∈ wireSpan P3' 3 := hws_tr Q hQ_mem
  have hQ'_eq : ∀ y : Vec 8, f2Deriv (fin256ToVec r1) det3_rk2_a1 y = c → det3_rk2_a1 y = Q' y := by
    intro y hy
    rw [hr1_v, rk2_f2Deriv_transport w h₁] at hy
    rw [← rk2WordAff_preserves w.reverse y]
    exact hQeq (rk2WordAff w.reverse y) hy
  rcases hr1_47_48 with hr1 | hr1
  · rw [hr1] at hDr1_mem hQ'_eq
    have hrk6 := rk2_rep_rank_ge_6 47 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    have hallq := three_gate_all_quad_of_rk6 P3' hDr1_mem (isCubic_det3_rk2_a1 _) hrk6
    have hQ'q : IsQuad Q' := by
      rw [wireSpan_mem_iff_exists_comb] at hQ'_mem
      rcases hQ'_mem with ⟨a', c', ha', _, hQ'eq2⟩
      rw [hQ'eq2, Fin.sum_univ_three]
      exact isQuad_add (isQuad_of_isAffine ha')
        (isQuad_add (isQuad_add (isQuad_smul _ hallq.1) (isQuad_smul _ hallq.2.1)) (isQuad_smul _ hallq.2.2))
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · exact rk2_dual_witness_refutes 47 false [0,2,4,5,17,18,32,33,34,35,65,67,68,69,81,82]
        (by decide) (by decide) (by decide) (by decide) (by decide) ⟨Q', hQ'q, hQ'_eq⟩
    · exact rk2_dual_witness_refutes 47 true [1,11,16,19,20,29,64,73,77,78,86,92]
        (by decide) (by decide) (by decide) (by decide) (by decide) ⟨Q', hQ'q, hQ'_eq⟩
  · rw [hr1] at hDr1_mem hQ'_eq
    have hrk4 := rk2_rep_rank_ge_4 48 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rcases three_gate_on_rk4_slice P3' hDr1_mem (isCubic_det3_rk2_a1 _) hrk4 hQ'_mem c with
      ⟨Qq, hQqq, hQq_eq⟩ | ⟨u, cu, u₀, v₀, Qq, hune, hu₀, hv₀, hQqq, hQq_eq⟩
    · rcases zmod2_eq_zero_or_one c with rfl | rfl
      · exact rk2_dual_witness_refutes 48 false [19,21,27,29,64,70,72,78]
          (by decide) (by decide) (by decide) (by decide) (by decide)
          ⟨Qq, hQqq, fun x hx => (hQ'_eq x hx).trans (hQq_eq x hx)⟩
      · exact rk2_dual_witness_refutes 48 true [2,4,10,12,36,44,55,63,65,73,84,92]
          (by decide) (by decide) (by decide) (by decide) (by decide)
          ⟨Qq, hQqq, fun x hx => (hQ'_eq x hx).trans (hQq_eq x hx)⟩
    · let um := vecToFin256 u
      have hum0 : um ≠ 0 := fun h0 => hune ((vecToFin256_eq_zero_iff u).mp h0)
      let cb : Bool := if c = 0 then false else true
      have hcb : boolToZ2 cb = c := by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> rfl
      by_cases hum8 : um = 8
      · have hudot : ∀ x : Vec 8, u ⬝ᵥ x = x 3 := fun x => by
          rw [← fin256ToVec_vecToFin256 u]; change fin256ToVec um ⬝ᵥ x = x 3; rw [hum8]
          have hd : ∀ i : Fin 8, fin256ToVec 8 i = if i = 3 then 1 else 0 := by decide
          simp [dotProduct, hd]
        exact rk2_mc2_kill_u8_u10 cb false cu u₀ v₀ Qq hu₀ hv₀ hQqq fun x hx => by
          rw [hcb] at hx; rw [(hQ'_eq x hx).trans (hQq_eq x hx), hudot]; simp
      · by_cases hum10 : um = 10
        · have hudot : ∀ x : Vec 8, u ⬝ᵥ x = x 1 + x 3 := fun x => by
            rw [← fin256ToVec_vecToFin256 u]; change fin256ToVec um ⬝ᵥ x = x 1 + x 3; rw [hum10]
            have hd : ∀ i : Fin 8, fin256ToVec 10 i = if i = 1 ∨ i = 3 then 1 else 0 := by decide
            simp [dotProduct, Fin.sum_univ_eight, hd]
          exact rk2_mc2_kill_u8_u10 cb true cu u₀ v₀ Qq hu₀ hv₀ hQqq fun x hx => by
            rw [hcb] at hx; rw [(hQ'_eq x hx).trans (hQq_eq x hx), hudot]; simp
        · rcases rk2_mc2_u_kills cb um hum0 hum8 hum10 with ⟨eps, href⟩
          apply href
          refine ⟨(boolToZ2 eps + cu) • (u₀ * v₀) + Qq,
            isQuad_add (isQuad_smul _ (isAffine_mul_isQuad hu₀ hv₀)) hQqq, fun x hx hu => ?_⟩
          rw [hcb] at hx
          have hud : u ⬝ᵥ x = boolToZ2 eps := by rwa [← fin256ToVec_vecToFin256 u]
          rw [(hQ'_eq x hx).trans (hQq_eq x hx), hud]; rfl


/-! ### Case A Helpers (`(4, 4, 4)` planes and `e_i`-planes) & Case B-rk2 (`Micro-corner #1`) on `det3_rk2_a1` -/

/-- If two symmetric/alternating matrices `A, B` satisfy `rank A ≤ 2`, `rank B ≤ 2`, and `4 ≤ rank (A + B)`,
then `range A ≤ range (A + B)` and `range B ≤ range (A + B)`! -/
private lemma range_le_of_rank_add_ge_four {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2))
    (hA : A.rank ≤ 2) (hB : B.rank ≤ 2) (hAB : 4 ≤ (A + B).rank) :
    LinearMap.range A.mulVecLin ≤ LinearMap.range (A + B).mulVecLin ∧
    LinearMap.range B.mulVecLin ≤ LinearMap.range (A + B).mulVecLin := by
  let R1 : Submodule (ZMod 2) (Vec n) := LinearMap.range A.mulVecLin
  let R2 : Submodule (ZMod 2) (Vec n) := LinearMap.range B.mulVecLin
  let R12 : Submodule (ZMod 2) (Vec n) := LinearMap.range (A + B).mulVecLin
  have hle : R12 ≤ R1 ⊔ R2 := by
    rintro _ ⟨x, rfl⟩
    have hadd : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.add_mulVec]
    rw [hadd]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right ⟨x, rfl⟩)
  have hfin_sup : Module.finrank (ZMod 2) ↥(R1 ⊔ R2) ≤ 4 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq R1 R2
    have hA' : Module.finrank (ZMod 2) ↥R1 ≤ 2 := hA
    have hB' : Module.finrank (ZMod 2) ↥R2 ≤ 2 := hB
    omega
  have hAB' : 4 ≤ Module.finrank (ZMod 2) ↥R12 := hAB
  have heq : R12 = R1 ⊔ R2 := Submodule.eq_of_le_of_finrank_le hle (by omega)
  change R1 ≤ R12 ∧ R2 ≤ R12
  rw [heq]
  exact ⟨le_sup_left, le_sup_right⟩

/-- Fast candidate lists for `(4, 4, 4)` planes on `det3_rk2_a1` (`c = 0` and `c = 1`)! -/
private lemma rk2_is_rk4_rep_dec (r : Fin 256) :
    (r == 1 || r == 2 || r == 4 || r == 48 || r == 56) = true ↔
    (r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 48 ∨ r = 56) := by
  simp [Bool.or_eq_true, beq_iff_eq, or_assoc]

private def rk2IsRk4Orb (m : Fin 256) : Bool :=
  let r := rk2DirWordFin (rk2NormWord m) m
  r == 1 || r == 2 || r == 4 || r == 48 || r == 56

private lemma rk2_rk4_c0_h1_1 : ∀ r2 : Fin 256, r2 ≠ 0 → r2 ≠ 1 →
    rk2SecondDerivConst 1 r2.val false = true → rk2IsRk4Orb r2 = true →
    rk2IsRk4Orb (fin256Xor 1 r2) = true → False :=
  forall_fin256_of_16x16 _ (by decide)

private lemma rk2_rk4_c0_h1_2 : ∀ r2 : Fin 256, r2 ≠ 0 → r2 ≠ 2 →
    rk2SecondDerivConst 2 r2.val false = true → rk2IsRk4Orb r2 = true →
    rk2IsRk4Orb (fin256Xor 2 r2) = true →
    r2 = 4 ∨ r2 = 6 ∨ r2 = 64 ∨ r2 = 66 ∨ r2 = 68 ∨ r2 = 70 :=
  forall_fin256_of_16x16 _ (by decide)

private lemma rk2_rk4_c0_h1_4 : ∀ r2 : Fin 256, r2 ≠ 0 → r2 ≠ 4 →
    rk2SecondDerivConst 4 r2.val false = true → rk2IsRk4Orb r2 = true →
    rk2IsRk4Orb (fin256Xor 4 r2) = true →
    r2 = 2 ∨ r2 = 6 ∨ r2 = 16 ∨ r2 = 20 ∨ r2 = 130 ∨ r2 = 134 ∨ r2 = 144 ∨ r2 = 148 :=
  forall_fin256_of_16x16 _ (by decide)

private lemma rk2_rk4_c0_h1_48 : ∀ r2 : Fin 256, r2 ≠ 0 → r2 ≠ 48 →
    rk2SecondDerivConst 48 r2.val false = true → rk2IsRk4Orb r2 = true →
    rk2IsRk4Orb (fin256Xor 48 r2) = true →
    r2 = 8 ∨ r2 = 56 ∨ r2 = 136 ∨ r2 = 184 :=
  forall_fin256_of_16x16 _ (by decide)

private lemma rk2_rk4_c0_h1_56 : ∀ r2 : Fin 256, r2 ≠ 0 → r2 ≠ 56 →
    rk2SecondDerivConst 56 r2.val false = true → rk2IsRk4Orb r2 = true →
    rk2IsRk4Orb (fin256Xor 56 r2) = true →
    r2 = 8 ∨ r2 = 48 ∨ r2 = 144 ∨ r2 = 152 ∨ r2 = 160 ∨ r2 = 168 :=
  forall_fin256_of_16x16 _ (by decide)

private lemma rk2_rk4_c1_h1_48 : ∀ r2 : Fin 256, r2 ≠ 0 → r2 ≠ 48 →
    rk2SecondDerivConst 48 r2.val true = true → rk2IsRk4Orb r2 = true →
    rk2IsRk4Orb (fin256Xor 48 r2) = true →
    r2 = 68 ∨ r2 = 116 ∨ r2 = 196 ∨ r2 = 244 :=
  forall_fin256_of_16x16 _ (by decide)

/-- Refutes ANY Case A canonical `(4, 4, 4)` pair `(p, q) ∈ {(2,4), (2,68), (4,130), (4,16), (48,68)}`! -/
private lemma rk2_caseA_444_canon_kill (P3' : MCProgram 8 3) (p q : Fin 256)
    (hpq : (p = 2 ∧ q = 4) ∨ (p = 2 ∧ q = 68) ∨ (p = 4 ∧ q = 130) ∨ (p = 4 ∧ q = 16) ∨ (p = 48 ∧ q = 68))
    (hq_gate : ∀ t : Fin 3, IsQuad (P3'.gateFun t))
    (hDp_mem : f2Deriv (fin256ToVec p) det3_rk2_a1 ∈ wireSpan P3' 3)
    (hDq_mem : f2Deriv (fin256ToVec q) det3_rk2_a1 ∈ wireSpan P3' 3)
    (Q₀ L₃ R₃ L₄ R₄ : BFun 8)
    (hQ₀ : Q₀ ∈ wireSpan P3' 3) (hL₃ : L₃ ∈ wireSpan P3' 3) (hR₃ : R₃ ∈ wireSpan P3' 3)
    (hL₄ : L₄ ∈ wireSpan P3' 3) (hR₄ : R₄ ∈ wireSpan P3' 3)
    (hfeq : det3_rk2_a1 = Q₀ + L₃ * R₃ + L₄ * R₄) : False := by
  rcases three_gate_all_quad_span3 P3' (hq_gate 0) (hq_gate 1) (hq_gate 2) with
    ⟨C₀, C₁, C₂, hC0q, hC1q, hC2q, hcr0, hcr1, hcr2, hcspan, _⟩
  rcases hcspan _ hDp_mem with ⟨x₀, x₁, x₂, hpmp⟩
  rcases hcspan _ hDq_mem with ⟨y₀, y₁, y₂, hpmq⟩
  have hge4_all : 4 ≤ quadRank (f2Deriv (fin256ToVec p) det3_rk2_a1) ∧
      4 ≤ quadRank (f2Deriv (fin256ToVec q) det3_rk2_a1) ∧
      4 ≤ (polarMat (f2Deriv (fin256ToVec p) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec q) det3_rk2_a1)).rank := by
    have hpf_pair : ∀ (a b : Fin 256) (i j k l : Fin 8),
        (xor (xor (and (xor (rk2DerivPolarBool a i j) (rk2DerivPolarBool b i j))
                       (xor (rk2DerivPolarBool a k l) (rk2DerivPolarBool b k l)))
                  (and (xor (rk2DerivPolarBool a i k) (rk2DerivPolarBool b i k))
                       (xor (rk2DerivPolarBool a j l) (rk2DerivPolarBool b j l))))
             (and (xor (rk2DerivPolarBool a i l) (rk2DerivPolarBool b i l))
                  (xor (rk2DerivPolarBool a j k) (rk2DerivPolarBool b j k))) = true) →
        4 ≤ (polarMat (f2Deriv (fin256ToVec a) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec b) det3_rk2_a1)).rank := by
      intro a b i j k l hdec
      refine pf4_eq_one_imp_rank_ge_4 _
        (fun t => by simp [Matrix.add_apply, polarMat, polarForm_self])
        (fun t s => by simp [Matrix.add_apply, polarMat, polarForm_symm]) i j k l ?_
      simp only [pf4, Matrix.add_apply, rk2_polarMat_eq_bool, ← boolToZ2_xor, ← boolToZ2_and, hdec]; rfl
    have hpf1 : ∀ (a : Fin 256) (i j k l : Fin 8),
        (xor (xor (and (rk2DerivPolarBool a i j) (rk2DerivPolarBool a k l))
                  (and (rk2DerivPolarBool a i k) (rk2DerivPolarBool a j l)))
             (and (rk2DerivPolarBool a i l) (rk2DerivPolarBool a j k)) = true) →
        4 ≤ quadRank (f2Deriv (fin256ToVec a) det3_rk2_a1) := by
      intro a i j k l hdec
      refine pf4_eq_one_imp_rank_ge_4 _ (fun t => polarForm_self _ _) (fun t s => polarForm_symm _ _ _) i j k l ?_
      simp only [pf4, rk2_polarMat_eq_bool, ← boolToZ2_and, ← boolToZ2_xor, hdec]; rfl
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hpf1 2 3 4 5 7 (by decide), hpf1 4 0 3 5 6 (by decide), hpf_pair 2 4 0 3 5 7 (by decide)⟩
    · exact ⟨hpf1 2 3 4 5 7 (by decide), hpf1 68 0 2 3 4 (by decide), hpf_pair 2 68 0 2 3 4 (by decide)⟩
    · exact ⟨hpf1 4 0 3 5 6 (by decide), hpf1 130 3 4 5 7 (by decide), hpf_pair 4 130 0 3 5 7 (by decide)⟩
    · exact ⟨hpf1 4 0 3 5 6 (by decide), hpf1 16 0 1 5 6 (by decide), hpf_pair 4 16 0 3 5 6 (by decide)⟩
    · exact ⟨hpf1 48 0 1 2 4 (by decide), hpf1 68 0 2 3 4 (by decide), hpf_pair 48 68 0 1 2 4 (by decide)⟩
  rcases rank4_pair_middle_wedge hge4_all.1 hge4_all.2.1 hge4_all.2.2 hcr0 hcr1 hcr2
    ⟨x₀, x₁, x₂, hpmp⟩ ⟨y₀, y₁, y₂, hpmq⟩ with ⟨W, hWmem, _, _, _, hAW, _, hWrange, hWspan⟩
  have hWq : ∃ B : BFun 8, IsQuad B ∧ W = polarMat B := by
    rcases hWmem with rfl | rfl | rfl
    · exact ⟨C₀, hC0q, rfl⟩
    · exact ⟨C₁, hC1q, rfl⟩
    · exact ⟨C₂, hC2q, rfl⟩
  rcases hWq with ⟨Bw, hBwq, rfl⟩
  -- Helper: Cartan subspace kill on `ι(b, d, i) = ![0, b, 0, d, 0, 0, 0, i]` when `D_p, D_q` kill `{1,3,7}`!
  have hkill_bdi : (∀ v ∈ LinearMap.range (polarMat Bw).mulVecLin, v 1 = 0 ∧ v 3 = 0 ∧ v 7 = 0) →
      (∀ i j : Fin 8, (i = 1 ∨ i = 3 ∨ i = 7) → (j = 1 ∨ j = 3 ∨ j = 7) →
        rk2DerivPolarBool p i j = false ∧ rk2DerivPolarBool q i j = false) → False := by
    intro hBzero hPQzero
    let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
      { toFun := fun v => ![0, v 0, 0, v 1, 0, 0, 0, v 2]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    have hvan : ∀ i j : Fin 8, (i = 1 ∨ i = 3 ∨ i = 7) → (j = 1 ∨ j = 3 ∨ j = 7) →
        polarMat Bw i j = 0 ∧
        (polarMat (f2Deriv (fin256ToVec p) det3_rk2_a1) + polarMat Bw) i j = 0 ∧
        (polarMat (f2Deriv (fin256ToVec q) det3_rk2_a1) + polarMat Bw) i j = 0 := by
      intro i j hi hj
      have hB0 : polarMat Bw i j = 0 := by
        have hv := hBzero ((polarMat Bw).mulVecLin (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
        have hent : ((polarMat Bw).mulVecLin (Pi.single j 1)) i = polarMat Bw i j := by
          simp [Matrix.mulVec_single]
        rw [← hent]
        rcases hi with rfl | rfl | rfl
        · exact hv.1
        · exact hv.2.1
        · exact hv.2.2
      have ⟨hp0, hq0⟩ := hPQzero i j hi hj
      refine ⟨hB0, ?_, ?_⟩
      · simp [Matrix.add_apply, rk2_polarMat_eq_bool, hp0, hB0, boolToZ2]
      · simp [Matrix.add_apply, rk2_polarMat_eq_bool, hq0, hB0, boolToZ2]
    have hws_aff : ∀ Q ∈ wireSpan P3' 3, IsAffine (fun v => Q (ι v)) := by
      intro Q hQm
      have hQq : IsQuad Q := by
        rw [wireSpan_mem_iff_exists_comb] at hQm
        rcases hQm with ⟨a', c', ha', _, rfl⟩
        rw [Fin.sum_univ_three]
        exact isQuad_add (isQuad_of_isAffine ha')
          (isQuad_add (isQuad_add (isQuad_smul _ (hq_gate 0)) (isQuad_smul _ (hq_gate 1))) (isQuad_smul _ (hq_gate 2)))
      rw [isAffine_iff_isQuad_polarMat_zero]
      refine ⟨by simpa using isQuad_comp_affine 0 ι hQq, ?_⟩
      rcases hcspan Q hQm with ⟨c0, c1, c2, hpmQ⟩
      rcases hWspan c0 c1 c2 with ⟨d0, d1, d2, hdQ⟩
      have hpmQ' := hpmQ.trans hdQ
      ext a b
      have hcomp := polarMat_comp_affine 0 ι hQq
      simp only [zero_add] at hcomp
      rw [hcomp, hpmQ']
      have hι_idx : ∀ k : Fin 3, ∃ idx : Fin 8, (idx = 1 ∨ idx = 3 ∨ idx = 7) ∧
          ι (Pi.single k 1) = Pi.single idx 1 := fun k => by
        fin_cases k
        · exact ⟨1, Or.inl rfl, by ext t; fin_cases t <;> decide⟩
        · exact ⟨3, Or.inr (Or.inl rfl), by ext t; fin_cases t <;> decide⟩
        · exact ⟨7, Or.inr (Or.inr rfl), by ext t; fin_cases t <;> decide⟩
      rcases hι_idx a with ⟨ia, hia, hia_eq⟩
      rcases hι_idx b with ⟨ib, hib, hib_eq⟩
      have hmul : ∀ M : Matrix (Fin 8) (Fin 8) (ZMod 2),
          ((linMat ι)ᵀ * M * linMat ι) a b = M ia ib := fun M => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat]
        have h1 : ∀ r : Fin 8, ι (Pi.single a 1) r = if r = ia then 1 else 0 := fun r => by
          rw [hia_eq]; simp [Pi.single_apply]
        have h2 : ∀ r : Fin 8, ι (Pi.single b 1) r = if r = ib then 1 else 0 := fun r => by
          rw [hib_eq]; simp [Pi.single_apply]
        simp only [h1, h2]
        rw [Finset.sum_eq_single ib]
        · simp only [↓reduceIte, mul_one]
          rw [Finset.sum_eq_single ia]
          · simp
          · intro r _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro r _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hmul]
      have ⟨hv0, hv1, hv2⟩ := hvan ia ib hia hib
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hv1 hv2 ⊢
      rw [hv0, add_zero] at hv1 hv2
      simp [hv0, hv1, hv2]
    have htr_q : IsQuad (fun v : Vec 3 => det3_rk2_a1 (ι v)) := by
      have hcomp_eq : (fun v : Vec 3 => det3_rk2_a1 (ι v)) =
          (fun v => Q₀ (ι v)) + (fun v => L₃ (ι v)) * (fun v => R₃ (ι v)) +
          (fun v => L₄ (ι v)) * (fun v => R₄ (ι v)) := by ext v; rw [hfeq]; rfl
      rw [hcomp_eq]
      exact isQuad_add (isQuad_add (isQuad_of_isAffine (hws_aff _ hQ₀))
        (isAffine_mul_isQuad (hws_aff _ hL₃) (hws_aff _ hR₃)))
        (isAffine_mul_isQuad (hws_aff _ hL₄) (hws_aff _ hR₄))
    have h0 := congr_fun (htr_q ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]) 0
    have h1 : f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1] (fun v : Vec 3 => det3_rk2_a1 (ι v)))) 0 = 1 := by
      simp [f2Deriv, det3_rk2_a1, ι]
    rw [h1] at h0; exact one_ne_zero h0
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (2, 4): im(D_2) ∩ im(D_4) ≤ span {e_3, e_5}, pf4(D_2 + e_3 ∧ e_5)(3,4,5,7) = 1!
    have hle_sp : LinearMap.range (polarMat Bw).mulVecLin ≤
        Submodule.span (ZMod 2) ({Pi.single (3 : Fin 8) (1 : ZMod 2), Pi.single 5 1} : Set (Vec 8)) := by
      intro v hv
      have h2_0 : ∀ i : Fin 8, (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 6) → v i = 0 := by
        rcases (hWrange hv).1 with ⟨x, hx⟩; rw [← hx]
        intro i hi; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        have hdec : ∀ (i : Fin 8), (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 6) → ∀ j : Fin 8, rk2DerivPolarBool 2 i j = false := by decide
        exact Finset.sum_eq_zero fun j _ => by rw [hdec i hi j]; simp [boolToZ2]
      have h4_0 : ∀ i : Fin 8, (i = 4 ∨ i = 7) → v i = 0 := by
        rcases (hWrange hv).2 with ⟨x, hx⟩; rw [← hx]
        intro i hi; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        have hdec : ∀ (i : Fin 8), (i = 4 ∨ i = 7) → ∀ j : Fin 8, rk2DerivPolarBool 4 i j = false := by decide
        exact Finset.sum_eq_zero fun j _ => by rw [hdec i hi j]; simp [boolToZ2]
      rw [Submodule.mem_span_pair]; refine ⟨v 3, v 5, ?_⟩
      ext i; fin_cases i <;> simp [h2_0, h4_0]
    rcases alt_matrix_range_le_span2 hBwq (Pi.single 3 1) (Pi.single 5 1) (Pi.single 3 1) (Pi.single 5 1)
        (by decide) (by decide) (by decide) (by decide) hle_sp with h0 | hw
    · rw [h0, add_zero] at hAW; have := hge4_all.1; unfold quadRank at this; omega
    · rw [hw] at hAW
      have h4 : 4 ≤ (polarMat (f2Deriv (fin256ToVec 2) det3_rk2_a1) +
          wedgeMat (Pi.single 3 1) (Pi.single 5 1)).rank := by
        refine pf4_eq_one_imp_rank_ge_4 _
          (fun a => by simp only [Matrix.add_apply, polarMat, polarForm_self, zero_add, wedgeMat]; fin_cases a <;> decide)
          (fun a b => by simp [Matrix.add_apply, polarMat, polarForm_symm, wedgeMat, mul_comm, add_comm])
          3 4 5 7 ?_
        simp only [pf4, Matrix.add_apply, rk2_polarMat_eq_bool, wedgeMat, Pi.single_apply]; decide
      omega
  · -- (2, 68): im(D_2) ∩ im(D_68) ≤ span {e_3, e_4 + e_5}, pf4(D_2 + e_3 ∧ (e_4+e_5))(3,4,5,7) = 1!
    let u3 : Vec 8 := Pi.single 3 1
    let v45 : Vec 8 := Pi.single 4 1 + Pi.single 5 1
    have hle_sp : LinearMap.range (polarMat Bw).mulVecLin ≤
        Submodule.span (ZMod 2) ({u3, v45} : Set (Vec 8)) := by
      intro v hv
      have h2_0 : ∀ i : Fin 8, (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 6) → v i = 0 := by
        rcases (hWrange hv).1 with ⟨x, hx⟩; rw [← hx]
        intro i hi; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        have hdec : ∀ (i : Fin 8), (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 6) → ∀ j : Fin 8, rk2DerivPolarBool 2 i j = false := by decide
        exact Finset.sum_eq_zero fun j _ => by rw [hdec i hi j]; simp [boolToZ2]
      have h68_7 : v 7 = 0 := by
        rcases (hWrange hv).2 with ⟨x, hx⟩; rw [← hx]
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        have hdec : ∀ j : Fin 8, rk2DerivPolarBool 68 7 j = false := by decide
        exact Finset.sum_eq_zero fun j _ => by rw [hdec j]; simp [boolToZ2]
      have h68_45 : v 4 = v 5 := by
        rcases (hWrange hv).2 with ⟨x, hx⟩; rw [← hx]
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        have hdec : ∀ j : Fin 8, rk2DerivPolarBool 68 4 j = rk2DerivPolarBool 68 5 j := by decide
        exact Finset.sum_congr rfl fun j _ => by rw [hdec j]
      rw [Submodule.mem_span_pair]; refine ⟨v 3, v 4, ?_⟩
      ext i; fin_cases i <;> simp [u3, v45, h2_0, h68_7, h68_45]
    rcases alt_matrix_range_le_span2 hBwq u3 v45 (Pi.single 3 1) (Pi.single 4 1)
        (by decide) (by decide) (by decide) (by decide) hle_sp with h0 | hw
    · rw [h0, add_zero] at hAW; have := hge4_all.1; unfold quadRank at this; omega
    · rw [hw] at hAW
      have h4 : 4 ≤ (polarMat (f2Deriv (fin256ToVec 2) det3_rk2_a1) + wedgeMat u3 v45).rank := by
        refine pf4_eq_one_imp_rank_ge_4 _
          (fun a => by simp only [Matrix.add_apply, polarMat, polarForm_self, zero_add, wedgeMat, u3, v45]; fin_cases a <;> decide)
          (fun a b => by simp [Matrix.add_apply, polarMat, polarForm_symm, wedgeMat, mul_comm, add_comm])
          3 4 5 7 ?_
        simp only [pf4, Matrix.add_apply, rk2_polarMat_eq_bool, wedgeMat, u3, v45, Pi.add_apply, Pi.single_apply]; decide
      omega
  · -- (4, 130): im(D_4) ∩ im(D_130) ≤ span {e_3, e_5}, pf4(D_4 + e_3 ∧ e_5)(0,3,5,6) = 1!
    have hle_sp : LinearMap.range (polarMat Bw).mulVecLin ≤
        Submodule.span (ZMod 2) ({Pi.single (3 : Fin 8) (1 : ZMod 2), Pi.single 5 1} : Set (Vec 8)) := by
      intro v hv
      have h4_0 : ∀ i : Fin 8, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 7) → v i = 0 := by
        rcases (hWrange hv).1 with ⟨x, hx⟩; rw [← hx]
        intro i hi; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        have hdec : ∀ (i : Fin 8), (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 7) → ∀ j : Fin 8, rk2DerivPolarBool 4 i j = false := by decide
        exact Finset.sum_eq_zero fun j _ => by rw [hdec i hi j]; simp [boolToZ2]
      have h130_0 : ∀ i : Fin 8, (i = 0 ∨ i = 6) → v i = 0 := by
        rcases (hWrange hv).2 with ⟨x, hx⟩; rw [← hx]
        intro i hi; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        have hdec : ∀ (i : Fin 8), (i = 0 ∨ i = 6) → ∀ j : Fin 8, rk2DerivPolarBool 130 i j = false := by decide
        exact Finset.sum_eq_zero fun j _ => by rw [hdec i hi j]; simp [boolToZ2]
      rw [Submodule.mem_span_pair]; refine ⟨v 3, v 5, ?_⟩
      ext i; fin_cases i <;> simp [h4_0, h130_0]
    rcases alt_matrix_range_le_span2 hBwq (Pi.single 3 1) (Pi.single 5 1) (Pi.single 3 1) (Pi.single 5 1)
        (by decide) (by decide) (by decide) (by decide) hle_sp with h0 | hw
    · rw [h0, add_zero] at hAW; have := hge4_all.1; unfold quadRank at this; omega
    · rw [hw] at hAW
      have h4 : 4 ≤ (polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1) +
          wedgeMat (Pi.single 3 1) (Pi.single 5 1)).rank := by
        refine pf4_eq_one_imp_rank_ge_4 _
          (fun a => by simp only [Matrix.add_apply, polarMat, polarForm_self, zero_add, wedgeMat]; fin_cases a <;> decide)
          (fun a b => by simp [Matrix.add_apply, polarMat, polarForm_symm, wedgeMat, mul_comm, add_comm])
          0 3 5 6 ?_
        simp only [pf4, Matrix.add_apply, rk2_polarMat_eq_bool, wedgeMat, Pi.single_apply]; decide
      omega
  · -- (4, 16): Cartan subspace kill on `ι(b, d, i)`!
    refine hkill_bdi (fun v hv => ?_) (by decide)
    have h4_17 : v 1 = 0 ∧ v 7 = 0 := by
      rcases (hWrange hv).1 with ⟨x, hx⟩; rw [← hx]
      have hdec : ∀ i : Fin 8, (i = 1 ∨ i = 7) → ∀ j : Fin 8, rk2DerivPolarBool 4 i j = false := by decide
      refine ⟨?_, ?_⟩
      · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        exact Finset.sum_eq_zero fun j _ => by rw [hdec 1 (Or.inl rfl) j]; simp [boolToZ2]
      · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        exact Finset.sum_eq_zero fun j _ => by rw [hdec 7 (Or.inr rfl) j]; simp [boolToZ2]
    have h16_3 : v 3 = 0 := by
      rcases (hWrange hv).2 with ⟨x, hx⟩; rw [← hx]
      have hdec : ∀ j : Fin 8, rk2DerivPolarBool 16 3 j = false := by decide
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
      exact Finset.sum_eq_zero fun j _ => by rw [hdec j]; simp [boolToZ2]
    exact ⟨h4_17.1, h16_3, h4_17.2⟩
  · -- (48, 68): Cartan subspace kill on `ι(b, d, i)`!
    refine hkill_bdi (fun v hv => ?_) (by decide)
    have h48_37 : v 3 = 0 ∧ v 7 = 0 := by
      rcases (hWrange hv).1 with ⟨x, hx⟩; rw [← hx]
      have hdec : ∀ i : Fin 8, (i = 3 ∨ i = 7) → ∀ j : Fin 8, rk2DerivPolarBool 48 i j = false := by decide
      refine ⟨?_, ?_⟩
      · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        exact Finset.sum_eq_zero fun j _ => by rw [hdec 3 (Or.inl rfl) j]; simp [boolToZ2]
      · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        exact Finset.sum_eq_zero fun j _ => by rw [hdec 7 (Or.inr rfl) j]; simp [boolToZ2]
    have h68_1 : v 1 = 0 := by
      rcases (hWrange hv).2 with ⟨x, hx⟩; rw [← hx]
      have hdec : ∀ j : Fin 8, rk2DerivPolarBool 68 1 j = false := by decide
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
      exact Finset.sum_eq_zero fun j _ => by rw [hdec j]; simp [boolToZ2]
    exact ⟨h68_1, h48_37.1, h48_37.2⟩

/-- Complete refutation of Case A on `det3_rk2_a1` when `fin256ToVec 128 ∉ {h₁, h₂, h₁ + h₂}`! -/
private lemma rk2_caseA_444_kill (P3 : MCProgram 8 3) (h₁ h₂ : Vec 8)
    (hh1ne : h₁ ≠ 0) (hh2ne : h₂ ≠ 0) (hh12ne : h₁ ≠ h₂)
    (h1ne128 : h₁ ≠ fin256ToVec 128) (h2ne128 : h₂ ≠ fin256ToVec 128) (h12ne128 : h₁ + h₂ ≠ fin256ToVec 128)
    (hinv : ∀ t : Fin 3, Invariant (P3.gateFun t) h₁ ∧ Invariant (P3.gateFun t) h₂)
    (hD1_mem : f2Deriv h₁ det3_rk2_a1 ∈ wireSpan P3 3)
    (hD2_mem : f2Deriv h₂ det3_rk2_a1 ∈ wireSpan P3 3)
    (Q₀ L₃ R₃ L₄ R₄ : BFun 8)
    (hQ₀ : Q₀ ∈ wireSpan P3 3) (hL₃ : L₃ ∈ wireSpan P3 3) (hR₃ : R₃ ∈ wireSpan P3 3)
    (hL₄ : L₄ ∈ wireSpan P3 3) (hR₄ : R₄ ∈ wireSpan P3 3)
    (hfeq : det3_rk2_a1 = Q₀ + L₃ * R₃ + L₄ * R₄) : False := by
  have hh12_ne0 : h₁ + h₂ ≠ 0 := by
    intro h; apply hh12ne; calc h₁ = (h₁ + h₂) + h₂ := by rw [add_assoc, vec_add_self, add_zero]
      _ = h₂ := by rw [h, zero_add]
  rcases invariant_wireSpan_deriv_const (fun t _ => (hinv t).2) hD1_mem with ⟨c12, hc12⟩
  have hD12_eq : f2Deriv (h₁ + h₂) det3_rk2_a1 = f2Deriv h₁ det3_rk2_a1 + f2Deriv h₂ det3_rk2_a1 + fun _ => c12 := by
    ext x; rw [f2Deriv_add_dir, f2Deriv_comm h₁ h₂, hc12]; rfl
  have hD12_mem : f2Deriv (h₁ + h₂) det3_rk2_a1 ∈ wireSpan P3 3 := by
    rw [hD12_eq]; exact Submodule.add_mem _ (Submodule.add_mem _ hD1_mem hD2_mem) (Submodule.mem_sup_left (isAffine_const _))
  have h4_sum : 4 ≤ quadRank (f2Deriv h₁ det3_rk2_a1 + f2Deriv h₂ det3_rk2_a1) := by
    have h4 := rk2_all_deriv_ne_128_rank_ge_4 (h₁ + h₂) hh12_ne0 h12ne128
    rwa [hD12_eq, quadRank_add_affine _ _ (isAffine_const c12)] at h4
  have hallq := three_gate_all_quad_of_rk4_pair P3 hD1_mem hD2_mem
    (isCubic_det3_rk2_a1 h₁) (isCubic_det3_rk2_a1 h₂)
    (rk2_all_deriv_ne_128_rank_ge_4 h₁ hh1ne h1ne128)
    (rk2_all_deriv_ne_128_rank_ge_4 h₂ hh2ne h2ne128) h4_sum
  rcases three_gate_all_quad_span3 P3 hallq.1 hallq.2.1 hallq.2.2 with
    ⟨B₀, B₁, B₂, _, _, _, hr0, hr1, hr2, hspan3, _⟩
  rcases hspan3 _ hD1_mem with ⟨a₀, a₁, a₂, hpm1⟩
  rcases hspan3 _ hD2_mem with ⟨b₀, b₁, b₂, hpm2⟩
  rcases rank4_pair_middle_wedge (rk2_all_deriv_ne_128_rank_ge_4 h₁ hh1ne h1ne128)
    (rk2_all_deriv_ne_128_rank_ge_4 h₂ hh2ne h2ne128) (by simpa [quadRank, polarMat_add] using h4_sum)
    hr0 hr1 hr2 ⟨a₀, a₁, a₂, hpm1⟩ ⟨b₀, b₁, b₂, hpm2⟩ with ⟨_, _, hle4_1, hle4_2, hle4_12, _, _, _, _⟩
  have hrep_rk4 : ∀ m : Fin 256, m ≠ 0 → m ≠ 128 →
      quadRank (f2Deriv (fin256ToVec m) det3_rk2_a1) ≤ 4 →
      rk2IsRk4Orb m = true := by
    intro m hm hm128 hle
    have hqr : quadRank (f2Deriv (fin256ToVec (rk2DirWordFin (rk2NormWord m) m)) det3_rk2_a1) =
        quadRank (f2Deriv (fin256ToVec m) det3_rk2_a1) := by
      rw [← rk2WordLin_fin256ToVec]; exact rk2_quadRank_transport (rk2NormWord m) (fin256ToVec m)
    have hne128 : rk2DirWordFin (rk2NormWord m) m ≠ 128 := by
      intro h128; apply hm128
      have h1 : rk2WordLin (rk2NormWord m) (fin256ToVec m) = rk2WordLin (rk2NormWord m) (fin256ToVec 128) := by
        rw [rk2WordLin_fin256ToVec, rk2WordLin_fin256ToVec, h128, rk2DirWordFin_fix_128]
      have h2 := congrArg (rk2WordLin (rk2NormWord m).reverse) h1
      rw [rk2WordLin_inv, rk2WordLin_inv] at h2
      rw [← vecToFin256_fin256ToVec m, h2, vecToFin256_fin256ToVec]
    dsimp only [rk2IsRk4Orb]; rw [rk2_is_rk4_rep_dec]
    rcases rk2NormWord_spec m hm with h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exfalso; have := rk2_rep_rank_ge_6 _ (Or.inl h); omega
    · exact Or.inr (Or.inr (Or.inl h))
    · exfalso; have := rk2_rep_rank_ge_6 _ (Or.inr (Or.inl h)); omega
    · exfalso; have := rk2_rep_rank_ge_6 _ (Or.inr (Or.inr (Or.inl h))); omega
    · exfalso; have := rk2_rep_rank_ge_6 _ (Or.inr (Or.inr (Or.inr (Or.inl h)))); omega
    · exfalso; have := rk2_rep_rank_ge_6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))); omega
    · exfalso; have := rk2_rep_rank_ge_6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))); omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact (hne128 h).elim
  -- Helper: transport Case A along any word `u` and kill any canonical pair `(p, q)` (on ANY basis of `{h₁, h₂, h₁+h₂}`)!
  have hKillSub : ∀ (u : List (Fin 5)) (a b : Vec 8) (p q : Fin 256),
      f2Deriv a det3_rk2_a1 ∈ wireSpan P3 3 → f2Deriv b det3_rk2_a1 ∈ wireSpan P3 3 →
      rk2WordLin u a = fin256ToVec p → rk2WordLin u b = fin256ToVec q →
      ((p = 2 ∧ q = 4) ∨ (p = 2 ∧ q = 68) ∨ (p = 4 ∧ q = 130) ∨ (p = 4 ∧ q = 16) ∨ (p = 48 ∧ q = 68)) →
      False := by
    intro u a b p q hDa hDb ha hb hpq
    let P3' := P3.substAffine (rk2WordShift u.reverse) (rk2WordLin u.reverse)
    have hws_tr : ∀ g ∈ wireSpan P3 3, (fun y => g (rk2WordAff u.reverse y)) ∈ wireSpan P3' 3 := by
      intro g hg
      have h1 := P3.substAffine_wireSpan (rk2WordShift u.reverse) (rk2WordLin u.reverse) hg
      have heq : (fun y => g (rk2WordShift u.reverse + rk2WordLin u.reverse y)) =
          fun y => g (rk2WordAff u.reverse y) := funext fun y => by rw [rk2WordAff_eq]
      rwa [heq] at h1
    have hq_gate : ∀ t : Fin 3, IsQuad (P3'.gateFun t) := fun t => by
      have hgt : P3'.gateFun t = fun y => P3.gateFun t (rk2WordShift u.reverse + rk2WordLin u.reverse y) := by
        ext y; simp [P3', MCProgram.gateFun, P3.substAffine_allWires_gate]
      rw [hgt]; fin_cases t
      · exact isQuad_comp_affine _ _ hallq.1
      · exact isQuad_comp_affine _ _ hallq.2.1
      · exact isQuad_comp_affine _ _ hallq.2.2
    refine rk2_caseA_444_canon_kill P3' p q hpq hq_gate
      (by rw [← ha, rk2_f2Deriv_transport u a]; exact hws_tr _ hDa)
      (by rw [← hb, rk2_f2Deriv_transport u b]; exact hws_tr _ hDb)
      (fun y => Q₀ (rk2WordAff u.reverse y)) (fun y => L₃ (rk2WordAff u.reverse y))
      (fun y => R₃ (rk2WordAff u.reverse y)) (fun y => L₄ (rk2WordAff u.reverse y))
      (fun y => R₄ (rk2WordAff u.reverse y))
      (hws_tr _ hQ₀) (hws_tr _ hL₃) (hws_tr _ hR₃) (hws_tr _ hL₄) (hws_tr _ hR₄) ?_
    ext y; rw [← rk2WordAff_preserves u.reverse y, hfeq]; rfl
  let m1 := vecToFin256 h₁
  have hm1 : m1 ≠ 0 := fun h0 => hh1ne ((vecToFin256_eq_zero_iff h₁).mp h0)
  have hm1_128 : m1 ≠ 128 := fun h => h1ne128 (by rw [← fin256ToVec_vecToFin256 h₁]; exact congrArg fin256ToVec h)
  let w := rk2NormWord m1
  let r1 := rk2DirWordFin w m1
  let r2 := rk2DirWordFin w (vecToFin256 h₂)
  have hr1_v : rk2WordLin w h₁ = fin256ToVec r1 := by simp [r1, m1, ← rk2WordLin_fin256ToVec, fin256ToVec_vecToFin256]
  have hr2_v : rk2WordLin w h₂ = fin256ToVec r2 := by simp [r2, ← rk2WordLin_fin256ToVec, fin256ToVec_vecToFin256]
  have hr12_v : rk2WordLin w (h₁ + h₂) = fin256ToVec (fin256Xor r1 r2) := by
    rw [map_add, hr1_v, hr2_v, fin256ToVec_xor]
  have hr2_ne0 : r2 ≠ 0 := by
    intro h0; apply hh2ne
    have h1 : rk2WordLin w h₂ = 0 := by rw [hr2_v, h0]; ext i; fin_cases i <;> decide
    rw [← rk2WordLin_inv w h₂, h1, map_zero]
  have hr2_ne1 : r2 ≠ r1 := by
    intro heq; apply hh12ne
    have h1 : rk2WordLin w h₁ = rk2WordLin w h₂ := by rw [hr1_v, hr2_v, heq]
    rw [← rk2WordLin_inv w h₁, ← rk2WordLin_inv w h₂, h1]
  have hr2_ne128 : r2 ≠ 128 := by
    intro h128; apply h2ne128
    have h1 : rk2WordLin w h₂ = rk2WordLin w (fin256ToVec 128) := by
      rw [hr2_v, h128, rk2WordLin_fin256ToVec, rk2DirWordFin_fix_128]
    rw [← rk2WordLin_inv w h₂, h1, rk2WordLin_inv]
  have hr12_ne0 : fin256Xor r1 r2 ≠ 0 := by
    intro h0; apply hh12_ne0
    have h1 : rk2WordLin w (h₁ + h₂) = 0 := by rw [hr12_v, h0]; ext i; fin_cases i <;> decide
    rw [← rk2WordLin_inv w (h₁ + h₂), h1, map_zero]
  have hr12_ne128 : fin256Xor r1 r2 ≠ 128 := by
    intro h128; apply h12ne128
    have h1 : rk2WordLin w (h₁ + h₂) = rk2WordLin w (fin256ToVec 128) := by
      rw [hr12_v, h128, rk2WordLin_fin256ToVec, rk2DirWordFin_fix_128]
    rw [← rk2WordLin_inv w (h₁ + h₂), h1, rk2WordLin_inv]
  have hr1_orb : r1 = 1 ∨ r1 = 2 ∨ r1 = 4 ∨ r1 = 48 ∨ r1 = 56 :=
    (rk2_is_rk4_rep_dec r1).mp (hrep_rk4 m1 hm1 hm1_128 (by change (polarMat (f2Deriv (fin256ToVec m1) det3_rk2_a1)).rank ≤ 4; simpa [m1, fin256ToVec_vecToFin256] using hle4_1))
  have hr2_orb : rk2IsRk4Orb r2 = true :=
    hrep_rk4 r2 hr2_ne0 hr2_ne128 (by rw [← hr2_v, rk2_quadRank_transport]; exact hle4_2)
  have hr12_orb : rk2IsRk4Orb (fin256Xor r1 r2) = true := by
    refine hrep_rk4 (fin256Xor r1 r2) hr12_ne0 hr12_ne128 ?_
    rw [← hr12_v, rk2_quadRank_transport, hD12_eq, quadRank_add_affine _ _ (isAffine_const c12)]
    simpa [quadRank, polarMat_add] using hle4_12
  have hD12_bool : rk2SecondDerivConst r1.val r2.val (c12 == 1) = true := by
    rw [rk2SecondDerivConst, List.all_eq_true]
    intro x hx
    have hlt : x < 256 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    have htr : f2Deriv (fin256ToVec r2) (f2Deriv (fin256ToVec r1) det3_rk2_a1) (fin256ToVec ⟨x, hlt⟩) = c12 := by
      rw [← hr1_v, ← hr2_v, rk2_f2Deriv_transport w h₁]
      have h1 : f2Deriv (rk2WordLin w h₂) (fun z => f2Deriv h₁ det3_rk2_a1 (rk2WordAff w.reverse z)) (fin256ToVec ⟨x, hlt⟩) =
          f2Deriv h₂ (f2Deriv h₁ det3_rk2_a1) (rk2WordAff w.reverse (fin256ToVec ⟨x, hlt⟩)) := by
        simp only [f2Deriv]
        have hadd : rk2WordAff w.reverse (fin256ToVec ⟨x, hlt⟩ + rk2WordLin w h₂) =
            rk2WordAff w.reverse (fin256ToVec ⟨x, hlt⟩) + h₂ := by
          rw [rk2WordAff_eq, rk2WordAff_eq, map_add, rk2WordLin_inv, add_assoc]
        rw [hadd]
      rw [h1, hc12]
    have h1 : f2Deriv (fin256ToVec r2) (f2Deriv (fin256ToVec r1) det3_rk2_a1) (fin256ToVec ⟨x, hlt⟩) =
        boolToZ2 (xor (rk2DerivBool r1.val (x ^^^ r2.val)) (rk2DerivBool r1.val x)) := by
      change f2Deriv (fin256ToVec r1) det3_rk2_a1 (fin256ToVec ⟨x, hlt⟩ + fin256ToVec r2) +
             f2Deriv (fin256ToVec r1) det3_rk2_a1 (fin256ToVec ⟨x, hlt⟩) = _
      have hadd : vecToFin256 (fin256ToVec ⟨x, hlt⟩ + fin256ToVec r2) = fin256Xor ⟨x, hlt⟩ r2 := by
        rw [← fin256ToVec_xor, vecToFin256_fin256ToVec]
      rw [rk2_f2Deriv_eq_bool, rk2_f2Deriv_eq_bool, hadd, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec,
        boolToZ2_xor]; rfl
    rw [h1, zmod2_eq_boolToZ2 c12] at htr
    simp only [beq_iff_eq]
    cases hL : xor (rk2DerivBool r1.val (x ^^^ r2.val)) (rk2DerivBool r1.val x) <;>
      cases hR : (c12 == 1) <;> simp_all [boolToZ2]
  -- Dispatch on `c12 = 0` vs `c12 = 1`!
  have hMapPair : ∀ (s : List (Fin 5)) (p q : Fin 256),
      ((p = 2 ∧ q = 4) ∨ (p = 2 ∧ q = 68) ∨ (p = 4 ∧ q = 130) ∨ (p = 4 ∧ q = 16) ∨ (p = 48 ∧ q = 68)) →
      ((rk2DirWordFin s r1 = p ∧ rk2DirWordFin s r2 = q) ∨
       (rk2DirWordFin s r1 = p ∧ rk2DirWordFin s (fin256Xor r1 r2) = q) ∨
       (rk2DirWordFin s r2 = p ∧ rk2DirWordFin s r1 = q) ∨
       (rk2DirWordFin s r2 = p ∧ rk2DirWordFin s (fin256Xor r1 r2) = q) ∨
       (rk2DirWordFin s (fin256Xor r1 r2) = p ∧ rk2DirWordFin s r1 = q) ∨
       (rk2DirWordFin s (fin256Xor r1 r2) = p ∧ rk2DirWordFin s r2 = q)) → False := by
    intro s p q hpq hcases
    have hl1 : rk2WordLin (w ++ s) h₁ = fin256ToVec (rk2DirWordFin s r1) := by
      rw [rk2WordLin_append, hr1_v, rk2WordLin_fin256ToVec]
    have hl2 : rk2WordLin (w ++ s) h₂ = fin256ToVec (rk2DirWordFin s r2) := by
      rw [rk2WordLin_append, hr2_v, rk2WordLin_fin256ToVec]
    have hl12 : rk2WordLin (w ++ s) (h₁ + h₂) = fin256ToVec (rk2DirWordFin s (fin256Xor r1 r2)) := by
      rw [rk2WordLin_append, hr12_v, rk2WordLin_fin256ToVec]
    rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact hKillSub (w ++ s) h₁ h₂ p q hD1_mem hD2_mem (by rw [hl1, hA]) (by rw [hl2, hB]) hpq
    · exact hKillSub (w ++ s) h₁ (h₁ + h₂) p q hD1_mem hD12_mem (by rw [hl1, hA]) (by rw [hl12, hB]) hpq
    · exact hKillSub (w ++ s) h₂ h₁ p q hD2_mem hD1_mem (by rw [hl2, hA]) (by rw [hl1, hB]) hpq
    · exact hKillSub (w ++ s) h₂ (h₁ + h₂) p q hD2_mem hD12_mem (by rw [hl2, hA]) (by rw [hl12, hB]) hpq
    · exact hKillSub (w ++ s) (h₁ + h₂) h₁ p q hD12_mem hD1_mem (by rw [hl12, hA]) (by rw [hl1, hB]) hpq
    · exact hKillSub (w ++ s) (h₁ + h₂) h₂ p q hD12_mem hD2_mem (by rw [hl12, hA]) (by rw [hl2, hB]) hpq
  rcases zmod2_eq_zero_or_one c12 with hc0 | hc1
  · have hD0 : rk2SecondDerivConst r1.val r2.val false = true := by
      have h01 : ((0 : ZMod 2) == 1) = false := by decide
      simpa [hc0, h01] using hD12_bool
    rcases hr1_orb with hr1 | hr1 | hr1 | hr1 | hr1
    · rw [hr1] at hD0 hr2_ne1 hr12_orb
      exact rk2_rk4_c0_h1_1 r2 hr2_ne0 hr2_ne1 hD0 hr2_orb hr12_orb
    · rw [hr1] at hD0 hr2_ne1 hr12_orb
      rcases rk2_rk4_c0_h1_2 r2 hr2_ne0 hr2_ne1 hD0 hr2_orb hr12_orb with h | h | h | h | h | h
      · exact hMapPair [] 2 4 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
      · exact hMapPair [] 2 4 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨by rw [hr1]; decide, by rw [hr1, h]; decide⟩))
      · exact hMapPair [0, 4] 2 4 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
      · exact hMapPair [0, 4] 2 4 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨by rw [hr1]; decide, by rw [hr1, h]; decide⟩))
      · exact hMapPair [] 2 68 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
      · exact hMapPair [] 2 68 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inl ⟨by rw [hr1]; decide, by rw [hr1, h]; decide⟩))
    · rw [hr1] at hD0 hr2_ne1 hr12_orb
      rcases rk2_rk4_c0_h1_4 r2 hr2_ne0 hr2_ne1 hD0 hr2_orb hr12_orb with h | h | h | h | h | h | h | h
      · exact hMapPair [] 2 4 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inl ⟨by rw [h]; decide, by rw [hr1]; decide⟩)))
      · exact hMapPair [0, 3, 0] 2 4 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inl ⟨by rw [h]; decide, by rw [hr1]; decide⟩)))
      · exact hMapPair [] 4 16 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
      · exact hMapPair [1] 4 16 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
      · exact hMapPair [] 4 130 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
      · exact hMapPair [0, 3, 0] 4 130 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
      · exact hMapPair [0, 2, 0] 4 16 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
      · exact hMapPair [2, 1, 2] 4 16 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (Or.inl ⟨by rw [hr1]; decide, by rw [h]; decide⟩)
    · rw [hr1] at hD0 hr2_ne1 hr12_orb
      rcases rk2_rk4_c0_h1_48 r2 hr2_ne0 hr2_ne1 hD0 hr2_orb hr12_orb with h | h | h | h
      · exact hMapPair [0] 2 68 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inl ⟨by rw [h]; decide, by rw [hr1]; decide⟩)))
      · exact hMapPair [0] 2 68 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hr1, h]; decide, by rw [hr1]; decide⟩)))))
      · exact hMapPair [3, 0, 2] 2 68 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hr1, h]; decide, by rw [hr1]; decide⟩)))))
      · exact hMapPair [3, 0, 2] 2 68 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inl ⟨by rw [h]; decide, by rw [hr1]; decide⟩)))
    · rw [hr1] at hD0 hr2_ne1 hr12_orb
      rcases rk2_rk4_c0_h1_56 r2 hr2_ne0 hr2_ne1 hD0 hr2_orb hr12_orb with h | h | h | h | h | h
      · exact hMapPair [0] 2 68 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [h]; decide, by rw [hr1, h]; decide⟩))))
      · exact hMapPair [0] 2 68 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hr1, h]; decide, by rw [h]; decide⟩)))))
      · exact hMapPair [3, 0, 2] 4 130 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inr (Or.inr (Or.inl ⟨by rw [h]; decide, by rw [hr1]; decide⟩)))
      · exact hMapPair [0, 2, 0, 3, 4] 4 130 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hr1, h]; decide, by rw [hr1]; decide⟩)))))
      · exact hMapPair [0, 2, 0, 3, 4] 4 130 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inr (Or.inr (Or.inl ⟨by rw [h]; decide, by rw [hr1]; decide⟩)))
      · exact hMapPair [3, 0, 2] 4 130 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hr1, h]; decide, by rw [hr1]; decide⟩)))))
  · have hD1 : rk2SecondDerivConst r1.val r2.val true = true := by simpa [hc1] using hD12_bool
    have hr1_48 : r1 = 48 := by
      have hkill : ∀ rr : Fin 256, rr ∈ ([1, 2, 3, 4, 12, 36, 37, 39, 56, 128] : List (Fin 256)) → r1 ≠ rr := by
        intro rr hrr heq; rw [heq] at hD1
        have := rk2_c1_only_47_48 rr hrr r2; rw [this] at hD1; exact Bool.noConfusion hD1
      rcases hr1_orb with h | h | h | h | h
      · exact (hkill 1 (by simp) h).elim
      · exact (hkill 2 (by simp) h).elim
      · exact (hkill 4 (by simp) h).elim
      · exact h
      · exact (hkill 56 (by simp) h).elim
    rw [hr1_48] at hD1 hr2_ne1 hr12_orb
    rcases rk2_rk4_c1_h1_48 r2 hr2_ne0 hr2_ne1 hD1 hr2_orb hr12_orb with h | h | h | h
    · exact hMapPair [] 48 68 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (Or.inl ⟨by rw [hr1_48]; decide, by rw [h]; decide⟩)
    · exact hMapPair [0, 1, 0] 48 68 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (Or.inl ⟨by rw [hr1_48]; decide, by rw [h]; decide⟩)
    · exact hMapPair [2] 48 68 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (Or.inl ⟨by rw [hr1_48]; decide, by rw [h]; decide⟩)
    · exact hMapPair [0, 1, 0, 2] 48 68 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) (Or.inl ⟨by rw [hr1_48]; decide, by rw [h]; decide⟩)

/-- Helper: if every gate of `P3'` is affine on a linear subspace `ι : Vec 3 →ₗ Vec 8` and
`det3_rk2_a1 = Q₀ + L₃*R₃ + L₄*R₄` with `Q₀, L₃, R₃, L₄, R₄ ∈ wireSpan P3' 3`, then `det3_rk2_a1 ∘ ι` is quadratic! -/
private lemma rk2_caseA_subspace_contradict (P3' : MCProgram 8 3) (ι : Vec 3 →ₗ[ZMod 2] Vec 8)
    (hgate_aff : ∀ t : Fin 3, IsAffine (fun v => P3'.gateFun t (ι v)))
    (Q₀ L₃ R₃ L₄ R₄ : BFun 8)
    (hQ₀ : Q₀ ∈ wireSpan P3' 3) (hL₃ : L₃ ∈ wireSpan P3' 3) (hR₃ : R₃ ∈ wireSpan P3' 3)
    (hL₄ : L₄ ∈ wireSpan P3' 3) (hR₄ : R₄ ∈ wireSpan P3' 3)
    (hfeq : det3_rk2_a1 = Q₀ + L₃ * R₃ + L₄ * R₄)
    (h3 : f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1] (fun v : Vec 3 => det3_rk2_a1 (ι v)))) 0 = 1) :
    False := by
  have hws_aff : ∀ Q ∈ wireSpan P3' 3, IsAffine (fun v => Q (ι v)) := by
    intro Q hQm; rw [wireSpan_mem_iff_exists_comb] at hQm
    rcases hQm with ⟨a0, c', ha0, _, hQeq⟩
    rw [hQeq]
    have haff0 : IsAffine (fun v => a0 (ι v)) := by simpa using isAffine_comp_affine 0 ι ha0
    have hcomp : (fun v => (a0 + ∑ t : Fin 3, c' t • P3'.gateFun t) (ι v)) =
        (fun v => a0 (ι v)) + c' 0 • (fun v => P3'.gateFun 0 (ι v)) +
        c' 1 • (fun v => P3'.gateFun 1 (ι v)) + c' 2 • (fun v => P3'.gateFun 2 (ι v)) := by
      ext v; simp [Fin.sum_univ_three, add_assoc]
    rw [hcomp]
    exact isAffine_add (isAffine_add (isAffine_add haff0 (isAffine_smul _ (hgate_aff 0)))
      (isAffine_smul _ (hgate_aff 1))) (isAffine_smul _ (hgate_aff 2))
  have htr_q : IsQuad (fun v : Vec 3 => det3_rk2_a1 (ι v)) := by
    have hcomp_eq : (fun v : Vec 3 => det3_rk2_a1 (ι v)) =
        (fun v => Q₀ (ι v)) + (fun v => L₃ (ι v)) * (fun v => R₃ (ι v)) +
        (fun v => L₄ (ι v)) * (fun v => R₄ (ι v)) := by ext v; rw [hfeq]; rfl
    rw [hcomp_eq]
    exact isQuad_add (isQuad_add (isQuad_of_isAffine (hws_aff _ hQ₀))
      (isAffine_mul_isQuad (hws_aff _ hL₃) (hws_aff _ hR₃)))
      (isAffine_mul_isQuad (hws_aff _ hL₄) (hws_aff _ hR₄))
  have h0 := congr_fun (htr_q ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]) 0
  rw [h3] at h0; exact one_ne_zero h0

/-- Refutation of colliding non-quad Case A on `e_i`-planes `(128, 4)` and `(128, 48)`! -/
private lemma rk2_caseA_ei_nonquad_kill (P3' : MCProgram 8 3) (r2 : Fin 256) (hr2 : r2 = 4 ∨ r2 = 48)
    (hnq : ¬ (IsQuad (P3'.gateFun 1) ∧ IsQuad (P3'.gateFun 2)))
    (hD128_mem : f2Deriv (fin256ToVec 128) det3_rk2_a1 ∈ wireSpan P3' 3)
    (hDr2_mem : f2Deriv (fin256ToVec r2) det3_rk2_a1 ∈ wireSpan P3' 3)
    (Q₀ L₃ R₃ L₄ R₄ : BFun 8)
    (hQ₀ : Q₀ ∈ wireSpan P3' 3) (hL₃ : L₃ ∈ wireSpan P3' 3) (hR₃ : R₃ ∈ wireSpan P3' 3)
    (hL₄ : L₄ ∈ wireSpan P3' 3) (hR₄ : R₄ ∈ wireSpan P3' 3)
    (hfeq : det3_rk2_a1 = Q₀ + L₃ * R₃ + L₄ * R₄) : False := by
  have hwa0 := wireSpan_zero_isAffine P3'
  have hL0 := hwa0 _ (gateLhs_mem_wireSpan P3' 0)
  have hR0 := hwa0 _ (gateRhs_mem_wireSpan P3' 0)
  have hg0q : IsQuad (P3'.gateFun 0) := (P3'.gateFun_eq_mul 0) ▸ isAffine_mul_isQuad hL0 hR0
  have hg0rk : quadRank (P3'.gateFun 0) ≤ 2 := (P3'.gateFun_eq_mul 0) ▸ quadRank_aff_mul_le_two hL0 hR0
  have hws1 : ∀ g ∈ wireSpan P3' 1, ∃ (a' : BFun 8) (d : ZMod 2), IsAffine a' ∧ g = a' + d • P3'.gateFun 0 := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    refine ⟨a', c' 0, ha', ?_⟩
    rw [Fin.sum_univ_three, hc' 1 (by decide), hc' 2 (by decide), zero_smul, zero_smul, add_zero, add_zero]
  have hws1_q : ∀ g ∈ wireSpan P3' 1, IsQuad g := fun g hg => by
    rcases hws1 g hg with ⟨a', d, ha', rfl⟩; exact isQuad_add (isQuad_of_isAffine ha') (isQuad_smul _ hg0q)
  have hrk_r2 : 4 ≤ quadRank (f2Deriv (fin256ToVec r2) det3_rk2_a1) := by
    rcases hr2 with rfl | rfl
    · exact rk2_rep_rank_ge_4 4 (Or.inr (Or.inr (Or.inl rfl)))
    · exact rk2_rep_rank_ge_4 48 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hrk_sum : 4 ≤ quadRank (f2Deriv (fin256ToVec r2) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) := by
    have hpf : ∀ (a : Fin 256) (i j k l : Fin 8),
        (xor (xor (and (xor (rk2DerivPolarBool a i j) (rk2DerivPolarBool 128 i j))
                       (xor (rk2DerivPolarBool a k l) (rk2DerivPolarBool 128 k l)))
                  (and (xor (rk2DerivPolarBool a i k) (rk2DerivPolarBool 128 i k))
                       (xor (rk2DerivPolarBool a j l) (rk2DerivPolarBool 128 j l))))
             (and (xor (rk2DerivPolarBool a i l) (rk2DerivPolarBool 128 i l))
                  (xor (rk2DerivPolarBool a j k) (rk2DerivPolarBool 128 j k))) = true) →
        4 ≤ quadRank (f2Deriv (fin256ToVec a) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) := by
      intro a i j k l hdec
      unfold quadRank; rw [polarMat_add]
      refine pf4_eq_one_imp_rank_ge_4 _
        (fun t => by simp [Matrix.add_apply, polarMat, polarForm_self])
        (fun t s => by simp [Matrix.add_apply, polarMat, polarForm_symm]) i j k l ?_
      simp only [pf4, Matrix.add_apply, rk2_polarMat_eq_bool, ← boolToZ2_xor, ← boolToZ2_and, hdec]; rfl
    rcases hr2 with rfl | rfl
    · exact hpf 4 0 3 5 6 (by decide)
    · exact hpf 48 0 1 2 4 (by decide)
  -- 1. Show `polarMat (P3'.gateFun 0) = polarMat (D_128)` (i.e. `b ∧ d`)!
  rcases three_gate_nonquad_structure P3' hnq with ⟨_, _, Q1, _, _, hsp, _⟩
  rcases hsp _ hD128_mem (isCubic_det3_rk2_a1 _) with ⟨a0, b0, hpm128⟩
  rcases hsp _ hDr2_mem (isCubic_det3_rk2_a1 _) with ⟨a2, b2, hpmr2⟩
  have hb2 : b2 = 1 := by
    rcases zmod2_eq_zero_or_one b2 with rfl | rfl
    · simp only [zero_smul, add_zero] at hpmr2
      have : quadRank (f2Deriv (fin256ToVec r2) det3_rk2_a1) ≤ 2 := by
        unfold quadRank; rw [hpmr2]; simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le a2 _) hg0rk
      omega
    · rfl
  have hb0 : b0 = 0 := by
    rcases zmod2_eq_zero_or_one b0 with rfl | rfl; rfl
    exfalso
    have hpm_sum : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) =
        (a2 + a0) • polarMat (P3'.gateFun 0) := by
      rw [polarMat_add, hpmr2, hpm128, hb2]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc a2 * polarMat (P3'.gateFun 0) i j + polarMat Q1 i j + (a0 * polarMat (P3'.gateFun 0) i j + polarMat Q1 i j)
          = (a2 + a0) * polarMat (P3'.gateFun 0) i j + 2 * polarMat Q1 i j := by ring
        _ = (a2 + a0) * polarMat (P3'.gateFun 0) i j := by rw [h2, zero_mul, add_zero]
    have : quadRank (f2Deriv (fin256ToVec r2) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) ≤ 2 := by
      unfold quadRank; rw [hpm_sum]; simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le (a2 + a0) _) hg0rk
    omega
  have ha0 : a0 = 1 := by
    rcases zmod2_eq_zero_or_one a0 with rfl | rfl
    · simp only [hb0, zero_smul, add_zero] at hpm128
      have h13 := congr_fun (congr_fun hpm128 1) 3
      rw [rk2_polarMat_eq_bool] at h13
      have : boolToZ2 (rk2DerivPolarBool 128 1 3) = 1 := by decide
      rw [this] at h13; exact (one_ne_zero h13).elim
    · rfl
  have hpm_g0 : polarMat (P3'.gateFun 0) = polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) := by
    simpa [ha0, hb0] using hpm128.symm
  -- 2. Show `¬ IsQuad (P3'.gateFun 1)`!
  have hnq1 : ¬ IsQuad (P3'.gateFun 1) := by
    intro hq1
    have hnq2 : ¬ IsQuad (P3'.gateFun 2) := fun h => hnq ⟨hq1, h⟩
    rcases deg2_product_polar_rank_le_2 (hws1_q _ (gateLhs_mem_wireSpan P3' 1))
      (hws1_q _ (gateRhs_mem_wireSpan P3' 1)) ((P3'.gateFun_eq_mul 1) ▸ hq1) with ⟨p, q, hpq⟩
    have hcomb_mem : p • P3'.gateLhs 1 + q • P3'.gateRhs 1 ∈ wireSpan P3' 1 :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (gateLhs_mem_wireSpan P3' 1))
        (Submodule.smul_mem _ _ (gateRhs_mem_wireSpan P3' 1))
    rcases hws1 _ hcomb_mem with ⟨aff, d, haff, hdeq⟩
    have hg1_rk : quadRank (P3'.gateFun 1 + d • P3'.gateFun 0) ≤ 2 := by
      have heq : P3'.gateLhs 1 * P3'.gateRhs 1 + p • P3'.gateLhs 1 + q • P3'.gateRhs 1 =
          (P3'.gateFun 1 + d • P3'.gateFun 0) + aff := by
        rw [← P3'.gateFun_eq_mul 1, add_assoc, hdeq]; abel
      rw [heq, quadRank_add_affine _ _ haff] at hpq; exact hpq
    rw [wireSpan_mem_iff_exists_comb] at hDr2_mem
    rcases hDr2_mem with ⟨aD, cD, haD, _, hDeq⟩
    have hc2 : cD 2 = 0 := by
      rcases zmod2_eq_zero_or_one (cD 2) with h | h; exact h
      exfalso; apply hnq2
      have heq : P3'.gateFun 2 = f2Deriv (fin256ToVec r2) det3_rk2_a1 + (aD + cD 0 • P3'.gateFun 0 + cD 1 • P3'.gateFun 1) := by
        rw [hDeq, Fin.sum_univ_three, h, one_smul]; ext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc P3'.gateFun 2 x = P3'.gateFun 2 x + 2 * (aD x + cD 0 * P3'.gateFun 0 x + cD 1 * P3'.gateFun 1 x) := by
              rw [h2, zero_mul, add_zero]
          _ = _ := by ring
      rw [heq]; exact isQuad_add (isCubic_det3_rk2_a1 _)
        (isQuad_add (isQuad_add (isQuad_of_isAffine haD) (isQuad_smul _ hg0q)) (isQuad_smul _ hq1))
    have hc1 : cD 1 = 1 := by
      rcases zmod2_eq_zero_or_one (cD 1) with h | h
      · exfalso
        have heq : f2Deriv (fin256ToVec r2) det3_rk2_a1 = cD 0 • P3'.gateFun 0 + aD := by
          rw [hDeq, Fin.sum_univ_three, hc2, h]; simp [add_comm]
        rw [heq, quadRank_add_affine _ _ haD] at hrk_r2
        have := le_trans (quadRank_smul_le (cD 0) _) hg0rk; omega
      · exact h
    rcases zmod2_eq_zero_or_one (cD 0 + d) with hd0 | hd1
    · have heq : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) = polarMat (P3'.gateFun 1 + d • P3'.gateFun 0) := by
        have hcd : cD 0 = d := by
          calc cD 0 = (cD 0 + d) + d := by rw [add_assoc, zmod2_add_self, add_zero]
            _ = d := by rw [hd0, zero_add]
        rw [hDeq, Fin.sum_univ_three, hc2, hc1, hcd, zero_smul, add_zero, one_smul,
          polarMat_add, (isAffine_iff_isQuad_polarMat_zero aD).mp haD |>.2, zero_add, add_comm]
      unfold quadRank at hrk_r2 hg1_rk; rw [heq] at hrk_r2; omega
    · have heq : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) =
          polarMat (P3'.gateFun 1 + d • P3'.gateFun 0) := by
        have hcd : cD 0 + 1 = d := by
          calc cD 0 + 1 = cD 0 + (cD 0 + d) := by rw [hd1]
            _ = d := by rw [← add_assoc, zmod2_add_self, zero_add]
        rw [polarMat_add, ← hpm_g0, hDeq, Fin.sum_univ_three, hc2, hc1, zero_smul, add_zero, one_smul,
          polarMat_add, (isAffine_iff_isQuad_polarMat_zero aD).mp haD |>.2, zero_add, polarMat_add,
          polarMat_add, polarMat_smul, polarMat_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hcd]; ring
      unfold quadRank at hrk_sum hg1_rk; rw [heq] at hrk_sum; omega
  -- 3. Extract `g2 + γ • g1 + c0 • g0 = D_r2 + aff`, and show `α = 0, β = 0, γ = 1`!
  rw [wireSpan_mem_iff_exists_comb] at hDr2_mem
  rcases hDr2_mem with ⟨aD, cD, haD, _, hDeq⟩
  have hc2 : cD 2 = 1 := by
    rcases zmod2_eq_zero_or_one (cD 2) with h | h
    · exfalso
      have hc1 : cD 1 = 0 := by
        rcases zmod2_eq_zero_or_one (cD 1) with h1 | h1; exact h1
        exfalso; apply hnq1
        have heq : P3'.gateFun 1 = f2Deriv (fin256ToVec r2) det3_rk2_a1 + (aD + cD 0 • P3'.gateFun 0) := by
          rw [hDeq, Fin.sum_univ_three, h, h1]; ext x
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc P3'.gateFun 1 x = P3'.gateFun 1 x + 2 * (aD x + cD 0 * P3'.gateFun 0 x) := by rw [h2, zero_mul, add_zero]
            _ = _ := by ring
        rw [heq]; exact isQuad_add (isCubic_det3_rk2_a1 _) (isQuad_add (isQuad_of_isAffine haD) (isQuad_smul _ hg0q))
      have heq : f2Deriv (fin256ToVec r2) det3_rk2_a1 = cD 0 • P3'.gateFun 0 + aD := by
        rw [hDeq, Fin.sum_univ_three, h, hc1]; simp [add_comm]
      rw [heq, quadRank_add_affine _ _ haD] at hrk_r2
      have := le_trans (quadRank_smul_le (cD 0) _) hg0rk; omega
    · exact h
  let γ : ZMod 2 := cD 1
  have hγq : IsQuad (P3'.gateFun 2 + γ • P3'.gateFun 1) := by
    have heq : P3'.gateFun 2 + γ • P3'.gateFun 1 = f2Deriv (fin256ToVec r2) det3_rk2_a1 + (aD + cD 0 • P3'.gateFun 0) := by
      rw [hDeq, Fin.sum_univ_three, hc2]; ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, γ]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc P3'.gateFun 2 x + cD 1 * P3'.gateFun 1 x
          = P3'.gateFun 2 x + cD 1 * P3'.gateFun 1 x + 2 * (aD x + cD 0 * P3'.gateFun 0 x) := by
              rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    rw [heq]; exact isQuad_add (isCubic_det3_rk2_a1 _) (isQuad_add (isQuad_of_isAffine haD) (isQuad_smul _ hg0q))
  have hno_rk2_shift : ∀ d : ZMod 2, ¬ quadRank (P3'.gateFun 2 + γ • P3'.gateFun 1 + d • P3'.gateFun 0) ≤ 2 := by
    intro d hle
    have hpm_eq : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) =
        polarMat (P3'.gateFun 2 + γ • P3'.gateFun 1 + cD 0 • P3'.gateFun 0) := by
      rw [hDeq, Fin.sum_univ_three, hc2, one_smul, polarMat_add,
        (isAffine_iff_isQuad_polarMat_zero aD).mp haD |>.2, zero_add]
      ext i j; simp only [polarMat_add, polarMat_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, γ]; ring
    rcases zmod2_eq_zero_or_one (cD 0 + d) with hd0 | hd1
    · have hcd : cD 0 = d := by
        calc cD 0 = (cD 0 + d) + d := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = d := by rw [hd0, zero_add]
      rw [hcd] at hpm_eq; unfold quadRank at hrk_r2 hle; rw [hpm_eq] at hrk_r2; omega
    · have hcd : cD 0 + 1 = d := by
        calc cD 0 + 1 = cD 0 + (cD 0 + d) := by rw [hd1]
          _ = d := by rw [← add_assoc, zmod2_add_self, zero_add]
      have hpm_s : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) =
          polarMat (P3'.gateFun 2 + γ • P3'.gateFun 1 + d • P3'.gateFun 0) := by
        rw [polarMat_add, hpm_eq, ← hpm_g0, ← hcd, polarMat_add, polarMat_add, polarMat_smul, polarMat_smul,
          polarMat_add, polarMat_add, polarMat_smul, polarMat_smul]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      unfold quadRank at hrk_sum hle; rw [hpm_s] at hrk_sum; omega
  have hws2 : ∀ g ∈ wireSpan P3' 2, ∃ A ∈ wireSpan P3' 1, ∃ α : ZMod 2, g = α • P3'.gateFun 1 + A := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    refine ⟨a' + c' 0 • P3'.gateFun 0,
      Submodule.add_mem _ (Submodule.mem_sup_left ha') (Submodule.smul_mem _ _ (gateFun_mem_wireSpan_succ P3' 0)),
      c' 1, ?_⟩
    rw [Fin.sum_univ_three, hc' 2 (by decide), zero_smul, add_zero]; abel
  rcases hws2 _ (gateLhs_mem_wireSpan P3' 2) with ⟨A, hA, α, hL2eq⟩
  rcases hws2 _ (gateRhs_mem_wireSpan P3' 2) with ⟨B, hB, β, hR2eq⟩
  have hαβ : α = 0 ∧ β = 0 := by
    by_contra hne
    have hor : α ≠ 0 ∨ β ≠ 0 := by
      rcases zmod2_eq_zero_or_one α with rfl | rfl <;> rcases zmod2_eq_zero_or_one β with rfl | rfl
      · exact (hne ⟨rfl, rfl⟩).elim
      · exact Or.inr one_ne_zero
      · exact Or.inl one_ne_zero
      · exact Or.inl one_ne_zero
    have hcomb : IsQuad ((α • (P3'.gateLhs 1 * P3'.gateRhs 1) + A) * (β • (P3'.gateLhs 1 * P3'.gateRhs 1) + B) +
        γ • (P3'.gateLhs 1 * P3'.gateRhs 1)) := by
      rw [← P3'.gateFun_eq_mul 1, ← hL2eq, ← hR2eq, ← P3'.gateFun_eq_mul 2]; exact hγq
    rcases nested_depth2_all_variants (hws1_q _ (gateLhs_mem_wireSpan P3' 1)) (hws1_q _ (gateRhs_mem_wireSpan P3' 1))
      (hws1_q A hA) (hws1_q B hB) α β γ hor hcomb with ⟨k1, k2, k3, k4, hrk2⟩
    rw [← P3'.gateFun_eq_mul 1, ← hL2eq, ← hR2eq, ← P3'.gateFun_eq_mul 2] at hrk2
    have hrem_mem : k1 • P3'.gateLhs 1 + k2 • P3'.gateRhs 1 + k3 • A + k4 • B ∈ wireSpan P3' 1 :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (gateLhs_mem_wireSpan P3' 1))
        (Submodule.smul_mem _ _ (gateRhs_mem_wireSpan P3' 1)))
        (Submodule.smul_mem _ _ hA)) (Submodule.smul_mem _ _ hB)
    rcases hws1 _ hrem_mem with ⟨aff, d, haff, hremeq⟩
    have hrew : (P3'.gateFun 2 + γ • P3'.gateFun 1 + k1 • P3'.gateLhs 1 + k2 • P3'.gateRhs 1 + k3 • A + k4 • B) =
        (P3'.gateFun 2 + γ • P3'.gateFun 1 + d • P3'.gateFun 0) + aff := by
      have hassoc : P3'.gateFun 2 + γ • P3'.gateFun 1 + k1 • P3'.gateLhs 1 + k2 • P3'.gateRhs 1 + k3 • A + k4 • B =
          P3'.gateFun 2 + γ • P3'.gateFun 1 + (k1 • P3'.gateLhs 1 + k2 • P3'.gateRhs 1 + k3 • A + k4 • B) := by abel
      rw [hassoc, hremeq]; abel
    rw [hrew, quadRank_add_affine _ _ haff] at hrk2
    exact hno_rk2_shift d hrk2
  have hg2AB : P3'.gateFun 2 = A * B := by rw [P3'.gateFun_eq_mul 2, hL2eq, hR2eq, hαβ.1, hαβ.2]; simp
  have hγ1 : γ = 1 := by
    rcases zmod2_eq_zero_or_one γ with h0 | h1
    · exfalso
      have hABq : IsQuad (A * B) := by simpa [hg2AB, h0] using hγq
      rcases deg2_product_polar_rank_le_2 (hws1_q A hA) (hws1_q B hB) hABq with ⟨p, q, hpq⟩
      rcases hws1 _ (Submodule.add_mem _ (Submodule.smul_mem _ p hA) (Submodule.smul_mem _ q hB)) with
        ⟨aff, d, haff, hremeq⟩
      have hrew : A * B + p • A + q • B = (P3'.gateFun 2 + γ • P3'.gateFun 1 + d • P3'.gateFun 0) + aff := by
        rw [← hg2AB, h0, zero_smul, add_zero, add_assoc, hremeq]; abel
      rw [hrew, quadRank_add_affine _ _ haff] at hpq
      exact hno_rk2_shift d hpq
    · exact h1
  -- 4. Expand `g1 = m1 * g0 + l1 * r1`, `g2 = m2 * g0 + l2 * r2`, and compute `polarMat (g1 + g2)`!
  rcases hws1 _ (gateLhs_mem_wireSpan P3' 1) with ⟨l1, d1, hl1, hL1⟩
  rcases hws1 _ (gateRhs_mem_wireSpan P3' 1) with ⟨r1, d2, hr1, hR1⟩
  rcases hws1 A hA with ⟨l2, e1, hl2, hAeq⟩
  rcases hws1 B hB with ⟨r2', e2, hr2', hBeq⟩
  let m1 : BFun 8 := d1 • r1 + d2 • l1 + fun _ => d1 * d2
  let m2 : BFun 8 := e1 • r2' + e2 • l2 + fun _ => e1 * e2
  have hm1 : IsAffine m1 := isAffine_add (isAffine_add (isAffine_smul _ hr1) (isAffine_smul _ hl1)) (isAffine_const _)
  have hm2 : IsAffine m2 := isAffine_add (isAffine_add (isAffine_smul _ hr2') (isAffine_smul _ hl2)) (isAffine_const _)
  have hg1_exp : P3'.gateFun 1 = m1 * P3'.gateFun 0 + l1 * r1 := by
    rw [P3'.gateFun_eq_mul 1, hL1, hR1]; ext x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m1]
    have hgsq : P3'.gateFun 0 x * P3'.gateFun 0 x = P3'.gateFun 0 x := zmod2_mul_self _
    calc (l1 x + d1 * P3'.gateFun 0 x) * (r1 x + d2 * P3'.gateFun 0 x)
        = l1 x * r1 x + (d1 * r1 x + d2 * l1 x) * P3'.gateFun 0 x +
          (d1 * d2) * (P3'.gateFun 0 x * P3'.gateFun 0 x) := by ring
      _ = _ := by rw [hgsq]; ring
  have hg2_exp : P3'.gateFun 2 = m2 * P3'.gateFun 0 + l2 * r2' := by
    rw [hg2AB, hAeq, hBeq]; ext x
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m2]
    have hgsq : P3'.gateFun 0 x * P3'.gateFun 0 x = P3'.gateFun 0 x := zmod2_mul_self _
    calc (l2 x + e1 * P3'.gateFun 0 x) * (r2' x + e2 * P3'.gateFun 0 x)
        = l2 x * r2' x + (e1 * r2' x + e2 * l2 x) * P3'.gateFun 0 x +
          (e1 * e2) * (P3'.gateFun 0 x * P3'.gateFun 0 x) := by ring
      _ = _ := by rw [hgsq]; ring
  have hdne : d1 ≠ 0 ∨ d2 ≠ 0 := by
    by_contra h0; push Not at h0; apply hnq1
    have : P3'.gateFun 1 = l1 * r1 := by rw [hg1_exp]; ext x; simp [m1, h0.1, h0.2]
    rw [this]; exact isAffine_mul_isQuad hl1 hr1
  have hene : e1 ≠ 0 ∨ e2 ≠ 0 := by
    by_contra h0; push Not at h0; apply hnq1
    have hg2q : IsQuad (P3'.gateFun 2) := by
      have : P3'.gateFun 2 = l2 * r2' := by rw [hg2_exp]; ext x; simp [m2, h0.1, h0.2]
      rw [this]; exact isAffine_mul_isQuad hl2 hr2'
    have : P3'.gateFun 1 = (P3'.gateFun 2 + γ • P3'.gateFun 1) + P3'.gateFun 2 := by
      rw [hγ1, one_smul]; ext x; simp only [Pi.add_apply]
      rw [add_comm (P3'.gateFun 2 x), add_assoc, zmod2_add_self, add_zero]
    rw [this]; exact isQuad_add hγq hg2q
  -- Factor `l1 * r1 = m1 * u1` and `l2 * r2' = m2 * u2` IDENTICALLY on `Vec 8`!
  have hfactor : ∀ (l r : BFun 8) (a b : ZMod 2), IsAffine l → IsAffine r → (a ≠ 0 ∨ b ≠ 0) →
      ∃ (u' : BFun 8), IsAffine u' ∧ l * r = (a • r + b • l + fun _ => a * b) * u' := by
    intro l r a b hl hr hab
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
    · exact (hab.elim (fun h => h rfl) (fun h => h rfl)).elim
    · refine ⟨r, hr, ?_⟩; ext x; simp
    · refine ⟨l, hl, ?_⟩; ext x; simp [mul_comm]
    · refine ⟨l, hl, ?_⟩
      ext x; simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      have hsq : l x * l x = l x := zmod2_mul_self _
      calc l x * r x = l x * r x + (l x * l x + l x) := by rw [hsq, zmod2_add_self, add_zero]
        _ = (r x + l x + 1) * l x := by ring
  rcases hfactor l1 r1 d1 d2 hl1 hr1 hdne with ⟨u1, hu1, hlr1_eq⟩
  rcases hfactor l2 r2' e1 e2 hl2 hr2' hene with ⟨u2, hu2, hlr2_eq⟩
  have hlr1_m : l1 * r1 = m1 * u1 := hlr1_eq
  have hlr2_m : l2 * r2' = m2 * u2 := hlr2_eq
  have hpm_lr1 : polarMat (l1 * r1) = polarMat (m1 * u1) := by rw [hlr1_eq]
  have hpm_lr2 : polarMat (l2 * r2') = polarMat (m2 * u2) := by rw [hlr2_eq]
  have hg0_bd : ∃ aff0 : BFun 8, IsAffine aff0 ∧ P3'.gateFun 0 = (fun x => x 1 * x 3) + aff0 := by
    have hqdiff : IsQuad (P3'.gateFun 0 + fun x => x 1 * x 3) :=
      isQuad_add hg0q (isQuad_mul_of_isAffine (isAffine_coord 1) (isAffine_coord 3))
    have hpm0 : polarMat (P3'.gateFun 0 + fun x => x 1 * x 3) = 0 := by
      rw [polarMat_add, hpm_g0]
      have h128 : (fun x : Vec 8 => x 1 * x 3) = f2Deriv (fin256ToVec 128) det3_rk2_a1 :=
        funext fun x => (rk2_128_deriv_eq x).symm
      rw [h128]; ext i j; exact zmod2_add_self _
    have haff : IsAffine (P3'.gateFun 0 + fun x => x 1 * x 3) :=
      (isAffine_iff_isQuad_polarMat_zero _).mpr ⟨hqdiff, hpm0⟩
    refine ⟨P3'.gateFun 0 + fun x => x 1 * x 3, haff, ?_⟩
    ext x; simp only [Pi.add_apply]; rw [add_comm (x 1 * x 3), add_assoc, zmod2_add_self, add_zero]
  rcases hg0_bd with ⟨aff0, ⟨c0a, w0a, hw0a⟩, hg0_bd_eq⟩
  rcases hm1 with ⟨cm1, w1, hw1⟩
  rcases hm2 with ⟨cm2, w2, hw2⟩
  rcases hu1 with ⟨cu1, vu1, hvu1⟩
  rcases hu2 with ⟨cu2, vu2, hvu2⟩
  have hmg0_q : IsQuad ((m1 + m2) * P3'.gateFun 0) := by
    have heq : (m1 + m2) * P3'.gateFun 0 = (P3'.gateFun 2 + γ • P3'.gateFun 1) + (l1 * r1 + l2 * r2') := by
      rw [hγ1, one_smul, hg2_exp, hg1_exp]; ext x; simp only [Pi.mul_apply, Pi.add_apply]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (m1 x + m2 x) * P3'.gateFun 0 x
          = (m1 x + m2 x) * P3'.gateFun 0 x + 2 * (l1 x * r1 x + l2 x * r2' x) := by rw [h2, zero_mul, add_zero]
        _ = (m2 x * P3'.gateFun 0 x + l2 x * r2' x + (m1 x * P3'.gateFun 0 x + l1 x * r1 x)) +
            (l1 x * r1 x + l2 x * r2' x) := by ring
    rw [heq]; exact isQuad_add hγq (isQuad_add (isAffine_mul_isQuad hl1 hr1) (isAffine_mul_isQuad hl2 hr2'))
  have hmbd_q : IsQuad ((m1 + m2) * fun x : Vec 8 => x 1 * x 3) := by
    have heq : (m1 + m2) * (fun x : Vec 8 => x 1 * x 3) =
        (m1 + m2) * P3'.gateFun 0 + (m1 + m2) * (fun x => c0a + w0a ⬝ᵥ x) := by
      rw [hg0_bd_eq]; ext x; simp only [Pi.mul_apply, Pi.add_apply, hw0a]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (m1 x + m2 x) * (x 1 * x 3) = (m1 x + m2 x) * (x 1 * x 3) + 2 * ((m1 x + m2 x) * (c0a + w0a ⬝ᵥ x)) := by
            rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    rw [heq]; exact isQuad_add hmg0_q (isAffine_mul_isQuad (isAffine_add ⟨cm1, w1, hw1⟩ ⟨cm2, w2, hw2⟩) ⟨c0a, w0a, fun _ => rfl⟩)
  have hw12_zero : ∀ i : Fin 8, i ≠ 1 → i ≠ 3 → (w1 + w2) i = 0 := by
    intro i hi1 hi3
    have h0 := congr_fun (hmbd_q (Pi.single 1 1) (Pi.single 3 1) (Pi.single i 1)) 0
    have h1 : f2Deriv (Pi.single 1 1) (f2Deriv (Pi.single 3 1) (f2Deriv (Pi.single i 1)
        ((m1 + m2) * fun x : Vec 8 => x 1 * x 3))) 0 = (w1 + w2) i := by
      simp only [f2Deriv, Pi.mul_apply, Pi.add_apply, hw1, hw2, Pi.zero_apply, zero_add,
        dotProduct_add, dotProduct_zero, dotProduct_single, mul_one, Pi.single_apply,
        Ne.symm hi1, Ne.symm hi3, ↓reduceIte,
        show (1 : Fin 8) ≠ 3 by decide, show (3 : Fin 8) ≠ 1 by decide]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (cm1 + (w1 1 + w1 3 + w1 i) + (cm2 + (w2 1 + w2 3 + w2 i))) * ((1 + 0 + 0) * (0 + 1 + 0)) +
            (cm1 + (w1 1 + w1 3) + (cm2 + (w2 1 + w2 3))) * ((1 + 0) * (0 + 1)) +
            ((cm1 + (w1 1 + w1 i) + (cm2 + (w2 1 + w2 i))) * ((1 + 0) * (0 + 0)) +
              (cm1 + w1 1 + (cm2 + w2 1)) * (1 * 0)) +
            (((cm1 + (w1 3 + w1 i) + (cm2 + (w2 3 + w2 i))) * ((0 + 0) * (1 + 0)) +
                (cm1 + w1 3 + (cm2 + w2 3)) * (0 * 1)) +
              ((cm1 + w1 i + (cm2 + w2 i)) * (0 * 0) + (cm1 + 0 + (cm2 + 0)) * (0 * 0)))
          = (w1 i + w2 i) + 2 * (cm1 + cm2 + w1 1 + w1 3 + w2 1 + w2 3) := by ring
        _ = w1 i + w2 i := by rw [h2, zero_mul, add_zero]
    rw [h1] at h0; exact h0
  -- 5. Show `w1 j = 0` for all `j ∉ {0, 1, 3}` using 3-var affine subspaces inside `{b = 0, d = 0, m1 = 0}`!
  have haff_slice_kill : ∀ (x₀ : Vec 8) (ι : Vec 3 →ₗ[ZMod 2] Vec 8),
      (∀ v : Vec 3, (x₀ + ι v) 1 = 0 ∧ (x₀ + ι v) 3 = 0 ∧ m1 (x₀ + ι v) = 0) →
      f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1] (fun v : Vec 3 => det3_rk2_a1 (x₀ + ι v)))) 0 = 1 →
      False := by
    intro x₀ ι hcond h3
    have hgate_aff : ∀ t : Fin 3, IsAffine (fun v : Vec 3 => P3'.gateFun t (x₀ + ι v)) := by
      have hg0_aff : IsAffine (fun v : Vec 3 => P3'.gateFun 0 (x₀ + ι v)) := by
        have heq : (fun v : Vec 3 => P3'.gateFun 0 (x₀ + ι v)) = fun v => aff0 (x₀ + ι v) := by
          ext v; rw [hg0_bd_eq]; simp [(hcond v).1]
        rw [heq]; exact isAffine_comp_affine x₀ ι ⟨c0a, w0a, hw0a⟩
      intro t; fin_cases t
      · exact hg0_aff
      · change IsAffine (fun v : Vec 3 => P3'.gateFun 1 (x₀ + ι v))
        have heq : (fun v : Vec 3 => P3'.gateFun 1 (x₀ + ι v)) = fun _ => 0 := by
          ext v; rw [hg1_exp, hlr1_m]
          simp only [Pi.add_apply, Pi.mul_apply, (hcond v).2.2, zero_mul, add_zero]
        rw [heq]; exact isAffine_const 0
      · change IsAffine (fun v : Vec 3 => P3'.gateFun 2 (x₀ + ι v))
        have hm2c : ∀ v : Vec 3, m2 (x₀ + ι v) = cm1 + cm2 := fun v => by
          have hm1v := (hcond v).2.2
          have hdiff : m1 (x₀ + ι v) + m2 (x₀ + ι v) = cm1 + cm2 := by
            rw [hw1, hw2]
            have hdot : (w1 + w2) ⬝ᵥ (x₀ + ι v) = 0 := by
              rw [dotProduct]; refine Finset.sum_eq_zero fun k _ => ?_
              by_cases hk1 : k = 1
              · rw [hk1, (hcond v).1, mul_zero]
              · by_cases hk3 : k = 3
                · rw [hk3, (hcond v).2.1, mul_zero]
                · rw [hw12_zero k hk1 hk3, zero_mul]
            rw [add_dotProduct] at hdot
            calc (cm1 + w1 ⬝ᵥ (x₀ + ι v)) + (cm2 + w2 ⬝ᵥ (x₀ + ι v))
                = (cm1 + cm2) + (w1 ⬝ᵥ (x₀ + ι v) + w2 ⬝ᵥ (x₀ + ι v)) := by ring
              _ = cm1 + cm2 := by rw [hdot, add_zero]
          rw [hm1v, zero_add] at hdiff; exact hdiff
        have heq : (fun v : Vec 3 => P3'.gateFun 2 (x₀ + ι v)) =
            (cm1 + cm2) • ((fun v => P3'.gateFun 0 (x₀ + ι v)) + (fun v => u2 (x₀ + ι v))) := by
          ext v; rw [hg2_exp, hlr2_m]
          simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hm2c v]; ring
        rw [heq]
        exact isAffine_smul _ (isAffine_add hg0_aff (isAffine_comp_affine x₀ ι ⟨cu2, vu2, hvu2⟩))
    have hws_aff : ∀ Q ∈ wireSpan P3' 3, IsAffine (fun v : Vec 3 => Q (x₀ + ι v)) := by
      intro Q hQm; rw [wireSpan_mem_iff_exists_comb] at hQm
      rcases hQm with ⟨a0, c', ha0, _, hQeq⟩; rw [hQeq]
      have hcomp : (fun v : Vec 3 => (a0 + ∑ t : Fin 3, c' t • P3'.gateFun t) (x₀ + ι v)) =
          (fun v => a0 (x₀ + ι v)) + c' 0 • (fun v => P3'.gateFun 0 (x₀ + ι v)) +
          c' 1 • (fun v => P3'.gateFun 1 (x₀ + ι v)) + c' 2 • (fun v => P3'.gateFun 2 (x₀ + ι v)) := by
        ext v; simp [Fin.sum_univ_three, add_assoc]
      rw [hcomp]
      exact isAffine_add (isAffine_add (isAffine_add (isAffine_comp_affine x₀ ι ha0)
        (isAffine_smul _ (hgate_aff 0))) (isAffine_smul _ (hgate_aff 1))) (isAffine_smul _ (hgate_aff 2))
    have htr_q : IsQuad (fun v : Vec 3 => det3_rk2_a1 (x₀ + ι v)) := by
      have hcomp_eq : (fun v : Vec 3 => det3_rk2_a1 (x₀ + ι v)) =
          (fun v => Q₀ (x₀ + ι v)) + (fun v => L₃ (x₀ + ι v)) * (fun v => R₃ (x₀ + ι v)) +
          (fun v => L₄ (x₀ + ι v)) * (fun v => R₄ (x₀ + ι v)) := by ext v; rw [hfeq]; rfl
      rw [hcomp_eq]
      exact isQuad_add (isQuad_add (isQuad_of_isAffine (hws_aff _ hQ₀))
        (isAffine_mul_isQuad (hws_aff _ hL₃) (hws_aff _ hR₃)))
        (isAffine_mul_isQuad (hws_aff _ hL₄) (hws_aff _ hR₄))
    have h0 := congr_fun (htr_q ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]) 0
    rw [h3] at h0; exact one_ne_zero h0
  have hw1_zero_out : ∀ j : Fin 8, j ≠ 0 → j ≠ 1 → j ≠ 3 → w1 j = 0 := by
    intro j hj0 hj1 hj3
    rcases zmod2_eq_zero_or_one (w1 j) with hjz | hjo; exact hjz
    exfalso
    have hkill_j : ∀ (p q : Fin 8), p ≠ 0 → q ≠ 0 → p ≠ q → p ≠ 1 → p ≠ 3 → q ≠ 1 → q ≠ 3 →
        j ≠ p → j ≠ q →
        f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1]
          (fun v : Vec 3 => det3_rk2_a1 (cm1 • Pi.single j 1 +
            (v 0 • Pi.single 0 1 + v 1 • Pi.single p 1 + v 2 • Pi.single q 1 +
              (w1 0 * v 0 + w1 p * v 1 + w1 q * v 2) • Pi.single j 1))))) 0 = 1 →
        False := by
      intro p q _ _ _ hp1 hp3 hq1 hq3 _ _ h3
      let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
        { toFun := fun v => v 0 • Pi.single 0 1 + v 1 • Pi.single p 1 + v 2 • Pi.single q 1 +
            (w1 0 * v 0 + w1 p * v 1 + w1 q * v 2) • Pi.single j 1
          map_add' := fun x y => by ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]; split_ifs <;> ring
          map_smul' := fun r x => by ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.single_apply]; split_ifs <;> ring }
      refine haff_slice_kill (cm1 • Pi.single j 1) ι (fun v => ⟨?_, ?_, ?_⟩) h3
      · simp [ι, Ne.symm hj1, Ne.symm hp1, Ne.symm hq1]
      · simp [ι, Ne.symm hj3, Ne.symm hp3, Ne.symm hq3]
      · rw [hw1]; simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_add, dotProduct_smul,
          dotProduct_single, smul_eq_mul, mul_one, hjo]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc _ = 2 * (cm1 + w1 0 * v 0 + w1 p * v 1 + w1 q * v 2) := by ring
          _ = 0 := by rw [h2, zero_mul]
    have h3_eval : ∀ (j' p q : Fin 8),
        ((j' = 2 ∨ j' = 5 ∨ j' = 7) ∧ p = 4 ∧ q = 6) ∨ ((j' = 4 ∨ j' = 6) ∧ p = 2 ∧ q = 5) →
        ∀ (c' a0 ap aq : ZMod 2),
        f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1]
          (fun v : Vec 3 => det3_rk2_a1 (c' • Pi.single j' 1 +
            (v 0 • Pi.single 0 1 + v 1 • Pi.single p 1 + v 2 • Pi.single q 1 +
              (a0 * v 0 + ap * v 1 + aq * v 2) • Pi.single j' 1))))) 0 = 1 := by
      intro j' p q hcases
      rcases hcases with ⟨rfl | rfl | rfl, rfl, rfl⟩ | ⟨rfl | rfl, rfl, rfl⟩
      · decide
      · decide
      · decide
      · decide
      · decide
    fin_cases j
    · exact (hj0 rfl).elim
    · exact (hj1 rfl).elim
    · exact hkill_j 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (h3_eval 2 4 6 (Or.inl ⟨Or.inl rfl, rfl, rfl⟩) cm1 (w1 0) (w1 4) (w1 6))
    · exact (hj3 rfl).elim
    · exact hkill_j 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (h3_eval 4 2 5 (Or.inr ⟨Or.inl rfl, rfl, rfl⟩) cm1 (w1 0) (w1 2) (w1 5))
    · exact hkill_j 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (h3_eval 5 4 6 (Or.inl ⟨Or.inr (Or.inl rfl), rfl, rfl⟩) cm1 (w1 0) (w1 4) (w1 6))
    · exact hkill_j 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (h3_eval 6 2 5 (Or.inr ⟨Or.inr rfl, rfl, rfl⟩) cm1 (w1 0) (w1 2) (w1 5))
    · exact hkill_j 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (h3_eval 7 4 6 (Or.inl ⟨Or.inr (Or.inr rfl), rfl, rfl⟩) cm1 (w1 0) (w1 4) (w1 6))
  have hw2_zero_out : ∀ j : Fin 8, j ≠ 0 → j ≠ 1 → j ≠ 3 → w2 j = 0 := fun j hj0 hj1 hj3 => by
    have h12 := hw12_zero j hj1 hj3
    have h1 := hw1_zero_out j hj0 hj1 hj3
    simpa [Pi.add_apply, h1] using h12
  -- 6. For every `j ∉ {0, 1, 3}`, column `j` of `polarMat D_r2` lies in `span {w1, w2}`!
  have hcol_in_span : ∀ j : Fin 8, j ≠ 0 → j ≠ 1 → j ≠ 3 →
      (polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1)).mulVec (Pi.single j 1) ∈
        Submodule.span (ZMod 2) ({w1, w2} : Set (Vec 8)) := by
    intro j hj0 hj1 hj3
    have hpm_r2 : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) =
        polarMat (m1 * u1) + polarMat (m2 * u2) +
        polarMat ((m1 + m2) * fun x : Vec 8 => x 1 * x 3) +
        polarMat ((m1 + m2) * fun x : Vec 8 => c0a + w0a ⬝ᵥ x) +
        cD 0 • polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) := by
      have hsum : f2Deriv (fin256ToVec r2) det3_rk2_a1 =
          aD + cD 0 • P3'.gateFun 0 + (l1 * r1 + l2 * r2') +
          (m1 + m2) * (fun x : Vec 8 => x 1 * x 3) +
          (m1 + m2) * (fun x : Vec 8 => c0a + w0a ⬝ᵥ x) := by
        rw [hDeq, Fin.sum_univ_three, hc2, show cD 1 = 1 from hγ1, one_smul, one_smul,
          hg1_exp, hg2_exp, hg0_bd_eq]
        ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, hw0a]; ring
      rw [hsum, polarMat_add, polarMat_add, polarMat_add, polarMat_add,
        (isAffine_iff_isQuad_polarMat_zero aD).mp haD |>.2, zero_add,
        polarMat_smul, hpm_g0, polarMat_add, hpm_lr1, hpm_lr2]
      abel
    have hmbd_col : ∀ i : Fin 8, polarMat ((m1 + m2) * fun x : Vec 8 => x 1 * x 3) i j = 0 := by
      intro i
      simp only [polarMat, polarForm, Pi.mul_apply, Pi.add_apply, Pi.zero_apply,
        Pi.single_apply, Ne.symm hj1, Ne.symm hj3, ↓reduceIte, add_zero, hw1, hw2,
        dotProduct_add, dotProduct_zero, dotProduct_single, mul_one]
      by_cases hi1 : i = 1 <;> by_cases hi3 : i = 3
      · subst hi1; exact absurd hi3 (by decide)
      · simp [hi1]
      · simp [hi3]
      · simp [Ne.symm hi1, Ne.symm hi3]
    have h128_col : ∀ i : Fin 8, polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) i j = 0 := by
      intro i; rw [rk2_polarMat_eq_bool]
      have hdec : ∀ (i j : Fin 8), j ≠ 1 → j ≠ 3 → rk2DerivPolarBool 128 i j = false := by decide
      rw [hdec i j hj1 hj3]; rfl
    have haff_pm : ∀ (ca cb : ZMod 2) (wa wb : Vec 8) (i k : Fin 8),
        polarMat ((fun x : Vec 8 => ca + wa ⬝ᵥ x) * (fun x => cb + wb ⬝ᵥ x)) i k =
        wa i * wb k + wa k * wb i := fun ca cb wa wb i k => by
      simp only [polarMat, polarForm, Pi.mul_apply, dotProduct_add, dotProduct_zero,
        dotProduct_single, mul_one, add_zero]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc _ = wa i * wb k + wa k * wb i + 2 * (2 * ca * cb + ca * wb i + ca * wb k + cb * wa i + cb * wa k + wa i * wb i + wa k * wb k) := by ring
        _ = wa i * wb k + wa k * wb i := by rw [h2, zero_mul, add_zero]
    rw [Submodule.mem_span_pair]
    refine ⟨vu1 j + w0a j, vu2 j + w0a j, ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct_single, mul_one, hpm_r2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hmbd_col i, h128_col i, mul_zero, add_zero, Pi.add_apply, Pi.smul_apply]
    have h1 : polarMat (m1 * u1) i j = w1 i * vu1 j := by
      have hm1f : m1 = fun x => cm1 + w1 ⬝ᵥ x := funext hw1
      have hu1f : u1 = fun x => cu1 + vu1 ⬝ᵥ x := funext hvu1
      rw [hm1f, hu1f, haff_pm, hw1_zero_out j hj0 hj1 hj3, zero_mul, add_zero]
    have h2 : polarMat (m2 * u2) i j = w2 i * vu2 j := by
      have hm2f : m2 = fun x => cm2 + w2 ⬝ᵥ x := funext hw2
      have hu2f : u2 = fun x => cu2 + vu2 ⬝ᵥ x := funext hvu2
      rw [hm2f, hu2f, haff_pm, hw2_zero_out j hj0 hj1 hj3, zero_mul, add_zero]
    have h3 : polarMat ((m1 + m2) * fun x : Vec 8 => c0a + w0a ⬝ᵥ x) i j = (w1 i + w2 i) * w0a j := by
      have hmf : m1 + m2 = fun x => (cm1 + cm2) + (w1 + w2) ⬝ᵥ x := funext fun x => by
        simp only [Pi.add_apply, hw1, hw2, add_dotProduct]; ring
      rw [hmf, haff_pm, hw12_zero j hj1 hj3, zero_mul, add_zero]; rfl
    rw [h1, h2, h3]; ring
  -- 7. Finish `r2 = 4` (kill on `ι(b,f,g)`) and `r2 = 48` (kill on `ι(c,d,h)`)!
  rcases hr2 with rfl | rfl
  · have he0_mem : Pi.single (0 : Fin 8) (1 : ZMod 2) ∈ Submodule.span (ZMod 2) ({w1, w2} : Set (Vec 8)) := by
      have hcol := hcol_in_span 5 (by decide) (by decide) (by decide)
      have heq : (polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1)).mulVec (Pi.single 5 1) = Pi.single 0 1 := by
        ext i; simp only [Matrix.mulVec, dotProduct_single, mul_one, rk2_polarMat_eq_bool, Pi.single_apply]
        fin_cases i <;> decide
      rwa [heq] at hcol
    have he3_mem : Pi.single (3 : Fin 8) (1 : ZMod 2) ∈ Submodule.span (ZMod 2) ({w1, w2} : Set (Vec 8)) := by
      have hcol := hcol_in_span 6 (by decide) (by decide) (by decide)
      have heq : (polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1)).mulVec (Pi.single 6 1) = Pi.single 3 1 := by
        ext i; simp only [Matrix.mulVec, dotProduct_single, mul_one, rk2_polarMat_eq_bool, Pi.single_apply]
        fin_cases i <;> decide
      rwa [heq] at hcol
    rw [Submodule.mem_span_pair] at he0_mem he3_mem
    rcases he0_mem with ⟨α1, α2, hα⟩
    rcases he3_mem with ⟨β1, β2, hβ⟩
    have hw12_b : w1 1 = 0 ∧ w2 1 = 0 := by
      have hα0 := congr_fun hα 0; have hα1 := congr_fun hα 1; have hα3 := congr_fun hα 3
      have hβ0 := congr_fun hβ 0; have hβ1 := congr_fun hβ 1; have hβ3 := congr_fun hβ 3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
        show (1 : Fin 8) ≠ 0 by decide, show (3 : Fin 8) ≠ 0 by decide,
        show (0 : Fin 8) ≠ 3 by decide, show (1 : Fin 8) ≠ 3 by decide] at hα0 hα1 hα3 hβ0 hβ1 hβ3
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      have hdet : α1 * β2 + α2 * β1 = 1 := by
        have hmul : (α1 * β2 + α2 * β1) * (w1 0 * w2 3 + w2 0 * w1 3) = 1 := by
          calc (α1 * β2 + α2 * β1) * (w1 0 * w2 3 + w2 0 * w1 3)
              = (α1 * β2 + α2 * β1) * (w1 0 * w2 3 + w2 0 * w1 3) +
                2 * (α1 * β1 * w1 0 * w1 3 + α2 * β2 * w2 0 * w2 3) := by rw [h2, zero_mul, add_zero]
            _ = (α1 * w1 0 + α2 * w2 0) * (β1 * w1 3 + β2 * w2 3) +
                (α1 * w1 3 + α2 * w2 3) * (β1 * w1 0 + β2 * w2 0) := by ring
            _ = 1 := by rw [hα0, hβ3, hα3, hβ0]; ring
        rcases zmod2_eq_zero_or_one (α1 * β2 + α2 * β1) with h0 | h1
        · rw [h0, zero_mul] at hmul; exact absurd hmul zero_ne_one
        · exact h1
      refine ⟨?_, ?_⟩
      · calc w1 1 = (α1 * β2 + α2 * β1) * w1 1 := by rw [hdet, one_mul]
          _ = (α1 * β2 + α2 * β1) * w1 1 + 2 * (α2 * β2 * w2 1) := by rw [h2, zero_mul, add_zero]
          _ = β2 * (α1 * w1 1 + α2 * w2 1) + α2 * (β1 * w1 1 + β2 * w2 1) := by ring
          _ = 0 := by rw [hα1, hβ1]; ring
      · calc w2 1 = (α1 * β2 + α2 * β1) * w2 1 := by rw [hdet, one_mul]
          _ = (α1 * β2 + α2 * β1) * w2 1 + 2 * (α1 * β1 * w1 1) := by rw [h2, zero_mul, add_zero]
          _ = β1 * (α1 * w1 1 + α2 * w2 1) + α1 * (β1 * w1 1 + β2 * w2 1) := by ring
          _ = 0 := by rw [hα1, hβ1]; ring
    let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
      { toFun := fun v => ![0, v 0, 0, 0, v 1, v 2, 0, 0]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    refine rk2_caseA_subspace_contradict P3' ι ?_ Q₀ L₃ R₃ L₄ R₄ hQ₀ hL₃ hR₃ hL₄ hR₄ hfeq (by
      simp [f2Deriv, det3_rk2_a1, ι])
    have hg0_aff : IsAffine (fun v => P3'.gateFun 0 (ι v)) := by
      have heq : (fun v => P3'.gateFun 0 (ι v)) = fun v => aff0 (ι v) := by
        ext v; rw [hg0_bd_eq]; simp [ι]
      rw [heq]; simpa using isAffine_comp_affine 0 ι ⟨c0a, w0a, hw0a⟩
    have hm1c : ∀ v : Vec 3, m1 (ι v) = cm1 := fun v => by
      rw [hw1]; simp only [dotProduct, Fin.sum_univ_eight, ι, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw12_b.1,
        hw1_zero_out 4 (by decide) (by decide) (by decide),
        hw1_zero_out 5 (by decide) (by decide) (by decide), zero_mul, mul_zero, add_zero]
    have hm2c : ∀ v : Vec 3, m2 (ι v) = cm2 := fun v => by
      rw [hw2]; simp only [dotProduct, Fin.sum_univ_eight, ι, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw12_b.2,
        hw2_zero_out 4 (by decide) (by decide) (by decide),
        hw2_zero_out 5 (by decide) (by decide) (by decide), zero_mul, mul_zero, add_zero]
    intro t; fin_cases t
    · exact hg0_aff
    · change IsAffine (fun v => P3'.gateFun 1 (ι v))
      have heq : (fun v => P3'.gateFun 1 (ι v)) = cm1 • ((fun v => P3'.gateFun 0 (ι v)) + fun v => u1 (ι v)) := by
        ext v; rw [hg1_exp, hlr1_m]; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hm1c v]; ring
      rw [heq]; exact isAffine_smul _ (isAffine_add hg0_aff (by simpa using isAffine_comp_affine 0 ι ⟨cu1, vu1, hvu1⟩))
    · change IsAffine (fun v => P3'.gateFun 2 (ι v))
      have heq : (fun v => P3'.gateFun 2 (ι v)) = cm2 • ((fun v => P3'.gateFun 0 (ι v)) + fun v => u2 (ι v)) := by
        ext v; rw [hg2_exp, hlr2_m]; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hm2c v]; ring
      rw [heq]; exact isAffine_smul _ (isAffine_add hg0_aff (by simpa using isAffine_comp_affine 0 ι ⟨cu2, vu2, hvu2⟩))
  · have he0_mem : Pi.single (0 : Fin 8) (1 : ZMod 2) ∈ Submodule.span (ZMod 2) ({w1, w2} : Set (Vec 8)) := by
      have hcol := hcol_in_span 2 (by decide) (by decide) (by decide)
      have heq : (polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1)).mulVec (Pi.single 2 1) = Pi.single 0 1 := by
        ext i; simp only [Matrix.mulVec, dotProduct_single, mul_one, rk2_polarMat_eq_bool, Pi.single_apply]
        fin_cases i <;> decide
      rwa [heq] at hcol
    have he1_mem : Pi.single (1 : Fin 8) (1 : ZMod 2) ∈ Submodule.span (ZMod 2) ({w1, w2} : Set (Vec 8)) := by
      have hcol := hcol_in_span 4 (by decide) (by decide) (by decide)
      have heq : (polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1)).mulVec (Pi.single 4 1) = Pi.single 1 1 := by
        ext i; simp only [Matrix.mulVec, dotProduct_single, mul_one, rk2_polarMat_eq_bool, Pi.single_apply]
        fin_cases i <;> decide
      rwa [heq] at hcol
    rw [Submodule.mem_span_pair] at he0_mem he1_mem
    rcases he0_mem with ⟨α1, α2, hα⟩
    rcases he1_mem with ⟨β1, β2, hβ⟩
    have hw12_d : w1 3 = 0 ∧ w2 3 = 0 := by
      have hα0 := congr_fun hα 0; have hα1 := congr_fun hα 1; have hα3 := congr_fun hα 3
      have hβ0 := congr_fun hβ 0; have hβ1 := congr_fun hβ 1; have hβ3 := congr_fun hβ 3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
        show (1 : Fin 8) ≠ 0 by decide, show (3 : Fin 8) ≠ 0 by decide,
        show (0 : Fin 8) ≠ 1 by decide, show (3 : Fin 8) ≠ 1 by decide] at hα0 hα1 hα3 hβ0 hβ1 hβ3
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      have hdet : α1 * β2 + α2 * β1 = 1 := by
        have hmul : (α1 * β2 + α2 * β1) * (w1 0 * w2 1 + w2 0 * w1 1) = 1 := by
          calc (α1 * β2 + α2 * β1) * (w1 0 * w2 1 + w2 0 * w1 1)
              = (α1 * β2 + α2 * β1) * (w1 0 * w2 1 + w2 0 * w1 1) +
                2 * (α1 * β1 * w1 0 * w1 1 + α2 * β2 * w2 0 * w2 1) := by rw [h2, zero_mul, add_zero]
            _ = (α1 * w1 0 + α2 * w2 0) * (β1 * w1 1 + β2 * w2 1) +
                (α1 * w1 1 + α2 * w2 1) * (β1 * w1 0 + β2 * w2 0) := by ring
            _ = 1 := by rw [hα0, hβ1, hα1, hβ0]; ring
        rcases zmod2_eq_zero_or_one (α1 * β2 + α2 * β1) with h0 | h1
        · rw [h0, zero_mul] at hmul; exact absurd hmul zero_ne_one
        · exact h1
      refine ⟨?_, ?_⟩
      · calc w1 3 = (α1 * β2 + α2 * β1) * w1 3 := by rw [hdet, one_mul]
          _ = (α1 * β2 + α2 * β1) * w1 3 + 2 * (α2 * β2 * w2 3) := by rw [h2, zero_mul, add_zero]
          _ = β2 * (α1 * w1 3 + α2 * w2 3) + α2 * (β1 * w1 3 + β2 * w2 3) := by ring
          _ = 0 := by rw [hα3, hβ3]; ring
      · calc w2 3 = (α1 * β2 + α2 * β1) * w2 3 := by rw [hdet, one_mul]
          _ = (α1 * β2 + α2 * β1) * w2 3 + 2 * (α1 * β1 * w1 3) := by rw [h2, zero_mul, add_zero]
          _ = β1 * (α1 * w1 3 + α2 * w2 3) + α1 * (β1 * w1 3 + β2 * w2 3) := by ring
          _ = 0 := by rw [hα3, hβ3]; ring
    let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
      { toFun := fun v => ![0, 0, v 0, v 1, 0, 0, v 2, 0]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    refine rk2_caseA_subspace_contradict P3' ι ?_ Q₀ L₃ R₃ L₄ R₄ hQ₀ hL₃ hR₃ hL₄ hR₄ hfeq (by
      simp [f2Deriv, det3_rk2_a1, ι])
    have hg0_aff : IsAffine (fun v => P3'.gateFun 0 (ι v)) := by
      have heq : (fun v => P3'.gateFun 0 (ι v)) = fun v => aff0 (ι v) := by
        ext v; rw [hg0_bd_eq]; simp [ι]
      rw [heq]; simpa using isAffine_comp_affine 0 ι ⟨c0a, w0a, hw0a⟩
    have hm1c : ∀ v : Vec 3, m1 (ι v) = cm1 := fun v => by
      rw [hw1]; simp only [dotProduct, Fin.sum_univ_eight, ι, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw12_d.1,
        hw1_zero_out 2 (by decide) (by decide) (by decide),
        hw1_zero_out 6 (by decide) (by decide) (by decide), zero_mul, mul_zero, add_zero]
    have hm2c : ∀ v : Vec 3, m2 (ι v) = cm2 := fun v => by
      rw [hw2]; simp only [dotProduct, Fin.sum_univ_eight, ι, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hw12_d.2,
        hw2_zero_out 2 (by decide) (by decide) (by decide),
        hw2_zero_out 6 (by decide) (by decide) (by decide), zero_mul, mul_zero, add_zero]
    intro t; fin_cases t
    · exact hg0_aff
    · change IsAffine (fun v => P3'.gateFun 1 (ι v))
      have heq : (fun v => P3'.gateFun 1 (ι v)) = cm1 • ((fun v => P3'.gateFun 0 (ι v)) + fun v => u1 (ι v)) := by
        ext v; rw [hg1_exp, hlr1_m]; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hm1c v]; ring
      rw [heq]; exact isAffine_smul _ (isAffine_add hg0_aff (by simpa using isAffine_comp_affine 0 ι ⟨cu1, vu1, hvu1⟩))
    · change IsAffine (fun v => P3'.gateFun 2 (ι v))
      have heq : (fun v => P3'.gateFun 2 (ι v)) = cm2 • ((fun v => P3'.gateFun 0 (ι v)) + fun v => u2 (ι v)) := by
        ext v; rw [hg2_exp, hlr2_m]; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hm2c v]; ring
      rw [heq]; exact isAffine_smul _ (isAffine_add hg0_aff (by simpa using isAffine_comp_affine 0 ι ⟨cu2, vu2, hvu2⟩))

/-- If `Q` is quadratic and every vector in `range (polarMat Q).mulVecLin` pairs with `ι u` as a scalar
multiple of a single linear form `s ⬝ᵥ u`, then `Q ∘ ι` is affine! -/
private lemma alt_pullback_zero_of_range_le_one_func (Q : BFun 8) (hQq : IsQuad Q)
    (ι : Vec 3 →ₗ[ZMod 2] Vec 8) (s : Vec 3)
    (hone : ∀ v ∈ LinearMap.range (polarMat Q).mulVecLin, ∃ c : ZMod 2, ∀ u : Vec 3, ι u ⬝ᵥ v = c * (s ⬝ᵥ u)) :
    IsAffine (fun u : Vec 3 => Q (ι u)) := by
  rw [isAffine_iff_isQuad_polarMat_zero]
  refine ⟨by simpa using isQuad_comp_affine 0 ι hQq, ?_⟩
  let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := polarMat (fun u => Q (ι u))
  have hM_alt : ∀ a : Fin 3, M a a = 0 := fun a => polarForm_self _ _
  have hM_symm : ∀ a b : Fin 3, M a b = M b a := fun a b => polarForm_symm _ _ _
  have hM_eq : ∀ a b : Fin 3, M a b = ι (Pi.single a 1) ⬝ᵥ ((polarMat Q).mulVec (ι (Pi.single b 1))) := fun a b => by
    have hcomp := polarMat_comp_affine 0 ι hQq
    simp only [zero_add] at hcomp
    change polarMat (fun u => Q (ι u)) a b = _
    rw [hcomp]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hc : ∀ b : Fin 3, ∃ cb : ZMod 2, ∀ a : Fin 3, M a b = s a * cb := fun b => by
    rcases hone ((polarMat Q).mulVec (ι (Pi.single b 1))) ⟨ι (Pi.single b 1), rfl⟩ with ⟨cb, hcb⟩
    exact ⟨cb, fun a => by rw [hM_eq a b, hcb (Pi.single a 1), dotProduct_single, mul_one, mul_comm]⟩
  choose c hc using hc
  ext a b
  change M a b = 0
  rcases zmod2_eq_zero_or_one (s a) with hsa | hsa
  · rw [hc b a, hsa, zero_mul]
  · have hca : c a = 0 := by have := hM_alt a; rw [hc a a, hsa, one_mul] at this; exact this
    rw [hM_symm a b, hc a b, hca, mul_zero]

private def rk2R1Iota1 : Vec 3 →ₗ[ZMod 2] Vec 8 where
  toFun v := ![0, v 0, 0, 0, v 1, v 2, 0, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

private def rk2R1Iota2 : Vec 3 →ₗ[ZMod 2] Vec 8 where
  toFun v := ![0, v 0, v 2, 0, v 1, v 2, 0, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

private def rk2R1Iota3 : Vec 3 →ₗ[ZMod 2] Vec 8 where
  toFun v := ![0, v 0, v 1, 0, v 1, v 2, v 2, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

private lemma rk2R1Iota1_d128 : (linMat rk2R1Iota1)ᵀ * polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) * linMat rk2R1Iota1 = 0 := by
  ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, rk2_polarMat_eq_bool, rk2R1Iota1, Matrix.zero_apply]
  fin_cases a <;> fin_cases b <;> decide

private lemma rk2R1Iota1_d1 : (linMat rk2R1Iota1)ᵀ * polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1) * linMat rk2R1Iota1 = 0 := by
  ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, rk2_polarMat_eq_bool, rk2R1Iota1, Matrix.zero_apply]
  fin_cases a <;> fin_cases b <;> decide

private lemma rk2R1Iota1_d3 : f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1] (fun v : Vec 3 => det3_rk2_a1 (rk2R1Iota1 v)))) 0 = 1 := by
  simp [f2Deriv, det3_rk2_a1, rk2R1Iota1]

private lemma rk2R1Iota2_d128 : (linMat rk2R1Iota2)ᵀ * polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) * linMat rk2R1Iota2 = 0 := by
  ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, rk2_polarMat_eq_bool, rk2R1Iota2, Matrix.zero_apply]
  fin_cases a <;> fin_cases b <;> decide

private lemma rk2R1Iota2_d1 : (linMat rk2R1Iota2)ᵀ * polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1) * linMat rk2R1Iota2 = 0 := by
  ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, rk2_polarMat_eq_bool, rk2R1Iota2, Matrix.zero_apply]
  fin_cases a <;> fin_cases b <;> decide

private lemma rk2R1Iota2_d3 : f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1] (fun v : Vec 3 => det3_rk2_a1 (rk2R1Iota2 v)))) 0 = 1 := by
  simp [f2Deriv, det3_rk2_a1, rk2R1Iota2]; decide

private lemma rk2R1Iota3_d128 : (linMat rk2R1Iota3)ᵀ * polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) * linMat rk2R1Iota3 = 0 := by
  ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, rk2_polarMat_eq_bool, rk2R1Iota3, Matrix.zero_apply]
  fin_cases a <;> fin_cases b <;> decide

private lemma rk2R1Iota3_d1 : (linMat rk2R1Iota3)ᵀ * polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1) * linMat rk2R1Iota3 = 0 := by
  ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, rk2_polarMat_eq_bool, rk2R1Iota3, Matrix.zero_apply]
  fin_cases a <;> fin_cases b <;> decide

private lemma rk2R1Iota3_d3 : f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1] (fun v : Vec 3 => det3_rk2_a1 (rk2R1Iota3 v)))) 0 = 1 := by
  simp [f2Deriv, det3_rk2_a1, rk2R1Iota3]; decide

/-- Helper for `det3_rk2_a1` Case A `e_i`-planes, subcase `r2 = 1` (`D_1 + D_128` has rank 6). -/
private lemma rk2_caseA_ei_r1_kill (P3' : MCProgram 8 3)
    (hD128_mem' : f2Deriv (fin256ToVec 128) det3_rk2_a1 ∈ wireSpan P3' 3)
    (hDr2_mem' : f2Deriv (fin256ToVec 1) det3_rk2_a1 ∈ wireSpan P3' 3)
    (Q₀' L₃' R₃' L₄' R₄' : BFun 8)
    (hQ₀' : Q₀' ∈ wireSpan P3' 3) (hL₃' : L₃' ∈ wireSpan P3' 3) (hR₃' : R₃' ∈ wireSpan P3' 3)
    (hL₄' : L₄' ∈ wireSpan P3' 3) (hR₄' : R₄' ∈ wireSpan P3' 3)
    (hfeq' : det3_rk2_a1 = Q₀' + L₃' * R₃' + L₄' * R₄') : False := by
  have hDsum_mem' : f2Deriv (fin256ToVec 1) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1 ∈ wireSpan P3' 3 :=
    Submodule.add_mem _ hDr2_mem' hD128_mem'
  have hDsum_q : IsQuad (f2Deriv (fin256ToVec 1) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) :=
    isQuad_add (isCubic_det3_rk2_a1 _) (isCubic_det3_rk2_a1 _)
  have hrk6 : 6 ≤ quadRank (f2Deriv (fin256ToVec 1) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) := by
    refine matrix_rank_ge_of_submatrix_left_inv _ ![1, 2, 3, 4, 5, 6]
      ![![0,0,1,0,0,0],![0,0,0,0,1,0],![1,0,0,0,0,0],![0,0,0,0,0,1],![0,1,0,0,0,0],![0,0,0,1,0,0]] ?_
    ext a b; simp only [Matrix.one_apply, polarMat_add, Matrix.add_apply, rk2_polarMat_eq_bool]
    revert a b; decide
  have hallq := three_gate_all_quad_of_rk6 P3' hDsum_mem' hDsum_q hrk6
  rcases three_gate_all_quad_span3 P3' hallq.1 hallq.2.1 hallq.2.2 with
    ⟨B₀, B₁, B₂, hB0q, hB1q, hB2q, hr0, hr1, hr2, hsp, _⟩
  have hrk_d1 : 4 ≤ quadRank (f2Deriv (fin256ToVec 1) det3_rk2_a1) := rk2_rep_rank_ge_4 1 (Or.inl rfl)
  rcases hsp _ hD128_mem' with ⟨a0, a1, a2, hpm128⟩
  rcases hsp _ hDr2_mem' with ⟨b0, b1, b2, hpm1⟩
  have hpm_s : polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1 + f2Deriv (fin256ToVec 128) det3_rk2_a1) =
      (b0 + a0) • polarMat B₀ + (b1 + a1) • polarMat B₁ + (b2 + a2) • polarMat B₂ := by
    rw [polarMat_add, hpm1, hpm128]; ext i j; simp; ring
  have hsum1 : b0 + a0 = 1 ∧ b1 + a1 = 1 ∧ b2 + a2 = 1 := by
    have hrk_le : ∀ (x y z : ZMod 2), (x = 0 ∨ y = 0 ∨ z = 0) →
        (x • polarMat B₀ + y • polarMat B₁ + z • polarMat B₂).rank ≤ 4 := by
      intro x y z h0
      have hle0 : (x • polarMat B₀).rank ≤ 2 := by simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le x B₀) hr0
      have hle1 : (y • polarMat B₁).rank ≤ 2 := by simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le y B₁) hr1
      have hle2 : (z • polarMat B₂).rank ≤ 2 := by simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le z B₂) hr2
      rcases h0 with rfl | rfl | rfl <;> simp only [zero_smul, zero_add, add_zero] <;>
        exact le_trans (matrix_rank_add_le _ _) (by omega)
    rcases zmod2_eq_zero_or_one (b0 + a0) with h0 | h0
    · exfalso; have := hrk_le 0 (b1 + a1) (b2 + a2) (Or.inl rfl); unfold quadRank at hrk6; rw [hpm_s, h0] at hrk6; omega
    · rcases zmod2_eq_zero_or_one (b1 + a1) with h1 | h1
      · exfalso; have := hrk_le 1 0 (b2 + a2) (Or.inr (Or.inl rfl)); unfold quadRank at hrk6; rw [hpm_s, h0, h1] at hrk6; omega
      · rcases zmod2_eq_zero_or_one (b2 + a2) with h2 | h2
        · exfalso; have := hrk_le 1 1 0 (Or.inr (Or.inr rfl)); unfold quadRank at hrk6; rw [hpm_s, h0, h1, h2] at hrk6; omega
        · exact ⟨h0, h1, h2⟩
  -- One of `B₀, B₁, B₂` has polarMat = `polarMat D_128`, and the other two sum to `polarMat D_1`!
  have hex_split : ∃ W1 W2 : BFun 8, IsQuad W1 ∧ IsQuad W2 ∧ quadRank W1 ≤ 2 ∧ quadRank W2 ≤ 2 ∧
      polarMat W1 + polarMat W2 = polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1) ∧
      (∀ Q ∈ wireSpan P3' 3, ∃ c0 c1 c2 : ZMod 2,
        polarMat Q = c0 • polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) + c1 • polarMat W1 + c2 • polarMat W2) := by
    have hnot0 : polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) ≠ 0 := by
      intro h0; have h13 := congr_fun (congr_fun h0 1) 3
      rw [rk2_polarMat_eq_bool] at h13; simp only [Matrix.zero_apply] at h13
      have h1 : (1 : ZMod 2) = boolToZ2 (rk2DerivPolarBool 128 1 3) := by decide
      exact one_ne_zero (h1.trans h13)
    have hbad : ∀ (W : BFun 8), quadRank W ≤ 2 → polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1) = polarMat W → False := by
      intro W hW hEq; unfold quadRank at hrk_d1 hW; rw [hEq] at hrk_d1; omega
    have hsolve : ∀ (x y : ZMod 2), y + x = 1 → (x = 0 → y = 1) ∧ (x = 1 → y = 0) := by decide
    rcases zmod2_eq_zero_or_one a0 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a1 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a2 with rfl | rfl
    · exfalso; simp only [zero_smul, add_zero] at hpm128; exact hnot0 hpm128
    · have hb01 : b0 = 1 ∧ b1 = 1 ∧ b2 = 0 :=
        ⟨(hsolve 0 b0 hsum1.1).1 rfl, (hsolve 0 b1 hsum1.2.1).1 rfl, (hsolve 1 b2 hsum1.2.2).2 rfl⟩
      refine ⟨B₀, B₁, hB0q, hB1q, hr0, hr1, by simpa [hb01.1, hb01.2.1, hb01.2.2] using hpm1.symm, fun Q hQ => ?_⟩
      rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
      exact ⟨c2, c0, c1, by rw [hpmQ, hpm128]; simp only [zero_smul, zero_add, one_smul]; abel⟩
    · have hb01 : b0 = 1 ∧ b1 = 0 ∧ b2 = 1 :=
        ⟨(hsolve 0 b0 hsum1.1).1 rfl, (hsolve 1 b1 hsum1.2.1).2 rfl, (hsolve 0 b2 hsum1.2.2).1 rfl⟩
      refine ⟨B₀, B₂, hB0q, hB2q, hr0, hr2, by simpa [hb01.1, hb01.2.1, hb01.2.2] using hpm1.symm, fun Q hQ => ?_⟩
      rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
      exact ⟨c1, c0, c2, by rw [hpmQ, hpm128]; simp only [zero_smul, zero_add, add_zero, one_smul]; abel⟩
    · exfalso; have hb01 : b0 = 1 ∧ b1 = 0 ∧ b2 = 0 :=
        ⟨(hsolve 0 b0 hsum1.1).1 rfl, (hsolve 1 b1 hsum1.2.1).2 rfl, (hsolve 1 b2 hsum1.2.2).2 rfl⟩
      exact hbad B₀ hr0 (by simpa [hb01.1, hb01.2.1, hb01.2.2] using hpm1)
    · have hb01 : b0 = 0 ∧ b1 = 1 ∧ b2 = 1 :=
        ⟨(hsolve 1 b0 hsum1.1).2 rfl, (hsolve 0 b1 hsum1.2.1).1 rfl, (hsolve 0 b2 hsum1.2.2).1 rfl⟩
      refine ⟨B₁, B₂, hB1q, hB2q, hr1, hr2, by simpa [hb01.1, hb01.2.1, hb01.2.2] using hpm1.symm, fun Q hQ => ?_⟩
      rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
      exact ⟨c0, c1, c2, by rw [hpmQ, hpm128]; simp only [zero_smul, add_zero, one_smul]⟩
    · exfalso; have hb01 : b0 = 0 ∧ b1 = 1 ∧ b2 = 0 :=
        ⟨(hsolve 1 b0 hsum1.1).2 rfl, (hsolve 0 b1 hsum1.2.1).1 rfl, (hsolve 1 b2 hsum1.2.2).2 rfl⟩
      exact hbad B₁ hr1 (by simpa [hb01.1, hb01.2.1, hb01.2.2] using hpm1)
    · exfalso; have hb01 : b0 = 0 ∧ b1 = 0 ∧ b2 = 1 :=
        ⟨(hsolve 1 b0 hsum1.1).2 rfl, (hsolve 1 b1 hsum1.2.1).2 rfl, (hsolve 0 b2 hsum1.2.2).1 rfl⟩
      exact hbad B₂ hr2 (by simpa [hb01.1, hb01.2.1, hb01.2.2] using hpm1)
    · exfalso; have hb01 : b0 = 0 ∧ b1 = 0 ∧ b2 = 0 :=
        ⟨(hsolve 1 b0 hsum1.1).2 rfl, (hsolve 1 b1 hsum1.2.1).2 rfl, (hsolve 1 b2 hsum1.2.2).2 rfl⟩
      rw [hb01.1, hb01.2.1, hb01.2.2] at hpm1; simp only [zero_smul, add_zero] at hpm1
      unfold quadRank at hrk_d1; rw [hpm1, Matrix.rank_zero] at hrk_d1; omega
  rcases hex_split with ⟨W1, W2, hW1q, hW2q, hW1r, hW2r, hW12_eq, hsp'⟩
  have hW1_range := (range_le_of_rank_add_ge_four (polarMat W1) (polarMat W2) hW1r hW2r (by rw [hW12_eq]; exact hrk_d1)).1
  rw [hW12_eq] at hW1_range
  have hW1_zero_out : ∀ i : Fin 8, (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 7) → ∀ j : Fin 8, polarMat W1 i j = 0 := by
    intro i hi j
    have hv : (polarMat W1).mulVecLin (Pi.single j 1) ∈ LinearMap.range (polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1)).mulVecLin :=
      hW1_range ⟨Pi.single j 1, rfl⟩
    rcases hv with ⟨x, hx⟩
    have hent : polarMat W1 i j = ((polarMat W1).mulVecLin (Pi.single j 1)) i := by
      simp [Matrix.mulVec_single]
    rw [hent, ← hx]; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
    have hdec : ∀ (i : Fin 8), (i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 7) → ∀ k : Fin 8, rk2DerivPolarBool 1 i k = false := by decide
    exact Finset.sum_eq_zero fun k _ => by rw [hdec i hi k]; simp [boolToZ2]
  -- 5-line ZMod 2 pf4 contradiction on `{2, 4, 5, 6}`!
  have hpf1 : pf4 (polarMat W1) 2 4 5 6 = 0 := by
    by_contra hne
    have h1 : pf4 (polarMat W1) 2 4 5 6 = 1 := (zmod2_eq_zero_or_one _).resolve_left hne
    have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat W1) (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 2 4 5 6 h1
    unfold quadRank at hW1r; omega
  have hpf2 : pf4 (polarMat W2) 2 4 5 6 = 0 := by
    by_contra hne
    have h1 : pf4 (polarMat W2) 2 4 5 6 = 1 := (zmod2_eq_zero_or_one _).resolve_left hne
    have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat W2) (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 2 4 5 6 h1
    unfold quadRank at hW2r; omega
  have hW2_eq : ∀ i j : Fin 8, polarMat W2 i j = polarMat W1 i j + polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1) i j := fun i j => by
    have h := congr_fun (congr_fun hW12_eq i) j; simp only [Matrix.add_apply] at h
    calc polarMat W2 i j = polarMat W1 i j + (polarMat W1 i j + polarMat W2 i j) := by
          rw [← add_assoc, zmod2_add_self, zero_add]
      _ = polarMat W1 i j + polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1) i j := by rw [h]
  have h3_zero : polarMat W1 4 5 = 0 ∨ polarMat W1 2 4 + polarMat W1 4 5 = 0 ∨
      polarMat W1 2 5 + polarMat W1 2 6 + polarMat W1 4 5 + polarMat W1 4 6 = 0 := by
    simp only [pf4, hW2_eq, rk2_polarMat_eq_bool] at hpf1 hpf2
    have hD : boolToZ2 (rk2DerivPolarBool 1 2 4) = 0 ∧ boolToZ2 (rk2DerivPolarBool 1 5 6) = 0 ∧
        boolToZ2 (rk2DerivPolarBool 1 2 5) = 1 ∧ boolToZ2 (rk2DerivPolarBool 1 4 6) = 1 ∧
        boolToZ2 (rk2DerivPolarBool 1 2 6) = 0 ∧ boolToZ2 (rk2DerivPolarBool 1 4 5) = 0 := by decide
    rw [hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2] at hpf2
    simp only [add_zero] at hpf2
    by_contra hnot; push Not at hnot
    have hd1 : polarMat W1 4 5 = 1 := (zmod2_eq_zero_or_one _).resolve_left hnot.1
    have ha1 : polarMat W1 2 4 + polarMat W1 4 5 = 1 := (zmod2_eq_zero_or_one _).resolve_left hnot.2.1
    have hz1 : polarMat W1 2 5 + polarMat W1 2 6 + polarMat W1 4 5 + polarMat W1 4 6 = 1 :=
      (zmod2_eq_zero_or_one _).resolve_left hnot.2.2
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    have hbe : polarMat W1 2 5 + polarMat W1 4 6 = 1 := by
      have hdiff : (polarMat W1 2 4 * polarMat W1 5 6 + polarMat W1 2 5 * polarMat W1 4 6 + polarMat W1 2 6 * polarMat W1 4 5) +
          (polarMat W1 2 4 * polarMat W1 5 6 + (polarMat W1 2 5 + 1) * (polarMat W1 4 6 + 1) + polarMat W1 2 6 * polarMat W1 4 5) = 0 := by
        rw [hpf1, hpf2, add_zero]
      have hcalc : (polarMat W1 2 4 * polarMat W1 5 6 + polarMat W1 2 5 * polarMat W1 4 6 + polarMat W1 2 6 * polarMat W1 4 5) +
          (polarMat W1 2 4 * polarMat W1 5 6 + (polarMat W1 2 5 + 1) * (polarMat W1 4 6 + 1) + polarMat W1 2 6 * polarMat W1 4 5) =
          polarMat W1 2 5 + polarMat W1 4 6 + 1 := by
        calc _ = polarMat W1 2 5 + polarMat W1 4 6 + 1 +
              2 * (polarMat W1 2 4 * polarMat W1 5 6 + polarMat W1 2 5 * polarMat W1 4 6 + polarMat W1 2 6 * polarMat W1 4 5) := by ring
          _ = _ := by rw [h2, zero_mul, add_zero]
      rw [hcalc] at hdiff
      calc polarMat W1 2 5 + polarMat W1 4 6 = (polarMat W1 2 5 + polarMat W1 4 6 + 1) + 1 := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = 1 := by rw [hdiff, zero_add]
    have ha0 : polarMat W1 2 4 = 0 := by
      calc polarMat W1 2 4 = (polarMat W1 2 4 + polarMat W1 4 5) + polarMat W1 4 5 := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = 1 + 1 := by rw [ha1, hd1]
        _ = 0 := zmod2_add_self _
    have hc1 : polarMat W1 2 6 = 1 := by
      have hsum : polarMat W1 2 6 + (polarMat W1 2 5 + polarMat W1 4 6) + polarMat W1 4 5 = 1 := by
        calc polarMat W1 2 6 + (polarMat W1 2 5 + polarMat W1 4 6) + polarMat W1 4 5
            = polarMat W1 2 5 + polarMat W1 2 6 + polarMat W1 4 5 + polarMat W1 4 6 := by ring
          _ = 1 := hz1
      rw [hbe, hd1] at hsum; simpa [add_assoc, zmod2_add_self] using hsum
    have he_eq : polarMat W1 4 6 = polarMat W1 2 5 + 1 := by
      calc polarMat W1 4 6 = (polarMat W1 2 5 + polarMat W1 4 6) + polarMat W1 2 5 := by
            rw [add_comm (polarMat W1 2 5), add_assoc, zmod2_add_self, add_zero]
        _ = polarMat W1 2 5 + 1 := by rw [hbe, add_comm]
    rw [ha0, hd1, hc1, he_eq] at hpf1
    have hsq : polarMat W1 2 5 * (polarMat W1 2 5 + 1) = 0 := by
      calc polarMat W1 2 5 * (polarMat W1 2 5 + 1) = polarMat W1 2 5 * polarMat W1 2 5 + polarMat W1 2 5 := by ring
        _ = 0 := by rw [zmod2_mul_self, zmod2_add_self]
    rw [zero_mul, zero_add, hsq, zero_add, mul_one] at hpf1
    exact one_ne_zero hpf1
  -- Helper: prove `IsAffine (g ∘ ι)` from vanishing of `(linMat ι)ᵀ * M * linMat ι` on `D_128, W1, D_1`!
  have hkill_of_van : ∀ (ι : Vec 3 →ₗ[ZMod 2] Vec 8),
      (linMat ι)ᵀ * polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) * linMat ι = 0 →
      (linMat ι)ᵀ * polarMat W1 * linMat ι = 0 →
      (linMat ι)ᵀ * polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1) * linMat ι = 0 →
      f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1] (fun v : Vec 3 => det3_rk2_a1 (ι v)))) 0 = 1 →
      False := by
    intro ι h128v hW1v h1v h3
    refine rk2_caseA_subspace_contradict P3' ι (fun t => ?_) Q₀' L₃' R₃' L₄' R₄' hQ₀' hL₃' hR₃' hL₄' hR₄' hfeq' h3
    have hgtq : IsQuad (P3'.gateFun t) := by fin_cases t <;> [exact hallq.1; exact hallq.2.1; exact hallq.2.2]
    rw [isAffine_iff_isQuad_polarMat_zero]
    refine ⟨by simpa using isQuad_comp_affine 0 ι hgtq, ?_⟩
    have hcomp := polarMat_comp_affine 0 ι hgtq; simp only [zero_add] at hcomp; rw [hcomp]
    rcases hsp' _ (wireSpan_mono P3' (by omega) (gateFun_mem_wireSpan_succ P3' t)) with ⟨c0, c1, c2, hpmt⟩
    have hW2v : (linMat ι)ᵀ * polarMat W2 * linMat ι = 0 := by
      have hsum : polarMat W2 = polarMat W1 + polarMat (f2Deriv (fin256ToVec 1) det3_rk2_a1) := by
        ext i j; exact hW2_eq i j
      rw [hsum, Matrix.mul_add, Matrix.add_mul, hW1v, h1v, add_zero]
    rw [hpmt, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      h128v, hW1v, hW2v]; simp
  have hW1_sym : ∀ i j : Fin 8, polarMat W1 i j = polarMat W1 j i := fun i j => polarForm_symm _ _ _
  have hW1_diag : ∀ i : Fin 8, polarMat W1 i i = 0 := fun i => polarForm_self _ _
  rcases h3_zero with hx0 | hy0 | hz0
  · refine hkill_of_van rk2R1Iota1 rk2R1Iota1_d128 ?_ rk2R1Iota1_d1 rk2R1Iota1_d3
    ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, rk2R1Iota1, Matrix.zero_apply, Fin.sum_univ_eight]
    fin_cases a <;> fin_cases b <;>
      simp [hW1_zero_out 1 (by simp), hW1_sym _ 1, hW1_diag, hx0, hW1_sym 5 4]
  · refine hkill_of_van rk2R1Iota2 rk2R1Iota2_d128 ?_ rk2R1Iota2_d1 rk2R1Iota2_d3
    ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, rk2R1Iota2, Matrix.zero_apply, Fin.sum_univ_eight]
    fin_cases a <;> fin_cases b <;>
      simp [hW1_zero_out 1 (by simp), hW1_sym _ 1, hW1_diag, hW1_sym 4 2, hW1_sym 5 4, hW1_sym 5 2,
        zmod2_add_self, hy0]
  · refine hkill_of_van rk2R1Iota3 rk2R1Iota3_d128 ?_ rk2R1Iota3_d1 rk2R1Iota3_d3
    ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, rk2R1Iota3, Matrix.zero_apply, Fin.sum_univ_eight]
    fin_cases a <;> fin_cases b <;>
      simp [hW1_zero_out 1 (by simp), hW1_sym _ 1, hW1_diag, hW1_sym 4 2, hW1_sym 5 2, hW1_sym 6 2,
        hW1_sym 5 4, hW1_sym 6 4, hW1_sym 6 5, zmod2_add_self]
    · calc polarMat W1 2 5 + polarMat W1 4 5 + (polarMat W1 2 6 + polarMat W1 4 6)
          = polarMat W1 2 5 + polarMat W1 2 6 + polarMat W1 4 5 + polarMat W1 4 6 := by ring
        _ = 0 := hz0
    · calc polarMat W1 2 5 + polarMat W1 2 6 + (polarMat W1 4 5 + polarMat W1 4 6)
          = polarMat W1 2 5 + polarMat W1 2 6 + polarMat W1 4 5 + polarMat W1 4 6 := by ring
        _ = 0 := hz0

/-- Helper for `det3_rk2_a1` Case A `e_i`-planes, all-quadratic subcases `r2 ∈ {4, 48}`. -/
private lemma rk2_caseA_ei_448_allq_kill (P3' : MCProgram 8 3) (r2 : Fin 256) (hr2_448 : r2 = 4 ∨ r2 = 48)
    (hall : IsQuad (P3'.gateFun 1) ∧ IsQuad (P3'.gateFun 2))
    (hD128_mem' : f2Deriv (fin256ToVec 128) det3_rk2_a1 ∈ wireSpan P3' 3)
    (hDr2_mem' : f2Deriv (fin256ToVec r2) det3_rk2_a1 ∈ wireSpan P3' 3)
    (Q₀' L₃' R₃' L₄' R₄' : BFun 8)
    (hQ₀' : Q₀' ∈ wireSpan P3' 3) (hL₃' : L₃' ∈ wireSpan P3' 3) (hR₃' : R₃' ∈ wireSpan P3' 3)
    (hL₄' : L₄' ∈ wireSpan P3' 3) (hR₄' : R₄' ∈ wireSpan P3' 3)
    (hfeq' : det3_rk2_a1 = Q₀' + L₃' * R₃' + L₄' * R₄') : False := by
  have hg0q : IsQuad (P3'.gateFun 0) :=
    (P3'.gateFun_eq_mul 0) ▸ isAffine_mul_isQuad (wireSpan_zero_isAffine P3' _ (gateLhs_mem_wireSpan P3' 0))
      (wireSpan_zero_isAffine P3' _ (gateRhs_mem_wireSpan P3' 0))
  rcases three_gate_all_quad_span3 P3' hg0q hall.1 hall.2 with
    ⟨B₀, B₁, B₂, hB0q, hB1q, hB2q, hr0, hr1, hr2, hsp, _⟩
  have hrk_r2 : 4 ≤ quadRank (f2Deriv (fin256ToVec r2) det3_rk2_a1) := by
    rcases hr2_448 with rfl | rfl
    · exact rk2_rep_rank_ge_4 4 (Or.inr (Or.inr (Or.inl rfl)))
    · exact rk2_rep_rank_ge_4 48 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hrk_sum : 4 ≤ (polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) +
      polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).rank := by
    have hpf : ∀ (a : Fin 256) (i j k l : Fin 8),
        (xor (xor (and (xor (rk2DerivPolarBool a i j) (rk2DerivPolarBool 128 i j))
                       (xor (rk2DerivPolarBool a k l) (rk2DerivPolarBool 128 k l)))
                  (and (xor (rk2DerivPolarBool a i k) (rk2DerivPolarBool 128 i k))
                       (xor (rk2DerivPolarBool a j l) (rk2DerivPolarBool 128 j l))))
             (and (xor (rk2DerivPolarBool a i l) (rk2DerivPolarBool 128 i l))
                  (xor (rk2DerivPolarBool a j k) (rk2DerivPolarBool 128 j k))) = true) →
        4 ≤ (polarMat (f2Deriv (fin256ToVec a) det3_rk2_a1) +
             polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).rank := by
      intro a i j k l hdec
      refine pf4_eq_one_imp_rank_ge_4 _
        (fun t => by simp [Matrix.add_apply, polarMat, polarForm_self])
        (fun t s => by simp [Matrix.add_apply, polarMat, polarForm_symm]) i j k l ?_
      simp only [pf4, Matrix.add_apply, rk2_polarMat_eq_bool, ← boolToZ2_xor, ← boolToZ2_and, hdec]; rfl
    rcases hr2_448 with rfl | rfl
    · exact hpf 4 0 3 5 6 (by decide)
    · exact hpf 48 0 1 2 4 (by decide)
  -- Show there exist `W1, W2` (rk ≤ 2) with `W1 + W2 = D_r2` OR `W1 + W2 = D_r2 + D_128`,
  -- AND `{D_128, W1, W2}` span `polarMat` of `wireSpan P3' 3`!
  rcases hsp _ hD128_mem' with ⟨a0, a1, a2, hpm128⟩
  rcases hsp _ hDr2_mem' with ⟨b0, b1, b2, hpmr2⟩
  have hnot0_128 : polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) ≠ 0 := by
    intro h0; have h13 := congr_fun (congr_fun h0 1) 3
    rw [rk2_polarMat_eq_bool] at h13; simp only [Matrix.zero_apply] at h13
    have h1 : (1 : ZMod 2) = boolToZ2 (rk2DerivPolarBool 128 1 3) := by decide
    exact one_ne_zero (h1.trans h13)
  have hbad_r2 : ∀ W : BFun 8, quadRank W ≤ 2 → polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) = polarMat W → False := by
    intro W hW hEq; unfold quadRank at hrk_r2 hW; rw [hEq] at hrk_r2; omega
  have hbad_sum : ∀ W : BFun 8, quadRank W ≤ 2 →
      polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) = polarMat W → False := by
    intro W hW hEq; unfold quadRank at hW; rw [hEq] at hrk_sum; omega
  have hsplit : ∃ (useSum : Bool) (W1 W2 : BFun 8), IsQuad W1 ∧ IsQuad W2 ∧ quadRank W1 ≤ 2 ∧ quadRank W2 ≤ 2 ∧
      polarMat W1 + polarMat W2 = (if useSum then polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) +
        polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) else polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1)) ∧
      (∀ Q ∈ wireSpan P3' 3, ∃ c0 c1 c2 : ZMod 2,
        polarMat Q = c0 • polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) + c1 • polarMat W1 + c2 • polarMat W2) := by
    have hpm_s : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) =
        (b0 + a0) • polarMat B₀ + (b1 + a1) • polarMat B₁ + (b2 + a2) • polarMat B₂ := by
      rw [hpmr2, hpm128]; ext i j; simp; ring
    have hbad0 : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) ≠ 0 := by
      intro h0; unfold quadRank at hrk_r2; rw [h0, Matrix.rank_zero] at hrk_r2; omega
    have hbad0s : polarMat (f2Deriv (fin256ToVec r2) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) ≠ 0 := by
      intro h0; rw [h0, Matrix.rank_zero] at hrk_sum; omega
    rcases zmod2_eq_zero_or_one a0 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a1 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a2 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b0 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b1 with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b2 with rfl | rfl
    all_goals
      try (simp only [zero_smul, zero_add, add_zero, one_smul] at hpm128; exact (hnot0_128 hpm128).elim)
      try (simp only [zero_smul, zero_add, add_zero, one_smul] at hpmr2; exact (hbad0 hpmr2).elim)
      try (simp only [zero_smul, zero_add, add_zero, one_smul, zmod2_add_self] at hpm_s; exact (hbad0s hpm_s).elim)
      try (simp only [zero_smul, zero_add, add_zero, one_smul] at hpmr2; exact (hbad_r2 B₀ hr0 hpmr2).elim)
      try (simp only [zero_smul, zero_add, add_zero, one_smul] at hpmr2; exact (hbad_r2 B₁ hr1 hpmr2).elim)
      try (simp only [zero_smul, zero_add, add_zero, one_smul] at hpmr2; exact (hbad_r2 B₂ hr2 hpmr2).elim)
      try (simp only [zero_smul, zero_add, add_zero, one_smul, zmod2_add_self] at hpm_s; exact (hbad_sum B₀ hr0 hpm_s).elim)
      try (simp only [zero_smul, zero_add, add_zero, one_smul, zmod2_add_self] at hpm_s; exact (hbad_sum B₁ hr1 hpm_s).elim)
      try (simp only [zero_smul, zero_add, add_zero, one_smul, zmod2_add_self] at hpm_s; exact (hbad_sum B₂ hr2 hpm_s).elim)
    · -- a=(0,0,1), b=(1,1,0) -> W1=B₀, W2=B₁, useSum=false
      refine ⟨false, B₀, B₁, hB0q, hB1q, hr0, hr1, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
      rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
      exact ⟨c2, c0, c1, by rw [hpmQ, hpm128]; simp only [zero_smul, zero_add, one_smul]; abel⟩
    · -- a=(0,0,1), b=(1,1,1) -> W1=B₀, W2=B₁, useSum=true
      refine ⟨true, B₀, B₁, hB0q, hB1q, hr0, hr1, by simpa [zmod2_add_self] using hpm_s.symm, fun Q hQ => ?_⟩
      rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
      exact ⟨c2, c0, c1, by rw [hpmQ, hpm128]; simp only [zero_smul, zero_add, one_smul]; abel⟩
    · -- a=(0,1,0), b=(1,0,1) -> W1=B₀, W2=B₂, useSum=false
      refine ⟨false, B₀, B₂, hB0q, hB2q, hr0, hr2, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
      rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
      exact ⟨c1, c0, c2, by rw [hpmQ, hpm128]; simp only [zero_smul, zero_add, add_zero, one_smul]; abel⟩
    · -- a=(0,1,0), b=(1,1,1) -> W1=B₀, W2=B₂, useSum=true
      refine ⟨true, B₀, B₂, hB0q, hB2q, hr0, hr2, by simpa [zmod2_add_self] using hpm_s.symm, fun Q hQ => ?_⟩
      rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
      exact ⟨c1, c0, c2, by rw [hpmQ, hpm128]; simp only [zero_smul, zero_add, add_zero, one_smul]; abel⟩
    · -- a=(0,1,1), b=(1,0,1) -> D_128=B₁+B₂, D_r2=B₀+B₂ -> useSum=false, W1=B₀, W2=B₂
      refine ⟨false, B₀, B₂, hB0q, hB2q, hr0, hr2, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
      rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
      refine ⟨c1, c0, c1 + c2, ?_⟩
      rw [hpmQ, hpm128]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, zero_add, one_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j
          = c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j +
            2 * (c1 * polarMat B₂ i j) := by rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    · -- a=(0,1,1), b=(1,1,0) -> D_128=B₁+B₂, D_r2=B₀+B₁ -> useSum=false, W1=B₀, W2=B₁
      refine ⟨false, B₀, B₁, hB0q, hB1q, hr0, hr1, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
      rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
      refine ⟨c2, c0, c1 + c2, ?_⟩
      rw [hpmQ, hpm128]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, zero_add, one_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j
          = c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j +
            2 * (c2 * polarMat B₁ i j) := by rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    · -- a=(1,0,0), b=(0,1,1) -> W1=B₁, W2=B₂, useSum=false
      refine ⟨false, B₁, B₂, hB1q, hB2q, hr1, hr2, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
      rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
      exact ⟨c0, c1, c2, by rw [hpmQ, hpm128]; simp only [zero_smul, add_zero, one_smul]⟩
    · -- a=(1,0,0), b=(1,1,1) -> W1=B₁, W2=B₂, useSum=true
      refine ⟨true, B₁, B₂, hB1q, hB2q, hr1, hr2, by simpa [zmod2_add_self] using hpm_s.symm, fun Q hQ => ?_⟩
      rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
      exact ⟨c0, c1, c2, by rw [hpmQ, hpm128]; simp only [zero_smul, add_zero, one_smul]⟩
    · -- a=(1,0,1), b=(0,1,1) -> W1=B₁, W2=B₂, useSum=false
      refine ⟨false, B₁, B₂, hB1q, hB2q, hr1, hr2, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
      rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
      refine ⟨c0, c1, c0 + c2, ?_⟩
      rw [hpmQ, hpm128]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j
          = c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j +
            2 * (c0 * polarMat B₂ i j) := by rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    · -- a=(1,0,1), b=(1,1,0) -> W1=B₀, W2=B₁, useSum=false
      refine ⟨false, B₀, B₁, hB0q, hB1q, hr0, hr1, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
      rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
      refine ⟨c2, c0 + c2, c1, ?_⟩
      rw [hpmQ, hpm128]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j
          = c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j +
            2 * (c2 * polarMat B₀ i j) := by rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    · -- a=(1,1,0), b=(0,1,1) -> W1=B₁, W2=B₂, useSum=false
      refine ⟨false, B₁, B₂, hB1q, hB2q, hr1, hr2, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
      rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
      refine ⟨c0, c0 + c1, c2, ?_⟩
      rw [hpmQ, hpm128]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j
          = c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j +
            2 * (c0 * polarMat B₁ i j) := by rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    · -- a=(1,1,0), b=(1,0,1) -> W1=B₀, W2=B₂, useSum=false
      refine ⟨false, B₀, B₂, hB0q, hB2q, hr0, hr2, by simpa using hpmr2.symm, fun Q hQ => ?_⟩
      rcases hsp Q hQ with ⟨c0, c1, c2, hpmQ⟩
      refine ⟨c1, c0 + c1, c2, ?_⟩
      rw [hpmQ, hpm128]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j
          = c0 * polarMat B₀ i j + c1 * polarMat B₁ i j + c2 * polarMat B₂ i j +
            2 * (c1 * polarMat B₀ i j) := by rw [h2, zero_mul, add_zero]
        _ = _ := by ring
  rcases hsplit with ⟨useSum, W1, W2, hW1q, hW2q, hW1r, hW2r, hW12_eq, hsp'⟩
  have hge4_targ : 4 ≤ (polarMat W1 + polarMat W2).rank := by
    rw [hW12_eq]; cases useSum
    · exact hrk_r2
    · exact hrk_sum
  have hW_ranges := range_le_of_rank_add_ge_four (polarMat W1) (polarMat W2) hW1r hW2r hge4_targ
  -- Universal finisher for all 4 `(r2, useSum)` combinations via `alt_pullback_zero_of_range_le_one_func`!
  have hfinish : ∀ (ι : Vec 3 →ₗ[ZMod 2] Vec 8) (s : Vec 3),
      (linMat ι)ᵀ * polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) * linMat ι = 0 →
      (∀ v ∈ LinearMap.range (polarMat W1 + polarMat W2).mulVecLin, ∃ c : ZMod 2, ∀ u : Vec 3, ι u ⬝ᵥ v = c * (s ⬝ᵥ u)) →
      f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1] (fun v : Vec 3 => det3_rk2_a1 (ι v)))) 0 = 1 →
      False := by
    intro ι s h128v hone h3
    have hW1_aff := alt_pullback_zero_of_range_le_one_func W1 hW1q ι s (fun v hv => hone v (hW_ranges.1 hv))
    have hW2_aff := alt_pullback_zero_of_range_le_one_func W2 hW2q ι s (fun v hv => hone v (hW_ranges.2 hv))
    have hW1v : (linMat ι)ᵀ * polarMat W1 * linMat ι = 0 := by
      have h1 := ((isAffine_iff_isQuad_polarMat_zero _).mp hW1_aff).2
      have h2 := polarMat_comp_affine 0 ι hW1q; simp only [zero_add] at h2; rwa [h2] at h1
    have hW2v : (linMat ι)ᵀ * polarMat W2 * linMat ι = 0 := by
      have h1 := ((isAffine_iff_isQuad_polarMat_zero _).mp hW2_aff).2
      have h2 := polarMat_comp_affine 0 ι hW2q; simp only [zero_add] at h2; rwa [h2] at h1
    refine rk2_caseA_subspace_contradict P3' ι (fun t => ?_) Q₀' L₃' R₃' L₄' R₄' hQ₀' hL₃' hR₃' hL₄' hR₄' hfeq' h3
    have hgtq : IsQuad (P3'.gateFun t) := by fin_cases t <;> [exact hg0q; exact hall.1; exact hall.2]
    rw [isAffine_iff_isQuad_polarMat_zero]
    refine ⟨by simpa using isQuad_comp_affine 0 ι hgtq, ?_⟩
    have hcomp := polarMat_comp_affine 0 ι hgtq; simp only [zero_add] at hcomp; rw [hcomp]
    rcases hsp' _ (wireSpan_mono P3' (by omega) (gateFun_mem_wireSpan_succ P3' t)) with ⟨c0, c1, c2, hpmt⟩
    rw [hpmt, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      h128v, hW1v, hW2v]; simp
  rcases hr2_448 with rfl | rfl <;> cases useSum
  · -- (r2 = 4, useSum = false): `ι(b,f,g) = ![0,b,0,0,f,g,0,0]`, `s = ![0,0,1]`
    let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
      { toFun := fun v => ![0, v 0, 0, 0, v 1, v 2, 0, 0]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    refine hfinish ι ![0, 0, 1] (by ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat,
        rk2_polarMat_eq_bool, ι, Matrix.zero_apply]; fin_cases a <;> fin_cases b <;> decide)
      (fun v hv => ?_) (by simp [f2Deriv, det3_rk2_a1, ι])
    simp only [hW12_eq, Bool.false_eq_true, ↓reduceIte] at hv; rcases hv with ⟨x, rfl⟩
    let wv : Vec 8 := (polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1)).mulVecLin x
    refine ⟨wv 5, fun u => ?_⟩
    have hv14 : wv 1 = 0 ∧ wv 4 = 0 := by
      have hd : ∀ i : Fin 8, (i = 1 ∨ i = 4) → ∀ j : Fin 8, rk2DerivPolarBool 4 i j = false := by decide
      refine ⟨?_, ?_⟩
      · simp only [wv, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        exact Finset.sum_eq_zero fun j _ => by rw [hd _ (by simp) j]; simp [boolToZ2]
      · simp only [wv, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
        exact Finset.sum_eq_zero fun j _ => by rw [hd _ (by simp) j]; simp [boolToZ2]
    change ι u ⬝ᵥ wv = wv 5 * ![0, 0, 1] ⬝ᵥ u
    simp [dotProduct, Fin.sum_univ_eight, Fin.sum_univ_three, ι, hv14.1, hv14.2, mul_comm]
  · -- (r2 = 4, useSum = true): `ι(b,f,g) = ![0,b,0,0,f,g,b,0]`, `s = ![0,0,1]`
    let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
      { toFun := fun v => ![0, v 0, 0, 0, v 1, v 2, v 0, 0]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    refine hfinish ι ![0, 0, 1] (by ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat,
        rk2_polarMat_eq_bool, ι, Matrix.zero_apply]; fin_cases a <;> fin_cases b <;> decide)
      (fun v hv => ?_) (by simp [f2Deriv, det3_rk2_a1, ι])
    simp only [hW12_eq, ↓reduceIte] at hv; rcases hv with ⟨x, rfl⟩
    let wv : Vec 8 := (polarMat (f2Deriv (fin256ToVec 4) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x
    refine ⟨wv 5, fun u => ?_⟩
    have hv16 : wv 1 = wv 6 := by
      simp only [wv, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, rk2_polarMat_eq_bool]
      have hd : ∀ j : Fin 8, xor (rk2DerivPolarBool 4 1 j) (rk2DerivPolarBool 128 1 j) =
          xor (rk2DerivPolarBool 4 6 j) (rk2DerivPolarBool 128 6 j) := by decide
      exact Finset.sum_congr rfl fun j _ => by simp only [← boolToZ2_xor, hd j]
    have hv4 : wv 4 = 0 := by
      simp only [wv, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, rk2_polarMat_eq_bool]
      have hd : ∀ j : Fin 8, xor (rk2DerivPolarBool 4 4 j) (rk2DerivPolarBool 128 4 j) = false := by decide
      exact Finset.sum_eq_zero fun j _ => by simp only [← boolToZ2_xor, hd j]; simp [boolToZ2]
    change ι u ⬝ᵥ wv = wv 5 * ![0, 0, 1] ⬝ᵥ u
    simp [dotProduct, Fin.sum_univ_eight, Fin.sum_univ_three, ι, hv4, hv16]
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc _ = wv 5 * u 2 + 2 * (u 0 * wv 6) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  · -- (r2 = 48, useSum = false): `ι(c,d,h) = ![0,0,c,d,0,0,h,0]`, `s = ![1,0,1]`
    let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
      { toFun := fun v => ![0, 0, v 0, v 1, 0, 0, v 2, 0]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    refine hfinish ι ![1, 0, 1] (by ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat,
        rk2_polarMat_eq_bool, ι, Matrix.zero_apply]; fin_cases a <;> fin_cases b <;> decide)
      (fun v hv => ?_) (by simp [f2Deriv, det3_rk2_a1, ι])
    simp only [hW12_eq, Bool.false_eq_true, ↓reduceIte] at hv; rcases hv with ⟨x, rfl⟩
    let wv : Vec 8 := (polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1)).mulVecLin x
    refine ⟨wv 2, fun u => ?_⟩
    have hv3 : wv 3 = 0 := by
      simp only [wv, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
      have hd : ∀ j : Fin 8, rk2DerivPolarBool 48 3 j = false := by decide
      exact Finset.sum_eq_zero fun j _ => by rw [hd j]; simp [boolToZ2]
    have hv26 : wv 6 = wv 2 := by
      simp only [wv, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, rk2_polarMat_eq_bool]
      have hd : ∀ j : Fin 8, rk2DerivPolarBool 48 6 j = rk2DerivPolarBool 48 2 j := by decide
      exact Finset.sum_congr rfl fun j _ => by rw [hd j]
    change ι u ⬝ᵥ wv = wv 2 * ![1, 0, 1] ⬝ᵥ u
    simp [dotProduct, Fin.sum_univ_eight, Fin.sum_univ_three, ι, hv3, hv26]; ring
  · -- (r2 = 48, useSum = true): `ι(c,d,h) = ![0,0,c,d,d,0,h,0]`, `s = ![1,0,1]`
    let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
      { toFun := fun v => ![0, 0, v 0, v 1, v 1, 0, v 2, 0]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    refine hfinish ι ![1, 0, 1] (by ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat,
        rk2_polarMat_eq_bool, ι, Matrix.zero_apply]; fin_cases a <;> fin_cases b <;> decide)
      (fun v hv => ?_) (by simp [f2Deriv, det3_rk2_a1, ι])
    simp only [hW12_eq, ↓reduceIte] at hv; rcases hv with ⟨x, rfl⟩
    let wv : Vec 8 := (polarMat (f2Deriv (fin256ToVec 48) det3_rk2_a1) + polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1)).mulVecLin x
    refine ⟨wv 2, fun u => ?_⟩
    have hv34 : wv 3 = wv 4 := by
      simp only [wv, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, rk2_polarMat_eq_bool]
      have hd : ∀ j : Fin 8, xor (rk2DerivPolarBool 48 3 j) (rk2DerivPolarBool 128 3 j) =
          xor (rk2DerivPolarBool 48 4 j) (rk2DerivPolarBool 128 4 j) := by decide
      exact Finset.sum_congr rfl fun j _ => by simp only [← boolToZ2_xor, hd j]
    have hv26 : wv 6 = wv 2 := by
      simp only [wv, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, rk2_polarMat_eq_bool]
      have hd : ∀ j : Fin 8, xor (rk2DerivPolarBool 48 6 j) (rk2DerivPolarBool 128 6 j) =
          xor (rk2DerivPolarBool 48 2 j) (rk2DerivPolarBool 128 2 j) := by decide
      exact Finset.sum_congr rfl fun j _ => by simp only [← boolToZ2_xor, hd j]
    change ι u ⬝ᵥ wv = wv 2 * ![1, 0, 1] ⬝ᵥ u
    simp [dotProduct, Fin.sum_univ_eight, Fin.sum_univ_three, ι, hv34, hv26]
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc _ = wv 2 * (u 0 + u 2) + 2 * (u 1 * wv 4) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]

/-- Helper for `det3_rk2_a1` Case A `e_i`-planes (`fin256ToVec 128 ∈ {h₁, h₂, h₁ + h₂}`)! -/
private lemma rk2_caseA_ei_kill (P3 : MCProgram 8 3) (h₁ h₂ : Vec 8)
    (hh1ne : h₁ ≠ 0) (hh2ne : h₂ ≠ 0) (hh12ne : h₁ ≠ h₂)
    (hei : h₁ = fin256ToVec 128 ∨ h₂ = fin256ToVec 128 ∨ h₁ + h₂ = fin256ToVec 128)
    (hinv : ∀ t : Fin 3, Invariant (P3.gateFun t) h₁ ∧ Invariant (P3.gateFun t) h₂)
    (hD1_mem : f2Deriv h₁ det3_rk2_a1 ∈ wireSpan P3 3)
    (hD2_mem : f2Deriv h₂ det3_rk2_a1 ∈ wireSpan P3 3)
    (Q₀ L₃ R₃ L₄ R₄ : BFun 8)
    (hQ₀ : Q₀ ∈ wireSpan P3 3) (hL₃ : L₃ ∈ wireSpan P3 3) (hR₃ : R₃ ∈ wireSpan P3 3)
    (hL₄ : L₄ ∈ wireSpan P3 3) (hR₄ : R₄ ∈ wireSpan P3 3)
    (hfeq : det3_rk2_a1 = Q₀ + L₃ * R₃ + L₄ * R₄) : False := by
  have hh12_ne0 : h₁ + h₂ ≠ 0 := by
    intro h; apply hh12ne; calc h₁ = (h₁ + h₂) + h₂ := by rw [add_assoc, vec_add_self, add_zero]
      _ = h₂ := by rw [h, zero_add]
  rcases invariant_wireSpan_deriv_const (fun t _ => (hinv t).2) hD1_mem with ⟨c12, hc12⟩
  have hD12_mem : f2Deriv (h₁ + h₂) det3_rk2_a1 ∈ wireSpan P3 3 := by
    have heq : f2Deriv (h₁ + h₂) det3_rk2_a1 = f2Deriv h₁ det3_rk2_a1 + f2Deriv h₂ det3_rk2_a1 + fun _ => c12 := by
      ext x; rw [f2Deriv_add_dir, f2Deriv_comm h₁ h₂, hc12]; rfl
    rw [heq]; exact Submodule.add_mem _ (Submodule.add_mem _ hD1_mem hD2_mem) (Submodule.mem_sup_left (isAffine_const _))
  -- 1. Extract a direction `h` (`h ≠ 0`, `h ≠ fin256ToVec 128`) with `D_128, D_h ∈ wireSpan P3 3` and `P3` invariant under `e_128, h`!
  have hex_pair : ∃ h : Vec 8, h ≠ 0 ∧ h ≠ fin256ToVec 128 ∧
      (∀ t : Fin 3, Invariant (P3.gateFun t) (fin256ToVec 128) ∧ Invariant (P3.gateFun t) h) ∧
      f2Deriv (fin256ToVec 128) det3_rk2_a1 ∈ wireSpan P3 3 ∧
      f2Deriv h det3_rk2_a1 ∈ wireSpan P3 3 := by
    rcases hei with rfl | rfl | heq
    · exact ⟨h₂, hh2ne, hh12ne.symm, hinv, hD1_mem, hD2_mem⟩
    · exact ⟨h₁, hh1ne, hh12ne, fun t => ⟨(hinv t).2, (hinv t).1⟩, hD2_mem, hD1_mem⟩
    · refine ⟨h₁, hh1ne, fun h => hh2ne (by rw [← h] at heq; calc h₂ = h₁ + (h₁ + h₂) := by rw [← add_assoc, vec_add_self, zero_add]
        _ = h₁ + h₁ := by rw [heq]
        _ = 0 := vec_add_self _), fun t => ⟨?_, (hinv t).1⟩, heq ▸ hD12_mem, hD1_mem⟩
      rw [← heq]; intro x; rw [← add_assoc, (hinv t).2, (hinv t).1]
  rcases hex_pair with ⟨h, hhne0, hhne128, hinv', hD128_mem, hDh_mem⟩
  rcases invariant_wireSpan_deriv_const (fun t _ => (hinv' t).2) hD128_mem with ⟨cd, hcd⟩
  have hDsum_eq : f2Deriv (fin256ToVec 128 + h) det3_rk2_a1 =
      f2Deriv (fin256ToVec 128) det3_rk2_a1 + f2Deriv h det3_rk2_a1 + fun _ => cd := by
    ext x; rw [f2Deriv_add_dir, f2Deriv_comm (fin256ToVec 128) h, hcd]; rfl
  have hDsum_mem : f2Deriv (fin256ToVec 128 + h) det3_rk2_a1 ∈ wireSpan P3 3 := by
    rw [hDsum_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ hD128_mem hDh_mem) (Submodule.mem_sup_left (isAffine_const _))
  -- 2. Show `h` and `fin256ToVec 128 + h` CANNOT both have rank ≥ 6!
  have hnot_both6 : ¬ (6 ≤ quadRank (f2Deriv h det3_rk2_a1) ∧ 6 ≤ quadRank (f2Deriv (fin256ToVec 128 + h) det3_rk2_a1)) := by
    rintro ⟨h6a, h6b⟩
    have hallq := three_gate_all_quad_of_rk6 P3 hDh_mem (isCubic_det3_rk2_a1 _) h6a
    rcases three_gate_all_quad_span3 P3 hallq.1 hallq.2.1 hallq.2.2 with
      ⟨B₀, B₁, B₂, _, _, _, hr0, hr1, hr2, hsp, _⟩
    have hcoeff_all1 : ∀ {Q : BFun 8} {c0 c1 c2 : ZMod 2}, 6 ≤ quadRank Q →
        polarMat Q = c0 • polarMat B₀ + c1 • polarMat B₁ + c2 • polarMat B₂ → c0 = 1 ∧ c1 = 1 ∧ c2 = 1 := by
      intro Q c0 c1 c2 h6 hpm
      have hrk_le : ∀ (a b c : ZMod 2), (a = 0 ∨ b = 0 ∨ c = 0) →
          (a • polarMat B₀ + b • polarMat B₁ + c • polarMat B₂).rank ≤ 4 := by
        intro a b c h0
        have hle0 : (a • polarMat B₀).rank ≤ 2 := by
          simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le a B₀) hr0
        have hle1 : (b • polarMat B₁).rank ≤ 2 := by
          simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le b B₁) hr1
        have hle2 : (c • polarMat B₂).rank ≤ 2 := by
          simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le c B₂) hr2
        rcases h0 with rfl | rfl | rfl
        · simp only [zero_smul, zero_add]; exact le_trans (matrix_rank_add_le _ _) (by omega)
        · simp only [zero_smul, add_zero]; exact le_trans (matrix_rank_add_le _ _) (by omega)
        · simp only [zero_smul, add_zero]; exact le_trans (matrix_rank_add_le _ _) (by omega)
      rcases zmod2_eq_zero_or_one c0 with rfl | rfl
      · exfalso; have := hrk_le 0 c1 c2 (Or.inl rfl); unfold quadRank at h6; rw [hpm] at h6; omega
      · rcases zmod2_eq_zero_or_one c1 with rfl | rfl
        · exfalso; have := hrk_le 1 0 c2 (Or.inr (Or.inl rfl)); unfold quadRank at h6; rw [hpm] at h6; omega
        · rcases zmod2_eq_zero_or_one c2 with rfl | rfl
          · exfalso; have := hrk_le 1 1 0 (Or.inr (Or.inr rfl)); unfold quadRank at h6; rw [hpm] at h6; omega
          · exact ⟨rfl, rfl, rfl⟩
    rcases hsp _ hDh_mem with ⟨a0, a1, a2, hpma⟩
    rcases hsp _ hDsum_mem with ⟨b0, b1, b2, hpmb⟩
    rcases hcoeff_all1 h6a hpma with ⟨rfl, rfl, rfl⟩
    rcases hcoeff_all1 h6b hpmb with ⟨rfl, rfl, rfl⟩
    have hpm_eq : polarMat (f2Deriv (fin256ToVec 128 + h) det3_rk2_a1) = polarMat (f2Deriv h det3_rk2_a1) :=
      hpmb.trans hpma.symm
    rw [hDsum_eq, polarMat_add, (isAffine_iff_isQuad_polarMat_zero _).mp (isAffine_const cd) |>.2, add_zero,
      polarMat_add] at hpm_eq
    have h13 := congr_fun (congr_fun hpm_eq 1) 3
    simp only [Matrix.add_apply] at h13
    have h1 : polarMat (f2Deriv (fin256ToVec 128) det3_rk2_a1) 1 3 = 1 := by
      rw [rk2_polarMat_eq_bool]; decide
    rw [h1] at h13
    have h10 : (1 : ZMod 2) = 0 := by
      calc (1 : ZMod 2) = (1 + polarMat (f2Deriv h det3_rk2_a1) 1 3) +
            polarMat (f2Deriv h det3_rk2_a1) 1 3 := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = 0 := by rw [h13, zmod2_add_self]
    exact one_ne_zero h10
  -- 3. Pick `h'` ∈ {h, fin256ToVec 128 + h} whose normal-form orbit rep `r2` lies in `{1, 2, 4, 48, 56}`!
  have hnot_rk4_imp_6 : ∀ v : Vec 8, v ≠ 0 → v ≠ fin256ToVec 128 →
      rk2IsRk4Orb (vecToFin256 v) = false → 6 ≤ quadRank (f2Deriv v det3_rk2_a1) := by
    intro v hv0 hv128 hfalse
    let m := vecToFin256 v
    have hm0 : m ≠ 0 := fun h0 => hv0 ((vecToFin256_eq_zero_iff v).mp h0)
    have hqr : quadRank (f2Deriv (fin256ToVec (rk2DirWordFin (rk2NormWord m) m)) det3_rk2_a1) =
        quadRank (f2Deriv v det3_rk2_a1) := by
      rw [← rk2WordLin_fin256ToVec, fin256ToVec_vecToFin256]; exact rk2_quadRank_transport _ _
    have hne128 : rk2DirWordFin (rk2NormWord m) m ≠ 128 := by
      intro h128; apply hv128
      have h1 : rk2WordLin (rk2NormWord m) v = rk2WordLin (rk2NormWord m) (fin256ToVec 128) := by
        rw [← fin256ToVec_vecToFin256 v, rk2WordLin_fin256ToVec, rk2WordLin_fin256ToVec, h128, rk2DirWordFin_fix_128]
      rw [← rk2WordLin_inv (rk2NormWord m) v, h1, rk2WordLin_inv]
    have hne_rk4 : ¬ (rk2DirWordFin (rk2NormWord m) m = 1 ∨ rk2DirWordFin (rk2NormWord m) m = 2 ∨
        rk2DirWordFin (rk2NormWord m) m = 4 ∨ rk2DirWordFin (rk2NormWord m) m = 48 ∨
        rk2DirWordFin (rk2NormWord m) m = 56) := by
      intro hor; rw [← rk2_is_rk4_rep_dec] at hor; change rk2IsRk4Orb m = true at hor; rw [hfalse] at hor; exact Bool.noConfusion hor
    rcases rk2NormWord_spec m hm0 with h | h | h | h | h | h | h | h | h | h | h | h
    · exact (hne_rk4 (Or.inl h)).elim
    · exact (hne_rk4 (Or.inr (Or.inl h))).elim
    · rw [← hqr]; exact rk2_rep_rank_ge_6 _ (Or.inl h)
    · exact (hne_rk4 (Or.inr (Or.inr (Or.inl h)))).elim
    · rw [← hqr]; exact rk2_rep_rank_ge_6 _ (Or.inr (Or.inl h))
    · rw [← hqr]; exact rk2_rep_rank_ge_6 _ (Or.inr (Or.inr (Or.inl h)))
    · rw [← hqr]; exact rk2_rep_rank_ge_6 _ (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · rw [← hqr]; exact rk2_rep_rank_ge_6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · rw [← hqr]; exact rk2_rep_rank_ge_6 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact (hne_rk4 (Or.inr (Or.inr (Or.inr (Or.inl h))))).elim
    · exact (hne_rk4 (Or.inr (Or.inr (Or.inr (Or.inr h))))).elim
    · exact (hne128 h).elim
  have hex_rk4 : ∃ h' : Vec 8, h' ≠ 0 ∧ h' ≠ fin256ToVec 128 ∧
      (∀ t : Fin 3, Invariant (P3.gateFun t) h') ∧
      f2Deriv h' det3_rk2_a1 ∈ wireSpan P3 3 ∧ rk2IsRk4Orb (vecToFin256 h') = true := by
    cases horb : rk2IsRk4Orb (vecToFin256 h)
    · have hne0' : fin256ToVec 128 + h ≠ 0 := by
        intro h0; apply hhne128
        calc h = (fin256ToVec 128 + h) + fin256ToVec 128 := by
              rw [add_comm (fin256ToVec 128), add_assoc, vec_add_self, add_zero]
          _ = fin256ToVec 128 := by rw [h0, zero_add]
      have hne128' : fin256ToVec 128 + h ≠ fin256ToVec 128 := by
        intro h0; apply hhne0
        calc h = fin256ToVec 128 + (fin256ToVec 128 + h) := by
              rw [← add_assoc, vec_add_self, zero_add]
          _ = 0 := by rw [h0, vec_add_self]
      cases horb' : rk2IsRk4Orb (vecToFin256 (fin256ToVec 128 + h))
      · exact (hnot_both6 ⟨hnot_rk4_imp_6 h hhne0 hhne128 horb, hnot_rk4_imp_6 _ hne0' hne128' horb'⟩).elim
      · refine ⟨fin256ToVec 128 + h, hne0', hne128', fun t x => ?_, hDsum_mem, horb'⟩
        rw [← add_assoc, (hinv' t).2, (hinv' t).1]
    · exact ⟨h, hhne0, hhne128, fun t => (hinv' t).2, hDh_mem, horb⟩
  rcases hex_rk4 with ⟨h', hh'ne0, hh'ne128, hinv_h', hDh'_mem, hhorb⟩
  -- 4. Normalize `h'` via `w := rk2NormWord (vecToFin256 h')` (which fixes `128`!) to `r2 ∈ {1, 4, 48}`!
  let m' := vecToFin256 h'
  let w := rk2NormWord m'
  let r2 := rk2DirWordFin w m'
  have hr2_v : rk2WordLin w h' = fin256ToVec r2 := by
    simp only [r2, m', ← rk2WordLin_fin256ToVec, fin256ToVec_vecToFin256]
  have h128_fix : rk2WordLin w (fin256ToVec 128) = fin256ToVec 128 := by
    rw [rk2WordLin_fin256ToVec, rk2DirWordFin_fix_128]
  rcases invariant_wireSpan_deriv_const (fun t _ => hinv_h' t) hD128_mem with ⟨c', hc'⟩
  have hD128_r2_bool : rk2SecondDerivConst 128 r2.val (c' == 1) = true := by
    rw [rk2SecondDerivConst, List.all_eq_true]
    intro x hxm
    have hlt : x < 256 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm; omega
    have htr : f2Deriv (fin256ToVec r2) (f2Deriv (fin256ToVec 128) det3_rk2_a1) (fin256ToVec ⟨x, hlt⟩) = c' := by
      rw [← h128_fix, ← hr2_v, rk2_f2Deriv_transport w (fin256ToVec 128)]
      have h1 : f2Deriv (rk2WordLin w h') (fun z => f2Deriv (fin256ToVec 128) det3_rk2_a1 (rk2WordAff w.reverse z))
          (fin256ToVec ⟨x, hlt⟩) =
          f2Deriv h' (f2Deriv (fin256ToVec 128) det3_rk2_a1) (rk2WordAff w.reverse (fin256ToVec ⟨x, hlt⟩)) := by
        simp only [f2Deriv]
        have hadd : rk2WordAff w.reverse (fin256ToVec ⟨x, hlt⟩ + rk2WordLin w h') =
            rk2WordAff w.reverse (fin256ToVec ⟨x, hlt⟩) + h' := by
          rw [rk2WordAff_eq, rk2WordAff_eq, map_add, rk2WordLin_inv, add_assoc]
        rw [hadd]
      rw [h1, hc']
    have h1 : f2Deriv (fin256ToVec r2) (f2Deriv (fin256ToVec 128) det3_rk2_a1) (fin256ToVec ⟨x, hlt⟩) =
        boolToZ2 (xor (rk2DerivBool 128 (x ^^^ r2.val)) (rk2DerivBool 128 x)) := by
      change f2Deriv (fin256ToVec 128) det3_rk2_a1 (fin256ToVec ⟨x, hlt⟩ + fin256ToVec r2) +
             f2Deriv (fin256ToVec 128) det3_rk2_a1 (fin256ToVec ⟨x, hlt⟩) = _
      have hadd : vecToFin256 (fin256ToVec ⟨x, hlt⟩ + fin256ToVec r2) = fin256Xor ⟨x, hlt⟩ r2 := by
        rw [← fin256ToVec_xor, vecToFin256_fin256ToVec]
      rw [rk2_f2Deriv_eq_bool, rk2_f2Deriv_eq_bool, hadd, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec,
        boolToZ2_xor]; rfl
    rw [h1, zmod2_eq_boolToZ2 c'] at htr
    simp only [beq_iff_eq]
    cases hL : xor (rk2DerivBool 128 (x ^^^ r2.val)) (rk2DerivBool 128 x) <;>
      cases hR : (c' == 1) <;> simp_all [boolToZ2]
  have hc'0 : c' = 0 := by
    rcases zmod2_eq_zero_or_one c' with h0 | h1; exact h0
    exfalso; have hT : rk2SecondDerivConst 128 r2.val true = true := by simpa [h1] using hD128_r2_bool
    have hF : rk2SecondDerivConst 128 r2.val true = false := rk2_c1_only_47_48 128 (by simp) r2
    rw [hF] at hT; exact Bool.noConfusion hT
  have hD0 : rk2SecondDerivConst 128 r2.val false = true := by
    have h01 : ((0 : ZMod 2) == 1) = false := by decide
    simpa [hc'0, h01] using hD128_r2_bool
  have hr2_1448 : r2 = 1 ∨ r2 = 4 ∨ r2 = 48 := by
    have hrk4 : r2 = 1 ∨ r2 = 2 ∨ r2 = 4 ∨ r2 = 48 ∨ r2 = 56 := (rk2_is_rk4_rep_dec r2).mp hhorb
    rcases hrk4 with h | h | h | h | h
    · exact Or.inl h
    · rw [h] at hD0; exact absurd hD0 (by decide)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · rw [h] at hD0; exact absurd hD0 (by decide)
  -- 5. Transport `P3`, `D_128`, `D_r2`, `Q₀..R₄` via `rk2WordAff w.reverse`!
  let P3' := P3.substAffine (rk2WordShift w.reverse) (rk2WordLin w.reverse)
  have hws_tr : ∀ g ∈ wireSpan P3 3, (fun y => g (rk2WordAff w.reverse y)) ∈ wireSpan P3' 3 := by
    intro g hg
    have h1 := P3.substAffine_wireSpan (rk2WordShift w.reverse) (rk2WordLin w.reverse) hg
    have heq : (fun y => g (rk2WordShift w.reverse + rk2WordLin w.reverse y)) =
        fun y => g (rk2WordAff w.reverse y) := funext fun y => by rw [rk2WordAff_eq]
    rwa [heq] at h1
  have hD128_mem' : f2Deriv (fin256ToVec 128) det3_rk2_a1 ∈ wireSpan P3' 3 := by
    rw [← h128_fix, rk2_f2Deriv_transport w (fin256ToVec 128)]; exact hws_tr _ hD128_mem
  have hDr2_mem' : f2Deriv (fin256ToVec r2) det3_rk2_a1 ∈ wireSpan P3' 3 := by
    rw [← hr2_v, rk2_f2Deriv_transport w h']; exact hws_tr _ hDh'_mem
  let Q₀' : BFun 8 := fun y => Q₀ (rk2WordAff w.reverse y)
  let L₃' : BFun 8 := fun y => L₃ (rk2WordAff w.reverse y)
  let R₃' : BFun 8 := fun y => R₃ (rk2WordAff w.reverse y)
  let L₄' : BFun 8 := fun y => L₄ (rk2WordAff w.reverse y)
  let R₄' : BFun 8 := fun y => R₄ (rk2WordAff w.reverse y)
  have hQ₀' : Q₀' ∈ wireSpan P3' 3 := hws_tr _ hQ₀
  have hL₃' : L₃' ∈ wireSpan P3' 3 := hws_tr _ hL₃
  have hR₃' : R₃' ∈ wireSpan P3' 3 := hws_tr _ hR₃
  have hL₄' : L₄' ∈ wireSpan P3' 3 := hws_tr _ hL₄
  have hR₄' : R₄' ∈ wireSpan P3' 3 := hws_tr _ hR₄
  have hfeq' : det3_rk2_a1 = Q₀' + L₃' * R₃' + L₄' * R₄' := by
    ext y; rw [← rk2WordAff_preserves w.reverse y, hfeq]; rfl
  -- 6. Split `r2 = 1` vs `r2 ∈ {4, 48}`!
  rcases hr2_1448 with hr2_1 | hr2_448
  · rw [hr2_1] at hDr2_mem'
    exact rk2_caseA_ei_r1_kill P3' hD128_mem' hDr2_mem' Q₀' L₃' R₃' L₄' R₄' hQ₀' hL₃' hR₃' hL₄' hR₄' hfeq'
  · -- Subcases `r2 ∈ {4, 48}`!
    by_cases hall : IsQuad (P3'.gateFun 1) ∧ IsQuad (P3'.gateFun 2)
    · exact rk2_caseA_ei_448_allq_kill P3' r2 hr2_448 hall hD128_mem' hDr2_mem'
        Q₀' L₃' R₃' L₄' R₄' hQ₀' hL₃' hR₃' hL₄' hR₄' hfeq'
    · exact rk2_caseA_ei_nonquad_kill P3' r2 hr2_448 hall hD128_mem' hDr2_mem' Q₀' L₃' R₃' L₄' R₄'
        hQ₀' hL₃' hR₃' hL₄' hR₄' hfeq'

/-! ### Case B-rk2 (`Micro-corner #1`), Headline `mc_det3_rk2_a1_ge_6`, and Section 4.4 Headline `mc_det3_ge_7` -/

/-- If a product of four affine functions over `𝔽₂` is cubic (degree ≤ 3), then their linear parts
are linearly dependent over `𝔽₂`! -/
private lemma four_aff_mul_isCubic_imp_dep {n : ℕ} (c₀ c₁ c₂ c₃ : ZMod 2) (w₀ w₁ w₂ w₃ : Vec n)
    (hcub : IsCubic (fun y : Vec n => (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y) * (c₃ + w₃ ⬝ᵥ y))) :
    ∃ a : Vec 4, a ≠ 0 ∧ a 0 • w₀ + a 1 • w₁ + a 2 • w₂ + a 3 • w₃ = 0 := by
  let M : Matrix (Fin 4) (Fin n) (ZMod 2) := Matrix.of ![w₀, w₁, w₂, w₃]
  by_cases htop : LinearMap.range M.mulVecLin = ⊤
  · exfalso
    have hsurj : ∀ k : Fin 4, ∃ d : Vec n, M.mulVecLin d = Pi.single k 1 := fun k => by
      have hm : Pi.single k (1 : ZMod 2) ∈ LinearMap.range M.mulVecLin := htop ▸ Submodule.mem_top
      exact hm
    rcases hsurj 0 with ⟨d₀, hd₀⟩
    rcases hsurj 1 with ⟨d₁, hd₁⟩
    rcases hsurj 2 with ⟨d₂, hd₂⟩
    rcases hsurj 3 with ⟨d₃, hd₃⟩
    have hdot : ∀ (k : Fin 4) (d : Vec n), M.mulVecLin d = Pi.single k 1 →
        w₀ ⬝ᵥ d = (if k = 0 then 1 else 0) ∧ w₁ ⬝ᵥ d = (if k = 1 then 1 else 0) ∧
        w₂ ⬝ᵥ d = (if k = 2 then 1 else 0) ∧ w₃ ⬝ᵥ d = (if k = 3 then 1 else 0) := by
      intro k d hd
      have h0 := congr_fun hd 0; have h1 := congr_fun hd 1
      have h2 := congr_fun hd 2; have h3 := congr_fun hd 3
      have h0' : (![w₀, w₁, w₂, w₃] : Fin 4 → Vec n) 0 = w₀ := rfl
      have h1' : (![w₀, w₁, w₂, w₃] : Fin 4 → Vec n) 1 = w₁ := rfl
      have h2' : (![w₀, w₁, w₂, w₃] : Fin 4 → Vec n) 2 = w₂ := rfl
      have h3' : (![w₀, w₁, w₂, w₃] : Fin 4 → Vec n) 3 = w₃ := rfl
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, M, Matrix.of_apply,
        h0', h1', h2', h3', Pi.single_apply] at h0 h1 h2 h3
      exact ⟨by simpa [eq_comm] using h0, by simpa [eq_comm] using h1,
             by simpa [eq_comm] using h2, by simpa [eq_comm] using h3⟩
    have h0 := hdot 0 d₀ hd₀; have h1 := hdot 1 d₁ hd₁
    have h2 := hdot 2 d₂ hd₂; have h3 := hdot 3 d₃ hd₃
    let F : BFun n := fun y => (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y) * (c₃ + w₃ ⬝ᵥ y)
    have hD3 : f2Deriv d₃ F = fun y => (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y) := by
      ext y; simp only [f2Deriv, F, dotProduct_add, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]
      have htwo : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      have hne : (3 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 1 ∧ (3 : Fin 4) ≠ 2 := by decide
      simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte, add_zero]
      calc (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y) * (c₃ + (w₃ ⬝ᵥ y + 1)) +
            (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y) * (c₃ + w₃ ⬝ᵥ y)
          = (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y) +
            2 * ((c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y) * (c₃ + w₃ ⬝ᵥ y)) := by ring
        _ = _ := by rw [htwo, zero_mul, add_zero]
    have hD2 : f2Deriv d₂ (f2Deriv d₃ F) = fun y => (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) := by
      rw [hD3]; ext y; simp only [f2Deriv, dotProduct_add, h2.1, h2.2.1, h2.2.2.1]
      have htwo : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      have hne : (2 : Fin 4) ≠ 0 ∧ (2 : Fin 4) ≠ 1 := by decide
      simp only [hne.1, hne.2, ↓reduceIte, add_zero]
      calc (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + (w₂ ⬝ᵥ y + 1)) +
            (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y)
          = (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) + 2 * ((c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y) * (c₂ + w₂ ⬝ᵥ y)) := by ring
        _ = _ := by rw [htwo, zero_mul, add_zero]
    have hD1 : f2Deriv d₁ (f2Deriv d₂ (f2Deriv d₃ F)) = fun y => c₀ + w₀ ⬝ᵥ y := by
      rw [hD2]; ext y; simp only [f2Deriv, dotProduct_add, h1.1, h1.2.1]
      have htwo : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      have hne : (1 : Fin 4) ≠ 0 := by decide
      simp only [hne, ↓reduceIte, add_zero]
      calc (c₀ + w₀ ⬝ᵥ y) * (c₁ + (w₁ ⬝ᵥ y + 1)) + (c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y)
          = (c₀ + w₀ ⬝ᵥ y) + 2 * ((c₀ + w₀ ⬝ᵥ y) * (c₁ + w₁ ⬝ᵥ y)) := by ring
        _ = _ := by rw [htwo, zero_mul, add_zero]
    have hD0 : f2Deriv d₀ (f2Deriv d₁ (f2Deriv d₂ (f2Deriv d₃ F))) 0 = 1 := by
      rw [hD1]; simp only [f2Deriv, zero_add, dotProduct_zero, add_zero, h0.1, ↓reduceIte]
      have htwo : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc c₀ + 1 + c₀ = 1 + 2 * c₀ := by ring
        _ = 1 := by rw [htwo, zero_mul, add_zero]
    have hz : f2Deriv d₀ (f2Deriv d₁ (f2Deriv d₂ (f2Deriv d₃ F))) 0 = 0 := congr_fun (hcub d₃ d₀ d₁ d₂) 0
    rw [hD0] at hz; exact one_ne_zero hz
  · have hlt : Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) < 4 := by
      have hle := Submodule.finrank_le (LinearMap.range M.mulVecLin)
      rw [Module.finrank_fin_fun] at hle
      by_contra hge
      have heq : Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) = 4 := by omega
      exact htop (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq))
    have hMTrk : Mᵀ.rank < 4 := by rwa [Matrix.rank_transpose]
    have hker := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [Module.finrank_fin_fun] at hker
    have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) := by
      have : Mᵀ.rank = Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) := rfl; omega
    have hex_a : ∃ a : Vec 4, a ≠ 0 ∧ Mᵀ.mulVec a = 0 := by
      by_contra h0; push Not at h0
      have hbot : LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
        ext a; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_bot]
        exact ⟨fun ha => by by_contra hne; exact h0 a hne ha, fun ha => ha ▸ Matrix.mulVec_zero _⟩
      rw [hbot, finrank_bot] at hker_pos; omega
    rcases hex_a with ⟨a, hane, hMa0⟩
    refine ⟨a, hane, ?_⟩
    ext j; have hj := congr_fun hMa0 j
    have h0' : (![w₀, w₁, w₂, w₃] : Fin 4 → Vec n) 0 = w₀ := rfl
    have h1' : (![w₀, w₁, w₂, w₃] : Fin 4 → Vec n) 1 = w₁ := rfl
    have h2' : (![w₀, w₁, w₂, w₃] : Fin 4 → Vec n) 2 = w₂ := rfl
    have h3' : (![w₀, w₁, w₂, w₃] : Fin 4 → Vec n) 3 = w₃ := rfl
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, M, Matrix.transpose_apply, Matrix.of_apply,
      h0', h1', h2', h3', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
    rw [← hj]; ring

/-- Any non-affine quadratic Boolean function `B` of polar rank `≤ 2` equals `(u ⬝ᵥ y) * (v ⬝ᵥ y) + aff`
with `u, v` linearly independent and `polarMat B = wedgeMat u v`! -/
private lemma isQuad_rank_le_two_eq_mul_add_aff {n : ℕ} {B : BFun n} (hBq : IsQuad B)
    (hBrk : quadRank B ≤ 2) (hne : polarMat B ≠ 0) :
    ∃ (u v : Vec n) (aff : BFun n), u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ IsAffine aff ∧
      polarMat B = wedgeMat u v ∧ B = (fun y => (u ⬝ᵥ y) * (v ⬝ᵥ y)) + aff := by
  have hex : ∃ i₀ j₀ : Fin n, polarMat B i₀ j₀ = 1 := by
    by_contra h0; push Not at h0; apply hne; ext i j
    exact (zmod2_eq_zero_or_one (polarMat B i j)).resolve_right (h0 i j)
  rcases hex with ⟨i₀, j₀, hij⟩
  let u : Vec n := (polarMat B).mulVec (Pi.single j₀ 1)
  let v : Vec n := (polarMat B).mulVec (Pi.single i₀ 1)
  have hui : u i₀ = 1 := by simp [u, Matrix.mulVec_single, hij]
  have huj : u j₀ = 0 := by simp [u, Matrix.mulVec_single, polarMat, polarForm_self]
  have hvi : v i₀ = 0 := by simp [v, Matrix.mulVec_single, polarMat, polarForm_self]
  have hvj : v j₀ = 1 := by
    simp only [v, Matrix.mulVec, dotProduct_single, mul_one, polarMat]; rw [polarForm_symm]; exact hij
  have hune : u ≠ 0 := fun h => by rw [h] at hui; exact zero_ne_one hui
  have hvne : v ≠ 0 := fun h => by rw [h] at hvj; exact zero_ne_one hvj
  have huvne : u ≠ v := fun h => by rw [h, hvi] at hui; exact zero_ne_one hui
  have hli : LinearIndependent (ZMod 2) ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 := congr_fun hc i₀; have hc1 := congr_fun hc j₀
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hui, huj, hvi, hvj, mul_one, mul_zero,
      add_zero, zero_add, Pi.zero_apply] at hc0 hc1
    intro i; fin_cases i <;> assumption
  let S : Submodule (ZMod 2) (Vec n) := Submodule.span (ZMod 2) ({u, v} : Set (Vec n))
  have hS_le : S ≤ LinearMap.range (polarMat B).mulVecLin := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl)
    · exact ⟨Pi.single j₀ 1, rfl⟩
    · exact ⟨Pi.single i₀ 1, rfl⟩
  have hS_dim : Module.finrank (ZMod 2) S = 2 := by
    have hset : ({u, v} : Set (Vec n)) = Set.range ![u, v] := by ext x; simp [or_comm]
    have hSp : S = Submodule.span (ZMod 2) (Set.range ![u, v]) := congrArg (Submodule.span (ZMod 2)) hset
    rw [hSp, finrank_span_eq_card hli, Fintype.card_fin]
  have hS_eq : S = LinearMap.range (polarMat B).mulVecLin := by
    have hBrk' : Module.finrank (ZMod 2) (LinearMap.range (polarMat B).mulVecLin) ≤ 2 := hBrk
    exact Submodule.eq_of_le_of_finrank_le hS_le (by rw [hS_dim]; exact hBrk')
  have hle_sp : LinearMap.range (polarMat B).mulVecLin ≤ S := hS_eq ▸ le_refl _
  rcases alt_matrix_range_le_span2 hBq u v (Pi.single i₀ 1) (Pi.single j₀ 1)
      (by simp [dotProduct_single, hui]) (by simp [dotProduct_single, hvi])
      (by simp [dotProduct_single, huj]) (by simp [dotProduct_single, hvj]) hle_sp with h0 | hw
  · exact (hne h0).elim
  · have hq_uv : IsQuad (fun y : Vec n => (u ⬝ᵥ y) * (v ⬝ᵥ y)) :=
      isAffine_mul_isQuad ⟨0, u, fun _ => by simp⟩ ⟨0, v, fun _ => by simp⟩
    have hpm_uv : polarMat (fun y : Vec n => (u ⬝ᵥ y) * (v ⬝ᵥ y)) = wedgeMat u v := by
      ext a b; simp only [polarMat, polarForm, wedgeMat, dotProduct_add, dotProduct_zero, dotProduct_single, mul_one]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc _ = u a * v b + v a * u b + 2 * (u a * v a + u b * v b) := by ring
        _ = u a * v b + v a * u b := by rw [h2, zero_mul, add_zero]
    have haff : IsAffine (B + fun y : Vec n => (u ⬝ᵥ y) * (v ⬝ᵥ y)) := by
      rw [isAffine_iff_isQuad_polarMat_zero]
      refine ⟨isQuad_add hBq hq_uv, ?_⟩
      rw [polarMat_add, hw, hpm_uv]; ext a b; exact zmod2_add_self _
    refine ⟨u, v, B + fun y => (u ⬝ᵥ y) * (v ⬝ᵥ y), hune, hvne, huvne, haff, hw, ?_⟩
    ext y; simp only [Pi.add_apply]
    rw [add_comm (B y), ← add_assoc, zmod2_add_self, zero_add]

/-- 6-var Bool evaluator on `(a, c, f, g, h, d)` for `emb6 mode` (`b = 1` or `b = d`, `i = 0`). -/
def rk2F6Bool (mode : Bool) (z : Nat) : Bool :=
  let a := bit8 z 0; let c := bit8 z 1; let f := bit8 z 2
  let g := bit8 z 3; let h := bit8 z 4; let d := bit8 z 5
  let b := if mode then d else true
  xor (xor (a && f && h) (b && f && g)) (xor (c && d && h) (c && (!a) && g))

def rk2Q1Bool (mode : Bool) (h5 y : Nat) : Bool :=
  xor (rk2F6Bool mode (y ^^^ (h5 + 32))) (rk2F6Bool mode y)

def rk2Q1PolarBool (mode : Bool) (h5 : Nat) (i j : Fin 5) : Bool :=
  let ei := 1 <<< i.val
  let ej := 1 <<< j.val
  xor (xor (rk2Q1Bool mode h5 (ei ^^^ ej)) (rk2Q1Bool mode h5 ei))
      (xor (rk2Q1Bool mode h5 ej) (rk2Q1Bool mode h5 0))

private lemma rk2_Q1_4x4_props_dec :
    ([false, true] : List Bool).all (fun mode =>
      (List.finRange 32).all fun h5 =>
        let p (i j : Fin 5) := rk2Q1PolarBool mode h5.val i j
        let pt (i j : Fin 5) := (i.val == 1 && j.val == 3) || (i.val == 3 && j.val == 1) ||
                                (i.val == 2 && j.val == 4) || (i.val == 4 && j.val == 2)
        let nz4 := ([1, 2, 3, 4] : List (Fin 5)).any fun i => ([1, 2, 3, 4] : List (Fin 5)).any fun j => p i j
        let nePT4 := ([1, 2, 3, 4] : List (Fin 5)).any fun i => ([1, 2, 3, 4] : List (Fin 5)).any fun j => p i j != pt i j
        let pfQ := xor (xor (p 1 2 && p 3 4) (p 1 3 && p 2 4)) (p 1 4 && p 2 3)
        let pfS := xor (xor (xor (p 1 2) (pt 1 2) && xor (p 3 4) (pt 3 4))
                            (xor (p 1 3) (pt 1 3) && xor (p 2 4) (pt 2 4)))
                       (xor (p 1 4) (pt 1 4) && xor (p 2 3) (pt 2 3))
        nz4 && nePT4 && (pfQ || pfS)) = true := by decide

/-- The product of an affine Boolean function and a quadratic Boolean function is cubic (degree `≤ 3`). -/
private lemma isCubic_of_aff_mul_quad {n : ℕ} {a q : BFun n} (ha : IsAffine a) (hq : IsQuad q) :
    IsCubic (a * q) := by
  intro h
  rcases f2Deriv_of_isAffine ha h with ⟨c, hc⟩
  have heq : f2Deriv h (a * q) = c • q + (a + fun _ => c) * f2Deriv h q := by
    ext x; rw [f2Deriv_mul, hc]; simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  rw [heq]
  exact isQuad_add (isQuad_smul c hq)
    (isAffine_mul_isQuad (isAffine_add ha (isAffine_const c)) (isQuad_f2Deriv_isAffine hq h))

/-- Canonical 4×4 symplectic polar matrix `PT` on `{1..4}` for `F₀ = a*(f*h + c*g) + ...`. -/
private def rk2F0PT : Matrix (Fin 5) (Fin 5) (ZMod 2) := Matrix.of fun i j =>
  if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then 1 else 0

private lemma no_3gate_F0_and_Q1_quad1 (P5 : MCProgram 5 3) (Q₁ F₀ : BFun 5)
    (hQ1_nz4 : ∃ i j : Fin 5, i ≠ 0 ∧ j ≠ 0 ∧ polarMat Q₁ i j = 1)
    (hQ1_nePT4 : ∃ i j : Fin 5, i ≠ 0 ∧ j ≠ 0 ∧ polarMat Q₁ i j ≠ rk2F0PT i j)
    (hQ1_pf : pf4 (polarMat Q₁) 1 2 3 4 = 1 ∨ pf4 (polarMat Q₁ + rk2F0PT) 1 2 3 4 = 1)
    (hF0_cub : IsCubic F₀) (hF0_nq : ¬ IsQuad F₀)
    (hF0_not_quad_hp : ∀ (u : Vec 5) (cu : ZMod 2), (u 1 = 1 ∨ u 2 = 1 ∨ u 3 = 1 ∨ u 4 = 1) →
      ¬ ∃ Qq : BFun 5, IsQuad Qq ∧ ∀ y : Vec 5, u ⬝ᵥ y + cu = 0 → F₀ y = Qq y)
    (hF0_e0_mul : ∀ (cm : ZMod 2) (B Qq : BFun 5), IsQuad B → IsQuad Qq →
      F₀ = (fun y => (y 0 + cm) * B y + Qq y) →
      ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → polarMat B i j = rk2F0PT i j)
    (hg0q : IsQuad (P5.gateFun 0)) (hg0rk : quadRank (P5.gateFun 0) ≤ 2)
    (hws1 : ∀ g ∈ wireSpan P5 1, ∃ (a' : BFun 5) (d : ZMod 2), IsAffine a' ∧ g = a' + d • P5.gateFun 0)
    (hws2 : ∀ g ∈ wireSpan P5 2, ∃ (a' : BFun 5) (d0 d1 : ZMod 2),
      IsAffine a' ∧ g = a' + d0 • P5.gateFun 0 + d1 • P5.gateFun 1)
    (aF : BFun 5) (fC : Fin 3 → ZMod 2) (haF : IsAffine aF)
    (hFeq : F₀ = aF + ∑ t : Fin 3, fC t • P5.gateFun t)
    (aQ : BFun 5) (qC : Fin 3 → ZMod 2) (haQ : IsAffine aQ)
    (hQeq : Q₁ = aQ + ∑ t : Fin 3, qC t • P5.gateFun t)
    (hf2 : fC 2 = 1) (hq2 : qC 2 = 0) (hq1 : IsQuad (P5.gateFun 1)) : False := by
  have hws1_q : ∀ g ∈ wireSpan P5 1, IsQuad g := fun g hg => by
    rcases hws1 g hg with ⟨a', d, ha', rfl⟩; exact isQuad_add (isQuad_of_isAffine ha') (isQuad_smul _ hg0q)
  rcases deg2_product_polar_rank_le_2 (hws1_q _ (gateLhs_mem_wireSpan P5 1))
    (hws1_q _ (gateRhs_mem_wireSpan P5 1)) ((P5.gateFun_eq_mul 1) ▸ hq1) with ⟨p, q, hpq⟩
  rcases hws1 _ (Submodule.add_mem _ (Submodule.smul_mem _ p (gateLhs_mem_wireSpan P5 1))
      (Submodule.smul_mem _ q (gateRhs_mem_wireSpan P5 1))) with ⟨aff1, d, haff1, haff1_eq⟩
  let B₀ : BFun 5 := P5.gateFun 0
  let B₁ : BFun 5 := P5.gateFun 1 + d • P5.gateFun 0
  have hB0q : IsQuad B₀ := hg0q
  have hB1q : IsQuad B₁ := isQuad_add hq1 (isQuad_smul _ hg0q)
  have hB0r : quadRank B₀ ≤ 2 := hg0rk
  have hB1r : quadRank B₁ ≤ 2 := by
    have heq : P5.gateLhs 1 * P5.gateRhs 1 + p • P5.gateLhs 1 + q • P5.gateRhs 1 = B₁ + aff1 := by
      dsimp only [B₁]; rw [← P5.gateFun_eq_mul 1, add_assoc, haff1_eq]; abel
    rwa [heq, quadRank_add_affine _ _ haff1] at hpq
  have hpm_Q1 : ∃ e0 e1 : ZMod 2, polarMat Q₁ = e0 • polarMat B₀ + e1 • polarMat B₁ := by
    refine ⟨qC 0 + qC 1 * d, qC 1, ?_⟩
    rw [hQeq, Fin.sum_univ_three, hq2, zero_smul, add_zero, polarMat_add,
      (isAffine_iff_isQuad_polarMat_zero aQ).mp haQ |>.2, zero_add]
    have hg1_eq : P5.gateFun 1 = B₁ + d • B₀ := by
      ext y; simp only [B₁, B₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_assoc, zmod2_add_self, add_zero]
    rw [hg1_eq]; ext i j
    simp only [polarMat_add, polarMat_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, B₀]; ring
  rcases hpm_Q1 with ⟨e0, e1, hpmQ1_eq⟩
  have hws2_B : ∀ g ∈ wireSpan P5 2, ∃ (a' : BFun 5) (c0 c1 : ZMod 2),
      IsAffine a' ∧ g = a' + c0 • B₀ + c1 • B₁ := fun g hg => by
    rcases hws2 g hg with ⟨a', c0, c1, ha', rfl⟩
    refine ⟨a', c0 + c1 * d, c1, ha', ?_⟩
    ext y; simp only [B₀, B₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc a' y + c0 * P5.gateFun 0 y + c1 * P5.gateFun 1 y
        = a' y + c0 * P5.gateFun 0 y + c1 * P5.gateFun 1 y + 2 * (c1 * d * P5.gateFun 0 y) := by
            rw [h2, zero_mul, add_zero]
      _ = _ := by ring
  rcases hws2_B _ (gateLhs_mem_wireSpan P5 2) with ⟨l2, α0, α1, hl2, hL2⟩
  rcases hws2_B _ (gateRhs_mem_wireSpan P5 2) with ⟨r2, β0, β1, hr2, hR2⟩
  let Q_L : BFun 5 := α0 • B₀ + α1 • B₁
  let Q_R : BFun 5 := β0 • B₀ + β1 • B₁
  have hQ2_quad : IsQuad (aF + fC 0 • P5.gateFun 0 + fC 1 • P5.gateFun 1) :=
    isQuad_add (isQuad_add (isQuad_of_isAffine haF) (isQuad_smul _ hg0q)) (isQuad_smul _ hq1)
  have hF0_g2 : F₀ = P5.gateFun 2 + (aF + fC 0 • P5.gateFun 0 + fC 1 • P5.gateFun 1) := by
    rw [hFeq, Fin.sum_univ_three, hf2, one_smul]; abel
  -- Helper for linear-times-quad collapse `F₀ = m * Q_M + quad` with `Q_M ∈ {Q_L, Q_R}`!
  have hkill_lin_quad : ∀ (m : BFun 5) (c0 c1 : ZMod 2) (Qq : BFun 5), IsAffine m → IsQuad Qq →
      F₀ = m * (c0 • B₀ + c1 • B₁) + Qq → False := by
    intro m c0 c1 Qq ⟨cm, u, hu⟩ hQqq hEq
    by_cases hout : u 1 = 1 ∨ u 2 = 1 ∨ u 3 = 1 ∨ u 4 = 1
    · exact hF0_not_quad_hp u cm hout ⟨Qq, hQqq, fun y hy => by
        have hm0 : m y = 0 := by rw [hu, add_comm]; exact hy
        rw [hEq]; simp [hm0]⟩
    · push Not at hout
      have hu14 : u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 :=
        ⟨(zmod2_eq_zero_or_one _).resolve_right hout.1, (zmod2_eq_zero_or_one _).resolve_right hout.2.1,
         (zmod2_eq_zero_or_one _).resolve_right hout.2.2.1, (zmod2_eq_zero_or_one _).resolve_right hout.2.2.2⟩
      rcases zmod2_eq_zero_or_one (u 0) with hu0 | hu0
      · apply hF0_nq; rw [hEq]
        have hm_c : m = fun _ => cm := funext fun y => by
          rw [hu]; simp [dotProduct, Fin.sum_univ_five, hu0, hu14.1, hu14.2.1, hu14.2.2.1, hu14.2.2.2]
        rw [hm_c]; exact isQuad_add (isQuad_smul cm (isQuad_add (isQuad_smul _ hB0q) (isQuad_smul _ hB1q))) hQqq
      · have hm_e0 : ∀ y, m y = y 0 + cm := fun y => by
          rw [hu]; simp [dotProduct, Fin.sum_univ_five, hu0, hu14.1, hu14.2.1, hu14.2.2.1, hu14.2.2.2, add_comm]
        have hQM_PT := hF0_e0_mul cm (c0 • B₀ + c1 • B₁) Qq (isQuad_add (isQuad_smul _ hB0q) (isQuad_smul _ hB1q))
          hQqq (by ext y; rw [hEq]; simp [hm_e0 y])
        have hc01 : c0 = 1 ∧ c1 = 1 := by
          have hrk4 : 4 ≤ quadRank (c0 • B₀ + c1 • B₁) := by
            refine pf4_eq_one_imp_rank_ge_4 _ (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 1 2 3 4 ?_
            simp only [pf4, hQM_PT 1 2 (by decide) (by decide), hQM_PT 3 4 (by decide) (by decide),
              hQM_PT 1 3 (by decide) (by decide), hQM_PT 2 4 (by decide) (by decide),
              hQM_PT 1 4 (by decide) (by decide), hQM_PT 2 3 (by decide) (by decide)]
            decide
          rcases zmod2_eq_zero_or_one c0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one c1 with rfl | rfl
          · simp only [zero_smul, add_zero] at hrk4; unfold quadRank at hrk4
            have hz : polarMat (0 : BFun 5) = 0 := by ext i j; simp [polarMat, polarForm]
            rw [hz, Matrix.rank_zero] at hrk4; omega
          · simp only [zero_smul, zero_add, one_smul] at hrk4; omega
          · simp only [zero_smul, add_zero, one_smul] at hrk4; omega
          · exact ⟨rfl, rfl⟩
        have hB01_PT : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → polarMat B₀ i j + polarMat B₁ i j = rk2F0PT i j := by
          intro i j hi hj
          have h := hQM_PT i j hi hj
          simpa [hc01.1, hc01.2, polarMat_add] using h
        rcases zmod2_eq_zero_or_one e0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one e1 with rfl | rfl
        · rcases hQ1_nz4 with ⟨i, j, hi, hj, hij⟩
          rw [hpmQ1_eq] at hij; simp at hij
        · rcases hQ1_pf with hpf1 | hpf2
          · have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat B₁) (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 1 2 3 4
              (by simpa [hpmQ1_eq] using hpf1)
            unfold quadRank at hB1r; omega
          · have hpfB0 : pf4 (polarMat B₀) 1 2 3 4 = 1 := by
              have heq : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → (polarMat Q₁ + rk2F0PT) i j = polarMat B₀ i j := fun i j hi hj => by
                simp only [Matrix.add_apply, hpmQ1_eq, zero_smul, zero_add, one_smul, ← hB01_PT i j hi hj]
                rw [add_comm (polarMat B₀ i j), ← add_assoc, zmod2_add_self, zero_add]
              simpa only [pf4, heq 1 2 (by decide) (by decide), heq 3 4 (by decide) (by decide),
                heq 1 3 (by decide) (by decide), heq 2 4 (by decide) (by decide),
                heq 1 4 (by decide) (by decide), heq 2 3 (by decide) (by decide)] using hpf2
            have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat B₀) (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 1 2 3 4 hpfB0
            unfold quadRank at hB0r; omega
        · rcases hQ1_pf with hpf1 | hpf2
          · have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat B₀) (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 1 2 3 4
              (by simpa [hpmQ1_eq] using hpf1)
            unfold quadRank at hB0r; omega
          · have hpfB1 : pf4 (polarMat B₁) 1 2 3 4 = 1 := by
              have heq : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → (polarMat Q₁ + rk2F0PT) i j = polarMat B₁ i j := fun i j hi hj => by
                simp only [Matrix.add_apply, hpmQ1_eq, zero_smul, add_zero, one_smul, ← hB01_PT i j hi hj]
                rw [← add_assoc, zmod2_add_self, zero_add]
              simpa only [pf4, heq 1 2 (by decide) (by decide), heq 3 4 (by decide) (by decide),
                heq 1 3 (by decide) (by decide), heq 2 4 (by decide) (by decide),
                heq 1 4 (by decide) (by decide), heq 2 3 (by decide) (by decide)] using hpf2
            have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat B₁) (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 1 2 3 4 hpfB1
            unfold quadRank at hB1r; omega
        · rcases hQ1_nePT4 with ⟨i, j, hi, hj, hne⟩
          apply hne
          have h := hB01_PT i j hi hj
          simpa [hpmQ1_eq] using h
  -- Check if `Q_L`, `Q_R`, or `Q_L + Q_R` has zero polar matrix (i.e. is affine)!
  by_cases hL0' : polarMat Q_L = 0
  · have hL_aff : IsAffine (P5.gateLhs 2) := by
      rw [hL2, add_assoc]; refine isAffine_add hl2 ?_
      exact (isAffine_iff_isQuad_polarMat_zero Q_L).mpr ⟨isQuad_add (isQuad_smul _ hB0q) (isQuad_smul _ hB1q), hL0'⟩
    refine hkill_lin_quad (P5.gateLhs 2) β0 β1
      (P5.gateLhs 2 * r2 + (aF + fC 0 • P5.gateFun 0 + fC 1 • P5.gateFun 1))
      hL_aff (isQuad_add (isAffine_mul_isQuad hL_aff hr2) hQ2_quad) ?_
    rw [hF0_g2, P5.gateFun_eq_mul 2, hR2]; ext y; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
  · by_cases hR0' : polarMat Q_R = 0
    · have hR_aff : IsAffine (P5.gateRhs 2) := by
        rw [hR2, add_assoc]; refine isAffine_add hr2 ?_
        exact (isAffine_iff_isQuad_polarMat_zero Q_R).mpr ⟨isQuad_add (isQuad_smul _ hB0q) (isQuad_smul _ hB1q), hR0'⟩
      refine hkill_lin_quad (P5.gateRhs 2) α0 α1
        (l2 * P5.gateRhs 2 + (aF + fC 0 • P5.gateFun 0 + fC 1 • P5.gateFun 1))
        hR_aff (isQuad_add (isAffine_mul_isQuad hl2 hR_aff) hQ2_quad) ?_
      rw [hF0_g2, P5.gateFun_eq_mul 2, hL2]; ext y; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
    · by_cases hLR0 : polarMat (Q_L + Q_R) = 0
      · have hdiff_aff : IsAffine (Q_L + Q_R) :=
          (isAffine_iff_isQuad_polarMat_zero _).mpr
            ⟨isQuad_add (isQuad_add (isQuad_smul _ hB0q) (isQuad_smul _ hB1q))
              (isQuad_add (isQuad_smul _ hB0q) (isQuad_smul _ hB1q)), hLR0⟩
        let a' : BFun 5 := Q_L + Q_R
        have hQR_eq : Q_R = Q_L + a' := by ext y; simp only [a', Pi.add_apply]; rw [← add_assoc, zmod2_add_self, zero_add]
        refine hkill_lin_quad (l2 + r2 + a' + fun _ => 1) α0 α1
          (l2 * (r2 + a') + (aF + fC 0 • P5.gateFun 0 + fC 1 • P5.gateFun 1))
          (isAffine_add (isAffine_add (isAffine_add hl2 hr2) hdiff_aff) (isAffine_const 1))
          (isQuad_add (isAffine_mul_isQuad hl2 (isAffine_add hr2 hdiff_aff)) hQ2_quad) ?_
        rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]
        ext y; have hQReq := congr_fun hQR_eq y
        simp only [Q_L, Q_R, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hQReq ⊢
        have hsq : (α0 * B₀ y + α1 * B₁ y) * (α0 * B₀ y + α1 * B₁ y) = α0 * B₀ y + α1 * B₁ y := zmod2_mul_self _
        calc (l2 y + α0 * B₀ y + α1 * B₁ y) * (r2 y + β0 * B₀ y + β1 * B₁ y) +
              (aF y + fC 0 * P5.gateFun 0 y + fC 1 * P5.gateFun 1 y)
            = (l2 y + (α0 * B₀ y + α1 * B₁ y)) * (r2 y + (α0 * B₀ y + α1 * B₁ y + a' y)) +
              (aF y + fC 0 * P5.gateFun 0 y + fC 1 * P5.gateFun 1 y) := by rw [add_assoc (r2 y), hQReq]; ring
          _ = (α0 * B₀ y + α1 * B₁ y) * (α0 * B₀ y + α1 * B₁ y) +
              (l2 y + r2 y + a' y) * (α0 * B₀ y + α1 * B₁ y) + l2 y * (r2 y + a' y) +
              (aF y + fC 0 * P5.gateFun 0 y + fC 1 * P5.gateFun 1 y) := by ring
          _ = _ := by rw [hsq]; ring
      · -- Both `polarMat B₀ ≠ 0`, `polarMat B₁ ≠ 0`, AND `IsCubic (B₀ * B₁)`!
        have hB0_ne : polarMat B₀ ≠ 0 := by
          intro h0
          have hL1' : α1 = 1 := by
            rcases zmod2_eq_zero_or_one α1 with rfl | rfl
            · exfalso; apply hL0'; simp [Q_L, polarMat_smul, h0]
            · rfl
          have hR1' : β1 = 1 := by
            rcases zmod2_eq_zero_or_one β1 with rfl | rfl
            · exfalso; apply hR0'; simp [Q_R, polarMat_smul, h0]
            · rfl
          apply hLR0; rw [polarMat_add]; simp [Q_L, Q_R, hL1', hR1', polarMat_add, polarMat_smul, h0]; ext i j; exact zmod2_add_self _
        have hB1_ne : polarMat B₁ ≠ 0 := by
          intro h0
          have hL0'' : α0 = 1 := by
            rcases zmod2_eq_zero_or_one α0 with rfl | rfl
            · exfalso; apply hL0'; simp [Q_L, polarMat_smul, h0]
            · rfl
          have hR0'' : β0 = 1 := by
            rcases zmod2_eq_zero_or_one β0 with rfl | rfl
            · exfalso; apply hR0'; simp [Q_R, polarMat_smul, h0]
            · rfl
          apply hLR0; rw [polarMat_add]; simp [Q_L, Q_R, hL0'', hR0'', polarMat_add, polarMat_smul, h0]; ext i j; exact zmod2_add_self _
        have hQLR_cub : IsCubic (Q_L * Q_R) := by
          have heq : Q_L * Q_R = F₀ + (aF + fC 0 • P5.gateFun 0 + fC 1 • P5.gateFun 1) +
              (l2 * Q_R + r2 * Q_L + l2 * r2) := by
            rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
            simp only [Q_L, Q_R, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc (α0 * B₀ y + α1 * B₁ y) * (β0 * B₀ y + β1 * B₁ y)
                = (α0 * B₀ y + α1 * B₁ y) * (β0 * B₀ y + β1 * B₁ y) +
                  2 * (aF y + fC 0 * P5.gateFun 0 y + fC 1 * P5.gateFun 1 y +
                    l2 y * (β0 * B₀ y + β1 * B₁ y) + r2 y * (α0 * B₀ y + α1 * B₁ y) + l2 y * r2 y) := by
                      rw [h2, zero_mul, add_zero]
              _ = _ := by ring
          rw [heq]
          exact isCubic_add (isCubic_add hF0_cub (isCubic_of_isQuad hQ2_quad))
            (isCubic_add (isCubic_add (isCubic_of_aff_mul_quad hl2 (isQuad_add (isQuad_smul _ hB0q) (isQuad_smul _ hB1q)))
              (isCubic_of_aff_mul_quad hr2 (isQuad_add (isQuad_smul _ hB0q) (isQuad_smul _ hB1q))))
              (isCubic_of_isQuad (isAffine_mul_isQuad hl2 hr2)))
        have hB01_cub : IsCubic (B₀ * B₁) := by
          have hpm0 : polarMat (0 : BFun 5) = 0 := by ext i j; simp [polarMat, polarForm]
          have hdet : α0 * β1 + α1 * β0 = 1 := by
            rcases zmod2_eq_zero_or_one α0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one α1 with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one β0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one β1 with rfl | rfl
            all_goals
              first
              | decide
              | (exfalso; apply hL0'; simp [Q_L, hpm0]; done)
              | (exfalso; apply hR0'; simp [Q_R, hpm0]; done)
              | (exfalso; apply hLR0; rw [polarMat_add]; simp [Q_L, Q_R, polarMat_add]; ext i j; exact zmod2_add_self _)
          have heq : B₀ * B₁ = Q_L * Q_R + (α0 * β0) • B₀ + (α1 * β1) • B₁ := by
            ext y; simp only [Q_L, Q_R, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
            have hsq0 : B₀ y * B₀ y = B₀ y := zmod2_mul_self _
            have hsq1 : B₁ y * B₁ y = B₁ y := zmod2_mul_self _
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc B₀ y * B₁ y = (α0 * β1 + α1 * β0) * (B₀ y * B₁ y) +
                  2 * (α0 * β0 * (B₀ y * B₀ y) + α1 * β1 * (B₁ y * B₁ y)) := by
                    rw [hdet, one_mul, h2, zero_mul, add_zero]
              _ = (α0 * B₀ y + α1 * B₁ y) * (β0 * B₀ y + β1 * B₁ y) + α0 * β0 * (B₀ y * B₀ y) +
                  α1 * β1 * (B₁ y * B₁ y) := by ring
              _ = _ := by rw [hsq0, hsq1]
          rw [heq]; exact isCubic_add (isCubic_add hQLR_cub (isCubic_of_isQuad (isQuad_smul _ hB0q)))
            (isCubic_of_isQuad (isQuad_smul _ hB1q))
        rcases isQuad_rank_le_two_eq_mul_add_aff hB0q hB0r hB0_ne with ⟨u0, v0, a0, hu0ne, hv0ne, huv0ne, ha0, hpmB0, hB0eq⟩
        rcases isQuad_rank_le_two_eq_mul_add_aff hB1q hB1r hB1_ne with ⟨u1, v1, a1, hu1ne, hv1ne, huv1ne, ha1, hpmB1, hB1eq⟩
        have h4cub : IsCubic (fun y : Vec 5 => (0 + u0 ⬝ᵥ y) * (0 + v0 ⬝ᵥ y) * (0 + u1 ⬝ᵥ y) * (0 + v1 ⬝ᵥ y)) := by
          have heq : (fun y : Vec 5 => (0 + u0 ⬝ᵥ y) * (0 + v0 ⬝ᵥ y) * (0 + u1 ⬝ᵥ y) * (0 + v1 ⬝ᵥ y)) =
              B₀ * B₁ + a1 * (fun y => (u0 ⬝ᵥ y) * (v0 ⬝ᵥ y)) + a0 * (fun y => (u1 ⬝ᵥ y) * (v1 ⬝ᵥ y)) + a0 * a1 := by
            rw [hB0eq, hB1eq]; ext y; simp only [Pi.add_apply, Pi.mul_apply, zero_add]
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc u0 ⬝ᵥ y * (v0 ⬝ᵥ y) * (u1 ⬝ᵥ y) * (v1 ⬝ᵥ y)
                = u0 ⬝ᵥ y * (v0 ⬝ᵥ y) * (u1 ⬝ᵥ y) * (v1 ⬝ᵥ y) +
                  2 * (a1 y * (u0 ⬝ᵥ y * (v0 ⬝ᵥ y)) + a0 y * (u1 ⬝ᵥ y * (v1 ⬝ᵥ y)) + a0 y * a1 y) := by
                    rw [h2, zero_mul, add_zero]
              _ = _ := by ring
          rw [heq]
          exact isCubic_add (isCubic_add (isCubic_add hB01_cub
            (isCubic_of_aff_mul_quad ha1 (isAffine_mul_isQuad ⟨0, u0, fun _ => by simp⟩ ⟨0, v0, fun _ => by simp⟩)))
            (isCubic_of_aff_mul_quad ha0 (isAffine_mul_isQuad ⟨0, u1, fun _ => by simp⟩ ⟨0, v1, fun _ => by simp⟩)))
            (isCubic_of_isQuad (isAffine_mul_isQuad ha0 ha1))
        rcases four_aff_mul_isCubic_imp_dep 0 0 0 0 u0 v0 u1 v1 h4cub with ⟨c, hcne, hdep⟩
        let s : Vec 5 := c 0 • u0 + c 1 • v0
        have hs_eq1 : s = c 2 • u1 + c 3 • v1 := by
          calc s = (c 0 • u0 + c 1 • v0 + c 2 • u1 + c 3 • v1) + (c 2 • u1 + c 3 • v1) := by
                ext k; simp only [s, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
                calc c 0 * u0 k + c 1 * v0 k = c 0 * u0 k + c 1 * v0 k + 2 * (c 2 * u1 k + c 3 * v1 k) := by
                      rw [h2, zero_mul, add_zero]
                  _ = _ := by ring
            _ = c 2 • u1 + c 3 • v1 := by rw [hdep, zero_add]
        have hsne : s ≠ 0 := by
          intro hs0
          have h01 : c 0 = 0 ∧ c 1 = 0 := by
            rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;> rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
            · exact ⟨h0, h1⟩
            · exfalso; apply hv0ne; simpa [s, h0, h1] using hs0
            · exfalso; apply hu0ne; simpa [s, h0, h1] using hs0
            · exfalso; apply huv0ne; have : u0 + v0 = 0 := by simpa [s, h0, h1] using hs0
              calc u0 = (u0 + v0) + v0 := by rw [add_assoc, vec_add_self, add_zero]
                _ = v0 := by rw [this, zero_add]
          have h23 : c 2 = 0 ∧ c 3 = 0 := by
            rw [hs0] at hs_eq1
            rcases zmod2_eq_zero_or_one (c 2) with h2 | h2 <;> rcases zmod2_eq_zero_or_one (c 3) with h3 | h3
            · exact ⟨h2, h3⟩
            · exfalso; apply hv1ne; simpa [h2, h3] using hs_eq1.symm
            · exfalso; apply hu1ne; simpa [h2, h3] using hs_eq1.symm
            · exfalso; apply huv1ne; have : u1 + v1 = 0 := by simpa [h2, h3] using hs_eq1.symm
              calc u1 = (u1 + v1) + v1 := by rw [add_assoc, vec_add_self, add_zero]
                _ = v1 := by rw [this, zero_add]
          exact hcne (by ext i; fin_cases i <;> [exact h01.1; exact h01.2; exact h23.1; exact h23.2])
        -- On `{s ⬝ᵥ y = 0}`, BOTH `B₀` and `B₁` agree with affine functions, so `F₀` agrees with a quadratic!
        have hB_aff_on_s : ∀ (u v : Vec 5) (a : BFun 5) (p0 p1 : ZMod 2), IsAffine a →
            s = p0 • u + p1 • v →
            ∃ A : BFun 5, IsAffine A ∧ ∀ y : Vec 5, s ⬝ᵥ y = 0 → ((u ⬝ᵥ y) * (v ⬝ᵥ y) + a y) = A y := by
          intro u v a p0 p1 ha hsp
          rcases zmod2_eq_zero_or_one p0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one p1 with rfl | rfl
          · exfalso; exact hsne (by simpa using hsp)
          · refine ⟨a, ha, fun y hy => ?_⟩
            have hv0 : v ⬝ᵥ y = 0 := by simpa [hsp] using hy
            rw [hv0, mul_zero, zero_add]
          · refine ⟨a, ha, fun y hy => ?_⟩
            have hu0 : u ⬝ᵥ y = 0 := by simpa [hsp] using hy
            rw [hu0, zero_mul, zero_add]
          · refine ⟨(fun y => u ⬝ᵥ y) + a, isAffine_add ⟨0, u, fun _ => by simp⟩ ha, fun y hy => ?_⟩
            have huv : u ⬝ᵥ y + v ⬝ᵥ y = 0 := by simpa [hsp, add_dotProduct] using hy
            have hv_eq : v ⬝ᵥ y = u ⬝ᵥ y := by
              calc v ⬝ᵥ y = u ⬝ᵥ y + (u ⬝ᵥ y + v ⬝ᵥ y) := by rw [← add_assoc, zmod2_add_self, zero_add]
                _ = u ⬝ᵥ y := by rw [huv, add_zero]
            rw [hv_eq, zmod2_mul_self]; rfl
        rcases hB_aff_on_s u0 v0 a0 (c 0) (c 1) ha0 rfl with ⟨A0, hA0, hB0s⟩
        rcases hB_aff_on_s u1 v1 a1 (c 2) (c 3) ha1 hs_eq1 with ⟨A1, hA1, hB1s⟩
        have hs_e0 : s 1 = 0 ∧ s 2 = 0 ∧ s 3 = 0 ∧ s 4 = 0 := by
          by_contra hnot
          have hor : s 1 = 1 ∨ s 2 = 1 ∨ s 3 = 1 ∨ s 4 = 1 := by
            by_cases h1 : s 1 = 1; · exact Or.inl h1
            by_cases h2 : s 2 = 1; · exact Or.inr (Or.inl h2)
            by_cases h3 : s 3 = 1; · exact Or.inr (Or.inr (Or.inl h3))
            by_cases h4 : s 4 = 1; · exact Or.inr (Or.inr (Or.inr h4))
            exact (hnot ⟨(zmod2_eq_zero_or_one _).resolve_right h1, (zmod2_eq_zero_or_one _).resolve_right h2,
              (zmod2_eq_zero_or_one _).resolve_right h3, (zmod2_eq_zero_or_one _).resolve_right h4⟩).elim
          refine hF0_not_quad_hp s 0 hor ⟨(l2 + α0 • A0 + α1 • A1) * (r2 + β0 • A0 + β1 • A1) +
              (aF + fC 0 • P5.gateFun 0 + fC 1 • P5.gateFun 1),
            isQuad_add (isAffine_mul_isQuad (isAffine_add (isAffine_add hl2 (isAffine_smul _ hA0)) (isAffine_smul _ hA1))
              (isAffine_add (isAffine_add hr2 (isAffine_smul _ hA0)) (isAffine_smul _ hA1))) hQ2_quad, fun y hy => ?_⟩
          rw [add_zero] at hy
          rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]
          have h0y : B₀ y = A0 y := by rw [hB0eq]; exact hB0s y hy
          have h1y : B₁ y = A1 y := by rw [hB1eq]; exact hB1s y hy
          simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, h0y, h1y]
        -- Since `s ∈ {e_0}` and `s ∈ span{u0, v0} ∩ span{u1, v1}`, BOTH `polarMat B₀` and `polarMat B₁` vanish on `{1..4}`!
        have hwedge_zero : ∀ (u v : Vec 5) (p0 p1 : ZMod 2), s = p0 • u + p1 • v →
            ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → wedgeMat u v i j = 0 := by
          intro u v p0 p1 hsp i j hi hj
          have hsi : s i = 0 := by fin_cases i <;> [exact (hi rfl).elim; exact hs_e0.1; exact hs_e0.2.1; exact hs_e0.2.2.1; exact hs_e0.2.2.2]
          have hsj : s j = 0 := by fin_cases j <;> [exact (hj rfl).elim; exact hs_e0.1; exact hs_e0.2.1; exact hs_e0.2.2.1; exact hs_e0.2.2.2]
          rcases zmod2_eq_zero_or_one p0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one p1 with rfl | rfl
          · exact (hsne (by simpa using hsp)).elim
          · have hvi : v i = 0 := by simpa [hsp] using hsi
            have hvj : v j = 0 := by simpa [hsp] using hsj
            simp [wedgeMat, hvi, hvj]
          · have hui : u i = 0 := by simpa [hsp] using hsi
            have huj : u j = 0 := by simpa [hsp] using hsj
            simp [wedgeMat, hui, huj]
          · have hui : u i = v i := by
              have h : u i + v i = 0 := by simpa [hsp] using hsi
              calc u i = (u i + v i) + v i := by rw [add_assoc, zmod2_add_self, add_zero]
                _ = v i := by rw [h, zero_add]
            have huj : u j = v j := by
              have h : u j + v j = 0 := by simpa [hsp] using hsj
              calc u j = (u j + v j) + v j := by rw [add_assoc, zmod2_add_self, add_zero]
                _ = v j := by rw [h, zero_add]
            simp only [wedgeMat, hui, huj]; exact zmod2_add_self _
        rcases hQ1_nz4 with ⟨i, j, hi, hj, hij⟩
        rw [hpmQ1_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
          hpmB0, hpmB1, hwedge_zero u0 v0 (c 0) (c 1) rfl i j hi hj,
          hwedge_zero u1 v1 (c 2) (c 3) hs_eq1 i j hi hj] at hij
        simp at hij

private lemma no_3gate_F0_and_Q1_c0e0 (P5 : MCProgram 5 3) (Q₁ F₀ m1 u1 l1 r1 : BFun 5)
    (cL0 cR0 cm1 cu1 : ZMod 2) (wL0 wR0 wm1 wu1 : Vec 5)
    (hwL0 : ∀ x, P5.gateLhs 0 x = cL0 + wL0 ⬝ᵥ x) (hwR0 : ∀ x, P5.gateRhs 0 x = cR0 + wR0 ⬝ᵥ x)
    (hwm1 : ∀ x, m1 x = cm1 + wm1 ⬝ᵥ x) (hwu1 : ∀ x, u1 x = cu1 + wu1 ⬝ᵥ x)
    (hl1 : IsAffine l1) (hr1 : IsAffine r1) (hg0q : IsQuad (P5.gateFun 0))
    (hg1_exp : P5.gateFun 1 = m1 * P5.gateFun 0 + l1 * r1) (hlr1_eq : l1 * r1 = m1 * u1)
    (hF0_cub : IsCubic F₀) (hF0_d0_pm : ∀ i j : Fin 5, polarMat (f2Deriv (Pi.single 0 1) F₀) i j = rk2F0PT i j)
    (hQ1_nz4 : ∃ i j : Fin 5, i ≠ 0 ∧ j ≠ 0 ∧ polarMat Q₁ i j = 1)
    (hpm_g0_Q1 : polarMat (P5.gateFun 0) = polarMat Q₁) (hpm_g0_w : polarMat (P5.gateFun 0) = wedgeMat wL0 wR0)
    (hli3 : ∀ (a b c : ZMod 2), a • wm1 + b • wL0 + c • wR0 = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (ca d' : ZMod 2) (Qq : BFun 5) (hQqq : IsQuad Qq)
    (hEq : F₀ = (fun y => (y 0 + ca) * (P5.gateFun 1 y + d' * P5.gateFun 0 y) + Qq y)) : False := by
  -- Since `F₀` is cubic, `(y 0 + ca) * m1 * L0 * R0` is cubic, so `e_0 ∈ span {wm1, wL0, wR0}`!
  have h4cub : IsCubic (fun y : Vec 5 => (ca + (Pi.single 0 1 : Vec 5) ⬝ᵥ y) * (cm1 + wm1 ⬝ᵥ y) * (cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)) := by
    have heq : (fun y : Vec 5 => (ca + (Pi.single 0 1 : Vec 5) ⬝ᵥ y) * (cm1 + wm1 ⬝ᵥ y) * (cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)) =
        F₀ + Qq + (fun y => y 0 + ca) * (l1 * r1 + d' • P5.gateFun 0) := by
      rw [hEq, hg1_exp, P5.gateFun_eq_mul 0]; ext y
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, single_dotProduct, one_mul, hwm1, hwL0, hwR0]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (ca + y 0) * (cm1 + wm1 ⬝ᵥ y) * (cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)
          = (ca + y 0) * (cm1 + wm1 ⬝ᵥ y) * (cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y) +
            2 * (Qq y + (y 0 + ca) * (l1 y * r1 y + d' * ((cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)))) := by
              rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    rw [heq]
    exact isCubic_add (isCubic_add hF0_cub (isCubic_of_isQuad hQqq))
      (isCubic_of_aff_mul_quad (isAffine_add (isAffine_coord 0) (isAffine_const ca))
        (isQuad_add (isAffine_mul_isQuad hl1 hr1) (isQuad_smul _ hg0q)))
  rcases four_aff_mul_isCubic_imp_dep ca cm1 cL0 cR0 (Pi.single 0 1) wm1 wL0 wR0 h4cub with ⟨c, hcne, hdep⟩
  have hc0_one : c 0 = 1 := by
    rcases zmod2_eq_zero_or_one (c 0) with h0 | h1
    · exfalso; rw [h0, zero_smul, zero_add] at hdep
      have ⟨h1, h2, h3⟩ := hli3 (c 1) (c 2) (c 3) hdep
      exact hcne (by ext i; fin_cases i <;> [exact h0; exact h1; exact h2; exact h3])
    · exact h1
  -- Check `c 1`: if `c 1 = 0`, `wL0, wR0` are dependent mod `e_0`, contradicting `hQ1_nz4`!
  rcases zmod2_eq_zero_or_one (c 1) with hc1 | hc1
  · have hrel_LR : c 2 • wL0 + c 3 • wR0 = Pi.single 0 1 := by
      rw [hc0_one, one_smul, hc1, zero_smul, add_zero] at hdep
      calc c 2 • wL0 + c 3 • wR0 = (Pi.single 0 1 + (c 2 • wL0 + c 3 • wR0)) + Pi.single 0 1 := by
            ext k; simp only [Pi.add_apply]; rw [add_comm (Pi.single 0 1 k), add_assoc, zmod2_add_self, add_zero]
        _ = Pi.single 0 1 := by rw [← add_assoc, hdep, zero_add]
    have hc23 : c 2 = 1 ∨ c 3 = 1 := by
      rcases zmod2_eq_zero_or_one (c 2) with h2 | h2 <;> rcases zmod2_eq_zero_or_one (c 3) with h3 | h3
      · exfalso; rw [h2, h3] at hrel_LR; simp at hrel_LR
        have := congr_fun hrel_LR 0; simp at this
      · exact Or.inr h3
      · exact Or.inl h2
      · exact Or.inl h2
    rcases hQ1_nz4 with ⟨i, j, hi, hj, hij⟩
    rw [← hpm_g0_Q1, hpm_g0_w] at hij
    have hsi : (c 2 • wL0 + c 3 • wR0) i = 0 := by rw [hrel_LR]; simp [hi]
    have hsj : (c 2 • wL0 + c 3 • wR0) j = 0 := by rw [hrel_LR]; simp [hj]
    rcases zmod2_eq_zero_or_one (c 2) with h2 | h2 <;> rcases zmod2_eq_zero_or_one (c 3) with h3 | h3
    · exact (hc23.elim (fun h => zero_ne_one (h2.symm.trans h)) (fun h => zero_ne_one (h3.symm.trans h))).elim
    · rw [h2, h3] at hsi hsj; simp at hsi hsj; simp [wedgeMat, hsi, hsj] at hij
    · rw [h2, h3] at hsi hsj; simp at hsi hsj; simp [wedgeMat, hsi, hsj] at hij
    · rw [h2, h3] at hsi hsj; simp at hsi hsj
      have hli' : wL0 i = wR0 i := by
        calc wL0 i = (wL0 i + wR0 i) + wR0 i := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = wR0 i := by rw [hsi, zero_add]
      have hlj' : wL0 j = wR0 j := by
        calc wL0 j = (wL0 j + wR0 j) + wR0 j := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = wR0 j := by rw [hsj, zero_add]
      simp only [wedgeMat, hli', hlj'] at hij
      rw [zmod2_add_self] at hij; exact zero_ne_one hij
  · -- `c 1 = 1`: `wm1 = e_0 + c 2 • wL0 + c 3 • wR0`!
    -- Restrict `F₀ = (y 0 + ca) * (g1 + d' • g0) + Qq` to `y 0 = ca + 1` vs `y 0 = ca`:
    -- `f2Deriv e_0 F₀` at `(0, c, f, g, h)` equals `(g1 + d' • g0)(ca + 1, c, f, g, h) + aff`,
    -- whose 4×4 `{1..4}` polar matrix is a single rank-2 wedge `(c 2 • wL0 + c 3 • wR0) ∧ ...` ≠ rk2F0PT!
    have hwm1_eq : wm1 = Pi.single 0 1 + c 2 • wL0 + c 3 • wR0 := by
      rw [hc0_one, hc1, one_smul, one_smul] at hdep
      ext k; have hk := congr_fun hdep k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc wm1 k = wm1 k + ((Pi.single 0 (1 : ZMod 2) : Vec 5) k + wm1 k + c 2 * wL0 k + c 3 * wR0 k) := by rw [hk, add_zero]
        _ = ((Pi.single 0 (1 : ZMod 2) : Vec 5) k + c 2 * wL0 k + c 3 * wR0 k) + 2 * wm1 k := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
    -- Compute `G := (g1 + d' • g0) ∘ (y ↦ (ca + 1) • e_0 + (0, y 1, y 2, y 3, y 4))`!
    let proj : Vec 5 →ₗ[ZMod 2] Vec 5 :=
      { toFun := fun y => ![0, y 1, y 2, y 3, y 4]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    let xbase : Vec 5 := (ca + 1) • Pi.single 0 1
    let G : BFun 5 := fun y => P5.gateFun 1 (xbase + proj y) + d' * P5.gateFun 0 (xbase + proj y)
    have hG_eq_d0 : ∀ y : Vec 5, f2Deriv (Pi.single 0 1) F₀ (ca • (Pi.single 0 (1 : ZMod 2) : Vec 5) + proj y) =
        G y + f2Deriv (Pi.single 0 1) Qq (ca • (Pi.single 0 (1 : ZMod 2) : Vec 5) + proj y) := fun y => by
      have hstep : ca • (Pi.single 0 (1 : ZMod 2) : Vec 5) + proj y + Pi.single 0 1 = xbase + proj y := by
        ext k; simp only [xbase, proj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
        fin_cases k <;> simp
      simp only [f2Deriv, hEq, hstep]
      have hx0 : (xbase + proj y) 0 = ca + 1 := by simp [xbase, proj]
      have hy0 : (ca • (Pi.single 0 (1 : ZMod 2) : Vec 5) + proj y) 0 = ca := by simp [proj]
      rw [hx0, hy0]
      have hca1 : ca + 1 + ca = 1 := by rw [add_comm ca 1, add_assoc, zmod2_add_self, add_zero]
      rw [hca1, zmod2_add_self, zero_mul, zero_add, one_mul]; dsimp only [G]; ring
    -- On `xbase + proj y`, `m1` equals `const + c 2 * L0 + c 3 * R0`, so `G` has polar rank ≤ 2!
    let cG : ZMod 2 := cm1 + (ca + 1) + c 2 * cL0 + c 3 * cR0
    have hm1_on : ∀ y : Vec 5, m1 (xbase + proj y) =
        cG + c 2 * P5.gateLhs 0 (xbase + proj y) + c 3 * P5.gateRhs 0 (xbase + proj y) := fun y => by
      rw [hwm1, hwL0, hwR0, hwm1_eq]
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, single_dotProduct, one_mul]
      have hx0 : (xbase + proj y) 0 = ca + 1 := by simp [xbase, proj]
      rw [hx0]; dsimp only [cG]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc cm1 + (ca + 1 + c 2 * wL0 ⬝ᵥ (xbase + proj y) + c 3 * wR0 ⬝ᵥ (xbase + proj y))
          = cm1 + (ca + 1 + c 2 * wL0 ⬝ᵥ (xbase + proj y) + c 3 * wR0 ⬝ᵥ (xbase + proj y)) +
            2 * (c 2 * cL0 + c 3 * cR0) := by rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    have hG_quad : IsQuad G ∧ quadRank G ≤ 2 := by
      let L0p : BFun 5 := fun y => P5.gateLhs 0 (xbase + proj y)
      let R0p : BFun 5 := fun y => P5.gateRhs 0 (xbase + proj y)
      let u1p : BFun 5 := fun y => u1 (xbase + proj y)
      let m1p : BFun 5 := fun y => m1 (xbase + proj y)
      have hL0p : IsAffine L0p := isAffine_comp_affine xbase proj ⟨cL0, wL0, hwL0⟩
      have hR0p : IsAffine R0p := isAffine_comp_affine xbase proj ⟨cR0, wR0, hwR0⟩
      have hu1p : IsAffine u1p := isAffine_comp_affine xbase proj ⟨cu1, wu1, hwu1⟩
      have hm1p : IsAffine m1p := isAffine_comp_affine xbase proj ⟨cm1, wm1, hwm1⟩
      have hG_rew : G = (cG + c 2 + c 3 + d') • (L0p * R0p) + m1p * u1p := by
        ext y; dsimp only [G, L0p, R0p, u1p, m1p]
        rw [hg1_exp, hlr1_eq, P5.gateFun_eq_mul 0]; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
        rw [hm1_on y]
        have hsqL : P5.gateLhs 0 (xbase + proj y) * P5.gateLhs 0 (xbase + proj y) = P5.gateLhs 0 (xbase + proj y) := zmod2_mul_self _
        have hsqR : P5.gateRhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y) = P5.gateRhs 0 (xbase + proj y) := zmod2_mul_self _
        calc (cG + c 2 * P5.gateLhs 0 (xbase + proj y) + c 3 * P5.gateRhs 0 (xbase + proj y)) *
              (P5.gateLhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y)) +
              (cG + c 2 * P5.gateLhs 0 (xbase + proj y) + c 3 * P5.gateRhs 0 (xbase + proj y)) * u1 (xbase + proj y) +
              d' * (P5.gateLhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y))
            = cG * (P5.gateLhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y)) +
              c 2 * ((P5.gateLhs 0 (xbase + proj y) * P5.gateLhs 0 (xbase + proj y)) * P5.gateRhs 0 (xbase + proj y)) +
              c 3 * (P5.gateLhs 0 (xbase + proj y) * (P5.gateRhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y))) +
              d' * (P5.gateLhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y)) +
              (cG + c 2 * P5.gateLhs 0 (xbase + proj y) + c 3 * P5.gateRhs 0 (xbase + proj y)) * u1 (xbase + proj y) := by ring
          _ = _ := by rw [hsqL, hsqR]; ring
      refine ⟨by rw [hG_rew]; exact isQuad_add (isQuad_smul _ (isAffine_mul_isQuad hL0p hR0p)) (isAffine_mul_isQuad hm1p hu1p), ?_⟩
      let k : ZMod 2 := cG + c 2 + c 3 + d'
      rcases zmod2_eq_zero_or_one (c 2) with h2' | h2' <;> rcases zmod2_eq_zero_or_one (c 3) with h3' | h3'
      · have hm1c : m1p = fun _ => cG := funext fun y => by simp [m1p, hm1_on y, h2', h3']
        have hG' : G = k • (L0p * R0p) + cG • u1p := by rw [hG_rew, hm1c]; rfl
        rw [hG', quadRank_add_affine _ _ (isAffine_smul cG hu1p)]
        exact le_trans (quadRank_smul_le k _) (quadRank_aff_mul_le_two hL0p hR0p)
      · have hG' : G = R0p * (k • L0p + u1p) + cG • u1p := by
          rw [hG_rew]; ext y; simp only [m1p, hm1_on y, h2', h3', Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul, k, L0p, R0p, u1p]; ring
        rw [hG', quadRank_add_affine _ _ (isAffine_smul cG hu1p)]
        exact quadRank_aff_mul_le_two hR0p (isAffine_add (isAffine_smul k hL0p) hu1p)
      · have hG' : G = L0p * (k • R0p + u1p) + cG • u1p := by
          rw [hG_rew]; ext y; simp only [m1p, hm1_on y, h2', h3', Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul, k, L0p, R0p, u1p]; ring
        rw [hG', quadRank_add_affine _ _ (isAffine_smul cG hu1p)]
        exact quadRank_aff_mul_le_two hL0p (isAffine_add (isAffine_smul k hR0p) hu1p)
      · have hG' : G = (L0p + R0p) * (k • R0p + u1p) + (cG • u1p + k • R0p) := by
          rw [hG_rew]; ext y
          change k * (L0p y * R0p y) + m1p y * u1p y = (L0p y + R0p y) * (k * R0p y + u1p y) + (cG * u1p y + k * R0p y)
          simp only [m1p, hm1_on y, h2', h3', one_mul, L0p, R0p, u1p]
          have hsqR : P5.gateRhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y) = P5.gateRhs 0 (xbase + proj y) := zmod2_mul_self _
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc k * (P5.gateLhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y)) +
                (cG + P5.gateLhs 0 (xbase + proj y) + P5.gateRhs 0 (xbase + proj y)) * u1 (xbase + proj y)
              = k * (P5.gateLhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y)) +
                (cG + P5.gateLhs 0 (xbase + proj y) + P5.gateRhs 0 (xbase + proj y)) * u1 (xbase + proj y) +
                2 * (k * (P5.gateRhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y))) := by
                  rw [h2, zero_mul, add_zero]
            _ = (P5.gateLhs 0 (xbase + proj y) + P5.gateRhs 0 (xbase + proj y)) * (k * P5.gateRhs 0 (xbase + proj y) + u1 (xbase + proj y)) +
                (cG * u1 (xbase + proj y) + k * (P5.gateRhs 0 (xbase + proj y) * P5.gateRhs 0 (xbase + proj y))) := by ring
            _ = _ := by rw [hsqR]
        rw [hG', quadRank_add_affine _ _ (isAffine_add (isAffine_smul cG hu1p) (isAffine_smul k hR0p))]
        exact quadRank_aff_mul_le_two (isAffine_add hL0p hR0p) (isAffine_add (isAffine_smul k hR0p) hu1p)
    -- Yet on `{1..4}`, `polarMat G = rk2F0PT` (pf4 = 1), contradicting `quadRank G ≤ 2`!
    have hG_PT : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → polarMat G i j = rk2F0PT i j := by
      intro i j hi hj
      have hfn : (fun y : Vec 5 => f2Deriv (Pi.single 0 1) F₀ (ca • Pi.single 0 1 + proj y)) =
          G + (fun y => f2Deriv (Pi.single 0 1) Qq (ca • Pi.single 0 1 + proj y)) := funext hG_eq_d0
      have haffQ : IsAffine (fun y => f2Deriv (Pi.single 0 1) Qq (ca • Pi.single 0 1 + proj y)) :=
        isAffine_comp_affine _ proj (isQuad_f2Deriv_isAffine hQqq (Pi.single 0 1))
      have hpm := congr_fun (congr_fun (congrArg polarMat hfn) i) j
      rw [polarMat_add, (isAffine_iff_isQuad_polarMat_zero _).mp haffQ |>.2, add_zero] at hpm
      have hproj_i : proj (Pi.single i 1) = Pi.single i 1 := by
        ext k; fin_cases i
        · exact (hi rfl).elim
        all_goals (fin_cases k <;> decide)
      have hproj_j : proj (Pi.single j 1) = Pi.single j 1 := by
        ext k; fin_cases j
        · exact (hj rfl).elim
        all_goals (fin_cases k <;> decide)
      have hlhs : polarMat (fun y => f2Deriv (Pi.single 0 1) F₀ (ca • Pi.single 0 1 + proj y)) i j =
          polarMat (f2Deriv (Pi.single 0 1) F₀) i j := by
        have hcomp := polarMat_comp_affine (ca • Pi.single 0 1) proj (hF0_cub (Pi.single 0 1))
        rw [hcomp]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat, hproj_i, hproj_j]
        rw [Finset.sum_eq_single j]
        · simp only [Pi.single_apply, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single i]
          · simp
          · intro r _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro r _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [← hpm, hlhs, hF0_d0_pm]
    have hpf1 : pf4 (polarMat G) 1 2 3 4 = 1 := by
      simp only [pf4, hG_PT 1 2 (by decide) (by decide), hG_PT 3 4 (by decide) (by decide),
        hG_PT 1 3 (by decide) (by decide), hG_PT 2 4 (by decide) (by decide),
        hG_PT 1 4 (by decide) (by decide), hG_PT 2 3 (by decide) (by decide)]
      decide
    have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat G) (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 1 2 3 4 hpf1
    have hle2 := hG_quad.2; unfold quadRank at hle2; omega

private lemma no_3gate_F0_and_Q1_nonquad1 (P5 : MCProgram 5 3) (Q₁ F₀ l1 r1 m1 : BFun 5)
    (d1 d2 : ZMod 2)
    (hQ1_q : IsQuad Q₁) (hQ1_nz4 : ∃ i j : Fin 5, i ≠ 0 ∧ j ≠ 0 ∧ polarMat Q₁ i j = 1)
    (hF0_cub : IsCubic F₀) (hF0_d0_pm : ∀ i j : Fin 5, polarMat (f2Deriv (Pi.single 0 1) F₀) i j = rk2F0PT i j)
    (hF0_not_quad_hp : ∀ (u : Vec 5) (cu : ZMod 2), (u 1 = 1 ∨ u 2 = 1 ∨ u 3 = 1 ∨ u 4 = 1) →
      ¬ ∃ Qq : BFun 5, IsQuad Qq ∧ ∀ y : Vec 5, u ⬝ᵥ y + cu = 0 → F₀ y = Qq y)
    (hF0_not_m_rk2 : ∀ (m B Qq : BFun 5), IsAffine m → IsQuad B → quadRank B ≤ 2 → IsQuad Qq →
      F₀ ≠ m * B + Qq)
    (hL0 : IsAffine (P5.gateLhs 0)) (hR0 : IsAffine (P5.gateRhs 0))
    (hg0q : IsQuad (P5.gateFun 0)) (hg0rk : quadRank (P5.gateFun 0) ≤ 2)
    (hws2 : ∀ g ∈ wireSpan P5 2, ∃ (a' : BFun 5) (d0 d1 : ZMod 2),
      IsAffine a' ∧ g = a' + d0 • P5.gateFun 0 + d1 • P5.gateFun 1)
    (hl1 : IsAffine l1) (hr1 : IsAffine r1)
    (hm1_def : m1 = d1 • r1 + d2 • l1 + fun _ => d1 * d2) (hm1 : IsAffine m1)
    (hg1_exp : P5.gateFun 1 = m1 * P5.gateFun 0 + l1 * r1)
    (aF : BFun 5) (fC : Fin 3 → ZMod 2) (haF : IsAffine aF)
    (hFeq : F₀ = aF + ∑ t : Fin 3, fC t • P5.gateFun t)
    (aQ : BFun 5) (qC : Fin 3 → ZMod 2) (haQ : IsAffine aQ)
    (hQeq : Q₁ = aQ + ∑ t : Fin 3, qC t • P5.gateFun t)
    (hf2 : fC 2 = 1) (hq2 : qC 2 = 0) (hq1 : ¬ IsQuad (P5.gateFun 1)) : False := by
  have hq1_zero : qC 1 = 0 := by
    rcases zmod2_eq_zero_or_one (qC 1) with h0 | h1; exact h0
    exfalso; apply hq1
    have heq : P5.gateFun 1 = Q₁ + aQ + qC 0 • P5.gateFun 0 := by
      rw [hQeq, Fin.sum_univ_three, hq2, h1]; ext y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc P5.gateFun 1 y = P5.gateFun 1 y + 2 * (aQ y + qC 0 * P5.gateFun 0 y) := by rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    rw [heq]; exact isQuad_add (isQuad_add hQ1_q (isQuad_of_isAffine haQ)) (isQuad_smul _ hg0q)
  have hq0_one : qC 0 = 1 := by
    rcases zmod2_eq_zero_or_one (qC 0) with h0 | h1
    · exfalso; rcases hQ1_nz4 with ⟨i, j, _, _, hij⟩
      have hQaff : IsAffine Q₁ := by rw [hQeq, Fin.sum_univ_three, h0, hq1_zero, hq2]; simpa using haQ
      rw [(isAffine_iff_isQuad_polarMat_zero Q₁).mp hQaff |>.2] at hij; exact zero_ne_one hij
    · exact h1
  have hpm_g0_Q1 : polarMat (P5.gateFun 0) = polarMat Q₁ := by
    rw [hQeq, Fin.sum_univ_three, hq0_one, hq1_zero, hq2, zero_smul, zero_smul, add_zero, add_zero, one_smul,
      polarMat_add, (isAffine_iff_isQuad_polarMat_zero aQ).mp haQ |>.2, zero_add]
  have hdne : d1 ≠ 0 ∨ d2 ≠ 0 := by
    by_contra h0; push Not at h0; apply hq1
    have : P5.gateFun 1 = l1 * r1 := by rw [hg1_exp]; ext y; simp [hm1_def, h0.1, h0.2]
    rw [this]; exact isAffine_mul_isQuad hl1 hr1
  -- Factor `l1 * r1 = m1 * u1` identically!
  have hex_u1 : ∃ u1 : BFun 5, IsAffine u1 ∧ l1 * r1 = m1 * u1 := by
    rcases zmod2_eq_zero_or_one d1 with rfl | rfl <;> rcases zmod2_eq_zero_or_one d2 with rfl | rfl
    · exact (hdne.elim (fun h => h rfl) (fun h => h rfl)).elim
    · exact ⟨r1, hr1, by ext y; simp [hm1_def]⟩
    · exact ⟨l1, hl1, by ext y; simp [hm1_def, mul_comm]⟩
    · refine ⟨l1, hl1, ?_⟩; ext y; simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, hm1_def]
      have hsq : l1 y * l1 y = l1 y := zmod2_mul_self _
      calc l1 y * r1 y = l1 y * r1 y + (l1 y * l1 y + l1 y) := by rw [hsq, zmod2_add_self, add_zero]
        _ = (r1 y + l1 y + 1) * l1 y := by ring
  rcases hex_u1 with ⟨u1, hu1, hlr1_eq⟩
  have hg1_fac : P5.gateFun 1 = m1 * (P5.gateFun 0 + u1) := by
    rw [hg1_exp, hlr1_eq]; ext y; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rcases hL0 with ⟨cL0, wL0, hwL0⟩
  rcases hR0 with ⟨cR0, wR0, hwR0⟩
  rcases hm1 with ⟨cm1, wm1, hwm1⟩
  rcases hu1 with ⟨cu1, wu1, hwu1⟩
  have hpm_g0_w : polarMat (P5.gateFun 0) = wedgeMat wL0 wR0 := by
    rw [P5.gateFun_eq_mul 0]; ext a b
    simp only [polarMat, polarForm, Pi.mul_apply, hwL0, hwR0, wedgeMat,
      dotProduct_add, dotProduct_zero, dotProduct_single, mul_one, add_zero]
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc _ = wL0 a * wR0 b + wR0 a * wL0 b +
          2 * (2 * cL0 * cR0 + cL0 * wR0 a + cL0 * wR0 b + cR0 * wL0 a + cR0 * wL0 b + wL0 a * wR0 a + wL0 b * wR0 b) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  -- Show `{wm1, wL0, wR0}` are linearly independent (since `¬ IsQuad g1`)!
  have hli3 : ∀ (a b c : ZMod 2), a • wm1 + b • wL0 + c • wR0 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c hsum
    have hbad : ∀ (a b c : ZMod 2), a • wm1 + b • wL0 + c • wR0 = 0 → (a = 1 ∨ b = 1 ∨ c = 1) → False := by
      intro a b c hsum hor
      have hq : IsQuad (m1 * P5.gateFun 0) := by
        have hrel : ∀ y : Vec 5, a * (wm1 ⬝ᵥ y) + b * (wL0 ⬝ᵥ y) + c * (wR0 ⬝ᵥ y) = 0 := fun y => by
          have := congrArg (fun v => v ⬝ᵥ y) hsum
          simpa [add_dotProduct, smul_dotProduct, zero_dotProduct] using this
        have hquad_of : ∀ (f1 f2 f3 : BFun 5) (p q r : ZMod 2), IsAffine f1 → IsAffine f2 → IsAffine f3 →
            (∀ y, f1 y = p + q * f2 y + r * f3 y) → IsQuad (f1 * (f2 * f3)) := by
          intro f1 f2 f3 p q r _ hf2' hf3' hf1eq
          have heq : f1 * (f2 * f3) = (p + q + r) • (f2 * f3) := by
            ext y; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hf1eq y]
            have hsq2 : f2 y * f2 y = f2 y := zmod2_mul_self _
            have hsq3 : f3 y * f3 y = f3 y := zmod2_mul_self _
            calc (p + q * f2 y + r * f3 y) * (f2 y * f3 y)
                = p * (f2 y * f3 y) + q * ((f2 y * f2 y) * f3 y) + r * (f2 y * (f3 y * f3 y)) := by ring
              _ = (p + q + r) * (f2 y * f3 y) := by rw [hsq2, hsq3]; ring
          rw [heq]; exact isQuad_smul _ (isAffine_mul_isQuad hf2' hf3')
        rw [P5.gateFun_eq_mul 0]
        rcases hor with rfl | rfl | rfl
        · refine hquad_of m1 (P5.gateLhs 0) (P5.gateRhs 0) (cm1 + b * cL0 + c * cR0) b c ⟨cm1, wm1, hwm1⟩ ⟨cL0, wL0, hwL0⟩ ⟨cR0, wR0, hwR0⟩ (fun y => ?_)
          have h := hrel y; simp only [one_mul] at h
          rw [hwm1, hwL0, hwR0]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc cm1 + wm1 ⬝ᵥ y
              = cm1 + wm1 ⬝ᵥ y + (wm1 ⬝ᵥ y + b * wL0 ⬝ᵥ y + c * wR0 ⬝ᵥ y) + 2 * (b * cL0 + c * cR0) := by
                  rw [h, add_zero, h2, zero_mul, add_zero]
            _ = (cm1 + b * cL0 + c * cR0) + b * (cL0 + wL0 ⬝ᵥ y) + c * (cR0 + wR0 ⬝ᵥ y) + 2 * (wm1 ⬝ᵥ y) := by ring
            _ = (cm1 + b * cL0 + c * cR0) + b * (cL0 + wL0 ⬝ᵥ y) + c * (cR0 + wR0 ⬝ᵥ y) := by rw [h2, zero_mul, add_zero]
        · have : m1 * (P5.gateLhs 0 * P5.gateRhs 0) = P5.gateLhs 0 * (m1 * P5.gateRhs 0) := by ext y; simp only [Pi.mul_apply]; ring
          rw [this]
          refine hquad_of (P5.gateLhs 0) m1 (P5.gateRhs 0) (cL0 + a * cm1 + c * cR0) a c ⟨cL0, wL0, hwL0⟩ ⟨cm1, wm1, hwm1⟩ ⟨cR0, wR0, hwR0⟩ (fun y => ?_)
          have h := hrel y; simp only [one_mul] at h
          rw [hwm1, hwL0, hwR0]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc cL0 + wL0 ⬝ᵥ y
              = cL0 + wL0 ⬝ᵥ y + (a * wm1 ⬝ᵥ y + wL0 ⬝ᵥ y + c * wR0 ⬝ᵥ y) + 2 * (a * cm1 + c * cR0) := by
                  rw [h, add_zero, h2, zero_mul, add_zero]
            _ = (cL0 + a * cm1 + c * cR0) + a * (cm1 + wm1 ⬝ᵥ y) + c * (cR0 + wR0 ⬝ᵥ y) + 2 * (wL0 ⬝ᵥ y) := by ring
            _ = (cL0 + a * cm1 + c * cR0) + a * (cm1 + wm1 ⬝ᵥ y) + c * (cR0 + wR0 ⬝ᵥ y) := by rw [h2, zero_mul, add_zero]
        · have : m1 * (P5.gateLhs 0 * P5.gateRhs 0) = P5.gateRhs 0 * (m1 * P5.gateLhs 0) := by ext y; simp only [Pi.mul_apply]; ring
          rw [this]
          refine hquad_of (P5.gateRhs 0) m1 (P5.gateLhs 0) (cR0 + a * cm1 + b * cL0) a b ⟨cR0, wR0, hwR0⟩ ⟨cm1, wm1, hwm1⟩ ⟨cL0, wL0, hwL0⟩ (fun y => ?_)
          have h := hrel y; simp only [one_mul] at h
          rw [hwm1, hwL0, hwR0]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc cR0 + wR0 ⬝ᵥ y
              = cR0 + wR0 ⬝ᵥ y + (a * wm1 ⬝ᵥ y + b * wL0 ⬝ᵥ y + wR0 ⬝ᵥ y) + 2 * (a * cm1 + b * cL0) := by
                  rw [h, add_zero, h2, zero_mul, add_zero]
            _ = (cR0 + a * cm1 + b * cL0) + a * (cm1 + wm1 ⬝ᵥ y) + b * (cL0 + wL0 ⬝ᵥ y) + 2 * (wR0 ⬝ᵥ y) := by ring
            _ = (cR0 + a * cm1 + b * cL0) + a * (cm1 + wm1 ⬝ᵥ y) + b * (cL0 + wL0 ⬝ᵥ y) := by rw [h2, zero_mul, add_zero]
      apply hq1; rw [hg1_exp]; exact isQuad_add hq (isAffine_mul_isQuad hl1 hr1)
    rcases zmod2_eq_zero_or_one a with ha | ha <;> rcases zmod2_eq_zero_or_one b with hb | hb <;>
      rcases zmod2_eq_zero_or_one c with hc | hc
    · exact ⟨ha, hb, hc⟩
    · exact (hbad a b c hsum (Or.inr (Or.inr hc))).elim
    · exact (hbad a b c hsum (Or.inr (Or.inl hb))).elim
    · exact (hbad a b c hsum (Or.inr (Or.inl hb))).elim
    · exact (hbad a b c hsum (Or.inl ha)).elim
    · exact (hbad a b c hsum (Or.inl ha)).elim
    · exact (hbad a b c hsum (Or.inl ha)).elim
    · exact (hbad a b c hsum (Or.inl ha)).elim
  -- Expand `L₂ = α • g1 + (aA + cA • g0)` and `R₂ = β • g1 + (aB + cB • g0)`!
  rcases hws2 _ (gateLhs_mem_wireSpan P5 2) with ⟨aA, cA, α, haA, hL2⟩
  rcases hws2 _ (gateRhs_mem_wireSpan P5 2) with ⟨aB, cB, β, haB, hR2⟩
  -- Helper: if `F₀` agrees with a quadratic on `{s ⬝ᵥ y + cs = 0}` for `s ∈ {wL0, wR0, wL0 + wR0}`, contradict `hQ1_nz4`!
  have hkill_s_in_g0 : ∀ (p0 p1 : ZMod 2) (cs : ZMod 2), (p0 = 1 ∨ p1 = 1) →
      (∃ Qq : BFun 5, IsQuad Qq ∧ ∀ y : Vec 5, (p0 • wL0 + p1 • wR0) ⬝ᵥ y + cs = 0 → F₀ y = Qq y) → False := by
    intro p0 p1 cs hp hquad
    let s : Vec 5 := p0 • wL0 + p1 • wR0
    have hs14 : s 1 = 0 ∧ s 2 = 0 ∧ s 3 = 0 ∧ s 4 = 0 := by
      by_contra hnot
      have hor : s 1 = 1 ∨ s 2 = 1 ∨ s 3 = 1 ∨ s 4 = 1 := by
        by_cases h1 : s 1 = 1; · exact Or.inl h1
        by_cases h2 : s 2 = 1; · exact Or.inr (Or.inl h2)
        by_cases h3 : s 3 = 1; · exact Or.inr (Or.inr (Or.inl h3))
        by_cases h4 : s 4 = 1; · exact Or.inr (Or.inr (Or.inr h4))
        exact (hnot ⟨(zmod2_eq_zero_or_one _).resolve_right h1, (zmod2_eq_zero_or_one _).resolve_right h2,
          (zmod2_eq_zero_or_one _).resolve_right h3, (zmod2_eq_zero_or_one _).resolve_right h4⟩).elim
      exact hF0_not_quad_hp s cs hor hquad
    rcases hQ1_nz4 with ⟨i, j, hi, hj, hij⟩
    rw [← hpm_g0_Q1, hpm_g0_w] at hij
    have hsi : s i = 0 := by fin_cases i <;> [exact (hi rfl).elim; exact hs14.1; exact hs14.2.1; exact hs14.2.2.1; exact hs14.2.2.2]
    have hsj : s j = 0 := by fin_cases j <;> [exact (hj rfl).elim; exact hs14.1; exact hs14.2.1; exact hs14.2.2.1; exact hs14.2.2.2]
    rcases zmod2_eq_zero_or_one p0 with rfl | rfl <;> rcases zmod2_eq_zero_or_one p1 with rfl | rfl
    · exact (hp.elim (fun h => zero_ne_one h) (fun h => zero_ne_one h)).elim
    · have hri : wR0 i = 0 := by simpa [s] using hsi
      have hrj : wR0 j = 0 := by simpa [s] using hsj
      simp [wedgeMat, hri, hrj] at hij
    · have hli' : wL0 i = 0 := by simpa [s] using hsi
      have hlj' : wL0 j = 0 := by simpa [s] using hsj
      simp [wedgeMat, hli', hlj'] at hij
    · have hli' : wL0 i = wR0 i := by
        have h : wL0 i + wR0 i = 0 := by simpa [s] using hsi
        calc wL0 i = (wL0 i + wR0 i) + wR0 i := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = wR0 i := by rw [h, zero_add]
      have hlj' : wL0 j = wR0 j := by
        have h : wL0 j + wR0 j = 0 := by simpa [s] using hsj
        calc wL0 j = (wL0 j + wR0 j) + wR0 j := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = wR0 j := by rw [h, zero_add]
      simp only [wedgeMat, hli', hlj'] at hij
      rw [zmod2_add_self] at hij; exact zero_ne_one hij
  -- Helper for `F₀ = g1 * (ã + c̃ • g0) + m_AB * g0 + Q_base`!
  -- Unified refutation of `F₀ = g1 * (ã + c̃ • g0) + m_AB * g0 + Q_base` when `c̃ = 1`, AND `F₀ = (y 0 + c_a) * (g1 + d' • g0) + Q_quad` when `c̃ = 0`!
  -- Helper for the `c̃ = 1` branch: `F₀ = g1 * (ã + g0) + m_AB * g0 + Q_base`!
  have hkill_c1 : ∀ (aT mAB Qbase : BFun 5), IsAffine aT → IsAffine mAB → IsQuad Qbase →
      F₀ = P5.gateFun 1 * (aT + P5.gateFun 0) + mAB * P5.gateFun 0 + Qbase → False := by
    intro aT mAB Qbase haT hmAB hQbase hEq
    -- Expand `g1 * (aT + g0) = m1 * (aT + u1 + 1) * g0 + m1 * u1 * aT`!
    have hprod : P5.gateFun 1 * (aT + P5.gateFun 0) =
        m1 * (aT + u1 + fun _ => 1) * P5.gateFun 0 + m1 * u1 * aT := by
      rw [hg1_fac]; ext y; simp only [Pi.mul_apply, Pi.add_apply]
      have hsq : P5.gateFun 0 y * P5.gateFun 0 y = P5.gateFun 0 y := zmod2_mul_self _
      calc m1 y * (P5.gateFun 0 y + u1 y) * (aT y + P5.gateFun 0 y)
          = m1 y * (aT y + u1 y) * P5.gateFun 0 y + m1 y * (P5.gateFun 0 y * P5.gateFun 0 y) + m1 y * u1 y * aT y := by ring
        _ = _ := by rw [hsq]; ring
    rcases haT with ⟨caT, waT, hwaT⟩
    let wB : Vec 5 := waT + wu1
    let cB : ZMod 2 := caT + cu1 + 1
    have h4cub : IsCubic (fun y : Vec 5 => (cm1 + wm1 ⬝ᵥ y) * (cB + wB ⬝ᵥ y) * (cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)) := by
      have heq : (fun y : Vec 5 => (cm1 + wm1 ⬝ᵥ y) * (cB + wB ⬝ᵥ y) * (cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)) =
          F₀ + m1 * (u1 * aT) + mAB * P5.gateFun 0 + Qbase := by
        rw [hEq, hprod, P5.gateFun_eq_mul 0]; ext y
        simp only [Pi.add_apply, Pi.mul_apply, hwm1, hwaT, hwu1, hwL0, hwR0, wB, cB, add_dotProduct]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc (cm1 + wm1 ⬝ᵥ y) * (caT + cu1 + 1 + (waT ⬝ᵥ y + wu1 ⬝ᵥ y)) * (cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)
            = (cm1 + wm1 ⬝ᵥ y) * (caT + waT ⬝ᵥ y + (cu1 + wu1 ⬝ᵥ y) + 1) * ((cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)) +
              2 * ((cm1 + wm1 ⬝ᵥ y) * (cu1 + wu1 ⬝ᵥ y) * (caT + waT ⬝ᵥ y) + mAB y * ((cL0 + wL0 ⬝ᵥ y) * (cR0 + wR0 ⬝ᵥ y)) + Qbase y) := by
                rw [h2, zero_mul, add_zero]; ring
          _ = _ := by ring
      rw [heq]
      exact isCubic_add (isCubic_add (isCubic_add hF0_cub
        (isCubic_of_aff_mul_quad ⟨cm1, wm1, hwm1⟩ (isAffine_mul_isQuad ⟨cu1, wu1, hwu1⟩ ⟨caT, waT, hwaT⟩)))
        (isCubic_of_aff_mul_quad hmAB hg0q)) (isCubic_of_isQuad hQbase)
    rcases four_aff_mul_isCubic_imp_dep cm1 cB cL0 cR0 wm1 wB wL0 wR0 h4cub with ⟨c, hcne, hdep⟩
    have hc1_one : c 1 = 1 := by
      rcases zmod2_eq_zero_or_one (c 1) with h0 | h1
      · exfalso; rw [h0, zero_smul, add_zero] at hdep
        have ⟨h0', h2', h3'⟩ := hli3 (c 0) (c 2) (c 3) hdep
        exact hcne (by ext i; fin_cases i <;> [exact h0'; exact h0; exact h2'; exact h3'])
      · exact h1
    -- Hence `aT = u1 + c_0 + c 0 * m1 + c 2 * L0 + c 3 * R0`!
    let c_0 : ZMod 2 := caT + cu1 + c 0 * cm1 + c 2 * cL0 + c 3 * cR0
    have haT_eq : ∀ y : Vec 5, aT y = u1 y + c_0 + c 0 * m1 y + c 2 * P5.gateLhs 0 y + c 3 * P5.gateRhs 0 y := fun y => by
      have hdot := congrArg (fun v => v ⬝ᵥ y) hdep
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, hc1_one, one_mul, wB] at hdot
      rw [hwaT, hwu1, hwm1, hwL0, hwR0]; dsimp only [c_0]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc caT + waT ⬝ᵥ y
          = caT + waT ⬝ᵥ y + (c 0 * wm1 ⬝ᵥ y + (waT ⬝ᵥ y + wu1 ⬝ᵥ y) + c 2 * wL0 ⬝ᵥ y + c 3 * wR0 ⬝ᵥ y) +
            2 * (cu1 + c 0 * cm1 + c 2 * cL0 + c 3 * cR0) := by rw [hdot, add_zero, h2, zero_mul, add_zero]
        _ = (cu1 + wu1 ⬝ᵥ y) + (caT + cu1 + c 0 * cm1 + c 2 * cL0 + c 3 * cR0) +
            c 0 * (cm1 + wm1 ⬝ᵥ y) + c 2 * (cL0 + wL0 ⬝ᵥ y) + c 3 * (cR0 + wR0 ⬝ᵥ y) + 2 * (waT ⬝ᵥ y) := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
    -- Simplify `m1 * u1 * aT = m1 * u1 * (1 + c_0 + c 0 + c 2 * L0 + c 3 * R0)` AND `m1 * (aT + u1 + 1) * g0 = const * m1 * g0`!
    have hF0_simp : ∀ y : Vec 5, F₀ y =
        ((1 + c_0 + c 0 + c 2 + c 3) * m1 y + mAB y) * P5.gateFun 0 y +
        (c 2 * P5.gateLhs 0 y + c 3 * P5.gateRhs 0 y) * (m1 y * u1 y) +
        ((1 + c_0 + c 0) * (m1 y * u1 y) + Qbase y) := fun y => by
      rw [hEq, hprod]; simp only [Pi.add_apply, Pi.mul_apply, haT_eq y]
      have hsqm : m1 y * m1 y = m1 y := zmod2_mul_self _
      have hsqu : u1 y * u1 y = u1 y := zmod2_mul_self _
      have hsqL : P5.gateLhs 0 y * P5.gateLhs 0 y = P5.gateLhs 0 y := zmod2_mul_self _
      have hsqR : P5.gateRhs 0 y * P5.gateRhs 0 y = P5.gateRhs 0 y := zmod2_mul_self _
      have hg0p : P5.gateFun 0 y = P5.gateLhs 0 y * P5.gateRhs 0 y := congr_fun (P5.gateFun_eq_mul 0) y
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      have hp1 : m1 y * (u1 y + c_0 + c 0 * m1 y + c 2 * P5.gateLhs 0 y + c 3 * P5.gateRhs 0 y + u1 y + 1) * P5.gateFun 0 y =
          (1 + c_0 + c 0 + c 2 + c 3) * m1 y * P5.gateFun 0 y := by
        rw [hg0p]
        calc m1 y * (u1 y + c_0 + c 0 * m1 y + c 2 * P5.gateLhs 0 y + c 3 * P5.gateRhs 0 y + u1 y + 1) *
              (P5.gateLhs 0 y * P5.gateRhs 0 y)
            = (1 + c_0) * m1 y * (P5.gateLhs 0 y * P5.gateRhs 0 y) +
              c 0 * (m1 y * m1 y) * (P5.gateLhs 0 y * P5.gateRhs 0 y) +
              c 2 * m1 y * ((P5.gateLhs 0 y * P5.gateLhs 0 y) * P5.gateRhs 0 y) +
              c 3 * m1 y * (P5.gateLhs 0 y * (P5.gateRhs 0 y * P5.gateRhs 0 y)) +
              2 * (m1 y * u1 y * (P5.gateLhs 0 y * P5.gateRhs 0 y)) := by ring
          _ = _ := by rw [hsqm, hsqL, hsqR, h2, zero_mul, add_zero]; ring
      have hp2 : m1 y * u1 y * (u1 y + c_0 + c 0 * m1 y + c 2 * P5.gateLhs 0 y + c 3 * P5.gateRhs 0 y) =
          (c 2 * P5.gateLhs 0 y + c 3 * P5.gateRhs 0 y) * (m1 y * u1 y) + (1 + c_0 + c 0) * (m1 y * u1 y) := by
        calc m1 y * u1 y * (u1 y + c_0 + c 0 * m1 y + c 2 * P5.gateLhs 0 y + c 3 * P5.gateRhs 0 y)
            = m1 y * (u1 y * u1 y) + c_0 * (m1 y * u1 y) + c 0 * ((m1 y * m1 y) * u1 y) +
              (c 2 * P5.gateLhs 0 y + c 3 * P5.gateRhs 0 y) * (m1 y * u1 y) := by ring
          _ = _ := by rw [hsqm, hsqu]; ring
      rw [hp1, hp2]; ring
    -- Split on `(c 2, c 3)`:
    rcases zmod2_eq_zero_or_one (c 2) with hc2 | hc2 <;> rcases zmod2_eq_zero_or_one (c 3) with hc3 | hc3
    · apply hF0_not_m_rk2 ((1 + c_0 + c 0) • m1 + mAB) (P5.gateFun 0) ((1 + c_0 + c 0) • (m1 * u1) + Qbase)
        (isAffine_add (isAffine_smul _ ⟨cm1, wm1, hwm1⟩) hmAB) hg0q hg0rk
        (isQuad_add (isQuad_smul _ (isAffine_mul_isQuad ⟨cm1, wm1, hwm1⟩ ⟨cu1, wu1, hwu1⟩)) hQbase)
      ext y; rw [hF0_simp y, hc2, hc3]; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
    · -- `c 2 = 0, c 3 = 1`: on `{R0 y = 0}` (`wR0 ⬝ᵥ y + cR0 = 0`), `F₀` is quadratic!
      refine hkill_s_in_g0 0 1 cR0 (Or.inr rfl) ⟨(1 + c_0 + c 0) • (m1 * u1) + Qbase,
        isQuad_add (isQuad_smul _ (isAffine_mul_isQuad ⟨cm1, wm1, hwm1⟩ ⟨cu1, wu1, hwu1⟩)) hQbase, fun y hy => ?_⟩
      have hR0z : P5.gateRhs 0 y = 0 := by rw [hwR0]; simpa [add_comm] using hy
      have hg0z : P5.gateFun 0 y = 0 := by rw [P5.gateFun_eq_mul 0]; simp [hR0z]
      rw [hF0_simp y, hc2, hc3, hR0z, hg0z]; simp
    · -- `c 2 = 1, c 3 = 0`: on `{L0 y = 0}` (`wL0 ⬝ᵥ y + cL0 = 0`), `F₀` is quadratic!
      refine hkill_s_in_g0 1 0 cL0 (Or.inl rfl) ⟨(1 + c_0 + c 0) • (m1 * u1) + Qbase,
        isQuad_add (isQuad_smul _ (isAffine_mul_isQuad ⟨cm1, wm1, hwm1⟩ ⟨cu1, wu1, hwu1⟩)) hQbase, fun y hy => ?_⟩
      have hL0z : P5.gateLhs 0 y = 0 := by rw [hwL0]; simpa [add_comm] using hy
      have hg0z : P5.gateFun 0 y = 0 := by rw [P5.gateFun_eq_mul 0]; simp [hL0z]
      rw [hF0_simp y, hc2, hc3, hL0z, hg0z]; simp
    · -- `c 2 = 1, c 3 = 1`: on `{L0 y + R0 y = 0}` (`(wL0+wR0)·y + (cL0+cR0) = 0`), `g0 = L0` (affine) & `L0+R0 = 0`!
      refine hkill_s_in_g0 1 1 (cL0 + cR0) (Or.inl rfl)
        ⟨((1 + c_0 + c 0) • m1 + mAB) * P5.gateLhs 0 + (1 + c_0 + c 0) • (m1 * u1) + Qbase,
         isQuad_add (isQuad_add (isAffine_mul_isQuad (isAffine_add (isAffine_smul _ ⟨cm1, wm1, hwm1⟩) hmAB) ⟨cL0, wL0, hwL0⟩)
           (isQuad_smul _ (isAffine_mul_isQuad ⟨cm1, wm1, hwm1⟩ ⟨cu1, wu1, hwu1⟩))) hQbase, fun y hy => ?_⟩
      have hLRz : P5.gateLhs 0 y + P5.gateRhs 0 y = 0 := by
        rw [hwL0, hwR0]; simp only [one_smul, add_dotProduct] at hy
        calc cL0 + wL0 ⬝ᵥ y + (cR0 + wR0 ⬝ᵥ y) = wL0 ⬝ᵥ y + wR0 ⬝ᵥ y + (cL0 + cR0) := by ring
          _ = 0 := hy
      have hReqL : P5.gateRhs 0 y = P5.gateLhs 0 y := by
        calc P5.gateRhs 0 y = P5.gateLhs 0 y + (P5.gateLhs 0 y + P5.gateRhs 0 y) := by
              rw [← add_assoc, zmod2_add_self, zero_add]
          _ = P5.gateLhs 0 y := by rw [hLRz, add_zero]
      have hg0L : P5.gateFun 0 y = P5.gateLhs 0 y := by
        rw [P5.gateFun_eq_mul 0]; simp [hReqL, zmod2_mul_self]
      rw [hF0_simp y, hc2, hc3, one_mul, one_mul, hLRz, zero_mul, add_zero, hg0L]
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      have hcoeff : (1 + c_0 + c 0 + 1 + 1 : ZMod 2) = 1 + c_0 + c 0 := by
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc (1 + c_0 + c 0 + 1 + 1 : ZMod 2) = (1 + c_0 + c 0) + 2 := by ring
          _ = 1 + c_0 + c 0 := by rw [h2, add_zero]
      rw [hcoeff]; ring
  -- Helper for the `c̃ = 0` branch: `F₀ = g1 * ã + (d' • ã) * g0 + Q_base`!
  have hkill_c0 : ∀ (aT : BFun 5) (d' : ZMod 2) (Qbase : BFun 5), IsAffine aT → IsQuad Qbase →
      F₀ = P5.gateFun 1 * aT + (d' • aT) * P5.gateFun 0 + Qbase → False := by
    intro aT d' Qbase ⟨ca, ua, hua⟩ hQbase hEq
    by_cases hout : ua 1 = 1 ∨ ua 2 = 1 ∨ ua 3 = 1 ∨ ua 4 = 1
    · exact hF0_not_quad_hp ua ca hout ⟨Qbase, hQbase, fun y hy => by
        have ha0 : aT y = 0 := by rw [hua, add_comm]; exact hy
        rw [hEq]; simp [ha0]⟩
    · push Not at hout
      have hu14 : ua 1 = 0 ∧ ua 2 = 0 ∧ ua 3 = 0 ∧ ua 4 = 0 :=
        ⟨(zmod2_eq_zero_or_one _).resolve_right hout.1, (zmod2_eq_zero_or_one _).resolve_right hout.2.1,
         (zmod2_eq_zero_or_one _).resolve_right hout.2.2.1, (zmod2_eq_zero_or_one _).resolve_right hout.2.2.2⟩
      rcases zmod2_eq_zero_or_one (ua 0) with hu0 | hu0
      · have ha_c : aT = fun _ => ca := funext fun y => by
          rw [hua]; simp [dotProduct, Fin.sum_univ_five, hu0, hu14.1, hu14.2.1, hu14.2.2.1, hu14.2.2.2]
        apply hF0_not_m_rk2 (ca • m1) (P5.gateFun 0) ((d' * ca) • P5.gateFun 0 + ca • (l1 * r1) + Qbase)
          (isAffine_smul ca ⟨cm1, wm1, hwm1⟩) hg0q hg0rk
          (isQuad_add (isQuad_add (isQuad_smul _ hg0q) (isQuad_smul _ (isAffine_mul_isQuad hl1 hr1))) hQbase)
        rw [hEq, ha_c, hg1_exp]; ext y; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
      · have ha_e0 : ∀ y, aT y = y 0 + ca := fun y => by
          rw [hua]; simp [dotProduct, Fin.sum_univ_five, hu0, hu14.1, hu14.2.1, hu14.2.2.1, hu14.2.2.2, add_comm]
        exact no_3gate_F0_and_Q1_c0e0 P5 Q₁ F₀ m1 u1 l1 r1 cL0 cR0 cm1 cu1 wL0 wR0 wm1 wu1
          hwL0 hwR0 hwm1 hwu1 hl1 hr1 hg0q hg1_exp hlr1_eq hF0_cub hF0_d0_pm hQ1_nz4
          hpm_g0_Q1 hpm_g0_w hli3 ca d' Qbase hQbase (by
          rw [hEq]; ext y; simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ha_e0 y]; ring)
  -- Dispatch all 4 `(α, β)` cases of `g2 = (aA + cA • g0 + α • g1) * (aB + cB • g0 + β • g1)`!
  have hF0_g2 : F₀ = P5.gateFun 2 + fC 1 • P5.gateFun 1 + (aF + fC 0 • P5.gateFun 0) := by
    rw [hFeq, Fin.sum_univ_three, hf2, one_smul]; abel
  have hQbase0 : IsQuad (aF + fC 0 • P5.gateFun 0) := isQuad_add (isQuad_of_isAffine haF) (isQuad_smul _ hg0q)
  rcases zmod2_eq_zero_or_one α with rfl | rfl <;> rcases zmod2_eq_zero_or_one β with rfl | rfl
  · -- (0, 0): `g2 = (aA + cA • g0) * (aB + cB • g0)` -> killed by `hF0_not_m_rk2`!
    apply hF0_not_m_rk2 (cA • aB + cB • aA + (fun _ => cA * cB) + fC 1 • m1) (P5.gateFun 0)
      (aA * aB + fC 1 • (l1 * r1) + (aF + fC 0 • P5.gateFun 0))
      (isAffine_add (isAffine_add (isAffine_add (isAffine_smul _ haB) (isAffine_smul _ haA)) (isAffine_const _))
        (isAffine_smul _ ⟨cm1, wm1, hwm1⟩)) hg0q hg0rk
      (isQuad_add (isQuad_add (isAffine_mul_isQuad haA haB) (isQuad_smul _ (isAffine_mul_isQuad hl1 hr1))) hQbase0)
    rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2, hg1_exp]; ext y
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
    have hsq : P5.gateFun 0 y * P5.gateFun 0 y = P5.gateFun 0 y := zmod2_mul_self _
    calc (aA y + cA * P5.gateFun 0 y) * (aB y + cB * P5.gateFun 0 y) +
          fC 1 * (m1 y * P5.gateFun 0 y + l1 y * r1 y) + (aF y + fC 0 * P5.gateFun 0 y)
        = (cA * aB y + cB * aA y + fC 1 * m1 y) * P5.gateFun 0 y + (cA * cB) * (P5.gateFun 0 y * P5.gateFun 0 y) +
          (aA y * aB y + fC 1 * (l1 y * r1 y) + (aF y + fC 0 * P5.gateFun 0 y)) := by ring
      _ = _ := by rw [hsq]; ring
  · -- (0, 1): `g2 = A * (g1 + B) = g1 * A + A * B`!
    rcases zmod2_eq_zero_or_one cA with rfl | rfl
    · refine hkill_c0 (aA + fun _ => fC 1) cB
        (aA * aB + (cB * fC 1) • P5.gateFun 0 + (aF + fC 0 • P5.gateFun 0))
        (isAffine_add haA (isAffine_const _))
        (isQuad_add (isQuad_add (isAffine_mul_isQuad haA haB) (isQuad_smul _ hg0q)) hQbase0) ?_
      rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc aA y * (aB y + cB * P5.gateFun 0 y + P5.gateFun 1 y) + fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y)
          = aA y * (aB y + cB * P5.gateFun 0 y + P5.gateFun 1 y) + fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y) +
            2 * (cB * fC 1 * P5.gateFun 0 y) := by rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    · refine hkill_c1 (aA + fun _ => fC 1) (aB + cB • aA + fun _ => cB) (aA * aB + (aF + fC 0 • P5.gateFun 0))
        (isAffine_add haA (isAffine_const _))
        (isAffine_add (isAffine_add haB (isAffine_smul _ haA)) (isAffine_const _))
        (isQuad_add (isAffine_mul_isQuad haA haB) hQbase0) ?_
      rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
      have hsq : P5.gateFun 0 y * P5.gateFun 0 y = P5.gateFun 0 y := zmod2_mul_self _
      calc (aA y + P5.gateFun 0 y) * (aB y + cB * P5.gateFun 0 y + P5.gateFun 1 y) +
            fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y)
          = P5.gateFun 1 y * (aA y + fC 1 + P5.gateFun 0 y) + (aB y + cB * aA y) * P5.gateFun 0 y +
            cB * (P5.gateFun 0 y * P5.gateFun 0 y) + (aA y * aB y + (aF y + fC 0 * P5.gateFun 0 y)) := by ring
        _ = _ := by rw [hsq]; ring
  · -- (1, 0): `g2 = (g1 + A) * B = g1 * B + A * B`!
    rcases zmod2_eq_zero_or_one cB with rfl | rfl
    · refine hkill_c0 (aB + fun _ => fC 1) cA
        (aA * aB + (cA * fC 1) • P5.gateFun 0 + (aF + fC 0 • P5.gateFun 0))
        (isAffine_add haB (isAffine_const _))
        (isQuad_add (isQuad_add (isAffine_mul_isQuad haA haB) (isQuad_smul _ hg0q)) hQbase0) ?_
      rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (aA y + cA * P5.gateFun 0 y + P5.gateFun 1 y) * aB y + fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y)
          = (aA y + cA * P5.gateFun 0 y + P5.gateFun 1 y) * aB y + fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y) +
            2 * (cA * fC 1 * P5.gateFun 0 y) := by rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    · refine hkill_c1 (aB + fun _ => fC 1) (aA + cA • aB + fun _ => cA) (aA * aB + (aF + fC 0 • P5.gateFun 0))
        (isAffine_add haB (isAffine_const _))
        (isAffine_add (isAffine_add haA (isAffine_smul _ haB)) (isAffine_const _))
        (isQuad_add (isAffine_mul_isQuad haA haB) hQbase0) ?_
      rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
      have hsq : P5.gateFun 0 y * P5.gateFun 0 y = P5.gateFun 0 y := zmod2_mul_self _
      calc (aA y + cA * P5.gateFun 0 y + P5.gateFun 1 y) * (aB y + P5.gateFun 0 y) +
            fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y)
          = P5.gateFun 1 y * (aB y + fC 1 + P5.gateFun 0 y) + (aA y + cA * aB y) * P5.gateFun 0 y +
            cA * (P5.gateFun 0 y * P5.gateFun 0 y) + (aA y * aB y + (aF y + fC 0 * P5.gateFun 0 y)) := by ring
        _ = _ := by rw [hsq]; ring
  · -- (1, 1): `g2 = (g1 + A) * (g1 + B) = g1 * (A + B + 1) + A * B`!
    rcases zmod2_eq_zero_or_one cA with rfl | rfl <;> rcases zmod2_eq_zero_or_one cB with rfl | rfl
    · refine hkill_c0 (aA + aB + fun _ => 1 + fC 1) 0 (aA * aB + (aF + fC 0 • P5.gateFun 0))
        (isAffine_add (isAffine_add haA haB) (isAffine_const _)) (isQuad_add (isAffine_mul_isQuad haA haB) hQbase0) ?_
      rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
      have hsq : P5.gateFun 1 y * P5.gateFun 1 y = P5.gateFun 1 y := zmod2_mul_self _
      calc (aA y + P5.gateFun 1 y) * (aB y + P5.gateFun 1 y) + fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y)
          = P5.gateFun 1 y * P5.gateFun 1 y + P5.gateFun 1 y * (aA y + aB y + fC 1) +
            (aA y * aB y + (aF y + fC 0 * P5.gateFun 0 y)) := by ring
        _ = _ := by rw [hsq]; ring
    · refine hkill_c1 (aA + aB + fun _ => 1 + fC 1) aA (aA * aB + (aF + fC 0 • P5.gateFun 0))
        (isAffine_add (isAffine_add haA haB) (isAffine_const _)) haA (isQuad_add (isAffine_mul_isQuad haA haB) hQbase0) ?_
      rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
      have hsq : P5.gateFun 1 y * P5.gateFun 1 y = P5.gateFun 1 y := zmod2_mul_self _
      calc (aA y + P5.gateFun 1 y) * (aB y + P5.gateFun 0 y + P5.gateFun 1 y) + fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y)
          = P5.gateFun 1 y * P5.gateFun 1 y + P5.gateFun 1 y * (aA y + aB y + fC 1 + P5.gateFun 0 y) +
            aA y * P5.gateFun 0 y + (aA y * aB y + (aF y + fC 0 * P5.gateFun 0 y)) := by ring
        _ = _ := by rw [hsq]; ring
    · refine hkill_c1 (aA + aB + fun _ => 1 + fC 1) aB (aA * aB + (aF + fC 0 • P5.gateFun 0))
        (isAffine_add (isAffine_add haA haB) (isAffine_const _)) haB (isQuad_add (isAffine_mul_isQuad haA haB) hQbase0) ?_
      rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
      have hsq : P5.gateFun 1 y * P5.gateFun 1 y = P5.gateFun 1 y := zmod2_mul_self _
      calc (aA y + P5.gateFun 0 y + P5.gateFun 1 y) * (aB y + P5.gateFun 1 y) + fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y)
          = P5.gateFun 1 y * P5.gateFun 1 y + P5.gateFun 1 y * (aA y + aB y + fC 1 + P5.gateFun 0 y) +
            aB y * P5.gateFun 0 y + (aA y * aB y + (aF y + fC 0 * P5.gateFun 0 y)) := by ring
        _ = _ := by rw [hsq]; ring
    · refine hkill_c0 (aA + aB + fun _ => 1 + fC 1) 1
        (aA * aB + fC 1 • P5.gateFun 0 + (aF + fC 0 • P5.gateFun 0))
        (isAffine_add (isAffine_add haA haB) (isAffine_const _))
        (isQuad_add (isQuad_add (isAffine_mul_isQuad haA haB) (isQuad_smul _ hg0q)) hQbase0) ?_
      rw [hF0_g2, P5.gateFun_eq_mul 2, hL2, hR2]; ext y
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      have hsq0 : P5.gateFun 0 y * P5.gateFun 0 y = P5.gateFun 0 y := zmod2_mul_self _
      have hsq1 : P5.gateFun 1 y * P5.gateFun 1 y = P5.gateFun 1 y := zmod2_mul_self _
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (aA y + P5.gateFun 0 y + P5.gateFun 1 y) * (aB y + P5.gateFun 0 y + P5.gateFun 1 y) +
            fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y)
          = (aA y + P5.gateFun 0 y + P5.gateFun 1 y) * (aB y + P5.gateFun 0 y + P5.gateFun 1 y) +
            fC 1 * P5.gateFun 1 y + (aF y + fC 0 * P5.gateFun 0 y) + 2 * (fC 1 * P5.gateFun 0 y) := by
              rw [h2, zero_mul, add_zero]
        _ = P5.gateFun 1 y * (aA y + aB y + fC 1) + (P5.gateFun 1 y * P5.gateFun 1 y) +
            (aA y + aB y + fC 1) * P5.gateFun 0 y + (P5.gateFun 0 y * P5.gateFun 0 y) +
            (aA y * aB y + fC 1 * P5.gateFun 0 y + (aF y + fC 0 * P5.gateFun 0 y)) +
            2 * (P5.gateFun 0 y * P5.gateFun 1 y) := by ring
        _ = _ := by rw [hsq0, hsq1, h2, zero_mul, add_zero]; ring

private lemma no_3gate_F0_and_Q1 (mode : Bool) (P5 : MCProgram 5 3) (Q₁ : BFun 5)
    (F₀ : BFun 5) (hF0_def : F₀ = fun y => y 0 * (y 2 * y 4 + y 1 * y 3) + y 1 * y 3 +
      (if mode then 0 else y 2 * y 3))
    (hF0_mem : F₀ ∈ wireSpan P5 3) (hQ1_mem : Q₁ ∈ wireSpan P5 3) (hQ1_q : IsQuad Q₁)
    (hQ1_nz4 : ∃ i j : Fin 5, i ≠ 0 ∧ j ≠ 0 ∧ polarMat Q₁ i j = 1)
    (hQ1_nePT4 : ∃ i j : Fin 5, i ≠ 0 ∧ j ≠ 0 ∧
      polarMat Q₁ i j ≠ (if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then 1 else 0))
    (hQ1_pf : pf4 (polarMat Q₁) 1 2 3 4 = 1 ∨
      pf4 (polarMat Q₁ + Matrix.of fun i j : Fin 5 =>
        if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then (1 : ZMod 2) else 0) 1 2 3 4 = 1) :
    False := by
  have hF0_cub : IsCubic F₀ := by
    rw [hF0_def]
    have h01 : IsCubic (fun y : Vec 5 => y 0 * (y 2 * y 4)) := by
      have : (fun y : Vec 5 => y 0 * (y 2 * y 4)) = (fun y => y 0) * ((fun y => y 2) * (fun y => y 4)) := rfl
      rw [this]; exact isCubic_of_aff_mul_quad (isAffine_coord 0) (isAffine_mul_isQuad (isAffine_coord 2) (isAffine_coord 4))
    have h02 : IsCubic (fun y : Vec 5 => y 0 * (y 1 * y 3)) := by
      have : (fun y : Vec 5 => y 0 * (y 1 * y 3)) = (fun y => y 0) * ((fun y => y 1) * (fun y => y 3)) := rfl
      rw [this]; exact isCubic_of_aff_mul_quad (isAffine_coord 0) (isAffine_mul_isQuad (isAffine_coord 1) (isAffine_coord 3))
    have hq1 : IsQuad (fun y : Vec 5 => y 1 * y 3) := isAffine_mul_isQuad (isAffine_coord 1) (isAffine_coord 3)
    have hq2 : IsQuad (fun y : Vec 5 => if mode then (0 : ZMod 2) else y 2 * y 3) := by
      cases mode
      · exact isAffine_mul_isQuad (isAffine_coord 2) (isAffine_coord 3)
      · exact isQuad_of_isAffine (isAffine_const 0)
    have heq : (fun y : Vec 5 => y 0 * (y 2 * y 4 + y 1 * y 3) + y 1 * y 3 + (if mode then 0 else y 2 * y 3)) =
        (fun y => y 0 * (y 2 * y 4)) + (fun y => y 0 * (y 1 * y 3)) +
        (fun y => y 1 * y 3) + (fun y => if mode then 0 else y 2 * y 3) := by ext y; simp only [Pi.add_apply]; ring
    rw [heq]
    exact isCubic_add (isCubic_add (isCubic_add h01 h02) (isCubic_of_isQuad hq1)) (isCubic_of_isQuad hq2)
  have hF0_nq : ¬ IsQuad F₀ := by
    intro hq; have h0 := congr_fun (hq (Pi.single 0 1) (Pi.single 2 1) (Pi.single 4 1)) 0
    rw [hF0_def] at h0; cases mode <;> exact absurd h0 (by decide)
  have hF0_d0_pm : ∀ i j : Fin 5, polarMat (f2Deriv (Pi.single 0 1) F₀) i j = rk2F0PT i j := by
    have hd0 : f2Deriv (Pi.single 0 1) F₀ = fun y : Vec 5 => y 2 * y 4 + y 1 * y 3 := by
      ext y; rw [hF0_def]; simp only [f2Deriv, Pi.add_apply, Pi.single_apply, ↓reduceIte]
      have hne : (1 : Fin 5) ≠ 0 ∧ (2 : Fin 5) ≠ 0 ∧ (3 : Fin 5) ≠ 0 ∧ (4 : Fin 5) ≠ 0 := by decide
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte, add_zero]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (y 0 + 1) * (y 2 * y 4 + y 1 * y 3) + y 1 * y 3 + (if mode then 0 else y 2 * y 3) +
            (y 0 * (y 2 * y 4 + y 1 * y 3) + y 1 * y 3 + (if mode then 0 else y 2 * y 3))
          = y 2 * y 4 + y 1 * y 3 +
            2 * (y 0 * (y 2 * y 4 + y 1 * y 3) + y 1 * y 3 + (if mode then 0 else y 2 * y 3)) := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
    intro i j; rw [hd0]; fin_cases i <;> fin_cases j <;> decide
  -- Key property 1: `F₀` is NEVER quadratic on any hyperplane `{u ⬝ᵥ y + cu = 0}` with `u ∉ {0, e_0}`!
  have hF0_not_quad_hp : ∀ (u : Vec 5) (cu : ZMod 2), (u 1 = 1 ∨ u 2 = 1 ∨ u 3 = 1 ∨ u 4 = 1) →
      ¬ ∃ Qq : BFun 5, IsQuad Qq ∧ ∀ y : Vec 5, u ⬝ᵥ y + cu = 0 → F₀ y = Qq y := by
    intro u cu hu ⟨Qq, hQqq, hQeq⟩
    have hkill_j : ∀ (j p q : Fin 5), u j = 1 →
        f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1]
          (fun v : Vec 3 => F₀ (cu • Pi.single j 1 +
            (v 0 • Pi.single 0 1 + v 1 • Pi.single p 1 + v 2 • Pi.single q 1 +
              (u 0 * v 0 + u p * v 1 + u q * v 2) • Pi.single j 1))))) 0 = 1 → False := by
      intro j p q huj h3
      let ι : Vec 3 →ₗ[ZMod 2] Vec 5 :=
        { toFun := fun v => v 0 • Pi.single 0 1 + v 1 • Pi.single p 1 + v 2 • Pi.single q 1 +
            (u 0 * v 0 + u p * v 1 + u q * v 2) • Pi.single j 1
          map_add' := fun x y => by ext k; simp [Pi.single_apply]; split_ifs <;> ring
          map_smul' := fun r x => by ext k; simp [Pi.single_apply]; split_ifs <;> ring }
      have hcomp_eq : (fun v : Vec 3 => F₀ (cu • Pi.single j 1 + ι v)) = fun v => Qq (cu • Pi.single j 1 + ι v) := by
        ext v; apply hQeq
        simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_add, dotProduct_smul, dotProduct_single,
          smul_eq_mul, mul_one, huj]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc _ = 2 * (cu + u 0 * v 0 + u p * v 1 + u q * v 2) := by ring
          _ = 0 := by rw [h2, zero_mul]
      have hq3 : IsQuad (fun v : Vec 3 => F₀ (cu • Pi.single j 1 + ι v)) := by
        rw [hcomp_eq]; exact isQuad_comp_affine _ ι hQqq
      have h0 := congr_fun (hq3 ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]) 0
      dsimp only [ι, LinearMap.coe_mk, AddHom.coe_mk] at h0
      rw [h3] at h0; exact one_ne_zero h0
    have h3_eval : ∀ (m' : Bool) (j p q : Fin 5),
        ((j = 1 ∨ j = 3) ∧ p = 2 ∧ q = 4) ∨ ((j = 2 ∨ j = 4) ∧ p = 1 ∧ q = 3) →
        ∀ (c' a0 ap aq : ZMod 2),
        f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1]
          (fun v : Vec 3 => (fun y : Vec 5 => y 0 * (y 2 * y 4 + y 1 * y 3) + y 1 * y 3 +
            (if m' then 0 else y 2 * y 3)) (c' • Pi.single j 1 +
              (v 0 • Pi.single 0 1 + v 1 • Pi.single p 1 + v 2 • Pi.single q 1 +
                (a0 * v 0 + ap * v 1 + aq * v 2) • Pi.single j 1))))) 0 = 1 := by
      intro m' j p q hc; cases m' <;> rcases hc with ⟨rfl | rfl, rfl, rfl⟩ | ⟨rfl | rfl, rfl, rfl⟩ <;> decide
    rcases hu with h1 | h2 | h3 | h4
    · exact hkill_j 1 2 4 h1 (by rw [hF0_def]; exact h3_eval mode 1 2 4 (Or.inl ⟨Or.inl rfl, rfl, rfl⟩) cu (u 0) (u 2) (u 4))
    · exact hkill_j 2 1 3 h2 (by rw [hF0_def]; exact h3_eval mode 2 1 3 (Or.inr ⟨Or.inl rfl, rfl, rfl⟩) cu (u 0) (u 1) (u 3))
    · exact hkill_j 3 2 4 h3 (by rw [hF0_def]; exact h3_eval mode 3 2 4 (Or.inl ⟨Or.inr rfl, rfl, rfl⟩) cu (u 0) (u 2) (u 4))
    · exact hkill_j 4 1 3 h4 (by rw [hF0_def]; exact h3_eval mode 4 1 3 (Or.inr ⟨Or.inr rfl, rfl, rfl⟩) cu (u 0) (u 1) (u 3))
  -- Key property 2: if `F₀ = (y 0 + cm) * B + Qq` (`IsQuad B`, `IsQuad Qq`), then `polarMat B = PT` on `{1..4}`!
  have hF0_e0_mul : ∀ (cm : ZMod 2) (B Qq : BFun 5), IsQuad B → IsQuad Qq →
      F₀ = (fun y => (y 0 + cm) * B y + Qq y) →
      ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → polarMat B i j = rk2F0PT i j := by
    intro cm B Qq hBq hQqq hEq i j hi hj
    have hd0 : f2Deriv (Pi.single 0 1) F₀ = fun y => B y + (y 0 + cm + 1) * f2Deriv (Pi.single 0 1) B y +
        f2Deriv (Pi.single 0 1) Qq y := by
      ext y; rw [hEq]; simp only [f2Deriv, Pi.add_apply, Pi.single_apply, ↓reduceIte]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (y 0 + 1 + cm) * B (y + Pi.single 0 1) + Qq (y + Pi.single 0 1) + ((y 0 + cm) * B y + Qq y)
          = (y 0 + 1 + cm) * B (y + Pi.single 0 1) + Qq (y + Pi.single 0 1) + ((y 0 + cm) * B y + Qq y) + 2 * B y := by
              rw [h2, zero_mul, add_zero]
        _ = B y + (y 0 + cm + 1) * (B (y + Pi.single 0 1) + B y) + (Qq (y + Pi.single 0 1) + Qq y) := by ring
    have hpm_eq : polarMat (f2Deriv (Pi.single 0 1) F₀) i j = polarMat B i j := by
      have h1 : f2Deriv (Pi.single 0 1) F₀ = B + ((fun y => y 0 + cm + 1) * f2Deriv (Pi.single 0 1) B) +
          f2Deriv (Pi.single 0 1) Qq := hd0
      rw [h1, polarMat_add, polarMat_add,
        (isAffine_iff_isQuad_polarMat_zero _).mp (isQuad_f2Deriv_isAffine hQqq (Pi.single 0 1)) |>.2,
        add_zero, Matrix.add_apply]
      rcases isQuad_f2Deriv_isAffine hBq (Pi.single 0 1) with ⟨cB, wB, hwB⟩
      have hterm0 : polarMat ((fun y : Vec 5 => y 0 + cm + 1) * f2Deriv (Pi.single 0 1) B) i j = 0 := by
        simp only [polarMat, polarForm, Pi.mul_apply, Pi.add_apply, Pi.zero_apply, zero_add,
          Pi.single_apply, Ne.symm hi, Ne.symm hj, ↓reduceIte, add_zero, hwB, dotProduct_add,
          dotProduct_zero, dotProduct_single, mul_one]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc _ = 2 * ((cm + 1) * (2 * cB + wB i + wB j)) := by ring
          _ = 0 := by rw [h2, zero_mul]
      rw [hterm0, add_zero]
    rw [← hpm_eq, hF0_d0_pm]
  -- Key property 3: `F₀ ≠ m * B + Qq` whenever `IsAffine m`, `IsQuad B`, `quadRank B ≤ 2`, `IsQuad Qq`!
  have hF0_not_m_rk2 : ∀ (m B Qq : BFun 5), IsAffine m → IsQuad B → quadRank B ≤ 2 → IsQuad Qq →
      F₀ ≠ m * B + Qq := by
    intro m B Qq ⟨cm, u, hu⟩ hBq hBrk hQqq hEq
    by_cases hout : u 1 = 1 ∨ u 2 = 1 ∨ u 3 = 1 ∨ u 4 = 1
    · exact hF0_not_quad_hp u cm hout ⟨Qq, hQqq, fun y hy => by
        have hm0 : m y = 0 := by rw [hu, add_comm]; exact hy
        rw [hEq]; simp [hm0]⟩
    · push Not at hout
      have hu14 : u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ u 4 = 0 :=
        ⟨(zmod2_eq_zero_or_one _).resolve_right hout.1, (zmod2_eq_zero_or_one _).resolve_right hout.2.1,
         (zmod2_eq_zero_or_one _).resolve_right hout.2.2.1, (zmod2_eq_zero_or_one _).resolve_right hout.2.2.2⟩
      rcases zmod2_eq_zero_or_one (u 0) with hu0 | hu0
      · have hm_c : m = fun _ => cm := funext fun y => by
          rw [hu]; simp [dotProduct, Fin.sum_univ_five, hu0, hu14.1, hu14.2.1, hu14.2.2.1, hu14.2.2.2]
        apply hF0_nq; rw [hEq, hm_c]
        exact isQuad_add (isQuad_smul cm hBq) hQqq
      · have hm_e0 : ∀ y, m y = y 0 + cm := fun y => by
          rw [hu]; simp [dotProduct, Fin.sum_univ_five, hu0, hu14.1, hu14.2.1, hu14.2.2.1, hu14.2.2.2, add_comm]
        have hB_PT := hF0_e0_mul cm B Qq hBq hQqq (by ext y; rw [hEq]; simp [hm_e0 y])
        have hpf1 : pf4 (polarMat B) 1 2 3 4 = 1 := by
          simp only [pf4, hB_PT 1 2 (by decide) (by decide), hB_PT 3 4 (by decide) (by decide),
            hB_PT 1 3 (by decide) (by decide), hB_PT 2 4 (by decide) (by decide),
            hB_PT 1 4 (by decide) (by decide), hB_PT 2 3 (by decide) (by decide)]
          decide
        have h4 := pf4_eq_one_imp_rank_ge_4 (polarMat B) (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) 1 2 3 4 hpf1
        unfold quadRank at hBrk; omega
  -- Basic setup for `P5`!
  have hwa0 := wireSpan_zero_isAffine P5
  have hL0 := hwa0 _ (gateLhs_mem_wireSpan P5 0)
  have hR0 := hwa0 _ (gateRhs_mem_wireSpan P5 0)
  have hg0q : IsQuad (P5.gateFun 0) := (P5.gateFun_eq_mul 0) ▸ isAffine_mul_isQuad hL0 hR0
  have hg0rk : quadRank (P5.gateFun 0) ≤ 2 := (P5.gateFun_eq_mul 0) ▸ quadRank_aff_mul_le_two hL0 hR0
  have hws1 : ∀ g ∈ wireSpan P5 1, ∃ (a' : BFun 5) (d : ZMod 2), IsAffine a' ∧ g = a' + d • P5.gateFun 0 := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    refine ⟨a', c' 0, ha', ?_⟩
    rw [Fin.sum_univ_three, hc' 1 (by decide), hc' 2 (by decide), zero_smul, zero_smul, add_zero, add_zero]
  have hws2 : ∀ g ∈ wireSpan P5 2, ∃ (a' : BFun 5) (d0 d1 : ZMod 2),
      IsAffine a' ∧ g = a' + d0 • P5.gateFun 0 + d1 • P5.gateFun 1 := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    refine ⟨a', c' 0, c' 1, ha', ?_⟩
    rw [Fin.sum_univ_three, hc' 2 (by decide), zero_smul, add_zero, add_assoc]
  rcases hws1 _ (gateLhs_mem_wireSpan P5 1) with ⟨l1, d1, hl1, hL1⟩
  rcases hws1 _ (gateRhs_mem_wireSpan P5 1) with ⟨r1, d2, hr1, hR1⟩
  let m1 : BFun 5 := d1 • r1 + d2 • l1 + fun _ => d1 * d2
  have hm1 : IsAffine m1 := isAffine_add (isAffine_add (isAffine_smul _ hr1) (isAffine_smul _ hl1)) (isAffine_const _)
  have hg1_exp : P5.gateFun 1 = m1 * P5.gateFun 0 + l1 * r1 := by
    rw [P5.gateFun_eq_mul 1, hL1, hR1]; ext y
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m1]
    have hgsq : P5.gateFun 0 y * P5.gateFun 0 y = P5.gateFun 0 y := zmod2_mul_self _
    calc (l1 y + d1 * P5.gateFun 0 y) * (r1 y + d2 * P5.gateFun 0 y)
        = l1 y * r1 y + (d1 * r1 y + d2 * l1 y) * P5.gateFun 0 y +
          (d1 * d2) * (P5.gateFun 0 y * P5.gateFun 0 y) := by ring
      _ = _ := by rw [hgsq]; ring
  rw [wireSpan_mem_iff_exists_comb] at hF0_mem hQ1_mem
  rcases hF0_mem with ⟨aF, fC, haF, _, hFeq⟩
  rcases hQ1_mem with ⟨aQ, qC, haQ, _, hQeq⟩
  -- 1. Show `fC 2 = 1` and `qC 2 = 0` via `hF0_not_m_rk2`!
  have hf2 : fC 2 = 1 := by
    rcases zmod2_eq_zero_or_one (fC 2) with h0 | h1
    · exfalso
      apply hF0_not_m_rk2 (fC 1 • m1) (P5.gateFun 0) (aF + fC 0 • P5.gateFun 0 + fC 1 • (l1 * r1))
        (isAffine_smul _ hm1) hg0q hg0rk
        (isQuad_add (isQuad_add (isQuad_of_isAffine haF) (isQuad_smul _ hg0q)) (isQuad_smul _ (isAffine_mul_isQuad hl1 hr1)))
      rw [hFeq, Fin.sum_univ_three, h0, zero_smul, add_zero, hg1_exp]
      ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]; ring
    · exact h1
  have hq2 : qC 2 = 0 := by
    rcases zmod2_eq_zero_or_one (qC 2) with h0 | h1; exact h0
    exfalso
    apply hF0_not_m_rk2 ((fC 1 + qC 1) • m1) (P5.gateFun 0)
      (Q₁ + aF + aQ + (fC 0 + qC 0) • P5.gateFun 0 + (fC 1 + qC 1) • (l1 * r1))
      (isAffine_smul _ hm1) hg0q hg0rk
      (isQuad_add (isQuad_add (isQuad_add (isQuad_add hQ1_q (isQuad_of_isAffine haF)) (isQuad_of_isAffine haQ))
        (isQuad_smul _ hg0q)) (isQuad_smul _ (isAffine_mul_isQuad hl1 hr1)))
    ext y
    have hF' := congr_fun hFeq y; have hQ' := congr_fun hQeq y
    rw [Fin.sum_univ_three, hf2, one_smul] at hF'
    rw [Fin.sum_univ_three, h1, one_smul] at hQ'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, hg1_exp] at hF' hQ' ⊢
    rw [hF', hQ']
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc aF y + (fC 0 * P5.gateFun 0 y + fC 1 * (m1 y * P5.gateFun 0 y + l1 y * r1 y) + P5.gateFun 2 y)
        = aF y + (fC 0 * P5.gateFun 0 y + fC 1 * (m1 y * P5.gateFun 0 y + l1 y * r1 y) + P5.gateFun 2 y) +
          2 * (aQ y + qC 0 * P5.gateFun 0 y + qC 1 * (m1 y * P5.gateFun 0 y + l1 y * r1 y)) := by
            rw [h2, zero_mul, add_zero]
      _ = _ := by ring
  -- 2. Split on `IsQuad (P5.gateFun 1)`!
  -- 2. Split on `IsQuad (P5.gateFun 1)`!
  by_cases hq1 : IsQuad (P5.gateFun 1)
  · exact no_3gate_F0_and_Q1_quad1 P5 Q₁ F₀ hQ1_nz4 hQ1_nePT4 hQ1_pf hF0_cub hF0_nq
      hF0_not_quad_hp hF0_e0_mul hg0q hg0rk hws1 hws2 aF fC haF hFeq aQ qC haQ hQeq hf2 hq2 hq1
  · exact no_3gate_F0_and_Q1_nonquad1 P5 Q₁ F₀ l1 r1 m1 d1 d2 hQ1_q hQ1_nz4 hF0_cub hF0_d0_pm
      hF0_not_quad_hp hF0_not_m_rk2 hL0 hR0 hg0q hg0rk hws2 hl1 hr1 rfl hm1 hg1_exp
      aF fC haF hFeq aQ qC haQ hQeq hf2 hq2 hq1

private lemma rk2F6_eval_bool (mode a c f g h d : Bool) :
    det3_rk2_a1 ((if mode then (0 : Vec 8) else Pi.single 1 1) +
      ![boolToZ2 a, if mode then boolToZ2 d else 0, boolToZ2 c, boolToZ2 d,
        boolToZ2 f, boolToZ2 g, boolToZ2 h, 0]) =
    boolToZ2 (xor (xor (a && f && h) ((if mode then d else true) && f && g))
                  (xor (c && d && h) (c && (!a) && g))) := by
  revert mode a c f g h d; decide

private def bitZ2 (a : ZMod 2) : Nat := if a = 0 then 0 else 1

private lemma vec6_bit5_eq (a0 a1 a2 a3 a4 : ZMod 2) (k : Fin 6) :
    (![a0, a1, a2, a3, a4, (1 : ZMod 2)] : Vec 6) k =
      boolToZ2 (bit8 (bitZ2 a0 + 2 * bitZ2 a1 + 4 * bitZ2 a2 + 8 * bitZ2 a3 + 16 * bitZ2 a4 + 32) k.val) := by
  revert a0 a1 a2 a3 a4 k; decide

private lemma vec5_zero_bits (k : Fin 5) :
    (0 : Vec 5) k = boolToZ2 (bit8 0 k.val) := by
  revert k; decide

private lemma vec5_single_bits (i k : Fin 5) :
    (Pi.single i (1 : ZMod 2) : Vec 5) k = boolToZ2 (bit8 (1 <<< i.val) k.val) := by
  revert i k; decide

private lemma vec5_single_xor_bits (i j k : Fin 5) :
    (Pi.single i (1 : ZMod 2) + Pi.single j 1 : Vec 5) k =
      boolToZ2 (bit8 ((1 <<< i.val) ^^^ (1 <<< j.val)) k.val) := by
  revert i j k; decide

private def rk2Emb5 : Vec 5 →ₗ[ZMod 2] Vec 6 where
  toFun y := ![y 0, y 1, y 2, y 3, y 4, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

private lemma rk2Emb5_bit8_eq (y : Fin 32) (k : Fin 6) :
    rk2Emb5 (fun j : Fin 5 => boolToZ2 (bit8 y.val j.val)) k = boolToZ2 (bit8 y.val k.val) := by
  revert y k; decide

private lemma vec5_single_lt (i : Fin 5) : 1 <<< i.val < 32 := by
  revert i; decide

private lemma vec5_single_xor_lt (i j : Fin 5) : (1 <<< i.val) ^^^ (1 <<< j.val) < 32 := by
  revert i j; decide

private lemma boolToZ2_ne_of_bne {a b : Bool} (h : (a != b) = true) :
    boolToZ2 a ≠ boolToZ2 b := by
  cases a <;> cases b <;> simp_all [boolToZ2]

private lemma rk2_pt_bool_eq (a b : Fin 5) :
    boolToZ2 ((a.val == 1 && b.val == 3) || (a.val == 3 && b.val == 1) ||
              (a.val == 2 && b.val == 4) || (a.val == 4 && b.val == 2)) =
    (if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) then (1 : ZMod 2) else 0) := by
  revert a b; decide

/-- Helper for Case B-rk2 once `h₂' 3 = 1`, parameterized explicitly by `mode : Bool` (`h₂' 1 = boolToZ2 mode`). -/
private lemma rk2_caseB_rk2_kill_d1 (mode : Bool) (P3' : MCProgram 8 3) (h₂' : Vec 8)
    (R₄'' L₄'' W' Q₀' : BFun 8) (α₃' cL4' cC : ZMod 2)
    (hd1 : h₂' 3 = 1) (hmode_eq : boolToZ2 mode = h₂' 1)
    (hinv' : ∀ t : Fin 3, Invariant (P3'.gateFun t) (fin256ToVec 128) ∧ Invariant (P3'.gateFun t) h₂')
    (hL4' : L₄'' ∈ wireSpan P3' 3) (hW' : W' ∈ wireSpan P3' 3) (hQ0' : Q₀' ∈ wireSpan P3' 3)
    (hbd' : ∀ x, x 1 * x 3 = (R₄'' x + α₃') * (x 1 + h₂' 1 * x 3 + h₂' 1) + cC)
    (hfeq' : ∀ x, det3_rk2_a1 x = (R₄'' x + α₃') * W' x * (x 1 + h₂' 1 * x 3 + h₂' 1 + cL4') + L₄'' x * R₄'' x + Q₀' x) :
    False := by
  -- Show `cC = 0`!
  have hcC0 : cC = 0 := by
    cases mode
    · have h := hbd' 0; simp only [Pi.zero_apply, mul_zero, add_zero, zero_add] at h
      have hb0 : h₂' 1 = 0 := hmode_eq.symm
      rw [hb0, mul_zero, zero_add] at h; exact h.symm
    · have h := hbd' (Pi.single 1 1)
      have hb1 : h₂' 1 = 1 := hmode_eq.symm
      simp only [Pi.single_apply, ↓reduceIte, show (3 : Fin 8) ≠ 1 by decide, hb1, mul_zero, add_zero,
        zmod2_add_self, zero_add] at h
      exact h.symm
  -- Replace `h₂'` by `h₂''` with `h₂'' 7 = 0` (`i`-bit = 0) while preserving `Invariant`!
  let h₂'' : Vec 8 := if h₂' 7 = 0 then h₂' else h₂' + fin256ToVec 128
  have hh2''_inv : ∀ t : Fin 3, Invariant (P3'.gateFun t) h₂'' := fun t x => by
    dsimp only [h₂'']; split_ifs
    · exact (hinv' t).2 x
    · rw [← add_assoc, (hinv' t).1, (hinv' t).2]
  have hh2''_bits : h₂'' 1 = h₂' 1 ∧ h₂'' 3 = 1 ∧ h₂'' 7 = 0 := by
    have he128 : fin256ToVec 128 1 = 0 ∧ fin256ToVec 128 3 = 0 ∧ fin256ToVec 128 7 = 1 := by decide
    dsimp only [h₂'']; split_ifs with h7
    · exact ⟨rfl, hd1, h7⟩
    · have h7' : h₂' 7 = 1 := (zmod2_eq_zero_or_one _).resolve_left h7
      refine ⟨by simp [he128.1], by simp [hd1, he128.2.1], by simp [h7', he128.2.2, zmod2_add_self]⟩
  -- Define 6-var affine embedding `emb6(a, c, f, g, h, d) = x6 + A6 z` (`b = 1` if `mode = false`, `b = d` if `mode = true`, `i = 0`)!
  let x6 : Vec 8 := if mode then 0 else Pi.single 1 1
  let A6 : Vec 6 →ₗ[ZMod 2] Vec 8 :=
    { toFun := fun z => ![z 0, if mode then z 5 else 0, z 1, z 5, z 2, z 3, z 4, 0]
      map_add' := fun x y => by cases mode <;> (ext i; fin_cases i <;> simp)
      map_smul' := fun r x => by cases mode <;> (ext i; fin_cases i <;> simp) }
  let h₆ : Vec 6 := ![h₂'' 0, h₂'' 2, h₂'' 4, h₂'' 5, h₂'' 6, 1]
  have hA6_h6 : A6 h₆ = h₂'' := by
    ext i; fin_cases i <;> simp [A6, h₆, hh2''_bits.2.1, hh2''_bits.2.2]
    rw [hh2''_bits.1, ← hmode_eq]; cases mode <;> simp [boolToZ2]
  let P6 : MCProgram 6 3 := P3'.substAffine x6 A6
  have hP6_inv : ∀ t : Fin 3, Invariant (P6.gateFun t) h₆ := fun t z => by
    simp only [P6, MCProgram.gateFun, P3'.substAffine_allWires_gate, map_add, hA6_h6, ← add_assoc]
    exact hh2''_inv t (x6 + A6 z)
  let F₆ : BFun 6 := fun z => det3_rk2_a1 (x6 + A6 z)
  let Lt : BFun 6 := fun z => (1 + cL4') * W' (x6 + A6 z) + L₄'' (x6 + A6 z)
  let Qt : BFun 6 := fun z => α₃' * L₄'' (x6 + A6 z) + Q₀' (x6 + A6 z)
  have hLt_mem : Lt ∈ wireSpan P6 3 :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (P3'.substAffine_wireSpan x6 A6 hW'))
      (P3'.substAffine_wireSpan x6 A6 hL4')
  have hQt_mem : Qt ∈ wireSpan P6 3 :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (P3'.substAffine_wireSpan x6 A6 hL4'))
      (P3'.substAffine_wireSpan x6 A6 hQ0')
  have hF6_eq : ∀ z : Vec 6, F₆ z = z 5 * Lt z + Qt z := fun z => by
    have hℓ1 : (x6 + A6 z) 1 + h₂' 1 * (x6 + A6 z) 3 + h₂' 1 = 1 := by
      rw [← hmode_eq]; dsimp only [x6, A6]
      cases mode
      · simp [boolToZ2]
      · simp [boolToZ2, zmod2_add_self]
    have hR4z : R₄'' (x6 + A6 z) + α₃' = z 5 := by
      have h := hbd' (x6 + A6 z); rw [hℓ1, hcC0, mul_one, add_zero] at h
      rw [← h]; dsimp only [x6, A6]
      cases mode
      · simp
      · simp [zmod2_mul_self]
    have hR4z' : R₄'' (x6 + A6 z) = z 5 + α₃' := by
      calc R₄'' (x6 + A6 z) = (R₄'' (x6 + A6 z) + α₃') + α₃' := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = z 5 + α₃' := by rw [hR4z]
    dsimp only [F₆, Lt, Qt]; rw [hfeq' (x6 + A6 z), hℓ1, hR4z, hR4z']; ring
  -- Therefore `f2Deriv h₆ F₆ ∈ wireSpan P6 3`!
  rcases invariant_wireSpan_deriv_const (fun t _ => hP6_inv t) hLt_mem with ⟨cL, hcL⟩
  rcases invariant_wireSpan_deriv_const (fun t _ => hP6_inv t) hQt_mem with ⟨cQ, hcQ⟩
  have hDF6_mem : f2Deriv h₆ F₆ ∈ wireSpan P6 3 := by
    have heq : f2Deriv h₆ F₆ = Lt + (cL • (fun z : Vec 6 => z 5) + fun _ => cL + cQ) := by
      ext z; simp only [f2Deriv, hF6_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hz5 : h₆ 5 = 1 := rfl
      have hLz : Lt (z + h₆) = Lt z + cL := by
        have h := congr_fun hcL z; simp only [f2Deriv] at h
        calc Lt (z + h₆) = (Lt (z + h₆) + Lt z) + Lt z := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = Lt z + cL := by rw [h, add_comm]
      have hQz : Qt (z + h₆) = Qt z + cQ := by
        have h := congr_fun hcQ z; simp only [f2Deriv] at h
        calc Qt (z + h₆) = (Qt (z + h₆) + Qt z) + Qt z := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = Qt z + cQ := by rw [h, add_comm]
      rw [hz5, hLz, hQz]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (z 5 + 1) * (Lt z + cL) + (Qt z + cQ) + (z 5 * Lt z + Qt z)
          = Lt z + (cL * z 5 + (cL + cQ)) + 2 * (z 5 * Lt z + Qt z) := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
    rw [heq]
    exact Submodule.add_mem _ hLt_mem (Submodule.mem_sup_left
      (isAffine_add (isAffine_smul cL (isAffine_coord 5)) (isAffine_const _)))
  -- Restrict further to `z 5 = 0` (`rk2Emb5 : Vec 5 →ₗ Vec 6`)!
  let P5 : MCProgram 5 3 := P6.substAffine 0 rk2Emb5
  let F₀ : BFun 5 := fun y => F₆ (rk2Emb5 y)
  let Q₁ : BFun 5 := fun y => f2Deriv h₆ F₆ (rk2Emb5 y)
  have hF0_mem : F₀ ∈ wireSpan P5 3 := by
    have heq : F₀ = fun y => Qt (0 + rk2Emb5 y) := funext fun y => by
      simp only [F₀, hF6_eq, rk2Emb5, zero_add]; simp
    rw [heq]; exact P6.substAffine_wireSpan 0 rk2Emb5 hQt_mem
  have hQ1_mem : Q₁ ∈ wireSpan P5 3 := by
    have heq : Q₁ = fun y => f2Deriv h₆ F₆ (0 + rk2Emb5 y) := funext fun y => by simp [Q₁]
    rw [heq]; exact P6.substAffine_wireSpan 0 rk2Emb5 hDF6_mem
  have hF0_def : F₀ = fun y => y 0 * (y 2 * y 4 + y 1 * y 3) + y 1 * y 3 + (if mode then 0 else y 2 * y 3) := by
    ext y; dsimp only [F₀, F₆, rk2Emb5, A6, x6]
    cases mode
    · simp [det3_rk2_a1]; ring
    · simp [det3_rk2_a1]; ring
  have hQ1_q : IsQuad Q₁ := by
    have hF6_cub : IsCubic F₆ := isCubic_comp_affine isCubic_det3_rk2_a1 x6 A6
    simpa [Q₁] using isQuad_comp_affine 0 rk2Emb5 (hF6_cub h₆)
  -- Match `polarMat Q₁` with `rk2Q1PolarBool mode h5` and apply `rk2_Q1_4x4_props_dec`!
  let h5n : Nat := bitZ2 (h₂'' 0) + 2 * bitZ2 (h₂'' 2) + 4 * bitZ2 (h₂'' 4) + 8 * bitZ2 (h₂'' 5) + 16 * bitZ2 (h₂'' 6)
  have hh5_lt : h5n < 32 := by
    have hb : ∀ a : ZMod 2, bitZ2 a ≤ 1 := fun a => by dsimp only [bitZ2]; split_ifs <;> omega
    have := hb (h₂'' 0); have := hb (h₂'' 2); have := hb (h₂'' 4); have := hb (h₂'' 5); have := hb (h₂'' 6); omega
  let h5f : Fin 32 := ⟨h5n, hh5_lt⟩
  have hF6_bool : ∀ (z : Nat), F₆ (fun k : Fin 6 => boolToZ2 (bit8 z k.val)) = boolToZ2 (rk2F6Bool mode z) :=
    fun z => rk2F6_eval_bool mode (bit8 z 0) (bit8 z 1) (bit8 z 2) (bit8 z 3) (bit8 z 4) (bit8 z 5)
  have hh6_bits : ∀ k : Fin 6, h₆ k = boolToZ2 (bit8 (h5n + 32) k.val) :=
    fun k => vec6_bit5_eq (h₂'' 0) (h₂'' 2) (h₂'' 4) (h₂'' 5) (h₂'' 6) k
  have hQ1_bool : ∀ (y : Nat), y < 32 → Q₁ (fun k : Fin 5 => boolToZ2 (bit8 y k.val)) = boolToZ2 (rk2Q1Bool mode h5n y) := by
    intro y hy; dsimp only [Q₁, f2Deriv, rk2Q1Bool]; rw [boolToZ2_xor]
    have hy0 : rk2Emb5 (fun k : Fin 5 => boolToZ2 (bit8 y k.val)) =
        fun k : Fin 6 => boolToZ2 (bit8 y k.val) :=
      funext (rk2Emb5_bit8_eq ⟨y, hy⟩)
    have hy1 : rk2Emb5 (fun k : Fin 5 => boolToZ2 (bit8 y k.val)) + h₆ =
        fun k : Fin 6 => boolToZ2 (bit8 (y ^^^ (h5n + 32)) k.val) := by
      ext k; simp only [Pi.add_apply, hy0, hh6_bits k, ← boolToZ2_xor]; congr 1
      simp [bit8, Nat.testBit_xor]
    rw [hy1, hy0, hF6_bool, hF6_bool]
  have hQ1_pm_bool : ∀ i j : Fin 5, polarMat Q₁ i j = boolToZ2 (rk2Q1PolarBool mode h5n i j) := by
    intro i j; dsimp only [polarMat, polarForm, rk2Q1PolarBool]
    rw [boolToZ2_xor, boolToZ2_xor, boolToZ2_xor]
    have h0 : (0 : Vec 5) = fun k : Fin 5 => boolToZ2 (bit8 0 k.val) := funext vec5_zero_bits
    have hei : (Pi.single i (1 : ZMod 2) : Vec 5) = fun k : Fin 5 => boolToZ2 (bit8 (1 <<< i.val) k.val) :=
      funext (vec5_single_bits i)
    have hej : (Pi.single j (1 : ZMod 2) : Vec 5) = fun k : Fin 5 => boolToZ2 (bit8 (1 <<< j.val) k.val) :=
      funext (vec5_single_bits j)
    have heij : (Pi.single i (1 : ZMod 2) + Pi.single j 1 : Vec 5) =
        fun k : Fin 5 => boolToZ2 (bit8 ((1 <<< i.val) ^^^ (1 <<< j.val)) k.val) :=
      funext (vec5_single_xor_bits i j)
    rw [heij, hei, hej, h0, hQ1_bool _ (vec5_single_xor_lt i j), hQ1_bool _ (vec5_single_lt i),
      hQ1_bool _ (vec5_single_lt j), hQ1_bool _ (by decide)]; ring
  have hdec1 := List.all_eq_true.mp rk2_Q1_4x4_props_dec mode (by cases mode <;> simp)
  have hdec2 := List.all_eq_true.mp hdec1 h5f (List.mem_finRange _)
  dsimp only [h5f] at hdec2
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at hdec2
  rcases hdec2 with ⟨⟨⟨i1, hi1, ⟨j1, hj1, hij1⟩⟩, ⟨i2, hi2, ⟨j2, hj2, hij2⟩⟩⟩, hpf_dec⟩
  refine no_3gate_F0_and_Q1 mode P5 Q₁ F₀ hF0_def hF0_mem hQ1_mem hQ1_q ?_ ?_ ?_
  · refine ⟨i1, j1, ?_, ?_, by rw [hQ1_pm_bool, hij1]; rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi1; rcases hi1 with rfl | rfl | rfl | rfl <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj1; rcases hj1 with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨i2, j2, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi2; rcases hi2 with rfl | rfl | rfl | rfl <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj2; rcases hj2 with rfl | rfl | rfl | rfl <;> decide
    · rw [hQ1_pm_bool, ← rk2_pt_bool_eq i2 j2]; exact boolToZ2_ne_of_bne hij2
  · rcases hpf_dec with h1 | h2
    · left; simp only [pf4, hQ1_pm_bool, ← boolToZ2_and, ← boolToZ2_xor, h1]; rfl
    · right; simp only [pf4, Matrix.add_apply, Matrix.of_apply, hQ1_pm_bool, ← rk2_pt_bool_eq,
        ← boolToZ2_xor, ← boolToZ2_and, h2]; rfl

/-- Complete refutation of Case B-rk2 (`Micro-corner #1`) on `det3_rk2_a1`! -/
private lemma rk2_caseB_rk2_kill (P3 : MCProgram 8 3) (h₁ h₂ : Vec 8)
    (hh1ne : h₁ ≠ 0) (_hh2ne : h₂ ≠ 0) (hh12ne : h₁ ≠ h₂)
    (hinv : ∀ t : Fin 3, Invariant (P3.gateFun t) h₁ ∧ Invariant (P3.gateFun t) h₂)
    (hrk1 : quadRank (f2Deriv h₁ det3_rk2_a1) ≤ 2)
    (R₄' L₄' L₃ R₃ Q₀ : BFun 8) (α₃ : ZMod 2)
    (_hR4 : R₄' ∈ wireSpan P3 3) (hL4 : L₄' ∈ wireSpan P3 3)
    (hL3 : L₃ ∈ wireSpan P3 3) (hR3 : R₃ ∈ wireSpan P3 3) (hQ0 : Q₀ ∈ wireSpan P3 3)
    (hR1 : f2Deriv h₁ R₄' = 0) (hR2 : f2Deriv h₂ R₄' = fun _ => 1)
    (hfeq : det3_rk2_a1 = (R₄' + fun _ => α₃) * (L₃ * R₃) + L₄' * R₄' + Q₀) : False := by
  -- 1. Pin `h₁ = fin256ToVec 128` (`e_7`)!
  have hh1_128 : h₁ = fin256ToVec 128 := by
    by_contra hne
    have h4 := rk2_all_deriv_ne_128_rank_ge_4 h₁ hh1ne hne; omega
  subst hh1_128
  -- 2. Compute `f2Deriv (fin256ToVec 128) det3_rk2_a1 = x 1 * x 3` and extract `M₃, W, ℓ`!
  rcases invariant_wireSpan_deriv_const (fun t _ => (hinv t).1) hL4 with ⟨cL4, hcL4⟩
  rcases invariant_wireSpan_deriv_const (fun t _ => (hinv t).1) hL3 with ⟨cL3, hcL3⟩
  rcases invariant_wireSpan_deriv_const (fun t _ => (hinv t).1) hR3 with ⟨cR3, hcR3⟩
  rcases invariant_wireSpan_deriv_const (fun t _ => (hinv t).1) hQ0 with ⟨cQ0, hcQ0⟩
  let M₃ : BFun 8 := cL3 • R₃ + cR3 • L₃ + fun _ => cL3 * cR3
  have hM3_mem : M₃ ∈ wireSpan P3 3 :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hR3) (Submodule.smul_mem _ _ hL3))
      (Submodule.mem_sup_left (isAffine_const _))
  have hbd_eq : ∀ x : Vec 8, x 1 * x 3 = (R₄' x + α₃) * M₃ x + cL4 * R₄' x + cQ0 := fun x => by
    rw [← rk2_128_deriv_eq x, hfeq]; simp only [f2Deriv, Pi.add_apply, Pi.mul_apply]
    have hR1x : R₄' (x + fin256ToVec 128) = R₄' x := by
      have h := congr_fun hR1 x; simp only [f2Deriv, Pi.zero_apply] at h
      calc R₄' (x + fin256ToVec 128) = (R₄' (x + fin256ToVec 128) + R₄' x) + R₄' x := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = R₄' x := by rw [h, zero_add]
    have hL4x : L₄' (x + fin256ToVec 128) = L₄' x + cL4 := by
      have h := congr_fun hcL4 x; simp only [f2Deriv] at h
      calc L₄' (x + fin256ToVec 128) = (L₄' (x + fin256ToVec 128) + L₄' x) + L₄' x := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = L₄' x + cL4 := by rw [h, add_comm]
    have hL3x : L₃ (x + fin256ToVec 128) = L₃ x + cL3 := by
      have h := congr_fun hcL3 x; simp only [f2Deriv] at h
      calc L₃ (x + fin256ToVec 128) = (L₃ (x + fin256ToVec 128) + L₃ x) + L₃ x := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = L₃ x + cL3 := by rw [h, add_comm]
    have hR3x : R₃ (x + fin256ToVec 128) = R₃ x + cR3 := by
      have h := congr_fun hcR3 x; simp only [f2Deriv] at h
      calc R₃ (x + fin256ToVec 128) = (R₃ (x + fin256ToVec 128) + R₃ x) + R₃ x := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = R₃ x + cR3 := by rw [h, add_comm]
    have hQ0x : Q₀ (x + fin256ToVec 128) = Q₀ x + cQ0 := by
      have h := congr_fun hcQ0 x; simp only [f2Deriv] at h
      calc Q₀ (x + fin256ToVec 128) = (Q₀ (x + fin256ToVec 128) + Q₀ x) + Q₀ x := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = Q₀ x + cQ0 := by rw [h, add_comm]
    rw [hR1x, hL4x, hL3x, hR3x, hQ0x]
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    dsimp only [M₃]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc (R₄' x + α₃) * ((L₃ x + cL3) * (R₃ x + cR3)) + (L₄' x + cL4) * R₄' x + (Q₀ x + cQ0) +
          ((R₄' x + α₃) * (L₃ x * R₃ x) + L₄' x * R₄' x + Q₀ x)
        = (R₄' x + α₃) * (cL3 * R₃ x + cR3 * L₃ x + cL3 * cR3) + cL4 * R₄' x + cQ0 +
          2 * ((R₄' x + α₃) * (L₃ x * R₃ x) + L₄' x * R₄' x + Q₀ x) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  rcases invariant_wireSpan_deriv_const (fun t _ => (hinv t).2) hM3_mem with ⟨cM3, hcM3⟩
  let ℓ : BFun 8 := fun x => h₂ 3 * x 1 + h₂ 1 * x 3 + h₂ 1 * h₂ 3
  have hM3_eq : ∀ x : Vec 8, M₃ x = ℓ x + cM3 * (R₄' x + α₃ + 1) + cL4 := fun x => by
    have h0 := hbd_eq x; have h1 := hbd_eq (x + h₂)
    have hR2x : R₄' (x + h₂) = R₄' x + 1 := by
      have h := congr_fun hR2 x; simp only [f2Deriv] at h
      calc R₄' (x + h₂) = (R₄' (x + h₂) + R₄' x) + R₄' x := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = R₄' x + 1 := by rw [h, add_comm]
    have hM3x : M₃ (x + h₂) = M₃ x + cM3 := by
      have h := congr_fun hcM3 x; simp only [f2Deriv] at h
      calc M₃ (x + h₂) = (M₃ (x + h₂) + M₃ x) + M₃ x := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = M₃ x + cM3 := by rw [h, add_comm]
    rw [hR2x, hM3x] at h1
    have hadd : (x + h₂) 1 * (x + h₂) 3 + x 1 * x 3 = ℓ x := by
      simp only [Pi.add_apply, ℓ]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (x 1 + h₂ 1) * (x 3 + h₂ 3) + x 1 * x 3 = h₂ 3 * x 1 + h₂ 1 * x 3 + h₂ 1 * h₂ 3 + 2 * (x 1 * x 3) := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
    have hrhs : ((R₄' x + 1 + α₃) * (M₃ x + cM3) + cL4 * (R₄' x + 1) + cQ0) +
        ((R₄' x + α₃) * M₃ x + cL4 * R₄' x + cQ0) = M₃ x + cM3 * (R₄' x + α₃ + 1) + cL4 := by
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc _ = M₃ x + cM3 * (R₄' x + α₃ + 1) + cL4 + 2 * ((R₄' x + α₃) * M₃ x + cL4 * R₄' x + cQ0) := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
    have hcomb : ℓ x = M₃ x + cM3 * (R₄' x + α₃ + 1) + cL4 := by rw [← hadd, h1, h0, hrhs]
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc M₃ x = M₃ x + 2 * (cM3 * (R₄' x + α₃ + 1) + cL4) := by rw [h2, zero_mul, add_zero]
      _ = (M₃ x + cM3 * (R₄' x + α₃ + 1) + cL4) + cM3 * (R₄' x + α₃ + 1) + cL4 := by ring
      _ = ℓ x + cM3 * (R₄' x + α₃ + 1) + cL4 := by rw [← hcomb]
  have hbd_ell : ∀ x : Vec 8, x 1 * x 3 = (R₄' x + α₃) * ℓ x + (α₃ * cL4 + cQ0) := fun x => by
    rw [hbd_eq x, hM3_eq x]
    have hzero : (R₄' x + α₃) * (R₄' x + α₃ + 1) = 0 := by
      calc (R₄' x + α₃) * (R₄' x + α₃ + 1) = (R₄' x + α₃) * (R₄' x + α₃) + (R₄' x + α₃) := by ring
        _ = 0 := by rw [zmod2_mul_self, zmod2_add_self]
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc (R₄' x + α₃) * (ℓ x + cM3 * (R₄' x + α₃ + 1) + cL4) + cL4 * R₄' x + cQ0
        = (R₄' x + α₃) * ℓ x + cM3 * ((R₄' x + α₃) * (R₄' x + α₃ + 1)) + (α₃ * cL4 + cQ0) + 2 * (cL4 * R₄' x) := by ring
      _ = (R₄' x + α₃) * ℓ x + (α₃ * cL4 + cQ0) := by rw [hzero, mul_zero, add_zero, h2, zero_mul, add_zero]
  -- Factor `L₃ * R₃ = W * M₃` with `W ∈ wireSpan P3 3`!
  have hc3_ne : cL3 ≠ 0 ∨ cR3 ≠ 0 := by
    by_contra h0; push Not at h0
    have hM0 : ∀ x, M₃ x = 0 := fun x => by simp [M₃, h0.1, h0.2]
    have h1 := hbd_eq 0; have h2 := hbd_eq (Pi.single 1 1 + Pi.single 3 1)
    have hℓ0 : ∀ x, ℓ x = cL4 := fun x => by
      have h := hM3_eq x; rw [hM0 x] at h
      have hM0' : cM3 = 0 := by have := congr_fun hcM3 0; simp [f2Deriv, hM0] at this; exact this.symm
      rw [hM0', zero_mul, add_zero] at h
      calc ℓ x = (ℓ x + cL4) + cL4 := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = cL4 := by rw [← h, zero_add]
    have hℓa := hℓ0 0; have hℓb := hℓ0 (Pi.single 1 1); have hℓd := hℓ0 (Pi.single 3 1)
    have hh3 : h₂ 3 = 0 := by
      have : ℓ (Pi.single 1 1) + ℓ 0 = 0 := by rw [hℓb, hℓa, zmod2_add_self]
      simpa [ℓ, Pi.single_apply, add_assoc, zmod2_add_self] using this
    have hh1 : h₂ 1 = 0 := by
      have : ℓ (Pi.single 3 1) + ℓ 0 = 0 := by rw [hℓd, hℓa, zmod2_add_self]
      simpa [ℓ, Pi.single_apply, add_assoc, zmod2_add_self] using this
    have hc_eq : (0 : ZMod 2) = 1 := by
      have e0 := hbd_ell 0; have e1 := hbd_ell (Pi.single 1 1 + Pi.single 3 1)
      have hl0 : ℓ 0 = 0 := by simp [ℓ, hh1, hh3]
      have hl1 : ℓ (Pi.single 1 1 + Pi.single 3 1) = 0 := by simp [ℓ, hh1, hh3]
      rw [hl0] at e0; rw [hl1] at e1
      simp only [Pi.zero_apply, zero_add, mul_zero] at e0
      simp only [Pi.add_apply, Pi.single_apply, ↓reduceIte, show (1 : Fin 8) ≠ 3 by decide,
        show (3 : Fin 8) ≠ 1 by decide, add_zero, zero_add, one_mul, mul_zero] at e1
      exact e0.trans e1.symm
    exact zero_ne_one hc_eq
  have hex_W : ∃ W : BFun 8, W ∈ wireSpan P3 3 ∧ L₃ * R₃ = W * M₃ := by
    rcases zmod2_eq_zero_or_one cL3 with rfl | rfl <;> rcases zmod2_eq_zero_or_one cR3 with rfl | rfl
    · exact (hc3_ne.elim (fun h => h rfl) (fun h => h rfl)).elim
    · exact ⟨R₃, hR3, by ext x; simp [M₃, mul_comm]⟩
    · exact ⟨L₃, hL3, by ext x; simp [M₃]⟩
    · refine ⟨L₃, hL3, ?_⟩; ext x; simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, M₃]
      have hsq : L₃ x * L₃ x = L₃ x := zmod2_mul_self _
      calc L₃ x * R₃ x = L₃ x * R₃ x + (L₃ x * L₃ x + L₃ x) := by rw [hsq, zmod2_add_self, add_zero]
        _ = L₃ x * (R₃ x + L₃ x + 1) := by ring
  rcases hex_W with ⟨W, hW_mem, hLR3_eq⟩
  have hfeq_W : ∀ x : Vec 8, det3_rk2_a1 x = (R₄' x + α₃) * W x * (ℓ x + cL4) + L₄' x * R₄' x + Q₀ x := fun x => by
    rw [hfeq]; simp only [Pi.add_apply, Pi.mul_apply, hLR3_eq, hM3_eq x]
    have hzero : (R₄' x + α₃) * (R₄' x + α₃ + 1) = 0 := by
      calc (R₄' x + α₃) * (R₄' x + α₃ + 1) = (R₄' x + α₃) * (R₄' x + α₃) + (R₄' x + α₃) := by ring
        _ = 0 := by rw [zmod2_mul_self, zmod2_add_self]
    calc (R₄' x + α₃) * (W x * (ℓ x + cM3 * (R₄' x + α₃ + 1) + cL4)) + L₄' x * R₄' x + Q₀ x
        = (R₄' x + α₃) * W x * (ℓ x + cL4) + cM3 * W x * ((R₄' x + α₃) * (R₄' x + α₃ + 1)) + L₄' x * R₄' x + Q₀ x := by ring
      _ = _ := by rw [hzero, mul_zero, add_zero]
  -- 4. Dispatch on `(h₂ 1, h₂ 3)` (`(0,0)` impossible, `(_, 1)` direct, `(1, 0)` via transpose `rk2GenLin 4`)!
  rcases zmod2_eq_zero_or_one (h₂ 3) with hd0 | hd1
  · rcases zmod2_eq_zero_or_one (h₂ 1) with hb0 | hb1
    · have h0 := hbd_ell 0; have h1 := hbd_ell (Pi.single 1 1 + Pi.single 3 1)
      simp only [ℓ, hb0, hd0, zero_mul, add_zero, mul_zero, Pi.zero_apply, Pi.add_apply, Pi.single_apply,
        ↓reduceIte, show (1 : Fin 8) ≠ 3 by decide, show (3 : Fin 8) ≠ 1 by decide, one_mul] at h0 h1
      exact zero_ne_one (h0.trans h1.symm)
    · -- `(h₂ 1, h₂ 3) = (1, 0)`: apply transpose `rk2GenLin 4` (swaps coords `1 ↔ 3`, fixes `128`, preserves `det3_rk2_a1`)!
      let T : Vec 8 →ₗ[ZMod 2] Vec 8 := rk2GenLin 4
      have hT_invol : ∀ x, T (T x) = x := rk2GenLin_invol 4
      have hT_pres : ∀ x, det3_rk2_a1 (T x) = det3_rk2_a1 x := fun x => by
        simpa [T, rk2GenShift] using rk2GenAff_preserves 4 x
      have hT_128 : T (fin256ToVec 128) = fin256ToVec 128 := by
        rw [rk2GenLin_fin256ToVec]; decide
      let P3' : MCProgram 8 3 := P3.substAffine 0 T
      have hws' : ∀ g ∈ wireSpan P3 3, (fun y => g (T y)) ∈ wireSpan P3' 3 := fun g hg => by
        simpa [P3'] using P3.substAffine_wireSpan 0 T hg
      refine rk2_caseB_rk2_kill_d1 false P3' (T h₂) (fun y => R₄' (T y)) (fun y => L₄' (T y)) (fun y => W (T y)) (fun y => Q₀ (T y))
        α₃ cL4 (α₃ * cL4 + cQ0)
        (by simp [T, rk2GenLin, rk2GenFun, hb1])
        (by simp [T, rk2GenLin, rk2GenFun, hd0, boolToZ2])
        (fun t => ⟨fun y => by simp only [P3', MCProgram.gateFun, P3.substAffine_allWires_gate, zero_add, map_add, hT_128]; exact (hinv t).1 (T y),
                   fun y => by simp only [P3', MCProgram.gateFun, P3.substAffine_allWires_gate, zero_add, map_add, hT_invol]; exact (hinv t).2 (T y)⟩)
        (hws' _ hL4) (hws' _ hW_mem) (hws' _ hQ0)
        (fun y => by
          have h := hbd_ell (T y)
          have h13 : (T y) 1 = y 3 ∧ (T y) 3 = y 1 := by simp [T, rk2GenLin, rk2GenFun]
          have hT21 : (T h₂) 1 = 0 := by simp [T, rk2GenLin, rk2GenFun, hd0]
          simpa [ℓ, h13.1, h13.2, hT21, hb1, hd0, mul_comm] using h)
        (fun y => by
          have h := hfeq_W (T y)
          have h13 : (T y) 1 = y 3 ∧ (T y) 3 = y 1 := by simp [T, rk2GenLin, rk2GenFun]
          have hT21 : (T h₂) 1 = 0 := by simp [T, rk2GenLin, rk2GenFun, hd0]
          rw [← hT_pres y, h]; simp [ℓ, h13.2, hT21, hb1, hd0])
  · rcases zmod2_eq_zero_or_one (h₂ 1) with hb0 | hb1
    · exact rk2_caseB_rk2_kill_d1 false P3 h₂ R₄' L₄' W Q₀ α₃ cL4 (α₃ * cL4 + cQ0) hd1 hb0.symm hinv hL4 hW_mem hQ0
        (fun x => by simpa [ℓ, hd1] using hbd_ell x)
        (fun x => by simpa [ℓ, hd1] using hfeq_W x)
    · exact rk2_caseB_rk2_kill_d1 true P3 h₂ R₄' L₄' W Q₀ α₃ cL4 (α₃ * cL4 + cQ0) hd1 hb1.symm hinv hL4 hW_mem hQ0
        (fun x => by simpa [ℓ, hd1] using hbd_ell x)
        (fun x => by simpa [ℓ, hd1] using hfeq_W x)

namespace Internal

/-- **Headline Orbit 2 Lower Bound (`mc_det3_rk2_a1_ge_6`):**
Every unrestricted Boolean circuit over `𝔽₂` computing `det₃|_{a+e=1}` requires at least `6` AND gates! -/
theorem mc_det3_rk2_a1_ge_6 (C : MCCircuit 8 1)
    (hC : C.computes (fun _ => det3_rk2_a1)) : 6 ≤ C.mcSize := by
  by_contra hlt
  have hge4 : 4 ≤ C.mcSize := by
    have := mcSize_ge_half_of_noLinStruct hasNoLinStruct_det3_rk2_a1 C hC; omega
  have h5 : ∃ C5 : MCCircuit 8 1, C5.mcSize = 5 ∧ C5.computes (fun _ => det3_rk2_a1) := by
    have h45 : C.mcSize = 4 ∨ C.mcSize = 5 := by omega
    rcases h45 with h4 | h5
    · rcases C.padOne with ⟨C', hsz', hcomp'⟩
      exact ⟨C', by omega, hcomp' _ hC⟩
    · exact ⟨C, h5, hC⟩
  rcases h5 with ⟨C5, hsz5, hC5⟩
  rcases penultimate_gate_kernel_dichotomy isCubic_det3_rk2_a1 hasNoLinStruct_det3_rk2_a1 C5 hC5 hsz5 with
    ⟨P3, h₁, h₂, hh1ne, hh2ne, hh12ne, hinv, hcases⟩
  rcases hcases with hA | hB1 | hB2 | hB3 | hBrk2
  · -- Case A: split on `fin256ToVec 128 ∈ {h₁, h₂, h₁ + h₂}`!
    rcases hA with ⟨hD1_mem, hD2_mem, Q₀, L₃, R₃, L₄, R₄, hQ₀, hL₃, hR₃, hL₄, hR₄, hfeq⟩
    by_cases hei : h₁ = fin256ToVec 128 ∨ h₂ = fin256ToVec 128 ∨ h₁ + h₂ = fin256ToVec 128
    · exact rk2_caseA_ei_kill P3 h₁ h₂ hh1ne hh2ne hh12ne hei hinv hD1_mem hD2_mem
        Q₀ L₃ R₃ L₄ R₄ hQ₀ hL₃ hR₃ hL₄ hR₄ hfeq
    · push Not at hei
      exact rk2_caseA_444_kill P3 h₁ h₂ hh1ne hh2ne hh12ne hei.1 hei.2.1 hei.2.2 hinv hD1_mem hD2_mem
        Q₀ L₃ R₃ L₄ R₄ hQ₀ hL₃ hR₃ hL₄ hR₄ hfeq
  · -- Case B1: killed directly by `rk2_B1_all_ok` + `rk2B1PairOk_sound`!
    rcases hB1 with ⟨a, b, hane, hbne, habne, c₁, c₂, himp⟩
    let ma := vecToFin256 a
    have hma : ma ≠ 0 := fun h0 => hane ((vecToFin256_eq_zero_iff a).mp h0)
    let w := rk2NormWord ma
    let ra := rk2DirWordFin w ma
    let rb := rk2DirWordFin w (vecToFin256 b)
    have hra_v : fin256ToVec ra = rk2WordLin w a := by simp [ra, ma, ← rk2WordLin_fin256ToVec, fin256ToVec_vecToFin256]
    have hrb_v : fin256ToVec rb = rk2WordLin w b := by simp [rb, ← rk2WordLin_fin256ToVec, fin256ToVec_vecToFin256]
    have hrb0 : rb ≠ 0 := by
      intro h0; apply hbne
      have h1 : rk2WordLin w b = 0 := by rw [← hrb_v, h0]; ext i; fin_cases i <;> decide
      rw [← rk2WordLin_inv w b, h1, map_zero]
    have hrba : rb ≠ ra := by
      intro heq; apply habne
      have h1 : rk2WordLin w a = rk2WordLin w b := by rw [← hra_v, ← hrb_v, heq]
      rw [← rk2WordLin_inv w a, ← rk2WordLin_inv w b, h1]
    have hra_mem : ra ∈ ([1, 2, 3, 4, 12, 36, 37, 39, 47, 48, 56, 128] : List (Fin 256)) := by
      dsimp only [ra, w]
      rcases rk2NormWord_spec ma hma with h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
    have hok := rk2_B1_all_ok ra hra_mem rb hrb0 hrba
    rcases rk2B1PairOk_sound ra.val rb.val hok (c₁ == 1) (!(c₂ == 1)) with ⟨x, hxa, hxb⟩
    have hx_a : f2Deriv a det3_rk2_a1 (rk2WordAff w.reverse (fin256ToVec x)) = c₁ := by
      have htr := congr_fun (rk2_f2Deriv_transport w a) (fin256ToVec x)
      rw [← hra_v, rk2_f2Deriv_eq_bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec, hxa] at htr
      rw [← htr]; exact (zmod2_eq_boolToZ2 c₁).symm
    have hx_b : f2Deriv b det3_rk2_a1 (rk2WordAff w.reverse (fin256ToVec x)) = c₂ := himp _ hx_a
    have htrb := congr_fun (rk2_f2Deriv_transport w b) (fin256ToVec x)
    rw [← hrb_v, rk2_f2Deriv_eq_bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec, hxb] at htrb
    rw [hx_b, zmod2_eq_boolToZ2 c₂] at htrb
    cases hc : (c₂ == 1) <;> simp [hc, boolToZ2] at htrb
  · -- Case B2: killed directly by `rk2_caseB2_kill`!
    rcases hB2 with ⟨hD12, hD1_mem, c, Q, hQ_mem, hQeq⟩
    exact rk2_caseB2_kill P3 h₁ h₂ hh1ne hD12 hD1_mem c Q hQ_mem hQeq
  · -- Case B3-rk2: impossible since `fin256ToVec 128` is the UNIQUE nonzero direction of rank ≤ 2!
    rcases hB3 with ⟨hr1, hr2, _⟩
    have h1 : h₁ = fin256ToVec 128 := by
      by_contra hne; have := rk2_all_deriv_ne_128_rank_ge_4 h₁ hh1ne hne; omega
    have h2 : h₂ = fin256ToVec 128 := by
      by_contra hne; have := rk2_all_deriv_ne_128_rank_ge_4 h₂ hh2ne hne; omega
    exact hh12ne (h1.trans h2.symm)
  · -- Case B-rk2 (`Micro-corner #1`): killed directly by `rk2_caseB_rk2_kill`!
    rcases hBrk2 with ⟨hrk1, R₄', L₄', L₃, R₃, Q₀, α₃, hR4, hL4, hL3, hR3, hQ0, hR1, hR2, hfeq⟩
    exact rk2_caseB_rk2_kill P3 h₁ h₂ hh1ne hh2ne hh12ne hinv hrk1 R₄' L₄' L₃ R₃ Q₀ α₃
      hR4 hL4 hL3 hR3 hQ0 hR1 hR2 hfeq

/-! ## Section 4.4: HEADLINE THEOREM — Unrestricted `MC(det₃) ≥ 7` (`7 ≤ MC(det₃) ≤ 8`)! -/

/-- **HEADLINE TARGET A LOWER BOUND (`mc_det3_ge_7`):**
Every unrestricted Boolean circuit over `𝔽₂` computing the `3×3` binary determinant/permanent `det₃`
requires at least **`7`** AND gates (`7 ≤ MC(det₃) ≤ 8`)!
Proof: strong induction on `C.mcSize` via `gl3RowReduce_spec` (`GL₃(𝔽₂) × GL₃(𝔽₂)` Gate-0 normalization)
and `substAffine_elim_gate0` into the three canonical hyperplane orbits (`mc_det3_rk1_a0_ge_6`,
`mc_det3_rk2_a1_ge_6`, `mc_det3_rk3_tr0_ge_6`)! -/
theorem mc_det3_ge_7 (C : MCCircuit 9 1) (hC : C.computes (fun _ => det3)) : 7 ≤ C.mcSize := by
  have haux : ∀ k : ℕ, k ≤ 6 → ∀ C : MCCircuit 9 1, C.mcSize = k → C.computes (fun _ => det3) → False := by
    intro k
    induction k with
    | zero =>
      intro _ C hsz hC
      have haff : IsAffine det3 := by
        rcases C with ⟨g, P, out⟩
        dsimp only at hsz hC; subst hsz
        have hcomp : det3 = fun x => (out 0).eval (P.allWires x) := funext fun x => (hC x 0).symm
        rw [hcomp]; exact wireSpan_zero_isAffine P _ (affine_eval_mem_wireSpan P (out 0))
      have hq : IsQuad det3 := isQuad_of_isAffine haff
      have h0 := congr_fun (hq (Pi.single 0 1) (Pi.single 4 1) (Pi.single 8 1)) 0
      exact absurd h0 (by decide)
    | succ k' ih =>
      intro hk C hsz hC
      have hpos : 0 < C.mcSize := by omega
      let w : Vec 9 := (C.program.gateLhsAff ⟨0, hpos⟩).mask
      by_cases hw : w = 0
      · rcases substAffine_elim_gate0 C hC hpos 0 LinearMap.id
            (Or.inl ⟨0, fun y => by change w ⬝ᵥ (0 + y) = 0; rw [hw, zero_dotProduct]⟩) with ⟨C', hsz', hC'⟩
        have hC'' : C'.computes (fun _ => det3) := fun y j => by
          simpa using hC' y j
        exact ih (by omega) C' (by omega) hC''
      · let pq := gl3RowReduce (vec9ToMat w)
        let P := pq.1
        let Q := pq.2
        rcases gl3RowReduce_spec w hw with ⟨hP, hQ, horb⟩
        let T : Vec 9 →ₗ[ZMod 2] Vec 9 := gl3ActLin Pᵀ Qᵀ
        have hT_det : ∀ x : Vec 9, det3 (T x) = det3 x := fun x =>
          det3_gl3ActLin Pᵀ Qᵀ (by rw [Matrix.det_transpose, hP]) (by rw [Matrix.det_transpose, hQ]) x
        have hT_dot : ∀ x : Vec 9, w ⬝ᵥ T x = matToVec9 (P * vec9ToMat w * Q) ⬝ᵥ x := fun x => by
          simpa [T, Matrix.transpose_transpose] using dotProduct_gl3ActLin Pᵀ Qᵀ w x
        rcases horb with h1 | h2 | h3
        · -- Orbit 1 (`matRk1`): restrict to `a = 0` (`det3_rk1_a0`)!
          let emb1 : Vec 8 →ₗ[ZMod 2] Vec 9 :=
            { toFun := fun y => ![0, y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7]
              map_add' := fun x y => by ext i; fin_cases i <;> simp
              map_smul' := fun r x => by ext i; fin_cases i <;> simp }
          rcases substAffine_elim_gate0 C hC hpos 0 (T.comp emb1) (Or.inl ⟨0, fun y => by
              change w ⬝ᵥ (0 + T (emb1 y)) = 0
              rw [zero_add, hT_dot, h1]
              have hdot : ∀ v : Vec 9, matToVec9 matRk1 ⬝ᵥ v = v 0 := fun v => by
                have h0 : matToVec9 matRk1 = Pi.single 0 1 := by ext i; fin_cases i <;> decide
                rw [h0, single_dotProduct, one_mul]
              rw [hdot]; rfl⟩) with ⟨C', hsz', hC'⟩
          have hC'' : C'.computes (fun _ => det3_rk1_a0) := fun y j => by
            have h := hC' y j; dsimp only at h
            rw [zero_add, LinearMap.comp_apply, hT_det] at h
            have hdet : det3 (emb1 y) = det3_rk1_a0 y := by
              simp [det3, det3_rk1_a0, emb1]
            rwa [hdet] at h
          have h6 := mc_det3_rk1_a0_ge_6 C' hC''; omega
        · -- Orbit 2 (`matRk2`): restrict to `a + e = 1` (`det3_rk2_a1`)!
          let x2 : Vec 9 := Pi.single 4 1
          let emb2 : Vec 8 →ₗ[ZMod 2] Vec 9 :=
            { toFun := fun y => ![y 0, y 1, y 2, y 3, y 0, y 4, y 5, y 6, y 7]
              map_add' := fun x y => by ext i; fin_cases i <;> simp
              map_smul' := fun r x => by ext i; fin_cases i <;> simp }
          rcases substAffine_elim_gate0 C hC hpos (T x2) (T.comp emb2) (Or.inl ⟨1, fun y => by
              change w ⬝ᵥ (T x2 + T (emb2 y)) = 1
              rw [← map_add, hT_dot, h2]
              have hdot : ∀ v : Vec 9, matToVec9 matRk2 ⬝ᵥ v = v 0 + v 4 := fun v => by
                have h0 : matToVec9 matRk2 = Pi.single 0 1 + Pi.single 4 1 := by ext i; fin_cases i <;> decide
                rw [h0, add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]
              rw [hdot]
              simp [x2, emb2, add_comm (1 : ZMod 2), ← add_assoc, zmod2_add_self]⟩) with ⟨C', hsz', hC'⟩
          have hC'' : C'.computes (fun _ => det3_rk2_a1) := fun y j => by
            have h := hC' y j; dsimp only at h
            rw [LinearMap.comp_apply, ← map_add, hT_det] at h
            have hdet : det3 (x2 + emb2 y) = det3_rk2_a1 y := by
              simp [det3, det3_rk2_a1, x2, emb2]; ring
            rwa [hdet] at h
          have h6 := mc_det3_rk2_a1_ge_6 C' hC''; omega
        · -- Orbit 3 (`matRk3`): restrict to `a + e + i = 0` (`det3_rk3_tr0`)!
          let emb3 : Vec 8 →ₗ[ZMod 2] Vec 9 :=
            { toFun := fun y => ![y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7, y 0 + y 4]
              map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
              map_smul' := fun r x => by ext i; fin_cases i <;> simp; ring }
          rcases substAffine_elim_gate0 C hC hpos 0 (T.comp emb3) (Or.inl ⟨0, fun y => by
              change w ⬝ᵥ (0 + T (emb3 y)) = 0
              rw [zero_add, hT_dot, h3]
              have hdot : ∀ v : Vec 9, matToVec9 matRk3 ⬝ᵥ v = v 0 + v 4 + v 8 := fun v => by
                have h0 : matToVec9 matRk3 = Pi.single 0 1 + Pi.single 4 1 + Pi.single 8 1 := by ext i; fin_cases i <;> decide
                rw [h0, add_dotProduct, add_dotProduct, single_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, one_mul]
              have h0 : emb3 y 0 = y 0 := rfl
              have h4 : emb3 y 4 = y 4 := rfl
              have h8 : emb3 y 8 = y 0 + y 4 := rfl
              rw [hdot, h0, h4, h8, zmod2_add_self]⟩) with ⟨C', hsz', hC'⟩
          have hC'' : C'.computes (fun _ => det3_rk3_tr0) := fun y j => by
            have h := hC' y j; dsimp only at h
            rw [zero_add, LinearMap.comp_apply, hT_det] at h
            have hdet : det3 (emb3 y) = det3_rk3_tr0 y := by
              simp [det3, det3_rk3_tr0, emb3]
            rwa [hdet] at h
          have h6 := mc_det3_rk3_tr0_ge_6 C' hC''; omega
  by_contra hlt
  exact haux C.mcSize (by omega) C rfl hC


end Internal

end Det3MC7
