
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
    ext a b; simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, rk2_polarMat_eq_bool]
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
  have hsimp : ∀ i : Fin 8, i ≠ 7 → (if i = 7 then (1 : ZMod 2) else 0) = 0 := fun i hi => if_neg hi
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

/-- Case B1 checker for `det3_rk2_a1`. -/
def rk2B1PairOk (a b : Nat) : Bool :=
  let mask := (List.finRange 256).foldl (fun acc x =>
    let d1 := rk2DerivBool a x.val
    let d2 := rk2DerivBool b x.val
    let bit := (if d1 then 2 else 0) + (if d2 then 1 else 0)
    acc ||| (1 <<< bit)) 0
  mask == 15

lemma rk2B1PairOk_sound (a b : Nat) (h : rk2B1PairOk a b = true) (c1 c2 : Bool) :
    ∃ x : Fin 256, rk2DerivBool a x.val = c1 ∧ rk2DerivBool b x.val = c2 := by
  by_contra hall; push Not at hall
  let targetBit : Nat := (if c1 then 2 else 0) + (if c2 then 1 else 0)
  have hbit_zero : ∀ (l : List (Fin 256)) (acc : Nat),
      acc.testBit targetBit = false →
      (l.foldl (fun a0 x =>
        a0 ||| (1 <<< ((if rk2DerivBool a x.val then 2 else 0) + (if rk2DerivBool b x.val then 1 else 0)))) acc).testBit targetBit = false := by
    intro l; induction l with
    | nil => intro acc hacc; exact hacc
    | cons x t ih =>
      intro acc hacc; simp only [List.foldl_cons]; apply ih
      rw [Nat.testBit_or, hacc, Bool.false_or, Nat.testBit_shiftLeft]
      let bx := (if rk2DerivBool a x.val then 2 else 0) + (if rk2DerivBool b x.val then 1 else 0)
      have hne : bx ≠ targetBit := by
        intro heq
        have h1 : rk2DerivBool a x.val = c1 ∧ rk2DerivBool b x.val = c2 := by
          dsimp only [bx, targetBit] at heq
          cases hA : rk2DerivBool a x.val <;> cases hB : rk2DerivBool b x.val <;>
            cases c1 <;> cases c2 <;> simp_all
        exact hall x h1.1 h1.2
      by_cases hle : bx ≤ targetBit
      · have hgt : 1 ≤ targetBit - bx := by omega
        have hlt : 1 < 2 ^ (targetBit - bx) := Nat.one_lt_two_pow (by omega)
        simp [bx, hle, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
      · simp [bx, hle]
  have hz := hbit_zero (List.finRange 256) 0 (by simp)
  dsimp only [rk2B1PairOk] at h; simp only [beq_iff_eq] at h
  rw [h] at hz
  have h15 : (15 : Nat).testBit targetBit = true := by
    dsimp only [targetBit]; cases c1 <;> cases c2 <;> decide
  rw [h15] at hz; exact Bool.noConfusion hz

private lemma rk2_B1_ok_part1 :
    ([1, 2, 3, 4, 12, 36] : List (Fin 256)).all (fun r =>
      (List.finRange 16).all fun hi => (List.finRange 16).all fun lo =>
        let b : Nat := hi.val * 16 + lo.val
        if b == 0 || b == r.val then true else rk2B1PairOk r.val b) = true := by decide

private lemma rk2_B1_ok_part2 :
    ([37, 39, 47, 48, 56, 128] : List (Fin 256)).all (fun r =>
      (List.finRange 16).all fun hi => (List.finRange 16).all fun lo =>
        let b : Nat := hi.val * 16 + lo.val
        if b == 0 || b == r.val then true else rk2B1PairOk r.val b) = true := by decide

lemma rk2_B1_all_ok (r : Fin 256)
    (hr : r ∈ ([1, 2, 3, 4, 12, 36, 37, 39, 47, 48, 56, 128] : List (Fin 256)))
    (b : Fin 256) (hb0 : b ≠ 0) (hbr : b ≠ r) : rk2B1PairOk r.val b.val = true := by
  have hbne0 : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
  have hbner : b.val ≠ r.val := fun h => hbr (Fin.ext h)
  have hcheck : ((List.finRange 16).all fun hi => (List.finRange 16).all fun lo =>
      let bv : Nat := hi.val * 16 + lo.val
      if bv == 0 || bv == r.val then true else rk2B1PairOk r.val bv) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.all_eq_true.mp rk2_B1_ok_part1 1 (by simp)
    · exact List.all_eq_true.mp rk2_B1_ok_part1 2 (by simp)
    · exact List.all_eq_true.mp rk2_B1_ok_part1 3 (by simp)
    · exact List.all_eq_true.mp rk2_B1_ok_part1 4 (by simp)
    · exact List.all_eq_true.mp rk2_B1_ok_part1 12 (by simp)
    · exact List.all_eq_true.mp rk2_B1_ok_part1 36 (by simp)
    · exact List.all_eq_true.mp rk2_B1_ok_part2 37 (by simp)
    · exact List.all_eq_true.mp rk2_B1_ok_part2 39 (by simp)
    · exact List.all_eq_true.mp rk2_B1_ok_part2 47 (by simp)
    · exact List.all_eq_true.mp rk2_B1_ok_part2 48 (by simp)
    · exact List.all_eq_true.mp rk2_B1_ok_part2 56 (by simp)
    · exact List.all_eq_true.mp rk2_B1_ok_part2 128 (by simp)
  have h1 := List.all_eq_true.mp hcheck ⟨b.val / 16, by omega⟩ (List.mem_finRange _)
  have h2 := List.all_eq_true.mp h1 ⟨b.val % 16, by omega⟩ (List.mem_finRange _)
  have hbv : b.val / 16 * 16 + b.val % 16 = b.val := by omega
  dsimp only at h2; rw [hbv] at h2
  have hc : (b.val == 0 || b.val == r.val) = false := by
    simp [Bool.or_eq_false_iff, hbne0, hbner]
  rw [hc] at h2; simpa using h2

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
  have hbit : ∀ k : Fin 8, bit8 (u.val &&& x.val) k.val = (bit8 u.val k.val && bit8 x.val k.val) :=
    fun k => by simp [bit8, Nat.testBit_and]
  simp only [dotProduct, Fin.sum_univ_eight, fin256ToVec, bitParity8, hbit, boolToZ2_xor, boolToZ2_and]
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
        rcases hmod with h | h <;> simp [h, Nat.add_mod] <;> decide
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
        rcases hmod with h | h <;> simp [h, Nat.add_mod] <;> decide
  rintro ⟨Q, hQq, hQeq⟩
  refine dual_witness_refutes_quad_on
    (fun x => f2Deriv (fin256ToVec 48) det3_rk2_a1 x = boolToZ2 c ∧ fin256ToVec u ⬝ᵥ x = boolToZ2 eps)
    det3_rk2_a1 (L.map fin256ToVec) ?_ ?_ ?_ ?_ ?_ ⟨Q, hQq, fun x hx => hQeq x hx.1 hx.2⟩
  · intro x hx; rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
    have hmc := List.all_eq_true.mp hmem m hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hmc
    refine ⟨?_, ?_⟩
    · rw [rk2_f2Deriv_eq_bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec, hmc.1]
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
  · refine ⟨(rk2Mc2Wit0 u).1, rk2_half_witness_refutes false u _ _ ?_⟩
    by_cases h64 : u.val < 64
    · have h := List.all_eq_true.mp rk2_mc2_c0_q0 ⟨u.val, h64⟩ (List.mem_finRange _)
      have heq : (⟨u.val, by omega⟩ : Fin 256) = u := Fin.ext rfl
      dsimp only at h; rw [heq] at h
      have hc : (u.val == 0 || u.val == 8 || u.val == 10) = false := by
        simp [Bool.or_eq_false_iff, hne0, hne8, hne10]
      rw [hc] at h; simpa using h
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
  · refine ⟨(rk2Mc2Wit1 u).1, rk2_half_witness_refutes true u _ _ ?_⟩
    by_cases h64 : u.val < 64
    · have h := List.all_eq_true.mp rk2_mc2_c1_q0 ⟨u.val, h64⟩ (List.mem_finRange _)
      have heq : (⟨u.val, by omega⟩ : Fin 256) = u := Fin.ext rfl
      dsimp only at h; rw [heq] at h
      have hc : (u.val == 0 || u.val == 8 || u.val == 10) = false := by
        simp [Bool.or_eq_false_iff, hne0, hne8, hne10]
      rw [hc] at h; simpa using h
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
    have hed : vecToFin256 ed = 8 := by decide
    have hadd : vecToFin256 (x + ed) = fin256Xor (vecToFin256 x) 8 := by
      have h1 := fin256ToVec_xor (vecToFin256 x) 8
      rw [fin256ToVec_vecToFin256, ← hed, fin256ToVec_vecToFin256] at h1
      rw [← h1, vecToFin256_fin256ToVec]
    rw [rk2_f2Deriv_eq_bool, rk2_f2Deriv_eq_bool, hadd]
    simp only [fin256Xor, vecToFin256_fin256ToVec, hdec]
  have h48_ei : ∀ x : Vec 8, f2Deriv (fin256ToVec 48) det3_rk2_a1 (x + ei) =
      f2Deriv (fin256ToVec 48) det3_rk2_a1 x := by
    have hdec : ∀ m : Fin 256, rk2DerivBool 48 (m.val ^^^ 128) = rk2DerivBool 48 m.val :=
      forall_fin256_of_16x16 _ (by decide)
    intro x
    have hei : vecToFin256 ei = 128 := by decide
    have hadd : vecToFin256 (x + ei) = fin256Xor (vecToFin256 x) 128 := by
      have h1 := fin256ToVec_xor (vecToFin256 x) 128
      rw [fin256ToVec_vecToFin256, ← hei, fin256ToVec_vecToFin256] at h1
      rw [← h1, vecToFin256_fin256ToVec]
    rw [rk2_f2Deriv_eq_bool, rk2_f2Deriv_eq_bool, hadd]
    simp only [fin256Xor, vecToFin256_fin256ToVec, hdec]
  let m : BFun 8 := fun x => (if isBD then x 1 + x 3 else x 3) + cm
  have hm_ed : ∀ x, m (x + ed) = m x + 1 := fun x => by
    dsimp only [m, ed]; cases isBD <;> simp [Pi.single_apply] <;> ring
  have hm_ei : ∀ x, m (x + ei) = m x := fun x => by
    dsimp only [m, ei]; cases isBD <;> simp [Pi.single_apply]
  have hf_ed : ∀ x : Vec 8, f2Deriv ed det3_rk2_a1 x = x 1 * x 7 + x 2 * x 6 := fun x => by
    simp only [f2Deriv, det3_rk2_a1, ed, Pi.add_apply, Pi.single_apply]
    have hsimp : ∀ i : Fin 8, i ≠ 3 → (if i = 3 then (1 : ZMod 2) else 0) = 0 := fun i hi => if_neg hi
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
  have haffQ : IsAffine affQ := hQq ed
  have hslice : ∀ x : Vec 8, f2Deriv (fin256ToVec 48) det3_rk2_a1 x = boolToZ2 c → m x = 0 →
      x 1 * x 7 + x 2 * x 6 = u₀' x * v₀' x + affQ x := by
    intro x h48 hmx
    have h0 := hfeq x h48
    have h1 := hfeq (x + ed) ((h48_ed x).trans h48)
    have h0' : det3_rk2_a1 x = Q x := by simpa [m, hmx] using h0
    have h1' : det3_rk2_a1 (x + ed) = u₀' x * v₀' x + Q (x + ed) := by
      have hm1 : m (x + ed) = 1 := by rw [hm_ed, hmx, zero_add]
      simpa [m, hm1, u₀', v₀'] using h1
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
      simp [wL, add_dotProduct, smul_dotProduct, Pi.single_dotProduct]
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
      (by rw [rk2_f2Deriv_eq_bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec, hx0.1.1])
      (hcheck_m x0 hx0.1.2)
    have h1' := hL_zero (fin256ToVec x1)
      (by rw [rk2_f2Deriv_eq_bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec, hx1.1.1])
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
        simp [wL, add_dotProduct, smul_dotProduct, Pi.single_dotProduct]
      rw [hdot'] at hdot
      rw [hwu, hwv]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc au * (cv + wv ⬝ᵥ x) + av * (cu + wu ⬝ᵥ x)
          = (x 1 + au * (wv ⬝ᵥ x) + av * (wu ⬝ᵥ x)) + x 1 + (au * cv + av * cu) + 2 * x 1 := by ring
        _ = x 1 + (au * cv + av * cu) := by rw [hdot, h2, zero_mul, zero_add, add_zero]
    · have hwLt : wL = fin256ToVec target := by rw [← fin256ToVec_vecToFin256 wL]; exact congrArg fin256ToVec ht
      refine ⟨cm + au * cv + av * cu, fun x hmx => ?_⟩
      have hdot : wL ⬝ᵥ x = cm := by
        rw [hwLt, htarget_dot]
        dsimp only [m] at hmx
        calc (if isBD then x 1 + x 3 else x 3)
            = ((if isBD then x 1 + x 3 else x 3) + cm) + cm := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = cm := by rw [hmx, zero_add]
      have hdot' : wL ⬝ᵥ x = x 1 + au * (wv ⬝ᵥ x) + av * (wu ⬝ᵥ x) := by
        simp [wL, add_dotProduct, smul_dotProduct, Pi.single_dotProduct]
      rw [hdot'] at hdot
      rw [hwu, hwv]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc au * (cv + wv ⬝ᵥ x) + av * (cu + wu ⬝ᵥ x)
          = (x 1 + au * (wv ⬝ᵥ x) + av * (wu ⬝ᵥ x)) + x 1 + (au * cv + av * cu) + 2 * x 1 := by ring
        _ = x 1 + (cm + au * cv + av * cu) := by rw [hdot, h2, zero_mul, add_zero]; ring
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
    refine ⟨by rw [rk2_f2Deriv_eq_bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec, h48], ?_, ?_⟩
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
    rw [Fin.sum_univ_three, hc' 2 (by decide), zero_smul, add_zero]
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
      rw [← hQeq, Fin.sum_univ_three]
      exact isQuad_add (isQuad_of_isAffine haQ)
        (isQuad_add (isQuad_add (isQuad_smul _ hg0q) (isQuad_smul _ hq1)) (isQuad_smul _ hq2))
    · -- IsQuad g1, ¬ IsQuad g2!
      have hcD2 : cD 2 = 0 := by
        rcases zmod2_eq_zero_or_one (cD 2) with h | h; exact h
        exfalso; apply hq2
        have heq : P.gateFun 2 = D + (aD + cD 0 • P.gateFun 0 + cD 1 • P.gateFun 1) := by
          rw [← hDeq, Fin.sum_univ_three, h, one_smul]; ext x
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
            rw [← hDeq, Fin.sum_univ_three, hcD2, h]; simp [add_comm]
          rw [heq, quadRank_add_affine _ _ haD] at hDrk
          have := le_trans (quadRank_smul_le (cD 0) (P.gateFun 0)) hg0rk; omega
        · exact h
      -- On `{D x = c}`, `g1 x = c + aD x + cD 0 * g0 x`!
      have hg1_sl : ∀ x, D x = c → P.gateFun 1 x = (c + aD x) + cD 0 * P.gateFun 0 x := by
        intro x hx
        have hd := congr_fun hDeq x; rw [hx, Fin.sum_univ_three, hcD2, hcD1] at hd
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul] at hd
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc P.gateFun 1 x = (aD x + cD 0 * P.gateFun 0 x + P.gateFun 1 x) + aD x + cD 0 * P.gateFun 0 x +
              2 * (aD x + cD 0 * P.gateFun 0 x) := by ring
          _ = (c + aD x) + cD 0 * P.gateFun 0 x := by rw [hd, h2, zero_mul, add_zero]; ring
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
      rw [← hQeq, Fin.sum_univ_three]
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
            rw [← hDeq, Fin.sum_univ_three, h, h1]; ext x
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul]
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc P.gateFun 1 x = P.gateFun 1 x + 2 * (aD x + cD 0 * P.gateFun 0 x) := by rw [h2, zero_mul, add_zero]
              _ = _ := by ring
          rw [heq]; exact isQuad_add hDq (isQuad_add (isQuad_of_isAffine haD) (isQuad_smul _ hg0q))
        have heq : D = cD 0 • P.gateFun 0 + aD := by
          rw [← hDeq, Fin.sum_univ_three, h, hcD1]; simp [add_comm]
        rw [heq, quadRank_add_affine _ _ haD] at hDrk
        have := le_trans (quadRank_smul_le (cD 0) (P.gateFun 0)) hg0rk; omega
      · exact h
    have hg2_eq : P.gateFun 2 = cD 1 • P.gateFun 1 + (D + aD + cD 0 • P.gateFun 0) := by
      rw [← hDeq, Fin.sum_univ_three, hcD2]; ext x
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
    rw [← hQeq, Fin.sum_univ_three, hg2_eq, hg1_exp]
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
    intro x _
    have hx : f2Deriv (fin256ToVec r2) (f2Deriv (fin256ToVec r1) det3_rk2_a1) (fin256ToVec ⟨x, by omega⟩) = 1 := by
      rw [hr1_v, hr2_v, rk2_f2Deriv_transport w h₁]
      have h1 : f2Deriv (rk2WordLin w h₂) (fun z => f2Deriv h₁ det3_rk2_a1 (rk2WordAff w.reverse z))
          (fin256ToVec ⟨x, by omega⟩) =
          f2Deriv h₂ (f2Deriv h₁ det3_rk2_a1) (rk2WordAff w.reverse (fin256ToVec ⟨x, by omega⟩)) := by
        simp only [f2Deriv]
        have hadd : rk2WordAff w.reverse (fin256ToVec ⟨x, by omega⟩ + rk2WordLin w h₂) =
            rk2WordAff w.reverse (fin256ToVec ⟨x, by omega⟩) + h₂ := by
          rw [rk2WordAff_eq, rk2WordAff_eq, map_add, rk2WordLin_inv, add_assoc]
        rw [hadd]
      rw [h1]; exact hD12 _
    have hlt : x < 256 := by simp_all [List.mem_cons]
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
      rcases hQ'_mem with ⟨a', c', ha', _, rfl⟩
      rw [Fin.sum_univ_three]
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
          simp [dotProduct, Fin.sum_univ_eight, hd]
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
