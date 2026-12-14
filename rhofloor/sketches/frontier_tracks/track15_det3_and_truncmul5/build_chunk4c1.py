with open("/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track15_det3_and_truncmul5/stage4c_tables.lean.inc") as f:
    txt = f.read()
norm_word = txt.split("\n\ndef rk2Mc2Wit")[0].strip()

with open("/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track15_det3_and_truncmul5/stage4c_mc2_wits.lean.inc") as f:
    mc2_wits = f.read().strip()

# Rewrite `def rk2NormWord : Fin 256 → List (Fin 5)` to match on m.val cleanly (like tr0NormWord)!
norm_word_fixed = norm_word.replace("def rk2NormWord : Fin 256 → List (Fin 5)",
                                    "def rk2NormWord (m : Fin 256) : List (Fin 5) :=\n  match m.val with")
norm_word_fixed = norm_word_fixed.replace("| 255 => [3, 2, 1, 0]", "| _ => [3, 2, 1, 0]")

# Rewrite `def rk2Mc2Wit0/1 : Fin 256 → ...` to match on u.val cleanly (Nat match)!
mc2_wits_fixed = mc2_wits.replace("def rk2Mc2Wit0 : Fin 256 → Bool × List (Fin 256)",
                                  "def rk2Mc2Wit0 (u : Fin 256) : Bool × List (Fin 256) :=\n  match u.val with")
mc2_wits_fixed = mc2_wits_fixed.replace("def rk2Mc2Wit1 : Fin 256 → Bool × List (Fin 256)",
                                        "def rk2Mc2Wit1 (u : Fin 256) : Bool × List (Fin 256) :=\n  match u.val with")

code = f"""
/-! ## Section 4.3: Orbit 2 Lower Bound (`mc_det3_rk2_a1_ge_6`) — `6 ≤ MC(det₃|_{{a+e=1}}) ≤ 7` -/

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

{norm_word_fixed}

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

/-- Dual-witness refutation on `{{D_r det3_rk2_a1 = c}}`! -/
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

/-- Half-slice dual-witness checker on `{{D_48 det3_rk2_a1 = c ∧ u ⬝ᵥ x = eps}}`! -/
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

{mc2_wits_fixed}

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
"""

with open("/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track15_det3_and_truncmul5/chunk4c1.lean.inc", "w") as f:
    f.write(code)
print("Wrote chunk4c1.lean.inc, lines:", code.count("\n"))
