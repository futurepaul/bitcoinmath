module
public import RhoFloor.Frontier.Track120Cycle

@[expose] public section
namespace RhoFloor.Track120

def paths (r m n : ℕ) :=
  (List.range 16).filterMap fun s =>
    let x := n.testBit
    let i := s.testBit 3
    let j := s.testBit 2
    let u := s.testBit 1
    let v := s.testBit 0
    if present r (x 3) (x 2) (x 1) i j u v && m.testBit (4*(x 0).toNat+2*j.toNat+i.toNat)
    then some [4*(x 3).toNat+2*i.toNat+u.toNat,8+4*(x 2).toNat+2*u.toNat+v.toNat,
      16+4*(x 1).toNat+2*v.toNat+j.toNat,24+4*(x 0).toNat+2*j.toNat+i.toNat]
    else none

def mon (w : ℕ → ℚ) (xs : List ℕ) := (xs.map w).prod

def Fits (p r m : ℕ) (w : ℕ → ℚ) :=
  ∀ i : ℕ, (orderedOnes p).testBit i → ((paths r m i).map (mon w)).sum = 1

theorem positive_mon {w : ℕ → ℚ} (hw : ∀ i, 0 < w i) (xs : List ℕ) : 0 < mon w xs := by
  induction xs with
  | nil => simp [mon]
  | cons x xs ih => exact mul_pos (hw x) ih

theorem singleton_clash {w : ℕ → ℚ} (hw : ∀ i, 0 < w i)
    {a b c d e : List ℕ} {ls : List (List ℕ)}
    (ha : mon w a = 1) (hb : mon w b = 1) (hc : mon w c = 1)
    (hd : ((d::e::ls).map (mon w)).sum = 1)
    (eq : mon w a * mon w b = mon w c * mon w d) : False := by
  rw [ha,hb,hc,one_mul,one_mul] at eq
  have nn : 0 ≤ (ls.map (mon w)).sum :=
    List.sum_nonneg (fun x hx => by
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact (positive_mon hw y).le)
  simp only [List.map_cons,List.sum_cons] at hd
  linarith [positive_mon hw e]

private theorem golden_case (w : ℕ → ℚ) (pos : ∀ i, 0 < w i)
    (h : Fits 1 1469796 151 w) : False := by
  have h1 := h 1 (by decide)
  rw [show paths 1469796 151 1 = [[2,8,17,31]] by decide +kernel] at h1
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h1
  have h2 := h 2 (by decide)
  rw [show paths 1469796 151 2 = [[2,8,20,25]] by decide +kernel] at h2
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h2
  have h4 := h 4 (by decide)
  rw [show paths 1469796 151 4 = [[2,13,18,25]] by decide +kernel] at h4
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h4
  have h8 := h 8 (by decide)
  rw [show paths 1469796 151 8 = [[5,11,18,24],[5,10,17,26]] by decide +kernel] at h8
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h8
  have h9 := h 9 (by decide)
  rw [show paths 1469796 151 9 = [[5,11,18,28],[6,8,17,31]] by decide +kernel] at h9
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h9
  have h10 := h 10 (by decide)
  rw [show paths 1469796 151 10 = [[5,10,20,24],[6,8,20,25]] by decide +kernel] at h10
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h10
  have h12 := h 12 (by decide)
  rw [show paths 1469796 151 12 = [[5,14,17,26],[6,13,18,25]] by decide +kernel] at h12
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h12
  have h14 := h 14 (by decide)
  rw [show paths 1469796 151 14 = [[5,14,20,24]] by decide +kernel] at h14
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h14
  have h15 := h 15 (by decide)
  rw [show paths 1469796 151 15 = [[5,14,20,28]] by decide +kernel] at h15
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h15
  have eq0 : mon w [6,8,17,31] = mon w [6,8,20,25] := by
    calc
      _ = mon w [6,8,17,31] * mon w [2,8,20,25] := by rw [h2,mul_one]
      _ = mon w [6,8,20,25] * mon w [2,8,17,31] := by simp only [mon,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]; ring
      _ = _ := by rw [h1,mul_one]
  have eq1 : mon w [6,8,17,31] = mon w [6,13,18,25] := by
    calc
      _ = mon w [6,8,17,31] * mon w [2,13,18,25] := by rw [h4,mul_one]
      _ = mon w [6,13,18,25] * mon w [2,8,17,31] := by simp only [mon,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]; ring
      _ = _ := by rw [h1,mul_one]
  have eq2 : mon w [5,11,18,24] = mon w [5,11,18,28] := by
    calc
      _ = mon w [5,11,18,24] * mon w [5,14,20,28] := by rw [h15,mul_one]
      _ = mon w [5,11,18,28] * mon w [5,14,20,24] := by simp only [mon,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]; ring
      _ = _ := by rw [h14,mul_one]
  have mul : mon w [5,10,17,26] = mon w [5,10,20,24] * mon w [5,14,17,26] := by
    calc
      _ = mon w [5,10,17,26] * mon w [5,14,20,24] := by rw [h14,mul_one]
      _ = _ := by simp only [mon,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]; ring
  exact field_obstruction (mon w [5,11,18,24]) (mon w [5,10,17,26]) (mon w [5,10,20,24])
    (mon w [6,8,17,31]) (mon w [5,14,17,26]) (positive_mon pos _).le h8
    (by linarith) (by linarith) (by linarith) mul

def place (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b::t => if a ≤ b then a::b::t else b::place a t

def arrange : List ℕ → List ℕ
  | [] => []
  | a::t => place a (arrange t)

private theorem placed (a : ℕ) (t : List ℕ) : (place a t).Perm (a::t) := by
  induction t with
  | nil => exact .refl _
  | cons b t ih =>
    rw [place]
    split
    · exact .refl _
    exact (.trans (.cons b ih) (.swap a b t))

private theorem arranged (t : List ℕ) : (arrange t).Perm t := by
  induction t with
  | nil => exact .refl _
  | cons a t ih => exact (placed a _).trans (.cons a ih)

def clash (p r m a b c d j : ℕ) :=
  let f := orderedOnes p
  f.testBit a && f.testBit b && f.testBit c && f.testBit d &&
  match paths r m a, paths r m b, paths r m c, (paths r m d).rotate j with
  | [x], [y], [z], t::_::_ => decide (arrange (x++y) = arrange (z++t))
  | _, _, _, _ => false

theorem clash_sound {p r m a b c d j : ℕ} (test : clash p r m a b c d j)
    (w : ℕ → ℚ) (pos : ∀ i, 0 < w i) (h : Fits p r m w) : False := by
  simp only [clash,Bool.and_eq_true] at test
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,check⟩ := test
  have x := h a ha
  have y := h b hb
  have z := h c hc
  have t := (((List.rotate_perm (paths r m d) j).map (mon w)).sum_eq).trans (h d hd)
  split at check
  next i k l u v us ei ek el eu =>
    rw [ei] at x
    rw [ek] at y
    rw [el] at z
    rw [eu] at t
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at x y z
    apply singleton_clash pos x y z t
    have e := of_decide_eq_true check
    have perm : (i++k).Perm (l++u) := by
      apply (arranged _).symm.trans
      rw [e]
      exact arranged _
    simpa only [mon,List.map_append,List.prod_append] using (perm.map w).prod_eq
  next => contradiction

def RatCycle := ∃ p r : ℕ, p < 3 ∧ r < 2^24 ∧ normal.testBit r ∧
  ∃ lo hi : Fin 16, sliceOK p r false lo ∧ sliceOK p r true hi ∧
  ∃ w : ℕ → ℚ, (∀ i, 0 < w i) ∧ Fits p r (lo.val + 16*hi.val) w

private theorem side0_1466740_0 : ∀ z : Fin 16, sliceOK 0 1466740 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1466740_1 : ∀ z : Fin 16, sliceOK 0 1466740 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1467748_0 : ∀ z : Fin 16, sliceOK 0 1467748 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1467748_1 : ∀ z : Fin 16, sliceOK 0 1467748 true z → z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1467764_0 : ∀ z : Fin 16, sliceOK 0 1467764 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1467764_1 : ∀ z : Fin 16, sliceOK 0 1467764 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1468788_0 : ∀ z : Fin 16, sliceOK 0 1468788 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1468788_1 : ∀ z : Fin 16, sliceOK 0 1468788 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1469796_0 : ∀ z : Fin 16, sliceOK 0 1469796 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1469796_1 : ∀ z : Fin 16, sliceOK 0 1469796 true z → z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1469812_0 : ∀ z : Fin 16, sliceOK 0 1469812 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1469812_1 : ∀ z : Fin 16, sliceOK 0 1469812 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1488056_0 : ∀ z : Fin 16, sliceOK 0 1488056 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1488056_1 : ∀ z : Fin 16, sliceOK 0 1488056 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1488226_0 : ∀ z : Fin 16, sliceOK 0 1488226 false z → z = 9 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1488226_1 : ∀ z : Fin 16, sliceOK 0 1488226 true z → z = 6 ∨ z = 14 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1488312_0 : ∀ z : Fin 16, sliceOK 0 1488312 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1488312_1 : ∀ z : Fin 16, sliceOK 0 1488312 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1488568_0 : ∀ z : Fin 16, sliceOK 0 1488568 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1488568_1 : ∀ z : Fin 16, sliceOK 0 1488568 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1488738_0 : ∀ z : Fin 16, sliceOK 0 1488738 false z → z = 9 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1488738_1 : ∀ z : Fin 16, sliceOK 0 1488738 true z → z = 6 ∨ z = 14 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1488824_0 : ∀ z : Fin 16, sliceOK 0 1488824 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side0_1488824_1 : ∀ z : Fin 16, sliceOK 0 1488824 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side1_1467748_0 : ∀ z : Fin 16, sliceOK 1 1467748 false z → z = 7 := by
  unfold sliceOK
  decide +kernel
private theorem side1_1467748_1 : ∀ z : Fin 16, sliceOK 1 1467748 true z → z = 9 := by
  unfold sliceOK
  decide +kernel
private theorem side1_1468772_0 : ∀ z : Fin 16, sliceOK 1 1468772 false z → z = 3 ∨ z = 7 := by
  unfold sliceOK
  decide +kernel
private theorem side1_1468772_1 : ∀ z : Fin 16, sliceOK 1 1468772 true z → z = 9 := by
  unfold sliceOK
  decide +kernel
private theorem side1_1469732_0 : ∀ z : Fin 16, sliceOK 1 1469732 false z → z = 7 := by
  unfold sliceOK
  decide +kernel
private theorem side1_1469732_1 : ∀ z : Fin 16, sliceOK 1 1469732 true z → z = 9 := by
  unfold sliceOK
  decide +kernel
private theorem side1_1469796_0 : ∀ z : Fin 16, sliceOK 1 1469796 false z → z = 3 ∨ z = 7 := by
  unfold sliceOK
  decide +kernel
private theorem side1_1469796_1 : ∀ z : Fin 16, sliceOK 1 1469796 true z → z = 9 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1466740_0 : ∀ z : Fin 16, sliceOK 2 1466740 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1466740_1 : ∀ z : Fin 16, sliceOK 2 1466740 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1467748_0 : ∀ z : Fin 16, sliceOK 2 1467748 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1467748_1 : ∀ z : Fin 16, sliceOK 2 1467748 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1467764_0 : ∀ z : Fin 16, sliceOK 2 1467764 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1467764_1 : ∀ z : Fin 16, sliceOK 2 1467764 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1468788_0 : ∀ z : Fin 16, sliceOK 2 1468788 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1468788_1 : ∀ z : Fin 16, sliceOK 2 1468788 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1469796_0 : ∀ z : Fin 16, sliceOK 2 1469796 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1469796_1 : ∀ z : Fin 16, sliceOK 2 1469796 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1469812_0 : ∀ z : Fin 16, sliceOK 2 1469812 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1469812_1 : ∀ z : Fin 16, sliceOK 2 1469812 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1488056_0 : ∀ z : Fin 16, sliceOK 2 1488056 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1488056_1 : ∀ z : Fin 16, sliceOK 2 1488056 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1488226_0 : ∀ z : Fin 16, sliceOK 2 1488226 false z → z = 9 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1488226_1 : ∀ z : Fin 16, sliceOK 2 1488226 true z → z = 6 ∨ z = 14 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1488312_0 : ∀ z : Fin 16, sliceOK 2 1488312 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1488312_1 : ∀ z : Fin 16, sliceOK 2 1488312 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1488568_0 : ∀ z : Fin 16, sliceOK 2 1488568 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1488568_1 : ∀ z : Fin 16, sliceOK 2 1488568 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1488738_0 : ∀ z : Fin 16, sliceOK 2 1488738 false z → z = 9 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1488738_1 : ∀ z : Fin 16, sliceOK 2 1488738 true z → z = 6 ∨ z = 14 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1488824_0 : ∀ z : Fin 16, sliceOK 2 1488824 false z → z = 6 := by
  unfold sliceOK
  decide +kernel
private theorem side2_1488824_1 : ∀ z : Fin 16, sliceOK 2 1488824 true z → z = 9 ∨ z = 13 := by
  unfold sliceOK
  decide +kernel

theorem no_rational_cycle : ¬RatCycle := by
  rintro ⟨p,r,hp,hr,hn,lo,hi,l,u,w,pos,h⟩
  have mem := triple_catalog p r hp hr hn (fun d => if d then hi.val else lo.val) (by
    intro d; cases d; exact l; exact u)
  interval_cases p
  · simp [reps] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rcases side0_1466740_0 lo l with rfl
      rcases side0_1466740_1 hi u with rfl|rfl
      · exact clash_sound (p := 0) (r := 1466740) (m := 150) (a := 4) (b := 9) (c := 1) (d := 12) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 0) (r := 1466740) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
    · rcases side0_1467748_0 lo l with rfl
      rcases side0_1467748_1 hi u with rfl
      · exact clash_sound (p := 0) (r := 1467748) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
    · rcases side0_1467764_0 lo l with rfl
      rcases side0_1467764_1 hi u with rfl|rfl
      · exact clash_sound (p := 0) (r := 1467764) (m := 150) (a := 4) (b := 9) (c := 1) (d := 12) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 0) (r := 1467764) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 2) (by decide +kernel) w pos h
    · rcases side0_1468788_0 lo l with rfl
      rcases side0_1468788_1 hi u with rfl|rfl
      · exact clash_sound (p := 0) (r := 1468788) (m := 150) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 0) (r := 1468788) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 2) (by decide +kernel) w pos h
    · rcases side0_1469796_0 lo l with rfl
      rcases side0_1469796_1 hi u with rfl
      · exact clash_sound (p := 0) (r := 1469796) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 2) (by decide +kernel) w pos h
    · rcases side0_1469812_0 lo l with rfl
      rcases side0_1469812_1 hi u with rfl|rfl
      · exact clash_sound (p := 0) (r := 1469812) (m := 150) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 0) (r := 1469812) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 3) (by decide +kernel) w pos h
    · rcases side0_1488056_0 lo l with rfl
      rcases side0_1488056_1 hi u with rfl|rfl
      · exact clash_sound (p := 0) (r := 1488056) (m := 150) (a := 4) (b := 9) (c := 1) (d := 12) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 0) (r := 1488056) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
    · rcases side0_1488226_0 lo l with rfl
      rcases side0_1488226_1 hi u with rfl|rfl
      · exact clash_sound (p := 0) (r := 1488226) (m := 105) (a := 4) (b := 9) (c := 1) (d := 12) (j := 0) (by decide +kernel) w pos h
      · exact clash_sound (p := 0) (r := 1488226) (m := 233) (a := 1) (b := 10) (c := 2) (d := 9) (j := 0) (by decide +kernel) w pos h
    · rcases side0_1488312_0 lo l with rfl
      rcases side0_1488312_1 hi u with rfl|rfl
      · exact clash_sound (p := 0) (r := 1488312) (m := 150) (a := 4) (b := 9) (c := 1) (d := 12) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 0) (r := 1488312) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 2) (by decide +kernel) w pos h
    · rcases side0_1488568_0 lo l with rfl
      rcases side0_1488568_1 hi u with rfl|rfl
      · exact clash_sound (p := 0) (r := 1488568) (m := 150) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 0) (r := 1488568) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 2) (by decide +kernel) w pos h
    · rcases side0_1488738_0 lo l with rfl
      rcases side0_1488738_1 hi u with rfl|rfl
      · exact clash_sound (p := 0) (r := 1488738) (m := 105) (a := 1) (b := 10) (c := 2) (d := 9) (j := 0) (by decide +kernel) w pos h
      · exact clash_sound (p := 0) (r := 1488738) (m := 233) (a := 1) (b := 10) (c := 2) (d := 9) (j := 0) (by decide +kernel) w pos h
    · rcases side0_1488824_0 lo l with rfl
      rcases side0_1488824_1 hi u with rfl|rfl
      · exact clash_sound (p := 0) (r := 1488824) (m := 150) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 0) (r := 1488824) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 3) (by decide +kernel) w pos h
  · simp [reps] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · rcases side1_1467748_0 lo l with rfl
      rcases side1_1467748_1 hi u with rfl
      · exact clash_sound (p := 1) (r := 1467748) (m := 151) (a := 2) (b := 9) (c := 1) (d := 10) (j := 1) (by decide +kernel) w pos h
    · rcases side1_1468772_0 lo l with rfl|rfl <;>
        rcases side1_1468772_1 hi u with rfl
      · exact clash_sound (p := 1) (r := 1468772) (m := 147) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 1) (r := 1468772) (m := 151) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
    · rcases side1_1469732_0 lo l with rfl
      rcases side1_1469732_1 hi u with rfl
      · exact clash_sound (p := 1) (r := 1469732) (m := 151) (a := 9) (b := 14) (c := 15) (d := 8) (j := 0) (by decide +kernel) w pos h
    · rcases side1_1469796_0 lo l with rfl|rfl <;>
        rcases side1_1469796_1 hi u with rfl
      · exact clash_sound (p := 1) (r := 1469796) (m := 147) (a := 1) (b := 12) (c := 4) (d := 9) (j := 1) (by decide +kernel) w pos h
      · exact golden_case w pos h
  · simp [reps] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rcases side2_1466740_0 lo l with rfl
      rcases side2_1466740_1 hi u with rfl|rfl
      · exact clash_sound (p := 2) (r := 1466740) (m := 150) (a := 4) (b := 9) (c := 1) (d := 12) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 2) (r := 1466740) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
    · rcases side2_1467748_0 lo l with rfl
      rcases side2_1467748_1 hi u with rfl|rfl
      · exact clash_sound (p := 2) (r := 1467748) (m := 150) (a := 4) (b := 9) (c := 1) (d := 12) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 2) (r := 1467748) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
    · rcases side2_1467764_0 lo l with rfl
      rcases side2_1467764_1 hi u with rfl|rfl
      · exact clash_sound (p := 2) (r := 1467764) (m := 150) (a := 4) (b := 9) (c := 1) (d := 12) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 2) (r := 1467764) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 2) (by decide +kernel) w pos h
    · rcases side2_1468788_0 lo l with rfl
      rcases side2_1468788_1 hi u with rfl|rfl
      · exact clash_sound (p := 2) (r := 1468788) (m := 150) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 2) (r := 1468788) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 2) (by decide +kernel) w pos h
    · rcases side2_1469796_0 lo l with rfl
      rcases side2_1469796_1 hi u with rfl|rfl
      · exact clash_sound (p := 2) (r := 1469796) (m := 150) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 2) (r := 1469796) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 2) (by decide +kernel) w pos h
    · rcases side2_1469812_0 lo l with rfl
      rcases side2_1469812_1 hi u with rfl|rfl
      · exact clash_sound (p := 2) (r := 1469812) (m := 150) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 2) (r := 1469812) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 3) (by decide +kernel) w pos h
    · rcases side2_1488056_0 lo l with rfl
      rcases side2_1488056_1 hi u with rfl|rfl
      · exact clash_sound (p := 2) (r := 1488056) (m := 150) (a := 4) (b := 9) (c := 1) (d := 12) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 2) (r := 1488056) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
    · rcases side2_1488226_0 lo l with rfl
      rcases side2_1488226_1 hi u with rfl|rfl
      · exact clash_sound (p := 2) (r := 1488226) (m := 105) (a := 4) (b := 9) (c := 1) (d := 12) (j := 0) (by decide +kernel) w pos h
      · exact clash_sound (p := 2) (r := 1488226) (m := 233) (a := 1) (b := 10) (c := 2) (d := 9) (j := 0) (by decide +kernel) w pos h
    · rcases side2_1488312_0 lo l with rfl
      rcases side2_1488312_1 hi u with rfl|rfl
      · exact clash_sound (p := 2) (r := 1488312) (m := 150) (a := 4) (b := 9) (c := 1) (d := 12) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 2) (r := 1488312) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 2) (by decide +kernel) w pos h
    · rcases side2_1488568_0 lo l with rfl
      rcases side2_1488568_1 hi u with rfl|rfl
      · exact clash_sound (p := 2) (r := 1488568) (m := 150) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 2) (r := 1488568) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 2) (by decide +kernel) w pos h
    · rcases side2_1488738_0 lo l with rfl
      rcases side2_1488738_1 hi u with rfl|rfl
      · exact clash_sound (p := 2) (r := 1488738) (m := 105) (a := 1) (b := 10) (c := 2) (d := 9) (j := 0) (by decide +kernel) w pos h
      · exact clash_sound (p := 2) (r := 1488738) (m := 233) (a := 1) (b := 10) (c := 2) (d := 9) (j := 0) (by decide +kernel) w pos h
    · rcases side2_1488824_0 lo l with rfl
      rcases side2_1488824_1 hi u with rfl|rfl
      · exact clash_sound (p := 2) (r := 1488824) (m := 150) (a := 1) (b := 10) (c := 2) (d := 9) (j := 1) (by decide +kernel) w pos h
      · exact clash_sound (p := 2) (r := 1488824) (m := 214) (a := 1) (b := 10) (c := 2) (d := 9) (j := 3) (by decide +kernel) w pos h

end RhoFloor.Track120
