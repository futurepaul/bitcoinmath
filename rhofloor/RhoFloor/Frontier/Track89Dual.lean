module

public import RhoFloor.Frontier.Track89Prices
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
namespace RhoFloor.Track89
noncomputable section

abbrev Terms := List (ℕ × ℤ)
abbrev Root := ℕ × Terms
abbrev Lift := ℕ × ℕ × ℕ × ℕ × ℤ

def ev (E : ℕ → ℝ) (p : Terms) := (p.map (fun t => (t.2 : ℝ)*E t.1)).sum

def sweep (a : ℕ) (c : ℤ) : Terms → Bool
  | [] => c == 0
  | (b,d)::ts => if a = b then sweep b (c+d) ts else c == 0 && sweep b d ts

def bucket : ℕ → Terms → Bool
  | 0, p => sweep 0 0 p
  | _+1, [] => true
  | k+1, t::p =>
    let q := t::p
    let f := fun x : ℕ × ℤ => x.1.testBit k
    bucket k (q.filter f) && bucket k (q.filter (fun x => !f x))

def zeroCheck (p : Terms) := bucket 32 p

private theorem sweep_sound (E : ℕ → ℝ) (p : Terms) (a c) (h : sweep a c p) :
    (c:ℝ)*E a + ev E p = 0 := by
  induction p generalizing a c with
  | nil => simp [sweep] at h; simp [h,ev]
  | cons t p ih =>
    obtain ⟨b,d⟩ := t
    simp only [ev,List.map_cons,List.sum_cons]
    by_cases e : a = b
    · subst a
      have ht := ih b (c+d) (by simpa [sweep] using h)
      rw [Int.cast_add,add_mul,add_assoc] at ht
      exact ht
    simp [sweep,e] at h
    rw [h.1,Int.cast_zero,zero_mul,zero_add]
    exact ih b d h.2

private theorem bucket_sound (E : ℕ → ℝ) (k : ℕ) (p : Terms) (h : bucket k p) :
    ev E p = 0 := by
  induction k generalizing p with
  | zero => simpa using sweep_sound E p 0 0 h
  | succ k ih =>
    cases p with
    | nil => simp [ev]
    | cons t p =>
      let f := fun x : ℕ × ℤ => x.1.testBit k
      have ht := Bool.and_eq_true_iff.mp (show bucket k ((t::p).filter f) &&
        bucket k ((t::p).filter (fun x => !f x)) from h)
      have he := ((List.filter_append_perm f (t::p)).map (fun t => (t.2:ℝ)*E t.1)).sum_eq
      rw [List.map_append,List.sum_append] at he
      exact he.symm.trans ((congrArg₂ (· + ·) (ih _ ht.1) (ih _ ht.2)).trans (add_zero _))

theorem zero_sound (E : ℕ → ℝ) (p : Terms) (h : zeroCheck p) : ev E p = 0 :=
  bucket_sound E 32 p h

def tag (x : ℕ) := 2^x / 2

def squareTerms (r : Root) : Terms :=
  r.2.flatMap fun x => r.2.map fun y => (tag x.1 ||| tag y.1,(r.1:ℤ)*x.2*y.2)

def gateRow (n i j g t : ℕ) : Terms :=
  let a := tag (1+i+n*(g/3))
  let b := tag (1+j+n*(2+g/3))
  let c := tag (1+4*n+n*i+j)
  let l := tag t
  let z := if g ≥ 3 ∧ i = j then [(l,(1:ℤ)),(c ||| l,-1)] else [(c ||| l,1)]
  if g%3 = 0 then ((a ||| b ||| l,1)::z.map (fun x => (x.1,-x.2)))
  else z ++ z.map (fun x => (x.1 ||| (if g%3 = 1 then a else b),-x.2))

def rowTerms (n : ℕ) (l : Lift) : Terms :=
  let (i,j,g,t,c) := l
  (gateRow n i j g t).map fun x => (x.1,c*x.2)

def rowOK (n d : ℕ) (l : Lift) : Bool :=
  let (i,j,g,t,_) := l
  i < n && j < n && g < 6 && (t = 0 || (d ≥ 3 && t ≤ 4*n+n*n))

def rootOK (n : ℕ) (r : Root) : Bool := r.2.all (fun x => x.1 ≤ 4*n+n*n)

def wireRows (n d : ℕ) (E : ℕ → ℝ) := E 0 = 1 ∧
  ∀ i j g t, i < n → j < n → g < 6 → (t = 0 ∨ 3 ≤ d ∧ t ≤ 4*n+n*n) → ev E (gateRow n i j g t) = 0

def wirePSD (n : ℕ) (E : ℕ → ℝ) := ∀ r, rootOK n r → 0 ≤ ev E (squareTerms r)

theorem ev_append (E : ℕ → ℝ) (p q : Terms) : ev E (p++q) = ev E p + ev E q := by
  simp [ev]

theorem row_sound {n d : ℕ} {E : ℕ → ℝ} (h : wireRows n d E) (l : Lift) (hl : rowOK n d l) :
    ev E (rowTerms n l) = 0 := by
  obtain ⟨i,j,g,t,c⟩ := l
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at hl
  have e := h.2 i j g t hl.1.1.1 hl.1.1.2 hl.1.2 hl.2
  have eq : ev E (rowTerms n (i,j,g,t,c)) = c * ev E (gateRow n i j g t) := by
    simp only [ev,rowTerms,List.map_map,Function.comp_def,Int.cast_mul,mul_assoc]
    exact List.sum_map_mul_left _ _ _
  rw [eq,e,mul_zero]

theorem dual_value {n d : ℕ} {E : ℕ → ℝ} (h : wireRows n d E)
    (roots : List Root) (lifts : List Lift) (c : ℤ) (hl : lifts.all (rowOK n d))
    (hz : zeroCheck ((0,c)::(roots.flatMap squareTerms ++ lifts.flatMap (rowTerms n)))) :
    ev E (roots.flatMap squareTerms) = -c := by
  have he : ev E (lifts.flatMap (rowTerms n)) = 0 := by
    clear hz
    induction lifts with
    | nil => simp [ev]
    | cons l ls ih =>
      rw [List.all_cons,Bool.and_eq_true] at hl
      rw [List.flatMap_cons,ev_append,row_sound h l hl.1,ih hl.2,add_zero]
  have ht := zero_sound E _ hz
  change (c:ℝ)*E 0 + ev E (_ ++ _) = 0 at ht
  rw [h.1,mul_one,ev_append,he,add_zero] at ht
  linarith only [ht]

theorem dual_positive {n : ℕ} {E : ℕ → ℝ} (h : wirePSD n E) (roots : List Root)
    (hr : roots.all (rootOK n)) : 0 ≤ ev E (roots.flatMap squareTerms) := by
  induction roots with
  | nil => simp [ev]
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at hr
    rw [List.flatMap_cons,ev_append]
    exact add_nonneg (h r hr.1) (ih hr.2)
