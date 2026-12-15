module

public import RhoFloor.Frontier.Track81Census

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section


/-- Unnormalized control polygon, in degree four. -/
structure Polygon where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

namespace Polygon

def left (p : Polygon) : Polygon :=
  let ⟨a,b,c,d,e⟩ := p
  ⟨16*a,8*(a+b),4*(a+2*b+c),2*(a+3*b+3*c+d),a+4*b+6*c+4*d+e⟩

def right (p : Polygon) : Polygon :=
  let ⟨a,b,c,d,e⟩ := p
  ⟨a+4*b+6*c+4*d+e,2*(b+3*c+3*d+e),4*(c+2*d+e),8*(d+e),16*e⟩

def flip (p : Polygon) : Polygon := ⟨-p.a,-p.b,-p.c,-p.d,-p.e⟩

def above (p : Polygon) (n : ℤ) :=
  294*p.a ≥ n && 294*p.b ≥ n && 294*p.c ≥ n && 294*p.d ≥ n && 294*p.e ≥ n

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def atPoint (p : Polygon) (t : K) :=
  p.a*(1-t)^4 + p.b*4*t*(1-t)^3 + p.c*6*t^2*(1-t)^2 + p.d*4*t^3*(1-t) + p.e*t^4

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem casteljau (p : Polygon) (t : K) :
    p.left.atPoint (2*t) = 16*p.atPoint t ∧
    p.right.atPoint (2*t-1) = 16*p.atPoint t ∧
    p.flip.atPoint t = -p.atPoint t := by
  cases p
  simp only [left,right,flip,atPoint]
  push_cast
  constructor
  · ring
  constructor <;> ring

theorem hull (p : Polygon) (n : ℤ) (h : p.above n = true)
    {t : K} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (n:K) ≤ 294 * p.atPoint t := by
  simp only [above,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := h
  have e (a : ℤ) (h : 294*a ≥ n) : (n : K) ≤ 294*a := by exact_mod_cast h
  have ht := sub_nonneg.mpr h1
  unfold atPoint
  linarith only [mul_le_mul_of_nonneg_right (e _ ha) (show 0 ≤ (1-t)^4 by positivity),
    mul_le_mul_of_nonneg_right (e _ hb) (show 0 ≤ 4*t*(1-t)^3 by positivity),
    mul_le_mul_of_nonneg_right (e _ hc) (show 0 ≤ 6*t^2*(1-t)^2 by positivity),
    mul_le_mul_of_nonneg_right (e _ hd) (show 0 ≤ 4*t^3*(1-t) by positivity),
    mul_le_mul_of_nonneg_right (e _ he) (show 0 ≤ t^4 by positivity)]

end Polygon

def subdivide : ℕ → ℤ → List Polygon → Bool
  | 0,n,ps => ps.any (fun p => p.above n)
  | d+1,n,ps => ps.any (fun p => p.above n) ||
    (subdivide d (16*n) (ps.map Polygon.left) && subdivide d (16*n) (ps.map Polygon.right))

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem subdivision_sound (d : ℕ) (n : ℤ) (ps : List Polygon) (h : subdivide d n ps = true)
    {t : K} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ∃ p ∈ ps, (n:K) ≤ 294 * p.atPoint t := by
  induction d generalizing n ps t with
  | zero =>
    obtain ⟨p,hp,he⟩ := List.any_eq_true.mp h
    exact ⟨p,hp,p.hull n he h0 h1⟩
  | succ d ih =>
    rw [subdivide,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨hl,hr⟩
    · obtain ⟨p,hp,he⟩ := List.any_eq_true.mp h
      exact ⟨p,hp,p.hull n he h0 h1⟩
    rcases le_total (2*t) 1 with ht|ht
    · obtain ⟨u,hu,he⟩ := ih _ _ hl (by positivity) ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      rw [(p.casteljau t).1] at he
      push_cast at he
      exact ⟨p,hp,by linarith only [he]⟩
    obtain ⟨u,hu,he⟩ := ih _ _ hr (sub_nonneg.mpr ht) (by linarith)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
    rw [(p.casteljau t).2.1] at he
    push_cast at he
    exact ⟨p,hp,by linarith only [he]⟩

/-- In layer j the mean sign is one minus twice the proportion of set bits.
All five binomial denominators divide twelve. -/
def controls (t : ℕ) : Polygon :=
  ⟨12 * (signed t 0 1),
    3 * (signed t 1 1 + signed t 2 1 + signed t 4 1 + signed t 8 1),
    2 * (signed t 3 1 + signed t 5 1 + signed t 6 1 + signed t 9 1 + signed t 10 1 + signed t 12 1),
    3 * (signed t 7 1 + signed t 11 1 + signed t 13 1 + signed t 14 1),
    12 * (signed t 15 1)⟩

def negateInputs (t r : ℕ) :=
  let a := if r.testBit 0 then exchange t 0x5555 1 else t
  let b := if r.testBit 1 then exchange a 0x3333 2 else a
  let c := if r.testBit 2 then exchange b 0x0f0f 4 else b
  if r.testBit 3 then exchange c 0x00ff 8 else c

def excess (t r : ℕ) : Polygon :=
  let a : ℤ := signed r 0 1
  let b : ℤ := signed r 1 1
  let c : ℤ := signed r 2 1
  let u := if t == 0x1ee1 then -(a+b) else 0
  let v := if t == 0x1ee1 then -(a*b) else if t == 0x1be4 then b*c else 0
  let d := if t == 0x1ee1 || t == 0x1be4 then 12 else 0
  ⟨d+12*u+12*v,d+6*u,d-4*v,d-6*u,d-12*u+12*v⟩

def channels (t r : ℕ) :=
  (excess t r) :: linear.flatMap fun c =>
    let p := controls (negateInputs t r ^^^ c)
    [p,p.flip]

def homogeneous (t : ℕ) := points.all fun r => subdivide 5 12 (channels t r)

theorem bernstein_census :
    survivors.length * points.length = 464 ∧ survivors.all (fun r => homogeneous r.rep) = true :=
  by decide +kernel

theorem channel_floor (u : Row) (hu : u ∈ survivors) (r : ℕ) (hr : r < 16)
    {t : K} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    1/294 ≤ (excess u.rep r).atPoint t / 12 ∨
    ∃ c ∈ linear, 1/294 ≤ |(controls (negateInputs u.rep r ^^^ c)).atPoint t / 12| := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp bernstein_census.2 u hu) r
    (List.mem_range.mpr hr)
  obtain ⟨p,hp,he⟩ := subdivision_sound _ _ _ h h0 h1
  push_cast at he
  rcases List.mem_cons.mp hp with rfl|hs
  · left; linarith
  obtain ⟨c,hc,hp⟩ := List.mem_flatMap.mp hs
  refine Or.inr ⟨c,hc,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · apply le_trans _ (le_abs_self _); linarith
  rw [(Polygon.casteljau _ t).2.2] at he
  apply le_trans _ (neg_le_abs _); linarith
