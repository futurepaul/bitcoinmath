module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace RhoFloor.Track76

abbrev Rank (n : ℕ) := BitVec n → ℝ

def cmi {n : ℕ} (h : Rank n) (a b c : BitVec n) :=
  h (a ||| c) + h (b ||| c) - h c - h (a ||| b ||| c)

/-- Diminishing returns form of submodularity. -/
structure Poly {n : ℕ} (h : Rank n) : Prop where
  zero : h 0 = 0
  mono : ∀ a b, h a ≤ h (a ||| b)
  sub : ∀ a b c, 0 ≤ cmi h a b c

namespace Matus
variable (h : Rank 5)

def ing := cmi h 1 2 4 + cmi h 1 2 8 + cmi h 4 8 0 - cmi h 1 2 0
def sigma := cmi h 2 4 1 + cmi h 1 2 4
def left := cmi h 2 16 1 + cmi h 1 2 16
def right := cmi h 2 16 4 + cmi h 2 4 16
def aZ := cmi h 1 16 2
def cZ := cmi h 4 16 2
def common := cmi h 1 2 24 + cmi h 4 8 16 + cmi h 1 16 12 + cmi h 8 16 1 +
  cmi h 8 16 2 + cmi h 4 16 11 + cmi h 8 16 7 + cmi h 2 16 13

theorem odd_master :
    aZ h - cZ h + ing h + left h + 3 * cmi h 16 12 3 =
      cmi h 4 16 1 + cmi h 1 2 20 + common h := by
  unfold aZ cZ ing left common cmi
  ring!

theorem even_master :
    cZ h - aZ h + ing h + right h + 3 * cmi h 16 9 6 =
      cmi h 1 16 4 + cmi h 2 4 17 + common h := by
  unfold aZ cZ ing right common cmi
  ring!

theorem odd_sub :
    left h + sigma h - right h + 2 * cmi h 16 4 3 =
      2 * (cmi h 4 16 1 + cmi h 1 2 20) := by
  unfold left right sigma cmi
  ring!

theorem even_sub :
    right h + sigma h - left h + 2 * cmi h 16 1 6 =
      2 * (cmi h 1 16 4 + cmi h 2 4 17) := by
  unfold left right sigma cmi
  ring!

theorem common_nonneg (p : Poly h) : 0 ≤ common h := by
  unfold common
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (p.sub ..) (p.sub ..)) (p.sub ..)) (p.sub ..)) (p.sub ..)) (p.sub ..))
    (p.sub ..)) (p.sub ..)

/-- Available five-variable extensions of a fixed ABCD marginal.
The first copy can be taken with Z=C. Only the indicated marginal
equalities of the copy lemma are used. -/
structure Copies (base : Rank 5) where
  available : Set (Rank 5)
  poly : ∀ f ∈ available, Poly f
  same : ∀ f ∈ available, ∀ i : BitVec 5, i.toNat < 16 → f i = base i
  initial : ∃ f ∈ available, ∀ i : BitVec 5, i.toNat < 16 → f (i ||| 16) = base (i ||| 4)
  odd : ∀ f ∈ available, ∃ k ∈ available,
    (∀ i : BitVec 5, i &&& 19 = i → k i = f i) ∧ cmi k 16 12 3 = 0
  even : ∀ f ∈ available, ∃ k ∈ available,
    (∀ i : BitVec 5, i &&& 22 = i → k i = f i) ∧ cmi k 16 9 6 = 0

def value (s : ℕ) := (s : ℝ) * ing h + cmi h 1 4 2 + s * ((s:ℝ)+1) / 2 * sigma h

variable {h} (C : Copies h)

theorem fixed {f : Rank 5} (hf : f ∈ C.available) : ing f = ing h ∧ sigma f = sigma h := by
  unfold ing sigma cmi
  simp (disch := decide) only [C.same f hf, and_self,eq_self]

theorem odd_copy {f : Rank 5} (hf : f ∈ C.available) :
    ∃ k ∈ C.available, cZ k ≤ aZ f + ing h + left f ∧ right k ≤ left f + sigma h := by
  obtain ⟨k,hk,eq,hz⟩ := C.odd f hf
  have ea : aZ k = aZ f := by
    change k 3 + k 18 - k 2 - k 19 = f 3 + f 18 - f 2 - f 19
    rw [eq 3 (by decide),eq 18 (by decide),eq 2 (by decide),eq 19 (by decide)]
  have el : left k = left f := by
    unfold left cmi
    simp (disch := decide) only [eq]
  have hz' : cmi k 16 4 3 = 0 := by
    have chain : cmi k 16 4 3 + cmi k 16 8 7 = cmi k 16 12 3 := by unfold cmi; ring!
    linarith [(C.poly k hk).sub 16 4 3, (C.poly k hk).sub 16 8 7]
  obtain ⟨ei,es⟩ := fixed C hk
  have p := C.poly k hk
  refine ⟨k,hk,?_⟩
  constructor
  · linarith [odd_master k,common_nonneg k p,p.sub 4 16 1,p.sub 1 2 20]
  linarith [odd_sub k,p.sub 4 16 1,p.sub 1 2 20]

theorem even_copy {f : Rank 5} (hf : f ∈ C.available) :
    ∃ k ∈ C.available, aZ k ≤ cZ f + ing h + right f ∧ left k ≤ right f + sigma h := by
  obtain ⟨k,hk,eq,hz⟩ := C.even f hf
  have ec : cZ k = cZ f := by
    change k 6 + k 18 - k 2 - k 22 = f 6 + f 18 - f 2 - f 22
    rw [eq 6 (by decide),eq 18 (by decide),eq 2 (by decide),eq 22 (by decide)]
  have er : right k = right f := by
    unfold right cmi
    simp (disch := decide) only [eq]
  have hz' : cmi k 16 1 6 = 0 := by
    have chain : cmi k 16 1 6 + cmi k 16 8 7 = cmi k 16 9 6 := by unfold cmi; ring!
    linarith [(C.poly k hk).sub 16 1 6, (C.poly k hk).sub 16 8 7]
  obtain ⟨ei,es⟩ := fixed C hk
  have p := C.poly k hk
  refine ⟨k,hk,?_⟩
  constructor
  · linarith [even_master k,common_nonneg k p,p.sub 1 16 4,p.sub 2 4 17]
  linarith [even_sub k,p.sub 1 16 4,p.sub 2 4 17]

theorem alternating (s : ℕ) : ∃ f ∈ C.available,
    (aZ f ≤ value h s ∧ left f ≤ ((s:ℝ)+1)*sigma h) ∨
    (cZ f ≤ value h s ∧ right f ≤ ((s:ℝ)+1)*sigma h) := by
  induction s with
  | zero =>
    obtain ⟨f,hf,eq⟩ := C.initial
    have e := C.same f hf
    refine ⟨f,hf,.inl ?_⟩
    simp only [value, Nat.cast_zero, zero_mul, zero_div, zero_add, add_zero, one_mul]
    change f 3 + f 18 - f 2 - f 19 ≤ h 3 + h 6 - h 2 - h 7 ∧
      f 3 + f 17 - f 1 - f 19 + (f 17 + f 18 - f 16 - f 19) ≤ sigma h
    have h1 : f 17 = h 5 := eq 1 (by decide)
    have h2 : f 18 = h 6 := eq 2 (by decide)
    have h3 : f 19 = h 7 := eq 3 (by decide)
    have h0 : f 16 = h 4 := eq 0 (by decide)
    rw [e 3 (by decide),e 2 (by decide),e 1 (by decide),h1,h2,h3,h0]
    exact ⟨le_rfl,le_rfl⟩
  | succ s ih =>
    have step : value h (s+1) = value h s + ing h + ((s:ℝ)+1)*sigma h := by
      unfold value
      push_cast
      ring
    obtain ⟨f,hf,hf'⟩ := ih
    rw [step, Nat.cast_succ]
    rcases hf' with ⟨a,b⟩ | ⟨a,b⟩
    · obtain ⟨k,hk,r,t⟩ := odd_copy C hf
      exact ⟨k,hk,.inr ⟨by linarith, by linarith⟩⟩
    obtain ⟨k,hk,r,t⟩ := even_copy C hf
    exact ⟨k,hk,.inl ⟨by linarith, by linarith⟩⟩

include C in
theorem all_s (s : ℕ) : 0 ≤ value h s := by
  obtain ⟨f,hf,hf'⟩ := alternating C s
  rcases hf' with h | h
  · exact ((C.poly f hf).sub 1 16 2).trans h.1
  exact ((C.poly f hf).sub 4 16 2).trans h.1

end Matus
end RhoFloor.Track76
