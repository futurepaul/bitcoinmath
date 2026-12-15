module

public import RhoFloor.Frontier.Track73Oracle
public import RhoFloor.Frontier.Track73Checker
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Basic

@[expose] public section
namespace RhoFloor.Track73
open Oracle

/-- A strictly separating affine functional, in zero-one coordinates. -/
def LTF (t : TT) :=
  ∃ b : ℚ, ∃ w : Fin 4 → ℚ, ∀ x : Fin 16,
    let a := b + ∑ i : Fin 4, if x.val.testBit i.val then w i else 0
    (t.getLsbD x.val = true → 0 < a) ∧ (t.getLsbD x.val = false → a < 0)

def tradeOK (t : TT) (x y u v : Fin 16) :=
  let a := t.getLsbD x.val
  let b := t.getLsbD y.val
  let c := t.getLsbD u.val
  let d := t.getLsbD v.val
  (a != b) || (c != d) || (a == c)

abbrev balanced (x y u v : Fin 16) :=
  ∀ i : Fin 4, (x.val.testBit i.val).toNat + (y.val.testBit i.val).toNat =
    (u.val.testBit i.val).toNat + (v.val.testBit i.val).toNat

theorem no_trade {t : TT} (h : LTF t) {x y u v : Fin 16} (he : balanced x y u v) :
    tradeOK t x y u v = true := by
  obtain ⟨b,w,h⟩ := h
  let f (z : Fin 16) (i : Fin 4) := if z.val.testBit i.val then w i else 0
  let a (z) := b + ∑ i, f z i
  have pair (i : Fin 4) : f x i + f y i = f u i + f v i := by
    specialize he i
    unfold f
    cases h₁ : x.val.testBit i.val <;> cases h₂ : y.val.testBit i.val <;>
      cases h₃ : u.val.testBit i.val <;> cases h₄ : v.val.testBit i.val <;>
      simp [h₁,h₂,h₃,h₄] at he ⊢
  have eq : a x + a y = a u + a v := by
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => pair i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hs
    unfold a
    linarith
  have pos (z : Fin 16) := h z
  change ∀ z : Fin 16, (t.getLsbD z.val = true → 0 < a z) ∧
    (t.getLsbD z.val = false → a z < 0) at pos
  unfold tradeOK
  cases h₁ : t.getLsbD x.val <;> cases h₂ : t.getLsbD y.val <;>
    cases h₃ : t.getLsbD u.val <;> cases h₄ : t.getLsbD v.val <;> try rfl
  · linarith only [eq,(pos x).2 h₁,(pos y).2 h₂,(pos u).1 h₃,(pos v).1 h₄]
  · linarith only [eq,(pos x).1 h₁,(pos y).1 h₂,(pos u).2 h₃,(pos v).2 h₄]

def trades : List (Fin 16 × Fin 16 × Fin 16 × Fin 16) := [
  (0, 3, 1, 2),
  (0, 5, 1, 4),
  (0, 6, 2, 4),
  (0, 7, 1, 6),
  (0, 7, 2, 5),
  (0, 7, 3, 4),
  (1, 6, 2, 5),
  (1, 6, 3, 4),
  (0, 9, 1, 8),
  (0, 10, 2, 8),
  (0, 11, 1, 10),
  (0, 11, 2, 9),
  (0, 11, 3, 8),
  (1, 10, 2, 9),
  (2, 9, 3, 8),
  (0, 12, 4, 8),
  (0, 13, 1, 12),
  (0, 13, 5, 8),
  (1, 12, 4, 9),
  (1, 12, 5, 8),
  (0, 14, 2, 12),
  (0, 14, 4, 10),
  (2, 12, 4, 10),
  (2, 12, 6, 8),
  (0, 15, 1, 14),
  (0, 15, 2, 13),
  (0, 15, 3, 12),
  (0, 15, 4, 11),
  (0, 15, 5, 10),
  (0, 15, 6, 9),
  (0, 15, 7, 8),
  (1, 14, 4, 11),
  (2, 13, 4, 11),
  (2, 13, 7, 8),
  (3, 12, 4, 11),
  (3, 12, 6, 9),
  (3, 12, 7, 8),
  (4, 11, 7, 8),
  (1, 11, 3, 9),
  (3, 13, 7, 9)]

def passes (t : TT) := trades.all fun p => tradeOK t p.1 p.2.1 p.2.2.1 p.2.2.2

theorem passes_of_ltf {t : TT} (h : LTF t) : passes t = true := by
  have hv : trades.all (fun p => decide (balanced p.1 p.2.1 p.2.2.1 p.2.2.2)) = true := by
    decide +kernel
  exact List.all_eq_true.mpr fun p hp => no_trade h (of_decide_eq_true (List.all_eq_true.mp hv p hp))

theorem bent_exception : Atlas.bent 0x0359 = true ∧
    ¬ ∃ a b : TT, LTF a ∧ LTF b ∧ a ^^^ b = 0x0359 := by
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨a,b,ha,hb,he⟩
  have x := passes_of_ltf ha
  have y := passes_of_ltf hb
  have eb : b = a ^^^ 0x0359 := by rw [← he,← BitVec.xor_assoc]; simp
  rw [eb] at y
  have e : (passes a && passes (a ^^^ 0x0359)) = false := by
    have be (c d : Bool) : (c == d) = !(c ^^ d) := by cases c <;> cases d <;> decide
    have sh (i : ℕ) : (a ^^^ 0x0359).getLsbD i =
        read (if (0x0359 : TT).getLsbD i then flip (pin i) else pin i) a := by
      rw [BitVec.getLsbD_xor]
      split <;> simp_all only [read_flip,read_lsb,Bool.xor_true,Bool.xor_false]
    simp only [passes,trades,List.all_cons,List.all_nil,tradeOK,Bool.and_true,Bool.bne_eq_xor,be,sh]
    simp only [← read_lsb,← read_or,← read_and,← read_xor,← read_flip]
    apply zero_check
    decide +kernel
  rw [x,y] at e; contradiction
