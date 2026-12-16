module
public import RhoFloor.Frontier.Track113Tables

@[expose] public section
namespace RhoFloor.Track117
open Track113

def ones (w : ℕ) := (0x9EE1E996 : ℕ).testBit w
def hole (w : ℕ) := (0x60001 : ℕ).testBit w

def signed (w : ℕ) : ℤ :=
  let x := w.testBit
  let P := fun a b i => if i then (a || b).toNat else (a == b).toNat
  let C := if x 4 then cell (1:ℤ) (-1) 0 1 else cell (-1:ℤ) 1 1 0
  overBit fun i => overBit fun j => P (x 0) (x 1) i * C j i * P (x 2) (x 3) j

def half (a b c d : ℕ) (x y i j : Bool) :=
  overBit fun r => switch a b x i r * switch c d y r j

def unitFive (w : ℕ) :=
  let x := w.testBit
  overBit fun i => overBit fun j => overBit fun k => overBit fun l =>
  overBit fun p => overBit fun q => overBit fun s =>
    half 1 8 9 6 (x 1) (x 2) i j * half 6 9 12 9 (x 3) (x 4) k l *
    half 5 9 1 12 i l p s * half 6 9 4 9 j k q s * switch 2 4 (x 0) p q

theorem signed_table : volume 3 2 5 = 10 ∧
    ∀ w : Fin 32, signed w = if hole w then (-1:ℤ) else ((ones w).toNat:ℤ) := by decide +kernel

theorem unit_table : volume 9 11 5 = 25 ∧
    ∀ w : Fin 32, unitFive w = (ones w).toNat := by decide +kernel

theorem exact_promise (w : Fin 32) (h : hole w = false) :
    signed w = unitFive w ∧ unitFive w ≤ 1 := by
  rw [signed_table.2 w,unit_table.2 w,h]
  cases ones w <;> decide

def cross (m i j : ℕ) := (i &&& m) ||| (j &&& (31 ^^^ m))

def blocked (w : ℕ) := !ones w && !hole w
def conflict (m i j : ℕ) :=
  ones i && ones j && (blocked (cross m i j) || blocked (cross m j i))

def singleCuts := [1,2,4,8,16]
def pairCuts := [3,5,9,17,6,10,18,12,20,24]

def witnesses (m : ℕ) : ℕ × ℕ × ℕ :=
  (1, if m == 4 || m == 3 || m == 12 || m == 20 then 4 else
      if m == 8 || m == 24 then 8 else if m == 16 then 21 else 2,
   if m == 17 then 21 else if m == 18 then 22 else if m == 20 then 23 else
   if m == 24 then 27 else 15)

theorem all_cuts : (∀ m ∈ singleCuts, conflict m 1 (witnesses m).2.1 = true) ∧
    (∀ m ∈ pairCuts, let (a,b,c) := witnesses m
      conflict m a b && conflict m a c && conflict m b c) := by decide +kernel

theorem cut_coverage : ∀ i j : Fin 5, 2^i.val ∈ singleCuts ∧
    (i ≠ j → 2^i.val + 2^j.val ∈ pairCuts) := by decide +kernel

def Rectangle (m : ℕ) (R : ℕ → Prop) :=
  (∀ i j, R i → R j → R (cross m i j)) ∧ (∀ i, blocked i → ¬R i)

theorem incompatible {m i j : ℕ} (h : conflict m i j) {R : ℕ → Prop}
    (rect : Rectangle m R) : ¬(R i ∧ R j) := by
  simp only [conflict,Bool.and_eq_true,Bool.or_eq_true] at h
  rintro ⟨a,b⟩
  rcases h.2 with l|r
  · exact rect.2 _ l (rect.1 i j a b)
  · exact rect.2 _ r (rect.1 j i b a)

theorem connected_required {m : ℕ} (hm : m ∈ singleCuts ∨ m ∈ pairCuts)
    (R : ℕ → Prop) (cover : ∀ i, ones i → R i) : ¬Rectangle m R := by
  have h : conflict m 1 (witnesses m).2.1 := by
    rcases hm with h|h
    · exact all_cuts.1 m h
    have t := all_cuts.2 m h
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).1
  intro rect
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  exact incompatible h rect ⟨cover _ i,cover _ j⟩

theorem binary_bridge_excluded {m : ℕ} (hm : m ∈ pairCuts)
    (R : Bool → ℕ → Prop) (rect : ∀ b, Rectangle m (R b))
    (cover : ∀ i, ones i → ∃ b, R b i) : False := by
  obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp (all_cuts.2 m hm)
  obtain ⟨e,f⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1
  obtain ⟨_,k⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp f).1
  obtain ⟨x,a⟩ := cover _ i
  obtain ⟨y,b⟩ := cover _ j
  obtain ⟨z,c⟩ := cover _ k
  cases x <;> cases y <;> cases z <;>
    first | exact incompatible e (rect _) ⟨a,b⟩ | exact incompatible f (rect _) ⟨a,c⟩
          | exact incompatible g (rect _) ⟨b,c⟩

theorem connected_cost (q v e : ℕ) (tree : v ≤ e+1) (ports : 2*e+q ≤ 3*v) :
    3*q-5 ≤ volume v e q := by unfold volume; omega

theorem cubic_cases (c e : ℕ) (ports : 2*e+5 = 3*(5+c))
    (cheap : volume (5+c) e 5 < 25) : (c = 0 ∧ e = 5) ∨ (c = 2 ∧ e = 8) := by
  unfold volume at cheap; omega

theorem returning_arm (a b d : ℕ) (sites : a+b+d = 5)
    (simple : 2 ≤ a ∧ 2 ≤ b) : a = 2 ∨ b = 2 := by omega

theorem parallel_arms (a b c : ℕ) (sites : a+b+c = 5) (order : a ≤ b ∧ b ≤ c) :
    4 ≤ c ∨ (a,b,c) = (0,2,3) ∨ (a,b,c) = (1,1,3) ∨ (a,b,c) = (1,2,2) := by
  simp only [Prod.mk.injEq]; omega

theorem overlapping_triples {α : Type} [DecidableEq α] (a b c d : α)
    (ne : a ≠ b ∧ a ≠ c ∧ a ≠ d) : ({a,b,c} : Finset α) ≠ {b,c,d} := by
  intro e
  have h : a ∈ ({b,c,d} : Finset α) := e ▸ (by simp : a ∈ ({a,b,c} : Finset α))
  simp [ne.1,ne.2.1,ne.2.2] at h

theorem ratio : (25:ℚ)/10 = 5/2 ∧ (17:ℚ)/7 < 5/2 := by norm_num

end RhoFloor.Track117
