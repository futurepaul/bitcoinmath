module
public import RhoFloor.Frontier.Track117Five

@[expose] public section
namespace RhoFloor.Track117
open Track113 Finset

def pathRect (a b : ℕ) (x y i j : Bool) :=
  let key := 4*(2*x.toNat+i.toNat)+2*y.toNat+j.toNat
  (a.testBit key).toNat + (b.testBit key).toNat

def sixB (x y z t : Bool) :=
  overBit fun i => overBit fun j => overBit fun k => overBit fun q =>
    pathRect 9 24576 x y i j * pathRect 2457 28679 z t k q * pathRect 8194 16448 i j k q

def rectangular (m : ℕ) := ∀ i j k l : Fin 4,
  m.testBit (4*i.val+j.val) → m.testBit (4*k.val+l.val) → m.testBit (4*i.val+l.val)

theorem six_rectangles : ∀ m ∈ [9,24576,2457,28679,8194,16448], rectangular m := by
  unfold rectangular
  decide +kernel

theorem two_hard_witnesses : volume 6 7 4 = 17 ∧
    (∀ a b c d, six a b c d = ((0x17A9:ℕ).testBit (word4 a b c d)).toNat) ∧
    (∀ a b c d, sixB c b d a = ((0x6BBD:ℕ).testBit (word4 a b c d)).toNat) := by
  exact ⟨rfl,positive_witness.2.1,by decide +kernel⟩

theorem first_hard_cycle (f : Four) (h : f ∈ orders) : ¬ PositiveCycle f :=
  no_positive_cycle f (.inl h)

-- Bit r of a packed expression evaluates the test on table number r.
def every (n : ℕ) (f : ℕ → ℕ) := (List.range n).foldr (fun j v => f j &&& v) (full 16)
def someRow (f : ℕ → ℕ) := (List.range 4).foldr (fun j v => f j ||| v) 0
def neg16 (x : ℕ) := full 16 ^^^ x
def rowZero (n : ℕ) (key : ℕ → ℕ → ℕ) (i : ℕ) :=
  every n fun j => neg16 (stripe 16 (key i j))
def rowEq (n : ℕ) (key : ℕ → ℕ → ℕ) (i k : ℕ) :=
  every n fun j => neg16 (stripe 16 (key i j) ^^^ stripe 16 (key k j))
def oneRow (key : ℕ → ℕ → ℕ) :=
  every 4 fun i => every 4 fun k => rowZero 4 key i ||| rowZero 4 key k ||| rowEq 4 key i k
def twoRows (key : ℕ → ℕ → ℕ) :=
  someRow fun i => someRow fun k =>
    every 4 fun j => rowZero 4 key j ||| rowEq 4 key i j ||| rowEq 4 key k j

def pairIndex (a b c d i j : ℕ) :=
  a*(i%2) + b*(i/2) + c*(j%2) + d*(j/2)

def singletonIndex (a i j : ℕ) := j%a+a*i+2*a*(j/a)

def splitMask :=
  oneRow (pairIndex 1 2 4 8) ||| oneRow (pairIndex 1 4 2 8) ||| oneRow (pairIndex 1 8 2 4) |||
  (List.foldr (fun a z =>
    let key := singletonIndex a
    rowZero 8 key 0 ||| rowZero 8 key 1 ||| rowEq 8 key 0 1 ||| z) 0 [1,2,4,8])

def treeMask :=
  twoRows (pairIndex 1 2 4 8) ||| twoRows (pairIndex 1 4 2 8) ||| twoRows (pairIndex 1 8 2 4) |||
  twoRows (pairIndex 4 8 1 2) ||| twoRows (pairIndex 2 8 1 4) ||| twoRows (pairIndex 2 4 1 8)

def adjacentCounts (x j : ℕ) :=
  let m := neg16 (stripe 16 j)
  (x &&& m) + ((x >>> (2^j)) &&& m)

def count16 (x : ℕ) := (List.range 16).foldl adjacentCounts x

theorem small_census : count16 splitMask = 2602 ∧
    count16 (treeMask &&& neg16 splitMask) = 11910 ∧
    count16 (neg16 (splitMask ||| treeMask)) = 51024 := by decide +kernel

theorem table_count : Fintype.card (Fin 4 → Fin 4 → Bool) = 65536 ∧
    Fintype.card ((Fin 4 → Bool) → Bool) = 65536 := by simp

theorem four_volumes (v e c : ℕ) (sites : v = 4+c) (cubic : 2*e+4 = 3*v) :
    volume v e 4 = 12 ∨ 17 ≤ volume v e 4 := by unfold volume; omega

theorem forced_reciprocal (a b c d : ℝ) (h : a*b = 1) (i : c*b = 1) (j : c*d = 1) :
    a*d = 1 := by
  have nz : b ≠ 0 := by intro e; simp [e] at h
  rw [mul_right_cancel₀ nz (h.trans i.symm),j]

theorem log_obstruction (x y : ℝ) (a : x < 1) (b : y < 1) (p : 0 < x)
    (q : 0 < y) : Real.log x ≠ 0 ∧ Real.log x + Real.log y ≠ 0 :=
  ⟨(Real.log_neg p a).ne,(add_neg (Real.log_neg p a) (Real.log_neg q b)).ne⟩

theorem shifted_equation {I : Type} [Fintype I] (u : ℝ) (v : I → ℝ)
    (cell : ∑ i, Real.exp (v i) = 1) :
    (∑ i, Real.exp (u+v i)) - Real.exp u = 0 := by
  simp only [Real.exp_add,← mul_sum,cell,mul_one,sub_self]

theorem elimination_row {I : Type} [Fintype I] (x y value : I → ℝ)
    (a b : ℝ) (h : ∑ i, x i*value i = 0) (g : ∑ i, y i*value i = 0) :
    ∑ i, (a*x i-b*y i)*value i = 0 := by
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,h,g,mul_zero,sub_self]

theorem one_sign {I : Type} [Fintype I] (x value : I → ℝ)
    (pos : ∀ i, 0 < value i) (nn : ∀ i, 0 ≤ x i) (nz : ∃ i, 0 < x i) :
    ∑ i, x i*value i ≠ 0 := by
  obtain ⟨i,h⟩ := nz
  exact (sum_pos' (fun j _ => mul_nonneg (nn j) (pos j).le) ⟨i,mem_univ _,mul_pos h (pos i)⟩).ne'

end RhoFloor.Track117
