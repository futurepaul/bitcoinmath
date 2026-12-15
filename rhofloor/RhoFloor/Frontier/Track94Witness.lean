module

public import RhoFloor.Frontier.Track94Orientation

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67

/-- Bit x is the monomial's value on x. The five constants are the coordinate columns. -/
def truthWord (j : ℕ) : ℕ :=
  (if j &&& 1 = 0 then 4294967295 else 2863311530) &&&
  (if j &&& 2 = 0 then 4294967295 else 3435973836) &&&
  (if j &&& 4 = 0 then 4294967295 else 4042322160) &&&
  (if j &&& 8 = 0 then 4294967295 else 4278255360) &&&
  (if j &&& 16 = 0 then 4294967295 else 4294901760)

def weightFive (j : ℕ) := j%2 + j/2%2 + j/4%2 + j/8%2 + j/16%2

/-- Each row supplies the index to isolate and a list of squarefree monomials. -/
def checkRows (d mask : ℕ) (rows : List (ℕ × List ℕ)) : Bool :=
  rows.all fun row =>
    row.2.all (fun j => j < 32 && weightFive j ≤ d) &&
    ((row.2.foldl (fun v j => v ^^^ truthWord j) 0) &&& mask == 2^row.1)

def rows2 : List (ℕ × List ℕ) :=
  [(10, [0, 1]),
   (15, [6]),
   (17, [0, 8]),
   (25, [2, 4, 6, 8]),
   (27, [0, 1, 2, 6]),
   (29, [4, 6])]

theorem grade2_certificate : checkRows 2 704807936 rows2 = true := by decide +kernel

def rows3 : List (ℕ × List ℕ) :=
  [(3, [0, 4, 8, 12, 16, 20, 24, 28]),
   (5, [0, 2, 8, 10, 16, 18, 24, 26]),
   (6, [0, 1, 8, 9, 16, 17, 24, 25]),
   (7, [1, 2, 4, 9, 10, 12, 17, 18, 20, 25, 26, 28]),
   (9, [0, 2, 4, 6, 16, 18, 20, 22]),
   (11, [1, 2, 5, 6, 8, 12, 17, 18, 21, 22, 24, 28]),
   (12, [0, 1, 2, 3, 16, 17, 18, 19]),
   (13, [1, 3, 4, 6, 8, 10, 17, 19, 20, 22, 24, 26]),
   (14, [2, 3, 4, 5, 8, 9, 18, 19, 20, 21, 24, 25]),
   (18, [0, 1, 4, 5, 8, 9, 12, 13]),
   (19, [1, 2, 5, 6, 9, 10, 13, 14, 16, 20, 24, 28]),
   (20, [0, 1, 2, 3, 8, 9, 10, 11]),
   (21, [1, 3, 4, 6, 9, 11, 12, 14, 16, 18, 24, 26]),
   (22, [2, 3, 4, 5, 10, 11, 12, 13, 16, 17, 24, 25]),
   (23, [0, 3, 5, 6, 8, 11, 13, 14, 17, 18, 20, 25, 26, 28]),
   (24, [0, 1, 2, 3, 4, 5, 6, 7]),
   (26, [2, 3, 6, 7, 8, 9, 12, 13, 16, 17, 20, 21]),
   (28, [4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19]),
   (30, [0, 1, 6, 7, 10, 11, 12, 13, 18, 19, 20, 21, 24, 25]),
   (31, [1, 2, 4, 7, 8, 11, 13, 14, 16, 19, 21, 22, 25, 26, 28])]

theorem grade3_certificate : checkRows 3 4294901480 rows3 = true := by decide +kernel

def rows5 : List (ℕ × List ℕ) :=
  [(0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]),
   (1, [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31]),
   (2, [2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31]),
   (4, [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31]),
   (8, [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31]),
   (16, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31])]

theorem grade5_certificate : checkRows 5 4294967295 rows5 = true := by decide +kernel


theorem grade_counts :
    rows2.length = 6 ∧ rows2.length+rows3.length = 26 ∧
    rows2.length+rows3.length+rows5.length = 32 ∧
    rows2.length^2 = 36 ∧ rows2.length^2+2*rows2.length*rows3.length = 276 ∧
    (rows2.length+rows3.length)^2 = 676 := by decide +kernel

/-- The last orientation bit reduces a proper mask to a nonempty subset of slots 0 to 6. -/
theorem sixteen_bias {K : Type} [Field K] [Fintype K] [Algebra B K]
    (size : Fintype.card K = 16) (lin : K →ₗ[B] B) (onto : ∃ x, lin x = 1)
    (s : Finset ℕ) (hs : s.Nonempty) (width : ∀ i ∈ s, i ≤ 6) :
    let p := ∑ i ∈ s, (Polynomial.X:Polynomial K)^i
    |(∑ z, ∑ v, paritySign (lin (v * p.eval z))) / (16:ℚ)^2| ≤ 3/8 := by
  have h := orientation_bias (m := 8) lin onto s hs width
  norm_num [size] at h
  exact h

end RhoFloor.Track94
