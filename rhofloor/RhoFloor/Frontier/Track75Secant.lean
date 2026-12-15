import RhoFloor.Frontier.Track75Universal

/-! The integral ideal of the six-sum parametrization and the proper-coloring test. -/
noncomputable section
namespace RhoFloor.Track75.Hyper
open MvPolynomial Finset

def secantIdeal : Ideal (MvPolynomial Index ℤ) :=
  RingHom.ker (eval₂Hom (Int.castRingHom Coeffs) (assemble (generic 0) (generic 1) (generic 2)))

def equation : MvPolynomial Index ℤ := p20 X

theorem ideal_test : equation ∈ secantIdeal ↔ restriction = 0 := by
  rw [secantIdeal,RingHom.mem_ker,equation,p20_polynomial]
  rfl

theorem chart_test : equation ∈ secantIdeal ↔ chartPolynomial = 0 :=
  ideal_test.trans restriction_iff

def properBlock (B : Blocks) (c : E → Six) :=
  ∀ b : Fin 5, Function.Injective (fun i => c (B (b,i)))

def proper (H : Graph) (c : E → Six) :=
  properBlock H.a c ∧ properBlock H.b c ∧ properBlock H.c c

open scoped Classical in
def colorings (H : Graph) : Finset (E → Six) := univ.filter (proper H)

variable {R : Type} [CommRing R]

private theorem improper (B : Blocks) (c : E → Six) (h : ¬ properBlock B c)
    (U : Family Six R) : brackets B U c = 0 := by
  simp only [properBlock,Function.Injective] at h
  push Not at h
  obtain ⟨b,i,j,e,ne⟩ := h
  exact repeated_color B U c b i j ne e

theorem proper_coloring (H : Graph) (U W Z : Family Six R) :
    contract H (assemble U W Z) =
      ∑ c ∈ colorings H, brackets H.a U c * brackets H.b W c * brackets H.c Z c := by
  classical
  rw [coloring]
  symm
  apply sum_subset (subset_univ _)
  intro c _ h
  have n : ¬ proper H c := by simpa [colorings] using h
  by_cases a : properBlock H.a c
  · by_cases b : properBlock H.b c
    · rw [improper H.c c (fun e => n ⟨a,b,e⟩),mul_zero]
    · rw [improper H.b c b,mul_zero,zero_mul]
  · rw [improper H.a c a,zero_mul,zero_mul]

def bracketPolynomial (H : Graph) : Coeffs :=
  ∑ c ∈ colorings H,
    brackets H.a (generic 0) c * brackets H.b (generic 1) c * brackets H.c (generic 2) c

theorem bracket_test : equation ∈ secantIdeal ↔
    combine (bracketPolynomial H₁) (bracketPolynomial H₂)
      (bracketPolynomial H₃) (bracketPolynomial H₄) = 0 := by
  rw [ideal_test]
  simp only [restriction,p20,proper_coloring,bracketPolynomial]

end RhoFloor.Track75.Hyper
