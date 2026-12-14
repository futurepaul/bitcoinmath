module

public import RhoFloor.Frontier.Track67Cleanup
public import RhoFloor.Frontier.Track67Leading
public import RhoFloor.Frontier.Track67Decoder

/-!
# Track 67 — uniform clean reversible Toffoli lower bounds

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

open Equiv

/-- Below the stated range the family defaults to the identity. -/
def uniformPerm (n : ℕ) : Perm (Cube n) :=
  if h : 65536 ≤ n then (uniform_layout h).family else 1

def uniformInverse (n : ℕ) : Perm (Cube n) :=
  if h : 65536 ≤ n then (uniform_layout h).backward else 1

def polynomialPerm (n : ℕ) : Perm (Cube n) :=
  if h : 4097 ≤ n then (polynomial_layout h).family else 1

theorem uniform_inverse (n : ℕ) : uniformInverse n = (uniformPerm n)⁻¹ := by
  by_cases hn : 65536 ≤ n
  · simp only [uniformPerm,uniformInverse,dite_eq_left hn]
    exact Layout.inverse_eq ..
  · simp [uniformPerm,uniformInverse,hn]

theorem uniform_even (n : ℕ) : Perm.sign (uniformPerm n) = 1 := by
  unfold uniformPerm; split
  · exact Layout.even ..
  · exact map_one _

theorem uniform_detector (n : ℕ) (hn : 65536 ≤ n) :
    Layout.Detects (uniformPerm n) (n/512) (4*(n/512)) := by
  rw [uniformPerm,dite_eq_left hn]; exact Layout.detects _ (by omega)

theorem uniform_span (n : ℕ) (hn : 65536 ≤ n)
    (C : CleanToffoliCircuit n) (hc : C.computes (uniformPerm n)) :
    3*n+3*(n/512)-1 ≤ dim C.W := by
  have := (moment_bound (by omega) (uniform_detector n hn) C hc).1
  omega

theorem uniform_headline (n : ℕ) (hn : 65536 ≤ n)
    (C : CleanToffoliCircuit n) (hc : C.computes (uniformPerm n)) :
    2*n+3*(n/512)-2 ≤ C.toffolis := by
  have := uniform_span n hn C hc; have := C.size; omega

theorem uniform_minimum (n : ℕ) (hn : 65536 ≤ n) :
    2*n < 2*n+3*(n/512)-2 ∧ 2*n+3*(n/512)-2 ≤ Tclean (uniformPerm n) := by
  obtain ⟨C,hc,ht⟩ := Tclean_spec (uniformPerm n)
  exact ⟨by omega,(uniform_headline n hn C hc).trans ht.le⟩

theorem uniform_scratch (n : ℕ) (hn : 65536 ≤ n)
    (C : CleanToffoliCircuit n) (hc : C.computes (uniformPerm n)) :
    ∃ D : CleanToffoliCircuit n, D.computes (uniformPerm n) ∧ D.toffolis ≤ C.toffolis ∧
      D.scratch ≤ C.toffolis - (2*n+3*(n/512)-2) := by
  obtain ⟨D,hd,ht,hs⟩ := compress (L := 2*n+3*(n/512)-2) C hc
    (by have := uniform_span n hn C hc; omega)
  exact ⟨D,hd,ht,hs.le⟩

theorem polynomial_headline (n : ℕ) (hn : 4097 ≤ n) :
    Perm.sign (polynomialPerm n) = 1 ∧
    ∀ C : CleanToffoliCircuit n, C.computes (polynomialPerm n) →
      3*n+2 ≤ dim C.W ∧ 2*n+1 ≤ C.toffolis := by
  rw [polynomialPerm,dite_eq_left hn]
  refine ⟨Layout.even ..,fun C hc => ?_⟩
  have := moment_bound (by omega) ((polynomial_layout hn).detects (by decide)) C hc
  omega

/-- The headline, the explicit construction, both deterministic parameter
ranges, and the supporting signal, simulation and cleanup theorems. -/
theorem track67_master_capstone :
    (∀ n ≥ 65536, ∀ C : CleanToffoliCircuit n, C.computes (uniformPerm n) →
      2*n+3*(n/512)-2 ≤ C.toffolis) ∧
    (type_of% @uniform_span) ∧
    (type_of% @uniform_minimum) ∧
    (type_of% @uniform_scratch) ∧
    (type_of% @uniform_inverse) ∧
    (type_of% @uniform_even) ∧
    (type_of% @uniform_detector) ∧
    (type_of% @polynomial_headline) ∧
    (type_of% @Layout.disjoint) ∧
    (type_of% @Layout.exchange_twice) ∧
    (type_of% @Layout.local_correct) ∧
    (type_of% @Layout.triangular) ∧
    (type_of% @Layout.realizes) ∧
    (type_of% @minor_formula) ∧
    (type_of% @quadratic_pair) ∧
    (type_of% @join_mul) ∧
    (type_of% @moore_preserves) ∧
    (type_of% @Program.support) ∧
    (type_of% @leading_form) ∧
    (type_of% @through_degree_bound) ∧
    (type_of% @exterior_detect) ∧
    (type_of% @Program.flag) ∧
    (type_of% @two_end) ∧
    (type_of% @moment_bound) ∧
    (type_of% @symmetric_bound) ∧
    (type_of% @compress) ∧
    (type_of% @no_scratch) ∧
    (type_of% @borrowed_zero) ∧
    (type_of% @borrowed_mixed) ∧
    (type_of% @bennett) ∧
    (type_of% @cleanup_threshold) :=
  ⟨uniform_headline,uniform_span,uniform_minimum,uniform_scratch,uniform_inverse,
    uniform_even,uniform_detector,polynomial_headline,@Layout.disjoint,@Layout.exchange_twice,
    @Layout.local_correct,@Layout.triangular,@Layout.realizes,@minor_formula,
    @quadratic_pair,@join_mul,@moore_preserves,
    @Program.support,@leading_form,@through_degree_bound,
    @exterior_detect,@Program.flag,@two_end,@moment_bound,@symmetric_bound,
    @compress,@no_scratch,@borrowed_zero,@borrowed_mixed,bennett,cleanup_threshold⟩

end RhoFloor.Track67
