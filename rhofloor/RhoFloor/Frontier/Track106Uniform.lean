module
public import RhoFloor.Frontier.Track106Advice
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section
noncomputable section
namespace RhoFloor.Track106
open Finset Real

open scoped Classical
abbrev Values (R : Type) := (n : ℕ) → Fin (2^n) → R

def BitsOf {R : Type} [Zero R] [One R] (N : Set (Values R)) : Set Language :=
  {L | ∃ f ∈ N, ∀ n x, f n x = if L n x then 1 else 0}

def LengthGaps (Gap : Set (Values ℤ)) (targets : Set (ℕ → ℤ)) : Set Language :=
  {L | ∃ g ∈ Gap, ∃ D ∈ targets, (∀ n, D n ≠ 0) ∧
    ∀ n x, g n x = if L n x then D n else 0}

theorem parity_uniform (N : Set (Values (ZMod 2))) (counts : Set (Values ℕ))
    (guess : ∀ f ∈ N, ∃ g ∈ counts, ∀ n x, f n x = g n x)
    (tableau : ∀ g ∈ counts, (fun n x => (g n x : ZMod 2)) ∈ N) :
    BitsOf N = {L | ∃ g ∈ counts, ∀ n x, (g n x : ZMod 2) = if L n x then 1 else 0} := by
  ext L
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨g,hg,e⟩ := guess f hf
    exact ⟨g,hg,fun n x => (e n x).symm.trans (h n x)⟩
  rintro ⟨g,hg,h⟩
  exact ⟨_,tableau g hg,h⟩

-- The projection need only preserve 0 and 1. For Gaussian integers use the real component.
theorem signed_uniform {R : Type} [Ring R] (N : Set (Values R)) (Gap : Set (Values ℤ))
    (proj : R → ℤ) (zero : proj 0 = 0) (one : proj 1 = 1)
    (paths : ∀ f ∈ N, (fun n x => proj (f n x)) ∈ Gap)
    (trace : ∀ g ∈ Gap, (fun n x => (g n x : R)) ∈ N) : BitsOf N = BitsOf Gap := by
  ext L
  constructor
  · rintro ⟨f,hf,h⟩
    exact ⟨_,paths f hf,by intro n x; simp [h,apply_ite proj,zero,one]⟩
  rintro ⟨g,hg,h⟩
  exact ⟨_,trace g hg,by intro n x; simp [h]⟩

theorem rational_uniform (N : Set (Values ℚ)) (Gap : Set (Values ℤ)) (targets : Set (ℕ → ℤ))
    (clearAll : ∀ f ∈ N, ∃ D ∈ targets, (∀ n, D n ≠ 0) ∧
      ∃ g ∈ Gap, ∀ n x, (g n x : ℚ) = D n * f n x)
    (pin : ∀ g ∈ Gap, ∀ D ∈ targets, (∀ n, D n ≠ 0) →
      (fun n x => (g n x : ℚ)/D n) ∈ N) : BitsOf N = LengthGaps Gap targets := by
  ext L
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨D,hd,ne,g,hg,e⟩ := clearAll f hf
    refine ⟨g,hg,D,hd,ne,fun n x => ?_⟩
    apply Int.cast_injective (α := ℚ)
    rw [e,h]
    split <;> simp
  rintro ⟨g,hg,D,hd,ne,h⟩
  refine ⟨_,pin g hg D hd ne,fun n x => ?_⟩
  simp only [h]
  split <;> simp [ne]

theorem denominator_product {I : Type} [Fintype I] (a : I → ℚ) (d b : I → ℤ)
    (e : ∀ i, d i*a i = (b i : ℚ)) :
    ((∏ i, d i : ℤ) : ℚ) * ∏ i, a i = ((∏ i, b i : ℤ) : ℚ) := by
  simp only [Int.cast_prod,← prod_mul_distrib,e]

-- Apply any specialization preserving the printed identities, then clear one d per vertex.
theorem alphabet_specialization {I J R : Type} [Fintype I] [Fintype J] [CommRing R]
    (σ : R →+* ℚ) (w : I → J → R) (z : I → J → ℤ) (d : ℤ) (yes : Prop)
    (scale : ∀ i j, (z i j : ℚ) = d * σ (w i j))
    (bit : ∑ i, ∏ j, w i j = if yes then 1 else 0) :
    ∑ i, ∏ j, z i j = if yes then d^Fintype.card J else 0 := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sum,Int.cast_prod,scale,prod_mul_distrib,prod_const,card_univ,
    ← mul_sum,← map_prod,← map_sum,bit]
  split <;> simp

theorem reciprocal_obstruction (k : ℕ) (hk : 1 < k) : ¬IsIntegral ℤ (1/(k:ℚ)) := by
  intro h
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  have pk : (1:ℤ) < k := by exact_mod_cast hk
  have nz : (k:ℚ) ≠ 0 := by positivity
  have eq : z*(k:ℤ) = 1 := by
    change (z:ℚ) = 1/(k:ℚ) at hz
    exact_mod_cast (eq_div_iff nz).mp hz
  rcases le_or_gt z 0 with a|a
  · nlinarith
  nlinarith [show 1 ≤ z by omega]

theorem primitive_one {R : Type} [Field R] [CharZero R] (r : R) (int : IsIntegral ℤ r)
    (k : ℕ) (hk : 1 < k) : (k:R)*r ≠ 1 := by
  intro h
  have e : r = ((1/(k:ℚ) : ℚ) : R) := by
    push_cast
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (by omega)),mul_comm,h]
  rw [e] at int
  exact reciprocal_obstruction k hk ((isIntegral_ratCast_iff).mp int)

-- A fixed finite algebra may require a regular representation of dimension greater than one.
-- The scalar ring need only contain the entries and identities being specialized.
theorem matrix_specialization {I J R : Type} [Fintype I] [Fintype J] [DecidableEq J] [CommRing R]
    (σ : R →+* Matrix J J ℚ) (f : I → List R) (d : ℚ) (v : ℕ)
    (size : ∀ i, (f i).length = v) (yes : Prop)
    (bit : ∑ i, (f i).prod = if yes then 1 else 0) (j : J) :
    (∑ i, ((f i).map (fun x => d • σ x)).prod) j j = if yes then d^v else 0 := by
  have scale (l : List R) :
      (l.map (fun x => d • σ x)).prod = d^l.length • σ l.prod := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons,List.prod_cons,ih,smul_mul_assoc,mul_smul_comm,smul_smul,
        List.length_cons,pow_succ',List.prod_cons,map_mul]
  simp_rw [scale,size,← Finset.smul_sum,← map_sum,bit]
  split <;> simp

end RhoFloor.Track106
