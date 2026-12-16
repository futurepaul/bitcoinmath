module
public import RhoFloor.Frontier.Track113Ranks
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section
namespace RhoFloor.Track113

open Finset Matrix

theorem trace_count {X T : Type} [Fintype T] [DecidableEq T] (run : X → T)
    (accept : T → Bool) (x : X) :
    (∑ t, if run x = t then (accept t).toNat else 0) = (accept (run x)).toNat := by simp

theorem gate_cost (S n copies sinks wires : ℕ) (input : 0 < n)
    (uses : copies ≤ 2*S+1) (unused : sinks ≤ n+1)
    (arity : 2*wires+n ≤ 3*(S+copies+sinks)) :
    volume (S+copies+sinks) wires n ≤ 10*(S+n) := by unfold volume; omega

def widthRank (w : ℕ) := 2^(3*(max w 1 + 1))

theorem terminal_rank {I J V : Type} [Fintype J] {w k : ℕ} (bag : Finset V)
    (ports : V → ℕ) (cubic : ∀ v ∈ bag, ports v ≤ 3)
    (size : #bag ≤ max w 1 + 1) (wires : k ≤ ∑ v ∈ bag, ports v)
    (M : Matrix I J ℂ) (split : Factors ℂ k M) : M.rank ≤ widthRank w := by
  apply (cut_rank _ split).trans
  apply Nat.pow_le_pow_right (by decide)
  have := sum_le_card_nsmul bag ports 3 cubic
  simp only [smul_eq_mul] at this
  have := wires.trans this
  omega

variable {I J : Type} [Fintype I] [Fintype J]

theorem integer_cramer [DecidableEq I] (A : Matrix I I ℤ) (b : I → ℤ) (H : ℤ)
    (entries : ∀ i j, |A i j| ≤ H) (rhs : ∀ i, |b i| ≤ H) :
    let n := Fintype.card I
    let bound := (n.factorial : ℤ)*H^n
    A *ᵥ cramer A b = A.det • b ∧ |A.det| ≤ bound ∧ ∀ i, |cramer A b i| ≤ bound := by
  refine ⟨mulVec_cramer _ _,?_,?_⟩
  · rw [← nsmul_eq_mul]; exact det_le (A := A) (abv := AbsoluteValue.abs) entries
  intro i
  rw [cramer_apply]
  have h (a c : I) : |A.updateCol i b a c| ≤ H := by
    rw [updateCol_apply]; split; exact rhs a; exact entries a c
  rw [← nsmul_eq_mul]; exact det_le (A := A.updateCol i b) (abv := AbsoluteValue.abs) h

theorem boolean_minor [DecidableEq I] (A : Matrix I I ℤ) (b : I → ℤ)
    (entries : ∀ i j, A i j = 0 ∨ A i j = 1) (rhs : ∀ i, b i = 0 ∨ b i = 1)
    (inv : A.det ≠ 0) :
    ∃ d : ℤ, d ≠ 0 ∧ |d| ≤ (Fintype.card I).factorial ∧
      ∃ u : I → ℤ, A *ᵥ u = d • b ∧ ∀ i, |u i| ≤ (Fintype.card I).factorial := by
  have h := integer_cramer A b 1 (by intro i j; rcases entries i j with h|h <;> simp [h])
    (by intro i; rcases rhs i with h|h <;> simp [h])
  simp only [one_pow,mul_one] at h
  exact ⟨A.det,inv,h.2.1,_,h.1,h.2.2⟩

theorem minor_bits (r : ℕ) :
    r.factorial ≤ 2^((Nat.log 2 r + 1)*r) := by
  rw [pow_mul]
  exact (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self
    (by decide : 1 < 2) r).le _)

-- Agreement on a nonsingular system of saved columns extends to every column
-- in the span. This avoids reconstructing complex entries.
theorem recover_column {R : Type} [CommRing R] (A : Matrix I I R) (b v u : I → R) (d : R)
    (solve : A *ᵥ u = d • b) :
    (v ᵥ* A) ⬝ᵥ u = d * (v ⬝ᵥ b) := by
  rw [← dotProduct_mulVec,solve,dotProduct_smul,smul_eq_mul]

theorem bilinear_update (M : Matrix I J ℤ) (u : I → ℤ) (v : J → ℤ)
    (row : J → ℤ) (a b z : ℤ)
    (first : ∀ j, ∑ i, u i*M i j = a*row j)
    (second : ∑ j, v j*row j = b*z) :
    ∑ i, ∑ j, u i*v j*M i j = (a*b)*z := by
  rw [sum_comm]
  simp_rw [show ∀ i j, u i*v j*M i j = v j*(u i*M i j) by intros; ring,
    ← mul_sum,first]
  simp_rw [mul_left_comm (v _) a,← mul_sum,second,mul_assoc]

theorem total_width (w n nodes S c : ℕ) (tree : nodes ≤ 2*n)
    (localCost : S ≤ nodes*(widthRank w)^c) :
    S ≤ n * 2^(1 + 3*(max w 1+1)*c) := by
  apply localCost.trans
  rw [pow_add,pow_one,pow_mul,← mul_assoc,mul_comm n]
  exact Nat.mul_le_mul_right _ tree

-- An undirected tensor, with both intermediate track pairs summed.
def down (a b x y : Bool) : ℕ := if x = a ∧ y = (a ^^ b) then 1 else 0
def cross (a b x y : Bool) :=
  overBit fun p => overBit fun q => overBit fun r => overBit fun s =>
    down a b p q * down q p s r * down r s x y

theorem undirected_swap : ∀ a b x y, cross a b x y = if x = b ∧ y = a then 1 else 0 := by
  decide +kernel

theorem planarize (V E crossings cost : ℕ) (pos : 1 ≤ V) (edges : E ≤ V)
    (generic : 2*crossings ≤ E*(E-1)) (patch : cost ≤ V + 18*crossings) :
    cost ≤ 10*V^2 := by
  have u : E*(E-1) ≤ V*V := by gcongr; omega
  nlinarith

theorem planar_barrier {L : Type} (NP : Set L) (signed planar circuit : L → ℕ → ℕ)
    (translate : ∀ f ∈ NP, ∃ c : ℕ, ∀ n, signed f n ≤ (n+2)^c)
    (draw : ∀ f n, planar f n ≤ 10*(signed f n)^2)
    (linear : ∃ C : ℕ, ∀ f n, circuit f n ≤ C*planar f n) :
    (∃ C, ∀ f n, circuit f n ≤ C*(signed f n)^2) ∧
    NP ⊆ {f | ∃ C c : ℕ, ∀ n, circuit f n ≤ C*(n+2)^c} := by
  obtain ⟨C,h⟩ := linear
  have q (f n) : circuit f n ≤ C*10*(signed f n)^2 := by
    rw [mul_assoc]
    exact (h f n).trans (Nat.mul_le_mul_left C (draw f n))
  refine ⟨⟨_,q⟩,fun f hf => ?_⟩
  obtain ⟨c,e⟩ := translate f hf
  refine ⟨C*10,c*2,fun n => (q _ _).trans ?_⟩
  rw [pow_mul]
  gcongr
  exact e n

end RhoFloor.Track113
