module

public import RhoFloor.Frontier.Track73Annihilator
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
namespace RhoFloor.Track73
open Matrix Finset
noncomputable section

variable {n s : ℕ}

def wedge (a b : Bits n) (i j : Fin n) := a i * b j + a j * b i

def pf4 (Y : Fin n → Fin n → F) (a b c d : Fin n) :=
  Y a b * Y c d + Y a c * Y b d + Y a d * Y b c

theorem plucker (u v : Bits n) (a b c d : Fin n) :
    pf4 (wedge u v) a b c d = 0 := by
  unfold pf4 wedge
  ring_nf
  simp [show (2 : F) = 0 by decide]

abbrev Six := Fin 6 → Fin 6 → F

def pf6 (Y : Six) :=
  Y 0 1 * pf4 Y 2 3 4 5 + Y 0 2 * pf4 Y 1 3 4 5 + Y 0 3 * pf4 Y 1 2 4 5 +
  Y 0 4 * pf4 Y 1 2 3 5 + Y 0 5 * pf4 Y 1 2 3 4

/-- In a mixed matching, mark the unique edge of the minority color. -/
def mixedMatching (X Y : Six) :=
  X 0 1 * pf4 Y 2 3 4 5 +
  X 0 2 * pf4 Y 1 3 4 5 +
  X 0 3 * pf4 Y 1 2 4 5 +
  X 0 4 * pf4 Y 1 2 3 5 +
  X 0 5 * pf4 Y 1 2 3 4 +
  X 1 2 * pf4 Y 0 3 4 5 +
  X 1 3 * pf4 Y 0 2 4 5 +
  X 1 4 * pf4 Y 0 2 3 5 +
  X 1 5 * pf4 Y 0 2 3 4 +
  X 2 3 * pf4 Y 0 1 4 5 +
  X 2 4 * pf4 Y 0 1 3 5 +
  X 2 5 * pf4 Y 0 1 3 4 +
  X 3 4 * pf4 Y 0 1 2 5 +
  X 3 5 * pf4 Y 0 1 2 4 +
  X 4 5 * pf4 Y 0 1 2 3

theorem pf_sum (X Y : Six) :
    pf6 (X+Y) = pf6 X + pf6 Y + mixedMatching X Y + mixedMatching Y X := by
  simp only [pf6,pf4,mixedMatching,Pi.add_apply]
  ring

theorem pf_vanish (u v a b : Bits 6) : pf6 (wedge u v + wedge a b) = 0 := by
  rw [pf_sum]
  simp [pf6,mixedMatching,plucker]

def blocks (i j : Fin 6) : F := if i ≠ j ∧ i.val / 2 = j.val / 2 then 1 else 0

theorem shrinking : Nat.choose 6 2 < 2*2*6 ∧ pf6 blocks = 1 ∧ pf4 blocks 0 1 2 3 = 1 ∧
    (∀ u v : Bits 6, wedge u v ≠ blocks) ∧
    (∀ u v a b : Bits 6, wedge u v + wedge a b ≠ blocks) := by
  have p : pf6 blocks = 1 := by decide
  have q : pf4 blocks 0 1 2 3 = 1 := by decide
  refine ⟨by decide,p,q,fun u v h => ?_,fun u v a b h => ?_⟩
  · rw [← h,plucker] at q; exact zero_ne_one q
  rw [← h,pf_vanish] at p
  exact zero_ne_one p

def pencil (u v : Fin s → Bits n) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => ∑ k, wedge (u k) (v k) i j

theorem pencil_rank (u v : Fin s → Bits n) : (pencil u v).rank ≤ 2*s := by
  let A : Matrix (Fin n) (Fin s ⊕ Fin s) F :=
    Matrix.of fun i => Sum.elim (fun k => u k i) (fun k => v k i)
  let B : Matrix (Fin s ⊕ Fin s) (Fin n) F := Matrix.of (Sum.elim v u)
  have he : pencil u v = A * B := by
    ext i j
    simp only [pencil,of_apply,wedge,Matrix.mul_apply,A,B,Fintype.sum_sum_type,Sum.elim_inl,
      Sum.elim_inr,sum_add_distrib,mul_comm (u _ j)]
  rw [he]
  simpa [two_mul] using (rank_mul_le_left A B).trans (rank_le_card_width A)

/-- Off-diagonal identity blocks have rank 2r, even with extra zero rows. -/
theorem block_avoid {r : ℕ} (h : s < r) (hn : 2*r ≤ n) :
    ∃ Y : Matrix (Fin n) (Fin n) F, (∀ i, Y i i = 0) ∧ Y.IsSymm ∧
      ∀ u v : Fin s → Bits n, pencil u v ≠ Y := by
  classical
  let I := Fin r ⊕ Fin r
  obtain ⟨e⟩ : Nonempty (I ↪ Fin n) := Function.Embedding.nonempty_of_card_le
    (by simp [I,two_mul] at *; omega)
  let p : I ≃ I := Equiv.sumComm _ _
  have hp (i : I) : p (p i) = i := by cases i <;> rfl
  have hne (i : I) : p i ≠ i := by cases i <;> intro h' <;> contradiction
  let Y : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun i j => if ∃ k, e k = i ∧ e (p k) = j then 1 else 0
  have sym (i j : Fin n) (a : ∃ k, e k = i ∧ e (p k) = j) :
      ∃ k, e k = j ∧ e (p k) = i := by
    obtain ⟨k,rfl,rfl⟩ := a
    exact ⟨p k,rfl,by rw [hp]⟩
  refine ⟨Y,fun i => ?_,?_,fun u v he => ?_⟩
  · apply ite_eq_right
    rintro ⟨k,rfl,hk⟩
    exact hne k (e.injective hk)
  · ext i j
    simp only [transpose_apply,Y,of_apply]
    simp only [show (∃ k, e k = j ∧ e (p k) = i) ↔ (∃ k, e k = i ∧ e (p k) = j) from
      ⟨sym _ _,sym _ _⟩]
  have sub : Y.submatrix e (e ∘ p) = 1 := by
    ext i j
    simp [Y, Matrix.one_apply,e.injective.eq_iff,p.injective.eq_iff]
  have hr := rank_submatrix_le Y e (e ∘ p)
  rw [sub,rank_one,← he] at hr
  have ht := hr.trans (pencil_rank u v)
  simp only [I,Fintype.card_sum,Fintype.card_fin] at ht
  omega
