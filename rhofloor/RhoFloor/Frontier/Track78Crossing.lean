module

public import Mathlib

/-! Three flattenings of the crossing tensor, and the corresponding bit predicate. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78
open Matrix

abbrev Word (N : ℕ) := Fin (2 ^ N)
abbrev Pair (N : ℕ) := Word N × Word N

def w747749 (N : ℕ) (x : Fin 4 → Word N) : Bool := if x 0 = x 2 ∧ x 1 = x 3 then true else false

variable (F : Type) [Field F] (N : ℕ)

def cut01 : Matrix (Pair N) (Pair N) F :=
  Matrix.of fun i j ↦ if w747749 N ![i.1, i.2, j.1, j.2] then 1 else 0

def cut03 : Matrix (Pair N) (Pair N) F :=
  Matrix.of fun i j ↦ if w747749 N ![i.1, j.1, j.2, i.2] then 1 else 0

def cut02 : Matrix (Pair N) (Pair N) F :=
  Matrix.of fun i j ↦ if w747749 N ![i.1, j.1, i.2, j.2] then 1 else 0

theorem rank01 : (cut01 F N).rank = 2 ^ (2 * N) := by
  have eq : cut01 F N = 1 := by
    ext ⟨a,b⟩ ⟨c,d⟩
    by_cases h : a = c ∧ b = d <;> simp [cut01, w747749, Matrix.one_apply, h]
  rw [eq, Matrix.rank_one, two_mul, pow_add]
  simp [Pair, Word]

theorem rank03 : (cut03 F N).rank = 2 ^ (2 * N) := by
  have eq : cut03 F N = (cut01 F N).submatrix (Equiv.refl _) (Equiv.prodComm _ _) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    by_cases h : b = c
    · subst c; rfl
    · simp [cut03, cut01, w747749, h, Ne.symm h]
  rw [eq, rank_submatrix, rank01]

theorem rank02 : (cut02 F N).rank = 1 := by
  let v : Pair N → F := fun i ↦ if i.1 = i.2 then 1 else 0
  have eq : cut02 F N = vecMulVec v v := by
    ext ⟨a,b⟩ ⟨c,d⟩
    by_cases h : a = b <;> by_cases e : c = d <;> simp [cut02, w747749, vecMulVec, v, h, e]
  apply le_antisymm
  · rw [eq]; exact rank_vecMulVec_le _ _
  · let i : Fin 1 → Pair N := fun _ ↦ (⟨0, by positivity⟩, ⟨0, by positivity⟩)
    have he : (cut02 F N).submatrix i i = 1 := by
      ext a b
      simp [i, cut02, w747749, Matrix.one_apply, Subsingleton.elim a b]
    have hl := (cut02 F N).rank_submatrix_le i i
    rwa [he, Matrix.rank_one, Fintype.card_fin] at hl

theorem crossing_ranks :
    (cut01 F N).rank = 2 ^ (2 * N) ∧ (cut03 F N).rank = 2 ^ (2 * N) ∧
    (cut02 F N).rank = 1 ∧
    Nat.log 2 (min (cut01 F N).rank (cut03 F N).rank) - Nat.log 2 (cut02 F N).rank = 2 * N :=
  ⟨rank01 F N, rank03 F N, rank02 F N, by simp [rank01, rank03, rank02, Nat.log_pow]⟩

def wordEquiv : (Fin N → Bool) ≃ Word N := Fintype.equivFinOfCardEq (by simp)

abbrev Bits (N : ℕ) := Fin (4 * N) → Bool

variable {N}

def leftBit (i : Fin (2*N)) : Fin (4*N) := ⟨i.val, by omega⟩
def rightBit (i : Fin (2*N)) : Fin (4*N) := ⟨2*N + i.val, by omega⟩

def block (x : Bits N) (i : Fin (2*N) → Fin (4*N)) (j : Fin 2) : Word N :=
  wordEquiv N (fun t ↦ x (i (finProdFinEquiv (j,t))))

def pack (x : Bits N) : Fin 4 → Word N :=
  ![block x leftBit 0, block x leftBit 1, block x rightBit 0, block x rightBit 1]

def crossingBits (N : ℕ) (x : Bits N) : Bool := w747749 N (pack x)

theorem crossingBits_iff (x : Bits N) :
    crossingBits N x = true ↔ ∀ i : Fin (2*N), x (leftBit i) = x (rightBit i) := by
  unfold crossingBits w747749
  rw [ite_eq_left_iff]
  simp [pack, block, funext_iff]
  constructor
  · rintro ⟨h₀,h₁⟩ i
    obtain ⟨⟨j,t⟩, rfl⟩ := finProdFinEquiv.surjective i
    fin_cases j
    · exact h₀ t
    · exact h₁ t
  · exact fun h ↦ ⟨fun _ ↦ h _, fun _ ↦ h _⟩

end RhoFloor.Frontier.Track78
