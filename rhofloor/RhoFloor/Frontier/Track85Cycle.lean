module

public import RhoFloor.Frontier.Track85Average
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section
namespace RhoFloor.Track85.Deletion
open Finset LinearMap

def cycle (j : Fin 5) : Finset (Fin 5) := {j,j+1}

abbrev Symbols := Pair 5 → ZMod 2

/-- Columns of a six-row binary encoding matrix. Each row of the table
is indexed by source, each entry by destination. -/
def columns : Fin 5 → Fin 5 → ℕ :=
  ![![0,1,32,16,0],![0,0,2,62,1],![2,0,0,4,35],![56,4,0,0,8],![16,47,8,0,0]]

def decoder : Fin 5 → Fin 5 → ℕ :=
  ![![0,3,36,24,0],![0,0,6,8,49],![3,0,0,12,48],![33,6,0,0,24],![49,2,12,0,0]]

def coef (m : ℕ) (b : Fin 6) : ZMod 2 := if m.testBit b then 1 else 0

def transmit : Symbols →ₗ[ZMod 2] (Fin 6 → ZMod 2) :=
  LinearMap.pi fun b => ∑ a : Pair 5, coef (columns a.1 a.2) b • proj a

theorem dot_check : ∀ (i j : Fin 5), i ∉ cycle j → ∀ (a : Pair 5), a.1 ∉ cycle j →
    (∑ b, coef (decoder i j) b * coef (columns a.1 a.2) b) =
      if a = (i,j) then 1 else 0 := by decide +kernel

theorem recover_unknown (x : Symbols) (i j : Fin 5) (hi : i ∉ cycle j)
    (zero : ∀ r ∈ cycle j, ∀ k, x (r,k) = 0) :
    ∑ b, coef (decoder i j) b * transmit x b = x (i,j) := by
  simp only [transmit,pi_apply,LinearMap.sum_apply]
  change (∑ b, coef (decoder i j) b * ∑ a : Pair 5, coef (columns a.1 a.2) b * x a) = _
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [sum_eq_single_of_mem (i,j) (mem_univ _)]
  · rw [dot_check i j hi _ hi,ite_eq_left rfl,one_mul]
  intro a _ ne
  by_cases h : a.1 ∈ cycle j
  · rw [show x a = 0 from zero a.1 h a.2,mul_zero]
  rw [dot_check i j hi _ h,ite_eq_right ne,zero_mul]

def bits (x : Data 5 1) : Symbols := fun a => if x a 0 then 1 else 0

def broadcast (x : Data 5 1) (b : Fin 6) (_ : Fin 1) : Bool :=
  decide (transmit (bits x) b ≠ 0)

theorem binary_six : recovers cycle broadcast := by
  intro x y e j known i
  by_cases hi : i ∈ cycle j
  · exact known i hi j
  have same : transmit (bits x - bits y) = 0 := by
    rw [map_sub,sub_eq_zero]
    funext b
    have h := congrFun (congrFun e b) 0
    change decide (transmit (bits x) b ≠ 0) = decide (transmit (bits y) b ≠ 0) at h
    exact (show ∀ a b : ZMod 2, decide (a ≠ 0) = decide (b ≠ 0) → a = b by decide) _ _ h
  have zero (r) (hr : r ∈ cycle j) (k) : (bits x - bits y) (r,k) = 0 := by
    simp [bits,known r hr k]
  have h := recover_unknown _ i j hi zero
  rw [same] at h
  simp only [Pi.zero_apply,mul_zero,sum_const_zero,Pi.sub_apply] at h
  have eq := sub_eq_zero.mp h.symm
  funext k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  unfold bits at eq
  cases hx : x (i,j) 0 <;> cases hy : y (i,j) 0 <;> simp [hx,hy] at eq ⊢

theorem cycle_exact :
    mais cycle = 6 ∧ recovers cycle broadcast ∧
    ∀ (k : ℕ) (send : Data 5 1 → Fin k → Fin 1 → Bool), recovers cycle send → 6 ≤ k := by
  have lo : 6 ≤ mais cycle := by
    have h : (prefixSet cycle (Equiv.refl _)).card = 6 := by decide +kernel
    exact h ▸ order_bound cycle (Equiv.refl _)
  have hi : mais cycle ≤ 6 := by simpa using index_bound binary_six
  refine ⟨le_antisymm hi lo,binary_six,fun k send hs => lo.trans ?_⟩
  simpa using index_bound hs

theorem rank_six : Module.finrank (ZMod 2) transmit.range = 6 := by
  have checks : ∀ i : Fin 6, ∃ a : Pair 5, ∀ b : Fin 6,
      coef (columns a.1 a.2) b = if b = i then 1 else 0 := by decide +kernel
  have unit (i : Fin 6) : (Pi.single i 1 : Fin 6 → ZMod 2) ∈ transmit.range := by
    obtain ⟨a,ha⟩ := checks i
    refine ⟨Pi.single a 1,?_⟩
    funext b
    simp only [transmit,pi_apply,LinearMap.sum_apply]
    change (∑ u : Pair 5, coef (columns u.1 u.2) b *
        (Pi.single a 1 : Symbols) u) = _
    simp [Pi.single_apply,ha]
  have h : transmit.range = ⊤ := by
    apply top_unique
    intro y _
    have hy : ∑ i, y i • (Pi.single i 1 : Fin 6 → ZMod 2) = y := by
      funext b
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← hy]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (unit i)
  rw [h,finrank_top,Module.finrank_pi,Fintype.card_fin]

end RhoFloor.Track85.Deletion
