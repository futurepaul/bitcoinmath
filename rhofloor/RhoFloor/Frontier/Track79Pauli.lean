module

public import RhoFloor.Frontier.Track79Games

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Games
open Matrix
abbrev Q := Bit × Bit

def pairing (x y : Q) := x.1*y.1 + x.2*y.2

def pauli (a b : Q) (s : Bit) : Matrix Q Q ℚ :=
  Matrix.of fun i j => if j = i+a then phase (s+pairing b i) else 0

theorem pauli_mul (a b c d : Q) (s t : Bit) :
    pauli a b s * pauli c d t = pauli (a+c) (b+d) (s+t+pairing d a) := by
  ext i j
  simp only [Matrix.mul_apply,pauli,of_apply,ite_mul,zero_mul ,sum_ite_eq',mem_univ,↓reduceIte]
  simp only [
    mul_ite,mul_zero,add_assoc,← phase_add]
  congr 2
  simp only [pairing,Prod.fst_add,Prod.snd_add]
  ring

theorem pauli_transpose (a b : Q) (s : Bit) (h : pairing b a = 0) :
    (pauli a b s)ᵀ = pauli a b s := by
  ext i j
  have he : i = j+a ↔ j = i+a := by
    constructor <;> intro h' <;> rw [h',cancel₂]
  simp only [pauli,transpose_apply,of_apply,he]
  split
  · subst j
    rw [show pairing b (i+a) = pairing b i + pairing b a by simp [pairing,mul_add]; ring,h,add_zero]
  · rfl

theorem pauli_one : pauli 0 0 0 = 1 := by
  ext i j; simp [pauli,pairing,Matrix.one_apply,eq_comm,phase_zero]

structure Label where
  x : Q
  z : Q
  s : Bit
  deriving DecidableEq

def combine (a b : Label) : Label :=
  ⟨a.x+b.x,a.z+b.z,a.s+b.s+pairing b.z a.x⟩

def obs (a : Label) := pauli a.x a.z a.s

theorem combine_obs (a b : Label) : obs a * obs b = obs (combine a b) :=
  pauli_mul _ _ _ _ _ _

def labels : Fin 3 → Fin 3 → Label :=
  ![![⟨(1,0),0,0⟩,⟨(0,1),0,0⟩,⟨(1,1),0,0⟩],
    ![⟨0,(0,1),0⟩,⟨0,(1,0),0⟩,⟨0,(1,1),0⟩],
    ![⟨(1,0),(0,1),0⟩,⟨(0,1),(1,0),0⟩,⟨(1,1),(1,1),1⟩]]

def M (i j : Fin 3) := obs (labels i j)

theorem square_quantum :
    (∀ i j, (M i j)ᵀ = M i j ∧ M i j * M i j = 1 ∧
      (M i j * (M i j)ᵀ).trace / 4 = 1) ∧
    (∀ i j k, Commute (M i j) (M i k) ∧ Commute (M j i) (M k i)) ∧
    (∀ i, M i 0 * M i 1 * M i 2 = 1) ∧
    (∀ j, M 0 j * M 1 j * M 2 j = if j = 2 then -1 else 1) := by
  have hc : ∀ i j, pairing (labels i j).z (labels i j).x = 0 := by decide
  have hi : ∀ i j, combine (labels i j) (labels i j) = ⟨0,0,0⟩ := by decide
  have hr : ∀ i, combine (combine (labels i 0) (labels i 1)) (labels i 2) = ⟨0,0,0⟩ := by decide
  have hk : ∀ j, combine (combine (labels 0 j) (labels 1 j)) (labels 2 j) =
      ⟨0,0,if j = 2 then 1 else 0⟩ := by decide
  refine ⟨fun i j => ?_,fun i j k => ?_,fun i => ?_,fun j => ?_⟩
  · have ht : (M i j)ᵀ = M i j := pauli_transpose _ _ _ (hc i j)
    have hs : M i j * M i j = 1 := by rw [M,combine_obs,hi]; exact pauli_one
    refine ⟨ht,hs,?_⟩
    rw [ht,hs,trace_one]
    norm_num [Q,Bit,ZMod.card]
  · have ha : ∀ i j k, combine (labels i j) (labels i k) = combine (labels i k) (labels i j) := by
      decide
    have hb : ∀ i j k, combine (labels j i) (labels k i) = combine (labels k i) (labels j i) := by
      decide
    constructor <;> change _ * _ = _ * _ <;> simp only [M,combine_obs]
    · rw [ha]
    · rw [hb]
  · rw [M,M,M,combine_obs,combine_obs,hr]; exact pauli_one
  · rw [M,M,M,combine_obs,combine_obs,hk]
    split
    · change pauli 0 0 1 = -1
      ext a b; simp [pauli,pairing,Matrix.one_apply,eq_comm,phase_one]; split <;> simp
    · exact pauli_one

end Games

end
end RhoFloor.Track79
