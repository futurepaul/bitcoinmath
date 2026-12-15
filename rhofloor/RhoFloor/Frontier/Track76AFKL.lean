module

public import RhoFloor.Frontier.Track76Fourier

@[expose] public section
noncomputable section
namespace RhoFloor.Track76.Fourier
open Matrix Fintype

variable {I F V : Type} [Field F]

/-- A wire replicates the scalar at its tail. Gates need only satisfy
local linear dependence on predecessors and input ports. -/
structure Circuit (I V F : Type) [Field F] where
  src : I → V
  dst : I → V
  wire : V → V → Prop
  time : V → ℕ
  depth : ℕ
  bound : ∀ v, time v < depth
  dag : ∀ u v, wire u v → time u < time v
  val : V → (I → F) →ₗ[F] F
  gate : ∀ v x, (∀ i, src i = v → x i = 0) → (∀ u, wire u v → val u x = 0) → val v x = 0

namespace Circuit
variable (C : Circuit I V F)

def link : V ⊕ V → V ⊕ V → Prop
  | .inl u, .inl v | .inr u, .inr v => C.wire u v
  | .inl u, .inr v => ∃ i, C.dst i = u ∧ C.src i = v
  | .inr _, .inl _ => False

def stamp : V ⊕ V → ℕ := Sum.elim C.time (fun v => C.depth + C.time v)

theorem acyclic (u v) (h : C.link u v) : C.stamp u < C.stamp v := by
  cases u <;> cases v
  · exact C.dag _ _ h
  · exact (C.bound _).trans_le (Nat.le_add_right ..)
  · exact h.elim
  exact Nat.add_lt_add_left (C.dag _ _ h) _

def bridge (w : I → F) : (I → F) →ₗ[F] (I → F) :=
  LinearMap.pi fun i => w i • C.val (C.dst i)

def signal (w : I → F) : V ⊕ V → (I → F) →ₗ[F] F :=
  Sum.elim C.val (fun v => (C.val v).comp (C.bridge w))

theorem local_gate (w x : I → F) (v : V ⊕ V)
    (src : ∀ i, Sum.inl (C.src i) = v → x i = 0)
    (pred : ∀ u, C.link u v → C.signal w u x = 0) :
    C.signal w v x = 0 := by
  cases v with
  | inl v =>
    exact C.gate v x (fun i hi => src i (congrArg Sum.inl hi))
      (fun u hu => pred (.inl u) hu)
  | inr v =>
    apply C.gate v (C.bridge w x)
    · intro i hi
      have h : C.val (C.dst i) x = 0 := pred (.inl (C.dst i)) ⟨i,rfl,hi⟩
      simp [bridge,h]
    exact fun u hu => pred (.inr u) hu

variable [AddCommGroup I] [Fintype I] [DecidableEq I]

theorem scalar_shifts (H : Pairing I F) (hn : (card I : F) ≠ 0)
    (computes : ∀ x i, C.val (C.dst i) x = (transform H *ᵥ x) i)
    (a c : I) (x : I → F) :
    (card I : F)⁻¹ * C.signal (H.chi a) (.inr (C.dst (-(c+a)))) x = x c := by
  have he : C.bridge (H.chi a) x = diagonal (H.chi a) *ᵥ (transform H *ᵥ x) := by
    ext i
    simp [bridge,computes,mulVec_diagonal]
  change _ * C.val _ (C.bridge _ x) = _
  rw [computes,he]
  have h : (transform H *ᵥ (diagonal (H.chi a) *ᵥ (transform H *ᵥ x))) (-(c+a)) =
      (dual H *ᵥ (diagonal (H.chi a) *ᵥ (transform H *ᵥ x))) (c+a) := rfl
  rw [h,mulVec_mulVec,mulVec_mulVec,glue_identity,smul_mulVec,Pi.smul_apply,smul_eq_mul,
    inv_mul_cancel_left₀ hn]
  simp [mulVec,dotProduct,shift,ite_mul]

end Circuit
end RhoFloor.Track76.Fourier
