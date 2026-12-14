module

public import RhoFloor.Frontier.Track68Rotations

/-! Remove the trivial character from a binary matrix. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68
open Matrix

variable {p n r : ℕ} [NeZero p] (ρ : Action (Cyc p) n)
  {E : Type} [Field E] (φ : Bit →+* E) (χ : AddChar (ZMod p) E)

def trivialPart (P : Kernel n) : Kernel n :=
  fun k x y => ∑ a, P k (turn ρ a x) y

theorem trivial_constant (P : Kernel n) (k : Fin n) (x y : Input n) (a : ZMod p) :
    trivialPart ρ P k (turn ρ a x) y = trivialPart ρ P k x y := by
  unfold trivialPart
  simp only [← turn_add]
  exact Equiv.sum_comp (Equiv.addRight a) (fun b => P k (turn ρ b x) y)

def residual (P : Kernel n) : Kernel n := fun k x y => P k x y - trivialPart ρ P k x y

def SmallNontrivial (P : Kernel n) := ∀ a, a ≠ 0 → (block ρ φ χ P a).rank ≤ 2

theorem residual_rank (hp : Odd p) (hc : χ.IsPrimitive) {P : Kernel n}
    (h : SmallNontrivial ρ φ χ P) : (stack (residual ρ P)).rank ≤ p * 2 := by
  refine (peak_lower ρ φ χ hp hc _).trans (Nat.mul_le_mul_left p (Finset.sup_le ?_))
  intro a _
  have he : block ρ φ χ (residual ρ P) a =
      if a = 0 then 0 else block ρ φ χ P a := by
    ext x j
    have hr : (p : E) = 1 := by simpa using congrArg φ (odd_cast hp)
    simp only [block, of_apply, residual, trivial_constant, map_sub, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hs : ∑ g, χ (a*g) = if a = 0 then (1 : E) else 0 := by
      simp_rw [mul_comm a]
      rw [AddChar.sum_mulShift a hc]
      simp [ZMod.card, hr]
    rw [hs]
    by_cases ha : a = 0
    · simp [ha,trivialPart,map_sum]
    · simp [ha]
  rw [he]
  split
  · simp
  · exact h _ ‹_›

theorem padded {I J : Type} [Fintype J] (M : Matrix I J Bit) (h : M.rank ≤ r) :
    ∃ (U : I → Fin r → Bit) (V : Fin r → J → Bit), ∀ i j, M i j = ∑ a, U i a * V a j := by
  classical
  obtain ⟨U,V,e⟩ := rank_factor M
  let s := Fin.castLEEmb h
  refine ⟨fun i => Function.extend s (fun a => U i a) 0, Function.extend s (fun a j => V a j) 0, fun i j => ?_⟩
  have h0 : M i j = ∑ a, U i a * V a j := congrFun (congrFun e i) j
  refine h0.trans (Fintype.sum_of_injective s s.injective _ _ ?_ ?_)
  · intro a ha
    dsimp only
    rw [Function.extend_apply' _ _ _ ha]
    simp
  · intro a
    dsimp only
    rw [s.injective.extend_apply, s.injective.extend_apply]

section Basis
variable [Fact p.Prime] (gen : IsPrimitiveRoot (2 : ZMod p) (p-1))

abbrev Sample (p : ℕ) := {x : Input p // Normal x}

def weights (gen : IsPrimitiveRoot (2 : ZMod p) (p-1)) (x : Sample p) :
    Matrix (ZMod p) (Fin p) Bit :=
  LinearMap.toMatrix' (LinearEquiv.ofBijective _ (rotations_bijective gen x.val x.property)).symm.toLinearMap

theorem interpolate (x : Sample p) (y : Input p) (k : Fin p) :
    ∑ g, (weights gen x *ᵥ y) g * turn (regular p) g x.val k = y k := by
  let e := LinearEquiv.ofBijective _ (rotations_bijective gen x.val x.property)
  have h : rotations x.val *ᵥ (weights gen x *ᵥ y) = y := by
    rw [weights,LinearMap.toMatrix'_mulVec]
    exact e.apply_symm_apply y
  rw [← congrFun h k, mulVec_apply, dotProduct_comm]
  rfl

theorem mass (x y : Sample p) : ∑ g, (weights gen x *ᵥ y.val) g = 1 := by
  have e := y.property.1
  calc
    _ = ∑ g, (weights gen x *ᵥ y.val) g * ∑ k, turn (regular p) g x.val k := by
      apply Finset.sum_congr rfl
      intro g _
      have he : ∑ k, turn (regular p) g x.val k = 1 :=
        (Equiv.sum_comp ((regular p) (Multiplicative.ofAdd g)).symm x.val).trans x.property.1
      rw [he,mul_one]
    _ = _ := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; simpa only [interpolate] using e

theorem cardinal_weights (x : Sample p) :
    weights gen x *ᵥ x.val = Pi.single 0 1 := by
  apply (rotations_bijective gen x.val x.property).1
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_single_one]
  funext k
  rw [mulVec_apply, dotProduct_comm]
  exact (interpolate gen x x.val k).trans (congrFun (turn_zero (regular p) x.val).symm k)

theorem weighted_kw {P : Kernel p} {f : Input p → Bit} (hf : Preserves (regular p) f)
    (h : P ∈ MKW f) (x y : Sample p) :
    (∑ g, (weights gen x *ᵥ y.val) g *
      ∑ k, (turn (regular p) g x.val k + y.val k) *
        residual (regular p) P k (turn (regular p) g x.val) y.val) = f x.val + f y.val := by
  let w := weights gen x *ᵥ y.val
  have cancel : (∑ g, w g * ∑ k, (turn (regular p) g x.val k + y.val k) *
      trivialPart (regular p) P k x.val y.val) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    simp only [← mul_assoc, ← Finset.sum_mul, mul_add, Finset.sum_add_distrib,
      w, interpolate, mass, one_mul, CharTwo.add_self_eq_zero, zero_mul]
  simp only [residual, trivial_constant, mul_sub, Finset.sum_sub_distrib, h _ _,
    show ∀ g, f (turn (regular p) g x.val) = f x.val from fun g => hf _ _]
  rw [cancel, sub_zero, ← Finset.sum_mul, mass, one_mul]

end Basis
end RhoFloor.Track68
