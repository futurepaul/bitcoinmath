module

public import RhoFloor.Frontier.Track68Residual

/-! Encode a low nontrivial rank witness by one small binary matrix.
This also gives a counting test for the proposed decoupling bound. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68
open Matrix

variable {p r : ℕ} [NeZero p]

abbrev Index (p r : ℕ) := Option (ZMod p × Fin p × Fin p × Fin r × Bool)
abbrev Code (p r : ℕ) := Matrix (Index p r) (Index p r) Bit

def mask (y : Input p) (z : Fin r → Fin p → Bit) : Index p r → Bit
  | none => 1
  | some (_,l,k,a,b) => y l * z a k * (if b then 1 else y k)

def Checks (B : Code p r) (y : Input p) :=
  ∃ z : Fin r → Fin p → Bit, B *ᵥ mask y z = 0

theorem kernel_code {I J : Type} [Fintype I] [DecidableEq I] (A : Matrix J I Bit) :
    ∃ B : Matrix I I Bit, ∀ v, B *ᵥ v = 0 ↔ A *ᵥ v = 0 := by
  obtain ⟨W,hW⟩ := A.mulVecLin.ker.exists_isCompl
  let g := W.projection A.mulVecLin.ker hW.symm
  refine ⟨LinearMap.toMatrix' g,fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, ← LinearMap.mem_ker, show g.ker = _ from
    Submodule.ker_projection hW.symm, LinearMap.mem_ker, mulVecLin_apply]

variable [Fact p.Prime] (gen : IsPrimitiveRoot (2 : ZMod p) (p-1))

def table (gen : IsPrimitiveRoot (2 : ZMod p) (p-1)) (f : Input p → Bit)
    (U : Input p → Fin r → Bit) : Matrix (Sample p) (Index p r) Bit :=
  of fun x i => match i with
  | none => f x.val
  | some (g,l,k,a,b) => weights gen x g l * U (turn (regular p) g x.val) a *
    (if b then turn (regular p) g x.val k else 1)

theorem test_expand (f : Input p → Bit) (U : Input p → Fin r → Bit)
    (x : Sample p) (y : Input p) (z : Fin r → Fin p → Bit) :
    (table gen f U *ᵥ mask y z) x =
    f x.val + ∑ g, (weights gen x *ᵥ y) g *
      ∑ k, (turn (regular p) g x.val k + y k) *
        ∑ a, U (turn (regular p) g x.val) a * z a k := by
  rw [mulVec_apply, dotProduct, Fintype.sum_option]
  simp only [row, table, of_apply, mask, mul_one, Fintype.sum_prod_type, Fintype.sum_bool,
    ite_true, Bool.false_eq_true, ite_false]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [mulVec_apply, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [row]
  ring

theorem self_test (f : Input p → Bit) (U : Input p → Fin r → Bit)
    (x : Sample p) (z : Fin r → Fin p → Bit) :
    (table gen f U *ᵥ mask x.val z) x = f x.val := by
  rw [test_expand, cardinal_weights]
  simp [Pi.single_apply, ite_mul, CharTwo.add_self_eq_zero]

include gen in
theorem compress {f : Input p → Bit} (hf : Preserves (regular p) f)
    {P : Kernel p} (h : P ∈ MKW f) (hr : (stack (residual (regular p) P)).rank ≤ r) :
    ∃ B : Code p r, ∀ y : Sample p, Checks B y.val ↔ f y.val = 0 := by
  obtain ⟨U,V,eq⟩ := padded _ hr
  obtain ⟨B,hB⟩ := kernel_code (table gen f U)
  refine ⟨B,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨z,hz⟩
    exact (self_test gen f U y z).symm.trans (congrFun ((hB _).mp hz) y)
  · intro hy
    refine ⟨fun a k => V a (k,y.val), (hB _).mpr ?_⟩
    funext x
    rw [test_expand]
    have e := weighted_kw gen hf h x y
    have hv : ∀ u k, residual (regular p) P k u y.val = ∑ a, U u a * V a (k,y.val) :=
      fun u k => eq u (k,y.val)
    simp only [hv, hy, add_zero] at e
    rw [e,CharTwo.add_self_eq_zero]
    rfl

end RhoFloor.Track68
