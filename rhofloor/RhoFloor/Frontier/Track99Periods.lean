module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section
open Finset Module
namespace RhoFloor.Track99

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Work in intrinsic coordinates on W. Each translated restriction has its own periods. -/
def periods (f : V → ZMod 2) : Submodule (ZMod 2) V where
  carrier := {v | ∀ x, f (x + v) = f x}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw x
    rw [← add_assoc, hw, hv]
  smul_mem' := by
    intro c v hv
    have hc : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hc c with rfl | rfl
    · simp
    · simpa using (show ∀ x, f (x + v) = f x from hv)

variable {E F : Type} [AddCommGroup E] [Module (ZMod 2) E]
  [AddCommGroup F] [Module (ZMod 2) F]

theorem full_lookup (f : V → ZMod 2) (A : V →ₗ[ZMod 2] E) :
    (∃ table : E → ZMod 2, ∀ x, table (A x) = f x) ↔ LinearMap.ker A ≤ periods f := by
  classical
  constructor
  · rintro ⟨g, h⟩ v hv x
    rw [← h, ← h x, map_add, LinearMap.mem_ker.mp hv, add_zero]
  · intro h
    refine ⟨fun y => if p : ∃ z, A z = y then f p.choose else 0, fun x => ?_⟩
    have p : ∃ z, A z = A x := ⟨x, rfl⟩
    simp only [dite_eq_left p]
    have hv : p.choose - x ∈ LinearMap.ker A := by
      rw [LinearMap.mem_ker, map_sub, p.choose_spec, sub_self]
    simpa using h hv x

variable [FiniteDimensional (ZMod 2) V]

/-- The intersection is written inside U, by pulling the periods back along inclusion. -/
theorem stacked_rank (f g : V → ZMod 2) (U : Submodule (ZMod 2) V)
    (A : V →ₗ[ZMod 2] E) (B : V →ₗ[ZMod 2] F)
    (ha : ∃ t : E → ZMod 2, ∀ x, t (A x) = f x)
    (hb : ∃ t : F → ZMod 2, ∀ x, t (B x) = g x) :
    let P := periods f
    let Q := periods g
    let best := finrank (ZMod 2) U - finrank (ZMod 2) ((P ⊓ Q).comap U.subtype)
    best ≤ finrank (ZMod 2) ((A.prod B).domRestrict U).range ∧
    finrank (ZMod 2) ((P.mkQ.prod Q.mkQ).domRestrict U).range = best ∧
    (∃ t : (V ⧸ P) → ZMod 2, ∀ x, t (P.mkQ x) = f x) ∧ (∃ t : (V ⧸ Q) → ZMod 2, ∀ x, t (Q.mkQ x) = g x) := by
  dsimp only
  have h := ((A.prod B).domRestrict U).finrank_range_add_finrank_ker
  have k := (((periods f).mkQ.prod (periods g).mkQ).domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict, LinearMap.ker_prod] at h
  rw [LinearMap.ker_domRestrict, LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ] at k
  have le := Submodule.finrank_mono (Submodule.comap_mono (f := U.subtype)
    (inf_le_inf ((full_lookup f A).mp ha) ((full_lookup g B).mp hb)))
  exact ⟨by omega, by omega, (full_lookup _ _).mpr (by simp), (full_lookup _ _).mpr (by simp)⟩

/-- All raw input masks, with the last coordinate reserved for the output.
The decoder can reuse the previous products without reading the input again. -/
theorem common_kernel (s : ℕ) (A : V →ₗ[ZMod 2] (Fin (2*s+1) → ZMod 2))
    (decode : (Fin (2*s+1) → ZMod 2) → ZMod 2) :
    finrank (ZMod 2) V - 2*s - 1 ≤ finrank (ZMod 2) (LinearMap.ker A) ∧
    LinearMap.ker A ≤ periods (decode ∘ A) ∧
    ∀ d : V, LinearMap.ker A ≤ periods (fun x => decode (A (x+d)) + decode (A x)) := by
  have h := A.finrank_range_add_finrank_ker
  have k := Submodule.finrank_le (LinearMap.range A)
  rw [finrank_pi, Fintype.card_fin] at k
  refine ⟨by omega, (full_lookup _ _).mp ⟨decode, fun _ => rfl⟩, ?_⟩
  intro d v hv x
  simp [map_add, LinearMap.mem_ker.mp hv]

theorem rank_subadditive [FiniteDimensional (ZMod 2) E]
    (A B : V →ₗ[ZMod 2] E) :
    finrank (ZMod 2) (LinearMap.range (A - B)) ≤
      finrank (ZMod 2) A.range + finrank (ZMod 2) B.range := by
  have h : LinearMap.range (A - B) ≤ A.range ⊔ B.range := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right ⟨x, rfl⟩)
  have l := Submodule.finrank_mono h
  have m := Submodule.finrank_sup_add_finrank_inf_eq A.range B.range
  omega

theorem low_rank_coset [FiniteDimensional (ZMod 2) E] (t : ℕ)
    (L : F →ₗ[ZMod 2] (V →ₗ[ZMod 2] E)) (W : Submodule (ZMod 2) F)
    (large : ∀ z ∈ W, z ≠ 0 → 2*t ≤ finrank (ZMod 2) (L z).range)
    (x y : F) (same : x - y ∈ W)
    (hx : finrank (ZMod 2) (L x).range < t) (hy : finrank (ZMod 2) (L y).range < t) :
    x = y := by
  by_contra h
  have hit := large _ same (sub_ne_zero.mpr h)
  rw [map_sub] at hit
  have bound := rank_subadditive (L x) (L y)
  omega

omit [AddCommGroup V] [Module (ZMod 2) V] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) V] in
/-- Undo a triangular block after the previous blocks have already been recovered. -/
theorem triangular_inverse (prev : V ≃ V) (mix : V → E) :
    Function.Bijective (fun x : V × E => (prev x.1, x.2 + mix (prev x.1))) := by
  let inv := fun y : V × E => (prev.symm y.1, y.2 - mix y.1)
  exact Function.bijective_iff_has_inverse.mpr ⟨inv, by intro x; simp [inv],
    by intro y; simp [inv]⟩

omit [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] in
theorem designated_edge (f : V → ZMod 2) (x : V) :
    (1 : ZMod 2) * f x + 0 * f x = f x := by simp

omit [FiniteDimensional (ZMod 2) V] in
theorem tilted_period (f : V → ZMod 2) (d : V) (b : ZMod 2)
    (h : ∀ x t, (t + b) * f (x + d) = t * f x) :
    (b = 0 ∧ d ∈ periods f) ∨ (b = 1 ∧ ∀ x, f x = 0) := by
  have hc : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hc b with rfl | rfl
  · exact Or.inl ⟨rfl, fun x => by simpa using h x 1⟩
  · exact Or.inr ⟨rfl, fun x => by simpa [show (1:ZMod 2)+1 = 0 by decide] using (h x 1).symm⟩

theorem period_examples :
    periods (fun x : ZMod 2 => x) = ⊥ ∧
    periods (fun _ : ZMod 2 => 1) = ⊤ ∧
    (∃ t : ZMod 2 → ZMod 2, ∀ x, t ((LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) x) = x) ∧
    (∀ x t : ZMod 2, (t + 0) * (x + 0) = t * x) := by
  refine ⟨eq_bot_iff.mpr ?_, top_unique ?_, ⟨id, fun _ => rfl⟩, by simp⟩
  · intro v hv
    simpa using hv 0
  · exact fun _ _ _ => rfl

end RhoFloor.Track99
