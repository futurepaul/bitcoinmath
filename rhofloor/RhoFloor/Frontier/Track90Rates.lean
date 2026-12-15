module

public import RhoFloor.Frontier.Track67Cleanup
public import RhoFloor.Frontier.Track90Shear

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

variable {n r k : ℕ}

abbrev RowIndex (k : ℕ) := Fin (k+1) ⊕ Fin (k-1)

def samples (r : ℕ) (f : Word (Cube n)) : Word (Layer (Fin n) r) :=
  fun i => moment (Mono i.val) f

/-- A field-valued row reader and a filtered expansion of each nonconstant
cheap signal. Only retained entries must agree with the physical samples.
The unfiltered tensor must have a nonzero coordinate. -/
def Realized (F : Equiv.Perm (Cube n)) (r k : ℕ) : Prop :=
  ∃ read : ∀ d : ℕ, (Fin d → RowIndex k) → Word (Layer (Fin n) r) →+ Ext n,
    ∀ f, Cheap (aff (coords F)) k f → f ∉ (1 : Space (Cube n)) →
      ∃ d m : ℕ, 1 ≤ d ∧ d ≤ k+1 ∧
        ∃ (w : Fin m → Fin d → (RowIndex k → Ext n)) (c : Fin m → Ext n)
          (U : Submodule (Ext n) (RowIndex k → Ext n)),
        let proj : RowIndex k → (RowIndex k → Ext n) →ₗ[Ext n] Ext n := fun i => LinearMap.proj i
        Function.Injective (fun x : U => fun i : Fin (k+1) => x.val (.inl i)) ∧
        (∀ t, ∃ P : Finset (Fin d), d + P.card ≤ k+1 ∧ ∀ j ∉ P, w t j ∈ U) ∧
        (∃ p : Fin d → RowIndex k, minorSignal c w (proj ∘ p) ≠ 0) ∧
        ∀ p : Fin d → RowIndex k, Function.Injective p → d + (lateSet p).card ≤ k+1 →
          minorSignal c w (proj ∘ p) = read d p (samples r f)

theorem filtered_detection {F : Equiv.Perm (Cube n)} (h : Realized F r k) :
    Layout.Detects F r k := by
  obtain ⟨read,h⟩ := h
  intro f hf hz
  by_contra hn
  obtain ⟨d,m,_,_,w,c,U,hi,hw,⟨p,hp⟩,hr⟩ := h f hf hn
  have zero : samples r f = 0 := funext fun i => hz _ i.property
  apply hp
  exact weighted_shear c w (fun i => LinearMap.proj i) U (k+1) hi hw
    (fun q hq hd => (hr q hq hd).trans (by rw [zero,map_zero])) p

theorem clean_price (F : Equiv.Perm (Cube n)) (window : r+k+1 < n)
    (h : Realized F r k) : 2*n+k-r-2 ≤ Tclean F := by
  obtain ⟨C,hc,ht⟩ := Tclean_spec F
  exact (moment_bound window (filtered_detection h) C hc).2.trans ht.le

/-- Applies to every family meeting the stated eventual realization
hypothesis. Uniformity and the construction of the realizer are separate. -/
theorem filtered_rate (F : ∀ n, Equiv.Perm (Cube n)) (N₀ : ℕ)
    (realize : ∀ n ≥ N₀, Realized (F n) (73*n/2500) (41*n/400)) :
    ∀ n ≥ max N₀ 3,
      2*n+41*n/400-73*n/2500-2 ≤ Tclean (F n) ∧
      20733*n ≤ 10000*((2*n+41*n/400-73*n/2500-2)+3) := by
  intro n hn
  exact ⟨clean_price _ (by omega) (realize n (by omega)),by omega⟩

theorem full_rates (F : Equiv.Perm (Cube n)) (hn : 3 ≤ n) :
    (Layout.Detects F (16*n/1000) (56*n/1000) → 204*n ≤ 100*(Tclean F+3)) ∧
    (Layout.Detects F (167*n/10000) (61*n/1000) → 20443*n ≤ 10000*(Tclean F+3)) ∧
    (Layout.Detects F (265*n/10000) (88*n/1000) → 20615*n ≤ 10000*(Tclean F+3)) := by
  obtain ⟨C,hc,ht⟩ := Tclean_spec F
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩ <;>
    have := (moment_bound (by omega) h C hc).2 <;> omega

end RhoFloor.Track90
