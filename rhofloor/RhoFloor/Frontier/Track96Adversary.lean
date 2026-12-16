module

public import RhoFloor.Frontier.Track96Matching

@[expose] public section
namespace RhoFloor.Track96

open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] [AddCommGroup I] {k : ℕ}

/-- Kernel coordinates on the free sources and the k free bits of every shift. -/
def coordinate (e : I ≃ ↥(labels k)) (w : Wire I)
    (v : (Source I → Bit) × (I → Fin k → Bit)) : Bit :=
  w.elim (fun i => v.1 i) (fun p => mask (e p.1).val (v.2 (shift p)))

omit [Fintype I] [DecidableEq I] [AddCommGroup I] in
private theorem nontrivial (e : I ≃ ↥(labels k)) (i : I) :
    mask (e i).val ≠ 0 := by
  intro h
  exact (mem_erase.mp (e i).property).1 (mask_injective (h.trans (by ext; simp [mask])))

omit [Fintype I] in
theorem coordinate_injective (e : I ≃ ↥(labels k)) :
    Function.Injective (coordinate e) ∧ ∀ w, coordinate e w ≠ 0 := by
  have test (i : Source I) : coordinate e (.inl i) (Pi.single i 1,0) = 1 := by simp [coordinate]
  have pin (p : Pin I) : coordinate e (.inr p) ≠ 0 := by
    intro h
    apply nontrivial e p.1
    exact funext (fun x => congrFun h (0,fun _ => x))
  constructor
  · rintro (i|p) (j|q) h
    · by_contra ne
      have hij : j ≠ i := by rintro rfl; contradiction
      simpa [coordinate,hij] using congrFun h (Pi.single i 1,0)
    · simpa [coordinate,mask] using congrFun h (Pi.single i 1,0)
    · simpa [coordinate,mask] using congrFun h (Pi.single j 1,0)
    have ha : p.1 = q.1 := e.injective (Subtype.ext (mask_injective
      (funext (fun x => congrFun h (0,fun _ => x)))))
    have he : shift p = shift q := by
      by_contra hn
      apply nontrivial e p.1
      funext x
      simpa [coordinate,Ne.symm hn,mask] using congrFun h (0,Pi.single (shift p) x)
    unfold shift at he
    rw [ha] at he
    exact congrArg Sum.inr (Prod.ext ha (sub_left_inj.mp he))
  rintro (i|p)
  · intro h
    have eq := test i
    rw [h] at eq
    exact zero_ne_one eq
  exact pin p

open scoped Classical in
theorem effective_matching (e : I ≃ ↥(labels k)) :
    (univ.image (coordinate e)).card = Fintype.card I ^ 2+2*Fintype.card I := by
  classical
  rw [card_image_of_injective _ (coordinate_injective e).1]
  simp only [card_univ,Wire,Source,Pin,Fintype.card_sum,Fintype.card_prod]
  ring

def normalize (σ : Pin I → ℝ) (τ : Signs I) (s : Finset (Pin I)) := τ s * ∏ p ∈ s, σ p

theorem all_targets (e : I ≃ ↥(labels k)) (σ : Pin I → ℝ) (τ : Signs I)
    (hσ : ∀ p, σ p ^ 2 = 1) (hτ : ∀ s, τ s ^ 2 = 1) :
    let Y := normalize σ τ
    let M := moment (codes e) Y
    (∀ a b c, Line (codes e) a b c → ∀ w,
      M (.inr a) (.inr b) w = Y {a,b,c}*pair (.inr c) w) ∧
    (∀ p u v w, onGate p u → onGate p v → M u v w = base u v w) ∧
    (∀ u v w x y z, x^2 = 1 → y^2 = 1 → z^2 = 1 →
      0 ≤ fourier u v w x y z (M u v w)/8) ∧
    (∀ u v w, M u v w = M v w u ∧ M u v w = M v u w) ∧
    (∀ u w, M u u w = mean w) ∧
    (∀ (c : ℝ) (a b : I → ℝ) (v : Pin I → ℝ), c ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 ∨ v ≠ 0 →
      0 < avg (fun x => affineWire c a b v x ^ 2)) := by
  intro Y M
  have hs (s) : Y s ^ 2 = 1 := by simp [Y,normalize,mul_pow,← prod_pow,hσ,hτ]
  have inj := code_injective e
  exact ⟨fun _ _ _ h => xor_multiple inj h Y,product_multiple _ Y,
    triple_law inj Y hs,symmetric_moment inj Y,boolean_multiple _ Y,positive_gram⟩
