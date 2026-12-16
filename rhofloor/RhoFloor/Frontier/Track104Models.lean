module
public import RhoFloor.Frontier.Track104Circuits
public import RhoFloor.Frontier.Track104Optimal

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

-- A fully populated translated fiber model at the first integral ratio.
-- Full coordinate evaluation supplies the interpolation hypotheses here.
theorem fiber_model (shift : Fin 32 → Byte) (off dp y : Table (Fin 32))
    (e : Row (Fin 32) → Fin 8 → Post) :
    ∃ (u : Fin 32 → Byte) (w : Table (Fin 32)) (z : Row (Fin 32) → Fin 8 → Post),
      (∀ x : Row (Fin 32), ∀ i, checks ((u+shift) x.1) x.2
        ((w+off) x i) ((y+translation dp e+dp) x i) (z x i) = e x i) ∧
      readout (y+translation dp e+dp) z = y := by
  apply compiled_cover (ρ := 1) (by simp) (LinearMap.id (R := Bit)) _
    (LinearMap.id (R := Bit)) _ shift off dp _ _ _
  · unfold distance; simp
  · exact fun _ _ b => ⟨b,fun _ _ => rfl⟩
  · exact fun _ _ b => ⟨b,fun _ _ => rfl⟩

theorem rr_model (I : Type) [Fintype I] [Nonempty I] :
    let C : (I → Byte) →ₗ[Bit] I → Byte := LinearMap.id
    let a := Fintype.card I-1
    finrank Bit (I → Byte) = 8*(a+1-0) ∧ Fill C (Fintype.card I) := by
  intro C a
  constructor
  · rw [Module.finrank_pi_fintype]
    have h := Fintype.card_pos (α := I)
    simp [Byte,Bits,a,Nat.sub_add_cancel h,mul_comm]
  exact fun _ _ b => ⟨b,fun _ _ => rfl⟩

theorem shifted_control_example :
    checkGate true 1 (1+1) 0 = 0 ∧
    (0+((1:Bit)+1)*((1:Bit)+1) = 0) ∧ (0+((1:Bit)+1)*((1:Bit)+1)+1 ≠ 0) := by
  unfold checkGate; decide

theorem positive_stretch_model :
    let G := fun x : Bits 2 => fun i : Fin 3 =>
      if i = 0 then x 0*(1-x 1) else if i = 1 then (1-x 0)*x 1 else x 0*x 1
    (∀ y : Bits 3, weight y ≤ 1 → ∃ x, G x = y) ∧
      ¬ Function.Surjective G := by
  intro G
  have showRows (x y : Bit) (v : Bits 3)
      (a : v 0 = x*(1-y)) (b : v 1 = (1-x)*y) (c : v 2 = x*y) : ∃ w, G w = v := by
    refine ⟨![x,y],?_⟩
    funext i
    fin_cases i <;> simp [G,a,b,c]
  constructor
  · intro v h
    have ball (i j : Fin 3) (ne : i ≠ j) (x : v i ≠ 0) : v j = 0 := by
      by_contra z
      have bad : #({i,j} : Finset (Fin 3)) ≤ weight v :=
        card_le_card (by simp [subset_iff,x,z])
      rw [card_pair ne] at bad
      omega
    have bit : ∀ w : Bit, w ≠ 0 → w = 1 := by decide
    by_cases a : v 0 = 0
    · by_cases b : v 1 = 0
      · by_cases c : v 2 = 0
        · apply showRows 0 0 <;> simp [a,b,c]
        · apply showRows 1 1 <;> simp [a,b,bit _ c]
      apply showRows 0 1 <;> simp [a,bit _ b,ball 1 2 (by decide) b]
    apply showRows 1 0 <;> simp [bit _ a,ball 0 1 (by decide) a,ball 0 2 (by decide) a]
  · intro s
    have h := Fintype.card_le_of_surjective _ s
    rw [bits_card,bits_card] at h
    omega

end RhoFloor.Track104
