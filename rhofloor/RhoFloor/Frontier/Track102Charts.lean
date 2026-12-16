module
public import RhoFloor.Frontier.Track102Means

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Finset
open scoped BigOperators Classical

variable {V : Type} [AddCommGroup V] [Fintype V]

theorem chart_mean (φ ψ : V ≃ V) (τ : V → V) (δ : V) (P R : V → Bit)
    (H : V → Prop) (b : ℕ) (rank : #{x | H x} * 2^b = Fintype.card V)
    (translation : ∀ z, ψ (τ z) = φ z + δ) :
    (𝔼 y ∈ univ.filter H, χ (P (φ.symm y) + R (ψ.symm (y+δ)))) =
      2^b * 𝔼 z, if H (φ z) then χ (P z + R (τ z)) else 0 := by
  let g := fun y => χ (P (φ.symm y) + R (ψ.symm (y+δ)))
  have changeVar : (∑ z, if H (φ z) then χ (P z + R (τ z)) else 0) =
      ∑ y with H y, g y := by
    rw [sum_filter]
    apply Fintype.sum_equiv φ
    intro z
    simp [g,← translation]
  have nz : (0:ℝ) < (#{x | H x} : ℝ) := by
    exact_mod_cast Nat.pos_of_mul_pos_right (rank.symm ▸ Fintype.card_pos (α := V) :
      0 < #{x | H x} * 2^b)
  rw [Finset.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,changeVar,← rank,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  change (∑ y with H y, g y) / _ = _
  field_simp

theorem chart_round (p q a c B : ℝ) (b : ℕ) (pos : 0 < B)
    (one : |a-p| ≤ 1/(2^b*16*B)) (two : |c-q| ≤ 1/(2^b*16*B)) :
    |2^b*(a-c)-2^b*(p-q)| ≤ 1/(8*B) := by
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^b)]
  have eq : 1/(8*B) = 2^b*(1/(2^b*16*B)+1/(2^b*16*B)) := by field_simp; ring
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_le] at *
  constructor <;> linarith

def shear (z : Bit × Bit × Bit) : Bit × Bit × Bit := (z.1,z.2.1,z.2.2+z.1*z.2.1)

theorem shear_model : Function.Involutive shear ∧
    ∀ u v w a b c : Bit, shear (u+a,v+b,w+c+u*b+v*a+a*b) = shear (u,v,w) + (a,b,c) := by
  constructor
  · rintro ⟨x,y,z⟩
    simp [shear,add_assoc,CharTwo.add_self_eq_zero]
  decide

theorem all_bits_degree (n : ℕ) (cap : ℕ) (h : Degree cap (fun x : Cube n => ∏ i, x i)) :
    n ≤ cap := by
  by_contra! lt
  have even := cube_parity n cap id (by intros; rfl) _ h lt
  rw [sum_eq_single_of_mem 1 (mem_univ _)] at even
  · simp at even
  intro x _ ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact prod_eq_zero (mem_univ i) ((by decide : ∀ b : Bit, b ≠ 1 → b = 0) _ hi)

theorem all_bits_system (n : ℕ) (x : Cube n) :
    (∏ i, x i) = 1 ↔ ∀ i, x i + 1 = 0 := by
  constructor
  · intro h i
    by_cases z : x i = 0
    · have e := prod_eq_zero (s := univ) (f := x) (mem_univ i) z
      exact (zero_ne_one (e.symm.trans h)).elim
    exact (by decide : ∀ b : Bit, b ≠ 0 → b+1 = 0) _ z
  intro h
  exact prod_eq_one (fun i _ => (by decide : ∀ b : Bit, b+1=0 → b=1) _ (h i))

end RhoFloor.Track102
