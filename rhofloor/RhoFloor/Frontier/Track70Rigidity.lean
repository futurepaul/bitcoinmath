module

public import RhoFloor.Frontier.Track70Floquet

@[expose] public section

namespace RhoFloor.Track70
noncomputable section
open Module Finset Track58

variable {V : Type} [AddCommGroup V] [Module Bit V]

variable [Fintype V] {H : V ≃ₗ[Bit] D V} {J : V →ₗ[Bit] V} {f : BoolFn V}

theorem gauss_translate (h : PolarLaw H J f) (v b : V) :
    gauss H f (J v + b) = gauss H f b * phase (f v + f 0 + H b v) := by
  have he (y : V) : f y + H (J v+b) y =
      f (y+v) + H b (y+v) + (f v + f 0 + H b v) := by
    rw [add_comm y,h,map_add,map_add,LinearMap.add_apply]
    abel_nf
    simp [two_smul]
  unfold gauss
  simp only [he,phase_add,avg_mul]
  rw [shift_mean v (fun y => phase (f y) * phase (H b y))]

def bridge (H : V ≃ₗ[Bit] D V) (f : BoolFn V) (x z : V) :=
  ∑ y, gauss H f (x+y) * phase (f y) * gauss H f (z+y)

theorem bridge_translate (h : PolarLaw H J f) (v x z : V) :
    bridge H f (J v+x) (J v+z) = bridge H f x z * phase (H (x+z) v) := by
  unfold bridge
  rw [sum_mul]
  apply sum_congr rfl
  intro y _
  have he : phase (f v + f 0 + H (x+y) v) * phase (f v + f 0 + H (z+y) v) =
      phase (H (x+z) v) := by
    rw [← phase_add,add_add_add_comm,twice,zero_add,← LinearMap.add_apply,← map_add,
      add_add_add_comm,ZModModule.add_self,add_zero]
  rw [add_assoc (J v) x,add_assoc (J v) z,gauss_translate h,gauss_translate h,← he]
  ring

theorem bridge_cube [DecidableEq V] {s : ℚ} (hs : floquet H f ^ 3 = s • (1 : Matrix V V ℚ))
    (x z : V) : bridge H f x z = s * gauss H f (x+z) * phase (f x + f z) := by
  have he : floquet H f ^ 2 = s • (floquet H f).transpose := by
    have ht := congrArg ((floquet H f).transpose * ·) hs
    rwa [pow_succ',← mul_assoc,floquet_isometry,one_mul,Matrix.mul_smul,mul_one] at ht
  have ht := congrArg (fun M : Matrix V V ℚ => M x z) he
  change (floquet H f ^ 2) x z = (s • (floquet H f).transpose) x z at ht
  rw [sq,Matrix.mul_apply,Matrix.smul_apply,Matrix.transpose_apply,smul_eq_mul] at ht
  have hu : phase (f x) * bridge H f x z = s * (phase (f z) * gauss H f (x+z)) := by
    rw [bridge,mul_sum]
    simp only [floquet,Matrix.of_apply,add_comm z x,mul_assoc] at ht ⊢
    simp only [add_comm z] at ht ⊢
    exact ht
  rw [← one_mul (bridge H f x z),← sign_mul (f x),mul_assoc,hu,phase_add]
  ring

/-- Shifting both arguments in the middle convolution gives two phase laws.
Their agreement on the nonzero Walsh support determines the square of J. -/
theorem floquet_rigid [DecidableEq V] (hs : ∀ x y, H x y = H y x) (h : PolarLaw H J f)
    (hb : ∀ x, gauss H f x ≠ 0) {s : ℚ} (hn : s ≠ 0)
    (hc : floquet H f ^ 3 = s • (1 : Matrix V V ℚ)) : Function.Involutive J := by
  intro v
  apply H.injective
  apply LinearMap.ext
  intro x
  have ht := bridge_translate h v x 0
  rw [bridge_cube hc,bridge_cube hc,add_zero,add_right_comm (J v) x,ZModModule.add_self,zero_add] at ht
  simp only [add_zero] at ht
  rw [mul_assoc (s * gauss H f x)] at ht
  have he := sign_inj (show phase (f (J v+x) + f (J v)) =
      phase (f x + f 0 + H x v) by
    rw [phase_add (f x + f 0)]
    exact mul_left_cancel₀ (mul_ne_zero hn (hb x)) ht)
  rw [h,hs x v] at he
  exact add_left_cancel (show f x + f 0 + H (J (J v)) x = f x + f 0 + H v x by
    rw [← he]
    abel_nf
    simp [two_smul])

theorem bent_floquet_iff [DecidableEq V] (hs : ∀ x y, H x y = H y x) (h : PolarLaw H J f)
    (hb : ∀ x, Fintype.card V * gauss H f x ^ 2 = 1) :
    (floquet H f ^ 3 = 1 ∨ floquet H f ^ 3 = -1) ↔ Function.Involutive J := by
  have hn (x : V) : gauss H f x ≠ 0 := by
    intro hz
    have hh := hb x
    simp [hz] at hh
  constructor
  · rintro (hc|hc)
    · exact floquet_rigid hs h hn (one_ne_zero : (1:ℚ) ≠ 0) (by simpa using hc)
    · exact floquet_rigid hs h hn (by norm_num : (-1:ℚ) ≠ 0) (by simpa using hc)
  · exact fun hi => Or.inl (floquet_cube hs h hi)

end
end RhoFloor.Track70
