module

public import RhoFloor.Frontier.Track70Fourier

@[expose] public section

namespace RhoFloor.Track70
noncomputable section
open Module Finset Track58

variable {V : Type} [AddCommGroup V] [Module Bit V]

variable (H : V ≃ₗ[Bit] D V) (J : V →ₗ[Bit] V) (f : BoolFn V)

/-- H identifies positions with frequencies. J is the polar operator relative to H. -/
def PolarLaw : Prop := ∀ x y, f (x+y) = f x + f y + f 0 + H (J x) y

variable [Fintype V]

def gauss (x : V) := avg fun y => phase (f y + H x y)

/-- Entries of D H D H, absorbing the two square roots into the Walsh mean. -/
def floquet : Matrix V V ℚ := Matrix.of fun x y => phase (f x) * gauss H f (x+y)

variable {H J f}

theorem floquet_kernel (hs : ∀ x y, H x y = H y x) (f : BoolFn V) (x y : V) :
    floquet H f x y = (∑ z, phase (f x) * phase (H x z) * phase (f z) * phase (H z y)) /
      Fintype.card V := by
  simp only [floquet,Matrix.of_apply,gauss,avg,← mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro z _
  rw [map_add,LinearMap.add_apply,hs y z,phase_add,phase_add]
  ring

theorem quadratic_gauss (h : PolarLaw H J f) (hi : Function.Involutive J) (x : V) :
    gauss H f x = corr f * phase (f (J x) + f 0) := by
  have he (y : V) : f y + H x y = f (y+J x) + (f (J x) + f 0) := by
    rw [add_comm y,h,hi x]
    abel_nf
    simp [two_smul]
  simp only [gauss,he,phase_add,avg_mul]
  rw [shift_mean (J x) (fun z => phase (f z))]
  rfl

theorem bent_norm (h : PolarLaw H J f) (hi : Function.Involutive J) :
    Fintype.card V * corr f ^ 2 = 1 := by
  have hp := parseval (fun x => phase (f x))
  rw [← Equiv.sum_comp H.toEquiv (fun b => walsh (fun x => phase (f x)) b ^ 2)] at hp
  have hg (x : V) : walsh (fun y => phase (f y)) (H.toEquiv x) = gauss H f x := by
    simp only [walsh,gauss,phase_add,LinearEquiv.coe_toEquiv]
  simpa only [hg,quadratic_gauss h hi,mul_pow,sign_sq,mul_one,sum_const,card_univ,
    nsmul_eq_mul,avg_const] using hp

theorem uniform_walsh (h : PolarLaw H J f) (hi : Function.Involutive J) (x : V) :
    Fintype.card V * gauss H f x ^ 2 = 1 := by
  rw [quadratic_gauss h hi,mul_pow,sign_sq,mul_one,bent_norm h hi]

omit [Fintype V] in
theorem polar_shift (hs : ∀ x y, H x y = H y x) (h : PolarLaw H J f)
    (hi : Function.Involutive J) (x y : V) :
    f (J (x+y)) = f (J x) + f (J y) + f 0 + H (J x) y := by
  have hb : H (J x) y = H (J y) x := by
    have he := h x y
    rw [add_comm x,h y x,add_comm (f y)] at he
    exact add_left_cancel he.symm
  rw [map_add,h,hi x,hs x,hb]

def exponent (J : V →ₗ[Bit] V) (f : BoolFn V) (x y : V) := f x + (f (J (x+y)) + f 0)

theorem entry (h : PolarLaw H J f) (hi : Function.Involutive J) (x y : V) :
    floquet H f x y = corr f * phase (exponent J f x y) := by
  rw [floquet,Matrix.of_apply,quadratic_gauss h hi,exponent,phase_add (f x)]
  ring

omit [Fintype V] in
theorem exponent_sum (hs : ∀ x y, H x y = H y x) (h : PolarLaw H J f)
    (hi : Function.Involutive J) (x y z : V) :
    exponent J f x y + exponent J f y z = exponent J f z x + f (y+(z+x)) := by
  unfold exponent
  rw [add_comm x y,polar_shift hs h hi y x,polar_shift hs h hi y z,
    polar_shift hs h hi z x,h y (z+x),h z x,map_add]
  abel_nf
  simp [two_smul]

theorem floquet_square [DecidableEq V] (hs : ∀ x y, H x y = H y x) (h : PolarLaw H J f)
    (hi : Function.Involutive J) : floquet H f ^ 2 = (floquet H f).transpose := by
  ext x z
  rw [sq,Matrix.mul_apply,Matrix.transpose_apply]
  have ht (y : V) : floquet H f x y * floquet H f y z =
      corr f ^ 2 * phase (exponent J f z x) * phase (f (y+(z+x))) := by
    rw [entry h hi,entry h hi,mul_mul_mul_comm,← phase_add,exponent_sum hs h hi,phase_add]
    ring
  have he : ∑ y, phase (f (y+(z+x))) = Fintype.card V * corr f := by
    rw [show ∑ y, phase (f (y+(z+x))) = ∑ y, phase (f y) from
      Equiv.sum_comp (Equiv.addRight (z+x)) (fun y => phase (f y))]
    rw [corr,avg,mul_div_cancel₀ _ (by positivity)]
  simp only [ht,← mul_sum,he]
  rw [entry h hi]
  linear_combination (corr f * phase (exponent J f z x)) * bent_norm h hi

theorem gauss_inv (H : V ≃ₗ[Bit] D V) (f : BoolFn V) (v x : V) :
    ∑ y, gauss H f (y+x) * phase (H y v) = phase (f v) * phase (H x v) := by
  have he := fourier_inv (fun y => phase (f y)) v
  rw [← Equiv.sum_comp H.toEquiv] at he
  have hg (z : V) : walsh (fun y => phase (f y)) (H z) = gauss H f z := by
    simp only [walsh,gauss,phase_add]
  simp only [hg,LinearEquiv.coe_toEquiv] at he
  rw [← he,sum_mul,← Equiv.sum_comp (Equiv.addRight x) (fun y => gauss H f (y+x) * phase (H y v))]
  simp only [Equiv.coe_addRight,cancel₂,map_add,LinearMap.add_apply,phase_add,mul_assoc]

theorem gauss_orth (H : V ≃ₗ[Bit] D V) (f : BoolFn V) (x z : V) :
    ∑ y, gauss H f (y+x) * gauss H f (y+z) = avg fun t => phase (H (x+z) t) := by
  have he (y : V) : gauss H f (y+x) * gauss H f (y+z) =
      avg fun t => (gauss H f (y+x) * phase (H y t)) * phase (f t + H z t) := by
    conv_lhs => rhs; rw [gauss]
    rw [← mean_left]
    apply congrArg avg
    funext t
    rw [map_add,LinearMap.add_apply,phase_add,phase_add,phase_add]
    ring
  simp only [he,← mean_sum,← sum_mul,gauss_inv]
  apply congrArg avg
  funext t
  rw [map_add,LinearMap.add_apply,phase_add,phase_add,mul_mul_mul_comm,sign_mul,one_mul]

theorem floquet_isometry [DecidableEq V] (H : V ≃ₗ[Bit] D V) (f : BoolFn V) :
    (floquet H f).transpose * floquet H f = 1 := by
  ext x z
  rw [Matrix.mul_apply,Matrix.one_apply]
  have he (y : V) : floquet H f y x * floquet H f y z =
      gauss H f (y+x) * gauss H f (y+z) := by
    simp only [floquet,Matrix.of_apply]
    rw [mul_mul_mul_comm,sign_mul,one_mul]
  simp only [Matrix.transpose_apply,he,gauss_orth]
  have hh : (∀ t, H (x+z) t = 0) ↔ x = z := by
    constructor
    · intro hz
      have h := H.injective (show H (x+z) = H 0 by rw [map_zero]; exact LinearMap.ext hz)
      simpa only [cancel₂,zero_add] using congrArg (· + z) h
    · rintro rfl t
      rw [ZModModule.add_self,map_zero,LinearMap.zero_apply]
  rw [char_avg (u := fun t => H (x+z) t) (map_add _)]
  simp only [hh]

theorem floquet_cube [DecidableEq V] (hs : ∀ x y, H x y = H y x)
    (h : PolarLaw H J f) (hi : Function.Involutive J) : floquet H f ^ 3 = 1 := by
  rw [pow_succ,floquet_square hs h hi,floquet_isometry H f]

end
end RhoFloor.Track70
