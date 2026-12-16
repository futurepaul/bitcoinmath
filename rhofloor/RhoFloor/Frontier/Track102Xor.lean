module
public import RhoFloor.Frontier.Track102Walsh

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Module Finset
open scoped BigOperators Classical

variable {V I J : Type} [AddCommGroup V] [Module Bit V] [Fintype V]
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def Fools (Y : J → V) (d : ℕ) (e : ℝ) :=
  ∀ f : V → Bit, Degree d f → |(𝔼 j, χ (f (Y j))) - 𝔼 x, χ (f x)| ≤ e

omit [Nonempty J] [Module Bit V] [Fintype I] [Nonempty I] in
theorem pair_replace (Y : J → V) (d : ℕ) (e : ℝ) (prev : Fools Y d e)
    (f : V → Bit) (hf : Degree (d+1) f) (a b : V) :
    |(𝔼 j, χ (f (Y j+a))*χ (f (Y j+b))) - 𝔼 y, χ (f (y+a))*χ (f (y+b))| ≤ e := by
  rw [degree_step] at hf
  have h := prev _ (degree_shift _ _ (hf (a-b)) b)
  have sub (p q : Bit) : p-q = p+q := by rw [sub_eq_add_neg,CharTwo.neg_eq]
  simpa only [derivBit,add_assoc,show b + (a-b) = a by abel,sub,sign_add] using h

omit [Nonempty J] [Module Bit V] in
theorem pair_average (X : I → V) (Y : J → V) (d : ℕ) (e : ℝ) (prev : Fools Y d e)
    (f : V → Bit) (hf : Degree (d+1) f) {K : Type} [Fintype K] [Nonempty K] (Z : K → V) :
    let g := fun x => χ (f x)
    |(𝔼 j, smooth X g (Y j)*smooth Z g (Y j)) - 𝔼 y, smooth X g y*smooth Z g y| ≤ e := by
  intro g
  have swap {A : Type} [Fintype A] (W : A → V) :
      (𝔼 y, smooth X g (W y)*smooth Z g (W y)) =
      𝔼 i, 𝔼 k, 𝔼 y, g (W y + X i)*g (W y + Z k) := by
    simp only [smooth,expect_mul_expect]
    rw [expect_comm]
    exact expect_congr rfl (fun _ _ => expect_comm ..)
  rw [swap Y,show (𝔼 y, smooth X g y*smooth Z g y) = _ from swap id,← expect_sub_distrib]
  apply (abs_expect_le ..).trans
  apply expect_le univ_nonempty
  intro i _
  rw [← expect_sub_distrib]
  exact (abs_expect_le ..).trans (expect_le univ_nonempty (fun k _ =>
    pair_replace Y d e prev f hf (X i) (Z k)))

omit [Module Bit V] in
theorem smooth_mean (X : I → V) (g : V → ℝ) : (𝔼 x, smooth X g x) = 𝔼 x, g x := by
  unfold smooth
  rw [expect_comm]
  have h (i : I) : (𝔼 x, g (x+X i)) = 𝔼 x, g x :=
    Fintype.expect_equiv (Equiv.addRight (X i)) _ _ (fun _ => rfl)
  simp only [h,Fintype.expect_const]

theorem jensen_step [Fintype (Dual Bit V)] (X : I → V) (Y : J → V)
    (β e : ℝ) (bias : Bias X β) (d : ℕ) (prev : Fools Y d e)
    (f : V → Bit) (hf : Degree (d+1) f) :
    ((𝔼 j, 𝔼 i, χ (f (Y j+X i))) - 𝔼 y, χ (f y))^2 ≤ β^2 + 3*e := by
  let g := fun x => χ (f x)
  have flat (y : V) : smooth id g y = 𝔼 x, g x :=
    Fintype.expect_equiv (Equiv.addLeft y) _ _ (fun _ => rfl)
  have s := smooth_square X β bias g (fun x => (sign_unit _).2)
  have j := expect_mul_sq_le_sq_mul_sq univ (fun j => smooth X g (Y j)) (fun _ => (1:ℝ))
  simp only [one_pow,mul_one,Fintype.expect_const] at j
  have u := pair_average X Y d e prev f hf X
  have v := pair_average X Y d e prev f hf (id : V → V)
  change |(𝔼 j, smooth X g (Y j)*smooth X g (Y j)) - 𝔼 y, smooth X g y*smooth X g y| ≤ e at u
  change |(𝔼 j, smooth X g (Y j)*smooth id g (Y j)) - 𝔼 y, smooth X g y*smooth id g y| ≤ e at v
  simp only [flat,← expect_mul,smooth_mean,abs_le] at v
  simp only [← sq,abs_le] at u
  change ((𝔼 j, smooth X g (Y j)) - 𝔼 y, g y)^2 ≤ _
  nlinarith

theorem linear_fooling (X : I → V) (β : ℝ) (pos : 0 ≤ β) (bias : Bias X β) :
    Fools X 1 β := by
  intro f hf
  simp only [degree_base,degree_step,derivBit] at hf
  let a : Dual Bit V :=
    { toFun := fun x => f x - f 0
      map_add' := by
        intro x y
        have h := hf y x 0
        rw [zero_add] at h
        linear_combination h
      map_smul' := by
        intro c x
        rcases (by decide : ∀ c : Bit, c = 0 ∨ c = 1) c with rfl | rfl <;> simp }
  have h (x : V) : χ (f x) = χ (a x)*χ (f 0) := by rw [← sign_add]; simp [a]
  have unit := (sign_unit (f 0)).1
  generalize χ (f 0) = c at h unit
  by_cases z : a = 0
  · simp only [h,z,LinearMap.zero_apply,Fintype.expect_const,sub_self,abs_zero,pos]
  have zero : (𝔼 x, χ (a x)) = 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    have hh := linear_character a
    rw [ite_eq_right z] at hh
    simp [χ,← Int.cast_sum,hh]
  simp only [h,← expect_mul,zero,zero_mul,sub_zero,abs_mul,unit,mul_one]
  exact bias a z

/-- t is the nonnegative 2^d-th root of the allowed bias. D=d+1 draws. -/
theorem xor_recursion [Fintype (Dual Bit V)] (X : I → V) (d : ℕ) (t : ℝ)
    (pos : 0 ≤ t) (unit : t ≤ 1) (bias : Bias X (t^(2^d : ℕ))) :
    Fools (fun z : Fin (d+1) → I => ∑ i, X (z i)) (d+1) (4*t) := by
  induction d generalizing t with
  | zero =>
    simp only [pow_zero,pow_one] at bias
    intro f hf
    have h := linear_fooling X t pos bias f hf
    have e : (𝔼 z : Fin 1 → I, χ (f (∑ i, X (z i)))) = 𝔼 i, χ (f (X i)) := by
      apply Fintype.expect_equiv (Equiv.funUnique (Fin 1) I)
      intro z
      simp [Equiv.funUnique]
    rw [e]
    linarith
  | succ d ih =>
    have b := bias
    rw [pow_succ,mul_comm _ 2,pow_mul] at b
    have prev := ih (t^2) (sq_nonneg _) (by nlinarith) b
    intro f hf
    let Y := fun z : Fin (d+1) → I => ∑ i, X (z i)
    have step := jensen_step X Y _ _ bias _ prev f hf
    have split : (𝔼 z : Fin (d+1+1) → I, χ (f (∑ i, X (z i)))) =
        𝔼 z, 𝔼 i, χ (f (Y z+X i)) := by
      rw [expect_comm,← expect_product',univ_product_univ]
      symm
      apply Fintype.expect_equiv (Fin.consEquiv (fun _ => I))
      intro z
      simp [Fin.sum_univ_succ,Fin.consEquiv,Y,add_comm]
    rw [split]
    have power : t^(2^(d+1) : ℕ) ≤ t := pow_le_of_le_one pos unit (by positivity)
    have sqle := pow_le_pow_left₀ (by positivity) power 2
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith

end RhoFloor.Track102
