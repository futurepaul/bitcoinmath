module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace RhoFloor.Track101
open Real Filter Topology Finset

theorem square_identity {I : Type} [Fintype I] (v q d : I → ℝ)
    (hq : ∀ i, 0 < q i) (H : ℝ) :
    ∑ i, (v i-H*q i*d i)^2/q i =
      (∑ i, v i^2/q i)-2*H*(∑ i, v i*d i)+H^2*(∑ i, q i*d i^2) := by
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have := hq i
  field_simp
  ring

theorem saturation {I : Type} [Fintype I] (v q d : I → ℝ)
    (hq : ∀ i, 0 < q i) {H S ε E D : ℝ} (hh : 0 ≤ H)
    (tight : H*(∑ i, q i*d i^2) = S)
    (energy : ∑ i, v i^2/q i ≤ (H+ε)*S+E) (realized : S-D ≤ ∑ i, v i*d i) :
    ∑ i, (v i-H*q i*d i)^2/q i ≤ ε*S+E+2*H*D := by
  rw [square_identity v q d hq H]
  linarith only [energy,mul_le_mul_of_nonneg_left realized hh,congrArg (H*·) tight]

theorem group_width {I : Type} [Fintype I] (group : Finset I) (v w q : I → ℝ)
    (hq : ∀ i, 0 < q i) (mass : ∑ i ∈ group, q i = 4/3) {E : ℝ}
    (hs : ∑ i, (v i-w i)^2/q i ≤ E) :
    (∑ i ∈ group, w i)-√(4/3*E) ≤ ∑ i ∈ group, v i := by
  have bound : ∑ i ∈ group, (v i-w i)^2/q i ≤ E :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ group)
      (fun i _ _ => div_nonneg (sq_nonneg _) (hq i).le)).trans hs
  have h := sum_mul_sq_le_sq_mul_sq group (fun i => √(q i)) (fun i => (w i-v i)/√(q i))
  have a (i) : √(q i)*((w i-v i)/√(q i)) = w i-v i := mul_div_cancel₀ _ (sqrt_pos.mpr (hq i)).ne'
  have b (i) : ((w i-v i)/√(q i))^2 = (v i-w i)^2/q i := by
    rw [div_pow,sq_sqrt (hq i).le,sub_sq_comm]
  simp_rw [a,b,fun i => sq_sqrt (hq i).le,mass,sum_sub_distrib] at h
  have u := sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_left bound (by norm_num)))
  rw [sqrt_sq_eq_abs] at u
  linarith [le_abs_self ((∑ i ∈ group, w i)-(∑ i ∈ group, v i))]

def retention (x y : ℝ) :=
  (30*√(225*x^2+4*y^2)+20*√(169*x^2+9*y^2)+130*√(4*x^2+25*y^2))/710

theorem tight_distances (x y : ℝ) :
    2*(30*(225*x^2+4*y^2)+20*(169*x^2+9*y^2)+130*(4*x^2+25*y^2))/7100 =
    3*x^2+y^2 := by ring

private theorem tangent {x y a b R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < R)
    (h : 4*a+25*b ≤ R^2) :
    2*a*x+5*b*y ≤ √(a*x^2+b*y^2)*R := by
  have u : (2*a*x+5*b*y)^2 ≤ (√(a*x^2+b*y^2)*R)^2 := by
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ a*x^2+b*y^2 by positivity),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (5*x-2*y))]
  exact le_of_sq_le_sq u (by positivity)

theorem uniform_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x+y) :
    0.972947*(x+y) < retention x y ∧
    0.972*(x+y) < retention x y-2*√(0.00000001)*(x+y) := by
  have hn := add_nonneg hx hy
  have t : 0.972947*(x+y) < retention x y := by
    unfold retention
    linarith only [hx,h,
      tangent (x := x) (y := y) (a := 225) (b := 4) (R := 31.623) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      tangent (x := x) (y := y) (a := 169) (b := 9) (R := 30.017) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      tangent (x := x) (y := y) (a := 4) (b := 25) (R := 25.318) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have e : √(0.00000001) ≤ (0.0001:ℝ) := sqrt_le_iff.mpr (by norm_num)
  exact ⟨t,by linarith only [t,h,mul_le_mul_of_nonneg_right e hn]⟩

private theorem bracket {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lo : a^2 ≤ x) (hi : x ≤ b^2) : a ≤ √x ∧ √x ≤ b :=
  ⟨(le_sqrt ha ((sq_nonneg _).trans lo)).mpr lo,sqrt_le_iff.mpr ⟨hb,hi⟩⟩

theorem equal_wires :
    0.97470055 < retention 1 3/4 ∧ retention 1 3/4 < 0.97470056 ∧
    0.9747 < retention 1 3/4-2*√(0.00000000000001) := by
  have a := bracket (a := 16.15549442) (b := 16.15549443) (x := 225*1^2+4*3^2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := bracket (a := 15.81138830) (b := 15.81138831) (x := 169*1^2+9*3^2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := bracket (a := 15.13274595) (b := 15.13274596) (x := 4*1^2+25*3^2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : √(0.00000000000001) ≤ (0.0000001:ℝ) := sqrt_le_iff.mpr (by norm_num)
  unfold retention
  constructor
  · linarith
  constructor <;> linarith

theorem unequal_wires :
    0.973914 < retention 2 5/7 ∧ retention 2 5/7 < 0.973915 ∧ retention 2 5/7 < 0.9747 := by
  have a := bracket (a := 31.622776) (b := 31.622777) (x := 225*2^2+4*5^2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := bracket (a := 30.016662) (b := 30.016663) (x := 169*2^2+9*5^2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := bracket (a := 25.317977) (b := 25.317978) (x := 4*2^2+25*5^2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold retention
  constructor
  · linarith
  constructor <;> linarith

-- J indexes surviving nonzero terms. The price-sum inequality supplies one
-- maximum over J. The same maximizer then works for both supply groups.
theorem realized_groups {J I : Type} [Fintype J] [Nonempty J] [Fintype I]
    (v : J → I → ℝ) (q d : I → ℝ) (group : Bool → Finset I)
    {x y ε E D : ℝ} (hq : ∀ i, 0 < q i)
    (mass : ∀ b, ∑ i ∈ group b, q i = 4/3)
    (tight : 135/71*(∑ i, q i*d i^2) = 3*x^2+y^2)
    (width : ∀ b, retention x y ≤ ∑ i ∈ group b, 135/71*q i*d i)
    (energy : ∀ j, (∑ i, v j i^2/q i) ≤ (135/71+ε)*(3*x^2+y^2)+E)
    (priceSum : 3*x^2+y^2-D ≤ univ.sup' univ_nonempty (fun j => ∑ i, v j i*d i)) :
    ∃ j, ∀ b, retention x y-√(4/3*(ε*(3*x^2+y^2)+E+2*(135/71)*D)) ≤
      ∑ i ∈ group b, v j i := by
  obtain ⟨j,_,e⟩ := exists_mem_eq_sup' univ_nonempty (fun j => ∑ i, v j i*d i)
  rw [e] at priceSum
  have h := saturation (v j) q d hq (by norm_num : (0:ℝ) ≤ 135/71) tight (energy j) priceSum
  refine ⟨j,fun b => ?_⟩
  exact (sub_le_sub (width b) le_rfl).trans
    (group_width (group b) (v j) (fun i => 135/71*q i*d i) q hq (mass b) h)

theorem retention_slack {x y R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x+y)
    (small : R ≤ 0.0001^2*(x+y)^2) :
    0.972*(x+y) < retention x y-√(4/3*(0.00000001*(3*x^2+y^2)+R)) := by
  have le : √(4/3*(0.00000001*(3*x^2+y^2)+R)) ≤ 0.0004*(x+y) := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [mul_nonneg hx hy]
  linarith only [le,h,(uniform_tangent hx hy h).1]

theorem equal_slack {R : ℝ} (small : R ≤ 0.0000000000001) :
    0.9747*4 < retention 1 3-√(4/3*(0.00000000000001*(3*1^2+3^2)+R)) := by
  have le : √(4/3*(0.00000000000001*(3*1^2+3^2)+R)) ≤ 0.000001 := by
    exact sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  linarith only [le,equal_wires.1]

theorem realized_model :
    ∃ _j : Unit, ∀ b : Bool, retention 1 3-√(4/3*(0*(3*1^2+3^2)+0+2*(135/71)*0)) ≤
      ∑ _i ∈ ({b} : Finset Bool), (135/71*(4/3)*√(71/30) : ℝ) := by
  have e := sq_sqrt (show (0:ℝ) ≤ 71/30 by norm_num)
  have l : (1.538:ℝ) ≤ √(71/30) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  apply realized_groups (J := Unit) (I := Bool) (fun _ _ => 135/71*(4/3)*√(71/30))
    (fun _ => 4/3) (fun _ => √(71/30)) (fun b => {b}) (by norm_num)
  · simp
  · simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,e]; norm_num
  · intro b
    rw [sum_singleton]
    linarith only [equal_wires.2.1,l]
  · intro j
    simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,mul_pow,e]
    norm_num
  · simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,sup'_const]
    push_cast
    linarith only [e]

end RhoFloor.Track101
