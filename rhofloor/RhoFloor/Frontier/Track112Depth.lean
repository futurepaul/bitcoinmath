module
public import RhoFloor.Frontier.Track112Cuts
public import RhoFloor.Frontier.Track105Systems

@[expose] public section
noncomputable section
namespace RhoFloor.Track112
open Finset Track105
open scoped Classical

open Real Module
open scoped BigOperators

def depthThree {A B : Type} [Fintype A] [Fintype B] (f : A → B → Bool) (x : A) (y : B) :=
  univ.toList.any fun i => decide (i = x) &&
    univ.toList.all fun j => f i j || decide (j ≠ y)

theorem depth_three {A B : Type} [Fintype A] [Fintype B] (f : A → B → Bool) :
    depthThree f = f := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp [depthThree]
  exact ⟨fun h => by simpa using h y,fun h j => by by_cases e : j = y <;> simp [e,h]⟩

theorem depth_constants (d : ℕ) (b : Bool) :
    depthThree (fun (_ : Row (d/2)) (_ : Row ((d+1)/2)) => b) = (fun _ _ => b) ∧
    Fintype.card (Row (d/2))+Fintype.card (Row ((d+1)/2))+1 = 2^(d/2)+2^((d+1)/2)+1 := by
  exact ⟨depth_three _,by simp [Row]⟩

-- Within a packet the row classes partition the high minterms.
theorem depth_four {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
    (choice : A → J → B → Bit) (x : A) (packet : J) (y : B) :
    (∑ j, ∑ pat : B → Bit,
      (∑ i, if choice i j = pat ∧ i = x then (1:Bit) else 0) *
      (∑ z, if j = packet ∧ z = y then pat z else 0)) = choice x packet y := by
  have hi (j) (pat) : (∑ i, if choice i j = pat ∧ i = x then (1:Bit) else 0) =
      if choice x j = pat then 1 else 0 := by
    simp_rw [and_comm (b := _ = x),ite_and]
    simp
  simp_rw [hi]
  simp [ite_and]

theorem row_partition {A B : Type} [Fintype A] [Fintype B] (f : A → B) :
    (∑ b, #{a | f a = b}) = Fintype.card A := by
  simpa using (sum_fiberwise univ f (fun _ => 1 : A → ℕ))

theorem wire_ledger (A B v low J L : ℕ) :
    (A*v+B*low)+J*L*2^L+A*J+3*J*2^L = B*low+J*(L+3)*2^L+A*(J+v) := by ring

theorem ten_bit_slack (d v s W : ℕ) (shift : v+10=d) (big : 10 ≤ v)
    (ladder : 2^d ≤ 16*s*d) (cost : W*v ≤ 2*2^v) : W < s := by
  rw [← shift,pow_add] at ladder
  have : 0 < 2^v := by positivity
  by_contra! bad
  nlinarith

theorem central_variance (v : ℕ) :
    ∑ j ∈ range (v+1), (v.choose j : ℝ)*((v:ℝ)-2*j)^2 = (v:ℝ)*2^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    have h := sum_choose_succ_mul (fun j _ => (((v+1:ℕ):ℝ)-2*j)^2) v
    rw [h,← sum_add_distrib]
    have norm : (∑ j ∈ range (v+1), (v.choose j:ℝ)) = 2^v := by
      exact_mod_cast Nat.sum_range_choose v
    calc
      _ = 2*(∑ j ∈ range (v+1), (v.choose j:ℝ)*((v:ℝ)-2*j)^2) +
          2*∑ j ∈ range (v+1), (v.choose j:ℝ) := by
        rw [mul_sum,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        push_cast; ring
      _ = _ := by rw [ih,norm,pow_succ]; push_cast; ring

theorem binomial_cut (v r : ℕ) (pos : 0 < v) (side : 2*r ≤ v)
    (gap : 16*v ≤ (v-2*r)^2) :
    16*(∑ j ∈ range (r+1), v.choose j) ≤ 2^v := by
  have h : (16:ℝ)*v*(∑ j ∈ range (r+1), (v.choose j:ℝ)) ≤ (v:ℝ)*2^v := by
    rw [← central_variance,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono
      (by omega : r+1 ≤ v+1)) (fun j _ _ => by positivity))
    apply sum_le_sum
    intro j hj
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have le : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    have e : (16:ℝ)*v ≤ (((v-2*j:ℕ):ℝ))^2 := by
      exact_mod_cast (gap.trans (Nat.pow_le_pow_left (by omega : v-2*r ≤ v-2*j) 2))
    simpa only [Nat.cast_sub (by omega : 2*j ≤ v),Nat.cast_mul,Nat.cast_ofNat] using e
  rw [mul_comm (16:ℝ),mul_assoc] at h
  exact_mod_cast (le_of_mul_le_mul_left h (by positivity : (0:ℝ)<v))

theorem weighted_ball (m r : ℕ) (le : r ≤ m) (D : ℝ) (big : 1 ≤ D) :
    (∑ j ∈ range (r+1), (m.choose j : ℝ)) ≤ D^r * exp (m * D⁻¹) := by
  have pos : 0 < D := by linarith
  rw [exp_nat_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_one_le_exp D⁻¹) m) (by positivity))
  rw [add_pow,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (by omega : r+1 ≤ m+1)) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro j hj
  rw [one_pow,mul_one,inv_pow,← mul_assoc,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ big (Nat.le_of_lt_succ (mem_range.mp hj)))
    (by positivity)

theorem hamming_ball (e : ℕ) (positive : 0 < e) :
    (∑ j ∈ range (e+1), ((16*e).choose j:ℝ)) ≤ (16*exp 1)^e ∧
    (16*exp 1)^e < (2:ℝ)^(8*e) := by
  constructor
  · have b := weighted_ball (16*e) e (by omega) 16 (by norm_num)
    rw [mul_pow,← exp_nat_mul]
    convert b using 3
    push_cast; ring
  rw [pow_mul]
  exact pow_lt_pow_left₀ (by linarith [exp_one_lt_d9]) (by positivity) positive.ne'

theorem approximation_gap {X : Type} [Fintype X] (m R : ℕ)
    (cube : Fintype.card X = 2^m) (small : 16*R ≤ m) (pos : 0 < m)
    (balls : Row R → Finset X) (radius : ∀ a, #(balls a) ≤ 2^(m/2)) :
    ∃ x, ∀ a, x ∉ balls a := by
  have few : #(univ.biUnion balls) < #(univ : Finset X) := by
    apply lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum fun a _ => radius a))
    simp only [sum_const,card_univ,smul_eq_mul,Row,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin,cube,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨x,_,h⟩ := exists_mem_notMem_of_card_lt_card few
  exact ⟨x,fun a ha => h (mem_biUnion.mpr ⟨a,mem_univ _,ha⟩)⟩

theorem or_masks {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V] [Fintype (Dual Bit V)]
    (v : V) (hv : v ≠ 0) (t : ℕ) :
    (𝔼 a : Fin t → Dual Bit V, ∏ i, if a i v = 0 then (1:ℝ) else 0) = (1/2:ℝ)^t ∧
    ∀ a : Fin t → Dual Bit V, (∏ i, (1 + a i 0)) = 1 :=
  ⟨fair_masks v hv t,fun _ => by simp⟩

theorem or_degree {V : Type} [AddCommGroup V] (b t D : ℕ)
    (f : Fin (min b t) → V → Bit) (deg : ∀ i, Degree D (f i)) :
    Degree (min b t*D) (fun x => 1 + ∏ i, (1 + f i x)) := by
  apply degree_sum _ _ _ (degree_const _ _)
  simpa using system_degree univ D (fun i x => 1 + f i x)
    (fun i _ => degree_sum _ _ _ (degree_const _ _) (deg i))

theorem wide_level (q : ℕ) (large : 256 ≤ q) :
    (2:ℝ)^(q/3)*(1/2:ℝ)^(q/3+5) = 1/32 ∧ 2*(q/3+5) ≤ q ∧
    16*q ≤ (q-2*(q/3+5))^2 := by
  refine ⟨?_,by omega,?_⟩
  · rw [pow_add,div_pow,one_pow,← mul_assoc,mul_one_div_cancel (by positivity)]
    norm_num
  have h : q ≤ 4*(q-2*(q/3+5)) := by omega
  nlinarith

end RhoFloor.Track112
