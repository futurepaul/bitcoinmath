module
public import RhoFloor.Frontier.Track106Degree
public import RhoFloor.Frontier.Track107Sparse
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace RhoFloor.Track112
open Finset Track105
open scoped Classical

open Filter Topology Real
variable {I C : Type} [Fintype C] [Fintype I]

theorem one_unfrozen (s : ℕ) (arity : I → ℕ) (total : ∑ i, arity i ≤ s) :
    s < 2*(s/2+1) ∧ #{i | s/2 < arity i} ≤ 1 := by
  refine ⟨by omega,?_⟩
  let S := univ.filter fun i => s/2 < arity i
  have h : #S*(s/2+1) ≤ s := calc
    _ = ∑ _ ∈ S, (s/2+1) := by simp
    _ ≤ ∑ i ∈ S, arity i := sum_le_sum fun i hi => (mem_filter.mp hi).2
    _ ≤ _ := (sum_le_sum_of_subset (subset_univ _)).trans total
  by_contra! e
  have := Nat.mul_le_mul_right (s/2+1) (show 2 ≤ #S from e)
  omega

def coin (p : ℝ) (z : Bool) := if z then p else 1-p

def law (p : ℝ) (x : C → Bool) := ∏ i, coin p (x i)

def hitCount (S : Finset C) (x : C → Bool) := #{i ∈ S | x i}

theorem bernoulli_transform (p t : ℝ) (S : Finset C) :
    ∑ x, law p x * t^(hitCount S x) = (1-p+p*t)^#S := by
  let f := fun (i : C) (z : Bool) => coin p z * (if i ∈ S ∧ z then t else 1)
  have ev (i) : (∑ z, f i z) = if i ∈ S then 1-p+p*t else 1 := by
    by_cases h : i ∈ S <;> simp [f,coin,h]; ring
  have eq (x : C → Bool) : law p x * t^(hitCount S x) = ∏ i, f i (x i) := by
    unfold law f
    rw [prod_mul_distrib,prod_ite,prod_const,prod_const_one,mul_one]
    have he : (univ.filter fun i => i ∈ S ∧ x i) = S.filter (fun i => x i) := by ext; simp
    rw [he]; rfl
  simp_rw [eq]
  rw [← Fintype.prod_sum f]
  simp_rw [ev]
  rw [prod_ite_mem]; simp

theorem commitment_mean (p : ℝ) :
    (∑ x : C → Bool, law p x * (hitCount univ x : ℝ)) = Fintype.card C * p := by
  have norm : ∑ x : C → Bool, law p x = 1 := by
    simpa using bernoulli_transform p 1 (univ : Finset C)
  have marginal (i : C) : (∑ x : C → Bool, law p x * if x i then 1 else 0) = p := by
    have h := bernoulli_transform p 2 ({i} : Finset C)
    have e (x : C → Bool) : (2:ℝ)^hitCount {i} x = 1 + if x i then 1 else 0 := by
      cases he : x i <;> norm_num [hitCount,Finset.filter_singleton,he]
    simp_rw [e,mul_add,mul_one,sum_add_distrib] at h
    rw [norm,card_singleton,pow_one] at h
    linarith
  simp only [hitCount,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum]
  rw [sum_comm]
  simp_rw [marginal]
  simp

theorem chernoff (p : ℝ) (small : p ≤ 1) (S : Finset C) :
    (∑ x, law p x * (1/2:ℝ)^hitCount S x) = (1-p/2)^#S ∧
    (1-p/2)^#S ≤ exp (-(p*#S)/2) := by
  refine ⟨by rw [bernoulli_transform]; ring_nf,?_⟩
  rw [show -(p*(#S:ℝ))/2 = (#S:ℝ)*(-p/2) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-p/2)]) _

theorem union_price (J : ℕ) :
    (2:ℝ)^(3*J)*exp (-8*J) = (8/exp 8)^J := by
  rw [show -8*(J:ℝ) = -((J:ℝ)*8) by ring,exp_neg,exp_nat_mul,pow_mul,div_pow,div_eq_mul_inv]
  norm_num

theorem union_decay : Tendsto (fun J : ℕ => (8/exp 8)^J) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one (exp_pos _)).mpr (by linarith [add_one_le_exp 8]))

theorem sparse_choice (S : I → Finset C) (J : ℕ) (p : ℝ)
    (pos : 0 < p) (small : p ≤ 1) (cells : 0 < Fintype.card C)
    (menus : Fintype.card I ≤ 2^J) (big : ∀ i, 16*J ≤ p*(#(S i) : ℝ))
    (tail : (8/exp 8)^J < 1/2) :
    ∃ x : C → Bool, (hitCount univ x : ℝ) ≤ 2*p*Fintype.card C ∧
      ∀ i, 2*J ≤ hitCount (S i) x := by
  let K := 2*p*Fintype.card C
  have pk : 0 < K := by unfold K; positivity
  let cost := fun (i : I) x => (2:ℝ)^(2*J)*(1/2:ℝ)^hitCount (S i) x
  have norm : ∑ x : C → Bool, law p x = 1 := by
    simpa using bernoulli_transform p 1 (univ : Finset C)
  have estimate (i) : (∑ x, law p x * cost i x) ≤ (2:ℝ)^(2*J)*exp (-8*J) := by
    unfold cost
    simp_rw [mul_left_comm (law p _) ((2:ℝ)^(2*J)),← mul_sum]
    obtain ⟨e,h⟩ := chernoff p small (S i)
    rw [e]
    exact mul_le_mul_of_nonneg_left (h.trans (exp_le_exp.mpr (by linarith [big i]))) (by positivity)
  have union : (∑ x, law p x * ∑ i, cost i x) < 1/2 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply lt_of_le_of_lt (sum_le_sum (fun i _ => estimate i))
    rw [sum_const,card_univ,nsmul_eq_mul]
    have bound : (Fintype.card I : ℝ) ≤ 2^J := by exact_mod_cast menus
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right bound (by positivity))
    rw [← mul_assoc,← pow_add,show J+2*J=3*J by omega,union_price]
    exact tail
  by_contra fail
  have h : (∑ x : C → Bool, law p x) ≤
      ∑ x : C → Bool, law p x * ((hitCount univ x : ℝ)/K + ∑ i, cost i x) := by
    apply sum_le_sum
    intro x _
    have nn : 0 ≤ law p x := prod_nonneg fun i _ => by unfold coin; split <;> linarith
    apply le_mul_of_one_le_right nn
    by_cases m : (hitCount univ x : ℝ) ≤ K
    · obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, 2*J ≤ hitCount (S i) x from
        fun ok => fail ⟨x,m,ok⟩)
      have lim : 1 ≤ cost i x := by
        unfold cost
        rw [div_pow,one_pow,← mul_div_assoc,mul_one,one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact lim.trans ((single_le_sum (f := fun j => cost j x)
        (fun j _ => by unfold cost; positivity) (mem_univ i)).trans (le_add_of_nonneg_left (by positivity)))
    exact ((one_le_div pk).mpr (le_of_not_ge m)).trans
      (le_add_of_nonneg_right (sum_nonneg fun i _ => by unfold cost; positivity))
  simp_rw [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,commitment_mean,norm] at h
  have eq : (Fintype.card C : ℝ)*p/K = 1/2 := by
    rw [div_eq_iff pk.ne']; unfold K; ring
  linarith

theorem forcing_budget (s n J : ℕ) (p : ℝ) (rate : p = 32*J/2^n) :
    2^ (s/2+1) + 2*p*2^(s+1) = (2:ℝ)^(s/2+1) + 128*J*2^s/2^n := by
  rw [rate,pow_succ (2:ℝ) s]; ring

theorem absent_fraction {T : Type} (S : I → Finset T) (U J : ℕ)
    (menus : Fintype.card I ≤ 2^J) (room : 2*J ≤ U) (free : ∀ i, #(S i) ≤ 2^(U-2*J)) :
    #(univ.biUnion S)*2^J ≤ 2^U := by
  have h := card_biUnion_le (s := univ) (t := S)
  apply le_trans (Nat.mul_le_mul_right _ (h.trans (sum_le_sum fun i _ => free i)))
  rw [sum_const,card_univ,smul_eq_mul]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ menus))
  rw [← pow_add,← pow_add,show J+(U-2*J)+J=U by omega]

theorem fresh_prefix {P X : Type} [Fintype P] (frozen : Finset (P × X))
    (small : #frozen < Fintype.card P) (old : P × X → Bool) (target : X → Bool) :
    ∃ p : P, ∃ table : P × X → Bool, (∀ z ∈ frozen, table z = old z) ∧
      ∀ x, table (p,x) = target x := by
  obtain ⟨p,_,hp⟩ := exists_mem_notMem_of_card_lt_card
    (show #(frozen.image Prod.fst) < #(@univ P _) by rw [card_univ]; exact card_image_le.trans_lt small)
  exact ⟨p,fun z => if z.1 = p then target z.2 else old z,fun z hz => ite_eq_right
    (fun e => hp (mem_image.mpr ⟨z,hz,e⟩)),fun x => by simp⟩

theorem endpoint (C c : ℝ) (pos : 0 < c) :
    (C/2 < 1+c ∧ C-1 < 1+c) ↔ C < 2+c := by
  constructor
  · rintro ⟨_,h⟩; linarith
  intro h; constructor <;> linarith

theorem normalized_repair (n s : ℕ) (big : 4 < n) (c : ℝ)
    (high : (1+c)*n ≤ ((s-n:ℕ):ℝ)+1) :
    ⌊(2:ℝ)^((1+c)*n)/√n⌋₊ < 2^(s-n) := by
  have h : (2:ℝ) < √n := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
    exact_mod_cast big
  apply Nat.floor_lt (by positivity) |>.mpr
  push_cast
  rw [div_lt_iff₀ (by positivity)]
  have le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) high
  rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one] at le
  exact le.trans_lt (mul_lt_mul_of_pos_left h (by positivity))

end RhoFloor.Track112
