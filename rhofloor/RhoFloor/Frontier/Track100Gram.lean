module

public import RhoFloor.Frontier.Track100Tower
public import Mathlib.Data.Sym.Card
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
open Finset Module
namespace RhoFloor.Track100

variable {I X : Type} [Fintype I] [Fintype X]

omit [Fintype X] in
theorem symmetric_features (Q j : ℕ) (v : X → Fin Q → ℝ) :
    ∃ u : X → Sym (Fin Q) j → ℝ,
      ∀ x y, (∑ a, u x a * u y a) = (∑ i, v x i * v y i)^j := by
  classical
  let pack (f : Fin j → Fin Q) : Sym (Fin Q) j :=
    Sym.mk (univ.val.map f) (by simp)
  let freq (a : Sym (Fin Q) j) := (univ.filter (fun f => pack f = a)).card
  let mon (x : X) (a : Sym (Fin Q) j) := ((a : Multiset (Fin Q)).map (v x)).prod
  refine ⟨fun x a => Real.sqrt (freq a) * mon x a,fun x y => ?_⟩
  have e : (∑ i, v x i * v y i)^j = ∑ f : Fin j → Fin Q, mon x (pack f)*mon y (pack f) := by
    have h := Fintype.prod_sum (fun (_ : Fin j) (i : Fin Q) => v x i * v y i)
    rw [prod_const,card_univ,Fintype.card_fin] at h
    simpa only [mon,pack,Sym.coe_mk,prod_eq_multiset_prod,Multiset.map_map,Function.comp_def,Multiset.prod_map_mul] using h
  rw [e,← sum_fiberwise _ pack]
  apply sum_congr rfl
  intro a _
  trans ∑ _f ∈ univ.filter (fun f => pack f = a), mon x a * mon y a
  · rw [sum_const,nsmul_eq_mul,mul_mul_mul_comm,← sq,Real.sq_sqrt (by positivity)]
  exact sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]

theorem gram_trace (u : X → I → ℝ) (unit : ∀ x, ∑ i, u x i * u x i = 1) :
    (Fintype.card X : ℝ)^2 ≤ Fintype.card I * ∑ x, ∑ y, (∑ i, u x i * u y i)^2 := by
  classical
  let f := fun i j => (∑ x, u x i * u x j)^2
  have exchange : (∑ i, ∑ j, f i j) = ∑ x, ∑ y, (∑ i, u x i * u y i)^2 := by
    simp only [f,sq,Finset.sum_mul_sum]
    have swap (g : I → I → X → X → ℝ) :
        (∑ i, ∑ j, ∑ x, ∑ y, g i j x y) = ∑ x, ∑ y, ∑ i, ∑ j, g i j x y := by
      simpa only [Fintype.sum_prod_type] using
        (sum_comm (s := (univ : Finset (I × I))) (t := (univ : Finset (X × X)))
          (f := fun i x => g i.1 i.2 x.1 x.2))
    rw [swap]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => ∑ x, u x i * u x i)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at cs
  rw [sum_comm] at cs
  simp_rw [unit] at cs
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at cs
  rw [← exchange]
  exact cs.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    single_le_sum (f := f i) (fun _ _ => sq_nonneg _) (mem_univ i)) (by positivity))


theorem tensor_bias (Q j : ℕ) (v : X → Fin Q → ℝ) (ε : ℝ)
    (unit : ∀ x, ∑ i, v x i*v x i = 1)
    (bias : ∀ x y, x ≠ y → |∑ i, v x i*v y i| ≤ ε)
    (hj : 0 < j) (hq : 0 < Q) (gap : 2*(Q+j-1).choose j ≤ Fintype.card X)
    (small : (2:ℝ)*(Q+j-1).choose j ≤ (8*Q/(j:ℝ))^j) :
    Real.sqrt (j/(8*(Q:ℝ))) ≤ |ε| := by
  classical
  obtain ⟨u,h⟩ := symmetric_features Q j v
  have gp : 0 < (Q+j-1).choose j := Nat.choose_pos (by omega)
  have pos : 0 < (Fintype.card X:ℝ) := by exact_mod_cast (show 0 < Fintype.card X by omega)
  have bound := gram_trace u (fun x => by rw [h,unit,one_pow])
  rw [Sym.card_sym_eq_choose,Fintype.card_fin] at bound
  have row (x) : (∑ y, (∑ i, u x i*u y i)^2) ≤ 1 + Fintype.card X * (ε^2)^j := by
    calc
      _ ≤ ∑ y, ((if x = y then (1:ℝ) else 0)+(ε^2)^j) := by
        refine sum_le_sum fun y _ => ?_
        rw [h]
        split
        · rename_i e; subst y; rw [unit,one_pow,one_pow]; exact le_add_of_nonneg_right (by positivity)
        rename_i e
        rw [zero_add,← pow_mul,mul_comm j,pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq.mpr ((bias _ _ e).trans (le_abs_self _))) _
      _ = _ := by simp [sum_add_distrib]
  have ub := sum_le_sum (s := univ) fun x _ => row x
  rw [sum_const,card_univ,nsmul_eq_mul] at ub
  have gram := bound.trans (mul_le_mul_of_nonneg_left ub (by positivity))
  rw [sq,mul_left_comm] at gram
  have low := empirical_bias Q ε _ _ j hj (by positivity) pos
    (le_of_mul_le_mul_left gram pos) (by exact_mod_cast gap) small
  exact Real.sqrt_le_iff.mpr ⟨abs_nonneg _,by rwa [sq_abs]⟩

theorem tensor_example :
    let v := fun (_ : Fin 8) (_ : Fin 2) => (1:ℝ) / Real.sqrt 2
    (∀ i, ∑ j, v i j * v i j = 1) ∧
    (∀ x y, x ≠ y → |∑ i, v x i * v y i| ≤ 1) ∧
    2*(2+1-1).choose 1 ≤ Fintype.card (Fin 8) ∧
    (2:ℝ)*(2+1-1).choose 1 ≤ (8*2/(1:ℝ))^1 := by
  intro v
  have eq (x y) : ∑ i, v x i * v y i = 1 := by
    simp only [v,← sq,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  simp [eq]
  norm_num


theorem empirical_rate (k : ℝ) (M Q j ε : ℝ) (m : 1 < M) (q : 0 < Q)
    (scale : k * M ≤ j * Real.log M) (lower : Real.sqrt (j/(8*Q)) ≤ |ε|) :
    Real.sqrt (k*M/(8*Q*Real.log M)) ≤ |ε| := by
  apply le_trans _ lower
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (by have := Real.log_pos m; positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right scale q.le]

end RhoFloor.Track100
