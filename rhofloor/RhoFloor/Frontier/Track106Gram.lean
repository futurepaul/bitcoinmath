module
public import RhoFloor.Frontier.Track106Split
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section
noncomputable section
namespace RhoFloor.Track106
open Finset Real

open scoped Classical
open Matrix Filter Topology
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

omit [Fintype I] in
theorem disable_zeros (s : Finset I) (a : I → ℝ) :
    (∏ i ∈ s, a i) = if ∃ i ∈ s, a i = 0 then 0 else ∏ i ∈ s, a i := by
  split
  · exact prod_eq_zero_iff.mpr ‹_›
  rfl

theorem minimum_point (S : Set (I → ℝ)) (closed : IsClosed S) (ne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, x ⬝ᵥ x ≤ y ⬝ᵥ y := by
  obtain ⟨z,hz⟩ := ne
  let b : I → ℝ := fun _ => √(z ⬝ᵥ z)
  have inside (v : I → ℝ) (h : v ⬝ᵥ v ≤ z ⬝ᵥ z) : v ∈ Set.Icc (-b) b := by
    have r (i : I) : |v i| ≤ √(z ⬝ᵥ z) := by
      rw [le_sqrt (abs_nonneg _) (le_trans (sum_nonneg fun i _ => mul_self_nonneg (v i)) h),sq_abs,pow_two]
      exact (single_le_sum (f := fun j => v j*v j) (fun j _ => mul_self_nonneg _) (mem_univ i)).trans h
    exact ⟨fun i => (abs_le.mp (r i)).1, fun i => (abs_le.mp (r i)).2⟩
  obtain ⟨x,hx,hmin⟩ := (isCompact_Icc.inter_right closed).exists_isMinOn
    ⟨z,inside z le_rfl,hz⟩ (f := fun v => v ⬝ᵥ v) (by unfold dotProduct; fun_prop)
  refine ⟨x,hx.2,fun y hy => ?_⟩
  rcases le_total (y ⬝ᵥ y) (z ⬝ᵥ z) with a|a
  · exact hmin ⟨inside _ a,hy⟩
  exact (hmin ⟨inside z le_rfl,hz⟩).trans a

-- For inactive rows a sufficiently small common step preserves feasibility.
theorem active_step (B : K → I → ℝ) (d : K → ℝ) (x v : I → ℝ)
    (feasible : ∀ i, B i ⬝ᵥ x ≤ d i) (active : ∀ i, B i ⬝ᵥ x = d i → B i ⬝ᵥ v = 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i, B i ⬝ᵥ (x - t • v) ≤ d i := by
  have small : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, B i ⬝ᵥ (x - t • v) ≤ d i := by
    rw [eventually_all]
    intro i
    rcases (feasible i).eq_or_lt with h|h
    · exact Eventually.of_forall fun t => by rw [dotProduct_sub,dotProduct_smul,active i h,smul_zero,sub_zero,h]
    have cont : Continuous (fun t : ℝ => B i ⬝ᵥ (x - t • v)) := by unfold dotProduct; fun_prop
    exact (cont.continuousAt.eventually (gt_mem_nhds (show (fun t : ℝ => B i ⬝ᵥ (x-t • v)) 0 < d i
      by simpa using h))).mono fun _ ht => le_of_lt ht
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have lt : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := gt_mem_nhds (by norm_num)
  exact (pos.and ((lt.and small).filter_mono nhdsWithin_le_nhds)).exists

-- A spans the active rows. The Gram solution has the same active evaluations.
theorem gram_projection (A : Matrix J I ℝ) (x : I → ℝ) (y : J → ℝ)
    (solve : (A*Aᵀ) *ᵥ y = A *ᵥ x)
    (minimal : ∀ v, A *ᵥ v = 0 → ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      x ⬝ᵥ x ≤ (x - t • v) ⬝ᵥ (x - t • v)) :
    x = Aᵀ *ᵥ y := by
  let v := x - Aᵀ *ᵥ y
  have h : A *ᵥ v = 0 := by rw [show v = _ from rfl,mulVec_sub,mulVec_mulVec,solve,sub_self]
  have orth : v ⬝ᵥ Aᵀ *ᵥ y = 0 := by rw [dotProduct_transpose_mulVec,h,dotProduct_zero]
  have u : v ⬝ᵥ x = v ⬝ᵥ v := by
    conv => rhs; rhs; unfold v
    rw [dotProduct_sub,orth,sub_zero]
  obtain ⟨t,ht,ht',e⟩ := minimal v h
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    dotProduct_smul,smul_dotProduct,dotProduct_comm x v,u] at e
  simp only [smul_eq_mul] at e
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  change v ⬝ᵥ v = 0
  have nn : 0 ≤ v ⬝ᵥ v := sum_nonneg fun i _ => mul_self_nonneg _
  by_contra ne
  have q := mul_pos (mul_pos ht (show 0 < 2-t by linarith)) (lt_of_le_of_ne nn (Ne.symm ne))
  linarith

theorem gram_numerators [DecidableEq J] (A : Matrix J I ℤ) (d : J → ℤ) (H : ℤ)
    (entries : ∀ i j, |(A*Aᵀ) i j| ≤ H) (rhs : ∀ i, |d i| ≤ H) :
    let G := A*Aᵀ
    let n := Fintype.card J
    let bound := (n.factorial : ℤ)*H^n
    G *ᵥ cramer G d = G.det • d ∧ |G.det| ≤ bound ∧ ∀ i, |cramer G d i| ≤ bound := by
  refine ⟨mulVec_cramer _ _,?_,?_⟩
  · rw [← nsmul_eq_mul]; exact det_le (A := A*Aᵀ) (abv := AbsoluteValue.abs) entries
  intro i
  rw [cramer_apply]
  have h (a b : J) : |(A*Aᵀ).updateCol i d a b| ≤ H := by
    rw [updateCol_apply]; split; exact rhs a; exact entries a b
  rw [← nsmul_eq_mul]; exact det_le (A := (A*Aᵀ).updateCol i d) (abv := AbsoluteValue.abs) h

theorem polynomial_bits (n H bits : ℕ) (hb : H ≤ 2^bits) :
    n.factorial * H^n ≤ 2^(n*n+bits*n) := by
  rw [pow_add,pow_mul,pow_mul]
  exact Nat.mul_le_mul ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    (Nat.pow_le_pow_left hb _)

theorem log_grid {l y z : ℝ} (first : |y-l| ≤ 1/256) (second : |z-y| ≤ 1/256) :
    0.99 * (2:ℝ)^l ≤ (2:ℝ)^z ∧ (2:ℝ)^z ≤ 1.01 * (2:ℝ)^l := by
  have log2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have u : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have a : |log 2*(z-l)| ≤ 1/128 := by
    rw [abs_mul,abs_of_nonneg log2]
    exact (mul_le_of_le_one_left (abs_nonneg _) u).trans (by grind)
  have hi := (exp_le_exp.mpr (abs_le.mp a).2).trans
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  have lo := (add_one_le_exp (log 2*(z-l)))
  rw [show z = z-l+l by ring,rpow_add (by norm_num : (0:ℝ) < 2),rpow_def_of_pos (by norm_num : (0:ℝ) < 2) (z-l)]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp a).1]) (by positivity),
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)⟩

theorem rounded_total (w q : I → ℝ) (bit : (∑ i, w i) = 0 ∨ (∑ i, w i) = 1)
    (nn : ∀ i, 0 ≤ q i) (hi : ∀ i, q i ≤ 1.01*w i) (err : I → ℝ)
    (lo : ∀ i, 0.99*w i - err i ≤ q i) (tiny : ∑ i, err i ≤ 1/256) :
    ((∑ i, w i) = 0 ∧ (∑ i, q i) = 0) ∨
    ((∑ i, w i) = 1 ∧ 0.98 ≤ ∑ i, q i ∧ ∑ i, q i ≤ 1.02) := by
  have a := sum_le_sum (s := univ) fun i _ => hi i
  have b := sum_le_sum (s := univ) fun i _ => lo i
  rw [← mul_sum] at a
  rw [sum_sub_distrib,← mul_sum] at b
  rcases bit with h|h
  · exact Or.inl ⟨h,le_antisymm (by linarith) (sum_nonneg fun i _ => nn i)⟩
  exact Or.inr ⟨h,by linarith,by linarith⟩

-- Two half-weight paths give the same closed strip. The upper row [1,1] is active.
theorem rounding_witness (T : ℤ) :
    let x : ℝ := -255/2
    let tickets := ⌊(2:ℝ)^((x+x)/256) * 2^25⌋₊
    let total := 2 * (tickets : ℚ) / 2^25
    T + (-256-T) = -256 ∧
    -256 ≤ x+x ∧ x+x = -255 ∧ x^2 + x^2 = 65025/2 ∧
    (∀ a b : ℝ, -256 ≤ a+b → a+b ≤ -255 → 65025/2 ≤ a^2 + b^2) ∧
    (65025/2 : ℝ) < 32768 ∧ (-128:ℝ)^2 + (-128:ℝ)^2 = 32768 ∧
    tickets = 16822703 ∧ total = 16822703/16777216 ∧ 0.98 ≤ total ∧ total ≤ 1.02 := by
  intro x tickets total
  have minimum (a b : ℝ) (_ : -256 ≤ a+b) (hi : a+b ≤ -255) : 65025/2 ≤ a^2 + b^2 := by
    linarith [sq_nonneg (a + 255/2), sq_nonneg (b + 255/2)]
  -- Raising the ticket threshold to the 256th power gives an integer comparison.
  let w := (2:ℝ)^((x+x)/256) * 2^25
  have power : w^256 = (2^24)^256 * 2 := by
    unfold w
    rw [← Real.rpow_natCast (2:ℝ) 25, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    rw [show ((x+x)/256 + (25:ℕ)) * (256:ℕ) = ((6145:ℕ):ℝ) by norm_num [x],
        Real.rpow_natCast, ← pow_mul, ← pow_succ]
  have hw : 0 ≤ w := by unfold w; positivity
  have count : tickets = 16822703 := by
    apply (Nat.floor_eq_iff hw).mpr
    constructor
    · apply (pow_le_pow_iff_left₀ (by positivity) hw (by decide : (256:ℕ) ≠ 0)).mp
      rw [power]
      exact_mod_cast (show (16822703:ℕ)^256 ≤ (2^24)^256 * 2 by decide)
    · apply (pow_lt_pow_iff_left₀ hw (by positivity) (by decide : (256:ℕ) ≠ 0)).mp
      rw [power]
      exact_mod_cast (show ((2:ℕ)^24)^256 * 2 < (16822703+1)^256 by decide)
  refine ⟨by ring, ?_, ?_, ?_, minimum, ?_, ?_, count, ?_⟩ <;> norm_num [x, total, count]

theorem dyadic_round (w D : ℝ) (hw : 0 ≤ w) (hd : 0 < D) :
    let q := (⌊w*D⌋₊:ℝ)/D
    0 ≤ q ∧ q ≤ w ∧ w - 1/D ≤ q := by
  have a := Nat.floor_le (mul_nonneg hw hd.le)
  have b := Nat.lt_floor_add_one (w*D)
  refine ⟨by positivity,(div_le_iff₀ hd).mpr a,?_⟩
  rw [le_div_iff₀ hd,sub_mul,div_mul_cancel₀ _ hd.ne']
  linarith

theorem path_rounding {h : ℕ} (w z : I → ℝ) (size : Fintype.card I = 2^h)
    (bit : (∑ i, w i) = 0 ∨ (∑ i, w i) = 1)
    (nonneg : ∀ i, 0 ≤ z i)
    (lower : ∀ i, 0.99*w i - 1/2^(h+12) ≤ z i)
    (upper : ∀ i, z i ≤ 1.01*w i) :
    let q := fun i => (⌊z i * 2^(h+24)⌋₊:ℝ)/2^(h+24)
    ((∑ i, w i) = 0 ∧ (∑ i, q i) = 0) ∨
      ((∑ i, w i) = 1 ∧ 0.98 ≤ ∑ i, q i ∧ ∑ i, q i ≤ 1.02) := by
  intro q
  have e (i) := dyadic_round (z i) (2^(h+24)) (nonneg i) (by positivity)
  refine rounded_total w q bit (fun i => (e i).1) (fun i => (e i).2.1.trans (upper i))
    (fun _ => 1/2^(h+12) + 1/2^(h+24)) (fun i => ?_) ?_
  · exact le_trans (by linarith [lower i]) (e i).2.2
  rw [sum_const,card_univ,size,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_add]
  field_simp
  norm_num

end RhoFloor.Track106
