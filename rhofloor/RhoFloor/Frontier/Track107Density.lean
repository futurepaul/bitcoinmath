module
public import RhoFloor.Frontier.Track107Sparse
public import RhoFloor.Frontier.Track107Scale
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

theorem weighted_masks (L h : ℕ) (fit : h ≤ L) (A : ℝ) (pos : 1 ≤ A) :
    (masks L h : ℝ) ≤ (h:ℝ)*A^h*(A⁻¹+1)^L := by
  have p : 0 < A := by linarith
  rw [add_pow,Finset.mul_sum]
  unfold masks
  rw [Nat.cast_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show Icc 1 h ⊆ range (L+1) from
    fun i hi => mem_range.mpr (by have := mem_Icc.mp hi; omega))
    (fun i _ _ => by positivity))
  apply sum_le_sum
  intro j hj
  have le := (mem_Icc.mp hj).2
  rw [Nat.cast_mul,one_pow,mul_one,← mul_assoc,inv_pow,mul_assoc (h:ℝ)]
  have e : 1 ≤ A^h * (A^j)⁻¹ := by
    rw [← div_eq_mul_inv,one_le_div (by positivity)]
    exact pow_le_pow_right₀ pos le
  have b : ((j-1:ℕ) : ℝ) ≤ (h:ℝ) := by exact_mod_cast (by omega : j-1 ≤ h)
  exact mul_le_mul_of_nonneg_right (b.trans (le_mul_of_one_le_right (by positivity) e)) (by positivity)

theorem mask_bound (L d : ℕ) (big : 128 ≤ d) (lo : 1024*d ≤ L) (hi : L ≤ 2048*d) :
    masks L (d/128) ≤ d*2^(d/2) := by
  let A := (2:ℝ)^16
  have h := weighted_masks L (d/128) (by omega) A (by norm_num [A])
  have exp : (A⁻¹+1)^L ≤ (2:ℝ)^(2*(d/8)) := by
    calc
      _ ≤ (Real.exp A⁻¹)^L := by
        apply pow_le_pow_left₀ _ (Real.add_one_le_exp _)
        unfold A; positivity
      _ = Real.exp (L*A⁻¹) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((d/8:ℕ)* (1:ℝ)) := by
        apply Real.exp_le_exp.mpr
        have e : (L:ℝ) ≤ 65536*(↑(d/8:ℕ) : ℝ) := by
          exact_mod_cast (by omega : L ≤ 65536*(d/8))
        norm_num [A]; linarith
      _ = Real.exp 1^(d/8) := Real.exp_nat_mul _ _
      _ ≤ _ := by
        rw [pow_mul]
        apply pow_le_pow_left₀ (Real.exp_pos _).le
        linarith [Real.exp_one_lt_d9]
  have b : (masks L (d/128) : ℝ) ≤ (d:ℝ)*2^(d/2) := by
    apply h.trans
    apply (mul_le_mul_of_nonneg_left exp (by unfold A; positivity : 0 ≤ (↑(d/128:ℕ) : ℝ)*A^(d/128))).trans
    unfold A
    rw [mul_assoc,← pow_mul,← pow_add]
    gcongr <;> first | norm_num1; done | omega
  exact_mod_cast b

theorem half_margin {d : ℕ} (large : 128 ≤ d) : 4194304*d^2 ≤ 2^(d/2) := by
  have h (n : ℕ) (hn : 64 ≤ n) : 4194304*(3*n)^2 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2]
      nlinarith
  apply le_trans _ (h (d/2) (by omega))
  gcongr; omega

theorem joint_fraction (P d L t : ℕ) (large : 128 ≤ d)
    (lo : 1024*d ≤ L) (hi : L ≤ 2048*d) (light : 1048576*t ≤ P*2^d)
    : 64*d*(P*sparseBill d (2^d) 0 L (d/128)+2*(t/(d/128))+3*P) ≤ P*2^d := by
  have exp := half_margin large
  have lib := mask_bound L d large lo hi
  have base : 1024*d*(2^d/L) ≤ 2^d := by
    rw [mul_comm]; exact (Nat.mul_le_mul_left _ lo).trans (Nat.div_mul_le_self ..)
  have wt : d*(t/(d/128)) ≤ 256*t := by
    calc
      _ ≤ (256*(d/128))*(t/(d/128)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [mul_assoc,mul_comm (d/128)]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  have sq : 2^(d/2)*2^(d/2) ≤ 2^d := by rw [← pow_add]; gcongr; omega
  have bound : 256*d*masks L (d/128) ≤ 2^d := by
    apply le_trans _ sq
    exact (Nat.mul_le_mul_left (256*d) lib).trans (by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by nlinarith))
  have extra : 256*d*(2*L+d+3) ≤ 2^d := by
    apply le_trans _ (exp.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self d 2)))
    nlinarith
  have u : 256*d*(sparseBill d (2^d) 0 L (d/128)+3) ≤ 3*2^d := by
    unfold sparseBill; rw [Nat.zero_div]; nlinarith
  have v := Nat.mul_le_mul_left P u
  nlinarith

theorem sparse_fraction (d L t : ℕ) (large : 128 ≤ d)
    (lo : 1024*d ≤ L) (hi : L ≤ 2048*d) (light : 1048576*t ≤ 2^d) :
    64*d*(sparseBill d (2^d) t L (d/128)+3) ≤ 2^d := by
  have e := joint_fraction 1 d L t large lo hi (by simpa using light)
  simp only [sparseBill,Nat.zero_div,one_mul,mul_one] at *
  nlinarith

theorem rank_at_linear (N d : ℕ) (eq : d = width N (5*N)) (large : 128 ≤ d)
    (pos : 0 < N) :
    ∃ L h, (∃ a : ℕ, L = 2^a) ∧ L ∣ 2^d ∧ 1 ≤ h ∧ h ≤ L ∧
      ∀ t ≤ 2^d/1048576, sparseBill d (2^d) t L h ≤ 5*N := by
  let a := Nat.clog 2 (1024*d)
  have lo : 1024*d ≤ 2^a := Nat.le_pow_clog (by decide) _
  have e := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < 1024*d)
  change 2^a.pred < 1024*d at e
  have hi : 2^a ≤ 2048*d := by
    cases ha : a with
    | zero => simp; omega
    | succ k => rw [pow_succ]; rw [ha,Nat.pred_succ] at e; omega
  have b : 2^a ≤ 2^d := hi.trans (by
    apply le_trans _ ((half_margin large).trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self d 2)))
    nlinarith)
  refine ⟨2^a,d/128,⟨a,rfl⟩,pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b),
    by omega,by omega,fun t ht => ?_⟩
  obtain ⟨_,lower,upper,_⟩ := exact_scale N (5*N) (by omega)
  rw [← eq] at lower upper
  have ad : addr N (5*N) ≤ d := Nat.clog_le_of_le_pow
    (le_trans (by unfold descBits; omega : 5*N+N+2 ≤ 2*descBits N (5*N)) lower)
  have cap : 2^d ≤ 64*d*(5*N) := by
    change 2^d < 4*((2*(5*N)+1)*addr N (5*N)+4*(5*N)) at upper
    nlinarith
  have fit := sparse_fraction d _ t large lo hi (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by decide)).mp ht)
  exact le_trans (Nat.le_add_right _ 3) (Nat.le_of_mul_le_mul_left (fit.trans cap) (by positivity))

theorem private_fraction (P d L t s : ℕ) (large : 128 ≤ d)
    (lo : 1024*d ≤ L) (hi : L ≤ 2048*d) (light : 1048576*t ≤ P*2^d)
    (ladderFit : P*2^d ≤ 64*d*s) :
    P*sparseBill d (2^d) 0 L (d/128)+2*(t/(d/128))+3*(P-1) ≤ s := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*d by positivity)
  apply le_trans _ ((joint_fraction P d L t large lo hi light).trans ladderFit)
  gcongr
  exact Nat.sub_le _ _

theorem linear_syndrome (N d : ℕ) (eq : d = width N (5*N)) (large : 128 ≤ d)
    (pos : 0 < N) (r : ℕ) (bound : r ≤ 2^d/1048576)
    (A : Bits (2^d) →ₗ[Bit] Bits r) (onto : Function.Surjective A) (b : Bits r) :
    ∃ x L h, A x = b ∧ #{i | x i ≠ 0} ≤ r ∧ 1 ≤ h ∧ h ≤ L ∧ L ∣ 2^d ∧
      sparseBill d (2^d) (#{i | x i ≠ 0}) L h ≤ 5*N := by
  obtain ⟨x,hx,w⟩ := pivot_support A onto b
  obtain ⟨L,h,_,e,p,k,cost⟩ := rank_at_linear N d eq large pos
  exact ⟨x,L,h,hx,w,p,k,e,cost _ (w.trans bound)⟩

end RhoFloor.Track107
