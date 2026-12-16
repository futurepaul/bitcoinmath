module
public import RhoFloor.Frontier.Track113Laws
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section
noncomputable section
namespace RhoFloor.Track113
open Real Finset

def singletonMean (a b c : ℝ) := (2*a+b+c)/4
def variation (a b c : ℝ) := |b-a|+|c-a|
def charge (a b c : ℝ) := max 0 (singletonMean a b c - 5/4*variation a b c)

theorem pivot (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (rankOne : a*d = b*c) :
    singletonMean a b c - 5/4*variation a b c ≤ d ∧ charge a b c ≤ min a d := by
  have low : a - variation a b c ≤ d := by
    unfold variation
    rcases ha.eq_or_lt with z|p
    · linarith [abs_nonneg (b-a),abs_nonneg (c-a)]
    apply le_of_mul_le_mul_left _ p
    have u := mul_le_mul_of_nonneg_left (le_abs_self (a-b)) ha
    have v := mul_le_mul_of_nonneg_left (le_abs_self (a-c)) ha
    rw [abs_sub_comm] at u v
    rcases le_total a b with h|h
    · nlinarith [mul_le_mul_of_nonneg_right h hc,mul_nonneg ha (abs_nonneg (b-a))]
    rcases le_total a c with k|k
    · nlinarith [mul_le_mul_of_nonneg_right k hb,mul_nonneg ha (abs_nonneg (c-a))]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  have up : singletonMean a b c - 5/4*variation a b c ≤ a - variation a b c := by
    unfold singletonMean variation
    linarith [le_abs_self (b-a),le_abs_self (c-a)]
  exact ⟨up.trans low,max_le (le_min ha hd) (le_min (up.trans (sub_le_self _ (by
    unfold variation; positivity))) (up.trans low))⟩

-- A dual proof of the sharp deficit. Tilt the fair coin and bound its
-- unnormalized partition sum by the hyperbolic cosine series.
theorem binary_deficit (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
    1-binEntropy p/log 2 ≥ (2*p-1)^2/(2*log 2) := by
  let u := 2*p-1
  let a (i : Bool) := if i then p else 1-p
  let b (i : Bool) := if i then exp u/2 else exp (-u)/2
  have pos (i) : 0 < b i := by unfold b; split <;> positivity
  have sum : ∑ i, b i = cosh u := by simp [b,cosh_eq]; ring
  have e := log_sum a b (fun i => by unfold a; split <;> linarith)
    (fun i => (pos i).le) (fun i _ => pos i)
  rw [sum,show ∑ i, a i = 1 by simp [a],log_one,one_mul] at e
  have c := log_le_log (cosh_pos u) (cosh_le_exp_half_sq u)
  rw [log_exp] at c
  simp only [kl,Fintype.sum_bool,a,b,ite_true,Bool.false_eq_true,ite_false,
    log_div (exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),log_exp] at e
  have L : 0 < log 2 := log_pos (by norm_num)
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  field_simp
  unfold u at *
  nlinarith

theorem event_kl (p q cost : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (supp : 0 < p → 0 < q) (small : q ≤ exp (-cost*log 2)) :
    (cost*p-1)*log 2 ≤ p*(log p-log q)+(1-p)*(log (1-p)-log (1-q)) := by
  have h := binEntropy_le_log_two (p := p)
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def] at h
  have b := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr p1)
    (log_nonpos (sub_nonneg.mpr q1) (by linarith))
  rcases p0.eq_or_lt with z|pos
  · subst p; simp; linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have e := log_le_log (supp pos) small
  rw [log_exp] at e
  linarith [mul_le_mul_of_nonneg_left e p0]

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

-- X and Y may already include the transcript. The channel keeps W and
-- resamples M from X. Applying it to the product law preserves independence.
theorem adaptive_event (P Q : X → ℝ) (hP : Law P) (hQ : Law Q) (h : covered P Q)
    (K : X → Y → ℝ) (hk : ∀ x, Law (K x)) (M N : Y → ℝ)
    (m : M = channel P K) (n : N = channel Q K) (hm : Law M) (hn : Law N)
    (s : covered M N) (E : Y → Bool → ℝ) (he : ∀ i, Law (E i))
    (p q c : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (supp : 0 < p → 0 < q) (small : q ≤ exp (-c*log 2))
    (mp : channel M E = coin p) (nq : channel N E = coin q) :
    (c*p-1)*log 2 ≤ kl M N ∧ kl M N ≤ kl P Q := by
  have t := kl_processing hm hn s E he
  rw [mp,nq] at t
  exact ⟨(event_kl _ _ _ p0 p1 q0 q1 supp small).trans (by
    simpa [kl,coin,Fintype.sum_bool,add_comm] using t),by rw [m,n]; exact kl_processing hP hQ h K hk⟩

theorem bias_cost (w p : I → ℝ) (hw : Law w) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (budget : ℝ) (total : ∑ i, w i*(1-binEntropy (p i)/log 2) ≤ budget) :
    (∑ i, w i*|2*p i-1|) ≤ √(2*log 2*budget) := by
  have a : 0 < 2*log 2 := mul_pos (by norm_num) (log_pos (by norm_num))
  have per (i) := (div_le_iff₀ a).mp (binary_deficit _ (hp i).1 (hp i).2)
  have hi := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (per i) (hw.1 i)
  simp only [← mul_assoc,← sum_mul] at hi
  have cs := Real.sum_sqrt_mul_sqrt_le univ hw.1
    (g := fun i => w i*(2*p i-1)^2) (fun i => mul_nonneg (hw.1 i) (sq_nonneg _))
  simp only [hw.2,sqrt_one,one_mul,fun i => sqrt_mul (hw.1 i) ((2*p i-1)^2),
    sqrt_sq_eq_abs,← mul_assoc,fun i => mul_self_sqrt (hw.1 i)] at cs
  rw [mul_assoc _ 2] at hi
  exact cs.trans (sqrt_le_sqrt (hi.trans ((mul_le_mul_of_nonneg_right total a.le).trans_eq
    (mul_comm ..))))

-- If the opposite pivot can be 00, splice the two zeros in different pieces.
theorem splice_zeros {C : Type} (i j k : C) (split : j ≠ k) : i ≠ j ∨ i ≠ k :=
  or_iff_not_imp_left.mpr fun h => by rw [not_not.mp h]; exact split

theorem disjoint_charge (a b c x y z d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (p : a*d = b*c) (q : x*d = y*z) (zero : a*x = 0) :
    charge a b c + charge x y z ≤ d := by
  have u := (pivot _ _ _ _ ha hb hc hd p).2
  have v := (pivot _ _ _ _ hx hy hz hd q).2
  rw [le_min_iff] at u v
  rcases mul_eq_zero.mp zero with h|h <;> linarith

theorem equation_nine (L R A B D : I → ℝ) (u v : ℝ)
    (point : ∀ i, L i + R i - 5/4*(A i+B i) ≤ D i)
    (unit : ∑ i, D i = 1) (a : ∑ i, A i ≤ 4*u) (b : ∑ i, B i ≤ 4*v) :
    (∑ i, L i) + (∑ i, R i) - 5*(u+v) ≤ 1 := by
  have h := sum_le_sum (s := univ) fun i _ => point i
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,unit] at h
  linarith

theorem swap_group (A B X Y : I → ℝ) (ε : ℝ)
    (nn : ∀ i, 0 ≤ A i ∧ 0 ≤ B i ∧ 0 ≤ X i ∧ 0 ≤ Y i)
    (swap : ∀ i, A i*B i = X i*Y i) (bad : ∑ i, X i ≤ ε) (good : ∑ i, Y i ≤ 1) :
    ∑ i, min (A i) (B i) ≤ √ε := by
  have low (i) : min (A i) (B i) ≤ √(X i)*√(Y i) := by
    obtain ⟨a,b,x,_⟩ := nn i
    rw [← sqrt_mul x,← swap]
    apply le_sqrt_of_sq_le
    rcases le_total (A i) (B i) with h|h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  apply (sum_le_sum (s := univ) fun i _ => low i).trans
  apply (Real.sum_sqrt_mul_sqrt_le univ (fun i => (nn i).2.2.1) (fun i => (nn i).2.2.2)).trans
  simpa using mul_le_mul (sqrt_le_sqrt bad) (sqrt_le_sqrt good) (sqrt_nonneg _) (sqrt_nonneg _)

theorem three_groups (A B X Y : Fin 3 → I → ℝ) (ε : ℝ)
    (nn : ∀ j i, 0 ≤ A j i ∧ 0 ≤ B j i ∧ 0 ≤ X j i ∧ 0 ≤ Y j i)
    (swap : ∀ j i, A j i*B j i = X j i*Y j i)
    (bad : ∀ j, ∑ i, X j i ≤ ε) (good : ∀ j, ∑ i, Y j i ≤ 1) :
    ∑ j, ∑ i, min (A j i) (B j i) ≤ 3*√ε := by
  simpa using sum_le_sum (s := univ) fun j _ =>
    swap_group _ _ _ _ ε (nn j) (swap j) (bad j) (good j)

theorem robust_margin {ε : ℝ} (_nonneg : 0 ≤ ε) (small : ε ≤ 1/50) :
    1 + 1/12 < 8/5 - 4*ε - 3*√ε := by
  have h : √ε ≤ 1/7 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  linarith

theorem information_floor {ε u v p q I : ℝ} (lo : 0 ≤ ε) (hi : ε ≤ 1/50)
    (cost : 8/5 - 4*ε - 3*√ε - (p+q) - 5*(u+v) ≤ 1)
    (bad : p+q ≤ I+1/48) (sq : u^2+v^2 ≤ I) : 1/100000 ≤ I := by
  by_contra! h
  have t : u+v < 1/200 := by nlinarith [sq_nonneg (u-v)]
  linarith [robust_margin lo hi]

-- Quantitative form for two banks. The budget J is in nats and the
-- normalizations absorb the split probabilities and the sampling density.
theorem adaptive_linear (n J ε u v p q α β : ℝ)
    (size : 0 < n) (unit : 0 ≤ J) (lo : 0 ≤ ε) (hi : ε ≤ 1/50)
    (joint : 8/5 - 4*ε - 3*√ε - (p+q) - 5*(u+v) ≤ 1)
    (event : n*(p+q) ≤ α*J+n/48) (bias : n*(u^2+v^2) ≤ β*J)
    (a : 0 ≤ α) (_b : 0 ≤ β) :
    n ≤ 100000*(α+β)*J := by
  have r : p+q ≤ (α+β)*J/n+1/48 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ size]
    nlinarith
  have s : u^2+v^2 ≤ (α+β)*J/n := by rw [le_div_iff₀ size]; nlinarith
  have k := (le_div_iff₀ size).mp (information_floor lo hi joint r s)
  linarith

theorem splice_support {C : Type} [Fintype C] (a b : C → ℝ)
    (ha : 0 < ∏ i, a i) (hb : 0 < ∏ i, b i)
    (nn : ∀ i, 0 ≤ a i ∧ 0 ≤ b i) (takeLeft : C → Bool) :
    0 < ∏ i, if takeLeft i then a i else b i := by
  apply prod_pos
  intro i hi
  split
  · exact lt_of_le_of_ne (nn i).1 (fun e => ha.ne' (prod_eq_zero hi e.symm))
  exact lt_of_le_of_ne (nn i).2 (fun e => hb.ne' (prod_eq_zero hi e.symm))

theorem conditional_swap {C : Type} [Fintype C] (a b : C → ℝ) (takeLeft : C → Bool) :
    (∏ i, a i)*(∏ i, b i) =
      (∏ i, if takeLeft i then a i else b i)*(∏ i, if takeLeft i then b i else a i) := by
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  split <;> simp [mul_comm]

theorem pivot_pair (a b c x y z d : ℝ)
    (nn : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ d)
    (rank : a*d = b*c ∧ x*d = y*z) :
    singletonMean a b c + singletonMean x y z - 5/4*(variation a b c + variation x y z)
      ≤ d + min a x := by
  obtain ⟨ha,hb,hc,hx,hy,hz,hd⟩ := nn
  have l := le_trans (le_max_right _ _) (pivot a b c d ha hb hc hd rank.1).2
  have r := le_trans (le_max_right _ _) (pivot x y z d hx hy hz hd rank.2).2
  rw [le_min_iff] at l r
  rcases le_total a x with h|h
  · rw [min_eq_left h]; linarith
  rw [min_eq_right h]; linarith

-- Padding the three splice classes with zero mass permits one common index.
theorem robust_charge (a b c x y z d s t : Fin 3 → I → ℝ) (ε u v : ℝ)
    (nn : ∀ j i, 0 ≤ a j i ∧ 0 ≤ b j i ∧ 0 ≤ c j i ∧ 0 ≤ x j i ∧ 0 ≤ y j i ∧
      0 ≤ z j i ∧ 0 ≤ d j i)
    (rank : ∀ j i, a j i*d j i = b j i*c j i ∧ x j i*d j i = y j i*z j i)
    (swap : ∀ j i, a j i*x j i = s j i*t j i)
    (pos : ∀ j i, 0 ≤ s j i ∧ 0 ≤ t j i)
    (bad : ∀ j, ∑ i, s j i ≤ ε) (good : ∀ j, ∑ i, t j i ≤ 1)
    (unit : ∑ j, ∑ i, d j i ≤ 1)
    (left : ∑ j, ∑ i, variation (a j i) (b j i) (c j i) ≤ 4*u)
    (right : ∑ j, ∑ i, variation (x j i) (y j i) (z j i) ≤ 4*v) :
    (∑ j, ∑ i, singletonMean (a j i) (b j i) (c j i)) +
      (∑ j, ∑ i, singletonMean (x j i) (y j i) (z j i)) - 5*(u+v) ≤ 1+3*√ε := by
  have ov := three_groups a x s t ε
    (fun j i => ⟨(nn j i).1,(nn j i).2.2.2.1,pos j i⟩) swap bad good
  have total := sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun i _ =>
    pivot_pair _ _ _ _ _ _ _ (nn j i) (rank j i)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at total
  linarith

end RhoFloor.Track113
