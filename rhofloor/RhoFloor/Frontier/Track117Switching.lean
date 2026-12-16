module
public import RhoFloor.Frontier.Track117Adaptive

@[expose] public section
noncomputable section
namespace RhoFloor.Track117
open Finset Real Track113
open scoped Classical

variable {R T : Type} [Fintype R]

theorem hide_singleton (w : ℕ) (allowed : Finset T) (deny : Finset T)
    (size : allowed.card = w+1) (width : deny.card ≤ w) : ∃ i ∈ allowed, i ∉ deny :=
  exists_mem_notMem_of_card_lt_card (by omega)

theorem recover_first (admissible modified : ℕ → Prop) (k : ℕ)
    (earlier : ∀ j < k, ¬admissible j) (shrink : ∀ j, modified j → admissible j)
    (kept : modified k) : IsLeast {i | modified i} k := by
  exact ⟨kept,fun i h => le_of_not_gt fun lt => earlier i lt (shrink i h)⟩

abbrev Record (w q : ℕ) := Fin q → Fin w × Fin (w+1) × Bool × Bool

theorem record_count (w q : ℕ) : Fintype.card (Record w q) = (4*w*(w+1))^q := by
  simp only [Record,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
  congr 1; ring

theorem batch_range (k t q w : ℕ) (before : k < t) (after : t ≤ k+q) (width : q ≤ w) :
    k+q ∈ Ico t (t+w) := mem_Ico.mpr ⟨after,by omega⟩

theorem mass_ratio (p : ℝ) (hp : p < 1) (a b q : ℕ) :
    p^(a+q)*(1-p)^b = (p/(1-p))^q*(p^a*(1-p)^(b+q)) := by
  rw [div_pow,pow_add,pow_add]
  have : 1-p ≠ 0 := by linarith
  field_simp

def switchBase (w : ℕ) (p : ℝ) := (4*(w:ℝ)*(w+1))*(p/(1-p))

-- The decoder is allowed to return an arbitrary value on invalid records.
theorem compressed_mass (w q : ℕ) (p : ℝ) (hp : 0 < p) (small : p < 1)
    (weight : R → ℝ) (pos : ∀ r, 0 ≤ weight r) (unit : ∑ r, weight r = 1)
    (bad : Finset R) (code : R → R × Record w q) (decode : R × Record w q → R)
    (restore : ∀ r ∈ bad, decode (code r) = r)
    (ratio : ∀ r ∈ bad, weight r = (p/(1-p))^q * weight (code r).1) :
    ∑ r ∈ bad, weight r ≤ switchBase w p ^ q := by
  have inj : Set.InjOn code ↑bad := by
    intro x hx y hy e
    exact (restore x hx).symm.trans ((congrArg decode e).trans (restore y hy))
  let f := fun v : R × Record w q => (p/(1-p))^q*weight v.1
  have sub := sum_le_sum_of_subset_of_nonneg (subset_univ (bad.image code))
    (f := f) (fun i _ _ => mul_nonneg (pow_nonneg (div_nonneg hp.le (sub_nonneg.mpr small.le)) _) (pos _))
  rw [sum_image inj] at sub
  rw [sum_congr rfl ratio]
  apply sub.trans_eq
  rw [Fintype.sum_prod_type]
  simp only [f,sum_const,card_univ,nsmul_eq_mul,record_count,← mul_sum,unit,switchBase]
  push_cast
  rw [mul_pow (4*(w:ℝ)*(w+1))]
  ring

theorem switching_bound (w t : ℕ) (p : ℝ) (hp : 0 < p) (small : p < 1)
    (weight : R → ℝ) (pos : ∀ r, 0 ≤ weight r) (unit : ∑ r, weight r = 1)
    (long : Finset R) (length : R → ℕ) (batch : ∀ r ∈ long, length r ∈ Ico t (t+w))
    (code : ∀ q, R → R × Record w q) (decode : ∀ q, R × Record w q → R)
    (restore : ∀ r ∈ long, decode (length r) (code (length r) r) = r)
    (ratio : ∀ r ∈ long, weight r = (p/(1-p))^(length r) * weight (code (length r) r).1) :
    ∑ r ∈ long, weight r ≤ ∑ q ∈ Ico t (t+w), switchBase w p ^ q := by
  rw [← sum_fiberwise_of_maps_to batch weight]
  apply sum_le_sum
  intro q _
  apply compressed_mass _ _ _ hp small weight pos unit _ (code q) (decode q)
  · intro r hr
    obtain ⟨h,rfl⟩ := mem_filter.mp hr
    exact restore r h
  intro r hr
  obtain ⟨h,rfl⟩ := mem_filter.mp hr
  exact ratio r h

theorem switch_tail (w t : ℕ) (p : ℝ) (pos : 0 ≤ switchBase w p) (small : switchBase w p ≤ 1/2) :
    ∑ q ∈ Ico t (t+w), switchBase w p ^ q ≤ w*(1/2:ℝ)^t := by
  have h (q) (hq : q ∈ Ico t (t+w)) : switchBase w p ^ q ≤ (1/2:ℝ)^t :=
    (pow_le_pow_left₀ pos small _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_Ico.mp hq).1)
  simpa using sum_le_sum h

theorem live_moment (p : ℝ) (M : ℕ) :
    (∑ flags : Fin M → Bool, mass (fun _ => p) flags * (1/2:ℝ)^(tickets flags)) =
      (1-p/2)^M := by
  simp only [mass,tickets,← Finset.prod_pow_eq_pow_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin M) (v : Bool) => coin p v * (1/2:ℝ)^v.toNat)]
  simp [coin]
  ring

theorem probe_budget (M d L heavy hits fast : ℕ) (budget : L*heavy ≤ 2*(M*d))
    (room : 8*d ≤ L) (pos : 0 < L) (many : M ≤ 2*hits) (cover : hits ≤ heavy+fast) :
    M ≤ 4*fast := by
  have h : 4*heavy ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ pos
    nlinarith [Nat.mul_le_mul_left M room]
  omega

theorem hit_union (Q k : ℕ) (p : ℝ) (weight : R → ℝ) (pos : ∀ r, 0 ≤ weight r)
    (times : R → Finset (Fin Q))
    (joint : ∀ a : Finset (Fin Q), a.card = k → ∑ r, (if a ⊆ times r then weight r else 0) ≤ p^k) :
    ∑ r, (if k ≤ (times r).card then weight r else 0) ≤ Q.choose k * p^k := by
  let sets := powersetCard k (univ : Finset (Fin Q))
  have le (r) : (if k ≤ (times r).card then weight r else 0) ≤
      ∑ a ∈ sets, if a ⊆ times r then weight r else 0 := by
    have nn (a : Finset (Fin Q)) (_ : a ∈ sets) : 0 ≤ if a ⊆ times r then weight r else 0 := by
      split; exact pos _; exact le_rfl
    split
    next h =>
      obtain ⟨a,sub,sz⟩ := exists_subset_card_eq h
      have ha : a ∈ sets := mem_powersetCard.mpr ⟨subset_univ _,sz⟩
      simpa [sub] using single_le_sum nn ha
    exact sum_nonneg nn
  apply (sum_le_sum fun r _ => le r).trans
  rw [sum_comm]
  simpa [sets] using sum_le_sum (s := sets) (fun a ha => joint a (mem_powersetCard.mp ha).2)

theorem free_coins (m : ℕ) (guess : Fin m → Bool) :
    (∑ bits : Fin m → Bool, (if bits = guess then (1/2:ℝ)^m else 0)) = (1/2:ℝ)^m := by simp

theorem adaptive_depth (s t M : ℕ) (cost : Fin M → Fin s → ℕ) (cap : ∀ x i, cost x i ≤ t) :
    ∑ x, ∑ i, cost x i ≤ M*(s*t) := by
  simpa using sum_le_sum (s := univ) (fun x _ =>
    sum_le_sum (s := univ) (fun i _ => cap x i))

end RhoFloor.Track117
