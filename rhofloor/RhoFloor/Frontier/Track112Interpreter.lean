module
public import RhoFloor.Frontier.Track112Diagonal

@[expose] public section
noncomputable section
namespace RhoFloor.Track112
open Finset Track105
open scoped Classical

open Filter Topology Real

def childWidth (C m c : ℕ) := C*m+Nat.clog 2 ((m+2)^5)+c

theorem tag_retrieval {I J X : Type} (code : I → J → Bool) (answer : X → Bool) :
    ∃ child : (I × J) ⊕ X → Bool,
      (∀ i j, child (.inl (i,j)) = code i j) ∧ (∀ x, child (.inr x) = answer x) :=
  ⟨Sum.elim (Function.uncurry code) answer,fun _ _ => rfl,fun _ => rfl⟩

theorem sentinel_injective (i j x y : ℕ) (hx : x < 2^i) (hy : y < 2^j)
    (e : 2^i+x = 2^j+y) : i = j ∧ x = y := by
  have h : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      rw [pow_succ] at this; omega
    · exact h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [pow_succ] at this; omega
  subst j; exact ⟨rfl,by omega⟩

theorem child_overhead (c : ℕ) : Tendsto
    (fun m : ℕ => ((Nat.clog 2 ((m+2)^5) : ℝ)+c)/m) atTop (𝓝 0) := by
  have tl : Tendsto (fun m : ℕ => log ((m:ℝ)+2)/m) atTop (𝓝 0) := by
    have h := (tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
      (show Tendsto (fun m : ℕ => (m:ℝ)+2) atTop atTop from
        tendsto_atTop_mono (fun _ => by simp) tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using h
  have upper := (tl.const_mul (5/log 2)).add
    (tendsto_const_div_atTop_nhds_zero_nat ((1:ℝ)+c))
  rw [mul_zero,zero_add] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [eventually_ge_atTop 1] with m hm
  let a := Nat.clog 2 ((m+2)^5)
  have p : 0 < a := Nat.clog_pos (by decide) (one_lt_pow₀ (by omega) (by decide))
  have h : (2:ℝ)^a.pred ≤ ((m:ℝ)+2)^5 := by
    exact_mod_cast (Nat.pow_pred_clog_lt_self 2
      (show 1 < (m+2)^5 from one_lt_pow₀ (by omega) (by decide))).le
  have b := log_le_log (by positivity) h
  rw [log_pow,log_pow] at b
  have e : (a.pred:ℝ)+1 = a := by exact_mod_cast Nat.succ_pred_eq_of_pos p
  rw [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_mul_eq_mul_div]
  have h₂ : (a.pred:ℝ) ≤ 5*log ((m:ℝ)+2)/log 2 :=
    (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr (by norm_num at b; exact b)
  change (a:ℝ)+c ≤ _
  linarith

theorem width_ratio (C c : ℕ) (r : ℕ → ℕ) (rem : ∀ m, r m ≤ C) :
    Tendsto (fun m : ℕ => (childWidth C m c : ℝ)/((C+1 : ℝ)*m+r m)) atTop
      (𝓝 ((C:ℝ)/(C+1))) := by
  have small : Tendsto (fun m : ℕ => (r m : ℝ)/m) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (C:ℝ))
      (Eventually.of_forall fun m => by positivity)
      (Eventually.of_forall fun m => by gcongr; exact rem m)
  have t := ((child_overhead c).const_add (C:ℝ)).div
    (small.const_add ((C:ℝ)+1)) (by positivity)
  rw [add_zero,add_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [childWidth,Nat.cast_add,Nat.cast_mul]
  simp only [Pi.div_apply]
  field_simp
  ring

theorem shared_bottom (α v : ℝ) (pos : 0 ≤ α) (w : ℕ → ℝ) (start : w 0 = v)
    (step : ∀ i, w (i+1) ≤ α*w i) (C L : ℝ) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (j : ℕ) : C*w j*L ≤ C*α^j*v*L ∧ C*w j ≤ C*α^j*v := by
  have b : w j ≤ α^j*v := by
    induction j with
    | zero => simp [start]
    | succ j ih => exact (step j).trans (by rw [pow_succ',mul_assoc]; gcongr)
  rw [mul_assoc C _ v]
  exact ⟨by gcongr,by gcongr⟩

theorem shared_time (v c : ℕ) (T : ℕ → ℕ) (bottom : T 0 ≤ v^c)
    (step : ∀ i, T (i+1) ≤ v^c*T i) (j : ℕ) : T j ≤ v^(c*(j+1)) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    apply (step j).trans
    rw [Nat.mul_succ c (j+1),pow_add,mul_comm]
    exact Nat.mul_le_mul_right _ ih

-- A fixed index must eventually reproduce the gap in the joint bounded-advice list.
def shortTables (I : ℕ → ℕ → ℕ → ℕ) (n B : ℕ) :=
  (range (n+1) ×ˢ range (2^(B*n+1))).image fun p => I n p.1 p.2

theorem joint_gap (I : ℕ → ℕ → ℕ → ℕ) (B n : ℕ)
    (large : B+10 ≤ n) :
    ∃ y < 2^(2^n), y ∉ shortTables I n B := by
  have sq : n^2 ≤ 2^n := by
    have h (m : ℕ) (big : 10 ≤ m) : m^2 ≤ 2^m := by
      induction m,big using Nat.le_induction with
      | base => decide
      | succ i hi ih => rw [pow_succ 2]; nlinarith
    exact h n (by omega)
  have h : #(shortTables I n B) < #(range (2^(2^n))) := by
    apply lt_of_le_of_lt card_image_le
    rw [card_product,card_range,card_range,card_range]
    have b : n+1 ≤ 2^n := by nlinarith
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ b)
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by nlinarith)
  obtain ⟨y,hy,m⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨y,mem_range.mp hy,m⟩

theorem advice_diverges (I : ℕ → ℕ → ℕ → ℕ) (len : ℕ → ℕ)
    (universal : ∀ B, ∃ i, ∀ᶠ n in atTop, ∀ z, (z ∉ shortTables I n B ∧
      z < 2^(2^n) ∧ ∀ w < z, w ∈ shortTables I n B) →
      len n ≤ B*n → ∃ code < 2^(len n+1), I n i code = z) :
    Tendsto (fun n => (len n : ℝ)/n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro bound
  obtain ⟨B,hB⟩ := exists_nat_gt bound
  obtain ⟨i,works⟩ := universal B
  filter_upwards [works,eventually_ge_atTop i,eventually_ge_atTop (B+10)] with n h hi hn
  have miss : ∃ y, y ∉ shortTables I n B ∧ y < 2^(2^n) := by
    obtain ⟨y,l,e⟩ := joint_gap I B n hn
    exact ⟨y,e,l⟩
  let y := Nat.find miss
  obtain ⟨gap,lt⟩ := Nat.find_spec miss
  have gt : B*n < len n := by
    by_contra! le
    obtain ⟨z,hz,eq⟩ := h y ⟨gap,lt,fun w hw => by
      by_contra bad; exact Nat.find_min miss hw ⟨bad,hw.trans lt⟩⟩ le
    exact gap (mem_image.mpr ⟨(i,z),mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_range.mpr (hz.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))⟩,eq⟩)
  apply hB.le.trans
  rw [le_div_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n)]
  exact_mod_cast gt.le

end RhoFloor.Track112
