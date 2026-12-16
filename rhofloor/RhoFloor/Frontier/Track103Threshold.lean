module
public import RhoFloor.Frontier.Track103Rectangles

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

abbrev MatrixCost := (q : ℕ) → (Fin q → Fin q → Bool) → ℕ → ℝ

def worst (v : MatrixCost) (q T : ℕ) : ℝ :=
  if h : 1 ≤ T then
    univ.sup' univ_nonempty fun B : Fin q → Fin q → Bool =>
      (Icc 1 T).inf' (nonempty_Icc.mpr h) fun t => v q B t / ((t:ℝ)*q)
  else 0

theorem maximizing {v : MatrixCost} {q T : ℕ} (ht : 1 ≤ T) :
    ∃ B, ∀ t ∈ Icc 1 T, worst v q T ≤ v q B t / ((t:ℝ)*q) := by
  unfold worst
  rw [dite_eq_left ht]
  obtain ⟨B,_,h⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin q → Fin q → Bool))
    (fun B => (Icc 1 T).inf' (nonempty_Icc.mpr ht) fun t => v q B t / ((t:ℝ)*q))
  exact ⟨B,fun t h' => h.le.trans (inf'_le _ h')⟩

theorem common_batch {v : MatrixCost} {q T : ℕ} (ht : 1 ≤ T)
    (B : Fin q → Fin q → Bool)
    (repeatPin : ∀ t ∈ Icc 1 T, v q B T / ((T:ℝ)*q) ≤ 2*(v q B t / ((t:ℝ)*q))) :
    v q B T / ((T:ℝ)*q) ≤ 2*worst v q T := by
  unfold worst
  rw [dite_eq_left ht]
  obtain ⟨t,h,e⟩ := exists_mem_eq_inf' (nonempty_Icc.mpr ht) fun t => v q B t / ((t:ℝ)*q)
  apply (repeatPin t h).trans
  rw [← e]
  exact mul_le_mul_of_nonneg_left (le_sup' (fun M => (Icc 1 T).inf' (nonempty_Icc.mpr ht) fun t => v q M t / ((t:ℝ)*q)) (mem_univ B)) (by norm_num)

def aspectLimit (q : ℕ) := max 1 ⌊√(logb 2 q)⌋₊

def searchBox (q : ℕ) := Icc 1 (aspectLimit q) ×ˢ Icc 2 q

theorem search_nonempty {q : ℕ} (hq : 16 ≤ q) : (searchBox q).Nonempty :=
  ⟨(1,2),mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl,le_max_left ..⟩,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩⟩

def Psi (R : ℕ → ℕ → ℕ) (q : ℕ) : ℝ :=
  if h : 16 ≤ q then 100 * (searchBox q).inf' (search_nonempty h)
    (fun pair => denseBill q pair.2 pair.1 (rankBill R pair.2 pair.1)) else 0

theorem sufficient_threshold {v : MatrixCost} {q : ℕ} (hq : 16 ≤ q)
    (R : ℕ → ℕ → ℕ)
    (network : ∀ k ∈ Icc 1 (aspectLimit q), ∀ b ∈ Icc 2 q, ∀ B,
      v q B (q^k) / (((q^k : ℕ):ℝ)*q) ≤ 100*denseBill q b k (rankBill R b k)) :
    worst v q (q^aspectLimit q) ≤ Psi R q := by
  have p : 1 ≤ q := by omega
  unfold worst Psi
  rw [dite_eq_left hq,dite_eq_left (Nat.one_le_pow _ _ p)]
  obtain ⟨⟨k,b⟩,h,e⟩ := exists_mem_eq_inf' (search_nonempty hq)
    (fun pair => denseBill q pair.2 pair.1 (rankBill R pair.2 pair.1))
  obtain ⟨hk,hb⟩ := mem_product.mp h
  rw [e]
  apply sup'_le
  intro B _
  have m : q^k ∈ Icc 1 (q^aspectLimit q) :=
    mem_Icc.mpr ⟨Nat.one_le_pow _ _ p,pow_le_pow_right₀ p (mem_Icc.mp hk).2⟩
  exact (inf'_le _ m).trans (network k hk b hb B)

theorem book_floor (R : ℕ → ℕ → ℕ) {q : ℕ} (hq : 16 ≤ q) :
    (2:ℝ)^(1+√(logb 2 q)) ≤ Psi R q := by
  unfold Psi
  rw [dite_eq_left hq]
  apply le_trans _ (le_mul_of_one_le_left _ (by norm_num : (1:ℝ) ≤ 100))
  · apply le_inf'
    rintro ⟨k,b⟩ h
    obtain ⟨hk,hb⟩ := mem_product.mp h
    have b2 : 2 ≤ b := (mem_Icc.mp hb).1
    have hbill : (b:ℝ)^shape k ≤ rankBill R b k :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
    have r := (rpow_pos_of_pos (show (0:ℝ) < b by positivity) _).trans_le hbill
    apply (le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2)
      (show 0 < denseBill q b k (rankBill R b k) by unfold denseBill; positivity)).mp
    exact dense_obstruction hq b2 (mem_Icc.mp hk).1 hbill
  · apply le_inf'
    intro a _
    unfold denseBill
    positivity

theorem super_polylog (R : ℕ → ℕ → ℕ) (α : ℝ) (ha : 0 < α) :
    ∀ᶠ q : ℕ in atTop, 16 ≤ q ∧ 1 < (logb 2 q)^α ∧ (logb 2 q)^α < Psi R q := by
  have lim := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).const_mul_left
    (α/log 2)).tendsto_div_nhds_zero
  have top := (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 16,top.eventually (eventually_gt_atTop 1),
    top.eventually (lim.eventually (gt_mem_nhds zero_lt_one))] with q hq big h
  let W := logb 2 q
  change 1 < W at big
  have hw : 0 < W := by linarith
  change (α/log 2 * log W)/W^((1:ℝ)/2) < 1 at h
  rw [div_lt_iff₀ (by positivity),one_mul,← sqrt_eq_rpow] at h
  refine ⟨hq,one_lt_rpow big ha,lt_of_lt_of_le ?_ (book_floor R hq)⟩
  apply (logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2) (by positivity : 0 < W^α)).mp
  change logb 2 (W^α) < 1+√W
  rw [logb,log_rpow hw]
  linarith only [h,show α/log 2 * log W = α*log W/log 2 by ring]

theorem clog_bound {q b : ℕ} (hq : 16 ≤ q) (hb : 2 ≤ b) :
    (Nat.clog b q : ℝ) ≤ 1 + logb 2 q := by
  have h : (2:ℝ)^(Nat.clog b q).pred ≤ q := by
    exact_mod_cast (Nat.pow_le_pow_left hb _).trans (Nat.pow_pred_clog_lt_self b (show 1 < q by omega)).le
  have t := (le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (by positivity : 0 < (q:ℝ))).mpr
    (show (2:ℝ)^((Nat.clog b q).pred:ℝ) ≤ q by rwa [rpow_natCast])
  have p := Nat.clog_pos hb (show 1 < q by omega)
  have e : ((Nat.clog b q).pred:ℝ) + 1 = Nat.clog b q := by
    exact_mod_cast (show (Nat.clog b q).pred + 1 = _ by rw [Nat.pred_eq_sub_one]; omega)
  linarith

theorem subpower (R : ℕ → ℕ → ℕ)
    (fixed : ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → ∃ b : ℕ, 2 ≤ b ∧
      (rankBill R b k : ℝ) ≤ (b:ℝ)^(shape k+η))
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ q : ℕ in atTop, Psi R q ≤ (q:ℝ)^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have kp : 0 < (k:ℝ) := (by positivity : (0:ℝ) < 1/ε).trans hk
  have kn : 1 ≤ k := by exact_mod_cast (show 0 < k by exact_mod_cast kp)
  have small : 1/(4*(k:ℝ))+ε/4 ≤ ε/2 := by
    rw [div_lt_iff₀ he] at hk
    field_simp
    linarith
  obtain ⟨b,hb,rank⟩ := fixed k kn (ε/4) (by positivity)
  let D := (b:ℝ)^(k+1)
  let A := (b:ℝ)^(shape k+ε/4)
  have pd : 0 ≤ D := by unfold D; positivity
  have pa : 0 ≤ A := by unfold A; positivity
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  have u := (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp t
  have lim := ((isLittleO_log_rpow_atTop (by linarith : 0 < ε/2)).const_mul_left
    (100*(6*D+2)*A/log 2)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop 16,eventually_ge_atTop b,u.eventually (eventually_ge_atTop 1),
    (tendsto_sqrt_atTop.comp u).eventually (eventually_ge_atTop (k:ℝ)),
    t.eventually (lim.eventually (gt_mem_nhds zero_lt_one))] with q hq qb w big h
  change 1 ≤ logb 2 q at w
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have mem : (k,b) ∈ searchBox q := mem_product.mpr
    ⟨mem_Icc.mpr ⟨kn,le_max_of_le_right (Nat.le_floor big)⟩,mem_Icc.mpr ⟨hb,qb⟩⟩
  unfold Psi
  rw [dite_eq_left hq]
  apply (mul_le_mul_of_nonneg_left (inf'_le _ mem) (by norm_num : (0:ℝ) ≤ 100)).trans
  apply (mul_le_mul_of_nonneg_left (fixed_budget hq hb kn (by positivity) rank)
    (by norm_num : (0:ℝ) ≤ 100)).trans
  change 100*(6*D+2)*A/log 2 * log q/(q:ℝ)^(ε/2) < 1 at h
  rw [div_lt_iff₀ (by positivity),one_mul] at h
  have l : 100*(6*D+2)*A*logb 2 q < (q:ℝ)^(ε/2) := by
    rw [logb,← mul_div_assoc,← div_mul_eq_mul_div]; exact h
  have term : 100*((3*(Nat.clog b q:ℝ)*D+2)*A) ≤ (q:ℝ)^(ε/2) := by
    apply le_trans _ l.le
    linarith only [mul_le_mul_of_nonneg_right (clog_bound hq hb) (mul_nonneg pd pa),
      mul_le_mul_of_nonneg_right w pa,mul_le_mul_of_nonneg_right w (mul_nonneg pd pa)]
  rw [← mul_assoc]
  apply (mul_le_mul term (rpow_le_rpow_of_exponent_le q1 small) (by positivity) (by positivity)).trans_eq
  rw [← rpow_add (by positivity : (0:ℝ) < q),add_halves]

end RhoFloor.Track103
