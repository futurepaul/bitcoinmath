module

public import RhoFloor.AlmanSuperlogRigidityFloor
public import RhoFloor.RangeAvoidanceDeepFloor
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace RhoFloor.Track57
open AlmanSuperlogRigidityFloor RangeAvoidanceDeepFloor Finset
open scoped Matrix Polynomial
noncomputable section

/-! The two terms of the moment estimate are bounded separately by the same
dyadic number. Neither one needs to dominate the other. -/

def width (B M : ℕ) := B * (M - 1) / (2 * M - 1) - 3

def signalCost (B M : ℕ) := 2 * (B / (32 * M) + 1)

def fraction (B M k : ℕ) : ℝ := B / (128 * (M : ℝ) * k)

variable {B M k p d r : ℕ}

theorem width_budget (hm : 2 ≤ M) (hb : 64 * M ≤ B) :
    2 * width B M + signalCost B M < B ∧
    2 * width B M + 6 ≤ B ∧
    (B - width B M) + 2 * (width B M + 1) * M ≤ B * M := by
  let q := B * (M - 1) / (2 * M - 1)
  have hq : 3 ≤ q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*M-1)).mpr
    exact le_trans (by omega : 3 * (2*M-1) ≤ B) (Nat.le_mul_of_pos_right _ (by omega))
  have eq : width B M + 3 = q := by unfold width; omega
  have h := Nat.div_mul_le_self (B * (M - 1)) (2 * M - 1)
  change q * _ ≤ _ at h
  rw [← eq, Nat.mul_sub, Nat.mul_sub] at h
  have hs : (width B M + 3) * (2*M) - (width B M + 3) * 1 + (width B M + 3) =
      (width B M + 3) * (2*M) := by
    rw [mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega))]
  have ht : B * 1 ≤ B * M := Nat.mul_le_mul_left _ (by omega)
  have lin : 2*M*(width B M + 3) + B ≤ B*M + (width B M + 3) := by
    linarith [Nat.sub_add_cancel ht]
  have h2 : 2 * width B M + 6 ≤ B := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*M-1 by omega)
    have h3 := Nat.sub_add_cancel (show 1 ≤ 2*M by omega)
    nlinarith [congrArg (fun z => z * (2 * width B M + 6)) h3,
      congrArg (fun z => z * B) h3]
  refine ⟨?_, h2, ?_⟩
  · have hc := Nat.div_mul_le_self B (32*M)
    apply Nat.lt_of_mul_lt_mul_left (a := 2*M)
    unfold signalCost
    nlinarith
  · linarith [Nat.sub_add_cancel (show width B M ≤ B by omega)]

theorem width_small (hm : 2 ≤ M) (hb : 64 * M ≤ B) (hp : 2 ^ B ≤ p)
    (hi : d * k ≤ 2 ^ width B M) : (2 * d * k) ^ 2 ≤ p := by
  have h := (width_budget hm hb).2.1
  rw [mul_assoc]
  calc
    _ ≤ (2 * 2 ^ width B M) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hi) _
    _ = 2 ^ ((width B M + 1)*2) := by rw [pow_mul, pow_succ 2 (width B M), mul_comm 2]
    _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ p := hp

theorem signal_budget (hm : 2 ≤ M) (hb : 64 * M ≤ B) (lo : B ≤ 16 * M * k) :
    0 < fraction B M k ∧ fraction B M k ≤ 1/8 ∧
    (2 ^ signalCost B M : ℝ)⁻¹ ≤ (1 - 2 * fraction B M k) ^ k := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at lo; omega
  have hB : 0 < B := by omega
  have hM : 0 < M := by omega
  have h0 : 0 < fraction B M k := by unfold fraction; positivity
  have h8 : fraction B M k ≤ 1/8 := by
    unfold fraction
    have l : (B : ℝ) ≤ 16 * M * k := by exact_mod_cast lo
    field_simp
    linarith
  refine ⟨h0,h8,?_⟩
  let x := fraction B M k
  have hx : 0 < 1 - 2*x := by dsimp [x]; linarith
  have hstep : (1 - 2*x)⁻¹ ≤ Real.exp (4*x) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀ hx]
    dsimp [x]
    nlinarith
  let n := B / (32*M) + 1
  have hn : B < n * (32*M) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 32*M)).mp (Nat.lt_succ_self _)
  have harg : (k : ℝ) * (4*x) ≤ n := by
    have hr : (B : ℝ) < (n : ℝ) * (32*M) := by exact_mod_cast hn
    dsimp [x, fraction]
    field_simp
    linarith
  rw [inv_le_comm₀ (by positivity) (pow_pos hx _), ← inv_pow]
  calc
    _ ≤ Real.exp (4*x) ^ k := pow_le_pow_left₀ (by positivity) hstep _
    _ = Real.exp (k * (4*x)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (n * (1:ℝ)) := Real.exp_le_exp.mpr (by simpa using harg)
    _ ≤ ((2:ℝ)^2)^n := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _
    _ = _ := (pow_mul _ 2 n).symm

theorem rank_budget (hm : 2 ≤ M) (hb : 64 * M ≤ B) (hk : 0 < k) :
    k*B/16 + 1 + (signalCost B M + 1) * (2 * (2 * (M*k))) ≤ (B - width B M) * k := by
  have hw := (width_budget hm hb).2.1
  have hq := Nat.div_mul_le_self B (32*M)
  have h : 16 * ((signalCost B M + 1) * (4*M)) + B + 16 ≤ 16 * (B - width B M) := by
    unfold signalCost
    nlinarith [Nat.sub_add_cancel (show width B M ≤ B by omega)]
  nlinarith [Nat.mul_le_mul_right k h, Nat.div_mul_le_self (k*B) 16]

private theorem tail_bound {ε : ℝ} (hm : 2 ≤ M) (hb : 64 * M ≤ B) (hp : 2 ^ B ≤ p)
    (he : 0 ≤ ε) (hu : ε ≤ (2:ℝ)^(width B M + 1) / Real.sqrt p) :
    ε ^ (2 * (M*k)) ≤ 1 / (2:ℝ)^((B - width B M)*k) := by
  have hpos : 0 < (p : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hp)
  have h := (width_budget hm hb).2.2
  have h1 : (ε ^ 2)^M ≤ 1 / (2:ℝ)^(B - width B M) := by
    apply (pow_le_pow_left₀ (sq_nonneg ε) (pow_le_pow_left₀ he hu 2) M).trans
    rw [div_pow, Real.sq_sqrt hpos.le, div_pow, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← pow_mul, ← pow_mul, ← pow_add]
    apply le_trans _ (pow_le_pow_left₀ (by positivity)
      (show (2:ℝ)^B ≤ p by exact_mod_cast hp) M)
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith
  rw [pow_mul, pow_mul, pow_mul _ (B - width B M), ← one_pow k (M := ℝ), ← div_pow]
  exact pow_le_pow_left₀ (by positivity) h1 _

private theorem choose_bound {n : ℕ} (hk : 0 < k) (hi : k ≤ 2 ^ width B M)
    (hw : width B M ≤ B) (hn : 2^B ≤ n) :
    1 / (n.choose k : ℝ) ≤ 1 / (2:ℝ)^((B - width B M)*k) := by
  have hkn := hi.trans ((Nat.pow_le_pow_right (by decide) hw).trans hn)
  apply one_div_le_one_div_of_le (by positivity)
  apply le_trans _ (choose_ge_pow_div hk hkn)
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (calc
    _ ≤ 2^(B - width B M) * 2 ^ width B M := Nat.mul_le_mul_left _ hi
    _ ≤ n := by rw [← pow_add, Nat.sub_add_cancel hw]; exact hn)

private theorem combine_budget {ε x : ℝ} {n : ℕ} (hm : 2 ≤ M) (hb : 64 * M ≤ B)
    (hk : 0 < k) (hr : r ≤ k*B/16)
    (hs : (2 ^ signalCost B M : ℝ)⁻¹ ≤ x)
    (hc : 1 / (n.choose k : ℝ) ≤ 1 / (2:ℝ)^((B - width B M)*k))
    (ht : ε ^ (2 * (M*k)) ≤ 1 / (2:ℝ)^((B - width B M)*k)) :
    (2:ℝ)^r * (1 / (n.choose k : ℝ) + ε ^ (2 * (M*k))) ≤
    ((1/2:ℝ)*x) ^ (2 * (2 * (M*k))) := by
  have h := rank_budget hm hb hk
  calc
    _ ≤ 2^(r+1) / (2:ℝ)^((B - width B M)*k) := by
      rw [pow_succ, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa only [← add_div, one_add_one_eq_two] using add_le_add hc ht) (by positivity)
    _ ≤ ((2:ℝ)^((signalCost B M + 1)*(2*(2*(M*k)))))⁻¹ := by
      rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by
      rw [pow_mul, ← inv_pow, pow_succ, mul_inv, mul_comm, one_div]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs (by positivity)) _

theorem polyRank_of_overlap {κ : Type} [Fintype κ] [DecidableEq κ] [Fact p.Prime]
    (A : Matrix (ZMod p) κ (ZMod 2)) (hm : 2 ≤ M) (hb : 64 * M ≤ B)
    (hp : 2^B ≤ p) (hn : 2^B ≤ Fintype.card κ) (ev : Even k)
    (lo : B ≤ 16*M*k) (hd : 1 ≤ d) (hi : d*k ≤ 2^width B M) (hr : r ≤ k*B/16)
    (hov : ∀ S T : Finset κ, S.card = k → T.card = k → S ≠ T →
      ‖cInner (encF2 (A *ᵥ subsetVec S)) (encF2 (A *ᵥ subsetVec T))‖ ≤
      ((2*d*k : ℕ) : ℝ) / Real.sqrt p) :
    fraction B M k * (p * (Fintype.card κ : ℝ)) < matrixRigidity A r := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at lo; omega
  have hM : 0 < M := by omega
  have : Nonempty κ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by positivity) hn)
  obtain ⟨h0,h8,hs⟩ := signal_budget hm hb lo
  have hw := (width_budget hm hb).1
  have hi' : k ≤ 2^width B M := (Nat.le_mul_of_pos_left _ hd).trans hi
  have hkn := hi'.trans ((Nat.pow_le_pow_right (by decide) (show width B M ≤ B by omega)).trans hn)
  have hc : ((k*(k-1) : ℕ) : ℝ) < Fintype.card κ * (1 - 2 * fraction B M k)^k := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
    rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
    have h1 : k * (k-1) ≤ 2 ^ (2*width B M) := by
      rw [mul_comm 2, pow_mul, sq]
      exact Nat.mul_le_mul hi' ((Nat.sub_le k 1).trans hi')
    exact_mod_cast (calc
      _ ≤ 2 ^ (2*width B M) * 2 ^ signalCost B M := Nat.mul_le_mul_right _ h1
      _ < 2 ^ B := by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) hw
      _ ≤ _ := hn)
  have he : ((2*d*k : ℕ) : ℝ) / Real.sqrt p ≤ (2:ℝ)^(width B M + 1) / Real.sqrt p := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [pow_succ, mul_comm ((2:ℝ)^_)]
    exact_mod_cast (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hi :
      2*d*k ≤ 2 * 2^width B M)
  have hf := combine_budget hm hb hk hr hs
    (choose_bound hk hi' (by omega) hn) (tail_bound hm hb hp (by positivity) he)
  simpa only [ZMod.card] using f2_weil_overlap_rigidity_master A _ _ r k (2*(M*k))
    h0.le (by linarith) (by positivity) ev hk hkn (by positivity) hov hc hf

theorem polyLegendreMatrix_polyRank_logSq_rigidity [Fact p.Prime]
    {κ : Type} [Fintype κ] [DecidableEq κ] (P : κ → Polynomial (ZMod p))
    (hd : 1 ≤ d) (mon : ∀ y, (P y).Monic) (deg : ∀ y, (P y).natDegree = d)
    (irr : ∀ y, Irreducible (P y)) (inj : Function.Injective P)
    (hm : 2 ≤ M) (hb : 64 * M ≤ B) (hp : 2^B ≤ p) (hn : 2^B ≤ Fintype.card κ)
    (ev : Even k) (lo : B ≤ 16*M*k) (hi : d*k ≤ 2^width B M) (hr : r ≤ k*B/16) :
    fraction B M k * (p * (Fintype.card κ : ℝ)) < matrixRigidity (polyLegendreMatrix p P) r := by
  have hp3 : 3 ≤ p := le_trans (by decide : 3 ≤ 2^2)
    ((Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ B)).trans hp)
  exact polyRank_of_overlap _ hm hb hp hn ev lo hd hi hr fun _ _ =>
    polyLegendreMatrix_overlap_le hp3 P d hd mon deg irr inj (width_small hm hb hp hi)

theorem legendreHankelF2_polyRank_logSq_rigidity [Fact p.Prime] (hm : 2 ≤ M)
    (hb : 64 * M ≤ B) (hp : 2^B ≤ p) (ev : Even k) (lo : B ≤ 16*M*k)
    (hi : k ≤ 2^width B M) (hr : r ≤ k*B/16) :
    fraction B M k * (p:ℝ)^2 < matrixRigidity (legendreHankelF2 p) r := by
  let P : ZMod p → Polynomial (ZMod p) := fun y => Polynomial.X + Polynomial.C y
  have mon : ∀ y, (P y).Monic := Polynomial.monic_X_add_C
  have deg : ∀ y, (P y).natDegree = 1 := Polynomial.natDegree_X_add_C
  have irr : ∀ y, Irreducible (P y) := fun y => Polynomial.irreducible_of_degree_eq_one (by
    rw [Polynomial.degree_eq_natDegree (mon y).ne_zero, deg y]; rfl)
  have inj : Function.Injective P := fun _ _ e => by
    simpa [P] using congrArg (fun f : Polynomial (ZMod p) => f.coeff 0) e
  simpa only [ZMod.card, sq, legendreHankelF2, P] using
    polyLegendreMatrix_polyRank_logSq_rigidity P le_rfl mon deg irr inj hm hb hp
      (by rw [ZMod.card]; exact hp) ev lo (by simpa using hi) hr

theorem circulantLegendreToeplitzF2_polyRank_logSq_rigidity [Fact p.Prime] (hm : 2 ≤ M)
    (hb : 64 * M ≤ B) (hp : 2^B ≤ p) (ev : Even k) (lo : B ≤ 16*M*k)
    (hi : k ≤ 2^width B M) (hr : r ≤ k*B/16) :
    fraction B M k * (p:ℝ)^2 < matrixRigidity (circulantLegendreToeplitzF2 p) r := by
  rw [circulantLegendreToeplitzF2_rigidity_eq]
  exact legendreHankelF2_polyRank_logSq_rigidity hm hb hp ev lo hi hr

theorem legendreHankelF2_polyRank_beats_sss_by_log [Fact p.Prime] (hm : 2 ≤ M)
    (hb : 64 * M ≤ B) (hp : 2^B ≤ p) (ev : Even k) (lo : B ≤ 16*M*k)
    (hi : k ≤ 2^width B M) :
    (B:ℝ)^2 / (2100*M) * ((p:ℝ)^2 / (↑(k*B/16 : ℕ) : ℝ)) <
      matrixRigidity (legendreHankelF2 p) (k*B/16) := by
  have hk : 4 ≤ k := by
    by_contra! h
    nlinarith
  have he : 128 * (k*B) < 2100 * (k*B/16) := by
    by_cases h : k = 4
    · subst k; omega
    have : 640 ≤ k*B := Nat.mul_le_mul (by omega : 5 ≤ k) (by omega : 128 ≤ B)
    omega
  have hr : 0 < k*B/16 := by omega
  have hr' : 128 * ((k:ℝ)*B) < 2100 * (↑(k*B/16 : ℕ) : ℝ) := by exact_mod_cast he
  apply lt_trans _ (legendreHankelF2_polyRank_logSq_rigidity hm hb hp ev lo hi le_rfl)
  have hB : 0 < B := by omega
  unfold fraction
  field_simp
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  linarith [mul_lt_mul_of_pos_right hr' (show 0 < (p:ℝ)^2 by positivity)]

/-- Round upwards to an even probe count. -/
theorem even_probe_for_rank (hm : 2 ≤ M) (hb : 64*M ≤ B)
    (low : B*B ≤ 256*M*r) (high : d*(16*r + 2*B) ≤ 2^width B M * B) :
    ∃ k, Even k ∧ B ≤ 16*M*k ∧ d*k ≤ 2^width B M ∧ r ≤ k*B/16 ∧ k*B ≤ 32*r := by
  let q := 8*r/B + 1
  have hB : 0 < B := by omega
  have hq : 8*r < q*B := (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self _)
  have hu : 2*q*B ≤ 16*r + 2*B := by unfold q; nlinarith [Nat.div_mul_le_self (8*r) B]
  have hl : B ≤ 4*r := by
    apply Nat.le_of_mul_le_mul_right _ hB
    nlinarith
  refine ⟨2*q, even_two_mul _, Nat.le_of_mul_le_mul_right ?_ hB,
    Nat.le_of_mul_le_mul_right ?_ hB, (Nat.le_div_iff_mul_le (by decide)).mpr ?_, ?_⟩
  · nlinarith [Nat.mul_le_mul_left (16*M) hq.le]
  · rw [mul_assoc]; exact (Nat.mul_le_mul_left _ hu).trans high
  · nlinarith
  · omega

theorem interpolation_bound {a z : ℝ} (hm : 2 ≤ M) (hb : 64*M ≤ B)
    (low : B*B ≤ 256*M*r) (lo : B ≤ 16*M*k) (hi : k*B ≤ 32*r)
    (ha : 0 ≤ a) (hz : fraction B M k * a < z) :
    (B:ℝ)^2 / (4096*M) * (a / r) < z := by
  have hB : 0 < B := by omega
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at lo; omega
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at low; exact (Nat.not_lt_of_le low) (by positivity)
  have h : (k:ℝ)*B ≤ 32*r := by exact_mod_cast hi
  apply lt_of_le_of_lt _ hz
  rw [← mul_div_assoc, mul_div_right_comm _ a]
  apply mul_le_mul_of_nonneg_right _ ha
  unfold fraction
  field_simp
  linarith

theorem legendre_entire_spectrum [Fact p.Prime] (hm : 2 ≤ M) (hb : 64*M ≤ B)
    (hp : 2^B ≤ p) (low : B*B ≤ 256*M*r) (high : 16*r + 2*B ≤ 2^width B M * B) :
    (B:ℝ)^2 / (4096*M) * ((p:ℝ)^2 / r) < matrixRigidity (legendreHankelF2 p) r ∧
    (B:ℝ)^2 / (4096*M) * ((p:ℝ)^2 / r) < matrixRigidity (circulantLegendreToeplitzF2 p) r := by
  obtain ⟨k,ev,lo,hi,hr,hu⟩ := even_probe_for_rank (d := 1) hm hb low (by simpa using high)
  rw [one_mul] at hi
  rw [circulantLegendreToeplitzF2_rigidity_eq, and_self]
  exact interpolation_bound hm hb low lo hu (by positivity)
    (legendreHankelF2_polyRank_logSq_rigidity hm hb hp ev lo hi hr)

theorem polyLegendre_entire_spectrum [Fact p.Prime] {κ : Type} [Fintype κ] [DecidableEq κ]
    (P : κ → Polynomial (ZMod p)) (hd : 1 ≤ d) (mon : ∀ y, (P y).Monic)
    (deg : ∀ y, (P y).natDegree = d) (irr : ∀ y, Irreducible (P y)) (inj : Function.Injective P)
    (hm : 2 ≤ M) (hb : 64*M ≤ B) (hp : 2^B ≤ p) (hn : 2^B ≤ Fintype.card κ)
    (low : B*B ≤ 256*M*r) (high : d*(16*r + 2*B) ≤ 2^width B M * B) :
    (B:ℝ)^2 / (4096*M) * ((p * (Fintype.card κ : ℝ)) / r) <
      matrixRigidity (polyLegendreMatrix p P) r := by
  obtain ⟨k,ev,lo,hi,hr,hu⟩ := even_probe_for_rank hm hb low high
  exact interpolation_bound hm hb low lo hu (by positivity)
    (polyLegendreMatrix_polyRank_logSq_rigidity P hd mon deg irr inj hm hb hp hn ev lo hi hr)

theorem rigidity_bridge {n s : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : s < matrixRigidity A r) : IsRigidMatrix n r s A := by
  rintro L ⟨U,V,rfl⟩
  have hr : (U*V).rank ≤ r := by simpa using (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
  have hh := (matrixRigidity_gt_iff A r s).mp h _ hr
  simpa [matrixHammingDist, matHammingDist] using hh

/-! Weighted moments. The signal envelope is an explicit hypothesis. -/

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]

def moment (μ : Ω → ℝ) (f : Ω → Ω → ℝ) (t : ℕ) :=
  ∑ q : Ω × Ω, μ q.1 * μ q.2 * f q.1 q.2 ^ (2*t)

theorem moment_jensen (μ : Ω → ℝ) (hμ : ∀ a, 0 ≤ μ a) (h1 : ∑ a, μ a = 1)
    (f : Ω → Ω → ℝ) (t : ℕ) : moment μ f 1 ^ t ≤ moment μ f t := by
  have he : ∑ q : Ω × Ω, μ q.1 * μ q.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, h1, mul_one, h1]
  have h := (convexOn_pow (𝕜 := ℝ) t).map_sum_le (t := univ)
    (w := fun q : Ω × Ω => μ q.1 * μ q.2) (p := fun q => f q.1 q.2 ^ 2)
    (fun q _ => mul_nonneg (hμ _) (hμ _)) he (fun _ _ => sq_nonneg _)
  simpa only [moment, mul_one, smul_eq_mul, pow_mul] using h

private theorem gram_identity (μ : Ω → ℝ) (v : Ω → ι → ℂ) :
    moment μ (fun a b => ‖cInner (v a) (v b)‖) 1 =
    ∑ q : ι × ι, ‖∑ a, (μ a : ℂ) * starRingEnd ℂ (v a q.1) * v a q.2‖ ^ 2 := by
  have hc (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  simp only [moment, mul_one, Complex.ofReal_sum, Complex.ofReal_mul, hc]
  let F (q : Ω × Ω) (u : ι × ι) :=
    ((μ q.1 : ℂ) * starRingEnd ℂ (v q.1 u.1) * v q.1 u.2) *
    ((μ q.2 : ℂ) * v q.2 u.1 * starRingEnd ℂ (v q.2 u.2))
  trans ∑ q, ∑ u, F q u
  · refine sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [cInner, map_sum, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [F, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  · rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [F, map_sum, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
      RingHom.id_apply, sum_mul, mul_sum]
    exact sum_comm

theorem weighted_welch_second_moment_lb [Nonempty ι] (μ : Ω → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (h1 : ∑ a, μ a = 1) (v : Ω → ι → ℂ)
    (hv : ∀ a, cNormSq (v a) = 1) :
    1 / (Fintype.card ι : ℝ) ≤ moment μ (fun a b => ‖cInner (v a) (v b)‖) 1 := by
  let g (i : ι) := ∑ a, μ a * ‖v a i‖ ^ 2
  have tr : ∑ i, g i = 1 := by
    unfold g
    rw [sum_comm]
    unfold cNormSq at hv
    simp_rw [← mul_sum, hv, mul_one, h1]
  have cs := finset_sq_sum_le_card_mul_sum_sq univ g
  rw [tr, one_pow, card_univ, mul_comm] at cs
  rw [gram_identity, Fintype.sum_prod_type]
  apply le_trans ((div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr cs)
  refine sum_le_sum fun i _ => ?_
  have he : ∑ a, (μ a : ℂ) * starRingEnd ℂ (v a i) * v a i = (g i : ℂ) := by
    unfold g
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_assoc, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  apply le_trans _ (single_le_sum (f := fun j =>
    ‖∑ a, (μ a : ℂ) * starRingEnd ℂ (v a i) * v a j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i))
  rw [he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ g i from sum_nonneg fun a _ => mul_nonneg (hμ a) (sq_nonneg _))]

theorem diagonal_collision (μ : Ω → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (f : Ω → Ω → ℝ) (hf : ∀ a, f a a = 1) (S : Finset Ω) (t : ℕ) :
    (∑ a ∈ S, μ a)^2 ≤ (S.card : ℝ) * moment μ f t := by
  rw [moment, Fintype.sum_prod_type]
  apply (finset_sq_sum_le_card_mul_sum_sq S μ).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun a _ _ => sq_nonneg (μ a)))
  refine sum_le_sum fun a _ => ?_
  have h (b : Ω) : 0 ≤ μ a * μ b * f a b ^ (2*t) := by
    rw [pow_mul]
    exact mul_nonneg (mul_nonneg (hμ _) (hμ _)) (pow_nonneg (sq_nonneg _) _)
  simpa only [hf, one_pow, mul_one, sq] using single_le_sum (fun b _ => h b) (mem_univ a)

theorem arbitrary_dist_ttStar_weight_split_ceiling [Nonempty ι] (μ : Ω → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (h1 : ∑ a, μ a = 1) (v : Ω → ι → ℂ)
    (hv : ∀ a, cNormSq (v a) = 1) (wt : Ω → ℕ) (W : ℕ) {b ρ : ℝ} {t : ℕ}
    (ht : 1 ≤ t) (hb : 0 < b) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1)
    (tail : ρ ^ (W+1) ≤ b/2) (env : b ≤ ∑ a, μ a * ρ ^ wt a)
    (wins : moment μ (fun a b => ‖cInner (v a) (v b)‖) t < b^(4*t)) :
    let S := univ.filter fun a => wt a ≤ W
    1 / (Fintype.card ι : ℝ) < b^4 ∧ b/2 ≤ ∑ a ∈ S, μ a ∧
      b^(4*t) / moment μ (fun a b => ‖cInner (v a) (v b)‖) t ≤ 4 * S.card := by
  intro S
  let f (a b : Ω) := ‖cInner (v a) (v b)‖
  have welch : (1 / (Fintype.card ι : ℝ))^t ≤ moment μ f t :=
    (pow_le_pow_left₀ (by positivity) (weighted_welch_second_moment_lb μ hμ h1 v hv) t).trans
      (moment_jensen μ hμ h1 f t)
  have hpos : 0 < moment μ f t := lt_of_lt_of_le (by positivity) welch
  have hu : b ≤ 1 := by
    apply env.trans
    exact le_trans (sum_le_sum fun a _ =>
      mul_le_of_le_one_right (hμ a) (pow_le_one₀ hρ hr)) h1.le
  have split : b ≤ (∑ a ∈ S, μ a) + b/2 := by
    apply env.trans
    calc
      _ ≤ ∑ a, ((if wt a ≤ W then μ a else 0) + μ a * (b/2)) := by
        refine sum_le_sum fun a _ => ?_
        split
        · exact le_add_of_le_of_nonneg (mul_le_of_le_one_right (hμ a) (pow_le_one₀ hρ hr))
            (mul_nonneg (hμ _) (by positivity))
        · rename_i h
          rw [zero_add]
          exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hρ hr (by omega : W+1 ≤ wt a)).trans tail) (hμ _)
      _ = _ := by rw [sum_add_distrib, ← sum_filter, ← sum_mul, h1, one_mul]
  have hs : b/2 ≤ ∑ a ∈ S, μ a := by linarith
  refine ⟨?_, hs, ?_⟩
  · by_contra! h
    rw [pow_mul] at wins
    exact (not_lt_of_ge ((pow_le_pow_left₀ (by positivity) h t).trans welch)) wins
  · have hf : ∀ a, f a a = 1 := by intro a; simp [f, cInner_self_eq_cNormSq, hv]
    have hd := (pow_le_pow_left₀ (by positivity) hs 2).trans (diagonal_collision μ hμ f hf S t)
    apply (div_le_iff₀ hpos).mpr
    exact (pow_le_pow_of_le_one hb.le hu (by omega : 2 ≤ 4*t)).trans (by linarith)

theorem dft_three_l1 :
    |(-1/3:ℝ)| + |(2/3:ℝ)| + |(2/3:ℝ)| = 5/3 ∧ (1:ℝ) < 5/3 := by norm_num

/-! Fourier inversion and positivity on the whole cube. -/

variable {n : ℕ}

abbrev Bits (n : ℕ) := Fin n → ZMod 2

def character (S : Finset (Fin n)) (x : Bits n) := ∏ i ∈ S, zmod2SignR (x i)

theorem character_add (S : Finset (Fin n)) (x y : Bits n) :
    character S (x+y) = character S x * character S y := by
  simp only [character, Pi.add_apply, zmod2SignR_add, prod_mul_distrib]

theorem character_delta (x y : Bits n) :
    ∑ S, character S x * character S y = if x = y then (2:ℝ)^n else 0 := by
  simp_rw [← character_add]
  have hp : (univ : Finset (Fin n)).powerset = univ := by ext; simp
  unfold character
  rw [← hp, ← prod_one_add]
  split
  · subst y
    simp [Pi.add_apply, zmod2_add_self, zmod2SignR_zero]
    norm_num
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    rw [Pi.add_apply, zmod2_eq_one_of_ne_zero (mt zmod2_eq_of_add_eq_zero hi), zmod2SignR_one]
    norm_num

def spectrum (f : Bits n → ℝ) (S : Finset (Fin n)) :=
  (∑ x, f x * character S x) / 2^n

def PositiveKernel (f : Bits n → ℝ) : Prop :=
  ∀ c : Bits n → ℝ, 0 ≤ ∑ x, ∑ y, f (x+y) * (c x * c y)

theorem walsh_inversion (f : Bits n → ℝ) (x : Bits n) :
    ∑ S, spectrum f S * character S x = f x := by
  simp only [spectrum, div_mul_eq_mul_div, ← sum_div, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, character_delta]
  simp [mul_ite]

theorem spectrum_nonnegative {f : Bits n → ℝ} (pd : PositiveKernel f)
    (S : Finset (Fin n)) : 0 ≤ spectrum f S := by
  have h := pd (character S)
  simp_rw [← character_add] at h
  have he (x : Bits n) : ∑ y, f (x+y) * character S (x+y) = ∑ y, f y * character S y :=
    Equiv.sum_comp (Equiv.addLeft x) (fun y => f y * character S y)
  simp_rw [he, sum_const, card_univ, nsmul_eq_mul] at h
  exact div_nonneg (nonneg_of_mul_nonneg_right h (Nat.cast_pos.mpr Fintype.card_pos)) (by positivity)

theorem spectrum_total {f : Bits n → ℝ} (hf : f 0 = 1) : ∑ S, spectrum f S = 1 := by
  simpa [character, zmod2SignR_zero, hf] using walsh_inversion f 0

theorem shiftInvariant_kernel_walsh_diag_lb (μ : Ω → ℝ) (h1 : ∑ a, μ a = 1)
    (v : Ω → Bits n) {f : Bits n → ℝ} (pd : PositiveKernel f) :
    ∑ S, spectrum f S ^ 2 ≤ moment μ (fun a b => f (v a + v b)) 1 := by
  let w := spectrum f
  let g (S T : Finset (Fin n)) (a : Ω) := μ a * (character S (v a) * character T (v a))
  let F (q : Ω × Ω) (u : Finset (Fin n) × Finset (Fin n)) :=
    (w u.1 * w u.2) * (g u.1 u.2 q.1 * g u.1 u.2 q.2)
  have he : moment μ (fun a b => f (v a + v b)) 1 =
      ∑ S, ∑ T, w S * w T * (∑ a, g S T a)^2 := by
    trans ∑ q, ∑ u, F q u
    · unfold moment
      refine sum_congr rfl fun q _ => ?_
      dsimp only
      rw [Fintype.sum_prod_type, mul_one, sq, ← walsh_inversion f (v q.1 + v q.2),
        sum_mul, mul_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun T _ => ?_
      simp only [F, w, g, character_add]
      ring
    · rw [sum_comm, Fintype.sum_prod_type]
      refine sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
      rw [Fintype.sum_prod_type, sq, sum_mul, mul_sum]
      simp only [F, mul_sum]
  rw [he]
  refine sum_le_sum fun S _ => ?_
  have hg : ∑ a, g S S a = 1 := by
    have h (a : Ω) : v a + v a = 0 := funext fun i => zmod2_add_self _
    simp only [g, ← character_add, h]
    simp [character, zmod2SignR_zero, h1]
  have hn (T) : 0 ≤ w S * w T * (∑ a, g S T a)^2 :=
    mul_nonneg (mul_nonneg (spectrum_nonnegative pd _) (spectrum_nonnegative pd _)) (sq_nonneg _)
  simpa only [hg, one_pow, mul_one, sq, w] using single_le_sum (fun T _ => hn T) (mem_univ S)

theorem two_case_ceiling {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hb : u ≤ (1-a)/4) :
    (a + u)^4 ≤ a^2 + u^2 := by
  rw [show 4 = 2*2 by decide, pow_mul]
  by_cases h : 1/9 ≤ a
  · have h1 : (a + u)^2 ≤ a := by
      have hh := pow_le_pow_left₀ (add_nonneg ha hu) (add_le_add_right hb a) 2
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-a by linarith)]
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (sq_nonneg _) h1 _) (sq_nonneg _)
  · have h1 : (a+u)^2 ≤ 1/2 := by
      nlinarith [pow_le_pow_left₀ (add_nonneg ha hu) (by linarith : a+u ≤ 1/2) 2]
    nlinarith [sq_nonneg (a-u), mul_le_mul_of_nonneg_left h1 (sq_nonneg (a+u))]

def noiseSignal (f : Bits n → ℝ) (η : ℝ) :=
  ∑ S, spectrum f S * η ^ S.card

theorem expected_signal (f : Bits n → ℝ) (η : ℝ) (ν : Bits n → ℝ)
    (h : ∀ S, ∑ x, ν x * character S x = η ^ S.card) :
    ∑ x, ν x * f x = noiseSignal f η := by
  unfold noiseSignal
  simp_rw [← h, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun S x => spectrum f S * (ν x * character S x))]
  refine sum_congr rfl fun x _ => ?_
  rw [← walsh_inversion f x, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem noise_cost {η : ℝ} (bound : (n:ℝ) * η^2 ≤ 1/4) :
    ∑ S ∈ (univ : Finset (Finset (Fin n))).erase ∅, (η^S.card)^2 ≤ 1 := by
  have h : (1 + η^2)^n ≤ 2 := by
    apply (pow_le_pow_left₀ (by positivity) (show 1 + η^2 ≤ Real.exp (η^2) by
      linarith [Real.add_one_le_exp (η^2)]) n).trans
    rw [← Real.exp_nat_mul]
    have hh := Real.exp_le_exp.mpr bound
    have h4 : Real.exp (1/4) ^ 4 < 2^4 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    exact hh.trans (le_of_not_gt fun ht =>
      (not_lt_of_ge (pow_le_pow_left₀ (by norm_num) ht.le 4)) h4)
  have hp : (univ : Finset (Fin n)).powerset = univ := by ext; simp
  have ht := prod_one_add (f := fun _ : Fin n => η^2) univ
  rw [hp, prod_const, card_univ, Fintype.card_fin] at ht
  simp_rw [prod_const, ← pow_mul, mul_comm 2, pow_mul] at ht
  rw [← add_sum_erase _ _ (mem_univ ∅)] at ht
  simp only [card_empty, pow_zero, one_pow] at ht
  linarith

theorem shiftInvariant_nonlinear_kernel_ceiling (μ : Ω → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (h1 : ∑ a, μ a = 1) (v : Ω → Bits n) {f : Bits n → ℝ}
    (pd : PositiveKernel f) (hf : f 0 = 1) (hn : 4 ≤ n)
    {η : ℝ} (hη : 0 ≤ η) (bound : (n:ℝ) * η^2 ≤ 1/4) (t : ℕ) :
    noiseSignal f η ^ (4*t) ≤ moment μ (fun a b => f (v a + v b)) t := by
  let E : Finset (Finset (Fin n)) := univ.erase ∅
  let u := ∑ S ∈ E, spectrum f S * η^S.card
  have h0 := spectrum_nonnegative pd
  have hη' : η ≤ 1/4 := by
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg η)]
  have hu : 0 ≤ u := sum_nonneg fun S _ => mul_nonneg (h0 S) (pow_nonneg hη _)
  have hb : u ≤ (1 - spectrum f ∅)/4 := by
    have hsum := spectrum_total hf
    rw [← add_sum_erase _ _ (mem_univ ∅)] at hsum
    calc
      _ ≤ ∑ S ∈ E, spectrum f S * (1/4) := by
        refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (h0 S)
        have hc := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1)
        exact (pow_le_pow_of_le_one hη (by linarith) (show 1 ≤ S.card from hc)).trans
          (by simpa using hη')
      _ = _ := by rw [← sum_mul]; unfold E; linarith
  have hcs : u^2 ≤ ∑ S ∈ E, spectrum f S ^ 2 := by
    apply (sum_mul_sq_le_sq_mul_sq E (spectrum f) (fun S => η^S.card)).trans
    exact mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) (noise_cost bound)
  have he : noiseSignal f η = spectrum f ∅ + u := by
    unfold noiseSignal
    rw [← add_sum_erase _ _ (mem_univ ∅), card_empty, pow_zero, mul_one]
  rw [pow_mul, he]
  apply le_trans _ (moment_jensen μ hμ h1 _ t)
  apply pow_le_pow_left₀ (by positivity)
  apply le_trans _ (shiftInvariant_kernel_walsh_diag_lb μ h1 v pd)
  rw [← add_sum_erase _ _ (mem_univ ∅)]
  exact (two_case_ceiling (h0 _) hu hb).trans (add_le_add le_rfl hcs)

section LightBall

variable {F : Type} [Fintype F] [Zero F] [DecidableEq F]

def weightSupport (x : Fin n → F) : Finset (Fin n) := univ.filter fun i => x i ≠ 0

def lightBall (F : Type) [Fintype F] [Zero F] [DecidableEq F] (n W : ℕ) :=
  univ.filter fun x : Fin n → F => #(weightSupport x) ≤ W

theorem lightBall_bound (hn : 0 < n) (W : ℕ) :
    #(lightBall F n W) ≤ (n * Fintype.card F)^W := by
  induction W with
  | zero =>
    rw [pow_zero, ← card_singleton (0 : Fin n → F)]
    apply card_le_card
    intro x hx
    have he := (mem_filter.mp hx).2
    rw [mem_singleton]
    funext i
    by_contra hi
    have hp := card_pos.mpr (show (weightSupport x).Nonempty from
      ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩)
    omega
  | succ W ih =>
    let f (q : (Fin n × F) × (Fin n → F)) := Function.update q.2 q.1.1 q.1.2
    have sub : lightBall F n (W+1) ⊆ (univ ×ˢ lightBall F n W).image f := by
      intro x hx
      have he := (mem_filter.mp hx).2
      by_cases hs : (weightSupport x).Nonempty
      · obtain ⟨i,hi⟩ := hs
        have h : weightSupport (Function.update x i 0) = (weightSupport x).erase i := by
          ext j
          by_cases hj : j = i <;> simp [weightSupport,hj]
        refine mem_image.mpr ⟨((i,x i),Function.update x i 0),
          mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,?_⟩
        · rw [h,card_erase_of_mem hi]; omega
        · simp [f]
      · let i : Fin n := ⟨0,hn⟩
        refine mem_image.mpr ⟨((i,x i),x),mem_product.mpr
          ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,by simp [f]⟩
        rw [not_nonempty_iff_eq_empty.mp hs,card_empty]; omega
    apply (card_le_card sub).trans
    apply card_image_le.trans
    rw [card_product,card_univ,Fintype.card_prod,Fintype.card_fin,pow_succ']
    exact Nat.mul_le_mul_left _ ih

theorem envelope_half_life {ρ : ℝ} {j : ℕ} (hr : 0 ≤ ρ) (hj : 1 ≤ j*(1-ρ)) :
    ρ^j ≤ 1/2 := by
  have he : ρ ≤ Real.exp (ρ-1) := by simpa using Real.add_one_le_exp (ρ-1)
  apply (pow_le_pow_left₀ hr he j).trans
  rw [← Real.exp_nat_mul]
  apply (Real.exp_le_exp.mpr (by linarith : (j:ℝ)*(ρ-1) ≤ -1)).trans
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])

theorem arbitrary_distribution_dyadic_ceiling (hn : 0 < n)
    (μ : (Fin n → F) → ℝ) (hμ : ∀ a, 0 ≤ μ a) (h1 : ∑ a, μ a = 1)
    (v : (Fin n → F) → Fin n → ℂ) (hv : ∀ a, cNormSq (v a) = 1)
    {b ρ : ℝ} {j t L : ℕ} (ht : 1 ≤ t) (hb : 0 < b) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1)
    (hj : 1 ≤ j*(1-ρ)) (hL : n ≤ 2^L)
    (env : b ≤ ∑ a, μ a * ρ ^ #(weightSupport a))
    (wins : moment μ (fun a b => ‖cInner (v a) (v b)‖) t < b^(4*t)) :
    b^(4*t) / moment μ (fun a b => ‖cInner (v a) (v b)‖) t ≤
      4 * ((n:ℝ) * Fintype.card F)^(j*(L+1)) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hw := weighted_welch_second_moment_lb μ hμ h1 v hv
  rw [Fintype.card_fin] at hw
  have hu : b ≤ 1 := env.trans ((sum_le_sum fun a _ =>
      mul_le_of_le_one_right (hμ a) (pow_le_one₀ hρ hr)).trans h1.le)
  have hl : 1 / (n:ℝ) ≤ b := by
    by_contra! h
    have hh := (pow_le_pow_of_le_one hb.le hu (show 1 ≤ 4 by decide))
    rw [pow_one] at hh
    have he := pow_le_pow_left₀ (by positivity) ((hh.trans h.le).trans hw) t
    rw [pow_mul] at wins
    exact wins.not_ge (he.trans (moment_jensen μ hμ h1 _ t))
  have tail : ρ^(j*(L+1)+1) ≤ b/2 := by
    apply (pow_le_pow_of_le_one hρ hr (Nat.le_succ _)).trans
    rw [pow_mul]
    apply (pow_le_pow_left₀ (pow_nonneg hρ j) (envelope_half_life hρ hj) (L+1)).trans
    rw [pow_succ, div_pow, one_pow, mul_one_div]
    exact div_le_div_of_nonneg_right ((one_div_le_one_div_of_le (by positivity)
      (show (n:ℝ) ≤ 2^L by exact_mod_cast hL)).trans hl) (by norm_num)
  apply (arbitrary_dist_ttStar_weight_split_ceiling μ hμ h1 v hv (fun a => #(weightSupport a))
    _ ht hb hρ hr tail env wins).2.2.trans
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast lightBall_bound (F := F) hn (j*(L+1))) (by norm_num)

end LightBall
end
end RhoFloor.Track57
