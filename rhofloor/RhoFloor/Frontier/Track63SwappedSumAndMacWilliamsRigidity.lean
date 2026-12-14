module

public import RhoFloor.AlmanSuperlogRigidityFloor
public import Mathlib.Analysis.Normed.Operator.Basic

/-! Binary probes sampled with replacement. The two tensor expansions share
one finite averaging convention, including on repeated coordinates. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track63
open Finset Matrix AlmanSuperlogRigidityFloor
open scoped BigOperators

abbrev Binary (N : ℕ) := Matrix (Fin N) (Fin N) (ZMod 2)

def mean {ι : Type} [Fintype ι] (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

private theorem swap {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) :
    mean (fun i => mean (f i)) = mean (fun j => mean (fun i => f i j)) := by
  simp only [mean, ← sum_div, div_div]
  rw [sum_comm, mul_comm]

private theorem tensor {ι : Type} [Fintype ι] (f : ι → ℝ) (n : ℕ) :
    mean f ^ n = mean (fun x : Fin n → ι => ∏ j, f (x j)) := by
  have h := Fintype.prod_sum (fun (_ : Fin n) (a : ι) => f a)
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  simp only [mean, div_pow, h, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

private theorem squareMean {ι : Type} [Fintype ι] (f : ι → ℝ) :
    mean (fun i => mean (fun j => f i * f j)) = mean f ^ 2 := by
  simp only [mean, ← sum_div, ← mul_sum, ← sum_mul, div_div, sq, div_mul_div_comm]

variable {N m k r : ℕ} {ε δ : ℝ}

def IsEpsBiased2m (A : Binary N) (m : ℕ) (ε : ℝ) : Prop :=
  ∀ u : Fin N → ZMod 2, u ≠ 0 → #{i | u i ≠ 0} ≤ 2*m →
    |mean (fun y => zmod2SignR ((Aᵀ *ᵥ u) y))| ≤ ε

def corr (A L : Binary N) (a b : Fin k → Fin N) : ℝ :=
  mean fun i => zmod2SignR ((A *ᵥ tupleVec a) i) * zmod2SignR ((L *ᵥ tupleVec b) i)

def moment (A : Binary N) (m k : ℕ) :=
  mean fun a : Fin k → Fin N => mean fun b => corr A A a b ^ (2*m)

private theorem probeTensor (A : Binary N) (x : Fin m → Fin N) :
    mean (fun a : Fin k → Fin N => ∏ j, zmod2SignR ((A *ᵥ tupleVec a) (x j))) =
    mean (fun y => ∏ j, zmod2SignR (A (x j) y)) ^ k := by
  rw [tensor]
  simp only [mulVec_tupleVec, zmod2SignR_sum]
  exact congrArg mean (funext fun _ => prod_comm)

theorem swappedSum_evenMoment_eq (A : Binary N) (m k : ℕ) :
    moment A m k = mean (fun x : Fin (2*m) → Fin N =>
      mean (fun y => ∏ j, zmod2SignR (A (x j) y)) ^ (2*k)) := by
  unfold moment corr
  simp_rw [tensor _ (2*m), prod_mul_distrib]
  simp_rw [swap (ι := Fin k → Fin N) (κ := Fin (2*m) → Fin N)]
  simp_rw [squareMean, probeTensor, ← pow_mul, Nat.mul_comm k 2]

private theorem pairCount (N m : ℕ) :
    #{x : Fin (2*m) → Fin N | tupleVec x = 0} ≤ (2*m*N)^m := by
  classical
  induction m with
  | zero => exact (card_filter_le ..).trans (by simp)
  | succ m ih =>
    rw [Nat.mul_succ]
    let E := univ.filter (fun x : Fin (2*m) → Fin N => tupleVec x = 0)
    let build (p : Fin (2*m+1) × Fin N × (Fin (2*m) → Fin N)) :
        Fin (2*m+2) → Fin N :=
      Fin.cons p.2.1 (Fin.insertNth p.1 p.2.1 p.2.2)
    have sub : univ.filter (fun x : Fin (2*m+2) → Fin N => tupleVec x = 0) ⊆
        (univ ×ˢ (univ ×ˢ E)).image build := by
      intro x hx
      have hz := (mem_filter.mp hx).2
      have ex : ∃ j : Fin (2*m+1), x j.succ = x 0 := by
        by_contra! h
        unfold tupleVec at hz
        rw [Fin.sum_univ_succ] at hz
        have e := congrFun hz (x 0)
        simp [fun j => (h j).symm] at e
      obtain ⟨j, hj⟩ := ex
      let y := fun i => x (j.succAbove i).succ
      have hy : tupleVec y = 0 := by
        unfold tupleVec at hz ⊢
        rw [Fin.sum_univ_succ, Fin.sum_univ_succAbove _ j, hj, ← add_assoc] at hz
        have ha : ∀ f : Fin N → ZMod 2, f + f = 0 := by
          intro f
          ext i
          exact zmod2_add_self (f i)
        rw [ha, zero_add] at hz
        exact hz
      refine mem_image.mpr ⟨(j, x 0, y), by simp [E, hy], ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => simp [build]
      | succ i =>
        induction i using Fin.succAboveCases j <;> simp [build, hj, y]
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [card_product, card_product, card_univ, card_univ, Fintype.card_fin,
      Fintype.card_fin, ← mul_assoc, pow_succ']
    exact Nat.mul_le_mul (by gcongr; omega) (ih.trans (by gcongr; omega))

private theorem wt_tuple (x : Fin k → Fin N) : #{i | tupleVec x i ≠ 0} ≤ k := by
  have sub : univ.filter (fun i => tupleVec x i ≠ 0) ⊆ univ.image x := by
    intro i hi
    by_contra h
    simp only [mem_image, mem_univ, true_and, not_exists] at h
    exact (mem_filter.mp hi).2 (by simp [tupleVec, fun j => Ne.symm (h j)])
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem swappedSum_evenMoment_le (A : Binary N) (hN : 4 ≤ N)
    (hb : IsEpsBiased2m A m ε) (k : ℕ) :
    moment A m k ≤ (2 * (m : ℝ) / N)^m + ε^(2*k) := by
  have : NeZero N := ⟨by omega⟩
  have hn : (0 : ℝ) < N := by positivity
  rw [swappedSum_evenMoment_eq]
  let X := Fin (2*m) → Fin N
  have step (x : X) :
      mean (fun y => ∏ j, zmod2SignR (A (x j) y)) ^ (2*k) ≤
        (if tupleVec x = 0 then 1 else 0) + ε^(2*k) := by
    have e (y : Fin N) : (∏ j, zmod2SignR (A (x j) y)) =
        zmod2SignR ((Aᵀ *ᵥ tupleVec x) y) := by
      rw [mulVec_tupleVec, zmod2SignR_sum]; rfl
    simp_rw [e]
    split
    next h =>
      simp [h, mean, zmod2SignR_zero, (even_two_mul k).pow_nonneg ε]
    next h =>
      rw [zero_add, ← (even_two_mul k).pow_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb _ h (wt_tuple x)) _
  unfold mean at *
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun x _ => step x))
    (Nat.cast_nonneg (Fintype.card X))).trans ?_
  rw [sum_add_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ (by positivity)]
  gcongr
  simp only [X, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (pairCount N m)) (by positivity)).trans ?_
  push_cast
  rw [pow_mul  _ 2 m, ← div_pow]
  apply le_of_eq
  congr 1
  field_simp

theorem evenK_jensen_signal_lb (A L : Binary N) (hN : 4 ≤ N)
    (hk : Even k) (hd : δ ≤ 1/8) (hs : (matHammingDist A L : ℝ) ≤ δ * N^2) :
    (1 - 2*δ)^k ≤ mean (fun a : Fin k → Fin N => corr A L a a) := by
  classical
  let _ : DecidableEq (ZMod 2) := Classical.decEq _
  have : NeZero N := ⟨by omega⟩
  have hn : (0 : ℝ) < N := by positivity
  let f := fun i j => zmod2SignR (A i j) * zmod2SignR (L i j)
  have eq : mean (fun a : Fin k → Fin N => corr A L a a) =
      mean (fun i => mean (f i) ^ k) := by
    unfold corr
    rw [swap]
    simp only [mulVec_tupleVec, zmod2SignR_sum, ← prod_mul_distrib]
    exact congrArg mean (funext fun i => (tensor (f i) k).symm)
  have base : 1 - 2*δ ≤ mean (fun i => mean (f i)) := by
    have ef (p : Fin N × Fin N) :
        f p.1 p.2 = 1 - 2 * (if A p.1 p.2 ≠ L p.1 p.2 then 1 else 0) := by
      unfold f
      rw [← zmod2SignR_sub]
      by_cases e : A p.1 p.2 = L p.1 p.2
      · simp [e, zmod2SignR_zero]
      · norm_num [e, zmod2SignR, sub_ne_zero.mpr e]
    simp only [mean, ← sum_div, div_div, Fintype.card_fin, ← sq]
    rw [← Fintype.sum_prod_type (fun p : Fin N × Fin N => f p.1 p.2)]
    simp only [ef, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum,
      sum_boole, card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [le_div_iff₀ (by positivity)]
    have hdist : matHammingDist A L = #{p : Fin N × Fin N | A p.1 p.2 ≠ L p.1 p.2} := by
      rfl
    rw [hdist] at hs
    nlinarith
  rw [eq]
  exact (pow_le_pow_left₀ (by linarith : 0 ≤ 1 - 2*δ) base k).trans
    (avg_even_pow_le hk (fun i => mean (f i)))

/-- Cauchy on each output fiber, then on the output set. -/
private theorem fiberCS {I X U : Type} [Fintype I] [Fintype X] [Nonempty X]
    [DecidableEq U] (g : I → U) (P : I → X → ℝ) (Q : U → X → ℝ)
    (hu : ∀ u x, Q u x ^ 2 = 1)
    (hp : ∀ i j, 0 ≤ mean (fun x => P i x * P j x)) :
    (∑ i, mean (fun x => P i x * Q (g i) x))^2 ≤
      ((univ.image g).card : ℝ) * ∑ i, ∑ j, mean (fun x => P i x * P j x) := by
  let s := fun u => univ.filter (fun i => g i = u)
  let f := fun i => mean (fun x => P i x * Q (g i) x)
  let K := fun i j => mean (fun x => P i x * P j x)
  have step (u : U) : (∑ i ∈ s u, f i)^2 ≤ ∑ i ∈ s u, ∑ j, K i j := by
    have e : ∑ i ∈ s u, f i = mean (fun x => (∑ i ∈ s u, P i x) * Q u x) := by
      unfold f mean
      simp only [← sum_div, sum_mul]
      rw [sum_comm (s := univ)]
      exact congrArg (· / _) (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])
    rw [e]
    refine (avg_even_pow_le even_two _).trans ?_
    simp only [mul_pow, hu, mul_one]
    have id : mean (fun x => (∑ i ∈ s u, P i x)^2) =
        ∑ i ∈ s u, ∑ j ∈ s u, K i j := by
      simp only [K, mean, sq, sum_mul_sum, ← sum_div]
      rw [sum_comm]
      exact congrArg (· / _) (sum_congr rfl fun _ _ => sum_comm)
    refine id.le.trans ?_
    exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => hp i j)
  have map : ∀ i ∈ univ, g i ∈ univ.image g := fun i hi => mem_image_of_mem g hi
  rw [← sum_fiberwise_of_maps_to map f]
  refine (finset_sq_sum_le_card_mul_sum_sq _ _).trans (mul_le_mul_of_nonneg_left ?_
    (Nat.cast_nonneg _))
  exact (sum_le_sum (fun u _ => step u)).trans_eq (sum_fiberwise_of_maps_to map _)

theorem even2m_rank_moment_lb (A L : Binary N) (hN : 4 ≤ N) (hL : L.rank ≤ r)
    (m k : ℕ) : mean (fun a : Fin k → Fin N => corr A L a a) ^ (4*m) ≤
      2^r * moment A m k := by
  classical
  have : NeZero N := ⟨by omega⟩
  let X := Fin (2*m) → Fin N
  let I := Fin k → Fin N
  let Q := fun (u : Fin N → ZMod 2) (x : X) => ∏ j, zmod2SignR (u (x j))
  let g := fun a : I => L *ᵥ tupleVec a
  let P := fun a : I => Q (A *ᵥ tupleVec a)
  have e (M : Binary N) (a b : I) : corr A M a b ^ (2*m) =
      mean (fun x => P a x * Q (M *ᵥ tupleVec b) x) := by
    unfold corr
    rw [tensor]
    simp only [prod_mul_distrib, P, Q]
    rfl
  have hq (u x) : Q u x ^ 2 = 1 := by simp [Q, ← prod_pow, zmod2SignR_sq]
  have hp (i j : I) : 0 ≤ mean (fun x => P i x * P j x) := by
    rw [← show corr A A i j ^ (2*m) = _ from e A i j]
    exact (even_two_mul m).pow_nonneg _
  have hcs := fiberCS g P Q hq hp
  have hM : (univ.image g).card ≤ 2^r := by
    simpa [g, ZMod.card] using card_image_mulVec_le_card_pow_rank L hL
      (fun a : I => tupleVec a) id
  rw [show 4*m = 2*m*2 by omega, pow_mul]
  refine (pow_le_pow_left₀ ((even_two_mul m).pow_nonneg _)
    (avg_even_pow_le (even_two_mul m) (fun a : I => corr A L a a)) 2).trans ?_
  unfold moment
  rw [mean]
  simp only [e]
  simp only [show ∀ f : I → ℝ, mean f = (∑ i, f i) / Fintype.card I from fun _ => rfl,
    ← sum_div, div_pow, div_div, ← mul_div_assoc]
  rw [← sq (Fintype.card I : ℝ)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact hcs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hM)
    (sum_nonneg fun i _ => sum_nonneg fun j _ => hp i j))

theorem epsBiased2m_rigidity_lb (hN : 4 ≤ N) (_hm : 1 ≤ m) (_hmN : 4*m ≤ N)
    (hk : Even k) (_hk_pos : 2 ≤ k) (_hε0 : 0 ≤ ε) (_hε1 : ε < 1)
    (_hδ0 : 0 < δ) (hδ8 : δ ≤ 1/8) (A : Binary N) (hbias : IsEpsBiased2m A m ε)
    (htail : ε^(2*k) ≤ (2 * (m : ℝ) / N)^m)
    (hsig : (2 : ℝ)^(r+1) * (2 * (m : ℝ) / N)^m < (1-2*δ)^(4*m*k)) :
    δ * (N : ℝ)^2 < matrixRigidity A r := by
  apply matrixRigidity_real_gt_of_forall
  intro L hL
  by_contra! hs
  have sig := evenK_jensen_signal_lb A L hN hk hδ8 hs
  have lb := (pow_le_pow_left₀ (hk.pow_nonneg _) sig (4*m)).trans
    (even2m_rank_moment_lb A L hN hL m k)
  rw [← pow_mul, Nat.mul_comm k] at lb
  have ub := (swappedSum_evenMoment_le A hN hbias k).trans
    (add_le_add le_rfl htail)
  apply hsig.not_ge
  refine lb.trans ((mul_le_mul_of_nonneg_left ub (by positivity)).trans_eq ?_)
  rw [pow_succ]; ring

/-- Dyadic parameter certificate. For log length B between 4h and 4ah
the product floor is at least B² N² / (512 a³). -/
theorem dyadic_rigidity_product {h a t : ℕ} (hh : 1 ≤ h) (ha : 1 ≤ a)
    (ht : 1 ≤ t) (hm : m = t*h) (hr : r = m*h)
    (lo : 2*m * 2^(4*h) ≤ N) (hi : N ≤ 2^(4*a*h))
    (A : Binary N) (hb : IsEpsBiased2m A m ((1/2 : ℝ)^h)) :
    (h : ℝ)^2 * N^2 < 32 * (a : ℝ) * r * matrixRigidity A r := by
  have mp : 0 < m := hm.symm ▸ Nat.mul_pos ht hh
  have rp : 0 < r := hr.symm ▸ Nat.mul_pos mp hh
  have fit : 4*m ≤ N := le_trans (by
    have e : 2 ≤ 2^(4*h) := Nat.le_self_pow (by omega) _
    exact (show 4*m = 2*m*2 by omega).le.trans (Nat.mul_le_mul_left _ e)) lo
  have hn : 4 ≤ N := by omega
  have nn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let k := 2 * (a*m)
  let d : ℝ := 1 / (32 * (a : ℝ) * t)
  have dp : 0 < d := by unfold d; positivity
  have ds : d ≤ 1/8 := by
    have p : (1 : ℝ) ≤ a*t := by exact_mod_cast Nat.mul_pos ha ht
    unfold d
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have tail : ((1/2 : ℝ)^h)^(2*k) ≤ (2 * (m : ℝ) / N)^m := by
    rw [← pow_mul, show h*(2*k) = (4*a*h)*m by unfold k; ring, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [one_div, inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) nn, one_mul]
    have hi' : (N : ℝ) ≤ 2^(4*a*h) := by exact_mod_cast hi
    exact hi'.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast
      (show 1 ≤ 2*m by omega)))
  have cost : (1/2 : ℝ) ≤ (1-2*d)^(8*a*t) := by
    have e := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2*d) by linarith) (8*a*t)
    rw [← sub_eq_add_neg] at e
    refine le_trans ?_ e
    push_cast
    unfold d
    field_simp
    linarith
  have sig : (2 : ℝ)^(r+1) * (2 * (m : ℝ) / N)^m < (1-2*d)^(4*m*k) := by
    have e : 2 * (m : ℝ) / N ≤ (1/2 : ℝ)^(4*h) := by
      rw [div_pow, one_pow, div_le_div_iff₀ nn (by positivity), one_mul]
      exact_mod_cast lo
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) e m) (by positivity)) ?_
    rw [← pow_mul, show 4*h*m = 4*r by rw [hr]; ring,
      show 4*m*k = 8*a*t*r by unfold k; rw [hr, hm]; ring, pow_mul _ (8*a*t)]
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by norm_num) cost r)
    rw [div_pow, one_pow, div_pow, one_pow, ← mul_div_assoc, mul_one,
      div_lt_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have H := epsBiased2m_rigidity_lb hn mp fit (even_two_mul (a*m))
    (by unfold k; have := Nat.mul_pos ha mp; omega : 2 ≤ k) (by positivity)
    (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)) dp ds A hb tail sig
  have e : (h : ℝ)^2 * N^2 = 32 * (a : ℝ) * r * (d * N^2) := by
    rw [hr, hm]
    unfold d
    push_cast
    field_simp
  rw [e]
  exact mul_lt_mul_of_pos_left H (by positivity)

/-- Padding by n zeroes changes the normalized character sum to 1 − wt/n. -/
theorem zeroPad_code_bias_le {n d : ℕ} (hn : 0 < n) (c : Fin n → ZMod 2)
    (hd : d ≤ #{i | c i ≠ 0}) :
    |((∑ i, zmod2SignR (c i)) + n) / (2*(n : ℝ))| ≤ 1 - (d : ℝ)/n := by
  have e (i) : zmod2SignR (c i) = 1 - 2*(if c i ≠ 0 then 1 else 0) := by
    by_cases h : c i = 0 <;> norm_num [zmod2SignR, h]
  have up : (#{i | c i ≠ 0} : ℝ) ≤ n := by
    exact_mod_cast (card_filter_le _ _).trans_eq (by simp : (univ : Finset (Fin n)).card = n)
  have low : (d : ℝ) ≤ #{i | c i ≠ 0} := by exact_mod_cast hd
  simp only [e, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← mul_sum, sum_boole]
  rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
  field_simp
  linarith

theorem expanderWalk_twoStep_opNorm_le {E : Type} [NormedRing E]
    (P J D : E) {lam ε₀ : ℝ} (hj : ‖J‖ ≤ 1) (hd : ‖D‖ ≤ 1)
    (he : ‖P-J‖ ≤ lam) (hb : ‖J*D*J‖ ≤ ε₀) :
    ‖P*D*P‖ ≤ ε₀ + 2*lam + lam^2 := by
  let R := P-J
  have hr : ‖R‖ ≤ lam := he
  have aux (U V : E) {a b : ℝ} (hu : ‖U‖ ≤ a) (hv : ‖V‖ ≤ b) :
      ‖U*D*V‖ ≤ a * 1 * b :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hu hd (norm_nonneg _) ((norm_nonneg _).trans hu))) hv
      (norm_nonneg _) (by simpa using (norm_nonneg _).trans hu))
  have eq : P*D*P = J*D*J + J*D*R + R*D*J + R*D*R := by
    unfold R
    simp only [sub_mul, mul_sub]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hb (aux J R hj hr))) (aux R J hr hj))) (aux R R hr hr)).trans ?_)
  linarith

/-- The input contracts are the truncated check distance and the signed
walk representation. The norm estimate is iterated here. -/
theorem bchExpanderMatrix_isEpsBiased2m {D t : ℕ} {ρ : ℝ}
    (H W : Matrix (Fin D) (Fin N) (ZMod 2))
    (hH : ∀ u : G N, u ≠ 0 → #{i | u i ≠ 0} ≤ 2*m → H *ᵥ u ≠ 0)
    {E : Type} [NormedRing E] [NormOneClass E] (T : G D → E)
    (bound : ∀ v ≠ 0, ‖T v‖ ≤ ρ)
    (walk : ∀ v ≠ 0, |mean (fun i => zmod2SignR ((Wᵀ *ᵥ v) i))| ≤ ‖T v ^ t‖) :
    IsEpsBiased2m (Hᵀ * W) m (ρ^t) := by
  intro u hu hw
  rw [transpose_mul, transpose_transpose]
  simp only [← mulVec_mulVec]
  have h := hH u hu hw
  exact (walk _ h).trans ((norm_pow_le _ _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (bound _ h) _))

open scoped Classical

/-- Character sum on a subspace, with its annihilator written out. -/
private theorem orthogonal (V : Submodule (ZMod 2) (G N)) (x : G N) :
    ∑ v : V, walshSign x v =
      if ∀ v : V, dotF2 x v = 0 then (2 : ℝ)^Module.finrank (ZMod 2) V else 0 := by
  split
  next h =>
    have c : Fintype.card V = 2^Module.finrank (ZMod 2) V := by
      simpa [Nat.card_eq_fintype_card, ZMod.card] using
        Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
    simp [walshSign, h, c]
  next h =>
    push Not at h
    obtain ⟨u, hu⟩ := h
    have e := Equiv.sum_comp (Equiv.addRight u) (fun v : V => walshSign x v)
    have hu' : walshSign x u = -1 := by simp [walshSign, hu]
    simp only [Equiv.coe_addRight, Submodule.coe_add, walshSign_add_right, hu',
      mul_neg, mul_one, sum_neg_distrib] at e
    linarith

/-- Arbitrary finite row samplers, including the inclusion of the
fixed-weight sphere. Taking two independent draws gives a dual hit. -/
theorem macWilliams_krawtchouk_code_duality {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (V : Submodule (ZMod 2) (G N)) (S : Ω → G N) :
    1 + ∑ v : V with v ≠ 0, mean (fun i => walshSign (S i) v)^2 =
      2^Module.finrank (ZMod 2) V *
        mean (fun i => mean fun j =>
          if ∀ v : V, dotF2 (S i + S j) v = 0 then 1 else 0) := by
  have split0 (f : V → ℝ) : ∑ v, f v = f 0 + ∑ v with v ≠ 0, f v := by
    simpa [sum_filter] using (sum_filter_add_sum_filter_not univ (fun v : V => v = 0) f).symm
  have h0 : mean (fun i => walshSign (S i) ((0 : V) : G N)) ^ 2 = 1 := by
    simp [mean, walshSign_zero_right]
  conv_lhs => rw [← h0, ← split0 (fun v : V => mean (fun i => walshSign (S i) v)^2)]
  have prod (x y z : G N) : walshSign x z * walshSign y z = walshSign (x+y) z := by
    exact (dotF2_add_left x y z ▸ zmod2SignR_add (dotF2 x z) (dotF2 y z)).symm
  simp_rw [← squareMean, prod]
  simp only [mean, ← sum_div, ← mul_div_assoc, mul_sum]
  congr 1
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [orthogonal]; split <;> simp

/-- The nonconstant Fourier weights are supplied individually. The two
bounds on their contribution follow from the triangle and Cauchy inequalities. -/
theorem gamma_chi2_cp_master_ceiling {ι : Type} [Fintype ι]
    (w c : ι → ℝ) {a cp γ : ℝ} (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i)
    (hs : a + ∑ i, w i = 1) (hc : ∀ i, |c i| ≤ γ)
    (hg : 0 ≤ γ) (hp : 0 < cp) :
    (a + ∑ i, w i*c i)^4 / max (a^2 + ∑ i, w i^2) cp ≤
      8 + 8 * min (γ^4 / cp) (γ^2 * ∑ i, c i^2) := by
  let u := ∑ i, w i*c i
  let D := max (a^2 + ∑ i, w i^2) cp
  have hD : 0 < D := hp.trans_le (le_max_right _ _)
  have h1 : a ≤ 1 := by linarith [sum_nonneg (s := univ) (fun i _ => hw i)]
  have hu : |u| ≤ γ := calc
    _ ≤ ∑ i, |w i*c i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i*γ := sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hc i) (hw i)
    _ ≤ γ := by rw [← sum_mul]; nlinarith
  have hu2 : u^2 ≤ γ^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hs2 : a^2 + ∑ i, w i^2 ≤ D := le_max_left _ _
  have ha4 : a^4 ≤ D := calc
    _ ≤ a^2 := pow_le_pow_of_le_one ha h1 (by decide)
    _ ≤ D := (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)).trans hs2
  have hc4 : u^4 / D ≤ min (γ^4 / cp) (γ^2 * ∑ i, c i^2) := by
    apply le_min
    · have h4 := pow_le_pow_left₀ (abs_nonneg _) hu 4
      rw [(show Even 4 by decide).pow_abs] at h4
      exact div_le_div₀ (by positivity) h4 hp (le_max_right _ _)
    rw [div_le_iff₀ hD, show 4 = 2+2 by rfl, pow_add]
    have h : u^2 ≤ D * ∑ i, c i^2 :=
      (sum_mul_sq_le_sq_mul_sq univ w c).trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (sq_nonneg _)).trans hs2) (by positivity))
    exact (mul_le_mul hu2 h (by positivity) (by positivity)).trans_eq (by ring)
  have convex : (a+u)^4 ≤ 8*a^4 + 8*u^4 := by
    linarith only [sq_nonneg ((a-u)^2), sq_nonneg (a^2-u^2)]
  refine (div_le_div_of_nonneg_right convex hD.le).trans ?_
  rw [add_div, mul_div_assoc, mul_div_assoc]
  linarith [div_le_one_of_le₀ ha4 hD.le]

private theorem ballCS {I U : Type} [Fintype I] [Fintype U] [DecidableEq U]
    (g : I → U) (B : I → Finset U) (hit : ∀ i, g i ∈ B i)
    {R : ℝ} (size : ((univ.image g).card : ℝ) ≤ R) :
    (∑ i, (Real.sqrt (B i).card)⁻¹)^2 ≤ R *
      ∑ i, ∑ j, ((B i ∩ B j).card : ℝ) * (Real.sqrt (B i).card)⁻¹ *
        (Real.sqrt (B j).card)⁻¹ := by
  have hR := (Nat.cast_nonneg _).trans size
  let a := fun i => (Real.sqrt (B i).card)⁻¹
  let f := fun (i : I) (u : U) => if u ∈ B i then a i else 0
  have hn (i) (u : U) : 0 ≤ f i u := by unfold f a; split <;> positivity
  have h : ∑ i, a i ≤ ∑ u ∈ univ.image g, ∑ i, f i u := by
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    exact le_trans (by simp [f, hit] : a i ≤ f i (g i))
      (single_le_sum (fun j _ => hn i j) (mem_image_of_mem g (mem_univ i)))
  have ha (i : I) : 0 ≤ a i := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine (pow_le_pow_left₀ (sum_nonneg fun i _ => ha i) h 2).trans
    ((finset_sq_sum_le_card_mul_sum_sq _ _).trans (mul_le_mul
      size ?_ (sum_nonneg fun _ _ => sq_nonneg _) hR))
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans_eq ?_
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have e (u : U) : f i u * f j u =
      (if u ∈ B i ∩ B j then (1 : ℝ) else 0) * a i * a j := by
    by_cases hi : u ∈ B i <;> by_cases hj : u ∈ B j <;> simp [f, hi, hj]
  simp only [e, ← sum_mul, sum_boole, filter_mem_eq_inter, univ_inter, a]

/-- Unnormalized version of the ball inequality. The common count of
probes cancels. The balls may be arbitrary supersets of the translated
syndromes containing the specific low-rank output. -/
theorem ballIndicator_ttStar_rank_lb {I : Type} [Fintype I] [Nonempty I]
    (L : Binary N) (hL : L.rank ≤ r) (V : I → Matrix (Fin N) (Fin m) (ZMod 2))
    (B : I → Finset (Matrix (Fin N) (Fin m) (ZMod 2))) (hit : ∀ i, L * V i ∈ B i) :
    (∑ i, (Real.sqrt (B i).card)⁻¹)^2 ≤ (2 : ℝ)^(m*r) *
      ∑ i, ∑ j, ((B i ∩ B j).card : ℝ) * (Real.sqrt (B i).card)⁻¹ *
        (Real.sqrt (B j).card)⁻¹ := by
  let g := fun i => L * V i
  let R := LinearMap.range L.mulVecLin
  have size : (univ.image g).card ≤ 2^(m*r) := by
    let lift := fun z : Fin m → R => Matrix.of fun i j => (z j).val i
    have sub : univ.image g ⊆ univ.image lift := by
      intro M hM
      obtain ⟨i, _, rfl⟩ := mem_image.mp hM
      exact mem_image.mpr ⟨fun j => ⟨L *ᵥ (V i).col j, (V i).col j, rfl⟩, mem_univ _, rfl⟩
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    have e : Fintype.card R = 2^L.rank := by
      simpa [Nat.card_eq_fintype_card, Matrix.rank, R, ZMod.card] using
        Module.card_eq_pow_finrank (K := ZMod 2) (V := R)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, e, ← pow_mul, mul_comm m]
    gcongr
  exact ballCS g B hit (by exact_mod_cast size : ((univ.image g).card : ℝ) ≤ 2^(m*r))

/-- A zero-noise atom alone gives a spurious positive rank score on
the identity, even though zero is within the stated Hamming budget. -/
theorem fakeZeroMatrix_artifact :
    matrixRigidity (1 : Binary 8) 0 ≤ 8 ∧
      (1 : ℚ) < ((1 - 1/8 : ℚ)^(8^2 : ℕ))^4 / (1/2)^(8*8 : ℕ) := by
  constructor
  · refine (matrixRigidity_zero_le_nnz _).trans ?_
    let _ : DecidableEq (ZMod 2) := Classical.decEq _
    unfold matNnz
    refine (card_le_card (t := univ.image (fun i : Fin 8 => (i,i))) ?_).trans
      (card_image_le.trans (by simp))
    rintro ⟨i,j⟩ h
    have e : i = j := by
      by_contra hne
      exact (mem_filter.mp h).2 (by simp [hne])
    exact mem_image.mpr ⟨i, mem_univ _, by simp [e]⟩
  · norm_num

/-- With N = 2^(b h), the endpoint 2^((b-g)h) is N^(1-g/b).
The same input matrix works for every integer rank in the indicated band. -/
theorem superlog_rank_band {b g a h : ℕ} (hh : 4 ≤ h) (hg : 4 ≤ g)
    (hb : 2*g < b) (ha : b ≤ 4*a) (hn : N = 2^(b*h)) (A : Binary N)
    (bias : IsEpsBiased2m A (2 * 2^((b-g)*h) / h) ((1/2 : ℝ)^h)) :
    N < (2^((b-g)*h))^2 ∧
      ∀ r : ℕ, N < r^2 → r ≤ 2^((b-g)*h) →
      ((b : ℝ)*h)^2 * N^2 < 64 * a * (b : ℝ)^2 * r * matrixRigidity A r := by
  have hp : 0 < h := by omega
  constructor
  · rw [hn, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by
      rw [mul_right_comm (b-g)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hp)
  intro r hr high
  have rh : h*h ≤ r := by
    have hh' : h ≤ 2^h := (Nat.lt_two_pow_self).le
    have h4 : (h*h)^2 ≤ N := by
      rw [hn]
      calc
        _ ≤ (2^h*2^h)^2 := by gcongr
        _ = 2^(4*h) := by rw [← pow_add, ← pow_mul]; congr 1; omega
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right h (by omega))
    by_contra! e
    exact hr.not_ge ((Nat.pow_le_pow_left e.le 2).trans h4)
  let t := r/(h*h)+1
  let m := t*h
  have up : m*h ≤ 2*r := by
    unfold m t
    rw [mul_assoc, add_mul, one_mul]
    have := Nat.div_mul_le_self r (h*h)
    omega
  have low : r ≤ m*h := by
    unfold m t
    rw [mul_assoc, mul_comm]
    exact (Nat.lt_mul_div_succ r (by positivity : 0 < h*h)).le
  have limit : m ≤ 2 * 2^((b-g)*h) / h :=
    (Nat.le_div_iff_mul_le hp).mpr (up.trans (by omega))
  have fit : 2*m * 2^(4*h) ≤ N := by
    have h2 : 2*m ≤ r := by nlinarith [Nat.mul_le_mul_left m hh]
    rw [hn, show b*h = (b-g)*h + g*h by rw [← add_mul]; congr 1; omega, pow_add]
    exact Nat.mul_le_mul (h2.trans high)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right h hg))
  have cap : N ≤ 2^(4*a*h) := by
    rw [hn]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right h ha)
  have small : IsEpsBiased2m A m ((1/2 : ℝ)^h) :=
    fun u hu hw => bias u hu (hw.trans (Nat.mul_le_mul_left 2 limit))
  have prod := dyadic_rigidity_product hp (by omega : 1 ≤ a) (Nat.succ_pos _)
    (r := m*h) (t := t) rfl rfl fit cap A small
  have mono : matrixRigidity A (m*h) ≤ matrixRigidity A r := by
    by_contra! bad
    exact ((matrixRigidity_gt_iff _ _ _).mpr (fun L hL =>
      (matrixRigidity_gt_iff _ _ _).mp bad L (hL.trans low))).false
  have rc : (↑(m*h) : ℝ) ≤ 2*r := by exact_mod_cast up
  have ac : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  calc
    _ = (b : ℝ)^2 * ((h : ℝ)^2 * N^2) := by ring
    _ < (b : ℝ)^2 * (32*a*(↑(m*h) : ℝ)*matrixRigidity A (m*h)) :=
      mul_lt_mul_of_pos_left prod (by positivity)
    _ ≤ (b : ℝ)^2 * (32*a*(2*r : ℝ)*matrixRigidity A r) := by gcongr
    _ = _ := by ring

/-- The signed-walk identity expresses the length-(2t+1) character
as a contractive coefficient of (P D P D)^t, absorbing the leading D.
Both input contracts are explicit, including the sparse check distance. -/
theorem bchExpander_rigidity_band {b g a h t D : ℕ} (hh : 4 ≤ h) (hg : 4 ≤ g)
    (hb : 2*g < b) (ha : b ≤ 4*a) (hn : N = 2^(b*h))
    (H W : Matrix (Fin D) (Fin N) (ZMod 2))
    (dist : ∀ u : G N, u ≠ 0 → #{i | u i ≠ 0} ≤ 2*(2*2^((b-g)*h)/h) → H *ᵥ u ≠ 0)
    {E : Type} [NormedRing E] [NormOneClass E] (P J : E) (S : G D → E)
    (φ : G D → E → ℝ) (contract : ∀ v X, |φ v X| ≤ ‖X‖)
    {lam η : ℝ} (hj : ‖J‖ ≤ 1) (he : ‖P-J‖ ≤ lam) (hd : ∀ v, ‖S v‖ ≤ 1)
    (pad : ∀ v ≠ 0, ‖J*S v*J‖ ≤ η)
    (walk : ∀ v ≠ 0, mean (fun i => zmod2SignR ((Wᵀ *ᵥ v) i)) =
      φ v ((P*S v*P*S v)^t))
    (decay : (η + 2*lam + lam^2)^t ≤ (1/2 : ℝ)^h) :
    N < (2^((b-g)*h))^2 ∧ ∀ r : ℕ, N < r^2 → r ≤ 2^((b-g)*h) →
      ((b : ℝ)*h)^2 * N^2 <
        64 * a * (b : ℝ)^2 * r * matrixRigidity (Hᵀ * W) r := by
  apply superlog_rank_band hh hg hb ha hn
  have h (v) (hv : v ≠ 0) : ‖P*S v*P*S v‖ ≤ η + 2*lam + lam^2 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hd v)).trans
      (expanderWalk_twoStep_opNorm_le P J _ hj (hd v) he (pad v hv)))
  have e := bchExpanderMatrix_isEpsBiased2m (t := t) H W dist
    (fun v => P*S v*P*S v) h (fun v hv => by rw [walk v hv]; exact contract _ _)
  exact fun u hu hw => (e u hu hw).trans decay


/-- Keep only collisions of the two row draws. For the uniform weight-w
sphere the denominator is its cardinality. -/
theorem code_sphere_packing_lower {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (V : Submodule (ZMod 2) (G N)) (S : Ω → G N) :
    (2 : ℝ)^Module.finrank (ZMod 2) V / Fintype.card Ω ≤
      1 + ∑ v : V with v ≠ 0, mean (fun i => walshSign (S i) v)^2 := by
  rw [macWilliams_krawtchouk_code_duality, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let f := fun i j => if ∀ v : V, dotF2 (S i + S j) v = 0 then (1 : ℝ) else 0
  have e (i) : f i i = 1 := by
    have hz : S i + S i = 0 := funext fun j => zmod2_add_self (S i j)
    unfold f; rw [hz]; simp [dotF2]
  have step (i) : 1 / (Fintype.card Ω : ℝ) ≤ mean (f i) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (e i).symm.le.trans (single_le_sum (f := f i)
      (by intro j _; unfold f; split <;> norm_num) (mem_univ i))
  have h := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_const, nsmul_eq_mul, card_univ, mul_one_div, div_self (by positivity)] at h
  exact div_le_div_of_nonneg_right h (by positivity)

/-- The translated syndrome ball is a set, so repeated syndromes count once. -/
def syndromeBall (A : Binary N) (s : ℕ) (V : Matrix (Fin N) (Fin m) (ZMod 2)) :=
  univ.filter fun U => ∃ S : Binary N, matNnz S ≤ s ∧ U = A * V + S * V

theorem sparse_ballIndicator_ttStar {I : Type} [Fintype I] [Nonempty I] {s : ℕ}
    (A L : Binary N) (hL : L.rank ≤ r) (hs : matHammingDist A L ≤ s)
    (V : I → Matrix (Fin N) (Fin m) (ZMod 2)) :
    let B := fun i => syndromeBall A s (V i)
    (∑ i, (Real.sqrt (B i).card)⁻¹)^2 ≤ (2 : ℝ)^(m*r) *
      ∑ i, ∑ j, ((B i ∩ B j).card : ℝ) * (Real.sqrt (B i).card)⁻¹ *
        (Real.sqrt (B j).card)⁻¹ := by
  intro B
  apply ballIndicator_ttStar_rank_lb L hL V B
  intro i
  rw [matHammingDist_eq_nnz_sub] at hs
  refine mem_filter.mpr ⟨mem_univ _, A-L, hs, ?_⟩
  rw [← Matrix.add_mul]
  have e : A + (A-L) = L := by
    rw [← add_sub_assoc]
    have eq (X : Binary N) : X + X = 0 := Matrix.ext fun i j => zmod2_add_self (X i j)
    rw [eq A, zero_sub]
    exact (neg_eq_of_add_eq_zero_left (eq L))
  rw [e]

end RhoFloor.Track63
