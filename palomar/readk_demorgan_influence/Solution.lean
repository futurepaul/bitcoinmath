import Mathlib

/-! Total influence of binary De Morgan formulas under arbitrary product laws.
Size counts literal occurrences, including repetitions. -/
set_option autoImplicit false
noncomputable section

namespace ReadKDeMorganInfluence

inductive DeMorganFormula (n : ℕ) where
  | lit (i : Fin n) (pos : Bool)
  | and (l r : DeMorganFormula n)
  | or (l r : DeMorganFormula n)

variable {n : ℕ}

namespace DeMorganFormula

def size : DeMorganFormula n → ℕ
  | lit _ _ => 1
  | and l r | or l r => l.size + r.size

def varOcc (i : Fin n) : DeMorganFormula n → ℕ
  | lit j _ => if i = j then 1 else 0
  | and l r | or l r => l.varOcc i + r.varOcc i

def readCount (f : DeMorganFormula n) : ℕ :=
  Finset.univ.sup fun i => f.varOcc i

def eval : DeMorganFormula n → (Fin n → Bool) → Bool
  | lit i pos, x => if pos then x i else !(x i)
  | and l r, x => l.eval x && r.eval x
  | or l r, x => l.eval x || r.eval x

end DeMorganFormula

def prodWeight (p : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if x i then p i else 1 - p i

def totalInfluence (p : Fin n → ℝ) (f : DeMorganFormula n) : ℝ :=
  ∑ i : Fin n, p i * (1 - p i) * ∑ x : Fin n → Bool,
    if f.eval (Function.update x i false) ≠ f.eval (Function.update x i true)
    then prodWeight p x else 0

def phi : ℝ := (1 + Real.sqrt 5) / 2

def betaStar : ℝ := 1 - Real.logb 2 phi

/-!
## Guide to the proof

All expectations are finite sums. The public results are collected at the end.
The two constructions use independent NAND steps at bias 1 / phi. Each pair
of steps produces one four-input Valiant gate.

For the upper bound, `golden` controls the two coefficients at an independent
gate. `Moments` bounds every positive integral moment of a nonnegative function
by (j!)^(d+2) K^j R. The local sensitivity `W` has mean twice the total
influence. We take R to be the output variance raised to η. `combine` handles
mixed orders, and `Good.plug_piece` lets us insert a previously assembled
independent child into a monotone hole.

At a balanced cut, `Plan.peak` measures the largest number of copies of a
coordinate in any one piece. At read k+1, coordinates with peak at most k
go into the first group. The remaining coordinates occur in only one piece
each. `Plan.separated` and `Plan.remaining` implement these two cases.
`Schedule.bound` joins the groups using Pascal's identity and Hölder.
`all_reads` performs the outer induction. This argument also handles
zero variance and empty groups.

## Finite product laws and independence
-/

namespace Internal
open Finset DeMorganFormula

abbrev Cube (n : ℕ) := Fin n → Bool

def avg (p : Fin n → ℝ) (F : Cube n → ℝ) : ℝ := ∑ x, prodWeight p x * F x

def bit (b : Bool) : ℝ := if b then 1 else 0

def mean (p : Fin n → ℝ) (f : Cube n → Bool) := avg p fun x => bit (f x)

def pivot (f : Cube n → Bool) (i : Fin n) (x : Cube n) : ℝ :=
  if f (Function.update x i false) ≠ f (Function.update x i true) then 1 else 0

def infSum (p : Fin n → ℝ) (f : Cube n → Bool) : ℝ :=
  ∑ i, p i * (1 - p i) * avg p (pivot f i)

lemma total_eq (p : Fin n → ℝ) (f : DeMorganFormula n) :
    totalInfluence p f = infSum p f.eval := by
  simp [totalInfluence, infSum, avg, pivot, mul_ite]

lemma weight_sum (p : Fin n → ℝ) : ∑ x, prodWeight p x = 1 := by
  let F := fun (i : Fin n) (v : Bool) => if v then p i else 1 - p i
  change (∑ x : Cube n, ∏ i, F i (x i)) = 1
  rw [← Fintype.prod_sum (κ := fun _ => Bool) F]
  simp [F]

lemma mean_var (p : Fin n → ℝ) (i : Fin n) : mean p (fun x => x i) = p i := by
  let F := fun (j : Fin n) (v : Bool) =>
    (if v then p j else 1 - p j) * (if i = j then bit v else 1)
  calc
    _ = ∑ x : Cube n, ∏ j, F j (x j) := by
      unfold mean avg prodWeight
      apply sum_congr rfl
      intro x _
      dsimp [F]
      rw [prod_mul_distrib, Fintype.prod_ite_eq i (fun j => bit (x j))]
    _ = ∏ j, ∑ v, F j v := (Fintype.prod_sum (κ := fun _ => Bool) F).symm
    _ = ∏ j, if i = j then p j else 1 := by
      apply prod_congr rfl
      intro j _
      by_cases h : i = j <;> simp [F, bit, h]
    _ = _ := Fintype.prod_ite_eq i p

def Uses {α : Type} (s : Finset (Fin n)) (f : Cube n → α) : Prop :=
  ∀ ⦃x y⦄, (∀ i ∈ s, x i = y i) → f x = f y

variable {s t : Finset (Fin n)} {f g : Cube n → Bool}

lemma Uses.pivot {i : Fin n} (hf : Uses s f) : Uses s (pivot f i) := by
  intro x y h
  have e (b : Bool) : f (Function.update x i b) = f (Function.update y i b) := by
    apply hf
    intro j hj
    by_cases he : j = i
    · subst j; simp
    · simp [Function.update_of_ne he, h j hj]
  unfold Internal.pivot
  rw [e, e]

lemma Uses.inert (hf : Uses s f) {i : Fin n} (hi : i ∉ s) (x : Cube n) (b : Bool) :
    f (Function.update x i b) = f x := by
  apply hf
  intro j hj
  exact Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _

lemma Uses.bit (hf : Uses s f) : Uses s (fun x => bit (f x)) :=
  fun _ _ h => congrArg Internal.bit (hf h)

def mix (s : Finset (Fin n)) (x y : Cube n) : Cube n := fun i => if i ∈ s then x i else y i

def exchange (s : Finset (Fin n)) : Cube n × Cube n ≃ Cube n × Cube n where
  toFun z := (mix s z.1 z.2, mix s z.2 z.1)
  invFun z := (mix s z.1 z.2, mix s z.2 z.1)
  left_inv z := by ext i <;> by_cases h : i ∈ s <;> simp [mix, h]
  right_inv z := by ext i <;> by_cases h : i ∈ s <;> simp [mix, h]

lemma mix_weight (p : Fin n → ℝ) (s : Finset (Fin n)) (x y : Cube n) :
    prodWeight p (mix s x y) * prodWeight p (mix s y x) = prodWeight p x * prodWeight p y := by
  unfold prodWeight
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [mix, h, mul_comm]

/-- Swap whole coordinates of two independent samples. This also covers point masses. -/
lemma independent (p : Fin n → ℝ) (hst : Disjoint s t)
    {F G : Cube n → ℝ} (hf : Uses s F) (hg : Uses t G) :
    avg p (fun x => F x * G x) = avg p F * avg p G := by
  let A := fun z : Cube n × Cube n =>
    prodWeight p z.1 * prodWeight p z.2 * (F z.1 * G z.1)
  calc
    _ = ∑ z, A z := by
      rw [Fintype.sum_prod_type]
      unfold avg
      apply sum_congr rfl
      intro x _
      dsimp [A]
      rw [← sum_mul, ← mul_sum, weight_sum, mul_one]
    _ = ∑ z, A (exchange s z) := ((exchange s).sum_comp A).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold avg
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      have ef : F (mix s x y) = F x := hf fun i hi => ite_eq_left hi
      have eg : G (mix s x y) = G y :=
        hg fun i hi => ite_eq_right (fun h => disjoint_left.mp hst h hi)
      dsimp [A, exchange]
      rw [mix_weight, ef, eg]
      ring

lemma mean_and (p : Fin n → ℝ) (hst : Disjoint s t) (hf : Uses s f) (hg : Uses t g) :
    mean p (fun x => f x && g x) = mean p f * mean p g := by
  unfold mean
  rw [← independent p hst hf.bit hg.bit]
  congr 1
  funext x
  dsimp only
  cases f x <;> cases g x <;> simp [bit]

lemma mean_not (p : Fin n → ℝ) (f : Cube n → Bool) :
    mean p (fun x => !(f x)) = 1 - mean p f := by
  have h (b : Bool) : bit (!b) = 1 - bit b := by cases b <;> simp [bit]
  simp only [mean, avg, h, mul_sub, mul_one, sum_sub_distrib, weight_sum]

lemma inf_not (p : Fin n → ℝ) (f : Cube n → Bool) :
    infSum p (fun x => !(f x)) = infSum p f := by
  simp [infSum, avg, pivot]

lemma inf_var (p : Fin n → ℝ) (i : Fin n) :
    infSum p (fun x => x i) = p i * (1 - p i) := by
  unfold infSum
  rw [sum_eq_single i]
  · simp [avg, pivot, weight_sum]
  · intro j _ h
    simp [avg, pivot, Function.update_of_ne (Ne.symm h)]
  · simp

lemma inf_and (p : Fin n → ℝ) (hst : Disjoint s t) (hf : Uses s f) (hg : Uses t g) :
    infSum p (fun x => f x && g x) = infSum p f * mean p g + infSum p g * mean p f := by
  unfold infSum
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h (x : Cube n) : pivot (fun z => f z && g z) i x =
      pivot f i x * bit (g x) + pivot g i x * bit (f x) := by
    by_cases hi : i ∈ s
    · have hi' := fun b => hg.inert (fun h => disjoint_left.mp hst hi h) x b
      cases e : g x <;> simp [pivot, hi', e, bit]
    · have hi' := hf.inert hi x
      cases e : f x <;> simp [pivot, hi', e, bit]
  unfold mean
  rw [mul_assoc _ (avg p (pivot f i)), mul_assoc _ (avg p (pivot g i)), ← independent p hst (hf.pivot (i := i)) hg.bit,
    ← independent p hst.symm (hg.pivot (i := i)) hf.bit, ← mul_add]
  simp only [avg, h, mul_add, sum_add_distrib]

lemma inf_xor (p : Fin n → ℝ) (hst : Disjoint s t) (hf : Uses s f) (hg : Uses t g) :
    infSum p (fun x => f x ^^ g x) = infSum p f + infSum p g := by
  have h (i : Fin n) (x : Cube n) :
      pivot (fun z => f z ^^ g z) i x = pivot f i x + pivot g i x := by
    by_cases hi : i ∈ s
    · have hi' := fun b => hg.inert (fun h => disjoint_left.mp hst hi h) x b
      cases e : g x <;> simp [pivot, hi', e]
    · have hi' := hf.inert hi x
      cases e : f x <;> simp [pivot, hi', e]
  simp only [infSum, avg, h, mul_add, sum_add_distrib]

end Internal
end ReadKDeMorganInfluence

/-! ## Valiant trees and disjoint XOR -/

namespace ReadKDeMorganInfluence
namespace Internal
open Finset DeMorganFormula

variable {n : ℕ}

lemma one_lt_phi : 1 < phi := by
  unfold phi
  have hs : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

lemma phi_pos : 0 < phi := lt_trans zero_lt_one one_lt_phi

lemma phi_sq : phi ^ 2 = 1 + phi := by
  unfold phi
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

def bias : ℝ := 1 / phi

lemma bias_mem : 0 ≤ bias ∧ bias ≤ 1 :=
  ⟨div_nonneg zero_le_one phi_pos.le, (div_le_iff₀ phi_pos).mpr (by linarith [one_lt_phi])⟩

lemma fixed_bias : 1 - bias * bias = bias := by
  unfold bias
  have := phi_pos
  field_simp
  linarith [phi_sq]

lemma binary_scale : (2 : ℝ) ^ betaStar = 2 * bias := by
  rw [betaStar, Real.rpow_sub (by norm_num), Real.rpow_one,
    Real.rpow_logb (by norm_num) (by norm_num) phi_pos, bias]
  ring

def dual : DeMorganFormula n → DeMorganFormula n
  | .lit i b => .lit i (!b)
  | .and a b => .or (dual a) (dual b)
  | .or a b => .and (dual a) (dual b)

@[simp] lemma dual_size (a : DeMorganFormula n) : (dual a).size = a.size := by
  induction a <;> simp_all [dual, size]

@[simp] lemma dual_occ (a : DeMorganFormula n) (i : Fin n) :
    (dual a).varOcc i = a.varOcc i := by
  induction a <;> simp_all [dual, varOcc]

@[simp] lemma dual_eval (a : DeMorganFormula n) (x : Cube n) :
    (dual a).eval x = !(a.eval x) := by
  induction a with
  | lit i b => cases b <;> simp [dual, eval]
  | and a b ha hb | or a b ha hb => simp [dual, eval, ha, hb]

lemma uses_eval (a : DeMorganFormula n) {s : Finset (Fin n)}
    (hs : ∀ i, i ∉ s → a.varOcc i = 0) : Uses s a.eval := by
  intro x y h
  induction a with
  | lit i b =>
    have hi : i ∈ s := by
      by_contra h'
      simpa [varOcc] using hs i h'
    simp [eval, h i hi]
  | and a b ha hb | or a b ha hb =>
    simp only [varOcc, Nat.add_eq_zero_iff] at hs
    rw [eval, eval, ha (fun i hi => (hs i hi).1), hb (fun i hi => (hs i hi).2)]

lemma split_set (s : Finset (Fin n)) (m : ℕ) (h : s.card = 2 * m) :
    ∃ a b : Finset (Fin n), Disjoint a b ∧ a ∪ b = s ∧ a.card = m ∧ b.card = m := by
  obtain ⟨a, ha, hc⟩ := exists_subset_card_eq (s := s) (n := m) (by omega)
  exact ⟨s \ a, a, disjoint_sdiff.symm, sdiff_union_of_subset ha,
    by rw [card_sdiff_of_subset ha, hc]; omega, hc⟩

def Val (s : Finset (Fin n)) (a : DeMorganFormula n) : Prop :=
  a.size = s.card ∧ (∀ i, a.varOcc i = if i ∈ s then 1 else 0) ∧
  mean (fun _ => bias) a.eval = bias ∧
  infSum (fun _ => bias) a.eval = bias * (1 - bias) * (s.card : ℝ) ^ betaStar

lemma Val.uses {s : Finset (Fin n)} {a : DeMorganFormula n} (h : Val s a) : Uses s a.eval :=
  uses_eval a fun i hi => by simp [h.2.1, hi]

/-- Each NAND level preserves the golden bias. Two levels give Valiant's four-input gate. -/
lemma val_tree (j : ℕ) (s : Finset (Fin n)) (hs : s.card = 2 ^ j) :
    ∃ a : DeMorganFormula n, Val s a := by
  induction j generalizing s with
  | zero =>
    obtain ⟨i, rfl⟩ := card_eq_one.mp (by simpa using hs)
    refine ⟨.lit i true, by simp [size], by simp [varOcc], ?_, ?_⟩
    · simpa [eval] using mean_var (fun _ => bias) i
    · simpa [eval] using inf_var (fun _ => bias) i
  | succ j ih =>
    rw [pow_succ'] at hs
    obtain ⟨u, v, huv, he, hu, hv⟩ := split_set s _ hs
    obtain ⟨a, ha⟩ := ih u hu
    obtain ⟨b, hb⟩ := ih v hv
    refine ⟨dual (.and a b), ?_, ?_, ?_, ?_⟩
    · simp only [dual_size, size, ha.1, hb.1, hu, hv, hs, two_mul]
    · intro i
      rw [dual_occ, varOcc, ha.2.1, hb.2.1, ← he]
      by_cases hi : i ∈ u
      · simp [hi, disjoint_left.mp huv hi]
      · simp [hi]
    · have e : (dual (.and a b)).eval = fun x => !(a.eval x && b.eval x) := by
        funext x; rw [dual_eval, eval]
      rw [e, mean_not, mean_and _ huv ha.uses hb.uses, ha.2.2.1, hb.2.2.1, fixed_bias]
    · have e : (dual (.and a b)).eval = fun x => !(a.eval x && b.eval x) := by
        funext x; rw [dual_eval, eval]
      rw [e, inf_not, inf_and _ huv ha.uses hb.uses, ha.2.2.1, hb.2.2.1,
        ha.2.2.2, hb.2.2.2, hu, hv, hs, Nat.cast_mul, Nat.cast_ofNat,
        Real.mul_rpow (by norm_num) (by positivity), binary_scale]
      ring

def xorTree (a b : DeMorganFormula n) :=
  DeMorganFormula.or (.and a (dual b)) (.and (dual a) b)

lemma xor_eval (a b : DeMorganFormula n) :
    (xorTree a b).eval = fun x => a.eval x ^^ b.eval x := by
  funext x
  simp only [xorTree, eval, dual_eval]
  cases a.eval x <;> cases b.eval x <;> rfl

lemma pow_four (t : ℕ) : (4 : ℕ) ^ t = 2 ^ (2 * t) := by rw [pow_mul]; rfl

end Internal

end ReadKDeMorganInfluence

/-! ## Pascal sums and the sublogarithmic regime -/

namespace ReadKDeMorganInfluence
namespace Internal
open Finset Real

lemma phi_lt_two : phi < 2 := by
  unfold phi
  have hs : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  linarith

lemma beta_pos : 0 < betaStar := by
  have h := logb_lt_logb (b := 2) (by norm_num) phi_pos phi_lt_two
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [show logb 2 2 = 1 by rw [logb, div_self h2.ne']] at h
  exact sub_pos.mpr h

lemma beta_lt_one : betaStar < 1 := sub_lt_self _ (logb_pos (by norm_num) one_lt_phi)

def G (k H : ℕ) : ℕ := ∑ i ∈ range k, H.choose i

lemma G_succ (k H : ℕ) : G (k+1) (H+1) = G (k+1) H + G k H := by
  unfold G
  rw [sum_range_succ', sum_range_succ' (fun i => H.choose i)]
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, sum_add_distrib]
  ac_rfl

lemma G_base (k : ℕ) : G (k+1) 0 = 1 := by
  rw [G, sum_range_succ']
  simp

lemma G_ge_one {k : ℕ} (hk : 1 ≤ k) (H : ℕ) : 1 ≤ G k H := by
  obtain _ | k := k
  · omega
  rw [G, sum_range_succ', Nat.choose_zero_right]
  omega

/-- Summing the loss of one read over all possible first separation depths. -/
lemma G_hockey (k H : ℕ) : 1 + ∑ i ∈ range H, G k i = G (k+1) H := by
  induction H with
  | zero => simp [G_base]
  | succ H ih => rw [sum_range_succ, ← add_assoc, ih, G_succ]

/-- A fixed tilt avoids any need to split into cases according to k / H. -/
lemma G_tilt {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (k H : ℕ) :
    (G k H : ℝ) * r ^ k ≤ (1+r) ^ H := by
  induction H generalizing k with
  | zero =>
    cases k with
    | zero => simp [G]
    | succ k => simpa [G_base] using pow_le_one₀ hr.le hr' (n := k+1)
  | succ H ih =>
    cases k with
    | zero => simpa [G] using (show 0 ≤ (1+r) ^ (H+1) by positivity)
    | succ k =>
      rw [G_succ, Nat.cast_add, add_mul, pow_succ (1+r), mul_add, mul_one]
      apply add_le_add (ih (k+1))
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih k) hr.le

lemma height_bound {S : ℝ} (hS : 2 ≤ S) :
    (⌈logb (3/2) S⌉₊ : ℝ) ≤ 2 * (log S / log (3/2)) := by
  have h : 1 ≤ logb (3/2) S :=
    (le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 3/2))).mpr (by
      rw [one_mul]
      exact log_le_log (by norm_num) (by linarith))
  exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ logb (3/2) S)).le.trans
    (by change logb (3/2) S + 1 ≤ 2 * logb (3/2) S; linarith)

lemma growth {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (S : ℝ), 1 ≤ k → 2 ≤ S →
      (k : ℝ) ≤ c * logb 2 S →
      C ^ k * ((G k ⌈logb (3/2) S⌉₊ : ℝ) ^ (1 - betaStar)) ≤ S ^ ε := by
  have hl : 0 < log (3/2) := log_pos (by norm_num)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let r := min 1 (ε * log (3/2) / 4)
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hr' : r ≤ 1 := min_le_left _ _
  have hr'' : r ≤ ε * log (3/2) / 4 := min_le_right _ _
  let B := 1 + C/r
  have hB : 1 < B := lt_add_of_pos_right _ (by positivity)
  have hB' : 0 < B := zero_lt_one.trans hB
  have hlB := log_pos hB
  refine ⟨ε * log 2 / (2 * log B), by positivity, ?_⟩
  intro k S hk hS hk'
  let H := ⌈logb (3/2) S⌉₊
  have hS' : 0 < S := by linarith
  have hlogS : 0 ≤ log S := log_nonneg (by linarith)
  have hkg : 1 ≤ (G k H : ℝ) := by exact_mod_cast G_ge_one hk H
  have hcost : (k : ℝ) * log B ≤ ε * log S / 2 := by
    apply (mul_le_mul_of_nonneg_right hk' hlB.le).trans
    unfold logb
    apply le_of_eq
    field_simp
  have hht : (H : ℝ) * log (1+r) ≤ ε * log S / 2 := by
    calc
      _ ≤ (H : ℝ) * r := by
        gcongr
        linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+r)]
      _ ≤ (2 * (log S / log (3/2))) * (ε * log (3/2) / 4) :=
        mul_le_mul (height_bound hS) hr'' hr.le (by positivity)
      _ = _ := by field_simp; ring
  calc
    _ ≤ C ^ k * (G k H : ℝ) := by
      have hp := rpow_le_rpow_of_exponent_le hkg (sub_le_self 1 beta_pos.le)
      rw [rpow_one] at hp
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (C/r)^k * ((G k H : ℝ) * r^k) := by rw [div_pow]; field_simp
    _ ≤ B^k * (1+r)^H := by
      apply mul_le_mul _ (G_tilt hr hr' k H) (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by unfold B; linarith) _
    _ ≤ S ^ ε := by
      rw [← log_le_log_iff (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_pow, log_pow, log_rpow hS']
      linarith

end Internal
end ReadKDeMorganInfluence

/-! ## The sharp inequality -/

namespace ReadKDeMorganInfluence.Internal
open Real Set

/-! The two-variable inequality via the entropy formula for log-sum-exp.

Write t for the share of the first summand. Optimizing the two logarithms
separately leaves the scalar function L below. The numerator of its second
derivative decreases on [0,1/2], so boundary and midpoint suffice. -/
namespace Entropy

def E (x : ℝ) := x * log x
def M (s b t : ℝ) := s*t + b*(1-t)

def L (s b t : ℝ) : ℝ :=
  (s+b-1) * (E t + E (1-t)) + E s + E b - E (M s b t) - E (M b s t)

def L' (s b t : ℝ) : ℝ :=
  (s+b-1) * (log t - log (1-t)) - (s-b) * (log (M s b t) - log (M b s t))

def L'' (s b t : ℝ) : ℝ :=
  (s+b-1) * (1/t + 1/(1-t)) - (s-b)^2 * (1/M s b t + 1/M b s t)

variable {s b t : ℝ}

lemma M_pos (hs : 0 < s) (hb : 0 < b) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < M s b t := add_pos (mul_pos hs ht.1) (mul_pos hb (sub_pos.mpr ht.2))

lemma M_deriv (s b t : ℝ) : HasDerivAt (M s b) (s-b) t := by
  convert (((hasDerivAt_id' t).const_mul s).add
    (((hasDerivAt_id' t).const_sub 1).const_mul b)) using 1
  · rfl
  ring

lemma L_cont (s b : ℝ) : Continuous (L s b) := by
  have hE : Continuous E := continuous_mul_log
  unfold L M
  fun_prop

lemma L_deriv (hs : 0 < s) (hb : 0 < b) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (L s b) (L' s b t) t := by
  have h := (hasDerivAt_mul_log ht.1.ne').add
    ((hasDerivAt_mul_log (sub_pos.mpr ht.2).ne').comp t ((hasDerivAt_id' t).const_sub 1))
  have h₁ := (hasDerivAt_mul_log (M_pos hs hb ht).ne').comp t (M_deriv s b t)
  have h₂ := (hasDerivAt_mul_log (M_pos hb hs ht).ne').comp t (M_deriv b s t)
  convert (((((h.const_mul (s+b-1)).add_const (E s)).add_const (E b)).sub h₁).sub h₂)
    using 1
  · rfl
  unfold L'
  ring

lemma L'_deriv (hs : 0 < s) (hb : 0 < b) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (L' s b) (L'' s b t) t := by
  have h := ((hasDerivAt_id' t).log ht.1.ne').sub
    (((hasDerivAt_id' t).const_sub 1).log (sub_pos.mpr ht.2).ne')
  have h₁ := (M_deriv s b t).log (M_pos hs hb ht).ne'
  have h₂ := (M_deriv b s t).log (M_pos hb hs ht).ne'
  convert (h.const_mul (s+b-1)).sub ((h₁.sub h₂).const_mul (s-b)) using 1
  · rfl
  unfold L''
  ring

lemma numerator (hs : 0 < s) (hb : 0 < b) (ht : t ∈ Ioo (0 : ℝ) 1) :
    L'' s b t * (t * (1-t) * M s b t * M b s t) =
      (s+b-1)*s*b - (s-b)^2*t*(1-t) := by
  have h₁ := M_pos hs hb ht
  have h₂ := M_pos hb hs ht
  have h₃ := ht.1
  have h₄ := sub_pos.mpr ht.2
  unfold L''
  field_simp
  unfold M
  ring

lemma shape (hs : 0 < s) (hb : 0 < b) (hmid : L s b (1/2) = 0)
    (ht : 0 < t) (ht' : t < 1/2) : L s b t ≤ 0 := by
  by_contra! h
  have h0 : L s b 0 = 0 := by simp [L, E, M]
  have hmid' : L' s b (1/2) = 0 := by
    rw [L', show (1:ℝ) - 1/2 = 1/2 by norm_num,
      show M s b (1/2) = M b s (1/2) by unfold M; ring]
    ring
  obtain ⟨u, hu, eu⟩ := exists_hasDerivAt_eq_slope _ (L' s b) ht (L_cont s b).continuousOn
    (fun x hx => L_deriv hs hb ⟨hx.1, by linarith [hx.2]⟩)
  obtain ⟨v, hv, ev⟩ := exists_hasDerivAt_eq_slope _ (L' s b) ht' (L_cont s b).continuousOn
    (fun x hx => L_deriv hs hb ⟨ht.trans hx.1, by linarith [hx.2]⟩)
  have du : 0 < L' s b u := by rw [eu, h0, sub_zero, sub_zero]; exact div_pos h ht
  have dv : L' s b v < 0 := by
    rw [ev, hmid]
    exact div_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr ht')
  have huv := hu.2.trans hv.1
  have hder : ∀ x ∈ Icc u (1/2 : ℝ), HasDerivAt (L' s b) (L'' s b x) x :=
    fun x hx => L'_deriv hs hb ⟨hu.1.trans_le hx.1, by linarith [hx.2]⟩
  obtain ⟨x, hx, ex⟩ := exists_hasDerivAt_eq_slope (L' s b) (L'' s b) huv
    (fun w hw => (hder w ⟨hw.1, hw.2.trans hv.2.le⟩).continuousAt.continuousWithinAt)
    (fun w hw => hder w ⟨hw.1.le, (hw.2.trans hv.2).le⟩)
  obtain ⟨y, hy, ey⟩ := exists_hasDerivAt_eq_slope (L' s b) (L'' s b) hv.2
    (fun w hw => (hder w ⟨huv.le.trans hw.1, hw.2⟩).continuousAt.continuousWithinAt)
    (fun w hw => hder w ⟨(huv.trans hw.1).le, hw.2.le⟩)
  have dx : L'' s b x < 0 := by
    rw [ex]; exact div_neg_of_neg_of_pos (sub_neg.mpr (dv.trans du)) (sub_pos.mpr huv)
  have dy : 0 < L'' s b y := by
    rw [ey, hmid']; exact div_pos (sub_pos.mpr dv) (sub_pos.mpr hv.2)
  have xy := hx.2.trans hy.1
  have xi : x ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hx.1, by linarith [hy.2]⟩
  have yi : y ∈ Ioo (0 : ℝ) 1 := ⟨xi.1.trans xy, by linarith [hy.2]⟩
  have pos (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) : 0 < z*(1-z)*M s b z*M b s z :=
    mul_pos (mul_pos (mul_pos hz.1 (sub_pos.mpr hz.2)) (M_pos hs hb hz)) (M_pos hb hs hz)
  have nx := mul_neg_of_neg_of_pos dx (pos x xi)
  have ny := mul_pos dy (pos y yi)
  rw [numerator hs hb xi] at nx
  rw [numerator hs hb yi] at ny
  have hxy : x * (1-x) ≤ y * (1-y) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr xy.le) (show 0 ≤ 1-y-x by linarith [hy.2])]
  linarith [mul_le_mul_of_nonneg_left hxy (sq_nonneg (s-b))]

lemma L_le (hs : 0 < s) (hb : 0 < b) (hmid : L s b (1/2) = 0)
    (ht : t ∈ Ioo (0 : ℝ) 1) : L s b t ≤ 0 := by
  rcases lt_trichotomy t (1/2) with h|h|h
  · exact shape hs hb hmid ht.1 h
  · rw [h, hmid]
  · have symm : L s b t = L s b (1-t) := by
      unfold L M
      rw [sub_sub_cancel, show s*(1-t)+b*t = b*t+s*(1-t) by ring,
        show b*(1-t)+s*t = s*t+b*(1-t) by ring]
      ring
    rw [symm]
    exact shape hs hb hmid (sub_pos.mpr ht.2) (by linarith)

lemma tangent {x u d : ℝ} (hx : 0 < x) (hu : 0 < u) (hd : 0 < d) :
    x * log u ≤ E x - x * log d + (d*u - x) := by
  have h := log_le_sub_one_of_pos (div_pos (mul_pos hd hu) hx)
  rw [log_div (mul_pos hd hu).ne' hx.ne', log_mul hd.ne' hu.ne'] at h
  have e : x * (d*u/x) = d*u := by field_simp
  have h' := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub x (d*u/x), e] at h'
  unfold E
  linarith

lemma optimize {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : u ∈ Ioo (0 : ℝ) 1) :
    x*log u + y*log (1-u) ≤ E x + E y - E (x+y) := by
  have h := add_le_add (tangent hx hu.1 (add_pos hx hy))
    (tangent hy (sub_pos.mpr hu.2) (add_pos hx hy))
  unfold E at *
  linarith

lemma E_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : E (x*y) = x * E y + y * E x := by
  unfold E
  rw [log_mul hx.ne' hy.ne']
  ring

lemma share {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (he : t = A / (A+B)) :
    log (A+B) = t * log A + (1-t) * log B - E t - E (1-t) := by
  have hd := add_pos hA hB
  have h : 1-t = B / (A+B) := by rw [he]; field_simp; ring
  have h1 : log t = log A - log (A+B) := by rw [he, log_div hA.ne' hd.ne']
  have h2 : log (1-t) = log B - log (A+B) := by rw [h, log_div hB.ne' hd.ne']
  unfold E
  rw [h1, h2]
  ring

lemma estimate {u z : ℝ} (hs : 0 < s) (hb : 0 < b) (hmid : L s b (1/2) = 0)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    u^s * (1-z)^b + z^s * (1-u)^b ≤ 1 := by
  let A := u^s * (1-z)^b
  let B := z^s * (1-u)^b
  have hu' := sub_pos.mpr hu.2
  have hz' := sub_pos.mpr hz.2
  have hA : 0 < A := mul_pos (rpow_pos_of_pos hu.1 _) (rpow_pos_of_pos hz' _)
  have hB : 0 < B := mul_pos (rpow_pos_of_pos hz.1 _) (rpow_pos_of_pos hu' _)
  let t := A / (A+B)
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hA (add_pos hA hB), (div_lt_one (add_pos hA hB)).mpr (by linarith)⟩
  have ht' := sub_pos.mpr ht.2
  have h1 := optimize (mul_pos hs ht.1) (mul_pos hb ht') hu
  have h2 := optimize (mul_pos hb ht.1) (mul_pos hs ht') (u := 1-z)
    ⟨hz', sub_lt_self _ hz.1⟩
  rw [sub_sub_cancel] at h2
  simp only [E_mul hs ht.1, E_mul hb ht', E_mul hb ht.1, E_mul hs ht'] at h1 h2
  change A+B ≤ 1
  rw [← log_le_log_iff (add_pos hA hB) one_pos, log_one, share hA hB (t := t) rfl]
  apply le_trans _ (L_le hs hb hmid ht)
  unfold A B
  rw [log_mul (rpow_pos_of_pos hu.1 s).ne' (rpow_pos_of_pos hz' b).ne',
    log_mul (rpow_pos_of_pos hz.1 s).ne' (rpow_pos_of_pos hu' b).ne',
    log_rpow hu.1, log_rpow hz', log_rpow hz.1, log_rpow hu']
  unfold L M
  linarith

lemma square {u z : ℝ} (hs : 0 < s) (hb : 0 < b) (hmid : L s b (1/2) = 0)
    (hu : u ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) :
    u^s * (1-z)^b + z^s * (1-u)^b ≤ 1 := by
  have hu₁ := rpow_le_one hu.1 hu.2 hs.le
  have hz₁ := rpow_le_one hz.1 hz.2 hs.le
  have hu₂ := rpow_le_one (sub_nonneg.mpr hu.2) (sub_le_self 1 hu.1) hb.le
  have hz₂ := rpow_le_one (sub_nonneg.mpr hz.2) (sub_le_self 1 hz.1) hb.le
  rcases hu.1.eq_or_lt with e|u0
  · simpa [← e, zero_rpow hs.ne'] using hz₁
  rcases hu.2.eq_or_lt with e|u1
  · simpa [e, zero_rpow hb.ne'] using hz₂
  rcases hz.1.eq_or_lt with e|z0
  · simpa [← e, zero_rpow hs.ne'] using hu₁
  rcases hz.2.eq_or_lt with e|z1
  · simpa [e, zero_rpow hb.ne'] using hu₂
  exact estimate hs hb hmid ⟨u0,u1⟩ ⟨z0,z1⟩

end Entropy

def q : ℝ := log 2 / log phi
def b : ℝ := q / (phi + 2)
def s : ℝ := phi * b
def a : ℝ := s + b
def η : ℝ := a / q

lemma q_pos : 0 < q := div_pos (log_pos (by norm_num)) (log_pos one_lt_phi)
lemma b_pos : 0 < b := div_pos q_pos (by linarith [phi_pos])
lemma s_pos : 0 < s := mul_pos phi_pos b_pos
lemma a_pos : 0 < a := add_pos s_pos b_pos
lemma q_eq : s + 2*b = q := by
  unfold s b
  have := phi_pos
  field_simp

lemma q_log : q * log phi = log 2 := div_mul_cancel₀ _ (log_pos one_lt_phi).ne'

lemma a_eq : s+b = phi^2*b := by rw [phi_sq, s]; ring

lemma at_midpoint : Entropy.L s b (1/2) = 0 := by
  have hM : Entropy.M s b (1/2) = (s+b)/2 := by unfold Entropy.M; ring
  have hM' : Entropy.M b s (1/2) = (s+b)/2 := by unfold Entropy.M; ring
  have ls : log s = log phi + log b := log_mul phi_pos.ne' b_pos.ne'
  have la : log ((s+b)/2) = 2*log phi + log b - log 2 := by
    rw [log_div (add_pos s_pos b_pos).ne' (by norm_num), a_eq,
      log_mul (pow_pos phi_pos 2).ne' b_pos.ne', log_pow, Nat.cast_ofNat]
  rw [Entropy.L, hM, hM', show (1 : ℝ) - 1/2 = 1/2 by norm_num]
  unfold Entropy.E
  rw [ls, la, log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0), log_one]
  have h := q_log
  rw [← q_eq] at h
  linarith

lemma scaleTerm {y u d : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    u^s * (y*u)^b * d^a = y^b * (u*d)^a := by
  rw [mul_rpow hy hu, mul_rpow hu hd, show u^a = u^s * u^b from
    rpow_add' hu a_pos.ne']
  ring

/-- Sharp golden-ratio inequality on the full unit square. -/
theorem golden {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    y^b * (1-x)^a + x^b * (1-y)^a ≤ (1-x*y)^a := by
  have h1 : x*y ≤ x := mul_le_of_le_one_right hx.1 hy.2
  have h2 : x*y ≤ y := mul_le_of_le_one_left hy.1 hx.2
  rcases (h1.trans hx.2).eq_or_lt with h|h
  · have ex := hx.2.antisymm (by linarith)
    have ey := hy.2.antisymm (by linarith)
    simp [ex, ey, zero_rpow a_pos.ne']
  let d := 1-x*y
  have hd : 0 < d := sub_pos.mpr h
  let u := (1-x)/d
  let z := (1-y)/d
  have hu : u ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.2) hd.le, (div_le_one hd).mpr (sub_le_sub_left h1 1)⟩
  have hz : z ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hy.2) hd.le, (div_le_one hd).mpr (sub_le_sub_left h2 1)⟩
  have eu : u*d = 1-x := div_mul_cancel₀ _ hd.ne'
  have ez : z*d = 1-y := div_mul_cancel₀ _ hd.ne'
  have hzu : 1-z = y*u := by
    apply mul_right_cancel₀ hd.ne'
    rw [sub_mul, one_mul, ez, mul_assoc, eu]; unfold d; ring
  have huz : 1-u = x*z := by
    apply mul_right_cancel₀ hd.ne'
    rw [sub_mul, one_mul, eu, mul_assoc, ez]; unfold d; ring
  have hi := mul_le_mul_of_nonneg_right (Entropy.square s_pos b_pos at_midpoint hu hz)
    (rpow_nonneg hd.le a)
  rw [add_mul, hzu, huz, scaleTerm hy.1 hu.1 hd.le, scaleTerm hx.1 hz.1 hd.le,
    eu, ez, one_mul] at hi
  exact hi

end ReadKDeMorganInfluence.Internal

/-! ## Golden exponents and the read-one first moment -/

namespace ReadKDeMorganInfluence.Internal
open Real Set Finset DeMorganFormula

lemma q_inv : q⁻¹ = 1 - betaStar := by
  rw [q, inv_div, betaStar, sub_sub_cancel, logb]

lemma q_gt_one : 1 < q := by
  rw [q, lt_div_iff₀ (log_pos one_lt_phi), one_mul]
  exact log_lt_log phi_pos phi_lt_two

lemma eta_pos : 0 < η := div_pos a_pos q_pos

lemma eta_q : η * q = a := div_mul_cancel₀ _ q_pos.ne'

lemma b_eq : b = q - a := by unfold a; linarith [q_eq]

lemma eta_lt_one : η < 1 := by
  rw [η, div_lt_one q_pos]
  linarith [b_eq, b_pos]

lemma eta_gt_half : 1/2 < η := by
  rw [η, lt_div_iff₀ q_pos, a]
  linarith [q_eq, s_pos]

lemma eta_lt_three_fourths : η < 3/4 := by
  rw [η, div_lt_iff₀ q_pos, a]
  have h : s < 2*b := mul_lt_mul_of_pos_right phi_lt_two b_pos
  linarith [q_eq]

lemma phi_seven : phi^7 < 32 := by
  have ht : phi < 5/3 := by
    have hs : Real.sqrt 5 < 7/3 := by
      rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
    unfold phi; linarith
  have he : phi^7 = 8 + 13*phi := by
    linear_combination (phi^5 + phi^4 + 2*phi^3 + 3*phi^2 + 5*phi + 8) * phi_sq
  linarith

lemma a_gt_one : 1 < a := by
  have hq : 7/5 < q := by
    have h := log_lt_log (pow_pos phi_pos 7) phi_seven
    rw [show (32:ℝ) = 2^5 by norm_num, log_pow, log_pow] at h
    rw [q, lt_div_iff₀ (log_pos one_lt_phi)]
    norm_num at h
    linarith
  have hp : 3/2 < phi := by
    have hs : (2:ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    unfold phi; linarith
  have h : 3/2*b < s := mul_lt_mul_of_pos_right hp b_pos
  unfold a
  linarith [q_eq]

lemma b_lt_one : b < 1 := by
  have hq : q < 2 := by
    have h := log_lt_log (by norm_num : (0:ℝ) < 2)
      (show 2 < phi ^ 2 by rw [phi_sq]; linarith [one_lt_phi])
    rw [log_pow, Nat.cast_ofNat] at h
    exact (div_lt_iff₀ (log_pos one_lt_phi)).mpr h
  linarith [b_eq, a_gt_one]

lemma eta_beta : 1 < η + betaStar := by
  have h : q⁻¹ < η := by rw [← one_div, η]; exact div_lt_div_of_pos_right a_gt_one q_pos
  rw [q_inv] at h
  linarith

lemma conjugate : Real.HolderConjugate q betaStar⁻¹ :=
  ⟨by rw [q_inv, inv_inv, inv_one, sub_add_cancel], q_pos, inv_pos.mpr beta_pos⟩

lemma holder2 {A B X Y R : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hx : 0 ≤ X)
    (hy : 0 ≤ Y) (hr : 0 ≤ R) (h : A^q + B^q ≤ R^q) :
    A * X^betaStar + B * Y^betaStar ≤ R * (X+Y)^betaStar := by
  let f := fun i : Bool => if i then A else B
  let g := fun i : Bool => if i then X^betaStar else Y^betaStar
  have hh := inner_le_Lp_mul_Lq_of_nonneg univ (f := f) (g := g) conjugate
    (fun i _ => by cases i <;> simp [f, ha, hb])
    (fun i _ => by cases i <;> simp [g, rpow_nonneg hx, rpow_nonneg hy])
  simp only [Fintype.sum_bool, f, g, ite_true, Bool.false_eq_true, ite_false, one_div,
    inv_inv, rpow_rpow_inv hx beta_pos.ne', rpow_rpow_inv hy beta_pos.ne'] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa [rpow_rpow_inv hr q_pos.ne'] using
    rpow_le_rpow (by positivity) h (inv_pos.mpr q_pos).le

def variance (x : ℝ) := x * (1-x)
def potential (x : ℝ) := variance x ^ η

lemma var_nn {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ variance x :=
  mul_nonneg hx.1 (sub_nonneg.mpr hx.2)

lemma var_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : variance x ≤ 1 :=
  (mul_le_of_le_one_right hx.1 (sub_le_self 1 hx.1)).trans hx.2

lemma pot_nn {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ potential x :=
  rpow_nonneg (var_nn hx) _

lemma pot_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : potential x ≤ 1 :=
  rpow_le_one (var_nn hx) (var_le hx) eta_pos.le

lemma pot_symm (x : ℝ) : potential (1-x) = potential x := by
  simp [potential, variance, mul_comm]

lemma unit_compl {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1-x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩

lemma unit_mul {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    x*y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

lemma pot_power {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    potential x ^ q = x^a * (1-x)^a := by
  rw [potential, ← rpow_mul (var_nn hx), eta_q, variance, mul_rpow hx.1 (unit_compl hx).1]

lemma gate_piece {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    (y * potential x)^q = (x*y)^a * (y^b * (1-x)^a) := by
  have hyq : y^q = y^a * y^b := by
    rw [← rpow_add_of_nonneg hy.1 a_pos.le b_pos.le, show a+b=q by linarith [b_eq]]
  rw [mul_rpow hy.1 (pot_nn hx), pot_power hx, hyq, mul_rpow hx.1 hy.1]
  ring

lemma gate_norm {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    (y * potential x)^q + (x * potential y)^q ≤ (potential (x*y))^q := by
  rw [gate_piece hx hy, gate_piece hy hx, mul_comm y x, ← mul_add, pot_power (unit_mul hx hy)]
  exact mul_le_mul_of_nonneg_left (golden hx hy) (rpow_nonneg (unit_mul hx hy).1 _)

variable {n : ℕ} {p : Fin n → ℝ} {f g : Cube n → Bool}

def Law (p : Fin n → ℝ) := ∀ i, p i ∈ Icc (0:ℝ) 1

lemma weight_nn (hp : Law p) (x : Cube n) : 0 ≤ prodWeight p x :=
  prod_nonneg fun i _ => by split; exact (hp i).1; exact (unit_compl (hp i)).1

lemma mean_unit (hp : Law p) (f : Cube n → Bool) : mean p f ∈ Icc (0:ℝ) 1 := by
  have h (g : Cube n → Bool) : 0 ≤ mean p g :=
    sum_nonneg fun x _ => mul_nonneg (weight_nn hp x) (by simp [bit]; split <;> norm_num)
  have h' := h (fun x => !(f x))
  rw [mean_not] at h'
  exact ⟨h f, sub_nonneg.mp h'⟩

def FirstBound (p : Fin n → ℝ) (f : Cube n → Bool) (m : ℝ) :=
  infSum p f ≤ potential (mean p f) * m^betaStar

lemma FirstBound.compl {m : ℝ} (h : FirstBound p f m) :
    FirstBound p (fun x => !(f x)) m := by
  rw [FirstBound, inf_not, mean_not, pot_symm]
  exact h

lemma FirstBound.and {m l : ℝ} {u v : Finset (Fin n)}
    (hp : Law p) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (huv : Disjoint u v) (hf : Uses u f) (hg : Uses v g)
    (fa : FirstBound p f m) (gb : FirstBound p g l) :
    FirstBound p (fun x => f x && g x) (m+l) := by
  have hx := mean_unit hp f
  have hy := mean_unit hp g
  rw [FirstBound, inf_and p huv hf hg, mean_and p huv hf hg]
  apply (add_le_add (mul_le_mul_of_nonneg_right fa hy.1)
    (mul_le_mul_of_nonneg_right gb hx.1)).trans
  convert holder2 (mul_nonneg hy.1 (pot_nn hx)) (mul_nonneg hx.1 (pot_nn hy))
    hm hl (pot_nn (unit_mul hx hy)) (gate_norm hx hy) using 1
  ring

lemma FirstBound.or {m l : ℝ} {u v : Finset (Fin n)}
    (hp : Law p) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (huv : Disjoint u v) (hf : Uses u f) (hg : Uses v g)
    (fa : FirstBound p f m) (gb : FirstBound p g l) :
    FirstBound p (fun x => f x || g x) (m+l) := by
  have h := (FirstBound.and hp hm hl huv (f := fun x => !(f x)) (g := fun x => !(g x))
    (fun _ _ e => congrArg Bool.not (hf e)) (fun _ _ e => congrArg Bool.not (hg e))
    fa.compl gb.compl).compl
  simpa using h

lemma support_split {l r : DeMorganFormula n}
    (h : ∀ i, l.varOcc i + r.varOcc i ≤ 1) :
    ∃ u v : Finset (Fin n), Disjoint u v ∧ Uses u l.eval ∧ Uses v r.eval := by
  refine ⟨univ.filter (fun i => l.varOcc i ≠ 0), univ.filter (fun i => r.varOcc i ≠ 0),
    disjoint_left.mpr ?_, uses_eval l (by simp), uses_eval r (by simp)⟩
  intro i hi hj
  simp at hi hj
  specialize h i
  omega

lemma read_one_bound (hp : Law p) (f : DeMorganFormula n) (hf : f.readCount ≤ 1) :
    FirstBound p f.eval f.size := by
  simp [readCount, Finset.sup_le_iff] at hf
  induction f with
  | lit i d =>
    have h : FirstBound p (fun x => x i) 1 := by
      rw [FirstBound, inf_var, mean_var, one_rpow, mul_one]
      exact self_le_rpow_of_le_one (var_nn (hp i)) (var_le (hp i)) eta_lt_one.le
    cases d
    · simpa [size, eval] using h.compl
    · simpa [size, eval] using h
  | and l r ihl ihr | or l r ihl ihr =>
    simp only [varOcc] at hf
    obtain ⟨u,v,huv,hl,hr⟩ := support_split hf
    have h₁ := ihl fun i => (Nat.le_add_right _ _).trans (hf i)
    have h₂ := ihr fun i => (Nat.le_add_left _ _).trans (hf i)
    simp only [size, Nat.cast_add]
    first
    | have e : (DeMorganFormula.and l r).eval = fun x => l.eval x && r.eval x := by funext; rw [eval]
      rw [e]
      exact FirstBound.and hp (by positivity) (by positivity) huv hl hr h₁ h₂
    | have e : (DeMorganFormula.or l r).eval = fun x => l.eval x || r.eval x := by funext; rw [eval]
      rw [e]
      exact FirstBound.or hp (by positivity) (by positivity) huv hl hr h₁ h₂

theorem read_one_upper (hp : Law p) (f : DeMorganFormula n) (hf : f.readCount ≤ 1) :
    totalInfluence p f ≤ (f.size : ℝ)^betaStar := by
  rw [total_eq]
  exact (read_one_bound hp f hf).trans
    (mul_le_of_le_one_left (by positivity) (pot_le (mean_unit hp f.eval)))

end ReadKDeMorganInfluence.Internal

/-! ## Quantitative room for mixed moments -/

namespace ReadKDeMorganInfluence.Internal
open Real Set

def slack : ℝ := (1 - (1/2 : ℝ)^betaStar) * (1-η)

lemma slack_pos : 0 < slack :=
  mul_pos (sub_pos.mpr (rpow_lt_one (by norm_num) (by norm_num) beta_pos))
    (sub_pos.mpr eta_lt_one)

lemma pow_tangent {x c : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    x^c ≤ c*x + (1-c) := by
  simpa using geom_mean_le_arith_mean2_weighted hc.1 (unit_compl hc).1 hx.1
    (by norm_num : (0:ℝ) ≤ 1) (by ring)

lemma pow_antitone {x d e : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hd : 0 < d) (hde : d ≤ e) :
    x^e ≤ x^d := by
  rcases hx.1.eq_or_lt with he|he
  · rw [← he, zero_rpow hd.ne', zero_rpow (hd.trans_le hde).ne']
  exact rpow_le_rpow_of_exponent_ge he hx.2 hde

lemma absorb {u y B R X : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ R) (hb : B ≤ R * y^(1-η)) (hx : X ≤ R * (1-y)^η) :
    (1-η) * (X * (1-u)^betaStar) ≤ R - B*u^betaStar := by
  have hη : η ∈ Icc (0:ℝ) 1 := ⟨eta_pos.le, eta_lt_one.le⟩
  have hβ : 1-η < betaStar := by linarith [eta_beta]
  have v := pow_antitone hu (sub_pos.mpr eta_lt_one) hβ.le
  have w := pow_antitone (unit_compl hu) (sub_pos.mpr eta_lt_one) hβ.le
  have hbu : B*u^betaStar ≤ R * (y*u)^(1-η) := by
    rw [mul_rpow hy.1 hu.1, ← mul_assoc]
    exact mul_le_mul hb v (rpow_nonneg hu.1 _) (mul_nonneg hr (rpow_nonneg hy.1 _))
  have hxw : X*(1-u)^betaStar ≤ R * (1-y*u) := by
    calc
      _ ≤ (R*(1-y)^η) * (1-u)^(1-η) :=
        mul_le_mul hx w (rpow_nonneg (unit_compl hu).1 _)
          (mul_nonneg hr (rpow_nonneg (unit_compl hy).1 _))
      _ ≤ R * (1-y*u) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hr
        apply (geom_mean_le_arith_mean2_weighted hη.1 (unit_compl hη).1
          (unit_compl hy).1 (unit_compl hu).1 (by ring)).trans
        have h1 := mul_le_of_le_one_right hy.1 hu.2
        have h2 := mul_le_of_le_one_left hu.1 hy.2
        nlinarith [mul_le_mul_of_nonneg_left h1 hη.1,
          mul_le_mul_of_nonneg_left h2 (unit_compl hη).1]
  have ht := mul_le_mul_of_nonneg_left (pow_tangent (unit_mul hy hu) (unit_compl hη)) hr
  linarith [mul_le_mul_of_nonneg_left hxw (unit_compl hη).1]

/-- The lost mass from just one of the two pure terms pays for every mixed order. -/
lemma slack_side {u y A B R X : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hs : 1-u ≤ 1/2) (hr : 0 ≤ R) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hb' : B ≤ R * y^(1-η)) (hx : X ≤ R * (1-y)^η) (hx' : 0 ≤ X)
    (h : A*(1-u)^betaStar + B*u^betaStar ≤ R) {j : ℕ} (hj : 2 ≤ j) :
    A*((1-u)^betaStar)^j + B*(u^betaStar)^j +
      slack * (X * (1-u)^betaStar * u^betaStar) ≤ R := by
  let v := u^betaStar
  let w := (1-u)^betaStar
  let c := (1/2:ℝ)^betaStar
  have hv : v ∈ Icc (0:ℝ) 1 :=
    ⟨rpow_nonneg hu.1 _, rpow_le_one hu.1 hu.2 beta_pos.le⟩
  have hw : w ∈ Icc (0:ℝ) 1 :=
    ⟨rpow_nonneg (unit_compl hu).1 _, rpow_le_one (unit_compl hu).1 (unit_compl hu).2 beta_pos.le⟩
  have hwc : w ≤ c := rpow_le_rpow (unit_compl hu).1 hs beta_pos.le
  have hc : c ≤ 1 := rpow_le_one (by norm_num) (by norm_num) beta_pos.le
  have hwj : w^j ≤ c*w := calc
    _ ≤ w^2 := pow_le_pow_of_le_one hw.1 hw.2 hj
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hwc hw.1
  have hvj : v^j ≤ v := pow_le_of_le_one hv.1 hv.2 (by omega)
  have hs' : slack * (X * w * v) ≤ (1-c) * (R - B*v) := by
    unfold slack
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hc)
    apply le_trans _ (absorb hu hy hr hb' hx)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg hx' hw.1) hv.2)
      (sub_nonneg.mpr eta_lt_one.le)
  change A*w + B*v ≤ R at h
  change A*w^j + B*v^j + slack * (X*w*v) ≤ R
  have hc' : 0 ≤ c := rpow_nonneg (by norm_num) _
  linarith [mul_le_mul_of_nonneg_left h hc', mul_le_mul_of_nonneg_left hwj ha,
    mul_le_mul_of_nonneg_left hvj hb]

lemma pure_slack {t u x y A B R X : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
    (htu : t+u = 1) (hxx : x ∈ Icc (0:ℝ) 1) (hyy : y ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ R) (ha : 0 ≤ A) (hb : 0 ≤ B) (hn : A^q+B^q ≤ R^q)
    (ha' : A ≤ R * x^(1-η)) (hb' : B ≤ R * y^(1-η))
    (hx : X ≤ R * (1-x)^η) (hy : X ≤ R * (1-y)^η) (hx' : 0 ≤ X)
    {j : ℕ} (hj : 2 ≤ j) :
    A*(t^betaStar)^j + B*(u^betaStar)^j +
      slack * (X * t^betaStar * u^betaStar) ≤ R := by
  have h := holder2 ha hb ht.1 hu.1 hr hn
  rw [htu, one_rpow, mul_one] at h
  rcases le_total t u with htu'|htu'
  · rw [show t = 1-u by linarith] at h ⊢
    exact slack_side hu hyy (by linarith) hr ha hb hb' hy hx' h hj
  · rw [show u = 1-t by linarith, add_comm] at h
    have h' := slack_side ht hxx (by linarith) hr hb ha ha' hx hx' h hj
    rw [show u = 1-t by linarith, add_comm (A*_ ) (B*_), mul_right_comm X]
    exact h'

end ReadKDeMorganInfluence.Internal

/-! ## Binomial expansion and the uniform factorial exponent -/

namespace ReadKDeMorganInfluence.Internal
open Real Set Finset

variable {n : ℕ} {p : Fin n → ℝ} {F G' : Cube n → ℝ}

lemma avg_add (p : Fin n → ℝ) (F G : Cube n → ℝ) :
    avg p (fun x => F x + G x) = avg p F + avg p G := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_const (p : Fin n → ℝ) (c : ℝ) : avg p (fun _ => c) = c := by
  rw [avg, ← sum_mul, weight_sum, one_mul]

lemma avg_scale (p : Fin n → ℝ) (F : Cube n → ℝ) (c : ℝ) :
    avg p (fun x => c * F x) = c * avg p F := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma avg_sum {ι : Type} (p : Fin n → ℝ) (u : Finset ι) (f : ι → Cube n → ℝ) :
    avg p (fun x => ∑ i ∈ u, f i x) = ∑ i ∈ u, avg p (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

lemma avg_mono (hp : Law p) (h : ∀ x, F x ≤ G' x) : avg p F ≤ avg p G' :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (weight_nn hp x)

lemma avg_nn (hp : Law p) (h : ∀ x, 0 ≤ F x) : 0 ≤ avg p F :=
  sum_nonneg fun x _ => mul_nonneg (weight_nn hp x) (h x)

def mom (p : Fin n → ℝ) (W : Cube n → ℝ) (j : ℕ) := avg p fun x => W x ^ j

def cross (p : Fin n → ℝ) (U V : Cube n → ℝ) (i l : ℕ) :=
  avg p fun x => U x ^ i * V x ^ l

lemma expand_mom (p : Fin n → ℝ) (U V : Cube n → ℝ) {j : ℕ} (hj : 0 < j) :
    mom p (fun x => U x + V x) j =
      mom p U j + mom p V j +
      ∑ i ∈ range (j-1), (j.choose (i+1) : ℝ) * cross p U V (i+1) (j-(i+1)) := by
  obtain _|j := j
  · omega
  unfold mom
  have h (x : Cube n) :
      (U x + V x)^(j+1) = ∑ i ∈ range (j+1+1),
        ((j+1).choose i : ℝ) * (U x ^ i * V x ^ (j+1-i)) := by
    rw [add_pow]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [h]
  rw [avg_sum p _ (fun i x => ((j+1).choose i : ℝ) * (U x ^ i * V x ^ (j+1-i))),
    sum_range_succ, sum_range_succ']
  simp only [avg_scale, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
    mul_one, one_mul, Nat.choose_zero_right, Nat.sub_zero, Nat.add_sub_cancel, cross]
  ring

/-- The actual factorial exponent is d+2. -/
def fact (d j : ℕ) : ℝ := (j.factorial : ℝ) ^ (d+2)
def Large (d : ℕ) := 4 ≤ slack * (2:ℝ)^d

lemma large_exists : ∃ d, Large d := by
  obtain ⟨d, h⟩ := pow_unbounded_of_one_lt (4/slack) (by norm_num : (1:ℝ) < 2)
  exact ⟨d, (div_le_iff₀' slack_pos).mp h.le⟩

lemma fact_pos (d j : ℕ) : 0 < fact d j :=
  pow_pos (by exact_mod_cast Nat.factorial_pos j) _

lemma choose_lower {i j : ℕ} (hi : 0 < i) (hj : i < j) : j ≤ j.choose i := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    by_cases h : i = 1
    · rw [h, Nat.choose_one_right]
    obtain _|i := i
    · omega
    rw [Nat.choose_succ_succ]
    have h' := ih (i := i) (by omega) (by omega)
    have h'' := Nat.choose_pos (show i.succ ≤ j by omega)
    omega

lemma cross_fact {d i j : ℕ} (hd : Large d) (hi : 0 < i) (hj : i < j) :
    (j.choose i : ℝ) * (4 * fact d i * fact d (j-i)) * j ≤ slack * fact d j := by
  let c : ℝ := j.choose i
  have hc : (j : ℝ) ≤ c := by dsimp [c]; exact_mod_cast choose_lower hi hj
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
  have hc' : 0 ≤ c := by linarith
  have hlarge : 4 ≤ slack * c^d :=
    le_trans hd (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (hj'.trans hc) d)
      slack_pos.le)
  have he : fact d j = c^(d+2) * fact d i * fact d (j-i) := by
    have eq : (j.factorial : ℝ) = c * i.factorial * (j-i).factorial := by
      dsimp [c]; exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hj.le).symm
    unfold fact
    rw [eq, mul_pow, mul_pow]
  rw [he, pow_add c d 2]
  calc
    _ = (4 * (j:ℝ)) * (c * fact d i * fact d (j-i)) := by dsimp [c]; ring
    _ ≤ (slack*c^d * c) * (c * fact d i * fact d (j-i)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hlarge hc (by positivity)
        (by linarith)) (mul_nonneg (mul_nonneg hc' (fact_pos _ _).le) (fact_pos _ _).le)
    _ = _ := by ring

lemma factorial_double (j : ℕ) :
    (2*j).factorial ≤ 2^(2*j) * j.factorial^2 := by
  have h := Nat.add_choose_mul_factorial_mul_factorial j j
  rw [two_mul]
  calc
    _ = (j+j).choose j * j.factorial * j.factorial := h.symm
    _ ≤ 2^(j+j) * j.factorial * j.factorial := by
      gcongr
      exact Nat.choose_le_two_pow _ _
    _ = _ := by ring

lemma factorial_four (j : ℕ) :
    (4*j).factorial ≤ 4^(4*j) * j.factorial^4 := by
  calc
    _ = (2*(2*j)).factorial := by ring_nf
    _ ≤ 2^(2*(2*j)) * (2*j).factorial^2 := factorial_double _
    _ ≤ 2^(2*(2*j)) * (2^(2*j) * j.factorial^2)^2 := by
      gcongr
      exact factorial_double _
    _ = _ := by
      rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
        ← mul_assoc, ← pow_add]
      ring_nf

lemma fact_four (d j : ℕ) :
    fact d (4*j) ≤ ((4:ℝ)^(d+2))^(4*j) * fact d j ^ 4 := by
  have h : ((4*j).factorial : ℝ) ≤ (4:ℝ)^(4*j) * (j.factorial : ℝ)^4 := by
    exact_mod_cast factorial_four j
  apply (pow_le_pow_left₀ (by positivity) h (d+2)).trans
  unfold fact
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    mul_comm (d+2) (4*j), mul_comm 4 (d+2)]

end ReadKDeMorganInfluence.Internal

/-! ## Combining two moment bounds -/

namespace ReadKDeMorganInfluence.Internal
open Real Set Finset

variable {n d : ℕ} {p : Fin n → ℝ}

def Moments (d : ℕ) (p : Fin n → ℝ) (W : Cube n → ℝ) (K R : ℝ) :=
  ∀ j : ℕ, 0 < j → mom p W j ≤ fact d j * K^j * R

lemma fractions {m l : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l) :
    ∃ t u : ℝ, t ∈ Icc (0:ℝ) 1 ∧ u ∈ Icc (0:ℝ) 1 ∧ t+u=1 ∧
      m^betaStar = (m+l)^betaStar * t^betaStar ∧
      l^betaStar = (m+l)^betaStar * u^betaStar := by
  rcases (add_nonneg hm hl).eq_or_lt with he|he
  · have em : m = 0 := by linarith
    have el : l = 0 := by linarith
    exact ⟨1,0,by simp,by simp,by simp,by simp [el],by simp [em, el, zero_rpow beta_pos.ne']⟩
  have eq (x : ℝ) (hx : 0 ≤ x) : x^betaStar = (m+l)^betaStar * (x/(m+l))^betaStar := by
    rw [← mul_rpow he.le (div_nonneg hx he.le), mul_div_cancel₀ _ he.ne']
  exact ⟨m/(m+l),l/(m+l), ⟨div_nonneg hm he.le, (div_le_one he).mpr (by linarith)⟩,
    ⟨div_nonneg hl he.le, (div_le_one he).mpr (by linarith)⟩,
    by rw [← add_div, div_self he.ne'], eq m hm, eq l hl⟩

lemma cross_order {i j : ℕ} {v w K X z : ℝ}
    (hd : Large d) (hi : 0 < i) (hj : i < j) (hv : v ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1) (hk : 0 ≤ K) (hx : 0 ≤ X)
    (hz : z ≤ 4 * fact d i * fact d (j-i) * (K*v)^i * (K*w)^(j-i) * X) :
    (j.choose i : ℝ) * z ≤ fact d j * K^j * (slack * (X*v*w)) / j := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  rw [le_div_iff₀ hj']
  calc
    _ ≤ (j.choose i : ℝ) *
        (4 * fact d i * fact d (j-i) * (K*v)^i * (K*w)^(j-i) * X) * j := by gcongr
    _ = ((j.choose i : ℝ) * (4 * fact d i * fact d (j-i)) * j) *
        (K^j * X * v^i * w^(j-i)) := by
      rw [mul_pow, mul_pow, show K^j = K^i * K^(j-i) by rw [← pow_add, Nat.add_sub_of_le hj.le]]
      ring
    _ ≤ (slack * fact d j) * (K^j * X * v * w) := by
      have hv' := hv.1
      have hw' := hw.1
      have hs := slack_pos
      have hf := fact_pos d j
      apply mul_le_mul (cross_fact hd hi hj) _ (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_of_le_one hv.1 hv.2 hi.ne')
        (by positivity)) (pow_le_of_le_one hw.1 hw.2 (by omega)) (by positivity) (by positivity)
    _ = _ := by ring

lemma combine {U V : Cube n → ℝ} {m l x y A B R X : ℝ}
    (hd : Large d) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hxx : x ∈ Icc (0:ℝ) 1) (hyy : y ∈ Icc (0:ℝ) 1)
    (hr : 0 ≤ R) (ha : 0 ≤ A) (hb : 0 ≤ B) (hn : A^q+B^q ≤ R^q)
    (ha' : A ≤ R * x^(1-η)) (hb' : B ≤ R * y^(1-η))
    (hx : X ≤ R * (1-x)^η) (hy : X ≤ R * (1-y)^η) (hx' : 0 ≤ X)
    (hu : Moments d p U (m^betaStar) A) (hv : Moments d p V (l^betaStar) B)
    (hmix : ∀ i j : ℕ, 0 < i → 0 < j →
      cross p U V i j ≤ 4 * fact d i * fact d j * (m^betaStar)^i * (l^betaStar)^j * X) :
    Moments d p (fun z => U z + V z) ((m+l)^betaStar) R := by
  intro j hj
  rw [expand_mom _ _ _ hj]
  apply (add_le_add (add_le_add (hu j hj) (hv j hj)) le_rfl).trans
  by_cases hj1 : j = 1
  · simp only [hj1, pow_one, Nat.sub_self, range_zero, sum_empty, add_zero]
    convert mul_le_mul_of_nonneg_left (holder2 ha hb hm hl hr hn) (fact_pos d 1).le using 1 <;> ring
  obtain ⟨t,u,ht,hu',htu,em,el⟩ := fractions hm hl
  let K := (m+l)^betaStar
  let v := t^betaStar
  let w := u^betaStar
  have hK : 0 ≤ K := by unfold K; positivity
  have hv' : v ∈ Icc (0:ℝ) 1 := ⟨rpow_nonneg ht.1 _, rpow_le_one ht.1 ht.2 beta_pos.le⟩
  have hw' : w ∈ Icc (0:ℝ) 1 := ⟨rpow_nonneg hu'.1 _, rpow_le_one hu'.1 hu'.2 beta_pos.le⟩
  let T := fact d j * K^j * (slack * (X*v*w))
  have ht' : 0 ≤ T :=
    mul_nonneg (mul_nonneg (fact_pos _ _).le (pow_nonneg hK _))
      (mul_nonneg slack_pos.le (mul_nonneg (mul_nonneg hx' hv'.1) hw'.1))
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hsum : (∑ i ∈ range (j-1), (j.choose (i+1) : ℝ) * cross p U V (i+1) (j-(i+1))) ≤ T := by
    calc
      _ ≤ ∑ _i ∈ range (j-1), T / j := by
        apply sum_le_sum
        intro i hi
        have hij := mem_range.mp hi
        have hz := hmix (i+1) (j-(i+1)) (by omega) (by omega)
        rw [em, el] at hz
        exact cross_order hd (by omega) (by omega) hv' hw' hK hx' hz
      _ = ((j-1 : ℕ) : ℝ) * (T / j) := by simp
      _ ≤ (j:ℝ) * (T / j) := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1)
        (by positivity)
      _ = T := mul_div_cancel₀ _ hj'.ne'
  rw [em, el]
  apply (add_le_add le_rfl hsum).trans
  have h := pure_slack ht hu' htu hxx hyy hr ha hb hn ha' hb' hx hy hx' (j := j) (by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (mul_nonneg (fact_pos _ _).le (pow_nonneg hK j)))
  dsimp [T, K, v, w]
  rw [mul_pow, mul_pow]
  exact le_of_eq (by ring)

end ReadKDeMorganInfluence.Internal

/-! ## Random local sensitivity and its directed first moments -/

namespace ReadKDeMorganInfluence.Internal
open Finset Real

variable {n : ℕ} {p : Fin n → ℝ} {f g : Cube n → Bool} {s t : Finset (Fin n)}

lemma resample (p : Fin n → ℝ) (s : Finset (Fin n)) (F : Cube n → ℝ) :
    avg p (fun y => avg p (fun x => F (mix s x y))) = avg p F := by
  let A := fun z : Cube n × Cube n => prodWeight p z.1 * prodWeight p z.2 * F z.1
  calc
    _ = ∑ z, A (exchange s z) := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp only [avg, mul_sum]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro x _
      dsimp [A, exchange]
      rw [mix_weight]; ring
    _ = ∑ z, A z := (exchange s).sum_comp A
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      dsimp [A]
      rw [← sum_mul, ← mul_sum, weight_sum, mul_one]

lemma avg_ite (p : Fin n → ℝ) (f : Cube n → Bool) (h : Bool → ℝ) :
    avg p (fun x => h (f x)) = (1-mean p f) * h false + mean p f * h true := by
  have e (z : Bool) : h z = h false * bit (!z) + h true * bit z := by cases z <;> simp [bit]
  have e' : (fun x => h (f x)) = fun x => h false * bit (!(f x)) + h true * bit (f x) :=
    funext fun _ => e _
  rw [e', avg_add, avg_scale, avg_scale]
  change h false * mean p (fun x => !(f x)) + h true * mean p f = _
  rw [mean_not]; ring

lemma condition_i (p : Fin n → ℝ) (i : Fin n) (F : Cube n → ℝ) :
    avg p F = avg p (fun x => (1-p i)*F (Function.update x i false) +
      p i*F (Function.update x i true)) := by
  rw [← resample p {i} F]
  congr 1
  funext y
  have e (x : Cube n) : mix {i} x y = Function.update y i (x i) := by
    funext j
    by_cases h : j = i
    · subst j; simp [mix]
    · simp [mix, h]
  simp only [e]
  rw [avg_ite p (fun x => x i) (fun b => F (Function.update y i b)), mean_var]

def rate (p : Fin n → ℝ) (i : Fin n) (x : Cube n) := if x i then 1-p i else p i

def W (p : Fin n → ℝ) (f : Cube n → Bool) (x : Cube n) : ℝ :=
  ∑ i, rate p i x * pivot f i x

lemma rate_nn (hp : Law p) (i : Fin n) (x : Cube n) : 0 ≤ rate p i x := by
  unfold rate
  split
  · exact (unit_compl (hp i)).1
  · exact (hp i).1

lemma pivot_nn (f : Cube n → Bool) (i : Fin n) (x : Cube n) : 0 ≤ pivot f i x := by
  unfold pivot; split <;> norm_num

lemma W_nn (hp : Law p) (f : Cube n → Bool) (x : Cube n) : 0 ≤ W p f x :=
  sum_nonneg fun i _ => mul_nonneg (rate_nn hp i x) (pivot_nn f i x)

lemma Uses.W (hf : Uses s f) (p : Fin n → ℝ) : Uses s (W p f) := by
  intro x y h
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · rw [hf.pivot (i := i) h]
    simp [rate, h i hi]
  · simp [Internal.pivot, hf.inert hi]

lemma W_compl (p : Fin n → ℝ) (f : Cube n → Bool) :
    W p (fun x => !(f x)) = W p f := by
  funext x
  simp [W, pivot]

lemma W_and (p : Fin n → ℝ) (hst : Disjoint s t) (hf : Uses s f) (hg : Uses t g) :
    W p (fun x => f x && g x) =
      fun x => bit (g x) * W p f x + bit (f x) * W p g x := by
  funext x
  unfold W
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · have hi' := hg.inert (fun h => disjoint_left.mp hst hi h) x (i := i)
    cases e : g x <;> simp [pivot, hi', e, bit]
  · cases e : f x <;> simp [pivot, hf.inert hi, e, bit]

lemma W_literal (p : Fin n → ℝ) (i : Fin n) :
    W p (fun x => x i) = rate p i := by
  funext x
  unfold W
  rw [sum_eq_single i]
  · simp [pivot]
  · intro j _ h
    simp [pivot, Function.update_of_ne (Ne.symm h)]
  · simp

lemma directed_i (p : Fin n → ℝ) (f : Cube n → Bool) (c : Bool) (i : Fin n) :
    avg p (fun x => if f x = c then rate p i x * pivot f i x else 0) =
      p i * (1-p i) * avg p (pivot f i) := by
  rw [condition_i p i, ← avg_scale, condition_i p i (fun x => p i * (1-p i) * pivot f i x)]
  congr 1
  funext x
  simp only [rate, Function.update_self, Bool.false_eq_true, ite_false, ite_true, pivot,
    Function.update_idem]
  cases c <;> cases h0 : f (Function.update x i false) <;>
    cases h1 : f (Function.update x i true) <;> simp <;> ring

lemma directed (p : Fin n → ℝ) (f : Cube n → Bool) (c : Bool) :
    avg p (fun x => if f x = c then W p f x else 0) = infSum p f := by
  unfold infSum
  simp_rw [← directed_i p f c]
  rw [← avg_sum]
  congr 1
  funext x
  by_cases h : f x = c <;> simp [W, h]

lemma mean_W (p : Fin n → ℝ) (f : Cube n → Bool) : avg p (W p f) = 2 * infSum p f := by
  rw [two_mul]
  have h := congrArg₂ (· + ·) (directed p f false) (directed p f true)
  rw [← avg_add] at h
  rw [← h]
  congr 1
  funext x
  cases f x <;> simp

end ReadKDeMorganInfluence.Internal

/-! ## Independent AND and OR -/

namespace ReadKDeMorganInfluence.Internal
open Finset Real Set

variable {n d : ℕ} {p : Fin n → ℝ} {f g : Cube n → Bool} {s t : Finset (Fin n)}

def Good (d : ℕ) (p : Fin n → ℝ) (f : Cube n → Bool) (m : ℝ) :=
  Moments d p (W p f) (m^betaStar) (potential (mean p f))

lemma bit_pow (v : Bool) {j : ℕ} (hj : 0 < j) : bit v ^ j = bit v := by
  cases v <;> simp [bit, zero_pow hj.ne']

lemma gate_side {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    y * potential x ≤ potential (x*y) * y^(1-η) := by
  have h : y * variance x ≤ variance (x*y) := by
    unfold variance
    rw [← mul_assoc, mul_comm y x]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_of_le_one_right hx.1 hy.2) 1) (unit_mul hx hy).1
  unfold potential
  apply le_trans _ (mul_le_mul_of_nonneg_right (rpow_le_rpow
    (mul_nonneg hy.1 (var_nn hx)) h eta_pos.le) (rpow_nonneg hy.1 (1-η)))
  rw [mul_rpow hy.1 (var_nn hx), mul_right_comm, ← rpow_add_of_nonneg hy.1 eta_pos.le
    (sub_nonneg.mpr eta_lt_one.le), add_sub_cancel, rpow_one]

lemma gate_mix {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    potential x * potential y ≤ potential (x*y) * (1-y)^η := by
  unfold potential
  rw [← mul_rpow (var_nn hx) (var_nn hy), ← mul_rpow (var_nn (unit_mul hx hy)) (unit_compl hy).1]
  apply rpow_le_rpow (mul_nonneg (var_nn hx) (var_nn hy)) _ eta_pos.le
  unfold variance
  rw [← mul_assoc, mul_right_comm x (1-x)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_of_le_one_right hx.1 hy.2) 1) (unit_mul hx hy).1)
    (unit_compl hy).1

lemma Good.compl {m : ℝ} (h : Good d p f m) : Good d p (fun x => !(f x)) m := by
  rw [Good, W_compl, mean_not, pot_symm]
  exact h

lemma Good.mask {m : ℝ} (hst : Disjoint s t) (hf : Uses s f) (hg : Uses t g)
    (hp : Law p) (h : Good d p f m) :
    Moments d p (fun x => bit (g x) * W p f x) (m^betaStar)
      (mean p g * potential (mean p f)) := by
  intro j hj
  have h' := mul_le_mul_of_nonneg_left (h j hj) (mean_unit hp g).1
  simp only [mom, mul_pow, bit_pow _ hj]
  rw [independent p hst.symm hg.bit (G := fun x => W p f x ^ j)
    (fun _ _ e => congrArg (· ^ j) (hf.W p e))]
  apply h'.trans
  exact le_of_eq (by ring)

lemma mask_cross {m l : ℝ} (hp : Law p) (hst : Disjoint s t) (hf : Uses s f)
    (hg : Uses t g) (hm : 0 ≤ m) (hl : 0 ≤ l) (fa : Good d p f m) (gb : Good d p g l)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    cross p (fun x => bit (g x) * W p f x) (fun x => bit (f x) * W p g x) i j ≤
      4 * fact d i * fact d j * (m^betaStar)^i * (l^betaStar)^j *
        (potential (mean p f) * potential (mean p g)) := by
  have weak (a b : Cube n → Bool) (x : Cube n) :
      bit (a x) * W p b x ≤ W p b x :=
    mul_le_of_le_one_left (W_nn hp b x) (by cases a x <;> simp [bit])
  have hn (a b : Cube n → Bool) (x : Cube n) : 0 ≤ bit (a x) * W p b x :=
    mul_nonneg (by cases a x <;> simp [bit]) (W_nn hp b x)
  calc
    _ ≤ avg p (fun x => W p f x ^ i * W p g x ^ j) :=
      avg_mono hp fun x => mul_le_mul (pow_le_pow_left₀ (hn g f x) (weak g f x) _)
        (pow_le_pow_left₀ (hn f g x) (weak f g x) _) (pow_nonneg (hn f g x) _)
          (pow_nonneg (W_nn hp f x) _)
    _ = mom p (W p f) i * mom p (W p g) j :=
      independent p hst (F := fun x => W p f x ^ i) (G := fun x => W p g x ^ j)
        (fun _ _ e => congrArg (· ^ i) (hf.W p e)) (fun _ _ e => congrArg (· ^ j) (hg.W p e))
    _ ≤ (fact d i * (m^betaStar)^i * potential (mean p f)) *
        (fact d j * (l^betaStar)^j * potential (mean p g)) :=
      mul_le_mul (fa i hi) (gb j hj) (avg_nn hp (fun x => pow_nonneg (W_nn hp g x) _))
        (mul_nonneg (mul_nonneg (fact_pos _ _).le (by positivity)) (pot_nn (mean_unit hp f)))
    _ ≤ _ := by
      have h1 := fact_pos d i
      have h2 := fact_pos d j
      have h3 := pot_nn (mean_unit hp f)
      have h4 := pot_nn (mean_unit hp g)
      have hf' : 0 ≤ (fact d i * (m^betaStar)^i * potential (mean p f)) *
          (fact d j * (l^betaStar)^j * potential (mean p g)) := by positivity
      linarith

lemma Good.and {m l : ℝ} (hd : Large d) (hp : Law p) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hst : Disjoint s t) (hf : Uses s f) (hg : Uses t g) (fa : Good d p f m) (gb : Good d p g l) :
    Good d p (fun x => f x && g x) (m+l) := by
  rw [Good, W_and p hst hf hg, mean_and p hst hf hg]
  have hx := mean_unit hp f
  have hy := mean_unit hp g
  have e := gate_side hy hx
  have e' := gate_mix hy hx
  rw [mul_comm (mean p g) (mean p f)] at e e'
  rw [mul_comm (potential (mean p g))] at e'
  exact combine hd hm hl hy hx (pot_nn (unit_mul hx hy))
    (mul_nonneg hy.1 (pot_nn hx)) (mul_nonneg hx.1 (pot_nn hy)) (gate_norm hx hy)
    (gate_side hx hy) e (gate_mix hx hy) e' (mul_nonneg (pot_nn hx) (pot_nn hy))
    (fa.mask hst hf hg hp) (gb.mask hst.symm hg hf hp)
    (fun _ _ hi hj => mask_cross hp hst hf hg hm hl fa gb hi hj)

lemma Good.or {m l : ℝ} (hd : Large d) (hp : Law p) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hst : Disjoint s t) (hf : Uses s f) (hg : Uses t g) (fa : Good d p f m) (gb : Good d p g l) :
    Good d p (fun x => f x || g x) (m+l) := by
  have h := (Good.and hd hp hm hl hst (f := fun x => !(f x)) (g := fun x => !(g x))
    (fun _ _ e => congrArg Bool.not (hf e)) (fun _ _ e => congrArg Bool.not (hg e))
    fa.compl gb.compl).compl
  simpa using h

end ReadKDeMorganInfluence.Internal

/-! ## Scalar inequalities for a one-hole transfer -/

namespace ReadKDeMorganInfluence.Internal
open Real Set

/-- The fixed fraction of the moment coefficient available to a private piece. -/
def tax : ℝ := b/2
lemma tax_pos : 0 < tax := half_pos b_pos
lemma tax_le : tax ≤ 1/2 := by unfold tax; linarith [b_lt_one]
lemma tax_unit : tax ∈ Icc (0:ℝ) 1 := ⟨tax_pos.le, by linarith [tax_le]⟩

namespace Transfer
variable {x y p δ z : ℝ}

def mixVal (x y p : ℝ) := (1-p)*x + p*y

lemma mix_unit (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    mixVal x y p ∈ Icc (0:ℝ) 1 := by
  exact ⟨add_nonneg (unit_mul (unit_compl hp) hx).1 (unit_mul hp hy).1,
    by unfold mixVal; linarith [mul_le_of_le_one_right hp.1 hy.2,
      mul_le_of_le_one_right (unit_compl hp).1 hx.2]⟩

lemma var_identity (hd : δ = y-x) (hz : z = mixVal x y p) :
    variance z = mixVal (variance x) (variance y) p + δ^2 * variance p := by
  rw [hd, hz]; unfold variance mixVal; ring

lemma var_lower (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (_hp : p ∈ Icc (0:ℝ) 1)
    (hd : δ = y-x) (hd' : 0 ≤ δ) (hz : z = mixVal x y p) :
    δ * variance p ≤ variance z := by
  have e : variance z - δ * variance p =
      x*(1-y) + δ*x*(1-p)^2 + δ*(1-y)*p^2 := by
    rw [hd, hz]; unfold variance mixVal; ring
  have h1 := hx.1
  have h2 := (unit_compl hy).1
  exact sub_nonneg.mp (by rw [e]; positivity)

lemma jensen (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    mixVal (potential x) (potential y) p ≤ mixVal (variance x) (variance y) p ^ η :=
  (concaveOn_rpow eta_pos.le eta_lt_one.le).2 (var_nn hx) (var_nn hy)
    (unit_compl hp).1 hp.1 (by ring)

lemma child_side (hp : p ∈ Icc (0:ℝ) 1) (hd : δ ∈ Icc (0:ℝ) 1)
    (h : δ*variance p ≤ variance z) :
    δ * potential p ≤ potential z * δ^(1-η) := by
  unfold potential
  apply le_trans _ (mul_le_mul_of_nonneg_right (rpow_le_rpow
    (mul_nonneg hd.1 (var_nn hp)) h eta_pos.le) (rpow_nonneg hd.1 (1-η)))
  rw [mul_rpow hd.1 (var_nn hp), mul_right_comm, ← rpow_add_of_nonneg hd.1 eta_pos.le
    (sub_nonneg.mpr eta_lt_one.le), add_sub_cancel, rpow_one]

lemma child_norm {W D : ℝ} (hw : 0 ≤ W) (hd : 0 ≤ D) (hh : D*W ≤ variance z) :
    (D * W^η)^q ≤ (variance z)^(a-1) * (b * (D^2*W) + (1-b)*variance z) := by
  have hz := (mul_nonneg hd hw).trans hh
  calc
    _ = (D*W)^s * (D^2*W)^b := by
      have eq : D^q = D^s * (D^2)^b := by
        rw [← rpow_natCast_mul hd, ← rpow_add_of_nonneg hd s_pos.le (by have := b_pos; positivity),
          Nat.cast_ofNat, q_eq]
      rw [mul_rpow hd (rpow_nonneg hw _), ← rpow_mul hw, eta_q, eq,
        mul_rpow hd hw, mul_rpow (sq_nonneg _) hw, a, rpow_add_of_nonneg hw s_pos.le b_pos.le]
      ring
    _ ≤ (variance z)^s * (D^2*W)^b := by
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow (mul_nonneg hd hw) hh s_pos.le)
        (rpow_nonneg (mul_nonneg (sq_nonneg _) hw) _)
    _ = (variance z)^(a-1) * ((D^2*W)^b * (variance z)^(1-b)) := by
      rw [← mul_assoc, mul_right_comm, ← rpow_add_of_nonneg hz (sub_nonneg.mpr a_gt_one.le)
        (sub_nonneg.mpr b_lt_one.le), show a-1+(1-b)=s by unfold a; ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left (geom_mean_le_arith_mean2_weighted b_pos.le
      (sub_nonneg.mpr b_lt_one.le) (mul_nonneg (sq_nonneg _) hw) hz (by ring))
      (rpow_nonneg hz _)

lemma private_norm {V Z A : ℝ} (hv : 0 ≤ V) (hvz : V ≤ Z) (ha : 0 ≤ A) (hA : A ≤ V^η) :
    (tax * A)^q ≤ Z^(a-1) * (b*V) := by
  have ht : tax^q ≤ b := (rpow_le_self_of_le_one tax_pos.le tax_unit.2 q_gt_one.le).trans
    (by unfold tax; linarith [b_pos])
  calc
    _ ≤ (tax * V^η)^q := rpow_le_rpow (mul_nonneg tax_pos.le ha)
      (mul_le_mul_of_nonneg_left hA tax_pos.le) q_pos.le
    _ = tax^q * (V^(a-1) * V) := by
      rw [mul_rpow tax_pos.le (rpow_nonneg hv _), ← rpow_mul hv, eta_q,
        ← show V^a = V^(a-1)*V by
          have e := rpow_add_of_nonneg hv (sub_nonneg.mpr a_gt_one.le) zero_le_one
          rwa [sub_add_cancel, rpow_one] at e]
    _ ≤ b * (Z^(a-1) * V) := mul_le_mul ht
      (mul_le_mul_of_nonneg_right (rpow_le_rpow hv hvz (sub_nonneg.mpr a_gt_one.le)) hv)
      (mul_nonneg (rpow_nonneg hv _) hv) b_pos.le
    _ = _ := by ring

lemma norm (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
    (hd : δ = y-x) (hd' : 0 ≤ δ) (hz : z = mixVal x y p) :
    (tax * mixVal (potential x) (potential y) p)^q + (δ * potential p)^q ≤ (potential z)^q := by
  have hv := var_identity hd hz
  have hv' : 0 ≤ mixVal (variance x) (variance y) p :=
    (mix_unit ⟨var_nn hx, var_le hx⟩ ⟨var_nn hy, var_le hy⟩ hp).1
  have hvz : mixVal (variance x) (variance y) p ≤ variance z := by
    rw [hv]; exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (var_nn hp))
  have ha := (mix_unit ⟨pot_nn hx,pot_le hx⟩ ⟨pot_nn hy,pot_le hy⟩ hp).1
  apply (add_le_add (private_norm hv' hvz ha (jensen hx hy hp))
    (child_norm (var_nn hp) hd' (var_lower hx hy hp hd hd' hz))).trans
  have hz' := hv'.trans hvz
  unfold potential
  rw [← rpow_mul hz', eta_q, ← mul_add,
    show b * mixVal (variance x) (variance y) p +
      (b * (δ^2*variance p) + (1-b)*variance z) = variance z by rw [hv]; ring]
  have e := rpow_add_of_nonneg hz' (sub_nonneg.mpr a_gt_one.le) zero_le_one
  rw [sub_add_cancel, rpow_one] at e
  exact e.ge

lemma private_side (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hp : p ∈ Icc (0:ℝ) 1) (hz : z = mixVal x y p) :
    tax * mixVal (potential x) (potential y) p ≤ potential z * (1/2:ℝ)^(1-η) := by
  rw [mul_comm tax]
  have h := var_identity (δ := y-x) rfl hz
  have h0 := (mix_unit ⟨var_nn hx, var_le hx⟩ ⟨var_nn hy, var_le hy⟩ hp).1
  have ht := self_le_rpow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show 1-η ≤ 1 by linarith [eta_pos])
  apply mul_le_mul _ (tax_le.trans ht) tax_pos.le (pot_nn (hz.symm ▸ mix_unit hx hy hp))
  apply (jensen hx hy hp).trans
  apply rpow_le_rpow h0 _ eta_pos.le
  rw [h]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (var_nn hp))

lemma mixed_aux {V W Z : ℝ} (hv : 0 ≤ V) (hw : 0 ≤ W) (hd : δ ∈ Icc (0:ℝ) 1)
    (h : V*W ≤ Z) (hl : δ*W ≤ Z) (hu : V ≤ 1-δ) :
    V^η * W^η ≤ 2 * (Z^η * (1-δ)^η) := by
  have hz := (mul_nonneg hv hw).trans h
  have e : V*W ≤ 2*(Z*(1-δ)) := by
    linarith [mul_le_mul_of_nonneg_left h (unit_compl hd).1, mul_le_mul_of_nonneg_left hl hv,
      mul_le_mul_of_nonneg_left hu hz]
  rw [← mul_rpow hv hw, ← mul_rpow hz (unit_compl hd).1]
  apply (rpow_le_rpow (mul_nonneg hv hw) e eta_pos.le).trans
  rw [mul_rpow (by norm_num) (mul_nonneg hz (unit_compl hd).1)]
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (mul_nonneg hz (unit_compl hd).1) _)
  simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) eta_lt_one.le

lemma mixed (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
    (hd : δ = y-x) (hd' : δ ∈ Icc (0:ℝ) 1) (hz : z = mixVal x y p) :
    (potential x + potential y) * potential p ≤ 4 * (potential z * (1-δ)^η) := by
  have hv := var_identity hd hz
  have hl := var_lower hx hy hp hd hd'.1 hz
  have h₁ := mul_nonneg (unit_compl hp).1 (var_nn hx)
  have h₂ := mul_nonneg hp.1 (var_nn hy)
  have h₃ := mul_nonneg (sq_nonneg δ) (var_nn hp)
  unfold mixVal at hv
  have hleft : variance x * variance p ≤ variance z := by
    have h := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (unit_compl hp).1 hp.2)
      (var_nn hx)
    unfold variance at *; linarith
  have hright : variance y * variance p ≤ variance z := by
    have h := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.1 (unit_compl hp).2)
      (var_nn hy)
    unfold variance at *; linarith
  have hx' : variance x ≤ 1-δ := (mul_le_of_le_one_right hx.1 (unit_compl hx).2).trans
    (by linarith [hy.2])
  have hy' : variance y ≤ 1-δ := (mul_le_of_le_one_left (unit_compl hy).1 hy.2).trans
    (by linarith [hx.1])
  unfold potential
  linarith [mixed_aux (var_nn hx) (var_nn hp) hd' hleft hl hx',
    mixed_aux (var_nn hy) (var_nn hp) hd' hright hl hy']

end Transfer
end ReadKDeMorganInfluence.Internal

/-! ## Independent substitution into a one-hole transfer -/

namespace ReadKDeMorganInfluence.Internal
open Finset Real Set Transfer
variable {n d : ℕ} {p : Fin n → ℝ} {g : Cube n → Bool} {s t : Finset (Fin n)}
  {T : Bool → Cube n → Bool}

def plug (T : Bool → Cube n → Bool) (g : Cube n → Bool) (x : Cube n) := T (g x) x
def PositiveHole (T : Bool → Cube n → Bool) := ∀ x, T false x ≤ T true x
def slopeBit (T : Bool → Cube n → Bool) (x : Cube n) := T true x && !(T false x)

lemma bit_nn (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]
lemma bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> simp [bit]

lemma slope_mean (p : Fin n → ℝ) (h : PositiveHole T) :
    mean p (slopeBit T) = mean p (T true) - mean p (T false) := by
  have e (x : Cube n) : bit (slopeBit T x) = bit (T true x) - bit (T false x) := by
    specialize h x
    unfold slopeBit
    cases h1 : T true x <;> cases h2 : T false x <;> simp_all [bit]; exact (by decide : ¬(true ≤ false)) (by assumption)
  simp only [mean, avg, e, mul_sub, sum_sub_distrib]

lemma slope_uses (h : ∀ b, Uses s (T b)) : Uses s (slopeBit T) := by
  intro x y e
  rw [slopeBit, slopeBit, h true e, h false e]

lemma branch_avg (p : Fin n → ℝ) (hst : Disjoint s t)
    {H : Bool → Cube n → ℝ} (hh : ∀ b, Uses s (H b)) (hg : Uses t g) :
    avg p (fun x => H (g x) x) =
      mixVal (avg p (H false)) (avg p (H true)) (mean p g) := by
  have e (x : Cube n) :
      H (g x) x = H false x * bit (!(g x)) + H true x * bit (g x) := by
    cases g x <;> simp [bit]
  have hnot : Uses t (fun x => !(g x)) := fun _ _ h => congrArg Bool.not (hg h)
  simp only [e]
  rw [avg_add, independent p hst (hh false) hnot.bit, independent p hst (hh true) hg.bit]
  change avg p (H false) * mean p (fun x => !(g x)) + avg p (H true) * mean p g = _
  rw [mean_not, mixVal]
  ring

lemma plug_mean (p : Fin n → ℝ) (hst : Disjoint s t) (ht : ∀ b, Uses s (T b)) (hg : Uses t g) :
    mean p (plug T g) = mixVal (mean p (T false)) (mean p (T true)) (mean p g) :=
  branch_avg p hst (H := fun b x => bit (T b x)) (fun b => (ht b).bit) hg

lemma pivot_plug (hst : Disjoint s t) (ht : ∀ b, Uses s (T b)) (hg : Uses t g)
    (h : PositiveHole T) (i : Fin n) (x : Cube n) :
    pivot (plug T g) i x =
      pivot (T (g x)) i x + bit (slopeBit T x) * pivot g i x := by
  by_cases hi : i ∈ s
  · have hi' := hg.inert (i := i) (fun h => disjoint_left.mp hst hi h) x
    simp [pivot, plug, hi']
  · have e (a b : Bool) : T a (Function.update x i b) = T a x := (ht a).inert hi x b
    have k := h x
    simp only [pivot, plug, e, slopeBit]
    cases h0 : T false x <;> cases h1 : T true x <;>
      cases g0 : g (Function.update x i false) <;> cases g1 : g (Function.update x i true) <;>
      simp_all [bit] <;> exact (by decide : ¬(true ≤ false)) (by assumption)

lemma W_plug (p : Fin n → ℝ) (hst : Disjoint s t) (ht : ∀ b, Uses s (T b)) (hg : Uses t g)
    (h : PositiveHole T) :
    W p (plug T g) = fun x => W p (T (g x)) x + bit (slopeBit T x) * W p g x := by
  funext x
  unfold W
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [pivot_plug hst ht hg h]
  ring

def PieceBound (d : ℕ) (p : Fin n → ℝ) (T : Bool → Cube n → Bool) (m : ℝ) :=
  ∀ b, Moments d p (W p (T b)) (tax * m^betaStar) (potential (mean p (T b)))

lemma private_pure {m : ℝ} (hp : Law p) (hm : 0 ≤ m)
    (hst : Disjoint s t) (ht : ∀ b, Uses s (T b)) (hg : Uses t g) (hT : PieceBound d p T m) :
    Moments d p (fun x => W p (T (g x)) x) (m^betaStar)
      (tax * mixVal (potential (mean p (T false))) (potential (mean p (T true))) (mean p g)) := by
  intro j hj
  have h (b : Bool) : mom p (W p (T b)) j ≤
      fact d j * (m^betaStar)^j * tax * potential (mean p (T b)) := by
    apply (hT b j hj).trans
    rw [mul_pow, ← mul_assoc, mul_right_comm (fact d j)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one tax_pos.le tax_unit.2 hj.ne')
        (mul_nonneg (fact_pos _ _).le (by positivity))) (pot_nn (mean_unit hp _))
  unfold mom
  rw [branch_avg p hst (H := fun b x => W p (T b) x ^ j)
    (fun b _ _ e => congrArg (· ^ j) ((ht b).W p e)) hg]
  have hx := mean_unit hp g
  apply (add_le_add (mul_le_mul_of_nonneg_left (h false) (unit_compl hx).1)
    (mul_le_mul_of_nonneg_left (h true) hx.1)).trans
  unfold mixVal
  exact le_of_eq (by ring)

lemma private_cross {m l : ℝ} (hp : Law p) (hm : 0 ≤ m)
    (hst : Disjoint s t) (ht : ∀ b, Uses s (T b)) (hg : Uses t g)
    (hT : PieceBound d p T m) (hG : Good d p g l) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    cross p (fun x => W p (T (g x)) x) (fun x => bit (slopeBit T x) * W p g x) i j ≤
      fact d i * (m^betaStar)^i * tax *
        (potential (mean p (T false)) + potential (mean p (T true))) *
          (fact d j * (l^betaStar)^j * potential (mean p g)) := by
  let F := fun x => W p (T false) x ^ i + W p (T true) x ^ i
  have hf : Uses s F := by
    intro x y e
    unfold F
    rw [(ht false).W p e, (ht true).W p e]
  have h1 : avg p F ≤ fact d i * (m^betaStar)^i * tax *
      (potential (mean p (T false)) + potential (mean p (T true))) := by
    unfold F
    rw [avg_add]
    apply (add_le_add (hT false i hi) (hT true i hi)).trans
    rw [← mul_add, mul_pow, ← mul_assoc, mul_right_comm (fact d i)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one tax_pos.le tax_unit.2 hi.ne')
        (mul_nonneg (fact_pos _ _).le (by positivity))) (add_nonneg
          (pot_nn (mean_unit hp _)) (pot_nn (mean_unit hp _)))
  have h2 : 0 ≤ avg p F := avg_nn hp (fun x =>
    add_nonneg (pow_nonneg (W_nn hp _ x) _) (pow_nonneg (W_nn hp _ x) _))
  apply le_trans _ (mul_le_mul h1 (hG j hj) (avg_nn hp (fun x => pow_nonneg (W_nn hp _ x) _))
    (h2.trans h1))
  unfold mom
  rw [← independent p hst hf (G := fun x => W p g x ^ j)
    (fun _ _ e => congrArg (· ^ j) (hg.W p e))]
  apply avg_mono hp
  intro x
  have h0 (b : Bool) := pow_nonneg (W_nn hp (T b) x) i
  apply mul_le_mul _ (pow_le_pow_left₀ (mul_nonneg (bit_nn _) (W_nn hp g x))
    (mul_le_of_le_one_left (W_nn hp g x) (bit_le _)) _)
    (pow_nonneg (mul_nonneg (bit_nn _) (W_nn hp g x)) _) (add_nonneg (h0 false) (h0 true))
  dsimp only
  cases g x
  · exact le_add_of_nonneg_right (h0 true)
  · exact le_add_of_nonneg_left (h0 false)

lemma Good.plug_piece {m l : ℝ} (hd : Large d) (hp : Law p) (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hst : Disjoint s t) (ht : ∀ b, Uses s (T b)) (hg : Uses t g)
    (h : PositiveHole T) (hT : PieceBound d p T m) (hG : Good d p g l) :
    Good d p (plug T g) (m+l) := by
  let x := mean p (T false)
  let y := mean p (T true)
  let u := mean p g
  let z := mean p (plug T g)
  let δ := mean p (slopeBit T)
  let X := potential z * (1-δ)^η / 2
  have hx := mean_unit hp (T false)
  have hy := mean_unit hp (T true)
  have hu := mean_unit hp g
  have hδ := mean_unit hp (slopeBit T)
  have hz := mean_unit hp (plug T g)
  have ed : δ = y-x := slope_mean p h
  have ez : z = mixVal x y u := plug_mean p hst ht hg
  have hX : 0 ≤ X := div_nonneg (mul_nonneg (pot_nn hz) (rpow_nonneg (unit_compl hδ).1 _)) (by norm_num)
  have hx1 : X ≤ potential z * (1-(1/2 : ℝ))^η := by
    have h1 : (1-δ)^η ≤ 1 := rpow_le_one (unit_compl hδ).1 (unit_compl hδ).2 eta_pos.le
    have h2 := self_le_rpow_of_le_one (by norm_num : (0:ℝ) ≤ 1-1/2) (by norm_num)
      eta_lt_one.le
    unfold X
    linarith [mul_le_mul_of_nonneg_left h1 (pot_nn hz), mul_le_mul_of_nonneg_left h2 (pot_nn hz)]
  have hx2 : X ≤ potential z * (1-δ)^η := by unfold X at *; linarith
  have h1 := (mix_unit ⟨pot_nn hx, pot_le hx⟩ ⟨pot_nn hy, pot_le hy⟩ hu).1
  rw [Good, W_plug p hst ht hg h]
  apply combine hd hm hl (show (1/2:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) hδ
    (pot_nn hz) (mul_nonneg tax_pos.le h1) (mul_nonneg hδ.1 (pot_nn hu))
    (Transfer.norm hx hy hu ed hδ.1 ez) (private_side hx hy hu ez)
    (child_side hu hδ (var_lower hx hy hu ed hδ.1 ez)) hx1 hx2 hX
    (private_pure hp hm hst ht hg hT) (hG.mask hst.symm hg (slope_uses ht) hp)
  intro i j hi hj
  apply (private_cross hp hm hst ht hg hT hG hi hj).trans
  have hmix := mixed hx hy hu ed hδ ez
  have ht' := mul_le_mul tax_le hmix (mul_nonneg (add_nonneg (pot_nn hx) (pot_nn hy))
    (pot_nn hu)) (by norm_num)
  have h0 : 0 ≤ fact d i * fact d j * (m^betaStar)^i * (l^betaStar)^j := by
    have := fact_pos d i
    have := fact_pos d j
    positivity
  convert mul_le_mul_of_nonneg_left ht' h0 using 1
  · ring
  · unfold X
    ring

end ReadKDeMorganInfluence.Internal

/-! ## Recovery of the variance factor -/

namespace ReadKDeMorganInfluence.Internal
open Real Finset
variable {n : ℕ} {p : Fin n → ℝ} {f : Cube n → Bool}

def event (f : Cube n → Bool) (c : Bool) (x : Cube n) := if f x = c then (1:ℝ) else 0

lemma rare_event (hp : Law p) (f : Cube n → Bool) :
    ∃ c, avg p (event f c) ≤ 2 * variance (mean p f) := by
  have hx := mean_unit hp f
  rcases le_total (mean p f) (1/2) with h|h
  · refine ⟨true, ?_⟩
    change mean p f ≤ _
    unfold variance
    nlinarith [hx.1]
  · refine ⟨false, ?_⟩
    have he : event f false = fun x => bit (!(f x)) := by
      funext x; unfold event; cases f x <;> simp [bit]
    rw [he]
    change mean p (fun x => !(f x)) ≤ _
    rw [mean_not]
    unfold variance
    nlinarith [hx.2]

lemma on_support {F : Cube n → ℝ} (hp : Law p) (hf : ∀ x, 0 ≤ F x) (h : avg p F ≤ 0)
    (x : Cube n) (hx : prodWeight p x ≠ 0) : F x = 0 := by
  have e := h.antisymm (avg_nn hp hf)
  have r := (sum_eq_zero_iff_of_nonneg (f := fun x => prodWeight p x * F x)
    (fun x _ => mul_nonneg (weight_nn hp x) (hf x))).mp e x (mem_univ x)
  exact (mul_eq_zero.mp r).resolve_left hx

lemma vanish {F : Cube n → ℝ} (h : ∀ x, prodWeight p x ≠ 0 → F x = 0) : avg p F = 0 := by
  apply sum_eq_zero
  intro x _
  by_cases hx : prodWeight p x = 0
  · exact mul_eq_zero_of_left hx _
  · exact mul_eq_zero_of_right _ (h x hx)

lemma zero_var (hp : Law p) (hv : variance (mean p f) = 0) {j : ℕ} (hj : 0 < j) :
    mom p (W p f) j = 0 := by
  obtain ⟨c, hc⟩ := rare_event hp f
  rw [hv, mul_zero] at hc
  have he := on_support hp (F := event f c) (fun x => by unfold event; split <;> norm_num) hc
  have hi : infSum p f = 0 := by
    rw [← directed p f c]
    apply vanish
    intro x hx
    have h := he x hx
    unfold event at h
    by_cases he' : f x = c <;> simp_all only [ite_true, ite_false, one_ne_zero]
  have h1 : avg p (W p f) ≤ 0 := by rw [mean_W, hi]; simp
  apply vanish
  intro x hx
  exact (congrArg (· ^ j) (on_support hp (W_nn hp f) h1 x hx)).trans (zero_pow hj.ne')

/-- Truncate once at T. Below T use the directed first moment, above T the
fourth multiple of the desired order. -/
lemma trunc_point {T w C : ℝ} {j : ℕ} (hj : 0 < j) (ht : 0 ≤ T) (hw : 0 ≤ w)
    (hc : T^j = C) :
    C^3*w^j ≤ (C^3*T^(j-1))*w + w^(4*j) ∧
    (C^3*T^(j-1))*w ≤ C^4 + w^(4*j) := by
  subst C
  have e : T^(j-1)*T = T^j := by rw [← pow_succ, Nat.sub_add_cancel hj]
  rcases le_total w T with h|h
  · have h' := pow_le_pow_left₀ hw h (j-1)
    have h1 : w^j ≤ T^(j-1)*w := by
      convert mul_le_mul_of_nonneg_right h' hw using 1
      rw [← pow_succ, Nat.sub_add_cancel hj]
    constructor
    · rw [mul_assoc ((T^j)^3)]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
    · apply le_add_of_le_of_nonneg _ (by positivity)
      apply (mul_le_mul_of_nonneg_left h (show 0 ≤ (T^j)^3*T^(j-1) by positivity)).trans
      rw [mul_assoc, e, ← pow_succ]
  · have h1 : (T^j)^3*w^j ≤ w^(4*j) := by
      apply (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (pow_nonneg ht j) (pow_le_pow_left₀ ht h j) 3)
          (pow_nonneg hw j)).trans
      rw [← pow_succ, ← pow_mul, Nat.mul_comm]
    constructor
    · exact le_add_of_nonneg_of_le (by positivity) h1
    · apply le_add_of_nonneg_of_le (by positivity)
      apply le_trans _ h1
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h (j-1)) hw).trans
      rw [← pow_succ, Nat.sub_add_cancel hj]

lemma trunc_moment (hp : Law p) (f : Cube n → Bool) {j : ℕ} (hj : 0 < j)
    {C : ℝ} (hc : 0 ≤ C) :
    C^3 * mom p (W p f) j ≤ 4*C^4 * variance (mean p f) + 3*mom p (W p f) (4*j) := by
  obtain ⟨c, hrare⟩ := rare_event hp f
  let T := C^((j:ℝ)⁻¹)
  let k := C^3*T^(j-1)
  have h (x : Cube n) := trunc_point hj (rpow_nonneg hc _) (W_nn hp f x)
    (rpow_inv_natCast_pow hc hj.ne')
  have h1 : C^3 * mom p (W p f) j ≤ k * avg p (W p f) + mom p (W p f) (4*j) := by
    unfold mom
    rw [← avg_scale, ← avg_scale, ← avg_add]
    exact avg_mono hp fun x => (h x).1
  have h2 : k * infSum p f ≤ C^4 * avg p (event f c) + mom p (W p f) (4*j) := by
    rw [← directed p f c, ← avg_scale, ← avg_scale, mom, ← avg_add]
    apply avg_mono hp
    intro x
    by_cases he : f x = c
    · simpa only [he, ite_true, event, mul_one] using (h x).2
    · simp [he, event, pow_nonneg (W_nn hp f x)]
  rw [mean_W] at h1
  linarith [mul_le_mul_of_nonneg_left hrare (pow_nonneg hc 4)]

lemma interpolate (hp : Law p) (f : Cube n → Bool) {j : ℕ} (hj : 0 < j)
    {B : ℝ} (hb : 0 ≤ B) (h : mom p (W p f) (4*j) ≤ B^4) :
    mom p (W p f) j ≤ 7 * B * potential (mean p f) := by
  let v := variance (mean p f)
  have hv := var_nn (mean_unit hp f)
  rcases hb.eq_or_lt with e|hb'
  · rw [← e, zero_pow (by decide : 4 ≠ 0)] at h
    have h0 : mom p (W p f) j = 0 := by
      apply vanish
      intro x hx
      have he := on_support hp (F := fun x => W p f x ^ (4*j))
        (fun x => pow_nonneg (W_nn hp f x) _) h x hx
      have hz : W p f x = 0 := by
        by_contra hne; exact (pow_ne_zero _ hne) he
      exact (congrArg (· ^ j) hz).trans (zero_pow hj.ne')
    simp [← e, h0]
  rcases hv.eq_or_lt with e|hv'
  · rw [zero_var hp e.symm hj]
    exact mul_nonneg (by positivity) (pot_nn (mean_unit hp f))
  let r := v^(1/4:ℝ)
  have hr : 0 < r := rpow_pos_of_pos hv' _
  have hr4 : r^4 = v := by
    unfold r
    rw [← rpow_mul_natCast hv, show (1/4:ℝ) * ((4:ℕ):ℝ) = 1 by norm_num, rpow_one]
  have hr3 : r^3 ≤ potential (mean p f) := by
    unfold r
    rw [← rpow_mul_natCast hv, show (1/4:ℝ) * ((3:ℕ):ℝ) = 3/4 by norm_num]
    exact rpow_le_rpow_of_exponent_ge hv' (var_le (mean_unit hp f)) eta_lt_three_fourths.le
  let C := B/r
  have hc := div_pos hb' hr
  have he : C^4 * v = B^4 := by
    rw [← hr4, ← mul_pow, div_mul_cancel₀ _ hr.ne']
  have h1 := trunc_moment hp f hj hc.le
  have h2 : C^3 * mom p (W p f) j ≤ 7*B^4 := by
    change C^3 * mom p (W p f) j ≤ 4*C^4*v + _ at h1
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hr3 (show 0 ≤ 7*B by positivity))
  apply (mul_le_mul_iff_right₀ (pow_pos hc 3)).mp
  apply h2.trans
  exact le_of_eq (by field_simp)

end ReadKDeMorganInfluence.Internal

/-! ## Addition of dependent contributions -/

namespace ReadKDeMorganInfluence.Internal
open Real Finset
variable {n d : ℕ} {p : Fin n → ℝ} {f g : Cube n → Bool}
  {F G' H : Cube n → ℝ} {K L R S : ℝ}

lemma minkowski (hp : Law p) (hf : ∀ x, 0 ≤ F x) (hg : ∀ x, 0 ≤ G' x)
    {j : ℕ} (hj : 0 < j) :
    (mom p (fun x => F x + G' x) j)^((j:ℝ)⁻¹) ≤
      (mom p F j)^((j:ℝ)⁻¹) + (mom p G' j)^((j:ℝ)⁻¹) := by
  let w := fun x => prodWeight p x ^ ((j:ℝ)⁻¹)
  have hw (x) : 0 ≤ w x := rpow_nonneg (weight_nn hp x) _
  have e (x) : w x ^ j = prodWeight p x := rpow_inv_natCast_pow (weight_nn hp x) hj.ne'
  have h := Lp_add_le_of_nonneg univ (f := fun x => w x * F x)
    (g := fun x => w x * G' x) (p := (j:ℝ)) (by exact_mod_cast hj)
    (fun x _ => mul_nonneg (hw x) (hf x)) (fun x _ => mul_nonneg (hw x) (hg x))
  simpa only [one_div, rpow_natCast, ← mul_add, mul_pow, e, mom, avg] using h

lemma mom_nn (hp : Law p) (hf : ∀ x, 0 ≤ F x) (j : ℕ) : 0 ≤ mom p F j :=
  avg_nn hp (fun x => pow_nonneg (hf x) j)

lemma Moments.add (hp : Law p) (hf : ∀ x, 0 ≤ F x) (hg : ∀ x, 0 ≤ G' x)
    (hk : 0 ≤ K) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (h : Moments d p F K R) (h' : Moments d p G' L R) :
    Moments d p (fun x => F x + G' x) (K+L) R := by
  intro j hj
  have hi : 0 < (j:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hj)
  have hfact := fact_pos d j
  have e (k : ℝ) (h : 0 ≤ k) :
      (fact d j * k^j * R)^((j:ℝ)⁻¹) = (fact d j)^((j:ℝ)⁻¹) * k * R^((j:ℝ)⁻¹) := by
    rw [mul_rpow (by positivity) hr, mul_rpow hfact.le (pow_nonneg h _),
      ← rpow_natCast_mul h, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hj.ne'), rpow_one]
  rw [← rpow_le_rpow_iff (mom_nn hp (fun x => add_nonneg (hf x) (hg x)) j)
    (by positivity) hi]
  apply (minkowski hp hf hg hj).trans
  apply (add_le_add (rpow_le_rpow (mom_nn hp hf j) (h j hj) hi.le)
    (rpow_le_rpow (mom_nn hp hg j) (h' j hj) hi.le)).trans
  rw [e K hk, e L hl, e _ (add_nonneg hk hl)]
  exact le_of_eq (by ring)

lemma Moments.mono (hp : Law p) (h : Moments d p F K R) (hg : ∀ x, 0 ≤ G' x)
    (hgf : ∀ x, G' x ≤ F x) (hk : 0 ≤ K) (hkl : K ≤ L) (hr : 0 ≤ R) (hrs : R ≤ S) :
    Moments d p G' L S := by
  intro j hj
  apply (avg_mono hp (F := fun x => G' x ^ j)
    (G' := fun x => F x ^ j) (fun x => pow_le_pow_left₀ (hg x) (hgf x) j)).trans
  apply (h j hj).trans
  have := fact_pos d j
  have hL := hk.trans hkl
  gcongr

lemma Moments.enlarge (h : Moments d p F K R) (hk : 0 ≤ K) (hkl : K ≤ L)
    (hr : 0 ≤ R) (hrs : R ≤ S) : Moments d p F L S := by
  intro j hj
  apply (h j hj).trans
  have := fact_pos d j
  have hL := hk.trans hkl
  gcongr

def overhead (d : ℕ) : ℝ := 7 * 4^(d+2)

lemma overhead_pos (d : ℕ) : 0 < overhead d := by unfold overhead; positivity

lemma recover (hp : Law p) (hk : 0 ≤ K) (h : Moments d p (W p f) K 1) :
    Moments d p (W p f) (overhead d * K) (potential (mean p f)) := by
  intro j hj
  have h1 := h (4*j) (by omega)
  rw [mul_one] at h1
  let B := fact d j * ((4:ℝ)^(d+2) * K)^j
  have hf := fact_pos d j
  have hb : 0 ≤ B := by unfold B; positivity
  have h4 : mom p (W p f) (4*j) ≤ B^4 := by
    apply h1.trans
    apply (mul_le_mul_of_nonneg_right (fact_four d j) (pow_nonneg hk _)).trans
    unfold B
    rw [Nat.mul_comm 4 j, pow_mul, pow_mul, mul_pow, mul_pow, mul_pow]
    exact le_of_eq (by ring)
  apply (interpolate hp f hj hb h4).trans
  apply mul_le_mul_of_nonneg_right _ (pot_nn (mean_unit hp f))
  unfold B overhead
  rw [mul_assoc 7 ((4:ℝ) ^ (d+2)), mul_pow 7]
  have h7 : (7:ℝ) ≤ 7^j := le_self_pow₀ (by norm_num) hj.ne'
  convert mul_le_mul_of_nonneg_right h7 hb using 1
  unfold B
  ring

lemma Moments.to_influence (hp : Law p) (hk : 0 ≤ K)
    (h : Moments d p (W p f) K (potential (mean p f))) : infSum p f ≤ K := by
  have h1 := h 1 (by decide)
  simp only [mom, pow_one, fact, Nat.factorial_one, Nat.cast_one, one_pow, one_mul,
    mean_W] at h1
  linarith [mul_le_of_le_one_right hk (pot_le (mean_unit hp f))]

end ReadKDeMorganInfluence.Internal

/-! ## Conditioning outside a group of coordinates -/

namespace ReadKDeMorganInfluence.Internal
open Real Finset
variable {n d : ℕ} {p : Fin n → ℝ} {f : Cube n → Bool} {s t : Finset (Fin n)}

def freeze (s : Finset (Fin n)) (y : Cube n) (f : Cube n → Bool) : Cube n → Bool :=
  fun x => f (mix s x y)

lemma freeze_uses (s : Finset (Fin n)) (y : Cube n) (f : Cube n → Bool) :
    Uses s (freeze s y f) := by
  intro x z h
  unfold freeze
  congr 1
  funext i
  by_cases hi : i ∈ s
  · simp [mix, hi, h i hi]
  · simp [mix, hi]

lemma Uses.freeze_self (h : Uses s f) (y : Cube n) : freeze s y f = f := by
  funext x
  exact h (fun i hi => ite_eq_left hi)

def part (p : Fin n → ℝ) (s : Finset (Fin n)) (f : Cube n → Bool) (x : Cube n) :=
  ∑ i ∈ s, rate p i x * pivot f i x

lemma part_nn (hp : Law p) (s : Finset (Fin n)) (f : Cube n → Bool) (x : Cube n) :
    0 ≤ part p s f x :=
  sum_nonneg fun i _ => mul_nonneg (rate_nn hp i x) (pivot_nn _ _ _)

lemma W_freeze (p : Fin n → ℝ) (s : Finset (Fin n)) (f : Cube n → Bool) (x y : Cube n) :
    W p (freeze s y f) x = part p s f (mix s x y) := by
  unfold W part
  rw [← sum_subset (subset_univ s) (f := fun i => rate p i x * pivot (freeze s y f) i x)
    (fun i _ hi => by simp [pivot, (freeze_uses s y f).inert hi])]
  apply sum_congr rfl
  intro i hi
  have e (b : Bool) : mix s (Function.update x i b) y = Function.update (mix s x y) i b := by
    funext j
    by_cases he : j = i
    · subst j; simp [mix, hi]
    · simp [mix, he]
  have he : rate p i (mix s x y) = rate p i x := by simp [rate, mix, hi]
  simp [he, pivot, freeze, e]

lemma avg_potential (hp : Law p) {F : Cube n → ℝ} (h : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) :
    avg p (fun x => potential (F x)) ≤ potential (avg p F) := by
  have h1 : avg p (fun x => potential (F x)) ≤ avg p (fun x => variance (F x)) ^ η :=
    (concaveOn_rpow eta_pos.le eta_lt_one.le).le_map_sum
      (p := fun x => variance (F x)) (fun x _ => weight_nn hp x)
      (weight_sum p) (fun x _ => var_nn (h x))
  have h2 : (avg p F)^2 ≤ avg p (fun x => F x ^ 2) :=
    (convexOn_pow 2).map_sum_le (p := F) (fun x _ => weight_nn hp x)
      (weight_sum p) (fun x _ => (h x).1)
  apply h1.trans
  apply rpow_le_rpow (avg_nn hp (fun x => var_nn (h x))) _ eta_pos.le
  have e : avg p (fun x => variance (F x)) = avg p F - avg p (fun x => F x ^ 2) := by
    simp only [avg, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    unfold variance; ring
  rw [e, variance]
  linarith

lemma condition_mom {K : ℝ} (hp : Law p) (hk : 0 ≤ K)
    (h : ∀ y, Moments d p (W p (freeze s y f)) K (potential (mean p (freeze s y f)))) :
    Moments d p (part p s f) K (potential (mean p f)) := by
  intro j hj
  have hv := avg_potential hp (F := fun y => mean p (freeze s y f))
    (fun y => mean_unit hp _)
  have he : avg p (fun y => mean p (freeze s y f)) = mean p f :=
    resample p s (fun x => bit (f x))
  rw [he] at hv
  have e : mom p (part p s f) j = avg p (fun y => mom p (W p (freeze s y f)) j) := by
    simp only [mom, show ∀ y, W p (freeze s y f) = fun x => part p s f (mix s x y)
      from fun y => funext (fun x => W_freeze _ _ _ _ _)]
    exact (resample p s (fun x => part p s f x ^ j)).symm
  rw [e]
  apply (avg_mono hp (fun y => h y j hj)).trans
  rw [avg_scale]
  exact mul_le_mul_of_nonneg_left hv (mul_nonneg (fact_pos _ _).le (pow_nonneg hk _))

def Scaled (d : ℕ) (p : Fin n → ℝ) (f : Cube n → Bool) (K : ℝ) :=
  Moments d p (W p f) K (potential (mean p f))

lemma merge_groups {K L : ℝ} (hp : Law p) (hk : 0 ≤ K) (hl : 0 ≤ L) (hst : Disjoint s t)
    (hf : Uses (s ∪ t) f) (hs : ∀ y, Scaled d p (freeze s y f) K)
    (ht : ∀ y, Scaled d p (freeze t y f) L) :
    Scaled d p f (K+L) := by
  have e : W p f = fun x => part p s f x + part p t f x := by
    funext x
    unfold part
    rw [← sum_union hst]
    exact sum_subset (subset_univ (s ∪ t)) (fun i _ hi => by simp [pivot, hf.inert hi]) |>.symm
  rw [Scaled, e]
  exact Moments.add hp (part_nn hp s f) (part_nn hp t f) hk hl (pot_nn (mean_unit hp f))
    (condition_mom hp hk hs) (condition_mom hp hl ht)

end ReadKDeMorganInfluence.Internal

/-! ## Transfer bounds under disjoint composition -/

namespace ReadKDeMorganInfluence.Internal
open Real Finset
variable {n d : ℕ} {p : Fin n → ℝ} {s t : Finset (Fin n)}

abbrev Transf (n : ℕ) := Bool → Cube n → Bool

def restrict (F : Transf n) (s : Finset (Fin n)) (z : Cube n) : Transf n :=
  fun b => freeze s z (F b)

def Limited (s : Finset (Fin n)) (F : Transf n) := ∀ b, Uses s (F b)

lemma limited_restrict (F : Transf n) (s : Finset (Fin n)) (z : Cube n) :
    Limited s (restrict F s z) := fun _ => freeze_uses _ _ _

lemma restrict_all (F : Transf n) (z : Cube n) : restrict F univ z = F := by
  funext b x
  simp [restrict, freeze, show mix univ x z = x by funext i; simp [mix]]

lemma restrict_sub {r s : Finset (Fin n)} (F : Transf n) (z y : Cube n) (h : r ⊆ s) :
    restrict (restrict F s z) r y = restrict F r (mix s y z) := by
  funext b x
  unfold restrict freeze
  congr 1
  funext i
  by_cases hi : i ∈ r
  · simp [mix, hi, h hi]
  · simp [mix, hi]

lemma restrict_drop {r s t : Finset (Fin n)} {F : Transf n} (h : Limited s F)
    (y : Cube n) (he : Disjoint s t) :
    restrict F (r ∪ t) y = restrict F r y := by
  funext b x
  apply h b
  intro i hi
  have ht : i ∉ t := disjoint_left.mp he hi
  simp [mix, ht]

def cost (C : ℝ) (k H : ℕ) : ℝ := C^k * (G k H : ℝ)^(1-betaStar)

def mass (K : ℝ) (s : Finset (Fin n)) : ℝ := K^betaStar⁻¹ * s.card

lemma cost_nn {C : ℝ} (hc : 0 ≤ C) (k H : ℕ) : 0 ≤ cost C k H := by
  unfold cost; positivity

lemma mass_nn {K : ℝ} (hk : 0 ≤ K) (s : Finset (Fin n)) : 0 ≤ mass K s := by
  unfold mass; positivity

lemma mass_pow {K : ℝ} (hk : 0 ≤ K) (s : Finset (Fin n)) :
    (mass K s)^betaStar = K * (s.card : ℝ)^betaStar := by
  rw [mass, mul_rpow (rpow_nonneg hk _) (by positivity), rpow_inv_rpow hk beta_pos.ne']

lemma mass_union (K : ℝ) (hst : Disjoint s t) : mass K (s ∪ t) = mass K s + mass K t := by
  simp only [mass, card_union_of_disjoint hst, Nat.cast_add, mul_add]

lemma cost_union {C : ℝ} (hc : 0 ≤ C) (k H : ℕ) (hst : Disjoint s t) :
    C * cost C k H * (s.card:ℝ)^betaStar + cost C (k+1) H * (t.card:ℝ)^betaStar ≤
      cost C (k+1) (H+1) * ((s ∪ t).card:ℝ)^betaStar := by
  let x : ℝ := G k H
  let y : ℝ := G (k+1) H
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hn : (x^q⁻¹)^q + (y^q⁻¹)^q ≤ ((x+y)^q⁻¹)^q := by
    rw [rpow_inv_rpow hx q_pos.ne', rpow_inv_rpow hy q_pos.ne',
      rpow_inv_rpow (add_nonneg hx hy) q_pos.ne']
  have h := holder2 (rpow_nonneg hx _) (rpow_nonneg hy _) (Nat.cast_nonneg s.card)
    (Nat.cast_nonneg t.card) (rpow_nonneg (add_nonneg hx hy) _) hn
  rw [q_inv] at h
  unfold cost
  rw [G_succ, card_union_of_disjoint hst, Nat.cast_add, Nat.cast_add, add_comm (↑(G (k+1) H) : ℝ)]
  convert mul_le_mul_of_nonneg_left h (pow_nonneg hc (k+1)) using 1 <;> ring

lemma good_const (d : ℕ) (p : Fin n → ℝ) (b : Bool) : Good d p (fun _ => b) 0 := by
  intro j hj
  simp [mom, W, pivot, avg, zero_pow hj.ne', zero_rpow beta_pos.ne']

lemma uses_const (b : Bool) : Uses (∅ : Finset (Fin n)) (fun _ => b) :=
  fun _ _ _ => rfl

/-- A transfer can accept any independent child, without charging that child's mass again. -/
structure Pass (d : ℕ) (p : Fin n → ℝ) (K : ℝ) (F : Transf n) (s : Finset (Fin n)) : Prop where
  limited : Limited s F
  run : ∀ {t : Finset (Fin n)} {g : Cube n → Bool} {m : ℝ}, Disjoint s t → Uses t g →
    0 ≤ m → Good d p g m → Good d p (plug F g) (mass K s + m)

variable {K : ℝ} {F U : Transf n}

lemma Pass.fixed (h : Pass d p K F s) (b : Bool) : Good d p (F b) (mass K s) := by
  have h' := h.run (disjoint_empty_right s) (uses_const b) le_rfl (good_const d p b)
  rw [add_zero] at h'
  exact h'

lemma Pass.scaled (h : Pass d p K F s) (hk : 0 ≤ K) (b : Bool) :
    Scaled d p (F b) (K*(s.card:ℝ)^betaStar) := by
  rw [← mass_pow hk s]
  exact h.fixed b

lemma pass_piece (hd : Large d) (hp : Law p) (hk : 0 ≤ K) (hu : Limited s F)
    (h : PositiveHole F) (hF : ∀ b, Scaled d p (F b) (tax * (K*(s.card:ℝ)^betaStar))) :
    Pass d p K F s := by
  refine ⟨hu, ?_⟩
  intro t g m hst hg hm hG
  apply Good.plug_piece hd hp (mass_nn hk s) hm hst hu hg h _ hG
  intro b
  rw [mass_pow hk]
  exact hF b

inductive Link where
  | chain
  | gate (isAnd : Bool)

def gate (op a b : Bool) : Bool := if op then a && b else a || b

def link : Link → Transf n → Transf n → Transf n
  | .chain, F, U => fun b => plug F (U b)
  | .gate op, F, U => fun b x => gate op (F b x) (U false x)

lemma Limited.linked (hF : Limited s F) (hU : Limited t U) (o : Link) :
    Limited (s ∪ t) (link o F U) := by
  intro b x y h
  have h₁ (e) := hF e (x := x) (y := y) (fun i hi => h i (mem_union_left _ hi))
  have h₂ (e) := hU e (x := x) (y := y) (fun i hi => h i (mem_union_right _ hi))
  cases o <;> simp [link, plug, h₁, h₂]

lemma Pass.linked (hd : Large d) (hp : Law p) (hk : 0 ≤ K)
    (hF : Pass d p K F s) (hU : Pass d p K U t) (hst : Disjoint s t) (o : Link) :
    Pass d p K (link o F U) (s ∪ t) := by
  refine ⟨hF.limited.linked hU.limited o, ?_⟩
  intro r g m hr hg hm hG
  rw [mass_union K hst]
  obtain ⟨hsr,htr⟩ := Finset.disjoint_union_left.mp hr
  have huse {u : Finset (Fin n)} {A : Transf n} (hA : Limited u A) : Uses (u ∪ r) (plug A g) := by
    intro x y h
    unfold plug
    rw [hg (x := x) (y := y) (fun i hi => h i (mem_union_right _ hi))]
    exact hA _ (fun i hi => h i (mem_union_left _ hi))
  cases o with
  | chain =>
    rw [add_assoc]
    exact hF.run (Finset.disjoint_union_right.mpr ⟨hst, hsr⟩) (huse hU.limited)
      (add_nonneg (mass_nn hk _) hm) (hU.run htr hg hm hG)
  | gate op =>
    have hu := huse hF.limited
    have hdj := Finset.disjoint_union_left.mpr ⟨hst, htr.symm⟩
    have h1 := hF.run hsr hg hm hG
    have h2 := hU.fixed false
    rw [add_right_comm]
    cases op
    · exact Good.or hd hp (add_nonneg (mass_nn hk _) hm) (mass_nn hk _) hdj hu
        (hU.limited false) h1 h2
    · exact Good.and hd hp (add_nonneg (mass_nn hk _) hm) (mass_nn hk _) hdj hu
        (hU.limited false) h1 h2

end ReadKDeMorganInfluence.Internal

/-! ## Summing contributions over separation depths -/

namespace ReadKDeMorganInfluence.Internal
open Finset

variable {n d k H : ℕ} {p : Fin n → ℝ} {s t : Finset (Fin n)}
  {C : ℝ} {F U : Transf n}

/-- At read k+1, the first part of a split can spend one read.
The other part still has k+1 reads but one less level in the cut hierarchy. -/
inductive Schedule (d : ℕ) (p : Fin n → ℝ) (C : ℝ) (k : ℕ) :
    ℕ → Transf n → Finset (Fin n) → Prop where
  | base {F : Transf n} {s : Finset (Fin n)} (h : Pass d p (cost C (k+1) 0) F s) : Schedule d p C k 0 F s
  | step {H : ℕ} {F : Transf n} {s t : Finset (Fin n)} (h : Limited (s ∪ t) F) (hst : Disjoint s t)
      (first : ∀ y, Pass d p (C * cost C k H) (restrict F s y) s)
      (rest : ∀ y, Schedule d p C k H (restrict F t y) t) :
      Schedule d p C k (H+1) F (s ∪ t)

lemma Schedule.bound (hp : Law p) (hc : 0 ≤ C) (h : Schedule d p C k H F s)
    (b : Bool) : Scaled d p (F b) (cost C (k+1) H * (s.card:ℝ)^betaStar) := by
  induction h with
  | base h => exact h.scaled (cost_nn hc _ _) b
  | @step H F s t hf hst first rest ih =>
    have h1 := mul_nonneg hc (cost_nn hc k H)
    have h2 := cost_nn hc (k+1) H
    have h3 := merge_groups (d := d) hp
      (mul_nonneg h1 (Real.rpow_nonneg (Nat.cast_nonneg s.card) betaStar))
      (mul_nonneg h2 (Real.rpow_nonneg (Nat.cast_nonneg t.card) betaStar))
      hst (hf b) (fun y => (first y).scaled h1 b) ih
    exact Moments.enlarge h3 (by positivity) (cost_union hc k H hst)
      (pot_nn (mean_unit hp _)) le_rfl

lemma restrict_link {s₁ s₂ : Finset (Fin n)} (hs : s₁ ⊆ s) (ht : s₂ ⊆ t)
    (hf : Limited s F) (hu : Limited t U) (hst : Disjoint s t) (o : Link) (y : Cube n) :
    restrict (link o F U) (s₁ ∪ s₂) y = link o (restrict F s₁ y) (restrict U s₂ y) := by
  have e : restrict (link o F U) (s₁ ∪ s₂) y =
      link o (restrict F (s₁ ∪ s₂) y) (restrict U (s₁ ∪ s₂) y) := by cases o <;> rfl
  rw [e, restrict_drop hf y (Disjoint.mono_right ht hst),
    union_comm s₁ s₂, restrict_drop hu y (Disjoint.mono_right hs hst.symm)]

lemma Schedule.linked (hd : Large d) (hp : Law p) (hc : 0 ≤ C)
    (hF : Schedule d p C k H F s) (hU : Schedule d p C k H U t)
    (hst : Disjoint s t) (o : Link) : Schedule d p C k H (link o F U) (s ∪ t) := by
  induction H generalizing F U s t with
  | zero =>
    cases hF with
    | base hF =>
      cases hU with
      | base hU => exact .base (hF.linked hd hp (cost_nn hc _ _) hU hst o)
  | succ H ih =>
    cases hF with
    | @step _ _ s r hf hsr first rest =>
      cases hU with
      | @step _ _ t v hu htv first' rest' =>
        have hdj := hst
        simp only [Finset.disjoint_union_left, Finset.disjoint_union_right] at hdj
        have he : s ∪ r ∪ (t ∪ v) = s ∪ t ∪ (r ∪ v) := by ac_rfl
        rw [he]
        refine .step (he ▸ hf.linked hu o) ?_ ?_ ?_
        · simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
          exact ⟨⟨hsr, hdj.1.2.symm⟩, hdj.2.1, htv⟩
        · intro y
          rw [restrict_link subset_union_left subset_union_left hf hu hst]
          exact (first y).linked hd hp (mul_nonneg hc (cost_nn hc _ _)) (first' y) hdj.1.1 o
        · intro y
          rw [restrict_link subset_union_right subset_union_right hf hu hst]
          exact ih (rest y) (rest' y) hdj.2.2

end ReadKDeMorganInfluence.Internal

/-! ## Syntax and semantics of pieces -/

namespace ReadKDeMorganInfluence.Internal
open Finset
variable {n : ℕ}

/-- The formal hole has weight zero and occurs at most once in a piece. -/
inductive Tr (n : ℕ) where
  | hole
  | lit (i : Fin n) (pos : Bool)
  | node (op : Bool) (l r : Tr n)

namespace Tr

def leaves : Tr n → ℕ
  | .hole => 0
  | .lit _ _ => 1
  | .node _ l r => l.leaves + r.leaves

def holes : Tr n → ℕ
  | .hole => 1
  | .lit _ _ => 0
  | .node _ l r => l.holes + r.holes

def occ (i : Fin n) : Tr n → ℕ
  | .hole => 0
  | .lit j _ => if i = j then 1 else 0
  | .node _ l r => l.occ i + r.occ i

def run : Tr n → Transf n
  | .hole => fun b _ => b
  | .lit i pos => fun _ x => if pos then x i else !(x i)
  | .node op l r => fun b x => gate op (l.run b x) (r.run b x)

def fill : Tr n → Tr n → Tr n
  | .hole, u => u
  | .lit i pos, _ => .lit i pos
  | .node op l r, u => .node op (l.fill u) (r.fill u)

/-- The direction flag remembers which child was followed on a heavy path. -/
def fork (op rev : Bool) (l r : Tr n) := if rev then node op r l else node op l r

variable {A B : Tr n}

@[simp] lemma leaves_fork (op rev : Bool) (l r : Tr n) :
    (fork op rev l r).leaves = l.leaves + r.leaves := by
  cases rev <;> simp [fork, leaves, add_comm]

@[simp] lemma holes_fork (op rev : Bool) (l r : Tr n) :
    (fork op rev l r).holes = l.holes + r.holes := by
  cases rev <;> simp [fork, holes, add_comm]

@[simp] lemma occ_fork (op rev : Bool) (l r : Tr n) (i : Fin n) :
    (fork op rev l r).occ i = l.occ i + r.occ i := by
  cases rev <;> simp [fork, occ, add_comm]

lemma fork_rev (op rev : Bool) (l r : Tr n) :
    fork op rev l r = fork op (!rev) r l := by cases rev <;> rfl

lemma fill_fork (op rev : Bool) (l r u : Tr n) :
    (fork op rev l r).fill u = fork op rev (l.fill u) (r.fill u) := by cases rev <;> rfl

lemma fill_closed (h : A.holes = 0) (B : Tr n) : A.fill B = A := by
  induction A with
  | hole => simp [holes] at h
  | lit => rfl
  | node op l r ih ih' =>
    simp only [holes, Nat.add_eq_zero_iff] at h
    rw [fill, ih h.1, ih' h.2]

lemma leaves_fill (A B : Tr n) : (A.fill B).leaves = A.leaves + A.holes * B.leaves := by
  induction A <;> simp_all [leaves, holes, fill, add_mul]; omega

lemma holes_fill (A B : Tr n) : (A.fill B).holes = A.holes * B.holes := by
  induction A <;> simp_all [holes, fill, add_mul]

lemma occ_fill (A B : Tr n) (i : Fin n) : (A.fill B).occ i = A.occ i + A.holes * B.occ i := by
  induction A <;> simp_all [occ, holes, fill, add_mul]; omega

lemma run_fill (A B : Tr n) : (A.fill B).run = link .chain A.run B.run := by
  induction A with
  | hole | lit => rfl
  | node op l r ih ih' =>
    rw [fill, run, ih, ih', run]; rfl

lemma run_fixed (h : A.holes = 0) (b : Bool) : A.run b = A.run false := by
  induction A with
  | hole => simp [holes] at h
  | lit => rfl
  | node op l r ih ih' =>
    simp only [holes, Nat.add_eq_zero_iff] at h
    simp [run, ih h.1, ih' h.2]

lemma run_fork (op rev : Bool) (h : B.holes = 0) :
    (fork op rev A B).run = link (.gate op) A.run B.run := by
  funext e x
  cases rev <;> cases op <;> simp [fork, run, link, gate, run_fixed h e, Bool.and_comm, Bool.or_comm]

lemma positive (A : Tr n) : PositiveHole A.run := by
  intro x
  induction A with
  | hole => exact Bool.false_le _
  | lit => exact le_rfl
  | node op l r ih ih' =>
    have h (a b c d : Bool) (hab : a ≤ b) (hcd : c ≤ d) : gate op a c ≤ gate op b d := by
      revert hab hcd
      cases op <;> cases a <;> cases b <;> cases c <;> cases d <;> decide
    exact h _ _ _ _ ih ih'

lemma run_congr (A : Tr n) {x y : Cube n} (e : Bool)
    (h : ∀ i, 0 < A.occ i → x i = y i) : A.run e x = A.run e y := by
  induction A with
  | hole => rfl
  | lit i b => simp [run, h i (by simp [occ])]
  | node op l r ih ih' =>
    simp only [occ] at h
    simp [run, ih (fun i hi => h i (by omega)), ih' (fun i hi => h i (by omega))]

lemma prune {s t : Finset (Fin n)} (A : Tr n) (z : Cube n)
    (hs : s ⊆ t) (h : ∀ i ∈ t, 0 < A.occ i → i ∈ s) :
    restrict A.run t z = restrict A.run s z := by
  funext e x
  apply A.run_congr
  intro i hi
  by_cases ht : i ∈ t
  · simp [mix, ht, h i ht hi]
  · simp [mix, ht, show i ∉ s from fun he => ht (hs he)]

lemma sum_occ (A : Tr n) : ∑ i, A.occ i = A.leaves := by
  induction A <;> simp_all [occ, leaves, sum_add_distrib]

def ofFormula : DeMorganFormula n → Tr n
  | .lit i b => .lit i b
  | .and l r => .node true (ofFormula l) (ofFormula r)
  | .or l r => .node false (ofFormula l) (ofFormula r)

@[simp] lemma of_leaves (f : DeMorganFormula n) : (ofFormula f).leaves = f.size := by
  induction f <;> simp_all [ofFormula, leaves, DeMorganFormula.size]

@[simp] lemma of_holes (f : DeMorganFormula n) : (ofFormula f).holes = 0 := by
  induction f <;> simp_all [ofFormula, holes]

@[simp] lemma of_occ (f : DeMorganFormula n) (i : Fin n) :
    (ofFormula f).occ i = f.varOcc i := by
  induction f <;> simp_all [ofFormula, occ, DeMorganFormula.varOcc]

lemma of_run (f : DeMorganFormula n) (b : Bool) : (ofFormula f).run b = f.eval := by
  funext x
  induction f <;> simp_all [ofFormula, run, gate, DeMorganFormula.eval]

end Tr
end ReadKDeMorganInfluence.Internal

/-! ## Balanced cutting with at most four pieces -/

namespace ReadKDeMorganInfluence.Internal
open Tr
variable {n : ℕ}

/-- A bounded assembly. Its index records the precise tree reconstructed and the
number of pieces. The connector gate is free. -/
inductive Plan (B : ℕ) : Tr n → ℕ → Type where
  | atom {A : Tr n} (h : A.leaves ≤ B) (ha : A.holes ≤ 1) : Plan B A 1
  | chain {A U : Tr n} {i j : ℕ} (ha : A.holes = 1) (a : Plan B A i) (u : Plan B U j) :
      Plan B (A.fill U) (i+j)
  | forked {A U : Tr n} {i j : ℕ} (op rev : Bool) (hu : U.holes = 0)
      (a : Plan B A i) (u : Plan B U j) : Plan B (fork op rev A U) (i+j)

namespace Tr
/-- The detached subtree V is in the desired size range. If its complement
contains the previous hole, separate the two paths at their branching gate. -/
inductive Cut (N : ℕ) : Tr n → Prop where
  | one (C V : Tr n) (hc : C.holes = 1) (lo : N ≤ 3*V.leaves) (hi : 3*V.leaves ≤ 2*N) :
      Cut N (C.fill V)
  | two (A R C V : Tr n) (op rev : Bool) (ha : A.holes = 1) (hr : R.holes = 1)
      (hc : C.holes = 1) (lo : N ≤ 3*V.leaves) (hi : 3*V.leaves ≤ 2*N) :
      Cut N (A.fill (fork op rev R (C.fill V)))

variable {N : ℕ} {T U : Tr n}

lemma Cut.extend (h : Cut N T) (op rev : Bool) (hu : T.holes + U.holes ≤ 1) :
    Cut N (fork op rev T U) := by
  cases h with
  | one C V hc lo hi =>
    by_cases he : U.holes = 0
    · have h := Cut.one (fork op rev C U) V (by simp [hc, he]) lo hi
      rwa [fill_fork, fill_closed he] at h
    · rw [fork_rev]
      exact Cut.two hole U C V op (!rev) rfl (by omega) hc lo hi
  | two A R C V o r ha hr hc lo hi =>
    simp only [holes_fill, holes_fork, ha, hr, hc, one_mul] at hu
    have he : U.holes = 0 := by omega
    have h := Cut.two (fork op rev A U) R C V o r (by simp [ha, he]) hr hc lo hi
    rwa [fill_fork, fill_closed he] at h

lemma find_cut (hN : 2 ≤ N) (hT : N ≤ 3*T.leaves) (ht : T.holes ≤ 1) : Cut N T := by
  induction T with
  | hole => simp [leaves] at hT; omega
  | lit i b => exact Cut.one hole (.lit i b) rfl hT (by simp [leaves]; omega)
  | node op l r ih ih' =>
    simp only [holes] at ht
    by_cases h : N ≤ 3*l.leaves
    · exact (ih h (by omega)).extend op false ht
    by_cases h' : N ≤ 3*r.leaves
    · exact (ih' h' (by omega)).extend (U := l) op true (by omega)
    exact Cut.one hole (.node op l r) rfl hT (by rw [leaves]; omega)

lemma cut_plan {B : ℕ} (ht : T.holes ≤ 1) (h : Cut N T) (he : T.leaves = N)
    (hb : 2*N/3 ≤ B) : ∃ m ≤ 4, Nonempty (Plan B T m) := by
  cases h with
  | one C V hc lo hi =>
    simp only [holes_fill, leaves_fill, hc, one_mul] at ht he
    exact ⟨2, by decide, ⟨.chain hc (.atom (by omega) hc.le) (.atom (by omega) ht)⟩⟩
  | two A R C V op rev ha hr hc lo hi =>
    simp only [holes_fill, holes_fork, leaves_fill, leaves_fork, ha, hr, hc, one_mul] at ht he
    have hv : V.holes = 0 := by omega
    have hcv : (C.fill V).holes = 0 := by rw [holes_fill, hv, mul_zero]
    exact ⟨4, by decide, ⟨.chain ha (.atom (by omega) ha.le)
      (.forked op rev hcv (.atom (by omega) hr.le)
        (.chain hc (.atom (by omega) hc.le) (.atom (by omega) (by omega))))⟩⟩

lemma balanced (T : Tr n) (ht : T.holes ≤ 1) {H : ℕ}
    (hsize : (T.leaves : ℝ) ≤ (3/2:ℝ)^(H+1)) :
    ∃ B : ℕ, (B:ℝ) ≤ (3/2:ℝ)^H ∧ ∃ m ≤ 4, Nonempty (Plan B T m) := by
  by_cases h1 : T.leaves ≤ 1
  · exact ⟨1, by simpa using one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3/2) (n := H),
      1, by decide, ⟨.atom h1 ht⟩⟩
  have h := find_cut (N := T.leaves) (T := T) (by omega) (by omega) ht
  refine ⟨2*T.leaves/3, ?_, cut_plan ht h rfl le_rfl⟩
  have h' : (↑(2*T.leaves/3 : ℕ) : ℝ) * 3 ≤ 2*T.leaves := by
    exact_mod_cast Nat.div_mul_le_self (2*T.leaves) 3
  rw [pow_succ] at hsize
  linarith

end Tr

namespace Plan

variable {B m : ℕ} {T : Tr n}

/-- Maximum number of occurrences in any one piece at this cut. -/
def peak : {T : Tr n} → {m : ℕ} → Plan B T m → Fin n → ℕ
  | A, _, .atom _ _, i => A.occ i
  | _, _, .chain _ a u, i | _, _, .forked _ _ _ a u, i => max (a.peak i) (u.peak i)

lemma peak_le (P : Plan B T m) (i : Fin n) : P.peak i ≤ T.occ i := by
  induction P with
  | atom => exact le_rfl
  | chain ha a u ih ih' => simp only [peak, occ_fill, ha, one_mul]; omega
  | forked op rev hu a u ih ih' => simp only [peak, occ_fork]; omega

end Plan
end ReadKDeMorganInfluence.Internal

/-! ## Independence of the remaining coordinates -/

namespace ReadKDeMorganInfluence.Internal
open Finset Tr
variable {n d k H B m : ℕ} {C : ℝ} {p : Fin n → ℝ}
  {s t : Finset (Fin n)} {F U : Transf n} {T A D : Tr n}

lemma restrict_link_same (F U : Transf n) (s : Finset (Fin n)) (z : Cube n) (o : Link) :
    restrict (link o F U) s z = link o (restrict F s z) (restrict U s z) := by
  cases o <;> rfl

/-- If the maximal multiplicity is retained, all copies of a coordinate follow
one branch. Different branches therefore have disjoint active coordinates. -/
lemma separate {i j : ℕ} (a : Plan B A i) (u : Plan B D j)
    (h : ∀ l ∈ s, A.occ l + D.occ l ≤ k+1 ∧ k+1 ≤ max (a.peak l) (u.peak l)) :
    ∃ r t : Finset (Fin n), r ∪ t = s ∧ Disjoint r t ∧
      (∀ l ∈ r, A.occ l ≤ k+1 ∧ k+1 ≤ a.peak l) ∧
      (∀ l ∈ t, D.occ l ≤ k+1 ∧ k+1 ≤ u.peak l) ∧
      (∀ l ∈ s, 0 < A.occ l → l ∈ r) ∧ (∀ l ∈ s, 0 < D.occ l → l ∈ t) := by
  let r := s.filter fun l => 0 < A.occ l
  let t := s.filter fun l => 0 < D.occ l
  have aux (l) (hl : l ∈ s) := And.intro (h l hl) (And.intro (a.peak_le l) (u.peak_le l))
  refine ⟨r,t,?_,?_,?_,?_,?_,?_⟩
  · ext l
    simp only [r, t, mem_union, mem_filter]
    by_cases hl : l ∈ s
    · have := aux l hl
      simp [hl]; omega
    · simp [hl]
  · apply disjoint_left.mpr
    intro l hl hl'
    have ⟨hl, h1⟩ := mem_filter.mp hl
    have h2 := (mem_filter.mp hl').2
    have := aux l hl
    omega
  · intro l hl
    have ⟨hl, h1⟩ := mem_filter.mp hl
    have := aux l hl
    omega
  · intro l hl
    have ⟨hl, h1⟩ := mem_filter.mp hl
    have := aux l hl
    omega
  · exact fun _ hl h1 => mem_filter.mpr ⟨hl,h1⟩
  · exact fun _ hl h1 => mem_filter.mpr ⟨hl,h1⟩

def Next (d : ℕ) (p : Fin n → ℝ) (C : ℝ) (k H : ℕ)
    (T : Tr n) (s : Finset (Fin n)) (z : Cube n) :=
  Schedule d p C k H (restrict T.run s z) s

lemma next_link {i j : ℕ} (hd : Large d) (hp : Law p) (hc : 0 ≤ C)
    (a : Plan B A i) (u : Plan B D j) (o : Link) (z : Cube n)
    (ha : ∀ r, (∀ l ∈ r, A.occ l ≤ k+1 ∧ k+1 ≤ a.peak l) → Next d p C k H A r z)
    (hu : ∀ t, (∀ l ∈ t, D.occ l ≤ k+1 ∧ k+1 ≤ u.peak l) → Next d p C k H D t z)
    (h : ∀ l ∈ s, A.occ l + D.occ l ≤ k+1 ∧ k+1 ≤ max (a.peak l) (u.peak l)) :
    Schedule d p C k H (restrict (link o A.run D.run) s z) s := by
  obtain ⟨r,t,he,hrt,hr,ht,h1,h2⟩ := separate a u h
  have h3 := Schedule.linked hd hp hc (ha r hr) (hu t ht) hrt o
  rw [he] at h3
  rw [restrict_link_same, A.prune z (he ▸ subset_union_left : r ⊆ s) h1,
    D.prune z (he ▸ subset_union_right : t ⊆ s) h2]
  exact h3

lemma Plan.remaining (P : Plan B T m) (hd : Large d) (hp : Law p) (hc : 0 ≤ C) (z : Cube n)
    (ih : ∀ (A : Tr n), A.leaves ≤ B → A.holes ≤ 1 → ∀ r, (∀ l ∈ r, A.occ l ≤ k+1) →
      Next d p C k H A r z)
    (h : ∀ i ∈ s, T.occ i ≤ k+1 ∧ k+1 ≤ P.peak i) : Next d p C k H T s z := by
  induction P generalizing s with
  | atom hs ht => exact ih _ hs ht s (fun l hl => (h l hl).1)
  | chain ha a u h1 h2 =>
    simp only [Tr.occ_fill, ha, one_mul, Plan.peak] at h
    rw [Next, run_fill]
    exact next_link hd hp hc a u .chain z (fun _ => h1) (fun _ => h2) h
  | forked op rev hu a u h1 h2 =>
    simp only [Tr.occ_fork, Plan.peak] at h
    rw [Next, run_fork op rev hu]
    exact next_link hd hp hc a u (.gate op) z (fun _ => h1) (fun _ => h2) h

end ReadKDeMorganInfluence.Internal

/-! ## A bound for coordinates separated at a cut -/

namespace ReadKDeMorganInfluence.Internal
open Finset Tr
variable {n d B m k H : ℕ} {p : Fin n → ℝ} {s : Finset (Fin n)}
  {F U : Transf n} {T : Tr n} {K : ℝ}

def changeBit (F : Transf n) (i : Fin n) (x : Cube n) : ℝ :=
  max (pivot (F false) i x) (pivot (F true) i x)

def envelope (p : Fin n → ℝ) (F : Transf n) (x : Cube n) :=
  ∑ i, rate p i x * changeBit F i x

lemma change_nn (F : Transf n) (i : Fin n) (x : Cube n) : 0 ≤ changeBit F i x :=
  le_max_of_le_left (pivot_nn _ _ _)

lemma envelope_nn (hp : Law p) (F : Transf n) (x : Cube n) : 0 ≤ envelope p F x :=
  sum_nonneg fun i _ => mul_nonneg (rate_nn hp i x) (change_nn F i x)

lemma pivot_le_change (F : Transf n) (i : Fin n) (x : Cube n) (b : Bool) :
    pivot (F b) i x ≤ changeBit F i x := by
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma W_le_envelope (hp : Law p) (F : Transf n) (x : Cube n) (b : Bool) :
    W p (F b) x ≤ envelope p F x :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pivot_le_change _ _ _ _) (rate_nn hp i x)

lemma envelope_le (hp : Law p) (F : Transf n) (x : Cube n) :
    envelope p F x ≤ W p (F false) x + W p (F true) x := by
  unfold W
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (pivot_nn _ _ _))
    (le_add_of_nonneg_left (pivot_nn _ _ _))) (rate_nn hp _ _)

lemma change_eq {i : Fin n} {x : Cube n} (h : changeBit F i x < 1) (b : Bool) :
    F b (Function.update x i false) = F b (Function.update x i true) := by
  have h1 := (pivot_le_change F i x b).trans_lt h
  by_contra he
  simp [pivot, he] at h1

lemma change_link (F U : Transf n) (o : Link) (i : Fin n) (x : Cube n) :
    changeBit (link o F U) i x ≤ changeBit F i x + changeBit U i x := by
  by_cases h : 1 ≤ changeBit F i x + changeBit U i x
  · apply le_trans _ h
    unfold changeBit pivot
    split_ifs <;> norm_num
  have hF : changeBit F i x < 1 := by linarith [change_nn U i x]
  have hU : changeBit U i x < 1 := by linarith [change_nn F i x]
  have e (b : Bool) : link o F U b (Function.update x i false) =
      link o F U b (Function.update x i true) := by
    cases o <;> simp [link, plug, change_eq hU, change_eq hF]
  have h0 := add_nonneg (change_nn F i x) (change_nn U i x)
  simpa [changeBit, pivot, e] using h0

lemma envelope_link (hp : Law p) (F U : Transf n) (o : Link) (x : Cube n) :
    envelope p (link o F U) x ≤ envelope p F x + envelope p U x := by
  unfold envelope
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (change_link _ _ _ _ _) (rate_nn hp _ _)

lemma envelope_atom (hp : Law p) (hk : 0 ≤ K) (h : ∀ b, Scaled d p (F b) K) :
    Moments d p (envelope p F) (2*K) 1 := by
  have h1 (b : Bool) : Moments d p (W p (F b)) K 1 :=
    Moments.enlarge (h b) hk le_rfl (pot_nn (mean_unit hp _)) (pot_le (mean_unit hp _))
  have ha := Moments.add hp (W_nn hp _) (W_nn hp _) hk hk zero_le_one (h1 false) (h1 true)
  exact ha.mono hp (envelope_nn hp F) (envelope_le hp F) (by positivity)
    (by rw [two_mul]) zero_le_one le_rfl

lemma envelope_join {i j : ℕ} (hp : Law p) (hk : 0 ≤ K)
    (h1 : Moments d p (envelope p F) (i*2*K) 1)
    (h2 : Moments d p (envelope p U) (j*2*K) 1) (o : Link) :
    Moments d p (envelope p (link o F U)) (((i+j : ℕ):ℝ)*2*K) 1 := by
  have ha := Moments.add hp (envelope_nn hp F) (envelope_nn hp U) (by positivity)
    (by positivity) zero_le_one h1 h2
  apply ha.mono hp (envelope_nn hp _) (envelope_link hp _ _ _) (by positivity)
    _ zero_le_one le_rfl
  rw [Nat.cast_add, add_mul, add_mul]

/-- A change somewhere in a network is charged to a change of a fixed-input
version of a piece. The pieces here may share arbitrary variables. -/
lemma Plan.raw (P : Plan B T m) (hp : Law p) (hk : 0 ≤ K) (z : Cube n)
    (ih : ∀ A : Tr n, A.leaves ≤ B → A.holes ≤ 1 → (∀ l ∈ s, A.occ l ≤ k) →
      ∀ b, Scaled d p (restrict A.run s z b) K)
    (h : ∀ i ∈ s, P.peak i ≤ k) :
    Moments d p (envelope p (restrict T.run s z)) ((m:ℝ)*2*K) 1 := by
  induction P with
  | atom h1 h2 =>
    rw [Nat.cast_one, one_mul]
    exact envelope_atom hp hk (ih _ h1 h2 h)
  | chain ha a u h1 h2 =>
    rw [run_fill, restrict_link_same]
    exact envelope_join hp hk (h1 fun i hi => (max_le_iff.mp (h i hi)).1)
      (h2 fun i hi => (max_le_iff.mp (h i hi)).2) .chain
  | forked op rev hu a u h1 h2 =>
    rw [run_fork op rev hu, restrict_link_same]
    exact envelope_join hp hk (h1 fun i hi => (max_le_iff.mp (h i hi)).1)
      (h2 fun i hi => (max_le_iff.mp (h i hi)).2) (.gate op)

def constant (d : ℕ) : ℝ := 8 * overhead d / tax

lemma constant_pos (d : ℕ) : 0 < constant d :=
  div_pos (mul_pos (by norm_num) (overhead_pos d)) tax_pos

lemma constant_bound (d : ℕ) : 1 ≤ constant d := by
  have he : 1 ≤ (4:ℝ)^(d+2) := one_le_pow₀ (by norm_num)
  rw [constant, le_div_iff₀ tax_pos, overhead]
  linarith [tax_le]

lemma tax_constant (d : ℕ) : tax * constant d = 8 * overhead d :=
  mul_div_cancel₀ _ tax_pos.ne'

lemma positive_restrict (A : Tr n) (s : Finset (Fin n)) (z : Cube n) :
    PositiveHole (restrict A.run s z) := fun _ => A.positive _

lemma Plan.separated (P : Plan B T m) (hd : Large d) (hp : Law p) (hm : m ≤ 4)
    (hk : 0 ≤ K) (z : Cube n)
    (ih : ∀ A : Tr n, A.leaves ≤ B → A.holes ≤ 1 → (∀ l ∈ s, A.occ l ≤ k) →
      ∀ b, Scaled d p (restrict A.run s z b) (K*(s.card:ℝ)^betaStar))
    (h : ∀ i ∈ s, P.peak i ≤ k) :
    Pass d p (constant d * K) (restrict T.run s z) s := by
  have hc := constant_pos d
  have hK : 0 ≤ K*(s.card:ℝ)^betaStar := by positivity
  have h1 := P.raw hp hK z ih h
  apply pass_piece hd hp (by positivity) (limited_restrict _ _ _) (positive_restrict T s z)
  intro b
  have h2 := h1.mono hp (W_nn hp (restrict T.run s z b)) (fun x => W_le_envelope hp _ x b)
    (by positivity) le_rfl zero_le_one le_rfl
  have ho := overhead_pos d
  have h3 := recover hp (by positivity) h2
  apply h3.enlarge (by positivity) _ (pot_nn (mean_unit hp _)) le_rfl
  have hm' : (m:ℝ) ≤ 4 := by exact_mod_cast hm
  calc
    _ ≤ overhead d * ((4:ℝ)*2*(K*(s.card:ℝ)^betaStar)) := by gcongr
    _ = _ := by rw [← mul_assoc, ← mul_assoc tax, ← mul_assoc tax, tax_constant]; ring

end ReadKDeMorganInfluence.Internal

/-! ## Induction on read count and remaining depth -/

namespace ReadKDeMorganInfluence.Internal
open Finset Real Tr
variable {n d k H : ℕ} {p : Fin n → ℝ} {s : Finset (Fin n)} {T : Tr n}

lemma inactive (T : Tr n) (s : Finset (Fin n)) (z : Cube n) (b : Bool) (i : Fin n)
    (hi : i ∈ s → T.occ i = 0) (x : Cube n) : pivot (restrict T.run s z b) i x = 0 := by
  have h : restrict T.run s z b (Function.update x i false) =
      restrict T.run s z b (Function.update x i true) := by
    apply T.run_congr
    intro j hj
    by_cases he : j = i
    · subst j
      have h' : i ∉ s := fun hs => hj.ne' (hi hs)
      simp [mix, h']
    · simp [mix, he]
  simp [pivot, h]

lemma no_reads (T : Tr n) (s : Finset (Fin n)) (z : Cube n) (b : Bool)
    (h : ∀ i ∈ s, T.occ i ≤ 0) : W p (restrict T.run s z b) = fun _ => 0 := by
  funext x
  apply sum_eq_zero
  intro i _
  rw [inactive T s z b i (fun hi => Nat.eq_zero_of_le_zero (h i hi)), mul_zero]

lemma W_le_size (hp : Law p) (T : Tr n) (s : Finset (Fin n)) (z : Cube n) (b : Bool)
    (x : Cube n) : W p (restrict T.run s z b) x ≤ T.leaves := by
  rw [← T.sum_occ, Nat.cast_sum]
  apply sum_le_sum
  intro i _
  by_cases h : T.occ i = 0
  · rw [inactive T s z b i (fun _ => h), mul_zero, h]; simp
  have h1 : 1 ≤ (T.occ i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hr : rate p i x ≤ 1 := by
    unfold rate
    split
    · exact (unit_compl (hp i)).2
    · exact (hp i).2
  exact (mul_le_of_le_one_right (rate_nn hp i x)
    (show pivot _ i x ≤ 1 by unfold pivot; split <;> norm_num)).trans (hr.trans h1)

lemma bounded_mom {K : ℝ} {F : Cube n → ℝ} (hp : Law p) (hk : 0 ≤ K)
    (hF : ∀ x, 0 ≤ F x) (h : ∀ x, F x ≤ K) : Moments d p F K 1 := by
  intro j hj
  have h1 : 1 ≤ fact d j :=
    one_le_pow₀ (by exact_mod_cast Nat.factorial_pos j)
  calc
    _ ≤ avg p (fun _ => K^j) := avg_mono hp (fun x => pow_le_pow_left₀ (hF x) (h x) j)
    _ = K^j := avg_const _ _
    _ ≤ _ := by rw [mul_one]; exact le_mul_of_one_le_left (pow_nonneg hk j) h1

lemma bottom (hd : Large d) (hp : Law p) (k : ℕ) (T : Tr n) (hs : T.leaves ≤ 1)
    (s : Finset (Fin n)) (z : Cube n) :
    Pass d p (cost (constant d) (k+1) 0) (restrict T.run s z) s := by
  have hc := constant_pos d
  apply pass_piece hd hp (cost_nn hc.le _ _) (limited_restrict _ _ _) (positive_restrict T s z)
  intro b
  have hw (x : Cube n) : W p (restrict T.run s z b) x ≤ (s.card : ℝ)^betaStar := by
    by_cases e : s = ∅
    · rw [no_reads T s z b (by simp [e])]
      positivity
    have h1 : 1 ≤ (s.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    exact (W_le_size hp T s z b x).trans
      ((show (T.leaves:ℝ) ≤ 1 by exact_mod_cast hs).trans (one_le_rpow h1 beta_pos.le))
  have h1 := recover (d := d) hp (by positivity : 0 ≤ (s.card:ℝ)^betaStar)
    (bounded_mom hp (by positivity) (W_nn hp _) hw)
  have ho := overhead_pos d
  apply h1.enlarge (by positivity) _ (pot_nn (mean_unit hp _)) le_rfl
  rw [cost, G_base, Nat.cast_one, one_rpow, mul_one, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h2 := mul_le_mul_of_nonneg_left
    (le_self_pow₀ (constant_bound d) (show k+1 ≠ 0 by omega)) tax_pos.le
  rw [tax_constant] at h2
  linarith

def Claim (d : ℕ) (p : Fin n → ℝ) (k : ℕ) :=
  ∀ (H : ℕ) (T : Tr n), (T.leaves:ℝ) ≤ (3/2:ℝ)^H → T.holes ≤ 1 →
    ∀ (s : Finset (Fin n)), (∀ i ∈ s, T.occ i ≤ k) →
      ∀ z b, Scaled d p (restrict T.run s z b) (cost (constant d) k H * (s.card:ℝ)^betaStar)

lemma build_schedule (hd : Large d) (hp : Law p) (ihk : Claim d p k)
    (H : ℕ) (T : Tr n) (hs : (T.leaves:ℝ) ≤ (3/2:ℝ)^H) (ht : T.holes ≤ 1)
    (s : Finset (Fin n)) (h : ∀ i ∈ s, T.occ i ≤ k+1) (z : Cube n) :
    Next d p (constant d) k H T s z := by
  induction H generalizing T s z with
  | zero =>
    rw [pow_zero] at hs
    exact Schedule.base (bottom hd hp k T (by exact_mod_cast hs) s z)
  | succ H ih =>
    obtain ⟨B, hB, m, hm, ⟨P⟩⟩ := T.balanced ht hs
    let e := s.filter (fun i => P.peak i ≤ k)
    let r := s \ e
    have he : e ⊆ s := filter_subset _ _
    have hr : r ⊆ s := sdiff_subset
    have her : e ∪ r = s := union_sdiff_of_subset he
    have he' (i) (hi : i ∈ e) : P.peak i ≤ k := (mem_filter.mp hi).2
    have hr' (i) (hi : i ∈ r) : T.occ i ≤ k+1 ∧ k+1 ≤ P.peak i := by
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      exact ⟨h i hi, Nat.lt_of_not_ge (fun h' => hn (mem_filter.mpr ⟨hi,h'⟩))⟩
    have hs' (A : Tr n) (ha : A.leaves ≤ B) : (A.leaves:ℝ) ≤ (3/2:ℝ)^H :=
      (Nat.cast_le.mpr ha).trans hB
    have hf (y : Cube n) : Pass d p (constant d * cost (constant d) k H)
        (restrict (restrict T.run s z) e y) e := by
      rw [restrict_sub _ _ _ he]
      apply P.separated hd hp hm (cost_nn (constant_pos d).le _ _) _ _ he'
      exact fun A ha ht' h' => ihk H A (hs' A ha) ht' e h' _
    have hg (y : Cube n) : Schedule d p (constant d) k H (restrict (restrict T.run s z) r y) r := by
      rw [restrict_sub _ _ _ hr]
      apply P.remaining hd hp (constant_pos d).le _ _ hr'
      exact fun A ha ht' r' h' => ih A (hs' A ha) ht' r' h' _
    have hu : Limited (e ∪ r) (restrict T.run s z) := by
      rw [her]
      exact limited_restrict _ _ _
    have hstep := Schedule.step hu (show Disjoint e r from disjoint_sdiff) hf hg
    rw [her] at hstep
    exact hstep

lemma all_reads (hd : Large d) (hp : Law p) (k : ℕ) : Claim d p k := by
  induction k with
  | zero =>
    intro H T _ _ s h z b j hj
    rw [mom, no_reads T s z b h]
    simp only [zero_pow hj.ne', avg_const]
    exact mul_nonneg (mul_nonneg (fact_pos _ _).le
      (pow_nonneg (mul_nonneg (cost_nn (constant_pos _).le _ _) (by positivity)) _))
      (pot_nn (mean_unit hp _))
  | succ k ih =>
    intro H T hs ht s h z b
    exact Schedule.bound hp (constant_pos d).le (build_schedule hd hp ih H T hs ht s h z) b

end ReadKDeMorganInfluence.Internal

/-! ## Applying the bound to the original formula -/

namespace ReadKDeMorganInfluence
namespace Internal
open Finset Real
variable {n : ℕ}

lemma size_pos (f : DeMorganFormula n) : 0 < f.size := by
  induction f <;> simp only [DeMorganFormula.size] <;> omega

lemma height_suffices (f : DeMorganFormula n) :
    (f.size:ℝ) ≤ (3/2:ℝ)^⌈logb (3/2) f.size⌉₊ := by
  have hf : (0:ℝ) < f.size := by exact_mod_cast size_pos f
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3/2)
    (Nat.le_ceil (logb (3/2) (f.size:ℝ)))
  rwa [rpow_logb (by norm_num) (by norm_num) hf, rpow_natCast] at h

lemma root_bound {d : ℕ} (hd : Large d) (k : ℕ) (f : DeMorganFormula n)
    {p : Fin n → ℝ} (hp : Law p) (hf : f.readCount ≤ k) :
    totalInfluence p f ≤ cost (constant d) k ⌈logb (3/2) (f.size:ℝ)⌉₊ *
      (f.size:ℝ)^betaStar := by
  let T := Tr.ofFormula f
  let s := univ.filter fun i => 0 < T.occ i
  let H := ⌈logb (3/2) (f.size:ℝ)⌉₊
  have hT : T.leaves = f.size := Tr.of_leaves f
  have hcard : s.card ≤ f.size := by
    calc
      _ = ∑ _i ∈ s, 1 := by simp
      _ ≤ ∑ i ∈ s, T.occ i := sum_le_sum fun i hi => (mem_filter.mp hi).2
      _ ≤ ∑ i, T.occ i := sum_le_sum_of_subset (subset_univ s)
      _ = _ := T.sum_occ.trans hT
  have hocc : ∀ i ∈ s, T.occ i ≤ k := by
    intro i _
    rw [Tr.of_occ]
    exact Finset.sup_le_iff.mp hf i (mem_univ i)
  let z : Cube n := fun _ => false
  have he : restrict T.run s z = T.run := by
    rw [← T.prune z (subset_univ s) (fun i hi h => mem_filter.mpr ⟨hi,h⟩), restrict_all]
  have h1 := all_reads hd hp k H T (by rw [hT]; exact height_suffices f)
    (by simp [T]) s hocc z false
  rw [he, Tr.of_run] at h1
  have hc := cost_nn (constant_pos d).le k H
  rw [total_eq]
  apply (Moments.to_influence hp (mul_nonneg hc (rpow_nonneg (Nat.cast_nonneg s.card) _)) h1).trans
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard) beta_pos.le) hc

end Internal
open Internal

/-! ## The four challenge theorems -/

theorem read_k_totalInfluence_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (f : DeMorganFormula n) (p : Fin n → ℝ),
      1 ≤ k → (∀ i, 0 ≤ p i ∧ p i ≤ 1) → f.readCount ≤ k →
      totalInfluence p f ≤ C ^ k *
        (((∑ i ∈ Finset.range k, (Nat.ceil (Real.logb (3 / 2 : ℝ)
          (f.size : ℝ))).choose i : ℕ) : ℝ) ^ (1 - betaStar)) *
        ((f.size : ℝ) ^ betaStar) := by
  obtain ⟨d, hd⟩ := large_exists
  refine ⟨constant d, constant_pos d, ?_⟩
  intro k n f p _ hp hf
  exact root_bound hd k f hp hf

open Finset DeMorganFormula

theorem valiant_read_one_exact_lower :
    ∀ t : ℕ, ∃ (n : ℕ) (f : DeMorganFormula n) (p : Fin n → ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ f.readCount ≤ 1 ∧ f.size = 4 ^ t ∧
      totalInfluence p f = (1 / phi) * (1 - 1 / phi) * ((f.size : ℝ) ^ betaStar) := by
  intro t
  obtain ⟨a, ha⟩ := val_tree (2 * t) (univ : Finset (Fin (4 ^ t))) (by simp [pow_four])
  refine ⟨_, a, fun _ => bias, fun _ => bias_mem, ?_, by simpa using ha.1, ?_⟩
  · exact Finset.sup_le_iff.mpr fun i _ => by simp [ha.2.1]
  · rw [total_eq, ha.2.2.2, ha.1]
    rfl

theorem valiant_read_two_exact_lower :
    ∀ t : ℕ, ∃ (n : ℕ) (f : DeMorganFormula n) (p : Fin n → ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ f.readCount = 2 ∧ f.size = 4 * 4 ^ t ∧
      totalInfluence p f = 2 * (1 / phi) * (1 - 1 / phi) *
        (((f.size : ℝ) / 4) ^ betaStar) := by
  intro t
  obtain ⟨u, v, huv, he, hu, hv⟩ :=
    split_set (univ : Finset (Fin (2 * 4 ^ t))) (4 ^ t) (by simp)
  obtain ⟨a, ha⟩ := val_tree (2 * t) u (hu.trans (pow_four t))
  obtain ⟨b, hb⟩ := val_tree (2 * t) v (hv.trans (pow_four t))
  have hsize : (xorTree a b).size = 4 * 4 ^ t := by
    simp only [xorTree, size, dual_size, ha.1, hb.1, hu, hv]
    ring
  have hocc (i : Fin (2 * 4 ^ t)) : (xorTree a b).varOcc i = 2 := by
    simp only [xorTree, varOcc, dual_occ, ha.2.1, hb.2.1]
    by_cases hi : i ∈ u
    · simp [hi, disjoint_left.mp huv hi]
    · have : i ∈ v := (mem_union.mp (he.symm ▸ mem_univ i : i ∈ u ∪ v)).resolve_left hi
      simp [hi, this]
  refine ⟨_, xorTree a b, fun _ => bias, fun _ => bias_mem, ?_, hsize, ?_⟩
  · refine le_antisymm (Finset.sup_le_iff.mpr fun i _ => (hocc i).le) ?_
    let i : Fin (2 * 4 ^ t) := ⟨0, by positivity⟩
    exact (hocc i).ge.trans (Finset.le_sup (f := fun j => (xorTree a b).varOcc j) (mem_univ i))
  · rw [total_eq, xor_eval, inf_xor _ huv ha.uses hb.uses, ha.2.2.2, hb.2.2.2, hu, hv,
      hsize, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
    unfold bias
    ring

theorem sublogarithmic_read_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ S0 : ℕ,
      ∀ (k n : ℕ) (f : DeMorganFormula n) (p : Fin n → ℝ),
      1 ≤ k → S0 ≤ f.size → (k : ℝ) ≤ c * Real.logb 2 (f.size : ℝ) →
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) → f.readCount ≤ k →
      totalInfluence p f ≤ (f.size : ℝ) ^ (betaStar + ε) := by
  intro ε he
  obtain ⟨C, hC, hu⟩ := read_k_totalInfluence_upper
  obtain ⟨c, hc, hg⟩ := growth hC he
  refine ⟨c, hc, 2, ?_⟩
  intro k n f p hk hS hks hp hf
  have hS' : 2 ≤ (f.size : ℝ) := by exact_mod_cast hS
  apply (hu k n f p hk hp hf).trans
  rw [add_comm betaStar, Real.rpow_add (by linarith : 0 < (f.size : ℝ))]
  exact mul_le_mul_of_nonneg_right (hg k f.size hk hS' hks) (by positivity)

end ReadKDeMorganInfluence
