module
public import RhoFloor.Frontier.Track111Paths

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

theorem hierarchy_time {J G m e p K : ℕ} (T : Fin J → ℕ) (price : ℕ)
    (calls : ∀ i, T i ≤ price) (envelope : G+J*price ≤ 2^(e+p))
    (gap : e+p ≤ m-Nat.clog 2 m+K) :
    G + ∑ i, T i ≤ 2^K*2^(m-Nat.clog 2 m) := by
  have a := sum_le_sum (s := univ) fun i _ => calls i
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at a
  rw [mul_comm,← pow_add]
  exact (Nat.add_le_add_left a _).trans (envelope.trans (Nat.pow_le_pow_right (by decide) gap))

theorem pair_margin : 10000019 * 524287 < 10000000 * 524288 := by decide

theorem short_mismatch {b M m d : ℕ} (large : 4 < m) (pad : m ≤ d)
    (width : M = 2^d) (bits : M ≤ 4*b) : 2^m < m*b := by
  have p : 0 < M := width ▸ by positivity
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) pad
  rw [← width] at h
  exact h.trans_lt (bits.trans_lt (Nat.mul_lt_mul_of_pos_right large (by omega)))

/-- The checker theorem supplies arbitrarily late YES lengths with no
accepted guess. Only honest fillings on the scheduled lengths are used. -/
theorem direct_list_transfer {Y : Type} (schedule inverse : ℕ → ℕ)
    (decode : Function.LeftInverse inverse schedule) (yes : ℕ → Prop)
    (list : ℕ → Set Y) (easy : ℕ → Set Y) (accepted : ℕ → Y → Prop)
    (honest : ∀ m, yes m → ∃ y ∈ list (schedule m), y ∈ easy (schedule m) → accepted m y)
    (hierarchy : ∀ k, ∃ m ≥ k, yes m ∧ ∀ y, ¬accepted m y) :
    ∀ n, ∃ m, n ≤ schedule m ∧ yes m ∧ ∃ y ∈ list (schedule m), y ∉ easy (schedule m) := by
  intro n
  obtain ⟨m,h,hy,hno⟩ := hierarchy ((range n).sup inverse + 1)
  obtain ⟨y,hlist,hac⟩ := honest _ hy
  refine ⟨m,?_,hy,y,hlist,fun he => hno _ (hac he)⟩
  by_contra! small
  have b : inverse (schedule m) ≤ (range n).sup inverse := le_sup (mem_range.mpr small)
  rw [decode] at b
  omega

theorem chunk_product (c q loss : ℕ → ℕ) {b : ℕ} (root : c 0 = 2^b)
    (step : ∀ i, c (i+1)*2^(q i) ≤ c i * 2^(loss i)) (n : ℕ) :
    c n * 2^(∑ i ∈ range n, q i) ≤ 2^(b + ∑ i ∈ range n, loss i) := by
  induction n with
  | zero => simp [root]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,← add_assoc,pow_add,pow_add,mul_comm (2 ^ ∑ i ∈ range n, q i),
      ← mul_assoc]
    apply (Nat.mul_le_mul_right _ (step n)).trans
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ ih

theorem chunk_zero (c q loss : ℕ → ℕ) {b n M : ℕ} (root : c 0 = 2^b)
    (step : ∀ i, c (i+1)*2^(q i) ≤ c i * 2^(loss i))
    (length : ∑ i ∈ range n, q i = M) (slack : ∑ i ∈ range n, loss i < M-b) :
    c n = 0 := by
  have h := chunk_product c q loss root step n
  rw [length] at h
  by_contra! pos
  have e := (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero pos)).trans h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
  omega

theorem sharp_path (b M : ℕ) (h : b ≤ M) :
    let c := fun i => 2^(b-i)
    c 0 = 2^b ∧ c M = 1 ∧
    (∀ i, c (i+1)*2 = c i * 2^(if i < b then 0 else 1)) ∧
    (∑ i ∈ range M, if i < b then 0 else 1) = M-b := by
  refine ⟨by simp,by simp [Nat.sub_eq_zero_of_le h],?_,?_⟩
  · intro i
    by_cases e : i < b
    · rw [ite_eq_left e,← pow_succ,show b-(i+1)+1 = b-i by omega,pow_zero,mul_one]
    simp [e,Nat.sub_eq_zero_of_le (show b ≤ i by omega),
      Nat.sub_eq_zero_of_le (show b ≤ i+1 by omega)]
  induction M, h using Nat.le_induction with
  | base => exact (sum_eq_zero (fun i hi => ite_eq_left (mem_range.mp hi))).trans (Nat.sub_self _).symm
  | succ M h ih => rw [sum_range_succ,ih,ite_eq_right (not_lt.mpr h)]; omega

theorem additive_split {x y a b ε τ : ℝ}
    (lo : x-a ≤ ε*(x+y)+τ) (hi : b-y ≤ ε*(x+y)+τ) (pick : a ≤ b) :
    x ≤ (1/2+ε)*(x+y)+τ := by linarith

theorem relative_split {x y a b ξ : ℝ}
    (lo : (1-ξ)*x ≤ a) (hi : b ≤ (1+ξ)*y) (pick : a ≤ b) :
    x ≤ (1+ξ)/2*(x+y) := by linarith

theorem recurrence (c : ℕ → ℕ) {r τ : ℝ} {b : ℕ} (root : c 0 = 2^b)
    (r0 : 0 ≤ r) (r1 : r < 1) (step : ∀ i, (c (i+1):ℝ) ≤ r*c i+τ) (M : ℕ) :
    (c M:ℝ) ≤ 2^b*r^M+τ*(1-r^M)/(1-r) := by
  induction M with
  | zero => simp [root]
  | succ n ih =>
    apply (step n).trans
    apply (add_le_add_left (mul_le_mul_of_nonneg_left ih r0) τ).trans
    apply le_of_eq
    have : 0 < 1-r := by linarith
    rw [pow_succ]
    field_simp
    ring

theorem scalar_stop (c : ℕ → ℕ) {r τ : ℝ} {b M : ℕ} (root : c 0 = 2^b)
    (r0 : 0 ≤ r) (r1 : r < 1) (step : ∀ i, (c (i+1):ℝ) ≤ r*c i+τ)
    (limit : (2:ℝ)^b*r^M+τ*(1-r^M)/(1-r) < 1) : c M = 0 := by
  have e := (recurrence c root r0 r1 step M).trans_lt limit
  have : c M < 1 := by exact_mod_cast e
  omega

theorem tail_accuracy {η : ℝ} {b h : ℕ} (hb : h ≤ b) (hη : 0 ≤ η)
    (accuracy : η*2^b*4 ≤ 2^h) :
    (2:ℝ)^b*(1/2)^(b-h+1)+η*2^b*(1-(1/2)^(b-h+1))/(1-1/2) ≤ 2^h := by
  have eq : (2:ℝ)^b*(1/2)^(b-h+1) = 2^h/2 := by
    rw [div_pow,one_pow,pow_succ,mul_one_div,div_eq_div_iff (by positivity) (by positivity)]
    rw [← mul_assoc,← pow_add, Nat.add_sub_of_le hb]
  rw [eq]
  have z : 0 ≤ η*2^b*(1/2)^(b-h+1) := by positivity
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,div_div_eq_mul_div,div_one]
  linarith

theorem tail_hole {Y : Type} [DecidableEq Y] (residue : Finset Y) {h remaining : ℕ}
    (left : h < remaining) (few : residue.card ≤ 2^h)
    (extend : (Fin (min remaining (h+1)) → Bool) → Y) (inj : Function.Injective extend) :
    ∃ p, extend p ∉ residue := by
  by_contra! h₁
  have d := (card_le_card_of_injOn extend (s := univ) (fun i _ => h₁ i) inj.injOn).trans few
  simp only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    min_eq_right (show h+1 ≤ remaining from left)] at d
  exact (not_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self h))) d

theorem zero_reply {child parent η : ℝ} (hc : 0 ≤ child)
    (nested : child ≤ parent) (small : parent ≤ η) : |(0:ℝ)-child| ≤ η := by
  simpa [abs_of_nonneg hc] using nested.trans small

theorem triangular (t u : ℝ) (raw : u ≤ 2*t) :
    755*t/2000 ≤ (2287*t-766*u)/2000 ∧
    (755*t/2000 ≤ min u ((2287*t-766*u)/2000) ↔ 755*t/2000 ≤ u) := by
  have h : 755*t/2000 ≤ (2287*t-766*u)/2000 := by linarith
  exact ⟨h,by rw [le_min_iff]; simp [h]⟩

theorem minimum_counterexample : min (0:ℝ) ((2287*1-766*0)/2000) < 755*1/2000 := by norm_num

end RhoFloor.Track111
