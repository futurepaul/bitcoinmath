module
public import RhoFloor.Frontier.Track102Degree

@[expose] public section
namespace RhoFloor.Track102
open Finset Filter
def pad (K m : ℕ) := m + K * Nat.clog 2 (m+1) + K

theorem pad_schedule (K : ℕ) : StrictMono (pad K) ∧
    ∀ m, m ≤ pad K m ∧ 2^(pad K m) ≤ 2^m * (4*(m+1))^K := by
  constructor
  · intro i j h
    have := Nat.mul_le_mul_left K (Nat.clog_mono_right 2 (Nat.add_le_add_right h.le 1))
    unfold pad
    omega
  intro m
  have clog : 2^Nat.clog 2 (m+1) ≤ 2*(m+1) := by
    by_cases z : m = 0
    · subst m; decide
    have h := Nat.pow_pred_clog_lt_self 2 (show 1 < m+1 by omega)
    calc
      _ ≤ 2^(Nat.clog 2 (m+1)).pred.succ := Nat.pow_le_pow_right (by decide) (by cases Nat.clog 2 (m+1) <;> simp)
      _ ≤ _ := by rw [pow_succ]; omega
  refine ⟨by unfold pad; omega,?_⟩
  unfold pad
  rw [add_assoc,pow_add,mul_comm K,pow_add,pow_mul,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

noncomputable section
variable {I X : Type} [Fintype I]
def bitVal (x : Bit) : ℝ := if x = 0 then 0 else 1

def penaltyScore (a : I → ℝ) (l r : I → X) (b : I → Bit) (C : X → Bit) :=
  ∑ i, a i * bitVal (b i + C (l i) + C (r i))

def endpoint (a : I → ℝ) (l r : I → X) (C D : X → Bit) :=
  (∑ i, |a i| * (bitVal (C (l i)-D (l i)) + bitVal (C (r i)-D (r i)))) /
    (2 * ∑ i, |a i|)

theorem endpoint_stability (a : I → ℝ) (l r : I → X) (b : I → Bit) (C D : X → Bit)
    (pos : 0 < ∑ i, |a i|) :
    |penaltyScore a l r b C - penaltyScore a l r b D| ≤
      2 * (∑ i, |a i|) * endpoint a l r C D := by
  unfold endpoint penaltyScore
  rw [mul_div_cancel₀ _ (by positivity),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  by_cases h : C (l i) = D (l i)
  · by_cases k : C (r i) = D (r i)
    · simp [h,k,bitVal]
    simp only [h,sub_self,bitVal,sub_eq_zero,k,↓reduceIte]
    split_ifs <;> norm_num
  simp only [bitVal,sub_eq_zero,h,↓reduceIte]
  split_ifs <;> norm_num

theorem near_perfect (a : I → ℝ) (l r : I → X) (b : I → Bit) (C D : X → Bit) (B : ℝ)
    (pos : 0 < ∑ i, |a i|) (bill : ∑ i, |a i| ≤ B)
    (perfect : penaltyScore a l r b D = 0) (near : endpoint a l r C D < 1/(16*B)) :
    penaltyScore a l r b C < 1/8 := by
  have h := endpoint_stability a l r b C D pos
  rw [perfect,sub_zero] at h
  have hp := pos.trans_le bill
  have u := mul_lt_mul_of_pos_left near (by positivity : 0 < 2 * ∑ i, |a i|)
  apply ((le_abs_self _).trans h).trans_lt (u.trans_le _)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem aggregate_accuracy (a p est : I → ℝ) (B : ℝ) (hp : 0 < B) (bill : ∑ i, |a i| ≤ B)
    (acc : ∀ i, |est i - p i| ≤ 1/(8*B) ∨ |(1-2*est i) - (1-2*p i)| ≤ 1/(4*B)) :
    |(∑ i, a i * est i) - ∑ i, a i * p i| ≤ 1/8 := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i, |a i| * (1/(8*B)) := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub,abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rcases acc i with h|h
      · exact h
      rw [show (1-2*est i)-(1-2*p i) = -2*(est i-p i) by ring,abs_mul,abs_neg,
        abs_of_pos (by norm_num : (0:ℝ)<2),show 1/(4*B) = 2*(1/(8*B)) by ring] at h
      linarith
    _ ≤ _ := by rw [← sum_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith

theorem separation (s e : ℝ) (acc : |e-s| ≤ 1/8) :
    (s < 1/8 → e < 1/4) ∧ (1/2 ≤ s → 1/4 ≤ e) ∧ s ≤ e+1/8 := by
  rw [abs_le] at acc
  constructor
  · intro; linarith
  exact ⟨fun _ => by linarith,by linarith⟩

/-- All parsing, guessing and simulation costs, including rejected guesses, are
charged to bill. The compiler hypothesis includes finite hardwiring. -/
theorem one_sided (K : ℕ) (H : ℕ → Prop) (Fast : (ℕ → Prop) → Prop) (hard : ¬Fast H)
    (W : ℕ → Type) (supported : (m : ℕ) → W m → Prop)
    (score upper : (m : ℕ) → W m → ℝ) (bill : ℕ → ℕ)
    (clock : ∀ a : ℕ, ∀ᶠ m in atTop, bill m * (pad K m)^a ≤ 2^pad K m)
    (compile : (∀ a : ℕ, ∀ᶠ m in atTop, bill m * (pad K m)^a ≤ 2^pad K m) →
      (∀ᶠ m in atTop, H m ↔ ∃ w, supported m w ∧ upper m w < 1/4) → Fast H)
    (no : ∀ m, ¬H m → ∀ w, 1/2 ≤ score m w)
    (sound : ∀ m w, supported m w → score m w ≤ upper m w) :
    ∃ᶠ m in atTop, H m ∧ ∀ w, supported m w → 1/4 ≤ upper m w := by
  by_contra h
  rw [not_frequently] at h
  apply hard (compile clock _)
  filter_upwards [h] with m hm
  constructor
  · intro yes
    by_contra! fail
    exact hm ⟨yes,fail⟩
  rintro ⟨w,hw,low⟩
  by_contra hn
  linarith [no m hn w,sound m w hw]

theorem contract_example :
    let a := fun _ : Unit => (1:ℝ)
    let C := fun x : Bit => x
    let D := fun _ : Bit => 0
    penaltyScore a (fun _ => 0) (fun _ => 1) 0 D = 0 ∧
    penaltyScore a (fun _ => 0) (fun _ => 1) 0 C = 1 ∧
    endpoint a (fun _ => 0) (fun _ => 1) C D = 1/2 ∧ pad 2 7 = 15 := by
  norm_num [penaltyScore,endpoint,bitVal]
  decide

theorem public_comparator (p g : Bit) :
    bitVal p + bitVal g - 2*bitVal p*bitVal g = bitVal (p-g) ∧
    (bitVal (p-g) = 0 ↔ p = g) := by
  have split : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
  rcases split p with rfl | rfl <;> rcases split g with rfl | rfl <;>
    norm_num [bitVal,CharTwo.neg_eq]

theorem tag_bill (n s h : ℕ) (bill : s ≤ 3*n) :
    s+1+h ≤ 3*(n+1+h) ∧ ∀ t g : Bit, t*g+(1+t)*g+g = 0 := by
  exact ⟨by omega,by decide⟩

/-- A separate tag is the conjunction of n signed address bits.
The padded binary selector has p' leaves and p'-1 internal products. -/
theorem strict_decoder (s n p p' : ℕ) (live : 0 < n) (slots : p ≤ p') (rounding : p' < 2*p) :
    (n-1)+1 = n ∧ s+(n-1)+(p'-1) < s+(n-1)+2*p ∧
    ∀ l r t : Bit, l+t*(l+r) = if t = 0 then l else r := by
  exact ⟨by omega,by omega,by decide⟩

end
end RhoFloor.Track102
