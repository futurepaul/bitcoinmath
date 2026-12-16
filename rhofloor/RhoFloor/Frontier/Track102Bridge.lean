module
public import RhoFloor.Frontier.Track102Adaptive
public import RhoFloor.Frontier.Track102Crypto
public import RhoFloor.Frontier.Track102Circuit
public import RhoFloor.Frontier.Track102Charts

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Module Finset Filter
open scoped BigOperators Classical

variable {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V] [Fintype (Dual Bit V)]

theorem system_error (j : ℕ) (v : V) :
    (𝔼 a : Fin j → Dual Bit V, if (∏ i, (1+a i v)) = (if v = 0 then 1 else 0)
      then (0:ℝ) else 1) ≤ (1/2:ℝ)^j := by
  by_cases z : v = 0
  · simp [z]
  rw [← fair_masks v z j]
  apply expect_le_expect
  intro a _
  by_cases h : ∀ i, a i v = 0
  · simp [h,z]
  push Not at h
  obtain ⟨i,ne⟩ := h
  have e := prod_eq_zero (f := fun k => 1+a k v) (mem_univ i)
    ((by decide : ∀ b : Bit, b ≠ 0 → 1+b=0) _ ne)
  rw [e,ite_eq_right z,ite_eq_left rfl]
  exact prod_nonneg (fun _ _ => by split <;> norm_num)

theorem xor_systems {X I : Type} [AddCommGroup X] [Fintype X] [Fintype I] [Nonempty I]
    (S j d : ℕ) (Q : Fin S → X → V)
    (degree : ∀ s, ∀ a : Dual Bit V, Degree d (fun x => a (Q s x)))
    (G : I → X) (ε : ℝ)
    (prg : ∀ p : X → Bit, Degree (j*d) p →
      |(𝔼 i, bitVal (p (G i))) - 𝔼 x, bitVal (p x)| ≤ ε) :
    let F := fun x => ∑ s, if Q s x = 0 then (1:Bit) else 0
    |(𝔼 i, bitVal (F (G i))) - 𝔼 x, bitVal (F x)| ≤ ε + 2*(S*(1/2:ℝ)^j) := by
  intro F
  let p := fun (a : Fin j → Dual Bit V) (s : Fin S) x => ∏ i, (1 + a i (Q s x))
  apply pointwise_lifting G F (fun a x => ∑ s, p a s x) ε _ (j*d) _ _ prg
  · intro a
    suffices ∀ t : Finset (Fin S), Degree (j*d) (fun x => ∑ s ∈ t, p a s x) from this univ
    intro t
    induction t using Finset.induction_on with
    | empty => simp only [sum_empty]; exact degree_const _ _
    | @insert s t h ih =>
      simp only [sum_insert h]
      exact degree_sum _ _ _ (zero_test_degree _ _ _ (degree s) a) ih
  intro x
  exact xor_union S j (fun a s => p a s x) (fun s => if Q s x = 0 then 1 else 0)
    (fun s => system_error j (Q s x))

theorem slice_tolerance (S j : ℕ) (τ : ℝ) (precision : 16*(S:ℝ) ≤ τ*2^j) :
    τ/2 + 2*((2*S:ℝ)*(1/2:ℝ)^j) ≤ τ := by
  rw [div_pow,one_pow,← mul_div_assoc,← mul_div_assoc,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  nlinarith

theorem noncoverage_distance {I X : Type} [Fintype I] (a : I → ℝ) (l r : I → X)
    (b : I → Bit) (C D : X → Bit) (B estimate : ℝ) (pos : 0 < ∑ i, |a i|)
    (bill : ∑ i, |a i| ≤ B) (perfect : penaltyScore a l r b D = 0)
    (accuracy : |estimate - penaltyScore a l r b C| ≤ 1/8) (reject : 1/4 ≤ estimate) :
    1/8 ≤ penaltyScore a l r b C ∧ 1/(16*B) ≤ endpoint a l r C D := by
  have high := le_of_not_gt (fun h => reject.not_gt ((separation _ _ accuracy).1 h))
  exact ⟨high,le_of_not_gt (fun h => high.not_gt (near_perfect a l r b C D B pos bill perfect h))⟩

theorem enumeration_margin (s Δ : ℕ → ℕ)
    (secure : ∀ k : ℕ, ∀ᶠ n in atTop, n^k < 2^(s n - Δ n)) :
    ∀ k : ℕ, ∀ᶠ n in atTop, Δ n + k*Nat.clog 2 n < s n := by
  intro k
  filter_upwards [secure (2*k),eventually_gt_atTop 1] with n h hn
  have e : 2^Nat.clog 2 n ≤ n^2 := by
    have t := Nat.pow_pred_clog_lt_self 2 hn
    apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Nat.clog 2 n ≤ (Nat.clog 2 n).pred.succ by cases Nat.clog 2 n <;> simp))
    rw [pow_succ]
    nlinarith
  have lt : 2^(k*Nat.clog 2 n) < 2^(s n - Δ n) := by
    rw [mul_comm,pow_mul]
    rw [pow_mul] at h
    exact (Nat.pow_le_pow_left e k).trans_lt h
  have := lt_of_not_ge (fun u => lt.not_ge (Nat.pow_le_pow_right (by decide : 0 < 2) u))
  omega

theorem transcript_model :
    Nat.card {x : Cube 3 // (fun i : Fin 2 => x i.castSucc) = (0:Cube 2)} = 2 := by
  let A : Cube 3 →ₗ[Bit] Cube 2 :=
    { toFun := fun x i => x i.castSucc
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have onto : Function.Surjective A := by
    intro y
    exact ⟨Fin.snoc y 0,by ext i; simp [A]⟩
  exact (transcript_image 1 2 1 A onto (fun _ => True) 0).2.1

theorem pair_model :
    let l : Fin 2 → Fin 5 := ![0,1]
    let r : Fin 2 → Fin 5 := ![3,4]
    ∀ (s : ℕ) (g : Cube 5 → Cube s) (A : Cube 5 →ₗ[Bit] Cube 2)
      (B : Cube s →ₗ[Bit] Cube 2) (c : Cube 2),
      (∀ x, pairs l r x = A x + B (g x) + c) → 2 ≤ s := by
  intro l r
  have e : Function.Injective (fun i => (l i,r i)) := by unfold Function.Injective l r; decide
  simpa using (p5_exact l r (by unfold l r; decide) e 0).2

theorem slice_saving (N h overhead : ℕ → ℕ)
    (width : ∀ᶠ n in atTop, h n ≤ N n)
    (growth : ∀ a : ℕ, ∀ᶠ n in atTop, a * Nat.clog 2 (N n) ≤ h n)
    (little : ∀ a : ℕ, ∀ᶠ n in atTop, a * overhead n ≤ h n) :
    ∀ a : ℕ, ∀ᶠ n in atTop, 2^(N n-h n+overhead n)*(N n)^a ≤ 2^(N n) := by
  intro a
  filter_upwards [width,growth (2*a),little 2] with n w g l
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (N n)) a))
  rw [← pow_mul,← pow_add,mul_comm (Nat.clog 2 (N n))]
  rw [mul_assoc] at g
  exact Nat.pow_le_pow_right (by decide) (by omega)

omit [Fintype (Dual Bit V)] in
theorem adaptive_cover {L : Type} (leaves : Finset L) (k : L → ℕ)
    (S : L → Finset V) (q r : ℕ) (cover : ∀ x : V, ∃ i ∈ leaves, x ∈ S i)
    (price : ∀ i ∈ leaves, (S i).card ≤ 2^(k i) * 2^(q+(q+1)*r)) :
    (2:ℝ)^finrank Bit V / 2^(q+(q+1)*r) ≤ ∑ i ∈ leaves, (2:ℝ)^k i := by
  apply terminal_charge leaves (fun i => (S i).card) k _ _ _ _ price
  have eq : leaves.biUnion S = univ :=
    eq_univ_of_forall (fun x => mem_biUnion.mpr (cover x))
  have h := card_biUnion_le (s := leaves) (t := S)
  rw [eq,card_univ,Module.card_eq_pow_finrank (K := Bit),
    show Fintype.card Bit = 2 from ZMod.card 2] at h
  exact h

end RhoFloor.Track102
