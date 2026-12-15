module

public import RhoFloor.Frontier.Track88Joins

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

variable {n m : ℕ}
open scoped BigOperators

theorem dense_count (G : Cube m → F) (Q : Cube n → Cube m) (h : QuadraticList Q) :
    ∃ (k : Cube m → ℕ) (c : Cube m → ℝ),
      (∀ a, Normal (fun x => dot a (Q x)) univ (k a) (c a)) ∧
      (sat univ (G ∘ Q) : ℝ) =
        ∑ a, hat (fun y => if G y = 1 then 1 else 0) a * (2^n * c a / 2^(k a)) := by
  have step (a : Cube m) := normal_exists (V := univ) (by intro _ _ _ _ _ _; simp)
    (parity_degree (P := fun i x => Q x i) h a)
  choose k c normal using step
  have e (a : Cube m) : ∑ x, chi a (Q x) = 2^n*c a/2^(k a) := by
    apply (eq_div_iff (by positivity)).mpr
    simpa [bias,parity,chi] using (normal a).formula.2.2
  refine ⟨k,c,normal,?_⟩
  simp_rw [← e]
  rw [← score_walsh]
  simp [sat,cut]

theorem point_dense (x a : Cube m) :
    hat (fun y => if y = x then 1 else 0) a ≠ 0 := by
  rw [hat,expect_eq_sum_div_card]
  rw [sum_eq_single x]
  · simp [chi,sign]; split <;> norm_num
  · intro i _ hi; simp [hi]
  · simp

variable {ι : Type} [DecidableEq ι]

theorem parity_extreme (s : Finset ι) :
    let g := fun t : Finset ι => (1-(-1:ℝ)^t.card)/2
    ∑ t ∈ s.powerset, (if t = ∅ then 0 else |coeff g t|) = (3^s.card-1)/2 := by
  intro g
  have e (t : Finset ι) (ht : t ≠ ∅) : coeff g t = -(-1:ℝ)^t.card * 2^t.card / 2 := by
    have a : (∑ u ∈ t.powerset, (-1:ℝ)^(t.card-u.card)) = 0 := by
      rw [sum_powerset_apply_card (fun i => (-1:ℝ)^(t.card-i))]
      simpa [nsmul_eq_mul,ht,mul_comm] using (add_pow (1:ℝ) (-1) t.card).symm
    have b : (∑ u ∈ t.powerset, (-1:ℝ)^(t.card-u.card)*(-1:ℝ)^u.card) =
        2^t.card * (-1:ℝ)^t.card := by
      rw [← show ∑ _u ∈ t.powerset, (-1:ℝ)^t.card = 2^t.card * (-1:ℝ)^t.card by simp]
      apply sum_congr rfl
      intro u hu
      rw [← pow_add,Nat.sub_add_cancel (card_le_card (mem_powerset.mp hu))]
    unfold coeff g
    simp only [div_eq_mul_inv,← mul_assoc,mul_sub,mul_one,← sum_mul,sum_sub_distrib,a,b]
    ring
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi,ih,card_insert_of_notMem hi,pow_succ]
    have k : (∑ t ∈ s.powerset,
        if insert i t = ∅ then 0 else |coeff g (insert i t)|) = (3:ℝ)^s.card := by
      rw [show (3:ℝ) = 1+2 by norm_num]
      have h := prod_one_add (f := fun _ => (2:ℝ)) s
      rw [prod_const] at h
      rw [h]
      apply sum_congr rfl
      intro t ht
      have hn : i ∉ t := fun h' => hi (mem_powerset.mp ht h')
      simp [e _ (insert_ne_empty i t),abs_mul,abs_div,card_insert_of_notMem hn,pow_succ]
    rw [k]; ring

theorem join_events (S : Finset ι) (g : Finset ι → ℝ) (Y : Cube n → Finset ι)
    (sub : ∀ x, Y x ⊆ S) :
    (𝔼 x, g (Y x)) = ∑ t ∈ S.powerset, coeff g t * 𝔼 x, if t ⊆ Y x then 1 else 0 := by
  simp_rw [mul_expect,← expect_sum_comm]
  apply expect_congr rfl
  intro x _
  have e : (S.powerset.filter fun t => t ⊆ Y x) = (Y x).powerset := by
    ext t; simp; exact fun h => h.trans (sub x)
  simp_rw [mul_ite,mul_one,mul_zero,← sum_filter,e,join_inversion]

theorem hybrid_average (S : Finset ι) (g A B : Cube n → Finset ι → ℝ)
    (hg : ∀ x t, |g x t - 1/2| ≤ 1/2) {η : ℝ} (hn : 0 ≤ η) (he : ∀ x, A x ∅ = B x ∅)
    (herr : ∀ x, ∀ t ∈ S.powerset, |A x t - B x t| ≤ η) :
    |(𝔼 x, ∑ t ∈ S.powerset, coeff (g x) t * A x t) -
      𝔼 x, ∑ t ∈ S.powerset, coeff (g x) t * B x t| ≤ (3^S.card-1)/2 * η := by
  rw [← expect_sub_distrib]
  have h (x) := abs_le.mp (hybrid_error S _ _ _ (hg x) hn (he x) (herr x))
  exact abs_le.mpr ⟨le_expect univ_nonempty (fun x _ => (h x).1),
    expect_le univ_nonempty (fun x _ => (h x).2)⟩

end RhoFloor.Track88
