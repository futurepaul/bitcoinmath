module
public import RhoFloor.Frontier.Track113Thinning

@[expose] public section
noncomputable section
namespace RhoFloor.Track117
open Finset Real Track113
open scoped Classical
variable {T S X : Type} [Fintype T] [Fintype S]

-- Scaled exponential estimate from Track 113. The scaling below uses an
-- upper envelope instead of dividing by a possibly zero side mass.
private theorem scaled_moment (p : T → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (m : ℕ) (u : ℝ) (hu : |u| ≤ 1) :
    u^(2*m) * ∑ x, mass p x * dev p x^(2*m) ≤
    ((2*m : ℕ) : ℝ)^(2*m) * exp ((∑ i, p i)*u^2) := by
  have cos (z : ℝ) : z^(2*m) ≤ ((2*m : ℕ) : ℝ)^(2*m) * cosh z := by
    have t := (hasSum_cosh z).summable.le_tsum m (fun j _ =>
      div_nonneg ((even_two_mul j).pow_nonneg _) (by positivity))
    rw [(hasSum_cosh z).tsum_eq] at t
    have fac : ((2*m).factorial : ℝ) ≤ ((2*m : ℕ) : ℝ)^(2*m) := by
      exact_mod_cast Nat.factorial_le_pow (2*m)
    exact ((div_le_iff₀' (by positivity : 0 < ((2*m).factorial : ℝ))).mp t).trans
      (mul_le_mul_of_nonneg_right fac (cosh_pos _).le)
  have bound : ∑ x, mass p x * cosh (u*dev p x) ≤ exp ((∑ i, p i)*u^2) := by
    have l := product_mgf p hp u hu
    have r := product_mgf p hp (-u) (by rwa [abs_neg])
    simp only [neg_mul,neg_sq] at r
    simp only [cosh_eq,← mul_div_assoc,mul_add]
    simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (by positivity :
    0 ≤ ((2*m : ℕ) : ℝ)^(2*m)))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro x _
  have hx : 0 ≤ mass p x := prod_nonneg (fun i _ => by
    unfold coin; split; exact (hp i).1; exact sub_nonneg.mpr (hp i).2)
  have h := mul_le_mul_of_nonneg_left (cos (u*dev p x)) hx
  rw [mul_pow] at h
  simpa only [mul_left_comm,mul_comm,mul_assoc] using h

theorem envelope_moment {p : T → ℝ} {q : S → ℝ} {pick : S → T → Bool}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {m : ℕ} (hm : 0 < m)
    (h : Matches (2*m) p q pick) (U : ℝ) (big : (m:ℝ) ≤ U) (upper : ∑ i, p i ≤ U) :
    ∑ s, q s * dev p (pick s)^(2*m) ≤ (2*exp 1*U*(2*m))^m := by
  rw [moment_match _ h]
  have pm : 0 < (m:ℝ) := by positivity
  have pu : 0 < U := pm.trans_le big
  let u := √((m:ℝ)/U)
  have u2 : u^2 = m/U := sq_sqrt (by positivity)
  have hu : |u| ≤ 1 := by
    rw [abs_of_nonneg (sqrt_nonneg _),sqrt_le_one,div_le_iff₀ pu,one_mul]
    exact big
  apply le_of_mul_le_mul_left _ (show 0 < u^(2*m) by unfold u; positivity)
  apply (scaled_moment p hp m u hu).trans
  apply le_trans (b := ((2*m : ℕ) : ℝ)^(2*m) * exp (U*u^2))
  · gcongr
  rw [u2,mul_div_cancel₀ _ pu.ne',show exp (m : ℝ) = exp 1 ^ m by rw [← exp_nat_mul,mul_one],
    pow_mul,pow_mul,u2,← mul_pow,← mul_pow]
  push_cast
  exact le_of_eq (congrArg (fun x : ℝ => x^m) (by field_simp))

theorem thin_sides [Fintype X] {n : ℕ} (size : Fintype.card X ≤ 2^n)
    (p : X → T → ℝ) (q : S → ℝ) (pick : X → S → T → Bool)
    (hp : ∀ x i, 0 ≤ p x i ∧ p x i ≤ 1) (hq : ∀ s, 0 ≤ q s) (unit : ∑ s, q s = 1)
    (wise : ∀ x, Matches (2*(n+1)) (p x) q (pick x))
    {η D : ℝ} (he : 0 < η) (hd : 0 < D) (enough : (n:ℝ)+1 ≤ 2*D)
    (upper : ∀ x, ∑ i, p x i ≤ 2*D) (scale : 1024*(2*((n:ℝ)+1)) ≤ η^2*D) :
    ∃ s, ∀ x, |(tickets (pick x s):ℝ) - ∑ i, p x i| < η*D := by
  let bad := fun x s => η*D ≤ |dev (p x) (pick x s)|
  let m := n+1
  have tail (x) : (∑ s, if bad x s then q s else 0) ≤ (1/2:ℝ)^(2*m) := by
    apply le_of_mul_le_mul_left _ (show 0 < (η*D)^(2*m) by positivity)
    apply le_trans (b := ∑ s, q s * dev (p x) (pick x s)^(2*m))
    · rw [mul_sum]
      apply sum_le_sum
      intro s _
      split
      next h =>
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) h _).trans_eq
          ((even_two_mul m).pow_abs _)) (hq s)
      rw [mul_zero]
      exact mul_nonneg (hq _) ((even_two_mul m).pow_nonneg _)
    apply (envelope_moment (hp x) (Nat.succ_pos n) (wise x) (2*D) (by push_cast; exact enough)
      (upper x)).trans
    rw [← mul_pow,pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    have a : 2*exp 1*(2*D)*(2*(m:ℝ)) ≤ 2*3*(2*D)*(2*(m:ℝ)) := by
      gcongr; exact exp_one_lt_three.le
    apply a.trans
    unfold m
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right scale hd.le]
  obtain ⟨s,hs⟩ := one_seed size q hq unit bad tail
  exact ⟨s,fun x => by simpa [bad,dev,tickets,sum_sub_distrib] using hs x⟩

theorem weak_side (a b u v γ D : ℝ) (p : 0 < γ) (d : 0 < D) (total : a+b ≤ 1)
    (left : |u-a*D| ≤ 2*(γ/16)*D) (right : |v-b*D| ≤ 2*(γ/16)*D) :
    (1/2+γ ≤ a → (1/2+γ/2)*D < u) ∧
    ¬ ((1/2+γ/2)*D < u ∧ (1/2+γ/2)*D < v) := by
  obtain ⟨l,h⟩ := abs_le.mp left
  have r := (abs_le.mp right).2
  constructor
  · intro e; nlinarith [mul_le_mul_of_nonneg_right e d.le]
  rintro ⟨s,t⟩
  nlinarith [mul_le_mul_of_nonneg_right total d.le]

def out (win : X → X → Prop) (s : Finset X) (x : X) := s.filter (win x)

theorem low_degree (win : X → X → Prop) (s : Finset X) (ne : s.Nonempty)
    (asym : ∀ i ∈ s, ∀ j ∈ s, win i j → ¬win j i) :
    ∃ i ∈ s, 2*(out win s i).card < s.card := by
  let w := fun i j => if win i j then 1 else (0:ℕ)
  have pair (i) (hi : i ∈ s) : ∑ j ∈ s, (w i j + w j i) < ∑ _j ∈ s, 1 := by
    apply sum_lt_sum
    · intro j hj
      by_cases e : win i j
      · simp [w,e,asym i hi j hj e]
      simp [w,e]; split <;> decide
    refine ⟨i,hi,?_⟩
    simp [w,show ¬win i i from fun h => asym i hi i hi h h]
  have h := sum_lt_sum_of_nonempty ne pair
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun i j => w j i),← two_mul,mul_sum] at h
  by_contra! large
  apply h.not_ge
  exact sum_le_sum fun i hi => by simpa [w,out,sum_boole] using large i hi

theorem short_list (win : X → X → Prop) (n : ℕ) (s : Finset X) (size : s.card < 2^n)
    (asym : ∀ i ∈ s, ∀ j ∈ s, win i j → ¬win j i) :
    ∃ a ⊆ s, a.card ≤ n ∧ ∀ y ∈ s, y ∉ a → ∃ x ∈ a, ¬win x y := by
  induction n generalizing s with
  | zero =>
    have h : s = ∅ := card_eq_zero.mp (by simpa using size)
    subst s; exact ⟨∅,by simp⟩
  | succ n ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · subst s; exact ⟨∅,by simp⟩
    obtain ⟨i,hi,deg⟩ := low_degree win s ne asym
    have sub : out win s i ⊆ s := filter_subset _ _
    rw [pow_succ] at size
    obtain ⟨a,h,b,c⟩ := ih (out win s i) (by omega)
      (fun x hx y hy => asym x (sub hx) y (sub hy))
    refine ⟨insert i a,insert_subset hi (h.trans sub),(card_insert_le ..).trans (by omega),?_⟩
    intro y hy no
    by_cases e : win i y
    · obtain ⟨x,hx,u⟩ := c y (mem_filter.mpr ⟨hy,e⟩) (fun t => no (mem_insert_of_mem t))
      exact ⟨x,mem_insert_of_mem hx,u⟩
    exact ⟨i,mem_insert_self ..,e⟩

theorem complement_certificate (win : X → X → Prop) (n : ℕ) (yes : Finset X) (size : yes.card ≤ 2^n)
    (mixed : ∀ x ∈ yes, ∀ y ∉ yes, win x y)
    (asym : ∀ x ∈ yes, ∀ y ∈ yes, x ≠ y → win x y → ¬win y x) :
    ∃ list ⊆ yes, list.card ≤ n+1 ∧ ∀ y, y ∉ yes ↔ y ∉ list ∧ ∀ x ∈ list, win x y := by
  obtain ⟨a,h,b,c⟩ := short_list (fun x y => x ≠ y ∧ win x y) (n+1) yes
    (size.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
    (fun i hi j hj e r => asym i hi j hj e.1 e.2 r.2)
  refine ⟨a,h,b,fun y => ⟨fun no => ⟨fun e => no (h e),fun x hx => mixed x (h hx) y no⟩,?_⟩⟩
  rintro ⟨no,all⟩ hy
  obtain ⟨x,hx,f⟩ := c y hy no
  exact f ⟨by rintro rfl; contradiction,all x hx⟩

theorem perfect_branch (x y : Bool) : (x || (!x && y)) = (x || y) ∧
    (x && (!x && y)) = false ∧ (x ≠ y → (!x && y) = y) := by
  cases x <;> cases y <;> decide

end RhoFloor.Track117
