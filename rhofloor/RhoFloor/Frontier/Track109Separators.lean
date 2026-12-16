module
public import RhoFloor.Frontier.Track109Finner

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset Real
open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X]

def tv (p q : X → ℝ) := (∑ x, |p x-q x|)/2
def fidelity (p q : X → ℝ) := ∑ x, √(p x)*√(q x)

theorem overlap {p q : X → ℝ} (hp : Law p) (hq : Law q) :
    1-tv p q ≤ fidelity p q := by
  have h (x) : p x + q x - |p x-q x| ≤ 2*(√(p x)*√(q x)) := by
    have a := hp.1 x
    have b := hq.1 x
    rw [← sqrt_mul a]
    rcases le_total (p x) (q x) with l|l
    · rw [abs_of_nonpos (sub_nonpos.mpr l)]
      linarith [le_sqrt_of_sq_le (show p x^2 ≤ p x*q x by nlinarith)]
    rw [abs_of_nonneg (sub_nonneg.mpr l)]
    linarith [le_sqrt_of_sq_le (show q x^2 ≤ p x*q x by nlinarith)]
  have u := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_sub_distrib,sum_add_distrib,hp.2,hq.2,← mul_sum] at u
  unfold tv fidelity
  linarith

private theorem sub_sqrt (g : I → ℝ) (pos : ∀ i, 0 ≤ g i) :
    √(∑ i, g i) ≤ ∑ i, √(g i) := by
  suffices ∀ s : Finset I, √(∑ i ∈ s, g i) ≤ ∑ i ∈ s, √(g i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    have a := pos i
    have b := sum_nonneg (s := s) fun i _ => pos i
    apply le_trans _ (add_le_add le_rfl ih)
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [sq_sqrt a,sq_sqrt b,mul_nonneg (sqrt_nonneg (g i)) (sqrt_nonneg (∑ j ∈ s, g j))]⟩

theorem robust_separator {p q : X → ℝ} (hp : Law p) (hq : Law q)
    (w : I → ℝ) (hw : Law w) (u : I → X → ℝ) (hu : ∀ i, Law (u i))
    (mix : ∀ x, q x = ∑ i, w i*u i x) (h : I → ℕ)
    (pieces : ∀ i, fidelity p (u i) ≤ √(1/2^h i)) :
    1-tv p q ≤ fidelity p q ∧ fidelity p q ≤ ∑ i, √(w i)*√(1/2^h i) ∧
    (∑ i, √(w i)*√(1/2^h i)) ≤ √(∑ i, 1/2^h i) := by
  refine ⟨overlap hp hq,?_,?_⟩
  · have per (x) : √(p x)*√(q x) ≤ ∑ i, √(w i)*(√(p x)*√(u i x)) := by
      rw [mix]
      apply (mul_le_mul_of_nonneg_left (sub_sqrt _ (fun i => mul_nonneg (hw.1 i)
        ((hu i).1 x))) (sqrt_nonneg _)).trans_eq
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [sqrt_mul (hw.1 i),mul_left_comm]
    apply (sum_le_sum (s := univ) (fun x _ => per x)).trans
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (pieces i) (sqrt_nonneg _)
  have := Real.sum_sqrt_mul_sqrt_le univ hw.1 (g := fun i => 1/2^h i) (fun _ => by positivity)
  simpa only [hw.2,sqrt_one,one_mul] using this

theorem split_constant (A B : Bool → ℝ) (valid : ∀ a b, 0 < A a*B b → a = b)
    {a b c d} (p : 0 < A a*B b) (q : 0 < A c*B d)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) : a = c :=
  (valid a d (mul_pos (pos_of_mul_pos_left p (hb b))
    (pos_of_mul_pos_right q (ha c)))).trans (valid c d q).symm

omit [Fintype X] in
theorem mass_cap {m h : ℕ} (le : h ≤ m) (s : Finset X) (f : X → Fin (m-h) → Bool)
    (inj : Set.InjOn f s) (w : X → ℝ) (point : ∀ x ∈ s, w x ≤ 1/2^m) :
    ∑ x ∈ s, w x ≤ 1/2^h := by
  have cnt : #s ≤ 2^(m-h) := by
    simpa using card_le_card_of_injOn f (t := univ) (fun _ _ => mem_univ _) inj
  apply (sum_le_sum point).trans
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  apply (div_le_div_of_nonneg_right (show (#s:ℝ) ≤ 2^(m-h) by exact_mod_cast cnt)
    (by positivity : 0 ≤ (2:ℝ)^m)).trans_eq
  rw [show (2:ℝ)^m = 2^(m-h)*2^h by rw [← pow_add,Nat.sub_add_cancel le]]
  field_simp

theorem exact_separator {w : I → ℝ} (hw : Law w) (h : I → ℕ)
    (cap : ∀ i, w i ≤ 1/2^h i) :
    (∑ i, w i*h i)*log 2 ≤ entropy w ∧ 1 ≤ ∑ i, (1:ℝ)/2^h i := by
  refine ⟨?_,hw.2.ge.trans (sum_le_sum (fun i _ => cap i))⟩
  unfold entropy
  rw [sum_mul,← sum_neg_distrib]
  apply sum_le_sum
  intro i _
  rcases (hw.1 i).eq_or_lt with e|e
  · simp [← e]
  have l := mul_le_mul_of_nonneg_left (log_le_log e (cap i)) e.le
  rw [one_div,log_inv,log_pow] at l
  linarith

def delta (x y : Bool) : ℤ := if x = y then 1 else 0
theorem signed_cancellation :
    (∀ a b c d : Bool, delta a c * delta b d = delta a d * delta b c +
      ((b.toNat:ℤ)-a.toNat)*((d.toNat:ℤ)-c.toNat)) ∧
    (1/2^2:ℚ)+1/2^2 = 1/2 ∧ (1/2:ℚ) < 1 := by decide +kernel

theorem sparse_boundary (v inside edges : ℕ) (cubic : 3*v = 2*inside+edges)
    (sparse : 4*inside ≤ 5*v) : v ≤ 2*edges := by omega

theorem forest_charge {N B moved splits bad : ℕ} (bdy : N ≤ 4*splits)
    (exceptions : moved ≤ 3*bad) :
    B*(N-12*bad) ≤ 4*(B*(splits-moved)) := by
  rw [mul_left_comm 4]
  exact Nat.mul_le_mul_left _ (by omega)

theorem forest_robust {h : I → ℕ} (H U Z : ℕ) (many : Fintype.card I ≤ 2^(U+Z))
    (split : ∀ i, H ≤ h i) {ε : ℝ} (cap : ε < 1)
    (robust : 1-ε ≤ √(∑ i, (1:ℝ)/2^h i)) :
    (1-ε)^2*2^H ≤ (2:ℝ)^(U+Z) := by
  have a := (le_sqrt (by linarith) (by positivity)).mp robust
  have price := sum_le_sum (s := univ) fun i _ => one_div_le_one_div_of_le
    (by positivity : (0:ℝ) < 2^H) (pow_le_pow_right₀ (by norm_num) (split i))
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one] at price
  exact ((le_div_iff₀ (by positivity)).mp (a.trans price)).trans (by exact_mod_cast many)

theorem forest_floor {N B U Z G c : ℝ}
    (small : 16*U ≤ B*N) (ties : 16*c ≤ N)
    (charge : B*(N/4-c) ≤ U+Z) (nonneg : 0 ≤ B)
    (cut : Z ≤ 8*G) : B*N ≤ 64*G := by nlinarith

end RhoFloor.Track109
