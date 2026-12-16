module

public import RhoFloor.Frontier.Track67Program
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

variable {I Ω : Type} [Fintype I] [Fintype Ω] {m : ℕ}

/-- Mixed centered moments of Bernoulli variables on one coordinate. -/
def bm (p : ℚ) (d : ℕ) := p*(1-p)^d+(1-p)*(-p)^d

theorem bernoulli_power {p : ℚ} (lo : 0 ≤ p) (hi : p ≤ 1) {d : ℕ} (hd : 2 ≤ d) :
    |bm p d| ≤ p := by
  unfold bm
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr hi)]
  have a := pow_le_pow_of_le_one lo hi hd
  have b := pow_le_pow_of_le_one (sub_nonneg.mpr hi) (by linarith) hd
  nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left b lo]

private theorem patterns (p : I → ℚ) (hp : ∀ i, 0 ≤ p i) (hm : 0 < m)
    (t : (Fin m → I) → ℚ)
    (bound : ∀ f, t f ≤ ∏ i ∈ univ.image f, p i)
    (few : ∀ f, m/2 < (univ.image f).card → t f = 0) :
    ∑ f, t f ≤ (m:ℚ)^m * max 1 ((∑ i, p i)^(m/2)) := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let code (f : Fin m → I) (j : Fin m) := Function.invFun f (f j)
  have rep (f : Fin m → I) (j) : f (code f j) = f j := Function.invFun_eq ⟨j,rfl⟩
  rw [← sum_fiberwise univ code]
  let M := max 1 ((∑ i, p i)^(m/2))
  suffices ∀ c : Fin m → Fin m, ∑ f with code f = c, t f ≤ M by
    simpa [Fintype.card_fun,nsmul_eq_mul,M] using sum_le_card_nsmul univ
      (fun c => ∑ f with code f = c, t f) M (fun c _ => this c)
  intro c
  let S := univ.image c
  have image (f) (hf : code f = c) : S.image f = univ.image f := by
    unfold S
    rw [← hf,image_image,show f ∘ code f = f from funext (rep f)]
  have inj (f) (hf : code f = c) : Set.InjOn f S := by
    rintro _ ha _ hb eq
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    rw [← hf,rep f,rep f] at eq
    rw [← hf]
    exact congrArg (Function.invFun f) eq
  by_cases h : S.card ≤ m/2
  · let enc (f : Fin m → I) (j : S) := f j
    have e : Set.InjOn enc ↑(univ.filter fun f => code f = c) := by
      intro f hf g hg eq
      funext j
      have a := (mem_filter.mp hf).2
      have b := (mem_filter.mp hg).2
      have e' : f (c j) = g (c j) := congrFun eq ⟨c j,mem_image_of_mem c (mem_univ j)⟩
      exact (show f (c j) = f j by rw [← a,rep f]).symm.trans
        (e'.trans (by rw [← b,rep g]))
    calc
      _ ≤ ∑ x : S → I, ∏ j : S, p (x j) := by
        apply sum_le_sum_of_injOn enc e (subset_univ _)
        · intro f hf
          have a := (mem_filter.mp hf).2
          apply (bound f).trans
          rw [← image f a,prod_image (inj f a)]
          exact le_of_eq (prod_attach S (fun j => p (f j))).symm
        exact fun x _ _ => prod_nonneg fun _ _ => hp _
      _ = (∑ i, p i)^S.card := by
        rw [← Fintype.prod_sum (fun (_ : S) (i : I) => p i)]
        simp
      _ ≤ M := by
        rcases le_total (∑ i, p i) 1 with a|a
        · exact le_max_of_le_left (pow_le_one₀ (sum_nonneg fun i _ => hp i) a)
        exact le_max_of_le_right (pow_le_pow_right₀ a h)
  rw [sum_eq_zero]
  · exact le_max_of_le_left zero_le_one
  intro f hf
  have a := (mem_filter.mp hf).2
  apply few
  rw [← image f a,card_image_of_injOn (inj f a)]
  exact lt_of_not_ge h

/-- The independence input is the mixed-moment identity on at most m distinct indices. -/
theorem centered_moment (p : I → ℚ) (hp : ∀ i, 0 ≤ p i) (up : ∀ i, p i ≤ 1)
    (hm : 0 < m) (law : Ω → ℚ) (X : Ω → I → ℚ)
    (indep : ∀ f : Fin m → I,
      (∑ x, law x * ∏ j, (X x (f j)-p (f j))) =
      ∏ i ∈ univ.image f, bm (p i) (univ.filter fun j => f j = i).card) :
    (∑ x, law x * ((∑ i, X x i) - ∑ i, p i)^m) ≤
      (m:ℚ)^m * max 1 ((∑ i, p i)^(m/2)) := by
  let t (f : Fin m → I) := ∏ i ∈ univ.image f, bm (p i) (univ.filter fun j => f j = i).card
  have expand (x : Ω) :
      ((∑ i, X x i) - ∑ i, p i)^m = ∑ f : Fin m → I, ∏ j, (X x (f j)-p (f j)) := by
    rw [← sum_sub_distrib,← Fintype.prod_sum (fun (_ : Fin m) i => X x i-p i)]
    simp
  simp_rw [expand,mul_sum]
  rw [sum_comm]
  simp_rw [indep]
  have large (f : Fin m → I) (hf : t f ≠ 0) (i) (hi : i ∈ univ.image f) :
      2 ≤ (univ.filter fun j => f j = i).card := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have pos := card_pos.mpr (show (univ.filter fun k => f k = f j).Nonempty from
      ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩)
    by_contra! h
    apply hf
    apply prod_eq_zero (mem_image_of_mem f hj)
    rw [show (univ.filter fun k => f k = f j).card = 1 by omega]
    unfold bm
    ring
  apply patterns p hp hm t
  · intro f
    by_cases h : t f = 0
    · rw [h]; exact prod_nonneg fun _ _ => hp _
    apply (le_abs_self _).trans
    unfold t
    rw [Finset.abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun i hi => bernoulli_power (hp i) (up i) (large f h i hi))
  intro f h
  by_contra ne
  have le := sum_le_sum (large f ne)
  rw [← card_eq_sum_card_fiberwise (fun i hi => mem_image_of_mem f hi),sum_const,
    smul_eq_mul,card_univ,Fintype.card_fin] at le
  omega

end RhoFloor.Track94
