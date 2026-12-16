module
public import RhoFloor.Frontier.Track109Thinning
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset Polynomial
open scoped Classical

variable {K T : Type} [Field K] {k : ℕ}

def samplePoly (name : T ↪ K) (s : Fin k → K) (t : T) :=
  ∑ i, s i * name t ^ i.val

theorem interpolate_tickets (name : T ↪ K) (idx : Fin k → T) (y : T → K) :
    ∃ s : Fin k → K, ∀ i, samplePoly name s (idx i) = y (idx i) := by
  let S := univ.image idx
  let f := Lagrange.interpolate S name y
  by_cases hk : k = 0
  · subst k
    exact ⟨0,fun i => Fin.elim0 i⟩
  have deg : f.natDegree < k := by
    by_cases h : f = 0
    · rw [h,natDegree_zero]; omega
    apply (natDegree_lt_iff_degree_lt h).mpr
    have size : #S ≤ k := card_image_le.trans (by simp)
    exact (Lagrange.degree_interpolate_lt y (name.injective.injOn (s := S))).trans_le
      (by exact_mod_cast size)
  refine ⟨fun i => f.coeff i.val, fun i => ?_⟩
  have eq := Lagrange.eval_interpolate_at_node y (name.injective.injOn (s := S))
    (mem_image_of_mem idx (mem_univ i))
  rw [← eq]
  change _ = eval _ f
  rw [eval_eq_sum_range' deg,← Fin.sum_univ_eq_sum_range]
  rfl

variable [Fintype K] [Fintype T]

def uniformMean {A : Type} [Fintype A] (f : A → ℝ) :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a, f a

theorem uniform_translate (name : T ↪ K) (idx : Fin k → T) (g : (Fin k → K) → ℝ) :
    uniformMean (fun s : Fin k → K => g (samplePoly name s ∘ idx)) =
    uniformMean (fun y : T → K => g (y ∘ idx)) := by
  let H := fun (s : Fin k → K) (y : T → K) => g (fun i => samplePoly name s (idx i) + y (idx i))
  have fst (y) : ∑ s : Fin k → K, H s y = ∑ s : Fin k → K, g (samplePoly name s ∘ idx) := by
    obtain ⟨t,ht⟩ := interpolate_tickets name idx y
    rw [← Equiv.sum_comp (Equiv.addRight t) (fun s : Fin k → K => g (samplePoly name s ∘ idx))]
    apply sum_congr rfl
    intro s _
    unfold H
    congr 1
    funext i
    rw [← ht i]
    simp [samplePoly,add_mul,sum_add_distrib]
  have snd (s) : ∑ y, H s y = ∑ y : T → K, g (y ∘ idx) :=
    Equiv.sum_comp (Equiv.addLeft (samplePoly name s)) (fun y => g (y ∘ idx))
  have eq := sum_comm (s := univ) (t := univ) (f := H)
  simp_rw [fst,snd] at eq
  simp only [sum_const,card_univ,nsmul_eq_mul] at eq
  unfold uniformMean
  field_simp
  rw [mul_comm]
  exact eq.symm

omit [Field K] in
theorem uniform_coins (accept : T → K → Bool) (p : T → ℝ)
    (h : ∀ i b, coin (p i) b = uniformMean (fun z => if accept i z = b then 1 else 0))
    (g : (T → Bool) → ℝ) :
    uniformMean (fun y : T → K => g (fun i => accept i (y i))) = ∑ x, mass p x*g x := by
  have cell (x : T → Bool) :
      mass p x = uniformMean (fun y : T → K => if (fun i => accept i (y i)) = x then 1 else 0) := by
    simp only [mass,h,uniformMean,prod_mul_distrib,prod_const,card_univ,Fintype.card_fun,
      Nat.cast_pow,inv_pow]
    congr 1
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro y _
    rw [prod_ite_zero]
    simp [funext_iff]
  simp only [cell,uniformMean,mul_assoc,sum_mul,ite_mul,one_mul,zero_mul,← mul_sum]
  congr 1
  rw [sum_comm (s := univ (α := T → Bool))]
  simp

theorem polynomial_selection (name : T ↪ K) (accept : T → K → Bool) (p : T → ℝ)
    (h : ∀ i b, coin (p i) b = uniformMean (fun z => if accept i z = b then 1 else 0)) :
    Matches k p (fun _ : Fin k → K => (Fintype.card (Fin k → K) : ℝ)⁻¹)
      (fun s i => accept i (samplePoly name s i)) := by
  intro idx g
  rw [← mul_sum]
  exact (uniform_translate name idx (fun v => g (fun j => accept (idx j) (v j)))).trans
    (uniform_coins accept p h (fun x => g (x ∘ idx)))

theorem binary_coefficients (w k : ℕ) (pos : 0 < w) :
    Nonempty ((Fin (k*w) → Bool) ≃ (Fin k → GaloisField 2 w)) := by
  let := Fintype.ofFinite (GaloisField 2 w)
  have n : Fintype.card (GaloisField 2 w) = 2^w := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ pos.ne']
  exact ⟨Fintype.equivOfCardEq (by simp [n,← pow_mul,mul_comm])⟩


theorem designated_polynomial {X : Type} [Fintype X] {n w : ℕ}
    (size : Fintype.card X ≤ 2^n) (fieldSize : Fintype.card K = 2^w)
    (name : T ↪ K) (yes : X → Prop) (p : X → T → ℝ) (accept : X → T → K → Bool)
    (coins : ∀ x i b, coin (p x i) b =
      uniformMean (fun z => if accept x i z = b then 1 else 0))
    (hp : ∀ x i, 0 ≤ p x i ∧ p x i ≤ 1)
    (disabled : ∀ x, ¬yes x → ∀ i z, accept x i z = false)
    {η D : ℝ} (he : 0 < η) (small : η ≤ 1/10) (hd : 0 < D)
    (scale : 1024*(2*((n : ℝ)+1)) ≤ η^2*D) (ceil : η^2*D ≤ 2048*(2*((n : ℝ)+1)))
    (near : ∀ x, yes x → |(∑ i, p x i)-D| ≤ η*D/4) :
    ∃ s : Fin (2*(n+1)) → K, ∀ x,
      let count := tickets (fun i => accept x i (samplePoly name s i))
      (¬yes x → count = 0) ∧ (yes x → 0 < count ∧ |(count:ℝ)-D| ≤ η*D ∧
        η^2*count ≤ 8192*((n:ℝ)+1)) := by
  let k := 2*(n+1)
  let e : (Fin (k*w) → Bool) ≃ (Fin k → K) :=
    Fintype.equivOfCardEq (by simp [fieldSize,← pow_mul,mul_comm])
  let q := fun _ : Fin (k*w) → Bool => (Fintype.card (Fin k → K) : ℝ)⁻¹
  let pick := fun x z i => accept x i (samplePoly name (e z) i)
  have norm : (∑ z, q z) = 1 := by
    unfold q
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_congr e,mul_inv_cancel₀ (by positivity)]
  have wise (x) : Matches k (p x) q (pick x) := by
    intro idx g
    apply Eq.trans _ (polynomial_selection name (accept x) _ (coins x) idx g)
    exact e.sum_comp (fun s => (Fintype.card (Fin k → K):ℝ)⁻¹ *
      g (fun j => accept x (idx j) (samplePoly name s (idx j))))
  have zero (x) (h : ¬yes x) (z) : tickets (pick x z) = 0 := by
    simp [tickets,pick,disabled _ h]
  obtain ⟨z,ok⟩ := linear_ambiguity size yes p q pick (by intro; unfold q; positivity)
    norm hp wise zero he small hd scale ceil near
  exact ⟨e z,ok⟩

end RhoFloor.Track109
