module

public import RhoFloor.Frontier.Track94Fourier
public import RhoFloor.Frontier.Track87Fourier

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

open Track72 Track87 Equiv
variable {n s k : ℕ} {Ω : Type} [Fintype Ω]

def cubics (f : Word (Cube n)) (a : Coeffs n) :=
  ∑ t : Layer (Fin n) 3, a t * moment (Mono t.val) f

theorem cubic_expansion (f : Word (Cube n)) (a : Coeffs n) :
    cubics f a = moment (cubicWord a) f := by
  change _ = ∑ x, cubicWord a x * f x
  simp only [cubics,cubicWord,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,moment,
    LinearMap.coe_mk,AddHom.coe_mk,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem cubic_failure (law : Ω → ℚ) (P : Ω → Perm (Cube n))
    (nn : ∀ i, 0 ≤ law i) (norm : ∑ i, law i = 1) {δ : ℚ} (err : 0 ≤ δ)
    (bias : ∀ h ∈ pool n k, ∀ a : Coeffs n, a ≠ 0 →
      ∑ i, law i * paritySign (moment (cubicWord a) (h ∘ P i)) ≤ δ) :
    chance law (fun i => ¬Layout.Detects (P i) 3 k) ≤
      (2:ℚ)^bits n 1 k * (1/2^(n.choose 3) + δ) := by
  have count : (Fintype.card (Coeffs n):ℚ) = 2^(n.choose 3) := by
    change (Fintype.card (Layer (Fin n) 3 → B):ℚ) = _
    rw [Fintype.card_fun,show Fintype.card B = 2 from ZMod.card _,
      ← Nat.card_eq_fintype_card (α := Layer _ _),Set.powersetCard.card,Nat.card_fin]
    norm_num
  have poolSize : ((pool n k).card:ℚ) ≤ 2^bits n 1 k := by exact_mod_cast pool_count n k
  apply le_trans _ (mul_le_mul_of_nonneg_right poolSize (by positivity))
  apply chance_union law nn _ (fun h i => blind (h ∘ P i))
  · intro i hi
    by_contra no
    apply hi
    intro f hf h
    by_contra non
    obtain ⟨u,hu,rfl⟩ := output_pull (P i) hf non
    exact no ⟨u,hu,h⟩
  intro h hh
  rw [← count]
  apply fourier_average law nn norm (fun i => cubics (h ∘ P i)) _ _ _ err
  · intro a ha
    simp_rw [cubic_expansion]
    exact bias h hh a ha
  · intro i a b
    simp [cubics,add_mul,sum_add_distrib]
  intro i hi a
  exact sum_eq_zero fun t _ => by rw [hi t.val t.property,mul_zero]

theorem program_failure (law : Ω → ℚ) (P : Ω → Perm (Cube n))
    (nn : ∀ i, 0 ≤ law i) {δ : ℚ} (err : 0 ≤ δ)
    (matchBound : ∀ h ∈ pool n k, ∀ g ∈ pool n s, chance law (fun i => h ∘ P i = g) ≤ δ) :
    chance law (fun i => ¬Separated (P i) s k) ≤
      (2:ℚ)^(bits n 1 k + bits n 1 s)*δ := by
  have sz : (((pool n k) ×ˢ (pool n s)).card:ℚ) ≤ (2:ℚ)^(bits n 1 k+bits n 1 s) := by
    rw [card_product,pow_add]
    exact_mod_cast Nat.mul_le_mul (pool_count n k) (pool_count n s)
  apply le_trans _ (mul_le_mul_of_nonneg_right sz err)
  apply chance_union law nn _ (fun pair i => pair.1 ∘ P i = pair.2)
  · intro i hi
    by_contra no
    apply hi
    intro f hg hf
    by_contra non
    obtain ⟨h,hh,e⟩ := output_pull (P i) hf non
    exact no ⟨(h,f),mem_product.mpr ⟨hh,mem_filter.mpr ⟨mem_univ _,hg,non⟩⟩,e⟩
  intro p hp
  exact matchBound _ (mem_product.mp hp).1 _ (mem_product.mp hp).2

theorem combined_clean (F : Perm (Cube n)) (A : ℕ)
    (room : 2*Nat.clog 2 n+6 ≤ n) (long : 1+Nat.clog 2 (32*A) ≤ n)
    (detect : Layout.Detects F 3 (n-(2*Nat.clog 2 n+6)))
    (separate : Separated F s (n-1-Nat.clog 2 (32*A))) :
    3*n-2*Nat.clog 2 n-11 ≤ Tclean F ∧
    s+2*n-1-Nat.clog 2 (32*A) ≤ Tclean F ∧ s < MC F := by
  obtain ⟨C,hc,ht⟩ := Tclean_spec F
  have t := (moment_bound (by omega) detect C hc).2
  have u := (two_end (by omega) separate C hc).2
  refine ⟨by omega,by omega,?_⟩
  by_contra! small
  obtain ⟨Q,prog,cov⟩ := MC_spec F
  have sub : aff (coords F) ≤ (1 : Space (Cube n)) := fun f h =>
    separate f ⟨_,small,_,prog,cov h⟩ ⟨0,Nat.zero_le _,_,.start,h⟩
  have h := Submodule.finrank_mono sub
  change dim (aff (coords F)) ≤ dim (1 : Space (Cube n)) at h
  rw [aff_dim F.surjective,Fintype.card_fin] at h
  have e := dim_one (X := Cube n)
  rw [e] at h
  omega

theorem same_key {j : ℕ} (law : Ω → ℚ) (P : Ω → Perm (Cube n)) (nn : ∀ i, 0 ≤ law i)
    (norm : ∑ i, law i = 1) {δ ε : ℚ}
    (cubic : chance law (fun i => ¬Layout.Detects (P i) 3 k) ≤ δ)
    (long : chance law (fun i => ¬Separated (P i) s j) ≤ ε)
    (slack : δ + ε < 1) :
    ∃ i, Layout.Detects (P i) 3 k ∧ Separated (P i) s j := by
  by_contra! h
  apply (not_le.mpr slack)
  apply le_trans _ (add_le_add cubic long)
  unfold chance
  rw [← sum_add_distrib,← norm]
  apply sum_le_sum
  intro i _
  by_cases e : Layout.Detects (P i) 3 k
  · simp [e,h i e]
  simp [e]
  split <;> simp [nn]

end RhoFloor.Track94
