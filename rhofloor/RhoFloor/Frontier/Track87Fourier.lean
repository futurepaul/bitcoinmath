module

public import RhoFloor.Frontier.Track87Pairing
public import RhoFloor.Frontier.Track87Orbit

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Track67 Track72 Finset Submodule
open scoped Classical

variable {n k w b : ℕ}

abbrev Coeffs (n : ℕ) := Word (Layer (Fin n) 3)

def cubicWord (a : Coeffs n) : Word (Cube n) := ∑ t, a t • Mono t.val

def blind (f : Word (Cube n)) := ∀ t : Finset (Fin n), t.card = 3 → moment (Mono t) f = 0

theorem cubic_weight (hn : 3 ≤ n) {a : Coeffs n} (ha : a ≠ 0) :
    2^(n-3) ≤ (ones (cubicWord a)).card ∧ 2^(n-3)+(ones (cubicWord a)).card ≤ 2^n := by
  apply weight_interval _ hn
  · intro h
    obtain ⟨c,hc⟩ := mem_one.mp h
    apply ha
    funext t
    have ht : t.val.card = 3 := t.property
    have hz : faceSum t.val 0 (cubicWord a) = 0 := by
      rw [← hc]
      exact repeat_zero (by omega) c
    have he : faceSum t.val 0 (cubicWord a) = a t := by
      unfold faceSum cubicWord
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [sum_comm]
      simp_rw [← mul_sum]
      rw [Fintype.sum_eq_single t]
      · rw [show (∑ p : Word t.val, Mono t.val (0 + mask t.val p)) = 1 from face_diag ..,mul_one]
      intro u hu
      have hn' : ¬t.val ⊆ u.val := fun hs => hu (Subtype.ext
        (eq_of_subset_of_card_le hs (show u.val.card ≤ t.val.card by rw [ht]; exact u.property.le)).symm)
      rw [show (∑ p : Word t.val, Mono u.val (0 + mask t.val p)) = 0 from face_missing _ hn',mul_zero]
    exact he.symm.trans hz
  exact sum_mem fun t _ => smul_mem _ _ (mon_mem _ t.property.le)

private theorem orthogonal {X : Type} [Fintype X] [AddCommGroup X] (f : Word X)
    (h : ∀ x y, f (x+y) = f x + f y) :
    0 ≤ ∑ x, signBit (f x) := by
  by_cases hz : ∀ x, f x = 0
  · simp [hz,signBit]
  push Not at hz
  obtain ⟨a,ha⟩ := hz
  have he := Equiv.sum_comp (Equiv.addLeft a) (fun x => signBit (f x))
  simp only [Equiv.coe_addLeft,h,sign_add,← mul_sum] at he
  rw [show signBit (f a) = -1 by simp [signBit,ha]] at he
  linarith

private theorem mask_zero (f : Word (Cube n)) (h : blind f) (a : Coeffs n) :
    ∑ x ∈ ones f, cubicWord a x = 0 := by
  have he (t : Layer (Fin n) 3) : ∑ x ∈ ones f, Mono t.val x = 0 := by
    rw [ones,sum_filter]
    refine Eq.trans ?_ (h t.val t.property)
    apply sum_congr rfl
    intro x _
    rcases bit (f x) with hx|hx <;> simp [hx]
  simp only [cubicWord,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum,he,mul_zero,sum_const_zero]

private theorem coeff_card (n : ℕ) : Fintype.card (Coeffs n) = 2^(n.choose 3) := by
  change Fintype.card (Layer (Fin n) 3 → B) = _
  rw [Fintype.card_fun,show Fintype.card B = 2 from ZMod.card _,← Nat.card_eq_fintype_card (α := Layer _ _),
    Set.powersetCard.card,Nat.card_fin]

private theorem spectrum_lower (n w : ℕ) :
    ((univ.filter fun f : Word (Cube n) => blind f ∧ (ones f).card = w).card : ℝ) *
      2^(n.choose 3) ≤
      ∑ a : Coeffs n, ∑ t ∈ (univ : Finset (Cube n)).powersetCard w,
        signBit (∑ x ∈ t, cubicWord a x) := by
  let D := univ.filter fun f : Word (Cube n) => blind f ∧ (ones f).card = w
  let L := (univ : Finset (Cube n)).powersetCard w
  let H (t : Finset (Cube n)) := ∑ a : Coeffs n, signBit (∑ x ∈ t, cubicWord a x)
  have hs : D.image ones ⊆ L := by
    intro t ht
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hf).2.2⟩
  have hn (t) : 0 ≤ H t := by
    apply orthogonal (fun a : Coeffs n => ∑ x ∈ t, cubicWord a x)
    intro a c
    simp [cubicWord,add_smul,sum_add_distrib]
  rw [sum_comm]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := H) hs (fun t _ _ => hn t))
  rw [sum_image ones_injective.injOn]
  have he (f) (hf : f ∈ D) : H (ones f) = 2^(n.choose 3) := by
    simp only [H,mask_zero f (mem_filter.mp hf).2.1,signBit,ite_true,sum_const,card_univ,coeff_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]

theorem fourier_count (hn : 3 ≤ n) (hb : 8*b ≤ w) (hb' : 8*b+w ≤ 2^n) (hp : 0 < b) :
    ((univ.filter fun f : Word (Cube n) => blind f ∧ (ones f).card = w).card : ℝ) *
      2^(n.choose 3) ≤
      (((2:ℕ)^n).choose w : ℝ) + 2^(n.choose 3) *
        ((2^n+1:ℝ) * ((2:ℕ)^n).choose w * Real.exp (-(b:ℝ))) := by
  let U := (univ : Finset (Cube n)).powersetCard w
  let J (a : Coeffs n) := ∑ t ∈ U, signBit (∑ x ∈ t, cubicWord a x)
  let R := (2^n+1:ℝ) * ((2:ℕ)^n).choose w * Real.exp (-(b:ℝ))
  have hi (a : Coeffs n) : J a ≤ (if a = 0 then (((2:ℕ)^n).choose w : ℝ) else 0) + R := by
    split
    · next e =>
      subst a
      have : 0 ≤ R := by unfold R; positivity
      simpa [J,cubicWord,signBit,U,Track67.cube_card] using this
    next ha =>
      rw [zero_add]
      obtain ⟨h₁,h₀⟩ := cubic_weight hn ha
      have eq : Fintype.card (Cube n) = 8*2^(n-3) := by
        rw [Track67.cube_card,show (8:ℕ) = 2^3 by decide,← pow_add,Nat.add_sub_of_le hn]
      apply (le_abs_self _).trans
      simpa only [Track67.cube_card,Nat.cast_pow,Nat.cast_ofNat] using
        slice_decay (cubicWord a) eq h₁ (by rw [Track67.cube_card]; exact h₀) hb
          (by rw [Track67.cube_card]; exact hb') hp
  apply (spectrum_lower n w).trans
  apply (sum_le_sum (s := univ) (fun a _ => hi a)).trans
  rw [sum_add_distrib,sum_const,card_univ,coeff_card]
  simp [R]

end RhoFloor.Track87
