module

public import Mathlib

/-! Quantitative checks for the tower constant, sum-product and the Track 65 scales. -/
@[expose] public section
namespace RhoFloor.Frontier.Track78

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

private theorem tower_step (h x : ℕ) : tower h x < tower (h + 1) x := by
  rw [tower]
  exact Nat.lt_two_pow_self

private theorem tower_power (n x : ℕ) (hn : n < tower 1 x) :
    2 ^ n < (tower 3 x) ^ 36 := by
  have he : n < tower 2 x := hn.trans (tower_step 1 x)
  have hp : 2 ^ n < tower 3 x := by
    rw [tower]
    exact Nat.pow_lt_pow_right (by decide) he
  exact hp.trans_le (le_self_pow₀ (Nat.succ_le_of_lt ((Nat.pow_pos (by decide)).trans hp))
    (by decide))

theorem abc_vacuous : 2 ^ 1044 < (tower 3 150) ^ 36 :=
  tower_power 1044 150 (by decide)

open scoped Pointwise
noncomputable section

variable (p : ℕ) [Fact p.Prime]

def primeSubfield : Set (GaloisField p 2) :=
  Set.range (algebraMap (ZMod p) (GaloisField p 2))

private theorem closed_folds {F : Type} [Field F] (A : Set F)
    (hz : 0 ∈ A) (ho : 1 ∈ A)
    (ha : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) (hm : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A)
    (n : ℕ) (hn : 0 < n) : n • A = A ∧ A ^ n = A := by
  have ha' : A + A = A := by
    ext z
    rw [Set.mem_add]
    exact ⟨by rintro ⟨x,hx,y,hy,rfl⟩; exact ha x hx y hy, fun h ↦ ⟨z,h,0,hz,add_zero _⟩⟩
  have hm' : A * A = A := by
    ext z
    rw [Set.mem_mul]
    exact ⟨by rintro ⟨x,hx,y,hy,rfl⟩; exact hm x hx y hy, fun h ↦ ⟨z,h,1,ho,mul_one _⟩⟩
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ i _ ih => rw [succ_nsmul, pow_succ, ih.1, ih.2]; exact ⟨ha', hm'⟩

theorem subfield_obstruction (h : ℕ) (hh : 2 ≤ h) :
    Nat.card (GaloisField p 2) = p ^ 2 ∧ Nat.card (primeSubfield p) = p ∧
    Nat.card ↥(h • primeSubfield p) = p ∧ Nat.card ↥(primeSubfield p ^ h) = p := by
  have eq := closed_folds (primeSubfield p) ⟨0, map_zero _⟩ ⟨1, map_one _⟩
    (by rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩; exact ⟨a+b, map_add _ _ _⟩)
    (by rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩; exact ⟨a*b, map_mul _ _ _⟩) h (by omega)
  have hc : Nat.card (primeSubfield p) = p := by
    rw [primeSubfield, Nat.card_range_of_injective (algebraMap (ZMod p) _).injective,
      Nat.card_eq_fintype_card, ZMod.card]
  rw [eq.1, eq.2]
  exact ⟨GaloisField.card p 2 (by decide), hc, hc, hc⟩

theorem exponent_fails (h : ℕ) (hh : 2 ≤ h) (a : ℝ) (ha : 1 < a) :
    max (Nat.card ↥(h • primeSubfield p) : ℝ) (Nat.card ↥(primeSubfield p ^ h) : ℝ) <
      (Nat.card (primeSubfield p) : ℝ) ^ a := by
  obtain ⟨_, h₁, h₂, h₃⟩ := subfield_obstruction p h hh
  rw [h₁, h₂, h₃, max_self]
  exact Real.self_lt_rpow_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt) ha

/-- Even a fixed positive prefactor and a size threshold cannot rescue a
uniform estimate across these extensions. -/
theorem no_uniform_exponent (h : ℕ) (hh : 2 ≤ h) (a C : ℝ) (ha : 1 < a)
    (hC : 0 < C) (N : ℕ) :
    ∃ q : ℕ, ∃ _ : Fact q.Prime, N ≤ q ∧
      max (Nat.card ↥(h • primeSubfield q) : ℝ) (Nat.card ↥(primeSubfield q ^ h) : ℝ) <
        C * (Nat.card (primeSubfield q) : ℝ) ^ a := by
  let x := C⁻¹ ^ (a - 1)⁻¹
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (max N (⌊x⌋₊ + 1))
  let _ : Fact q.Prime := ⟨hprime⟩
  refine ⟨q, inferInstance, (le_max_left _ _).trans hq, ?_⟩
  obtain ⟨_,h₁,h₂,h₃⟩ := subfield_obstruction q h hh
  rw [h₁,h₂,h₃,max_self]
  have hq' : (0:ℝ) < q := by exact_mod_cast hprime.pos
  have hl : x < (q:ℝ) := (Nat.lt_floor_add_one x).trans_le (by
    exact_mod_cast (show ⌊x⌋₊ + 1 ≤ q from (le_max_right _ _).trans hq))
  have hp := Real.rpow_lt_rpow (show 0 ≤ x by unfold x; positivity) hl (sub_pos.mpr ha)
  unfold x at hp
  rw [Real.rpow_inv_rpow (by positivity) (sub_pos.mpr ha).ne', Real.rpow_sub hq',
    Real.rpow_one, lt_div_iff₀ hq', inv_mul_lt_iff₀ hC] at hp
  exact hp

theorem nonzero_saturation (h : ℕ) :
    let A := ({0}ᶜ : Set (ZMod p))
    Nat.card ↥(h • A) ≤ p ∧ Nat.card ↥(A ^ h) ≤ p := by
  have bound (S : Set (ZMod p)) : Nat.card S ≤ p := by
    simpa [Nat.card_eq_fintype_card, ZMod.card] using Nat.card_le_card_of_injective
      (Subtype.val : S → ZMod p) Subtype.val_injective
  exact ⟨bound _, bound _⟩

/-- The conservative scale count uses the bit index immediately below B. -/
def scales (B : ℕ) : ℕ := (B - 1) / 3 - (B - 1) / 16 - 2

theorem scale_bound (B : ℕ) (hB : 128 ≤ B) :
    (B : ℚ)^2 ≤ (1849/14) * ((scales B : ℚ) * ((B : ℚ) - 1) / 32 - 2) := by
  rcases hB.eq_or_lt with h | h
  · subst B; norm_num [scales]
  have hk : 13 * B ≤ 48 * scales B + 141 := by unfold scales; omega
  have hk' : (13 : ℚ) * B ≤ 48 * scales B + 141 := by exact_mod_cast hk
  have hb : (129 : ℚ) ≤ B := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_right hk' (show (0 : ℚ) ≤ B - 1 by linarith),
    sq_nonneg ((B : ℚ) - 129)]

theorem scale_equality :
    (129 : ℚ)^2 / ((scales 129 : ℚ) * 128 / 32 - 2) = 1849 / 14 ∧
    (1849 : ℚ) / 14 < 133 ∧ (133 : ℚ) < 150 := by norm_num [scales]

/-- The prime placement is an input. This separates its loss from the scale count. -/
theorem prime_gap_calibration (B : ℕ) (hB : 128 ≤ B) (N q : ℚ) (hN : 0 < N)
    (hgap : 1 - 1/100000 ≤ q / N) :
    (1/32 : ℚ)^2 * N^2 < q^2 / 896 ∧
    N * B^2 / 133 < N * ((scales B : ℚ) * ((B : ℚ) - 1) / 32 - 2) := by
  constructor
  · rw [le_div_iff₀ hN] at hgap
    nlinarith [sq_pos_of_pos hN, sq_nonneg (q - (1 - 1/100000) * N)]
  · have hp : (0 : ℚ) < B := by exact_mod_cast (show 0 < B by omega)
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left (by nlinarith [scale_bound B hB, sq_pos_of_pos hp]) hN

end
end RhoFloor.Frontier.Track78
