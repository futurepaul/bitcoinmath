module

public import RhoFloor.Frontier.Track69Box
import all RhoFloor.Frontier.Track6

/-! Three-party consequences in the cylinder classes of Track 6. -/

@[expose] public section

namespace RhoFloor.Frontier.Track69

set_option exponentiation.threshold 1024

open Finset RhoFloor.ForsterSignRankFloor
open RhoFloor.FixedGenWeilTransferFloor hiding p521_p p521_n p521_b p521_a p521_Gx p521_Gy
open RhoFloor.GoldreichLevin RhoFloor.PTFFloor
open RhoFloor.Frontier.Track6
open RhoFloor.BitcoinPQShrincsVsP521Floor RhoFloor.WeilCharSumEngine

/-- Unit-weight threshold of parity cylinders, symmetric function of
single cylinders, and deterministic number-on-forehead protocols. -/
def ThreeFloors {X : Fin 3 → Type} (ok : ((∀ j, X j) → Bool) → Prop)
    (poly symmSize bits : ℕ) : Prop :=
  (∀ {s} (G : Fin s → PolyDCylinder 2 X) (θ : ℤ),
    ok (fun x => decide (θ ≤ ∑ i, if (G i).eval x then (1 : ℤ) else 0)) → poly ≤ s) ∧
  (∀ {s} (B : CylinderBasis 2 s X) (f : Fin (s + 1) → Bool),
    ok (fun x => f ⟨∑ i, if B.φ i x then 1 else 0,
      Nat.lt_succ_of_le ((sum_le_sum (g := fun _ => (1 : ℕ)) fun i _ =>
        by split_ifs <;> omega).trans (by simp))⟩) → symmSize ≤ s) ∧
  (∀ {c} (P : NOFDProtocol 2 X c), ok P.eval → bits ≤ c)

def CorrectThree (E : Curve) (b : Fin 3 → ℕ) (F : (∀ j, Blocks b j) → Bool) : Prop :=
  ∀ x, E.isValidX (mixedRadixX p521_p b x) → F x = E.yEvenLsb (mixedRadixX p521_p b x)

def CorrectCompressed (E : Curve) (b : Fin 3 → ℕ) (j₀ : Fin 3)
    (F : (∀ j, withParityAt (Blocks b) j₀ j) → Bool) : Prop :=
  ∀ x : ∀ j, Blocks b j, ∀ yOdd : Bool, E.isValidX (mixedRadixX p521_p b x) →
    F (fun j => embedParityAt (Blocks b) j₀ yOdd j (x j)) =
      compressedKeyLsb E (mixedRadixX p521_p b x) yOdd

theorem three_of_box {X : Fin 3 → Type} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    {ok : ((∀ j, X j) → Bool) → Prop} (T : (∀ j, X j) → ℝ)
    {m t z : ℝ} {poly symmSize bits : ℕ}
    (ha : ∀ F, ok F → ∀ x, 0 ≤ T x * (boolSign (F x) : ℝ))
    (hm : m ≤ (Fintype.card (∀ j, X j) : ℝ)⁻¹ * ∑ x, |T x|)
    (ht : |(Fintype.card (∀ j, X j) : ℝ)⁻¹ * ∑ x, T x| ≤ t)
    (hz : boxDNorm (d := 2) (X := X) (fun x => (T x : ℂ)) ≤ z)
    (hgap : t < m)
    (hp : ((poly : ℝ) - 1) * z + poly * t < m)
    (hs : (symmSize : ℝ) * z ^ 2 < m ^ 2)
    (hn : (2 : ℝ) ^ (bits - 1) * z < m) : ThreeFloors ok poly symmSize bits := by
  have ht0 := (abs_nonneg _).trans ht
  refine ⟨?_, ?_, ?_⟩
  · intro s G θ hc
    have h := majOfPolyD_lower_of_boxDNorm T G θ (ha _ hc) (ht.trans_lt (hgap.trans_le hm))
    by_contra! hlt
    have hle : (s : ℝ) + 1 ≤ poly := by exact_mod_cast hlt
    exact hp.not_ge (hm.trans (h.trans (add_le_add
      (mul_le_mul (by linarith only [hle]) hz (boxDNorm_nonneg _) (by linarith))
      (mul_le_mul hle ht (abs_nonneg _) (Nat.cast_nonneg _)))))
  · intro s B f hc
    have h := symOfAndD_lower_of_boxDNorm T B f (ha _ hc)
    by_contra! hlt
    have hle : (s : ℝ) + 1 ≤ symmSize := by exact_mod_cast hlt
    have hb := (hm.trans h).trans (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _))
    have hsq := pow_le_pow_left₀ (ht0.trans hgap.le) hb 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    exact hs.not_ge (hsq.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)))
  · intro c P hc
    have h := nofD_lower_of_boxDNorm T P (ha _ hc)
    by_contra! hlt
    exact hn.not_ge (hm.trans (h.trans (mul_le_mul
      (pow_le_pow_right₀ (by norm_num) (by omega)) hz (boxDNorm_nonneg _) (by positivity))))

theorem plateau_three (E : Curve) (hg : HasLangSheafGenus4Bound E)
    (h : HasLangSheaf4ShiftBound E) :
    ThreeFloors (CorrectThree E plateauSplit) 1223 1494149 11 := by
  obtain ⟨hm, ht⟩ := mixed_mass_bias (plateau_witness E hg) plateauSplit (by decide)
  refine three_of_box _ ?_ hm ht (plateau_box E h) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  intro F hf x
  obtain ⟨hl, hu⟩ := plateau_mean
  unfold mixed
  by_cases hv : E.isValidX (mixedRadixX p521_p plateauSplit x)
  · rw [hf x hv]
    exact (plateau_pointwise_identities E (by decide : 1 ≤ 10000)
      (by nlinarith) (by nlinarith) _).1
  · simp [plateauVal, hv]

theorem sine_three (E : Curve) (hg : HasLangSheafGenus4Bound E)
    (h1 : HasLangSheafEllipticBound E) (h : HasLangSheaf4ShiftBound E) :
    ThreeFloors (CorrectThree E sineSplit) 1007 1013334 10 := by
  obtain ⟨hm, ht⟩ := mixed_mass_bias (sine_witness E hg h1) sineSplit (by decide)
  refine three_of_box _ ?_ hm ht (sine_box E h) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  intro F hf x
  unfold mixed
  by_cases hv : E.isValidX (mixedRadixX p521_p sineSplit x)
  · rw [hf x hv]
    exact (pairedSine_pointwise_identities E 10000 _).1
  · simp [pairedSineVal, hv]

/-- Restricting to the even prefix leaves every missing coordinate unchanged. -/
theorem compressed_three {E : Curve} {b : Fin 3 → ℕ} {poly symmSize bits : ℕ}
    (h : ThreeFloors (CorrectThree E b) poly symmSize bits) (j₀ : Fin 3) :
    ThreeFloors (CorrectCompressed E b j₀) poly symmSize bits := by
  let emb := embedParityAt (Blocks b) j₀ false
  obtain ⟨hp, hs, hn⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro s G θ hc
    let H : Fin s → PolyDCylinder 2 (Blocks b) := fun i =>
      { Q := fun j x => (G i).Q j (fun k => emb k (x k))
        hcyl := fun j => isCylinder_comp_coordwise emb ((G i).hcyl j) }
    exact hp H θ fun x hv => (hc x false hv).trans (compressedKeyLsb_false_eq E hv)
  · intro s B f hc
    let D : CylinderBasis 2 s (Blocks b) :=
      { φ := fun i x => B.φ i (fun k => emb k (x k))
        miss := B.miss
        hcyl := fun i => isCylinder_comp_coordwise emb (B.hcyl i) }
    exact hs D f fun x hv => (hc x false hv).trans (compressedKeyLsb_false_eq E hv)
  · intro c P hc
    let Q : NOFDProtocol 2 (Blocks b) c :=
      { ind := fun i j x => P.ind i j (fun k => emb k (x k))
        hcyl := fun i j => isCylinder_comp_coordwise emb (P.hcyl i j)
        out := P.out
        partition := fun x => P.partition (fun k => emb k (x k)) }
    exact hn Q fun x hv => (hc x false hv).trans (compressedKeyLsb_false_eq E hv)

end RhoFloor.Frontier.Track69
