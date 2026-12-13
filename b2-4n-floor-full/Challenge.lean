module

public import ChallengeModel

/-!
# Challenge statements

The shared models are in `ChallengeModel`. The theorem declarations below are the
statement interface. Build `Solution` for the proofs and `Audit` to compare the
independently elaborated declarations.
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

open scoped BigOperators Matrix ComplexConjugate Polynomial

/-! ## Full-basis circuits and curve pullbacks -/

namespace RhoFloor.FullB2Beyond3nFloor

theorem affineDisperser_b2_size_ge_3n {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    3 * n ≤ C.size + 4 * d := by sorry

theorem affineDisperser_b2_size_ge_4n_minus_8d {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    4 * n ≤ C.size + 8 * d := by sorry

theorem mishra_santhanam_4n_minus_10d {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    4 * n ≤ C.size + 10 * d := by sorry

theorem exists_func_b2_size_ge_4n_sub_log (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool,
      ∀ (C : B2Circuit n 1), (∀ x : Fin n → Bool, C.eval x 0 = f x) →
        4 * n ≤ C.size + 8 * logDisperserDim n := by sorry

theorem walsh_parseval_barrier {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ α : Fin n → ZMod 2, (2 ^ n : ℤ) ≤ (walshCoeff f α) ^ 2 := by sorry

theorem bitSurjective_pullback_b2_size_ge_4m_minus_8d {m L d : ℕ} (hL : 0 < L)
    (u₀ u₁ : Fin L → Bool) {f : (Fin m → Bool) → Bool} (hf : IsAffineDisperser f d)
    (C : B2Circuit (m * L) 1)
    (hcomp : ∀ x : Fin m → Bool, C.eval (blockEncode u₀ u₁ x) 0 = f x) :
    4 * m ≤ C.size + 8 * d := by sorry

theorem secp256k1_G_on_curve :
    (secp256k1_Gy ^ 2) % secp256k1_p = (secp256k1_Gx ^ 3 + 7) % secp256k1_p := by sorry

theorem secp256k1_G2_on_curve :
    (secp256k1_G2y ^ 2) % secp256k1_p = (secp256k1_G2x ^ 3 + 7) % secp256k1_p := by sorry

theorem secp256k1_opposite_lsb :
    secp256k1_Gx % 2 = 0 ∧ secp256k1_G2x % 2 = 1 := by sorry

theorem secp256k1_multipoint_b2_size_ge_4m_minus_8d {m d : ℕ}
    {f : (Fin m → Bool) → Bool} (hf : IsAffineDisperser f d)
    (C : B2Circuit (m * (2 * 256)) 1)
    (hcomp : ∀ x : Fin m → Bool,
      C.eval (blockEncode (ecPointBits 256 secp256k1_Gx secp256k1_Gy)
        (ecPointBits 256 secp256k1_G2x secp256k1_G2y) x) 0 = f x) :
    4 * m ≤ C.size + 8 * d := by sorry

theorem p521_G_on_curve :
    (p521_Gy ^ 2) % p521_p = (p521_Gx ^ 3 + p521_a * p521_Gx + p521_b) % p521_p := by sorry

theorem p521_G2_on_curve :
    (p521_G2y ^ 2) % p521_p = (p521_G2x ^ 3 + p521_a * p521_G2x + p521_b) % p521_p := by sorry

theorem p521_opposite_lsb :
    p521_Gx % 2 = 0 ∧ p521_G2x % 2 = 1 := by sorry

theorem p521_multipoint_b2_size_ge_4m_minus_8d {m d : ℕ}
    {f : (Fin m → Bool) → Bool} (hf : IsAffineDisperser f d)
    (C : B2Circuit (m * (2 * 521)) 1)
    (hcomp : ∀ x : Fin m → Bool,
      C.eval (blockEncode (ecPointBits 521 p521_Gx p521_Gy)
        (ecPointBits 521 p521_G2x p521_G2y) x) 0 = f x) :
    4 * m ≤ C.size + 8 * d := by sorry

theorem smart11_nonsingular :
    (4 * smart11_a ^ 3 + 27 * smart11_b ^ 2) % smart11_p ≠ 0 := by sorry

theorem smart11_anomalous_order :
    ((Finset.univ : Finset (ZMod 11 × ZMod 11)).filter
      (fun pt => pt.2 ^ 2 = pt.1 ^ 3 + pt.1 + 5)).card + 1 = 11 := by sorry

theorem smart11_G_and_G2_witness :
    (smart11_Gy ^ 2) % smart11_p = (smart11_Gx ^ 3 + smart11_a * smart11_Gx + smart11_b) % smart11_p ∧
    (smart11_G2y ^ 2) % smart11_p = (smart11_G2x ^ 3 + smart11_a * smart11_G2x + smart11_b) % smart11_p ∧
    smart11_Gx % 2 = 0 ∧ smart11_G2x % 2 = 1 := by sorry

theorem smart_anomalous_multipoint_b2_size_ge_4m_minus_8d {m d : ℕ}
    {f : (Fin m → Bool) → Bool} (hf : IsAffineDisperser f d)
    (C : B2Circuit (m * (2 * 4)) 1)
    (hcomp : ∀ x : Fin m → Bool,
      C.eval (blockEncode (ecPointBits 4 smart11_Gx smart11_Gy)
        (ecPointBits 4 smart11_G2x smart11_G2y) x) 0 = f x) :
    4 * m ≤ C.size + 8 * d := by sorry

end RhoFloor.FullB2Beyond3nFloor

/-! ## Explicit dispersers and gate-elimination potentials -/

namespace RhoFloor.Explicit4nAffineDisperserFloor

open RhoFloor.FullB2Beyond3nFloor

theorem explicit_bsk_milestone_gt_3n
    (C : B2Circuit (90 * 1801) 1)
    (hcomp : ∀ x, C.eval x 0 = galoisBskFn 1801 90 10 (by norm_num) x) :
    486640 ≤ C.size ∧ 3 * (90 * 1801) < C.size := by sorry

theorem explicit_bsk_milestone_gt_3_5n
    (C : B2Circuit (306 * 22027) 1)
    (hcomp : ∀ x, C.eval x 0 = galoisBskFn 22027 306 18 (by norm_num) x) :
    23591280 ≤ C.size ∧ 7 * (306 * 22027) < 2 * C.size := by sorry

theorem bskFnBits_b2_size_ge_4n_minus_8d {n r t : ℕ} (hn_prime : Nat.Prime n)
    (ht : 1 ≤ t) (htr : t ≤ r) (hrn : r ≤ n)
    (pLow : Fin n → Bool) (hp_irred : Irreducible (monicPolyOfBits pLow))
    (C : B2Circuit (r * n) 1) (hcomp : ∀ x : Fin (r * n) → Bool, C.eval x 0 = bskFnBits pLow r t x) :
    4 * (r * n) ≤ C.size + 8 * bskDimTight n r t := by sorry

theorem exists_irred_monicPolyOfBits (n : ℕ) (hn : 1 ≤ n) :
    ∃ pLow : Fin n → Bool, Irreducible (monicPolyOfBits pLow) := by sorry

theorem explicit_computable_bskBits_asymptotic_4n_sub_4_5 :
    ∀ K : ℕ, 1 ≤ K → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ (n r t : ℕ) (hMN : r * n ≤ N) (pLow : Fin n → Bool),
        Nat.Prime n ∧ Irreducible (monicPolyOfBits pLow) ∧
        let f : (Fin N → Bool) → Bool := padBoolFn hMN (bskFnBits pLow r t)
        ∀ C : B2Circuit N 1, (∀ x, C.eval x 0 = f x) →
          (4 * K - 1) * N ≤ K * C.size := by sorry

theorem universal_pair_farkas_le_4 {c γ α β : ℚ} (h : UniversalPairPotential c γ α β) :
    γ ≤ 4 := by sorry

theorem universal_pair_farkas_alpha_ge_4 {c α β : ℚ} (h : UniversalPairPotential c 4 α β) :
    4 ≤ α ∧ 8 ≤ 4 + α := by sorry

theorem triplet_pure_and_chain_5n_tight :
    PureANDChainTripletPotential 5 5 8 ∧
    (∀ γ α β₃, PureANDChainTripletPotential γ α β₃ → γ ≤ 5) ∧
    (∀ α β₃, PureANDChainTripletPotential 5 α β₃ → 5 ≤ α) := by sorry

theorem full_b2_hybrid_triplet_barrier_4n :
    FullB2HybridPairTripletPotential 4 4 2 6 ∧
    (∀ γ α β₂ β₃, FullB2HybridPairTripletPotential γ α β₂ β₃ → γ ≤ 4) ∧
    (∀ α β₂ β₃, FullB2HybridPairTripletPotential 4 α β₂ β₃ → 4 ≤ α) := by sorry

theorem extended_local_potential_barrier_4n :
    ExtendedLocalPotential 4 1 1 4 2 6 0 ∧
    (∀ γ wA wX α β₂ β₃ δ, ExtendedLocalPotential γ wA wX α β₂ β₃ δ → γ ≤ 4) := by sorry

end RhoFloor.Explicit4nAffineDisperserFloor
