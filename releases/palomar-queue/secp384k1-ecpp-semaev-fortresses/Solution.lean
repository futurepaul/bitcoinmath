module

public import Secp384k1Fortress.Model
import Secp384k1Fortress

/-!
# Solution Module for `secp384k1-ecpp-semaev-fortresses`

Exports complete, kernel-checked proofs of all 49 headline theorems stated in `Challenge.lean`
under the exact same declaration names and syntactically identical types in namespace
`Secp384k1Fortress`, strictly within `[propext, Classical.choice, Quot.sound]` and with zero
placeholders.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 2048

namespace Secp384k1Fortress

open scoped BigOperators Classical

/-! ## 7. Headline Statements (49 Unconditional Theorems) -/

/-! ### 7A. Unconditional Primality of All 18 Giant `secp384k1` Primes (19 Theorems) -/

/-- Primality of the 373-bit prime factor `q373_twistOpt` of `roasbeefTwistOptB11.n - 1`. -/
theorem q373_twistOpt_prime : Nat.Prime q373_twistOpt := Proofs.q373_twistOpt_prime

/-- Primality of the 384-bit group order `roasbeefTwistOptB11.n`. -/
theorem roasbeefTwistOptB11_n_prime : Nat.Prime roasbeefTwistOptB11.n := Proofs.roasbeefTwistOptB11_n_prime

/-- Primality of the 384-bit field prime `roasbeefTwistOptB11.p`. -/
theorem roasbeefTwistOptB11_p_prime : Nat.Prime roasbeefTwistOptB11.p := Proofs.roasbeefTwistOptB11_p_prime

/-- Primality of the 383-bit quadratic-twist prime `qTwRoasbeefTwistOpt`. -/
theorem qTwRoasbeefTwistOpt_prime : Nat.Prime qTwRoasbeefTwistOpt := Proofs.qTwRoasbeefTwistOpt_prime

/-- Primality of the 384-bit group order `callebtc384k1.n`. -/
theorem callebtc384k1_n_prime : Nat.Prime callebtc384k1.n := Proofs.callebtc384k1_n_prime

/-- Primality of the 384-bit field prime `callebtc384k1.p`. -/
theorem callebtc384k1_p_prime : Nat.Prime callebtc384k1.p := Proofs.callebtc384k1_p_prime

/-- Primality of the 383-bit quadratic-twist prime `qTwCallebtc`. -/
theorem qTwCallebtc_prime : Nat.Prime qTwCallebtc := Proofs.qTwCallebtc_prime

/-- Primality of the 279-bit sextic-twist `E₁` prime `q_calle_E1`. -/
theorem q_calle_E1_prime : Nat.Prime q_calle_E1 := Proofs.q_calle_E1_prime

/-- Primality of the 384-bit group order `roasbeefMain384k1.n`. -/
theorem roasbeefMain384k1_n_prime : Nat.Prime roasbeefMain384k1.n := Proofs.roasbeefMain384k1_n_prime

/-- Primality of the 384-bit field prime `roasbeefMain384k1.p`. -/
theorem roasbeefMain384k1_p_prime : Nat.Prime roasbeefMain384k1.p := Proofs.roasbeefMain384k1_p_prime

/-- Primality of the 383-bit quadratic-twist prime `qTwRoasbeefMain`. -/
theorem qTwRoasbeefMain_prime : Nat.Prime qTwRoasbeefMain := Proofs.qTwRoasbeefMain_prime

/-- Primality of the 384-bit group order `roasbeefSmallC384k1.n`. -/
theorem roasbeefSmallC384k1_n_prime : Nat.Prime roasbeefSmallC384k1.n := Proofs.roasbeefSmallC384k1_n_prime

/-- Primality of the 384-bit field prime `roasbeefSmallC384k1.p`. -/
theorem roasbeefSmallC384k1_p_prime : Nat.Prime roasbeefSmallC384k1.p := Proofs.roasbeefSmallC384k1_p_prime

/-- Primality of the 381-bit quadratic-twist prime `qTwRoasbeefSmallC`. -/
theorem qTwRoasbeefSmallC_prime : Nat.Prime qTwRoasbeefSmallC := Proofs.qTwRoasbeefSmallC_prime

/-- Primality of the 333-bit prime factor `q333_leanCert` of `roasbeefLeanCert384k1.n - 1`. -/
theorem q333_leanCert_prime : Nat.Prime q333_leanCert := Proofs.q333_leanCert_prime

/-- Primality of the 384-bit group order `roasbeefLeanCert384k1.n`. -/
theorem roasbeefLeanCert384k1_n_prime : Nat.Prime roasbeefLeanCert384k1.n := Proofs.roasbeefLeanCert384k1_n_prime

/-- Primality of the 384-bit field prime `roasbeefLeanCert384k1.p`. -/
theorem roasbeefLeanCert384k1_p_prime : Nat.Prime roasbeefLeanCert384k1.p := Proofs.roasbeefLeanCert384k1_p_prime

/-- Primality of the 367-bit quadratic-twist prime `qTwRoasbeefLeanCert`. -/
theorem qTwRoasbeefLeanCert_prime : Nat.Prime qTwRoasbeefLeanCert := Proofs.qTwRoasbeefLeanCert_prime

/-- Master bundle asserting unconditional primality of all 18 giant `279–384`-bit primes across
all five `secp384k1` candidates. -/
theorem all_secp384k1_eighteen_primes_certified :
    (∀ c ∈ allSecp384k1Candidates, Nat.Prime c.p ∧ Nat.Prime c.n) ∧
    Nat.Prime q373_twistOpt ∧
    Nat.Prime q333_leanCert ∧
    Nat.Prime qTwRoasbeefTwistOpt ∧
    Nat.Prime qTwCallebtc ∧
    Nat.Prime qTwRoasbeefMain ∧
    Nat.Prime qTwRoasbeefSmallC ∧
    Nat.Prime qTwRoasbeefLeanCert ∧
    Nat.Prime q_calle_E1 := Proofs.all_secp384k1_eighteen_primes_certified

/-! ### 7B. Concrete Base Points, Cofactor-1 `n < p` Hasse Closure, Cheon, Exact MOV, & Sharp Weil (17 Theorems) -/

/-- Exact scalar annihilation `c.n • G = 0` for the concrete base point on `roasbeefTwistOptB11`. -/
theorem roasbeefTwistOptB11_n_nsmul_G :
    HasOrderMultiplePoint roasbeefTwistOptB11 G_roasbeefTwistOptB11_x G_roasbeefTwistOptB11_y := Proofs.roasbeefTwistOptB11_n_nsmul_G_export

/-- Exact scalar annihilation `c.n • G = 0` for the concrete base point on `callebtc384k1`. -/
theorem callebtc384k1_n_nsmul_G :
    HasOrderMultiplePoint callebtc384k1 G_callebtc384k1_x G_callebtc384k1_y := Proofs.callebtc384k1_n_nsmul_G_export

/-- Exact scalar annihilation `c.n • G = 0` for the concrete base point on `roasbeefMain384k1`. -/
theorem roasbeefMain384k1_n_nsmul_G :
    HasOrderMultiplePoint roasbeefMain384k1 G_roasbeefMain384k1_x G_roasbeefMain384k1_y := Proofs.roasbeefMain384k1_n_nsmul_G_export

/-- Exact scalar annihilation `c.n • G = 0` for the concrete base point on `roasbeefSmallC384k1`. -/
theorem roasbeefSmallC384k1_n_nsmul_G :
    HasOrderMultiplePoint roasbeefSmallC384k1 G_roasbeefSmallC384k1_x G_roasbeefSmallC384k1_y := Proofs.roasbeefSmallC384k1_n_nsmul_G_export

/-- Exact scalar annihilation `c.n • G = 0` for the concrete base point on `roasbeefLeanCert384k1`. -/
theorem roasbeefLeanCert384k1_n_nsmul_G :
    HasOrderMultiplePoint roasbeefLeanCert384k1 G_roasbeefLeanCert384k1_x G_roasbeefLeanCert384k1_y := Proofs.roasbeefLeanCert384k1_n_nsmul_G_export

/-- Unconditional cofactor-1 group-order closure (`#E(𝔽_p) = c.n`, `h = 1`, `⟨G⟩ = ⊤`, and bijection
`ZMod c.n ≃ E(𝔽_p)`) across all five 384-bit `secp384k1` candidates (including all four `n < p` curves). -/
theorem all_five_secp384k1_cofactor_one_and_bijective :
    HasCofactorOneGenerator roasbeefTwistOptB11 G_roasbeefTwistOptB11_x G_roasbeefTwistOptB11_y ∧
    HasCofactorOneGenerator callebtc384k1 G_callebtc384k1_x G_callebtc384k1_y ∧
    HasCofactorOneGenerator roasbeefMain384k1 G_roasbeefMain384k1_x G_roasbeefMain384k1_y ∧
    HasCofactorOneGenerator roasbeefSmallC384k1 G_roasbeefSmallC384k1_x G_roasbeefSmallC384k1_y ∧
    HasCofactorOneGenerator roasbeefLeanCert384k1 G_roasbeefLeanCert384k1_x G_roasbeefLeanCert384k1_y := Proofs.all_five_secp384k1_cofactor_one_and_bijective_export

/-- Unconditional universal Cheon `n - 1` immunity floor (`> 2^186`) on `roasbeefTwistOptB11`. -/
theorem roasbeefTwistOptB11_cheon_nm1_floor_unconditional
    {d : ℕ} (hdvd : d ∣ roasbeefTwistOptB11.n - 1) :
    2 ^ 186 < cheonCost roasbeefTwistOptB11.n d ∧
    2 ^ 186 < cheonSDHCost roasbeefTwistOptB11.n d := Proofs.roasbeefTwistOptB11_cheon_nm1_floor_unconditional hdvd

/-- Unconditional `> 2^56×` Cheon separation (`roasbeefTwistOptB11` vs `callebtc384k1`). -/
theorem callebtc_vs_roasbeefTwistOptB11_cheon_separation_unconditional
    {d : ℕ} (hdvd : d ∣ roasbeefTwistOptB11.n - 1) :
    2 ^ 56 * cheonCost callebtc384k1.n d_calle_nm1 < cheonCost roasbeefTwistOptB11.n d := Proofs.callebtc_vs_roasbeefTwistOptB11_cheon_separation_unconditional hdvd

/-- Exact 383-bit MOV embedding degree on `roasbeefTwistOptB11`: `orderOf(p mod n) = (n - 1) / 2 > 2^382`. -/
theorem roasbeefTwistOptB11_embedding_degree_exact :
    orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) =
      (roasbeefTwistOptB11.n - 1) / 2 ∧
    2 ^ 382 < orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) := Proofs.roasbeefTwistOptB11_embedding_degree_exact

/-- Exact 382-bit doubling-orbit period on `roasbeefTwistOptB11`: `orderOf(2 mod n) = (n - 1) / 4 > 2^381`. -/
theorem roasbeefTwistOptB11_doubling_order_exact :
    orderOf (2 : ZMod roasbeefTwistOptB11.n) = (roasbeefTwistOptB11.n - 1) / 4 ∧
    2 ^ 381 < orderOf (2 : ZMod roasbeefTwistOptB11.n) := Proofs.roasbeefTwistOptB11_doubling_order_exact

/-- Exact 383-bit MOV embedding degree on `roasbeefLeanCert384k1`: `orderOf(p mod n) = (n - 1) / 2 > 2^382`. -/
theorem roasbeefLeanCert384k1_embedding_degree_exact :
    orderOf (roasbeefLeanCert384k1.p : ZMod roasbeefLeanCert384k1.n) =
      (roasbeefLeanCert384k1.n - 1) / 2 ∧
    2 ^ 382 < orderOf (roasbeefLeanCert384k1.p : ZMod roasbeefLeanCert384k1.n) := Proofs.roasbeefLeanCert384k1_embedding_degree_exact

/-- Exact 383-bit doubling-orbit period on `roasbeefLeanCert384k1`: `orderOf(2 mod n) = (n - 1) / 3 > 2^382`. -/
theorem roasbeefLeanCert384k1_doubling_order_exact :
    orderOf (2 : ZMod roasbeefLeanCert384k1.n) = (roasbeefLeanCert384k1.n - 1) / 3 ∧
    2 ^ 382 < orderOf (2 : ZMod roasbeefLeanCert384k1.n) := Proofs.roasbeefLeanCert384k1_doubling_order_exact

/-- Unconditional sharp Weil additive exponential-sum bound (`≤ 4√p` / `≤ 3√p`) on `roasbeefTwistOptB11`. -/
theorem roasbeefTwistOptB11_expSum_sharp_weil :
    SatisfiesSharpWeil roasbeefTwistOptB11.p roasbeefTwistOptB11.n 0
      (roasbeefTwistOptB11.b : ZMod roasbeefTwistOptB11.p)
      G_roasbeefTwistOptB11_x G_roasbeefTwistOptB11_y := Proofs.roasbeefTwistOptB11_expSum_sharp_weil_export

/-- Unconditional sharp Weil additive exponential-sum bound (`≤ 4√p` / `≤ 3√p`) on `callebtc384k1`. -/
theorem callebtc384k1_expSum_sharp_weil :
    SatisfiesSharpWeil callebtc384k1.p callebtc384k1.n 0
      (callebtc384k1.b : ZMod callebtc384k1.p)
      G_callebtc384k1_x G_callebtc384k1_y := Proofs.callebtc384k1_expSum_sharp_weil_export

/-- Unconditional sharp Weil additive exponential-sum bound (`≤ 4√p` / `≤ 3√p`) on `roasbeefMain384k1`. -/
theorem roasbeefMain384k1_expSum_sharp_weil :
    SatisfiesSharpWeil roasbeefMain384k1.p roasbeefMain384k1.n 0
      (roasbeefMain384k1.b : ZMod roasbeefMain384k1.p)
      G_roasbeefMain384k1_x G_roasbeefMain384k1_y := Proofs.roasbeefMain384k1_expSum_sharp_weil_export

/-- Unconditional sharp Weil additive exponential-sum bound (`≤ 4√p` / `≤ 3√p`) on `roasbeefSmallC384k1`. -/
theorem roasbeefSmallC384k1_expSum_sharp_weil :
    SatisfiesSharpWeil roasbeefSmallC384k1.p roasbeefSmallC384k1.n 0
      (roasbeefSmallC384k1.b : ZMod roasbeefSmallC384k1.p)
      G_roasbeefSmallC384k1_x G_roasbeefSmallC384k1_y := Proofs.roasbeefSmallC384k1_expSum_sharp_weil_export

/-- Unconditional sharp Weil additive exponential-sum bound (`≤ 4√p` / `≤ 3√p`) on `roasbeefLeanCert384k1`. -/
theorem roasbeefLeanCert384k1_expSum_sharp_weil :
    SatisfiesSharpWeil roasbeefLeanCert384k1.p roasbeefLeanCert384k1.n 0
      (roasbeefLeanCert384k1.b : ZMod roasbeefLeanCert384k1.p)
      G_roasbeefLeanCert384k1_x G_roasbeefLeanCert384k1_y := Proofs.roasbeefLeanCert384k1_expSum_sharp_weil_export

/-! ### 7C. Unconditional Radix-2 Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) Direct Dynamic PC Floors (3 Theorems) -/

/-- Exact 384-bit dense Macaulay layer-width binomial lower bounds and sparse PC size thresholds. -/
theorem secp384k1_macaulay_and_sparse_arithmetic :
    2 ^ 208 < Nat.choose 256 67 ∧
    2 ^ 204 < Nat.choose 288 58 ∧
    2 ^ 43 < (17046077302411 : ℕ) ∧
    2 ^ 64 < (26981184434653034496 : ℕ) := Proofs.secp384k1_macaulay_and_sparse_arithmetic

/-- Unconditional radix-2 Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) direct dynamic PC lockout,
dense Macaulay layer counts, sparse PC monomial-size lower bounds, and exact `S₄` leading-coefficient /
discriminant identities on literal `roasbeefTwistOptB11`. -/
theorem roasbeefTwistOptB11_semaev_pc_floor :
    (2 ^ 208 < Nat.choose 256 67 ∧ 2 ^ 204 < Nat.choose 288 58) ∧
    (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 128), Fin 2 → ZMod roasbeefTwistOptB11.p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ : ZMod roasbeefTwistOptB11.p) (w : ∀ _ : Fin 2, Fin 128 → ZMod roasbeefTwistOptB11.p)
       (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 2) (_ : Fin 128), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem (11 : ZMod roasbeefTwistOptB11.p))
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
      ¬ TotalDegPC (k := fun _ => 128) hB2 rem 66 P (mBoxOne (k := fun _ => 128) hB2) ∧
      ¬ MultidegPC (k := fun _ => 128) hB2 rem ![64, 64] P (mBoxOne (k := fun _ => 128) hB2) ∧
      ∀ L, PCStep (k := fun _ => 128) hB2 rem P L → mBoxOne (k := fun _ => 128) hB2 ∈ L →
        17046077302411 ≤ proofMonomialSize L) ∧
    (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 96), Fin 2 → ZMod roasbeefTwistOptB11.p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ c₂ : ZMod roasbeefTwistOptB11.p) (w : ∀ _ : Fin 3, Fin 96 → ZMod roasbeefTwistOptB11.p)
       (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 3) (_ : Fin 96), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem (11 : ZMod roasbeefTwistOptB11.p))
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
        (boxConst hB2 rem xR)).val
      ¬ TotalDegPC (k := fun _ => 96) hB2 rem 57 P (mBoxOne (k := fun _ => 96) hB2) ∧
      ¬ MultidegPC (k := fun _ => 96) hB2 rem ![49, 49, 49] P (mBoxOne (k := fun _ => 96) hB2) ∧
      ∀ L, PCStep (k := fun _ => 96) hB2 rem P L → mBoxOne (k := fun _ => 96) hB2 ∈ L →
        26981184434653034496 ≤ proofMonomialSize L) ∧
    (∀ x₁ x₂ x₄ : ZMod roasbeefTwistOptB11.p,
      (semaevS4Coeffs (0 : ZMod roasbeefTwistOptB11.p) (11 : ZMod roasbeefTwistOptB11.p) x₁ x₂ x₄).1 =
        semaevS3 (0 : ZMod roasbeefTwistOptB11.p) (11 : ZMod roasbeefTwistOptB11.p) x₁ x₂ x₄ ^ 2 ∧
      let (c₄, c₃, c₂, c₁, c₀) :=
        semaevS4Coeffs (0 : ZMod roasbeefTwistOptB11.p) (11 : ZMod roasbeefTwistOptB11.p) x₁ x₂ x₄
      let θ₁ := semaevS4ResolventRoot 0 (11 : ZMod roasbeefTwistOptB11.p) x₁ x₂ x₄
      let θ₂ := semaevS4ResolventRoot 0 (11 : ZMod roasbeefTwistOptB11.p) x₁ x₄ x₂
      let θ₃ := semaevS4ResolventRoot 0 (11 : ZMod roasbeefTwistOptB11.p) x₂ x₄ x₁
      quarticDisc c₄ c₃ c₂ c₁ c₀ = ((θ₁ - θ₂) * (θ₂ - θ₃) * (θ₃ - θ₁)) ^ 2) := Proofs.roasbeefTwistOptB11_semaev_pc_floor

/-- Simultaneous unconditional radix-2 Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) direct dynamic PC
lockout across all five 384-bit `secp384k1` candidates. -/
theorem all_secp384k1_semaev_pc_and_macaulay_floors :
    (2 ^ 208 < Nat.choose 256 67 ∧ 2 ^ 204 < Nat.choose 288 58) ∧
    (∀ c ∈ allSecp384k1Candidates,
      ∃ _ : Fact c.p.Prime,
        (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 128), Fin 2 → ZMod c.p)
           (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
           (xR c₀ c₁ : ZMod c.p) (w : ∀ _ : Fin 2, Fin 128 → ZMod c.p)
           (_hw : ∀ i j, w i j ≠ 0),
          let hB2 : ∀ (_ : Fin 2) (_ : Fin 128), 1 ≤ (2 : ℕ) := fun _ _ => by omega
          let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem (c.b : ZMod c.p))
            (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
          ¬ TotalDegPC (k := fun _ => 128) hB2 rem 66 P (mBoxOne (k := fun _ => 128) hB2) ∧
          ¬ MultidegPC (k := fun _ => 128) hB2 rem ![64, 64] P (mBoxOne (k := fun _ => 128) hB2) ∧
          ∀ L, PCStep (k := fun _ => 128) hB2 rem P L → mBoxOne (k := fun _ => 128) hB2 ∈ L →
            17046077302411 ≤ proofMonomialSize L) ∧
        (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 96), Fin 2 → ZMod c.p)
           (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
           (xR c₀ c₁ c₂ : ZMod c.p) (w : ∀ _ : Fin 3, Fin 96 → ZMod c.p)
           (_hw : ∀ i j, w i j ≠ 0),
          let hB2 : ∀ (_ : Fin 3) (_ : Fin 96), 1 ≤ (2 : ℕ) := fun _ _ => by omega
          let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem (c.b : ZMod c.p))
            (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
            (boxConst hB2 rem xR)).val
          ¬ TotalDegPC (k := fun _ => 96) hB2 rem 57 P (mBoxOne (k := fun _ => 96) hB2) ∧
          ¬ MultidegPC (k := fun _ => 96) hB2 rem ![49, 49, 49] P (mBoxOne (k := fun _ => 96) hB2) ∧
          ∀ L, PCStep (k := fun _ => 96) hB2 rem P L → mBoxOne (k := fun _ => 96) hB2 ∈ L →
            26981184434653034496 ≤ proofMonomialSize L)) := Proofs.all_secp384k1_semaev_pc_and_macaulay_floors

/-! ### 7D. Zero-Hypothesis `roasbeefTwistOptB11` Seven-Shield Semaev PC Fortress & Companions (4 Theorems) -/

/-- Unconditional plain (`m = 1`) affine-query GGM `> 2^191` query floor on `roasbeefTwistOptB11`. -/
theorem roasbeefTwistOptB11_plain_ggm_unconditional
    {q : ℕ} (A : PlainGenericAdv roasbeefTwistOptB11.n q)
    (hprob : roasbeefTwistOptB11.n ≤ 2 * plainWinCount A) :
    2 ^ 191 < q := Proofs.roasbeefTwistOptB11_plain_ggm_unconditional A hprob

/-- Unconditional GLV-6 orbit-equivariant GGM `> 2^190` query floor on `roasbeefTwistOptB11`. -/
theorem roasbeefTwistOptB11_glv6_ggm_unconditional
    {q : ℕ} (A : GLVGenericAdv roasbeefTwistOptB11.n q)
    (hprob : roasbeefTwistOptB11.n ≤ 2 * glvWinCount (glvRoasbeefTwistOptB11.lam : ZMod roasbeefTwistOptB11.n) A) :
    2 ^ 190 < q := Proofs.roasbeefTwistOptB11_glv6_ggm_unconditional A hprob

/-- Unconditional Auxiliary-Input GGM `S · T²` precomputation vise on `roasbeefTwistOptB11`. -/
theorem roasbeefTwistOptB11_ai_ggm_unconditional
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = roasbeefTwistOptB11.n)
    {S T : ℕ} (A : AIGenericAdversary roasbeefTwistOptB11.n L S T)
    (hprob : roasbeefTwistOptB11.n.factorial * roasbeefTwistOptB11.n ≤ 2 * aiTotalWinCount A) :
    (roasbeefTwistOptB11.n ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
    (S ≤ T → 2 ^ 126 < T) ∧
    (S ≤ 2 ^ 64 → 2 ^ 157 < T) ∧
    (S = 0 → 2 ^ 189 < T) := Proofs.roasbeefTwistOptB11_ai_ggm_unconditional hcardL A hprob

/-- Capstone 1: Zero-hypothesis Seven-Shield Semaev PC Fortress for `roasbeefTwistOptB11`. -/
theorem roasbeefTwistOptB11_seven_shield_semaev_pc_fortress :
    ((Nat.Prime roasbeefTwistOptB11.p ∧ Nat.Prime roasbeefTwistOptB11.n ∧
      Nat.Prime q373_twistOpt ∧ Nat.Prime qTwRoasbeefTwistOpt) ∧
     AlgebraicCoreValid roasbeefTwistOptB11 ∧
     GLVCubeRootValid roasbeefTwistOptB11 glvRoasbeefTwistOptB11 ∧
     (roasbeefTwistOptB11.n < roasbeefTwistOptB11.p ∧
      HasCofactorOneGenerator roasbeefTwistOptB11 G_roasbeefTwistOptB11_x G_roasbeefTwistOptB11_y) ∧
     SatisfiesSharpWeil roasbeefTwistOptB11.p roasbeefTwistOptB11.n 0
       (roasbeefTwistOptB11.b : ZMod roasbeefTwistOptB11.p)
       G_roasbeefTwistOptB11_x G_roasbeefTwistOptB11_y) ∧
    ((∀ (q : ℕ) (A : GLVGenericAdv roasbeefTwistOptB11.n q),
        roasbeefTwistOptB11.n ≤
          2 * glvWinCount (glvRoasbeefTwistOptB11.lam : ZMod roasbeefTwistOptB11.n) A →
        2 ^ 190 < q) ∧
     2 ^ 63 * Nat.sqrt secp256k1.n < Nat.sqrt roasbeefTwistOptB11.n) ∧
    (∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = roasbeefTwistOptB11.n →
      ∀ (S T : ℕ) (A : AIGenericAdversary roasbeefTwistOptB11.n L S T),
        roasbeefTwistOptB11.n.factorial * roasbeefTwistOptB11.n ≤ 2 * aiTotalWinCount A →
        (roasbeefTwistOptB11.n ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
        (S ≤ T → 2 ^ 126 < T) ∧ (S ≤ 2 ^ 64 → 2 ^ 157 < T) ∧ (S = 0 → 2 ^ 189 < T)) ∧
    (2 ^ 127 * secp256k1.n < roasbeefTwistOptB11.n) ∧
    ((∀ d : ℕ, d ∣ roasbeefTwistOptB11.n - 1 →
        2 ^ 186 < cheonCost roasbeefTwistOptB11.n d ∧
        2 ^ 186 < cheonSDHCost roasbeefTwistOptB11.n d ∧
        2 ^ 56 * cheonCost callebtc384k1.n d_calle_nm1 < cheonCost roasbeefTwistOptB11.n d) ∧
     orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) = (roasbeefTwistOptB11.n - 1) / 2 ∧
     2 ^ 382 < orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) ∧
     orderOf (2 : ZMod roasbeefTwistOptB11.n) = (roasbeefTwistOptB11.n - 1) / 4 ∧
     2 ^ 381 < orderOf (2 : ZMod roasbeefTwistOptB11.n)) ∧
    ((3 : ℤ) ∣ roasbeefTwistOptB11.twistE3 ∧
     roasbeefTwistOptB11.quadTwistOrder = 3 * qTwRoasbeefTwistOpt ∧
     2 ^ 382 < qTwRoasbeefTwistOpt ∧
     2 ^ 191 < Nat.sqrt qTwRoasbeefTwistOpt ∧
     2 ^ 81 * Nat.sqrt (secp256k1.quadTwistOrder / 114286177161) <
       Nat.sqrt (roasbeefTwistOptB11.quadTwistOrder / 3)) ∧
    ((2 ^ 208 < Nat.choose 256 67 ∧ 2 ^ 204 < Nat.choose 288 58) ∧
     (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 128), Fin 2 → ZMod roasbeefTwistOptB11.p)
        (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
        (xR c₀ c₁ : ZMod roasbeefTwistOptB11.p) (w : ∀ _ : Fin 2, Fin 128 → ZMod roasbeefTwistOptB11.p)
        (_hw : ∀ i j, w i j ≠ 0),
       let hB2 : ∀ (_ : Fin 2) (_ : Fin 128), 1 ≤ (2 : ℕ) := fun _ _ => by omega
       let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem (11 : ZMod roasbeefTwistOptB11.p))
         (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
       ¬ TotalDegPC (k := fun _ => 128) hB2 rem 66 P (mBoxOne (k := fun _ => 128) hB2) ∧
       ∀ L, PCStep (k := fun _ => 128) hB2 rem P L → mBoxOne (k := fun _ => 128) hB2 ∈ L →
         17046077302411 ≤ proofMonomialSize L) ∧
     (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 96), Fin 2 → ZMod roasbeefTwistOptB11.p)
        (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
        (xR c₀ c₁ c₂ : ZMod roasbeefTwistOptB11.p) (w : ∀ _ : Fin 3, Fin 96 → ZMod roasbeefTwistOptB11.p)
        (_hw : ∀ i j, w i j ≠ 0),
       let hB2 : ∀ (_ : Fin 3) (_ : Fin 96), 1 ≤ (2 : ℕ) := fun _ _ => by omega
       let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem (11 : ZMod roasbeefTwistOptB11.p))
         (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
         (boxConst hB2 rem xR)).val
       ¬ TotalDegPC (k := fun _ => 96) hB2 rem 57 P (mBoxOne (k := fun _ => 96) hB2) ∧
       ∀ L, PCStep (k := fun _ => 96) hB2 rem P L → mBoxOne (k := fun _ => 96) hB2 ∈ L →
         26981184434653034496 ≤ proofMonomialSize L) ∧
     (∀ (F W₂ W₃ : ℕ), 0 < F →
       2 * roasbeefTwistOptB11.n ≤ F * (W₂ - F ^ 2) → F ^ 2 ≤ W₂ →
       6 * roasbeefTwistOptB11.n ≤ F ^ 2 * (W₃ - F ^ 2) → F ^ 2 ≤ W₃ →
       27 * roasbeefTwistOptB11.n ^ 2 ≤ W₂ ^ 3 ∧ 24 * roasbeefTwistOptB11.n ≤ W₃ ^ 2)) := Proofs.roasbeefTwistOptB11_seven_shield_semaev_pc_fortress

/-! ### 7E. Zero-Hypothesis `NIST P-521` Seven-Shield Semaev PC Fortress & Companions (5 Theorems) -/

/-- Unconditional `> 2^128` MOV embedding-degree lower bound on `NIST P-521`. -/
theorem p521_embedding_degree_ge_2_128_unconditional :
    474718379618795181125750633442638777134 ∣ orderOf (p521_p : ZMod p521_n) ∧
    2 ^ 128 < orderOf (p521_p : ZMod p521_n) := Proofs.p521_embedding_degree_ge_2_128_unconditional

/-- Unconditional `> 2^93` quadratic-twist MOV embedding-degree lower bound on `NIST P-521`. -/
theorem p521_twist_embedding_degree_ge_2_93_unconditional :
    p521_q_twist - 1 =
      2 * 3 * 2389 * 377593 * p521_qtw_m1_q64 * p521_qtw_m1_q365 ∧
    15457637284392651583967641739 ∣ orderOf (p521_p : ZMod p521_q_twist) ∧
    2 ^ 93 < orderOf (p521_p : ZMod p521_q_twist) := Proofs.p521_twist_embedding_degree_ge_2_93_unconditional

/-- Unconditional plain (`m = 1`) affine-query GGM `> 2^260` query floor on `NIST P-521`. -/
theorem p521_plain_ggm_half_gt_2pow260
    {q : ℕ} (A : PlainGenericAdv p521_n q)
    (hprob : p521_n ≤ 2 * plainWinCount A) :
    2 ^ 260 < q := Proofs.p521_plain_ggm_half_gt_2pow260 A hprob

/-- Unconditional Auxiliary-Input GGM `S · T²` precomputation vise on `NIST P-521`. -/
theorem p521_ai_ggm_floors
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = p521_n)
    {S T : ℕ} (A : AIGenericAdversary p521_n L S T)
    (hprob : p521_n.factorial * p521_n ≤ 2 * aiTotalWinCount A) :
    (p521_n ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
    (S ≤ T → 2 ^ 172 < T) ∧
    (S ≤ 2 ^ 64 → 2 ^ 226 < T) ∧
    (S = 0 → 2 ^ 258 < T) := Proofs.p521_ai_ggm_floors hcardL A hprob

/-- Capstone 2: Zero-hypothesis Seven-Shield Semaev PC Fortress for `NIST P-521`. -/
theorem nist_p521_seven_shield_semaev_pc_fortress :
    ((Nat.Prime p521_p ∧ Nat.Prime p521_n ∧ Nat.Prime p521_q_twist ∧
      Nat.Prime p521_nm1_p391 ∧ Nat.Prime p521_qtw_m1_q365 ∧ Nat.Prime p521_cm_q277) ∧
     HasShortWeierstrassCofactorOne p521_p p521_n (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_Gx p521_Gy ∧
     (p521_n ≠ p521_p ∧ p521_trace ≠ 0 ∧ p521_trace ≠ 1 ∧ p521_trace ^ 2 < 4 * (p521_p : ℤ)) ∧
     (drand48BytesNat 20 (drand48Step^[20 * 1135] (871002724 * 2 ^ 16 + 0x330E)) 0 = p521_seed_bytes_nat) ∧
     Squarefree (4 * p521_p - (p521_p + 1 - p521_n) ^ 2)) ∧
    ((orderOf (p521_p : ZMod p521_n) = (p521_n - 1) / 4 ∧ 2 ^ 518 < orderOf (p521_p : ZMod p521_n)) ∧
     (orderOf (2 : ZMod p521_n) = (p521_n - 1) / 2 ∧ 2 ^ 519 < orderOf (2 : ZMod p521_n)) ∧
     (orderOf (p521_p : ZMod p521_q_twist) = (p521_q_twist - 1) / 6 ∧
      2 ^ 457 < orderOf (p521_p : ZMod p521_q_twist)) ∧
     orderOf (2 : ZMod p521_q_twist) = p521_q_twist - 1 ∧
     2 ^ 460 < p521_q_twist) ∧
    SatisfiesSharpWeil p521_p p521_n (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_Gx p521_Gy ∧
    ((∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = p521_n →
        ∀ (S T : ℕ) (A : AIGenericAdversary p521_n L S T),
          p521_n.factorial * p521_n ≤ 2 * aiTotalWinCount A →
          (p521_n ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
          (S ≤ T → 2 ^ 172 < T) ∧ (S ≤ 2 ^ 64 → 2 ^ 226 < T) ∧ (S = 0 → 2 ^ 258 < T)) ∧
     2 ^ 265 * secp256k1.n < p521_n ∧
     2 ^ 137 * roasbeefTwistOptB11.n < p521_n) ∧
    ((∀ x₁ x₂ x₃ : ZMod p521_p,
        semaevS3 (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₃ =
          ∑ m : Fin 5,
            (p521S3Weight m : ZMod p521_p) *
              ((x₁ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3)) *
              ((x₂ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3)) *
              ((x₃ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3))) ∧
     (∀ x₁ x₂ x₄ : ZMod p521_p,
        (semaevS4Coeffs (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄).1 =
          semaevS3 (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄ ^ 2 ∧
        let (c₄, c₃, c₂, c₁, c₀) :=
          semaevS4Coeffs (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄
        let θ₁ := semaevS4ResolventRoot (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄
        let θ₂ := semaevS4ResolventRoot (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₄ x₂
        let θ₃ := semaevS4ResolventRoot (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₂ x₄ x₁
        quarticDisc c₄ c₃ c₂ c₁ c₀ = ((θ₁ - θ₂) * (θ₂ - θ₃) * (θ₃ - θ₁)) ^ 2)) ∧
    ((2 ^ 282 < Nat.choose 348 90 ∧ 2 ^ 271 < Nat.choose 390 75) ∧
     (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 174), Fin 2 → ZMod p521_p)
        (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
        (xR c₀ c₁ : ZMod p521_p) (w : ∀ _ : Fin 2, Fin 174 → ZMod p521_p)
        (_hw : ∀ i j, w i j ≠ 0),
       let hB2 : ∀ (_ : Fin 2) (_ : Fin 174), 1 ≤ (2 : ℕ) := fun _ _ => by omega
       let P := (semaevS3 (boxConst hB2 rem (-3 : ZMod p521_p)) (boxConst hB2 rem (p521_b : ZMod p521_p))
         (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
       ¬ TotalDegPC (k := fun _ => 174) hB2 rem 89 P (mBoxOne (k := fun _ => 174) hB2) ∧
       ∀ L, PCStep (k := fun _ => 174) hB2 rem P L → mBoxOne (k := fun _ => 174) hB2 ∈ L →
         482106187488880783 ≤ proofMonomialSize L) ∧
     (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 130), Fin 2 → ZMod p521_p)
        (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
        (xR c₀ c₁ c₂ : ZMod p521_p) (w : ∀ _ : Fin 3, Fin 130 → ZMod p521_p)
        (_hw : ∀ i j, w i j ≠ 0),
       let hB2 : ∀ (_ : Fin 3) (_ : Fin 130), 1 ≤ (2 : ℕ) := fun _ _ => by omega
       let P := (semaevS4 (boxConst hB2 rem (-3 : ZMod p521_p)) (boxConst hB2 rem (p521_b : ZMod p521_p))
         (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
         (boxConst hB2 rem xR)).val
       ¬ TotalDegPC (k := fun _ => 130) hB2 rem 74 P (mBoxOne (k := fun _ => 130) hB2) ∧
       ∀ L, PCStep (k := fun _ => 130) hB2 rem P L → mBoxOne (k := fun _ => 130) hB2 ∈ L →
         1477294451229287448576 ≤ proofMonomialSize L) ∧
     (∀ (F W₂ W₃ : ℕ), 0 < F →
       2 * p521_n ≤ F * (W₂ - F ^ 2) → F ^ 2 ≤ W₂ →
       6 * p521_n ≤ F ^ 2 * (W₃ - F ^ 2) → F ^ 2 ≤ W₃ →
       27 * p521_n ^ 2 ≤ W₂ ^ 3 ∧ 24 * p521_n ≤ W₃ ^ 2)) ∧
    ((∀ k r : ZMod p521_n,
        ∑ c ∈ Finset.univ.filter (fun c : ZMod p521_n => c ≠ 0),
          ‖shorCosetQft2D p521_n k r c (c * k)‖ ^ 2 = ((p521_n : ℝ) - 1) / (p521_n : ℝ)) ∧
     1 - (1 : ℝ) / (2 ^ 520 : ℝ) < ((p521_n : ℝ) - 1) / (p521_n : ℝ) ∧
     rnslLogicalQubits 521 10 = 4719 ∧
     500 * 521 ^ 3 < 2 ^ 37 ∧
     2 ^ 26 * (500 * 521 ^ 3) < 2 ^ 63 ∧
     2 ^ 90 * (500 * 521 ^ 3) < 2 ^ 127) := Proofs.nist_p521_seven_shield_semaev_pc_fortress

/-! ### 7F. Cross-Curve Unconditional Numeric Ladder (1 Theorem) -/

/-- Capstone 3: Cross-curve unconditional numeric ladder (`secp256k1 → roasbeefTwistOptB11 → NIST P-521`). -/
theorem secp256k1_secp384k1_p521_unconditional_ladder :
    (Nat.Prime secp256k1.p ∧ Nat.Prime secp256k1.n ∧ Nat.Prime secp256k1_q_twist ∧
     Nat.Prime roasbeefTwistOptB11.p ∧ Nat.Prime roasbeefTwistOptB11.n ∧ Nat.Prime qTwRoasbeefTwistOpt ∧
     Nat.Prime p521_p ∧ Nat.Prime p521_n ∧ Nat.Prime p521_q_twist) ∧
    (2 ^ 127 * secp256k1.n < roasbeefTwistOptB11.n ∧
     2 ^ 137 * roasbeefTwistOptB11.n < p521_n ∧
     2 ^ 163 * secp256k1_q_twist < qTwRoasbeefTwistOpt ∧
     2 ^ 77 * qTwRoasbeefTwistOpt < p521_q_twist) ∧
    (2 ^ 139 < Nat.choose 170 46 ∧
     2 ^ 208 < Nat.choose 256 67 ∧
     2 ^ 282 < Nat.choose 348 90 ∧
     2 ^ 141 < Nat.choose 192 42 ∧
     2 ^ 204 < Nat.choose 288 58 ∧
     2 ^ 271 < Nat.choose 390 75) ∧
    ((1979791181 : ℕ) < 17046077302411 ∧
     (17046077302411 : ℕ) < 482106187488880783 ∧
     (123121431443729940 : ℕ) < 26981184434653034496 ∧
     (26981184434653034496 : ℕ) < 1477294451229287448576) := Proofs.secp256k1_secp384k1_p521_unconditional_ladder

end Secp384k1Fortress
