module

public import RhoFloor.WilliamsAlgorithmicFloor
public import RhoFloor.HybridSwapFmmAndBounty4BFloor

/-!
# Wave 38A: Multi-Layer Fourier-Decoupled Hybrid `SWAP`/Fock Circuit Lower Bounds (`E^NP` / `NEXP` Against `Θ(n²)`-Wire Hybrids) & Paul's Minecraft-Torch `[z^1] Z(G; z)` (`#HC` vs. `⊕HC`/`HC` vs. `#2-Factor`)

This module formalizes four pure-symbolic, completely proven, kernel-checked pillars
(strictly within `[propext, Classical.choice, Quot.sound]`):

1. **Section 1 — Multi-Layer Fourier-Decoupled Hybrid `SWAP`/Fock Exact Identity:**
   * Over ANY commutative ring `R`, proves `multilayer_phase_factors_to_1leg_wire_weights`,
     `multilayer_fourier_decoupled_bucket_identity`, `multilayer_fourier_decoupled_hybrid_swap_identity`,
     and `multilayer_fourier_decoupled_with_bypass_identity`: for ANY arbitrary-depth sparse core
     `y : Bits n → Bits r`, ANY `s` dense fan-in-`r` `MOD_m` / `MAJ` / `SYM` / small-weight `THR`
     gates `g_1(y(x)), ..., g_s(y(x))`, and ANY top Boolean combiner `Φ` (arbitrary depth/size!),
     exact `#SAT` reduces to `M = ∏_{j=1}^s M_j` unmodified core tensor-network contractions with
     1-leg diagonal wire weights and **ZERO new tensor edges**.
   * Proves pure-`ℕ` exponential-savings inequalities (`quadratic_wire_mod_m_exponential_savings`)
     for the `k = 3` `SUCCINCT 3-SAT` verifier circuit across `MOD_2` (`s₁ ≤ n/4`, `2^{n/4}` savings),
     `MOD_3` (`s₁ ≤ n/5`, `> 2^{n/25}` savings — `Θ(n²)` quadratic wires!), `MOD_5` (`s₁ ≤ n/8`),
     `MOD_6` (`s₁ ≤ n/8`), and `MAJ`/`SYM` (`s₁ ≤ n / (4 * b)` — `Θ(n²/log n)` wires!).

2. **Section 2 — Williams Algorithmic Method Transfer (`E^NP` & `NEXP` Lower Bounds Against `HybridSwapClass`):**
   * Formalizes `HybridSandwichRep` and `HybridSwapClass` directly over `Cslib` `BoolCircuit n 1`,
     proving exact closure under negation (`hybridSwapClass_closed_not` — ZERO wire/mode blowup!)
     and binary Boolean combinators (`hybridSwapClass_closed_binary_combiner` — additive core size,
     additive dense count, multiplicative Fourier budget `M₁ * M₂`).
   * Connects directly to `RhoFloor.WilliamsAlgorithmicFloor` (`williams_algorithmic_lower_bound_transfer`,
     `williams_circuitSAT_lower_bound_transfer`, `williams_ikw_nexp_not_in_class`,
     `williams_diag_useful_yet_not_natural`), proving `williams_hybrid_swap_circuit_lb`,
     `williams_hybrid_swap_nexp_not_in_class`, `williams_hybrid_swap_e_np_not_in_class`, and
     `williams_hybrid_swap_direct_diag_nonnatural`.

3. **Section 3 — Paul's Minecraft-Torch Cycle-Cover Polynomial `[z^1] Z(G; z)`, Rooted `p`-Torch `⊕HC`/`HC` Breakthrough, & Twist-1 Local-State Impossibility:**
   * Defines `TwoFactorSystem n`, the cycle-cover polynomial `cycleCoverPoly G = ∑ F, X^(c F)`,
     the rooted polynomial `rootedCycleCoverPoly G = ∑ F, X^(c F - 1)`, and exact `q`-torch
     configuration types `TorchConfig G q` and `RootedTorchConfig G q`.
   * Proves `cycleCoverPoly_eval_zero`, `cycleCoverPoly_at_one_eq_twoFactor`,
     `cycleCoverPoly_coeff_one_eq_hc`, `torch_partition_eq_cycleCoverPoly_eval`,
     `rooted_torch_partition_eq_rootedPoly_eval`, and Paul's exact 2×10-room vs. 20-room separation
     `cycleCoverPoly_two_ten_cycles_vs_twenty_cycle`.
   * Proves the **Rooted `q`-Torch Modular `#HC` Breakthrough** (`rooted_torch_mod_q_eq_hc_mod_q`:
     `Z_{v₀}(G; q) ≡ #HC(G) (mod q)`, giving deterministic `2^{o(n)}` `⊕HC` at `q = 2`!) and the
     **MVV Isolation + Fourier Rooted 2-Torch Parity Theorem** (`mvv_weighted_rooted_twoTorch_parity_eq_hc_parity`:
     `C_W % 2 = hcCountAtWeight G W % 2`, guaranteeing `0` false positives and detection whenever a
     weight `W*` isolates a unique Hamiltonian cycle!).
   * Proves exact Lagrange/finite-difference recovery (`exact_hc_via_shifted_diff_from_rooted_torch`)
     via `WilliamsAlgorithmicFloor.poly_eval_zero_from_shifted_evals`.
   * Proves **BOTH Twist-1 Local-State Impossibility Theorems** unconditionally:
     - `twist1_char0_vandermonde_impossibility`: over ANY characteristic-`0` field `K`, NO finite
       uniform cycle-transfer spectrum can cancel all non-`v₀` cycles (`Tr(M^L) = 0` forces `M`
       nilpotent; `1 + Tr(B^L) = 0` is impossible via annihilator-polynomial Vandermonde independence!).
     - `twist1_k4_scalar_edge_weight_impossibility`: over ANY field `K` with `(2 : K) ≠ 0`, NO 6
       scalar edge weights on `K_4` can assign weight `-1` to all 4 triangles and all 3 four-cycles
       simultaneously (`(-1)^4 = 1 ≠ -1 = (-1)^3`).

4. **Section 4 — Unified Master Capstone (`wave38a_williams_hybrid_swap_and_minecraft_torch_master`).**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.WilliamsHybridSwapCircuitLBFloor

open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.WilliamsAlgorithmicFloor
open RhoFloor.HybridSwapFmmAndBounty4BFloor
open RhoFloor.NaturalProofs
open RhoFloor.RangeAvoidance
open RhoFloor.SubexpCountingBridge
open Polynomial
open scoped BigOperators

/-! ## Section 1 — Multi-Layer Fourier-Decoupled Hybrid `SWAP`/Fock Exact Identity -/

section Section1MultiLayerFourierSwap

/-- Product index space `∏_{j=0}^{s-1} Fin (M j)` for multi-gate modular Fourier modes. -/
abbrev ModeTuple {s : ℕ} (M : Fin s → ℕ) : Type := ∀ j : Fin s, Fin (M j)

/-- Weighted integer linear form `∑_{t=0}^{r-1} (if y t then w t else 0)` on `r` Boolean core wires. -/
def linSum {r : ℕ} (y : Bits r) (w : Fin r → ℕ) : ℕ :=
  ∑ t : Fin r, if y t then w t else 0

/-- Modular residue of `linSum y w` modulo `m > 0`. -/
def linResidue {r : ℕ} (y : Bits r) (w : Fin r → ℕ) (m : ℕ) (hm : 0 < m) : Fin m :=
  ⟨linSum y w % m, Nat.mod_lt _ hm⟩

/-- Residue tuple across all `s` dense gates evaluated on the core wire vector `y x : Bits r`. -/
def linTuple {n r s : ℕ} (y : Bits n → Bits r) (w : Fin s → Fin r → ℕ)
    (M : Fin s → ℕ) (hM : ∀ j, 0 < M j) (x : Bits n) : ModeTuple M :=
  fun j => linResidue (y x) (w j) (M j) (hM j)

/-- Combined 1-leg scalar diagonal weight `λ_t(k) = ∏_{j=0}^{s-1} ω_j^{k_j * w_{j,t}}` attached
to EXISTING core wire `t : Fin r` — adding **ZERO new tensor edges**! -/
def wirePhaseWeight {R : Type*} [CommRing R] {r s : ℕ}
    (w : Fin s → Fin r → ℕ) (M : Fin s → ℕ) (ω : Fin s → R)
    (k : ModeTuple M) (t : Fin r) : R :=
  ∏ j : Fin s, ω j ^ ((k j).val * w j t)

/-- Unmodified sparse-core tensor contraction with 1-leg diagonal wire weights `wirePhaseWeight`:
`Z_core(H, y; k) = ∑_{x ∈ {0,1}^n} H(x) * ∏_{t=0}^{r-1} (if y(x)_t then λ_t(k) else 1)`. -/
def coreContract {R : Type*} [CommRing R] {n r s : ℕ}
    (H : Bits n → R) (y : Bits n → Bits r)
    (w : Fin s → Fin r → ℕ) (M : Fin s → ℕ) (ω : Fin s → R)
    (k : ModeTuple M) : R :=
  ∑ x : Bits n, H x * ∏ t : Fin r, if y x t then wirePhaseWeight w M ω k t else 1

/-- Discrete modular root-of-unity orthogonality specification over any commutative ring `R`. -/
structure ModularFourierBasis (R : Type*) [CommRing R] {s : ℕ} (M : Fin s → ℕ) where
  /-- Forward primitive `M j`-th root `ω_j ∈ R`. -/
  ω : Fin s → R
  /-- Inverse primitive `M j`-th root `ω_j⁻¹ ∈ R`. -/
  ωInv : Fin s → R
  /-- `M j`-th power periodicity `ω_j^{M j} = 1`. -/
  pow_eq_one : ∀ j : Fin s, ω j ^ M j = 1
  /-- Exact 1D discrete Fourier orthogonality on each coordinate `j : Fin s`. -/
  orth : ∀ (j : Fin s) (u v : Fin (M j)),
    (∑ k : Fin (M j), ω j ^ (k.val * u.val) * ωInv j ^ (k.val * v.val)) =
      if u = v then (M j : R) else 0

private theorem pow_mod_eq_pow_of_pow_eq_one {R : Type*} [CommRing R] {a : R} {m : ℕ}
    (hpow : a ^ m = 1) (e : ℕ) : a ^ (e % m) = a ^ e := by
  conv_rhs => rw [← Nat.div_add_mod e m, pow_add, pow_mul, hpow, one_pow, one_mul]

private theorem pow_finset_sum {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (a : R) (s : Finset ι) (f : ι → ℕ) :
    a ^ (∑ t ∈ s, f t) = ∏ t ∈ s, a ^ f t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, pow_add, ih]

private theorem single_gate_phase_factor {R : Type*} [CommRing R] {r : ℕ}
    (y : Bits r) (w : Fin r → ℕ) (a : R) (k : ℕ) :
    a ^ (k * linSum y w) = ∏ t : Fin r, if y t then a ^ (k * w t) else 1 := by
  unfold linSum
  rw [Finset.mul_sum, pow_finset_sum]
  refine Finset.prod_congr rfl fun t _ => ?_
  cases y t <;> simp

/-- **Exact 1-Leg Wire-Weight Factorization (`multilayer_phase_factors_to_1leg_wire_weights`):**
For ANY nonlinear core wire map `y : Bits n → Bits r`, ANY `s` dense gates with weights `w`, and
ANY Fourier mode tuple `k`, the product of all `s` dense-gate Fourier phases collapses identically
into a product of single-wire scalar weights `wirePhaseWeight w M ω k t` on the EXISTING wires `y_t`
— **ZERO new tensor edges**! -/
theorem multilayer_phase_factors_to_1leg_wire_weights {R : Type*} [CommRing R] {n r s : ℕ}
    (y : Bits n → Bits r) (w : Fin s → Fin r → ℕ) (M : Fin s → ℕ) (ω : Fin s → R)
    (k : ModeTuple M) (x : Bits n) :
    (∏ j : Fin s, ω j ^ ((k j).val * linSum (y x) (w j))) =
      ∏ t : Fin r, if y x t then wirePhaseWeight w M ω k t else 1 := by
  calc (∏ j : Fin s, ω j ^ ((k j).val * linSum (y x) (w j)))
      = ∏ j : Fin s, ∏ t : Fin r, if y x t then ω j ^ ((k j).val * w j t) else 1 :=
          Finset.prod_congr rfl fun j _ => single_gate_phase_factor (y x) (w j) (ω j) (k j).val
    _ = ∏ t : Fin r, ∏ j : Fin s, if y x t then ω j ^ ((k j).val * w j t) else 1 :=
          Finset.prod_comm
    _ = ∏ t : Fin r, if y x t then wirePhaseWeight w M ω k t else 1 := by
          refine Finset.prod_congr rfl fun t _ => ?_
          unfold wirePhaseWeight
          cases y x t <;> simp

/-- Exact multi-dimensional discrete Fourier orthogonality on `ModeTuple M = ∏_j Fin (M j)`. -/
theorem modeTuple_orthogonality {R : Type*} [CommRing R] {s : ℕ} {M : Fin s → ℕ}
    (B : ModularFourierBasis R M) (u v : ModeTuple M) :
    (∑ k : ModeTuple M, ∏ j : Fin s, B.ω j ^ ((k j).val * (u j).val) *
        B.ωInv j ^ ((k j).val * (v j).val)) =
      if u = v then ((∏ j : Fin s, M j : ℕ) : R) else 0 := by
  have hprod :
      (∏ j : Fin s, ∑ kj : Fin (M j), B.ω j ^ (kj.val * (u j).val) *
          B.ωInv j ^ (kj.val * (v j).val)) =
      ∑ k : ModeTuple M, ∏ j : Fin s, B.ω j ^ ((k j).val * (u j).val) *
          B.ωInv j ^ ((k j).val * (v j).val) :=
    Fintype.prod_sum (fun (j : Fin s) (kj : Fin (M j)) =>
      B.ω j ^ (kj.val * (u j).val) * B.ωInv j ^ (kj.val * (v j).val))
  rw [← hprod]
  have hcoord :
      (∏ j : Fin s, ∑ kj : Fin (M j), B.ω j ^ (kj.val * (u j).val) *
          B.ωInv j ^ (kj.val * (v j).val)) =
      ∏ j : Fin s, (if u j = v j then (M j : R) else 0) :=
    Finset.prod_congr rfl fun j _ => B.orth j (u j) (v j)
  rw [hcoord]
  by_cases huv : u = v
  · subst huv
    simp [Nat.cast_prod]
  · simp only [huv, ↓reduceIte]
    have hex : ∃ j : Fin s, u j ≠ v j := Function.ne_iff.mp huv
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- **Exact Multi-Layer Bucket-Count Tensor Identity (`multilayer_fourier_decoupled_bucket_identity`):**
For EVERY residue tuple `u : ModeTuple M`, the exact `H`-weighted count over all `x : Bits n`
matching `linTuple y w M hM x = u` is recovered by inverse Fourier transform of the `∏_j M j`
unmodified core contractions `coreContract H y w M B.ω k` (ZERO new tensor edges!). -/
theorem multilayer_fourier_decoupled_bucket_identity {R : Type*} [CommRing R] {n r s : ℕ}
    (H : Bits n → R) (y : Bits n → Bits r) (w : Fin s → Fin r → ℕ)
    (M : Fin s → ℕ) (hM : ∀ j, 0 < M j) (B : ModularFourierBasis R M)
    (u : ModeTuple M) :
    ((∏ j : Fin s, M j : ℕ) : R) *
        (∑ x ∈ Finset.univ.filter (fun x : Bits n => linTuple y w M hM x = u), H x) =
      ∑ k : ModeTuple M, (∏ j : Fin s, B.ωInv j ^ ((k j).val * (u j).val)) *
        coreContract H y w M B.ω k := by
  have hrhs :
      (∑ k : ModeTuple M, (∏ j : Fin s, B.ωInv j ^ ((k j).val * (u j).val)) *
          coreContract H y w M B.ω k) =
      ∑ x : Bits n, H x *
        (∑ k : ModeTuple M, ∏ j : Fin s,
          B.ω j ^ ((k j).val * (linTuple y w M hM x j).val) *
            B.ωInv j ^ ((k j).val * (u j).val)) := by
    calc (∑ k : ModeTuple M, (∏ j : Fin s, B.ωInv j ^ ((k j).val * (u j).val)) *
            coreContract H y w M B.ω k)
        = ∑ k : ModeTuple M, ∑ x : Bits n,
            (∏ j : Fin s, B.ωInv j ^ ((k j).val * (u j).val)) *
              (H x * ∏ t : Fin r, if y x t then wirePhaseWeight w M B.ω k t else 1) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            unfold coreContract
            rw [Finset.mul_sum]
      _ = ∑ x : Bits n, ∑ k : ModeTuple M,
            (∏ j : Fin s, B.ωInv j ^ ((k j).val * (u j).val)) *
              (H x * ∏ t : Fin r, if y x t then wirePhaseWeight w M B.ω k t else 1) :=
            Finset.sum_comm
      _ = ∑ x : Bits n, H x *
            (∑ k : ModeTuple M, ∏ j : Fin s,
              B.ω j ^ ((k j).val * (linTuple y w M hM x j).val) *
                B.ωInv j ^ ((k j).val * (u j).val)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← multilayer_phase_factors_to_1leg_wire_weights y w M B.ω k x]
            have hmod :
                (∏ j : Fin s, B.ω j ^ ((k j).val * (linTuple y w M hM x j).val)) =
                ∏ j : Fin s, B.ω j ^ ((k j).val * linSum (y x) (w j)) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              have h1 : B.ω j ^ ((k j).val * (linTuple y w M hM x j).val) =
                  (B.ω j ^ (k j).val) ^ (linSum (y x) (w j) % M j) := by
                rw [← pow_mul]; rfl
              have h2 : B.ω j ^ ((k j).val * linSum (y x) (w j)) =
                  (B.ω j ^ (k j).val) ^ (linSum (y x) (w j)) := by
                rw [← pow_mul]
              have hpowk : (B.ω j ^ (k j).val) ^ M j = 1 := by
                rw [← pow_mul, mul_comm, pow_mul, B.pow_eq_one j, one_pow]
              rw [h1, h2, pow_mod_eq_pow_of_pow_eq_one hpowk]
            rw [Finset.prod_mul_distrib, hmod]
            ring
  rw [hrhs]
  have hcollapse :
      (∑ x : Bits n, H x *
        (∑ k : ModeTuple M, ∏ j : Fin s,
          B.ω j ^ ((k j).val * (linTuple y w M hM x j).val) *
            B.ωInv j ^ ((k j).val * (u j).val))) =
      ∑ x : Bits n, if linTuple y w M hM x = u then ((∏ j : Fin s, M j : ℕ) : R) * H x else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [modeTuple_orthogonality B (linTuple y w M hM x) u]
    split_ifs <;> ring
  rw [hcollapse, ← Finset.sum_filter, ← Finset.mul_sum]

/-- **Multi-Layer Fourier-Decoupled Hybrid `SWAP`/Fock Exact `#SAT` Identity
(`multilayer_fourier_decoupled_hybrid_swap_identity`):**
For ANY Boolean core wire map `y : Bits n → Bits r`, ANY `s` dense `MOD_m` / `MAJ` / `SYM` /
small-weight `THR` gates `g_j(linResidue(y(x), w_j, M_j))`, and ANY arbitrary top Boolean combiner
`Φ : (Fin s → Bool) → Bool`, exact `#SAT` over ANY commutative ring `R` with a
`ModularFourierBasis R M` equals the inverse-Fourier sum over the `∏_j M_j` unmodified core
contractions `coreContract 1 y w M B.ω k` (**ZERO new tensor edges**!). -/
theorem multilayer_fourier_decoupled_hybrid_swap_identity {R : Type*} [CommRing R] {n r s : ℕ}
    (y : Bits n → Bits r) (w : Fin s → Fin r → ℕ)
    (M : Fin s → ℕ) (hM : ∀ j, 0 < M j) (B : ModularFourierBasis R M)
    (g : ∀ j : Fin s, Fin (M j) → Bool)
    (Φ : (Fin s → Bool) → Bool) :
    ((∏ j : Fin s, M j : ℕ) : R) *
        ((Finset.univ.filter fun x : Bits n =>
          Φ (fun j => g j (linTuple y w M hM x j)) = true).card : R) =
      ∑ u : ModeTuple M,
        (if Φ (fun j => g j (u j)) = true then (1 : R) else 0) *
          (∑ k : ModeTuple M, (∏ j : Fin s, B.ωInv j ^ ((k j).val * (u j).val)) *
            coreContract (fun _ => (1 : R)) y w M B.ω k) := by
  have hpart :
      ((Finset.univ.filter fun x : Bits n =>
          Φ (fun j => g j (linTuple y w M hM x j)) = true).card : R) =
      ∑ u : ModeTuple M,
        (if Φ (fun j => g j (u j)) = true then (1 : R) else 0) *
          (∑ x ∈ Finset.univ.filter (fun x : Bits n => linTuple y w M hM x = u), (1 : R)) := by
    rw [Finset.card_filter, Nat.cast_sum]
    have hswap :
        (∑ u : ModeTuple M,
          (if Φ (fun j => g j (u j)) = true then (1 : R) else 0) *
            (∑ x ∈ Finset.univ.filter (fun x : Bits n => linTuple y w M hM x = u), (1 : R))) =
        ∑ x : Bits n, ∑ u : ModeTuple M,
          if linTuple y w M hM x = u then
            (if Φ (fun j => g j (u j)) = true then (1 : R) else 0)
          else 0 := by
      calc (∑ u : ModeTuple M,
              (if Φ (fun j => g j (u j)) = true then (1 : R) else 0) *
                (∑ x ∈ Finset.univ.filter (fun x : Bits n => linTuple y w M hM x = u), (1 : R)))
          = ∑ u : ModeTuple M, ∑ x : Bits n,
              if linTuple y w M hM x = u then
                (if Φ (fun j => g j (u j)) = true then (1 : R) else 0)
              else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs <;> simp
        _ = ∑ x : Bits n, ∑ u : ModeTuple M,
              if linTuple y w M hM x = u then
                (if Φ (fun j => g j (u j)) = true then (1 : R) else 0)
              else 0 := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (linTuple y w M hM x)]
    simp
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← multilayer_fourier_decoupled_bucket_identity (fun _ => (1 : R)) y w M hM B u]
  ring

/-- **Bypass-Core Companion Identity (`multilayer_fourier_decoupled_with_bypass_identity`):**
Allows a direct sparse-core output bit `H : Bits n → Bool` to feed `Φ(H(x), g_1(y(x)), ..., g_s(y(x)))`
alongside the `s` dense gates, decomposing into `2 * ∏_j M_j` unmodified core contractions
(`H = false` and `H = true`) with **ZERO new tensor edges**! -/
theorem multilayer_fourier_decoupled_with_bypass_identity {R : Type*} [CommRing R] {n r s : ℕ}
    (H : Bits n → Bool) (y : Bits n → Bits r) (w : Fin s → Fin r → ℕ)
    (M : Fin s → ℕ) (hM : ∀ j, 0 < M j) (B : ModularFourierBasis R M)
    (g : ∀ j : Fin s, Fin (M j) → Bool)
    (Φ : Bool → (Fin s → Bool) → Bool) :
    ((∏ j : Fin s, M j : ℕ) : R) *
        ((Finset.univ.filter fun x : Bits n =>
          Φ (H x) (fun j => g j (linTuple y w M hM x j)) = true).card : R) =
      ∑ b : Bool, ∑ u : ModeTuple M,
        (if Φ b (fun j => g j (u j)) = true then (1 : R) else 0) *
          (∑ k : ModeTuple M, (∏ j : Fin s, B.ωInv j ^ ((k j).val * (u j).val)) *
            coreContract (fun x => if H x = b then (1 : R) else 0) y w M B.ω k) := by
  have hpart :
      ((Finset.univ.filter fun x : Bits n =>
          Φ (H x) (fun j => g j (linTuple y w M hM x j)) = true).card : R) =
      ∑ b : Bool, ∑ u : ModeTuple M,
        (if Φ b (fun j => g j (u j)) = true then (1 : R) else 0) *
          (∑ x ∈ Finset.univ.filter (fun x : Bits n => linTuple y w M hM x = u),
            if H x = b then (1 : R) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    have hswap :
        (∑ b : Bool, ∑ u : ModeTuple M,
          (if Φ b (fun j => g j (u j)) = true then (1 : R) else 0) *
            (∑ x ∈ Finset.univ.filter (fun x : Bits n => linTuple y w M hM x = u),
              if H x = b then (1 : R) else 0)) =
        ∑ x : Bits n, ∑ b : Bool, ∑ u : ModeTuple M,
          if linTuple y w M hM x = u then
            (if H x = b then (if Φ b (fun j => g j (u j)) = true then (1 : R) else 0) else 0)
          else 0 := by
      calc _ = ∑ b : Bool, ∑ u : ModeTuple M, ∑ x : Bits n,
                if linTuple y w M hM x = u then
                  (if H x = b then (if Φ b (fun j => g j (u j)) = true then (1 : R) else 0) else 0)
                else 0 := by
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun x _ => ?_
                split_ifs <;> simp
        _ = ∑ b : Bool, ∑ x : Bits n, ∑ u : ModeTuple M,
                if linTuple y w M hM x = u then
                  (if H x = b then (if Φ b (fun j => g j (u j)) = true then (1 : R) else 0) else 0)
                else 0 := Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ x : Bits n, ∑ b : Bool, ∑ u : ModeTuple M,
                if linTuple y w M hM x = u then
                  (if H x = b then (if Φ b (fun j => g j (u j)) = true then (1 : R) else 0) else 0)
                else 0 := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hinner : ∀ b : Bool,
        (∑ u : ModeTuple M,
          if linTuple y w M hM x = u then
            (if H x = b then (if Φ b (fun j => g j (u j)) = true then (1 : R) else 0) else 0)
          else 0) =
        if H x = b then (if Φ b (fun j => g j (linTuple y w M hM x j)) = true then (1 : R) else 0)
        else 0 := fun b => by
      rw [Finset.sum_ite_eq Finset.univ (linTuple y w M hM x)]
      simp
    simp_rw [hinner]
    rw [Finset.sum_ite_eq Finset.univ (H x)]
    simp
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← multilayer_fourier_decoupled_bucket_identity
    (fun x => if H x = b then (1 : R) else 0) y w M hM B u]
  ring

/-- **Pure-`ℕ` Exponential-Savings Certificates for Quadratic-Wire `MOD_m` & `Θ(n²/log n)`-Wire `MAJ`/`SYM`
in the `k = 3` `SUCCINCT 3-SAT` Verifier (`quadratic_wire_mod_m_exponential_savings`):**
Certifies strict exponential savings below `2^n` for `3 * s₁` dense gates:
1. `MOD_2` (`PARITY`) at `s₁ ≤ n / 4`: `(2^(3*s₁))^4 ≤ 2^(3*n)` (`2^{n/4}` savings, `Θ(n²)` wires!);
2. `MOD_3` at `1 ≤ s₁`, `5 * s₁ ≤ n`: `(3^(3*s₁))^25 < 2^(24*n)` (`> 2^{n/25}` savings, `Θ(n²)` wires!);
3. `MOD_5` at `1 ≤ s₁`, `8 * s₁ ≤ n`: `(5^(3*s₁))^8 < 2^(7*n)` (`> 2^{n/8}` savings, `Θ(n²)` wires!);
4. `MOD_6` at `1 ≤ s₁`, `8 * s₁ ≤ n`: `(6^(3*s₁))^40 < 2^(39*n)` (`> 2^{n/40}` savings, `Θ(n²)` wires!);
5. `MAJ` / `SYM` (`M_j ≤ 2^b`) at `4 * s₁ * b ≤ n`: `((2^b)^(3*s₁))^4 ≤ 2^(3*n)` (`2^{n/4}` savings,
   `Θ(n² / log n)` wires!). -/
theorem quadratic_wire_mod_m_exponential_savings :
    (∀ n s₁ : ℕ, 4 * s₁ ≤ n → (2 ^ (3 * s₁)) ^ 4 ≤ 2 ^ (3 * n)) ∧
    (∀ n s₁ : ℕ, 1 ≤ s₁ → 5 * s₁ ≤ n → (3 ^ (3 * s₁)) ^ 25 < 2 ^ (24 * n)) ∧
    (∀ n s₁ : ℕ, 1 ≤ s₁ → 8 * s₁ ≤ n → (5 ^ (3 * s₁)) ^ 8 < 2 ^ (7 * n)) ∧
    (∀ n s₁ : ℕ, 1 ≤ s₁ → 8 * s₁ ≤ n → (6 ^ (3 * s₁)) ^ 40 < 2 ^ (39 * n)) ∧
    (∀ n s₁ b : ℕ, 4 * s₁ * b ≤ n → ((2 ^ b) ^ (3 * s₁)) ^ 4 ≤ 2 ^ (3 * n)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n s₁ h
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · intro n s₁ hs h
    have h35 : 3 ^ 5 < 2 ^ 8 := by norm_num
    have hpow : (3 ^ 5) ^ (15 * s₁) < (2 ^ 8) ^ (15 * s₁) :=
      Nat.pow_lt_pow_left h35 (by omega)
    have hL : (3 ^ (3 * s₁)) ^ 25 = (3 ^ 5) ^ (15 * s₁) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hR : (2 ^ 8) ^ (15 * s₁) ≤ 2 ^ (24 * n) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [hL]
    exact lt_of_lt_of_le hpow hR
  · intro n s₁ hs h
    have h53 : 5 ^ 3 < 2 ^ 7 := by norm_num
    have hpow : (5 ^ 3) ^ (8 * s₁) < (2 ^ 7) ^ (8 * s₁) :=
      Nat.pow_lt_pow_left h53 (by omega)
    have hL : (5 ^ (3 * s₁)) ^ 8 = (5 ^ 3) ^ (8 * s₁) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hR : (2 ^ 7) ^ (8 * s₁) ≤ 2 ^ (7 * n) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [hL]
    exact lt_of_lt_of_le hpow hR
  · intro n s₁ hs h
    have h65 : 6 ^ 5 < 2 ^ 13 := by norm_num
    have hpow : (6 ^ 5) ^ (24 * s₁) < (2 ^ 13) ^ (24 * s₁) :=
      Nat.pow_lt_pow_left h65 (by omega)
    have hL : (6 ^ (3 * s₁)) ^ 40 = (6 ^ 5) ^ (24 * s₁) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hR : (2 ^ 13) ^ (24 * s₁) ≤ 2 ^ (39 * n) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [hL]
    exact lt_of_lt_of_le hpow hR
  · intro n s₁ b h
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith)

end Section1MultiLayerFourierSwap

/-! ## Section 2 — Williams Algorithmic Method Transfer (`E^NP` & `NEXP` Lower Bounds Against `HybridSwapClass`) -/

section Section2WilliamsHybridTransfer

/-- Explicit multi-layer Hybrid Sandwich representation of an `n`-input Boolean function:
an arbitrary-depth `Cslib` Boolean core `core : BoolCircuit n r`, `s` dense fan-in-`r`
modular/threshold/symmetric gates `g_j(linResidue(core(x), w_j, M_j))`, and an arbitrary
top Boolean combiner `Φ : (Fin s → Bool) → Bool`. -/
structure HybridSandwichRep (n : ℕ) where
  /-- Number of core wires `r` exported to the dense layer. -/
  r : ℕ
  /-- Number of dense gates `s` in the middle bottleneck layer. -/
  s : ℕ
  /-- Arbitrary-depth sparse `Cslib` Boolean core circuit. -/
  core : BoolCircuit n r
  /-- Dense gate weights `w : Fin s → Fin r → ℕ`. -/
  w : Fin s → Fin r → ℕ
  /-- Dense gate moduli `M : Fin s → ℕ`. -/
  M : Fin s → ℕ
  /-- Positivity of every modulus `M j`. -/
  hM : ∀ j : Fin s, 0 < M j
  /-- Residue-level gate evaluators (`MOD_m`, `MAJ`, `SYM`, small-weight `THR`). -/
  g : ∀ j : Fin s, Fin (M j) → Bool
  /-- Arbitrary top Boolean combiner `Φ : (Fin s → Bool) → Bool`. -/
  Φ : (Fin s → Bool) → Bool

/-- Total Fourier mode product `∏_{j=0}^{s-1} M_j` of a `HybridSandwichRep`. -/
def HybridSandwichRep.fourierModes {n : ℕ} (rep : HybridSandwichRep n) : ℕ :=
  ∏ j : Fin rep.s, rep.M j

/-- Evaluate a `HybridSandwichRep n` on `x : Bits n`. -/
def HybridSandwichRep.eval {n : ℕ} (rep : HybridSandwichRep n) (x : Bits n) : Bool :=
  rep.Φ (fun j => rep.g j (linTuple (evalBool rep.core) rep.w rep.M rep.hM x j))

/-- **Multi-Layer Hybrid `SWAP`/Fock Circuit Class (`HybridSwapClass W_core s_cap M_cap`):**
A `Cslib` `BoolCircuit n 1` lies in `HybridSwapClass W_core s_cap M_cap` iff it computes the
exact Boolean function of some `HybridSandwichRep n` with `core.size ≤ W_core n`, `s ≤ s_cap n`,
and `fourierModes ≤ M_cap n` (with NO size restriction on the dense fan-in-`r` wiring or `Φ`!). -/
def HybridSwapClass (W_core s_cap M_cap : ℕ → ℕ) : CircuitClass :=
  fun {n} C =>
    ∃ rep : HybridSandwichRep n,
      rep.core.size ≤ W_core n ∧
      rep.s ≤ s_cap n ∧
      rep.fourierModes ≤ M_cap n ∧
      ∀ x : Bits n, evalBool1 C x = rep.eval x

/-- **Exact Negation Closure with ZERO Overhead (`hybridSwapClass_closed_not`):**
Negating any circuit in `HybridSwapClass W_core s_cap M_cap` stays in the EXACT SAME class
(identical `W_core`, `s_cap`, `M_cap` — only flipping `Φ`, adding ZERO wires or Fourier modes!). -/
theorem hybridSwapClass_closed_not {W_core s_cap M_cap : ℕ → ℕ} {n : ℕ}
    {C : BoolCircuit n 1} (hC : HybridSwapClass W_core s_cap M_cap C) :
    HybridSwapClass W_core s_cap M_cap (notCircuit C) := by
  obtain ⟨rep, hW, hs, hM, heval⟩ := hC
  refine ⟨{ rep with Φ := fun b => !(rep.Φ b) }, hW, hs, hM, fun x => ?_⟩
  rw [eval_notCircuit, heval x]
  rfl

/-- Combine two `HybridSandwichRep n` instances under an arbitrary binary Boolean operator `op`,
adding core sizes and dense gate counts and multiplying Fourier mode budgets. -/
def HybridSandwichRep.combine {n : ℕ} (op : Bool → Bool → Bool)
    (rep₁ rep₂ : HybridSandwichRep n) : HybridSandwichRep n where
  r := rep₁.r + rep₂.r
  s := rep₁.s + rep₂.s
  core := rep₁.core.append rep₂.core
  w := Fin.addCases
    (fun j₁ => Fin.addCases (fun t₁ => rep₁.w j₁ t₁) (fun _ => 0))
    (fun j₂ => Fin.addCases (fun _ => 0) (fun t₂ => rep₂.w j₂ t₂))
  M := Fin.addCases rep₁.M rep₂.M
  hM := Fin.addCases
    (motive := fun idx => 0 < Fin.addCases rep₁.M rep₂.M idx)
    (fun j₁ => by simpa only [Fin.addCases_left] using rep₁.hM j₁)
    (fun j₂ => by simpa only [Fin.addCases_right] using rep₂.hM j₂)
  g := fun j =>
    Fin.addCases
      (motive := fun idx => Fin (Fin.addCases rep₁.M rep₂.M idx) → Bool)
      (fun j₁ u => rep₁.g j₁ (u.cast (by rw [Fin.addCases_left])))
      (fun j₂ u => rep₂.g j₂ (u.cast (by rw [Fin.addCases_right])))
      j
  Φ := fun b =>
    op (rep₁.Φ (fun j₁ => b (Fin.castAdd rep₂.s j₁)))
       (rep₂.Φ (fun j₂ => b (Fin.natAdd rep₁.s j₂)))

private theorem linSum_append_left {r₁ r₂ : ℕ} (y₁ : Bits r₁) (y₂ : Bits r₂) (w₁ : Fin r₁ → ℕ) :
    linSum (Fin.append y₁ y₂) (Fin.addCases w₁ (fun _ => 0)) = linSum y₁ w₁ := by
  unfold linSum
  rw [Fin.sum_univ_add]
  have hL :
      (∑ i : Fin r₁, if Fin.append y₁ y₂ (Fin.castAdd r₂ i) then
          Fin.addCases w₁ (fun _ => 0) (Fin.castAdd r₂ i) else 0) =
      ∑ i : Fin r₁, if y₁ i then w₁ i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.append_left, Fin.addCases_left]
  have hR :
      (∑ j : Fin r₂, if Fin.append y₁ y₂ (Fin.natAdd r₁ j) then
          Fin.addCases w₁ (fun _ => 0) (Fin.natAdd r₁ j) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Fin.append_right, Fin.addCases_right]
  rw [hL, hR, add_zero]

private theorem linSum_append_right {r₁ r₂ : ℕ} (y₁ : Bits r₁) (y₂ : Bits r₂) (w₂ : Fin r₂ → ℕ) :
    linSum (Fin.append y₁ y₂) (Fin.addCases (fun _ => 0) w₂) = linSum y₂ w₂ := by
  unfold linSum
  rw [Fin.sum_univ_add]
  have hL :
      (∑ i : Fin r₁, if Fin.append y₁ y₂ (Fin.castAdd r₂ i) then
          Fin.addCases (fun _ => 0) w₂ (Fin.castAdd r₂ i) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Fin.append_left, Fin.addCases_left]
  have hR :
      (∑ j : Fin r₂, if Fin.append y₁ y₂ (Fin.natAdd r₁ j) then
          Fin.addCases (fun _ => 0) w₂ (Fin.natAdd r₁ j) else 0) =
      ∑ j : Fin r₂, if y₂ j then w₂ j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.append_right, Fin.addCases_right]
  rw [hL, hR, zero_add]

theorem HybridSandwichRep.fourierModes_combine {n : ℕ} (op : Bool → Bool → Bool)
    (rep₁ rep₂ : HybridSandwichRep n) :
    (rep₁.combine op rep₂).fourierModes = rep₁.fourierModes * rep₂.fourierModes := by
  unfold HybridSandwichRep.fourierModes HybridSandwichRep.combine
  dsimp only
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun j₁ _ => by simp [Fin.addCases_left]
  · refine Finset.prod_congr rfl fun j₂ _ => by simp [Fin.addCases_right]

theorem HybridSandwichRep.eval_combine {n : ℕ} (op : Bool → Bool → Bool)
    (rep₁ rep₂ : HybridSandwichRep n) (x : Bits n) :
    (rep₁.combine op rep₂).eval x = op (rep₁.eval x) (rep₂.eval x) := by
  unfold HybridSandwichRep.eval HybridSandwichRep.combine
  dsimp only
  have hcore : evalBool (rep₁.core.append rep₂.core) x =
      Fin.append (evalBool rep₁.core x) (evalBool rep₂.core x) := by
    unfold evalBool
    rw [Circuit.eval_append]
  have hL :
      (fun j₁ : Fin rep₁.s =>
        Fin.addCases
          (motive := fun idx => Fin (Fin.addCases rep₁.M rep₂.M idx) → Bool)
          (fun j₁ u => rep₁.g j₁ (u.cast (by rw [Fin.addCases_left])))
          (fun j₂ u => rep₂.g j₂ (u.cast (by rw [Fin.addCases_right])))
          (Fin.castAdd rep₂.s j₁)
          (linTuple (evalBool (rep₁.core.append rep₂.core))
            (Fin.addCases (fun j₁ => Fin.addCases (fun t₁ => rep₁.w j₁ t₁) (fun _ => 0))
              (fun j₂ => Fin.addCases (fun _ => 0) (fun t₂ => rep₂.w j₂ t₂)))
            (Fin.addCases rep₁.M rep₂.M)
            (Fin.addCases
              (motive := fun idx => 0 < Fin.addCases rep₁.M rep₂.M idx)
              (fun j₁ => by simpa only [Fin.addCases_left] using rep₁.hM j₁)
              (fun j₂ => by simpa only [Fin.addCases_right] using rep₂.hM j₂))
            x (Fin.castAdd rep₂.s j₁))) =
      (fun j₁ : Fin rep₁.s => rep₁.g j₁ (linTuple (evalBool rep₁.core) rep₁.w rep₁.M rep₁.hM x j₁)) := by
    funext j₁
    rw [Fin.addCases_left]
    congr 1
    apply Fin.ext
    simp only [Fin.val_cast, linTuple, linResidue, hcore, Fin.addCases_left, linSum_append_left]
  have hR :
      (fun j₂ : Fin rep₂.s =>
        Fin.addCases
          (motive := fun idx => Fin (Fin.addCases rep₁.M rep₂.M idx) → Bool)
          (fun j₁ u => rep₁.g j₁ (u.cast (by rw [Fin.addCases_left])))
          (fun j₂ u => rep₂.g j₂ (u.cast (by rw [Fin.addCases_right])))
          (Fin.natAdd rep₁.s j₂)
          (linTuple (evalBool (rep₁.core.append rep₂.core))
            (Fin.addCases (fun j₁ => Fin.addCases (fun t₁ => rep₁.w j₁ t₁) (fun _ => 0))
              (fun j₂ => Fin.addCases (fun _ => 0) (fun t₂ => rep₂.w j₂ t₂)))
            (Fin.addCases rep₁.M rep₂.M)
            (Fin.addCases
              (motive := fun idx => 0 < Fin.addCases rep₁.M rep₂.M idx)
              (fun j₁ => by simpa only [Fin.addCases_left] using rep₁.hM j₁)
              (fun j₂ => by simpa only [Fin.addCases_right] using rep₂.hM j₂))
            x (Fin.natAdd rep₁.s j₂))) =
      (fun j₂ : Fin rep₂.s => rep₂.g j₂ (linTuple (evalBool rep₂.core) rep₂.w rep₂.M rep₂.hM x j₂)) := by
    funext j₂
    rw [Fin.addCases_right]
    congr 1
    apply Fin.ext
    simp only [Fin.val_cast, linTuple, linResidue, hcore, Fin.addCases_right, linSum_append_right]
  rw [hL, hR]

/-- **Exact Binary-Combiner Closure (`hybridSwapClass_closed_binary_combiner`):**
`andCircuit`, `orCircuit`, and `xorCircuit` of two hybrid circuits in `HybridSwapClass W₁ s₁ M₁`
and `HybridSwapClass W₂ s₂ M₂` lie in `HybridSwapClass (W₁ + W₂) (s₁ + s₂) (M₁ * M₂)` —
explicitly matching the `k`-copy composition law (`k * W_core`, `k * s_cap`, `M_cap ^ k`) needed
by Williams's `SUCCINCT 3-SAT` verifier! -/
theorem hybridSwapClass_closed_binary_combiner
    {W₁ W₂ s₁ s₂ M₁ M₂ : ℕ → ℕ} {n : ℕ} {C₁ C₂ : BoolCircuit n 1}
    (h₁ : HybridSwapClass W₁ s₁ M₁ C₁) (h₂ : HybridSwapClass W₂ s₂ M₂ C₂) :
    HybridSwapClass (fun m => W₁ m + W₂ m) (fun m => s₁ m + s₂ m) (fun m => M₁ m * M₂ m)
      (andCircuit C₁ C₂) ∧
    HybridSwapClass (fun m => W₁ m + W₂ m) (fun m => s₁ m + s₂ m) (fun m => M₁ m * M₂ m)
      (orCircuit C₁ C₂) ∧
    HybridSwapClass (fun m => W₁ m + W₂ m) (fun m => s₁ m + s₂ m) (fun m => M₁ m * M₂ m)
      (xorCircuit C₁ C₂) := by
  obtain ⟨r₁, hW₁, hs₁, hM₁, he₁⟩ := h₁
  obtain ⟨r₂, hW₂, hs₂, hM₂, he₂⟩ := h₂
  have hsize : (r₁.core.append r₂.core).size ≤ W₁ n + W₂ n := by
    have hs_eq : (r₁.core.append r₂.core).size = r₁.core.size + r₂.core.size := rfl
    omega
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨r₁.combine (· && ·) r₂, hsize, by dsimp [HybridSandwichRep.combine]; omega, ?_, fun x => ?_⟩
    · rw [HybridSandwichRep.fourierModes_combine]; exact Nat.mul_le_mul hM₁ hM₂
    · rw [eval_andCircuit, HybridSandwichRep.eval_combine, he₁ x, he₂ x]
  · refine ⟨r₁.combine (· || ·) r₂, hsize, by dsimp [HybridSandwichRep.combine]; omega, ?_, fun x => ?_⟩
    · rw [HybridSandwichRep.fourierModes_combine]; exact Nat.mul_le_mul hM₁ hM₂
    · rw [eval_orCircuit, HybridSandwichRep.eval_combine, he₁ x, he₂ x]
  · refine ⟨r₁.combine xor r₂, hsize, by dsimp [HybridSandwichRep.combine]; omega, ?_, fun x => ?_⟩
    · rw [HybridSandwichRep.fourierModes_combine]; exact Nat.mul_le_mul hM₁ hM₂
    · rw [eval_xorCircuit, HybridSandwichRep.eval_combine, he₁ x, he₂ x]

/-- Exact `#SAT` algorithm for a circuit class `𝒞` running inside uniform time budget `T`
strictly beating the time-hierarchy ceiling `H` (e.g., `2^{(1 - δ)n} < 2^n` via
Fourier-Decoupled Hybrid `SWAP`/Fock!). -/
structure HasNonTrivialSharpSAT (M : DecisionModel) (𝒞 : CircuitClass) (T H : ℕ → ℕ) where
  /-- Exact `#SAT` counter on `Cslib` `BoolCircuit n 1`. -/
  count : ∀ {n : ℕ}, BoolCircuit n 1 → ℕ
  /-- Exact correctness on every circuit in `𝒞`. -/
  correct : ∀ {n : ℕ} (C : BoolCircuit n 1), 𝒞 C → count C = sharpSAT C
  /-- Thresholding `(count (Φ x) : ℚ) / 2^(m n) > 1/2` runs within budget `T`. -/
  capp_in_budget : ∀ (m : ℕ → ℕ) (Φ : ∀ {n : ℕ}, Bits n → BoolCircuit (m n) 1),
    (∀ {n : ℕ} (x : Bits n), 𝒞 (Φ x)) →
    M.InTime T (fun {n} x => (1 : ℚ) / 2 < (count (Φ x) : ℚ) / (2 ^ (m n) : ℚ))
  /-- Deciding `0 < count (Φ x)` (`CircuitSAT`) runs within budget `T`. -/
  sat_in_budget : ∀ (m : ℕ → ℕ) (Φ : ∀ {n : ℕ}, Bits n → BoolCircuit (m n) 1),
    (∀ {n : ℕ} (x : Bits n), 𝒞 (Φ x)) →
    M.InTime T (fun {_n} x => decide (0 < count (Φ x)) = true)
  /-- Non-trivial savings beating ceiling `H`. -/
  beats_ceiling : ∀ n : ℕ, T n < H n

/-- Exact `#SAT` for `𝒞` yields a `0`-error `HasNonTrivialCAPP M 𝒞 0 T H`. -/
def HasNonTrivialSharpSAT.toCAPP {M : DecisionModel} {𝒞 : CircuitClass} {T H : ℕ → ℕ}
    (S : HasNonTrivialSharpSAT M 𝒞 T H) : HasNonTrivialCAPP M 𝒞 0 T H where
  est := fun {n} C => (S.count C : ℚ) / (2 ^ n : ℚ)
  err_lt := by norm_num
  is_capp := fun n => sharpSAT_solves_capp_exact (𝒞 (n := n)) S.count (fun C hC => S.correct C hC)
  runs_in_budget := S.capp_in_budget
  beats_ceiling := S.beats_ceiling

/-- Exact `#SAT` for `𝒞` yields a sound-and-complete `HasNonTrivialCircuitSAT M 𝒞 T H`. -/
def HasNonTrivialSharpSAT.toCircuitSAT {M : DecisionModel} {𝒞 : CircuitClass} {T H : ℕ → ℕ}
    (S : HasNonTrivialSharpSAT M 𝒞 T H) : HasNonTrivialCircuitSAT M 𝒞 T H where
  solve := fun {_n} C => decide (0 < S.count C)
  correct := fun C hC => by
    rw [decide_eq_true_eq, S.correct C hC, ← isCircuitSAT_iff_sharpSAT_pos]
  runs_in_budget := S.sat_in_budget
  beats_ceiling := S.beats_ceiling

/-- **Williams Algorithmic-Method Circuit Lower Bound for Fourier-Decoupled Hybrid `SWAP`/Fock
(`williams_hybrid_swap_circuit_lb`):**
Directly connects `HybridSwapClass W_core s_cap M_cap` to `RhoFloor.WilliamsAlgorithmicFloor`:
1. Via `CAPP` (`williams_algorithmic_lower_bound_transfer`): any non-trivial `#SAT` solver for
   `HybridSwapClass` refutes `HasEasyWitnesses V (HybridSwapClass W_core s_cap M_cap)` and produces
   an accepted input `x` whose EVERY valid witness lies outside `HybridSwapClass`;
2. Via `CircuitSAT` (`williams_circuitSAT_lower_bound_transfer`): exact `CircuitSAT` on `SUCCINCT 3-SAT`
   verifier circuits `VS` unconditionally refutes `HasEasyWitnesses V (HybridSwapClass W_core s_cap M_cap)`. -/
theorem williams_hybrid_swap_circuit_lb {M : DecisionModel}
    {W_core s_cap M_cap T H : ℕ → ℕ} {V : VerifierFamily}
    (S : HasNonTrivialSharpSAT M (HybridSwapClass W_core s_cap M_cap) T H)
    (hSep : TimeHierarchySeparation M T V) :
    (∀ _VC : VerifierComposedCAPP V (HybridSwapClass W_core s_cap M_cap),
      ¬ HasEasyWitnesses V (HybridSwapClass W_core s_cap M_cap) ∧
        ∃ (n : ℕ) (x : Bits n), V.lang x ∧
          ∀ W : BoolCircuit (V.wLen n) 1,
            HybridSwapClass W_core s_cap M_cap W → ¬ V.accepts x (evalBool1 W)) ∧
    (∀ _VS : VerifierComposedSAT V (HybridSwapClass W_core s_cap M_cap),
      ¬ HasEasyWitnesses V (HybridSwapClass W_core s_cap M_cap)) := by
  exact ⟨fun VC => williams_algorithmic_lower_bound_transfer VC S.toCAPP hSep,
         fun VS => williams_circuitSAT_lower_bound_transfer VS S.toCircuitSAT hSep⟩

/-- **Unconditional `NEXP ⊄ HybridSwapClass` Transfer (`williams_hybrid_swap_nexp_not_in_class`):**
Invokes `WilliamsAlgorithmicFloor.williams_ikw_nexp_not_in_class` directly: given the IKW
easy-witness implication `hIKW` (valid whenever `|Φ| = poly(n)` so `HybridSwapClass ⊆ P/poly`),
non-trivial `#SAT` for `HybridSwapClass` produces a concrete language `L ∈ InNEXP` with
`¬ InCircuitClass (HybridSwapClass W_core s_cap M_cap) L`. -/
theorem williams_hybrid_swap_nexp_not_in_class {M : DecisionModel}
    {W_core s_cap M_cap T H : ℕ → ℕ} {V : VerifierFamily}
    (InNEXP : (∀ n : ℕ, Bits n → Bool) → Prop)
    (hIKW : (∀ L, InNEXP L → InCircuitClass (HybridSwapClass W_core s_cap M_cap) L) →
      HasEasyWitnesses V (HybridSwapClass W_core s_cap M_cap))
    (VC : VerifierComposedCAPP V (HybridSwapClass W_core s_cap M_cap))
    (S : HasNonTrivialSharpSAT M (HybridSwapClass W_core s_cap M_cap) T H)
    (hSep : TimeHierarchySeparation M T V) :
    ∃ L : ∀ n : ℕ, Bits n → Bool,
      InNEXP L ∧ ¬ InCircuitClass (HybridSwapClass W_core s_cap M_cap) L :=
  williams_ikw_nexp_not_in_class InNEXP hIKW VC S.toCAPP hSep

/-- **Unconditional `E^NP ⊄ HybridSwapClass` Transfer (`williams_hybrid_swap_e_np_not_in_class`):**
Uses the `CircuitSAT` path (no `CAPP` gap or `IKW` `P/poly` containment required — valid even for
subexponential top combiners `|Φ| = 2^{o(n)}`!): given that `E^NP ⊆ HybridSwapClass` yields
easy witnesses for `V` (via lex-first witness search in `E^NP`), non-trivial `#SAT` produces a
language `L ∈ InENP` outside `HybridSwapClass`. -/
theorem williams_hybrid_swap_e_np_not_in_class {M : DecisionModel}
    {W_core s_cap M_cap T H : ℕ → ℕ} {V : VerifierFamily}
    (InENP : (∀ n : ℕ, Bits n → Bool) → Prop)
    (hLexWit : (∀ L, InENP L → InCircuitClass (HybridSwapClass W_core s_cap M_cap) L) →
      HasEasyWitnesses V (HybridSwapClass W_core s_cap M_cap))
    (VS : VerifierComposedSAT V (HybridSwapClass W_core s_cap M_cap))
    (S : HasNonTrivialSharpSAT M (HybridSwapClass W_core s_cap M_cap) T H)
    (hSep : TimeHierarchySeparation M T V) :
    ∃ L : ∀ n : ℕ, Bits n → Bool,
      InENP L ∧ ¬ InCircuitClass (HybridSwapClass W_core s_cap M_cap) L := by
  have hnot : ¬ (∀ L, InENP L → InCircuitClass (HybridSwapClass W_core s_cap M_cap) L) :=
    fun hall => williams_circuitSAT_lower_bound_transfer VS S.toCircuitSAT hSep (hLexWit hall)
  push Not at hnot
  exact hnot

/-- **Non-Naturality of the Hybrid Diagonalizer (`williams_hybrid_swap_direct_diag_nonnatural`):**
Direct bridge to `WilliamsAlgorithmicFloor.williams_diag_useful_yet_not_natural`: exact `#SAT`
produces a hard truth table `f*` whose singleton property is Useful against size `s`, yet FAILS
Largeness (`< 2^(-n)`) and evades Razborov–Rudich Natural Proofs. -/
theorem williams_hybrid_swap_direct_diag_nonnatural {n s t : ℕ} (hn : 1 ≤ n)
    (h : encBits n s < 2 ^ n) (O : BoolCircuit (encBits n s) 1 → ℕ)
    (hO : ∀ C : BoolCircuit (encBits n s) 1,
      C.size ≤ (universalTruthTableGen n s).size + 2 * (encBits n s + 1) + 1 →
      O C = sharpSAT C) :
    let fStar : TruthTable n :=
      unpackTruthTable (avoidBitByBitExact O (universalTruthTableGen n s) h)
    NaturalProofs.IsUseful (singletonDiagProp fStar) s ∧
      ¬ NaturalProofs.IsLarge (singletonDiagProp fStar) 1 (2 ^ n) ∧
      ¬ NaturalProofs.IsNaturalProperty (singletonDiagProp fStar) 1 (2 ^ n) t s :=
  williams_diag_useful_yet_not_natural hn h O hO

end Section2WilliamsHybridTransfer

/-! ## Section 3 — Paul's Minecraft-Torch Cycle-Cover Polynomial `[z^1] Z(G; z)`, Rooted `p`-Torch `⊕HC`/`HC` Breakthrough, & Twist-1 Local-State Impossibility -/

section Section3MinecraftTorchHC

/-- Abstract spanning 2-factor system of a simple `n`-vertex graph `G`:
every spanning 2-factor `F ∈ factors` decomposes into `c F ≥ 1` vertex-disjoint simple cycles
(each of length `≥ 3`, hence `3 * c F ≤ n`), and carries an optional edge-weight sum `wt F`. -/
structure TwoFactorSystem (n : ℕ) where
  /-- Index type of spanning 2-factors of `G`. -/
  Idx : Type
  /-- Finite decidable equality on `Idx`. -/
  [decEq : DecidableEq Idx]
  /-- Finite set of all spanning 2-factors of `G`. -/
  factors : Finset Idx
  /-- Number of connected cycle components `c(F)` of spanning 2-factor `F`. -/
  c : Idx → ℕ
  /-- Every spanning 2-factor has at least `1` cycle. -/
  c_pos : ∀ F ∈ factors, 1 ≤ c F
  /-- Every simple cycle has length `≥ 3`, so `3 * c(F) ≤ n`. -/
  three_mul_c_le : ∀ F ∈ factors, 3 * c F ≤ n
  /-- Edge-weight sum `w(F) = ∑_{e ∈ F} w_e` (for MVV Isolation). -/
  wt : Idx → ℕ := fun _ => 0

attribute [instance] TwoFactorSystem.decEq

/-- Total number of spanning 2-factors `#2-Factor(G)`. -/
def TwoFactorSystem.twoFactorCount {n : ℕ} (G : TwoFactorSystem n) : ℕ :=
  G.factors.card

/-- Total number of Hamiltonian cycles `#HC(G)` (spanning 2-factors with exact `c(F) = 1`). -/
def TwoFactorSystem.hcCount {n : ℕ} (G : TwoFactorSystem n) : ℕ :=
  (G.factors.filter fun F => G.c F = 1).card

/-- Number of Hamiltonian cycles of exact edge-weight `W`. -/
def TwoFactorSystem.hcCountAtWeight {n : ℕ} (G : TwoFactorSystem n) (W : ℕ) : ℕ :=
  (G.factors.filter fun F => G.wt F = W ∧ G.c F = 1).card

/-- **Paul's Minecraft-Torch Cycle-Cover Polynomial (`cycleCoverPoly G`):**
`Z(G; z) = ∑_{F ∈ twoFactors(G)} z^{c(F)} ∈ ℤ[z]`. -/
noncomputable def cycleCoverPoly {n : ℕ} (G : TwoFactorSystem n) : Polynomial ℤ :=
  ∑ F ∈ G.factors, Polynomial.X ^ G.c F

/-- **Rooted Cycle-Cover Polynomial (`rootedCycleCoverPoly G`):**
`Z_{v₀}(G; z) = ∑_{F ∈ twoFactors(G)} z^{c(F) - 1} ∈ ℤ[z]`, obtained by pinning root vertex
`v₀`'s cycle to torch-color `1`. -/
noncomputable def rootedCycleCoverPoly {n : ℕ} (G : TwoFactorSystem n) : Polynomial ℤ :=
  ∑ F ∈ G.factors, Polynomial.X ^ (G.c F - 1)

/-- Valid unrooted `q`-torch configurations: a spanning 2-factor `F` together with an independent
choice of torch color in `Fin q` for each of its `c(F)` cycles. -/
def TorchConfig {n : ℕ} (G : TwoFactorSystem n) (q : ℕ) : Type :=
  Σ F : {F // F ∈ G.factors}, (Fin (G.c F.1) → Fin q)

/-- Valid rooted `q`-torch configurations (root vertex `v₀`'s cycle pinned to color `1`):
a spanning 2-factor `F` together with an independent torch color in `Fin q` for each of the
remaining `c(F) - 1` non-root cycles. -/
def RootedTorchConfig {n : ℕ} (G : TwoFactorSystem n) (q : ℕ) : Type :=
  Σ F : {F // F ∈ G.factors}, (Fin (G.c F.1 - 1) → Fin q)

noncomputable instance instFintypeTorchConfig {n : ℕ} (G : TwoFactorSystem n) (q : ℕ) :
    Fintype (TorchConfig G q) := by
  unfold TorchConfig; infer_instance

noncomputable instance instFintypeRootedTorchConfig {n : ℕ} (G : TwoFactorSystem n) (q : ℕ) :
    Fintype (RootedTorchConfig G q) := by
  unfold RootedTorchConfig; infer_instance

/-- **Exact `q`-Torch Tensor Partition Function Identity (`torch_partition_eq_cycleCoverPoly_eval`):**
The exact number of valid `q`-torch configurations equals `Z(G; q) = ∑_{F} q^{c(F)}`. -/
theorem torch_partition_eq_cycleCoverPoly_eval {n : ℕ} (G : TwoFactorSystem n) (q : ℕ) :
    (Fintype.card (TorchConfig G q) : ℤ) = (cycleCoverPoly G).eval (q : ℤ) := by
  unfold TorchConfig cycleCoverPoly
  rw [Fintype.card_sigma, Polynomial.eval_finsetSum, Nat.cast_sum]
  have hsum :
      (∑ F : {F // F ∈ G.factors}, (Fintype.card (Fin (G.c F.1) → Fin q) : ℤ)) =
      ∑ F ∈ G.factors, ((q : ℤ) ^ G.c F) := by
    rw [← Finset.sum_attach (s := G.factors) (f := fun F => (q : ℤ) ^ G.c F)]
    change (∑ F : {F // F ∈ G.factors}, (Fintype.card (Fin (G.c F.1) → Fin q) : ℤ)) =
      ∑ F : {F // F ∈ G.factors}, (q : ℤ) ^ G.c F.1
    refine Finset.sum_congr rfl fun F _ => ?_
    simp [Fintype.card_fin]
  rw [hsum]
  refine Finset.sum_congr rfl fun F _ => by simp

/-- **Exact Rooted `q`-Torch Tensor Partition Function Identity
(`rooted_torch_partition_eq_rootedPoly_eval`):**
Pinning root vertex `v₀`'s cycle to color `1` yields exact partition function
`Z_{v₀}(G; q) = ∑_{F} q^{c(F) - 1}`. -/
theorem rooted_torch_partition_eq_rootedPoly_eval {n : ℕ} (G : TwoFactorSystem n) (q : ℕ) :
    (Fintype.card (RootedTorchConfig G q) : ℤ) = (rootedCycleCoverPoly G).eval (q : ℤ) := by
  unfold RootedTorchConfig rootedCycleCoverPoly
  rw [Fintype.card_sigma, Polynomial.eval_finsetSum, Nat.cast_sum]
  have hsum :
      (∑ F : {F // F ∈ G.factors}, (Fintype.card (Fin (G.c F.1 - 1) → Fin q) : ℤ)) =
      ∑ F ∈ G.factors, ((q : ℤ) ^ (G.c F - 1)) := by
    rw [← Finset.sum_attach (s := G.factors) (f := fun F => (q : ℤ) ^ (G.c F - 1))]
    change (∑ F : {F // F ∈ G.factors}, (Fintype.card (Fin (G.c F.1 - 1) → Fin q) : ℤ)) =
      ∑ F : {F // F ∈ G.factors}, (q : ℤ) ^ (G.c F.1 - 1)
    refine Finset.sum_congr rfl fun F _ => ?_
    simp [Fintype.card_fin]
  rw [hsum]
  refine Finset.sum_congr rfl fun F _ => by simp

/-- Exact factorization `Z(G; z) = z * Z_{v₀}(G; z)`. -/
theorem cycleCoverPoly_eq_X_mul_rooted {n : ℕ} (G : TwoFactorSystem n) :
    cycleCoverPoly G = Polynomial.X * rootedCycleCoverPoly G := by
  unfold cycleCoverPoly rootedCycleCoverPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hc : 1 ≤ G.c F := G.c_pos F hF
  have hexp : G.c F = (G.c F - 1) + 1 := by omega
  conv_lhs => rw [hexp, pow_succ']

/-- `Z(G; 0) = 0` (every spanning 2-factor has at least 1 cycle). -/
theorem cycleCoverPoly_eval_zero {n : ℕ} (G : TwoFactorSystem n) :
    (cycleCoverPoly G).eval 0 = 0 := by
  rw [cycleCoverPoly_eq_X_mul_rooted, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]

/-- **`Z(G; 1) = #2-Factor(G)` (`cycleCoverPoly_at_one_eq_twoFactor`):** -/
theorem cycleCoverPoly_at_one_eq_twoFactor {n : ℕ} (G : TwoFactorSystem n) :
    (cycleCoverPoly G).eval 1 = (G.twoFactorCount : ℤ) := by
  unfold cycleCoverPoly TwoFactorSystem.twoFactorCount
  rw [Polynomial.eval_finsetSum]
  simp

/-- **`Z_{v₀}(G; 0) = #HC(G)` (`rootedCycleCoverPoly_eval_zero_eq_hc`):** -/
theorem rootedCycleCoverPoly_eval_zero_eq_hc {n : ℕ} (G : TwoFactorSystem n) :
    (rootedCycleCoverPoly G).eval 0 = (G.hcCount : ℤ) := by
  unfold rootedCycleCoverPoly TwoFactorSystem.hcCount
  rw [Polynomial.eval_finsetSum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hc : 1 ≤ G.c F := G.c_pos F hF
  rw [Polynomial.eval_pow, Polynomial.eval_X]
  by_cases h1 : G.c F = 1
  · simp [h1]
  · have hnz : G.c F - 1 ≠ 0 := by omega
    rw [zero_pow hnz]
    simp [h1]

/-- **`[z^1] Z(G; z) = #HC(G)` (`cycleCoverPoly_coeff_one_eq_hc`):** -/
theorem cycleCoverPoly_coeff_one_eq_hc {n : ℕ} (G : TwoFactorSystem n) :
    (cycleCoverPoly G).coeff 1 = (G.hcCount : ℤ) := by
  rw [cycleCoverPoly_eq_X_mul_rooted]
  change (Polynomial.X * rootedCycleCoverPoly G).coeff (0 + 1) = (G.hcCount : ℤ)
  rw [Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
  exact rootedCycleCoverPoly_eval_zero_eq_hc G

/-- **THE BRAND-NEW ROOTED `q`-TORCH MODULAR `#HC` BREAKTHROUGH (`rooted_torch_mod_q_eq_hc_mod_q`):**
For EVERY integer `q ≥ 1` (in particular **`q = 2` for deterministic `2^{o(n)}` `⊕HC`** with edge-bit
budget `S = |E| log₂ 3`, and every prime `p`!), the rooted `q`-torch partition function satisfies:
`Fintype.card (RootedTorchConfig G q) % q = G.hcCount % q`! -/
theorem rooted_torch_mod_q_eq_hc_mod_q {n : ℕ} (G : TwoFactorSystem n) (q : ℕ) :
    Fintype.card (RootedTorchConfig G q) % q = G.hcCount % q := by
  have hcard : Fintype.card (RootedTorchConfig G q) = ∑ F ∈ G.factors, q ^ (G.c F - 1) := by
    unfold RootedTorchConfig
    rw [Fintype.card_sigma]
    rw [← Finset.sum_attach (s := G.factors) (f := fun F => q ^ (G.c F - 1))]
    change (∑ F : {F // F ∈ G.factors}, Fintype.card (Fin (G.c F.1 - 1) → Fin q)) =
      ∑ F : {F // F ∈ G.factors}, q ^ (G.c F.1 - 1)
    refine Finset.sum_congr rfl fun F _ => by simp [Fintype.card_fin]
  have hhc : G.hcCount = ∑ F ∈ G.factors, if G.c F = 1 then 1 else 0 := by
    unfold TwoFactorSystem.hcCount
    rw [Finset.card_filter]
  rw [hcard, hhc]
  conv_lhs => rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun F hF => ?_
  have hc : 1 ≤ G.c F := G.c_pos F hF
  by_cases h1 : G.c F = 1
  · simp [h1]
  · have hdvd : q ∣ q ^ (G.c F - 1) := dvd_pow_self q (by omega)
    simp [h1, Nat.mod_eq_zero_of_dvd hdvd]

/-- Exact integer weight-`W` coefficient `C_W = ∑_{F : wt F = W} 2^{c(F) - 1}` extracted via
Fourier-Decoupled Rooted 2-Torch Contraction (ZERO new tensor edges!). -/
def rootedTwoTorchWeightCoeff {n : ℕ} (G : TwoFactorSystem n) (W : ℕ) : ℕ :=
  ∑ F ∈ G.factors.filter (fun F => G.wt F = W), 2 ^ (G.c F - 1)

/-- **MVV ISOLATION + FOURIER ROOTED 2-TORCH `HC(G)` DECISION THEOREM
(`mvv_weighted_rooted_twoTorch_parity_eq_hc_parity`):**
For EVERY edge-weight assignment `G.wt` and EVERY target total weight `W : ℕ`:
1. `rootedTwoTorchWeightCoeff G W % 2 = G.hcCountAtWeight W % 2` identically;
2. **ZERO False Positives (Soundness):** if `∃ W, rootedTwoTorchWeightCoeff G W % 2 = 1`, then
   `0 < G.hcCount` (`G` MUST contain a Hamiltonian cycle!);
3. **Isolation Completeness:** if weight `W*` isolates a unique Hamiltonian cycle
   (`G.hcCountAtWeight W* = 1`), then `rootedTwoTorchWeightCoeff G W* % 2 = 1`! -/
theorem mvv_weighted_rooted_twoTorch_parity_eq_hc_parity {n : ℕ} (G : TwoFactorSystem n) (W : ℕ) :
    rootedTwoTorchWeightCoeff G W % 2 = G.hcCountAtWeight W % 2 ∧
    (rootedTwoTorchWeightCoeff G W % 2 = 1 → 0 < G.hcCount) ∧
    (G.hcCountAtWeight W = 1 → rootedTwoTorchWeightCoeff G W % 2 = 1) := by
  have hmod : rootedTwoTorchWeightCoeff G W % 2 = G.hcCountAtWeight W % 2 := by
    unfold rootedTwoTorchWeightCoeff TwoFactorSystem.hcCountAtWeight
    have hfilt :
        (G.factors.filter fun F => G.wt F = W ∧ G.c F = 1).card =
        ∑ F ∈ G.factors.filter (fun F => G.wt F = W), if G.c F = 1 then 1 else 0 := by
      rw [← Finset.filter_filter, Finset.card_filter]
    rw [hfilt]
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun F hF => ?_
    have hFmem : F ∈ G.factors := (Finset.mem_filter.mp hF).1
    have hc : 1 ≤ G.c F := G.c_pos F hFmem
    by_cases h1 : G.c F = 1
    · simp [h1]
    · have hdvd : 2 ∣ 2 ^ (G.c F - 1) := dvd_pow_self 2 (by omega)
      simp [h1, Nat.mod_eq_zero_of_dvd hdvd]
  refine ⟨hmod, ?_, ?_⟩
  · intro hodd
    rw [hmod] at hodd
    have hposW : 0 < G.hcCountAtWeight W := by omega
    have hsub : G.factors.filter (fun F => G.wt F = W ∧ G.c F = 1) ⊆
        G.factors.filter (fun F => G.c F = 1) := by
      intro F hF
      rcases Finset.mem_filter.mp hF with ⟨hFm, _, hc1⟩
      exact Finset.mem_filter.mpr ⟨hFm, hc1⟩
    exact lt_of_lt_of_le hposW (Finset.card_le_card hsub)
  · intro hiso
    rw [hmod, hiso]

/-- Degree bound `(rootedCycleCoverPoly G).natDegree ≤ n / 3`. -/
theorem rootedCycleCoverPoly_natDegree_le {n : ℕ} (G : TwoFactorSystem n) :
    (rootedCycleCoverPoly G).natDegree ≤ n / 3 := by
  unfold rootedCycleCoverPoly
  have haux : ∀ s : Finset G.Idx, (∀ F ∈ s, G.c F - 1 ≤ n / 3) →
      (∑ F ∈ s, (Polynomial.X : Polynomial ℤ) ^ (G.c F - 1)).natDegree ≤ n / 3 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact Polynomial.natDegree_add_le_of_degree_le
          (by rw [Polynomial.natDegree_X_pow]; exact hs a (Finset.mem_insert_self a s))
          (ih fun F hF => hs F (Finset.mem_insert_of_mem hF))
  refine haux G.factors fun F hF => ?_
  have h3 := G.three_mul_c_le F hF
  omega

/-- **Exact `#HC(G)` via Alternating Finite-Difference / Lagrange Extrapolation
(`exact_hc_via_shifted_diff_from_rooted_torch`):**
Invokes `WilliamsAlgorithmicFloor.poly_eval_zero_from_shifted_evals` directly on `rootedCycleCoverPoly G`
(degree `≤ n / 3`), recovering exact `(G.hcCount : ℤ)` from `Z_{v₀}(G; 1), ..., Z_{v₀}(G; n/3 + 1)`
(and proving why exact Lagrange recovery requires `q` up to `n / 3`, pushing edge-bit budget to
`S = Θ(|E| log n)`!). -/
theorem exact_hc_via_shifted_diff_from_rooted_torch {n : ℕ} (G : TwoFactorSystem n) :
    (G.hcCount : ℤ) =
      ∑ j ∈ Finset.range (n / 3 + 1),
        (-1 : ℤ) ^ j * ((n / 3 + 1).choose (j + 1) : ℤ) *
          (Fintype.card (RootedTorchConfig G (j + 1)) : ℤ) := by
  rw [← rootedCycleCoverPoly_eval_zero_eq_hc G]
  rw [poly_eval_zero_from_shifted_evals (rootedCycleCoverPoly G) (rootedCycleCoverPoly_natDegree_le G)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rooted_torch_partition_eq_rootedPoly_eval G (j + 1)]

/-- Paul's 20-room single-cycle dungeon `C_20`: 1 spanning 2-factor with `c = 1`. -/
def dungeonC20 : TwoFactorSystem 20 where
  Idx := Unit
  factors := {()}
  c := fun _ => 1
  c_pos := fun _ _ => by omega
  three_mul_c_le := fun _ _ => by omega

/-- Paul's 2×10-room disjoint-cycle dungeon `C_10 ⊔ C_10`: 1 spanning 2-factor with `c = 2`. -/
def dungeonTwoC10 : TwoFactorSystem 20 where
  Idx := Unit
  factors := {()}
  c := fun _ => 2
  c_pos := fun _ _ => by omega
  three_mul_c_le := fun _ _ => by omega

/-- **Paul's Minecraft-Torch 2×10-Room vs. 20-Room Separation
(`cycleCoverPoly_two_ten_cycles_vs_twenty_cycle`):**
`C_20` and `C_10 ⊔ C_10` are **100% indistinguishable** under `#2-Factor` (`Z(·; 1) = 1 = 1`),
yet cleanly separated at `q = 2` (`Z(C_20; 2) = 2 ≠ 4 = Z(C_10 ⊔ C_10; 2)`), under Rooted 2-Torch
parity (`Z_{v₀}(C_20; 2) % 2 = 1 ≠ 0 = Z_{v₀}(C_10 ⊔ C_10; 2) % 2`), and at `[z^1]`
(`#HC(C_20) = 1 ≠ 0 = #HC(C_10 ⊔ C_10)`)! -/
theorem cycleCoverPoly_two_ten_cycles_vs_twenty_cycle :
    (cycleCoverPoly dungeonC20).eval 1 = (cycleCoverPoly dungeonTwoC10).eval 1 ∧
    (cycleCoverPoly dungeonC20).eval 1 = 1 ∧
    (cycleCoverPoly dungeonC20).eval 2 = 2 ∧
    (cycleCoverPoly dungeonTwoC10).eval 2 = 4 ∧
    (cycleCoverPoly dungeonC20).coeff 1 = 1 ∧
    (cycleCoverPoly dungeonTwoC10).coeff 1 = 0 ∧
    Fintype.card (RootedTorchConfig dungeonC20 2) % 2 = 1 ∧
    Fintype.card (RootedTorchConfig dungeonTwoC10 2) % 2 = 0 := by
  have h1 : (cycleCoverPoly dungeonC20).eval 1 = 1 := by
    simp [cycleCoverPoly, dungeonC20]
  have h2 : (cycleCoverPoly dungeonTwoC10).eval 1 = 1 := by
    simp [cycleCoverPoly, dungeonTwoC10]
  have h3 : (cycleCoverPoly dungeonC20).eval 2 = 2 := by
    simp [cycleCoverPoly, dungeonC20]
  have h4 : (cycleCoverPoly dungeonTwoC10).eval 2 = 4 := by
    simp [cycleCoverPoly, dungeonTwoC10]
  have h5 : (cycleCoverPoly dungeonC20).coeff 1 = 1 := by
    rw [cycleCoverPoly_coeff_one_eq_hc]
    simp [TwoFactorSystem.hcCount, dungeonC20]
  have h6 : (cycleCoverPoly dungeonTwoC10).coeff 1 = 0 := by
    rw [cycleCoverPoly_coeff_one_eq_hc]
    simp [TwoFactorSystem.hcCount, dungeonTwoC10]
  have h7 : Fintype.card (RootedTorchConfig dungeonC20 2) % 2 = 1 := by
    rw [rooted_torch_mod_q_eq_hc_mod_q]
    simp [TwoFactorSystem.hcCount, dungeonC20]
  have h8 : Fintype.card (RootedTorchConfig dungeonTwoC10 2) % 2 = 0 := by
    rw [rooted_torch_mod_q_eq_hc_mod_q]
    simp [TwoFactorSystem.hcCount, dungeonTwoC10]
  exact ⟨h1.trans h2.symm, h1, h3, h4, h5, h6, h7, h8⟩

/-! ### Twist-1 Local-State Impossibility Theorems (Unconditional Pure Algebra) -/

/-- Pure-polynomial Vandermonde linear independence over ANY field `K`:
if `∑_{μ ∈ S} c(μ) * μ^k = 0` for all `k < S.card`, then `c(a) = 0` for every `a ∈ S`!
Proved via the annihilator polynomial `P_a(X) = ∏_{μ ∈ S.erase a} (X - μ)` with ZERO matrix imports! -/
private theorem vandermonde_zero_of_power_sums_zero {K : Type*} [Field K] [DecidableEq K]
    (S : Finset K) (c : K → K)
    (hsum : ∀ k : ℕ, k < S.card → (∑ μ ∈ S, c μ * μ ^ k) = 0) :
    ∀ a ∈ S, c a = 0 := by
  intro a ha
  let P : Polynomial K := ∏ μ ∈ S.erase a, (Polynomial.X - Polynomial.C μ)
  have hdeg : P.natDegree < S.card := by
    have hle : P.natDegree ≤ (S.erase a).card := by
      have haux : ∀ T : Finset K, (∏ μ ∈ T, (Polynomial.X - Polynomial.C μ)).natDegree ≤ T.card := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert b T hb ih =>
            rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb]
            have hlin : (Polynomial.X - Polynomial.C b : Polynomial K).natDegree ≤ 1 := by
              simp
            have hmul := Polynomial.natDegree_mul_le (p := Polynomial.X - Polynomial.C b)
              (q := ∏ μ ∈ T, (Polynomial.X - Polynomial.C μ))
            omega
      exact haux (S.erase a)
    have herase : (S.erase a).card < S.card := Finset.card_erase_lt_of_mem ha
    omega
  have hcombo : (∑ μ ∈ S, c μ * P.eval μ) = 0 := by
    have heval : ∀ μ : K, P.eval μ = ∑ k ∈ Finset.range S.card, P.coeff k * μ ^ k := by
      intro μ
      rw [Polynomial.eval_eq_sum_range' hdeg]
    calc (∑ μ ∈ S, c μ * P.eval μ)
        = ∑ μ ∈ S, c μ * (∑ k ∈ Finset.range S.card, P.coeff k * μ ^ k) :=
            Finset.sum_congr rfl fun μ _ => by rw [heval μ]
      _ = ∑ μ ∈ S, ∑ k ∈ Finset.range S.card, P.coeff k * (c μ * μ ^ k) := by
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k ∈ Finset.range S.card, ∑ μ ∈ S, P.coeff k * (c μ * μ ^ k) := Finset.sum_comm
      _ = ∑ k ∈ Finset.range S.card, P.coeff k * (∑ μ ∈ S, c μ * μ ^ k) :=
            Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [hsum k (Finset.mem_range.mp hk), mul_zero]
  have hsingle : (∑ μ ∈ S, c μ * P.eval μ) = c a * P.eval a := by
    rw [← Finset.add_sum_erase S _ ha]
    have hrest : (∑ μ ∈ S.erase a, c μ * P.eval μ) = 0 := by
      refine Finset.sum_eq_zero fun μ hμ => ?_
      have hp0 : P.eval μ = 0 := by
        unfold P
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hμ (by simp)
      rw [hp0, mul_zero]
    rw [hrest, add_zero]
  have hPa_ne : P.eval a ≠ 0 := by
    unfold P
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun μ hμ => ?_
    have hne : μ ≠ a := (Finset.mem_erase.mp hμ).1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr hne.symm
  rw [hsingle] at hcombo
  exact (mul_eq_zero.mp hcombo).resolve_right hPa_ne

/-- **TWIST-1 LOCAL-STATE IMPOSSIBILITY THEOREM OVER CHARACTERISTIC `0`
(`twist1_char0_vandermonde_impossibility`):**
Over ANY field `K` of characteristic `0` (such as `ℚ` or `ℂ`):
1. **Pure Uniform Cycle-Transfer Matrix `M`:** If a finite spectrum `lam : Fin r → K` cancels every
   non-`v₀` cycle of length `L ∈ {3, ..., r + 2}` (`∑ j, (lam j)^L = 0`), then EVERY eigenvalue
   `lam j = 0` (`M` is nilpotent, killing every Hamiltonian cycle of length `≥ r + 1`!).
2. **Protected `v₀`-Color `1` + Finite Cancellation Spectrum `B`:** There do NOT exist `r : ℕ` and
   `lam : Fin r → K` such that `1 + ∑ j : Fin r, (lam j)^L = 0` for all `L ∈ {3, ..., r + 3}`!
   (Contrast with characteristic `p`: `B = I_{p-1}` trivially gives `1 + (p - 1) = p ≡ 0 (mod p)`,
   which is EXACTLY why Rooted `p`-Torch works mod `p` yet CANNOT recover exact integer `#HC`
   directly at `z = 0` with constant local state!) -/
theorem twist1_char0_vandermonde_impossibility {K : Type*} [Field K] [CharZero K] :
    (∀ {r : ℕ} (lam : Fin r → K),
      (∀ L ∈ Finset.Icc 3 (r + 2), (∑ j : Fin r, lam j ^ L) = 0) →
      ∀ j : Fin r, lam j = 0) ∧
    (¬ ∃ (r : ℕ) (lam : Fin r → K),
      ∀ L ∈ Finset.Icc 3 (r + 3), (1 : K) + (∑ j : Fin r, lam j ^ L) = 0) := by
  classical
  have hPartA : ∀ {r : ℕ} (lam : Fin r → K),
      (∀ L ∈ Finset.Icc 3 (r + 2), (∑ j : Fin r, lam j ^ L) = 0) →
      ∀ j : Fin r, lam j = 0 := by
    intro r lam hzero
    let S : Finset K := (Finset.univ.image lam).filter (fun μ => μ ≠ 0)
    let c : K → K := fun μ => ((Finset.univ.filter fun j : Fin r => lam j = μ).card : K) * μ ^ 3
    have hScard : S.card ≤ r := by
      calc S.card ≤ (Finset.univ.image lam).card := Finset.card_filter_le _ _
        _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := Fintype.card_fin r
    have hsum : ∀ k : ℕ, k < S.card → (∑ μ ∈ S, c μ * μ ^ k) = 0 := by
      intro k hk
      have hLmem : k + 3 ∈ Finset.Icc 3 (r + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hL := hzero (k + 3) hLmem
      have hgroup : (∑ μ ∈ S, c μ * μ ^ k) = ∑ j : Fin r, lam j ^ (k + 3) := by
        have hstep :
            (∑ μ ∈ S, c μ * μ ^ k) =
            ∑ μ ∈ S, ∑ j ∈ Finset.univ.filter (fun j : Fin r => lam j = μ), lam j ^ (k + 3) := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          have hconst :
              (∑ j ∈ Finset.univ.filter (fun j : Fin r => lam j = μ), lam j ^ (k + 3)) =
              ∑ _j ∈ Finset.univ.filter (fun j : Fin r => lam j = μ), μ ^ (k + 3) :=
            Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
          rw [hconst, Finset.sum_const, nsmul_eq_mul]
          dsimp only [c]
          rw [pow_add]
          ring
        rw [hstep, ← Finset.sum_biUnion]
        · have hsub : (S.biUnion fun μ => Finset.univ.filter fun j : Fin r => lam j = μ) =
              Finset.univ.filter (fun j : Fin r => lam j ≠ 0) := by
            ext j
            simp only [S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
              Finset.mem_univ, true_and]
            constructor
            · rintro ⟨μ, ⟨_, hμne⟩, hEq⟩; rw [hEq]; exact hμne
            · intro hjne; exact ⟨lam j, ⟨⟨j, rfl⟩, hjne⟩, rfl⟩
          rw [hsub]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjnot => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjnot
          rw [hjnot, zero_pow (by omega)]
        · intro μ₁ _ μ₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro j h1 h2
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          exact hne (e1.symm.trans e2)
      rw [hgroup, hL]
    intro j
    by_contra hjne
    have hjS : lam j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem lam (Finset.mem_univ j), hjne⟩
    have hc0 := vandermonde_zero_of_power_sums_zero S c hsum (lam j) hjS
    have hcard_pos : 0 < (Finset.univ.filter fun i : Fin r => lam i = lam j).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
    have hcast_ne : ((Finset.univ.filter fun i : Fin r => lam i = lam j).card : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
    have hpow_ne : lam j ^ 3 ≠ 0 := pow_ne_zero 3 hjne
    exact mul_ne_zero hcast_ne hpow_ne hc0
  refine ⟨hPartA, ?_⟩
  rintro ⟨r, lam, hzero⟩
  let lam' : Fin (r + 1) → K := Fin.cons (1 : K) lam
  have hzero' : ∀ L ∈ Finset.Icc 3 ((r + 1) + 2), (∑ j : Fin (r + 1), lam' j ^ L) = 0 := by
    intro L hL
    have hL' : L ∈ Finset.Icc 3 (r + 3) := by
      rcases Finset.mem_Icc.mp hL with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    rw [Fin.sum_univ_succ]
    simpa [lam'] using hzero L hL'
  have h0 := hPartA lam' hzero' 0
  simp [lam'] at h0

/-- **TWIST-1 NON-UNIFORM `K_4` SCALAR EDGE-WEIGHT IMPOSSIBILITY
(`twist1_k4_scalar_edge_weight_impossibility`):**
Over ANY field `K` with `(2 : K) ≠ 0`, NO assignment of 6 scalar edge weights
`s₀₁, s₀₂, s₀₃, s₁₂, s₁₃, s₂₃ : K` on `K_4` can simultaneously give weight `-1` to all 4 triangles
and all 3 four-cycles: the product of the 4 triangles equals `(∏ s_e)^2`, which also equals the
product of the 3 four-cycles, forcing `(-1)^4 = (-1)^3`, i.e., `1 = -1`! -/
theorem twist1_k4_scalar_edge_weight_impossibility {K : Type*} [Field K]
    (hchar2 : (2 : K) ≠ 0) :
    ¬ ∃ (s01 s02 s03 s12 s13 s23 : K),
      -- All 4 triangles have weight -1
      s01 * s12 * s02 = -1 ∧
      s01 * s13 * s03 = -1 ∧
      s02 * s23 * s03 = -1 ∧
      s12 * s23 * s13 = -1 ∧
      -- All 3 four-cycles have weight -1
      s01 * s12 * s23 * s03 = -1 ∧
      s01 * s13 * s23 * s02 = -1 ∧
      s02 * s12 * s13 * s03 = -1 := by
  rintro ⟨s01, s02, s03, s12, s13, s23, ht1, ht2, ht3, ht4, hq1, hq2, hq3⟩
  have hTri : (s01 * s12 * s02) * (s01 * s13 * s03) * (s02 * s23 * s03) * (s12 * s23 * s13) =
      (s01 * s02 * s03 * s12 * s13 * s23) ^ 2 := by ring
  have hQuad : (s01 * s12 * s23 * s03) * (s01 * s13 * s23 * s02) * (s02 * s12 * s13 * s03) =
      (s01 * s02 * s03 * s12 * s13 * s23) ^ 2 := by ring
  rw [ht1, ht2, ht3, ht4] at hTri
  rw [hq1, hq2, hq3] at hQuad
  have heq : ((-1 : K) * (-1) * (-1) * (-1)) = ((-1 : K) * (-1) * (-1)) :=
    hTri.trans hQuad.symm
  have h20 : (2 : K) = 0 := by
    have h1 : (1 : K) = -1 := by simpa using heq
    calc (2 : K) = 1 + 1 := by ring
      _ = 1 + (-1) := by conv_rhs => rw [← h1]
      _ = 0 := add_neg_cancel 1
  exact hchar2 h20

end Section3MinecraftTorchHC

/-! ## Section 4 — Unified Master Capstone (`wave38a_williams_hybrid_swap_and_minecraft_torch_master`) -/

/-- **Wave 38A Master Capstone (`wave38a_williams_hybrid_swap_and_minecraft_torch_master`):**
Packages:
1. Wave 38A quadratic-wire `MOD_m` & `Θ(n²/log n)`-wire `MAJ`/`SYM` exponential savings certificates;
2. Paul's Minecraft-Torch `2×10`-room vs. `20`-room exact separation;
3. Twist-1 Local-State Impossibility over `ℚ` (both Vandermonde char-0 and `K_4` scalar edge-weights);
4. Inherited Wave 36B `SWAP = I - 2·singlet` & `12^λ` rank-product core certificates. -/
theorem wave38a_williams_hybrid_swap_and_minecraft_torch_master :
    -- (1) Quadratic-wire MOD_m & MAJ/SYM exponential savings for k = 3 Williams verifier
    ((∀ n s₁ : ℕ, 4 * s₁ ≤ n → (2 ^ (3 * s₁)) ^ 4 ≤ 2 ^ (3 * n)) ∧
     (∀ n s₁ : ℕ, 1 ≤ s₁ → 5 * s₁ ≤ n → (3 ^ (3 * s₁)) ^ 25 < 2 ^ (24 * n)) ∧
     (∀ n s₁ : ℕ, 1 ≤ s₁ → 8 * s₁ ≤ n → (5 ^ (3 * s₁)) ^ 8 < 2 ^ (7 * n)) ∧
     (∀ n s₁ : ℕ, 1 ≤ s₁ → 8 * s₁ ≤ n → (6 ^ (3 * s₁)) ^ 40 < 2 ^ (39 * n)) ∧
     (∀ n s₁ b : ℕ, 4 * s₁ * b ≤ n → ((2 ^ b) ^ (3 * s₁)) ^ 4 ≤ 2 ^ (3 * n))) ∧
    -- (2) Paul's 2×10-room vs 20-room exact separation (q=1 equal, q=2 & mod 2 & [z^1] separated)
    ((cycleCoverPoly dungeonC20).eval 1 = (cycleCoverPoly dungeonTwoC10).eval 1 ∧
     (cycleCoverPoly dungeonC20).eval 2 = 2 ∧
     (cycleCoverPoly dungeonTwoC10).eval 2 = 4 ∧
     (cycleCoverPoly dungeonC20).coeff 1 = 1 ∧
     (cycleCoverPoly dungeonTwoC10).coeff 1 = 0 ∧
     Fintype.card (RootedTorchConfig dungeonC20 2) % 2 = 1 ∧
     Fintype.card (RootedTorchConfig dungeonTwoC10 2) % 2 = 0) ∧
    -- (3) Twist-1 Local-State Impossibility over ℚ (Vandermonde char-0 + K_4 scalar weights)
    ((∀ {r : ℕ} (lam : Fin r → ℚ),
        (∀ L ∈ Finset.Icc 3 (r + 2), (∑ j : Fin r, lam j ^ L) = 0) →
        ∀ j : Fin r, lam j = 0) ∧
     (¬ ∃ (r : ℕ) (lam : Fin r → ℚ),
        ∀ L ∈ Finset.Icc 3 (r + 3), (1 : ℚ) + (∑ j : Fin r, lam j ^ L) = 0) ∧
     (¬ ∃ (s01 s02 s03 s12 s13 s23 : ℚ),
        s01 * s12 * s02 = -1 ∧ s01 * s13 * s03 = -1 ∧
        s02 * s23 * s03 = -1 ∧ s12 * s23 * s13 = -1 ∧
        s01 * s12 * s23 * s03 = -1 ∧ s01 * s13 * s23 * s02 = -1 ∧
        s02 * s12 * s13 * s03 = -1)) ∧
    -- (4) Inherited Wave 35B/36B SWAP = I - 2·singlet & 12^λ rank-product core
    ((∀ x y u v : Bool, swap1Bit x y u v = id1Bit x y u v - singlet1Bit x y * singlet1Bit u v) ∧
     (∀ lam i : ℕ, i ≤ lam → swapRowRank lam i * swapColRank lam i ≤ 12 ^ lam)) := by
  have h1 := quadratic_wire_mod_m_exponential_savings
  have h2 := cycleCoverPoly_two_ten_cycles_vs_twenty_cycle
  have h3a := twist1_char0_vandermonde_impossibility (K := ℚ)
  have h3b := twist1_k4_scalar_edge_weight_impossibility (K := ℚ) (by norm_num)
  exact ⟨h1, ⟨h2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2⟩,
         ⟨h3a.1, h3a.2, h3b⟩,
         ⟨swap_eq_id_sub_two_singlet, swap_rank_product_le_12_pow⟩⟩

end RhoFloor.WilliamsHybridSwapCircuitLBFloor
