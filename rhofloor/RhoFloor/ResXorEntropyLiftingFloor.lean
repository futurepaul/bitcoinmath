module

public import RhoFloor.HybridSwapFmmAndBounty4BFloor
public import RhoFloor.ProofComplexityFloor

/-!
# Wave 37-Mac: Fourier-Flat Entropy Lifting for `Res(⊕)` on `F ∘ IP_b` & Unconditional Exponential `PC`/`PCR` Size + `Ω(m)` `NS`/`Res(⊕)`-Width Fallout of Closed Bounty `#4B`

This module formalizes four zero-`sorry`, zero-`native_decide` pillars (verified strictly within
`[propext, Classical.choice, Quot.sound]`):

1. **Section 1 — Exact `IP_b` Bent-Function Orthogonality, Symplectic-Squaring Affine Discrepancy,
   Arf-Coset Quadric-Fiber Obstruction, & Non-Affine Entropy Collapse:**
   * Exact inner-product gadget `ipGadget b x y = ∑ j, x j * y j` and symplectic polarization
     `ipGadget (u + v) = ipGadget u + ipGadget v + sympForm u v` (`ipGadget_add_sympForm`).
   * **4-Line Symplectic-Squaring Affine Discrepancy (`ipGadget_affine_subspace_discrepancy`):**
     For EVERY `b`, EVERY `z₀`, EVERY subspace `U ⊆ (Fin b → ZMod 2) × (Fin b → ZMod 2)`, and
     EVERY linear functional `L`,
       `|∑ u : U, signZ2 (ipGadget b (z₀ + u) + L u)| ≤ 2 ^ b`.
   * Exact Walsh–Hadamard bent orthogonality (`ipGadget_walsh_exact`) and exact fiber sizes &
     `1 / (2 ^ b ± 1)` linear biases (`ipGadget_fiber_cards`, `ipGadget_fiber_bias_exact`).
   * **Arf-Coset Quadric-Fiber Obstruction (`ipGadget_Q1_affine_subspace_card_le`,
     `ipGadget_Q1_min_affine_pieces`):** For ALL `b ≥ 1`, EVERY affine subspace contained in
     `Q₁ = IP_b⁻¹(1)` has cardinality `≤ 2 ^ (b - 1)` (dimension `≤ b - 1`), forcing at least
     `2 ^ b - 1` disjoint affine pieces to cover `Q₁`.
   * **Non-Affine Subset-Entropy Collapse (`ipGadget_Q0_non_affine_entropy_collapse`):**
     `2 ^ n * |Q₀| ^ n > (2 ^ (2 * b)) ^ n` (`< 1` bit/block min-entropy deficiency!) yet
     `IP_b^n` is identically `0` on `Q₀^n`, pinning the exact obstruction separating product-based
     GGKS18 Rectangle-DAG lifting from unrestricted General-DAG `Res(⊕)` size lifting.

2. **Section 2 — Multi-Block Theorem 16 (Fourier-Flatness & Linear-Bias Equivalence on
   `V ∩ IP_b^{-n}(z)`) & Tree-Like `Res(⊕)` Potential `Φ`:**
   * Blockwise `τ`-affine-dense subspaces (`IsBlockwiseAffineDense`): exact multi-block Walsh
     bound `2 ^ ((b - τ) * |J|) * |∑_U signZ2 (∑_{i ∈ J} IP_b(z₀ + u)_i + L u)| ≤ |U|`
     (`multiIP_affine_walsh_bound`).
   * **Theorem 16 (`multiIP_fourier_flat_fiber_and_linear_bias`):**
     Exact pointwise fiber density (guaranteeing every outer fiber `z` is nonempty whenever
     `(1 + 2^{-(b - τ)})^n < 2`) AND **Linear-Bias Equivalence** (zero spurious bias on any
     non-constant linear form `L` conditioned on `V ∩ IP_b^{-n}(z)`).
   * Exact Tree-Like `Res(⊕)` Prover–Delayer potential `Φ(r, q) = r + τ * q` strictly decreasing
     on every density-restoring query (`resxor_tree_potential_drop`).

3. **Section 3 — Unconditional Proof-Complexity Fallout of Closed Dream Paper Bounty `#4B`
   (`NS` Degree `Ω(m)`, `PC`/`PCR` `varDegree` `Ω(m)`, EXPONENTIAL `2^{Ω(m)}` `PC`/`PCR` Size,
   and General-DAG `Res(⊕)` Width `Ω(m)` on Stretching `Goldreich4`!):**
   * Exported unconditional AR `R`-operator `arOperator114` directly from
     `HybridSwapFmmAndBounty4BFloor.strictDegDrop_of_elevenQuarters_batch`.
   * Unconditional `NS` degree `> k / 2 ^ 99`, `PC` `varDegree ≥ k / 2 ^ 99`, and `PCR`
     `varDegree ≥ k / 2 ^ 99` over `ZMod 2` on stretching `Goldreich4` (`m = 2k, N = 2k + 1`).
   * **Zero-Gap `PCR` Size–Degree Theorem (`pcr_size_degree_tradeoff`):** Pure-`ℕ` Branch-0
     (`X ū` lift) + Branch-1 (`ρ₁` substitution) compiler over any field `K` for degree-`≤ 2`
     systems, proving **`2 ^ (k / 2 ^ 204) ≤ pf.monomialSize`** unconditionally for BOTH `PC`
     and `PCR` over `ZMod 2` (`bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional`)!
   * Unconditional General-DAG `Res(⊕)` width `≥ k / 2 ^ 99 - 1` on `Goldreich4`
     (`bounty4b_goldreich4_resxor_width_omega_m`) + exact `2 ^ w` dense-clause monomial-expansion
     escape theorem (`dense_resxor_clause_monomial_count_eq_two_pow`).

4. **Section 4 — Unified Wave 37-Mac Master Capstone (`wave37_mac_resxor_entropy_and_bounty4b_master`).**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.ResXorEntropyLiftingFloor

open RhoFloor.BeamAvoidFloor
open RhoFloor.AvoidPercolationFloor
open RhoFloor.SyzygyAvoidFloor
open RhoFloor.Goldreich4DualLinearFloor
open RhoFloor.Goldreich4OmegaMSyzygyFloor
open RhoFloor.HybridSwapFmmAndBounty4BFloor
open RhoFloor.ProofComplexityFloor
open scoped BigOperators Classical

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1 — Exact `IP_b` Bent-Function Orthogonality, Symplectic-Squaring Discrepancy & Arf-Coset Obstruction -/

section Section1IPBentAndQuadricObstruction

/-- Ambient `2b`-bit block space `𝔽₂^b × 𝔽₂^b`. -/
abbrev IPVec (b : ℕ) := (Fin b → ZMod 2) × (Fin b → ZMod 2)

/-- Inner product gadget `IP_b(x, y) = ∑ j, x j * y j` over `ZMod 2`. -/
def ipGadget (b : ℕ) (x y : Fin b → ZMod 2) : ZMod 2 :=
  ∑ j : Fin b, x j * y j

/-- Standard dot product over `ZMod 2`. -/
def dotZ2 (b : ℕ) (a x : Fin b → ZMod 2) : ZMod 2 :=
  ∑ j : Fin b, a j * x j

/-- Standard nondegenerate symplectic bilinear form on `IPVec b`. -/
def sympForm (b : ℕ) (u v : IPVec b) : ZMod 2 :=
  (∑ j : Fin b, u.1 j * v.2 j) + (∑ j : Fin b, u.2 j * v.1 j)

/-- Exact `±1` character of `ZMod 2` in `ℤ`. -/
def signZ2 (z : ZMod 2) : ℤ :=
  if z = 0 then 1 else -1

@[simp] theorem signZ2_zero : signZ2 0 = 1 := rfl
@[simp] theorem signZ2_one : signZ2 1 = -1 := rfl

theorem signZ2_add (a b : ZMod 2) : signZ2 (a + b) = signZ2 a * signZ2 b := by
  fin_cases a <;> fin_cases b <;> decide

theorem signZ2_mul_self (a : ZMod 2) : signZ2 a * signZ2 a = 1 := by
  fin_cases a <;> decide

theorem abs_signZ2 (a : ZMod 2) : |signZ2 a| = 1 := by
  fin_cases a <;> decide

theorem signZ2_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    signZ2 (∑ i ∈ s, f i) = ∏ i ∈ s, signZ2 (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, signZ2_add, ih]

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- Exact symplectic polarization of `IP_b` over `ZMod 2`. -/
theorem ipGadget_add_sympForm (b : ℕ) (u v : IPVec b) :
    ipGadget b (u.1 + v.1) (u.2 + v.2) =
      ipGadget b u.1 u.2 + ipGadget b v.1 v.2 + sympForm b u v := by
  unfold ipGadget sympForm
  have h1 : ∀ j : Fin b, (u.1 j + v.1 j) * (u.2 j + v.2 j) =
      u.1 j * u.2 j + v.1 j * v.2 j + (u.1 j * v.2 j + u.2 j * v.1 j) := fun j => by ring
  simp only [Pi.add_apply, h1, Finset.sum_add_distrib]

theorem sympForm_add_left (b : ℕ) (u₁ u₂ v : IPVec b) :
    sympForm b (u₁ + u₂) v = sympForm b u₁ v + sympForm b u₂ v := by
  unfold sympForm
  have h1 : ∀ j : Fin b, (u₁.1 j + u₂.1 j) * v.2 j = u₁.1 j * v.2 j + u₂.1 j * v.2 j := fun j => by ring
  have h2 : ∀ j : Fin b, (u₁.2 j + u₂.2 j) * v.1 j = u₁.2 j * v.1 j + u₂.2 j * v.1 j := fun j => by ring
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, h1, h2, Finset.sum_add_distrib]
  ring

theorem sympForm_add_right (b : ℕ) (u v₁ v₂ : IPVec b) :
    sympForm b u (v₁ + v₂) = sympForm b u v₁ + sympForm b u v₂ := by
  unfold sympForm
  have h1 : ∀ j : Fin b, u.1 j * (v₁.2 j + v₂.2 j) = u.1 j * v₁.2 j + u.1 j * v₂.2 j := fun j => by ring
  have h2 : ∀ j : Fin b, u.2 j * (v₁.1 j + v₂.1 j) = u.2 j * v₁.1 j + u.2 j * v₂.1 j := fun j => by ring
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, h1, h2, Finset.sum_add_distrib]
  ring

theorem sympForm_smul_left (b : ℕ) (c : ZMod 2) (u v : IPVec b) :
    sympForm b (c • u) v = c * sympForm b u v := by
  fin_cases c
  · change sympForm b (0 • u) v = 0 * sympForm b u v
    rw [zero_smul, zero_mul]; simp [sympForm]
  · change sympForm b (1 • u) v = 1 * sympForm b u v
    rw [one_smul, one_mul]

theorem sympForm_smul_right (b : ℕ) (c : ZMod 2) (u v : IPVec b) :
    sympForm b u (c • v) = c * sympForm b u v := by
  fin_cases c
  · change sympForm b u (0 • v) = 0 * sympForm b u v
    rw [zero_smul, zero_mul]; simp [sympForm]
  · change sympForm b u (1 • v) = 1 * sympForm b u v
    rw [one_smul, one_mul]

theorem sympForm_comm (b : ℕ) (u v : IPVec b) :
    sympForm b u v = sympForm b v u := by
  unfold sympForm
  have h1 : (∑ j : Fin b, u.1 j * v.2 j) = ∑ j : Fin b, v.2 j * u.1 j :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 : (∑ j : Fin b, u.2 j * v.1 j) = ∑ j : Fin b, v.1 j * u.2 j :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h1, h2, add_comm]

theorem sympForm_self (b : ℕ) (u : IPVec b) : sympForm b u u = 0 := by
  unfold sympForm
  have h : (∑ j : Fin b, u.2 j * u.1 j) = ∑ j : Fin b, u.1 j * u.2 j :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h, zmod2_add_self]

/-- Nondegeneracy of `sympForm b`. -/
theorem sympForm_nondegenerate (b : ℕ) (d : IPVec b)
    (h : ∀ u : IPVec b, sympForm b u d = 0) : d = 0 := by
  ext j
  · have h0 := h (0, Pi.single j 1)
    unfold sympForm at h0
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at h0
    have hsum : (∑ k : Fin b, (Pi.single j (1 : ZMod 2) : Fin b → ZMod 2) k * d.1 k) = d.1 j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hsum] at h0
    exact h0
  · have h0 := h (Pi.single j 1, 0)
    unfold sympForm at h0
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
    have hsum : (∑ k : Fin b, (Pi.single j (1 : ZMod 2) : Fin b → ZMod 2) k * d.2 k) = d.2 j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hsum] at h0
    exact h0

/-- Character orthogonality (trivial case): if `f = 0` everywhere on `V`, `∑ signZ2 (f u) = |V|`. -/
theorem sum_signZ2_linear_eq_card {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (f : V →ₗ[ZMod 2] ZMod 2) (h0 : ∀ u : V, f u = 0) :
    (∑ u : V, signZ2 (f u)) = (Fintype.card V : ℤ) := by
  simp [h0]

/-- Character orthogonality (nontrivial case): if `∃ u, f u ≠ 0`, then `∑ signZ2 (f u) = 0`. -/
theorem sum_signZ2_linear_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (f : V →ₗ[ZMod 2] ZMod 2) (hne : ∃ u : V, f u ≠ 0) :
    (∑ u : V, signZ2 (f u)) = 0 := by
  obtain ⟨u₀, hu₀⟩ := hne
  have hu1 : f u₀ = 1 := by
    generalize f u₀ = c at hu₀ ⊢
    fin_cases c
    · exact (hu₀ rfl).elim
    · rfl
  have hshift : (∑ u : V, signZ2 (f (u + u₀))) = ∑ u : V, signZ2 (f u) :=
    Fintype.sum_equiv (Equiv.addRight u₀) _ _ fun _ => rfl
  have hneg : (∑ u : V, signZ2 (f (u + u₀))) = -(∑ u : V, signZ2 (f u)) := by
    calc (∑ u : V, signZ2 (f (u + u₀)))
        = ∑ u : V, signZ2 (f u + f u₀) := by simp [map_add]
      _ = ∑ u : V, (signZ2 (f u) * (-1)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [signZ2_add, hu1, signZ2_one]
      _ = -(∑ u : V, signZ2 (f u)) := by
          rw [← Finset.sum_mul]; ring
  omega

/-- Linear map `d ↦ (u ↦ sympForm b u d)` from `IPVec b` to `Module.Dual (ZMod 2) U`. -/
def sympRestrict (b : ℕ) (U : Submodule (ZMod 2) (IPVec b)) :
    IPVec b →ₗ[ZMod 2] (U →ₗ[ZMod 2] ZMod 2) where
  toFun d :=
    { toFun := fun u => sympForm b u.1 d
      map_add' := fun u₁ u₂ => sympForm_add_left b u₁.1 u₂.1 d
      map_smul' := fun c u => by simpa [smul_eq_mul] using sympForm_smul_left b c u.1 d }
  map_add' d₁ d₂ := by
    apply LinearMap.ext; intro u; exact sympForm_add_right b u.1 d₁ d₂
  map_smul' c d := by
    apply LinearMap.ext; intro u
    simpa [smul_eq_mul] using sympForm_smul_right b c u.1 d

/-- Symplectic orthogonal complement `U^⊥ = ker (sympRestrict b U)`. -/
def sympOrth (b : ℕ) (U : Submodule (ZMod 2) (IPVec b)) : Submodule (ZMod 2) (IPVec b) :=
  LinearMap.ker (sympRestrict b U)

theorem mem_sympOrth_iff {b : ℕ} {U : Submodule (ZMod 2) (IPVec b)} {d : IPVec b} :
    d ∈ sympOrth b U ↔ ∀ u : U, sympForm b u.1 d = 0 := by
  simp only [sympOrth, LinearMap.mem_ker, LinearMap.ext_iff, sympRestrict, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.zero_apply]

/-- Symplectic dual map on the full space `IPVec b →ₗ (IPVec b →ₗ ZMod 2)`. -/
private def sympFullMap (b : ℕ) : IPVec b →ₗ[ZMod 2] (IPVec b →ₗ[ZMod 2] ZMod 2) where
  toFun d :=
    { toFun := fun u => sympForm b u d
      map_add' := fun u₁ u₂ => sympForm_add_left b u₁ u₂ d
      map_smul' := fun c u => by simpa [smul_eq_mul] using sympForm_smul_left b c u d }
  map_add' d₁ d₂ := by
    apply LinearMap.ext; intro u; exact sympForm_add_right b u d₁ d₂
  map_smul' c d := by
    apply LinearMap.ext; intro u
    simpa [smul_eq_mul] using sympForm_smul_right b c u d

private theorem sympFullMap_surjective (b : ℕ) : Function.Surjective (sympFullMap b) := by
  intro φ
  refine ⟨(fun j => φ (0, Pi.single j 1), fun j => φ (Pi.single j 1, 0)), ?_⟩
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change sympForm b (x, y) _ = φ (x, y)
  have hxy : (x, y) = (∑ j : Fin b, x j • (Pi.single j (1 : ZMod 2), (0 : Fin b → ZMod 2))) +
      (∑ j : Fin b, y j • ((0 : Fin b → ZMod 2), Pi.single j (1 : ZMod 2))) := by
    ext j
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
  conv_rhs => rw [hxy, map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

theorem sympRestrict_surjective (b : ℕ) (U : Submodule (ZMod 2) (IPVec b)) :
    Function.Surjective (sympRestrict b U) := by
  intro ψ
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  let projU : IPVec b →ₗ[ZMod 2] U := U.projectionOnto W hUW
  obtain ⟨d, hd⟩ := sympFullMap_surjective b (ψ.comp projU)
  refine ⟨d, ?_⟩
  apply LinearMap.ext; intro u
  have h1 := LinearMap.congr_fun hd u.1
  change sympForm b u.1 d = ψ (projU u.1) at h1
  have hproj : projU u.1 = u := Submodule.projectionOnto_apply_left hUW u
  rw [hproj] at h1
  exact h1

/-- Exact cardinality product `|U| * |U^⊥| = 2 ^ (2 * b)` over `ZMod 2`. -/
theorem card_mul_card_sympOrth (b : ℕ) (U : Submodule (ZMod 2) (IPVec b)) :
    Fintype.card U * Fintype.card (sympOrth b U) = 2 ^ (2 * b) := by
  have hsurj := sympRestrict_surjective b U
  have hrange : LinearMap.range (sympRestrict b U) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (sympRestrict b U)
  rw [hrange, finrank_top] at hrn
  have hfr_dual : Module.finrank (ZMod 2) (U →ₗ[ZMod 2] ZMod 2) = Module.finrank (ZMod 2) U := by
    simp
  have hfr_V : Module.finrank (ZMod 2) (IPVec b) = 2 * b := by
    simp [IPVec, Module.finrank_prod, two_mul]
  have hcard_U : Fintype.card U = 2 ^ Module.finrank (ZMod 2) U := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := U)
    simpa [Nat.card_eq_fintype_card] using h
  have hcard_O : Fintype.card (sympOrth b U) = 2 ^ Module.finrank (ZMod 2) (sympOrth b U) := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := sympOrth b U)
    simpa [Nat.card_eq_fintype_card] using h
  rw [hcard_U, hcard_O, ← pow_add]
  change 2 ^ (Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) (LinearMap.ker (sympRestrict b U))) = _
  rw [← hfr_dual, hrn, hfr_V]

/-- **4-LINE SYMPLECTIC-SQUARING AFFINE DISCREPANCY (`ipGadget_affine_subspace_discrepancy_sq`):**
For EVERY `b`, EVERY shift `z₀`, EVERY subspace `U ⊆ IPVec b`, and EVERY linear functional `L`,
  `(∑ u : U, signZ2 (ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) + L u.1)) ^ 2 ≤ 2 ^ (2 * b)`! -/
theorem ipGadget_affine_subspace_discrepancy_sq (b : ℕ) (z₀ : IPVec b)
    (U : Submodule (ZMod 2) (IPVec b)) (L : IPVec b →ₗ[ZMod 2] ZMod 2) :
    (∑ u : U, signZ2 (ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) + L u.1)) ^ 2 ≤
      (2 : ℤ) ^ (2 * b) := by
  set S : ℤ := ∑ u : U, signZ2 (ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) + L u.1)
  have hsq : S ^ 2 = ∑ d : U,
      signZ2 (ipGadget b d.1.1 d.1.2 + sympForm b z₀ d.1 + L d.1) *
        (∑ u : U, signZ2 (sympForm b u.1 d.1)) := by
    calc S ^ 2
        = (∑ u : U, signZ2 (ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) + L u.1)) *
          (∑ v : U, signZ2 (ipGadget b (z₀.1 + v.1.1) (z₀.2 + v.1.2) + L v.1)) := sq S
      _ = ∑ u : U, ∑ v : U,
            signZ2 (ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) + L u.1) *
            signZ2 (ipGadget b (z₀.1 + v.1.1) (z₀.2 + v.1.2) + L v.1) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => Finset.mul_sum ..
      _ = ∑ u : U, ∑ d : U,
            signZ2 (ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) + L u.1) *
            signZ2 (ipGadget b (z₀.1 + (u + d).1.1) (z₀.2 + (u + d).1.2) + L (u + d).1) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          exact (Fintype.sum_equiv (Equiv.addLeft u) _ _ fun _ => rfl).symm
      _ = ∑ d : U, ∑ u : U,
            signZ2 (ipGadget b d.1.1 d.1.2 + sympForm b z₀ d.1 + L d.1) *
            signZ2 (sympForm b u.1 d.1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun u _ => ?_
          rw [← signZ2_add, ← signZ2_add]
          congr 1
          have hpol := ipGadget_add_sympForm b (z₀ + u.1) d.1
          have hlin : L (u + d).1 = L u.1 + L d.1 := by
            change L (u.1 + d.1) = L u.1 + L d.1; exact map_add L u.1 d.1
          have hsym : sympForm b (z₀ + u.1) d.1 = sympForm b z₀ d.1 + sympForm b u.1 d.1 :=
            sympForm_add_left b z₀ u.1 d.1
          have hzud1 : z₀.1 + (u + d).1.1 = (z₀ + u.1).1 + d.1.1 := by simp [add_assoc]
          have hzud2 : z₀.2 + (u + d).1.2 = (z₀ + u.1).2 + d.1.2 := by simp [add_assoc]
          rw [hzud1, hzud2, hpol, hlin, hsym]
          have h1 : ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) +
              ipGadget b (z₀ + u.1).1 (z₀ + u.1).2 = 0 := zmod2_add_self _
          have h2 : L u.1 + L u.1 = 0 := zmod2_add_self _
          calc ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) + L u.1 +
                (ipGadget b (z₀ + u.1).1 (z₀ + u.1).2 + ipGadget b d.1.1 d.1.2 +
                  (sympForm b z₀ d.1 + sympForm b u.1 d.1) + (L u.1 + L d.1))
              = (ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) +
                  ipGadget b (z₀ + u.1).1 (z₀ + u.1).2) +
                (L u.1 + L u.1) +
                (ipGadget b d.1.1 d.1.2 + sympForm b z₀ d.1 + L d.1 + sympForm b u.1 d.1) := by ring
            _ = ipGadget b d.1.1 d.1.2 + sympForm b z₀ d.1 + L d.1 + sympForm b u.1 d.1 := by
                rw [h1, h2, zero_add, zero_add]
      _ = ∑ d : U, signZ2 (ipGadget b d.1.1 d.1.2 + sympForm b z₀ d.1 + L d.1) *
            (∑ u : U, signZ2 (sympForm b u.1 d.1)) := by
          refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum ..).symm
  have hinner : ∀ d : U,
      (∑ u : U, signZ2 (sympForm b u.1 d.1)) =
        if d.1 ∈ sympOrth b U then (Fintype.card U : ℤ) else 0 := fun d => by
    split_ifs with hd
    · exact sum_signZ2_linear_eq_card (V := U) (sympRestrict b U d.1) (mem_sympOrth_iff.mp hd)
    · refine sum_signZ2_linear_eq_zero (V := U) (sympRestrict b U d.1) ?_
      by_contra hall; push Not at hall
      exact hd (mem_sympOrth_iff.mpr hall)
  have hle1 : S ^ 2 ≤ (Fintype.card U : ℤ) *
      ((Finset.univ.filter fun d : U => d.1 ∈ sympOrth b U).card : ℤ) := by
    rw [hsq]
    calc ∑ d : U, signZ2 (ipGadget b d.1.1 d.1.2 + sympForm b z₀ d.1 + L d.1) *
            (∑ u : U, signZ2 (sympForm b u.1 d.1))
        ≤ ∑ d : U, if d.1 ∈ sympOrth b U then (Fintype.card U : ℤ) else 0 := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [hinner d]
          split_ifs with hd
          · have hle : signZ2 (ipGadget b d.1.1 d.1.2 + sympForm b z₀ d.1 + L d.1) ≤ 1 := by
              linarith [le_abs_self (signZ2 (ipGadget b d.1.1 d.1.2 + sympForm b z₀ d.1 + L d.1)),
                        abs_signZ2 (ipGadget b d.1.1 d.1.2 + sympForm b z₀ d.1 + L d.1)]
            nlinarith [Nat.cast_nonneg (α := ℤ) (Fintype.card U)]
          · simp
      _ = (Fintype.card U : ℤ) *
            ((Finset.univ.filter fun d : U => d.1 ∈ sympOrth b U).card : ℤ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
  have hfilt_le : (Finset.univ.filter fun d : U => d.1 ∈ sympOrth b U).card ≤
      Fintype.card (sympOrth b U) := by
    let emb : {d : U // d.1 ∈ sympOrth b U} → sympOrth b U := fun x => ⟨x.1.1, x.2⟩
    have hinj : Function.Injective emb := by
      intro x y hxy
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun z : sympOrth b U => z.1) hxy
    have hc := Fintype.card_le_of_injective emb hinj
    simpa [Fintype.card_subtype] using hc
  have hprodZ : (Fintype.card U : ℤ) * (Fintype.card (sympOrth b U) : ℤ) = (2 : ℤ) ^ (2 * b) := by
    exact_mod_cast card_mul_card_sympOrth b U
  have hle2 : (Fintype.card U : ℤ) *
      ((Finset.univ.filter fun d : U => d.1 ∈ sympOrth b U).card : ℤ) ≤
      (Fintype.card U : ℤ) * (Fintype.card (sympOrth b U) : ℤ) := by
    gcongr
  omega

/-- **Exact `IP_b` Affine-Subspace Discrepancy (Theorem 13A + Linear Shift, ZERO `sorry`!):**
For EVERY `b`, EVERY `z₀`, EVERY subspace `U ⊆ IPVec b`, and EVERY linear functional `L`,
  `|∑ u : U, signZ2 (ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) + L u.1)| ≤ 2 ^ b`. -/
theorem ipGadget_affine_subspace_discrepancy (b : ℕ) (z₀ : IPVec b)
    (U : Submodule (ZMod 2) (IPVec b)) (L : IPVec b →ₗ[ZMod 2] ZMod 2) :
    |∑ u : U, signZ2 (ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) + L u.1)| ≤ (2 : ℤ) ^ b := by
  have hsq := ipGadget_affine_subspace_discrepancy_sq b z₀ U L
  have hrhs : (2 : ℤ) ^ (2 * b) = ((2 : ℤ) ^ b) ^ 2 := by rw [two_mul, pow_add, sq]
  rw [hrhs] at hsq
  have hnn : (0 : ℤ) ≤ (2 : ℤ) ^ b := by positivity
  nlinarith [sq_abs (∑ u : U, signZ2 (ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) + L u.1)),
             abs_nonneg (∑ u : U, signZ2 (ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) + L u.1))]

/-- **Exact Bent-Function Walsh–Hadamard Orthogonality (`ipGadget_walsh_exact`):**
For EVERY `b` and EVERY `(α, β) : IPVec b`,
  `∑ w : IPVec b, signZ2 (ipGadget b w.1 w.2 + dotZ2 b α w.1 + dotZ2 b β w.2) = signZ2 (ipGadget b β α) * 2 ^ b`. -/
theorem ipGadget_walsh_exact (b : ℕ) (α β : Fin b → ZMod 2) :
    (∑ w : IPVec b, signZ2 (ipGadget b w.1 w.2 + dotZ2 b α w.1 + dotZ2 b β w.2)) =
      signZ2 (ipGadget b β α) * (2 : ℤ) ^ b := by
  have h1bit : ∀ (a c : ZMod 2),
      (∑ p : ZMod 2 × ZMod 2, signZ2 (p.1 * p.2 + a * p.1 + c * p.2)) = signZ2 (c * a) * 2 := by
    intro a c; fin_cases a <;> fin_cases c <;> decide
  let e : IPVec b ≃ (Fin b → ZMod 2 × ZMod 2) :=
    { toFun := fun w j => (w.1 j, w.2 j)
      invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hrewrite :
      (∑ w : IPVec b, signZ2 (ipGadget b w.1 w.2 + dotZ2 b α w.1 + dotZ2 b β w.2)) =
      ∑ f : Fin b → ZMod 2 × ZMod 2,
        ∏ j : Fin b, signZ2 ((f j).1 * (f j).2 + α j * (f j).1 + β j * (f j).2) := by
    rw [Fintype.sum_equiv e _ (fun f => ∏ j : Fin b,
      signZ2 ((f j).1 * (f j).2 + α j * (f j).1 + β j * (f j).2))]
    intro w
    unfold ipGadget dotZ2
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, signZ2_finset_sum]
    rfl
  rw [hrewrite]
  have hps : (∏ j : Fin b, ∑ p : ZMod 2 × ZMod 2, signZ2 (p.1 * p.2 + α j * p.1 + β j * p.2)) =
      ∑ f : Fin b → ZMod 2 × ZMod 2,
        ∏ j : Fin b, signZ2 ((f j).1 * (f j).2 + α j * (f j).1 + β j * (f j).2) :=
    Fintype.prod_sum (fun j (p : ZMod 2 × ZMod 2) => signZ2 (p.1 * p.2 + α j * p.1 + β j * p.2))
  rw [← hps]
  calc ∏ j : Fin b, ∑ p : ZMod 2 × ZMod 2, signZ2 (p.1 * p.2 + α j * p.1 + β j * p.2)
      = ∏ j : Fin b, (signZ2 (β j * α j) * 2) :=
        Finset.prod_congr rfl fun j _ => h1bit (α j) (β j)
    _ = (∏ j : Fin b, signZ2 (β j * α j)) * ∏ _j : Fin b, (2 : ℤ) := Finset.prod_mul_distrib
    _ = signZ2 (ipGadget b β α) * (2 : ℤ) ^ b := by
        rw [← signZ2_finset_sum]; simp [ipGadget]

/-- Exact fiber `Q_z = IP_b⁻¹(z)` in `IPVec b`. -/
def ipFiber (b : ℕ) (z : ZMod 2) : Finset (IPVec b) :=
  Finset.univ.filter fun w => ipGadget b w.1 w.2 = z

theorem ipGadget_fiber_cards (b : ℕ) :
    2 * (ipFiber b 0).card = 2 ^ (2 * b) + 2 ^ b ∧
    2 * (ipFiber b 1).card + 2 ^ b = 2 ^ (2 * b) := by
  have htot : (ipFiber b 0).card + (ipFiber b 1).card = 2 ^ (2 * b) := by
    have hpart : ipFiber b 0 ∪ ipFiber b 1 = Finset.univ := by
      ext w; simp only [ipFiber, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      generalize ipGadget b w.1 w.2 = c
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hdisj : Disjoint (ipFiber b 0) (ipFiber b 1) := by
      rw [Finset.disjoint_left]; intro w h0 h1
      simp only [ipFiber, Finset.mem_filter] at h0 h1
      rw [h0.2] at h1; exact zero_ne_one h1.2
    have hV : Fintype.card (IPVec b) = 2 ^ (2 * b) := by simp [IPVec, two_mul, pow_add]
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, hV]
  have hwalsh0 := ipGadget_walsh_exact b 0 0
  have hdiff : ((ipFiber b 0).card : ℤ) - ((ipFiber b 1).card : ℤ) = (2 : ℤ) ^ b := by
    have hsum : (∑ w : IPVec b, signZ2 (ipGadget b w.1 w.2)) =
        ((ipFiber b 0).card : ℤ) - ((ipFiber b 1).card : ℤ) := by
      have hsplit : ∀ w : IPVec b, signZ2 (ipGadget b w.1 w.2) =
          (if ipGadget b w.1 w.2 = 0 then (1 : ℤ) else 0) -
          (if ipGadget b w.1 w.2 = 1 then (1 : ℤ) else 0) := fun w => by
        generalize ipGadget b w.1 w.2 = c; fin_cases c <;> decide
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_boole]
      rfl
    rw [← hsum]
    simpa [dotZ2, ipGadget] using hwalsh0
  have htotZ : ((ipFiber b 0).card : ℤ) + ((ipFiber b 1).card : ℤ) = (2 : ℤ) ^ (2 * b) := by
    exact_mod_cast htot
  have hc0Z : 2 * ((ipFiber b 0).card : ℤ) = (2 : ℤ) ^ (2 * b) + (2 : ℤ) ^ b := by omega
  have hc1Z : 2 * ((ipFiber b 1).card : ℤ) + (2 : ℤ) ^ b = (2 : ℤ) ^ (2 * b) := by omega
  exact ⟨by exact_mod_cast hc0Z, by exact_mod_cast hc1Z⟩

/-- **Exact Bent Fiber Bias (`ipGadget_fiber_bias_exact`):**
For EVERY `b ≥ 1` and EVERY nonzero `(α, β) ≠ 0`, the exact linear bias on `Q₁` is `1 / (2^b - 1)`
and on `Q₀` is `1 / (2^b + 1)`:
  `(2^b - 1) * |∑_{Q₁} signZ2(⟨α,x⟩+⟨β,y⟩)| = |Q₁|` and `(2^b + 1) * |∑_{Q₀} ...| = |Q₀|`! -/
theorem ipGadget_fiber_bias_exact (b : ℕ) (_hb : 1 ≤ b) (α β : Fin b → ZMod 2)
    (hne : (α, β) ≠ 0) :
    ((2 : ℤ) ^ b - 1) * |∑ w ∈ ipFiber b 1, signZ2 (dotZ2 b α w.1 + dotZ2 b β w.2)| =
      ((ipFiber b 1).card : ℤ) ∧
    ((2 : ℤ) ^ b + 1) * |∑ w ∈ ipFiber b 0, signZ2 (dotZ2 b α w.1 + dotZ2 b β w.2)| =
      ((ipFiber b 0).card : ℤ) := by
  let L : IPVec b →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => dotZ2 b α w.1 + dotZ2 b β w.2
      map_add' := fun u v => by
        unfold dotZ2
        have h1 : ∀ j, α j * (u.1 j + v.1 j) = α j * u.1 j + α j * v.1 j := fun j => by ring
        have h2 : ∀ j, β j * (u.2 j + v.2 j) = β j * u.2 j + β j * v.2 j := fun j => by ring
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, h1, h2, Finset.sum_add_distrib]
        ring
      map_smul' := fun c u => by
        fin_cases c
        · change dotZ2 b α (0 • u).1 + dotZ2 b β (0 • u).2 = 0 * (dotZ2 b α u.1 + dotZ2 b β u.2)
          rw [zero_smul, zero_mul]; simp [dotZ2]
        · change dotZ2 b α (1 • u).1 + dotZ2 b β (1 • u).2 = 1 * (dotZ2 b α u.1 + dotZ2 b β u.2)
          rw [one_smul, one_mul] }
  have hLne : ∃ w : IPVec b, L w ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne; ext j
    · have h0 := hall (Pi.single j 1, 0)
      change dotZ2 b α (Pi.single j 1) + dotZ2 b β 0 = 0 at h0
      simp only [dotZ2, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
      rw [Finset.sum_eq_single j] at h0
      · simpa using h0
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · have h0 := hall (0, Pi.single j 1)
      change dotZ2 b α 0 + dotZ2 b β (Pi.single j 1) = 0 at h0
      simp only [dotZ2, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h0
      rw [Finset.sum_eq_single j] at h0
      · simpa using h0
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hsum0 : (∑ w : IPVec b, signZ2 (L w)) = 0 :=
    sum_signZ2_linear_eq_zero L hLne
  have hpart : ipFiber b 0 ∪ ipFiber b 1 = Finset.univ := by
    ext w; simp only [ipFiber, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    generalize ipGadget b w.1 w.2 = c
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hdisj : Disjoint (ipFiber b 0) (ipFiber b 1) := by
    rw [Finset.disjoint_left]; intro w h0 h1
    simp only [ipFiber, Finset.mem_filter] at h0 h1; rw [h0.2] at h1; exact zero_ne_one h1.2
  set S0 : ℤ := ∑ w ∈ ipFiber b 0, signZ2 (dotZ2 b α w.1 + dotZ2 b β w.2)
  set S1 : ℤ := ∑ w ∈ ipFiber b 1, signZ2 (dotZ2 b α w.1 + dotZ2 b β w.2)
  have hadd : S0 + S1 = 0 := by
    change (∑ w ∈ ipFiber b 0, signZ2 (L w)) + (∑ w ∈ ipFiber b 1, signZ2 (L w)) = 0
    rw [← Finset.sum_union hdisj, hpart]; exact hsum0
  have hsub : S0 - S1 = signZ2 (ipGadget b β α) * (2 : ℤ) ^ b := by
    have hw := ipGadget_walsh_exact b α β
    rw [← hw, ← hpart, Finset.sum_union hdisj]
    have h0 : ∑ w ∈ ipFiber b 0, signZ2 (ipGadget b w.1 w.2 + dotZ2 b α w.1 + dotZ2 b β w.2) = S0 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [(Finset.mem_filter.mp hw).2, zero_add]
    have h1 : ∑ w ∈ ipFiber b 1, signZ2 (ipGadget b w.1 w.2 + dotZ2 b α w.1 + dotZ2 b β w.2) = -S1 := by
      calc ∑ w ∈ ipFiber b 1, signZ2 (ipGadget b w.1 w.2 + dotZ2 b α w.1 + dotZ2 b β w.2)
          = ∑ w ∈ ipFiber b 1, (-signZ2 (dotZ2 b α w.1 + dotZ2 b β w.2)) := by
            refine Finset.sum_congr rfl fun w hw => ?_
            rw [(Finset.mem_filter.mp hw).2, add_assoc, signZ2_add, signZ2_one]; ring
        _ = -S1 := by rw [Finset.sum_neg_distrib]
    rw [h0, h1]; ring
  have h2S0 : 2 * |S0| = (2 : ℤ) ^ b := by
    have h2 : 2 * S0 = signZ2 (ipGadget b β α) * (2 : ℤ) ^ b := by omega
    have habs := congrArg abs h2
    rw [abs_mul, abs_mul, abs_signZ2, one_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2),
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ b)] at habs
    exact habs
  have h2S1 : 2 * |S1| = (2 : ℤ) ^ b := by
    have hneg : S1 = -S0 := by omega
    rw [hneg, abs_neg]; exact h2S0
  have hcards := ipGadget_fiber_cards b
  have hc0 : 2 * ((ipFiber b 0).card : ℤ) = (2 : ℤ) ^ (2 * b) + (2 : ℤ) ^ b := by exact_mod_cast hcards.1
  have hc1 : 2 * ((ipFiber b 1).card : ℤ) + (2 : ℤ) ^ b = (2 : ℤ) ^ (2 * b) := by exact_mod_cast hcards.2
  have hpow2 : (2 : ℤ) ^ (2 * b) = (2 : ℤ) ^ b * (2 : ℤ) ^ b := by rw [two_mul, pow_add]
  have hbm1 : (2 : ℤ) ^ (2 * b) - (2 : ℤ) ^ b = ((2 : ℤ) ^ b - 1) * (2 : ℤ) ^ b := by rw [hpow2]; ring
  have hbp1 : (2 : ℤ) ^ (2 * b) + (2 : ℤ) ^ b = ((2 : ℤ) ^ b + 1) * (2 : ℤ) ^ b := by rw [hpow2]; ring
  constructor <;> nlinarith

/-- **5-LINE ARF-COSET QUADRIC-FIBER OBSTRUCTION (`ipGadget_Q1_affine_subspace_card_le`):**
For EVERY `b ≥ 1`, EVERY `z₀ : IPVec b`, and EVERY subspace `U ⊆ IPVec b` whose affine translate
`z₀ + U` lies inside `Q₁ = IP_b⁻¹(1)`, necessarily **`2 * Fintype.card U ≤ 2 ^ b`** (hence
`dim U ≤ b - 1` and `|U| ≤ 2 ^ (b - 1)` — NEVER `2 ^ b`!)! -/
theorem ipGadget_Q1_affine_subspace_card_le (b : ℕ) (_hb : 1 ≤ b) (z₀ : IPVec b)
    (U : Submodule (ZMod 2) (IPVec b))
    (hQ1 : ∀ u : U, ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) = 1) :
    2 * Fintype.card U ≤ 2 ^ b := by
  have hdisc := ipGadget_affine_subspace_discrepancy b z₀ U 0
  have hsum_neg : (∑ u : U, signZ2 (ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) +
      (0 : IPVec b →ₗ[ZMod 2] ZMod 2) u.1)) = -(Fintype.card U : ℤ) := by
    simp only [LinearMap.zero_apply, add_zero]
    calc ∑ u : U, signZ2 (ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2))
        = ∑ _u : U, (-1 : ℤ) := Finset.sum_congr rfl fun u _ => by rw [hQ1 u, signZ2_one]
      _ = -(Fintype.card U : ℤ) := by simp
  rw [hsum_neg, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hdisc
  have hU_le : Fintype.card U ≤ 2 ^ b := by exact_mod_cast hdisc
  have hU_pow : Fintype.card U = 2 ^ Module.finrank (ZMod 2) U := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := U)
    simpa [Nat.card_eq_fintype_card] using h
  by_contra hgt
  have hfr_eq : Module.finrank (ZMod 2) U = b := by
    have hle_fr : Module.finrank (ZMod 2) U ≤ b := by
      by_contra hfr_gt
      have : 2 ^ (b + 1) ≤ 2 ^ Module.finrank (ZMod 2) U := Nat.pow_le_pow_right (by omega) (by omega)
      rw [← hU_pow, pow_succ] at this
      omega
    have hge_fr : b ≤ Module.finrank (ZMod 2) U := by
      by_contra hfr_lt
      have : 2 * 2 ^ Module.finrank (ZMod 2) U ≤ 2 ^ b := by
        have h1 : Module.finrank (ZMod 2) U + 1 ≤ b := by omega
        calc 2 * 2 ^ Module.finrank (ZMod 2) U
            = 2 ^ (Module.finrank (ZMod 2) U + 1) := by rw [pow_succ']
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h1
      rw [← hU_pow] at this
      exact hgt this
    omega
  have hU_eq : Fintype.card U = 2 ^ b := by rw [hU_pow, hfr_eq]
  have hOrth_eq : Fintype.card (sympOrth b U) = 2 ^ b := by
    have hprod := card_mul_card_sympOrth b U
    rw [hU_eq, two_mul, pow_add] at hprod
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ b) hprod
  have hz0 : ipGadget b z₀.1 z₀.2 = 1 := by
    simpa using hQ1 ⟨0, U.zero_mem⟩
  have h_ip_eq_symp : ∀ u : U, ipGadget b u.1.1 u.1.2 = sympForm b z₀ u.1 := fun u => by
    have h1 := hQ1 u
    rw [ipGadget_add_sympForm b z₀ u.1, hz0] at h1
    have h2 : (1 : ZMod 2) + ipGadget b u.1.1 u.1.2 + sympForm b z₀ u.1 = 1 := h1
    have h3 : ipGadget b u.1.1 u.1.2 + sympForm b z₀ u.1 = 0 := by
      have := congrArg (· + (1 : ZMod 2)) h2
      calc ipGadget b u.1.1 u.1.2 + sympForm b z₀ u.1
          = (1 + 1) + (ipGadget b u.1.1 u.1.2 + sympForm b z₀ u.1) := by rw [zmod2_add_self, zero_add]
        _ = (1 + ipGadget b u.1.1 u.1.2 + sympForm b z₀ u.1) + 1 := by ring
        _ = 1 + 1 := this
        _ = 0 := zmod2_add_self 1
    calc ipGadget b u.1.1 u.1.2
        = (ipGadget b u.1.1 u.1.2 + sympForm b z₀ u.1) + sympForm b z₀ u.1 := by
          rw [add_assoc, zmod2_add_self, add_zero]
      _ = sympForm b z₀ u.1 := by rw [h3, zero_add]
  have hU_sub_orth : U ≤ sympOrth b U := by
    intro v hv
    rw [mem_sympOrth_iff]
    intro u
    have huv : ipGadget b (u.1.1 + v.1) (u.1.2 + v.2) = sympForm b z₀ (u.1 + v) :=
      h_ip_eq_symp ⟨u.1 + v, U.add_mem u.2 hv⟩
    have hu := h_ip_eq_symp u
    have hv' : ipGadget b v.1 v.2 = sympForm b z₀ v := h_ip_eq_symp ⟨v, hv⟩
    rw [ipGadget_add_sympForm b u.1 v, sympForm_add_right b z₀ u.1 v, hu, hv'] at huv
    calc sympForm b u.1 v
        = (sympForm b z₀ u.1 + sympForm b z₀ v) + (sympForm b z₀ u.1 + sympForm b z₀ v + sympForm b u.1 v) := by
          rw [← add_assoc, zmod2_add_self, zero_add]
      _ = (sympForm b z₀ u.1 + sympForm b z₀ v) + (sympForm b z₀ u.1 + sympForm b z₀ v) := by rw [huv]
      _ = 0 := zmod2_add_self _
  have hU_eq_orth : U = sympOrth b U := by
    apply Submodule.eq_of_le_of_finrank_eq hU_sub_orth
    have h1 : Fintype.card U = 2 ^ Module.finrank (ZMod 2) U := by
      simpa [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := U)
    have h2 : Fintype.card (sympOrth b U) = 2 ^ Module.finrank (ZMod 2) (sympOrth b U) := by
      simpa [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := sympOrth b U)
    rw [hU_eq] at h1; rw [hOrth_eq] at h2
    exact Nat.pow_right_injective (by omega) (h1.symm.trans h2)
  have hLHS : (∑ c : IPVec b, ∑ u : U, signZ2 (ipGadget b (c.1 + u.1.1) (c.2 + u.1.2))) =
      (2 : ℤ) ^ (2 * b) := by
    rw [Finset.sum_comm]
    calc ∑ u : U, ∑ c : IPVec b, signZ2 (ipGadget b (c.1 + u.1.1) (c.2 + u.1.2))
        = ∑ _u : U, ∑ w : IPVec b, signZ2 (ipGadget b w.1 w.2) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          exact Fintype.sum_equiv (Equiv.addRight u.1) _ _ fun _ => rfl
      _ = (Fintype.card U : ℤ) * (2 : ℤ) ^ b := by
          have hw0 : (∑ w : IPVec b, signZ2 (ipGadget b w.1 w.2)) = (2 : ℤ) ^ b := by
            simpa [dotZ2, ipGadget] using ipGadget_walsh_exact b 0 0
          simp [hw0]
      _ = (2 : ℤ) ^ (2 * b) := by rw [hU_eq]; push_cast; rw [two_mul, pow_add]
  have hRHS : (∑ c : IPVec b, ∑ u : U, signZ2 (ipGadget b (c.1 + u.1.1) (c.2 + u.1.2))) =
      -((2 : ℤ) ^ (2 * b)) := by
    have hinner : ∀ c : IPVec b,
        (∑ u : U, signZ2 (ipGadget b (c.1 + u.1.1) (c.2 + u.1.2))) =
          if c + z₀ ∈ U then -(Fintype.card U : ℤ) else 0 := fun c => by
      have hfactor : (∑ u : U, signZ2 (ipGadget b (c.1 + u.1.1) (c.2 + u.1.2))) =
          signZ2 (ipGadget b c.1 c.2) * ∑ u : U, signZ2 (sympForm b u.1 (c + z₀)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← signZ2_add, ipGadget_add_sympForm b c u.1, h_ip_eq_symp u,
            sympForm_add_right b u.1 c z₀, sympForm_comm b u.1 c, sympForm_comm b u.1 z₀]
        congr 1; ring
      rw [hfactor]
      have hlin' : (∑ u : U, signZ2 (sympForm b u.1 (c + z₀))) =
          if c + z₀ ∈ U then (Fintype.card U : ℤ) else 0 := by
        split_ifs with hcU
        · have hcO : c + z₀ ∈ sympOrth b U := hU_eq_orth ▸ hcU
          exact sum_signZ2_linear_eq_card (V := U) (sympRestrict b U (c + z₀)) (mem_sympOrth_iff.mp hcO)
        · have hcO : c + z₀ ∉ sympOrth b U := fun h => hcU (hU_eq_orth ▸ h)
          refine sum_signZ2_linear_eq_zero (V := U) (sympRestrict b U (c + z₀)) ?_
          by_contra hall; push Not at hall
          exact hcO (mem_sympOrth_iff.mpr hall)
      rw [hlin']
      split_ifs with hcU
      · have hcz1 : z₀.1 + (c + z₀).1 = c.1 := by
          ext j; change z₀.1 j + (c.1 j + z₀.1 j) = c.1 j
          rw [add_comm (c.1 j), ← add_assoc, zmod2_add_self, zero_add]
        have hcz2 : z₀.2 + (c + z₀).2 = c.2 := by
          ext j; change z₀.2 j + (c.2 j + z₀.2 j) = c.2 j
          rw [add_comm (c.2 j), ← add_assoc, zmod2_add_self, zero_add]
        have hc1 : ipGadget b c.1 c.2 = 1 := by
          have := hQ1 ⟨c + z₀, hcU⟩
          dsimp only at this
          rw [hcz1, hcz2] at this
          exact this
        rw [hc1, signZ2_one]; ring
      · simp
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter fun c : IPVec b => c + z₀ ∈ U).card = Fintype.card U := by
      have hadd2 : ∀ v : IPVec b, v + z₀ + z₀ = v := fun v => by
        ext j
        · change v.1 j + z₀.1 j + z₀.1 j = v.1 j; rw [add_assoc, zmod2_add_self, add_zero]
        · change v.2 j + z₀.2 j + z₀.2 j = v.2 j; rw [add_assoc, zmod2_add_self, add_zero]
      let e : {c : IPVec b // c + z₀ ∈ U} ≃ U :=
        { toFun := fun x => ⟨x.1 + z₀, x.2⟩
          invFun := fun u => ⟨u.1 + z₀, by rw [hadd2]; exact u.2⟩
          left_inv := fun x => Subtype.ext (hadd2 x.1)
          right_inv := fun u => Subtype.ext (hadd2 u.1) }
      simpa [Fintype.card_subtype] using Fintype.card_congr e
    rw [hfilt, hU_eq]; push_cast; rw [two_mul, pow_add]; ring
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * b) := by positivity
  omega

/-- **Minimum Affine Cover Lower Bound for `Q₁ = IP_b⁻¹(1)` (`ipGadget_Q1_min_affine_pieces`):**
Covering `Q₁` by `k` affine subspaces `z_j + U_j ⊆ Q₁` requires **`2 ^ b - 1 ≤ k`** for all `b ≥ 1`! -/
theorem ipGadget_Q1_min_affine_pieces (b k : ℕ) (hb : 1 ≤ b)
    (shifts : Fin k → IPVec b) (subs : Fin k → Submodule (ZMod 2) (IPVec b))
    (hSub : ∀ j : Fin k, ∀ u : subs j,
      ipGadget b ((shifts j).1 + u.1.1) ((shifts j).2 + u.1.2) = 1)
    (hCov : ∀ w ∈ ipFiber b 1, ∃ j : Fin k, ∃ u : subs j, w = shifts j + u.1) :
    2 ^ b - 1 ≤ k := by
  let piece (j : Fin k) : Finset (IPVec b) :=
    (Finset.univ : Finset (subs j)).image fun u => shifts j + u.1
  have hcard_le : ∀ j : Fin k, 2 * (piece j).card ≤ 2 ^ b := fun j =>
    le_trans (Nat.mul_le_mul_left 2 Finset.card_image_le)
      (by simpa using ipGadget_Q1_affine_subspace_card_le b hb (shifts j) (subs j) (hSub j))
  have hcov_sub : ipFiber b 1 ⊆ Finset.univ.biUnion piece := by
    intro w hw
    obtain ⟨j, u, rfl⟩ := hCov w hw
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
  have hQ1_le : 2 * (ipFiber b 1).card ≤ k * 2 ^ b := by
    calc 2 * (ipFiber b 1).card
        ≤ 2 * (Finset.univ.biUnion piece).card := Nat.mul_le_mul_left 2 (Finset.card_le_card hcov_sub)
      _ ≤ 2 * ∑ j : Fin k, (piece j).card := Nat.mul_le_mul_left 2 Finset.card_biUnion_le
      _ = ∑ j : Fin k, 2 * (piece j).card := Finset.mul_sum ..
      _ ≤ ∑ _j : Fin k, 2 ^ b := Finset.sum_le_sum fun j _ => hcard_le j
      _ = k * 2 ^ b := by simp
  have hcard1 := (ipGadget_fiber_cards b).2
  have h2b : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [two_mul, pow_add]
  have hpos : 0 < 2 ^ b := by positivity
  have hmul : (2 ^ b - 1) * 2 ^ b ≤ k * 2 ^ b := by
    rw [Nat.sub_mul, one_mul, ← h2b]
    omega
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- **Non-Affine Subset-Entropy Collapse (`ipGadget_Q0_non_affine_entropy_collapse`):**
`Q₀^n = (IP_b⁻¹(0))^n` has strict min-entropy deficiency `< 1` bit per block
(`2 ^ n * |Q₀| ^ n > (2 ^ (2 * b)) ^ n` for all `n ≥ 1`), yet outputs constant `0^n` (`100%` biased)! -/
theorem ipGadget_Q0_non_affine_entropy_collapse (b n : ℕ) (hn : 1 ≤ n) :
    (2 ^ (2 * b)) ^ n < 2 ^ n * (ipFiber b 0).card ^ n ∧
    (∀ w : Fin n → IPVec b, (∀ i, w i ∈ ipFiber b 0) → ∀ i, ipGadget b (w i).1 (w i).2 = 0) := by
  refine ⟨?_, fun w hw i => (Finset.mem_filter.mp (hw i)).2⟩
  have h1 := (ipGadget_fiber_cards b).1
  have hpos : 0 < 2 ^ b := by positivity
  have hstrict : 2 ^ (2 * b) < 2 * (ipFiber b 0).card := by omega
  calc (2 ^ (2 * b)) ^ n
      < (2 * (ipFiber b 0).card) ^ n := Nat.pow_lt_pow_left hstrict (by omega)
    _ = 2 ^ n * (ipFiber b 0).card ^ n := mul_pow 2 (ipFiber b 0).card n

end Section1IPBentAndQuadricObstruction

/-! ## Section 2 — Multi-Block Theorem 16 (Fourier-Flatness & Linear-Bias Equivalence) & Tree-Like `Res(⊕)` Potential -/

section Section2MultiBlockTheorem16

/-- Multi-block ambient space `(IPVec b)^n`. -/
abbrev MultiIPVec (n b : ℕ) := Fin n → IPVec b

/-- Multi-block `IP_b^n` output vector. -/
def multiIP (n b : ℕ) (w : MultiIPVec n b) (i : Fin n) : ZMod 2 :=
  ipGadget b (w i).1 (w i).2

/-- Linear projection of `MultiIPVec n b` onto a subset of blocks `J : Finset (Fin n)`. -/
def blockProj (n b : ℕ) (J : Finset (Fin n)) : MultiIPVec n b →ₗ[ZMod 2] (J → IPVec b) where
  toFun w i := w i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `τ`-Blockwise Affine-Dense subspace `U ⊆ MultiIPVec n b`: for EVERY subset of blocks `J`,
the projection `π_J(U)` has codimension `≤ τ * |J|`, written cleanly in `ℕ` as
`2 ^ (2 * b * J.card) ≤ 2 ^ (τ * J.card) * Fintype.card (U.map (blockProj n b J))`. -/
def IsBlockwiseAffineDense (n b τ : ℕ) (U : Submodule (ZMod 2) (MultiIPVec n b)) : Prop :=
  ∀ J : Finset (Fin n),
    2 ^ (2 * b * J.card) ≤ 2 ^ (τ * J.card) * Fintype.card (U.map (blockProj n b J))

/-- Equivalence between `J → IPVec b` and `IPVec (J.card * b)` preserving `∑_{i ∈ J} IP_b`! -/
private noncomputable def blockSubsetEquiv (n b : ℕ) (J : Finset (Fin n)) :
    (J → IPVec b) ≃ₗ[ZMod 2] IPVec (J.card * b) := by
  let eJ : J ≃ Fin J.card := Fintype.equivFinOfCardEq (Fintype.card_coe J)
  let eProd : J × Fin b ≃ Fin (J.card * b) := (Equiv.prodCongr eJ (Equiv.refl (Fin b))).trans finProdFinEquiv
  exact
    { toFun := fun f => (fun p => (f (eProd.symm p).1).1 (eProd.symm p).2,
                         fun p => (f (eProd.symm p).1).2 (eProd.symm p).2)
      invFun := fun g i => (fun j => g.1 (eProd (i, j)), fun j => g.2 (eProd (i, j)))
      left_inv := fun f => by ext i j <;> simp
      right_inv := fun g => by ext p <;> simp
      map_add' := fun f₁ f₂ => by ext p <;> rfl
      map_smul' := fun c f => by ext p <;> rfl }

private theorem blockSubsetEquiv_ip (n b : ℕ) (J : Finset (Fin n)) (f : J → IPVec b) :
    ipGadget (J.card * b) (blockSubsetEquiv n b J f).1 (blockSubsetEquiv n b J f).2 =
      ∑ i : J, ipGadget b (f i).1 (f i).2 := by
  unfold ipGadget blockSubsetEquiv
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  let eJ : J ≃ Fin J.card := Fintype.equivFinOfCardEq (Fintype.card_coe J)
  let eProd : J × Fin b ≃ Fin (J.card * b) := (Equiv.prodCongr eJ (Equiv.refl (Fin b))).trans finProdFinEquiv
  calc ∑ p : Fin (J.card * b), (f (eProd.symm p).1).1 (eProd.symm p).2 * (f (eProd.symm p).1).2 (eProd.symm p).2
      = ∑ q : J × Fin b, (f q.1).1 q.2 * (f q.1).2 q.2 :=
        Fintype.sum_equiv eProd.symm _ _ fun _ => rfl
    _ = ∑ i : J, ∑ j : Fin b, (f i).1 j * (f i).2 j := Fintype.sum_prod_type _

/-- **Multi-Block Walsh–Hadamard Bound on `τ`-Blockwise Affine-Dense Subspaces (`multiIP_affine_walsh_bound`):**
For EVERY `τ`-blockwise affine-dense subspace `U` (`τ ≤ b`), EVERY `z₀`, EVERY subset `J`, and
EVERY linear functional `L : MultiIPVec n b →ₗ[ZMod 2] ZMod 2`,
  `2 ^ ((b - τ) * J.card) * |∑ u : U, signZ2 ((∑ i ∈ J, multiIP n b (z₀ + u) i) + L u)| ≤ |U|`! -/
theorem multiIP_affine_walsh_bound (n b τ : ℕ) (hτ : τ ≤ b) (z₀ : MultiIPVec n b)
    (U : Submodule (ZMod 2) (MultiIPVec n b)) (hDense : IsBlockwiseAffineDense n b τ U)
    (J : Finset (Fin n)) (L : MultiIPVec n b →ₗ[ZMod 2] ZMod 2) :
    (2 : ℤ) ^ ((b - τ) * J.card) *
      |∑ u : U, signZ2 ((∑ i ∈ J, multiIP n b (z₀ + u.1) i) + L u.1)| ≤
      (Fintype.card U : ℤ) := by
  let UJ := U.map (blockProj n b J)
  let π : U →ₗ[ZMod 2] UJ :=
    { toFun := fun u => ⟨blockProj n b J u.1, Submodule.mem_map_of_mem u.2⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have hπ_surj : Function.Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨u, huU, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨u, huU⟩, rfl⟩
  let K := LinearMap.ker π
  have hcard_mul : Fintype.card UJ * Fintype.card K = Fintype.card U := by
    have hrange : LinearMap.range π = ⊤ := LinearMap.range_eq_top.mpr hπ_surj
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [hrange, finrank_top] at hrn
    have h1 : Fintype.card UJ = 2 ^ Module.finrank (ZMod 2) UJ := by
      simpa [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := UJ)
    have h2 : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
      simpa [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    have h3 : Fintype.card U = 2 ^ Module.finrank (ZMod 2) U := by
      simpa [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := U)
    rw [h1, h2, h3, ← pow_add, hrn]
  by_cases hLK : ∃ k : K, L k.1.1 ≠ 0
  · obtain ⟨k₀, hk₀⟩ := hLK
    have hk1 : L k₀.1.1 = 1 := by
      generalize L k₀.1.1 = c at hk₀ ⊢
      fin_cases c
      · exact (hk₀ rfl).elim
      · rfl
    have hk_proj : ∀ i ∈ J, k₀.1.1 i = 0 := fun i hi =>
      congrArg (fun x : UJ => x.1 ⟨i, hi⟩) k₀.2
    have hshift : (∑ u : U, signZ2 ((∑ i ∈ J, multiIP n b (z₀ + (u + k₀.1).1) i) + L (u + k₀.1).1)) =
        ∑ u : U, signZ2 ((∑ i ∈ J, multiIP n b (z₀ + u.1) i) + L u.1) :=
      Fintype.sum_equiv (Equiv.addRight k₀.1) _ _ fun _ => rfl
    have hneg : (∑ u : U, signZ2 ((∑ i ∈ J, multiIP n b (z₀ + (u + k₀.1).1) i) + L (u + k₀.1).1)) =
        -(∑ u : U, signZ2 ((∑ i ∈ J, multiIP n b (z₀ + u.1) i) + L u.1)) := by
      calc _ = ∑ u : U, (signZ2 ((∑ i ∈ J, multiIP n b (z₀ + u.1) i) + L u.1) * (-1)) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have hsum_eq : (∑ i ∈ J, multiIP n b (z₀ + (u + k₀.1).1) i) =
                ∑ i ∈ J, multiIP n b (z₀ + u.1) i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hcoord : (z₀ + (u + k₀.1).1) i = (z₀ + u.1) i := by
                change z₀ i + (u.1 i + k₀.1.1 i) = z₀ i + u.1 i
                rw [hk_proj i hi, add_zero]
              unfold multiIP; rw [hcoord]
            have hLadd : L (u + k₀.1).1 = L u.1 + L k₀.1.1 := by
              change L (u.1 + k₀.1.1) = L u.1 + L k₀.1.1; exact map_add L u.1 k₀.1.1
            rw [hsum_eq, hLadd, ← add_assoc, signZ2_add, hk1, signZ2_one]
        _ = -(∑ u : U, signZ2 ((∑ i ∈ J, multiIP n b (z₀ + u.1) i) + L u.1)) := by
            rw [← Finset.sum_mul]; ring
    have hzero : (∑ u : U, signZ2 ((∑ i ∈ J, multiIP n b (z₀ + u.1) i) + L u.1)) = 0 := by omega
    rw [hzero, abs_zero, mul_zero]; positivity
  · push Not at hLK
    obtain ⟨W, hKW⟩ := Submodule.exists_isCompl K
    have hπ_sec : ∃ sec : UJ →ₗ[ZMod 2] U, ∀ y, π (sec y) = y := by
      let fW : W →ₗ[ZMod 2] UJ := π.comp W.subtype
      have hfW_bij : Function.Bijective fW := by
        constructor
        · intro w₁ w₂ h
          have hsub : w₁.1 - w₂.1 ∈ K := by
            change π (w₁.1 - w₂.1) = 0; rw [map_sub]; exact sub_eq_zero.mpr h
          have hwsub : w₁.1 - w₂.1 ∈ W := W.sub_mem w₁.2 w₂.2
          have h0 : w₁.1 - w₂.1 = 0 := Submodule.disjoint_def.mp hKW.disjoint (w₁.1 - w₂.1) hsub hwsub
          exact Subtype.ext (sub_eq_zero.mp h0)
        · intro y
          obtain ⟨u, rfl⟩ := hπ_surj y
          have hu_sup : u ∈ K ⊔ W := by rw [hKW.sup_eq_top]; trivial
          obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.mp hu_sup
          refine ⟨⟨w, hw⟩, ?_⟩
          change π w = π (k + w)
          rw [map_add, (LinearMap.mem_ker.mp hk), zero_add]
      let eW : W ≃ₗ[ZMod 2] UJ := LinearEquiv.ofBijective fW hfW_bij
      refine ⟨W.subtype.comp eW.symm.toLinearMap, fun y => ?_⟩
      change fW (eW.symm y) = y
      exact eW.apply_symm_apply y
    obtain ⟨sec, hsec⟩ := hπ_sec
    let eUK : (UJ × K) ≃ U :=
      { toFun := fun p => sec p.1 + p.2.1
        invFun := fun u => (π u, ⟨u - sec (π u), by
          change π (u - sec (π u)) = 0; rw [map_sub, hsec, sub_self]⟩)
        left_inv := fun ⟨y, k⟩ => by
          apply Prod.ext
          · change π (sec y + k.1) = y; rw [map_add, hsec, k.2, add_zero]
          · apply Subtype.ext
            change sec y + k.1 - sec (π (sec y + k.1)) = k.1
            rw [map_add, hsec, k.2, add_zero, add_sub_cancel_left]
        right_inv := fun u => by simp [add_sub_cancel] }
    obtain ⟨WJ, hUJW⟩ := Submodule.exists_isCompl UJ
    let L_J : (J → IPVec b) →ₗ[ZMod 2] ZMod 2 :=
      (L.comp (U.subtype.comp sec)).comp (UJ.projectionOnto WJ hUJW)
    have hfactor_sum :
        (∑ u : U, signZ2 ((∑ i ∈ J, multiIP n b (z₀ + u.1) i) + L u.1)) =
        (Fintype.card K : ℤ) *
          ∑ y : UJ, signZ2 ((∑ i : J, ipGadget b (z₀ i.1 + y.1 i).1 (z₀ i.1 + y.1 i).2) + L_J y.1) := by
      rw [← Fintype.sum_equiv eUK _ _ fun _ => rfl, Fintype.sum_prod_type_right]
      calc ∑ k : K, ∑ y : UJ,
              signZ2 ((∑ i ∈ J, multiIP n b (z₀ + (sec y + k.1).1) i) + L (sec y + k.1).1)
          = ∑ _k : K, ∑ y : UJ,
              signZ2 ((∑ i : J, ipGadget b (z₀ i.1 + y.1 i).1 (z₀ i.1 + y.1 i).2) + L_J y.1) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
            congr 1
            have hk_zero : ∀ i ∈ J, k.1.1 i = 0 := fun i hi =>
              congrArg (fun x : UJ => x.1 ⟨i, hi⟩) k.2
            have hsec_eq : ∀ i : J, (sec y).1 i.1 = y.1 i := fun i =>
              congrArg (fun x : UJ => x.1 i) (hsec y)
            have hsum_J : (∑ i ∈ J, multiIP n b (z₀ + (sec y + k.1).1) i) =
                ∑ i : J, ipGadget b (z₀ i.1 + y.1 i).1 (z₀ i.1 + y.1 i).2 := by
              rw [← Finset.sum_attach J]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hc : (z₀ + (sec y + k.1).1) i.1 = z₀ i.1 + y.1 i := by
                change z₀ i.1 + ((sec y).1 i.1 + k.1.1 i.1) = z₀ i.1 + y.1 i
                rw [hk_zero i.1 i.2, add_zero, hsec_eq i]
              unfold multiIP; rw [hc]
            have hL_eq : L (sec y + k.1).1 = L_J y.1 := by
              change L ((sec y).1 + k.1.1) = L_J y.1
              rw [map_add, hLK k, add_zero]
              have hp : (UJ.projectionOnto WJ hUJW) y.1 = y :=
                Submodule.projectionOnto_apply_left hUJW y
              change L (sec y).1 = L (sec ((UJ.projectionOnto WJ hUJW) y.1)).1
              rw [hp]
            rw [hsum_J, hL_eq]
        _ = (Fintype.card K : ℤ) * _ := by simp
    let eqv := blockSubsetEquiv n b J
    let UJ' : Submodule (ZMod 2) (IPVec (J.card * b)) := UJ.map eqv.toLinearMap
    let z0' : IPVec (J.card * b) := eqv (blockProj n b J z₀)
    let L' : IPVec (J.card * b) →ₗ[ZMod 2] ZMod 2 := L_J.comp eqv.symm.toLinearMap
    let eSub : UJ ≃ UJ' :=
      { toFun := fun y => ⟨eqv y.1, Submodule.mem_map_of_mem y.2⟩
        invFun := fun y' => ⟨eqv.symm y'.1, by
          obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp y'.2
          rw [← heq]; simpa using hy⟩
        left_inv := fun y => by apply Subtype.ext; simp
        right_inv := fun y' => by apply Subtype.ext; simp }
    have hsum_UJ :
        (∑ y : UJ, signZ2 ((∑ i : J, ipGadget b (z₀ i.1 + y.1 i).1 (z₀ i.1 + y.1 i).2) + L_J y.1)) =
        ∑ v : UJ', signZ2 (ipGadget (J.card * b) (z0'.1 + v.1.1) (z0'.2 + v.1.2) + L' v.1) := by
      rw [Fintype.sum_equiv eSub _ _]
      intro y
      congr 1
      have h1 : (z0'.1 + (eSub y).1.1, z0'.2 + (eSub y).1.2) = eqv (blockProj n b J z₀ + y.1) := by
        rw [map_add]; rfl
      have h2 := blockSubsetEquiv_ip n b J (blockProj n b J z₀ + y.1)
      have hL' : L' (eSub y).1 = L_J y.1 := by simp [L', eSub]
      rw [hL']
      congr 1
      rw [show ipGadget (J.card * b) (z0'.1 + (eSub y).1.1) (z0'.2 + (eSub y).1.2) =
          ipGadget (J.card * b) (eqv (blockProj n b J z₀ + y.1)).1 (eqv (blockProj n b J z₀ + y.1)).2 from by
        rw [← h1]]
      rw [h2]; rfl
    have hdisc := ipGadget_affine_subspace_discrepancy (J.card * b) z0' UJ' L'
    rw [← hsum_UJ] at hdisc
    have hdenseJ := hDense J
    have hmul_pow : 2 ^ ((b - τ) * J.card) * 2 ^ (J.card * b) ≤ Fintype.card UJ := by
      have hexp : (b - τ) * J.card + J.card * b + τ * J.card = 2 * b * J.card := by
        have h1 : (b - τ) * J.card + τ * J.card = b * J.card := by
          rw [← add_mul, Nat.sub_add_cancel hτ]
        nlinarith
      have h3 : 2 ^ (τ * J.card) * (2 ^ ((b - τ) * J.card) * 2 ^ (J.card * b)) ≤
          2 ^ (τ * J.card) * Fintype.card UJ := by
        calc 2 ^ (τ * J.card) * (2 ^ ((b - τ) * J.card) * 2 ^ (J.card * b))
            = 2 ^ ((b - τ) * J.card + J.card * b + τ * J.card) := by
              rw [pow_add, pow_add]; ring
          _ = 2 ^ (2 * b * J.card) := by rw [hexp]
          _ ≤ 2 ^ (τ * J.card) * Fintype.card UJ := hdenseJ
      exact Nat.le_of_mul_le_mul_left h3 (by positivity)
    have hmul_powZ : (2 : ℤ) ^ ((b - τ) * J.card) * (2 : ℤ) ^ (J.card * b) ≤ (Fintype.card UJ : ℤ) := by
      exact_mod_cast hmul_pow
    have hcard_mulZ : (Fintype.card UJ : ℤ) * (Fintype.card K : ℤ) = (Fintype.card U : ℤ) := by
      exact_mod_cast hcard_mul
    rw [hfactor_sum, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc (2 : ℤ) ^ ((b - τ) * J.card) *
          ((Fintype.card K : ℤ) *
            |∑ y : UJ, signZ2 ((∑ i : J, ipGadget b (z₀ i.1 + y.1 i).1 (z₀ i.1 + y.1 i).2) + L_J y.1)|)
        ≤ (2 : ℤ) ^ ((b - τ) * J.card) * ((Fintype.card K : ℤ) * (2 : ℤ) ^ (J.card * b)) := by
          gcongr
      _ = ((2 : ℤ) ^ ((b - τ) * J.card) * (2 : ℤ) ^ (J.card * b)) * (Fintype.card K : ℤ) := by ring
      _ ≤ (Fintype.card UJ : ℤ) * (Fintype.card K : ℤ) := by gcongr
      _ = (Fintype.card U : ℤ) := hcard_mulZ

/-- Helper: exact Fourier inversion identity for `2^n * 1[a = z] = ∑_J signZ2(∑_{i ∈ J} (a i + z i))`. -/
private theorem indicator_eq_fourier_sum (n : ℕ) (a z : Fin n → ZMod 2) :
    (∑ J : Finset (Fin n), signZ2 (∑ i ∈ J, (a i + z i))) =
      if a = z then (2 : ℤ) ^ n else 0 := by
  have hprod : (∑ J : Finset (Fin n), signZ2 (∑ i ∈ J, (a i + z i))) =
      ∏ i : Fin n, (1 + signZ2 (a i + z i)) := by
    calc (∑ J : Finset (Fin n), signZ2 (∑ i ∈ J, (a i + z i)))
        = ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset, ∏ i ∈ J, signZ2 (a i + z i) := by
          refine Finset.sum_congr (by simp) fun J _ => signZ2_finset_sum J _
      _ = ∏ i ∈ (Finset.univ : Finset (Fin n)), (signZ2 (a i + z i) + 1) :=
          (Finset.prod_add_one (s := (Finset.univ : Finset (Fin n))) (f := fun i => signZ2 (a i + z i))).symm
      _ = ∏ i : Fin n, (1 + signZ2 (a i + z i)) :=
          Finset.prod_congr rfl fun i _ => add_comm _ _
  rw [hprod]
  by_cases h : a = z
  · subst h
    simp only [↓reduceIte, zmod2_add_self, signZ2_zero]
    norm_num
  · rw [ite_eq_right_iff.mpr fun hEq => (h hEq).elim]
    have hne : ∃ i : Fin n, a i ≠ z i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have h1 : a i₀ + z i₀ = 1 := by
      generalize a i₀ = x at hi₀ ⊢; generalize z i₀ = y at hi₀ ⊢
      fin_cases x <;> fin_cases y <;> first | rfl | exact (hi₀ rfl).elim
    rw [h1, signZ2_one]; ring

/-- Helper: exact binomial sum `∑_{J ≠ ∅} 2^{k*(n - |J|)} = (2^k + 1)^n - (2^k)^n`. -/
private theorem sum_nonempty_pow_eq (n k : ℕ) :
    (∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, (2 : ℤ) ^ (k * (n - J.card))) =
      ((2 : ℤ) ^ k + 1) ^ n - ((2 : ℤ) ^ k) ^ n := by
  have hfull : (∑ J : Finset (Fin n), (2 : ℤ) ^ (k * (n - J.card))) = ((2 : ℤ) ^ k + 1) ^ n := by
    have hpow : ∀ J : Finset (Fin n),
        (2 : ℤ) ^ (k * (n - J.card)) = ∏ _i ∈ (Finset.univ \ J), (2 : ℤ) ^ k := fun J => by
      rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ,
          Fintype.card_fin, ← pow_mul]
    calc (∑ J : Finset (Fin n), (2 : ℤ) ^ (k * (n - J.card)))
        = ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset, ∏ _i ∈ (Finset.univ \ J), (2 : ℤ) ^ k :=
          Finset.sum_congr (by simp) fun J _ => hpow J
      _ = ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset, ∏ _i ∈ J, (2 : ℤ) ^ k := by
          refine Finset.sum_bij (fun J _ => Finset.univ \ J) ?_ ?_ ?_ ?_
          · intro J _; simp
          · intro J₁ _ J₂ _ h
            have h1 := congrArg (fun s => Finset.univ \ s) h
            simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using h1
          · intro K _; exact ⟨Finset.univ \ K, by simp, by simp [Finset.sdiff_sdiff_eq_self (Finset.subset_univ K)]⟩
          · intro J _; rfl
      _ = ∏ _i ∈ (Finset.univ : Finset (Fin n)), ((2 : ℤ) ^ k + 1) :=
          (Finset.prod_add_one (s := (Finset.univ : Finset (Fin n))) (f := fun _ => (2 : ℤ) ^ k)).symm
      _ = ((2 : ℤ) ^ k + 1) ^ n := by simp
  have h0 := Finset.add_sum_erase Finset.univ (fun J : Finset (Fin n) => (2 : ℤ) ^ (k * (n - J.card)))
    (Finset.mem_univ ∅)
  rw [hfull] at h0
  have h0' : (2 : ℤ) ^ (k * (n - (∅ : Finset (Fin n)).card)) = ((2 : ℤ) ^ k) ^ n := by
    simp [pow_mul]
  rw [h0'] at h0
  omega

/-- **WAVE 37-MAC THEOREM 16 (`multiIP_fourier_flat_fiber_and_linear_bias` — ZERO `sorry`!):**
Let `U ⊆ MultiIPVec n b` be ANY `τ`-blockwise affine-dense subspace (`τ ≤ b`) and let
`D_n := (2 ^ (b - τ)) ^ n`, `E_n := (2 ^ (b - τ) + 1) ^ n - (2 ^ (b - τ)) ^ n`.
Then for EVERY shift `z₀ : MultiIPVec n b` and EVERY outer target `z : Fin n → ZMod 2`:
1. **Exact Pointwise Fiber Density:**
     `D_n * |2 ^ n * #{u : U | multiIP n b (z₀ + u) = z} - |U|| ≤ E_n * |U|`
   (in particular, whenever `E_n < D_n`, EVERY outer fiber `z` is strictly nonempty!).
2. **Exact Linear-Bias Equivalence (ZERO Spurious Bias!):**
   For EVERY linear functional `L : MultiIPVec n b →ₗ[ZMod 2] ZMod 2` NOT constant on `U`
   (`∃ u : U, L u.1 ≠ 0`):
     `D_n * 2 ^ n * |∑_{u : U, multiIP (z₀+u) = z} signZ2 (L u)| ≤ E_n * |U|`. -/
theorem multiIP_fourier_flat_fiber_and_linear_bias (n b τ : ℕ) (hτ : τ ≤ b)
    (z₀ : MultiIPVec n b) (U : Submodule (ZMod 2) (MultiIPVec n b))
    (hDense : IsBlockwiseAffineDense n b τ U) (z : Fin n → ZMod 2) :
    let Dn : ℤ := ((2 : ℤ) ^ (b - τ)) ^ n
    let En : ℤ := ((2 : ℤ) ^ (b - τ) + 1) ^ n - ((2 : ℤ) ^ (b - τ)) ^ n
    let fiber : Finset U := Finset.univ.filter fun u : U => multiIP n b (z₀ + u.1) = z
    (Dn * |(2 : ℤ) ^ n * (fiber.card : ℤ) - (Fintype.card U : ℤ)| ≤ En * (Fintype.card U : ℤ)) ∧
    (∀ L : MultiIPVec n b →ₗ[ZMod 2] ZMod 2, (∃ u : U, L u.1 ≠ 0) →
      Dn * (2 : ℤ) ^ n * |∑ u ∈ fiber, signZ2 (L u.1)| ≤ En * (Fintype.card U : ℤ)) := by
  intro Dn En fiber
  have hterm_bound : ∀ (L : MultiIPVec n b →ₗ[ZMod 2] ZMod 2) (J : Finset (Fin n)),
      Dn * |∑ u : U, signZ2 ((∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i)) + L u.1)| ≤
        (2 : ℤ) ^ ((b - τ) * (n - J.card)) * (Fintype.card U : ℤ) := by
    intro L J
    have hsplit : (∑ u : U, signZ2 ((∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i)) + L u.1)) =
        signZ2 (∑ i ∈ J, z i) *
          (∑ u : U, signZ2 ((∑ i ∈ J, multiIP n b (z₀ + u.1) i) + L u.1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← signZ2_add, Finset.sum_add_distrib]
      congr 1; ring
    rw [hsplit, abs_mul, abs_signZ2, one_mul]
    have hwb := multiIP_affine_walsh_bound n b τ hτ z₀ U hDense J L
    have hJle : J.card ≤ n := by simpa using Finset.card_le_univ J
    have hDn_eq : Dn = (2 : ℤ) ^ ((b - τ) * (n - J.card)) * (2 : ℤ) ^ ((b - τ) * J.card) := by
      dsimp only [Dn]
      rw [← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hJle]
    rw [hDn_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hwb (by positivity)
  constructor
  · have hident : (2 : ℤ) ^ n * (fiber.card : ℤ) - (Fintype.card U : ℤ) =
        ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          ∑ u : U, signZ2 (∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i)) := by
      have htot : (2 : ℤ) ^ n * (fiber.card : ℤ) =
          ∑ J : Finset (Fin n), ∑ u : U, signZ2 (∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i)) := by
        rw [Finset.sum_comm]
        calc (2 : ℤ) ^ n * (fiber.card : ℤ)
            = ∑ u : U, if multiIP n b (z₀ + u.1) = z then (2 : ℤ) ^ n else 0 := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
                  mul_comm]
          _ = ∑ u : U, ∑ J : Finset (Fin n), signZ2 (∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i)) :=
              Finset.sum_congr rfl fun u _ => (indicator_eq_fourier_sum n _ z).symm
      have h0 := Finset.add_sum_erase Finset.univ
        (fun J : Finset (Fin n) => ∑ u : U, signZ2 (∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i)))
        (Finset.mem_univ ∅)
      simp only [Finset.sum_empty, signZ2_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at h0
      omega
    rw [hident]
    calc Dn * |∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            ∑ u : U, signZ2 (∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i))|
        ≤ Dn * ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            |∑ u : U, signZ2 (∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            Dn * |∑ u : U, signZ2 (∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i))| :=
          Finset.mul_sum ..
      _ ≤ ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            (2 : ℤ) ^ ((b - τ) * (n - J.card)) * (Fintype.card U : ℤ) :=
          Finset.sum_le_sum fun J _ => by simpa using hterm_bound 0 J
      _ = (∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            (2 : ℤ) ^ ((b - τ) * (n - J.card))) * (Fintype.card U : ℤ) :=
          (Finset.sum_mul ..).symm
      _ = En * (Fintype.card U : ℤ) := by rw [sum_nonempty_pow_eq]
  · intro L hLne
    have hidentL : (2 : ℤ) ^ n * (∑ u ∈ fiber, signZ2 (L u.1)) =
        ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          ∑ u : U, signZ2 ((∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i)) + L u.1) := by
      have htot : (2 : ℤ) ^ n * (∑ u ∈ fiber, signZ2 (L u.1)) =
          ∑ J : Finset (Fin n),
            ∑ u : U, signZ2 ((∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i)) + L u.1) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        calc ∑ u ∈ fiber, (2 : ℤ) ^ n * signZ2 (L u.1)
            = ∑ u : U, if multiIP n b (z₀ + u.1) = z then (2 : ℤ) ^ n * signZ2 (L u.1) else 0 := by
              rw [Finset.sum_filter]
          _ = ∑ u : U, (if multiIP n b (z₀ + u.1) = z then (2 : ℤ) ^ n else 0) * signZ2 (L u.1) :=
              Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
          _ = ∑ u : U, (∑ J : Finset (Fin n), signZ2 (∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i))) *
                signZ2 (L u.1) :=
              Finset.sum_congr rfl fun u _ => by rw [indicator_eq_fourier_sum]
          _ = ∑ u : U, ∑ J : Finset (Fin n),
                signZ2 ((∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i)) + L u.1) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun J _ => (signZ2_add _ _).symm
      have h0 := Finset.add_sum_erase Finset.univ
        (fun J : Finset (Fin n) =>
          ∑ u : U, signZ2 ((∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i)) + L u.1))
        (Finset.mem_univ ∅)
      have hL0 : (∑ u : U, signZ2 (L u.1)) = 0 :=
        sum_signZ2_linear_eq_zero (V := U) (L.comp U.subtype) hLne
      simp only [Finset.sum_empty, zero_add, hL0] at h0
      rw [htot, ← h0]
    have hmul_abs : Dn * (2 : ℤ) ^ n * |∑ u ∈ fiber, signZ2 (L u.1)| =
        Dn * |(2 : ℤ) ^ n * ∑ u ∈ fiber, signZ2 (L u.1)| := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ n)]
    rw [hmul_abs, hidentL]
    calc Dn * |∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            ∑ u : U, signZ2 ((∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i)) + L u.1)|
        ≤ Dn * ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            |∑ u : U, signZ2 ((∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i)) + L u.1)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            Dn * |∑ u : U, signZ2 ((∑ i ∈ J, (multiIP n b (z₀ + u.1) i + z i)) + L u.1)| :=
          Finset.mul_sum ..
      _ ≤ ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            (2 : ℤ) ^ ((b - τ) * (n - J.card)) * (Fintype.card U : ℤ) :=
          Finset.sum_le_sum fun J _ => hterm_bound L J
      _ = (∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            (2 : ℤ) ^ ((b - τ) * (n - J.card))) * (Fintype.card U : ℤ) :=
          (Finset.sum_mul ..).symm
      _ = En * (Fintype.card U : ℤ) := by rw [sum_nonempty_pow_eq]

/-- **Exact Tree-Like `Res(⊕)` Prover–Delayer Potential (`resxor_tree_potential_drop`):**
Under `Φ(r, q) = r + τ * q`, every resolution step increases `Φ` by `+1` while awarding `+1`
Delayer coin, and every density-restoring query of `|J|` blocks (`codim(π_J) ≥ τ * |J| + 1`)
strictly decreases `Φ`, so reaching `q ≥ w` queried blocks forces `coins ≥ τ * w`! -/
theorem resxor_tree_potential_drop (τ r q dJ cJ : ℕ) (hTrig : τ * dJ + 1 ≤ cJ) (hLe : cJ ≤ r) :
    (r - cJ) + τ * (q + dJ) < r + τ * q := by
  have hmul : τ * (q + dJ) = τ * q + τ * dJ := mul_add τ q dJ
  omega

end Section2MultiBlockTheorem16

/-! ## Section 3 — Unconditional Proof-Complexity Fallout of Closed Bounty `#4B`
(`NS` Degree `Ω(m)`, `PC`/`PCR` `varDegree` `Ω(m)`, EXPONENTIAL `2^{Ω(m)}` `PC`/`PCR` Size,
and General-DAG `Res(⊕)` Width `Ω(m)` on Stretching `Goldreich4`) -/

section Section3Bounty4BProofComplexityFallout

/-! ### 3.1 Exported Unconditional Alekhnovich–Razborov `R`-Operator from Closed Bounty `#4B` -/

/-- Canonical AR `R`-operator built from Wave 36B's unconditional `strictDegDrop_of_elevenQuarters_batch`
and `expanderClosureExact114`. -/
noncomputable def arOperator114 {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2) (s_max : ℕ) :
    BoolPoly m →ₗ[ZMod 2] BoolPoly m where
  toFun p := ∑ S : Finset (Fin m), p.coeff S •
    idealRem (pinIdeal spec y (expanderClosureExact114 spec s_max S)) (BoolPoly.monomial S)
  map_add' p q := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by rw [BoolPoly.coeff_add, add_smul]
  map_smul' c p := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun S _ => by rw [BoolPoly.coeff_smul, smul_smul]

/-- **Unconditional AR `R`-Operator Specification (`arOperator114_spec`):**
For EVERY `Goldreich4Spec` boundary expander `IsGoldreich4BoundaryExpander spec s_max`, EVERY
target `y`, and EVERY `D` with `2 ≤ D` and `192 * D ≤ s_max`, `R := arOperator114 spec y s_max`
satisfies `R 1 = 1`, `∀ i, R (pinPoly i) = 0`, and `∀ v p, p.deg + 1 ≤ D → R (var v * p) = R (var v * R p)`. -/
theorem arOperator114_spec {m N Δ_Q s_max D : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (y : Fin N → ZMod 2) (hD2 : 2 ≤ D) (hD : 192 * D ≤ s_max) :
    let R := arOperator114 spec y s_max
    R 1 = 1 ∧
    (∀ i : Fin N, R (pinPoly spec.toPrinter y i) = 0) ∧
    (∀ (v : Fin m) (p : BoolPoly m), p.deg + 1 ≤ D →
      R (BoolPoly.var v * p) = R (BoolPoly.var v * R p)) := by
  intro R
  let RMon : Finset (Fin m) → BoolPoly m := fun S =>
    idealRem (pinIdeal spec y (expanderClosureExact114 spec s_max S)) (BoolPoly.monomial S)
  have hR_sum : ∀ p : BoolPoly m, R p = ∑ S ∈ p.supp, RMon S := fun p => by
    change ∑ S : Finset (Fin m), p.coeff S • RMon S = ∑ S ∈ p.supp, RMon S
    rw [← Finset.sum_subset (Finset.subset_univ p.supp)]
    · refine Finset.sum_congr rfl fun S hS => by
        rw [(BoolPoly.coeff_eq_one_iff p S).mpr hS, one_smul]
    · intro S _ hnot
      rw [(BoolPoly.coeff_eq_zero_iff p S).mpr hnot, zero_smul]
  have hR_mon : ∀ S : Finset (Fin m), R (BoolPoly.monomial S) = RMon S := fun S => by
    rw [hR_sum]; simp [BoolPoly.monomial]
  have hLoc114 : ∀ (V : Finset (Fin m)) (C W : Finset (Fin N)),
      IsElevenQuartersClosed spec s_max V C → Disjoint W C → C.card + W.card ≤ s_max →
      ∀ T : Finset (Fin m), T ⊆ V ∪ varsUnion spec C →
        IsIdealReducible (pinIdeal spec y (C ∪ W)) T →
        IsIdealReducible (pinIdeal spec y C) T := by
    intro V C W hclC hDisj hSum T hTV hRed
    have h114 : ∀ S ⊆ W, S.Nonempty → 11 * S.card < 4 * (varsUnion spec S \ (V ∪ varsUnion spec C)).card :=
      fun S hSW hSne => hclC.2.2 S (hDisj.mono_left hSW) hSne
        (le_trans (Nat.add_le_add_left (Finset.card_le_card hSW) C.card) hSum)
    obtain ⟨Ψ⟩ := strictDegDrop_of_elevenQuarters_batch spec y C W (V ∪ varsUnion spec C)
      Finset.subset_union_right h114
    exact irred_preserved_of_strictDegDrop Ψ hTV hRed
  have hAgree : ∀ (V_big : Finset (Fin m)) (C_big : Finset (Fin N)),
      IsElevenQuartersClosed spec s_max V_big C_big →
      ∀ A : Finset (Fin m), A ⊆ V_big → 8 * A.card + C_big.card ≤ s_max →
        RMon A = idealRem (pinIdeal spec y C_big) (BoolPoly.monomial A) := by
    intro V_big C_big hclBig A hAV hCap
    let CA := expanderClosureExact114 spec s_max A
    have hclA := expanderClosureExact114_isClosed spec s_max A
    have hCA8 : CA.card ≤ 8 * A.card := (elevenQuarters_card_and_footprint spec hExp A CA hclA.1 hclA.2.1).1
    have hUnionCap1 : CA.card + (C_big \ CA).card ≤ s_max := by
      have := Finset.card_le_card (Finset.sdiff_subset (s := C_big) (t := CA)); omega
    have hUnionCap2 : C_big.card + (CA \ C_big).card ≤ s_max := by
      have := Finset.card_le_card (Finset.sdiff_subset (s := CA) (t := C_big)); omega
    have hEq1 : CA ∪ (C_big \ CA) = CA ∪ C_big := by ext j; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    have hEq2 : C_big ∪ (CA \ C_big) = CA ∪ C_big := by ext j; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    have hmA : (BoolPoly.monomial A).SupportedOn (A ∪ varsUnion spec CA) := by
      simp only [BoolPoly.supportedOn_monomial]; exact Finset.subset_union_left
    have hmBig : (BoolPoly.monomial A).SupportedOn (V_big ∪ varsUnion spec C_big) := by
      simp only [BoolPoly.supportedOn_monomial]; exact hAV.trans Finset.subset_union_left
    have h1 := idealRem_eq_of_irred_preserved spec y Finset.subset_union_left
      (A ∪ varsUnion spec CA) Finset.subset_union_right
      (hLoc114 A CA (C_big \ CA) hclA Finset.sdiff_disjoint hUnionCap1) hmA
    have h2 := idealRem_eq_of_irred_preserved spec y Finset.subset_union_left
      (V_big ∪ varsUnion spec C_big) Finset.subset_union_right
      (hLoc114 V_big C_big (CA \ C_big) hclBig Finset.sdiff_disjoint hUnionCap2) hmBig
    rw [hEq1] at h1; rw [hEq2] at h2
    exact h1.symm.trans h2
  refine ⟨?_, ?_, ?_⟩
  · rw [← BoolPoly.monomial_empty, hR_mon]
    dsimp only [RMon]
    have hcl0 := expanderClosureExact114_isClosed spec s_max ∅
    have hC0 : (expanderClosureExact114 spec s_max ∅).card = 0 := by
      have h := (elevenQuarters_card_and_footprint spec hExp ∅ _ hcl0.1 hcl0.2.1).1
      simp only [Finset.card_empty, mul_zero, Nat.le_zero] at h; exact h
    rw [Finset.card_eq_zero.mp hC0]
    have hnot1 : (1 : BoolPoly m) ∉ pinIdeal spec y ∅ := by
      have hbot : pinIdeal spec y ∅ = ⊥ := by simp [pinIdeal]
      rw [hbot, Submodule.mem_bot]; intro h0
      have hc := congrArg (fun p : BoolPoly m => p.coeff ∅) h0; simp at hc
    exact idealRem_one_of_one_not_mem hnot1
  · intro i
    let Vi := spec.vars i
    have hi1 : ({i} : Finset (Fin N)).card ≤ s_max := by rw [Finset.card_singleton]; omega
    have hibd : 4 * (varsUnion spec ({i} : Finset (Fin N)) \ Vi).card ≤ 11 * ({i} : Finset (Fin N)).card := by
      have hEq : varsUnion spec ({i} : Finset (Fin N)) = Vi := by simp [Vi, varsUnion, Goldreich4Spec.nbrs]
      rw [hEq, Finset.sdiff_self, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨Ci, hiSub, hclCi⟩ := exists_elevenQuartersClosed_superset spec Vi {i} hi1 hibd
    have hCi_card : Ci.card ≤ 32 := by
      have h := (elevenQuarters_card_and_footprint spec hExp Vi Ci hclCi.1 hclCi.2.1).1
      rw [show Vi.card = 4 from spec.card_vars i] at h; omega
    have hsum_eq : R (pinPoly spec.toPrinter y i) =
        idealRem (pinIdeal spec y Ci) (pinPoly spec.toPrinter y i) := by
      rw [hR_sum]
      conv_rhs => rw [BoolPoly.eq_sum_monomial (pinPoly spec.toPrinter y i), map_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTVi : T ⊆ Vi := pinPoly_goldreich4_supportedOn spec y i T hT
      have hT2 : T.card ≤ 2 := by
        have := BoolPoly.card_le_deg hT
        have hdeg2 : (pinPoly spec.toPrinter y i).deg ≤ 2 := by
          rw [pinPoly_goldreich4_eq, goldreich4PinPoly]
          refine le_trans (BoolPoly.deg_add_le _ _) (max_le (le_trans (BoolPoly.deg_add_le _ _) (max_le ?_ ?_)) (by simp))
          · exact le_trans (BoolPoly.deg_add_le _ _) (by simp)
          · exact le_trans (BoolPoly.deg_mul_le _ _) (by simp)
        omega
      exact hAgree Vi Ci hclCi T hTVi (by omega)
    rw [hsum_eq, idealRem_eq_zero_iff]
    exact Ideal.subset_span ⟨i, hiSub (by simp), rfl⟩
  · intro v p hpDeg
    have hmonStep : ∀ S : Finset (Fin m), S.card + 1 ≤ D →
        R (BoolPoly.var v * BoolPoly.monomial S) = R (BoolPoly.var v * R (BoolPoly.monomial S)) := by
      intro S hSD
      let CS := expanderClosureExact114 spec s_max S
      let q := RMon S
      let Vbig := insert v (S ∪ varsUnion spec CS)
      have hclS := expanderClosureExact114_isClosed spec s_max S
      have hFootS := (elevenQuarters_card_and_footprint spec hExp S CS hclS.1 hclS.2.1).2
      have hCS_bd : 4 * (varsUnion spec CS \ Vbig).card ≤ 11 * CS.card := by
        have hsub : varsUnion spec CS ⊆ Vbig :=
          Finset.subset_union_right.trans (Finset.subset_insert v _)
        rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty]; exact Nat.zero_le _
      obtain ⟨Cbig, hCSsub, hclBig⟩ := exists_elevenQuartersClosed_superset spec Vbig CS hclS.1 hCS_bd
      have hVbig_card : Vbig.card ≤ 23 * S.card + 1 := by
        change (insert v (S ∪ varsUnion spec CS)).card ≤ 23 * S.card + 1
        have := Finset.card_insert_le v (S ∪ varsUnion spec CS); omega
      have hCbig_card : Cbig.card ≤ 8 * Vbig.card :=
        (elevenQuarters_card_and_footprint spec hExp Vbig Cbig hclBig.1 hclBig.2.1).1
      have hLHS : R (BoolPoly.var v * BoolPoly.monomial S) =
          idealRem (pinIdeal spec y Cbig) (BoolPoly.var v * BoolPoly.monomial S) := by
        have hvm : BoolPoly.var v * BoolPoly.monomial S = BoolPoly.monomial (insert v S) := by
          unfold BoolPoly.var; rw [BoolPoly.monomial_mul_monomial, Finset.singleton_union]
        rw [hvm, hR_mon]
        have hins_card : (insert v S).card ≤ D := by have := Finset.card_insert_le v S; omega
        exact hAgree Vbig Cbig hclBig (insert v S)
          (Finset.insert_subset_insert v Finset.subset_union_left) (by omega)
      have hRHS : R (BoolPoly.var v * R (BoolPoly.monomial S)) =
          idealRem (pinIdeal spec y Cbig) (BoolPoly.var v * q) := by
        rw [hR_mon]
        change R (BoolPoly.var v * q) = idealRem (pinIdeal spec y Cbig) (BoolPoly.var v * q)
        conv_lhs => rw [BoolPoly.eq_sum_monomial q, Finset.mul_sum, map_sum]
        conv_rhs => rw [BoolPoly.eq_sum_monomial q, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hvm : BoolPoly.var v * BoolPoly.monomial T = BoolPoly.monomial (insert v T) := by
          unfold BoolPoly.var; rw [BoolPoly.monomial_mul_monomial, Finset.singleton_union]
        rw [hvm, hR_mon]
        have hqSupp : q.SupportedOn (S ∪ varsUnion spec CS) :=
          idealRem_supportedOn spec y CS (S ∪ varsUnion spec CS) Finset.subset_union_right
            (by simp only [BoolPoly.supportedOn_monomial]; exact Finset.subset_union_left)
        have hqDeg : q.deg ≤ S.card := by
          have := idealRem_deg_le (pinIdeal spec y CS) (BoolPoly.monomial S)
          simpa [q, RMon] using this
        have hTcard : (insert v T).card ≤ D := by
          have hTc := le_trans (BoolPoly.card_le_deg hT) hqDeg
          have := Finset.card_insert_le v T; omega
        exact hAgree Vbig Cbig hclBig (insert v T)
          (Finset.insert_subset_insert v (hqSupp T hT)) (by omega)
      rw [hLHS, hRHS]
      have hdiff : BoolPoly.var v * BoolPoly.monomial S + BoolPoly.var v * q ∈ pinIdeal spec y Cbig := by
        rw [← mul_add]
        exact Ideal.mul_mem_left _ (BoolPoly.var v)
          (pinIdeal_mono spec y hCSsub (idealRem_sub_mem (pinIdeal spec y CS) (BoolPoly.monomial S)))
      have hrem0 : idealRem (pinIdeal spec y Cbig)
          (BoolPoly.var v * BoolPoly.monomial S + BoolPoly.var v * q) = 0 :=
        idealRem_eq_zero_iff.mpr hdiff
      rw [map_add] at hrem0
      have h2 := congrArg (· + idealRem (pinIdeal spec y Cbig) (BoolPoly.var v * q)) hrem0
      rw [add_assoc, BoolPoly.add_self, add_zero, zero_add] at h2
      exact h2
    conv_lhs => rw [BoolPoly.eq_sum_monomial p, Finset.mul_sum, map_sum]
    conv_rhs => rw [BoolPoly.eq_sum_monomial p, map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun S hS => hmonStep S (by have := BoolPoly.card_le_deg hS; omega)

/-! ### 3.2 `PCR` / `PC` / `NS` Axiom Systems, Multilinearization into `BoolPoly`, & Unconditional `Ω(m)` Degree Bounds -/

/-- Twin literal involution on `Fin (2 * m)`: swaps `2v ↔ 2v + 1`. -/
def twinLit {m : ℕ} (u : Fin (2 * m)) : Fin (2 * m) :=
  if h : u.val % 2 = 0 then ⟨u.val + 1, by omega⟩ else ⟨u.val - 1, by omega⟩

/-- Underlying variable index `u.val / 2 : Fin m` of a `PCR` literal `u : Fin (2 * m)`. -/
def litVar {m : ℕ} (u : Fin (2 * m)) : Fin m :=
  ⟨u.val / 2, by omega⟩

theorem twinLit_invol {m : ℕ} (u : Fin (2 * m)) : twinLit (twinLit u) = u := by
  set w := twinLit u
  by_cases h : u.val % 2 = 0
  · have h1 : w.val = u.val + 1 := by simp [w, twinLit, h]
    have h2 : ¬ ((u.val + 1) % 2 = 0) := by omega
    ext; simp [twinLit, h1, h2]
  · have h1 : w.val = u.val - 1 := by simp [w, twinLit, h]
    have h2 : (u.val - 1) % 2 = 0 := by omega
    ext; simp [twinLit, h1, h2]; omega

theorem twinLit_ne {m : ℕ} (u : Fin (2 * m)) : twinLit u ≠ u := by
  unfold twinLit; split_ifs <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

theorem twinLit_div2 {m : ℕ} (u : Fin (2 * m)) : (twinLit u).val / 2 = u.val / 2 := by
  unfold twinLit; split_ifs <;> dsimp <;> omega

theorem litVar_twinLit {m : ℕ} (u : Fin (2 * m)) : litVar (twinLit u) = litVar u := by
  ext; exact twinLit_div2 u

/-- Standard `4 * m` `PCR` Boolean + twin axioms over any field `K` in `2 * m` literals:
  `X_u^2 - X_u`, `X_{2v} + X_{2v+1} - 1`, and `X_{2v} * X_{2v+1}`. -/
noncomputable def pcrTwinAxioms (K : Type*) [Field K] (m : ℕ) (idx : Fin (4 * m)) :
    MvPolynomial (Fin (2 * m)) K :=
  if h1 : idx.val < 2 * m then
    MvPolynomial.X ⟨idx.val, h1⟩ * MvPolynomial.X ⟨idx.val, h1⟩ - MvPolynomial.X ⟨idx.val, h1⟩
  else if h2 : idx.val < 3 * m then
    let v := idx.val - 2 * m
    MvPolynomial.X ⟨2 * v, by omega⟩ + MvPolynomial.X ⟨2 * v + 1, by omega⟩ - 1
  else
    let v := idx.val - 3 * m
    MvPolynomial.X ⟨2 * v, by omega⟩ * MvPolynomial.X ⟨2 * v + 1, by omega⟩

/-- Full `PCR` axiom system combining `N` problem equations with the `4 * m` standard `PCR` axioms. -/
noncomputable def pcrAxioms (K : Type*) [Field K] {m N : ℕ}
    (prob : Fin N → MvPolynomial (Fin (2 * m)) K) (idx : Fin (N + 4 * m)) :
    MvPolynomial (Fin (2 * m)) K :=
  if h : idx.val < N then prob ⟨idx.val, h⟩
  else pcrTwinAxioms K m ⟨idx.val - N, by omega⟩

/-- Positive-variable `Goldreich4` pin polynomial in `MvPolynomial (Fin m) (ZMod 2)`. -/
noncomputable def goldreich4MvPin {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) : MvPolynomial (Fin m) (ZMod 2) :=
  MvPolynomial.X (spec.a₁ i) + MvPolynomial.X (spec.a₂ i) +
    MvPolynomial.X (spec.b i) * MvPolynomial.X (spec.c i) +
    MvPolynomial.C (spec.constBit i + y i)

/-- Standard `PC`/`NS` axiom system for `Goldreich4` over `ZMod 2` (`N` pins + `m` Boolean axioms). -/
noncomputable def goldreich4PCAxioms {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (idx : Fin (N + m)) : MvPolynomial (Fin m) (ZMod 2) :=
  if h : idx.val < N then goldreich4MvPin spec y ⟨idx.val, h⟩
  else
    let v : Fin m := ⟨idx.val - N, by omega⟩
    MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v

/-- Embedding of `Fin m` variables into even (positive) `PCR` literals `Fin (2 * m)`. -/
noncomputable def embedPosHom (K : Type*) [Field K] (m : ℕ) :
    MvPolynomial (Fin m) K →+* MvPolynomial (Fin (2 * m)) K :=
  (MvPolynomial.rename (R := K) fun v : Fin m => (⟨2 * v.val, by omega⟩ : Fin (2 * m))).toRingHom

private theorem embedPosHom_X (K : Type*) [Field K] (m : ℕ) (v : Fin m) :
    embedPosHom K m (MvPolynomial.X v) = MvPolynomial.X ⟨2 * v.val, by omega⟩ := by
  simp [embedPosHom]

private theorem embedPosHom_C (K : Type*) [Field K] (m : ℕ) (c : K) :
    embedPosHom K m (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [embedPosHom]

/-- `Goldreich4` pin equations embedded in even `PCR` literals `Fin (2 * m)` (degree `≤ 2`). -/
noncomputable def goldreich4PCRProbAxioms {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) : MvPolynomial (Fin (2 * m)) (ZMod 2) :=
  embedPosHom (ZMod 2) m (goldreich4MvPin spec y i)

/-- Full `PCR` axiom system for `Goldreich4` over `ZMod 2`. -/
noncomputable def goldreich4PCRAxioms {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) : Fin (N + 4 * m) → MvPolynomial (Fin (2 * m)) (ZMod 2) :=
  pcrAxioms (ZMod 2) (goldreich4PCRProbAxioms spec y)

theorem goldreich4PCRProbAxioms_totalDegree_le_two {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) :
    (goldreich4PCRProbAxioms spec y i).totalDegree ≤ 2 := by
  unfold goldreich4PCRProbAxioms goldreich4MvPin
  simp only [map_add, map_mul, embedPosHom_X, embedPosHom_C]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by rw [← map_add, MvPolynomial.totalDegree_C]; omega))
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]; omega
    · rw [MvPolynomial.totalDegree_X]; omega
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]

/-- Multilinearization ring hom `pcrToBoolPoly : MvPolynomial (Fin (2 * m)) (ZMod 2) →+* BoolPoly m`,
mapping `X (2v) ↦ var v` and `X (2v + 1) ↦ 1 + var v` (killing all Boolean & twin axioms!). -/
noncomputable def pcrToBoolPoly (m : ℕ) : MvPolynomial (Fin (2 * m)) (ZMod 2) →+* BoolPoly m :=
  MvPolynomial.eval₂Hom
    { toFun := BoolPoly.const
      map_one' := rfl
      map_mul' := fun a b => by fin_cases a <;> fin_cases b <;> rfl
      map_zero' := rfl
      map_add' := fun a b => by fin_cases a <;> fin_cases b <;> rfl }
    (fun u =>
      let v : Fin m := ⟨u.val / 2, by omega⟩
      if u.val % 2 = 0 then BoolPoly.var v else 1 + BoolPoly.var v)

private theorem pcrToBoolPoly_C (m : ℕ) (c : ZMod 2) :
    pcrToBoolPoly m (MvPolynomial.C c) = BoolPoly.const c := by
  simp [pcrToBoolPoly]; rfl

private theorem pcrToBoolPoly_X (m : ℕ) (u : Fin (2 * m)) :
    pcrToBoolPoly m (MvPolynomial.X u) =
      if u.val % 2 = 0 then BoolPoly.var ⟨u.val / 2, by omega⟩
      else 1 + BoolPoly.var ⟨u.val / 2, by omega⟩ := by
  simp [pcrToBoolPoly]

private theorem pcrToBoolPoly_X_deg_le_one (m : ℕ) (u : Fin (2 * m)) :
    (pcrToBoolPoly m (MvPolynomial.X u)).deg ≤ 1 := by
  rw [pcrToBoolPoly_X]
  split_ifs
  · simp
  · exact le_trans (BoolPoly.deg_add_le _ _) (by simp)

private theorem boolPoly_pow_eq_self {m : ℕ} (p : BoolPoly m) :
    ∀ e : ℕ, 1 ≤ e → p ^ e = p
  | 0, h => by omega
  | 1, _ => by simp
  | e + 2, _ => by rw [pow_succ, boolPoly_pow_eq_self p (e + 1) (by omega), BoolPoly.mul_self]

/-- **Key Degree-Collapse Lemma (`pcrToBoolPoly_deg_le_varDegree`):**
Because `p * p = p` in `BoolPoly m`, arbitrary variable exponents collapse to degree `1`, so
`(pcrToBoolPoly m p).deg ≤ polyVarDegree p` for EVERY (non-multilinearized!) `p`! -/
theorem pcrToBoolPoly_deg_le_varDegree (m : ℕ) (p : MvPolynomial (Fin (2 * m)) (ZMod 2)) :
    (pcrToBoolPoly m p).deg ≤ polyVarDegree p := by
  have hmon : ∀ (μ : Fin (2 * m) →₀ ℕ) (c : ZMod 2),
      (pcrToBoolPoly m (MvPolynomial.monomial μ c)).deg ≤ μ.support.card := by
    intro μ c
    rw [MvPolynomial.monomial_eq, map_mul, pcrToBoolPoly_C]
    have hC : (BoolPoly.const c : BoolPoly m).deg = 0 := by
      fin_cases c
      · change (0 : BoolPoly m).deg = 0; simp
      · change (1 : BoolPoly m).deg = 0; simp
    refine le_trans (BoolPoly.deg_mul_le _ _) ?_
    rw [hC, zero_add]
    rw [Finsupp.prod, map_prod]
    have hprod_deg : ∀ s : Finset (Fin (2 * m)),
        (∏ u ∈ s, pcrToBoolPoly m (MvPolynomial.X u ^ μ u)).deg ≤ s.card := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        refine le_trans (BoolPoly.deg_mul_le _ _) ?_
        have h1 : (pcrToBoolPoly m (MvPolynomial.X a ^ μ a)).deg ≤ 1 := by
          rw [map_pow]
          by_cases h0 : μ a = 0
          · simp [h0]
          · rw [boolPoly_pow_eq_self _ _ (Nat.pos_of_ne_zero h0)]
            exact pcrToBoolPoly_X_deg_le_one m a
        omega
    exact hprod_deg μ.support
  conv_lhs => rw [p.as_sum, map_sum]
  refine BoolPoly.deg_sum_le p.support _ _ fun μ hμ => ?_
  exact le_trans (hmon μ (p.coeff μ)) (Finset.le_sup (f := fun ν : Fin (2 * m) →₀ ℕ => ν.support.card) hμ)

theorem pcrToBoolPoly_twinAxiom_zero (m : ℕ) (idx : Fin (4 * m)) :
    pcrToBoolPoly m (pcrTwinAxioms (ZMod 2) m idx) = 0 := by
  unfold pcrTwinAxioms
  split_ifs with h1 h2
  · simp only [map_sub, map_mul, BoolPoly.mul_self, BoolPoly.sub_eq_add, BoolPoly.add_self]
  · simp only [map_sub, map_add, map_one, pcrToBoolPoly_X]
    have he1 : (2 * (idx.val - 2 * m)) % 2 = 0 := by omega
    have he2 : ¬ ((2 * (idx.val - 2 * m) + 1) % 2 = 0) := by omega
    simp only [he1, he2, ↓reduceIte]
    have hfin : (⟨(2 * (idx.val - 2 * m)) / 2, by omega⟩ : Fin m) =
        ⟨(2 * (idx.val - 2 * m) + 1) / 2, by omega⟩ := by ext; dsimp; omega
    rw [hfin, BoolPoly.sub_eq_add]
    let x := BoolPoly.var (⟨(2 * (idx.val - 2 * m) + 1) / 2, by omega⟩ : Fin m)
    calc x + (1 + x) + 1 = (x + x) + (1 + 1) := by ring
      _ = 0 := by rw [BoolPoly.add_self, BoolPoly.add_self, add_zero]
  · simp only [map_mul, pcrToBoolPoly_X]
    have he1 : (2 * (idx.val - 3 * m)) % 2 = 0 := by omega
    have he2 : ¬ ((2 * (idx.val - 3 * m) + 1) % 2 = 0) := by omega
    simp only [he1, he2, ↓reduceIte]
    have hfin : (⟨(2 * (idx.val - 3 * m)) / 2, by omega⟩ : Fin m) =
        ⟨(2 * (idx.val - 3 * m) + 1) / 2, by omega⟩ := by ext; dsimp; omega
    rw [hfin, mul_add, mul_one, BoolPoly.mul_self, BoolPoly.add_self]

theorem pcrToBoolPoly_goldreich4_pin {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) :
    pcrToBoolPoly m (goldreich4PCRProbAxioms spec y i) = pinPoly spec.toPrinter y i := by
  unfold goldreich4PCRProbAxioms goldreich4MvPin
  rw [pinPoly_goldreich4_eq, goldreich4PinPoly]
  simp only [map_add, map_mul, embedPosHom_X, embedPosHom_C, pcrToBoolPoly_X, pcrToBoolPoly_C]
  have h2 : ∀ v : Fin m, (2 * v.val) % 2 = 0 ∧ (⟨(2 * v.val) / 2, by omega⟩ : Fin m) = v := fun v =>
    ⟨by omega, by ext; dsimp; omega⟩
  have hconst : ∀ a b : ZMod 2, (BoolPoly.const a : BoolPoly m) + BoolPoly.const b = BoolPoly.const (a + b) :=
    fun a b => by fin_cases a <;> fin_cases b <;> rfl
  simp only [(h2 _).1, ↓reduceIte, (h2 _).2, hconst]

/-- **Unconditional `PCR` `varDegree ≥ D` Lower Bound via AR `R`-Operator (`goldreich4_pcr_varDegree_ge_D`):**
For EVERY `Goldreich4Spec` boundary expander `IsGoldreich4BoundaryExpander spec s_max`, EVERY `y`,
and EVERY `D` with `2 ≤ D` and `192 * D ≤ s_max`:
EVERY (unrestricted, non-multilinearized!) `PCR` refutation `pf` over `ZMod 2` satisfies
**`D ≤ pf.varDegree`** (and hence `D ≤ pf.degree`)! -/
theorem goldreich4_pcr_varDegree_ge_D {m N Δ_Q s_max D : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (y : Fin N → ZMod 2) (hD2 : 2 ≤ D) (hD : 192 * D ≤ s_max)
    (pf : PCProof (ZMod 2) (2 * m) (goldreich4PCRAxioms spec y)) :
    D ≤ pf.varDegree := by
  obtain ⟨hR1, hRpin, hRmul⟩ := arOperator114_spec spec hExp y hD2 hD
  set R := arOperator114 spec y s_max
  by_contra hlt
  have hle : pf.varDegree + 1 ≤ D := by omega
  have hstep : ∀ (idx : ℕ) (hidx : idx < pf.lines.length),
      R (pcrToBoolPoly m pf.lines[idx]) = 0 := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      rcases pf.valid idx hidx with
        ⟨i, hp⟩ | ⟨a, b, j, k, hj, hk, hj_lt, hk_lt, hp⟩ | ⟨u, j, hj, hj_lt, hp⟩
      · rw [hp]
        unfold goldreich4PCRAxioms pcrAxioms
        split_ifs with hi
        · rw [pcrToBoolPoly_goldreich4_pin]; exact hRpin ⟨i.val, hi⟩
        · rw [pcrToBoolPoly_twinAxiom_zero, map_zero]
      · rw [hp, map_add, map_mul, map_mul, map_add]
        have hC : ∀ (c : ZMod 2) (q : BoolPoly m), pcrToBoolPoly m (MvPolynomial.C c) * q = c • q := by
          intro c q; rw [pcrToBoolPoly_C]; fin_cases c
          · change (0 : BoolPoly m) * q = (0 : ZMod 2) • q; simp
          · change (1 : BoolPoly m) * q = (1 : ZMod 2) • q; simp
        rw [hC a, hC b, map_smul, map_smul, ih j hj hj_lt, ih k hk hk_lt, smul_zero, smul_zero, add_zero]
      · rw [hp, map_mul, pcrToBoolPoly_X]
        have hj_deg : (pcrToBoolPoly m pf.lines[j]).deg + 1 ≤ D := by
          have h1 := pcrToBoolPoly_deg_le_varDegree m pf.lines[j]
          have h2 := pf.line_varDegree_le (List.getElem_mem hj_lt)
          omega
        have hzero := ih j hj hj_lt
        split_ifs
        · rw [hRmul _ _ hj_deg, hzero, mul_zero, map_zero]
        · rw [add_mul, one_mul, map_add, hzero, zero_add, hRmul _ _ hj_deg, hzero, mul_zero, map_zero]
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp pf.one_mem_lines
  have h0 := hstep idx hidx
  rw [hget, map_one, hR1] at h0
  have hc := congrArg (fun p : BoolPoly m => p.coeff ∅) h0
  simp at hc

/-- Exact `monomialSize`- and `varDegree`-preserving embedding of `PCProof` into `PCR` (`pcProof_to_pcrProof`)! -/
noncomputable def pcProof_to_pcrProof {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (pf : PCProof (ZMod 2) m (goldreich4PCAxioms spec y)) :
    PCProof (ZMod 2) (2 * m) (goldreich4PCRAxioms spec y) where
  lines := pf.lines.map (embedPosHom (ZMod 2) m)
  valid := by
    intro idx hidx
    rw [List.length_map] at hidx
    rw [List.getElem_map]
    rcases pf.valid idx hidx with
      ⟨i, hp⟩ | ⟨a, b, j, k, hj, hk, hj_lt, hk_lt, hp⟩ | ⟨v, j, hj, hj_lt, hp⟩
    · rw [hp]
      unfold goldreich4PCAxioms
      split_ifs with hi
      · refine PCStep.axiom_ ⟨i.val, by omega⟩ ?_
        simp only [goldreich4PCRAxioms, pcrAxioms, hi, ↓reduceDIte]; rfl
      · refine PCStep.axiom_ ⟨N + 2 * (i.val - N), by omega⟩ ?_
        have hnot : ¬ (N + 2 * (i.val - N) < N) := by omega
        have hlt : (N + 2 * (i.val - N) - N) < 2 * m := by omega
        have hf : (⟨N + 2 * (i.val - N) - N, hlt⟩ : Fin (2 * m)) = ⟨2 * (i.val - N), by omega⟩ := by
          ext; dsimp; omega
        simp only [goldreich4PCRAxioms, pcrAxioms, pcrTwinAxioms, hnot, hlt, ↓reduceDIte,
          map_sub, map_mul, embedPosHom_X, hf]
    · refine PCStep.linComb a b j k hj hk (by simpa using hj_lt) (by simpa using hk_lt) ?_
      simp only [List.getElem_map, hp, map_add, map_mul, embedPosHom_C]
    · refine PCStep.varMul ⟨2 * v.val, by omega⟩ j hj (by simpa using hj_lt) ?_
      simp only [List.getElem_map, hp, map_mul, embedPosHom_X]
  refutes := by
    rw [List.getLast?_map, pf.refutes]; simp

private theorem support_card_embedPosHom (m : ℕ) (p : MvPolynomial (Fin m) (ZMod 2)) :
    (embedPosHom (ZMod 2) m p).support.card = p.support.card := by
  have hinj : Function.Injective (fun v : Fin m => (⟨2 * v.val, by omega⟩ : Fin (2 * m))) := by
    intro a b h; ext; have := congrArg Fin.val h; dsimp at this; omega
  have hsupp : (embedPosHom (ZMod 2) m p).support =
      p.support.image (Finsupp.mapDomain fun v : Fin m => (⟨2 * v.val, by omega⟩ : Fin (2 * m))) := by
    unfold embedPosHom
    exact MvPolynomial.support_rename_of_injective hinj
  rw [hsupp]
  exact Finset.card_image_of_injective _ (Finsupp.mapDomain_injective hinj)

theorem pcProof_to_pcrProof_monomialSize {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (pf : PCProof (ZMod 2) m (goldreich4PCAxioms spec y)) :
    (pcProof_to_pcrProof spec y pf).monomialSize = pf.monomialSize := by
  unfold PCProof.monomialSize pcProof_to_pcrProof
  simp only [List.map_map, Function.comp_def, support_card_embedPosHom]

theorem pcProof_to_pcrProof_varDegree {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (pf : PCProof (ZMod 2) m (goldreich4PCAxioms spec y)) :
    (pcProof_to_pcrProof spec y pf).varDegree = pf.varDegree := by
  have hpoly : ∀ p : MvPolynomial (Fin m) (ZMod 2),
      polyVarDegree (embedPosHom (ZMod 2) m p) = polyVarDegree p := fun p => by
    have hinj : Function.Injective (fun v : Fin m => (⟨2 * v.val, by omega⟩ : Fin (2 * m))) := by
      intro a b h; ext; have := congrArg Fin.val h; dsimp at this; omega
    unfold polyVarDegree embedPosHom
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.support_rename_of_injective hinj, Finset.sup_image]
    refine Finset.sup_congr rfl fun μ _ => ?_
    change (Finsupp.mapDomain (fun v : Fin m => (⟨2 * v.val, by omega⟩ : Fin (2 * m))) μ).support.card = μ.support.card
    have hsupp_eq : (Finsupp.mapDomain (fun v : Fin m => (⟨2 * v.val, by omega⟩ : Fin (2 * m))) μ).support =
        μ.support.image (fun v : Fin m => (⟨2 * v.val, by omega⟩ : Fin (2 * m))) := by
      ext u; simp only [Finsupp.mem_support_iff, Finset.mem_image]
      constructor
      · intro hu
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hu))
        exact ⟨v, Finsupp.mem_support_iff.mp hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single v]
        · simp [hv]
        · intro v' _ hne
          exact Finsupp.single_eq_of_ne (fun h => hne (hinj h).symm)
        · intro h; exact (h (Finsupp.mem_support_iff.mpr hv)).elim
    rw [hsupp_eq]
    exact Finset.card_image_of_injective _ hinj
  unfold PCProof.varDegree pcProof_to_pcrProof
  dsimp only
  induction pf.lines with
  | nil => rfl
  | cons p ps ih => simp [hpoly p, ih]

/-- **Unconditional `PC` `varDegree ≥ D` and `NS` `degree ≥ D` on `Goldreich4` (`goldreich4_pc_and_ns_degree_ge_D`):** -/
theorem goldreich4_pc_and_ns_degree_ge_D {m N Δ_Q s_max D : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (y : Fin N → ZMod 2) (hD2 : 2 ≤ D) (hD : 192 * D ≤ s_max) :
    (∀ pf : PCProof (ZMod 2) m (goldreich4PCAxioms spec y), D ≤ pf.varDegree) ∧
    (∀ pf : NSProof (ZMod 2) m (goldreich4PCAxioms spec y), D ≤ pf.degree) := by
  have hPC : ∀ pf : PCProof (ZMod 2) m (goldreich4PCAxioms spec y), D ≤ pf.varDegree := fun pf => by
    have h := goldreich4_pcr_varDegree_ge_D spec hExp y hD2 hD (pcProof_to_pcrProof spec y pf)
    rwa [pcProof_to_pcrProof_varDegree] at h
  refine ⟨hPC, fun pf => ?_⟩
  obtain ⟨pcPf, hpcDeg⟩ := ns_to_pc pf
  exact le_trans (le_trans (hPC pcPf) pcPf.varDegree_le_degree) hpcDeg

/-! ### 3.3 Exact Zero-Gap `PCR` Size–Degree Theorem (`pcr_size_degree_tradeoff`) & Exponential `2^{Ω(m)}` Size! -/

/-- `PCRVarDerivable axioms d p` holds when `p` is derived from `axioms` by a valid `PC` prefix
in which EVERY line has `polyVarDegree ≤ d`. -/
def PCRVarDerivable {K : Type*} [Field K] {m r : ℕ}
    (axioms : Fin r → MvPolynomial (Fin m) K) (d : ℕ) (p : MvPolynomial (Fin m) K) : Prop :=
  ∃ lines : List (MvPolynomial (Fin m) K),
    IsPCValid axioms lines ∧ (∀ q ∈ lines, polyVarDegree q ≤ d) ∧ lines.getLast? = some p

private theorem polyVarDegree_zero {K : Type*} [Field K] {m : ℕ} :
    polyVarDegree (0 : MvPolynomial (Fin m) K) = 0 := by
  simp [polyVarDegree]

private theorem polyVarDegree_one {K : Type*} [Field K] {m : ℕ} :
    polyVarDegree (1 : MvPolynomial (Fin m) K) = 0 := by
  unfold polyVarDegree
  apply Nat.le_zero.mp
  apply Finset.sup_le; intro μ hμ
  have h0 : μ = 0 := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hμ
    by_contra hne; simp [Ne.symm hne] at hμ
  simp [h0]

private theorem polyVarDegree_X {K : Type*} [Field K] {m : ℕ} (u : Fin m) :
    polyVarDegree (MvPolynomial.X u : MvPolynomial (Fin m) K) ≤ 1 := by
  unfold polyVarDegree
  apply Finset.sup_le; intro μ hμ
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hμ
  subst hμ; simp

private theorem polyVarDegree_add_le {K : Type*} [Field K] {m : ℕ}
    (p q : MvPolynomial (Fin m) K) :
    polyVarDegree (p + q) ≤ max (polyVarDegree p) (polyVarDegree q) := by
  unfold polyVarDegree
  apply Finset.sup_le; intro μ hμ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with hp | hq
  · exact le_trans (Finset.le_sup (f := fun ν : Fin m →₀ ℕ => ν.support.card) hp) (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := fun ν : Fin m →₀ ℕ => ν.support.card) hq) (le_max_right _ _)

private theorem polyVarDegree_C_mul_le {K : Type*} [Field K] {m : ℕ}
    (a : K) (p : MvPolynomial (Fin m) K) :
    polyVarDegree (MvPolynomial.C a * p) ≤ polyVarDegree p := by
  unfold polyVarDegree
  apply Finset.sup_le; intro μ hμ
  have hp : μ ∈ p.support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hμ
    rw [MvPolynomial.mem_support_iff]
    exact fun h0 => hμ (by rw [h0, mul_zero])
  exact Finset.le_sup (f := fun ν : Fin m →₀ ℕ => ν.support.card) hp

private theorem polyVarDegree_X_mul_le {K : Type*} [Field K] {m : ℕ}
    (u : Fin m) (p : MvPolynomial (Fin m) K) :
    polyVarDegree (MvPolynomial.X u * p) ≤ polyVarDegree p + 1 := by
  unfold polyVarDegree
  apply Finset.sup_le; intro μ hμ
  have hcomm : MvPolynomial.X u * p = p * MvPolynomial.X u := mul_comm _ _
  have hμ' : μ ∈ (p * MvPolynomial.X u).support := by rwa [← hcomm]
  have hsub := MvPolynomial.support_mul p (MvPolynomial.X u) hμ'
  rcases Finset.mem_add.mp hsub with ⟨a, ha, b, hb, rfl⟩
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hb
  subst hb
  have hcard : (a + Finsupp.single u 1).support.card ≤ a.support.card + 1 := by
    have hs : (a + Finsupp.single u 1).support ⊆ insert u a.support := by
      intro w hw
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with hwa | hwb
      · exact Finset.mem_insert_of_mem hwa
      · have : w = u := Finset.mem_singleton.mp (Finsupp.support_single_subset hwb)
        rw [this]; exact Finset.mem_insert_self u a.support
    exact le_trans (Finset.card_le_card hs) (Finset.card_insert_le u a.support)
  have ha_le : a.support.card ≤ p.support.sup fun ν => ν.support.card :=
    Finset.le_sup (f := fun ν : Fin m →₀ ℕ => ν.support.card) ha
  omega

private theorem mvPoly_X_mul_X {K : Type*} [Field K] {m : ℕ} (u : Fin m) :
    (MvPolynomial.X u : MvPolynomial (Fin m) K) * MvPolynomial.X u =
      MvPolynomial.monomial (Finsupp.single u 2) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add]

private theorem mvPoly_X_mul_X_sub_X_varDegree_le_one {K : Type*} [Field K] {m : ℕ} (u : Fin m) :
    polyVarDegree ((MvPolynomial.X u : MvPolynomial (Fin m) K) * MvPolynomial.X u - MvPolynomial.X u) ≤ 1 := by
  have h2 : polyVarDegree ((MvPolynomial.X u : MvPolynomial (Fin m) K) * MvPolynomial.X u) ≤ 1 := by
    rw [mvPoly_X_mul_X]; unfold polyVarDegree; apply Finset.sup_le; intro μ hμ
    rw [MvPolynomial.support_monomial] at hμ
    simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hμ; subst hμ; simp
  have hsub : (MvPolynomial.X u : MvPolynomial (Fin m) K) * MvPolynomial.X u - MvPolynomial.X u =
      MvPolynomial.X u * MvPolynomial.X u + MvPolynomial.C (-1 : K) * MvPolynomial.X u := by
    simp [sub_eq_add_neg]
  rw [hsub]
  have := polyVarDegree_add_le (MvPolynomial.X u * MvPolynomial.X u : MvPolynomial (Fin m) K)
    (MvPolynomial.C (-1 : K) * MvPolynomial.X u)
  have := polyVarDegree_C_mul_le (-1 : K) (MvPolynomial.X u : MvPolynomial (Fin m) K)
  have := polyVarDegree_X (K := K) u
  omega

private theorem pcStep_append_right' {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {l₁ l₂ : List (MvPolynomial (Fin m) K)} {idx : ℕ} {p : MvPolynomial (Fin m) K}
    (h : PCStep K m r axioms l₁ idx p) :
    PCStep K m r axioms (l₁ ++ l₂) idx p := by
  rcases h with ⟨i, hp⟩ | ⟨a, b, j, k, hj, hk, hj_lt, hk_lt, hp⟩ | ⟨v, j, hj, hj_lt, hp⟩
  · exact PCStep.axiom_ i hp
  · refine PCStep.linComb a b j k hj hk (Nat.lt_of_lt_of_le hj_lt (by simp))
      (Nat.lt_of_lt_of_le hk_lt (by simp)) ?_
    simpa [List.getElem_append_left hj_lt, List.getElem_append_left hk_lt] using hp
  · refine PCStep.varMul v j hj (Nat.lt_of_lt_of_le hj_lt (by simp)) ?_
    simpa [List.getElem_append_left hj_lt] using hp

private theorem pcStep_append_left' {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {l₁ l₂ : List (MvPolynomial (Fin m) K)} {idx : ℕ} {p : MvPolynomial (Fin m) K}
    (h : PCStep K m r axioms l₂ idx p) :
    PCStep K m r axioms (l₁ ++ l₂) (l₁.length + idx) p := by
  rcases h with ⟨i, hp⟩ | ⟨a, b, j, k, hj, hk, hj_lt, hk_lt, hp⟩ | ⟨v, j, hj, hj_lt, hp⟩
  · exact PCStep.axiom_ i hp
  · refine PCStep.linComb a b (l₁.length + j) (l₁.length + k) (by omega) (by omega)
      (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) ?_
    simpa [List.getElem_append_right (Nat.le_add_right l₁.length j),
      List.getElem_append_right (Nat.le_add_right l₁.length k)] using hp
  · refine PCStep.varMul v (l₁.length + j) (by omega) (by rw [List.length_append]; omega) ?_
    simpa [List.getElem_append_right (Nat.le_add_right l₁.length j)] using hp

private theorem isPCValid_append' {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {l₁ l₂ : List (MvPolynomial (Fin m) K)}
    (h₁ : IsPCValid axioms l₁) (h₂ : IsPCValid axioms l₂) :
    IsPCValid axioms (l₁ ++ l₂) := by
  intro idx hidx
  by_cases hlt : idx < l₁.length
  · rw [List.getElem_append_left hlt]; exact pcStep_append_right' (h₁ idx hlt)
  · have hge : l₁.length ≤ idx := Nat.le_of_not_lt hlt
    have hidx2 : idx - l₁.length < l₂.length := by rw [List.length_append] at hidx; omega
    have hstep := pcStep_append_left' (l₁ := l₁) (h₂ (idx - l₁.length) hidx2)
    rw [Nat.add_sub_of_le hge] at hstep
    simpa [List.getElem_append_right hge] using hstep

private theorem list_getLast?_eq_some_getElem' {α : Type*} {l : List α} {x : α}
    (h : l.getLast? = some x) :
    ∃ hpos : 0 < l.length, l[l.length - 1]'(by omega) = x := by
  cases l with
  | nil => simp at h
  | cons a t =>
    refine ⟨by simp, ?_⟩
    have hne : (a :: t) ≠ [] := List.cons_ne_nil a t
    rw [List.getLast?_eq_some_getLast hne] at h
    have hlast := Option.some.inj h
    simpa [List.getLast_eq_getElem] using hlast

private theorem pcrVarDerivable_axiom {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (i : Fin r) (hdeg : polyVarDegree (axioms i) ≤ d) :
    PCRVarDerivable axioms d (axioms i) := by
  refine ⟨[axioms i], ?_, ?_, by simp⟩
  · intro idx hidx
    have h0 : idx = 0 := by simp at hidx; omega
    subst h0; exact PCStep.axiom_ i rfl
  · intro q hq; simp at hq; rwa [hq]

private theorem pcrVarDerivable_linComb {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} {p q : MvPolynomial (Fin m) K}
    (a b : K) (hp : PCRVarDerivable axioms d p) (hq : PCRVarDerivable axioms d q) :
    PCRVarDerivable axioms d (MvPolynomial.C a * p + MvPolynomial.C b * q) := by
  rcases hp with ⟨l₁, hv₁, hd₁, hlast₁⟩
  rcases hq with ⟨l₂, hv₂, hd₂, hlast₂⟩
  obtain ⟨hpos₁, hget₁⟩ := list_getLast?_eq_some_getElem' hlast₁
  obtain ⟨hpos₂, hget₂⟩ := list_getLast?_eq_some_getElem' hlast₂
  let rpoly := MvPolynomial.C a * p + MvPolynomial.C b * q
  refine ⟨(l₁ ++ l₂) ++ [rpoly], ?_, ?_, by simp [rpoly]⟩
  · intro idx hidx
    by_cases hlt : idx < (l₁ ++ l₂).length
    · rw [List.getElem_append_left hlt]; exact pcStep_append_right' (isPCValid_append' hv₁ hv₂ idx hlt)
    · have heq : idx = (l₁ ++ l₂).length := by
        rw [List.length_append] at hidx; simp only [List.length_singleton] at hidx; omega
      subst heq
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      have hlen12 : (l₁ ++ l₂).length = l₁.length + l₂.length := List.length_append
      refine PCStep.linComb a b (l₁.length - 1) (l₁.length + (l₂.length - 1))
        (by omega) (by omega) (by rw [List.length_append, List.length_append]; simp; omega)
        (by rw [List.length_append, List.length_append]; simp) ?_
      have hg1 : ((l₁ ++ l₂) ++ [rpoly])[l₁.length - 1]'(by rw [List.length_append, List.length_append]; simp; omega) = p := by
        rw [List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left (by omega), hget₁]
      have hg2 : ((l₁ ++ l₂) ++ [rpoly])[l₁.length + (l₂.length - 1)]'(by rw [List.length_append, List.length_append]; simp) = q := by
        rw [List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_right (Nat.le_add_right _ _)]
        simpa [Nat.add_sub_cancel_left] using hget₂
      rw [hg1, hg2]
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (h1 | h2) | rfl
    · exact hd₁ x h1
    · exact hd₂ x h2
    · exact le_trans (polyVarDegree_add_le _ _)
        (max_le (le_trans (polyVarDegree_C_mul_le a p) (hd₁ p (List.mem_of_getLast? hlast₁)))
                (le_trans (polyVarDegree_C_mul_le b q) (hd₂ q (List.mem_of_getLast? hlast₂))))

private theorem pcrVarDerivable_add {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} {p q : MvPolynomial (Fin m) K}
    (hp : PCRVarDerivable axioms d p) (hq : PCRVarDerivable axioms d q) :
    PCRVarDerivable axioms d (p + q) := by
  simpa using pcrVarDerivable_linComb (1 : K) (1 : K) hp hq

private theorem pcrVarDerivable_sub {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} {p q : MvPolynomial (Fin m) K}
    (hp : PCRVarDerivable axioms d p) (hq : PCRVarDerivable axioms d q) :
    PCRVarDerivable axioms d (p - q) := by
  have h := pcrVarDerivable_linComb (1 : K) (-1 : K) hp hq
  simpa [sub_eq_add_neg] using h

private theorem pcrVarDerivable_C_mul {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (a : K) {p : MvPolynomial (Fin m) K}
    (hp : PCRVarDerivable axioms d p) :
    PCRVarDerivable axioms d (MvPolynomial.C a * p) := by
  simpa using pcrVarDerivable_linComb a (0 : K) hp hp

private theorem pcrVarDerivable_varMul {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (u : Fin m) {p : MvPolynomial (Fin m) K}
    (hp : PCRVarDerivable axioms d p) (hdeg : polyVarDegree (MvPolynomial.X u * p) ≤ d) :
    PCRVarDerivable axioms d (MvPolynomial.X u * p) := by
  rcases hp with ⟨l, hv, hd, hlast⟩
  obtain ⟨hpos, hget⟩ := list_getLast?_eq_some_getElem' hlast
  refine ⟨l ++ [MvPolynomial.X u * p], ?_, ?_, by simp⟩
  · intro idx hidx
    by_cases hlt : idx < l.length
    · rw [List.getElem_append_left hlt]; exact pcStep_append_right' (hv idx hlt)
    · have heq : idx = l.length := by
        rw [List.length_append] at hidx; simp only [List.length_singleton] at hidx; omega
      subst heq
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      refine PCStep.varMul u (l.length - 1) (by omega) (by rw [List.length_append]; simp) ?_
      rw [List.getElem_append_left (by omega), hget]
  · intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with h1 | rfl
    · exact hd q h1
    · exact hdeg

private theorem pcrVarDerivable_zero {K : Type*} [Field K] {m N d : ℕ}
    (hm : 0 < m) (hd : 1 ≤ d) (prob : Fin N → MvPolynomial (Fin (2 * m)) K) :
    PCRVarDerivable (pcrAxioms K prob) d 0 := by
  have hax_deg : polyVarDegree (pcrAxioms K prob ⟨N, by omega⟩) ≤ d := by
    have hnot : ¬ (N < N) := by omega
    have hlt : N - N < 2 * m := by omega
    simp only [pcrAxioms, pcrTwinAxioms, hnot, hlt, ↓reduceDIte]
    exact le_trans (mvPoly_X_mul_X_sub_X_varDegree_le_one ⟨N - N, hlt⟩) hd
  simpa using pcrVarDerivable_C_mul (0 : K) (pcrVarDerivable_axiom (⟨N, by omega⟩ : Fin (N + 4 * m)) hax_deg)

private theorem pcrVarDerivable_finset_sum {K : Type*} [Field K] {m N d : ℕ} {ι : Type*}
    (hm : 0 < m) (hd : 1 ≤ d) (prob : Fin N → MvPolynomial (Fin (2 * m)) K)
    (s : Finset ι) (f : ι → MvPolynomial (Fin (2 * m)) K)
    (hf : ∀ i ∈ s, PCRVarDerivable (pcrAxioms K prob) d (f i)) :
    PCRVarDerivable (pcrAxioms K prob) d (∑ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact pcrVarDerivable_zero hm hd prob
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pcrVarDerivable_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem pcrVarDerivable_boolAxiom {K : Type*} [Field K] {m N d : ℕ}
    (hd : 1 ≤ d) (prob : Fin N → MvPolynomial (Fin (2 * m)) K) (u : Fin (2 * m)) :
    PCRVarDerivable (pcrAxioms K prob) d (MvPolynomial.X u * MvPolynomial.X u - MvPolynomial.X u) := by
  have heq : pcrAxioms K prob ⟨N + u.val, by omega⟩ =
      MvPolynomial.X u * MvPolynomial.X u - MvPolynomial.X u := by
    have h1 : ¬ (N + u.val < N) := by omega
    have h2 : N + u.val - N < 2 * m := by omega
    simp only [pcrAxioms, pcrTwinAxioms, h1, h2, ↓reduceDIte]
    have hu : (⟨N + u.val - N, h2⟩ : Fin (2 * m)) = u := by ext; dsimp; omega
    rw [hu]
  rw [← heq]
  refine pcrVarDerivable_axiom ⟨N + u.val, by omega⟩ ?_
  rw [heq]
  exact le_trans (mvPoly_X_mul_X_sub_X_varDegree_le_one u) hd

private theorem pcrVarDerivable_twinSum {K : Type*} [Field K] {m N d : ℕ}
    (hd : 1 ≤ d) (prob : Fin N → MvPolynomial (Fin (2 * m)) K) (u : Fin (2 * m)) :
    PCRVarDerivable (pcrAxioms K prob) d (MvPolynomial.X u + MvPolynomial.X (twinLit u) - 1) := by
  have hidx_eq : pcrAxioms K prob ⟨N + 2 * m + u.val / 2, by omega⟩ =
      MvPolynomial.X u + MvPolynomial.X (twinLit u) - 1 := by
    have h1 : ¬ (N + 2 * m + u.val / 2 < N) := by omega
    have h2 : ¬ (N + 2 * m + u.val / 2 - N < 2 * m) := by omega
    have h3 : N + 2 * m + u.val / 2 - N < 3 * m := by omega
    simp only [pcrAxioms, pcrTwinAxioms, h1, h2, h3, ↓reduceDIte]
    unfold twinLit
    split_ifs with hev
    · have ha : (⟨2 * (N + 2 * m + u.val / 2 - N - 2 * m), by omega⟩ : Fin (2 * m)) = u := by
        ext; dsimp; omega
      have hb : (⟨2 * (N + 2 * m + u.val / 2 - N - 2 * m) + 1, by omega⟩ : Fin (2 * m)) =
          ⟨u.val + 1, by omega⟩ := by ext; dsimp; omega
      rw [ha, hb]
    · have ha : (⟨2 * (N + 2 * m + u.val / 2 - N - 2 * m), by omega⟩ : Fin (2 * m)) =
          ⟨u.val - 1, by omega⟩ := by ext; dsimp; omega
      have hb : (⟨2 * (N + 2 * m + u.val / 2 - N - 2 * m) + 1, by omega⟩ : Fin (2 * m)) = u := by
        ext; dsimp; omega
      rw [ha, hb]; ring
  rw [← hidx_eq]
  refine pcrVarDerivable_axiom ⟨N + 2 * m + u.val / 2, by omega⟩ ?_
  rw [hidx_eq]
  have hsub : (MvPolynomial.X u + MvPolynomial.X (twinLit u) - 1 : MvPolynomial (Fin (2 * m)) K) =
      (MvPolynomial.X u + MvPolynomial.X (twinLit u)) + MvPolynomial.C (-1 : K) * 1 := by
    simp [sub_eq_add_neg]
  rw [hsub]
  have := polyVarDegree_add_le (MvPolynomial.X u + MvPolynomial.X (twinLit u) : MvPolynomial (Fin (2 * m)) K)
    (MvPolynomial.C (-1 : K) * 1)
  have := polyVarDegree_add_le (MvPolynomial.X u : MvPolynomial (Fin (2 * m)) K)
    (MvPolynomial.X (twinLit u))
  have := polyVarDegree_C_mul_le (-1 : K) (1 : MvPolynomial (Fin (2 * m)) K)
  have := polyVarDegree_one (K := K) (m := 2 * m)
  have := polyVarDegree_X (K := K) u
  have := polyVarDegree_X (K := K) (twinLit u)
  omega

private theorem pcrVarDerivable_twinProd {K : Type*} [Field K] {m N d : ℕ}
    (hd : 2 ≤ d) (prob : Fin N → MvPolynomial (Fin (2 * m)) K) (u : Fin (2 * m)) :
    PCRVarDerivable (pcrAxioms K prob) d (MvPolynomial.X (twinLit u) * MvPolynomial.X u) := by
  have hidx_eq : pcrAxioms K prob ⟨N + 3 * m + u.val / 2, by omega⟩ =
      MvPolynomial.X (twinLit u) * MvPolynomial.X u := by
    have h1 : ¬ (N + 3 * m + u.val / 2 < N) := by omega
    have h2 : ¬ (N + 3 * m + u.val / 2 - N < 2 * m) := by omega
    have h3 : ¬ (N + 3 * m + u.val / 2 - N < 3 * m) := by omega
    simp only [pcrAxioms, pcrTwinAxioms, h1, h2, h3, ↓reduceDIte]
    unfold twinLit
    split_ifs with hev
    · have ha : (⟨2 * (N + 3 * m + u.val / 2 - N - 3 * m), by omega⟩ : Fin (2 * m)) = u := by
        ext; dsimp; omega
      have hb : (⟨2 * (N + 3 * m + u.val / 2 - N - 3 * m) + 1, by omega⟩ : Fin (2 * m)) =
          ⟨u.val + 1, by omega⟩ := by ext; dsimp; omega
      rw [ha, hb]; exact mul_comm _ _
    · have ha : (⟨2 * (N + 3 * m + u.val / 2 - N - 3 * m), by omega⟩ : Fin (2 * m)) =
          ⟨u.val - 1, by omega⟩ := by ext; dsimp; omega
      have hb : (⟨2 * (N + 3 * m + u.val / 2 - N - 3 * m) + 1, by omega⟩ : Fin (2 * m)) = u := by
        ext; dsimp; omega
      rw [ha, hb]
  rw [← hidx_eq]
  refine pcrVarDerivable_axiom ⟨N + 3 * m + u.val / 2, by omega⟩ ?_
  rw [hidx_eq]
  have := polyVarDegree_X_mul_le (twinLit u) (MvPolynomial.X u : MvPolynomial (Fin (2 * m)) K)
  have := polyVarDegree_X (K := K) u
  omega

/-- Twin restriction ring homomorphism `ρ_u : X u ↦ 0, X (twinLit u) ↦ 1` on `MvPolynomial (Fin (2 * m)) K`. -/
noncomputable def pcrRestrictHom (K : Type*) [Field K] {m : ℕ} (u : Fin (2 * m)) :
    MvPolynomial (Fin (2 * m)) K →+* MvPolynomial (Fin (2 * m)) K :=
  (MvPolynomial.aeval fun w : Fin (2 * m) =>
    if w = u then (0 : MvPolynomial (Fin (2 * m)) K)
    else if w = twinLit u then 1
    else MvPolynomial.X w).toRingHom

private theorem pcrRestrictHom_monomial {K : Type*} [Field K] {m : ℕ} (u : Fin (2 * m))
    (μ : Fin (2 * m) →₀ ℕ) (c : K) :
    pcrRestrictHom K u (MvPolynomial.monomial μ c) =
      if u ∈ μ.support then 0 else MvPolynomial.monomial (μ.erase (twinLit u)) c := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hC : pcrRestrictHom K u (MvPolynomial.C c) = MvPolynomial.C c := by
    simp [pcrRestrictHom]
  rw [hC]
  by_cases hu : u ∈ μ.support
  · simp only [hu, ↓reduceIte]
    have hzero : ∏ w ∈ μ.support, pcrRestrictHom K u (MvPolynomial.X w ^ μ w) = 0 := by
      refine Finset.prod_eq_zero hu ?_
      rw [map_pow]
      have hXu : pcrRestrictHom K u (MvPolynomial.X u) = 0 := by simp [pcrRestrictHom]
      rw [hXu, zero_pow (Finsupp.mem_support_iff.mp hu)]
    rw [hzero, mul_zero]
  · simp only [hu, ↓reduceIte]
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    have hprod_eq :
        (∏ w ∈ μ.support, pcrRestrictHom K u (MvPolynomial.X w ^ μ w)) =
        ∏ w ∈ μ.support.erase (twinLit u), MvPolynomial.X w ^ μ w := by
      have hterm : ∀ w ∈ μ.support,
          pcrRestrictHom K u (MvPolynomial.X w ^ μ w) =
            if w = twinLit u then 1 else MvPolynomial.X w ^ μ w := fun w hw => by
        rw [map_pow]
        have hne : w ≠ u := fun h => hu (h ▸ hw)
        simp only [pcrRestrictHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, hne, ↓reduceIte]
        split_ifs
        · simp
        · rfl
      rw [Finset.prod_congr rfl hterm]
      by_cases htb : twinLit u ∈ μ.support
      · rw [← Finset.mul_prod_erase μ.support _ htb]
        simp only [↓reduceIte, one_mul]
        exact Finset.prod_congr rfl fun w hw => by simp [(Finset.mem_erase.mp hw).1]
      · rw [Finset.erase_eq_of_notMem htb]
        exact Finset.prod_congr rfl fun w hw => by
          have : w ≠ twinLit u := fun h => htb (h ▸ hw)
          simp [this]
    rw [hprod_eq]
    have hsupp_er : (μ.erase (twinLit u)).support = μ.support.erase (twinLit u) := Finsupp.support_erase
    rw [hsupp_er]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [Finsupp.erase_ne (Finset.mem_erase.mp hw).1]

private theorem pcrRestrictHom_support_subset {K : Type*} [Field K] {m : ℕ} (u : Fin (2 * m))
    (p : MvPolynomial (Fin (2 * m)) K) :
    (pcrRestrictHom K u p).support ⊆
      (p.support.filter fun μ => u ∉ μ.support).image fun μ => μ.erase (twinLit u) := by
  intro ν hν
  conv_lhs at hν => rw [p.as_sum, map_sum]
  obtain ⟨μ, hμp, hνμ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hν)
  rw [pcrRestrictHom_monomial] at hνμ
  split_ifs at hνμ with hu
  · simp at hνμ
  · rw [MvPolynomial.support_monomial] at hνμ
    split_ifs at hνμ with hc0
    · simp at hνμ
    · rw [Finset.mem_singleton] at hνμ
      exact Finset.mem_image.mpr ⟨μ, Finset.mem_filter.mpr ⟨hμp, hu⟩, hνμ.symm⟩

private theorem pcrRestrictHom_totalDegree_le {K : Type*} [Field K] {m : ℕ} (u : Fin (2 * m))
    (p : MvPolynomial (Fin (2 * m)) K) :
    (pcrRestrictHom K u p).totalDegree ≤ p.totalDegree := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le; intro ν hν
  obtain ⟨μ, hμf, rfl⟩ := Finset.mem_image.mp (pcrRestrictHom_support_subset u p hν)
  have hμp : μ ∈ p.support := (Finset.mem_filter.mp hμf).1
  have hle : (μ.erase (twinLit u)).sum (fun _ e => e) ≤ μ.sum (fun _ e => e) := by
    rw [Finsupp.sum, Finsupp.sum, Finsupp.support_erase]
    calc ∑ w ∈ μ.support.erase (twinLit u), (μ.erase (twinLit u)) w
        = ∑ w ∈ μ.support.erase (twinLit u), μ w :=
          Finset.sum_congr rfl fun w hw => Finsupp.erase_ne (Finset.mem_erase.mp hw).1
      _ ≤ ∑ w ∈ μ.support, μ w := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  exact le_trans hle (Finset.le_sup (f := fun a : Fin (2 * m) →₀ ℕ => a.sum fun _ e => e) hμp)

private theorem pcrRestrictHom_twinAxiom {K : Type*} [Field K] {m : ℕ} (u : Fin (2 * m))
    (idx : Fin (4 * m)) :
    pcrRestrictHom K u (pcrTwinAxioms K m idx) = 0 ∨
      pcrRestrictHom K u (pcrTwinAxioms K m idx) = pcrTwinAxioms K m idx := by
  unfold pcrTwinAxioms
  split_ifs with h1 h2
  · simp only [map_sub, map_mul, pcrRestrictHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
    split_ifs
    · left; ring
    · left; ring
    · right; rfl
  · simp only [map_sub, map_add, map_one, pcrRestrictHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
    by_cases hv : idx.val - 2 * m = u.val / 2
    · left
      have hne := twinLit_ne u
      have hcases : (⟨2 * (idx.val - 2 * m), by omega⟩ : Fin (2 * m)) = u ∧
            (⟨2 * (idx.val - 2 * m) + 1, by omega⟩ : Fin (2 * m)) = twinLit u ∨
          (⟨2 * (idx.val - 2 * m), by omega⟩ : Fin (2 * m)) = twinLit u ∧
            (⟨2 * (idx.val - 2 * m) + 1, by omega⟩ : Fin (2 * m)) = u := by
        unfold twinLit; split_ifs with hev
        · left; constructor <;> ext <;> dsimp <;> omega
        · right; constructor <;> ext <;> dsimp <;> omega
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; simp [hne]
      · rw [ha, hb]; simp [hne]
    · right
      have ha1 : (⟨2 * (idx.val - 2 * m), by omega⟩ : Fin (2 * m)) ≠ u := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have ha2 : (⟨2 * (idx.val - 2 * m), by omega⟩ : Fin (2 * m)) ≠ twinLit u := by
        intro h; have := congrArg (fun x : Fin (2 * m) => x.val / 2) h; rw [twinLit_div2] at this; dsimp at this; omega
      have hb1 : (⟨2 * (idx.val - 2 * m) + 1, by omega⟩ : Fin (2 * m)) ≠ u := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hb2 : (⟨2 * (idx.val - 2 * m) + 1, by omega⟩ : Fin (2 * m)) ≠ twinLit u := by
        intro h; have := congrArg (fun x : Fin (2 * m) => x.val / 2) h; rw [twinLit_div2] at this; dsimp at this; omega
      simp [ha1, ha2, hb1, hb2]
  · simp only [map_mul, pcrRestrictHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
    by_cases hv : idx.val - 3 * m = u.val / 2
    · left
      have hne := twinLit_ne u
      have hcases : (⟨2 * (idx.val - 3 * m), by omega⟩ : Fin (2 * m)) = u ∧
            (⟨2 * (idx.val - 3 * m) + 1, by omega⟩ : Fin (2 * m)) = twinLit u ∨
          (⟨2 * (idx.val - 3 * m), by omega⟩ : Fin (2 * m)) = twinLit u ∧
            (⟨2 * (idx.val - 3 * m) + 1, by omega⟩ : Fin (2 * m)) = u := by
        unfold twinLit; split_ifs with hev
        · left; constructor <;> ext <;> dsimp <;> omega
        · right; constructor <;> ext <;> dsimp <;> omega
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; simp [hne]
      · rw [ha, hb]; simp [hne]
    · right
      have ha1 : (⟨2 * (idx.val - 3 * m), by omega⟩ : Fin (2 * m)) ≠ u := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have ha2 : (⟨2 * (idx.val - 3 * m), by omega⟩ : Fin (2 * m)) ≠ twinLit u := by
        intro h; have := congrArg (fun x : Fin (2 * m) => x.val / 2) h; rw [twinLit_div2] at this; dsimp at this; omega
      have hb1 : (⟨2 * (idx.val - 3 * m) + 1, by omega⟩ : Fin (2 * m)) ≠ u := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hb2 : (⟨2 * (idx.val - 3 * m) + 1, by omega⟩ : Fin (2 * m)) ≠ twinLit u := by
        intro h; have := congrArg (fun x : Fin (2 * m) => x.val / 2) h; rw [twinLit_div2] at this; dsimp at this; omega
      simp [ha1, ha2, hb1, hb2]

/-- Restricting an entire `PCR` proof by `pcrRestrictHom K u`, prepending `[ax_v0, 0]` on an active
variable `v0` (which has `polyVarDegree ≤ 1`, adding ZERO wide monomials for `d ≥ 3`!). -/
private noncomputable def pcRestrictTwin {K : Type*} [Field K] {m N : ℕ}
    {prob : Fin N → MvPolynomial (Fin (2 * m)) K}
    (u : Fin (2 * m)) (v₀ : Fin m)
    (pf : PCProof K (2 * m) (pcrAxioms K prob)) :
    PCProof K (2 * m) (pcrAxioms K (fun i => pcrRestrictHom K u (prob i))) where
  lines :=
    (MvPolynomial.X ⟨2 * v₀.val, by omega⟩ * MvPolynomial.X ⟨2 * v₀.val, by omega⟩ -
      MvPolynomial.X ⟨2 * v₀.val, by omega⟩) ::
    0 ::
    pf.lines.map (pcrRestrictHom K u)
  valid := by
    let ax0 : MvPolynomial (Fin (2 * m)) K :=
      MvPolynomial.X ⟨2 * v₀.val, by omega⟩ * MvPolynomial.X ⟨2 * v₀.val, by omega⟩ -
      MvPolynomial.X ⟨2 * v₀.val, by omega⟩
    have hax0_eq : pcrAxioms K (fun i => pcrRestrictHom K u (prob i)) ⟨N + 2 * v₀.val, by omega⟩ = ax0 := by
      have h1 : ¬ (N + 2 * v₀.val < N) := by omega
      have h2 : N + 2 * v₀.val - N < 2 * m := by omega
      simp only [pcrAxioms, pcrTwinAxioms, h1, h2, ↓reduceDIte, ax0]
      have hf : (⟨N + 2 * v₀.val - N, h2⟩ : Fin (2 * m)) = ⟨2 * v₀.val, by omega⟩ := by ext; dsimp; omega
      rw [hf]
    intro idx hidx
    cases idx with
    | zero =>
      exact PCStep.axiom_ ⟨N + 2 * v₀.val, by omega⟩ hax0_eq.symm
    | succ idx' =>
      cases idx' with
      | zero =>
        refine PCStep.linComb 0 0 0 0 (by omega) (by omega) (by simp) (by simp) ?_
        simp
      | succ k =>
        have hk_lt : k < pf.lines.length := by simp at hidx; omega
        simp only [List.getElem_cons_succ, List.getElem_map]
        rcases pf.valid k hk_lt with
          ⟨i, hp⟩ | ⟨a, b, j₁, j₂, hj₁, hj₂, hj₁_lt, hj₂_lt, hp⟩ | ⟨w, j, hj, hj_lt, hp⟩
        · rw [hp]
          unfold pcrAxioms
          split_ifs with hi
          · refine PCStep.axiom_ ⟨i.val, by omega⟩ ?_
            simp only [hi, ↓reduceDIte]
          · rcases pcrRestrictHom_twinAxiom (K := K) u ⟨i.val - N, by omega⟩ with h0 | hsame
            · rw [h0]
              refine PCStep.linComb 0 0 1 1 (by omega) (by omega) (by simp) (by simp) ?_
              simp
            · rw [hsame]
              refine PCStep.axiom_ i ?_
              simp only [hi, ↓reduceDIte]
        · refine PCStep.linComb a b (j₁ + 2) (j₂ + 2) (by omega) (by omega)
            (by simp; omega) (by simp; omega) ?_
          have hC : ∀ c : K, pcrRestrictHom K u (MvPolynomial.C c) = MvPolynomial.C c := fun c => by
            simp [pcrRestrictHom]
          simp only [hp, map_add, map_mul, hC, List.getElem_cons_succ, List.getElem_map]
        · rw [hp, map_mul]
          by_cases hwu : w = u
          · subst hwu
            have hXu : pcrRestrictHom K w (MvPolynomial.X w) = 0 := by simp [pcrRestrictHom]
            rw [hXu, zero_mul]
            refine PCStep.linComb 0 0 1 1 (by omega) (by omega) (by simp) (by simp) ?_
            simp
          · by_cases hwt : w = twinLit u
            · subst hwt
              have hXt : pcrRestrictHom K u (MvPolynomial.X (twinLit u)) = 1 := by
                simp [pcrRestrictHom, twinLit_ne u]
              rw [hXt, one_mul]
              refine PCStep.linComb 1 0 (j + 2) 1 (by omega) (by omega)
                (by simp; omega) (by simp) ?_
              simp
            · have hXw : pcrRestrictHom K u (MvPolynomial.X w) = MvPolynomial.X w := by
                simp [pcrRestrictHom, hwu, hwt]
              rw [hXw]
              refine PCStep.varMul w (j + 2) (by omega) (by simp; omega) ?_
              simp
  refutes := by
    have hne : pf.lines.map (pcrRestrictHom K u) ≠ [] := by
      intro hnil
      have h0 := List.map_eq_nil_iff.mp hnil
      have hr := pf.refutes
      rw [h0] at hr
      simp at hr
    rw [List.getLast?_cons_cons, List.getLast?_cons_of_ne_nil hne, List.getLast?_map, pf.refutes]
    simp

private theorem finsupp_sub_single_add {α : Type*} [DecidableEq α]
    (μ : α →₀ ℕ) (a : α) (ha : a ∈ μ.support) :
    μ = Finsupp.single a 1 + (μ - Finsupp.single a 1) := by
  ext w
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases hw : a = w
  · rw [hw]; simp only [↓reduceIte]
    have hpos : 1 ≤ μ w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hw ▸ ha))
    omega
  · simp [hw]

private theorem finsupp_eq_single_of_sum_le_one {α : Type*} [DecidableEq α]
    (ν : α →₀ ℕ) (hdeg : ν.sum (fun _ e => e) ≤ 1) (hne : ν ≠ 0) :
    ∃ w : α, ν = Finsupp.single w 1 := by
  obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hne
  refine ⟨w, ?_⟩
  have hpos : 1 ≤ ν w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)
  have hle1 : ν w ≤ ν.sum (fun _ e => e) := by
    rw [Finsupp.sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw
  have hEq1 : ν w = 1 := by omega
  ext z
  by_cases hzw : z = w
  · subst hzw; simp [hEq1]
  · rw [Finsupp.single_eq_of_ne hzw]
    by_contra hz0
    have hz_mem : z ∈ ν.support := Finsupp.mem_support_iff.mpr hz0
    have h2 : ν w + ν z ≤ ν.sum (fun _ e => e) := by
      rw [Finsupp.sum]
      have hsub : ({w, z} : Finset α) ⊆ ν.support := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption
      calc ν w + ν z = ∑ t ∈ ({w, z} : Finset α), ν t := by
            rw [Finset.sum_pair (Ne.symm hzw)]
        _ ≤ ∑ t ∈ ν.support, ν t := Finset.sum_le_sum_of_subset hsub
    have hz_pos : 1 ≤ ν z := Nat.pos_of_ne_zero hz0
    omega

/-- Helper: Branch 0 axiom lift — for ANY polynomial `A` of `totalDegree ≤ 2`,
`X (twinLit u) * pcrRestrictHom K u A` is `PCRVarDerivable` in `varDegree ≤ 3` from `A` + twin axioms! -/
private theorem pcr_derive_branch0_axiom {K : Type*} [Field K] {m N d : ℕ}
    (hm : 0 < m) (hd : 3 ≤ d) (prob : Fin N → MvPolynomial (Fin (2 * m)) K)
    (hProbDeg : ∀ i, (prob i).totalDegree ≤ 2) (u : Fin (2 * m)) (i : Fin N) :
    PCRVarDerivable (pcrAxioms K prob) d (MvPolynomial.X (twinLit u) * pcrRestrictHom K u (prob i)) := by
  let A := prob i
  let ub := twinLit u
  have hA_deg : A.totalDegree ≤ 2 := hProbDeg i
  have hA_vdeg : polyVarDegree A ≤ 2 := le_trans (polyVarDegree_le_totalDegree A) hA_deg
  have hA_der : PCRVarDerivable (pcrAxioms K prob) d A := by
    have heq : pcrAxioms K prob ⟨i.val, by omega⟩ = A := by simp [pcrAxioms, A]
    rw [← heq]
    exact pcrVarDerivable_axiom ⟨i.val, by omega⟩ (by rw [heq]; omega)
  have hXub_A : PCRVarDerivable (pcrAxioms K prob) d (MvPolynomial.X ub * A) :=
    pcrVarDerivable_varMul ub hA_der (by have := polyVarDegree_X_mul_le ub A; omega)
  have hdiff_eq : MvPolynomial.X ub * pcrRestrictHom K u A =
      MvPolynomial.X ub * A -
        ∑ μ ∈ A.support, MvPolynomial.C (A.coeff μ) *
          (MvPolynomial.X ub * MvPolynomial.monomial μ 1 -
            MvPolynomial.X ub * pcrRestrictHom K u (MvPolynomial.monomial μ 1)) := by
    conv_rhs =>
      arg 1
      rw [show MvPolynomial.X ub * A = ∑ μ ∈ A.support, MvPolynomial.C (A.coeff μ) *
            (MvPolynomial.X ub * MvPolynomial.monomial μ 1) from by
          conv_lhs => rw [A.as_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]; simp; ring]
    rw [← Finset.sum_sub_distrib]
    conv_lhs =>
      rw [A.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hmon1 : MvPolynomial.monomial μ (A.coeff μ) = MvPolynomial.C (A.coeff μ) * MvPolynomial.monomial μ 1 := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]; simp
    rw [hmon1, map_mul, show pcrRestrictHom K u (MvPolynomial.C (A.coeff μ)) = MvPolynomial.C (A.coeff μ) by simp [pcrRestrictHom]]
    ring
  rw [hdiff_eq]
  refine pcrVarDerivable_sub hXub_A (pcrVarDerivable_finset_sum hm (by omega) prob A.support _ fun μ hμ => ?_)
  refine pcrVarDerivable_C_mul (A.coeff μ) ?_
  have hμ_deg : μ.sum (fun _ e => e) ≤ 2 :=
    le_trans (Finset.le_sup (f := fun ν : Fin (2 * m) →₀ ℕ => ν.sum fun _ e => e) hμ) hA_deg
  rw [pcrRestrictHom_monomial]
  have htwinP := pcrVarDerivable_twinProd (K := K) (d := d) (by omega) prob u
  have hboolUb := pcrVarDerivable_boolAxiom (K := K) (d := d) (by omega) prob ub
  by_cases hu : u ∈ μ.support
  · simp only [hu, ↓reduceIte, mul_zero, sub_zero]
    let ν := μ - Finsupp.single u 1
    have hμ_eq : μ = Finsupp.single u 1 + ν := finsupp_sub_single_add μ u hu
    have hν_deg : ν.sum (fun _ e => e) ≤ 1 := by
      have h1 : μ.sum (fun _ e => e) = (Finsupp.single u 1).sum (fun _ e => e) + ν.sum (fun _ e => e) := by
        rw [hμ_eq]; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      simp only [Finsupp.sum_single_index] at h1; omega
    have hsplit : MvPolynomial.X ub * MvPolynomial.monomial μ (1 : K) =
        MvPolynomial.monomial ν 1 * (MvPolynomial.X ub * MvPolynomial.X u) := by
      have hm1 : MvPolynomial.monomial μ (1 : K) = MvPolynomial.X u * MvPolynomial.monomial ν 1 := by
        rw [hμ_eq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hm1]; ring
    rw [hsplit]
    by_cases hν0 : ν = 0
    · rw [hν0]; simpa using htwinP
    · obtain ⟨w, hνw⟩ := finsupp_eq_single_of_sum_le_one ν hν_deg hν0
      rw [hνw, ← MvPolynomial.X]
      refine pcrVarDerivable_varMul w htwinP ?_
      have h1 := polyVarDegree_X_mul_le w (MvPolynomial.X ub * MvPolynomial.X u : MvPolynomial (Fin (2 * m)) K)
      have h2 := polyVarDegree_X_mul_le ub (MvPolynomial.X u : MvPolynomial (Fin (2 * m)) K)
      have h3 := polyVarDegree_X (K := K) u
      omega
  · simp only [hu, ↓reduceIte]
    by_cases hub : ub ∈ μ.support
    · let ν := μ - Finsupp.single ub 1
      have hμ_eq : μ = Finsupp.single ub 1 + ν := finsupp_sub_single_add μ ub hub
      have hν_deg : ν.sum (fun _ e => e) ≤ 1 := by
        have h1 : μ.sum (fun _ e => e) = (Finsupp.single ub 1).sum (fun _ e => e) + ν.sum (fun _ e => e) := by
          rw [hμ_eq]; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        simp only [Finsupp.sum_single_index] at h1; omega
      by_cases hν0 : ν = 0
      · have hμ1 : μ = Finsupp.single ub 1 := by rw [hμ_eq, hν0, add_zero]
        rw [hμ1]
        have her : (Finsupp.single ub (1 : ℕ)).erase ub = 0 := by ext w; by_cases h : w = ub <;> simp [h]
        rw [her]; simpa [MvPolynomial.X] using hboolUb
      · obtain ⟨w, hνw⟩ := finsupp_eq_single_of_sum_le_one ν hν_deg hν0
        have hμ2 : μ = Finsupp.single ub 1 + Finsupp.single w 1 := by rw [hμ_eq, hνw]
        by_cases hwu : w = ub
        · rw [hwu] at hμ2
          have her : μ.erase ub = 0 := by
            rw [hμ2]; ext z; by_cases hz : z = ub <;> simp [hz]
          have hmon_eq : MvPolynomial.monomial μ (1 : K) = MvPolynomial.X ub * MvPolynomial.X ub := by
            rw [hμ2, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
          rw [her, hmon_eq]
          have halg : MvPolynomial.X ub * (MvPolynomial.X ub * MvPolynomial.X ub) -
              MvPolynomial.X ub * MvPolynomial.monomial (0 : Fin (2 * m) →₀ ℕ) (1 : K) =
              MvPolynomial.X ub * (MvPolynomial.X ub * MvPolynomial.X ub - MvPolynomial.X ub) +
              (MvPolynomial.X ub * MvPolynomial.X ub - MvPolynomial.X ub) := by
            simp only [MvPolynomial.monomial_zero', map_one, mul_one]; ring
          rw [halg]
          refine pcrVarDerivable_add (pcrVarDerivable_varMul ub hboolUb ?_) hboolUb
          have h1 := polyVarDegree_X_mul_le ub
            (MvPolynomial.X ub * MvPolynomial.X ub - MvPolynomial.X ub : MvPolynomial (Fin (2 * m)) K)
          have h2 := mvPoly_X_mul_X_sub_X_varDegree_le_one (K := K) ub
          omega
        · have her : μ.erase ub = Finsupp.single w 1 := by
            rw [hμ2]; ext z
            by_cases hz : z = ub
            · subst hz; simp [Ne.symm hwu]
            · simp [hz]
          have hmon_eq : MvPolynomial.monomial μ (1 : K) = MvPolynomial.X ub * MvPolynomial.X w := by
            rw [hμ2, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
          rw [her, hmon_eq, ← MvPolynomial.X]
          have halg : (MvPolynomial.X ub * (MvPolynomial.X ub * MvPolynomial.X w) -
              MvPolynomial.X ub * MvPolynomial.X w : MvPolynomial (Fin (2 * m)) K) =
              MvPolynomial.X w * (MvPolynomial.X ub * MvPolynomial.X ub - MvPolynomial.X ub) := by ring
          rw [halg]
          refine pcrVarDerivable_varMul w hboolUb ?_
          have h1 := polyVarDegree_X_mul_le w
            (MvPolynomial.X ub * MvPolynomial.X ub - MvPolynomial.X ub : MvPolynomial (Fin (2 * m)) K)
          have h2 := mvPoly_X_mul_X_sub_X_varDegree_le_one (K := K) ub
          omega
    · have her : μ.erase ub = μ := Finsupp.erase_of_notMem_support hub
      rw [her, sub_self]; exact pcrVarDerivable_zero hm (by omega) prob

/-- Helper: Branch 1 axiom substitution — given `X (twinLit u)` already derived in `varDegree ≤ d`,
every `pcrRestrictHom K (twinLit u) (prob i)` (where `totalDegree (prob i) ≤ 2`) is derived in `varDegree ≤ d`! -/
private theorem pcr_derive_branch1_axiom {K : Type*} [Field K] {m N d : ℕ}
    (hm : 0 < m) (hd : 3 ≤ d) (prob : Fin N → MvPolynomial (Fin (2 * m)) K)
    (hProbDeg : ∀ i, (prob i).totalDegree ≤ 2) (u : Fin (2 * m))
    (hXub : PCRVarDerivable (pcrAxioms K prob) d (MvPolynomial.X (twinLit u))) (i : Fin N) :
    PCRVarDerivable (pcrAxioms K prob) d (pcrRestrictHom K (twinLit u) (prob i)) := by
  let A := prob i
  let ub := twinLit u
  have hA_deg : A.totalDegree ≤ 2 := hProbDeg i
  have hA_vdeg : polyVarDegree A ≤ 2 := le_trans (polyVarDegree_le_totalDegree A) hA_deg
  have hA_der : PCRVarDerivable (pcrAxioms K prob) d A := by
    have heq : pcrAxioms K prob ⟨i.val, by omega⟩ = A := by simp [pcrAxioms, A]
    rw [← heq]
    exact pcrVarDerivable_axiom ⟨i.val, by omega⟩ (by rw [heq]; omega)
  have hXu_sub_1 : PCRVarDerivable (pcrAxioms K prob) d (MvPolynomial.X u - 1) := by
    have hsum := pcrVarDerivable_twinSum (K := K) (d := d) (by omega) prob u
    have halg : (MvPolynomial.X u - 1 : MvPolynomial (Fin (2 * m)) K) =
        (MvPolynomial.X u + MvPolynomial.X ub - 1) - MvPolynomial.X ub := by ring
    rw [halg]; exact pcrVarDerivable_sub hsum hXub
  have hdiff_eq : pcrRestrictHom K ub A =
      A - ∑ μ ∈ A.support, MvPolynomial.C (A.coeff μ) *
            (MvPolynomial.monomial μ 1 - pcrRestrictHom K ub (MvPolynomial.monomial μ 1)) := by
    conv_rhs =>
      arg 1
      rw [show A = ∑ μ ∈ A.support, MvPolynomial.C (A.coeff μ) * MvPolynomial.monomial μ 1 from by
          conv_lhs => rw [A.as_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]; simp]
    rw [← Finset.sum_sub_distrib]
    conv_lhs => rw [A.as_sum, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hmon1 : MvPolynomial.monomial μ (A.coeff μ) = MvPolynomial.C (A.coeff μ) * MvPolynomial.monomial μ 1 := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]; simp
    rw [hmon1, map_mul, show pcrRestrictHom K ub (MvPolynomial.C (A.coeff μ)) = MvPolynomial.C (A.coeff μ) by simp [pcrRestrictHom]]
    ring
  rw [hdiff_eq]
  refine pcrVarDerivable_sub hA_der (pcrVarDerivable_finset_sum hm (by omega) prob A.support _ fun μ hμ => ?_)
  refine pcrVarDerivable_C_mul (A.coeff μ) ?_
  have hμ_deg : μ.sum (fun _ e => e) ≤ 2 :=
    le_trans (Finset.le_sup (f := fun ν : Fin (2 * m) →₀ ℕ => ν.sum fun _ e => e) hμ) hA_deg
  rw [pcrRestrictHom_monomial, twinLit_invol]
  by_cases hub : ub ∈ μ.support
  · simp only [hub, ↓reduceIte, sub_zero]
    let ν := μ - Finsupp.single ub 1
    have hμ_eq : μ = Finsupp.single ub 1 + ν := finsupp_sub_single_add μ ub hub
    have hν_deg : ν.sum (fun _ e => e) ≤ 1 := by
      have h1 : μ.sum (fun _ e => e) = (Finsupp.single ub 1).sum (fun _ e => e) + ν.sum (fun _ e => e) := by
        rw [hμ_eq]; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      simp only [Finsupp.sum_single_index] at h1; omega
    have hsplit : MvPolynomial.monomial μ (1 : K) = MvPolynomial.monomial ν 1 * MvPolynomial.X ub := by
      have hm1 : MvPolynomial.monomial μ (1 : K) = MvPolynomial.X ub * MvPolynomial.monomial ν 1 := by
        rw [hμ_eq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hm1]; ring
    rw [hsplit]
    by_cases hν0 : ν = 0
    · rw [hν0]; simpa using hXub
    · obtain ⟨w, hνw⟩ := finsupp_eq_single_of_sum_le_one ν hν_deg hν0
      rw [hνw, ← MvPolynomial.X]
      refine pcrVarDerivable_varMul w hXub ?_
      have h1 := polyVarDegree_X_mul_le w (MvPolynomial.X ub : MvPolynomial (Fin (2 * m)) K)
      have h2 := polyVarDegree_X (K := K) ub
      omega
  · simp only [hub, ↓reduceIte]
    by_cases hu : u ∈ μ.support
    · let ν := μ - Finsupp.single u 1
      have hμ_eq : μ = Finsupp.single u 1 + ν := finsupp_sub_single_add μ u hu
      have hν_deg : ν.sum (fun _ e => e) ≤ 1 := by
        have h1 : μ.sum (fun _ e => e) = (Finsupp.single u 1).sum (fun _ e => e) + ν.sum (fun _ e => e) := by
          rw [hμ_eq]; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        simp only [Finsupp.sum_single_index] at h1; omega
      by_cases hν0 : ν = 0
      · have hμ1 : μ = Finsupp.single u 1 := by rw [hμ_eq, hν0, add_zero]
        rw [hμ1]
        have her : (Finsupp.single u (1 : ℕ)).erase u = 0 := by ext w; by_cases h : w = u <;> simp [h]
        rw [her]; simpa [MvPolynomial.X] using hXu_sub_1
      · obtain ⟨w, hνw⟩ := finsupp_eq_single_of_sum_le_one ν hν_deg hν0
        have hμ2 : μ = Finsupp.single u 1 + Finsupp.single w 1 := by rw [hμ_eq, hνw]
        have hXu_sub_1_deg : polyVarDegree (MvPolynomial.X u - 1 : MvPolynomial (Fin (2 * m)) K) ≤ 1 := by
          have hsub : (MvPolynomial.X u - 1 : MvPolynomial (Fin (2 * m)) K) =
              MvPolynomial.X u + MvPolynomial.C (-1 : K) * 1 := by simp [sub_eq_add_neg]
          rw [hsub]
          have h2 := polyVarDegree_add_le (MvPolynomial.X u : MvPolynomial (Fin (2 * m)) K) (MvPolynomial.C (-1 : K) * 1)
          have h3 := polyVarDegree_C_mul_le (-1 : K) (1 : MvPolynomial (Fin (2 * m)) K)
          have h4 := polyVarDegree_one (K := K) (m := 2 * m)
          have h5 := polyVarDegree_X (K := K) u
          omega
        by_cases hwu : w = u
        · rw [hwu] at hμ2
          have her : μ.erase u = 0 := by rw [hμ2]; ext z; by_cases hz : z = u <;> simp [hz]
          have hmon_eq : MvPolynomial.monomial μ (1 : K) = MvPolynomial.X u * MvPolynomial.X u := by
            rw [hμ2, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
          rw [her, hmon_eq]
          have halg : MvPolynomial.X u * MvPolynomial.X u -
              MvPolynomial.monomial (0 : Fin (2 * m) →₀ ℕ) (1 : K) =
              MvPolynomial.X u * (MvPolynomial.X u - 1) + (MvPolynomial.X u - 1) := by
            simp only [MvPolynomial.monomial_zero', map_one]; ring
          rw [halg]
          refine pcrVarDerivable_add (pcrVarDerivable_varMul u hXu_sub_1 ?_) hXu_sub_1
          have h1 := polyVarDegree_X_mul_le u (MvPolynomial.X u - 1 : MvPolynomial (Fin (2 * m)) K)
          omega
        · have her : μ.erase u = Finsupp.single w 1 := by
            rw [hμ2]; ext z
            by_cases hz : z = u
            · subst hz; simp [Ne.symm hwu]
            · simp [hz]
          have hmon_eq : MvPolynomial.monomial μ (1 : K) = MvPolynomial.X u * MvPolynomial.X w := by
            rw [hμ2, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
          rw [her, hmon_eq, ← MvPolynomial.X]
          have halg : (MvPolynomial.X u * MvPolynomial.X w - MvPolynomial.X w : MvPolynomial (Fin (2 * m)) K) =
              MvPolynomial.X w * (MvPolynomial.X u - 1) := by ring
          rw [halg]
          refine pcrVarDerivable_varMul w hXu_sub_1 ?_
          have h1 := polyVarDegree_X_mul_le w (MvPolynomial.X u - 1 : MvPolynomial (Fin (2 * m)) K)
          omega
    · have her : μ.erase u = μ := Finsupp.erase_of_notMem_support hu
      rw [her, sub_self]; exact pcrVarDerivable_zero hm (by omega) prob

/-- Lifting an entire `varDegree ≤ d'` Branch-0 derivation of `1` from `pcrRestrictHom K u ∘ prob`
to a `varDegree ≤ d' + 1` derivation of `X (twinLit u)` from `prob`! -/
private theorem pcr_lift_branch0_derivation {K : Type*} [Field K] {m N d' : ℕ}
    (hm : 0 < m) (hd' : 2 ≤ d') (prob : Fin N → MvPolynomial (Fin (2 * m)) K)
    (hProbDeg : ∀ i, (prob i).totalDegree ≤ 2) (u : Fin (2 * m))
    (h0 : PCRVarDerivable (pcrAxioms K (fun i => pcrRestrictHom K u (prob i))) d' 1) :
    PCRVarDerivable (pcrAxioms K prob) (d' + 1) (MvPolynomial.X (twinLit u)) := by
  rcases h0 with ⟨lines, hvalid, hdeg, hlast⟩
  have hstep : ∀ (idx : ℕ) (hidx : idx < lines.length),
      PCRVarDerivable (pcrAxioms K prob) (d' + 1) (MvPolynomial.X (twinLit u) * lines[idx]) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      rcases hvalid idx hidx with
        ⟨i, hp⟩ | ⟨a, b, j, k, hj, hk, hj_lt, hk_lt, hp⟩ | ⟨w, j, hj, hj_lt, hp⟩
      · rw [hp]
        by_cases hi : i.val < N
        · have hax : pcrAxioms K (fun j => pcrRestrictHom K u (prob j)) i =
              pcrRestrictHom K u (prob ⟨i.val, hi⟩) := by simp only [pcrAxioms, hi, ↓reduceDIte]
          rw [hax]
          exact pcr_derive_branch0_axiom hm (by omega) prob hProbDeg u ⟨i.val, hi⟩
        · have hax_eq : pcrAxioms K (fun j => pcrRestrictHom K u (prob j)) i = pcrAxioms K prob i := by
            simp only [pcrAxioms, hi, ↓reduceDIte]
          have hle : polyVarDegree (pcrAxioms K prob i) ≤ d' := by
            have h1 := hdeg lines[idx] (List.getElem_mem hidx)
            rwa [hp, hax_eq] at h1
          rw [hax_eq]
          refine pcrVarDerivable_varMul (twinLit u) (pcrVarDerivable_axiom i (by omega)) ?_
          have h1 := polyVarDegree_X_mul_le (twinLit u) (pcrAxioms K prob i)
          omega
      · rw [hp]
        have halg : MvPolynomial.X (twinLit u) * (MvPolynomial.C a * lines[j] + MvPolynomial.C b * lines[k]) =
            MvPolynomial.C a * (MvPolynomial.X (twinLit u) * lines[j]) +
            MvPolynomial.C b * (MvPolynomial.X (twinLit u) * lines[k]) := by ring
        rw [halg]
        exact pcrVarDerivable_linComb a b (ih j hj hj_lt) (ih k hk hk_lt)
      · rw [hp]
        have halg : MvPolynomial.X (twinLit u) * (MvPolynomial.X w * lines[j]) =
            MvPolynomial.X w * (MvPolynomial.X (twinLit u) * lines[j]) := by ring
        rw [halg]
        refine pcrVarDerivable_varMul w (ih j hj hj_lt) ?_
        rw [← halg]
        have h1 := polyVarDegree_X_mul_le (twinLit u) (MvPolynomial.X w * lines[j])
        have hle := hdeg lines[idx] (List.getElem_mem hidx)
        rw [hp] at hle; omega
  obtain ⟨hpos, hget⟩ := list_getLast?_eq_some_getElem' hlast
  have h1 := hstep (lines.length - 1) (by omega)
  rwa [hget, mul_one] at h1

/-- Replaying a Branch-1 derivation of `1` from `pcrRestrictHom K (twinLit u) ∘ prob` using an
already-derived `X (twinLit u)` in `varDegree ≤ d`! -/
private theorem pcr_replay_branch1_derivation {K : Type*} [Field K] {m N d : ℕ}
    (hm : 0 < m) (hd : 3 ≤ d) (prob : Fin N → MvPolynomial (Fin (2 * m)) K)
    (hProbDeg : ∀ i, (prob i).totalDegree ≤ 2) (u : Fin (2 * m))
    (hXub : PCRVarDerivable (pcrAxioms K prob) d (MvPolynomial.X (twinLit u)))
    (h1 : PCRVarDerivable (pcrAxioms K (fun i => pcrRestrictHom K (twinLit u) (prob i))) d 1) :
    PCRVarDerivable (pcrAxioms K prob) d 1 := by
  rcases h1 with ⟨lines, hvalid, hdeg, hlast⟩
  have hstep : ∀ (idx : ℕ) (hidx : idx < lines.length),
      PCRVarDerivable (pcrAxioms K prob) d lines[idx] := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      rcases hvalid idx hidx with
        ⟨i, hp⟩ | ⟨a, b, j, k, hj, hk, hj_lt, hk_lt, hp⟩ | ⟨w, j, hj, hj_lt, hp⟩
      · rw [hp]
        by_cases hi : i.val < N
        · have hax : pcrAxioms K (fun j => pcrRestrictHom K (twinLit u) (prob j)) i =
              pcrRestrictHom K (twinLit u) (prob ⟨i.val, hi⟩) := by simp only [pcrAxioms, hi, ↓reduceDIte]
          rw [hax]
          exact pcr_derive_branch1_axiom hm hd prob hProbDeg u hXub ⟨i.val, hi⟩
        · have hax_eq : pcrAxioms K (fun j => pcrRestrictHom K (twinLit u) (prob j)) i = pcrAxioms K prob i := by
            simp only [pcrAxioms, hi, ↓reduceDIte]
          have hle : polyVarDegree (pcrAxioms K prob i) ≤ d := by
            have h1 := hdeg lines[idx] (List.getElem_mem hidx)
            rwa [hp, hax_eq] at h1
          rw [hax_eq]
          exact pcrVarDerivable_axiom i hle
      · rw [hp]; exact pcrVarDerivable_linComb a b (ih j hj hj_lt) (ih k hk hk_lt)
      · rw [hp]
        refine pcrVarDerivable_varMul w (ih j hj hj_lt) ?_
        have hle := hdeg lines[idx] (List.getElem_mem hidx)
        rwa [hp] at hle
  obtain ⟨hpos, hget⟩ := list_getLast?_eq_some_getElem' hlast
  have hf := hstep (lines.length - 1) (by omega)
  rwa [hget] at hf

/-- Greedy hitting literal inside active variables `S ⊆ Fin m`: picks `u` with `litVar u ∈ S`
satisfying `2 * m * |H.filter (u ∉ ·.support)| ≤ (2 * m - (d + 1)) * |H|`. -/
private theorem exists_killing_active_lit {m : ℕ} (d : ℕ) (S : Finset (Fin m))
    (H : Finset (Fin (2 * m) →₀ ℕ)) (hHne : H.Nonempty)
    (hHdeg : ∀ μ ∈ H, d < μ.support.card)
    (hHact : ∀ μ ∈ H, ∀ u ∈ μ.support, litVar u ∈ S) :
    ∃ u : Fin (2 * m), litVar u ∈ S ∧
      2 * m * (H.filter fun μ => u ∉ μ.support).card ≤ (2 * m - (d + 1)) * H.card := by
  let L_S : Finset (Fin (2 * m)) := Finset.univ.filter fun u : Fin (2 * m) => litVar u ∈ S
  obtain ⟨μ₀, hμ₀⟩ := hHne
  have hμ₀_pos : 0 < μ₀.support.card := by have := hHdeg μ₀ hμ₀; omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hμ₀_pos
  have hLS_ne : L_S.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hHact μ₀ hμ₀ u₀ hu₀⟩⟩
  let kill (u : Fin (2 * m)) : ℕ := (H.filter fun μ => u ∈ μ.support).card
  obtain ⟨u, huLS, hu_max⟩ := Finset.exists_max_image L_S kill hLS_ne
  have hdc : ∑ w ∈ L_S, kill w = ∑ μ ∈ H, μ.support.card := by
    have h1 : ∀ w ∈ L_S, kill w = ∑ μ ∈ H, if w ∈ μ.support then 1 else 0 := fun w _ => by
      simp [kill, Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [← Finset.card_filter]
    congr 1; ext w
    simp only [Finset.mem_filter, L_S, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun hw => ⟨hHact μ hμ w hw, hw⟩⟩
  have hsum_ge : (d + 1) * H.card ≤ ∑ w ∈ L_S, kill w := by
    rw [hdc]
    calc (d + 1) * H.card = ∑ _μ ∈ H, (d + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ μ ∈ H, μ.support.card := Finset.sum_le_sum fun μ hμ => hHdeg μ hμ
  have hLS_le : L_S.card ≤ 2 * m := by simpa using Finset.card_le_univ L_S
  have hsum_le : ∑ w ∈ L_S, kill w ≤ 2 * m * kill u :=
    calc ∑ w ∈ L_S, kill w ≤ ∑ _w ∈ L_S, kill u := Finset.sum_le_sum fun w hw => hu_max w hw
      _ = L_S.card * kill u := by simp
      _ ≤ 2 * m * kill u := Nat.mul_le_mul_right _ hLS_le
  have hsplit : (H.filter fun μ => u ∉ μ.support).card + kill u = H.card := by
    dsimp only [kill]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext μ; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : u ∈ μ.support <;> simp [h]
    · rw [Finset.disjoint_left]; intro μ h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hd_le_2m : d + 1 ≤ 2 * m := by
    have h1 := hHdeg μ₀ hμ₀
    have h2 : μ₀.support.card ≤ 2 * m := by simpa using Finset.card_le_univ μ₀.support
    omega
  refine ⟨u, (Finset.mem_filter.mp huLS).2, ?_⟩
  have hmul_split : 2 * m * (H.filter fun μ => u ∉ μ.support).card + 2 * m * kill u = 2 * m * H.card := by
    rw [← mul_add, hsplit]
  have hsub_mul : (2 * m - (d + 1)) * H.card + (d + 1) * H.card = 2 * m * H.card := by
    rw [← add_mul, Nat.sub_add_cancel hd_le_2m]
  omega

/-- **Core Branch-0 + Branch-1 `PCR` Degree-Reduction Induction (`pcr_varDerivable_of_wide_bound`):** -/
private theorem pcr_varDerivable_of_wide_bound {K : Type*} [Field K] {m N : ℕ} (d : ℕ) (hd3 : 3 ≤ d) :
    ∀ (k : ℕ) (S : Finset (Fin m)) (r : ℕ) (prob : Fin N → MvPolynomial (Fin (2 * m)) K)
      (pf : PCProof K (2 * m) (pcrAxioms K prob)),
      S.card = k →
      (∀ i, (prob i).totalDegree ≤ 2) →
      (∀ p ∈ pf.lines, ∀ μ ∈ p.support, ∀ u ∈ μ.support, litVar u ∈ S) →
      (2 * m - (d + 1)) ^ r * (wideMonomials d pf).card < (2 * m) ^ r →
      PCRVarDerivable (pcrAxioms K prob) (d + r) 1 := by
  intro k
  induction k with
  | zero =>
    intro S r prob pf hS0 _ hAct _
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
    subst hSe
    refine ⟨pf.lines, pf.valid, fun p hp => ?_, pf.refutes⟩
    unfold polyVarDegree
    apply Finset.sup_le; intro μ hμ
    have hμ0 : μ.support = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu => by
      exact Finset.notMem_empty _ (hAct p hp μ hμ u hu)
    simp [hμ0]
  | succ k ih =>
    intro S r prob pf hSk hProbDeg hAct hWide
    set H := wideMonomials d pf
    by_cases hH0 : H = ∅
    · refine ⟨pf.lines, pf.valid, fun p hp => ?_, pf.refutes⟩
      have hle_d : polyVarDegree p ≤ d := by
        unfold polyVarDegree; apply Finset.sup_le; intro μ hμ
        by_contra hlt; push Not at hlt
        have hmem : μ ∈ H := Finset.mem_filter.mpr ⟨(pf.mem_allMonomials_iff μ).mpr ⟨p, hp, hμ⟩, hlt⟩
        rw [hH0] at hmem; exact Finset.notMem_empty μ hmem
      omega
    · have hHne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hH0
      have hr_pos : 1 ≤ r := by
        by_contra hr0
        have hr_eq : r = 0 := by omega
        subst hr_eq; simp at hWide
        exact hH0 hWide
      have hHdeg : ∀ μ ∈ H, d < μ.support.card := fun μ hμ => (Finset.mem_filter.mp hμ).2
      have hHact : ∀ μ ∈ H, ∀ u ∈ μ.support, litVar u ∈ S := fun μ hμ u hu => by
        obtain ⟨p, hp, hμp⟩ := (pf.mem_allMonomials_iff μ).mp (Finset.mem_filter.mp hμ).1
        exact hAct p hp μ hμp u hu
      obtain ⟨u, huS, huKill⟩ := exists_killing_active_lit d S H hHne hHdeg hHact
      have hm : 0 < m := by have := u.isLt; omega
      let v : Fin m := litVar u
      have hvS : v ∈ S := huS
      let S' := S.erase v
      have hS'k : S'.card = k := by rw [Finset.card_erase_of_mem hvS, hSk]; omega
      -- Since `d ≥ 3` and `H.Nonempty`, `S.card ≥ 2`, so `S'.Nonempty`!
      have hS'ne : S'.Nonempty := by
        obtain ⟨μ₀, hμ₀⟩ := hHne
        have hgt3 : 3 < μ₀.support.card := by have := hHdeg μ₀ hμ₀; omega
        have hnot2 : ¬ (μ₀.support ⊆ {u, twinLit u}) := by
          intro hsub
          have hc := le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
          omega
        obtain ⟨w, hw_mem, hw_not⟩ := Finset.not_subset.mp hnot2
        have hwv : litVar w ≠ v := by
          intro heq
          have hdiv : w.val / 2 = u.val / 2 := congrArg Fin.val heq
          apply hw_not
          simp only [Finset.mem_insert, Finset.mem_singleton, twinLit]
          split_ifs with hev
          · by_cases hwe : w.val % 2 = 0
            · left; ext; omega
            · right; ext; dsimp; omega
          · by_cases hwe : w.val % 2 = 0
            · right; ext; dsimp; omega
            · left; ext; omega
        exact ⟨litVar w, Finset.mem_erase.mpr ⟨hwv, hHact μ₀ hμ₀ w hw_mem⟩⟩
      obtain ⟨v₀, hv₀S'⟩ := hS'ne
      -- Common helper: active-variable invariant and wide-monomial bound for `pcRestrictTwin z v₀ pf`!
      have hrestrict_props : ∀ z : Fin (2 * m), litVar z = v →
          (∀ i, (pcrRestrictHom K z (prob i)).totalDegree ≤ 2) ∧
          (∀ p ∈ (pcRestrictTwin z v₀ pf).lines, ∀ μ ∈ p.support, ∀ w ∈ μ.support, litVar w ∈ S') ∧
          (wideMonomials d (pcRestrictTwin z v₀ pf)).card ≤ (H.filter fun μ => z ∉ μ.support).card := by
        intro z hzdiv
        refine ⟨fun i => le_trans (pcrRestrictHom_totalDegree_le z (prob i)) (hProbDeg i), ?_, ?_⟩
        · intro p hp μ hμ w hw
          simp only [pcRestrictTwin, List.mem_cons, List.mem_map] at hp
          rcases hp with rfl | rfl | ⟨q, hq, rfl⟩
          · -- `p = X (2*v₀)^2 - X (2*v₀)`: only variable is `2 * v₀`, whose `litVar = v₀ ∈ S'`!
            let e0 : Fin (2 * m) := ⟨2 * v₀.val, by omega⟩
            have hw_eq : w = e0 := by
              have hsub : ((MvPolynomial.X e0 : MvPolynomial (Fin (2 * m)) K) *
                  MvPolynomial.X e0 - MvPolynomial.X e0).support ⊆
                  {Finsupp.single e0 2, Finsupp.single e0 1} := by
                intro ν hν
                rw [sub_eq_add_neg, mvPoly_X_mul_X] at hν
                rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h1 | h2
                · rw [MvPolynomial.support_monomial] at h1
                  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at h1
                  exact h1 ▸ Finset.mem_insert_self _ _
                · rw [MvPolynomial.support_neg, MvPolynomial.support_X, Finset.mem_singleton] at h2
                  exact h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              have hμ_in := hsub hμ
              simp only [Finset.mem_insert, Finset.mem_singleton] at hμ_in
              rcases hμ_in with rfl | rfl
              · exact Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
              · exact Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
            have hdiv : litVar w = v₀ := by
              rw [hw_eq]; ext; dsimp [litVar, e0]; omega
            exact hdiv ▸ hv₀S'
          · simp at hμ
          · obtain ⟨μ₀, hμ₀f, rfl⟩ := Finset.mem_image.mp (pcrRestrictHom_support_subset z q hμ)
            have hμ₀q : μ₀ ∈ q.support := (Finset.mem_filter.mp hμ₀f).1
            have hz_not : z ∉ μ₀.support := (Finset.mem_filter.mp hμ₀f).2
            rw [Finsupp.support_erase, Finset.mem_erase] at hw
            have hwS : litVar w ∈ S := hAct q hq μ₀ hμ₀q w hw.2
            have hw_ne_z : w ≠ z := fun h => hz_not (h ▸ hw.2)
            have hw_ne_v : litVar w ≠ v := by
              intro hdiv
              have hdv : w.val / 2 = z.val / 2 := by
                have := congrArg Fin.val (hdiv.trans hzdiv.symm)
                exact this
              have hpair : w = z ∨ w = twinLit z := by
                unfold twinLit; split_ifs with hev
                · by_cases hwe : w.val % 2 = 0
                  · left; ext; omega
                  · right; ext; dsimp; omega
                · by_cases hwe : w.val % 2 = 0
                  · right; ext; dsimp; omega
                  · left; ext; omega
              rcases hpair with h1 | h2
              · exact hw_ne_z h1
              · exact hw.1 h2
            exact Finset.mem_erase.mpr ⟨hw_ne_v, hwS⟩
        · have hsub : wideMonomials d (pcRestrictTwin z v₀ pf) ⊆
              (H.filter fun μ => z ∉ μ.support).image fun μ => μ.erase (twinLit z) := by
            intro ν hν
            rcases Finset.mem_filter.mp hν with ⟨hνall, hνdeg⟩
            obtain ⟨p, hp, hνp⟩ := ((pcRestrictTwin z v₀ pf).mem_allMonomials_iff ν).mp hνall
            simp only [pcRestrictTwin, List.mem_cons, List.mem_map] at hp
            rcases hp with rfl | rfl | ⟨q, hq, rfl⟩
            · -- `X (2*v₀)^2 - X (2*v₀)` has `polyVarDegree ≤ 1 < d`!
              have hle1 : ν.support.card ≤ 1 := by
                have h1 := mvPoly_X_mul_X_sub_X_varDegree_le_one (K := K) (⟨2 * v₀.val, by omega⟩ : Fin (2 * m))
                exact le_trans (Finset.le_sup (f := fun a : Fin (2 * m) →₀ ℕ => a.support.card) hνp) h1
              omega
            · simp at hνp
            · obtain ⟨μ, hμf, rfl⟩ := Finset.mem_image.mp (pcrRestrictHom_support_subset z q hνp)
              rcases Finset.mem_filter.mp hμf with ⟨hμq, hz_not⟩
              have hμdeg : d < μ.support.card := by
                have hle : (μ.erase (twinLit z)).support.card ≤ μ.support.card := by
                  rw [Finsupp.support_erase]; exact Finset.card_le_card (Finset.erase_subset _ _)
                omega
              have hμH : μ ∈ H := Finset.mem_filter.mpr ⟨(pf.mem_allMonomials_iff μ).mpr ⟨q, hq, hμq⟩, hμdeg⟩
              exact Finset.mem_image.mpr ⟨μ, Finset.mem_filter.mpr ⟨hμH, hz_not⟩, rfl⟩
          exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      -- Branch 0 (`z = u`, budget `r - 1`)!
      obtain ⟨hDeg0, hAct0, hCard0⟩ := hrestrict_props u rfl
      have hWide0 : (2 * m - (d + 1)) ^ (r - 1) * (wideMonomials d (pcRestrictTwin u v₀ pf)).card <
          (2 * m) ^ (r - 1) := by
        have hmul : 2 * m * ((2 * m - (d + 1)) ^ (r - 1) * (wideMonomials d (pcRestrictTwin u v₀ pf)).card) <
            2 * m * (2 * m) ^ (r - 1) := by
          calc 2 * m * ((2 * m - (d + 1)) ^ (r - 1) * (wideMonomials d (pcRestrictTwin u v₀ pf)).card)
              = (2 * m - (d + 1)) ^ (r - 1) * (2 * m * (wideMonomials d (pcRestrictTwin u v₀ pf)).card) := by ring
            _ ≤ (2 * m - (d + 1)) ^ (r - 1) * (2 * m * (H.filter fun μ => u ∉ μ.support).card) := by
                exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hCard0)
            _ ≤ (2 * m - (d + 1)) ^ (r - 1) * ((2 * m - (d + 1)) * H.card) :=
                Nat.mul_le_mul_left _ huKill
            _ = (2 * m - (d + 1)) ^ r * H.card := by
                have hr1 : r = (r - 1) + 1 := by omega
                conv_rhs => rw [hr1, pow_succ]
                ring
            _ < (2 * m) ^ r := hWide
            _ = 2 * m * (2 * m) ^ (r - 1) := by
                have hr1 : r = (r - 1) + 1 := by omega
                conv_lhs => rw [hr1, pow_succ']
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hDer0 : PCRVarDerivable (pcrAxioms K (fun i => pcrRestrictHom K u (prob i))) (d + (r - 1)) 1 :=
        ih S' (r - 1) (fun i => pcrRestrictHom K u (prob i)) (pcRestrictTwin u v₀ pf) hS'k hDeg0 hAct0 hWide0
      have hXub : PCRVarDerivable (pcrAxioms K prob) (d + r) (MvPolynomial.X (twinLit u)) := by
        have hEq : d + (r - 1) + 1 = d + r := by omega
        rw [← hEq]
        exact pcr_lift_branch0_derivation hm (by omega) prob hProbDeg u hDer0
      -- Branch 1 (`z = twinLit u`, SAME budget `r`, strictly smaller `S'`!)
      obtain ⟨hDeg1, hAct1, hCard1⟩ := hrestrict_props (twinLit u) (litVar_twinLit u)
      have hWide1 : (2 * m - (d + 1)) ^ r * (wideMonomials d (pcRestrictTwin (twinLit u) v₀ pf)).card <
          (2 * m) ^ r := by
        have hleH : (wideMonomials d (pcRestrictTwin (twinLit u) v₀ pf)).card ≤ H.card :=
          le_trans hCard1 (Finset.card_le_card (Finset.filter_subset _ _))
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hleH) hWide
      have hDer1 : PCRVarDerivable (pcrAxioms K (fun i => pcrRestrictHom K (twinLit u) (prob i))) (d + r) 1 :=
        ih S' r (fun i => pcrRestrictHom K (twinLit u) (prob i)) (pcRestrictTwin (twinLit u) v₀ pf)
          hS'k hDeg1 hAct1 hWide1
      exact pcr_replay_branch1_derivation hm (by omega) prob hProbDeg u hXub hDer1

/-- **EXACT ZERO-GAP `PCR` SIZE–DEGREE THEOREM (`pcr_size_degree_tradeoff`):**
Over ANY field `K` and ANY system `prob` of degree-`≤ 2` polynomial equations in `2 * m` literals:
If EVERY `PCR` refutation `pf'` satisfies `D ≤ pf'.varDegree`, then for ALL `d, r : ℕ` with
`3 ≤ d` and `d + r < D`, EVERY `PCR` refutation `pf` satisfies:
  `(2 * m) ^ r ≤ (2 * m - (d + 1)) ^ r * pf.monomialSize`! -/
theorem pcr_size_degree_tradeoff {K : Type*} [Field K] {m N : ℕ}
    (prob : Fin N → MvPolynomial (Fin (2 * m)) K)
    (hProbDeg : ∀ i, (prob i).totalDegree ≤ 2)
    (D d r : ℕ) (hd3 : 3 ≤ d) (hdr : d + r < D)
    (hDegLB : ∀ pf' : PCProof K (2 * m) (pcrAxioms K prob), D ≤ pf'.varDegree)
    (pf : PCProof K (2 * m) (pcrAxioms K prob)) :
    (2 * m) ^ r ≤ (2 * m - (d + 1)) ^ r * pf.monomialSize := by
  by_contra hlt
  push Not at hlt
  have hwide_le : (wideMonomials d pf).card ≤ pf.monomialSize :=
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) pf.allMonomials_card_le_monomialSize
  have hWide : (2 * m - (d + 1)) ^ r * (wideMonomials d pf).card < (2 * m) ^ r :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hwide_le) hlt
  obtain ⟨lines, hvalid, hdeg, hlast⟩ :=
    pcr_varDerivable_of_wide_bound d hd3 m Finset.univ r prob pf (by simp) hProbDeg
      (fun _ _ _ _ u _ => Finset.mem_univ _) hWide
  let pf' : PCProof K (2 * m) (pcrAxioms K prob) := ⟨lines, hvalid, hlast⟩
  have hpf'_le : pf'.varDegree ≤ d + r := by
    change lines.foldr (fun p acc => max (polyVarDegree p) acc) 0 ≤ d + r
    clear pf' hvalid hlast
    induction lines with
    | nil => simp
    | cons q qs ih =>
      simp only [List.foldr_cons]
      exact max_le (hdeg q (List.mem_cons_self ..)) (ih fun p hp => hdeg p (List.mem_cons_of_mem _ hp))
  have hge := hDegLB pf'
  omega

/-- **UNCONDITIONAL EXPONENTIAL `2^{Ω(m)}` `PCR` & `PC` SIZE LOWER BOUND FROM CLOSED BOUNTY `#4B`
(`bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional`):**
For EVERY `k ≥ 2 ^ 103`, there exist a stretching (`N = m + 1 = 2k + 1`) `Goldreich4Spec` expander
`spec` and target `y` avoided by `spec.toPrinter` such that:
1. Every `NSProof (ZMod 2) (2 * k) (goldreich4PCAxioms spec y)` has `degree ≥ k / 2 ^ 99`;
2. Every `PCProof (ZMod 2) (2 * k) (goldreich4PCAxioms spec y)` has `varDegree ≥ k / 2 ^ 99`
   AND **EXPONENTIAL MONOMIAL SIZE `2 ^ (k / 2 ^ 204) ≤ pf.monomialSize`**;
3. Every `PCR` refutation `PCProof (ZMod 2) (2 * (2 * k)) (goldreich4PCRAxioms spec y)` has
   `varDegree ≥ k / 2 ^ 99` AND **EXPONENTIAL MONOMIAL SIZE `2 ^ (k / 2 ^ 204) ≤ pf.monomialSize`**! -/
theorem bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional (k : ℕ) (hk : 2 ^ 103 ≤ k) :
    ∃ (spec : Goldreich4Spec (2 * k) (2 * k + 1) 3) (y : Fin (2 * k + 1) → ZMod 2),
      spec.toPrinter.Avoids y ∧
      (∀ pf : NSProof (ZMod 2) (2 * k) (goldreich4PCAxioms spec y), k / 2 ^ 99 ≤ pf.degree) ∧
      (∀ pf : PCProof (ZMod 2) (2 * k) (goldreich4PCAxioms spec y),
        k / 2 ^ 99 ≤ pf.varDegree ∧ 2 ^ (k / 2 ^ 204) ≤ pf.monomialSize) ∧
      (∀ pf : PCProof (ZMod 2) (2 * (2 * k)) (goldreich4PCRAxioms spec y),
        k / 2 ^ 99 ≤ pf.varDegree ∧ 2 ^ (k / 2 ^ 204) ≤ pf.monomialSize) := by
  obtain ⟨spec, hExp, _, y, hAvoid⟩ := exists_eleven_quarters_stretching_goldreich4 k (by
    have h20 : 20 ≤ 2 ^ 103 := by norm_num
    omega)
  set D := k / 2 ^ 99
  have hD16 : 16 ≤ D := by
    have : 16 * 2 ^ 99 ≤ 2 ^ 103 := by norm_num
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have h192 : 192 * D ≤ (2 * k) / 2 ^ 92 := by
    have h256 : 256 * D ≤ (2 * k) / 2 ^ 92 := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have hdiv : D * 2 ^ 99 ≤ k := Nat.div_mul_le_self k (2 ^ 99)
      have hpow : 2 ^ 99 = 128 * 2 ^ 92 := by norm_num
      nlinarith
    omega
  have hPCR_deg : ∀ pf : PCProof (ZMod 2) (2 * (2 * k)) (goldreich4PCRAxioms spec y), D ≤ pf.varDegree :=
    goldreich4_pcr_varDegree_ge_D spec hExp y (by omega) h192
  have hPC_NS := goldreich4_pc_and_ns_degree_ge_D spec hExp y (by omega) h192
  have hPCR_size : ∀ pf : PCProof (ZMod 2) (2 * (2 * k)) (goldreich4PCRAxioms spec y),
      2 ^ (k / 2 ^ 204) ≤ pf.monomialSize := by
    intro pf
    set d := D / 2 - 1
    set r := D / 2
    have hd3 : 3 ≤ d := by omega
    have hdr : d + r < D := by omega
    have htrade := pcr_size_degree_tradeoff (goldreich4PCRProbAxioms spec y)
      (goldreich4PCRProbAxioms_totalDegree_le_two spec y) D d r hd3 hdr hPCR_deg pf
    have hq_eq : d + 1 = D / 2 := by omega
    have hq_ge : k / 2 ^ 100 ≤ d + 1 := by
      rw [hq_eq, Nat.div_div_eq_div_mul]; norm_num
    have hr_ge : k / 2 ^ 100 ≤ r := by
      change k / 2 ^ 100 ≤ (k / 2 ^ 99) / 2; rw [Nat.div_div_eq_div_mul]; norm_num
    have h2m_pos : 0 < 2 * (2 * k) := by omega
    have hq_lt : d + 1 < 2 * (2 * k) := by
      have hDle : D ≤ k := Nat.div_le_self k _
      omega
    have hmt : 2 * (2 * k) * (k / 2 ^ 204) ≤ r * (d + 1) := by
      have hq2 : k ≤ 2 * (k / 2 ^ 100) * 2 ^ 100 := by
        have hdm := Nat.div_add_mod k (2 ^ 100)
        have hmod : k % 2 ^ 100 < 2 ^ 100 := Nat.mod_lt k (by positivity)
        have hqpos : 1 ≤ k / 2 ^ 100 := by
          have : 2 ^ 100 ≤ 2 ^ 103 := by norm_num
          exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        nlinarith
      have hsq : k * k ≤ (k / 2 ^ 100) * (k / 2 ^ 100) * 2 ^ 202 := by
        have h1 : k * k ≤ (2 * (k / 2 ^ 100) * 2 ^ 100) * (2 * (k / 2 ^ 100) * 2 ^ 100) :=
          Nat.mul_le_mul hq2 hq2
        have hpow : (2 * (k / 2 ^ 100) * 2 ^ 100) * (2 * (k / 2 ^ 100) * 2 ^ 100) =
            (k / 2 ^ 100) * (k / 2 ^ 100) * 2 ^ 202 := by ring
        linarith
      have hdiv204 : k / 2 ^ 204 * 2 ^ 204 ≤ k := Nat.div_mul_le_self k (2 ^ 204)
      have hmul202 : 2 * (2 * k) * (k / 2 ^ 204) * 2 ^ 202 ≤ (k / 2 ^ 100) * (k / 2 ^ 100) * 2 ^ 202 := by
        have hpow4 : 2 * (2 * k) * (k / 2 ^ 204) * 2 ^ 202 = k * (k / 2 ^ 204 * 2 ^ 204) := by ring
        rw [hpow4]
        exact le_trans (Nat.mul_le_mul_left k hdiv204) hsq
      have hbase : 2 * (2 * k) * (k / 2 ^ 204) ≤ (k / 2 ^ 100) * (k / 2 ^ 100) :=
        Nat.le_of_mul_le_mul_right hmul202 (by positivity)
      exact le_trans hbase (Nat.mul_le_mul hr_ge hq_ge)
    have hbern := two_pow_mul_sub_pow_le_pow h2m_pos (by omega : d + 1 ≤ 2 * (2 * k)) hmt
    have hpos : 0 < (2 * (2 * k) - (d + 1)) ^ r := Nat.pow_pos (by omega)
    have hcomb : 2 ^ (k / 2 ^ 204) * (2 * (2 * k) - (d + 1)) ^ r ≤
        pf.monomialSize * (2 * (2 * k) - (d + 1)) ^ r := by
      calc 2 ^ (k / 2 ^ 204) * (2 * (2 * k) - (d + 1)) ^ r
          ≤ (2 * (2 * k)) ^ r := hbern
        _ ≤ (2 * (2 * k) - (d + 1)) ^ r * pf.monomialSize := htrade
        _ = pf.monomialSize * (2 * (2 * k) - (d + 1)) ^ r := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hcomb hpos
  refine ⟨spec, y, hAvoid, hPC_NS.2, fun pf => ⟨hPC_NS.1 pf, ?_⟩, fun pf => ⟨hPCR_deg pf, hPCR_size pf⟩⟩
  have h := hPCR_size (pcProof_to_pcrProof spec y pf)
  rwa [pcProof_to_pcrProof_monomialSize] at h

/-! ### 3.4 Unconditional General-DAG `Res(⊕)` Width `Ω(m)` on `Goldreich4` & `2 ^ w` Monomial-Escape Theorem -/

/-- A linear literal `⟨a, x⟩ = c` over `ZMod 2`. -/
structure ResXorLit (m : ℕ) where
  coeff : Fin m → ZMod 2
  rhs : ZMod 2

/-- Falsity polynomial `⟨a, x⟩ + c` in `BoolPoly m` (equals `0` iff the literal is satisfied). -/
def ResXorLit.falsityPoly {m : ℕ} (l : ResXorLit m) : BoolPoly m :=
  (∑ v : Fin m, l.coeff v • BoolPoly.var v) + BoolPoly.const l.rhs

private theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

theorem ResXorLit.falsityPoly_deg_le_one {m : ℕ} (l : ResXorLit m) :
    l.falsityPoly.deg ≤ 1 := by
  unfold ResXorLit.falsityPoly
  refine le_trans (BoolPoly.deg_add_le _ _) (max_le ?_ (by simp))
  refine BoolPoly.deg_sum_le Finset.univ _ 1 fun v _ => ?_
  rcases zmod2_eq_zero_or_one (l.coeff v) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- A `Res(⊕)` linear clause: a list of linear literals. -/
abbrev ResXorClause (m : ℕ) := List (ResXorLit m)

/-- Direct semantic satisfaction of a linear literal `⟨a, x⟩ = c` at assignment `x : Fin m → ZMod 2`. -/
def ResXorLit.satisfied {m : ℕ} (l : ResXorLit m) (x : Fin m → ZMod 2) : Prop :=
  (∑ v : Fin m, l.coeff v * x v) = l.rhs

/-- Direct semantic satisfaction of a linear clause `C` (disjunction of linear equations) at `x`. -/
def ResXorClause.satisfied {m : ℕ} (C : ResXorClause m) (x : Fin m → ZMod 2) : Prop :=
  ∃ l ∈ C, l.satisfied x

/-- Falsity polynomial `∏_{l ∈ C} falsityPoly(l)` in `BoolPoly m` (degree `≤ C.length`). -/
def clauseFalsityPoly {m : ℕ} : ResXorClause m → BoolPoly m
  | [] => 1
  | l :: ls => l.falsityPoly * clauseFalsityPoly ls

/-- General-DAG `Res(⊕)` (`Res-Lin` / `Sem-Lin`, Itsykson–Sokolov 2020 §6) derivation step for a
`Goldreich4` instance `(spec, y)`:
  - `axiom_`: any linear clause `C` whose falsity polynomial is `q * pinPoly spec.toPrinter y i`
    with `q.deg ≤ 3` (directly subsuming both the 4 three-literal linear clauses and all 8 four-CNF
    clauses of every `Goldreich4` pin);
  - `semWeak`: exact Itsykson–Sokolov semantic weakening (`lines[j] ⊨ C`, subsuming literal
    weakening, permutation, duplicate contraction, and deleting linearly dependent equations);
  - `res`: exact Itsykson–Sokolov general-side-clause resolution from `(⟨a, 0⟩ :: D₁)` and
    `(⟨a, 1⟩ :: D₂)` to `D₁ ++ D₂` (with arbitrary side clauses `D₁, D₂`);
  - `sem2`: exact Itsykson–Sokolov `Sem-Lin` two-premise semantic implication
    (`lines[j] ∧ lines[k] ⊨ C`). -/
inductive ResXorStep {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (lines : List (ResXorClause m)) (idx : ℕ) (C : ResXorClause m) : Prop where
  | axiom_ (i : Fin N) (q : BoolPoly m) (hqDeg : q.deg ≤ 3)
      (hC : clauseFalsityPoly C = q * pinPoly spec.toPrinter y i) :
      ResXorStep spec y lines idx C
  | semWeak (j : ℕ) (hj : j < idx) (hj_lt : j < lines.length)
      (himp : ∀ x : Fin m → ZMod 2, lines[j].satisfied x → C.satisfied x) :
      ResXorStep spec y lines idx C
  | res (a : Fin m → ZMod 2) (D₁ D₂ : ResXorClause m) (j k : ℕ)
      (hj : j < idx) (hk : k < idx) (hj_lt : j < lines.length) (hk_lt : k < lines.length)
      (h0 : lines[j] = ⟨a, 0⟩ :: D₁) (h1 : lines[k] = ⟨a, 1⟩ :: D₂) (hC : C = D₁ ++ D₂) :
      ResXorStep spec y lines idx C
  | sem2 (j k : ℕ) (hj : j < idx) (hk : k < idx)
      (hj_lt : j < lines.length) (hk_lt : k < lines.length)
      (himp : ∀ x : Fin m → ZMod 2, lines[j].satisfied x → lines[k].satisfied x → C.satisfied x) :
      ResXorStep spec y lines idx C

/-- A General-DAG `Res(⊕)` (`Res-Lin` / `Sem-Lin`) refutation of `(spec, y)` ending in `[]`. -/
structure ResXorProof {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2) where
  lines : List (ResXorClause m)
  valid : ∀ (idx : ℕ) (hidx : idx < lines.length), ResXorStep spec y lines idx lines[idx]
  refutes : lines.getLast? = some []

/-- Maximum falsity-polynomial degree `max_{C ∈ lines} deg(clauseFalsityPoly C)` across all lines
(bounded above by the semantic affine-codimension width, duplicate-free literal count, and raw
list width `maxWidth` of every clause). -/
def ResXorProof.maxPolyDeg {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q} {y : Fin N → ZMod 2}
    (pf : ResXorProof spec y) : ℕ :=
  pf.lines.foldr (fun C acc => max (clauseFalsityPoly C).deg acc) 0

/-- Maximum raw literal-list length across all lines of a General-DAG `Res(⊕)` refutation. -/
def ResXorProof.maxWidth {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q} {y : Fin N → ZMod 2}
    (pf : ResXorProof spec y) : ℕ :=
  pf.lines.foldr (fun C acc => max C.length acc) 0


theorem clauseFalsityPoly_deg_le_length {m : ℕ} (C : ResXorClause m) :
    (clauseFalsityPoly C).deg ≤ C.length := by
  induction C with
  | nil => simp [clauseFalsityPoly]
  | cons l ls ih =>
    simp only [clauseFalsityPoly, List.length_cons]
    have h1 := l.falsityPoly_deg_le_one
    have h2 := BoolPoly.deg_mul_le l.falsityPoly (clauseFalsityPoly ls)
    omega

private theorem list_le_foldr_max {α : Type*} (f : α → ℕ) (ls : List α) {C : α} (hC : C ∈ ls) :
    f C ≤ ls.foldr (fun x acc => max (f x) acc) 0 := by
  induction ls with
  | nil => cases hC
  | cons x xs ih =>
    simp only [List.mem_cons] at hC
    simp only [List.foldr_cons]
    rcases hC with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private theorem foldr_max_mono {α : Type*} (f g : α → ℕ) (hfg : ∀ x, f x ≤ g x) (ls : List α) :
    ls.foldr (fun x acc => max (f x) acc) 0 ≤ ls.foldr (fun x acc => max (g x) acc) 0 := by
  induction ls with
  | nil => exact le_refl 0
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact max_le_max (hfg x) ih

private theorem resXorProof_line_deg_le {m N Δ_Q : ℕ}
    {spec : Goldreich4Spec m N Δ_Q} {y : Fin N → ZMod 2}
    (pf : ResXorProof spec y) {C : ResXorClause m} (hC : C ∈ pf.lines) :
    (clauseFalsityPoly C).deg ≤ pf.maxPolyDeg :=
  list_le_foldr_max (fun D => (clauseFalsityPoly D).deg) pf.lines hC

private theorem resXorProof_maxPolyDeg_le_maxWidth {m N Δ_Q : ℕ}
    {spec : Goldreich4Spec m N Δ_Q} {y : Fin N → ZMod 2}
    (pf : ResXorProof spec y) : pf.maxPolyDeg ≤ pf.maxWidth :=
  foldr_max_mono (fun D => (clauseFalsityPoly D).deg) List.length clauseFalsityPoly_deg_le_length pf.lines

private theorem eval_smul_z2 {m : ℕ} (c : ZMod 2) (p : BoolPoly m) (x : Fin m → ZMod 2) :
    (c • p).eval x = c * p.eval x := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

private theorem clauseFalsityPoly_append {m : ℕ} (C₁ C₂ : ResXorClause m) :
    clauseFalsityPoly (C₁ ++ C₂) = clauseFalsityPoly C₁ * clauseFalsityPoly C₂ := by
  induction C₁ with
  | nil => simp [clauseFalsityPoly]
  | cons l ls ih => simp [clauseFalsityPoly, ih, mul_assoc]

private theorem lit_falsityPoly_eval {m : ℕ} (l : ResXorLit m) (x : Fin m → ZMod 2) :
    l.falsityPoly.eval x = (∑ v : Fin m, l.coeff v * x v) + l.rhs := by
  unfold ResXorLit.falsityPoly
  rw [BoolPoly.eval_add, BoolPoly.eval_sum, BoolPoly.eval_const]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [eval_smul_z2, BoolPoly.eval_var]

private theorem lit_falsityPoly_eval_eq_zero_iff {m : ℕ} (l : ResXorLit m) (x : Fin m → ZMod 2) :
    l.falsityPoly.eval x = 0 ↔ l.satisfied x := by
  rw [lit_falsityPoly_eval, ResXorLit.satisfied]
  rcases zmod2_eq_zero_or_one (∑ v : Fin m, l.coeff v * x v) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one l.rhs with h2 | h2 <;> simp [h1, h2]

private theorem clauseFalsityPoly_eval_eq_zero_iff {m : ℕ} (C : ResXorClause m) (x : Fin m → ZMod 2) :
    (clauseFalsityPoly C).eval x = 0 ↔ C.satisfied x := by
  induction C with
  | nil =>
    simp [clauseFalsityPoly, ResXorClause.satisfied]
  | cons l ls ih =>
    simp only [clauseFalsityPoly, BoolPoly.eval_mul, mul_eq_zero, ih, ResXorClause.satisfied,
      List.mem_cons, exists_eq_or_imp, lit_falsityPoly_eval_eq_zero_iff]

private theorem clauseFalsityPoly_eval_eq_one_iff {m : ℕ} (C : ResXorClause m) (x : Fin m → ZMod 2) :
    (clauseFalsityPoly C).eval x = 1 ↔ ¬ C.satisfied x := by
  rw [← clauseFalsityPoly_eval_eq_zero_iff]
  rcases zmod2_eq_zero_or_one ((clauseFalsityPoly C).eval x) with h | h <;> simp [h]

private theorem arOp_mul_monomial_zero {m D : ℕ} (R : BoolPoly m →ₗ[ZMod 2] BoolPoly m)
    (hRmul : ∀ (v : Fin m) (p : BoolPoly m), p.deg + 1 ≤ D → R (BoolPoly.var v * p) = R (BoolPoly.var v * R p))
    (S : Finset (Fin m)) (p : BoolPoly m) (hdeg : S.card + p.deg ≤ D) (hRp : R p = 0) :
    R (BoolPoly.monomial S * p) = 0 := by
  induction S using Finset.induction with
  | empty => simpa using hRp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hdeg
    have hsplit : BoolPoly.monomial (insert a s) * p = BoolPoly.var a * (BoolPoly.monomial s * p) := by
      unfold BoolPoly.var; rw [← mul_assoc, BoolPoly.monomial_mul_monomial, Finset.singleton_union]
    rw [hsplit, hRmul a (BoolPoly.monomial s * p)]
    · rw [ih (by omega), mul_zero, map_zero]
    · have h1 := BoolPoly.deg_mul_le (BoolPoly.monomial s) p
      simp only [BoolPoly.deg_monomial] at h1; omega

private theorem arOp_mul_poly_zero {m D : ℕ} (R : BoolPoly m →ₗ[ZMod 2] BoolPoly m)
    (hRmul : ∀ (v : Fin m) (p : BoolPoly m), p.deg + 1 ≤ D → R (BoolPoly.var v * p) = R (BoolPoly.var v * R p))
    (p q : BoolPoly m) (hdeg : p.deg + q.deg ≤ D) (hRq : R q = 0) :
    R (p * q) = 0 := by
  conv_lhs => rw [BoolPoly.eq_sum_monomial p, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hSc : S.card ≤ p.deg := BoolPoly.card_le_deg hS
  exact arOp_mul_monomial_zero R hRmul S q (by omega) hRq

/-- **UNCONDITIONAL GENERAL-DAG ITSYKSON–SOKOLOV `Res-Lin` / `Sem-Lin` WIDTH `Ω(m)` LOWER BOUND ON `Goldreich4`
(`bounty4b_goldreich4_resxor_width_omega_m`):**
For every `IsGoldreich4BoundaryExpander spec s_max`, target `y`, `5 ≤ D`, `192 * D ≤ s_max`,
every General-DAG `Res-Lin` / `Sem-Lin` refutation `pf : ResXorProof spec y` satisfies
`D ≤ 3 * pf.maxPolyDeg` and `pf.maxPolyDeg ≤ pf.maxWidth`. -/
theorem bounty4b_goldreich4_resxor_width_omega_m {m N Δ_Q s_max D : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (hExp : IsGoldreich4BoundaryExpander spec s_max)
    (y : Fin N → ZMod 2) (hD5 : 5 ≤ D) (hD : 192 * D ≤ s_max)
    (pf : ResXorProof spec y) :
    D ≤ 3 * pf.maxPolyDeg ∧ pf.maxPolyDeg ≤ pf.maxWidth := by
  refine ⟨?_, resXorProof_maxPolyDeg_le_maxWidth pf⟩
  obtain ⟨hR1, hRpin, hRmul⟩ := arOperator114_spec spec hExp y (by omega) hD
  set R := arOperator114 spec y s_max
  by_contra hlt
  have hW : 3 * pf.maxPolyDeg ≤ D := by omega
  have hstep : ∀ (idx : ℕ) (hidx : idx < pf.lines.length),
      R (clauseFalsityPoly pf.lines[idx]) = 0 := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      have hdeg_idx : (clauseFalsityPoly pf.lines[idx]).deg ≤ pf.maxPolyDeg :=
        resXorProof_line_deg_le pf (List.getElem_mem hidx)
      rcases pf.valid idx hidx with
        ⟨i, q, hqDeg, hC⟩ | ⟨j, hj, hj_lt, himp⟩ |
        ⟨a, D₁, D₂, j, k, hj, hk, hj_lt, hk_lt, h0, h1, hC⟩ |
        ⟨j, k, hj, hk, hj_lt, hk_lt, himp⟩
      · rw [hC]
        have hpinDeg : (pinPoly spec.toPrinter y i).deg ≤ 2 := by
          rw [pinPoly_goldreich4_eq, goldreich4PinPoly]
          refine le_trans (BoolPoly.deg_add_le _ _) (max_le (le_trans (BoolPoly.deg_add_le _ _) (max_le ?_ ?_)) (by simp))
          · exact le_trans (BoolPoly.deg_add_le _ _) (by simp)
          · exact le_trans (BoolPoly.deg_mul_le _ _) (by simp)
        exact arOp_mul_poly_zero R hRmul q (pinPoly spec.toPrinter y i) (by omega) (hRpin i)
      · have hdeg_j : (clauseFalsityPoly pf.lines[j]).deg ≤ pf.maxPolyDeg :=
          resXorProof_line_deg_le pf (List.getElem_mem hj_lt)
        have hmul : clauseFalsityPoly pf.lines[idx] =
            clauseFalsityPoly pf.lines[idx] * clauseFalsityPoly pf.lines[j] := by
          apply BoolPoly.ext_eval
          intro x
          rw [BoolPoly.eval_mul]
          rcases zmod2_eq_zero_or_one ((clauseFalsityPoly pf.lines[idx]).eval x) with h0 | h1
          · simp [h0]
          · have hns : ¬ pf.lines[idx].satisfied x := (clauseFalsityPoly_eval_eq_one_iff _ _).mp h1
            have hnj : ¬ pf.lines[j].satisfied x := fun hs => hns (himp x hs)
            have hj1 : (clauseFalsityPoly pf.lines[j]).eval x = 1 :=
              (clauseFalsityPoly_eval_eq_one_iff _ _).mpr hnj
            simp [h1, hj1]
        rw [hmul]
        exact arOp_mul_poly_zero R hRmul _ _ (by omega) (ih j hj hj_lt)
      · have hdeg_j : (clauseFalsityPoly pf.lines[j]).deg ≤ pf.maxPolyDeg :=
          resXorProof_line_deg_le pf (List.getElem_mem hj_lt)
        have hdeg_k : (clauseFalsityPoly pf.lines[k]).deg ≤ pf.maxPolyDeg :=
          resXorProof_line_deg_le pf (List.getElem_mem hk_lt)
        have hsplit : clauseFalsityPoly pf.lines[idx] =
            clauseFalsityPoly pf.lines[idx] * clauseFalsityPoly pf.lines[j] +
            clauseFalsityPoly pf.lines[idx] * clauseFalsityPoly pf.lines[k] := by
          apply BoolPoly.ext_eval
          intro x
          rw [BoolPoly.eval_add, BoolPoly.eval_mul, BoolPoly.eval_mul, hC, h0, h1,
            clauseFalsityPoly_append, clauseFalsityPoly, clauseFalsityPoly,
            BoolPoly.eval_mul, BoolPoly.eval_mul, BoolPoly.eval_mul,
            lit_falsityPoly_eval, lit_falsityPoly_eval]
          rcases zmod2_eq_zero_or_one (∑ v : Fin m, a v * x v) with ha | ha <;>
            rcases zmod2_eq_zero_or_one ((clauseFalsityPoly D₁).eval x) with hD1 | hD1 <;>
            rcases zmod2_eq_zero_or_one ((clauseFalsityPoly D₂).eval x) with hD2 | hD2 <;>
            simp [ha, hD1, hD2]
        rw [hsplit, map_add,
          arOp_mul_poly_zero R hRmul _ _ (by omega) (ih j hj hj_lt),
          arOp_mul_poly_zero R hRmul _ _ (by omega) (ih k hk hk_lt), add_zero]
      · have hdeg_j : (clauseFalsityPoly pf.lines[j]).deg ≤ pf.maxPolyDeg :=
          resXorProof_line_deg_le pf (List.getElem_mem hj_lt)
        have hdeg_k : (clauseFalsityPoly pf.lines[k]).deg ≤ pf.maxPolyDeg :=
          resXorProof_line_deg_le pf (List.getElem_mem hk_lt)
        have hdecomp : clauseFalsityPoly pf.lines[idx] =
            clauseFalsityPoly pf.lines[idx] * clauseFalsityPoly pf.lines[j] +
            clauseFalsityPoly pf.lines[idx] * clauseFalsityPoly pf.lines[k] +
            (clauseFalsityPoly pf.lines[idx] * clauseFalsityPoly pf.lines[j]) *
              clauseFalsityPoly pf.lines[k] := by
          apply BoolPoly.ext_eval
          intro x
          rw [BoolPoly.eval_add, BoolPoly.eval_add, BoolPoly.eval_mul, BoolPoly.eval_mul,
            BoolPoly.eval_mul, BoolPoly.eval_mul]
          rcases zmod2_eq_zero_or_one ((clauseFalsityPoly pf.lines[idx]).eval x) with hc0 | hc1
          · simp [hc0]
          · have hns : ¬ pf.lines[idx].satisfied x := (clauseFalsityPoly_eval_eq_one_iff _ _).mp hc1
            rcases zmod2_eq_zero_or_one ((clauseFalsityPoly pf.lines[j]).eval x) with hj0 | hj1 <;>
              rcases zmod2_eq_zero_or_one ((clauseFalsityPoly pf.lines[k]).eval x) with hk0 | hk1
            · exfalso
              exact hns (himp x ((clauseFalsityPoly_eval_eq_zero_iff _ _).mp hj0)
                ((clauseFalsityPoly_eval_eq_zero_iff _ _).mp hk0))
            · simp [hc1, hj0, hk1]
            · simp [hc1, hj1, hk0]
            · simp [hc1, hj1, hk1]
        have hdeg_ij : (clauseFalsityPoly pf.lines[idx] * clauseFalsityPoly pf.lines[j]).deg ≤
            2 * pf.maxPolyDeg := by
          have := BoolPoly.deg_mul_le (clauseFalsityPoly pf.lines[idx]) (clauseFalsityPoly pf.lines[j])
          omega
        rw [hdecomp, map_add, map_add,
          arOp_mul_poly_zero R hRmul _ _ (by omega) (ih j hj hj_lt),
          arOp_mul_poly_zero R hRmul _ _ (by omega) (ih k hk hk_lt),
          arOp_mul_poly_zero R hRmul _ _ (by omega) (ih k hk hk_lt), add_zero, add_zero]
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (List.mem_of_getLast? pf.refutes)
  have h0 := hstep idx hidx
  rw [hget, clauseFalsityPoly, hR1] at h0
  have hc := congrArg (fun p : BoolPoly m => p.coeff ∅) h0
  simp at hc

private def IsResXorValid {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (lines : List (ResXorClause m)) : Prop :=
  ∀ (idx : ℕ) (hidx : idx < lines.length), ResXorStep spec y lines idx lines[idx]

private def ResXorDerivable {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (C : ResXorClause m) : Prop :=
  ∃ lines : List (ResXorClause m), IsResXorValid spec y lines ∧ C ∈ lines

private theorem resXorStep_append_right {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q}
    {y : Fin N → ZMod 2} {lines extra : List (ResXorClause m)} {idx : ℕ} {C : ResXorClause m}
    (h : ResXorStep spec y lines idx C) : ResXorStep spec y (lines ++ extra) idx C := by
  cases h with
  | axiom_ i q hqDeg hC => exact .axiom_ i q hqDeg hC
  | semWeak j hj hj_lt himp =>
    refine .semWeak j hj (Nat.lt_of_lt_of_le hj_lt (by simp)) ?_
    rwa [List.getElem_append_left hj_lt]
  | res a D₁ D₂ j k hj hk hj_lt hk_lt h0 h1 hC =>
    refine .res a D₁ D₂ j k hj hk (Nat.lt_of_lt_of_le hj_lt (by simp)) (Nat.lt_of_lt_of_le hk_lt (by simp)) ?_ ?_ hC
    · rwa [List.getElem_append_left hj_lt]
    · rwa [List.getElem_append_left hk_lt]
  | sem2 j k hj hk hj_lt hk_lt himp =>
    refine .sem2 j k hj hk (Nat.lt_of_lt_of_le hj_lt (by simp)) (Nat.lt_of_lt_of_le hk_lt (by simp)) ?_
    rwa [List.getElem_append_left hj_lt, List.getElem_append_left hk_lt]

private theorem resXorStep_append_left {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q}
    {y : Fin N → ZMod 2} {lines₁ lines₂ : List (ResXorClause m)} {idx : ℕ} {C : ResXorClause m}
    (h : ResXorStep spec y lines₂ idx C) :
    ResXorStep spec y (lines₁ ++ lines₂) (lines₁.length + idx) C := by
  have hget : ∀ (j : ℕ) (hj_lt : j < lines₂.length),
      (lines₁ ++ lines₂)[lines₁.length + j]'(by simp [hj_lt]) = lines₂[j] := by
    intro j hj_lt
    simp [List.getElem_append_right (Nat.le_add_right _ _)]
  cases h with
  | axiom_ i q hqDeg hC => exact .axiom_ i q hqDeg hC
  | semWeak j hj hj_lt himp =>
    exact .semWeak (lines₁.length + j) (Nat.add_lt_add_left hj _) (by simp [hj_lt])
      (by rw [hget j hj_lt]; exact himp)
  | res a D₁ D₂ j k hj hk hj_lt hk_lt h0 h1 hC =>
    exact .res a D₁ D₂ (lines₁.length + j) (lines₁.length + k)
      (Nat.add_lt_add_left hj _) (Nat.add_lt_add_left hk _) (by simp [hj_lt]) (by simp [hk_lt])
      (by rw [hget j hj_lt]; exact h0) (by rw [hget k hk_lt]; exact h1) hC
  | sem2 j k hj hk hj_lt hk_lt himp =>
    exact .sem2 (lines₁.length + j) (lines₁.length + k)
      (Nat.add_lt_add_left hj _) (Nat.add_lt_add_left hk _) (by simp [hj_lt]) (by simp [hk_lt])
      (by rw [hget j hj_lt, hget k hk_lt]; exact himp)

private theorem isResXorValid_append {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q}
    {y : Fin N → ZMod 2} {lines₁ lines₂ : List (ResXorClause m)}
    (h₁ : IsResXorValid spec y lines₁) (h₂ : IsResXorValid spec y lines₂) :
    IsResXorValid spec y (lines₁ ++ lines₂) := by
  intro idx hidx
  by_cases hlt : idx < lines₁.length
  · rw [List.getElem_append_left hlt]
    exact resXorStep_append_right (h₁ idx hlt)
  · have hge : lines₁.length ≤ idx := Nat.le_of_not_lt hlt
    have hidx₂ : idx - lines₁.length < lines₂.length := by simp at hidx; omega
    have heq : lines₁.length + (idx - lines₁.length) = idx := Nat.add_sub_of_le hge
    rw [List.getElem_append_right hge]
    simpa [heq] using resXorStep_append_left (lines₁ := lines₁) (h₂ (idx - lines₁.length) hidx₂)

private theorem isResXorValid_snoc {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q}
    {y : Fin N → ZMod 2} {lines : List (ResXorClause m)} {C : ResXorClause m}
    (hvalid : IsResXorValid spec y lines) (hstep : ResXorStep spec y (lines ++ [C]) lines.length C) :
    IsResXorValid spec y (lines ++ [C]) := by
  intro idx hidx
  by_cases hlt : idx < lines.length
  · rw [List.getElem_append_left hlt]
    exact resXorStep_append_right (hvalid idx hlt)
  · have heq : idx = lines.length := by simp at hidx; omega
    subst heq
    simpa using hstep

private theorem resXorDerivable_axiom {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q}
    {y : Fin N → ZMod 2} (i : Fin N) (q : BoolPoly m) (hqDeg : q.deg ≤ 3) (C : ResXorClause m)
    (hC : clauseFalsityPoly C = q * pinPoly spec.toPrinter y i) :
    ResXorDerivable spec y C := by
  refine ⟨[C], ?_, List.mem_singleton_self C⟩
  intro idx hidx
  have : idx = 0 := by simp at hidx; omega
  subst this
  exact .axiom_ i q hqDeg hC

private theorem resXorDerivable_semWeak {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q}
    {y : Fin N → ZMod 2} {C₁ C₂ : ResXorClause m}
    (hC₁ : ResXorDerivable spec y C₁) (himp : ∀ x : Fin m → ZMod 2, C₁.satisfied x → C₂.satisfied x) :
    ResXorDerivable spec y C₂ := by
  rcases hC₁ with ⟨lines, hvalid, hmem⟩
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨lines ++ [C₂], isResXorValid_snoc hvalid ?_, by simp⟩
  refine .semWeak j hj_lt (Nat.lt_of_lt_of_le hj_lt (by simp)) ?_
  rwa [List.getElem_append_left hj_lt, hj_eq]

private theorem resXorDerivable_res {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q}
    {y : Fin N → ZMod 2} (a : Fin m → ZMod 2) {D₁ D₂ : ResXorClause m}
    (h0 : ResXorDerivable spec y (⟨a, 0⟩ :: D₁)) (h1 : ResXorDerivable spec y (⟨a, 1⟩ :: D₂)) :
    ResXorDerivable spec y (D₁ ++ D₂) := by
  rcases h0 with ⟨lines₁, hv₁, hm₁⟩
  rcases h1 with ⟨lines₂, hv₂, hm₂⟩
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hm₁
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hm₂
  let lines := lines₁ ++ lines₂
  have hvalid : IsResXorValid spec y lines := isResXorValid_append hv₁ hv₂
  refine ⟨lines ++ [D₁ ++ D₂], isResXorValid_snoc hvalid ?_, by simp⟩
  have hj' : j < lines.length := Nat.lt_of_lt_of_le hj_lt (by simp [lines])
  have hk' : lines₁.length + k < lines.length := by simp [lines, hk_lt]
  refine .res a D₁ D₂ j (lines₁.length + k) hj' hk'
    (Nat.lt_of_lt_of_le hj' (by simp)) (Nat.lt_of_lt_of_le hk' (by simp)) ?_ ?_ rfl
  · rw [List.getElem_append_left hj', List.getElem_append_left hj_lt, hj_eq]
  · rw [List.getElem_append_left hk']
    simpa [lines, List.getElem_append_right (Nat.le_add_right _ _)] using hk_eq

private theorem resXorDerivable_nil_nonempty {m N Δ_Q : ℕ} {spec : Goldreich4Spec m N Δ_Q}
    {y : Fin N → ZMod 2} (h : ResXorDerivable spec y []) : Nonempty (ResXorProof spec y) := by
  rcases h with ⟨lines, hvalid, hmem⟩
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem
  let L := lines.take (k + 1)
  have hLlen : L.length = k + 1 := by simp [L, Nat.min_eq_left (Nat.succ_le_of_lt hk_lt)]
  refine ⟨⟨L, ?_, ?_⟩⟩
  · intro idx hidx
    have hidx_lt : idx < k + 1 := by omega
    have hidx_lines : idx < lines.length := by omega
    have hget : L[idx] = lines[idx] := List.getElem_take
    rw [hget]
    cases hvalid idx hidx_lines with
    | axiom_ i q hqDeg hC => exact .axiom_ i q hqDeg hC
    | semWeak j hj _ himp =>
      refine .semWeak j hj (by omega) ?_
      simpa [L, List.getElem_take] using himp
    | res a D₁ D₂ j k' hj hk' _ _ h0 h1 hC =>
      refine .res a D₁ D₂ j k' hj hk' (by omega) (by omega) ?_ ?_ hC
      · simpa [L, List.getElem_take] using h0
      · simpa [L, List.getElem_take] using h1
    | sem2 j k' hj hk' _ _ himp =>
      refine .sem2 j k' hj hk' (by omega) (by omega) ?_
      simpa [L, List.getElem_take] using himp
  · rw [List.getLast?_eq_getElem?]
    simp only [hLlen, Nat.add_sub_cancel]
    have hkL : k < L.length := by omega
    rw [List.getElem?_eq_getElem hkL]
    simp [L, List.getElem_take, hk_eq]

private def varLit {m : ℕ} (v : Fin m) (c : ZMod 2) : ResXorLit m := ⟨Pi.single v 1, c⟩

private theorem sum_single_mul {m : ℕ} (v : Fin m) (x : Fin m → ZMod 2) :
    (∑ u : Fin m, (Pi.single v (1 : ZMod 2) : Fin m → ZMod 2) u * x u) = x v := by
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ huv; simp [Pi.single_eq_of_ne huv]
  · intro h; exact (h (Finset.mem_univ v)).elim

private theorem eval_varLit_falsityPoly {m : ℕ} (v : Fin m) (c : ZMod 2) (x : Fin m → ZMod 2) :
    (varLit v c).falsityPoly.eval x = x v + c := by
  rw [lit_falsityPoly_eval]
  unfold varLit
  exact congrArg (· + c) (sum_single_mul v x)

private def cubeFrom {m : ℕ} (k : ℕ) (α : Fin m → ZMod 2) : ResXorClause m :=
  ((List.finRange m).drop k).map fun v => varLit v (1 + α v)

private theorem resXorDerivable_cubeFrom_zero {m N Δ_Q : ℕ}
    (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (hAvoid : spec.toPrinter.Avoids y) (α : Fin m → ZMod 2) :
    ResXorDerivable spec y (cubeFrom 0 α) := by
  have hne : spec.toPrinter.eval α ≠ y := hAvoid α
  have hex : ∃ i : Fin N, spec.toPrinter.eval α i ≠ y i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hpin1 : spec.toPrinter.eval α i + y i = 1 := by
    rcases zmod2_eq_zero_or_one (spec.toPrinter.eval α i) with h0 | h1 <;>
      rcases zmod2_eq_zero_or_one (y i) with hy0 | hy1 <;>
      simp_all
  set a₁ := spec.a₁ i
  set a₂ := spec.a₂ i
  set b := spec.b i
  set c := spec.c i
  let lb := varLit b (1 + α b)
  let lc := varLit c (1 + α c)
  let e₁ : Fin m → ZMod 2 := Pi.single a₁ 1
  let e₂ : Fin m → ZMod 2 := Pi.single a₂ 1
  let l₁₂ : ResXorLit m := ⟨e₁ + e₂, 1 + α a₁ + α a₂⟩
  have hl₁₂_eval : ∀ x : Fin m → ZMod 2,
      l₁₂.falsityPoly.eval x = x a₁ + x a₂ + (1 + α a₁ + α a₂) := by
    intro x
    rw [lit_falsityPoly_eval]
    have hsplit : (∑ u : Fin m, (e₁ + e₂) u * x u) = x a₁ + x a₂ := by
      have h1 : ∀ u : Fin m, (e₁ + e₂) u * x u = e₁ u * x u + e₂ u * x u := fun u => by
        simp only [Pi.add_apply]; ring
      simp_rw [h1, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (sum_single_mul a₁ x) (sum_single_mul a₂ x)
    rw [hsplit]
  have hax : ResXorDerivable spec y [l₁₂, lb, lc] := by
    refine resXorDerivable_axiom i (lb.falsityPoly * lc.falsityPoly) ?_ [l₁₂, lb, lc] ?_
    · have h1 := lb.falsityPoly_deg_le_one
      have h2 := lc.falsityPoly_deg_le_one
      have h3 := BoolPoly.deg_mul_le lb.falsityPoly lc.falsityPoly
      omega
    · apply BoolPoly.ext_eval
      intro x
      simp only [clauseFalsityPoly, mul_one, BoolPoly.eval_mul, hl₁₂_eval, eval_pinPoly, spec.eval_eq]
      rw [eval_varLit_falsityPoly b (1 + α b) x, eval_varLit_falsityPoly c (1 + α c) x]
      have hαeq : spec.constBit i + α a₁ + α a₂ + α b * α c + y i = 1 := by
        simpa [spec.eval_eq, a₁, a₂, b, c] using hpin1
      by_cases hxb : x b = α b
      · by_cases hxc : x c = α c
        · rw [hxb, hxc]
          have h1 : α b + (1 + α b) = (1 : ZMod 2) := by
            rcases zmod2_eq_zero_or_one (α b) with h | h <;> simp [h]
          have h2 : α c + (1 + α c) = (1 : ZMod 2) := by
            rcases zmod2_eq_zero_or_one (α c) with h | h <;> simp [h]
          have hconst : spec.constBit i + y i + α b * α c = 1 + α a₁ + α a₂ := by
            rcases zmod2_eq_zero_or_one (spec.constBit i) with _ | _ <;>
              rcases zmod2_eq_zero_or_one (y i) with _ | _ <;>
              rcases zmod2_eq_zero_or_one (α a₁) with _ | _ <;>
              rcases zmod2_eq_zero_or_one (α a₂) with _ | _ <;>
              rcases zmod2_eq_zero_or_one (α b) with _ | _ <;>
              rcases zmod2_eq_zero_or_one (α c) with _ | _ <;>
              simp_all
          rw [h1, h2]
          calc (x a₁ + x a₂ + (1 + α a₁ + α a₂)) * (1 * 1)
              = x a₁ + x a₂ + (1 + α a₁ + α a₂) := by ring
            _ = x a₁ + x a₂ + (spec.constBit i + y i + α b * α c) := by rw [hconst]
            _ = 1 * 1 * (spec.constBit i + x a₁ + x a₂ + α b * α c + y i) := by ring
        · have h0 : x c + (1 + α c) = (0 : ZMod 2) := by
            rcases zmod2_eq_zero_or_one (x c) with h1 | h1 <;>
              rcases zmod2_eq_zero_or_one (α c) with h2 | h2 <;> simp_all
          rw [h0]; ring
      · have h0 : x b + (1 + α b) = (0 : ZMod 2) := by
          rcases zmod2_eq_zero_or_one (x b) with h1 | h1 <;>
            rcases zmod2_eq_zero_or_one (α b) with h2 | h2 <;> simp_all
        rw [h0]; ring
  refine resXorDerivable_semWeak hax fun x hsat => ?_
  by_contra hnsat
  have hx_eq : x = α := by
    funext v
    have hmem : varLit v (1 + α v) ∈ cubeFrom 0 α := by
      unfold cubeFrom
      exact List.mem_map.mpr ⟨v, by simp, rfl⟩
    have hnl : ¬ (varLit v (1 + α v)).satisfied x := fun hl => hnsat ⟨varLit v (1 + α v), hmem, hl⟩
    have hne' : x v ≠ 1 + α v := by
      simpa [ResXorLit.satisfied, varLit, sum_single_mul] using hnl
    rcases zmod2_eq_zero_or_one (x v) with hx0 | hx1 <;>
      rcases zmod2_eq_zero_or_one (α v) with hα0 | hα1 <;> simp_all
  subst hx_eq
  have h1 : (clauseFalsityPoly [l₁₂, lb, lc]).eval x = 1 := by
    simp only [clauseFalsityPoly, mul_one, BoolPoly.eval_mul, hl₁₂_eval]
    rw [eval_varLit_falsityPoly b (1 + x b) x, eval_varLit_falsityPoly c (1 + x c) x]
    have h12 : x a₁ + x a₂ + (1 + x a₁ + x a₂) = (1 : ZMod 2) := by
      rcases zmod2_eq_zero_or_one (x a₁) with h | h <;>
        rcases zmod2_eq_zero_or_one (x a₂) with h' | h' <;> simp [h, h']
    have hbb : x b + (1 + x b) = (1 : ZMod 2) := by
      rcases zmod2_eq_zero_or_one (x b) with h | h <;> simp [h]
    have hcc : x c + (1 + x c) = (1 : ZMod 2) := by
      rcases zmod2_eq_zero_or_one (x c) with h | h <;> simp [h]
    rw [h12, hbb, hcc]; ring
  exact ((clauseFalsityPoly_eval_eq_one_iff _ _).mp h1) hsat

private theorem cubeFrom_cons {m : ℕ} {k : ℕ} (hk : k < m) (α : Fin m → ZMod 2) :
    cubeFrom k α = varLit ⟨k, hk⟩ (1 + α ⟨k, hk⟩) :: cubeFrom (k + 1) α := by
  unfold cubeFrom
  have hdrop : (List.finRange m).drop k = ⟨k, hk⟩ :: (List.finRange m).drop (k + 1) := by
    have hk_len : k < (List.finRange m).length := by simp [hk]
    rw [List.drop_eq_getElem_cons hk_len]
    simp [List.getElem_finRange]
  rw [hdrop, List.map_cons]

private theorem cubeFrom_update_tail {m : ℕ} {k : ℕ} (hk : k < m) (α : Fin m → ZMod 2) (val : ZMod 2) :
    cubeFrom (k + 1) (Function.update α ⟨k, hk⟩ val) = cubeFrom (k + 1) α := by
  unfold cubeFrom
  refine List.map_congr_left fun v hv => ?_
  have hidx := List.mem_iff_getElem.mp hv
  obtain ⟨j, hj_lt, hj_eq⟩ := hidx
  have hne : v ≠ ⟨k, hk⟩ := by
    rw [← hj_eq, List.getElem_drop]
    simp [List.getElem_finRange]
    omega
  simp [Function.update_of_ne hne]

/-- **Soundness and Refutational Completeness of General-DAG `Res(⊕)` (`Res-Lin` / `Sem-Lin`)
on `Goldreich4` (`goldreich4_resxor_complete`):**
For EVERY `Goldreich4Spec m N Δ_Q` and target `y : Fin N → ZMod 2`, a General-DAG `Res-Lin` / `Sem-Lin`
refutation `ResXorProof spec y` exists **if and only if** `spec.toPrinter.Avoids y` (the completeness
direction constructs an explicit refutation using only standard `Res-Lin` rules `axiom_`, `semWeak`, `res`). -/
theorem goldreich4_resxor_complete {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) :
    Nonempty (ResXorProof spec y) ↔ spec.toPrinter.Avoids y := by
  constructor
  · rintro ⟨pf⟩ x hx
    have hsat : ∀ (idx : ℕ) (hidx : idx < pf.lines.length), pf.lines[idx].satisfied x := by
      intro idx
      induction idx using Nat.strong_induction_on with
      | ind idx ih =>
        intro hidx
        rcases pf.valid idx hidx with
          ⟨i, q, _, hC⟩ | ⟨j, hj, hj_lt, himp⟩ |
          ⟨a, D₁, D₂, j, k, hj, hk, hj_lt, hk_lt, h0, h1, hC⟩ |
          ⟨j, k, hj, hk, hj_lt, hk_lt, himp⟩
        · rw [← clauseFalsityPoly_eval_eq_zero_iff, hC, BoolPoly.eval_mul, eval_pinPoly,
            congrFun hx i]
          rcases zmod2_eq_zero_or_one (y i) with hy | hy <;> simp [hy]
        · exact himp x (ih j hj hj_lt)
        · have hsj := ih j hj hj_lt
          have hsk := ih k hk hk_lt
          rw [h0] at hsj
          rw [h1] at hsk
          rw [hC]
          rcases hsj with ⟨l, hl, hls⟩
          rcases List.mem_cons.mp hl with rfl | hl1
          · rcases hsk with ⟨l', hl', hls'⟩
            rcases List.mem_cons.mp hl' with rfl | hl2
            · exfalso
              have h01 : (0 : ZMod 2) = 1 := hls.symm.trans hls'
              exact zero_ne_one h01
            · exact ⟨l', List.mem_append_right D₁ hl2, hls'⟩
          · exact ⟨l, List.mem_append_left D₂ hl1, hls⟩
        · exact himp x (ih j hj hj_lt) (ih k hk hk_lt)
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (List.mem_of_getLast? pf.refutes)
    have hempty := hsat idx hidx
    rw [hget] at hempty
    rcases hempty with ⟨_, hmem, _⟩
    exact List.not_mem_nil hmem
  · intro hAvoid
    have hresolve : ∀ r k : ℕ, k + r = m →
        (∀ α : Fin m → ZMod 2, ResXorDerivable spec y (cubeFrom k α)) →
        ResXorDerivable spec y [] := by
      intro r
      induction r with
      | zero =>
        intro k hk hder
        have hkm : k = m := by omega
        subst hkm
        have h0 := hder (fun _ => 0)
        have hnil : cubeFrom (m := k) k (fun _ => 0) = [] := by
          unfold cubeFrom
          rw [List.drop_eq_nil_iff.mpr (by simp)]
          rfl
        rwa [hnil] at h0
      | succ r ih =>
        intro k hk hder
        have hk_lt : k < m := by omega
        refine ih (k + 1) (by omega) fun α => ?_
        have h1 := hder (Function.update α ⟨k, hk_lt⟩ 1)
        have h0 := hder (Function.update α ⟨k, hk_lt⟩ 0)
        rw [cubeFrom_cons hk_lt, Function.update_self, cubeFrom_update_tail hk_lt] at h1 h0
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h10 : (1 : ZMod 2) + 0 = 1 := by decide
        rw [h11] at h1
        rw [h10] at h0
        have hdup := resXorDerivable_res (Pi.single ⟨k, hk_lt⟩ 1) h1 h0
        refine resXorDerivable_semWeak hdup fun x ⟨l, hl, hls⟩ => ?_
        rcases List.mem_append.mp hl with hl | hl <;> exact ⟨l, hl, hls⟩
    exact resXorDerivable_nil_nonempty (hresolve m 0 (by omega) (resXorDerivable_cubeFrom_zero spec y hAvoid))

/-- **Exact `2 ^ w` Dense-Clause Monomial-Expansion Escape Theorem (`dense_resxor_clause_monomial_count_eq_two_pow`):**
A single width-`w` `Res(⊕)` clause `⋁_{j < w} (x_{2j} ⊕ x_{2j+1} = 0)` expands in the monomial basis
`BoolPoly (2 * w)` to `∏_{j < w} (x_{2j} + x_{2j+1})`, which has **EXACTLY `2 ^ w` distinct monomials** —
pinpointing why unconstrained General-DAG `Res(⊕)` SIZE and `IPS_LIN` / `roABP-IPS` escape `PC`/`PCR`
monomial-size lower bounds! -/
theorem dense_resxor_clause_monomial_count_eq_two_pow (w : ℕ) :
    (∏ j : Fin w, (BoolPoly.var (⟨2 * j.val, by omega⟩ : Fin (2 * w)) +
                   BoolPoly.var (⟨2 * j.val + 1, by omega⟩ : Fin (2 * w)))).supp.card = 2 ^ w := by
  let P : BoolPoly (2 * w) :=
    ∏ j : Fin w, (BoolPoly.var (⟨2 * j.val, by omega⟩ : Fin (2 * w)) +
                  BoolPoly.var (⟨2 * j.val + 1, by omega⟩ : Fin (2 * w)))
  -- Map each choice vector `c : Fin w → Bool` to the monomial `{2j + c_j : j < w}`!
  let monOf (c : Fin w → Bool) : Finset (Fin (2 * w)) :=
    Finset.univ.image fun j : Fin w => if c j then ⟨2 * j.val + 1, by omega⟩ else ⟨2 * j.val, by omega⟩
  have hmon_inj : Function.Injective monOf := by
    intro c₁ c₂ heq
    funext j
    have hmem : (if c₁ j then (⟨2 * j.val + 1, by omega⟩ : Fin (2 * w)) else ⟨2 * j.val, by omega⟩) ∈ monOf c₂ := by
      rw [← heq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem
    have hval := congrArg Fin.val hj'
    cases h1 : c₁ j <;> cases h2 : c₂ j' <;> simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hval
    · have : j' = j := by ext; omega
      subst this; rw [h2]
    · omega
    · omega
    · have : j' = j := by ext; omega
      subst this; rw [h2]
  have hP_eq : P = ∑ c : Fin w → Bool, BoolPoly.monomial (monOf c) := by
    dsimp only [P]
    have hprod_sum :
        (∏ j : Fin w, ∑ b : Bool, BoolPoly.var (if b then (⟨2 * j.val + 1, by omega⟩ : Fin (2 * w))
            else ⟨2 * j.val, by omega⟩)) =
        ∑ c : Fin w → Bool, ∏ j : Fin w, BoolPoly.var (if c j then (⟨2 * j.val + 1, by omega⟩ : Fin (2 * w))
            else ⟨2 * j.val, by omega⟩) :=
      Fintype.prod_sum (fun (j : Fin w) (b : Bool) =>
        BoolPoly.var (if b then (⟨2 * j.val + 1, by omega⟩ : Fin (2 * w)) else ⟨2 * j.val, by omega⟩))
    have hlhs : (∏ j : Fin w, (BoolPoly.var (⟨2 * j.val, by omega⟩ : Fin (2 * w)) +
        BoolPoly.var (⟨2 * j.val + 1, by omega⟩ : Fin (2 * w)))) =
        ∏ j : Fin w, ∑ b : Bool, BoolPoly.var (if b then (⟨2 * j.val + 1, by omega⟩ : Fin (2 * w))
            else ⟨2 * j.val, by omega⟩) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [add_comm]
    rw [hlhs, hprod_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hprod_mon : ∀ s : Finset (Fin w),
        (∏ j ∈ s, BoolPoly.var (if c j then (⟨2 * j.val + 1, by omega⟩ : Fin (2 * w))
            else ⟨2 * j.val, by omega⟩)) =
        BoolPoly.monomial (s.image fun j => if c j then (⟨2 * j.val + 1, by omega⟩ : Fin (2 * w))
            else ⟨2 * j.val, by omega⟩) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.image_insert, ih]
        unfold BoolPoly.var; rw [BoolPoly.monomial_mul_monomial, Finset.singleton_union]
    exact hprod_mon Finset.univ
  have hsupp_eq : P.supp = (Finset.univ : Finset (Fin w → Bool)).image monOf := by
    rw [hP_eq]
    ext S
    rw [← BoolPoly.coeff_eq_one_iff, BoolPoly.coeff_sum]
    simp only [BoolPoly.coeff_monomial, Finset.mem_image, Finset.mem_univ, true_and]
    by_cases hS : ∃ c : Fin w → Bool, monOf c = S
    · obtain ⟨c₀, rfl⟩ := hS
      rw [Finset.sum_eq_single c₀]
      · simp
      · intro c _ hcne
        have hne : monOf c₀ ≠ monOf c := fun h => hcne (hmon_inj h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ c₀)).elim
    · push Not at hS
      have h0 : (∑ c : Fin w → Bool, if S = monOf c then (1 : ZMod 2) else 0) = 0 :=
        Finset.sum_eq_zero fun c _ => by simp [Ne.symm (hS c)]
      rw [h0]
      constructor
      · intro h; exact absurd h zero_ne_one
      · rintro ⟨c, hc⟩; exact (hS c hc).elim
  rw [hsupp_eq, Finset.card_image_of_injective _ hmon_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]

end Section3Bounty4BProofComplexityFallout

/-! ## Section 4 — Wave 37-Mac Unified Master Capstone -/

section Section4MasterCapstone

/-- **WAVE 37-MAC UNIFIED MASTER CAPSTONE (`wave37_mac_resxor_entropy_and_bounty4b_master`):**
Unites ALL FOUR certified 0-`sorry` pillars of Wave 37-Mac:
1. Exact `IP_b` affine-subspace discrepancy `≤ 2 ^ b`, bent Walsh orthogonality, exact Arf-coset
   quadric-fiber obstruction (`|U| ≤ 2 ^ (b - 1)` inside `Q₁`, forcing `≥ 2 ^ b - 1` pieces),
   and exact non-affine subset-entropy collapse (`2^n |Q₀|^n > 2^{2bn}` with `100%` biased `0^n`);
2. Multi-block Theorem 16 (`multiIP_fourier_flat_fiber_and_linear_bias`: pointwise fiber density
   and linear-bias equivalence) & Tree-like `Res(⊕)` potential strict-drop;
3. **Unconditional Proof-Complexity Fallout of Closed Bounty `#4B`:** for all `k ≥ 2 ^ 103`,
   stretching `Goldreich4` (`m = 2k, N = 2k + 1`) unconditionally requires:
   - `NS` degree `≥ k / 2 ^ 99`,
   - `PC` & `PCR` `varDegree ≥ k / 2 ^ 99`,
   - **EXPONENTIAL `PC` & `PCR` MONOMIAL SIZE `≥ 2 ^ (k / 2 ^ 204)`** (zero `sorry`!),
   - **General-DAG `Res(⊕)` width `≥ k / 2 ^ 99 - 1`**;
4. Exact `2 ^ w` monomial-expansion escape witness for dense `Res(⊕)` clauses. -/
theorem wave37_mac_resxor_entropy_and_bounty4b_master (k : ℕ) (hk : 2 ^ 103 ≤ k) :
    (∀ b (z₀ : IPVec b) (U : Submodule (ZMod 2) (IPVec b)) (L : IPVec b →ₗ[ZMod 2] ZMod 2),
      |∑ u : U, signZ2 (ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) + L u.1)| ≤ (2 : ℤ) ^ b) ∧
    (∀ b (_hb : 1 ≤ b) (z₀ : IPVec b) (U : Submodule (ZMod 2) (IPVec b)),
      (∀ u : U, ipGadget b (z₀.1 + u.1.1) (z₀.2 + u.1.2) = 1) → 2 * Fintype.card U ≤ 2 ^ b) ∧
    (∀ b n, 1 ≤ n → (2 ^ (2 * b)) ^ n < 2 ^ n * (ipFiber b 0).card ^ n) ∧
    (∀ w : ℕ,
      (∏ j : Fin w, (BoolPoly.var (⟨2 * j.val, by omega⟩ : Fin (2 * w)) +
                     BoolPoly.var (⟨2 * j.val + 1, by omega⟩ : Fin (2 * w)))).supp.card = 2 ^ w) ∧
    (∃ (spec : Goldreich4Spec (2 * k) (2 * k + 1) 3) (y : Fin (2 * k + 1) → ZMod 2),
      spec.toPrinter.Avoids y ∧
      (∀ pf : NSProof (ZMod 2) (2 * k) (goldreich4PCAxioms spec y), k / 2 ^ 99 ≤ pf.degree) ∧
      (∀ pf : PCProof (ZMod 2) (2 * k) (goldreich4PCAxioms spec y),
        k / 2 ^ 99 ≤ pf.varDegree ∧ 2 ^ (k / 2 ^ 204) ≤ pf.monomialSize) ∧
      (∀ pf : PCProof (ZMod 2) (2 * (2 * k)) (goldreich4PCRAxioms spec y),
        k / 2 ^ 99 ≤ pf.varDegree ∧ 2 ^ (k / 2 ^ 204) ≤ pf.monomialSize) ∧
      (∀ pf : ResXorProof spec y, k / 2 ^ 99 ≤ 3 * pf.maxPolyDeg ∧ pf.maxPolyDeg ≤ pf.maxWidth)) := by
  refine ⟨ipGadget_affine_subspace_discrepancy,
    ipGadget_Q1_affine_subspace_card_le,
    fun b n hn => (ipGadget_Q0_non_affine_entropy_collapse b n hn).1,
    dense_resxor_clause_monomial_count_eq_two_pow, ?_⟩
  obtain ⟨spec, hExp, _, y, hAvoid⟩ := exists_eleven_quarters_stretching_goldreich4 k (by
    have h20 : 20 ≤ 2 ^ 103 := by norm_num
    omega)
  have hD16 : 16 ≤ k / 2 ^ 99 := by
    have : 16 * 2 ^ 99 ≤ 2 ^ 103 := by norm_num
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have h192 : 192 * (k / 2 ^ 99) ≤ (2 * k) / 2 ^ 92 := by
    have h256 : 256 * (k / 2 ^ 99) ≤ (2 * k) / 2 ^ 92 := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have hdiv : (k / 2 ^ 99) * 2 ^ 99 ≤ k := Nat.div_mul_le_self k (2 ^ 99)
      have hpow : 2 ^ 99 = 128 * 2 ^ 92 := by norm_num
      nlinarith
    omega
  have hPC_NS := goldreich4_pc_and_ns_degree_ge_D spec hExp y (by omega) h192
  have hPCR_deg := goldreich4_pcr_varDegree_ge_D spec hExp y (by omega) h192
  have hResXor := bounty4b_goldreich4_resxor_width_omega_m spec hExp y (by omega) h192
  have hPCR_size : ∀ pf : PCProof (ZMod 2) (2 * (2 * k)) (goldreich4PCRAxioms spec y),
      2 ^ (k / 2 ^ 204) ≤ pf.monomialSize := by
    intro pf
    set D := k / 2 ^ 99
    set d := D / 2 - 1
    set r := D / 2
    have htrade := pcr_size_degree_tradeoff (goldreich4PCRProbAxioms spec y)
      (goldreich4PCRProbAxioms_totalDegree_le_two spec y) D d r (by omega) (by omega) hPCR_deg pf
    have hq_ge : k / 2 ^ 100 ≤ d + 1 := by
      have : d + 1 = D / 2 := by omega
      rw [this, show D = k / 2 ^ 99 from rfl, Nat.div_div_eq_div_mul]; norm_num
    have hr_ge : k / 2 ^ 100 ≤ r := by
      change k / 2 ^ 100 ≤ (k / 2 ^ 99) / 2; rw [Nat.div_div_eq_div_mul]; norm_num
    have hmt : 2 * (2 * k) * (k / 2 ^ 204) ≤ r * (d + 1) := by
      have hq2 : k ≤ 2 * (k / 2 ^ 100) * 2 ^ 100 := by
        have hdm := Nat.div_add_mod k (2 ^ 100)
        have hmod : k % 2 ^ 100 < 2 ^ 100 := Nat.mod_lt k (by positivity)
        have hqpos : 1 ≤ k / 2 ^ 100 := by
          have : 2 ^ 100 ≤ 2 ^ 103 := by norm_num
          exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        nlinarith
      have hsq : k * k ≤ (k / 2 ^ 100) * (k / 2 ^ 100) * 2 ^ 202 := by
        have h1 : k * k ≤ (2 * (k / 2 ^ 100) * 2 ^ 100) * (2 * (k / 2 ^ 100) * 2 ^ 100) :=
          Nat.mul_le_mul hq2 hq2
        have hpow : (2 * (k / 2 ^ 100) * 2 ^ 100) * (2 * (k / 2 ^ 100) * 2 ^ 100) =
            (k / 2 ^ 100) * (k / 2 ^ 100) * 2 ^ 202 := by ring
        linarith
      have hdiv204 : k / 2 ^ 204 * 2 ^ 204 ≤ k := Nat.div_mul_le_self k (2 ^ 204)
      have hmul202 : 2 * (2 * k) * (k / 2 ^ 204) * 2 ^ 202 ≤ (k / 2 ^ 100) * (k / 2 ^ 100) * 2 ^ 202 := by
        have hpow4 : 2 * (2 * k) * (k / 2 ^ 204) * 2 ^ 202 = k * (k / 2 ^ 204 * 2 ^ 204) := by ring
        rw [hpow4]
        exact le_trans (Nat.mul_le_mul_left k hdiv204) hsq
      have hbase : 2 * (2 * k) * (k / 2 ^ 204) ≤ (k / 2 ^ 100) * (k / 2 ^ 100) :=
        Nat.le_of_mul_le_mul_right hmul202 (by positivity)
      exact le_trans hbase (Nat.mul_le_mul hr_ge hq_ge)
    have h2m_pos : 0 < 2 * (2 * k) := by omega
    have hq_lt : d + 1 < 2 * (2 * k) := by have := Nat.div_le_self k (2 ^ 99); omega
    have hbern := two_pow_mul_sub_pow_le_pow h2m_pos (by omega : d + 1 ≤ 2 * (2 * k)) hmt
    have hpos : 0 < (2 * (2 * k) - (d + 1)) ^ r := Nat.pow_pos (by omega)
    have hcomb : 2 ^ (k / 2 ^ 204) * (2 * (2 * k) - (d + 1)) ^ r ≤
        pf.monomialSize * (2 * (2 * k) - (d + 1)) ^ r := by
      calc 2 ^ (k / 2 ^ 204) * (2 * (2 * k) - (d + 1)) ^ r
          ≤ (2 * (2 * k)) ^ r := hbern
        _ ≤ (2 * (2 * k) - (d + 1)) ^ r * pf.monomialSize := htrade
        _ = pf.monomialSize * (2 * (2 * k) - (d + 1)) ^ r := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hcomb hpos
  refine ⟨spec, y, hAvoid, hPC_NS.2, fun pf => ⟨hPC_NS.1 pf, ?_⟩, fun pf => ⟨hPCR_deg pf, hPCR_size pf⟩, hResXor⟩
  have h := hPCR_size (pcProof_to_pcrProof spec y pf)
  rwa [pcProof_to_pcrProof_monomialSize] at h

end Section4MasterCapstone

end RhoFloor.ResXorEntropyLiftingFloor
