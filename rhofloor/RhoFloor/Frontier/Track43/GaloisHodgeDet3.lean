module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic
public import RhoFloor.Frontier.Track38.BeyondDegreeCore
public import RhoFloor.Frontier.Track43.MixedDiffEngine
public import RhoFloor.Frontier.Track43.PureBladeFamilies
public import RhoFloor.Frontier.Track43.SpareGateDichotomy

/-!
# Track 43 — Section 4 (`GaloisHodgeDet3` & Sharpness Rim Walls 43A–43C):
Multi-Output **`MC, B₂ NL ≥ 4m - 3 = D + m`** on Minimal Shared Variables (`N = 3m = D + 3`)
via the Hodge Dual of `GF(2^m)` Trilinear Multiplication, Plus Three Exact Sharpness Rim Walls

100% pure-Mathlib4 Lean 4 formalization (`0` Era-2 imports, default heartbeats, strict
`autoImplicit = false`, every public declaration depending strictly on
`[propext, Classical.choice, Quot.sound]`).

## Main Exported Results
1. **Flagship 8 (`galoisHodgeDet3Target`, `galoisHodgeDet3Target_mc_ge`,
   `galoisHodgeDet3Target_b2_nl_ge`):**
   For EVERY `m ≥ 2`, the `m`-output degree-`(3m - 3)` Hodge dual of `GF(2^m)` 3-fold
   multiplication on **minimal shared `N = 3m = D + 3` variables** requires
   **`MC, B₂ NL ≥ 4m - 3 = D + m`** (`+2` strictly past Boyar–Find `4m - 5`, `+1` strictly
   past Track 38 `4m - 4`, with ZERO variable blowup).
2. **Rim Wall 43A (`rimWall43A_lambda_N_sub_2_full_rank`):**
   For EVERY `k ≥ 2`, an explicit `(2k - 2)`-AND (`s = 1`) circuit on `N = 2k` variables of degree
   `D = 2k - 2 = N - 2` whose Hodge-dual 2-form is `∑_{i < k} e_{2i} ∧ e_{2i+1}` (full symplectic
   rank `2k`). Proves `N ≥ D + 3` is sharp for `s = 1` exterior obstructions.
3. **Rim Wall 43B (`rimWall43B_deg_n_top3_layers_full_rank`):**
   For EVERY `k ≥ 1`, an explicit `(2k - 1)`-AND (`n - 1`) circuit on `N = 2k` variables with
   `top_{2k} = x_0⋯x_{2k-1}`, `top_{2k-1} = 0`, and full symplectic rank `2k` at degree `2k - 2`.
   Proves any attack on single-output `MC(f_n) ≥ n` for degree-`n` functions must penetrate degree `≤ n - 3`.
4. **Rim Wall 43C (`rimWall43C_bivector_dim_3_at_D5`):**
   At `D = 5, N = 8`, an explicit `4`-AND (`D - 1`) non-tree circuit with pure `5`-blade top part
   `x_0⋯x_4` and `3` linearly independent annihilated-direction degree-3 bivectors (`dim ℬ = 3 = D - 2 > ⌊5/2⌋`).
   Proves the `dim ℬ ≤ D - 2` bound in `mcCircuit_mixed_diff_bivector` is tight.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track43

open scoped BigOperators Matrix
open Finset
open RhoFloor.Frontier.Track38

/-! ## Section 4.1: Flagship 8 — `galoisHodgeDet3Target m` (`∀ m ≥ 2`, `N = 3m = D + 3`, `MC ≥ 4m - 3`) -/

section GaloisHodgeDet3

/-- Coordinate embedding `(slot : Fin 3, i : Fin m) ↦ slot * m + i : Fin (3 * m)`. -/
def gIdx {m : ℕ} (slot : Fin 3) (i : Fin m) : Fin (3 * m) :=
  ⟨slot.1 * m + i.1, by
    have h1 : (slot.1 + 1) * m ≤ 3 * m := Nat.mul_le_mul_right m slot.isLt
    linarith [i.isLt]⟩

lemma gIdx_div {m : ℕ} (hm : 0 < m) (slot : Fin 3) (i : Fin m) :
    (gIdx slot i).1 / m = slot.1 := by
  change (slot.1 * m + i.1) / m = slot.1
  rw [Nat.mul_comm slot.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt i.isLt, add_zero]

lemma gIdx_mod {m : ℕ} (slot : Fin 3) (i : Fin m) :
    (gIdx slot i).1 % m = i.1 := by
  change (slot.1 * m + i.1) % m = i.1
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]

lemma gIdx_injective {m : ℕ} : Function.Injective (fun p : Fin 3 × Fin m => gIdx p.1 p.2) := by
  rintro ⟨s₁, i₁⟩ ⟨s₂, i₂⟩ h
  dsimp only at h
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 i₁
  have hdiv : s₁.1 = s₂.1 := by rw [← gIdx_div hm s₁ i₁, ← gIdx_div hm s₂ i₂, h]
  have hmod : i₁.1 = i₂.1 := by rw [← gIdx_mod s₁ i₁, ← gIdx_mod s₂ i₂, h]
  exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)

lemma gIdx_eq_iff {m : ℕ} {s₁ s₂ : Fin 3} {i₁ i₂ : Fin m} :
    gIdx s₁ i₁ = gIdx s₂ i₂ ↔ s₁ = s₂ ∧ i₁ = i₂ :=
  ⟨fun h => Prod.mk.inj (gIdx_injective (show (fun p : Fin 3 × Fin m => gIdx p.1 p.2) (s₁, i₁) =
    (fun p : Fin 3 × Fin m => gIdx p.1 p.2) (s₂, i₂) from h)),
   fun ⟨hs, hi⟩ => by subst hs; subst hi; rfl⟩

lemma gIdx_ne_of_slot_ne {m : ℕ} {s₁ s₂ : Fin 3} (hs : s₁ ≠ s₂) (i₁ i₂ : Fin m) :
    gIdx s₁ i₁ ≠ gIdx s₂ i₂ := fun h =>
  hs (gIdx_eq_iff.mp h).1

lemma gIdx_triple_card {m : ℕ} (i k l : Fin m) :
    ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))).card = 3 := by
  rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨gIdx_ne_of_slot_ne (by decide) i k, gIdx_ne_of_slot_ne (by decide) i l⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton]
        exact gIdx_ne_of_slot_ne (by decide) k l),
      Finset.card_singleton]

private lemma gIdx_mem_triple_iff {m : ℕ} (i k l : Fin m) (s : Fin 3) (a : Fin m) :
    gIdx s a ∈ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) ↔
      (s = 0 ∧ a = i) ∨ (s = 1 ∧ a = k) ∨ (s = 2 ∧ a = l) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, gIdx_eq_iff]

/-- Coordinate polynomial for output `j : Fin m` of the Hodge dual of `GF(2^m)` 3-fold
    multiplication on `N = 3m` shared variables (`D = 3m - 3`). -/
noncomputable def galoisHodgeDet3Poly (m : ℕ) (hm : 2 ≤ m) (j : Fin m) : F2Fun (3 * m) :=
  let b := gf2Basis m (by omega : 1 ≤ m)
  ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
    b.repr (b i * b k * b l) j •
      monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))))

/-- **FLAGSHIP 8 Target (`galoisHodgeDet3Target m`, `∀ m ≥ 2`, `N = 3m`, `D = 3m - 3`, `r = m`):**
    The `m`-output Boolean function whose `j`-th output is the Hodge dual of the `j`-th coordinate
    of `x · y · z` in `GF(2^m)` over `𝔽₂`. Achieves **`MC, B₂ NL ≥ 4m - 3 = D + m`** on minimal
    shared `N = 3m = D + 3` variables! -/
noncomputable def galoisHodgeDet3Target (m : ℕ) (hm : 2 ≤ m) (x : Fin (3 * m) → Bool) : Fin m → Bool :=
  fun j => z2ToBool (galoisHodgeDet3Poly m hm j x)

lemma galoisHodgeDet3Target_z2 (m : ℕ) (hm : 2 ≤ m) (j : Fin m) :
    (fun x => boolToZ2 (galoisHodgeDet3Target m hm x j)) = galoisHodgeDet3Poly m hm j := by
  funext x; simp [galoisHodgeDet3Target]

private lemma exists_basis_pair_mul_one {m : ℕ} (hm : 2 ≤ m)
    (lam : GaloisField 2 m →ₗ[ZMod 2] ZMod 2) {α₀ v : GaloisField 2 m}
    (hα : lam α₀ = 1) (hv : v ≠ 0) :
    let b := gf2Basis m (by omega : 1 ≤ m)
    ∃ k₀ l₀ : Fin m, lam (v * b k₀ * b l₀) = 1 := by
  intro b
  let l₀ : Fin m := ⟨0, by omega⟩
  have hbl_ne : b l₀ ≠ 0 := b.ne_zero l₀
  have hvl_ne : v * b l₀ ≠ 0 := mul_ne_zero hv hbl_ne
  let y : GaloisField 2 m := (v * b l₀)⁻¹ * α₀
  have hvy : v * y * b l₀ = α₀ := by
    calc v * ((v * b l₀)⁻¹ * α₀) * b l₀ = ((v * b l₀) * (v * b l₀)⁻¹) * α₀ := by ring
      _ = 1 * α₀ := by rw [mul_inv_cancel₀ hvl_ne]
      _ = α₀ := one_mul α₀
  have hsum : ∑ k : Fin m, b.repr y k * lam (v * b k * b l₀) = 1 := by
    have hy_exp : y = ∑ k : Fin m, b.repr y k • b k := (b.sum_repr y).symm
    have hlin : v * y * b l₀ = ∑ k : Fin m, b.repr y k • (v * b k * b l₀) := by
      conv_lhs => rw [hy_exp]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    have h1 := congrArg lam hlin
    rw [hvy, hα, map_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
  by_contra hnone; push Not at hnone
  have h0 : ∑ k : Fin m, b.repr y k * lam (v * b k * b l₀) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases z2_eq_zero_or_one (lam (v * b k * b l₀)) with hz | ho
    · rw [hz, mul_zero]
    · exact absurd ho (hnone k l₀)
  exact zero_ne_one (h0.symm.trans hsum)

private lemma exists_gIdx {m : ℕ} (hm : 2 ≤ m) (idx : Fin (3 * m)) :
    ∃ (slot : Fin 3) (i : Fin m), gIdx slot i = idx := by
  refine ⟨⟨idx.1 / m, Nat.div_lt_of_lt_mul (by have := idx.isLt; linarith)⟩,
    ⟨idx.1 % m, Nat.mod_lt _ (by omega)⟩, ?_⟩
  ext; simp only [gIdx]
  rw [Nat.mul_comm, Nat.div_add_mod]

private lemma galois_comb_eq {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ZMod 2) :
    let b := gf2Basis m (by omega : 1 ≤ m)
    let lam : GaloisField 2 m →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun α => ∑ j : Fin m, c j * b.repr α j
        map_add' := fun α₁ α₂ => by
          simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r α => by
          simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    (fun x => ∑ j : Fin m, c j * boolToZ2 (galoisHodgeDet3Target m hm x j)) =
      ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        lam (b i * b k * b l) • monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m)))) := by
  intro b lam
  funext x
  simp only [galoisHodgeDet3Target, boolToZ2_z2ToBool, galoisHodgeDet3Poly, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, lam, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma galois_lam_ne_zero {m : ℕ} (hm : 2 ≤ m) (c : Fin m → ZMod 2) (hc : c ≠ 0) :
    let b := gf2Basis m (by omega : 1 ≤ m)
    ∃ j0 : Fin m, (∑ j : Fin m, c j * b.repr (b j0) j) = 1 := by
  intro b
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin m, c j0 = 1 := by
    by_contra hnone; push Not at hnone
    apply hc; funext j
    rcases z2_eq_zero_or_one (c j) with h0 | h1
    · exact h0
    · exact absurd h1 (hnone j)
  refine ⟨j0, ?_⟩
  rw [Finset.sum_eq_single j0]
  · rw [Module.Basis.repr_self, Finsupp.single_eq_same, hj0, mul_one]
  · intro j _ hj; rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hj, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j0) h

private lemma galois_noDiv_slot0 {m : ℕ} (hm : 2 ≤ m)
    (lam : GaloisField 2 m →ₗ[ZMod 2] ZMod 2) (ℓ : Fin (3 * m) → ZMod 2)
    (k0 l0 : Fin m)
    (h1 : let b := gf2Basis m (by omega : 1 ≤ m)
          lam ((∑ i : Fin m, ℓ (gIdx 0 i) • b i) * b k0 * b l0) = 1)
    (hpair0 : let b := gf2Basis m (by omega : 1 ≤ m)
              faceSum (zeroFace (Finset.univ \ {gIdx 1 k0, gIdx 2 l0}))
                (evalLin ℓ * ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
                  lam (b i * b k * b l) • monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))))) = 0) :
    False := by
  let b := gf2Basis m (by omega : 1 ≤ m)
  dsimp only [b] at h1 hpair0
  have hpq : gIdx 1 k0 ≠ gIdx 2 l0 := gIdx_ne_of_slot_ne (by decide) k0 l0
  have hdist : evalLin ℓ * ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        lam (b i * b k * b l) • monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m)))) =
      ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        lam (b i * b k * b l) • (evalLin ℓ * monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))))) := by
    funext x
    simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hdist, faceSum_sum] at hpair0
  simp_rw [faceSum_sum, faceSum_smul] at hpair0
  have hterm : ∀ i k l : Fin m,
      lam (b i * b k * b l) * faceSum (zeroFace (Finset.univ \ {gIdx 1 k0, gIdx 2 l0}))
        (evalLin ℓ * monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))))) =
      if k = k0 ∧ l = l0 then ℓ (gIdx 0 i) * lam (b i * b k0 * b l0) else 0 := by
    intro i k l
    rw [faceSum_zeroFace_evalLin_mul_compl3 ℓ _ _ hpq _ (gIdx_triple_card i k l)]
    by_cases hkl : k = k0 ∧ l = l0
    · rcases hkl with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (gIdx 0 i)]
      · have hc1 : gIdx 0 i ≠ gIdx 1 k := gIdx_ne_of_slot_ne (by decide) i k
        have hc2 : gIdx 0 i ≠ gIdx 2 l := gIdx_ne_of_slot_ne (by decide) i l
        have hc3 : ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) = {gIdx 1 k, gIdx 2 l, gIdx 0 i} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        simp only [hc1, hc2, hc3, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        exact mul_comm _ _
      · intro t _ ht
        have hnot : ¬ (t ≠ gIdx 1 k ∧ t ≠ gIdx 2 l ∧
            ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) = {gIdx 1 k, gIdx 2 l, t}) := by
          rintro ⟨hc1, hc2, heq⟩
          have ht_in : t ∈ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by rw [heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
          rcases ht_in with rfl | rfl | rfl
          · exact ht rfl
          · exact hc1 rfl
          · exact hc2 rfl
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hkl, ↓reduceIte]
      have hs0 : (∑ t : Fin (3 * m), if t ≠ gIdx 1 k0 ∧ t ≠ gIdx 2 l0 ∧
          ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) = {gIdx 1 k0, gIdx 2 l0, t} then ℓ t else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        have hnot : ¬ (t ≠ gIdx 1 k0 ∧ t ≠ gIdx 2 l0 ∧
            ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) = {gIdx 1 k0, gIdx 2 l0, t}) := by
          rintro ⟨_, _, heq⟩
          have hk_in : gIdx 1 k0 ∈ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by rw [heq]; simp
          have hl_in : gIdx 2 l0 ∈ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by rw [heq]; simp
          rw [gIdx_mem_triple_iff] at hk_in hl_in
          have hk' : k = k0 := by rcases hk_in with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
          have hl' : l = l0 := by rcases hl_in with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> simp_all
          exact hkl ⟨hk', hl'⟩
        simp only [hnot, ↓reduceIte]
      rw [hs0, mul_zero]
  simp_rw [hterm] at hpair0
  have hcol : ∀ i : Fin m, (∑ k : Fin m, ∑ l : Fin m,
      if k = k0 ∧ l = l0 then ℓ (gIdx 0 i) * lam (b i * b k0 * b l0) else 0) =
      ℓ (gIdx 0 i) * lam (b i * b k0 * b l0) := fun i => by
    rw [Finset.sum_eq_single k0]
    · rw [Finset.sum_eq_single l0]
      · simp only [and_self, ↓reduceIte]
      · intro l _ hl; simp only [hl, and_false, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ l0) h
    · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp only [hk, false_and, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ k0) h
  simp_rw [hcol] at hpair0
  have hu_exp : (∑ i : Fin m, ℓ (gIdx 0 i) • b i) * b k0 * b l0 =
      ∑ i : Fin m, ℓ (gIdx 0 i) • (b i * b k0 * b l0) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
  rw [hu_exp, map_sum] at h1
  have hsum_eq : ∑ i : Fin m, lam (ℓ (gIdx 0 i) • (b i * b k0 * b l0)) =
      ∑ i : Fin m, ℓ (gIdx 0 i) * lam (b i * b k0 * b l0) :=
    Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  rw [hsum_eq, hpair0] at h1
  exact zero_ne_one h1

private lemma galois_noDiv_slot1 {m : ℕ} (hm : 2 ≤ m)
    (lam : GaloisField 2 m →ₗ[ZMod 2] ZMod 2) (ℓ : Fin (3 * m) → ZMod 2)
    (k0 l0 : Fin m)
    (h1 : let b := gf2Basis m (by omega : 1 ≤ m)
          lam ((∑ k : Fin m, ℓ (gIdx 1 k) • b k) * b k0 * b l0) = 1)
    (hpair0 : let b := gf2Basis m (by omega : 1 ≤ m)
              faceSum (zeroFace (Finset.univ \ {gIdx 0 k0, gIdx 2 l0}))
                (evalLin ℓ * ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
                  lam (b i * b k * b l) • monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))))) = 0) :
    False := by
  let b := gf2Basis m (by omega : 1 ≤ m)
  dsimp only [b] at h1 hpair0
  have hpq : gIdx 0 k0 ≠ gIdx 2 l0 := gIdx_ne_of_slot_ne (by decide) k0 l0
  have hdist : evalLin ℓ * ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        lam (b i * b k * b l) • monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m)))) =
      ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        lam (b i * b k * b l) • (evalLin ℓ * monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))))) := by
    funext x
    simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hdist, faceSum_sum] at hpair0
  simp_rw [faceSum_sum, faceSum_smul] at hpair0
  have hterm : ∀ i k l : Fin m,
      lam (b i * b k * b l) * faceSum (zeroFace (Finset.univ \ {gIdx 0 k0, gIdx 2 l0}))
        (evalLin ℓ * monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))))) =
      if i = k0 ∧ l = l0 then ℓ (gIdx 1 k) * lam (b k0 * b k * b l0) else 0 := by
    intro i k l
    rw [faceSum_zeroFace_evalLin_mul_compl3 ℓ _ _ hpq _ (gIdx_triple_card i k l)]
    by_cases hil : i = k0 ∧ l = l0
    · rcases hil with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (gIdx 1 k)]
      · have hc1 : gIdx 1 k ≠ gIdx 0 i := gIdx_ne_of_slot_ne (by decide) k i
        have hc2 : gIdx 1 k ≠ gIdx 2 l := gIdx_ne_of_slot_ne (by decide) k l
        have hc3 : ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) = {gIdx 0 i, gIdx 2 l, gIdx 1 k} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        simp only [hc1, hc2, hc3, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        exact mul_comm _ _
      · intro t _ ht
        have hnot : ¬ (t ≠ gIdx 0 i ∧ t ≠ gIdx 2 l ∧
            ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) = {gIdx 0 i, gIdx 2 l, t}) := by
          rintro ⟨hc1, hc2, heq⟩
          have ht_in : t ∈ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by rw [heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
          rcases ht_in with rfl | rfl | rfl
          · exact hc1 rfl
          · exact ht rfl
          · exact hc2 rfl
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hil, ↓reduceIte]
      have hs0 : (∑ t : Fin (3 * m), if t ≠ gIdx 0 k0 ∧ t ≠ gIdx 2 l0 ∧
          ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) = {gIdx 0 k0, gIdx 2 l0, t} then ℓ t else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        have hnot : ¬ (t ≠ gIdx 0 k0 ∧ t ≠ gIdx 2 l0 ∧
            ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) = {gIdx 0 k0, gIdx 2 l0, t}) := by
          rintro ⟨_, _, heq⟩
          have hi_in : gIdx 0 k0 ∈ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by rw [heq]; simp
          have hl_in : gIdx 2 l0 ∈ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by rw [heq]; simp
          rw [gIdx_mem_triple_iff] at hi_in hl_in
          have hi' : i = k0 := by rcases hi_in with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
          have hl' : l = l0 := by rcases hl_in with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> simp_all
          exact hil ⟨hi', hl'⟩
        simp only [hnot, ↓reduceIte]
      rw [hs0, mul_zero]
  simp_rw [hterm] at hpair0
  rw [Finset.sum_eq_single k0] at hpair0
  · have hcol : ∀ k : Fin m, (∑ l : Fin m,
        if k0 = k0 ∧ l = l0 then ℓ (gIdx 1 k) * lam (b k0 * b k * b l0) else 0) =
        ℓ (gIdx 1 k) * lam (b k0 * b k * b l0) := fun k => by
      rw [Finset.sum_eq_single l0]
      · simp only [and_self, ↓reduceIte]
      · intro l _ hl; simp only [hl, and_false, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ l0) h
    have hsum_col : (∑ k : Fin m, ∑ l : Fin m,
        if k0 = k0 ∧ l = l0 then ℓ (gIdx 1 k) * lam (b k0 * b k * b l0) else 0) =
        ∑ k : Fin m, ℓ (gIdx 1 k) * lam (b k0 * b k * b l0) :=
      Finset.sum_congr rfl fun k _ => hcol k
    rw [hsum_col] at hpair0
    have hu_exp : (∑ k : Fin m, ℓ (gIdx 1 k) • b k) * b k0 * b l0 =
        ∑ k : Fin m, ℓ (gIdx 1 k) • (b k0 * b k * b l0) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by
        rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]; congr 1; ring
    rw [hu_exp, map_sum] at h1
    have hsum_eq : ∑ k : Fin m, lam (ℓ (gIdx 1 k) • (b k0 * b k * b l0)) =
        ∑ k : Fin m, ℓ (gIdx 1 k) * lam (b k0 * b k * b l0) :=
      Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
    rw [hsum_eq, hpair0] at h1
    exact zero_ne_one h1
  · intro i _ hi; exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by simp only [hi, false_and, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ k0) h

private lemma galois_noDiv_slot2 {m : ℕ} (hm : 2 ≤ m)
    (lam : GaloisField 2 m →ₗ[ZMod 2] ZMod 2) (ℓ : Fin (3 * m) → ZMod 2)
    (k0 l0 : Fin m)
    (h1 : let b := gf2Basis m (by omega : 1 ≤ m)
          lam ((∑ l : Fin m, ℓ (gIdx 2 l) • b l) * b k0 * b l0) = 1)
    (hpair0 : let b := gf2Basis m (by omega : 1 ≤ m)
              faceSum (zeroFace (Finset.univ \ {gIdx 0 k0, gIdx 1 l0}))
                (evalLin ℓ * ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
                  lam (b i * b k * b l) • monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))))) = 0) :
    False := by
  let b := gf2Basis m (by omega : 1 ≤ m)
  dsimp only [b] at h1 hpair0
  have hpq : gIdx 0 k0 ≠ gIdx 1 l0 := gIdx_ne_of_slot_ne (by decide) k0 l0
  have hdist : evalLin ℓ * ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        lam (b i * b k * b l) • monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m)))) =
      ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        lam (b i * b k * b l) • (evalLin ℓ * monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))))) := by
    funext x
    simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hdist, faceSum_sum] at hpair0
  simp_rw [faceSum_sum, faceSum_smul] at hpair0
  have hterm : ∀ i k l : Fin m,
      lam (b i * b k * b l) * faceSum (zeroFace (Finset.univ \ {gIdx 0 k0, gIdx 1 l0}))
        (evalLin ℓ * monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))))) =
      if i = k0 ∧ k = l0 then ℓ (gIdx 2 l) * lam (b k0 * b l0 * b l) else 0 := by
    intro i k l
    rw [faceSum_zeroFace_evalLin_mul_compl3 ℓ _ _ hpq _ (gIdx_triple_card i k l)]
    by_cases hik : i = k0 ∧ k = l0
    · rcases hik with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (gIdx 2 l)]
      · have hc1 : gIdx 2 l ≠ gIdx 0 i := gIdx_ne_of_slot_ne (by decide) l i
        have hc2 : gIdx 2 l ≠ gIdx 1 k := gIdx_ne_of_slot_ne (by decide) l k
        simp only [hc1, hc2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        exact mul_comm _ _
      · intro t _ ht
        have hnot : ¬ (t ≠ gIdx 0 i ∧ t ≠ gIdx 1 k ∧
            ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) = {gIdx 0 i, gIdx 1 k, t}) := by
          rintro ⟨hc1, hc2, heq⟩
          have ht_in : t ∈ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by rw [heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
          rcases ht_in with rfl | rfl | rfl
          · exact hc1 rfl
          · exact hc2 rfl
          · exact ht rfl
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hik, ↓reduceIte]
      have hs0 : (∑ t : Fin (3 * m), if t ≠ gIdx 0 k0 ∧ t ≠ gIdx 1 l0 ∧
          ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) = {gIdx 0 k0, gIdx 1 l0, t} then ℓ t else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        have hnot : ¬ (t ≠ gIdx 0 k0 ∧ t ≠ gIdx 1 l0 ∧
            ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) = {gIdx 0 k0, gIdx 1 l0, t}) := by
          rintro ⟨_, _, heq⟩
          have hi_in : gIdx 0 k0 ∈ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by rw [heq]; simp
          have hk_in : gIdx 1 l0 ∈ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by rw [heq]; simp
          rw [gIdx_mem_triple_iff] at hi_in hk_in
          have hi' : i = k0 := by rcases hi_in with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
          have hk' : k = l0 := by rcases hk_in with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
          exact hik ⟨hi', hk'⟩
        simp only [hnot, ↓reduceIte]
      rw [hs0, mul_zero]
  simp_rw [hterm] at hpair0
  rw [Finset.sum_eq_single k0] at hpair0
  · rw [Finset.sum_eq_single l0] at hpair0
    · simp only [and_self, ↓reduceIte] at hpair0
      have hu_exp : (∑ l : Fin m, ℓ (gIdx 2 l) • b l) * b k0 * b l0 =
          ∑ l : Fin m, ℓ (gIdx 2 l) • (b k0 * b l0 * b l) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by
          rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]; congr 1; ring
      rw [hu_exp, map_sum] at h1
      have hsum_eq : ∑ l : Fin m, lam (ℓ (gIdx 2 l) • (b k0 * b l0 * b l)) =
          ∑ l : Fin m, ℓ (gIdx 2 l) * lam (b k0 * b l0 * b l) :=
        Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]
      rw [hsum_eq, hpair0] at h1
      exact zero_ne_one h1
    · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp only [hk, and_false, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ l0) h
  · intro i _ hi; exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by simp only [hi, false_and, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ k0) h

private lemma galois_highEss_slot0 {m : ℕ} (hm : 2 ≤ m)
    (lam : GaloisField 2 m →ₗ[ZMod 2] ZMod 2) (u : Fin (3 * m) → Bool)
    (i0 i2 k0 l0 : Fin m) (hi2_ne : i2 ≠ i0) (hu0 : u (gIdx 0 i0) = true)
    (h1 : let b := gf2Basis m (by omega : 1 ≤ m)
          lam ((b i2 + boolToZ2 (u (gIdx 0 i2)) • b i0) * b k0 * b l0) = 1)
    (hQ0 : let b := gf2Basis m (by omega : 1 ≤ m)
           let Q : Finset (Fin (3 * m)) := {gIdx 0 i0, gIdx 0 i2, gIdx 1 k0, gIdx 2 l0}
           faceSum (zeroFace (Finset.univ \ Q))
             (boolDiff u (∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
               lam (b i * b k * b l) • monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m)))))) = 0) :
    False := by
  let b := gf2Basis m (by omega : 1 ≤ m)
  let Q : Finset (Fin (3 * m)) := {gIdx 0 i0, gIdx 0 i2, gIdx 1 k0, gIdx 2 l0}
  change lam ((b i2 + boolToZ2 (u (gIdx 0 i2)) • b i0) * b k0 * b l0) = 1 at h1
  change faceSum (zeroFace (Finset.univ \ Q))
    (boolDiff u (∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
      lam (b i * b k * b l) • monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m)))))) = 0 at hQ0
  have hQ_card : Q.card = 4 := by
    unfold Q
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, gIdx_eq_iff]
          exact ⟨fun ⟨_, h⟩ => hi2_ne h.symm, fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide)⟩),
        gIdx_triple_card i2 k0 l0]
  simp_rw [boolDiff_sum, boolDiff_smul, faceSum_sum, faceSum_smul] at hQ0
  have hterm : ∀ i k l : Fin m,
      lam (b i * b k * b l) * faceSum (zeroFace (Finset.univ \ Q))
        (boolDiff u (monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m)))))) =
      if k = k0 ∧ l = l0 then
        if i = i2 then boolToZ2 (u (gIdx 0 i0)) * lam (b i2 * b k0 * b l0)
        else if i = i0 then boolToZ2 (u (gIdx 0 i2)) * lam (b i0 * b k0 * b l0)
        else 0
      else 0 := by
    intro i k l
    rw [faceSum_zeroFace_boolDiff_compl3 u Q _ hQ_card (gIdx_triple_card i k l)]
    by_cases hkl : k = k0 ∧ l = l0
    · rcases hkl with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      by_cases hi2 : i = i2
      · subst hi2; simp only [↓reduceIte]
        rw [Finset.sum_eq_single (gIdx 0 i0)]
        · have hnot : gIdx 0 i0 ∉ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, gIdx_eq_iff]
            exact ⟨fun ⟨_, h⟩ => hi2_ne h.symm, fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide)⟩
          have her : Q.erase (gIdx 0 i0) = {gIdx 0 i, gIdx 1 k, gIdx 2 l} := Finset.erase_insert hnot
          have hmemQ : gIdx 0 i0 ∈ Q := by simp [Q]
          simp only [hmemQ, her, and_self, ↓reduceIte]; exact mul_comm _ _
        · intro t _ ht
          have hnot : ¬ (t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l}) := by
            rintro ⟨_, her⟩
            have hin : gIdx 0 i0 ∈ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by
              rw [← her]; exact Finset.mem_erase.mpr ⟨Ne.symm ht, by simp [Q]⟩
            rw [gIdx_mem_triple_iff] at hin
            rcases hin with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact hi2_ne h.symm
            · exact absurd h (by decide)
            · exact absurd h (by decide)
          simp only [hnot, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hi2, ↓reduceIte]
        by_cases hi0 : i = i0
        · subst hi0; simp only [↓reduceIte]
          rw [Finset.sum_eq_single (gIdx 0 i2)]
          · have hQ' : Q = insert (gIdx 0 i2) {gIdx 0 i, gIdx 1 k, gIdx 2 l} := by
              ext z; simp only [Q, Finset.mem_insert, Finset.mem_singleton]; tauto
            have hnot : gIdx 0 i2 ∉ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or, gIdx_eq_iff]
              exact ⟨fun ⟨_, h⟩ => hi2_ne h, fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide)⟩
            have her : Q.erase (gIdx 0 i2) = {gIdx 0 i, gIdx 1 k, gIdx 2 l} := by rw [hQ', Finset.erase_insert hnot]
            have hmemQ : gIdx 0 i2 ∈ Q := by simp [Q]
            simp only [hmemQ, her, and_self, ↓reduceIte]; exact mul_comm _ _
          · intro t _ ht
            have hnot : ¬ (t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l}) := by
              rintro ⟨_, her⟩
              have hin : gIdx 0 i2 ∈ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by
                rw [← her]; exact Finset.mem_erase.mpr ⟨Ne.symm ht, by simp [Q]⟩
              rw [gIdx_mem_triple_iff] at hin
              rcases hin with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · exact hi2_ne h
              · exact absurd h (by decide)
              · exact absurd h (by decide)
            simp only [hnot, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hi0, ↓reduceIte]
          have hs0 : (∑ t : Fin (3 * m), if t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l} then boolToZ2 (u t) else 0) = 0 := by
            refine Finset.sum_eq_zero fun t _ => ?_
            have hnot : ¬ (t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l}) := by
              rintro ⟨_, her⟩
              have hsub : ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) ⊆ Q := her ▸ Finset.erase_subset t Q
              have hin : gIdx 0 i ∈ Q := hsub (by simp)
              simp only [Q, Finset.mem_insert, Finset.mem_singleton, gIdx_eq_iff] at hin
              rcases hin with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · exact hi0 h
              · exact hi2 h
              · exact absurd h (by decide)
              · exact absurd h (by decide)
            simp only [hnot, ↓reduceIte]
          rw [hs0, mul_zero]
    · simp only [hkl, ↓reduceIte]
      have hs0 : (∑ t : Fin (3 * m), if t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l} then boolToZ2 (u t) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        have hnot : ¬ (t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l}) := by
          rintro ⟨_, her⟩
          have hsub : ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) ⊆ Q := her ▸ Finset.erase_subset t Q
          have hk_in : gIdx 1 k ∈ Q := hsub (by simp)
          have hl_in : gIdx 2 l ∈ Q := hsub (by simp)
          simp only [Q, Finset.mem_insert, Finset.mem_singleton, gIdx_eq_iff] at hk_in hl_in
          have hk' : k = k0 := by rcases hk_in with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
          have hl' : l = l0 := by rcases hl_in with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> simp_all
          exact hkl ⟨hk', hl'⟩
        simp only [hnot, ↓reduceIte]
      rw [hs0, mul_zero]
  simp_rw [hterm] at hQ0
  have hcol : ∀ i : Fin m, (∑ k : Fin m, ∑ l : Fin m,
      if k = k0 ∧ l = l0 then
        if i = i2 then boolToZ2 (u (gIdx 0 i0)) * lam (b i2 * b k0 * b l0)
        else if i = i0 then boolToZ2 (u (gIdx 0 i2)) * lam (b i0 * b k0 * b l0)
        else 0
      else 0) =
      if i = i2 then boolToZ2 (u (gIdx 0 i0)) * lam (b i2 * b k0 * b l0)
      else if i = i0 then boolToZ2 (u (gIdx 0 i2)) * lam (b i0 * b k0 * b l0)
      else 0 := fun i => by
    rw [Finset.sum_eq_single k0]
    · rw [Finset.sum_eq_single l0]
      · simp only [and_self, ↓reduceIte]
      · intro l _ hl; simp only [hl, and_false, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ l0) h
    · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp only [hk, false_and, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ k0) h
  simp_rw [hcol] at hQ0
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i2),
      ← Finset.add_sum_erase (Finset.univ.erase i2) _ (Finset.mem_erase.mpr ⟨hi2_ne.symm, Finset.mem_univ i0⟩)] at hQ0
  have hrest0 : ∑ i ∈ (Finset.univ.erase i2).erase i0,
      (if i = i2 then boolToZ2 (u (gIdx 0 i0)) * lam (b i2 * b k0 * b l0)
       else if i = i0 then boolToZ2 (u (gIdx 0 i2)) * lam (b i0 * b k0 * b l0)
       else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hi0' : i ≠ i0 := (Finset.mem_erase.mp hi).1
      have hi2' : i ≠ i2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp only [hi0', hi2', ↓reduceIte]
  rw [hrest0, add_zero] at hQ0
  simp only [↓reduceIte, hi2_ne.symm, hu0, boolToZ2_true, one_mul] at hQ0
  have hv_eq : lam (b i2 * b k0 * b l0) + boolToZ2 (u (gIdx 0 i2)) * lam (b i0 * b k0 * b l0) =
      lam ((b i2 + boolToZ2 (u (gIdx 0 i2)) • b i0) * b k0 * b l0) := by
    rw [add_mul, add_mul, map_add, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
  rw [hv_eq, h1] at hQ0
  exact one_ne_zero hQ0

private lemma galois_highEss_slot1 {m : ℕ} (hm : 2 ≤ m)
    (lam : GaloisField 2 m →ₗ[ZMod 2] ZMod 2) (u : Fin (3 * m) → Bool)
    (i0 i2 k0 l0 : Fin m) (hi2_ne : i2 ≠ i0) (hu0 : u (gIdx 1 i0) = true)
    (h1 : let b := gf2Basis m (by omega : 1 ≤ m)
          lam ((b i2 + boolToZ2 (u (gIdx 1 i2)) • b i0) * b k0 * b l0) = 1)
    (hQ0 : let b := gf2Basis m (by omega : 1 ≤ m)
           let Q : Finset (Fin (3 * m)) := {gIdx 1 i0, gIdx 1 i2, gIdx 0 k0, gIdx 2 l0}
           faceSum (zeroFace (Finset.univ \ Q))
             (boolDiff u (∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
               lam (b i * b k * b l) • monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m)))))) = 0) :
    False := by
  let b := gf2Basis m (by omega : 1 ≤ m)
  let Q : Finset (Fin (3 * m)) := {gIdx 1 i0, gIdx 1 i2, gIdx 0 k0, gIdx 2 l0}
  change lam ((b i2 + boolToZ2 (u (gIdx 1 i2)) • b i0) * b k0 * b l0) = 1 at h1
  change faceSum (zeroFace (Finset.univ \ Q))
    (boolDiff u (∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
      lam (b i * b k * b l) • monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m)))))) = 0 at hQ0
  have hQ_card : Q.card = 4 := by
    unfold Q
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, gIdx_eq_iff]
          exact ⟨fun ⟨_, h⟩ => hi2_ne h.symm, fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, gIdx_eq_iff]
          exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_singleton, gIdx_eq_iff]; exact fun ⟨h, _⟩ => absurd h (by decide)),
        Finset.card_singleton]
  simp_rw [boolDiff_sum, boolDiff_smul, faceSum_sum, faceSum_smul] at hQ0
  have hterm : ∀ i k l : Fin m,
      lam (b i * b k * b l) * faceSum (zeroFace (Finset.univ \ Q))
        (boolDiff u (monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m)))))) =
      if i = k0 ∧ l = l0 then
        if k = i2 then boolToZ2 (u (gIdx 1 i0)) * lam (b k0 * b i2 * b l0)
        else if k = i0 then boolToZ2 (u (gIdx 1 i2)) * lam (b k0 * b i0 * b l0)
        else 0
      else 0 := by
    intro i k l
    rw [faceSum_zeroFace_boolDiff_compl3 u Q _ hQ_card (gIdx_triple_card i k l)]
    by_cases hil : i = k0 ∧ l = l0
    · rcases hil with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      by_cases hk2 : k = i2
      · subst hk2; simp only [↓reduceIte]
        rw [Finset.sum_eq_single (gIdx 1 i0)]
        · have hQ' : Q = insert (gIdx 1 i0) {gIdx 0 i, gIdx 1 k, gIdx 2 l} := by
            ext z; simp only [Q, Finset.mem_insert, Finset.mem_singleton]; tauto
          have hnot : gIdx 1 i0 ∉ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, gIdx_eq_iff]
            exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨_, h⟩ => hi2_ne h.symm, fun ⟨h, _⟩ => absurd h (by decide)⟩
          have her : Q.erase (gIdx 1 i0) = {gIdx 0 i, gIdx 1 k, gIdx 2 l} := by rw [hQ', Finset.erase_insert hnot]
          have hmemQ : gIdx 1 i0 ∈ Q := by simp [Q]
          simp only [hmemQ, her, and_self, ↓reduceIte]; exact mul_comm _ _
        · intro t _ ht
          have hnot : ¬ (t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l}) := by
            rintro ⟨_, her⟩
            have hin : gIdx 1 i0 ∈ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by
              rw [← her]; exact Finset.mem_erase.mpr ⟨Ne.symm ht, by simp [Q]⟩
            rw [gIdx_mem_triple_iff] at hin
            rcases hin with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
            · exact absurd h (by decide)
            · exact hi2_ne h.symm
            · exact absurd h (by decide)
          simp only [hnot, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hk2, ↓reduceIte]
        by_cases hk0 : k = i0
        · subst hk0; simp only [↓reduceIte]
          rw [Finset.sum_eq_single (gIdx 1 i2)]
          · have hQ' : Q = insert (gIdx 1 i2) {gIdx 0 i, gIdx 1 k, gIdx 2 l} := by
              ext z; simp only [Q, Finset.mem_insert, Finset.mem_singleton]; tauto
            have hnot : gIdx 1 i2 ∉ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or, gIdx_eq_iff]
              exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨_, h⟩ => hi2_ne h, fun ⟨h, _⟩ => absurd h (by decide)⟩
            have her : Q.erase (gIdx 1 i2) = {gIdx 0 i, gIdx 1 k, gIdx 2 l} := by rw [hQ', Finset.erase_insert hnot]
            have hmemQ : gIdx 1 i2 ∈ Q := by simp [Q]
            simp only [hmemQ, her, and_self, ↓reduceIte]; exact mul_comm _ _
          · intro t _ ht
            have hnot : ¬ (t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l}) := by
              rintro ⟨_, her⟩
              have hin : gIdx 1 i2 ∈ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by
                rw [← her]; exact Finset.mem_erase.mpr ⟨Ne.symm ht, by simp [Q]⟩
              rw [gIdx_mem_triple_iff] at hin
              rcases hin with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
              · exact absurd h (by decide)
              · exact hi2_ne h
              · exact absurd h (by decide)
            simp only [hnot, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hk0, ↓reduceIte]
          have hs0 : (∑ t : Fin (3 * m), if t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l} then boolToZ2 (u t) else 0) = 0 := by
            refine Finset.sum_eq_zero fun t _ => ?_
            have hnot : ¬ (t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l}) := by
              rintro ⟨_, her⟩
              have hsub : ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) ⊆ Q := her ▸ Finset.erase_subset t Q
              have hin : gIdx 1 k ∈ Q := hsub (by simp)
              simp only [Q, Finset.mem_insert, Finset.mem_singleton, gIdx_eq_iff] at hin
              rcases hin with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · exact hk0 h
              · exact hk2 h
              · exact absurd h (by decide)
              · exact absurd h (by decide)
            simp only [hnot, ↓reduceIte]
          rw [hs0, mul_zero]
    · simp only [hil, ↓reduceIte]
      have hs0 : (∑ t : Fin (3 * m), if t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l} then boolToZ2 (u t) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        have hnot : ¬ (t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l}) := by
          rintro ⟨_, her⟩
          have hsub : ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) ⊆ Q := her ▸ Finset.erase_subset t Q
          have hi_in : gIdx 0 i ∈ Q := hsub (by simp)
          have hl_in : gIdx 2 l ∈ Q := hsub (by simp)
          simp only [Q, Finset.mem_insert, Finset.mem_singleton, gIdx_eq_iff] at hi_in hl_in
          have hi' : i = k0 := by rcases hi_in with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
          have hl' : l = l0 := by rcases hl_in with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> simp_all
          exact hil ⟨hi', hl'⟩
        simp only [hnot, ↓reduceIte]
      rw [hs0, mul_zero]
  simp_rw [hterm] at hQ0
  rw [Finset.sum_eq_single k0] at hQ0
  · have hcol : ∀ k : Fin m, (∑ l : Fin m,
        if k0 = k0 ∧ l = l0 then
          if k = i2 then boolToZ2 (u (gIdx 1 i0)) * lam (b k0 * b i2 * b l0)
          else if k = i0 then boolToZ2 (u (gIdx 1 i2)) * lam (b k0 * b i0 * b l0)
          else 0
        else 0) =
        if k = i2 then boolToZ2 (u (gIdx 1 i0)) * lam (b k0 * b i2 * b l0)
        else if k = i0 then boolToZ2 (u (gIdx 1 i2)) * lam (b k0 * b i0 * b l0)
        else 0 := fun k => by
      rw [Finset.sum_eq_single l0]
      · simp only [and_self, ↓reduceIte]
      · intro l _ hl; simp only [hl, and_false, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ l0) h
    have hsum_col : (∑ k : Fin m, ∑ l : Fin m,
        if k0 = k0 ∧ l = l0 then
          if k = i2 then boolToZ2 (u (gIdx 1 i0)) * lam (b k0 * b i2 * b l0)
          else if k = i0 then boolToZ2 (u (gIdx 1 i2)) * lam (b k0 * b i0 * b l0)
          else 0
        else 0) =
        ∑ k : Fin m,
          if k = i2 then boolToZ2 (u (gIdx 1 i0)) * lam (b k0 * b i2 * b l0)
          else if k = i0 then boolToZ2 (u (gIdx 1 i2)) * lam (b k0 * b i0 * b l0)
          else 0 := Finset.sum_congr rfl fun k _ => hcol k
    rw [hsum_col] at hQ0
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i2),
        ← Finset.add_sum_erase (Finset.univ.erase i2) _ (Finset.mem_erase.mpr ⟨hi2_ne.symm, Finset.mem_univ i0⟩)] at hQ0
    have hrest0 : ∑ k ∈ (Finset.univ.erase i2).erase i0,
        (if k = i2 then boolToZ2 (u (gIdx 1 i0)) * lam (b k0 * b i2 * b l0)
         else if k = i0 then boolToZ2 (u (gIdx 1 i2)) * lam (b k0 * b i0 * b l0)
         else 0) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hk0' : k ≠ i0 := (Finset.mem_erase.mp hk).1
        have hk2' : k ≠ i2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp only [hk0', hk2', ↓reduceIte]
    rw [hrest0, add_zero] at hQ0
    simp only [↓reduceIte, hi2_ne.symm, hu0, boolToZ2_true, one_mul] at hQ0
    have hv_eq : lam (b k0 * b i2 * b l0) + boolToZ2 (u (gIdx 1 i2)) * lam (b k0 * b i0 * b l0) =
        lam ((b i2 + boolToZ2 (u (gIdx 1 i2)) • b i0) * b k0 * b l0) := by
      have heq : (b i2 + boolToZ2 (u (gIdx 1 i2)) • b i0) * b k0 * b l0 =
          b k0 * b i2 * b l0 + boolToZ2 (u (gIdx 1 i2)) • (b k0 * b i0 * b l0) := by
        rw [add_mul, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]; congr 1
        · ring
        · congr 1; ring
      rw [heq, map_add, map_smul, smul_eq_mul]
    rw [hv_eq, h1] at hQ0
    exact one_ne_zero hQ0
  · intro i _ hi; exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by simp only [hi, false_and, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ k0) h

private lemma galois_highEss_slot2 {m : ℕ} (hm : 2 ≤ m)
    (lam : GaloisField 2 m →ₗ[ZMod 2] ZMod 2) (u : Fin (3 * m) → Bool)
    (i0 i2 k0 l0 : Fin m) (hi2_ne : i2 ≠ i0) (hu0 : u (gIdx 2 i0) = true)
    (h1 : let b := gf2Basis m (by omega : 1 ≤ m)
          lam ((b i2 + boolToZ2 (u (gIdx 2 i2)) • b i0) * b k0 * b l0) = 1)
    (hQ0 : let b := gf2Basis m (by omega : 1 ≤ m)
           let Q : Finset (Fin (3 * m)) := {gIdx 2 i0, gIdx 2 i2, gIdx 0 k0, gIdx 1 l0}
           faceSum (zeroFace (Finset.univ \ Q))
             (boolDiff u (∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
               lam (b i * b k * b l) • monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m)))))) = 0) :
    False := by
  let b := gf2Basis m (by omega : 1 ≤ m)
  let Q : Finset (Fin (3 * m)) := {gIdx 2 i0, gIdx 2 i2, gIdx 0 k0, gIdx 1 l0}
  change lam ((b i2 + boolToZ2 (u (gIdx 2 i2)) • b i0) * b k0 * b l0) = 1 at h1
  change faceSum (zeroFace (Finset.univ \ Q))
    (boolDiff u (∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
      lam (b i * b k * b l) • monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m)))))) = 0 at hQ0
  have hQ_card : Q.card = 4 := by
    unfold Q
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, gIdx_eq_iff]
          exact ⟨fun ⟨_, h⟩ => hi2_ne h.symm, fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, gIdx_eq_iff]
          exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_singleton, gIdx_eq_iff]; exact fun ⟨h, _⟩ => absurd h (by decide)),
        Finset.card_singleton]
  simp_rw [boolDiff_sum, boolDiff_smul, faceSum_sum, faceSum_smul] at hQ0
  have hterm : ∀ i k l : Fin m,
      lam (b i * b k * b l) * faceSum (zeroFace (Finset.univ \ Q))
        (boolDiff u (monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m)))))) =
      if i = k0 ∧ k = l0 then
        if l = i2 then boolToZ2 (u (gIdx 2 i0)) * lam (b k0 * b l0 * b i2)
        else if l = i0 then boolToZ2 (u (gIdx 2 i2)) * lam (b k0 * b l0 * b i0)
        else 0
      else 0 := by
    intro i k l
    rw [faceSum_zeroFace_boolDiff_compl3 u Q _ hQ_card (gIdx_triple_card i k l)]
    by_cases hik : i = k0 ∧ k = l0
    · rcases hik with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      by_cases hl2 : l = i2
      · subst hl2; simp only [↓reduceIte]
        rw [Finset.sum_eq_single (gIdx 2 i0)]
        · have hQ' : Q = insert (gIdx 2 i0) {gIdx 0 i, gIdx 1 k, gIdx 2 l} := by
            ext z; simp only [Q, Finset.mem_insert, Finset.mem_singleton]; tauto
          have hnot : gIdx 2 i0 ∉ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, gIdx_eq_iff]
            exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide), fun ⟨_, h⟩ => hi2_ne h.symm⟩
          have her : Q.erase (gIdx 2 i0) = {gIdx 0 i, gIdx 1 k, gIdx 2 l} := by rw [hQ', Finset.erase_insert hnot]
          have hmemQ : gIdx 2 i0 ∈ Q := by simp [Q]
          simp only [hmemQ, her, and_self, ↓reduceIte]; exact mul_comm _ _
        · intro t _ ht
          have hnot : ¬ (t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l}) := by
            rintro ⟨_, her⟩
            have hin : gIdx 2 i0 ∈ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by
              rw [← her]; exact Finset.mem_erase.mpr ⟨Ne.symm ht, by simp [Q]⟩
            rw [gIdx_mem_triple_iff] at hin
            rcases hin with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · exact hi2_ne h.symm
          simp only [hnot, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hl2, ↓reduceIte]
        by_cases hl0 : l = i0
        · subst hl0; simp only [↓reduceIte]
          rw [Finset.sum_eq_single (gIdx 2 i2)]
          · have hQ' : Q = insert (gIdx 2 i2) {gIdx 0 i, gIdx 1 k, gIdx 2 l} := by
              ext z; simp only [Q, Finset.mem_insert, Finset.mem_singleton]; tauto
            have hnot : gIdx 2 i2 ∉ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or, gIdx_eq_iff]
              exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide), fun ⟨_, h⟩ => hi2_ne h⟩
            have her : Q.erase (gIdx 2 i2) = {gIdx 0 i, gIdx 1 k, gIdx 2 l} := by rw [hQ', Finset.erase_insert hnot]
            have hmemQ : gIdx 2 i2 ∈ Q := by simp [Q]
            simp only [hmemQ, her, and_self, ↓reduceIte]; exact mul_comm _ _
          · intro t _ ht
            have hnot : ¬ (t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l}) := by
              rintro ⟨_, her⟩
              have hin : gIdx 2 i2 ∈ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) := by
                rw [← her]; exact Finset.mem_erase.mpr ⟨Ne.symm ht, by simp [Q]⟩
              rw [gIdx_mem_triple_iff] at hin
              rcases hin with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h (by decide)
              · exact absurd h (by decide)
              · exact hi2_ne h
            simp only [hnot, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hl0, ↓reduceIte]
          have hs0 : (∑ t : Fin (3 * m), if t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l} then boolToZ2 (u t) else 0) = 0 := by
            refine Finset.sum_eq_zero fun t _ => ?_
            have hnot : ¬ (t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l}) := by
              rintro ⟨_, her⟩
              have hsub : ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) ⊆ Q := her ▸ Finset.erase_subset t Q
              have hin : gIdx 2 l ∈ Q := hsub (by simp)
              simp only [Q, Finset.mem_insert, Finset.mem_singleton, gIdx_eq_iff] at hin
              rcases hin with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · exact hl0 h
              · exact hl2 h
              · exact absurd h (by decide)
              · exact absurd h (by decide)
            simp only [hnot, ↓reduceIte]
          rw [hs0, mul_zero]
    · simp only [hik, ↓reduceIte]
      have hs0 : (∑ t : Fin (3 * m), if t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l} then boolToZ2 (u t) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        have hnot : ¬ (t ∈ Q ∧ Q.erase t = {gIdx 0 i, gIdx 1 k, gIdx 2 l}) := by
          rintro ⟨_, her⟩
          have hsub : ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))) ⊆ Q := her ▸ Finset.erase_subset t Q
          have hi_in : gIdx 0 i ∈ Q := hsub (by simp)
          have hk_in : gIdx 1 k ∈ Q := hsub (by simp)
          simp only [Q, Finset.mem_insert, Finset.mem_singleton, gIdx_eq_iff] at hi_in hk_in
          have hi' : i = k0 := by rcases hi_in with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
          have hk' : k = l0 := by rcases hk_in with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> simp_all
          exact hik ⟨hi', hk'⟩
        simp only [hnot, ↓reduceIte]
      rw [hs0, mul_zero]
  simp_rw [hterm] at hQ0
  rw [Finset.sum_eq_single k0] at hQ0
  · rw [Finset.sum_eq_single l0] at hQ0
    · simp only [and_self, ↓reduceIte] at hQ0
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i2),
          ← Finset.add_sum_erase (Finset.univ.erase i2) _ (Finset.mem_erase.mpr ⟨hi2_ne.symm, Finset.mem_univ i0⟩)] at hQ0
      have hrest0 : ∑ l ∈ (Finset.univ.erase i2).erase i0,
          (if l = i2 then boolToZ2 (u (gIdx 2 i0)) * lam (b k0 * b l0 * b i2)
           else if l = i0 then boolToZ2 (u (gIdx 2 i2)) * lam (b k0 * b l0 * b i0)
           else 0) = 0 :=
        Finset.sum_eq_zero fun l hl => by
          have hl0' : l ≠ i0 := (Finset.mem_erase.mp hl).1
          have hl2' : l ≠ i2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp only [hl0', hl2', ↓reduceIte]
      rw [hrest0, add_zero] at hQ0
      simp only [↓reduceIte, hi2_ne.symm, hu0, boolToZ2_true, one_mul] at hQ0
      have hv_eq : lam (b k0 * b l0 * b i2) + boolToZ2 (u (gIdx 2 i2)) * lam (b k0 * b l0 * b i0) =
          lam ((b i2 + boolToZ2 (u (gIdx 2 i2)) • b i0) * b k0 * b l0) := by
        have heq : (b i2 + boolToZ2 (u (gIdx 2 i2)) • b i0) * b k0 * b l0 =
            b k0 * b l0 * b i2 + boolToZ2 (u (gIdx 2 i2)) • (b k0 * b l0 * b i0) := by
          rw [add_mul, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]; congr 1
          · ring
          · congr 1; ring
        rw [heq, map_add, map_smul, smul_eq_mul]
      rw [hv_eq, h1] at hQ0
      exact one_ne_zero hQ0
    · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp only [hk, and_false, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ l0) h
  · intro i _ hi; exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by simp only [hi, false_and, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ k0) h

/-- **FLAGSHIP 8A (Minimal-Variable Multi-Output `MC ≥ 4m - 3 = D + m`, `MCCircuit`):**
    For EVERY `m ≥ 2`, EVERY unrestricted `MCCircuit (3 * m) m` computing `galoisHodgeDet3Target m hm`
    (degree `D = 3m - 3`, `N = 3m = D + 3`, `r = m` outputs) requires **`4 * m - 3 ≤ C.mcSize`**! -/
theorem galoisHodgeDet3Target_mc_ge (m : ℕ) (hm : 2 ≤ m)
    (C : MCCircuit (3 * m) m) (hC : C.computes (galoisHodgeDet3Target m hm)) :
    4 * m - 3 ≤ C.mcSize := by
  have hbound : (3 * m - 3) + m = 4 * m - 3 := by omega
  rw [← hbound]
  let b := gf2Basis m (by omega : 1 ≤ m)
  refine mc_ge_add_of_s1_obstruction (by omega : 1 ≤ 3 * m) (by omega : 2 ≤ 3 * m - 3)
    (by omega : 1 ≤ m) (galoisHodgeDet3Target m hm) ?_ ?_ ?_ C hC
  · intro j
    rw [galoisHodgeDet3Target_z2 m hm j]
    unfold galoisHodgeDet3Poly
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (monom_mem_polyLe _ ?_)
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, gIdx_triple_card]
  · intro c hc ℓ hℓ hmem
    let lam : GaloisField 2 m →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun α => ∑ j : Fin m, c j * b.repr α j
        map_add' := fun α₁ α₂ => by
          simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r α => by
          simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    obtain ⟨j0, hlam_b0⟩ := galois_lam_ne_zero hm c hc
    have hHc := galois_comb_eq hm c
    dsimp only [b, lam] at hHc hlam_b0
    rw [hHc] at hmem
    obtain ⟨idx0, hidx0⟩ : ∃ idx0 : Fin (3 * m), ℓ idx0 = 1 := by
      by_contra hnone; push Not at hnone
      apply hℓ; funext idx
      rcases z2_eq_zero_or_one (ℓ idx) with h0 | h1
      · exact h0
      · exact absurd h1 (hnone idx)
    obtain ⟨slot, i0, rfl⟩ := exists_gIdx hm idx0
    let uSlot : GaloisField 2 m := ∑ i : Fin m, ℓ (gIdx slot i) • b i
    have huSlot_ne : uSlot ≠ 0 := by
      intro h0
      have hi0 := congrArg (fun α => b.repr α i0) h0
      have hsum_apply : ∀ (s : Finset (Fin m)) (f : Fin m → Fin m →₀ ZMod 2),
          (∑ i ∈ s, f i) i0 = ∑ i ∈ s, f i i0 := fun s f => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
      rw [map_zero, map_sum, hsum_apply] at hi0
      have hterm0 : ∀ i : Fin m, (b.repr (ℓ (gIdx slot i) • b i)) i0 = if i = i0 then ℓ (gIdx slot i0) else 0 := fun i => by
        rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul]
        by_cases h : i = i0
        · subst h; rw [Finsupp.single_eq_same, mul_one]; simp only [↓reduceIte]
        · rw [Finsupp.single_eq_of_ne (Ne.symm h), mul_zero]; simp only [h, ↓reduceIte]
      simp_rw [hterm0] at hi0
      rw [Finset.sum_ite_eq' Finset.univ i0] at hi0
      simp only [Finset.mem_univ, ↓reduceIte, hidx0, Finsupp.coe_zero, Pi.zero_apply] at hi0
      exact one_ne_zero hi0
    obtain ⟨k0, l0, hkl_one⟩ := exists_basis_pair_mul_one hm lam hlam_b0 huSlot_ne
    have hpair_zero : ∀ p q : Fin (3 * m), p ≠ q →
        faceSum (zeroFace (Finset.univ \ {p, q}))
          (evalLin ℓ * ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            lam (b i * b k * b l) • monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m))))) = 0 := by
      intro p q hpq
      refine faceSum_eq_zero_of_mem_polyLe _ hmem ?_
      simp only [zeroFace, CoordFace.dim]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_pair hpq]; omega
    fin_cases slot
    · exact galois_noDiv_slot0 hm lam ℓ k0 l0 hkl_one (hpair_zero _ _ (gIdx_ne_of_slot_ne (by decide) k0 l0))
    · exact galois_noDiv_slot1 hm lam ℓ k0 l0 hkl_one (hpair_zero _ _ (gIdx_ne_of_slot_ne (by decide) k0 l0))
    · exact galois_noDiv_slot2 hm lam ℓ k0 l0 hkl_one (hpair_zero _ _ (gIdx_ne_of_slot_ne (by decide) k0 l0))
  · intro c hc W hW
    have hpos : 0 < Module.finrank (ZMod 2) W := by omega
    have hne : W ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hpos; omega
    obtain ⟨vW, hvW_mem, hvW_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let u : Fin (3 * m) → Bool := fun idx => z2ToBool (vW idx)
    have hu_vec : (fun idx => boolToZ2 (u idx)) = vW := funext fun idx => boolToZ2_z2ToBool (vW idx)
    obtain ⟨idx0, hidx0⟩ : ∃ idx0 : Fin (3 * m), u idx0 = true := by
      by_contra hnone; push Not at hnone
      apply hvW_ne; funext idx
      have hi : u idx = false := by cases h : u idx <;> simp_all
      have := congrFun hu_vec idx; simpa [hi] using this.symm
    refine ⟨u, hu_vec.symm ▸ hvW_mem, ?_⟩
    intro hmem
    let lam : GaloisField 2 m →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun α => ∑ j : Fin m, c j * b.repr α j
        map_add' := fun α₁ α₂ => by
          simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r α => by
          simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    obtain ⟨j0, hlam_b0⟩ := galois_lam_ne_zero hm c hc
    have hHc := galois_comb_eq hm c
    dsimp only [b, lam] at hHc hlam_b0
    rw [hHc] at hmem
    obtain ⟨slot, i0, rfl⟩ := exists_gIdx hm idx0
    let i2 : Fin m := if i0.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hi2_ne : i2 ≠ i0 := by
      intro h
      by_cases h0 : i0.1 = 0
      · have := congrArg Fin.val h; simp [i2, h0] at this
      · have := congrArg Fin.val h; simp [i2, h0] at this; exact h0 this.symm
    let vMix : GaloisField 2 m := b i2 + boolToZ2 (u (gIdx slot i2)) • b i0
    have hvMix_ne : vMix ≠ 0 := by
      intro h0
      have hi2_c := congrArg (fun α => b.repr α i2) h0
      simp only [vMix, map_add, map_smul, map_zero, Module.Basis.repr_self, Finsupp.coe_add,
        Finsupp.coe_smul, Finsupp.coe_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        Finsupp.single_eq_same] at hi2_c
      have hne0 : (Finsupp.single i0 (1 : ZMod 2)) i2 = 0 := Finsupp.single_eq_of_ne hi2_ne
      rw [hne0, mul_zero, add_zero] at hi2_c
      exact one_ne_zero hi2_c
    obtain ⟨k0, l0, hkl_one⟩ := exists_basis_pair_mul_one hm lam hlam_b0 hvMix_ne
    have hQ_zero : ∀ Q : Finset (Fin (3 * m)), Q.card = 4 →
        faceSum (zeroFace (Finset.univ \ Q))
          (boolDiff u (∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m,
            lam (b i * b k * b l) • monom (Finset.univ \ ({gIdx 0 i, gIdx 1 k, gIdx 2 l} : Finset (Fin (3 * m)))))) = 0 := by
      intro Q hQ
      refine faceSum_eq_zero_of_mem_polyLe _ hmem ?_
      simp only [zeroFace, CoordFace.dim]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hQ]; omega
    fin_cases slot
    · have hQ_card : ({gIdx 0 i0, gIdx 0 i2, gIdx 1 k0, gIdx 2 l0} : Finset (Fin (3 * m))).card = 4 := by
        rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or, gIdx_eq_iff]
              exact ⟨fun ⟨_, h⟩ => hi2_ne h.symm, fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide)⟩),
            gIdx_triple_card i2 k0 l0]
      exact galois_highEss_slot0 hm lam u i0 i2 k0 l0 hi2_ne hidx0 hkl_one (hQ_zero _ hQ_card)
    · have hQ_card : ({gIdx 1 i0, gIdx 1 i2, gIdx 0 k0, gIdx 2 l0} : Finset (Fin (3 * m))).card = 4 := by
        rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or, gIdx_eq_iff]
              exact ⟨fun ⟨_, h⟩ => hi2_ne h.symm, fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide)⟩),
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or, gIdx_eq_iff]
              exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide)⟩),
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_singleton, gIdx_eq_iff]; exact fun ⟨h, _⟩ => absurd h (by decide)),
            Finset.card_singleton]
      exact galois_highEss_slot1 hm lam u i0 i2 k0 l0 hi2_ne hidx0 hkl_one (hQ_zero _ hQ_card)
    · have hQ_card : ({gIdx 2 i0, gIdx 2 i2, gIdx 0 k0, gIdx 1 l0} : Finset (Fin (3 * m))).card = 4 := by
        rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or, gIdx_eq_iff]
              exact ⟨fun ⟨_, h⟩ => hi2_ne h.symm, fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide)⟩),
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or, gIdx_eq_iff]
              exact ⟨fun ⟨h, _⟩ => absurd h (by decide), fun ⟨h, _⟩ => absurd h (by decide)⟩),
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_singleton, gIdx_eq_iff]; exact fun ⟨h, _⟩ => absurd h (by decide)),
            Finset.card_singleton]
      exact galois_highEss_slot2 hm lam u i0 i2 k0 l0 hi2_ne hidx0 hkl_one (hQ_zero _ hQ_card)

/-- **FLAGSHIP 8B (Full-`B₂` Transfer for `galoisHodgeDet3Target m`):** -/
theorem galoisHodgeDet3Target_b2_nl_ge (m : ℕ) (hm : 2 ≤ m)
    (B : B2Circuit (3 * m) m) (hB : B.computes (galoisHodgeDet3Target m hm)) :
    4 * m - 3 ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  refine galoisHodgeDet3Target_mc_ge m hm (b2Circuit_to_mcCircuit B) fun x => ?_
  rw [b2Circuit_to_mcCircuit_eval, hB x]

end GaloisHodgeDet3

/-! ## Section 4.2: Sharpness Rim Walls 43A, 43B, & 43C -/

section RimWalls

/-- Build `k` disjoint quadratic pair gates `u_i = x_{2i} ∧ x_{2i+1}` (`i < k`) on `2 * k` inputs. -/
private def pairGatesProg (k : ℕ) : ∀ (j : ℕ), j ≤ k → MCProgram (2 * k) j
  | 0, _ => MCProgram.nil
  | j + 1, hj =>
      let prev := pairGatesProg k j (by omega)
      let g : MCGate (2 * k + j) := ⟨mcAffVar ⟨2 * j, by omega⟩, mcAffVar ⟨2 * j + 1, by omega⟩⟩
      MCProgram.snoc prev g

private lemma pairGatesProg_eval_gate (k : ℕ) :
    ∀ (j : ℕ) (hj : j ≤ k) (i : Fin j) (x : Fin (2 * k) → Bool),
      boolToZ2 ((pairGatesProg k j hj).evalWires x ⟨2 * k + i.1, by omega⟩) =
        boolToZ2 (x ⟨2 * i.1, by omega⟩) * boolToZ2 (x ⟨2 * i.1 + 1, by omega⟩)
  | 0, _, i, _ => Fin.elim0 i
  | j + 1, hj, i, x => by
      by_cases hi : i.1 = j
      · have hlast : (⟨2 * k + i.1, by omega⟩ : Fin (2 * k + (j + 1))) = Fin.last (2 * k + j) := by
          ext; simp [Fin.last, hi]
        rw [hlast]
        simp only [pairGatesProg, MCProgram.evalWires]
        have hsnoc := congrArg boolToZ2 (Fin.snoc_last (α := fun _ => Bool)
          ((mcAffVar (⟨2 * j, by omega⟩ : Fin (2 * k + j))).eval ((pairGatesProg k j (by omega)).evalWires x) &&
           (mcAffVar (⟨2 * j + 1, by omega⟩ : Fin (2 * k + j))).eval ((pairGatesProg k j (by omega)).evalWires x))
          ((pairGatesProg k j (by omega)).evalWires x))
        rw [hsnoc, boolToZ2_and]
        have heval_var : ∀ (m : ℕ) (v : Fin m → Bool) (idx : Fin m),
            boolToZ2 ((mcAffVar idx).eval v) = boolToZ2 (v idx) := fun m v idx => by
          rw [mcAffine_eval_z2]; simp only [mcAffVar, boolToZ2_false, zero_add]
          rw [Finset.sum_eq_single idx]
          · simp
          · intro a _ ha; simp [beq_false_of_ne ha]
          · intro h; exact absurd (Finset.mem_univ idx) h
        rw [heval_var, heval_var]
        have h1 : (⟨2 * j, by omega⟩ : Fin (2 * k + j)) = Fin.castAdd j ⟨2 * j, by omega⟩ := rfl
        have h2 : (⟨2 * j + 1, by omega⟩ : Fin (2 * k + j)) = Fin.castAdd j ⟨2 * j + 1, by omega⟩ := rfl
        rw [h1, h2, mcProgram_input_wire, mcProgram_input_wire]
        simp [hi]
      · have hilt : i.1 < j := by omega
        have hcs : (⟨2 * k + i.1, by omega⟩ : Fin (2 * k + (j + 1))) =
            (⟨2 * k + i.1, by omega⟩ : Fin (2 * k + j)).castSucc := by ext; simp
        rw [hcs]
        simp only [pairGatesProg, MCProgram.evalWires, Fin.snoc_castSucc]
        exact pairGatesProg_eval_gate k j (by omega) ⟨i.1, hilt⟩ x

/-- Output wire selector for `prodAffProg` after `t` multiplication steps. -/
private def prodAffOut {N g0 : ℕ} (m : ℕ) (fac : Fin (m + 1) → MCAffine (N + g0)) :
    ∀ (t : ℕ), MCAffine (N + (g0 + t))
  | 0 => (fac 0).castLen (by omega)
  | t + 1 => mcAffVar (Fin.last (N + (g0 + t)))

/-- Chain-multiply affine combinations `fac 0, fac 1, ..., fac m` of wires from a base `g0`-gate program
    using `m` additional AND gates (`m + 1` factors total). -/
private def prodAffProg {N g0 : ℕ} (base : MCProgram N g0)
    (m : ℕ) (fac : Fin (m + 1) → MCAffine (N + g0)) :
    ∀ (t : ℕ), t ≤ m → MCProgram N (g0 + t)
  | 0, _ => base
  | t + 1, ht =>
      let prev := prodAffProg base m fac t (by omega)
      let leftAff : MCAffine (N + (g0 + t)) := prodAffOut m fac t
      let rightAff : MCAffine (N + (g0 + t)) :=
        ⟨(fac ⟨t + 1, by omega⟩).const, fun idx =>
          if h : idx.1 < N + g0 then (fac ⟨t + 1, by omega⟩).mask ⟨idx.1, h⟩ else false⟩
      MCProgram.snoc prev ⟨leftAff, rightAff⟩

private lemma prodAffProg_wire_eq_base {N g0 : ℕ} (base : MCProgram N g0)
    (m : ℕ) (fac : Fin (m + 1) → MCAffine (N + g0)) :
    ∀ (t : ℕ) (ht : t ≤ m) (x : Fin N → Bool) (idx : Fin (N + g0)),
      (prodAffProg base m fac t ht).evalWires x ⟨idx.1, by omega⟩ = base.evalWires x idx
  | 0, _, _, _ => rfl
  | t + 1, ht, x, idx => by
      have hcs : (⟨idx.1, by omega⟩ : Fin (N + (g0 + (t + 1)))) =
          (⟨idx.1, by omega⟩ : Fin (N + (g0 + t))).castSucc := by ext; simp
      rw [hcs]
      simp only [prodAffProg, MCProgram.evalWires, Fin.snoc_castSucc]
      exact prodAffProg_wire_eq_base base m fac t (by omega) x idx

private lemma prodAffProg_eval {N g0 : ℕ} (base : MCProgram N g0)
    (m : ℕ) (fac : Fin (m + 1) → MCAffine (N + g0)) :
    ∀ (t : ℕ) (ht : t ≤ m) (x : Fin N → Bool),
      boolToZ2 ((prodAffOut m fac t).eval ((prodAffProg base m fac t ht).evalWires x)) =
        ∏ i : Fin (t + 1), boolToZ2 ((fac ⟨i.1, by omega⟩).eval (base.evalWires x))
  | 0, _, x => by
      rw [Fin.prod_univ_one]
      simp only [prodAffOut, prodAffProg]
      have h := mcAffine_castLen_eval_eq (by omega : N + g0 = N + (g0 + 0)) (fac 0)
        (base.evalWires x) (base.evalWires x) (fun _ => rfl)
      rw [h]; rfl
  | t + 1, ht, x => by
      have ih := prodAffProg_eval base m fac t (by omega) x
      let prev := prodAffProg base m fac t (by omega)
      let leftAff : MCAffine (N + (g0 + t)) := prodAffOut m fac t
      let rightAff : MCAffine (N + (g0 + t)) :=
        ⟨(fac ⟨t + 1, by omega⟩).const, fun idx =>
          if h : idx.1 < N + g0 then (fac ⟨t + 1, by omega⟩).mask ⟨idx.1, h⟩ else false⟩
      have hright : rightAff.eval (prev.evalWires x) = (fac ⟨t + 1, by omega⟩).eval (base.evalWires x) := by
        apply boolToZ2_injective
        rw [mcAffine_eval_z2, mcAffine_eval_z2]
        simp only [rightAff]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun idx : Fin (N + (g0 + t)) => idx.1 < N + g0)]
        have hhi : ∑ idx ∈ Finset.univ.filter (fun idx : Fin (N + (g0 + t)) => ¬ idx.1 < N + g0),
            boolToZ2 (if h : idx.1 < N + g0 then (fac ⟨t + 1, by omega⟩).mask ⟨idx.1, h⟩ else false) *
              boolToZ2 (prev.evalWires x idx) = 0 :=
          Finset.sum_eq_zero fun idx hidx => by simp [(Finset.mem_filter.mp hidx).2]
        rw [hhi, add_zero]
        refine Finset.sum_bij (fun idx hidx => (⟨idx.1, (Finset.mem_filter.mp hidx).2⟩ : Fin (N + g0)))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun idx _ => ⟨⟨idx.1, by omega⟩, by simp [idx.isLt], Fin.ext rfl⟩)
          (fun idx hidx => by
            have hlt := (Finset.mem_filter.mp hidx).2
            simp only [hlt, ↓reduceDIte]
            congr 2
            exact prodAffProg_wire_eq_base base m fac t (by omega) x ⟨idx.1, hlt⟩)
      have hlast : (mcAffVar (Fin.last (N + (g0 + t)))).eval ((MCProgram.snoc prev ⟨leftAff, rightAff⟩).evalWires x) =
          (leftAff.eval (prev.evalWires x) && rightAff.eval (prev.evalWires x)) := by
        apply boolToZ2_injective
        rw [mcAffine_eval_z2]
        simp only [mcAffVar, boolToZ2_false, zero_add]
        rw [Finset.sum_eq_single (Fin.last (N + (g0 + t)))]
        · simp only [beq_self_eq_true, boolToZ2_true, one_mul, MCProgram.evalWires]
          exact congrArg boolToZ2 (Fin.snoc_last (α := fun _ => Bool)
            (leftAff.eval (prev.evalWires x) && rightAff.eval (prev.evalWires x)) (prev.evalWires x))
        · intro idx _ hne; simp [beq_false_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Fin.prod_univ_castSucc]
      change boolToZ2 ((mcAffVar (Fin.last (N + (g0 + t)))).eval
        ((MCProgram.snoc prev ⟨leftAff, rightAff⟩).evalWires x)) = _
      rw [hlast, boolToZ2_and, ih, hright]; rfl

/-- **RIM WALL 43A (Sharpness of `N ≥ D + 3` for `s = 1`):**
    For EVERY `k ≥ 2`, there exists an EXPLICIT `(2 * k - 2)`-AND circuit (`s = 1`, `D = 2k - 2 = N - 2`)
    on `2 * k` variables computing a degree-`(2k - 2)` function whose Hodge-dual 2-form on
    complementary `(2k - 2)`-faces is the FULL-RANK symplectic form `∑_{i < k} e_{2i} ∧ e_{2i+1}`
    (symplectic rank `2k = N`, proving `s = 1` CANNOT obstruct `Λ^{N-2}`)! -/
theorem rimWall43A_lambda_N_sub_2_full_rank (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : MCCircuit (2 * k) 1,
      C.mcSize = 2 * k - 2 ∧
      (fun x => boolToZ2 (C.eval x 0)) ∈ PolyLe (2 * k) (2 * k - 2) ∧
      ∀ a b : Fin (2 * k), a < b →
        faceSum (zeroFace ((Finset.univ.erase a).erase b)) (fun x => boolToZ2 (C.eval x 0)) =
          if a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then 1 else 0 := by
  let base := pairGatesProg k k (le_refl k)
  let m := k - 2
  let fac : Fin (m + 1) → MCAffine (2 * k + k) := fun i =>
    mcAffAdd (mcAffVar ⟨2 * k + i.1, by omega⟩) (mcAffVar ⟨2 * k + (k - 1), by omega⟩)
  let P := prodAffProg base m fac m (le_refl m)
  let outAff := prodAffOut m fac m
  let C : MCCircuit (2 * k) 1 := ⟨k + m, P, fun _ => outAff⟩
  have heval_C : ∀ x : Fin (2 * k) → Bool,
      boolToZ2 (C.eval x 0) =
        ∏ i : Fin (k - 1),
          (boolToZ2 (x ⟨2 * i.1, by omega⟩) * boolToZ2 (x ⟨2 * i.1 + 1, by omega⟩) +
           boolToZ2 (x ⟨2 * (k - 1), by omega⟩) * boolToZ2 (x ⟨2 * (k - 1) + 1, by omega⟩)) := by
    intro x
    change boolToZ2 (outAff.eval (P.evalWires x)) = _
    rw [prodAffProg_eval base m fac m (le_refl m) x]
    have hm1 : m + 1 = k - 1 := by omega
    refine Fintype.prod_equiv (finCongr hm1) _ _ fun i => ?_
    have heval_var : ∀ (v : Fin (2 * k + k) → Bool) (idx : Fin (2 * k + k)),
        boolToZ2 ((mcAffVar idx).eval v) = boolToZ2 (v idx) := fun v idx => by
      rw [mcAffine_eval_z2]; simp only [mcAffVar, boolToZ2_false, zero_add]
      rw [Finset.sum_eq_single idx]
      · simp
      · intro j _ hj; simp [beq_false_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ idx) h
    have heval_add : ∀ (v : Fin (2 * k + k) → Bool) (L₁ L₂ : MCAffine (2 * k + k)),
        boolToZ2 ((mcAffAdd L₁ L₂).eval v) = boolToZ2 (L₁.eval v) + boolToZ2 (L₂.eval v) := fun v L₁ L₂ => by
      simp only [mcAffine_eval_z2, mcAffAdd, boolToZ2_xor]
      simp_rw [add_mul, Finset.sum_add_distrib]; ring
    simp only [fac, heval_add, heval_var]
    have h1 := pairGatesProg_eval_gate k k (le_refl k) ⟨i.1, by omega⟩ x
    have h2 := pairGatesProg_eval_gate k k (le_refl k) ⟨k - 1, by omega⟩ x
    simpa [finCongr] using congrArg₂ (· + ·) h1 h2
  let pairSet (j : Fin k) : Finset (Fin (2 * k)) := {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩}
  have hpair_card : ∀ j : Fin k, (pairSet j).card = 2 := fun j =>
    Finset.card_pair (fun h => by have := congrArg Fin.val h; simp at this)
  have hpair_disj : ∀ (i₁ i₂ : Fin (k - 1)), i₁ ≠ i₂ →
      Disjoint (pairSet ⟨i₁.1, by omega⟩) (pairSet ⟨i₂.1, by omega⟩) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hz1 hz2
    exact hne (Fin.ext (by omega))
  have hC_expand : (fun x => boolToZ2 (C.eval x 0)) =
      ∑ S ∈ (Finset.univ : Finset (Fin (k - 1))).powerset,
        monom (S.biUnion (fun i => pairSet ⟨i.1, by omega⟩) ∪
          if S = Finset.univ then ∅ else pairSet ⟨k - 1, by omega⟩) := by
    funext x
    rw [heval_C x, Finset.prod_add]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hprod_S : ∏ i ∈ S, (boolToZ2 (x ⟨2 * i.1, by omega⟩) * boolToZ2 (x ⟨2 * i.1 + 1, by omega⟩)) =
        monom (S.biUnion fun i => pairSet ⟨i.1, by omega⟩) x := by
      unfold monom
      rw [Finset.prod_biUnion (fun i₁ _ i₂ _ hne => hpair_disj i₁ i₂ hne)]
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold pairSet
      rw [Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_singleton]
    rw [hprod_S]
    by_cases hSu : S = Finset.univ
    · subst hSu; simp
    · simp only [hSu, ↓reduceIte]
      have hne_diff : (Finset.univ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h; apply hSu
        exact Finset.eq_univ_iff_forall.mpr fun i => by
          by_contra hi
          have : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
          rw [h] at this; exact Finset.notMem_empty i this
      have hpow : ∏ _i ∈ Finset.univ \ S,
          (boolToZ2 (x ⟨2 * (k - 1), by omega⟩) * boolToZ2 (x ⟨2 * (k - 1) + 1, by omega⟩)) =
          monom (pairSet ⟨k - 1, by omega⟩) x := by
        rw [Finset.prod_const]
        have hpos : 0 < (Finset.univ \ S).card := Finset.card_pos.mpr hne_diff
        have hpow_z2 : ∀ (a : ZMod 2) (n : ℕ), 0 < n → a ^ n = a := fun a n hn => by
          rcases z2_eq_zero_or_one a with rfl | rfl
          · exact zero_pow (by omega)
          · exact one_pow n
        rw [hpow_z2 _ _ hpos]
        unfold monom pairSet
        rw [Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_singleton]
      rw [hpow]
      have hdisj : Disjoint (S.biUnion fun i => pairSet ⟨i.1, by omega⟩) (pairSet ⟨k - 1, by omega⟩) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hz1
        simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hzi hz2
        have := i.isLt; omega
      unfold monom; rw [Finset.prod_union hdisj]
  have hcard_bi : ∀ S : Finset (Fin (k - 1)), (S.biUnion (fun i => pairSet ⟨i.1, by omega⟩)).card = 2 * S.card := fun S => by
    rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne => hpair_disj i₁ i₂ hne)]
    simp [hpair_card, mul_comm]
  have hS_card_le : ∀ S : Finset (Fin (k - 1)),
      (S.biUnion (fun i => pairSet ⟨i.1, by omega⟩) ∪
        if S = Finset.univ then ∅ else pairSet ⟨k - 1, by omega⟩).card ≤ 2 * k - 2 := by
    intro S
    by_cases hSu : S = Finset.univ
    · subst hSu
      simp only [↓reduceIte, Finset.union_empty, hcard_bi, Finset.card_univ, Fintype.card_fin]; omega
    · simp only [hSu, ↓reduceIte]
      have hcard_lt : S.card < k - 1 := by
        have hss : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hSu
        simpa using Finset.card_lt_card hss
      calc (S.biUnion (fun i => pairSet ⟨i.1, by omega⟩) ∪ pairSet ⟨k - 1, by omega⟩).card
          ≤ (S.biUnion (fun i => pairSet ⟨i.1, by omega⟩)).card + (pairSet ⟨k - 1, by omega⟩).card :=
            Finset.card_union_le _ _
        _ = 2 * S.card + 2 := by rw [hcard_bi, hpair_card]
        _ ≤ 2 * k - 2 := by omega
  refine ⟨C, by dsimp only [C, m]; omega, ?_, ?_⟩
  · rw [hC_expand]
    exact Submodule.sum_mem _ fun S _ => monom_mem_polyLe _ (hS_card_le S)
  · intro a b hab
    rw [hC_expand, faceSum_sum]
    simp_rw [faceSum_zeroFace_monom_eq_ite]
    have hmatch : ∀ S : Finset (Fin (k - 1)),
        (S.biUnion (fun i => pairSet ⟨i.1, by omega⟩) ∪
          if S = Finset.univ then ∅ else pairSet ⟨k - 1, by omega⟩) =
        (Finset.univ.erase a).erase b ↔
          (a.1 % 2 = 0 ∧ b.1 = a.1 + 1 ∧
            ((a.1 / 2 = k - 1 ∧ S = Finset.univ) ∨
             ∃ j : Fin (k - 1), a.1 / 2 = j.1 ∧ S = Finset.univ.erase j)) := by
      intro S
      have hcard_ab : ((Finset.univ.erase a).erase b).card = 2 * k - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne_of_gt hab, Finset.mem_univ b⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]; omega
      constructor
      · intro heq
        have hnot_a : a ∉ S.biUnion (fun i => pairSet ⟨i.1, by omega⟩) ∪
            (if S = Finset.univ then ∅ else pairSet ⟨k - 1, by omega⟩) := by
          rw [heq]; simp
        have hnot_b : b ∉ S.biUnion (fun i => pairSet ⟨i.1, by omega⟩) ∪
            (if S = Finset.univ then ∅ else pairSet ⟨k - 1, by omega⟩) := by
          rw [heq]; simp
        by_cases hSu : S = Finset.univ
        · subst hSu
          simp only [↓reduceIte, Finset.union_empty, Finset.mem_biUnion, Finset.mem_univ, true_and,
            not_exists] at hnot_a hnot_b
          have ha_ge : 2 * (k - 1) ≤ a.1 := by
            by_contra hlt; push Not at hlt
            apply hnot_a ⟨a.1 / 2, by omega⟩
            simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
          have hb_ge : 2 * (k - 1) ≤ b.1 := by
            by_contra hlt; push Not at hlt
            apply hnot_b ⟨b.1 / 2, by omega⟩
            simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
          have hab' : a.1 < b.1 := hab
          have hb_lt : b.1 < 2 * k := b.isLt
          refine ⟨by omega, by omega, Or.inl ⟨by omega, rfl⟩⟩
        · simp only [hSu, ↓reduceIte] at heq hnot_a hnot_b
          have hcard_S : S.card = k - 2 := by
            have h1 := congrArg Finset.card heq
            rw [hcard_ab] at h1
            have hle1 : (S.biUnion (fun i => pairSet ⟨i.1, by omega⟩) ∪ pairSet ⟨k - 1, by omega⟩).card ≤ 2 * S.card + 2 :=
              le_trans (Finset.card_union_le _ _) (by rw [hcard_bi, hpair_card])
            have hlt : S.card < k - 1 := by
              simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSu)
            omega
          have hdiff1 : (Finset.univ \ S).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard_S]; omega
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hdiff1
          have hS_er : S = Finset.univ.erase j := by
            ext i
            have hi : i ∈ Finset.univ \ S ↔ i = j := by rw [hj, Finset.mem_singleton]
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, and_true] at hi ⊢
            tauto
          have ha_in : a ∈ pairSet ⟨j.1, by omega⟩ := by
            by_contra hna
            have ha_lt : a.1 < 2 * (k - 1) := by
              by_contra hge; push Not at hge
              apply hnot_a; rw [Finset.mem_union]; right
              simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
              have := a.isLt; omega
            have ha_j : a.1 / 2 ≠ j.1 := by
              intro hdiv; apply hna
              simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
            apply hnot_a; rw [Finset.mem_union]; left
            refine Finset.mem_biUnion.mpr ⟨⟨a.1 / 2, by omega⟩, ?_, ?_⟩
            · rw [hS_er]; exact Finset.mem_erase.mpr ⟨fun h => ha_j (congrArg Fin.val h), Finset.mem_univ _⟩
            · simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
          have hb_in : b ∈ pairSet ⟨j.1, by omega⟩ := by
            by_contra hnb
            have hb_lt : b.1 < 2 * (k - 1) := by
              by_contra hge; push Not at hge
              apply hnot_b; rw [Finset.mem_union]; right
              simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
              have := b.isLt; omega
            have hb_j : b.1 / 2 ≠ j.1 := by
              intro hdiv; apply hnb
              simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
            apply hnot_b; rw [Finset.mem_union]; left
            refine Finset.mem_biUnion.mpr ⟨⟨b.1 / 2, by omega⟩, ?_, ?_⟩
            · rw [hS_er]; exact Finset.mem_erase.mpr ⟨fun h => hb_j (congrArg Fin.val h), Finset.mem_univ _⟩
            · simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ha_in hb_in
          have hab' : a.1 < b.1 := hab
          refine ⟨by omega, by omega, Or.inr ⟨j, by omega, hS_er⟩⟩
      · rintro ⟨ha_ev, hb_eq, ⟨ha_div, rfl⟩ | ⟨j, ha_div, rfl⟩⟩
        · simp only [↓reduceIte, Finset.union_empty]
          ext z
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
            pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          constructor
          · rintro ⟨i, hzi⟩
            have := i.isLt; constructor <;> omega
          · rintro ⟨hzb, hza⟩
            have := z.isLt
            refine ⟨⟨z.1 / 2, by omega⟩, by dsimp only; omega⟩
        · have hne_u : Finset.univ.erase j ≠ Finset.univ := fun h => by
            have := Finset.ext_iff.mp h j; simp at this
          simp only [hne_u, ↓reduceIte]
          ext z
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
            pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          constructor
          · rintro (⟨i, hij, hzi⟩ | hzk)
            · have hij' : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
              constructor <;> omega
            · have := j.isLt; constructor <;> omega
          · rintro ⟨hzb, hza⟩
            have := z.isLt
            by_cases hzk : 2 * (k - 1) ≤ z.1
            · right; omega
            · left; refine ⟨⟨z.1 / 2, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega, by dsimp only; omega⟩
    split_ifs with hpair
    · by_cases hlast : a.1 / 2 = k - 1
      · rw [Finset.sum_eq_single Finset.univ]
        · rw [(hmatch Finset.univ).mpr ⟨hpair.1, hpair.2, Or.inl ⟨hlast, rfl⟩⟩]; simp
        · intro S _ hSne
          have hnot : ¬ ((S.biUnion (fun i => pairSet ⟨i.1, by omega⟩) ∪
              if S = Finset.univ then ∅ else pairSet ⟨k - 1, by omega⟩) = (Finset.univ.erase a).erase b) := by
            rw [hmatch]; rintro ⟨_, _, ⟨_, h⟩ | ⟨j, hj, _⟩⟩
            · exact hSne h
            · have := j.isLt; omega
          simp only [hnot, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl _)) h
      · let j0 : Fin (k - 1) := ⟨a.1 / 2, by have := b.isLt; omega⟩
        rw [Finset.sum_eq_single (Finset.univ.erase j0)]
        · rw [(hmatch (Finset.univ.erase j0)).mpr ⟨hpair.1, hpair.2, Or.inr ⟨j0, rfl, rfl⟩⟩]; simp
        · intro S _ hSne
          have hnot : ¬ ((S.biUnion (fun i => pairSet ⟨i.1, by omega⟩) ∪
              if S = Finset.univ then ∅ else pairSet ⟨k - 1, by omega⟩) = (Finset.univ.erase a).erase b) := by
            rw [hmatch]; rintro ⟨_, _, ⟨h1, _⟩ | ⟨j, hj, hS⟩⟩
            · exact hlast h1
            · exact hSne (hS ▸ congrArg Finset.univ.erase (Fin.ext (by simp [j0, hj])))
          simp only [hnot, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h
    · refine Finset.sum_eq_zero fun S _ => ?_
      have hnot : ¬ ((S.biUnion (fun i => pairSet ⟨i.1, by omega⟩) ∪
          if S = Finset.univ then ∅ else pairSet ⟨k - 1, by omega⟩) = (Finset.univ.erase a).erase b) := by
        rw [hmatch]; rintro ⟨h1, h2, _⟩; exact hpair ⟨h1, h2⟩
      simp only [hnot, ↓reduceIte]

/-- **RIM WALL 43B (Degree-`n` Top-3-Layers Collapse at `MC = n - 1`):**
    For EVERY `k ≥ 1`, there exists an EXPLICIT `(2 * k - 1)`-AND (`n - 1`) circuit on `n = 2k`
    variables computing `∏_{i < k} (x_{2i} x_{2i+1} + 1)`, which simultaneously achieves:
    1. full degree `n = 2k` (`top_{2k} = x_0⋯x_{2k-1}`),
    2. vanishing degree-`(2k - 1)` layer, AND
    3. full symplectic rank `2k` at degree `2k - 2` (`★(top_{2k-2}) = ∑_{i < k} e_{2i} ∧ e_{2i+1}`)! -/
theorem rimWall43B_deg_n_top3_layers_full_rank (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : MCCircuit (2 * k) 1,
      C.mcSize = 2 * k - 1 ∧
      faceSum (zeroFace Finset.univ) (fun x => boolToZ2 (C.eval x 0)) = 1 ∧
      (∀ a : Fin (2 * k), faceSum (zeroFace (Finset.univ.erase a)) (fun x => boolToZ2 (C.eval x 0)) = 0) ∧
      (∀ a b : Fin (2 * k), a < b →
        faceSum (zeroFace ((Finset.univ.erase a).erase b)) (fun x => boolToZ2 (C.eval x 0)) =
          if a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then 1 else 0) := by
  let base := pairGatesProg k k (le_refl k)
  let m := k - 1
  let fac : Fin (m + 1) → MCAffine (2 * k + k) := fun i =>
    mcAffNot (mcAffVar ⟨2 * k + i.1, by omega⟩)
  let P := prodAffProg base m fac m (le_refl m)
  let outAff := prodAffOut m fac m
  let C : MCCircuit (2 * k) 1 := ⟨k + m, P, fun _ => outAff⟩
  let pairSet (j : Fin k) : Finset (Fin (2 * k)) := {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩}
  have hpair_card : ∀ j : Fin k, (pairSet j).card = 2 := fun j =>
    Finset.card_pair (fun h => by have := congrArg Fin.val h; simp at this)
  have hpair_disj : ∀ (i₁ i₂ : Fin k), i₁ ≠ i₂ → Disjoint (pairSet i₁) (pairSet i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hz1 hz2
    exact hne (Fin.ext (by omega))
  have hC_expand : (fun x => boolToZ2 (C.eval x 0)) =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, monom (S.biUnion pairSet) := by
    funext x
    change boolToZ2 (outAff.eval (P.evalWires x)) = _
    rw [prodAffProg_eval base m fac m (le_refl m) x]
    have hm1 : m + 1 = k := by omega
    have hprod_eq : (∏ i : Fin (m + 1), boolToZ2 ((fac ⟨i.1, by omega⟩).eval (base.evalWires x))) =
        ∏ i : Fin k, (boolToZ2 (x ⟨2 * i.1, by omega⟩) * boolToZ2 (x ⟨2 * i.1 + 1, by omega⟩) + 1) := by
      refine Fintype.prod_equiv (finCongr hm1) _ _ fun i => ?_
      have heval_var : ∀ (v : Fin (2 * k + k) → Bool) (idx : Fin (2 * k + k)),
          boolToZ2 ((mcAffVar idx).eval v) = boolToZ2 (v idx) := fun v idx => by
        rw [mcAffine_eval_z2]; simp only [mcAffVar, boolToZ2_false, zero_add]
        rw [Finset.sum_eq_single idx]
        · simp
        · intro j _ hj; simp [beq_false_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ idx) h
      have heval_not : ∀ (v : Fin (2 * k + k) → Bool) (L : MCAffine (2 * k + k)),
          boolToZ2 ((mcAffNot L).eval v) = 1 + boolToZ2 (L.eval v) := fun v L => by
        simp only [mcAffine_eval_z2, mcAffNot, boolToZ2_not]; ring
      simp only [fac, heval_not, heval_var]
      have h1 := pairGatesProg_eval_gate k k (le_refl k) ⟨i.1, by omega⟩ x
      change 1 + boolToZ2 ((pairGatesProg k k (le_refl k)).evalWires x ⟨2 * k + i.1, by omega⟩) = _
      rw [h1]; simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]; ring
    rw [hprod_eq, Finset.prod_add]
    simp only [Finset.sum_apply, Finset.prod_const_one, mul_one]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold monom
    rw [Finset.prod_biUnion (fun i₁ _ i₂ _ hne => hpair_disj i₁ i₂ hne)]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold pairSet
    rw [Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_singleton]
  have hcard_bi : ∀ S : Finset (Fin k), (S.biUnion pairSet).card = 2 * S.card := fun S => by
    rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne => hpair_disj i₁ i₂ hne)]
    simp [hpair_card, mul_comm]
  refine ⟨C, by dsimp only [C, m]; omega, ?_, ?_, ?_⟩
  · rw [hC_expand, faceSum_sum]
    simp_rw [faceSum_zeroFace_monom_eq_ite]
    rw [Finset.sum_eq_single Finset.univ]
    · have huniv : Finset.univ.biUnion pairSet = Finset.univ := by
        ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true,
          pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        have := z.isLt; exact ⟨⟨z.1 / 2, by omega⟩, by dsimp only; omega⟩
      simp [huniv]
    · intro S _ hSne
      have hne : S.biUnion pairSet ≠ Finset.univ := fun h => by
        have hc := congrArg Finset.card h
        rw [hcard_bi, Finset.card_univ, Fintype.card_fin] at hc
        have hlt : S.card < k := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSne)
        omega
      simp only [hne, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl _)) h
  · intro a
    rw [hC_expand, faceSum_sum]
    simp_rw [faceSum_zeroFace_monom_eq_ite]
    refine Finset.sum_eq_zero fun S _ => ?_
    have hne : S.biUnion pairSet ≠ Finset.univ.erase a := fun h => by
      have hc := congrArg Finset.card h
      rw [hcard_bi, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at hc
      omega
    simp only [hne, ↓reduceIte]
  · intro a b hab
    rw [hC_expand, faceSum_sum]
    simp_rw [faceSum_zeroFace_monom_eq_ite]
    have hbi_eq : ∀ j : Fin k, (Finset.univ.erase j).biUnion pairSet =
        (Finset.univ.erase ⟨2 * j.1, by omega⟩).erase ⟨2 * j.1 + 1, by omega⟩ := fun j => by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
        pairSet, Finset.mem_insert, Finset.mem_singleton, ne_eq, Fin.ext_iff]
      constructor
      · rintro ⟨i, hij, hzi⟩
        constructor <;> omega
      · rintro ⟨hz1, hz0⟩
        have := z.isLt
        exact ⟨⟨z.1 / 2, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
    split_ifs with hpair
    · let j0 : Fin k := ⟨a.1 / 2, by have := b.isLt; omega⟩
      have ha_eq : a = ⟨2 * j0.1, by omega⟩ := Fin.ext (by simp [j0]; omega)
      have hb_eq : b = ⟨2 * j0.1 + 1, by omega⟩ := Fin.ext (by simp [j0]; omega)
      rw [Finset.sum_eq_single (Finset.univ.erase j0)]
      · rw [hbi_eq j0, ← ha_eq, ← hb_eq]; simp
      · intro S _ hSne
        have hne : S.biUnion pairSet ≠ (Finset.univ.erase a).erase b := fun h => by
          apply hSne; ext j
          have hj_card : S.card = k - 1 := by
            have hc := congrArg Finset.card h
            rw [hcard_bi, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne_of_gt hab, Finset.mem_univ b⟩),
                Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at hc
            omega
          have hmem_a : a ∉ S.biUnion pairSet := by rw [h]; simp
          have hj0_not : j0 ∉ S := fun hj0S => hmem_a (Finset.mem_biUnion.mpr ⟨j0, hj0S, by simp [pairSet, ha_eq]⟩)
          have hsub : S ⊆ Finset.univ.erase j0 := fun i hi =>
            Finset.mem_erase.mpr ⟨fun h => hj0_not (h ▸ hi), Finset.mem_univ i⟩
          have heqS : S = Finset.univ.erase j0 :=
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem (Finset.mem_univ j0),
              Finset.card_univ, Fintype.card_fin, hj_card])
          rw [heqS]
        simp only [hne, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h
    · refine Finset.sum_eq_zero fun S _ => ?_
      have hne : S.biUnion pairSet ≠ (Finset.univ.erase a).erase b := fun h => by
        have hc := congrArg Finset.card h
        rw [hcard_bi, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne_of_gt hab, Finset.mem_univ b⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at hc
        have hdiff1 : (Finset.univ \ S).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hdiff1
        have hS_er : S = Finset.univ.erase j := by
          ext i
          have hi : i ∈ Finset.univ \ S ↔ i = j := by rw [hj, Finset.mem_singleton]
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, and_true] at hi ⊢
          tauto
        rw [hS_er, hbi_eq j] at h
        have ha_not : a ∉ (Finset.univ.erase (⟨2 * j.1, by omega⟩ : Fin (2 * k))).erase ⟨2 * j.1 + 1, by omega⟩ := by
          rw [h]; simp
        have hb_not : b ∉ (Finset.univ.erase (⟨2 * j.1, by omega⟩ : Fin (2 * k))).erase ⟨2 * j.1 + 1, by omega⟩ := by
          rw [h]; simp
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not, Fin.ext_iff] at ha_not hb_not
        have hab' : a.1 < b.1 := hab
        exact hpair ⟨by omega, by omega⟩
      simp only [hne, ↓reduceIte]

private lemma z2_sq (a : ZMod 2) : a ^ 2 = a := by
  rw [sq, z2_mul_self]

/-- **RIM WALL 43C (Tightness of `dim ℬ ≤ D - 2` at `D = 5`, Breaking Naive Tree Bound `⌊D/2⌋ = 2`):**
    On `N = 8` variables (`x_0..x_4` and `y_0, y_1, y_2`), the EXPLICIT **`4`-AND (`D - 1`)**
    non-tree circuit:
    - `g_0 = x_0 x_1`
    - `g_1 = (g_0 ⊕ y_0 ⊕ x_2) x_3`
    - `g_2 = (g_0 ⊕ y_0 ⊕ x_4) x_2`
    - `g_3 = (g_1 ⊕ y_1)(g_2 ⊕ y_2)`
    has pure `5`-blade top part `x_0 x_1 x_2 x_3 x_4` (all other `5`-subsets vanish!), AND its
    three annihilated-direction derivatives `Δ_{y_0}, Δ_{y_1}, Δ_{y_2}` yield the `3 × 3` identity
    matrix on the three degree-3 faces `{2,3,4}, {0,1,2}, {0,1,3}` (`dim ℬ = 3 = D - 2 > ⌊5/2⌋ = 2`)! -/
theorem rimWall43C_bivector_dim_3_at_D5 :
    ∃ C : MCCircuit 8 1,
      C.mcSize = 4 ∧
      (∀ S : Finset (Fin 8), S.card = 5 →
        faceSum (zeroFace S) (fun x => boolToZ2 (C.eval x 0)) =
          if S = ({0, 1, 2, 3, 4} : Finset (Fin 8)) then 1 else 0) ∧
      (let H : F2Fun 8 := fun x => boolToZ2 (C.eval x 0)
       let dirs : Fin 3 → (Fin 8 → Bool) := fun a =>
         match a with | 0 => unitDir 5 | 1 => unitDir 6 | 2 => unitDir 7
       let faces3 : Fin 3 → Finset (Fin 8) := fun b =>
         match b with | 0 => {2, 3, 4} | 1 => {0, 1, 2} | 2 => {0, 1, 3}
       ∀ a b : Fin 3, faceSum (zeroFace (faces3 b)) (boolDiff (dirs a) H) = if a = b then 1 else 0) := by
  let g0 : MCGate 8 := ⟨mcAffVar 0, mcAffVar 1⟩
  let P1 : MCProgram 8 1 := MCProgram.snoc MCProgram.nil g0
  let g1 : MCGate 9 := ⟨mcAffAdd (mcAffAdd (mcAffVar 8) (mcAffVar 5)) (mcAffVar 2), mcAffVar 3⟩
  let P2 : MCProgram 8 2 := MCProgram.snoc P1 g1
  let g2 : MCGate 10 := ⟨mcAffAdd (mcAffAdd (mcAffVar 8) (mcAffVar 5)) (mcAffVar 4), mcAffVar 2⟩
  let P3 : MCProgram 8 3 := MCProgram.snoc P2 g2
  let g3 : MCGate 11 := ⟨mcAffAdd (mcAffVar 9) (mcAffVar 6), mcAffAdd (mcAffVar 10) (mcAffVar 7)⟩
  let P4 : MCProgram 8 4 := MCProgram.snoc P3 g3
  let C : MCCircuit 8 1 := ⟨4, P4, fun _ => mcAffVar 11⟩
  have hC_anf : (fun x => boolToZ2 (C.eval x 0)) =
      monom {0, 1, 2, 3, 4} +
      monom {2, 3, 4, 5} + monom {0, 1, 2, 6} + monom {0, 1, 3, 7} +
      monom {2, 3, 4} + monom {2, 4, 6} + monom {2, 3, 7} +
      monom {2, 5, 6} + monom {3, 5, 7} + monom {6, 7} := by
    have heval_var : ∀ (m : ℕ) (v : Fin m → Bool) (i : Fin m),
        boolToZ2 ((mcAffVar i).eval v) = boolToZ2 (v i) := fun m v i => by
      rw [mcAffine_eval_z2]; simp only [mcAffVar, boolToZ2_false, zero_add]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [beq_false_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    have heval_add : ∀ (m : ℕ) (v : Fin m → Bool) (a b : MCAffine m),
        boolToZ2 ((mcAffAdd a b).eval v) = boolToZ2 (a.eval v) + boolToZ2 (b.eval v) := fun m v a b => by
      simp only [mcAffine_eval_z2, mcAffAdd, boolToZ2_xor]
      simp_rw [add_mul, Finset.sum_add_distrib]; ring
    funext x
    have hw8 : boolToZ2 (P1.evalWires x (Fin.last 8)) = boolToZ2 (x 0) * boolToZ2 (x 1) := by
      simp only [P1, MCProgram.evalWires, g0]
      rw [congrArg boolToZ2 (Fin.snoc_last (α := fun _ => Bool) _ _), boolToZ2_and, heval_var, heval_var]; rfl
    have hw9 : boolToZ2 (P2.evalWires x (Fin.last 9)) =
        (boolToZ2 (x 0) * boolToZ2 (x 1) + boolToZ2 (x 5) + boolToZ2 (x 2)) * boolToZ2 (x 3) := by
      simp only [P2, MCProgram.evalWires, g1]
      rw [congrArg boolToZ2 (Fin.snoc_last (α := fun _ => Bool) _ _), boolToZ2_and,
          heval_add, heval_add, heval_var, heval_var, heval_var, heval_var]
      have h8 : (8 : Fin 9) = Fin.last 8 := rfl
      have h5 : (5 : Fin 9) = Fin.castAdd 1 5 := rfl
      have h2 : (2 : Fin 9) = Fin.castAdd 1 2 := rfl
      have h3 : (3 : Fin 9) = Fin.castAdd 1 3 := rfl
      rw [h8, h5, h2, h3, hw8, mcProgram_input_wire, mcProgram_input_wire, mcProgram_input_wire]
    have hw10 : boolToZ2 (P3.evalWires x (Fin.last 10)) =
        (boolToZ2 (x 0) * boolToZ2 (x 1) + boolToZ2 (x 5) + boolToZ2 (x 4)) * boolToZ2 (x 2) := by
      simp only [P3, MCProgram.evalWires, g2]
      rw [congrArg boolToZ2 (Fin.snoc_last (α := fun _ => Bool) _ _), boolToZ2_and,
          heval_add, heval_add, heval_var, heval_var, heval_var, heval_var]
      have h8 : (8 : Fin 10) = (Fin.last 8).castSucc := rfl
      have h5 : (5 : Fin 10) = Fin.castAdd 2 5 := rfl
      have h4 : (4 : Fin 10) = Fin.castAdd 2 4 := rfl
      have h2 : (2 : Fin 10) = Fin.castAdd 2 2 := rfl
      rw [h8, h5, h4, h2, mcProgram_input_wire, mcProgram_input_wire, mcProgram_input_wire]
      simp only [P2, MCProgram.evalWires, Fin.snoc_castSucc, hw8]
    have hw11 : boolToZ2 (P4.evalWires x (Fin.last 11)) =
        ((boolToZ2 (x 0) * boolToZ2 (x 1) + boolToZ2 (x 5) + boolToZ2 (x 2)) * boolToZ2 (x 3) + boolToZ2 (x 6)) *
        ((boolToZ2 (x 0) * boolToZ2 (x 1) + boolToZ2 (x 5) + boolToZ2 (x 4)) * boolToZ2 (x 2) + boolToZ2 (x 7)) := by
      simp only [P4, MCProgram.evalWires, g3]
      rw [congrArg boolToZ2 (Fin.snoc_last (α := fun _ => Bool) _ _), boolToZ2_and,
          heval_add, heval_add, heval_var, heval_var, heval_var, heval_var]
      have h9 : (9 : Fin 11) = (Fin.last 9).castSucc := rfl
      have h10 : (10 : Fin 11) = Fin.last 10 := rfl
      have h6 : (6 : Fin 11) = Fin.castAdd 3 6 := rfl
      have h7 : (7 : Fin 11) = Fin.castAdd 3 7 := rfl
      rw [h9, h10, h6, h7, hw10, mcProgram_input_wire, mcProgram_input_wire]
      simp only [P3, MCProgram.evalWires, Fin.snoc_castSucc, hw9]
    change boolToZ2 ((mcAffVar (Fin.last 11)).eval (P4.evalWires x)) = _
    rw [heval_var, hw11]
    simp only [Pi.add_apply, monom]
    repeat rw [Finset.prod_insert (by decide)]
    simp only [Finset.prod_singleton]
    ring_nf
    simp only [z2_sq, show (2 : ZMod 2) = 0 from rfl, mul_zero, zero_add]
    ring_nf
    simp only [show (2 : ZMod 2) = 0 from rfl, mul_zero, add_zero, zero_add]
  refine ⟨C, rfl, ?_, ?_⟩
  · intro S hSc
    rw [hC_anf]
    simp only [faceSum_add, faceSum_zeroFace_monom_eq_ite]
    have hlt4 : ∀ T : Finset (Fin 8), T.card ≤ 4 → T ≠ S := fun T hT hEq => by rw [hEq, hSc] at hT; omega
    have hne1 : ({2, 3, 4, 5} : Finset (Fin 8)) ≠ S := hlt4 _ (by decide)
    have hne2 : ({0, 1, 2, 6} : Finset (Fin 8)) ≠ S := hlt4 _ (by decide)
    have hne3 : ({0, 1, 3, 7} : Finset (Fin 8)) ≠ S := hlt4 _ (by decide)
    have hne4 : ({2, 3, 4} : Finset (Fin 8)) ≠ S := hlt4 _ (by decide)
    have hne6 : ({2, 4, 6} : Finset (Fin 8)) ≠ S := hlt4 _ (by decide)
    have hne7 : ({2, 3, 7} : Finset (Fin 8)) ≠ S := hlt4 _ (by decide)
    have hne8 : ({2, 5, 6} : Finset (Fin 8)) ≠ S := hlt4 _ (by decide)
    have hne9 : ({3, 5, 7} : Finset (Fin 8)) ≠ S := hlt4 _ (by decide)
    have hne10 : ({6, 7} : Finset (Fin 8)) ≠ S := hlt4 _ (by decide)
    simp only [hne1, hne2, hne3, hne4, hne6, hne7, hne8, hne9, hne10, ↓reduceIte, add_zero]
    by_cases hS : S = ({0, 1, 2, 3, 4} : Finset (Fin 8))
    · simp [hS]
    · simp [hS, Ne.symm hS]
  · intro H dirs faces3 a b
    have hHeq : H = monom {0, 1, 2, 3, 4} +
        monom {2, 3, 4, 5} + monom {0, 1, 2, 6} + monom {0, 1, 3, 7} +
        monom {2, 3, 4} + monom {2, 4, 6} + monom {2, 3, 7} +
        monom {2, 5, 6} + monom {3, 5, 7} + monom {6, 7} := hC_anf
    rw [hHeq]
    have hfs_diff_monom : ∀ (A S : Finset (Fin 8)) (j : Fin 8),
        faceSum (zeroFace A) (boolDiff (unitDir j) (monom S)) =
          if j ∈ S ∧ S.erase j = A then 1 else 0 := fun A S j => by
      rw [boolDiff_unitDir_monom]
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte, true_and, faceSum_zeroFace_monom_eq_ite]
      · simp only [hj, ↓reduceIte, false_and]; simp [faceSum]
    fin_cases a <;> fin_cases b <;>
      dsimp only [dirs, faces3] <;>
      simp only [boolDiff_add, faceSum_add, hfs_diff_monom] <;>
      decide

end RimWalls

end RhoFloor.Frontier.Track43
