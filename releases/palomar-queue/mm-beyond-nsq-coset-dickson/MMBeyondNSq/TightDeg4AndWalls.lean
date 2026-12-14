module

public import MMBeyondNSq.CosetDickson

/-!
# Front A Rim Walls (`30A`–`30C`), Tight Radical-Free Degree-4 Peeling (`d₂ + (r - 1) d₃`), & Wall `30E`

Self-contained pure-Mathlib4 proofs of:
1. Front A exact rim walls (`wall30A_coupling_asymmetry_pureA`, `wall30A_coupling_asymmetry_quadA_linB`,
   `wall30B_product_subspace_uncoupled_cut`, `wall30C_linear_span_trap_affA_quadB`).
2. Affine-shifted `MCProgram` infrastructure (`shiftAffine`, `shiftProgram`, `degQuotDimOnAffine`),
   radical-free affine quadratic collapse (`radical_free_quad_affine_const_codim_le`), affine
   restriction invariance (`tight_symp_half_rank_affine_collapse`), and tight rank-`r` degree-4
   peeling (`track30_tight_rank_bounded_deg4_beyond_track23`,
   `track30_rank2_quad_factor_deg4_zero_d3_penalty`).
3. Exact degree-4 quarter-weight dichotomy wall (`wall30E_deg4_quarter_weight_dichotomy`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MMBeyondNSq.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-! ## Section 3: Front A Exact Rim Walls (`Wall 30A`, `Wall 30B`, `Wall 30C`) -/

section FrontARimWalls

open Module

/-- **Universal Matrix-Factorization Separable-Rank Lower Bound:**
If `M : α → β → ZMod 2` has a separable decomposition of length `R`, and there exist `k`
points `xs : Fin k → α`, `ys : Fin k → β`, and a right-inverse matrix `N : Matrix (Fin k) (Fin k) (ZMod 2)`
such that `(Matrix.of fun i j => M (xs i) (ys j)) * N = 1`, then `k ≤ R`! -/
lemma separable_rank_ge_of_invertible_submatrix {α β : Type*} {R k : ℕ}
    {M : α → β → ZMod 2} {G : Fin R → α → ZMod 2} {H : Fin R → β → ZMod 2}
    (hGH : ∀ x y, M x y = ∑ r : Fin R, G r x * H r y)
    (xs : Fin k → α) (ys : Fin k → β)
    (N : Matrix (Fin k) (Fin k) (ZMod 2))
    (hinv : (Matrix.of fun i j => M (xs i) (ys j)) * N = 1) :
    k ≤ R := by
  let A : Matrix (Fin k) (Fin R) (ZMod 2) := Matrix.of fun i r => G r (xs i)
  let B : Matrix (Fin R) (Fin k) (ZMod 2) := Matrix.of fun r j => H r (ys j)
  have hAB : A * B = Matrix.of fun i j => M (xs i) (ys j) := by
    ext i j; rw [Matrix.mul_apply]; exact (hGH (xs i) (ys j)).symm
  have hright : A * (B * N) = 1 := by rw [← Matrix.mul_assoc, hAB, hinv]
  have hsurj : Function.Surjective (Matrix.toLin' A) := fun v => by
    refine ⟨Matrix.toLin' (B * N) v, ?_⟩
    have hcomp := LinearMap.congr_fun (Matrix.toLin'_mul A (B * N)) v
    change Matrix.toLin' (A * (B * N)) v = Matrix.toLin' A (Matrix.toLin' (B * N) v) at hcomp
    rw [← hcomp, hright, Matrix.toLin'_one]; rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
  omega

/-- Special case: an explicit `k × k` identity submatrix forces separable rank `≥ k`. -/
lemma separable_rank_ge_of_identity_submatrix {α β : Type*} {R k : ℕ}
    {M : α → β → ZMod 2} {G : Fin R → α → ZMod 2} {H : Fin R → β → ZMod 2}
    (hGH : ∀ x y, M x y = ∑ r : Fin R, G r x * H r y)
    (xs : Fin k → α) (ys : Fin k → β)
    (hid : ∀ i j : Fin k, M (xs i) (ys j) = if i = j then 1 else 0) :
    k ≤ R := by
  refine separable_rank_ge_of_invertible_submatrix hGH xs ys 1 ?_
  rw [Matrix.mul_one]
  ext i j; simp [Matrix.one_apply, hid i j]

/-- Bit-unpacking helper `Nat → (Fin d → ZMod 2)` for compact finite witnesses. -/
def natBits (d : ℕ) (m : ℕ) : Fin d → ZMod 2 := fun i =>
  if (m / 2 ^ i.1) % 2 = 1 then 1 else 0

/-- **`[WALL 30A (Part 1) — COUPLING ASYMMETRY Λ ≠ 0 ON PURE-A CUBIC]`:**
At `n_A = n_B = 4` with `Λ = I`, the quarter-weight pure-`A` `(3, 0)` cubic
`f_A(a, b) = a₀ (a₁ a₂ + a₂ a₃)` has `wt = 32 ≤ 64 = 2^8 / 4`, yet its cross-polar form on
`((a, 0), (b, b))` has `𝔽₂` separable rank `≥ 6` (strictly `> 2`, failing Coset Dickson on the
wrong side of the coupling!). -/
theorem wall30A_coupling_asymmetry_pureA :
    let fA : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) → ZMod 2 :=
      fun p => p.1 0 * (p.1 1 * p.1 2 + p.1 2 * p.1 3)
    4 * wtZ2 fA ≤ Fintype.card ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) ∧
    ∀ {R : ℕ} (G H : Fin R → (Fin 4 → ZMod 2) → ZMod 2),
      (∀ a b, polarForm fA (a, 0) (b, b) = ∑ r : Fin R, G r a * H r b) → 6 ≤ R := by
  intro fA
  constructor
  · -- `fA` depends only on `a ∈ Fin 4 → ZMod 2`, and `fA(a, b) = 1` iff `a₀ = 1, a₂ = 1, a₁ + a₃ = 1` (2 of 16 `a`s -> 32/256)
    have hcard_prod : Fintype.card ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) = 256 := by
      rw [Fintype.card_prod, card_fin_fun_zmod2]; norm_num
    rw [hcard_prod]
    -- Count `wtZ2 fA` via exact fiber over `a`!
    have hwt : wtZ2 fA = 32 := by
      unfold wtZ2
      have hfilt : (Finset.univ.filter fun p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) => fA p = 1) =
          (Finset.univ.filter fun a : Fin 4 → ZMod 2 => a 0 * (a 1 * a 2 + a 2 * a 3) = 1) ×ˢ
          (Finset.univ : Finset (Fin 4 → ZMod 2)) := by
        ext p; simp [fA]
      rw [hfilt, Finset.card_product, Finset.card_univ, card_fin_fun_zmod2]
      have ha : (Finset.univ.filter fun a : Fin 4 → ZMod 2 => a 0 * (a 1 * a 2 + a 2 * a 3) = 1).card = 2 := by
        let s : Finset (Fin 4 → ZMod 2) := {![1, 1, 1, 0], ![1, 0, 1, 1]}
        have heq : (Finset.univ.filter fun a : Fin 4 → ZMod 2 => a 0 * (a 1 * a 2 + a 2 * a 3) = 1) = s := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro h
            have h0 : a 0 = 1 := by
              rcases zmod2_eq_zero_or_one (a 0) with h0 | h0
              · rw [h0, zero_mul] at h; exact absurd h (by decide)
              · exact h0
            have h2 : a 2 = 1 := by
              rcases zmod2_eq_zero_or_one (a 2) with h2 | h2
              · simp [h2] at h
              · exact h2
            rw [h0, h2] at h
            rcases zmod2_eq_zero_or_one (a 1) with h1 | h1 <;>
              rcases zmod2_eq_zero_or_one (a 3) with h3 | h3
            · simp [h1, h3] at h
            · right; funext i; fin_cases i <;> simp [h0, h1, h2, h3]
            · left; funext i; fin_cases i <;> simp [h0, h1, h2, h3]
            · simp [h1, h3, zmod2_add_self] at h
          · rintro (rfl | rfl) <;> decide
        rw [heq, Finset.card_pair]
        intro h
        have := congrFun h 1
        exact absurd this (by decide)
      rw [ha]; norm_num
    omega
  · intro R G H hGH
    let xs : Fin 6 → (Fin 4 → ZMod 2) := ![natBits 4 1, natBits 4 2, natBits 4 3, natBits 4 4, natBits 4 5, natBits 4 6]
    let ys : Fin 6 → (Fin 4 → ZMod 2) := ![natBits 4 6, natBits 4 5, natBits 4 4, natBits 4 3, natBits 4 2, natBits 4 1]
    refine separable_rank_ge_of_identity_submatrix hGH xs ys fun i j => ?_
    fin_cases i <;> fin_cases j <;> decide

/-- **`[WALL 30A (Part 2) — COUPLING ASYMMETRY Λ ≠ 0 ON SINGLE q(A)·ℓ(B) GATE]`:**
At `n_A = n_B = 4` with `Λ = I`, the quarter-weight single `q(A)·ℓ(B)` gate
`f_{qℓ}(a, b) = (a₀ a₁ + a₂ a₃) b₀` has `wt = 48 ≤ 64 = 2^8 / 4`, yet its cross-polar form on
`((a, 0), (b, b))` has `𝔽₂` separable rank `≥ 4` (`> 2`!). -/
theorem wall30A_coupling_asymmetry_quadA_linB :
    let fql : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) → ZMod 2 :=
      fun p => (p.1 0 * p.1 1 + p.1 2 * p.1 3) * p.2 0
    4 * wtZ2 fql ≤ Fintype.card ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) ∧
    ∀ {R : ℕ} (G H : Fin R → (Fin 4 → ZMod 2) → ZMod 2),
      (∀ a b, polarForm fql (a, 0) (b, b) = ∑ r : Fin R, G r a * H r b) → 4 ≤ R := by
  intro fql
  constructor
  · have hcard_prod : Fintype.card ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) = 256 := by
      rw [Fintype.card_prod, card_fin_fun_zmod2]; norm_num
    rw [hcard_prod]
    have hwt : wtZ2 fql = 48 := by
      unfold wtZ2
      have hfilt : (Finset.univ.filter fun p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) => fql p = 1) =
          (Finset.univ.filter fun a : Fin 4 → ZMod 2 => a 0 * a 1 + a 2 * a 3 = 1) ×ˢ
          (Finset.univ.filter fun b : Fin 4 → ZMod 2 => b 0 = 1) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, fql]
        rcases zmod2_eq_zero_or_one (p.1 0 * p.1 1 + p.1 2 * p.1 3) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (p.2 0) with h2 | h2 <;> simp [h1, h2]
      rw [hfilt, Finset.card_product]
      have ha : (Finset.univ.filter fun a : Fin 4 → ZMod 2 => a 0 * a 1 + a 2 * a 3 = 1).card = 6 := by
        -- Count via `walshZ2` of `a 0 * a 1 + a 2 * a 3` = `4` -> `wt = (16 - 4)/2 = 6`!
        let q : (Fin 4 → ZMod 2) → ZMod 2 := fun a => a 0 * a 1 + a 2 * a 3
        have hw : walshZ2 q = 4 := by
          let e : (Fin 4 → ZMod 2) ≃ (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
            { toFun := fun a => ((a 0, a 1), (a 2, a 3))
              invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
              left_inv := fun a => by funext i; fin_cases i <;> rfl
              right_inv := fun p => by rfl }
          unfold walshZ2
          rw [← Equiv.sum_comp e.symm]
          decide
        have hweq := walshZ2_eq_card_sub_two_wt q
        rw [card_fin_fun_zmod2, hw] at hweq
        have hq : wtZ2 q = (Finset.univ.filter fun a : Fin 4 → ZMod 2 => a 0 * a 1 + a 2 * a 3 = 1).card := rfl
        omega
      have hb : (Finset.univ.filter fun b : Fin 4 → ZMod 2 => b 0 = 1).card = 8 := by
        let e : { b : Fin 4 → ZMod 2 // b 0 = 1 } ≃ (Fin 3 → ZMod 2) :=
          { toFun := fun b i => b.1 i.succ
            invFun := fun v => ⟨Fin.cons 1 v, rfl⟩
            left_inv := fun b => Subtype.ext (by funext i; cases i using Fin.cases with | zero => exact b.2.symm | succ j => rfl)
            right_inv := fun v => by funext i; rfl }
        have hsub : (Finset.univ.filter fun b : Fin 4 → ZMod 2 => b 0 = 1).card =
            Fintype.card { b : Fin 4 → ZMod 2 // b 0 = 1 } :=
          (Fintype.card_of_subtype (Finset.univ.filter fun b : Fin 4 → ZMod 2 => b 0 = 1) (by simp)).symm
        rw [hsub, Fintype.card_congr e, card_fin_fun_zmod2]
        norm_num
      rw [ha, hb]
    omega
  · intro R G H hGH
    let xs : Fin 4 → (Fin 4 → ZMod 2) := ![natBits 4 1, natBits 4 2, natBits 4 4, natBits 4 8]
    let ys : Fin 4 → (Fin 4 → ZMod 2) := ![natBits 4 1, natBits 4 3, natBits 4 5, natBits 4 9]
    let N : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
      !![1, 1, 1, 1; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
    refine separable_rank_ge_of_invertible_submatrix hGH xs ys N ?_
    ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Exact Hamming weight of the inner product `⟨a, b⟩` on `𝔽₂^k × 𝔽₂^k`: `2 * wt = 2^(2k) - 2^k`. -/
lemma two_mul_wtZ2_dotProduct (k : ℕ) :
    2 * wtZ2 (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dotProduct p.1 p.2) + 2 ^ k = 2 ^ (2 * k) := by
  have hw : walshZ2 (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dotProduct p.1 p.2) = (2 ^ k : ℤ) := by
    unfold walshZ2
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin k → ZMod 2, ∑ b : Fin k → ZMod 2, z2Sign (dotProduct a b) =
        if a = 0 then (2 ^ k : ℤ) else 0 := fun a => by
      have h := sum_z2Sign_dotProduct a
      simpa only [dotProduct_comm] using h
    simp_rw [hinner]; simp
  have hweq := walshZ2_eq_card_sub_two_wt (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dotProduct p.1 p.2)
  have hcard : Fintype.card ((Fin k → ZMod 2) × (Fin k → ZMod 2)) = 2 ^ (2 * k) := by
    rw [Fintype.card_prod, card_fin_fun_zmod2, ← pow_add, two_mul]
  rw [hw, hcard] at hweq
  have hZ : (2 * (wtZ2 (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dotProduct p.1 p.2) : ℤ) + (2 ^ k : ℤ)) =
      (2 ^ (2 * k) : ℤ) := by push_cast at hweq ⊢; omega
  exact_mod_cast hZ

/-- Linear-algebra helper: any `m` linearly independent vectors `v : Fin m → (Fin k → 𝔽₂)` possess
dual biorthogonal vectors `w : Fin m → (Fin k → 𝔽₂)` with `dotProduct (v i) (w j) = if i = j then 1 else 0`. -/
lemma exists_dual_dotProduct_of_linearIndependent {m k : ℕ}
    (v : Fin m → (Fin k → ZMod 2)) (hv : LinearIndependent (ZMod 2) v) :
    ∃ w : Fin m → (Fin k → ZMod 2),
      ∀ i j : Fin m, dotProduct (v i) (w j) = if i = j then 1 else 0 := by
  let S : Submodule (ZMod 2) (Fin k → ZMod 2) := Submodule.span (ZMod 2) (Set.range v)
  let bS : Module.Basis (Fin m) (ZMod 2) S := Module.Basis.span hv
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  let proj : (Fin k → ZMod 2) →ₗ[ZMod 2] S := Submodule.projectionOnto S C hC
  let w : Fin m → (Fin k → ZMod 2) := fun j t => bS.coord j (proj (Pi.single t 1))
  refine ⟨w, fun i j => ?_⟩
  have hdot : ∀ u : Fin k → ZMod 2, dotProduct u (w j) = bS.coord j (proj u) := fun u => by
    have hu : u = ∑ t : Fin k, u t • Pi.single t (1 : ZMod 2) := by
      ext t'; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hu, map_sum, map_sum]
    simp only [dotProduct, w, map_smul, smul_eq_mul]
  rw [hdot (v i)]
  have hvi_S : v i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have hproj_vi : proj (v i) = ⟨v i, hvi_S⟩ := Submodule.projectionOnto_apply_left hC ⟨v i, hvi_S⟩
  rw [hproj_vi]
  have hb_eq : (⟨v i, hvi_S⟩ : S) = bS i := (Module.Basis.span_apply hv i).symm
  rw [hb_eq, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- **`[WALL 30B — PRODUCT-SUBSPACE WALL (Λ = 0)]`:**
For EVERY `k : ℕ`, the quarter-weight cubic `g_k(a, b) = (a₀ + b₀) · ∑_{i=1}^k a_i b_i` on
`𝔽₂^{k+1} × 𝔽₂^{k+1}` satisfies:
1. Quarter-weight: `4 * wtZ2 g_k ≤ Fintype.card`,
2. Collapses to `0` on the SINGLE coupled hyperplane `a₀ + b₀ = 0`,
3. Under EVERY single UNCOUPLED hyperplane cut (`L_A(a) = 0` OR `L_B(b) = 0`), the uncoupled
   cross-polar form `polarForm g_k (a, 0) (0, b)` STILL has separable rank `≥ k - 1`! -/
theorem wall30B_product_subspace_uncoupled_cut (k : ℕ) :
    let g_k : (Fin (k + 1) → ZMod 2) × (Fin (k + 1) → ZMod 2) → ZMod 2 :=
      fun p => (p.1 0 + p.2 0) * dotProduct (fun i : Fin k => p.1 i.succ) (fun i : Fin k => p.2 i.succ)
    (4 * wtZ2 g_k ≤ Fintype.card ((Fin (k + 1) → ZMod 2) × (Fin (k + 1) → ZMod 2))) ∧
    (∀ a b, a 0 + b 0 = 0 → g_k (a, b) = 0) ∧
    (∀ (L_A : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2) {R : ℕ}
      (G : Fin R → LinearMap.ker L_A → ZMod 2) (H : Fin R → (Fin (k + 1) → ZMod 2) → ZMod 2),
      (∀ (a : LinearMap.ker L_A) (b : Fin (k + 1) → ZMod 2),
        polarForm g_k (a.1, 0) (0, b) = ∑ r : Fin R, G r a * H r b) → k - 1 ≤ R) ∧
    (∀ (L_B : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2) {R : ℕ}
      (G : Fin R → (Fin (k + 1) → ZMod 2) → ZMod 2) (H : Fin R → LinearMap.ker L_B → ZMod 2),
      (∀ (a : Fin (k + 1) → ZMod 2) (b : LinearMap.ker L_B),
        polarForm g_k (a, 0) (0, b.1) = ∑ r : Fin R, G r a * H r b) → k - 1 ≤ R) := by
  intro g_k
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Quarter weight: `wtZ2 g_k = 2 * wtZ2 dotProduct = 2^(2k) - 2^k`
    let split : ((Fin (k + 1) → ZMod 2) × (Fin (k + 1) → ZMod 2)) ≃
        ((ZMod 2 × ZMod 2) × ((Fin k → ZMod 2) × (Fin k → ZMod 2))) :=
      { toFun := fun p => ((p.1 0, p.2 0), (fun i => p.1 i.succ, fun i => p.2 i.succ))
        invFun := fun q => (Fin.cons q.1.1 q.2.1, Fin.cons q.1.2 q.2.2)
        left_inv := fun p => Prod.ext
          (funext fun i => by cases i using Fin.cases <;> rfl)
          (funext fun i => by cases i using Fin.cases <;> rfl)
        right_inv := fun q => rfl }
    have hwt_eq : wtZ2 g_k =
        (Finset.univ.filter fun ab : ZMod 2 × ZMod 2 => ab.1 + ab.2 = 1).card *
        wtZ2 (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dotProduct p.1 p.2) := by
      unfold wtZ2
      rw [← Finset.card_product]
      refine Finset.card_bij (fun p _ => split p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, g_k] at hp ⊢
        change p.1 0 + p.2 0 = 1 ∧ dotProduct (fun i : Fin k => p.1 i.succ) (fun i : Fin k => p.2 i.succ) = 1
        rcases zmod2_eq_zero_or_one (p.1 0 + p.2 0) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (dotProduct (fun i : Fin k => p.1 i.succ) (fun i : Fin k => p.2 i.succ)) with h2 | h2 <;>
          simp_all
      · intro p₁ _ p₂ _ h; exact split.injective h
      · intro q hq
        refine ⟨split.symm q, ?_, split.apply_symm_apply q⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g_k, split]
        change (q.1.1 + q.1.2) * dotProduct q.2.1 q.2.2 = 1
        rw [hq.1, hq.2]; rfl
    have hab : (Finset.univ.filter fun ab : ZMod 2 × ZMod 2 => ab.1 + ab.2 = 1).card = 2 := by decide
    have hdp := two_mul_wtZ2_dotProduct k
    have hdp_le : 2 * wtZ2 (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dotProduct p.1 p.2) ≤ 2 ^ (2 * k) :=
      Nat.le_of_add_right_le (le_of_eq hdp)
    have hcard : Fintype.card ((Fin (k + 1) → ZMod 2) × (Fin (k + 1) → ZMod 2)) = 4 * 2 ^ (2 * k) := by
      rw [Fintype.card_prod, card_fin_fun_zmod2, ← pow_add]
      have hexp : (k + 1) + (k + 1) = 2 + 2 * k := by omega
      rw [hexp, pow_add]; norm_num
    rw [hwt_eq, hab, hcard]; omega
  · -- 2. Single coupled cut `a₀ + b₀ = 0` annihilates `g_k`!
    intro a b h0; dsimp only [g_k]; rw [h0, zero_mul]
  · -- 3. Any single uncoupled `A`-cut `ker L_A` leaves cross-polar rank `≥ k - 1`!
    intro L_A R G H hGH
    let U : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2) := LinearMap.ker (coordLin 0) ⊓ LinearMap.ker L_A
    have hU_dim : k - 1 ≤ finrank (ZMod 2) U := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (coordLin (N := k + 1) 0)) (LinearMap.ker L_A)
      have hsup_le : finrank (ZMod 2) ↥(LinearMap.ker (coordLin (N := k + 1) 0) ⊔ LinearMap.ker L_A) ≤ k + 1 := by
        have := Submodule.finrank_le (LinearMap.ker (coordLin (N := k + 1) 0) ⊔ LinearMap.ker L_A)
        rwa [Module.finrank_fin_fun] at this
      have h1 : k ≤ finrank (ZMod 2) (LinearMap.ker (coordLin (N := k + 1) 0)) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (coordLin (N := k + 1) 0)
        have hrg : finrank (ZMod 2) (LinearMap.range (coordLin (N := k + 1) 0)) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range (coordLin (N := k + 1) 0))
          rwa [Module.finrank_self] at this
        rw [Module.finrank_fin_fun] at hrn; omega
      have h2 : k ≤ finrank (ZMod 2) (LinearMap.ker L_A) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker L_A
        have hrg : finrank (ZMod 2) (LinearMap.range L_A) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range L_A)
          rwa [Module.finrank_self] at this
        rw [Module.finrank_fin_fun] at hrn; omega
      change k - 1 ≤ finrank (ZMod 2) ↥(LinearMap.ker (coordLin (N := k + 1) 0) ⊓ LinearMap.ker L_A)
      omega
    let bU := Module.finBasis (ZMod 2) U
    let xs : Fin (k - 1) → LinearMap.ker L_A := fun i =>
      let u := bU ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩
      ⟨u.1, u.2.2⟩
    let v : Fin (k - 1) → (Fin k → ZMod 2) := fun i j => (xs i).1 j.succ
    have hv_indep : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsumU : ∑ i : Fin (k - 1), c i • bU ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩ = 0 := by
        apply Subtype.ext; funext idx
        cases idx using Fin.cases with
        | zero =>
            simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
            refine Finset.sum_eq_zero fun i _ => ?_
            have h0 : (bU ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩).1 0 = 0 :=
              (bU ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩).2.1
            rw [h0, mul_zero]
        | succ j =>
            have hcj := congrFun hc j
            simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, v, xs] using hcj
      have hind := bU.linearIndependent
      rw [Fintype.linearIndependent_iff] at hind
      let c' : Fin (finrank (ZMod 2) U) → ZMod 2 := fun j => if h : j.1 < k - 1 then c ⟨j.1, h⟩ else 0
      have hc'0 : ∑ j : Fin (finrank (ZMod 2) U), c' j • bU j = 0 := by
        calc ∑ j : Fin (finrank (ZMod 2) U), c' j • bU j
            = ∑ j ∈ Finset.univ.filter (fun j : Fin (finrank (ZMod 2) U) => j.1 < k - 1), c' j • bU j := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [c', hj]
          _ = ∑ i : Fin (k - 1), c i • bU ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩ := by
              refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro i _; exact ⟨⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩, by simp [i.isLt], Fin.ext rfl⟩
              · intro j hj; have hlt : j.1 < k - 1 := (Finset.mem_filter.mp hj).2; simp [c', hlt]
          _ = 0 := hsumU
      intro i
      have h0 := hind c' hc'0 ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩
      simpa [c', i.isLt] using h0
    obtain ⟨w, hw⟩ := exists_dual_dotProduct_of_linearIndependent v hv_indep
    let ys : Fin (k - 1) → (Fin (k + 1) → ZMod 2) := fun j => Fin.cons 1 (w j)
    refine separable_rank_ge_of_identity_submatrix hGH xs ys fun i j => ?_
    have hxi0 : (xs i).1 0 = 0 := (bU ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩).2.1
    simp only [polarForm, Prod.mk_add_mk, add_zero, zero_add, g_k, Prod.fst_zero, Prod.snd_zero,
      Pi.zero_apply, dotProduct, zero_mul, mul_zero, Finset.sum_const_zero]
    have hcons : ∀ t : Fin k, ys j t.succ = w j t := fun t => by simp [ys]
    have hy0 : ys j 0 = 1 := rfl
    simp only [hxi0, hy0, zero_add, one_mul, hcons]
    exact hw i j
  · -- 4. Symmetric: any single uncoupled `B`-cut `ker L_B` leaves cross-polar rank `≥ k - 1`!
    intro L_B R G H hGH
    let U : Submodule (ZMod 2) (Fin (k + 1) → ZMod 2) := LinearMap.ker (coordLin 0) ⊓ LinearMap.ker L_B
    have hU_dim : k - 1 ≤ finrank (ZMod 2) U := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (coordLin (N := k + 1) 0)) (LinearMap.ker L_B)
      have hsup_le : finrank (ZMod 2) ↥(LinearMap.ker (coordLin (N := k + 1) 0) ⊔ LinearMap.ker L_B) ≤ k + 1 := by
        have := Submodule.finrank_le (LinearMap.ker (coordLin (N := k + 1) 0) ⊔ LinearMap.ker L_B)
        rwa [Module.finrank_fin_fun] at this
      have h1 : k ≤ finrank (ZMod 2) (LinearMap.ker (coordLin (N := k + 1) 0)) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (coordLin (N := k + 1) 0)
        have hrg : finrank (ZMod 2) (LinearMap.range (coordLin (N := k + 1) 0)) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range (coordLin (N := k + 1) 0))
          rwa [Module.finrank_self] at this
        rw [Module.finrank_fin_fun] at hrn; omega
      have h2 : k ≤ finrank (ZMod 2) (LinearMap.ker L_B) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker L_B
        have hrg : finrank (ZMod 2) (LinearMap.range L_B) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range L_B)
          rwa [Module.finrank_self] at this
        rw [Module.finrank_fin_fun] at hrn; omega
      change k - 1 ≤ finrank (ZMod 2) ↥(LinearMap.ker (coordLin (N := k + 1) 0) ⊓ LinearMap.ker L_B)
      omega
    let bU := Module.finBasis (ZMod 2) U
    let ys : Fin (k - 1) → LinearMap.ker L_B := fun j =>
      let u := bU ⟨j.1, lt_of_lt_of_le j.isLt hU_dim⟩
      ⟨u.1, u.2.2⟩
    let v : Fin (k - 1) → (Fin k → ZMod 2) := fun j t => (ys j).1 t.succ
    have hv_indep : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsumU : ∑ j : Fin (k - 1), c j • bU ⟨j.1, lt_of_lt_of_le j.isLt hU_dim⟩ = 0 := by
        apply Subtype.ext; funext idx
        cases idx using Fin.cases with
        | zero =>
            simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
            refine Finset.sum_eq_zero fun j _ => ?_
            have h0 : (bU ⟨j.1, lt_of_lt_of_le j.isLt hU_dim⟩).1 0 = 0 :=
              (bU ⟨j.1, lt_of_lt_of_le j.isLt hU_dim⟩).2.1
            rw [h0, mul_zero]
        | succ t =>
            have hct := congrFun hc t
            simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, v, ys] using hct
      have hind := bU.linearIndependent
      rw [Fintype.linearIndependent_iff] at hind
      let c' : Fin (finrank (ZMod 2) U) → ZMod 2 := fun j => if h : j.1 < k - 1 then c ⟨j.1, h⟩ else 0
      have hc'0 : ∑ j : Fin (finrank (ZMod 2) U), c' j • bU j = 0 := by
        calc ∑ j : Fin (finrank (ZMod 2) U), c' j • bU j
            = ∑ j ∈ Finset.univ.filter (fun j : Fin (finrank (ZMod 2) U) => j.1 < k - 1), c' j • bU j := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [c', hj]
          _ = ∑ i : Fin (k - 1), c i • bU ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩ := by
              refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro i _; exact ⟨⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩, by simp [i.isLt], Fin.ext rfl⟩
              · intro j hj; have hlt : j.1 < k - 1 := (Finset.mem_filter.mp hj).2; simp [c', hlt]
          _ = 0 := hsumU
      intro i
      have h0 := hind c' hc'0 ⟨i.1, lt_of_lt_of_le i.isLt hU_dim⟩
      simpa [c', i.isLt] using h0
    obtain ⟨w, hw⟩ := exists_dual_dotProduct_of_linearIndependent v hv_indep
    let xs : Fin (k - 1) → (Fin (k + 1) → ZMod 2) := fun i => Fin.cons 1 (w i)
    refine separable_rank_ge_of_identity_submatrix hGH xs ys fun i j => ?_
    have hyj0 : (ys j).1 0 = 0 := (bU ⟨j.1, lt_of_lt_of_le j.isLt hU_dim⟩).2.1
    simp only [polarForm, Prod.mk_add_mk, add_zero, zero_add, g_k, Prod.fst_zero, Prod.snd_zero,
      Pi.zero_apply, dotProduct, zero_mul, mul_zero, Finset.sum_const_zero]
    have hcons : ∀ t : Fin k, xs i t.succ = w i t := fun t => by simp [xs]
    have hx0 : xs i 0 = 1 := rfl
    simp only [hyj0, hx0, add_zero, one_mul, hcons]
    have hcomm : ∑ t : Fin k, w i t * (ys j).1 t.succ = dotProduct (v j) (w i) := by
      unfold dotProduct v; refine Finset.sum_congr rfl fun t _ => mul_comm _ _
    rw [hcomm, hw j i]; by_cases hij : i = j <;> simp [hij, eq_comm]

/-- **`[WALL 30C — LINEAR-SPAN TRAP FOR Span(Aff_A · Quad_B)]`:**
For EVERY `k : ℕ`, the quarter-weight function `h_k(a, b) = b₀ · ∑_{i=1}^k a_i b_i` on
`𝔽₂^k × 𝔽₂^{k+1}` lies explicitly in `Span(Aff_A · Quad_B)` (`= ∑_i a_i · (b₀ b_i)`), satisfies
`4 * wtZ2 h_k ≤ Fintype.card`, AND has **exact** cross-polar separable rank `k` (`≥ k` AND `≤ k`)!
Therefore one cannot quotient out `Span(Aff_A · Quad_B)` globally. -/
theorem wall30C_linear_span_trap_affA_quadB (k : ℕ) :
    let h_k : (Fin k → ZMod 2) × (Fin (k + 1) → ZMod 2) → ZMod 2 :=
      fun p => p.2 0 * dotProduct p.1 (fun i : Fin k => p.2 i.succ)
    (4 * wtZ2 h_k ≤ Fintype.card ((Fin k → ZMod 2) × (Fin (k + 1) → ZMod 2))) ∧
    (∃ (G : Fin k → (Fin k → ZMod 2) → ZMod 2) (H : Fin k → (Fin (k + 1) → ZMod 2) → ZMod 2),
      ∀ a b, polarForm h_k (a, 0) (0, b) = ∑ r : Fin k, G r a * H r b) ∧
    (∀ {R : ℕ} (G : Fin R → (Fin k → ZMod 2) → ZMod 2) (H : Fin R → (Fin (k + 1) → ZMod 2) → ZMod 2),
      (∀ a b, polarForm h_k (a, 0) (0, b) = ∑ r : Fin R, G r a * H r b) → k ≤ R) := by
  intro h_k
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Quarter-weight: `wtZ2 h_k = wtZ2 dotProduct = (2^(2k) - 2^k) / 2 ≤ 2^(2k+1) / 4`
    let split : ((Fin k → ZMod 2) × (Fin (k + 1) → ZMod 2)) ≃
        (ZMod 2 × ((Fin k → ZMod 2) × (Fin k → ZMod 2))) :=
      { toFun := fun p => (p.2 0, (p.1, fun i => p.2 i.succ))
        invFun := fun q => (q.2.1, Fin.cons q.1 q.2.2)
        left_inv := fun p => Prod.ext rfl (funext fun i => by cases i using Fin.cases <;> rfl)
        right_inv := fun q => rfl }
    have hwt_eq : wtZ2 h_k =
        wtZ2 (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dotProduct p.1 p.2) := by
      unfold wtZ2
      refine Finset.card_bij (fun p _ => (split p).2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h_k] at hp ⊢
        change dotProduct p.1 (fun i : Fin k => p.2 i.succ) = 1
        rcases zmod2_eq_zero_or_one (p.2 0) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (dotProduct p.1 (fun i : Fin k => p.2 i.succ)) with h2 | h2 <;>
          simp_all
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h_k] at hp₁ hp₂
        have hb1 : p₁.2 0 = 1 := by
          rcases zmod2_eq_zero_or_one (p₁.2 0) with h0 | h0
          · rw [h0, zero_mul] at hp₁; exact absurd hp₁ (by decide)
          · exact h0
        have hb2 : p₂.2 0 = 1 := by
          rcases zmod2_eq_zero_or_one (p₂.2 0) with h0 | h0
          · rw [h0, zero_mul] at hp₂; exact absurd hp₂ (by decide)
          · exact h0
        exact split.injective (Prod.ext (by change p₁.2 0 = p₂.2 0; rw [hb1, hb2]) h)
      · intro q hq
        refine ⟨split.symm (1, q), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h_k, split]
        change (1 : ZMod 2) * dotProduct q.1 q.2 = 1
        rw [one_mul]; exact hq
    have hdp := two_mul_wtZ2_dotProduct k
    have hdp_le : 2 * wtZ2 (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dotProduct p.1 p.2) ≤ 2 ^ (2 * k) :=
      Nat.le_of_add_right_le (le_of_eq hdp)
    have hcard : Fintype.card ((Fin k → ZMod 2) × (Fin (k + 1) → ZMod 2)) = 2 * 2 ^ (2 * k) := by
      rw [Fintype.card_prod, card_fin_fun_zmod2, card_fin_fun_zmod2, ← pow_add]
      have hexp : k + (k + 1) = 1 + 2 * k := by omega
      rw [hexp, pow_add, pow_one]
    rw [hwt_eq, hcard]; omega
  · -- 2. Exact upper bound `≤ k` (explicit membership in `Span(Aff_A · Quad_B)`)
    refine ⟨fun r a => a r, fun r b => b 0 * b r.succ, fun a b => ?_⟩
    simp only [polarForm, Prod.mk_add_mk, add_zero, zero_add, h_k, Prod.fst_zero, Prod.snd_zero,
      Pi.zero_apply, dotProduct, zero_mul, mul_zero, Finset.sum_const_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  · -- 3. Exact lower bound `≥ k` via `k × k` identity submatrix `a = e_i`, `b = Fin.cons 1 e_j`!
    intro R G H hGH
    let xs : Fin k → (Fin k → ZMod 2) := fun i => Pi.single i 1
    let ys : Fin k → (Fin (k + 1) → ZMod 2) := fun j => Fin.cons 1 (Pi.single j 1)
    refine separable_rank_ge_of_identity_submatrix hGH xs ys fun i j => ?_
    simp only [polarForm, Prod.mk_add_mk, add_zero, zero_add, h_k, Prod.fst_zero, Prod.snd_zero,
      Pi.zero_apply, dotProduct, zero_mul, mul_zero, Finset.sum_const_zero]
    have hcons : ∀ t : Fin k, ys j t.succ = (Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) t := fun t => by simp [ys]
    have hy0 : ys j 0 = 1 := rfl
    simp only [hy0, one_mul, hcons, xs, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro t _ hti; simp [hti]
    · intro hm; exact absurd (Finset.mem_univ i) hm

end FrontARimWalls

/-!
## Section 5: Front B2 — Tight Rank-`r` Affine Degree-4 Peeling (`d₂ + (r - 1) · d₃`)
## & Exact Degree-4 Quarter-Weight Dichotomy Wall (`Wall 30E`)

We close the gap on bounded-rank degree-4 / higher-degree gates and seal the exact rim wall for
unstructured degree-4 quarter-weight dichotomies:

1. **Affine Program Shifting (`shiftProgram`):** Shifting an `MCProgram` by any vector `s : 𝔽₂^N`
   adds `s i` on input wires (gate wires equal `P.wireZ2 i (x + s)`; input wires equal
   `P.wireZ2 i (x + s) + s i`), matching `degQuotDimOn` and `polarForm` of the translated original
   wires (general cubic `polarForm`s change under translation). This composes affine degree-4
   peeling cleanly with `Track23.deg3_non_erasure_one_cut_peeling` and `separable_polarForm_affine_tensor_rank_le`.
2. **Radical-Free Affine Quadratic Collapse (`radical_free_quad_affine_const_codim_le` &
   `tight_symp_half_rank_affine_collapse`):** Every radical-free quadratic of symplectic half-rank
   `≤ r` (both `Arf = 0` and `Arf = 1`!) collapses to a constant on an **affine** subspace `I + s`
   of codimension `≤ r` (saving a full cut over linear codimension `r + 1`), and the class
   `HasTightSympHalfRankLe r` (`HasSympHalfRankLe (r - 1) ∨ (HasSympHalfRankLe r ∧ IsRadicalFree)`)
   is invariant under arbitrary affine restrictions `V + s₀` via evenness of alternating rank!
3. **`track30_tight_rank_bounded_deg4_beyond_track23`:** For every `n : ℕ`, `1 ≤ r`, and every
   circuit `C` computing `f2MM n` with `IsTightRankBoundedAbove3 r C.program`:
   `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (r - 1) * degQuotDim C.program 3)) ≤ 3150 * C.mcSize`,
   tightening Track 23 (`d₂ + r d₃`, broader factor class) when `d₃ > 0` and Track 12 (`2 d₂ + (r - 1) d₃`,
   multiplier `2` vs `3150`) when `d₂ > 0`. At `r = 1` (`track30_rank2_quad_factor_deg4_zero_d3_penalty`),
   radical-free rank-2 factors incur **ZERO `d₃` penalty**: `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize`!
4. **`wall30E_deg4_quarter_weight_dichotomy`:** For every `k ≥ 1`, the single-AND-gate degree-4
   product `f_k(a, b, c, d) = (∑_{i=1}^k a_i b_i)(∑_{i=1}^k c_i d_i)` on `4 k` variables has
   `IsDegLe 4 f_k`, strictly sub-quarter weight `4 * wtZ2 f_k < 2^(4k)`, resists EVERY affine
   subspace of codimension `< k` from dropping to `IsDegLe 3`, AND has two-argument `polarForm`
   separable rank `≥ k²`. Thus Track 23's `RM(3)` quarter-weight dichotomy has NO degree-4 analogue!
-/

section FrontB2TightDeg4AndWall30E

open Module Submodule

/-! ### 5.1 Affine Shift of `MCProgram` and Affine Degree Quotient Dimension -/

/-- Shift an `MCAffine (N + g)` by adding constants `s j` to the `N` input wires. -/
def shiftAffine {N g : ℕ} (s : Fin N → ZMod 2) (a : MCAffine (N + g)) : MCAffine (N + g) where
  const := z2ToBool (boolToZ2 a.const + ∑ j : Fin N, boolToZ2 (a.mask ⟨j.1, by omega⟩) * s j)
  mask := a.mask

/-- Shift every gate of an `MCProgram N g` by `s : Fin N → ZMod 2`. -/
def shiftProgram {N : ℕ} (s : Fin N → ZMod 2) : ∀ {g : ℕ}, MCProgram N g → MCProgram N g
  | 0, .empty => .empty
  | _ + 1, .gate prev line =>
      .gate (shiftProgram s prev) { lhs := shiftAffine s line.lhs, rhs := shiftAffine s line.rhs }

lemma shiftProgram_wireZ2 {N : ℕ} (s : Fin N → ZMod 2) :
    ∀ {g : ℕ} (P : MCProgram N g) (x : Fin N → ZMod 2),
      (∀ (i : Fin (N + g)) (hi : i.1 < N),
        (shiftProgram s P).wireZ2 i x = P.wireZ2 i (x + s) + s ⟨i.1, hi⟩) ∧
      (∀ (i : Fin (N + g)), N ≤ i.1 →
        (shiftProgram s P).wireZ2 i x = P.wireZ2 i (x + s)) := by
  intro g P
  induction P with
  | empty =>
      intro x
      refine ⟨fun i hi => ?_, fun i _hi => by omega⟩
      have h1 : (shiftProgram s (MCProgram.empty (n := N))).wireZ2 i x = x ⟨i.1, hi⟩ :=
        mcProgram_input_wire_eq _ ⟨i.1, hi⟩ x
      have h2 : (MCProgram.empty (n := N)).wireZ2 i (x + s) = (x + s) ⟨i.1, hi⟩ :=
        mcProgram_input_wire_eq _ ⟨i.1, hi⟩ (x + s)
      rw [h1, h2, Pi.add_apply, add_assoc, zmod2_add_self]
      exact (add_zero _).symm
  | @gate g prev line ih =>
      intro x
      obtain ⟨ih_in, ih_gate⟩ := ih x
      have heval : ∀ (a : MCAffine (N + g)),
          boolToZ2 (shiftAffine s a).const +
            ∑ j : Fin (N + g), boolToZ2 ((shiftAffine s a).mask j) * (shiftProgram s prev).wireZ2 j x =
          boolToZ2 a.const +
            ∑ j : Fin (N + g), boolToZ2 (a.mask j) * prev.wireZ2 j (x + s) := by
        intro a
        have hconst : boolToZ2 (shiftAffine s a).const =
            boolToZ2 a.const + ∑ j : Fin N, boolToZ2 (a.mask ⟨j.1, by omega⟩) * s j := by
          simp [shiftAffine, boolToZ2_z2ToBool]
        rw [hconst]
        change (boolToZ2 a.const + ∑ j : Fin N, boolToZ2 (a.mask ⟨j.1, by omega⟩) * s j) +
            ∑ j : Fin (N + g), boolToZ2 (a.mask j) * (shiftProgram s prev).wireZ2 j x = _
        have hsum_diff :
            ∑ j : Fin (N + g), boolToZ2 (a.mask j) * (shiftProgram s prev).wireZ2 j x =
            (∑ j : Fin (N + g), boolToZ2 (a.mask j) * prev.wireZ2 j (x + s)) +
            (∑ j : Fin (N + g), if h : j.1 < N then boolToZ2 (a.mask j) * s ⟨j.1, h⟩ else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.1 < N
          · rw [ih_in j hj, dite_eq_left hj]; ring
          · rw [ih_gate j (by omega), dite_eq_right hj, add_zero]
        have hsum_in :
            (∑ j : Fin (N + g), if h : j.1 < N then boolToZ2 (a.mask j) * s ⟨j.1, h⟩ else 0) =
            ∑ j : Fin N, boolToZ2 (a.mask ⟨j.1, by omega⟩) * s j := by
          calc (∑ j : Fin (N + g), if h : j.1 < N then boolToZ2 (a.mask j) * s ⟨j.1, h⟩ else 0)
              = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + g) => j.1 < N),
                  if h : j.1 < N then boolToZ2 (a.mask j) * s ⟨j.1, h⟩ else 0 := by
                  symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  exact dite_eq_right hj
            _ = ∑ j : Fin N, boolToZ2 (a.mask ⟨j.1, by omega⟩) * s j := by
                  refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                  · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                  · intro j hj
                    have hlt : j.1 < N := (Finset.mem_filter.mp hj).2
                    exact dite_eq_left hlt
        rw [hsum_diff, hsum_in]
        set c0 := boolToZ2 a.const
        set S1 := ∑ j : Fin N, boolToZ2 (a.mask ⟨j.1, by omega⟩) * s j
        set S2 := ∑ j : Fin (N + g), boolToZ2 (a.mask j) * prev.wireZ2 j (x + s)
        calc (c0 + S1) + (S2 + S1) = c0 + S2 + (S1 + S1) := by ring
          _ = c0 + S2 := by rw [zmod2_add_self, add_zero]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have h1 := mcProgram_input_wire_eq (shiftProgram s (.gate prev line)) ⟨i.1, hi⟩ x
        have h2 := mcProgram_input_wire_eq (.gate prev line) ⟨i.1, hi⟩ (x + s)
        have hidx : (⟨i.1, by omega⟩ : Fin (N + (g + 1))) = i := Fin.ext rfl
        rw [hidx] at h1 h2
        rw [h1, h2, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
      · by_cases hlt : i.1 < N + g
        · have hi_eq : i = (⟨i.1, hlt⟩ : Fin (N + g)).castSucc := Fin.ext rfl
          rw [hi_eq]
          change (MCProgram.gate (shiftProgram s prev) _).wireZ2 _ x = (MCProgram.gate prev line).wireZ2 _ (x + s)
          rw [mcProgram_wireZ2_castSucc, mcProgram_wireZ2_castSucc]
          exact ih_gate ⟨i.1, hlt⟩ hi
        · have hi_eq : i = Fin.last (N + g) := Fin.ext (by dsimp only [Fin.val_last]; omega)
          rw [hi_eq]
          change (MCProgram.gate (shiftProgram s prev)
            { lhs := shiftAffine s line.lhs, rhs := shiftAffine s line.rhs }).wireZ2 (Fin.last (N + g)) x =
            (MCProgram.gate prev line).wireZ2 (Fin.last (N + g)) (x + s)
          rw [mcProgram_wireZ2_last, mcProgram_wireZ2_last, heval line.lhs, heval line.rhs]

lemma shiftProgram_wireZ2_diff_const {N g : ℕ} (s : Fin N → ZMod 2) (P : MCProgram N g)
    (i : Fin (N + g)) :
    ∃ c : ZMod 2, ∀ x : Fin N → ZMod 2, (shiftProgram s P).wireZ2 i x = P.wireZ2 i (x + s) + c := by
  by_cases hi : i.1 < N
  · exact ⟨s ⟨i.1, hi⟩, fun x => (shiftProgram_wireZ2 s P x).1 i hi⟩
  · exact ⟨0, fun x => by rw [add_zero]; exact (shiftProgram_wireZ2 s P x).2 i (by omega)⟩

/-- Degree-`> d` wire quotient dimension of `P` on an affine subspace `V + s`. -/
noncomputable def degQuotDimOnAffine {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (s : Fin N → ZMod 2) : ℕ :=
  finrank (ZMod 2) (Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i (x.1 + s))))

lemma degQuotDimOnAffine_zero {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) :
    degQuotDimOnAffine P d V 0 = degQuotDimOn P d V := by
  have hS : Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i (x.1 + 0))) =
    Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1)) := by
    congr 1; ext q; simp only [add_zero]
  exact congrArg (fun S : Submodule (ZMod 2) ((V → ZMod 2) ⧸ degLeSubmodule V d) => finrank (ZMod 2) S) hS

lemma degQuotDimOn_shiftProgram {N m d : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (s : Fin N → ZMod 2) :
    degQuotDimOn (shiftProgram s P) d V = degQuotDimOnAffine P d V s := by
  have hS : Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => (shiftProgram s P).wireZ2 i x.1)) =
    Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i (x.1 + s))) := by
    congr 1
    ext q
    simp only [Set.mem_range]
    constructor <;> (rintro ⟨i, rfl⟩; refine ⟨i, ?_⟩)
    · obtain ⟨c, hc⟩ := shiftProgram_wireZ2_diff_const s P i
      rw [Submodule.Quotient.eq]
      have hdiff : (fun x : V => P.wireZ2 i (x.1 + s)) - (fun x : V => (shiftProgram s P).wireZ2 i x.1) =
          fun _ => c := by
        funext x
        change P.wireZ2 i (x.1 + s) - (shiftProgram s P).wireZ2 i x.1 = c
        rw [hc x.1, zmod2_sub_eq_add, ← add_assoc, zmod2_add_self, zero_add]
      rw [hdiff]; exact isDegLe_const d c
    · obtain ⟨c, hc⟩ := shiftProgram_wireZ2_diff_const s P i
      rw [Submodule.Quotient.eq]
      have hdiff : (fun x : V => (shiftProgram s P).wireZ2 i x.1) - (fun x : V => P.wireZ2 i (x.1 + s)) =
          fun _ => c := by
        funext x
        change (shiftProgram s P).wireZ2 i x.1 - P.wireZ2 i (x.1 + s) = c
        rw [hc x.1, zmod2_sub_eq_add, add_comm (P.wireZ2 i (x.1 + s)) c, add_assoc, zmod2_add_self, add_zero]
      rw [hdiff]; exact isDegLe_const d c
  exact congrArg (fun S : Submodule (ZMod 2) ((V → ZMod 2) ⧸ degLeSubmodule V d) => finrank (ZMod 2) S) hS

lemma shiftProgram_isDegLe_iff {N m d : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (s : Fin N → ZMod 2) (i : Fin (N + m)) :
    IsDegLe d (fun x : V => (shiftProgram s P).wireZ2 i x.1) ↔
      IsDegLe d (fun x : V => P.wireZ2 i (x.1 + s)) := by
  obtain ⟨c, hc⟩ := shiftProgram_wireZ2_diff_const s P i
  constructor
  · intro h
    have heq : (fun x : V => P.wireZ2 i (x.1 + s)) =
        (fun x : V => (shiftProgram s P).wireZ2 i x.1) + fun _ => c := by
      funext x; change P.wireZ2 i (x.1 + s) = (shiftProgram s P).wireZ2 i x.1 + c
      rw [hc x.1, add_assoc, zmod2_add_self, add_zero]
    rw [heq]; exact isDegLe_add h (isDegLe_const d c)
  · intro h
    have heq : (fun x : V => (shiftProgram s P).wireZ2 i x.1) =
        (fun x : V => P.wireZ2 i (x.1 + s)) + fun _ => c := funext fun x => hc x.1
    rw [heq]; exact isDegLe_add h (isDegLe_const d c)

lemma shiftProgram_polarForm_eq {N m : ℕ} (P : MCProgram N m)
    (W : Submodule (ZMod 2) (Fin N → ZMod 2)) (s : Fin N → ZMod 2) (i : Fin (N + m)) (x y : W) :
    polarForm (fun z : W => (shiftProgram s P).wireZ2 i z.1) x y =
      polarForm (fun z : W => P.wireZ2 i (z.1 + s)) x y := by
  obtain ⟨c, hc⟩ := shiftProgram_wireZ2_diff_const s P i
  have heq : (fun z : W => (shiftProgram s P).wireZ2 i z.1) =
      (fun z : W => P.wireZ2 i (z.1 + s)) + fun _ => c := funext fun z => hc z.1
  rw [heq, polarForm_add_fn, polarForm_const, add_zero]

/-- Strict drop of `degQuotDimOnAffine P d` upon restricting `(V, s)` to an affine subspace `(K, s₁ + s)`. -/
lemma degQuotDimOnAffine_strict_drop_span {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    {K V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hKV : K ≤ V)
    (s : Fin N → ZMod 2) (s₁ : V)
    (f : V → ZMod 2)
    (hf_mem : Submodule.Quotient.mk (p := degLeSubmodule V d) f ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i (x.1 + s))))
    (hf_not : ¬ IsDegLe d f)
    (hf_K : IsDegLe d (fun x : K => f (Submodule.inclusion hKV x + s₁))) :
    degQuotDimOnAffine P d K (s₁.1 + s) + 1 ≤ degQuotDimOnAffine P d V s := by
  let S_V := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i (x.1 + s)))
  let S_K := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule K d) (fun x : K => P.wireZ2 i (x.1 + (s₁.1 + s))))
  let resA : (V → ZMod 2) →ₗ[ZMod 2] (K → ZMod 2) :=
    { toFun := fun g x => g (Submodule.inclusion hKV x + s₁)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_deg : ∀ g : V → ZMod 2, IsDegLe d g → IsDegLe d (resA g) := fun g hg dirs x => by
    have hcomp := f2DerivIter_comp_affine (Submodule.inclusion hKV) s₁ dirs g x
    change f2DerivIter dirs (fun z : K => g (Submodule.inclusion hKV z + s₁)) x = 0
    rw [hcomp]
    exact hg (fun i => Submodule.inclusion hKV (dirs i)) (Submodule.inclusion hKV x + s₁)
  let resQ : ((V → ZMod 2) ⧸ degLeSubmodule V d) →ₗ[ZMod 2] ((K → ZMod 2) ⧸ degLeSubmodule K d) :=
    Submodule.mapQ (degLeSubmodule V d) (degLeSubmodule K d) resA (fun g hg => hres_deg g hg)
  let φ : S_V →ₗ[ZMod 2] ((K → ZMod 2) ⧸ degLeSubmodule K d) := resQ.comp S_V.subtype
  have hS_K_le : S_K ≤ LinearMap.range φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i (x.1 + s)),
      Submodule.subset_span ⟨i, rfl⟩⟩, ?_⟩
    change Submodule.Quotient.mk (p := degLeSubmodule K d)
        (fun x : K => P.wireZ2 i ((Submodule.inclusion hKV x + s₁).1 + s)) =
      Submodule.Quotient.mk (p := degLeSubmodule K d) (fun x : K => P.wireZ2 i (x.1 + (s₁.1 + s)))
    congr 1; funext x; rw [Submodule.coe_add, Submodule.coe_inclusion, add_assoc]
  have hker_pos : 1 ≤ finrank (ZMod 2) (LinearMap.ker φ) := by
    let v0 : S_V := ⟨Submodule.Quotient.mk (p := degLeSubmodule V d) f, hf_mem⟩
    have hv0_ne : v0 ≠ 0 := fun h0 => by
      have hq0 : Submodule.Quotient.mk (p := degLeSubmodule V d) f = 0 := congrArg Subtype.val h0
      exact hf_not ((Submodule.Quotient.mk_eq_zero _).mp hq0)
    have hv0_ker : v0 ∈ LinearMap.ker φ := by
      change Submodule.Quotient.mk (p := degLeSubmodule K d) (resA f) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr hf_K
    have h1 : finrank (ZMod 2) (Submodule.span (ZMod 2) ({v0} : Set S_V)) = 1 :=
      finrank_span_singleton hv0_ne
    have hle : Submodule.span (ZMod 2) ({v0} : Set S_V) ≤ LinearMap.ker φ := by
      rw [Submodule.span_singleton_le_iff_mem]; exact hv0_ker
    have hmono := Submodule.finrank_mono hle
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrg_ge : finrank (ZMod 2) S_K ≤ finrank (ZMod 2) (LinearMap.range φ) := Submodule.finrank_mono hS_K_le
  change finrank (ZMod 2) S_K + 1 ≤ finrank (ZMod 2) S_V
  omega

/-- Affine combination of wires lies in the degree quotient span on `(V, s)`. -/
lemma affine_wire_comb_mem_degQuotAffine_span {N m d : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (s : Fin N → ZMod 2)
    (c0 : ZMod 2) (coeff : Fin (N + m) → ZMod 2) :
    Submodule.Quotient.mk (p := degLeSubmodule V d)
      (fun x : V => c0 + ∑ i : Fin (N + m), coeff i * P.wireZ2 i (x.1 + s)) ∈
    Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i (x.1 + s))) := by
  let S := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (N + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i (x.1 + s)))
  have hfn : (fun x : V => c0 + ∑ i : Fin (N + m), coeff i * P.wireZ2 i (x.1 + s)) =
      (fun _ : V => c0) + ∑ i : Fin (N + m), coeff i • (fun x : V => P.wireZ2 i (x.1 + s)) := by
    funext x; simp [Finset.sum_apply]
  rw [hfn, Submodule.Quotient.mk_add]
  have hc0 : Submodule.Quotient.mk (p := degLeSubmodule V d) (fun _ : V => c0) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (isDegLe_const d c0)
  rw [hc0, zero_add]
  change (degLeSubmodule V d).mkQ (∑ i : Fin (N + m), coeff i • (fun x : V => P.wireZ2 i (x.1 + s))) ∈ S
  rw [map_sum]
  exact S.sum_mem fun i _ => by
    rw [map_smul]
    exact S.smul_mem (coeff i) (Submodule.subset_span ⟨i, rfl⟩)

lemma isDegLe_affine_wire_comb_affine {N m d : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (s : Fin N → ZMod 2)
    (c0 : ZMod 2) (k : ℕ) (hk : k ≤ N + m) (coeff : Fin k → ZMod 2)
    (hw : ∀ j : Fin k, IsDegLe d (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s))) :
    IsDegLe d (fun x : V => c0 + ∑ j : Fin k, coeff j * P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s)) := by
  have hfn : (fun x : V => c0 + ∑ j : Fin k, coeff j * P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s)) =
      (fun _ : V => c0) + fun x : V => ∑ j : Fin k, coeff j * P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s) := rfl
  rw [hfn]
  refine isDegLe_add (isDegLe_const d c0) ?_
  have hsum : ∀ (S : Finset (Fin k)),
      IsDegLe d (fun x : V => ∑ j ∈ S, coeff j * P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s)) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simpa using isDegLe_const d 0
    | @insert a S ha ih =>
        have heq : (fun x : V => ∑ j ∈ insert a S, coeff j * P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s)) =
            (fun x : V => coeff a * P.wireZ2 ⟨a.1, by omega⟩ (x.1 + s)) +
            (fun x : V => ∑ j ∈ S, coeff j * P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s)) := by
          funext x; simp [Finset.sum_insert ha]
        rw [heq]; exact isDegLe_add (isDegLe_smul (coeff a) (hw a)) ih
  exact hsum Finset.univ

/-! ### 5.2 Evenness of Alternating Rank, Radical-Free Affine Collapse, & Tight Rank-`r` Peeling -/

/-- Any alternating bilinear form `B : E →ₗ E →ₗ 𝔽₂` on a finite-dimensional `𝔽₂`-space has even rank. -/
lemma alternating_finrank_range_even :
    ∀ (d : ℕ) {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E],
      finrank (ZMod 2) E = d →
      ∀ (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2), (∀ x, B x x = 0) →
        Even (finrank (ZMod 2) (LinearMap.range B)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro E _ _ _ hd B halt
      by_cases hB0 : B = 0
      · rw [hB0, LinearMap.range_zero, finrank_bot]; exact ⟨0, rfl⟩
      · have hex : ∃ u v : E, B u v = 1 := by
          by_contra hall; push Not at hall
          apply hB0; exact LinearMap.ext fun u => LinearMap.ext fun v => by
            rcases zmod2_eq_zero_or_one (B u v) with h0 | h1
            · exact h0
            · exact absurd h1 (hall u v)
        obtain ⟨u, v, huv⟩ := hex
        have hsymm : ∀ x y, B x y = B y x := fun x y => by
          have h := alternating_skew B halt x y
          rw [zmod2_neg_eq] at h; exact h.symm
        have hvu : B v u = 1 := by rw [hsymm]; exact huv
        let H : Submodule (ZMod 2) E := LinearMap.ker (B u) ⊓ LinearMap.ker (B v)
        let φ : E →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
          { toFun := fun x i => if i = 0 then B u x else B v x
            map_add' := fun _ _ => by funext i; simp only [Pi.add_apply, map_add]; split_ifs <;> rfl
            map_smul' := fun _ _ => by funext i; simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
        have hker_φ : LinearMap.ker φ = H := by
          ext x; simp only [LinearMap.mem_ker, H, Submodule.mem_inf]
          constructor
          · intro h; exact ⟨by simpa [φ] using congrFun h 0, by simpa [φ] using congrFun h 1⟩
          · rintro ⟨h1, h2⟩; funext i; fin_cases i <;> simp [φ, h1, h2]
        have hsurj_φ : Function.Surjective φ := fun w => by
          refine ⟨w 1 • u + w 0 • v, ?_⟩
          funext i; fin_cases i
          · change B u (w 1 • u + w 0 • v) = w 0; simp [map_add, map_smul, halt u, huv]
          · change B v (w 1 • u + w 0 • v) = w 1; simp [map_add, map_smul, halt v, hvu]
        have hH_dim : finrank (ZMod 2) H + 2 = finrank (ZMod 2) E := by
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [LinearMap.range_eq_top.mpr hsurj_φ, finrank_top, Module.finrank_fin_fun, hker_φ] at hrn
          omega
        let BH : H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun x => (B x.1).comp H.subtype
            map_add' := fun _ _ => LinearMap.ext fun _ => by change B (_ + _) _ = _; simp [map_add]
            map_smul' := fun _ _ => LinearMap.ext fun _ => by change B (_ • _) _ = _; simp [map_smul] }
        have hker_le_H : LinearMap.ker B ≤ H := fun x hx => by
          refine ⟨by change B u x = 0; rw [hsymm]; exact LinearMap.congr_fun hx u,
                  by change B v x = 0; rw [hsymm]; exact LinearMap.congr_fun hx v⟩
        have hker_eq : ∀ x : H, x ∈ LinearMap.ker BH ↔ x.1 ∈ LinearMap.ker B := fun x => by
          constructor
          · intro hx
            refine LinearMap.ext fun y => ?_
            let h : E := y + B v y • u + B u y • v
            have hh_mem : h ∈ H := by
              constructor
              · change B u (y + B v y • u + B u y • v) = 0
                simp [map_add, map_smul, halt u, huv, zmod2_add_self]
              · change B v (y + B v y • u + B u y • v) = 0
                simp [map_add, map_smul, halt v, hvu, add_right_comm, zmod2_add_self]
            have hy_eq : y = h + B v y • u + B u y • v := by
              dsimp only [h]
              have h2 : ∀ z : E, z + z = 0 := fun z => by
                have := add_smul (1 : ZMod 2) (1 : ZMod 2) z
                have h11 : (1 : ZMod 2) + 1 = 0 := rfl
                rw [h11, zero_smul, one_smul] at this; exact this.symm
              calc y = y + (B v y • u + B v y • u) + (B u y • v + B u y • v) := by rw [h2, h2, add_zero, add_zero]
                _ = (y + B v y • u + B u y • v) + B v y • u + B u y • v := by abel
            change B x.1 y = 0
            rw [hy_eq, map_add, map_add, map_smul, map_smul]
            have hxu : B x.1 u = 0 := by rw [hsymm]; exact x.2.1
            have hxv : B x.1 v = 0 := by rw [hsymm]; exact x.2.2
            have hxh : B x.1 h = 0 := LinearMap.congr_fun hx ⟨h, hh_mem⟩
            rw [hxh, hxu, hxv]; simp
          · intro hx; exact LinearMap.ext fun z => LinearMap.congr_fun hx z.1
        let eKer : LinearMap.ker BH ≃ₗ[ZMod 2] LinearMap.ker B :=
          { toFun := fun x => ⟨x.1.1, (hker_eq x.1).mp x.2⟩
            invFun := fun x => ⟨⟨x.1, hker_le_H x.2⟩, (hker_eq ⟨x.1, hker_le_H x.2⟩).mpr x.2⟩
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have hrk_eq : finrank (ZMod 2) (LinearMap.range B) = finrank (ZMod 2) (LinearMap.range BH) + 2 := by
          have hrnB := LinearMap.finrank_range_add_finrank_ker B
          have hrnBH := LinearMap.finrank_range_add_finrank_ker BH
          rw [eKer.finrank_eq] at hrnBH
          omega
        obtain ⟨k, hk⟩ := ih (finrank (ZMod 2) H) (by omega) rfl BH (fun x => halt x.1)
        exact ⟨k + 1, by omega⟩

/-- **`[FRONT B2 KEY LEMMA — RADICAL-FREE AFFINE QUADRATIC COLLAPSE (ARF 0 & ARF 1)]`:**
Every radical-free quadratic `f : E → 𝔽₂` of symplectic half-rank `≤ r` becomes constant on an
**affine** subspace `I + s` of codimension **`≤ r`** (saving 1 full cut over linear codim `r + 1`)! -/
theorem radical_free_quad_affine_const_codim_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {r : ℕ} {f : E → ZMod 2}
    (hf : HasSympHalfRankLe r f) (hrf : IsRadicalFree f) :
    ∃ (I : Submodule (ZMod 2) E) (s : E) (c : ZMod 2),
      finrank (ZMod 2) E - finrank (ZMod 2) I ≤ r ∧ ∀ x ∈ I, f (x + s) = c := by
  classical
  obtain ⟨_, B, hB, hrk⟩ := hf
  have halt : ∀ x, B x x = 0 := fun x => by rw [hB, polarForm_self]
  have hsymm : ∀ x y, B x y = B y x := fun x y => by rw [hB, hB, polarForm_symm]
  obtain ⟨I₀, hI₀_codim, hI₀_iso⟩ := alternating_exists_isotropic_codim_le r B halt hrk
  let I : Submodule (ZMod 2) E := I₀ ⊔ LinearMap.ker B
  have hI_codim : finrank (ZMod 2) E - finrank (ZMod 2) I ≤ r := by
    have hmono : finrank (ZMod 2) I₀ ≤ finrank (ZMod 2) I := Submodule.finrank_mono le_sup_left
    omega
  have hI_iso : ∀ x ∈ I, ∀ y ∈ I, B x y = 0 := by
    intro x hx y hy
    rcases Submodule.mem_sup.mp hx with ⟨a₁, ha₁, k₁, hk₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨a₂, ha₂, k₂, hk₂, rfl⟩
    rw [map_add B, LinearMap.add_apply, map_add, map_add]
    have h11 : B a₁ a₂ = 0 := hI₀_iso a₁ ha₁ a₂ ha₂
    have h12 : B a₁ k₂ = 0 := by rw [hsymm]; exact LinearMap.congr_fun hk₂ a₁
    have h21 : B k₁ a₂ = 0 := LinearMap.congr_fun hk₁ a₂
    have h22 : B k₁ k₂ = 0 := LinearMap.congr_fun hk₁ k₂
    change (B a₁ a₂ + B a₁ k₂) + (B k₁ a₂ + B k₁ k₂) = 0
    rw [h11, h12, h21, h22]; simp
  have hpf0 : ∀ x y : I, polarForm (fun z : I => f z.1) x y = 0 := fun x y => by
    change polarForm f x.1 y.1 = 0
    rw [← hB x.1 y.1]; exact hI_iso x.1 x.2 y.1 y.2
  obtain ⟨L, c0, haff⟩ := (polarForm_eq_zero_iff_affine (fun z : I => f z.1)).mp hpf0
  have hc0_eq : c0 = f 0 := by
    have h0 := haff 0; simp only [map_zero, zero_add] at h0; exact h0.symm
  let K_in_I : Submodule (ZMod 2) I := (LinearMap.ker B).comap I.subtype
  have hL_ker : ∀ x ∈ K_in_I, L x = 0 := fun x hx => by
    have hrad : ∀ y : E, polarForm f x.1 y = 0 := fun y => by
      rw [← hB x.1 y]; exact LinearMap.congr_fun hx y
    have hfx : f x.1 = f 0 := hrf x.1 hrad
    have h1 := haff x
    rw [hc0_eq] at h1
    calc L x = (L x + f 0) + f 0 := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = f x.1 + f 0 := by rw [← h1]
      _ = f 0 + f 0 := by rw [hfx]
      _ = 0 := zmod2_add_self _
  obtain ⟨U_I, hKU⟩ := Submodule.exists_isCompl K_in_I
  let bU := Module.finBasis (ZMod 2) U_I
  let k : ℕ := finrank (ZMod 2) U_I
  let B_u : Fin k → (E →ₗ[ZMod 2] ZMod 2) := fun i => B (bU i).1.1
  have hBu_li : LinearIndependent (ZMod 2) B_u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsumB : B (∑ i : Fin k, g i • (bU i).1.1) = 0 := by
      rw [map_sum]; simp_rw [map_smul]; exact hg
    let v : U_I := ∑ i : Fin k, g i • bU i
    have hv_ker : v.1 ∈ K_in_I := by
      change B v.1.1 = 0
      have hv_val : v.1.1 = ∑ i : Fin k, g i • (bU i).1.1 := by
        simp only [v, Submodule.coe_sum, SetLike.val_smul]
      rw [hv_val]; exact hsumB
    have hv_bot : v.1 ∈ K_in_I ⊓ U_I := ⟨hv_ker, v.2⟩
    rw [hKU.inf_eq_bot, Submodule.mem_bot] at hv_bot
    have hv0 : v = 0 := Subtype.ext hv_bot
    exact Fintype.linearIndependent_iff.mp bU.linearIndependent g hv0
  let ev : E →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun s i => B_u i s
      map_add' := fun _ _ => by funext i; exact map_add (B_u i) _ _
      map_smul' := fun _ _ => by funext i; exact map_smul (B_u i) _ _ }
  have hev_surj : Function.Surjective ev := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hlt : finrank (ZMod 2) (LinearMap.range ev) < k := by
      have hle : finrank (ZMod 2) (LinearMap.range ev) ≤ k := by
        have h := Submodule.finrank_le (LinearMap.range ev); rwa [Module.finrank_fin_fun] at h
      by_contra hge
      exact hne (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
    have hq_pos : 0 < finrank (ZMod 2) ((Fin k → ZMod 2) ⧸ LinearMap.range ev) := by
      have h := Submodule.finrank_quotient_add_finrank (LinearMap.range ev)
      rw [Module.finrank_fin_fun] at h; omega
    let dQ := finrank (ZMod 2) ((Fin k → ZMod 2) ⧸ LinearMap.range ev)
    let eQ : ((Fin k → ZMod 2) ⧸ LinearMap.range ev) ≃ₗ[ZMod 2] (Fin dQ → ZMod 2) :=
      finEquivOfFinrankEq rfl
    let ψ : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      (coordLin ⟨0, hq_pos⟩).comp (eQ.toLinearMap.comp (LinearMap.range ev).mkQ)
    let w : Fin k → ZMod 2 := fun i => ψ (Pi.single i 1)
    have hψ_eval : ∀ y : Fin k → ZMod 2, ψ y = ∑ i : Fin k, w i * y i := fun y => by
      have hy : y = ∑ i : Fin k, y i • Pi.single i (1 : ZMod 2) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy, map_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hsum0 : ∑ i : Fin k, w i • B_u i = 0 := by
      ext s
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      have h1 : ψ (ev s) = 0 := by
        have hmk : (LinearMap.range ev).mkQ (ev s) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨s, rfl⟩
        change (eQ ((LinearMap.range ev).mkQ (ev s))) ⟨0, hq_pos⟩ = 0
        rw [hmk, map_zero]; rfl
      rw [hψ_eval (ev s)] at h1; exact h1
    have hw0 : ∀ i : Fin k, w i = 0 := Fintype.linearIndependent_iff.mp hBu_li w hsum0
    have hψ_surj : ∃ y : Fin k → ZMod 2, ψ y = 1 := by
      obtain ⟨y, hy⟩ := (LinearMap.range ev).mkQ_surjective (eQ.symm (Pi.single ⟨0, hq_pos⟩ 1))
      refine ⟨y, ?_⟩
      change (eQ ((LinearMap.range ev).mkQ y)) ⟨0, hq_pos⟩ = 1
      rw [hy, eQ.apply_symm_apply]; simp
    obtain ⟨y, hy1⟩ := hψ_surj
    rw [hψ_eval y] at hy1
    have hy0 : ∑ i : Fin k, w i * y i = 0 := Finset.sum_eq_zero fun i _ => by rw [hw0 i, zero_mul]
    rw [hy0] at hy1; exact absurd hy1 (by decide)
  obtain ⟨s, hs⟩ := hev_surj (fun i => L (bU i).1)
  have hBs_eq_L : ∀ x : I, B s x.1 = L x := by
    intro x
    have hx_mem : x ∈ K_in_I ⊔ U_I := by rw [hKU.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx_mem with ⟨xk, hxk, xu, hxu, rfl⟩
    rw [Submodule.coe_add, map_add, map_add, hL_ker xk hxk, zero_add]
    have hB_xk : B s xk.1 = 0 := by rw [hsymm]; exact LinearMap.congr_fun hxk s
    rw [hB_xk, zero_add]
    have hxu_repr : (⟨xu, hxu⟩ : U_I) = ∑ i : Fin k, bU.repr ⟨xu, hxu⟩ i • bU i := (bU.sum_repr ⟨xu, hxu⟩).symm
    have hxu_val : xu = ∑ i : Fin k, bU.repr ⟨xu, hxu⟩ i • (bU i).1 := by
      have h := congrArg Subtype.val hxu_repr
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h
    rw [hxu_val, Submodule.coe_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [SetLike.val_smul, map_smul]
    congr 1
    rw [hsymm]; exact congrFun hs i
  refine ⟨I, s, f s, hI_codim, fun x hx => ?_⟩
  have hpf := hB s x
  unfold polarForm at hpf
  have hfx := haff ⟨x, hx⟩
  rw [hc0_eq] at hfx
  have hBsx := hBs_eq_L ⟨x, hx⟩
  rw [hBsx] at hpf
  have hadd : f (s + x) = L ⟨x, hx⟩ + f s + f x + f 0 := by
    calc f (s + x) = (f (s + x) + f s + f x + f 0) + f s + f x + f 0 := by
            have h := zmod2_add_self (f s); have h2 := zmod2_add_self (f x); have h3 := zmod2_add_self (f 0)
            calc f (s + x) = f (s + x) + (f s + f s) + (f x + f x) + (f 0 + f 0) := by rw [h, h2, h3]; simp
              _ = (f (s + x) + f s + f x + f 0) + f s + f x + f 0 := by ring
      _ = L ⟨x, hx⟩ + f s + f x + f 0 := by rw [← hpf]
  rw [add_comm x s, hadd, hfx]
  calc L ⟨x, hx⟩ + f s + (L ⟨x, hx⟩ + f 0) + f 0
      = (L ⟨x, hx⟩ + L ⟨x, hx⟩) + (f 0 + f 0) + f s := by ring
    _ = f s := by simp [zmod2_add_self]

/-- **`[FRONT B2 RESTRICTION INVARIANCE MIRACLE]`:**
For EVERY `r ≥ 1`, ANY `HasTightSympHalfRankLe r f` restricted to ANY affine subspace `V + s₀`
collapses to a constant on an affine sub-coset `K_V + (s_V + s₀)` of relative codimension `≤ r`!
(Either the restricted alternating rank drops to `≤ 2(r - 1)` so linear collapse takes `≤ r` cuts,
OR the rank stays `2 r` so `ker(B|_V) ⊆ ker B` preserves radical-freeness and affine collapse
takes `≤ r` cuts!) -/
theorem tight_symp_half_rank_affine_collapse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {r : ℕ} (hr : 1 ≤ r) {f : E → ZMod 2}
    (hf : HasTightSympHalfRankLe r f) (V : Submodule (ZMod 2) E) (s₀ : E) :
    ∃ (K_V : Submodule (ZMod 2) V) (s_V : V) (c : ZMod 2),
      finrank (ZMod 2) V - finrank (ZMod 2) K_V ≤ r ∧
      ∀ x ∈ K_V, f (x.1 + (s_V.1 + s₀)) = c := by
  let g : V → ZMod 2 := fun z => f (z.1 + s₀)
  have hg_pf : ∀ x y : V, polarForm g x y = polarForm f x.1 y.1 := fun x y => by
    unfold polarForm g
    have h1 : ∀ u v : E, polarForm (fun z => f (z + s₀)) u v = polarForm f u v := fun u v => by
      have hdeg2 : IsDegLe 2 f := by
        rcases hf with ⟨_, h⟩ | ⟨h, _⟩ <;> exact h.1
      have h3 := hdeg2 ![u, v, s₀] 0
      change f2Deriv u (f2Deriv v (f2Deriv s₀ f)) 0 = 0 at h3
      simp only [f2Deriv, zero_add] at h3
      unfold polarForm
      set X := f (u + v + s₀) + f (u + s₀) + f (v + s₀) + f (0 + s₀)
      set Y := f (u + v) + f u + f v + f 0
      have hXY : X + Y = 0 := by
        have hcomm : f (u + (v + s₀)) + f (u + v) + f (u + s₀) + f u +
            (f (v + s₀) + f v + f s₀ + f 0) = 0 := by
          simpa [add_assoc, add_comm, add_left_comm] using h3
        calc X + Y = (f (u + (v + s₀)) + f (u + v) + f (u + s₀) + f u +
              (f (v + s₀) + f v + f s₀ + f 0)) := by
                simp only [X, Y, zero_add, add_assoc]; ring
          _ = 0 := hcomm
      calc X = (X + Y) + Y := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = Y := by rw [hXY, zero_add]
    exact h1 x.1 y.1
  rcases hf with ⟨_, hf_rm1⟩ | ⟨hf_r, hrf⟩
  · -- Case 1: `HasSympHalfRankLe (r - 1) f` → linear collapse of `g` on `V` in `≤ (r - 1) + 1 = r` cuts!
    obtain ⟨hf2, B, hB, hrk⟩ := hf_rm1
    let BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => (B x.1).comp V.subtype
        map_add' := fun _ _ => LinearMap.ext fun _ => by change B (_ + _) _ = _; simp [map_add]
        map_smul' := fun _ _ => LinearMap.ext fun _ => by change B (_ • _) _ = _; simp [map_smul] }
    have hg_deg2 : IsDegLe 2 g := fun dirs z => by
      have hcomp := f2DerivIter_comp_affine V.subtype s₀ dirs f z
      change f2DerivIter dirs (fun w : V => f (V.subtype w + s₀)) z = 0
      rw [hcomp]; exact hf2 (fun i => V.subtype (dirs i)) (V.subtype z + s₀)
    have hBV_rk : finrank (ZMod 2) (LinearMap.range BV) ≤ 2 * (r - 1) := by
      let res : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
        { toFun := fun φ => φ.comp V.subtype, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hrg_le : LinearMap.range BV ≤ (LinearMap.range B).map res := by
        rintro ψ ⟨x, rfl⟩; exact ⟨B x.1, ⟨x.1, rfl⟩, rfl⟩
      exact le_trans (Submodule.finrank_mono hrg_le) (le_trans (Submodule.finrank_map_le res _) hrk)
    have hg_symp : HasSympHalfRankLe (r - 1) g :=
      ⟨hg_deg2, BV, fun x y => by rw [hg_pf x y]; exact hB x.1 y.1, hBV_rk⟩
    obtain ⟨K_V, c, hcodim, hconst⟩ := hasSympHalfRankLe_const_on_codim_le hg_symp
    refine ⟨K_V, 0, c, by omega, fun x hx => ?_⟩
    simpa [g] using hconst x hx
  · -- Case 2: `HasSympHalfRankLe r f ∧ IsRadicalFree f`!
    obtain ⟨hf2, B, hB, hrk⟩ := hf_r
    let BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => (B x.1).comp V.subtype
        map_add' := fun _ _ => LinearMap.ext fun _ => by change B (_ + _) _ = _; simp [map_add]
        map_smul' := fun _ _ => LinearMap.ext fun _ => by change B (_ • _) _ = _; simp [map_smul] }
    have hg_deg2 : IsDegLe 2 g := fun dirs z => by
      have hcomp := f2DerivIter_comp_affine V.subtype s₀ dirs f z
      change f2DerivIter dirs (fun w : V => f (V.subtype w + s₀)) z = 0
      rw [hcomp]; exact hf2 (fun i => V.subtype (dirs i)) (V.subtype z + s₀)
    let res : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun φ => φ.comp V.subtype, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hrg_eq_map : LinearMap.range BV = (LinearMap.range (B.comp V.subtype)).map res := by
      ext ψ; simp only [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨B x.1, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    have hrg_comp_le : LinearMap.range (B.comp V.subtype) ≤ LinearMap.range B := by
      rintro _ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩
    have hBV_rk_le : finrank (ZMod 2) (LinearMap.range BV) ≤ 2 * r := by
      rw [hrg_eq_map]
      exact le_trans (Submodule.finrank_map_le res _) (le_trans (Submodule.finrank_mono hrg_comp_le) hrk)
    by_cases hlt : finrank (ZMod 2) (LinearMap.range BV) < 2 * r
    · -- Subcase 2a: rank strictly dropped → by evenness `rank BV ≤ 2 * (r - 1)` → linear collapse in `≤ r`!
      have heven := alternating_finrank_range_even (finrank (ZMod 2) V) rfl BV
        (fun x => by change B x.1 x.1 = 0; rw [hB, polarForm_self])
      obtain ⟨k, hk⟩ := heven
      have hle_rm1 : finrank (ZMod 2) (LinearMap.range BV) ≤ 2 * (r - 1) := by omega
      have hg_symp : HasSympHalfRankLe (r - 1) g :=
        ⟨hg_deg2, BV, fun x y => by rw [hg_pf x y]; exact hB x.1 y.1, hle_rm1⟩
      obtain ⟨K_V, c, hcodim, hconst⟩ := hasSympHalfRankLe_const_on_codim_le hg_symp
      refine ⟨K_V, 0, c, by omega, fun x hx => ?_⟩
      simpa [g] using hconst x hx
    · -- Subcase 2b: `rank BV = 2 * r` → `ker BV ⊆ ker B` → `g` is STILL radical-free on `V`!
      have heq_2r : finrank (ZMod 2) (LinearMap.range BV) = 2 * r := by omega
      have hcomp_eq : finrank (ZMod 2) (LinearMap.range (B.comp V.subtype)) = 2 * r := by
        have h1 : 2 * r ≤ finrank (ZMod 2) (LinearMap.range (B.comp V.subtype)) := by
          rw [← heq_2r, hrg_eq_map]; exact Submodule.finrank_map_le res _
        have h2 : finrank (ZMod 2) (LinearMap.range (B.comp V.subtype)) ≤ 2 * r :=
          le_trans (Submodule.finrank_mono hrg_comp_le) hrk
        omega
      let res_on : LinearMap.range (B.comp V.subtype) →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
        res.comp (LinearMap.range (B.comp V.subtype)).subtype
      have hres_on_rg : LinearMap.range res_on = LinearMap.range BV := by
        rw [hrg_eq_map]; ext ψ; simp [res_on]
      have hres_on_inj : LinearMap.ker res_on = ⊥ := by
        have : Module.Free (ZMod 2) (LinearMap.range (B.comp V.subtype)) :=
          Module.Free.of_divisionRing (ZMod 2) (LinearMap.range (B.comp V.subtype))
        let eS := (Module.finBasis (ZMod 2) (LinearMap.range (B.comp V.subtype))).equivFun
        let res_fin : (Fin (finrank (ZMod 2) (LinearMap.range (B.comp V.subtype))) → ZMod 2) →ₗ[ZMod 2]
            (V →ₗ[ZMod 2] ZMod 2) := res_on.comp eS.symm.toLinearMap
        have hrg_fin : LinearMap.range res_fin = LinearMap.range res_on := by
          ext ψ; simp only [LinearMap.mem_range, res_fin, LinearMap.comp_apply]
          constructor
          · rintro ⟨v, rfl⟩; exact ⟨eS.symm v, rfl⟩
          · rintro ⟨u, rfl⟩; exact ⟨eS u, by simp⟩
        have hrn := LinearMap.finrank_range_add_finrank_ker res_fin
        rw [hrg_fin, hres_on_rg, heq_2r, Module.finrank_fin_fun] at hrn
        have hker_fin : LinearMap.ker res_fin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        rw [eq_bot_iff]; intro u hu
        have hmem : eS u ∈ LinearMap.ker res_fin := by
          change res_on (eS.symm (eS u)) = 0
          rw [eS.symm_apply_apply]; exact hu
        rw [hker_fin, Submodule.mem_bot] at hmem
        exact eS.injective (by simpa using hmem)
      have hker_sub : ∀ z : V, (∀ w : V, polarForm g z w = 0) → ∀ y : E, polarForm f z.1 y = 0 := by
        intro z hz y
        have hBVz : BV z = 0 := LinearMap.ext fun w => by
          change B z.1 w.1 = 0; rw [hB, ← hg_pf]; exact hz w
        have hmem_ker : (⟨B z.1, ⟨z, rfl⟩⟩ : LinearMap.range (B.comp V.subtype)) ∈ LinearMap.ker res_on := hBVz
        rw [hres_on_inj, Submodule.mem_bot] at hmem_ker
        have hBz0 : B z.1 = 0 := congrArg Subtype.val hmem_ker
        rw [← hB z.1 y]; exact LinearMap.congr_fun hBz0 y
      have hg_rf : IsRadicalFree g := by
        intro z hz
        have hrad := hker_sub z hz
        have hfz : f z.1 = f 0 := hrf z.1 hrad
        have hpf0 : polarForm f z.1 s₀ = 0 := hrad s₀
        unfold polarForm at hpf0
        change f (z.1 + s₀) = f (0 + s₀)
        rw [zero_add]
        calc f (z.1 + s₀) = (f (z.1 + s₀) + f z.1 + f s₀ + f 0) + f z.1 + f s₀ + f 0 := by
                calc f (z.1 + s₀) = f (z.1 + s₀) + (f z.1 + f z.1) + (f s₀ + f s₀) + (f 0 + f 0) := by
                        simp [zmod2_add_self]
                  _ = (f (z.1 + s₀) + f z.1 + f s₀ + f 0) + f z.1 + f s₀ + f 0 := by ring
          _ = 0 + f 0 + f s₀ + f 0 := by rw [hpf0, hfz]
          _ = (f 0 + f 0) + f s₀ := by ring
          _ = f s₀ := by rw [zmod2_add_self, zero_add]
      have hg_symp : HasSympHalfRankLe r g :=
        ⟨hg_deg2, BV, fun x y => by rw [hg_pf x y]; exact hB x.1 y.1, hBV_rk_le⟩
      obtain ⟨K_V, s_V, c, hcodim, hconst⟩ := radical_free_quad_affine_const_codim_le hg_symp hg_rf
      refine ⟨K_V, s_V, c, hcodim, fun x hx => ?_⟩
      have h := hconst x hx
      change f ((x + s_V).1 + s₀) = c at h
      rwa [Submodule.coe_add, add_assoc] at h

/-- **Tight Two-Level Affine Potential Peeling for `IsTightRankBoundedAbove3 r` (`r ≥ 1`):**
Starting from any affine subspace `(V, s)`, peels ALL gates exceeding degree 3 down to an affine
subspace `(W, s_W)` (`W ≤ V`) on which every shifted wire has `IsDegLe 3`, paying at most
`(d₂(V, s) - d₂(W, s_W)) + (r - 1) * (d₃(V, s) - d₃(W, s_W))` in codimension! -/
private lemma peel_above3_tight_rank_bounded {N m r : ℕ} (hr_pos : 1 ≤ r)
    (P : MCProgram N m) (hr : IsTightRankBoundedAbove3 r P) :
    ∀ (Φ : ℕ) (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (s : Fin N → ZMod 2),
      degQuotDimOnAffine P 2 V s + (r - 1) * degQuotDimOnAffine P 3 V s = Φ →
      ∃ (W : Submodule (ZMod 2) (Fin N → ZMod 2)) (s_W : Fin N → ZMod 2),
        W ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) W +
          degQuotDimOnAffine P 2 W s_W + (r - 1) * degQuotDimOnAffine P 3 W s_W ≤ Φ ∧
        ∀ i : Fin (N + m), IsDegLe 3 (fun x : W => P.wireZ2 i (x.1 + s_W)) := by
  intro Φ
  induction Φ using Nat.strong_induction_on with
  | ind Φ ih =>
      intro V s hΦ
      by_cases hall : ∀ i : Fin (N + m), IsDegLe 3 (fun x : V => P.wireZ2 i (x.1 + s))
      · exact ⟨V, s, le_refl V, by omega, hall⟩
      · have hex_g : ∃ g : ℕ, ∃ hg : g < m,
            ¬ IsDegLe 3 (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ (x.1 + s)) := by
          push Not at hall
          obtain ⟨i, hi⟩ := hall
          by_cases hin : i.1 < N
          · exfalso; apply hi
            have hlin : (fun x : V => P.wireZ2 i (x.1 + s)) =
                (fun x : V => (coordLin ⟨i.1, hin⟩).comp V.subtype x) + fun _ => s ⟨i.1, hin⟩ := by
              funext x
              have h1 := mcProgram_input_wire_eq P ⟨i.1, hin⟩ (x.1 + s)
              have hidx : (⟨i.1, by omega⟩ : Fin (N + m)) = i := Fin.ext rfl
              rw [hidx] at h1; exact h1
            rw [hlin]; exact isDegLe_add (isDegLe_linear 3 (by omega) _) (isDegLe_const 3 _)
          · exact ⟨i.1 - N, by omega, by
              have heq : (⟨N + (i.1 - N), by omega⟩ : Fin (N + m)) = i := Fin.ext (by dsimp only; omega)
              rwa [heq]⟩
        classical
        let g₀ : ℕ := Nat.find hex_g
        obtain ⟨hg₀, hnot3_V⟩ := Nat.find_spec hex_g
        have hprev_deg3 : ∀ j : Fin (N + g₀),
            IsDegLe 3 (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s)) := by
          intro j
          by_cases hjn : j.1 < N
          · have hlin : (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ (x.1 + s)) =
                (fun x : V => (coordLin ⟨j.1, hjn⟩).comp V.subtype x) + fun _ => s ⟨j.1, hjn⟩ := by
              funext x; exact mcProgram_input_wire_eq P ⟨j.1, hjn⟩ (x.1 + s)
            rw [hlin]; exact isDegLe_add (isDegLe_linear 3 (by omega) _) (isDegLe_const 3 _)
          · by_contra hnot
            have hlt : j.1 - N < g₀ := by omega
            have hmem : ∃ hg : j.1 - N < m,
                ¬ IsDegLe 3 (fun x : V => P.wireZ2 ⟨N + (j.1 - N), by omega⟩ (x.1 + s)) :=
              ⟨by omega, by
                have heq : (⟨N + (j.1 - N), by omega⟩ : Fin (N + m)) = ⟨j.1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rwa [heq]⟩
            exact Nat.find_min hex_g hlt hmem
        have hnot3_glob : ¬ IsDegLe 3 (P.wireZ2 ⟨N + g₀, by omega⟩) := fun h3 => by
          apply hnot3_V
          intro dirs x
          have hcomp := f2DerivIter_comp_affine V.subtype s dirs (P.wireZ2 ⟨N + g₀, by omega⟩) x
          change f2DerivIter dirs (fun z : V => P.wireZ2 ⟨N + g₀, by omega⟩ (V.subtype z + s)) x = 0
          rw [hcomp]; exact h3 (fun i => V.subtype (dirs i)) (V.subtype x + s)
        obtain ⟨L₁, L₂, hgate, hsymp⟩ := hr g₀ hg₀ hnot3_glob
        have hex_cut : ∃ (K : Submodule (ZMod 2) (Fin N → ZMod 2)) (s₁ : V) (c : ZMod 2)
            (L_other : MCAffine (N + g₀)),
            K ≤ V ∧ finrank (ZMod 2) V - finrank (ZMod 2) K ≤ r ∧
            ∀ x : K, P.wireZ2 ⟨N + g₀, by omega⟩ (x.1 + (s₁.1 + s)) =
              c * (boolToZ2 L_other.const +
                ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ (x.1 + (s₁.1 + s))) := by
          rcases hsymp with h1 | h2
          · obtain ⟨K_V, s₁, c, hcodimK, hconst⟩ := tight_symp_half_rank_affine_collapse hr_pos h1 V s
            let K : Submodule (ZMod 2) (Fin N → ZMod 2) := K_V.map V.subtype
            refine ⟨K, s₁, c, L₂, by rintro _ ⟨z, _, rfl⟩; exact z.2, ?_, fun x => ?_⟩
            · rw [Submodule.finrank_map_subtype_eq]; exact hcodimK
            · rcases x.2 with ⟨z, hz, hzx⟩
              have hzx' : z.1 = x.1 := hzx
              rw [← hzx', hgate (z.1 + (s₁.1 + s)), hconst z hz]
          · obtain ⟨K_V, s₁, c, hcodimK, hconst⟩ := tight_symp_half_rank_affine_collapse hr_pos h2 V s
            let K : Submodule (ZMod 2) (Fin N → ZMod 2) := K_V.map V.subtype
            refine ⟨K, s₁, c, L₁, by rintro _ ⟨z, _, rfl⟩; exact z.2, ?_, fun x => ?_⟩
            · rw [Submodule.finrank_map_subtype_eq]; exact hcodimK
            · rcases x.2 with ⟨z, hz, hzx⟩
              have hzx' : z.1 = x.1 := hzx
              rw [← hzx', hgate (z.1 + (s₁.1 + s)), hconst z hz, mul_comm]
        obtain ⟨K, s₁, c, L_other, hleK, hcodimK, hwg_K⟩ := hex_cut
        let s' : Fin N → ZMod 2 := s₁.1 + s
        let v_op : V → ZMod 2 := fun z =>
          boolToZ2 L_other.const + ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ (z.1 + s)
        have hv_deg3 : IsDegLe 3 v_op :=
          isDegLe_affine_wire_comb_affine P V s (boolToZ2 L_other.const) (N + g₀) (by omega)
            (fun j => boolToZ2 (L_other.mask j)) hprev_deg3
        -- Drop #1: `degQuotDimOnAffine P 3 K s' + 1 ≤ degQuotDimOnAffine P 3 V s` via `w_{g₀}`!
        have hdrop3 : degQuotDimOnAffine P 3 K s' + 1 ≤ degQuotDimOnAffine P 3 V s := by
          refine degQuotDimOnAffine_strict_drop_span P 3 hleK s s₁
            (fun z : V => P.wireZ2 ⟨N + g₀, by omega⟩ (z.1 + s))
            (Submodule.subset_span ⟨⟨N + g₀, by omega⟩, rfl⟩) hnot3_V ?_
          have hfn : (fun x : K => P.wireZ2 ⟨N + g₀, by omega⟩ ((Submodule.inclusion hleK x + s₁).1 + s)) =
              fun x : K => c * v_op (Submodule.inclusion hleK x + s₁) := by
            funext x
            have heq : (Submodule.inclusion hleK x + s₁).1 + s = x.1 + (s₁.1 + s) := by
              rw [Submodule.coe_add, Submodule.coe_inclusion, add_assoc]
            dsimp only [v_op]
            rw [heq]; exact hwg_K x
          rw [hfn]
          refine isDegLe_smul c (fun dirs x => ?_)
          have hcomp := f2DerivIter_comp_affine (Submodule.inclusion hleK) s₁ dirs v_op x
          change f2DerivIter dirs (fun z : K => v_op (Submodule.inclusion hleK z + s₁)) x = 0
          rw [hcomp]; exact hv_deg3 (fun i => Submodule.inclusion hleK (dirs i)) (Submodule.inclusion hleK x + s₁)
        -- Drop #2: `degQuotDimOnAffine P 2 K s' + 1 ≤ degQuotDimOnAffine P 2 V s` via `h := w_{g₀} + c * v_op`!
        let h_diff : V → ZMod 2 := fun z => P.wireZ2 ⟨N + g₀, by omega⟩ (z.1 + s) + c * v_op z
        have hh_not2 : ¬ IsDegLe 2 h_diff := by
          intro hh2; apply hnot3_V
          have heq : (fun z : V => P.wireZ2 ⟨N + g₀, by omega⟩ (z.1 + s)) = fun z => h_diff z + c * v_op z := by
            funext z; dsimp only [h_diff]; rw [add_assoc, zmod2_add_self, add_zero]
          rw [heq]; exact isDegLe_add (isDegLe_mono (by omega) hh2) (isDegLe_smul c hv_deg3)
        have hh_zero_K : IsDegLe 2 (fun x : K => h_diff (Submodule.inclusion hleK x + s₁)) := by
          have h0 : (fun x : K => h_diff (Submodule.inclusion hleK x + s₁)) = fun _ => 0 := by
            funext x; dsimp only [h_diff, v_op]
            have heq : (Submodule.inclusion hleK x + s₁).1 + s = x.1 + (s₁.1 + s) := by
              rw [Submodule.coe_add, Submodule.coe_inclusion, add_assoc]
            rw [heq, hwg_K x]; exact zmod2_add_self _
          rw [h0]; exact isDegLe_const 2 0
        have hh_mem2 : Submodule.Quotient.mk (p := degLeSubmodule V 2) h_diff ∈
            Submodule.span (ZMod 2)
              (Set.range fun i : Fin (N + m) =>
                Submodule.Quotient.mk (p := degLeSubmodule V 2) (fun x : V => P.wireZ2 i (x.1 + s))) := by
          let c0 : ZMod 2 := c * boolToZ2 L_other.const
          let coeff : Fin (N + m) → ZMod 2 := fun i =>
            (if i.1 = N + g₀ then (1 : ZMod 2) else 0) +
            (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0)
          have hcomb : h_diff = fun z : V => c0 + ∑ i : Fin (N + m), coeff i * P.wireZ2 i (z.1 + s) := by
            funext z; dsimp only [h_diff, v_op, c0]
            have h1 : ∑ i : Fin (N + m), coeff i * P.wireZ2 i (z.1 + s) =
                (∑ i : Fin (N + m), (if i.1 = N + g₀ then (1 : ZMod 2) else 0) * P.wireZ2 i (z.1 + s)) +
                (∑ i : Fin (N + m), (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0) *
                  P.wireZ2 i (z.1 + s)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by simp only [coeff]; ring
            rw [h1]
            have hleft : ∑ i : Fin (N + m), (if i.1 = N + g₀ then (1 : ZMod 2) else 0) * P.wireZ2 i (z.1 + s) =
                P.wireZ2 ⟨N + g₀, by omega⟩ (z.1 + s) := by
              have heq : ∀ i : Fin (N + m),
                  (if i.1 = N + g₀ then (1 : ZMod 2) else 0) * P.wireZ2 i (z.1 + s) =
                  if i = ⟨N + g₀, by omega⟩ then P.wireZ2 i (z.1 + s) else 0 := fun i => by
                by_cases hi : i = ⟨N + g₀, by omega⟩
                · subst hi; simp
                · have hne : i.1 ≠ N + g₀ := fun h => hi (Fin.ext h)
                  simp [hi, hne]
              simp_rw [heq]; simp
            have hright : ∑ i : Fin (N + m),
                  (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i (z.1 + s) =
                c * ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ (z.1 + s) := by
              calc ∑ i : Fin (N + m),
                    (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i (z.1 + s)
                  = ∑ i ∈ Finset.univ.filter (fun i : Fin (N + m) => i.1 < N + g₀),
                      (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i (z.1 + s) := by
                      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
                _ = ∑ j : Fin (N + g₀), (c * boolToZ2 (L_other.mask j)) * P.wireZ2 ⟨j.1, by omega⟩ (z.1 + s) := by
                      refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
                      · intro _ _; exact Finset.mem_univ _
                      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                      · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                      · intro i hi; have hlt : i.1 < N + g₀ := (Finset.mem_filter.mp hi).2; simp [hlt]
                _ = c * ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ (z.1 + s) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            rw [hleft, hright]; ring
          rw [hcomb]
          exact affine_wire_comb_mem_degQuotAffine_span P V s c0 coeff
        have hdrop2 : degQuotDimOnAffine P 2 K s' + 1 ≤ degQuotDimOnAffine P 2 V s :=
          degQuotDimOnAffine_strict_drop_span P 2 hleK s s₁ h_diff hh_mem2 hh_not2 hh_zero_K
        have hΦ_drop : degQuotDimOnAffine P 2 K s' + (r - 1) * degQuotDimOnAffine P 3 K s' + r ≤ Φ := by
          have hr_mul : (r - 1) * (degQuotDimOnAffine P 3 K s' + 1) ≤ (r - 1) * degQuotDimOnAffine P 3 V s :=
            Nat.mul_le_mul_left (r - 1) hdrop3
          have hr_eq : (r - 1) * (degQuotDimOnAffine P 3 K s' + 1) =
              (r - 1) * degQuotDimOnAffine P 3 K s' + (r - 1) := by ring
          omega
        obtain ⟨W, s_W, hleW, hcodimW, hallW⟩ :=
          ih (degQuotDimOnAffine P 2 K s' + (r - 1) * degQuotDimOnAffine P 3 K s') (by omega) K s' rfl
        have hK_le : finrank (ZMod 2) K ≤ finrank (ZMod 2) V := Submodule.finrank_mono hleK
        have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) K := Submodule.finrank_mono hleW
        exact ⟨W, s_W, le_trans hleW hleK, by omega, hallW⟩

/-- **`[FRONT B2 HEADLINE — TIGHT RADICAL-FREE RANK-r DEGREE-4 PEELING (d₂ + (r - 1) · d₃)]`:**
For EVERY `n : ℕ`, EVERY `r ≥ 1`, and EVERY unbounded-degree circuit `C` computing `f2MM n`
satisfying `IsTightRankBoundedAbove3 r C.program` (every gate exceeding degree 3 factors with a
quadratic of symplectic half-rank `≤ r - 1` or a **radical-free** quadratic of half-rank `≤ r`,
i.e., whose linear part vanishes on the radical — covering both `Arf = 0` and `Arf = 1` classes,
though NOT all homogeneous quadratics such as `x y + x z + y z` or arbitrary rank-2 quadratics
such as `x y + z`):
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C) + (r - 1) \cdot d_3(C)} \rfloor}\right)
  \;\le\; 3150 \cdot \mathrm{mcSize}(C). $$
On this factor class, the codimension budget `d₂ + (r - 1) d₃` sharpens Track 23's `d₂ + r d₃`
whenever `d₃ > 0` (at the same multiplier `3150`; Track 23 accepts a broader factor class without
radical-freeness) and sharpens Track 12's `2 d₂ + (r - 1) d₃` whenever `d₂ > 0` (at rank multiplier
`3150` vs Track 12's `2`). -/
theorem track30_tight_rank_bounded_deg4_beyond_track23 {n r : ℕ} (hr_pos : 1 ≤ r)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hr : IsTightRankBoundedAbove3 r C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (r - 1) * degQuotDim C.program 3)) ≤
      3150 * C.mcSize := by
  have hΦ0 : degQuotDimOnAffine C.program 2 ⊤ 0 + (r - 1) * degQuotDimOnAffine C.program 3 ⊤ 0 =
      degQuotDim C.program 2 + (r - 1) * degQuotDim C.program 3 := by
    rw [degQuotDimOnAffine_zero, degQuotDimOnAffine_zero]; rfl
  obtain ⟨V_mid, s_mid, _, hpot, hall3_aff⟩ :=
    peel_above3_tight_rank_bounded hr_pos C.program hr
      (degQuotDim C.program 2 + (r - 1) * degQuotDim C.program 3) ⊤ 0 hΦ0
  let P_sh := shiftProgram s_mid C.program
  have hall3_sh : ∀ i : Fin (n * n + n * n + C.mcSize),
      IsDegLe 3 (fun x : V_mid => P_sh.wireZ2 i x.1) := fun i =>
    (shiftProgram_isDegLe_iff C.program V_mid s_mid i).mpr (hall3_aff i)
  obtain ⟨W, hleW, hcodimW, G, H, hspan_sh⟩ :=
    deg3_non_erasure_one_cut_peeling P_sh (degQuotDimOn P_sh 2 V_mid) V_mid rfl hall3_sh
  have hd2_eq : degQuotDimOn P_sh 2 V_mid = degQuotDimOnAffine C.program 2 V_mid s_mid :=
    degQuotDimOn_shiftProgram C.program V_mid s_mid
  have htop_dim : finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) =
      n * n + n * n := by rw [finrank_top, Module.finrank_fin_fun]
  have hVmid_le : finrank (ZMod 2) V_mid ≤ n * n + n * n := by
    have h := Submodule.finrank_le V_mid; rwa [Module.finrank_fin_fun] at h
  have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) V_mid := Submodule.finrank_mono hleW
  have hcodim_tot : (n * n + n * n) - finrank (ZMod 2) W ≤
      degQuotDim C.program 2 + (r - 1) * degQuotDim C.program 3 := by
    rw [htop_dim] at hpot
    rw [hd2_eq] at hcodimW
    omega
  have hspan_aff : ∀ w : Fin (n * n + n * n + C.mcSize), ∃ coeff : Fin (3150 * C.mcSize) → ZMod 2,
      ∀ x y : W, polarForm (fun z : W => C.program.wireZ2 w (z.1 + s_mid)) x y =
        ∑ k : Fin (3150 * C.mcSize), coeff k * (G k x * H k y) := fun w => by
    obtain ⟨coeff, hcoeff⟩ := hspan_sh w
    refine ⟨coeff, fun x y => ?_⟩
    rw [← shiftProgram_polarForm_eq C.program W s_mid w x y]
    exact hcoeff x y
  exact separable_polarForm_affine_tensor_rank_le C hcomp W s_mid hcodim_tot G H hspan_aff

/-- **`[COROLLARY — ZERO d₃ PENALTY FOR RANK-2 QUADRATIC FACTORS (r = 1)]`:**
When every gate exceeding degree 3 has a factor that is either affine or a radical-free rank-2
quadratic (`ℓ₁ ℓ₂ + c` or `ℓ₁ ℓ₂ + ℓ₁ + ℓ₂ + c`), ALL degree-4 / higher-degree gates peel with
**ZERO `d₃` penalty**, matching Track 23's exact degree-3 bound:
`f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize`! -/
theorem track30_rank2_quad_factor_deg4_zero_d3_penalty {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hr1 : IsTightRankBoundedAbove3 1 C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize := by
  simpa using track30_tight_rank_bounded_deg4_beyond_track23 (le_refl 1) C hcomp hr1

/-! ### 5.3 Wall 30E: Exact Degree-4 Quarter-Weight Dichotomy Wall -/

/-- Nondegenerate symplectic form `B(u, v) = u.1 · v.2 + u.2 · v.1` on `𝔽₂^k × 𝔽₂^k`:
any subspace of dimension `> k` is non-isotropic! -/
private lemma symp_non_isotropic_of_dim_gt {k : ℕ}
    (W : Submodule (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2)))
    (hdim : k < finrank (ZMod 2) W) :
    ∃ u ∈ W, ∃ v ∈ W, dotProduct u.1 v.2 + dotProduct u.2 v.1 = 1 := by
  let B : ((Fin k → ZMod 2) × (Fin k → ZMod 2)) →ₗ[ZMod 2]
      ((Fin k → ZMod 2) × (Fin k → ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u =>
        { toFun := fun v => dotProduct u.1 v.2 + dotProduct u.2 v.1
          map_add' := fun v₁ v₂ => by
            simp only [Prod.snd_add, Prod.fst_add, dotProduct_add]; ring
          map_smul' := fun c v => by
            simp only [Prod.smul_snd, Prod.smul_fst, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
          add_dotProduct]; ring
      map_smul' := fun c u => LinearMap.ext fun v => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
          smul_dotProduct, smul_eq_mul, RingHom.id_apply]; ring }
  have hB_inj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply Prod.ext <;> funext i
    · have h0 := LinearMap.congr_fun hu (0, Pi.single i 1)
      simpa [B, dotProduct, Pi.single_apply] using h0
    · have h0 := LinearMap.congr_fun hu (Pi.single i 1, 0)
      simpa [B, dotProduct, Pi.single_apply] using h0
  by_contra hall
  push Not at hall
  have hiso : ∀ u ∈ W, ∀ v ∈ W, B u v = 0 := fun u hu v hv => by
    rcases zmod2_eq_zero_or_one (B u v) with h0 | h1
    · exact h0
    · exact absurd h1 (hall u hu v hv)
  let resW : (((Fin k → ZMod 2) × (Fin k → ZMod 2)) →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun φ => φ.comp W.subtype, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let φW : ((Fin k → ZMod 2) × (Fin k → ZMod 2)) →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2) := resW.comp B
  have hW_le_ker : W ≤ LinearMap.ker φW := fun u hu => LinearMap.ext fun v => hiso u hu v.1 v.2
  have hres_surj : Function.Surjective resW := fun ψ => by
    obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
    exact ⟨ψ.comp (Submodule.projectionOnto W U hWU), LinearMap.ext fun v => by
      change ψ (Submodule.projectionOnto W U hWU v.1) = ψ v
      rw [Submodule.projectionOnto_apply_left hWU v]⟩
  have hdual_dim : ∀ {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [FiniteDimensional (ZMod 2) M],
      finrank (ZMod 2) (M →ₗ[ZMod 2] ZMod 2) = finrank (ZMod 2) M := by
    intro M _ _ _
    let bM := Module.finBasis (ZMod 2) M
    let eD : (M →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) M) → ZMod 2) :=
      { toFun := fun φ i => φ (bM i)
        invFun := fun v =>
          { toFun := fun x => ∑ i, bM.repr x i * v i
            map_add' := fun x y => by simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c x => by
              simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring }
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun φ => LinearMap.ext fun x => by
          change ∑ i, bM.repr x i * φ (bM i) = φ x
          conv_rhs => rw [← bM.sum_repr x, map_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
        right_inv := fun v => funext fun i => by
          change ∑ j, bM.repr (bM i) j * v j = v i
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hj, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ i) hm }
    rw [eD.finrank_eq, Module.finrank_fin_fun]
  have hB_surj : Function.Surjective B := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hB_inj, hdual_dim]
  have hφW_surj : Function.Surjective φW := hres_surj.comp hB_surj
  have hrn := LinearMap.finrank_range_add_finrank_ker φW
  rw [LinearMap.range_eq_top.mpr hφW_surj, finrank_top, hdual_dim,
    Module.finrank_prod, Module.finrank_fin_fun] at hrn
  have hW_ker_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) (LinearMap.ker φW) := Submodule.finrank_mono hW_le_ker
  omega

/-- **`[WALL 30E — EXACT DEGREE-4 QUARTER-WEIGHT DICHOTOMY WALL]`:**
For EVERY `k ≥ 1`, the single-AND-gate degree-4 product
`deg4WallFn k ((a, b), (c, d)) = (∑_{i=1}^k a_i b_i)(∑_{i=1}^k c_i d_i)` on `4 k` variables:
1. Has degree `≤ 4` (`IsDegLe 4 (deg4WallFn k)`);
2. Has **strictly sub-quarter weight**: `4 * wtZ2 (deg4WallFn k) < Fintype.card _`;
3. **Resists EVERY affine subspace `W + s` of codimension `< k`** for dropping to `IsDegLe 3`
   (in particular, for `k ≥ 2`, NO single hyperplane cut drops `deg4WallFn k` to `IsDegLe 3`!);
4. Has two-argument `polarForm` separable rank **`≥ k * k`** (arbitrarily large, blowing up quadratically
   in `k`)!
Thus Track 23's `RM(3)` quarter-weight dichotomy ("1 cut to lower degree OR constant polar rank")
has **NO degree-4 analogue**! -/
theorem wall30E_deg4_quarter_weight_dichotomy (k : ℕ) :
    let E := ((Fin k → ZMod 2) × (Fin k → ZMod 2)) × ((Fin k → ZMod 2) × (Fin k → ZMod 2))
    IsDegLe 4 (deg4WallFn k) ∧
    4 * wtZ2 (deg4WallFn k) < Fintype.card E ∧
    (∀ (W : Submodule (ZMod 2) E) (s : E),
      4 * k - finrank (ZMod 2) W < k →
      ¬ IsDegLe 3 (fun z : W => deg4WallFn k (z.1 + s))) ∧
    (∀ {R : ℕ} (G H : Fin R → E → ZMod 2),
      (∀ x y : E, polarForm (deg4WallFn k) x y = ∑ r : Fin R, G r x * H r y) →
      k * k ≤ R) := by
  intro E
  let dp : (Fin k → ZMod 2) × (Fin k → ZMod 2) → ZMod 2 := fun p => dotProduct p.1 p.2
  have hdp_deg2 : IsDegLe 2 dp := by
    have hsum : ∀ (S : Finset (Fin k)),
        IsDegLe 2 (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => ∑ i ∈ S, p.1 i * p.2 i) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simpa using isDegLe_const 2 0
      | @insert a S ha ih =>
          have heq : (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => ∑ i ∈ insert a S, p.1 i * p.2 i) =
              (fun p => p.1 a * p.2 a) + (fun p => ∑ i ∈ S, p.1 i * p.2 i) := by
            funext p; simp [Finset.sum_insert ha]
          rw [heq]
          refine isDegLe_add (isDegLe_mul (d₁ := 1) (d₂ := 1) ?_ ?_) ih
          · exact isDegLe_linear 1 le_rfl ((coordLin a).comp (LinearMap.fst (ZMod 2) (Fin k → ZMod 2) (Fin k → ZMod 2)))
          · exact isDegLe_linear 1 le_rfl ((coordLin a).comp (LinearMap.snd (ZMod 2) (Fin k → ZMod 2) (Fin k → ZMod 2)))
    exact hsum Finset.univ
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `IsDegLe 4 (deg4WallFn k)`
    exact isDegLe_mul (d₁ := 2) (d₂ := 2)
      (fun dirs x => by
        change f2DerivIter dirs (fun z : E => dp (LinearMap.fst (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2))
          ((Fin k → ZMod 2) × (Fin k → ZMod 2)) z)) x = 0
        rw [f2DerivIter_comp_linear (LinearMap.fst (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2))
          ((Fin k → ZMod 2) × (Fin k → ZMod 2))) dirs dp x]
        exact hdp_deg2 _ _)
      (fun dirs x => by
        change f2DerivIter dirs (fun z : E => dp (LinearMap.snd (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2))
          ((Fin k → ZMod 2) × (Fin k → ZMod 2)) z)) x = 0
        rw [f2DerivIter_comp_linear (LinearMap.snd (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2))
          ((Fin k → ZMod 2) × (Fin k → ZMod 2))) dirs dp x]
        exact hdp_deg2 _ _)
  · -- 2. Strictly sub-quarter weight: `wtZ2 (deg4WallFn k) = (wtZ2 dp)^2` and `2 * wtZ2 dp < 2^(2k)`!
    have hwt_prod : wtZ2 (deg4WallFn k) = wtZ2 dp * wtZ2 dp := by
      unfold wtZ2
      have hfilt : Finset.univ.filter (fun p : E => deg4WallFn k p = 1) =
          (Finset.univ.filter (fun u : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dp u = 1)) ×ˢ
          (Finset.univ.filter (fun v : (Fin k → ZMod 2) × (Fin k → ZMod 2) => dp v = 1)) := by
        ext ⟨u, v⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, deg4WallFn, dp]
        constructor
        · intro h
          rcases zmod2_eq_zero_or_one (dotProduct u.1 u.2) with h1 | h1 <;>
            rcases zmod2_eq_zero_or_one (dotProduct v.1 v.2) with h2 | h2 <;> simp_all
        · rintro ⟨h1, h2⟩; rw [h1, h2, mul_one]
      rw [hfilt, Finset.card_product]
    have hdp_wt : 2 * wtZ2 dp + 2 ^ k = 2 ^ (2 * k) := two_mul_wtZ2_dotProduct k
    have h2k_pos : 0 < 2 ^ k := by positivity
    have hlt_dp : 2 * wtZ2 dp < 2 ^ (2 * k) := by omega
    have hcard_E : Fintype.card E = 2 ^ (2 * k) * 2 ^ (2 * k) := by
      simp only [E, Fintype.card_prod, card_fin_fun_zmod2, ← pow_add, two_mul]
    rw [hwt_prod, hcard_E]
    have hsq : (2 * wtZ2 dp) * (2 * wtZ2 dp) < 2 ^ (2 * k) * 2 ^ (2 * k) :=
      Nat.mul_lt_mul'' hlt_dp hlt_dp
    linarith
  · -- 3. Resists EVERY affine subspace `W + s` of codimension `< k` from dropping to `IsDegLe 3`!
    intro W s hcodim hdeg3
    let inlE := LinearMap.inl (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2)) ((Fin k → ZMod 2) × (Fin k → ZMod 2))
    let inrE := LinearMap.inr (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2)) ((Fin k → ZMod 2) × (Fin k → ZMod 2))
    let W₁ := W.comap inlE
    let W₂ := W.comap inrE
    have hdimE : finrank (ZMod 2) E = 4 * k := by
      simp only [E, Module.finrank_prod, Module.finrank_fin_fun]; omega
    have hdim_half : finrank (ZMod 2) ((Fin k → ZMod 2) × (Fin k → ZMod 2)) = 2 * k := by
      simp only [Module.finrank_prod, Module.finrank_fin_fun]; omega
    have hW₁_gt : k < finrank (ZMod 2) W₁ := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.range inlE)
      have hsup_le : finrank (ZMod 2) ↥(W ⊔ LinearMap.range inlE) ≤ 4 * k := by
        have h := Submodule.finrank_le (W ⊔ LinearMap.range inlE); rwa [hdimE] at h
      have hrg : finrank (ZMod 2) (LinearMap.range inlE) = 2 * k := by
        rw [LinearMap.finrank_range_of_inj (fun _ _ h => congrArg Prod.fst h), hdim_half]
      let e1 : W₁ ≃ₗ[ZMod 2] ↥(W ⊓ LinearMap.range inlE) :=
        { toFun := fun u => ⟨(u.1, 0), u.2, u.1, rfl⟩
          invFun := fun x => ⟨x.1.1, by
            rcases x.2.2 with ⟨u, hu⟩
            have hfst : x.1.1 = u := congrArg Prod.fst hu.symm
            have hsnd : x.1.2 = 0 := congrArg Prod.snd hu.symm
            change (x.1.1, 0) ∈ W
            rw [← hsnd]; exact x.2.1⟩
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun x => Subtype.ext (by
            rcases x.2.2 with ⟨u, hu⟩
            have h2 : (0 : (Fin k → ZMod 2) × (Fin k → ZMod 2)) = x.1.2 := congrArg Prod.snd hu
            exact Prod.ext rfl h2) }
      rw [hrg, ← e1.finrank_eq] at hsup; omega
    have hW₂_gt : k < finrank (ZMod 2) W₂ := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.range inrE)
      have hsup_le : finrank (ZMod 2) ↥(W ⊔ LinearMap.range inrE) ≤ 4 * k := by
        have h := Submodule.finrank_le (W ⊔ LinearMap.range inrE); rwa [hdimE] at h
      have hrg : finrank (ZMod 2) (LinearMap.range inrE) = 2 * k := by
        rw [LinearMap.finrank_range_of_inj (fun _ _ h => congrArg Prod.snd h), hdim_half]
      let e2 : W₂ ≃ₗ[ZMod 2] ↥(W ⊓ LinearMap.range inrE) :=
        { toFun := fun v => ⟨(0, v.1), v.2, v.1, rfl⟩
          invFun := fun x => ⟨x.1.2, by
            rcases x.2.2 with ⟨v, hv⟩
            have hfst : x.1.1 = 0 := congrArg Prod.fst hv.symm
            change (0, x.1.2) ∈ W
            rw [← hfst]; exact x.2.1⟩
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun x => Subtype.ext (by
            rcases x.2.2 with ⟨v, hv⟩
            have h1 : (0 : (Fin k → ZMod 2) × (Fin k → ZMod 2)) = x.1.1 := congrArg Prod.fst hv
            exact Prod.ext h1 rfl) }
      rw [hrg, ← e2.finrank_eq] at hsup; omega
    obtain ⟨d₁, hd₁, d₂, hd₂, hB₁⟩ := symp_non_isotropic_of_dim_gt W₁ hW₁_gt
    obtain ⟨d₃, hd₃, d₄, hd₄, hB₂⟩ := symp_non_isotropic_of_dim_gt W₂ hW₂_gt
    let dirs : Fin 4 → W := ![⟨(d₁, 0), hd₁⟩, ⟨(d₂, 0), hd₂⟩, ⟨(0, d₃), hd₃⟩, ⟨(0, d₄), hd₄⟩]
    have h0 := hdeg3 dirs 0
    have hcomp := f2DerivIter_comp_affine W.subtype s dirs (deg4WallFn k) 0
    change f2DerivIter dirs (fun z : W => deg4WallFn k (W.subtype z + s)) 0 = 0 at h0
    rw [hcomp] at h0
    have hdp_d2 : ∀ (u v x : (Fin k → ZMod 2) × (Fin k → ZMod 2)),
        f2Deriv u (f2Deriv v dp) x = dotProduct u.1 v.2 + dotProduct u.2 v.1 := fun u v x => by
      have h1 : ∀ y : (Fin k → ZMod 2) × (Fin k → ZMod 2),
          f2Deriv v dp y = dotProduct v.1 v.2 + dotProduct v.1 y.2 + dotProduct y.1 v.2 := fun y => by
        simp only [f2Deriv, dp, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
        set t0 := dotProduct y.1 y.2
        calc (t0 + dotProduct v.1 y.2 + (dotProduct y.1 v.2 + dotProduct v.1 v.2)) + t0
            = (t0 + t0) + (dotProduct v.1 v.2 + dotProduct v.1 y.2 + dotProduct y.1 v.2) := by ring
          _ = dotProduct v.1 v.2 + dotProduct v.1 y.2 + dotProduct y.1 v.2 := by rw [zmod2_add_self, zero_add]
      change f2Deriv v dp (x + u) + f2Deriv v dp x = dotProduct u.1 v.2 + dotProduct u.2 v.1
      rw [h1 (x + u), h1 x]
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
      set a0 := dotProduct v.1 v.2
      set a1 := dotProduct v.1 x.2
      set a2 := dotProduct x.1 v.2
      calc (a0 + (a1 + dotProduct v.1 u.2) + (a2 + dotProduct u.1 v.2)) + (a0 + a1 + a2)
          = (a0 + a0) + (a1 + a1) + (a2 + a2) + (dotProduct u.1 v.2 + dotProduct v.1 u.2) := by ring
        _ = dotProduct u.1 v.2 + dotProduct u.2 v.1 := by
            simp only [zmod2_add_self, zero_add]
            rw [dotProduct_comm v.1 u.2]
    -- Direct 4th derivative evaluation of product `(u, v) ↦ dp u * dp v` along `((d₁, 0), (d₂, 0), (0, d₃), (0, d₄))`!
    have hstep1 : ∀ p₁ p₂ : (Fin k → ZMod 2) × (Fin k → ZMod 2),
        f2Deriv (0, d₄) (deg4WallFn k) (p₁, p₂) = dp p₁ * f2Deriv d₄ dp p₂ := fun p₁ p₂ => by
      change dp (p₁ + 0) * dp (p₂ + d₄) + dp p₁ * dp p₂ = dp p₁ * (dp (p₂ + d₄) + dp p₂)
      rw [add_zero]; ring
    have hstep2 : ∀ p₁ p₂ : (Fin k → ZMod 2) × (Fin k → ZMod 2),
        f2Deriv (0, d₃) (f2Deriv (0, d₄) (deg4WallFn k)) (p₁, p₂) =
        dp p₁ * f2Deriv d₃ (f2Deriv d₄ dp) p₂ := fun p₁ p₂ => by
      change f2Deriv (0, d₄) (deg4WallFn k) (p₁ + 0, p₂ + d₃) + f2Deriv (0, d₄) (deg4WallFn k) (p₁, p₂) =
        dp p₁ * (f2Deriv d₄ dp (p₂ + d₃) + f2Deriv d₄ dp p₂)
      rw [add_zero, hstep1, hstep1]; ring
    have hstep3 : ∀ p₁ p₂ : (Fin k → ZMod 2) × (Fin k → ZMod 2),
        f2Deriv (d₂, 0) (f2Deriv (0, d₃) (f2Deriv (0, d₄) (deg4WallFn k))) (p₁, p₂) =
        f2Deriv d₂ dp p₁ * f2Deriv d₃ (f2Deriv d₄ dp) p₂ := fun p₁ p₂ => by
      change f2Deriv (0, d₃) (f2Deriv (0, d₄) (deg4WallFn k)) (p₁ + d₂, p₂ + 0) +
        f2Deriv (0, d₃) (f2Deriv (0, d₄) (deg4WallFn k)) (p₁, p₂) =
        (dp (p₁ + d₂) + dp p₁) * f2Deriv d₃ (f2Deriv d₄ dp) p₂
      rw [add_zero, hstep2, hstep2]; ring
    have hstep4 : ∀ p₁ p₂ : (Fin k → ZMod 2) × (Fin k → ZMod 2),
        f2Deriv (d₁, 0) (f2Deriv (d₂, 0) (f2Deriv (0, d₃) (f2Deriv (0, d₄) (deg4WallFn k)))) (p₁, p₂) =
        f2Deriv d₁ (f2Deriv d₂ dp) p₁ * f2Deriv d₃ (f2Deriv d₄ dp) p₂ := fun p₁ p₂ => by
      change f2Deriv (d₂, 0) (f2Deriv (0, d₃) (f2Deriv (0, d₄) (deg4WallFn k))) (p₁ + d₁, p₂ + 0) +
        f2Deriv (d₂, 0) (f2Deriv (0, d₃) (f2Deriv (0, d₄) (deg4WallFn k))) (p₁, p₂) =
        (f2Deriv d₂ dp (p₁ + d₁) + f2Deriv d₂ dp p₁) * f2Deriv d₃ (f2Deriv d₄ dp) p₂
      rw [add_zero, hstep3, hstep3]; ring
    change f2Deriv (d₁, 0) (f2Deriv (d₂, 0) (f2Deriv (0, d₃) (f2Deriv (0, d₄) (deg4WallFn k)))) (0 + s) = 0 at h0
    rw [zero_add] at h0
    rcases s with ⟨s₁, s₂⟩
    rw [hstep4 s₁ s₂, hdp_d2 d₁ d₂, hdp_d2 d₃ d₄, hB₁, hB₂, one_mul] at h0
    exact absurd h0 (by decide)
  · -- 4. Two-argument `polarForm` separable rank `≥ k * k` via exact `(k * k) × (k * k)` identity submatrix!
    intro R G H hGH
    let eIdx : Fin (k * k) ≃ Fin k × Fin k := finProdFinEquiv.symm
    let xs : Fin (k * k) → E := fun idx =>
      ((Pi.single (eIdx idx).1 1, 0), (Pi.single (eIdx idx).2 1, 0))
    let ys : Fin (k * k) → E := fun idx =>
      ((0, Pi.single (eIdx idx).1 1), (0, Pi.single (eIdx idx).2 1))
    refine separable_rank_ge_of_identity_submatrix hGH xs ys fun p q => ?_
    simp only [polarForm, deg4WallFn, xs, ys, Prod.mk_add_mk, add_zero, zero_add,
      Prod.fst_zero, Prod.snd_zero, dotProduct_zero, zero_dotProduct, mul_zero]
    have hdp_single : ∀ i j : Fin k,
        dotProduct (Pi.single i (1 : ZMod 2) : Fin k → ZMod 2) (Pi.single j 1) =
          if i = j then 1 else 0 := fun i j => by
      rw [dotProduct, Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij]
      · intro t _ hti; simp [Pi.single_apply, hti]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hdp_single, hdp_single]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : ¬ ((eIdx p).1 = (eIdx q).1 ∧ (eIdx p).2 = (eIdx q).2) := fun ⟨h1, h2⟩ =>
        hpq (eIdx.injective (Prod.ext h1 h2))
      by_cases h1 : (eIdx p).1 = (eIdx q).1
      · have h2 : (eIdx p).2 ≠ (eIdx q).2 := fun h2 => hne ⟨h1, h2⟩
        simp [hpq, h1, h2]
      · simp [hpq, h1]

end FrontB2TightDeg4AndWall30E

end MMBeyondNSq.Proofs
