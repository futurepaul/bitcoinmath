import RhoFloor.Frontier.Track40Core

/-!
# Track 40 Division Algebras: Exact Unrestricted `MC = qMC = B₂.nlCount = 9` for `GF(16)`, Universal `MC ≥ 9` for Every 4D Binary Division Algebra, and Non-Bilinear Bent Tightness

Built on top of `RhoFloor.Frontier.Track40Core` (pure Mathlib4, zero custom trust oracles):

- **Section 5:** Exact `MC ≥ 9` and `B2_nl ≥ 9` for EVERY 4-dimensional binary division algebra
  (`mc_divAlg4_ge_9`, `b2_nl_divAlg4_ge_9`, `qmc_divAlg4_ge_9`) via `[8, 4, 4]` Hamming code
  uniqueness (`code_8_4_4_equiv_H8`, `orth_H8_affine`), the 2-way Klein-quadric affine dichotomy on
  nonzero affine wedge families in `{pf₄ = 0} ⊂ Alt₄(𝔽₂)` (`klein_quadric_dichotomy`), the rank-1
  `H₈` contradiction (`rank1_H8_contradiction`), and the analytic `Type I × Type I` Plane Lemma and
  three-plane contradiction (`type1_plane_lemma_std`, `type1_type1_H8_contradiction`). Exact
  `MC(GF(16)) = qMC(GF(16)) = B2_nl(GF(16)) = 9` across ALL irreducible degree-4 polynomials
  (`x⁴+x+1`, `x⁴+x³+1`, `x⁴+x³+x²+x+1`) with explicit 9-AND separated bilinear Karatsuba upper bound
  (`mc_gf16_poly_le_9`, `b2_nl_gf16_poly_le_9`, `mc_gf16_x4_x_1_exact`, `mc_gf16_x4_x3_1_exact`,
  `mc_gf16_allOnes_exact`).
- **Section 6:** Sharpness at maximum Nyberg dimension `(n = 8, d = 4, m = 4)`: explicit 4-output
  non-bilinear bent quadratic map `nonbilin_bent4` with exact `MC = qMC = B2_nl = 8`
  (`nonbilin_bent4_all_rk8`, `nonbilin_bent4_qmc_le_8`, `nonbilin_bent4_mc_ge_8`,
  `nonbilin_bent4_b2_nl_ge_8`, `nonbilin_bent4_b2_nl_le_8`) and ZERO common 4D Lagrangian subspaces
  (`nonbilin_bent4_no_lagrangian`), proving that bentness alone cannot separate `8` from `9`.

(General linear-map invariance, direct-sum `AND` splitting, odd-`n` CRT splitting, `CycMul₅`,
`CycMul₃`, `CycMul_{2^k} ≅ TruncMul_{2^k}`, and `det₃` trace slices are proved in
`RhoFloor.Frontier.Track40`.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track40DivAlg

open scoped BigOperators Matrix
open RhoFloor.Frontier.Track40Core

/-! ## Section 5: Exact `MC ≥ 9` and `B2_nl ≥ 9` for Every 4D Binary Division Algebra & `GF(16)` -/

/-- Left half of an 8-bit vector. -/
def splitLeft (x : Vec 8) : Vec 4 := fun i => x (Fin.castAdd 4 i)

/-- Right half of an 8-bit vector. -/
def splitRight (x : Vec 8) : Vec 4 := fun i => x (Fin.natAdd 4 i)

/-- Outer product `(u ⊗ v)_{i,j} = u_i v_j` over `𝔽₂`. -/
def outerMat {m n : ℕ} (u : Vec m) (v : Vec n) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  fun i j => u i * v j

/-- Bilinear Boolean form `x_Lᵀ A x_R` on `Vec 8` determined by a `4×4` matrix `A`. -/
def bilinForm (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) : BFun 8 :=
  fun x => dotProduct (splitLeft x) (A.mulVec (splitRight x))

/-- 4-output bilinear map on `Vec 8` defined by four `4×4` matrices `M : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2)`. -/
def bilinMap (M : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2)) : Fin 4 → BFun 8 :=
  fun j => bilinForm (M j)

/-- A 4-dimensional binary division algebra: every nonzero linear combination of `M 0 .. M 3` has rank `4`. -/
def IsDivAlg4 (M : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2)) : Prop :=
  ∀ c : Fin 4 → ZMod 2, c ≠ 0 → (∑ j : Fin 4, c j • M j).rank = 4

/-! ### Basic Linear Algebra Utilities over `𝔽₂` -/

lemma rank_eq_full_iff_mulVec_inj {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    A.rank = n ↔ ∀ v : Vec n, A.mulVec v = 0 → v = 0 := by
  have hdim := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at hdim
  change Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) = n ↔ _
  constructor
  · intro hr v hv
    have hker0 : Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = 0 := by omega
    have hbot : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
    have hmem : v ∈ LinearMap.ker A.mulVecLin := hv
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  · intro hinj
    have hbot : LinearMap.ker A.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro v hv; exact hinj v hv
    rw [hbot, finrank_bot, add_zero] at hdim
    exact hdim

lemma dotProduct_mulVec_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (u : Vec m) (v : Vec n) :
    dotProduct u (A.mulVec v) = dotProduct (Aᵀ.mulVec u) v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma mulVec_surj_of_rank_eq_full {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : A.rank = n) :
    Function.Surjective A.mulVec := by
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact (rank_eq_full_iff_mulVec_inj A).mp hA
  exact Finite.injective_iff_surjective.mp hinj

lemma rank_transpose_eq_full {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)} (hA : A.rank = n) :
    Aᵀ.rank = n := by
  rw [rank_eq_full_iff_mulVec_inj]
  intro u hu
  have hdot : ∀ w : Vec n, dotProduct u w = 0 := by
    intro w
    rcases mulVec_surj_of_rank_eq_full hA w with ⟨v, rfl⟩
    rw [dotProduct_mulVec_eq, hu, zero_dotProduct]
  ext i
  have := hdot (Pi.single i 1)
  simpa [dotProduct_single] using this

lemma rank_eq_full_iff_vecMul_inj {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    A.rank = n ↔ ∀ v : Vec n, Aᵀ.mulVec v = 0 → v = 0 := by
  constructor
  · intro hA; exact (rank_eq_full_iff_mulVec_inj Aᵀ).mp (rank_transpose_eq_full hA)
  · intro h
    have hT : Aᵀ.rank = n := (rank_eq_full_iff_mulVec_inj Aᵀ).mpr h
    simpa [Matrix.transpose_transpose] using rank_transpose_eq_full hT

lemma rank_mul_eq_full {n : ℕ} {A B : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : A.rank = n) (hB : B.rank = n) : (A * B).rank = n := by
  rw [rank_eq_full_iff_mulVec_inj] at hA hB ⊢
  intro v hv
  rw [← Matrix.mulVec_mulVec] at hv
  exact hB v (hA _ hv)

lemma exists_inv_of_rank_eq_full {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : A.rank = n) :
    ∃ B : Matrix (Fin n) (Fin n) (ZMod 2), B.rank = n ∧ B * A = 1 ∧ A * B = 1 := by
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact (rank_eq_full_iff_mulVec_inj A).mp hA
  have hbij : Function.Bijective A.mulVecLin := Finite.injective_iff_bijective.mp hinj
  let e := LinearEquiv.ofBijective A.mulVecLin hbij
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' e.symm.toLinearMap
  have hBA : ∀ v : Vec n, B.mulVec (A.mulVec v) = v := fun v => by
    change (Matrix.toLin' B) (e v) = v
    rw [Matrix.toLin'_toMatrix']
    exact e.symm_apply_apply v
  have hAB : ∀ v : Vec n, A.mulVec (B.mulVec v) = v := fun v => by
    change e ((Matrix.toLin' B) v) = v
    rw [Matrix.toLin'_toMatrix']
    exact e.apply_symm_apply v
  have hBA_m : B * A = 1 := by
    ext i j
    have h1 := congr_fun (hBA (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec] at h1
    simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  have hAB_m : A * B = 1 := by
    ext i j
    have h1 := congr_fun (hAB (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec] at h1
    simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  have hBrk : B.rank = n := by
    rw [rank_eq_full_iff_mulVec_inj]
    intro v hv
    have := hAB v; rw [hv, Matrix.mulVec_zero] at this; exact this.symm
  exact ⟨B, hBrk, hBA_m, hAB_m⟩

lemma outerMat_mulVec {m n : ℕ} (u : Vec m) (v : Vec n) (x : Vec n) :
    (outerMat u v).mulVec x = (dotProduct v x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, outerMat, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma outerMat_transpose {m n : ℕ} (u : Vec m) (v : Vec n) :
    (outerMat u v)ᵀ = outerMat v u := by
  ext i j; simp [outerMat, mul_comm]

lemma mul_outerMat {m n k : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2)) (u : Vec n) (v : Vec k) :
    P * outerMat u v = outerMat (P.mulVec u) v := by
  ext i j
  simp only [Matrix.mul_apply, outerMat, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => by ring

lemma outerMat_mul {m n k : ℕ} (u : Vec m) (v : Vec n) (Q : Matrix (Fin n) (Fin k) (ZMod 2)) :
    outerMat u v * Q = outerMat u (Qᵀ.mulVec v) := by
  ext i j
  simp only [Matrix.mul_apply, outerMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

lemma rank_outerMat_le_one {m n : ℕ} (u : Vec m) (v : Vec n) :
    (outerMat u v).rank ≤ 1 := by
  change Module.finrank (ZMod 2) (LinearMap.range (outerMat u v).mulVecLin) ≤ 1
  have hle : LinearMap.range (outerMat u v).mulVecLin ≤ Submodule.span (ZMod 2) ({u} : Set (Vec m)) := by
    rintro _ ⟨x, rfl⟩
    change (outerMat u v).mulVec x ∈ _
    rw [outerMat_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({u} : Set (Vec m))).trans (by simp))

lemma rank_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  change Module.finrank (ZMod 2) (LinearMap.range (A + B).mulVecLin) ≤
    Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) +
    Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin)
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    change (A + B).mulVec x ∈ _
    rw [Matrix.add_mulVec]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  omega

lemma rank_sum_le {ι : Type*} {m n : ℕ} (s : Finset ι) (f : ι → Matrix (Fin m) (Fin n) (ZMod 2)) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      have h0 : (0 : Matrix (Fin m) (Fin n) (ZMod 2)).rank = 0 := by
        change Module.finrank (ZMod 2) (LinearMap.range (0 : Matrix (Fin m) (Fin n) (ZMod 2)).mulVecLin) = 0
        have hr : LinearMap.range (0 : Matrix (Fin m) (Fin n) (ZMod 2)).mulVecLin = ⊥ := by
          rw [Submodule.eq_bot_iff]; rintro _ ⟨x, rfl⟩; simp
        rw [hr, finrank_bot]
      omega
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma mul_wedgeMat_mul_transpose {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2)) (u v : Vec n) :
    P * wedgeMat u v * Pᵀ = wedgeMat (P.mulVec u) (P.mulVec v) := by
  have hw : ∀ {k : ℕ} (a b : Vec k), wedgeMat a b = outerMat a b + outerMat b a := by
    intro k a b; ext i j; rfl
  rw [hw, hw, Matrix.mul_add, Matrix.add_mul, mul_outerMat, mul_outerMat,
    outerMat_mul, outerMat_mul, Matrix.transpose_transpose]

lemma wedgeMat_eq_zero_iff {n : ℕ} (u v : Vec n) :
    wedgeMat u v = 0 ↔ u = 0 ∨ v = 0 ∨ u = v := by
  constructor
  · intro h0
    by_cases hu : u = 0
    · exact Or.inl hu
    · by_cases hv : v = 0
      · exact Or.inr (Or.inl hv)
      · right; right
        have hex : ∃ i₀ : Fin n, u i₀ = 1 := by
          by_contra hall; push Not at hall; apply hu; ext i
          rcases zmod2_eq_zero_or_one (u i) with h | h
          · exact h
          · exact (hall i h).elim
        rcases hex with ⟨i₀, hi₀⟩
        have hv0 : v i₀ = 1 := by
          rcases zmod2_eq_zero_or_one (v i₀) with h | h
          · exfalso; apply hv; ext j
            have hj := congr_fun (congr_fun h0 i₀) j
            simpa [wedgeMat, hi₀, h] using hj
          · exact h
        ext j
        have hj := congr_fun (congr_fun h0 i₀) j
        simp only [wedgeMat, hi₀, hv0, one_mul, Matrix.zero_apply] at hj
        calc u j = (v j + u j) + v j := by
                calc u j = (v j + v j) + u j := by rw [zmod2_add_self, zero_add]
                  _ = _ := by ring
          _ = v j := by rw [hj, zero_add]
  · rintro (rfl | rfl | rfl)
    · ext i j; simp [wedgeMat]
    · ext i j; simp [wedgeMat]
    · ext i j; simp [wedgeMat, zmod2_add_self]

lemma wedgeMat_mulVec_eq_zero_of_ne {n : ℕ} (u v w : Vec n)
    (hne : wedgeMat u v ≠ 0) (hmul : (wedgeMat u v).mulVec w = 0) :
    dotProduct u w = 0 ∧ dotProduct v w = 0 := by
  have h1 : u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> apply hne <;> exact (wedgeMat_eq_zero_iff u v).mpr (by simp [h])
  have hlin : (dotProduct v w) • u + (dotProduct u w) • v = 0 := by
    have hw : wedgeMat u v = outerMat u v + outerMat v u := by ext i j; rfl
    rw [hw, Matrix.add_mulVec, outerMat_mulVec, outerMat_mulVec] at hmul
    exact hmul
  rcases zmod2_eq_zero_or_one (dotProduct u w) with hu | hu <;>
    rcases zmod2_eq_zero_or_one (dotProduct v w) with hv | hv
  · exact ⟨hu, hv⟩
  · rw [hu, hv, zero_smul, one_smul, add_zero] at hlin; exact (h1.1 hlin).elim
  · rw [hu, hv, zero_smul, one_smul, zero_add] at hlin; exact (h1.2.1 hlin).elim
  · rw [hu, hv, one_smul, one_smul] at hlin
    exfalso; apply h1.2.2
    calc u = (u + v) + v := by rw [add_assoc, vec_add_self, add_zero]
      _ = v := by rw [hlin, zero_add]

lemma vec3_plane_card (v : Vec 3) (hv : v ≠ 0) :
    (Finset.univ.filter fun x : Vec 3 => dotProduct v x = 1).card = 4 := by
  revert v hv; decide

lemma vec3_plane_sum (v : Vec 3) (hv : v ≠ 0) :
    ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => dotProduct v x = 1), x = 0 := by
  revert v hv; decide

lemma vec3_sum_outer_zero (i j : Fin 3) : ∑ x : Vec 3, x i * x j = 0 := by
  revert i j; decide

lemma exists_colMat_of_li_aux {n : ℕ} :
    ∀ (m k : ℕ) (hkm : k + m = n) (cols : Fin k → Vec n), LinearIndependent (ZMod 2) cols →
    ∃ Q : Matrix (Fin n) (Fin n) (ZMod 2), Q.rank = n ∧
      ∀ i : Fin k, Q.mulVec (Pi.single ⟨i.val, by have := i.isLt; omega⟩ 1) = cols i := by
  intro m
  induction m with
  | zero =>
      intro k hkn cols hli
      have hk : k = n := by omega
      subst hk
      let Q : Matrix (Fin k) (Fin k) (ZMod 2) := fun r c => cols c r
      refine ⟨Q, ?_, fun i => by ext r; simp [Q, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
      rw [rank_eq_full_iff_mulVec_inj]
      intro v hv
      have hlin : ∑ c : Fin k, v c • cols c = 0 := by
        ext r
        have hr := congr_fun hv r
        simpa [Q, Matrix.mulVec, dotProduct, mul_comm] using hr
      exact funext (Fintype.linearIndependent_iff.mp hli v hlin)
  | succ m ihm =>
      intro k hkn cols hli
      have hlt : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range cols)) < n := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]; omega
      have hne_top : Submodule.span (ZMod 2) (Set.range cols) ≠ ⊤ := by
        intro htop
        rw [htop, finrank_top, Module.finrank_pi (ZMod 2), Fintype.card_fin] at hlt
        omega
      have hex : ∃ z : Vec n, z ∉ Submodule.span (ZMod 2) (Set.range cols) := by
        by_contra hall; push Not at hall
        apply hne_top; rw [eq_top_iff]; intro z _; exact hall z
      rcases hex with ⟨z, hz⟩
      let cols' : Fin (k + 1) → Vec n := Fin.snoc cols z
      have hli' : LinearIndependent (ZMod 2) cols' := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_castSucc] at hc
        simp only [cols', Fin.snoc_castSucc, Fin.snoc_last] at hc
        have hlast : c (Fin.last k) = 0 := by
          rcases zmod2_eq_zero_or_one (c (Fin.last k)) with h0 | h1
          · exact h0
          · exfalso; apply hz
            rw [h1, one_smul] at hc
            have hzeq : z = ∑ i : Fin k, c i.castSucc • cols i := by
              calc z = (∑ i : Fin k, c i.castSucc • cols i + z) + ∑ i : Fin k, c i.castSucc • cols i := by
                      rw [add_comm (∑ i : Fin k, c i.castSucc • cols i) z, add_assoc, vec_add_self, add_zero]
                _ = 0 + ∑ i : Fin k, c i.castSucc • cols i := by rw [hc]
                _ = _ := zero_add _
            rw [hzeq]
            exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        rw [hlast, zero_smul, add_zero] at hc
        have hprev := Fintype.linearIndependent_iff.mp hli (fun i => c i.castSucc) hc
        intro j
        refine Fin.lastCases hlast (fun i => hprev i) j
      rcases ihm (k + 1) (by omega) cols' hli' with ⟨Q, hQrk, hQcols⟩
      refine ⟨Q, hQrk, fun i => ?_⟩
      have h1 := hQcols i.castSucc
      simpa [cols', Fin.snoc_castSucc] using h1

lemma exists_colMat_of_li {n k : ℕ} (hk : k ≤ n) (cols : Fin k → Vec n)
    (hli : LinearIndependent (ZMod 2) cols) :
    ∃ Q : Matrix (Fin n) (Fin n) (ZMod 2), Q.rank = n ∧
      ∀ i : Fin k, Q.mulVec (Pi.single ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ 1) = cols i :=
  exists_colMat_of_li_aux (n - k) k (by omega) cols hli

lemma exists_invMat_map_vec {n : ℕ} (hn : 1 ≤ n) (u : Vec n) (hu : u ≠ 0) :
    ∃ P : Matrix (Fin n) (Fin n) (ZMod 2), P.rank = n ∧ P.mulVec u = Pi.single ⟨0, by omega⟩ 1 := by
  have hli : LinearIndependent (ZMod 2) (fun _ : Fin 1 => u) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 : c 0 • u = 0 := by simpa using hc
    rcases zmod2_eq_zero_or_one (c 0) with h | h
    · fin_cases i; exact h
    · rw [h, one_smul] at h0; exact (hu h0).elim
  rcases exists_colMat_of_li hn (fun _ : Fin 1 => u) hli with ⟨Q, hQrk, hQ⟩
  rcases exists_inv_of_rank_eq_full Q hQrk with ⟨P, hPrk, hPQ, _⟩
  refine ⟨P, hPrk, ?_⟩
  have h0 : Q.mulVec (Pi.single ⟨0, by omega⟩ 1) = u := by simpa using hQ 0
  calc P.mulVec u = P.mulVec (Q.mulVec (Pi.single ⟨0, by omega⟩ 1)) := by rw [← h0]
    _ = (P * Q).mulVec (Pi.single ⟨0, by omega⟩ 1) := by rw [Matrix.mulVec_mulVec]
    _ = Pi.single ⟨0, by omega⟩ 1 := by rw [hPQ, Matrix.one_mulVec]

lemma exists_invMat_map_two {n : ℕ} (hn : 2 ≤ n) (u v : Vec n)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ P : Matrix (Fin n) (Fin n) (ZMod 2), P.rank = n ∧
      P.mulVec u = Pi.single ⟨0, by omega⟩ 1 ∧ P.mulVec v = Pi.single ⟨1, by omega⟩ 1 := by
  have hli : LinearIndependent (ZMod 2) ![u, v] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;> rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
    · intro i; fin_cases i <;> assumption
    · rw [h0, h1, zero_smul, one_smul, zero_add] at hc; exact (hv hc).elim
    · rw [h0, h1, zero_smul, one_smul, add_zero] at hc; exact (hu hc).elim
    · rw [h0, h1, one_smul, one_smul] at hc
      exfalso; apply huv
      calc u = (u + v) + v := by rw [add_assoc, vec_add_self, add_zero]
        _ = 0 + v := by rw [hc]
        _ = v := zero_add v
  rcases exists_colMat_of_li hn ![u, v] hli with ⟨Q, hQrk, hQ⟩
  rcases exists_inv_of_rank_eq_full Q hQrk with ⟨P, hPrk, hPQ, _⟩
  have h0 : Q.mulVec (Pi.single ⟨0, by omega⟩ 1) = u := by simpa using hQ 0
  have h1 : Q.mulVec (Pi.single ⟨1, by omega⟩ 1) = v := by simpa using hQ 1
  refine ⟨P, hPrk, ?_, ?_⟩
  · calc P.mulVec u = P.mulVec (Q.mulVec (Pi.single ⟨0, by omega⟩ 1)) := by rw [← h0]
      _ = (P * Q).mulVec (Pi.single ⟨0, by omega⟩ 1) := by rw [Matrix.mulVec_mulVec]
      _ = Pi.single ⟨0, by omega⟩ 1 := by rw [hPQ, Matrix.one_mulVec]
  · calc P.mulVec v = P.mulVec (Q.mulVec (Pi.single ⟨1, by omega⟩ 1)) := by rw [← h1]
      _ = (P * Q).mulVec (Pi.single ⟨1, by omega⟩ 1) := by rw [Matrix.mulVec_mulVec]
      _ = Pi.single ⟨1, by omega⟩ 1 := by rw [hPQ, Matrix.one_mulVec]

lemma vec3_exists_orth_triple (u : Vec 3) (hu : u ≠ 0) :
    ∃ α₁ α₂ α₃ : Vec 3, α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₃ ≠ 0 ∧
      dotProduct α₁ u = 0 ∧ dotProduct α₂ u = 0 ∧ dotProduct α₃ u = 0 ∧ α₁ + α₂ + α₃ = 0 := by
  rcases exists_invMat_map_vec (n := 3) (by omega) u hu with ⟨P, hPrk, hPu⟩
  let α₁ : Vec 3 := fun j => P 1 j
  let α₂ : Vec 3 := fun j => P 2 j
  let α₃ : Vec 3 := α₁ + α₂
  have hrow_ne : ∀ r : Fin 3, (fun j => P r j) ≠ 0 := fun r h0 => by
    have hv := (rank_eq_full_iff_vecMul_inj P).mp hPrk (Pi.single r 1) (by
      ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      rw [Finset.sum_eq_single r]
      · simp [congr_fun h0 j]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact (h (Finset.mem_univ _)).elim)
    have := congr_fun hv r; simp at this
  have h12_ne : α₃ ≠ 0 := fun h0 => by
    have hv := (rank_eq_full_iff_vecMul_inj P).mp hPrk (Pi.single 1 1 + Pi.single 2 1) (by
      ext j
      have hj := congr_fun h0 j
      simp only [α₃, α₁, α₂, Pi.add_apply, Pi.zero_apply] at hj
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        Pi.single_apply] using hj)
    have := congr_fun hv 1; simp at this
  have ho1 : dotProduct α₁ u = 0 := by
    have := congr_fun hPu 1; simpa [α₁, Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have ho2 : dotProduct α₂ u = 0 := by
    have := congr_fun hPu 2; simpa [α₂, Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have ho3 : dotProduct α₃ u = 0 := by rw [add_dotProduct, ho1, ho2, add_zero]
  refine ⟨α₁, α₂, α₃, hrow_ne 1, hrow_ne 2, h12_ne, ho1, ho2, ho3, ?_⟩
  ext j; simp [α₃, zmod2_add_self]

lemma vec3_exists_common_plane (u v : Vec 3) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ α : Vec 3, α ≠ 0 ∧ dotProduct α u = 1 ∧ dotProduct α v = 1 := by
  rcases exists_invMat_map_two (n := 3) (by omega) u v hu hv huv with ⟨P, _, hPu, hPv⟩
  let α : Vec 3 := fun j => P 0 j + P 1 j
  have hαu : dotProduct α u = 1 := by
    have h0 := congr_fun hPu 0; have h1 := congr_fun hPu 1
    change dotProduct (fun j => P 0 j) u = 1 at h0
    change dotProduct (fun j => P 1 j) u = 0 at h1
    change dotProduct ((fun j => P 0 j) + (fun j => P 1 j)) u = 1
    rw [add_dotProduct, h0, h1, add_zero]
  have hαv : dotProduct α v = 1 := by
    have h0 := congr_fun hPv 0; have h1 := congr_fun hPv 1
    change dotProduct (fun j => P 0 j) v = 0 at h0
    change dotProduct (fun j => P 1 j) v = 1 at h1
    change dotProduct ((fun j => P 0 j) + (fun j => P 1 j)) v = 1
    rw [add_dotProduct, h0, h1, zero_add]
  refine ⟨α, ?_, hαu, hαv⟩
  intro h0; rw [h0, zero_dotProduct] at hαu; exact zero_ne_one hαu

lemma vec3_exists_common_plane_orth (z u v : Vec 3)
    (hz : z ≠ 0) (hu : u ≠ 0) (huz : u ≠ z) (hv : v ≠ 0) (hvz : v ≠ z) (huv : u ≠ v) :
    ∃ α : Vec 3, α ≠ 0 ∧ dotProduct α z = 0 ∧ dotProduct α u = 1 ∧ dotProduct α v = 1 := by
  by_cases hsum : u + v = z
  · rcases exists_invMat_map_two (n := 3) (by omega) z u hz hu huz.symm with ⟨P, _, hPz, hPu⟩
    let α : Vec 3 := fun j => P 1 j
    have hαz : dotProduct α z = 0 := by
      have := congr_fun hPz 1; simpa [α, Matrix.mulVec, dotProduct, Pi.single_apply] using this
    have hαu : dotProduct α u = 1 := by
      have := congr_fun hPu 1; simpa [α, Matrix.mulVec, dotProduct, Pi.single_apply] using this
    have hv_eq : v = u + z := by
      calc v = u + (u + v) := by rw [← add_assoc, vec_add_self, zero_add]
        _ = u + z := by rw [hsum]
    have hαv : dotProduct α v = 1 := by rw [hv_eq, dotProduct_add, hαu, hαz, add_zero]
    refine ⟨α, ?_, hαz, hαu, hαv⟩
    intro h0; rw [h0, zero_dotProduct] at hαu; exact zero_ne_one hαu
  · have hli : LinearIndependent (ZMod 2) ![z, u, v] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hc
      rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (c 1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (c 2) with h2 | h2
      · intro i; fin_cases i <;> assumption
      · simp [h0, h1, h2] at hc; exact (hv hc).elim
      · simp [h0, h1, h2] at hc; exact (hu hc).elim
      · simp [h0, h1, h2] at hc
        exfalso; apply huv
        calc u = (u + v) + v := by rw [add_assoc, vec_add_self, add_zero]
          _ = v := by rw [hc, zero_add]
      · simp [h0, h1, h2] at hc; exact (hz hc).elim
      · simp [h0, h1, h2] at hc
        exfalso; apply hvz
        calc v = (z + v) + z := by rw [add_comm z v, add_assoc, vec_add_self, add_zero]
          _ = z := by rw [hc, zero_add]
      · simp [h0, h1, h2] at hc
        exfalso; apply huz
        calc u = (z + u) + z := by rw [add_comm z u, add_assoc, vec_add_self, add_zero]
          _ = z := by rw [hc, zero_add]
      · simp [h0, h1, h2] at hc
        exfalso; apply hsum
        calc u + v = (z + z) + (u + v) := by rw [vec_add_self, zero_add]
          _ = (z + u + v) + z := by abel
          _ = z := by rw [hc, zero_add]
    rcases exists_colMat_of_li (le_refl 3) ![z, u, v] hli with ⟨Q, hQrk, hQ⟩
    rcases exists_inv_of_rank_eq_full Q hQrk with ⟨P, _, hPQ, _⟩
    have hPz : P.mulVec z = Pi.single 0 1 := by
      have h0 : Q.mulVec (Pi.single 0 1) = z := by simpa using hQ 0
      rw [← h0, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    have hPu : P.mulVec u = Pi.single 1 1 := by
      have h1 : Q.mulVec (Pi.single 1 1) = u := by simpa using hQ 1
      rw [← h1, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    have hPv : P.mulVec v = Pi.single 2 1 := by
      have h2 : Q.mulVec (Pi.single 2 1) = v := by simpa using hQ 2
      rw [← h2, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    let α : Vec 3 := fun j => P 1 j + P 2 j
    have hαz : dotProduct α z = 0 := by
      have h1 := congr_fun hPz 1; have h2 := congr_fun hPz 2
      change dotProduct (fun j => P 1 j) z = 0 at h1
      change dotProduct (fun j => P 2 j) z = 0 at h2
      change dotProduct ((fun j => P 1 j) + (fun j => P 2 j)) z = 0
      rw [add_dotProduct, h1, h2, add_zero]
    have hαu : dotProduct α u = 1 := by
      have h1 := congr_fun hPu 1; have h2 := congr_fun hPu 2
      change dotProduct (fun j => P 1 j) u = 1 at h1
      change dotProduct (fun j => P 2 j) u = 0 at h2
      change dotProduct ((fun j => P 1 j) + (fun j => P 2 j)) u = 1
      rw [add_dotProduct, h1, h2, add_zero]
    have hαv : dotProduct α v = 1 := by
      have h1 := congr_fun hPv 1; have h2 := congr_fun hPv 2
      change dotProduct (fun j => P 1 j) v = 0 at h1
      change dotProduct (fun j => P 2 j) v = 1 at h2
      change dotProduct ((fun j => P 1 j) + (fun j => P 2 j)) v = 1
      rw [add_dotProduct, h1, h2, zero_add]
    refine ⟨α, ?_, hαz, hαu, hαv⟩
    intro h0; rw [h0, zero_dotProduct] at hαu; exact zero_ne_one hαu

lemma exists_orth_vec_of_finrank_lt {n : ℕ} (S : Submodule (ZMod 2) (Vec n))
    (hS : Module.finrank (ZMod 2) S < n) :
    ∃ w : Vec n, w ≠ 0 ∧ ∀ v ∈ S, dotProduct v w = 0 := by
  let L : Vec n →ₗ[ZMod 2] (S → ZMod 2) :=
    { toFun := fun w v => dotProduct v.val w
      map_add' := fun x y => by ext v; simp [dotProduct_add]
      map_smul' := fun c x => by ext v; simp [dotProduct_smul] }
  have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker L) := by
    have hdim := LinearMap.finrank_range_add_finrank_ker L
    rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at hdim
    -- Bound range finrank via a basis of S
    let b := Module.finBasis (ZMod 2) S
    let L' : Vec n →ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) S) → ZMod 2) :=
      { toFun := fun w i => dotProduct (b i).val w
        map_add' := fun x y => by ext i; simp [dotProduct_add]
        map_smul' := fun c x => by ext i; simp [dotProduct_smul] }
    have hle : LinearMap.ker L' ≤ LinearMap.ker L := by
      intro w hw
      rw [LinearMap.mem_ker] at hw ⊢
      ext v
      have hv : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
      change dotProduct v.val w = 0
      have hv' : v.val = ∑ i, b.repr v i • (b i).val := by
        have h1 := congr_arg Subtype.val hv
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
      rw [hv', sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [smul_dotProduct]
      have hi := congr_fun hw i
      change dotProduct (b i).val w = 0 at hi
      rw [hi, smul_zero]
    have hdim' := LinearMap.finrank_range_add_finrank_ker L'
    rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at hdim'
    have hr : Module.finrank (ZMod 2) (LinearMap.range L') ≤ Module.finrank (ZMod 2) S := by
      have := Submodule.finrank_le (LinearMap.range L')
      rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at this
      exact this
    have hk' : 0 < Module.finrank (ZMod 2) (LinearMap.ker L') := by omega
    exact lt_of_lt_of_le hk' (Submodule.finrank_mono hle)
  have hne : LinearMap.ker L ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨w, hw_mem, hw_ne⟩
  refine ⟨w, hw_ne, fun v hv => ?_⟩
  have := congr_fun (LinearMap.mem_ker.mp hw_mem) ⟨v, hv⟩
  exact this

lemma exists_sep_functional {n : ℕ} (S : Submodule (ZMod 2) (Vec n)) (z : Vec n) (hz : z ∉ S) :
    ∃ ℓ : Vec n, dotProduct ℓ z = 1 ∧ ∀ u ∈ S, dotProduct ℓ u = 0 := by
  let b := Module.finBasis (ZMod 2) S
  let k := Module.finrank (ZMod 2) S
  have hlt : k < n := by
    by_contra hge
    have hle : k ≤ n := by
      have := Submodule.finrank_le S
      rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at this; exact this
    have htop : S = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_pi (ZMod 2), Fintype.card_fin]; omega)
    exact hz (htop ▸ Submodule.mem_top)
  let cols : Fin (k + 1) → Vec n := Fin.snoc (fun i : Fin k => (b i).val) z
  have hli : LinearIndependent (ZMod 2) cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [cols, Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hlast : c (Fin.last k) = 0 := by
      rcases zmod2_eq_zero_or_one (c (Fin.last k)) with h0 | h1
      · exact h0
      · exfalso; apply hz
        rw [h1, one_smul] at hc
        have hzeq : z = ∑ i : Fin k, c i.castSucc • (b i).val := by
          calc z = (∑ i : Fin k, c i.castSucc • (b i).val + z) + ∑ i : Fin k, c i.castSucc • (b i).val := by
                  rw [add_comm (∑ i : Fin k, c i.castSucc • (b i).val) z, add_assoc, vec_add_self, add_zero]
            _ = 0 + ∑ i : Fin k, c i.castSucc • (b i).val := by rw [hc]
            _ = _ := zero_add _
        rw [hzeq]
        exact Submodule.sum_mem _ fun i _ => S.smul_mem _ (b i).2
    rw [hlast, zero_smul, add_zero] at hc
    have hprev : ∀ i : Fin k, c i.castSucc = 0 := by
      have hsub : ∑ i : Fin k, c i.castSucc • b i = 0 := Subtype.ext (by simpa using hc)
      exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => c i.castSucc) hsub
    exact Fin.lastCases hlast hprev
  rcases exists_colMat_of_li (show k + 1 ≤ n by omega) cols hli with ⟨Q, hQrk, hQ⟩
  rcases exists_inv_of_rank_eq_full Q hQrk with ⟨P, _, hPQ, _⟩
  let ℓ : Vec n := fun j => P ⟨k, hlt⟩ j
  refine ⟨ℓ, ?_, ?_⟩
  · have hzQ : Q.mulVec (Pi.single ⟨k, hlt⟩ 1) = z := by
      simpa [cols, Fin.snoc_last] using hQ (Fin.last k)
    have hPz : P.mulVec z = Pi.single ⟨k, hlt⟩ 1 := by
      rw [← hzQ, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    have := congr_fun hPz ⟨k, hlt⟩
    simpa [ℓ, Matrix.mulVec, dotProduct] using this
  · intro u hu
    have hu_eq : (⟨u, hu⟩ : S) = ∑ i : Fin k, b.repr ⟨u, hu⟩ i • b i := (b.sum_repr ⟨u, hu⟩).symm
    have hu_val : u = ∑ i : Fin k, b.repr ⟨u, hu⟩ i • (b i).val := by
      have h1 := congr_arg Subtype.val hu_eq
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
    rw [hu_val, dotProduct_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dotProduct_smul]
    have hiQ : Q.mulVec (Pi.single ⟨i.val, lt_trans i.isLt hlt⟩ 1) = (b i).val := by
      simpa [cols, Fin.snoc_castSucc] using hQ i.castSucc
    have hPi : P.mulVec (b i).val = Pi.single ⟨i.val, lt_trans i.isLt hlt⟩ 1 := by
      rw [← hiQ, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    have hrow := congr_fun hPi ⟨k, hlt⟩
    have hne : (⟨k, hlt⟩ : Fin n) ≠ ⟨i.val, lt_trans i.isLt hlt⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; have := i.isLt; omega
    simp only [Matrix.mulVec, Pi.single_eq_of_ne hne] at hrow
    change b.repr ⟨u, hu⟩ i • dotProduct ℓ (b i).val = 0
    rw [show dotProduct ℓ (b i).val = 0 from hrow, smul_zero]

/-! ### Bilinear Forms and Their Block Polar Matrices -/

lemma bilinForm_isQuad (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) : IsQuad (bilinForm A) := by
  have heq : bilinForm A = ∑ i : Fin 4, ∑ j : Fin 4,
      (A i j) • ((fun x : Vec 8 => x (Fin.castAdd 4 i)) * (fun x : Vec 8 => x (Fin.natAdd 4 j))) := by
    ext x
    simp only [bilinForm, dotProduct, Matrix.mulVec, splitLeft, splitRight, Finset.sum_apply,
      Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  refine isQuad_sum _ _ fun i _ => isQuad_sum _ _ fun j _ => isQuad_smul _ ?_
  exact isAffine_mul_isQuad
    ⟨0, Pi.single (Fin.castAdd 4 i) 1, fun x => by simp⟩
    ⟨0, Pi.single (Fin.natAdd 4 j) 1, fun x => by simp⟩

lemma bilinMap_isQuad (M : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2)) (j : Fin 4) :
    IsQuad (bilinMap M j) := bilinForm_isQuad (M j)

lemma bilinForm_add (A B : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    bilinForm (A + B) = bilinForm A + bilinForm B := by
  ext x; simp [bilinForm, Matrix.add_mulVec, dotProduct_add]

lemma bilinForm_smul (c : ZMod 2) (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    bilinForm (c • A) = c • bilinForm A := by
  ext x; simp [bilinForm, Matrix.smul_mulVec, dotProduct_smul]

lemma bilinForm_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    bilinForm (∑ i ∈ s, f i) = ∑ i ∈ s, bilinForm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext x; simp [bilinForm]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bilinForm_add, ih]

lemma linComb_bilinMap (M : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2)) (c : Fin 4 → ZMod 2) :
    linComb c (bilinMap M) = bilinForm (∑ j : Fin 4, c j • M j) := by
  rw [bilinForm_sum]; unfold linComb bilinMap
  refine Finset.sum_congr rfl fun j _ => (bilinForm_smul _ _).symm

lemma polarMat_bilinForm_blocks (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    (∀ i j : Fin 4, polarMat (bilinForm A) (Fin.castAdd 4 i) (Fin.castAdd 4 j) = 0) ∧
    (∀ i j : Fin 4, polarMat (bilinForm A) (Fin.natAdd 4 i) (Fin.natAdd 4 j) = 0) ∧
    (∀ i j : Fin 4, polarMat (bilinForm A) (Fin.castAdd 4 i) (Fin.natAdd 4 j) = A i j) ∧
    (∀ i j : Fin 4, polarMat (bilinForm A) (Fin.natAdd 4 i) (Fin.castAdd 4 j) = A j i) := by
  have hL_cast : ∀ i : Fin 4, splitLeft (Pi.single (Fin.castAdd 4 i) (1 : ZMod 2)) = Pi.single i 1 := by
    intro i; ext k; simp [splitLeft, Pi.single_apply, Fin.ext_iff]
  have hR_cast : ∀ i : Fin 4, splitRight (Pi.single (Fin.castAdd 4 i) (1 : ZMod 2)) = 0 := by
    intro i; ext k; simp [splitRight, Pi.single_apply, Fin.ext_iff]; omega
  have hL_nat : ∀ i : Fin 4, splitLeft (Pi.single (Fin.natAdd 4 i) (1 : ZMod 2)) = 0 := by
    intro i; ext k; simp [splitLeft, Pi.single_apply, Fin.ext_iff]; omega
  have hR_nat : ∀ i : Fin 4, splitRight (Pi.single (Fin.natAdd 4 i) (1 : ZMod 2)) = Pi.single i 1 := by
    intro i; ext k; simp [splitRight, Pi.single_apply, Fin.ext_iff]
  have hSL_add : ∀ x y : Vec 8, splitLeft (x + y) = splitLeft x + splitLeft y := fun _ _ => rfl
  have hSR_add : ∀ x y : Vec 8, splitRight (x + y) = splitRight x + splitRight y := fun _ _ => rfl
  have hSL_0 : splitLeft 0 = 0 := rfl
  have hSR_0 : splitRight 0 = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [polarMat, polarForm, bilinForm, hSL_add, hSR_add, hSL_0, hSR_0, hR_cast,
      add_zero, Matrix.mulVec_zero, dotProduct_zero]
  · intro i j
    simp only [polarMat, polarForm, bilinForm, hSL_add, hSR_add, hSL_0, hSR_0, hL_nat,
      add_zero, zero_dotProduct]
  · intro i j
    simp only [polarMat, polarForm, bilinForm, hSL_add, hSR_add, hSL_0, hSR_0,
      hL_cast, hR_cast, hL_nat, hR_nat, add_zero, zero_add, Matrix.mulVec_zero, dotProduct_zero,
      zero_dotProduct, single_dotProduct, one_mul, Matrix.mulVec, dotProduct_single, mul_one]
  · intro i j
    simp only [polarMat, polarForm, bilinForm, hSL_add, hSR_add, hSL_0, hSR_0,
      hL_cast, hR_cast, hL_nat, hR_nat, add_zero, zero_add, Matrix.mulVec_zero, dotProduct_zero,
      zero_dotProduct, single_dotProduct, one_mul, Matrix.mulVec, dotProduct_single, mul_one]

lemma quadRank_bilinForm_eq_eight {A : Matrix (Fin 4) (Fin 4) (ZMod 2)} (hA : A.rank = 4) :
    quadRank (bilinForm A) = 8 := by
  unfold quadRank
  rw [rank_eq_full_iff_mulVec_inj]
  intro z hz
  rcases polarMat_bilinForm_blocks A with ⟨hLL, hRR, hLR, hRL⟩
  have hR0 : A.mulVec (splitRight z) = 0 := by
    ext i
    have hi : ∑ x : Fin 8, polarMat (bilinForm A) (Fin.castAdd 4 i) x * z x = 0 := congr_fun hz (Fin.castAdd 4 i)
    rw [Fin.sum_univ_add (f := fun x : Fin (4 + 4) => polarMat (bilinForm A) (Fin.castAdd 4 i) x * z x)] at hi
    have h1 : (∑ j : Fin 4, polarMat (bilinForm A) (Fin.castAdd 4 i) (Fin.castAdd 4 j) * z (Fin.castAdd 4 j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hLL i j, zero_mul]
    rw [h1, zero_add] at hi
    simp only [hLR] at hi
    exact hi
  have hL0 : Aᵀ.mulVec (splitLeft z) = 0 := by
    ext i
    have hi : ∑ x : Fin 8, polarMat (bilinForm A) (Fin.natAdd 4 i) x * z x = 0 := congr_fun hz (Fin.natAdd 4 i)
    rw [Fin.sum_univ_add (f := fun x : Fin (4 + 4) => polarMat (bilinForm A) (Fin.natAdd 4 i) x * z x)] at hi
    have h2 : (∑ j : Fin 4, polarMat (bilinForm A) (Fin.natAdd 4 i) (Fin.natAdd 4 j) * z (Fin.natAdd 4 j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hRR i j, zero_mul]
    rw [h2, add_zero] at hi
    simp only [hRL] at hi
    exact hi
  have hzR : splitRight z = 0 := (rank_eq_full_iff_mulVec_inj A).mp hA _ hR0
  have hzL : splitLeft z = 0 := (rank_eq_full_iff_vecMul_inj A).mp hA _ hL0
  ext k
  by_cases hk : k.val < 4
  · have := congr_fun hzL ⟨k.val, hk⟩; simpa [splitLeft] using this
  · have hk' : k.val - 4 < 4 := by have := k.isLt; omega
    have hzk : z (Fin.natAdd 4 ⟨k.val - 4, hk'⟩) = 0 := congr_fun hzR ⟨k.val - 4, hk'⟩
    have hcast : Fin.natAdd 4 ⟨k.val - 4, hk'⟩ = k := Fin.ext (by dsimp; omega)
    rw [hcast] at hzk
    exact hzk

lemma divAlg4_all_rk8 {M : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2)} (hM : IsDivAlg4 M) :
    ∀ c : Fin 4 → ZMod 2, c ≠ 0 → quadRank (linComb c (bilinMap M)) = 8 := by
  intro c hc
  rw [linComb_bilinMap]
  exact quadRank_bilinForm_eq_eight (hM c hc)

/-! ### `[8, 4, 4]` Hamming Code Uniqueness (`H₈ = RM(1, 3)`) and Self-Duality -/

/-- Hamming weight of a binary vector. -/
def hammingWt {n : ℕ} (v : Vec n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => v i ≠ 0).card

/-- Standard affine basis of `RM(1, 3)` on `Vec 3`: `1+x₀+x₁+x₂, x₀, x₁, x₂`. -/
def rm13Basis (j : Fin 4) (x : Vec 3) : ZMod 2 :=
  match j with
  | ⟨0, _⟩ => 1 + x 0 + x 1 + x 2
  | ⟨1, _⟩ => x 0
  | ⟨2, _⟩ => x 1
  | ⟨3, _⟩ => x 2

/-- Standard bijection `Fin 8 ≃ Vec 3` matching the `[I₄ | J₄ + I₄]` generator columns. -/
def h8Point : Fin 8 → Vec 3
  | ⟨0, _⟩ => ![0, 0, 0]
  | ⟨1, _⟩ => ![1, 0, 0]
  | ⟨2, _⟩ => ![0, 1, 0]
  | ⟨3, _⟩ => ![0, 0, 1]
  | ⟨4, _⟩ => ![1, 1, 1]
  | ⟨5, _⟩ => ![0, 1, 1]
  | ⟨6, _⟩ => ![1, 0, 1]
  | ⟨7, _⟩ => ![1, 1, 0]

lemma h8Point_bijective : Function.Bijective h8Point := by
  have hinj : Function.Injective h8Point := by decide
  exact (Fintype.bijective_iff_injective_and_card h8Point).mpr
    ⟨hinj, by simp [Fintype.card_pi, ZMod.card]⟩

/-- **Uniqueness of the `[8, 4, 4]` Binary Linear Code (`H₈ = RM(1, 3)`):**
Any `4 × 8` generator matrix `C` whose nonzero row combinations all have Hamming weight `≥ 4`
is row-equivalent (via an invertible `L`) and column-equivalent (via a bijection `σ : Vec 3 ≃ Fin 8`)
to the four affine basis functions `1+x₀+x₁+x₂, x₀, x₁, x₂` on `Vec 3`. -/
theorem code_8_4_4_equiv_H8 (C : Matrix (Fin 4) (Fin 8) (ZMod 2))
    (hwt : ∀ c : Fin 4 → ZMod 2, c ≠ 0 → 4 ≤ hammingWt (fun t => ∑ j : Fin 4, c j * C j t)) :
    ∃ (L : Matrix (Fin 4) (Fin 4) (ZMod 2)) (σ : Vec 3 ≃ Fin 8),
      L.rank = 4 ∧ ∀ (j : Fin 4) (x : Vec 3), (L * C) j (σ x) = rm13Basis j x := by
  -- Columns of C span all of Vec 4 because the rows of C are linearly independent!
  have hrow_li : LinearIndependent (ZMod 2) (fun j : Fin 4 => fun t : Fin 8 => C j t) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hne' : c ≠ 0 := fun h => hne (fun i => by simp [h])
    have h4 := hwt c hne'
    have hzero : (fun t : Fin 8 => ∑ j : Fin 4, c j * C j t) = 0 := by
      ext t; have := congr_fun hc t; simpa using this
    rw [hzero] at h4
    simp [hammingWt] at h4
  -- Columns of C span all of Vec 4!
  have hcol_span : Submodule.span (ZMod 2) (Set.range fun t : Fin 8 => fun j : Fin 4 => C j t) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    by_contra hv
    rcases exists_sep_functional _ v hv with ⟨c, hcz, hcorth⟩
    have hcne : c ≠ 0 := by intro h0; rw [h0, zero_dotProduct] at hcz; exact zero_ne_one hcz
    have hzero : (fun t : Fin 8 => ∑ j : Fin 4, c j * C j t) = 0 := by
      ext t
      exact hcorth (fun j => C j t) (Submodule.subset_span ⟨t, rfl⟩)
    have h4 := hwt c hcne
    rw [hzero] at h4; simp [hammingWt] at h4
  -- Extract 4 linearly independent column indices t0, t1, t2, t3 from the spanning set!
  have hex_piv : ∃ piv : Fin 4 → Fin 8, Function.Injective piv ∧
      LinearIndependent (ZMod 2) (fun i : Fin 4 => fun j : Fin 4 => C j (piv i)) := by
    have hstep : ∀ k : ℕ, k ≤ 4 → ∃ piv : Fin k → Fin 8,
        LinearIndependent (ZMod 2) (fun i : Fin k => fun j : Fin 4 => C j (piv i)) := by
      intro k hk; induction k with
      | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
      | succ k ih =>
          rcases ih (by omega) with ⟨piv, hli⟩
          have hlt : Module.finrank (ZMod 2)
              (Submodule.span (ZMod 2) (Set.range fun i : Fin k => fun j : Fin 4 => C j (piv i))) < 4 := by
            rw [finrank_span_eq_card hli, Fintype.card_fin]; omega
          have hex_t : ∃ t : Fin 8, (fun j : Fin 4 => C j t) ∉
              Submodule.span (ZMod 2) (Set.range fun i : Fin k => fun j : Fin 4 => C j (piv i)) := by
            by_contra hall; push Not at hall
            have htop : Submodule.span (ZMod 2) (Set.range fun i : Fin k => fun j : Fin 4 => C j (piv i)) = ⊤ := by
              rw [eq_top_iff, ← hcol_span, Submodule.span_le]
              rintro _ ⟨t, rfl⟩; exact hall t
            rw [htop, finrank_top, Module.finrank_pi (ZMod 2), Fintype.card_fin] at hlt; omega
          rcases hex_t with ⟨t, ht⟩
          refine ⟨Fin.snoc piv t, ?_⟩
          rw [Fintype.linearIndependent_iff]; intro c hc
          rw [Fin.sum_univ_castSucc] at hc
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
          have hlast : c (Fin.last k) = 0 := by
            rcases zmod2_eq_zero_or_one (c (Fin.last k)) with h0 | h1
            · exact h0
            · exfalso; apply ht
              rw [h1, one_smul] at hc
              have heq : (fun j : Fin 4 => C j t) = ∑ i : Fin k, c i.castSucc • (fun j => C j (piv i)) := by
                calc (fun j : Fin 4 => C j t)
                    = (∑ i : Fin k, c i.castSucc • (fun j => C j (piv i)) + fun j => C j t) +
                      ∑ i : Fin k, c i.castSucc • (fun j => C j (piv i)) := by
                        rw [add_comm (∑ i : Fin k, _), add_assoc, vec_add_self, add_zero]
                  _ = _ := by rw [hc, zero_add]
              rw [heq]
              exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          rw [hlast, zero_smul, add_zero] at hc
          have hprev := Fintype.linearIndependent_iff.mp hli (fun i => c i.castSucc) hc
          exact Fin.lastCases hlast hprev
    rcases hstep 4 le_rfl with ⟨piv, hli⟩
    refine ⟨piv, ?_, hli⟩
    intro a b hab
    by_contra hne
    have h0 := Fintype.linearIndependent_iff.mp hli (Pi.single a 1 + Pi.single b 1) (by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul,
        one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hab]
      exact vec_add_self _)
    have ha := h0 a
    simp [hne] at ha
  rcases hex_piv with ⟨piv, hpiv_inj, hpiv_li⟩
  -- Build invertible L mapping the 4 pivot columns to standard basis vectors e_0 .. e_3!
  let Q : Matrix (Fin 4) (Fin 4) (ZMod 2) := fun j i => C j (piv i)
  have hQrk : Q.rank = 4 := by
    rw [rank_eq_full_iff_mulVec_inj]
    intro v hv
    have hlin : ∑ i : Fin 4, v i • (fun j : Fin 4 => C j (piv i)) = 0 := by
      ext j; have := congr_fun hv j; simpa [Q, Matrix.mulVec, dotProduct, mul_comm] using this
    exact funext (Fintype.linearIndependent_iff.mp hpiv_li v hlin)
  rcases exists_inv_of_rank_eq_full Q hQrk with ⟨L, hLrk, hLQ, _⟩
  let G : Matrix (Fin 4) (Fin 8) (ZMod 2) := L * C
  have hG_piv : ∀ j i : Fin 4, G j (piv i) = if j = i then 1 else 0 := by
    intro j i
    have h1 := congr_fun (congr_fun hLQ j) i
    simp only [Q, Matrix.one_apply] at h1
    exact h1
  have hG_wt : ∀ c : Fin 4 → ZMod 2, c ≠ 0 → 4 ≤ hammingWt (fun t => ∑ j : Fin 4, c j * G j t) := by
    intro c hc
    have hLc_ne : Lᵀ.mulVec c ≠ 0 := by
      intro h0; exact hc ((rank_eq_full_iff_vecMul_inj L).mp hLrk c h0)
    have hrew : (fun t : Fin 8 => ∑ j : Fin 4, c j * G j t) =
        fun t : Fin 8 => ∑ r : Fin 4, (Lᵀ.mulVec c) r * C r t := by
      ext t
      simp only [G, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
    rw [hrew]
    exact hwt (Lᵀ.mulVec c) hLc_ne
  -- Enumerate the 4 non-pivot columns `rest : Fin 4 → Fin 8`!
  let pivSet : Finset (Fin 8) := Finset.univ.image piv
  have hpiv_card : pivSet.card = 4 := by
    rw [Finset.card_image_of_injective _ hpiv_inj, Finset.card_univ, Fintype.card_fin]
  let restSet : Finset (Fin 8) := Finset.univ \ pivSet
  have hrest_card : restSet.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hpiv_card]
  have hrest_equiv : Fin 4 ≃ {t : Fin 8 // t ∈ restSet} :=
    (Fintype.equivFinOfCardEq (by simp [hrest_card])).symm
  let rest : Fin 4 → Fin 8 := fun k => (hrest_equiv k).val
  have hrest_inj : Function.Injective rest := fun a b h => hrest_equiv.injective (Subtype.ext h)
  have hrest_not_piv : ∀ k i : Fin 4, rest k ≠ piv i := by
    intro k i heq
    have hmem : rest k ∈ restSet := (hrest_equiv k).2
    rw [Finset.mem_sdiff] at hmem
    exact hmem.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)
  -- Partition Fin 8 into pivSet and restSet to split Hamming weight!
  have hwt_split : ∀ v : Vec 8, hammingWt v =
      hammingWt (fun i : Fin 4 => v (piv i)) + hammingWt (fun k : Fin 4 => v (rest k)) := by
    intro v
    unfold hammingWt
    have hunion : (Finset.univ : Finset (Fin 8)) = pivSet ∪ restSet := by
      ext t; simp [restSet]
    have hdisj : Disjoint pivSet restSet := Finset.disjoint_sdiff
    have hfilt : (Finset.univ.filter fun t : Fin 8 => v t ≠ 0) =
        (pivSet.filter fun t => v t ≠ 0) ∪ (restSet.filter fun t => v t ≠ 0) := by
      rw [hunion, Finset.filter_union]
    rw [hfilt, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    congr 1
    · rw [Finset.filter_image]
      exact Finset.card_image_of_injective _ hpiv_inj
    · have hrest_im : restSet = Finset.univ.image rest := by
        ext t; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro ht; exact ⟨hrest_equiv.symm ⟨t, ht⟩, by simp [rest]⟩
        · rintro ⟨k, rfl⟩; exact (hrest_equiv k).2
      rw [hrest_im, Finset.filter_image]
      exact Finset.card_image_of_injective _ hrest_inj
  -- Analyze the 4 × 4 right block P j k = G j (rest k)!
  let P : Matrix (Fin 4) (Fin 4) (ZMod 2) := fun j k => G j (rest k)
  have hP_ge3 : ∀ j : Fin 4, 3 ≤ hammingWt (P j) := by
    intro j
    have h4 := hG_wt (Pi.single j 1) (by intro h; have := congr_fun h j; simp at this)
    have hrow : (fun t : Fin 8 => ∑ r : Fin 4, (Pi.single j (1 : ZMod 2) : Fin 4 → ZMod 2) r * G r t) = G j := by
      ext t; simp [Pi.single_apply]
    rw [hrow, hwt_split] at h4
    have hpiv1 : hammingWt (fun i : Fin 4 => G j (piv i)) = 1 := by
      unfold hammingWt
      have hfilt : (Finset.univ.filter fun i : Fin 4 => G j (piv i) ≠ 0) = {j} := by
        ext i; simp [hG_piv, eq_comm]
      rw [hfilt, Finset.card_singleton]
    rw [hpiv1] at h4
    change 4 ≤ 1 + hammingWt (P j) at h4; omega
  have hP_ne4 : ∀ j : Fin 4, hammingWt (P j) ≠ 4 := by
    intro j h4
    have hall1 : ∀ k : Fin 4, P j k = 1 := by
      have hfilt : (Finset.univ.filter fun k : Fin 4 => P j k ≠ 0) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [hammingWt] using h4)
      intro k
      have hk : P j k ≠ 0 := by
        have := Finset.mem_univ k; rw [← hfilt, Finset.mem_filter] at this; exact this.2
      rcases zmod2_eq_zero_or_one (P j k) with h0 | h1
      · exact (hk h0).elim
      · exact h1
    let j' : Fin 4 := ⟨(j.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
    have hne : j ≠ j' := by intro h; have := congr_arg Fin.val h; dsimp [j'] at this; omega
    have hsum_wt : hammingWt (P j + P j') ≤ 1 := by
      have h3 := hP_ge3 j'
      unfold hammingWt at h3 ⊢
      have hcomp : (Finset.univ.filter fun k : Fin 4 => (P j + P j') k ≠ 0) =
          Finset.univ \ (Finset.univ.filter fun k : Fin 4 => P j' k ≠ 0) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Pi.add_apply, hall1 k]
        rcases zmod2_eq_zero_or_one (P j' k) with h | h
        · simp [h]
        · simp [h, zmod2_add_self]
      rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    let c : Fin 4 → ZMod 2 := Pi.single j 1 + Pi.single j' 1
    have hcne : c ≠ 0 := by intro h; have := congr_fun h j; simp [c, hne] at this
    have hG4 := hG_wt c hcne
    have hrow : (fun t : Fin 8 => ∑ r : Fin 4, c r * G r t) = fun t => G j t + G j' t := by
      ext t; simp [c, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    rw [hrow, hwt_split] at hG4
    have hpiv2 : hammingWt (fun i : Fin 4 => G j (piv i) + G j' (piv i)) = 2 := by
      unfold hammingWt
      have hfilt : (Finset.univ.filter fun i : Fin 4 => G j (piv i) + G j' (piv i) ≠ 0) = {j, j'} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hG_piv]
        by_cases h1 : j = i
        · subst h1; simp [hne.symm]
        · by_cases h2 : j' = i
          · subst h2; simp [h1]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      rw [hfilt, Finset.card_pair hne]
    rw [hpiv2] at hG4
    change 4 ≤ 2 + hammingWt (P j + P j') at hG4
    omega
  -- Every row of P has weight 3, hence a unique zero index z j : Fin 4!
  have hex_z : ∀ j : Fin 4, ∃ k₀ : Fin 4, ∀ k : Fin 4, P j k = if k = k₀ then 0 else 1 := by
    intro j
    have h3 : hammingWt (P j) = 3 := by
      have hge := hP_ge3 j
      have hle : hammingWt (P j) ≤ 4 := (Finset.card_filter_le _ _).trans (by simp)
      have hne4 := hP_ne4 j; omega
    have hzero_card : (Finset.univ.filter fun k : Fin 4 => P j k = 0).card = 1 := by
      have hcomp : (Finset.univ.filter fun k : Fin 4 => P j k = 0) =
          Finset.univ \ (Finset.univ.filter fun k : Fin 4 => P j k ≠ 0) := by
        ext k; simp
      rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      change 4 - hammingWt (P j) = 1; omega
    rcases Finset.card_eq_one.mp hzero_card with ⟨k₀, hk₀⟩
    refine ⟨k₀, fun k => ?_⟩
    by_cases hk : k = k₀
    · subst hk
      have hmem : k ∈ Finset.univ.filter (fun k : Fin 4 => P j k = 0) := by rw [hk₀]; simp
      simp [(Finset.mem_filter.mp hmem).2]
    · have hnot : k ∉ Finset.univ.filter (fun k : Fin 4 => P j k = 0) := by rw [hk₀]; simp [hk]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      rcases zmod2_eq_zero_or_one (P j k) with h0 | h1
      · exact (hnot h0).elim
      · simp [hk, h1]
  choose z hz using hex_z
  have hz_inj : Function.Injective z := by
    intro j j' hjj'
    by_contra hne
    let c : Fin 4 → ZMod 2 := Pi.single j 1 + Pi.single j' 1
    have hcne : c ≠ 0 := by intro h; have := congr_fun h j; simp [c, hne] at this
    have hG4 := hG_wt c hcne
    have hrow : (fun t : Fin 8 => ∑ r : Fin 4, c r * G r t) = fun t => G j t + G j' t := by
      ext t; simp [c, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    rw [hrow, hwt_split] at hG4
    have hP0 : (fun k : Fin 4 => G j (rest k) + G j' (rest k)) = 0 := by
      ext k; change P j k + P j' k = 0; rw [hz j k, hz j' k, hjj']; exact zmod2_add_self _
    have hpiv2 : hammingWt (fun i : Fin 4 => G j (piv i) + G j' (piv i)) ≤ 2 := by
      unfold hammingWt
      have hsub : (Finset.univ.filter fun i : Fin 4 => G j (piv i) + G j' (piv i) ≠ 0) ⊆ {j, j'} := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hG_piv] at hi
        by_cases h1 : j = i
        · simp [h1]
        · by_cases h2 : j' = i
          · simp [h2]
          · simp [h1, h2] at hi
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hwt0 : hammingWt (fun k : Fin 4 => G j (rest k) + G j' (rest k)) = 0 := by
      rw [hP0]; simp [hammingWt]
    rw [hwt0] at hG4; omega
  -- Construct bijection σ : Vec 3 ≃ Fin 8 via h8Point : Fin 8 ≃ Vec 3!
  let colMap : Fin 8 → Fin 8 := fun idx =>
    if h : idx.val < 4 then piv ⟨idx.val, h⟩ else rest (z ⟨idx.val - 4, by omega⟩)
  have hcolMap_inj : Function.Injective colMap := by
    intro a b hab
    by_cases ha : a.val < 4 <;> by_cases hb : b.val < 4
    · simp only [colMap, ha, hb, ↓reduceDIte] at hab
      have := hpiv_inj hab; exact Fin.ext (by simpa using congr_arg Fin.val this)
    · simp only [colMap, ha, hb, ↓reduceDIte] at hab
      exact (hrest_not_piv _ _ hab.symm).elim
    · simp only [colMap, ha, hb, ↓reduceDIte] at hab
      exact (hrest_not_piv _ _ hab).elim
    · simp only [colMap, ha, hb, ↓reduceDIte] at hab
      have := hz_inj (hrest_inj hab)
      have hv := congr_arg Fin.val this; dsimp at hv
      exact Fin.ext (by omega)
  let eCol : Fin 8 ≃ Fin 8 := Equiv.ofBijective colMap (Finite.injective_iff_bijective.mp hcolMap_inj)
  let ePt : Fin 8 ≃ Vec 3 := Equiv.ofBijective h8Point h8Point_bijective
  let σ : Vec 3 ≃ Fin 8 := ePt.symm.trans eCol
  refine ⟨L, σ, hLrk, fun j x => ?_⟩
  obtain ⟨idx, rfl⟩ := ePt.surjective x
  have hσ : σ (ePt idx) = colMap idx := by simp [σ, eCol]
  rw [hσ]
  change G j (colMap idx) = rm13Basis j (h8Point idx)
  have hGrest : ∀ a b : Fin 4, G a (rest b) = P a b := fun _ _ => rfl
  fin_cases idx <;> fin_cases j <;>
    simp [colMap, h8Point, rm13Basis, hG_piv, hGrest, hz, hz_inj.eq_iff, zmod2_add_self]

/-- **Self-Duality of `RM(1, 3)` (`H₈^⊥ = H₈`):**
Any function `f : Vec 3 → M` into a `ZMod 2`-module orthogonal to the 4 basis functions of `RM(1, 3)`
is affine on `Vec 3`. -/
lemma orth_H8_affine {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (f : Vec 3 → M)
    (horth : ∀ j : Fin 4, ∑ x : Vec 3, rm13Basis j x • f x = 0) :
    ∀ x : Vec 3, f x = f 0 + x 0 • (f ![1, 0, 0] + f 0) +
      x 1 • (f ![0, 1, 0] + f 0) + x 2 • (f ![0, 0, 1] + f 0) := by
  have h2 : ∀ a : M, a + a = 0 := fun a => by
    calc a + a = (1 : ZMod 2) • a + (1 : ZMod 2) • a := by simp
      _ = ((1 : ZMod 2) + 1) • a := (add_smul 1 1 a).symm
      _ = 0 := by rw [zmod2_add_self, zero_smul]
  have hsum_all : ∑ x : Vec 3, f x = 0 := by
    have htot := congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (horth 0) (horth 1))
      (congr_arg₂ (· + ·) (horth 2) (horth 3))
    simp only [add_zero, ← Finset.sum_add_distrib] at htot
    rw [← htot]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← add_smul, ← add_smul, ← add_smul]
    have h1 : rm13Basis 0 x + rm13Basis 1 x + (rm13Basis 2 x + rm13Basis 3 x) = 1 := by
      simp only [rm13Basis]
      calc 1 + x 0 + x 1 + x 2 + x 0 + (x 1 + x 2)
          = 1 + (x 0 + x 0) + (x 1 + x 1) + (x 2 + x 2) := by ring
        _ = 1 := by simp [zmod2_add_self]
    rw [h1, one_smul]
  -- Expand the 4 sums explicitly over the 8 points of Vec 3 using h8Point_bijective!
  let e := Equiv.ofBijective h8Point h8Point_bijective
  have hexp : ∀ g : Vec 3 → M, ∑ x : Vec 3, g x =
      g ![0,0,0] + g ![1,0,0] + g ![0,1,0] + g ![0,0,1] +
      g ![1,1,1] + g ![0,1,1] + g ![1,0,1] + g ![1,1,0] := by
    intro g
    rw [← Equiv.sum_comp e]
    simp [Fin.sum_univ_eight, e, h8Point, add_assoc]
  have hE0 := hsum_all; rw [hexp] at hE0
  have hE1 := horth 1; rw [hexp] at hE1; simp [rm13Basis] at hE1
  have hE2 := horth 2; rw [hexp] at hE2; simp [rm13Basis] at hE2
  have hE3 := horth 3; rw [hexp] at hE3; simp [rm13Basis] at hE3
  have h000 : (![0, 0, 0] : Vec 3) = 0 := by ext i; fin_cases i <;> rfl
  have hcancel : ∀ a b : M, a + b = 0 → a = b := fun a b hab => by
    calc a = (a + b) + b := by rw [add_assoc, h2, add_zero]
      _ = b := by rw [hab, zero_add]
  have h011 : f ![0, 1, 1] = f 0 + f ![0, 1, 0] + f ![0, 0, 1] := by
    apply hcancel
    have hs := congr_arg₂ (· + ·) hE0 hE1
    rw [add_zero, h000] at hs
    have hrearr :
        f ![0, 1, 1] + (f 0 + f ![0, 1, 0] + f ![0, 0, 1]) =
        (f 0 + f ![1, 0, 0] + f ![0, 1, 0] + f ![0, 0, 1] +
          f ![1, 1, 1] + f ![0, 1, 1] + f ![1, 0, 1] + f ![1, 1, 0]) +
        (f ![1, 0, 0] + f ![1, 1, 1] + f ![1, 0, 1] + f ![1, 1, 0]) := by
      have hh : ∀ a b c d e : M, a + (b + b) + (c + c) + (d + d) + (e + e) = a := by
        intro a b c d e; simp [h2]
      calc f ![0, 1, 1] + (f 0 + f ![0, 1, 0] + f ![0, 0, 1])
          = (f ![0, 1, 1] + (f 0 + f ![0, 1, 0] + f ![0, 0, 1])) +
              (f ![1, 0, 0] + f ![1, 0, 0]) + (f ![1, 1, 1] + f ![1, 1, 1]) +
              (f ![1, 0, 1] + f ![1, 0, 1]) + (f ![1, 1, 0] + f ![1, 1, 0]) := (hh _ _ _ _ _).symm
        _ = _ := by abel
    rw [hrearr, hs]
  have h101 : f ![1, 0, 1] = f 0 + f ![1, 0, 0] + f ![0, 0, 1] := by
    apply hcancel
    have hs := congr_arg₂ (· + ·) hE0 hE2
    rw [add_zero, h000] at hs
    have hrearr :
        f ![1, 0, 1] + (f 0 + f ![1, 0, 0] + f ![0, 0, 1]) =
        (f 0 + f ![1, 0, 0] + f ![0, 1, 0] + f ![0, 0, 1] +
          f ![1, 1, 1] + f ![0, 1, 1] + f ![1, 0, 1] + f ![1, 1, 0]) +
        (f ![0, 1, 0] + f ![1, 1, 1] + f ![0, 1, 1] + f ![1, 1, 0]) := by
      have hh : ∀ a b c d e : M, a + (b + b) + (c + c) + (d + d) + (e + e) = a := by
        intro a b c d e; simp [h2]
      calc f ![1, 0, 1] + (f 0 + f ![1, 0, 0] + f ![0, 0, 1])
          = (f ![1, 0, 1] + (f 0 + f ![1, 0, 0] + f ![0, 0, 1])) +
              (f ![0, 1, 0] + f ![0, 1, 0]) + (f ![1, 1, 1] + f ![1, 1, 1]) +
              (f ![0, 1, 1] + f ![0, 1, 1]) + (f ![1, 1, 0] + f ![1, 1, 0]) := (hh _ _ _ _ _).symm
        _ = _ := by abel
    rw [hrearr, hs]
  have h110 : f ![1, 1, 0] = f 0 + f ![1, 0, 0] + f ![0, 1, 0] := by
    apply hcancel
    have hs := congr_arg₂ (· + ·) hE0 hE3
    rw [add_zero, h000] at hs
    have hrearr :
        f ![1, 1, 0] + (f 0 + f ![1, 0, 0] + f ![0, 1, 0]) =
        (f 0 + f ![1, 0, 0] + f ![0, 1, 0] + f ![0, 0, 1] +
          f ![1, 1, 1] + f ![0, 1, 1] + f ![1, 0, 1] + f ![1, 1, 0]) +
        (f ![0, 0, 1] + f ![1, 1, 1] + f ![0, 1, 1] + f ![1, 0, 1]) := by
      have hh : ∀ a b c d e : M, a + (b + b) + (c + c) + (d + d) + (e + e) = a := by
        intro a b c d e; simp [h2]
      calc f ![1, 1, 0] + (f 0 + f ![1, 0, 0] + f ![0, 1, 0])
          = (f ![1, 1, 0] + (f 0 + f ![1, 0, 0] + f ![0, 1, 0])) +
              (f ![0, 0, 1] + f ![0, 0, 1]) + (f ![1, 1, 1] + f ![1, 1, 1]) +
              (f ![0, 1, 1] + f ![0, 1, 1]) + (f ![1, 0, 1] + f ![1, 0, 1]) := (hh _ _ _ _ _).symm
        _ = _ := by abel
    rw [hrearr, hs]
  have h111 : f ![1, 1, 1] = f ![1, 0, 0] + f ![0, 1, 0] + f ![0, 0, 1] := by
    apply hcancel
    have hrearr :
        f ![1, 1, 1] + (f ![1, 0, 0] + f ![0, 1, 0] + f ![0, 0, 1]) =
        (f ![1, 0, 0] + f ![1, 1, 1] + f ![1, 0, 1] + f ![1, 1, 0]) := by
      rw [h101, h110]
      have hh : ∀ a b c : M, a + (b + b) + (c + c) = a := by intro a b c; simp [h2]
      calc f ![1, 1, 1] + (f ![1, 0, 0] + f ![0, 1, 0] + f ![0, 0, 1])
          = (f ![1, 1, 1] + (f ![1, 0, 0] + f ![0, 1, 0] + f ![0, 0, 1])) +
              (f 0 + f 0) + (f ![1, 0, 0] + f ![1, 0, 0]) := (hh _ _ _).symm
        _ = _ := by abel
    rw [hrearr, hE1]
  intro x
  obtain ⟨idx, rfl⟩ := e.surjective x
  change f (h8Point idx) = f 0 + (h8Point idx) 0 • (f ![1, 0, 0] + f 0) +
    (h8Point idx) 1 • (f ![0, 1, 0] + f 0) + (h8Point idx) 2 • (f ![0, 0, 1] + f 0)
  fin_cases idx <;> simp [h8Point, h000, h011, h101, h110, h111]
  all_goals
    first
    | (calc f ![1, 0, 0] = f ![1, 0, 0] + (f 0 + f 0) := by rw [h2, add_zero]
        _ = f 0 + (f ![1, 0, 0] + f 0) := by abel)
    | (calc f ![0, 1, 0] = f ![0, 1, 0] + (f 0 + f 0) := by rw [h2, add_zero]
        _ = f 0 + (f ![0, 1, 0] + f 0) := by abel)
    | (calc f ![0, 0, 1] = f ![0, 0, 1] + (f 0 + f 0) := by rw [h2, add_zero]
        _ = f 0 + (f ![0, 0, 1] + f 0) := by abel)
    | (calc f ![1, 0, 0] + f ![0, 1, 0] + f ![0, 0, 1]
          = (f ![1, 0, 0] + f ![0, 1, 0] + f ![0, 0, 1]) + (f 0 + f 0) + (f 0 + f 0) := by simp [h2]
        _ = f 0 + (f ![1, 0, 0] + f 0) + (f ![0, 1, 0] + f 0) + (f ![0, 0, 1] + f 0) := by abel)
    | (calc f 0 + f ![0, 1, 0] + f ![0, 0, 1]
          = (f 0 + f ![0, 1, 0] + f ![0, 0, 1]) + (f 0 + f 0) := by rw [h2, add_zero]
        _ = f 0 + (f ![0, 1, 0] + f 0) + (f ![0, 0, 1] + f 0) := by abel)
    | (calc f 0 + f ![1, 0, 0] + f ![0, 0, 1]
          = (f 0 + f ![1, 0, 0] + f ![0, 0, 1]) + (f 0 + f 0) := by rw [h2, add_zero]
        _ = f 0 + (f ![1, 0, 0] + f 0) + (f ![0, 0, 1] + f 0) := by abel)
    | (calc f 0 + f ![1, 0, 0] + f ![0, 1, 0]
          = (f 0 + f ![1, 0, 0] + f ![0, 1, 0]) + (f 0 + f 0) := by rw [h2, add_zero]
        _ = f 0 + (f ![1, 0, 0] + f 0) + (f ![0, 1, 0] + f 0) := by abel)

/-! ### 2-Way Klein-Quadric Affine Dichotomy on `{pf₄ = 0} ⊂ Alt₄(𝔽₂)` -/

/-- Pfaffian of a `4×4` alternating matrix over `𝔽₂`. -/
def pf4 (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) : ZMod 2 :=
  M 0 1 * M 2 3 + M 0 2 * M 1 3 + M 0 3 * M 1 2

/-- Polarized bilinear Pfaffian form `pf4(M + N) + pf4(M) + pf4(N)`. -/
def pfBilin (M N : Matrix (Fin 4) (Fin 4) (ZMod 2)) : ZMod 2 :=
  M 0 1 * N 2 3 + M 2 3 * N 0 1 + M 0 2 * N 1 3 + M 1 3 * N 0 2 + M 0 3 * N 1 2 + M 1 2 * N 0 3

lemma pf4_wedgeMat (u v : Vec 4) : pf4 (wedgeMat u v) = 0 := by
  unfold pf4 wedgeMat
  have h2 : (2 : ZMod 2) = 0 := rfl
  calc (u 0 * v 1 + v 0 * u 1) * (u 2 * v 3 + v 2 * u 3) +
        (u 0 * v 2 + v 0 * u 2) * (u 1 * v 3 + v 1 * u 3) +
        (u 0 * v 3 + v 0 * u 3) * (u 1 * v 2 + v 1 * u 2)
      = 2 * (u 0 * u 1 * v 2 * v 3 + u 0 * u 2 * v 1 * v 3 + u 0 * u 3 * v 1 * v 2 +
             u 1 * u 2 * v 0 * v 3 + u 1 * u 3 * v 0 * v 2 + u 2 * u 3 * v 0 * v 1) := by ring
    _ = 0 := by rw [h2, zero_mul]

lemma pf4_add (M N : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    pf4 (M + N) = pf4 M + pf4 N + pfBilin M N := by
  simp only [pf4, pfBilin, Matrix.add_apply]; ring

/-- Every subspace of singular `2×2` matrices over `𝔽₂` has either a common nonzero right kernel
or a common nonzero left kernel. -/
lemma singular_2x2_subspace_dichotomy {ι : Type*} (H : Set ι) (f : ι → Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hadd : ∀ x ∈ H, ∀ y ∈ H, ∃ z ∈ H, f z = f x + f y)
    (hsing : ∀ x ∈ H, f x 0 0 * f x 1 1 + f x 0 1 * f x 1 0 = 0) :
    (∃ γ δ : ZMod 2, (γ ≠ 0 ∨ δ ≠ 0) ∧ ∀ x ∈ H,
        f x 0 0 * γ + f x 0 1 * δ = 0 ∧ f x 1 0 * γ + f x 1 1 * δ = 0) ∨
    (∃ α β : ZMod 2, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ x ∈ H,
        α * f x 0 0 + β * f x 1 0 = 0 ∧ α * f x 0 1 + β * f x 1 1 = 0) := by
  by_cases hall0 : ∀ x ∈ H, f x = 0
  · left; exact ⟨1, 0, Or.inl one_ne_zero, fun x hx => by simp [hall0 x hx]⟩
  · push Not at hall0
    rcases hall0 with ⟨x₀, hx₀, hfx₀⟩
    -- Rank-1 2×2 matrix f x₀ has unique nonzero left kernel (α, β) and right kernel (γ, δ) with f x₀ = (β,α)ᵀ(δ,γ)!
    have hrank1 : ∃ α β γ δ : ZMod 2, (α ≠ 0 ∨ β ≠ 0) ∧ (γ ≠ 0 ∨ δ ≠ 0) ∧
        f x₀ 0 0 = β * δ ∧ f x₀ 0 1 = β * γ ∧ f x₀ 1 0 = α * δ ∧ f x₀ 1 1 = α * γ := by
      have hdet := hsing x₀ hx₀
      have hne : f x₀ 0 0 ≠ 0 ∨ f x₀ 0 1 ≠ 0 ∨ f x₀ 1 0 ≠ 0 ∨ f x₀ 1 1 ≠ 0 := by
        by_contra h; push Not at h; apply hfx₀
        ext i j; fin_cases i <;> fin_cases j <;> simp [h]
      rcases zmod2_eq_zero_or_one (f x₀ 0 0) with h00 | h00
      · rcases zmod2_eq_zero_or_one (f x₀ 0 1) with h01 | h01
        · rcases zmod2_eq_zero_or_one (f x₀ 1 0) with h10 | h10
          · rcases zmod2_eq_zero_or_one (f x₀ 1 1) with h11 | h11
            · simp [h00, h01, h10, h11] at hne
            · exact ⟨1, 0, 1, 0, Or.inl one_ne_zero, Or.inl one_ne_zero, by simp [h00], by simp [h01], by simp [h10], by simp [h11]⟩
          · exact ⟨1, 0, f x₀ 1 1, 1, Or.inl one_ne_zero, Or.inr one_ne_zero, by simp [h00], by simp [h01], by simp [h10], by simp⟩
        · have h10 : f x₀ 1 0 = 0 := by simpa [h00, h01] using hdet
          exact ⟨f x₀ 1 1, 1, 1, 0, Or.inr one_ne_zero, Or.inl one_ne_zero, by simp [h00], by simp [h01], by simp [h10], by simp⟩
      · have h11 : f x₀ 1 1 = f x₀ 1 0 * f x₀ 0 1 := by
          have hd : f x₀ 1 1 + f x₀ 0 1 * f x₀ 1 0 = 0 := by simpa [h00] using hdet
          calc f x₀ 1 1 = (f x₀ 1 1 + f x₀ 0 1 * f x₀ 1 0) + f x₀ 0 1 * f x₀ 1 0 := by
                  rw [add_assoc, zmod2_add_self, add_zero]
            _ = f x₀ 1 0 * f x₀ 0 1 := by rw [hd, zero_add, mul_comm]
        exact ⟨f x₀ 1 0, 1, f x₀ 0 1, 1, Or.inr one_ne_zero, Or.inr one_ne_zero, by simp [h00], by simp, by simp, h11⟩
    rcases hrank1 with ⟨α, β, γ, δ, hαβ, hγδ, h00, h01, h10, h11⟩
    by_cases hright : ∀ x ∈ H, f x 0 0 * γ + f x 0 1 * δ = 0 ∧ f x 1 0 * γ + f x 1 1 * δ = 0
    · left; exact ⟨γ, δ, hγδ, hright⟩
    · right
      push Not at hright
      rcases hright with ⟨x₁, hx₁, hfx₁⟩
      -- Fundamental bilinear determinant identity for M + f x₀:
      have hbil : ∀ x ∈ H, α * (f x 0 0 * γ + f x 0 1 * δ) + β * (f x 1 0 * γ + f x 1 1 * δ) = 0 := by
        intro x hx
        rcases hadd x hx x₀ hx₀ with ⟨z, hz, hfz⟩
        have hdz := hsing z hz
        rw [hfz] at hdz
        simp only [Matrix.add_apply, h00, h01, h10, h11] at hdz
        have hdx := hsing x hx
        have h2 : (2 : ZMod 2) = 0 := rfl
        have heq : (f x 0 0 + β * δ) * (f x 1 1 + α * γ) + (f x 0 1 + β * γ) * (f x 1 0 + α * δ) =
            (f x 0 0 * f x 1 1 + f x 0 1 * f x 1 0) +
            (α * (f x 0 0 * γ + f x 0 1 * δ) + β * (f x 1 0 * γ + f x 1 1 * δ)) +
            2 * (α * β * γ * δ) := by ring
        rw [heq, hdx, h2, zero_mul, add_zero, zero_add] at hdz
        exact hdz
      -- Any singular 2×2 matrix M with M(γ,δ) ≠ 0 and (α,β)·(M(γ,δ)) = 0 satisfies (α,β)M = 0!
      have hkill : ∀ x ∈ H, ¬ (f x 0 0 * γ + f x 0 1 * δ = 0 ∧ f x 1 0 * γ + f x 1 1 * δ = 0) →
          α * f x 0 0 + β * f x 1 0 = 0 ∧ α * f x 0 1 + β * f x 1 1 = 0 := by
        intro x hx hne
        have hdet := hsing x hx
        have hb := hbil x hx
        have hdec : ∀ α β γ δ m00 m01 m10 m11 : ZMod 2,
            (α ≠ 0 ∨ β ≠ 0) → (γ ≠ 0 ∨ δ ≠ 0) →
            m00 * m11 + m01 * m10 = 0 →
            α * (m00 * γ + m01 * δ) + β * (m10 * γ + m11 * δ) = 0 →
            ¬ (m00 * γ + m01 * δ = 0 ∧ m10 * γ + m11 * δ = 0) →
            α * m00 + β * m10 = 0 ∧ α * m01 + β * m11 = 0 := by decide
        exact hdec α β γ δ (f x 0 0) (f x 0 1) (f x 1 0) (f x 1 1) hαβ hγδ hdet hb hne
      have hfx₁' : ¬ (f x₁ 0 0 * γ + f x₁ 0 1 * δ = 0 ∧ f x₁ 1 0 * γ + f x₁ 1 1 * δ = 0) :=
        fun ⟨h1, h2⟩ => hfx₁ h1 h2
      have hx₁_left := hkill x₁ hx₁ hfx₁'
      refine ⟨α, β, hαβ, fun x hx => ?_⟩
      by_cases hxr : f x 0 0 * γ + f x 0 1 * δ = 0 ∧ f x 1 0 * γ + f x 1 1 * δ = 0
      · rcases hadd x hx x₁ hx₁ with ⟨z, hz, hfz⟩
        have hzr : ¬ (f z 0 0 * γ + f z 0 1 * δ = 0 ∧ f z 1 0 * γ + f z 1 1 * δ = 0) := by
          rw [hfz]; simp only [Matrix.add_apply, add_mul]
          intro ⟨h1, h2⟩
          apply hfx₁'
          constructor
          · have : (f x 0 0 * γ + f x 0 1 * δ) + (f x₁ 0 0 * γ + f x₁ 0 1 * δ) = 0 := by
              calc _ = f x 0 0 * γ + f x₁ 0 0 * γ + (f x 0 1 * δ + f x₁ 0 1 * δ) := by ring
                _ = 0 := h1
            rw [hxr.1, zero_add] at this; exact this
          · have : (f x 1 0 * γ + f x 1 1 * δ) + (f x₁ 1 0 * γ + f x₁ 1 1 * δ) = 0 := by
              calc _ = f x 1 0 * γ + f x₁ 1 0 * γ + (f x 1 1 * δ + f x₁ 1 1 * δ) := by ring
                _ = 0 := h2
            rw [hxr.2, zero_add] at this; exact this
        have hz_left := hkill z hz hzr
        rw [hfz] at hz_left
        simp only [Matrix.add_apply, mul_add] at hz_left
        constructor
        · have : (α * f x 0 0 + β * f x 1 0) + (α * f x₁ 0 0 + β * f x₁ 1 0) = 0 := by
            calc _ = α * f x 0 0 + α * f x₁ 0 0 + (β * f x 1 0 + β * f x₁ 1 0) := by ring
              _ = 0 := hz_left.1
          rw [hx₁_left.1, add_zero] at this; exact this
        · have : (α * f x 0 1 + β * f x 1 1) + (α * f x₁ 0 1 + β * f x₁ 1 1) = 0 := by
            calc _ = α * f x 0 1 + α * f x₁ 0 1 + (β * f x 1 1 + β * f x₁ 1 1) := by ring
              _ = 0 := hz_left.2
          rw [hx₁_left.2, add_zero] at this; exact this
      · exact hkill x hx hxr

/-- Affine map predicate on `Vec 3`. -/
def IsAffineVec3 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (A : Vec 3 → M) : Prop :=
  ∀ x : Vec 3, A x = A 0 + x 0 • (A ![1, 0, 0] + A 0) +
    x 1 • (A ![0, 1, 0] + A 0) + x 2 • (A ![0, 0, 1] + A 0)

lemma isAffineVec3_add_sub {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {A : Vec 3 → M}
    (hA : IsAffineVec3 A) (x y : Vec 3) :
    A (x + y) = A x + A y + A 0 := by
  have h2 : ∀ a : M, a + a = 0 := fun a => by
    calc a + a = (1 : ZMod 2) • a + (1 : ZMod 2) • a := by simp
      _ = ((1 : ZMod 2) + 1) • a := (add_smul 1 1 a).symm
      _ = 0 := by rw [zmod2_add_self, zero_smul]
  rw [hA (x + y), hA x, hA y]
  simp only [Pi.add_apply, add_smul]
  set c0 := A 0
  set d0 := A ![1, 0, 0] + A 0
  set d1 := A ![0, 1, 0] + A 0
  set d2 := A ![0, 0, 1] + A 0
  calc c0 + (x 0 • d0 + y 0 • d0) + (x 1 • d1 + y 1 • d1) + (x 2 • d2 + y 2 • d2)
      = (c0 + (x 0 • d0 + y 0 • d0) + (x 1 • d1 + y 1 • d1) + (x 2 • d2 + y 2 • d2)) + (c0 + c0) := by
          rw [h2, add_zero]
    _ = _ := by abel

/-- **2-Way Klein-Quadric Affine Dichotomy (`{pf₄ = 0} ⊂ Alt₄(𝔽₂)`):**
For ANY nonzero affine map `A : Vec 3 → Alt₄(𝔽₂)` whose values are all rank-`≤ 2` wedges `wedgeMat (u x) (v x)`,
EITHER:
1. *(Type-II plane)* There exists a non-constant affine 2-plane `L x = c₀ + ℓ ⬝ᵥ x` (`ℓ ≠ 0`) and a
   nonzero vector `w₀ : Vec 4` such that on ALL 4 points `x` with `L x = 1`, `A x ≠ 0` and `(A x).mulVec w₀ = 0`; OR
2. *(Full-Rank Type I)* `A` is injective on `Vec 3`, has a unique zero `zA : Vec 3`, and there exists a
   fixed nonzero vector `u* : Vec 4` and an affine map `w : Vec 3 → Vec 4` such that `∀ x, A x = wedgeMat u* (w x)`. -/
theorem klein_quadric_dichotomy (A : Vec 3 → Matrix (Fin 4) (Fin 4) (ZMod 2))
    (haff : IsAffineVec3 A)
    (hwedge : ∀ x : Vec 3, ∃ u v : Vec 4, A x = wedgeMat u v)
    (hne : ∃ x₀ : Vec 3, A x₀ ≠ 0) :
    (∃ (c₀ : ZMod 2) (ℓ : Vec 3) (w₀ : Vec 4), ℓ ≠ 0 ∧ w₀ ≠ 0 ∧
      ∀ x : Vec 3, c₀ + dotProduct ℓ x = 1 → A x ≠ 0 ∧ (A x).mulVec w₀ = 0) ∨
    (∃ (uStar : Vec 4) (zA : Vec 3) (w : Vec 3 → Vec 4),
      uStar ≠ 0 ∧ IsAffineVec3 w ∧ A zA = 0 ∧ Function.Injective A ∧
      ∀ x : Vec 3, A x = wedgeMat uStar (w x)) := by
  rcases hne with ⟨x₀, hx₀⟩
  rcases hwedge x₀ with ⟨u₀, v₀, hAx₀⟩
  have hu₀ : u₀ ≠ 0 := by intro h; apply hx₀; rw [hAx₀, h]; ext i j; simp [wedgeMat]
  have hv₀ : v₀ ≠ 0 := by intro h; apply hx₀; rw [hAx₀, h]; ext i j; simp [wedgeMat]
  have huv₀ : u₀ ≠ v₀ := by
    intro h; apply hx₀; rw [hAx₀, h]; ext i j; simp [wedgeMat, zmod2_add_self]
  rcases exists_invMat_map_two (n := 4) (by omega) u₀ v₀ hu₀ hv₀ huv₀ with ⟨P, hPrk, hPu, hPv⟩
  rcases exists_inv_of_rank_eq_full P hPrk with ⟨Pinv, hPinv_rk, hPinvP, hPPinv⟩
  -- Normalize to A' x = P * A (x + x₀) * Pᵀ so A' 0 = wedgeMat e₀ e₁!
  let A' : Vec 3 → Matrix (Fin 4) (Fin 4) (ZMod 2) := fun x => P * A (x + x₀) * Pᵀ
  have hA'_0 : A' 0 = wedgeMat (Pi.single 0 1) (Pi.single 1 1) := by
    have hPu' : P.mulVec u₀ = Pi.single 0 1 := hPu
    have hPv' : P.mulVec v₀ = Pi.single 1 1 := hPv
    simp only [A', zero_add, hAx₀, mul_wedgeMat_mul_transpose, hPu', hPv']
  have hA'_wedge : ∀ x : Vec 3, ∃ u v : Vec 4, A' x = wedgeMat u v := fun x => by
    rcases hwedge (x + x₀) with ⟨u, v, huv⟩
    exact ⟨P.mulVec u, P.mulVec v, by simp only [A', huv, mul_wedgeMat_mul_transpose]⟩
  have hA'_pf : ∀ x : Vec 3, pf4 (A' x) = 0 := fun x => by
    rcases hA'_wedge x with ⟨u, v, huv⟩; rw [huv]; exact pf4_wedgeMat u v
  have hA'_aff : IsAffineVec3 A' := by
    have hshift : ∀ x y : Vec 3, A' (x + y) = A' x + A' y + A' 0 := fun x y => by
      have hs1 := isAffineVec3_add_sub haff (x + y) x₀
      have hs2 := isAffineVec3_add_sub haff x y
      have hs3 := isAffineVec3_add_sub haff x x₀
      have hs4 := isAffineVec3_add_sub haff y x₀
      have hAxy : A (x + y + x₀) = A (x + x₀) + A (y + x₀) + A x₀ := by
        have h2 : ∀ M : Matrix (Fin 4) (Fin 4) (ZMod 2), M + M = 0 := fun M => by
          ext i j; exact zmod2_add_self _
        rw [hs1]
        calc A (x + y) + A x₀ + A 0
            = (A x + A y + A 0) + A x₀ + A 0 := by rw [hs2]
          _ = (A x + A y + A 0 + A x₀ + A 0) + (A x₀ + A x₀) := by simp [h2]
          _ = (A x + A x₀ + A 0) + (A y + A x₀ + A 0) + A x₀ := by abel
          _ = A (x + x₀) + A (y + x₀) + A x₀ := by rw [hs3, hs4]
      simp only [A', hAxy, zero_add, Matrix.mul_add, Matrix.add_mul]
    intro x
    have hx : x = x 0 • ![1, 0, 0] + x 1 • ![0, 1, 0] + x 2 • ![0, 0, 1] := by
      ext i; fin_cases i <;> simp
    have hmul : ∀ (c : ZMod 2) (v : Vec 3), A' (c • v) = A' 0 + c • (A' v + A' 0) := by
      intro c v
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · simp only [one_smul]
        have h2 : ∀ M : Matrix (Fin 4) (Fin 4) (ZMod 2), M + M = 0 := fun M => by
          ext i j; exact zmod2_add_self _
        calc A' v = A' v + (A' 0 + A' 0) := by rw [h2, add_zero]
          _ = A' 0 + (A' v + A' 0) := by abel
    conv_lhs => rw [hx]
    rw [hshift, hshift, hmul, hmul, hmul]
    have h2 : ∀ M : Matrix (Fin 4) (Fin 4) (ZMod 2), M + M = 0 := fun M => by
      ext i j; exact zmod2_add_self _
    set a0 := A' 0
    set d0 := x 0 • (A' ![1, 0, 0] + A' 0)
    set d1 := x 1 • (A' ![0, 1, 0] + A' 0)
    set d2 := x 2 • (A' ![0, 0, 1] + A' 0)
    calc a0 + d0 + (a0 + d1) + a0 + (a0 + d2) + a0
        = (a0 + d0 + d1 + d2) + (a0 + a0) + (a0 + a0) := by abel
      _ = a0 + d0 + d1 + d2 := by simp [h2]
  -- Helper lifting Type-II plane from A' back to A!
  have hlift_II : (∃ (c₀ : ZMod 2) (ℓ : Vec 3) (w₀ : Vec 4), ℓ ≠ 0 ∧ w₀ ≠ 0 ∧
      ∀ x : Vec 3, c₀ + dotProduct ℓ x = 1 → A' x ≠ 0 ∧ (A' x).mulVec w₀ = 0) →
      (∃ (c₀ : ZMod 2) (ℓ : Vec 3) (w₀ : Vec 4), ℓ ≠ 0 ∧ w₀ ≠ 0 ∧
      ∀ x : Vec 3, c₀ + dotProduct ℓ x = 1 → A x ≠ 0 ∧ (A x).mulVec w₀ = 0) := by
    rintro ⟨c₀, ℓ, w₀, hℓ, hw₀, hpl⟩
    refine ⟨c₀ + dotProduct ℓ x₀, ℓ, Pᵀ.mulVec w₀, hℓ, ?_, fun x hx => ?_⟩
    · intro h0; exact hw₀ ((rank_eq_full_iff_vecMul_inj P).mp hPrk w₀ h0)
    · have hx' : c₀ + dotProduct ℓ (x + x₀) = 1 := by
        rw [dotProduct_add]
        calc c₀ + (dotProduct ℓ x + dotProduct ℓ x₀)
            = c₀ + dotProduct ℓ x₀ + dotProduct ℓ x := by ring
          _ = 1 := hx
      rcases hpl (x + x₀) hx' with ⟨hne', hmul'⟩
      have hxEq : x + x₀ + x₀ = x := by rw [add_assoc, vec_add_self, add_zero]
      simp only [A', hxEq] at hne' hmul'
      constructor
      · intro h0; apply hne'; rw [h0, Matrix.mul_zero, Matrix.zero_mul]
      · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec] at hmul'
        have h1 := (rank_eq_full_iff_mulVec_inj P).mp hPrk _ hmul'
        rw [← Matrix.mulVec_mulVec] at h1
        exact h1
  -- Linear part D x = A' x + A' 0
  let D : Vec 3 → Matrix (Fin 4) (Fin 4) (ZMod 2) := fun x => A' x + A' 0
  have hD_add : ∀ x y : Vec 3, D (x + y) = D x + D y := fun x y => by
    simp only [D, isAffineVec3_add_sub hA'_aff x y]
    have h2 : ∀ M : Matrix (Fin 4) (Fin 4) (ZMod 2), M + M = 0 := fun M => by
      ext i j; exact zmod2_add_self _
    calc A' x + A' y + A' 0 + A' 0 = A' x + A' y + (A' 0 + A' 0) := by abel
      _ = A' x + A' y := by rw [h2, add_zero]
      _ = (A' x + A' y) + (A' 0 + A' 0) := by rw [h2, add_zero]
      _ = A' x + A' 0 + (A' y + A' 0) := by abel
  have hD_zero : D 0 = 0 := by ext i j; simp [D, zmod2_add_self]
  have hD_smul : ∀ (c : ZMod 2) (x : Vec 3), D (c • x) = c • D x := fun c x => by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp [hD_zero]
    · simp
  have hD_sym : ∀ x : Vec 3, (D x)ᵀ = D x := fun x => by
    rcases hA'_wedge x with ⟨u, v, huv⟩
    simp only [D, huv, hA'_0, Matrix.transpose_add]
    congr 1 <;> (ext i j; simp [wedgeMat, add_comm, mul_comm])
  have hD_diag : ∀ (x : Vec 3) (i : Fin 4), D x i i = 0 := fun x i => by
    rcases hA'_wedge x with ⟨u, v, huv⟩
    simp only [D, huv, hA'_0, Matrix.add_apply, wedgeMat]
    rw [mul_comm (v i) (u i), mul_comm ((Pi.single 1 (1 : ZMod 2) : Vec 4) i)]
    simp [zmod2_add_self]
  have hA'_eq : ∀ x : Vec 3, A' x = A' 0 + D x := fun x => by
    ext i j; simp only [D, Matrix.add_apply]
    calc A' x i j = A' 0 i j + A' 0 i j + A' x i j := by rw [zmod2_add_self, zero_add]
      _ = A' 0 i j + (A' x i j + A' 0 i j) := by ring
  have hpf_D : ∀ x : Vec 3, pf4 (D x) = D x 2 3 := fun x => by
    have h0 := hA'_pf x
    rw [hA'_eq x, pf4_add, hA'_0, pf4_wedgeMat, zero_add] at h0
    have hbil0 : pfBilin (wedgeMat (Pi.single 0 1) (Pi.single 1 1)) (D x) = D x 2 3 := by
      simp [pfBilin, wedgeMat]
    rw [hbil0] at h0
    calc pf4 (D x) = (pf4 (D x) + D x 2 3) + D x 2 3 := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = D x 2 3 := by rw [h0, zero_add]
  have hpfBilin_D : ∀ x y : Vec 3, pfBilin (D x) (D y) = 0 := fun x y => by
    have h1 := hpf_D (x + y)
    rw [hD_add x y, pf4_add, hpf_D x, hpf_D y, Matrix.add_apply] at h1
    calc pfBilin (D x) (D y)
        = (D x 2 3 + D y 2 3 + pfBilin (D x) (D y)) + (D x 2 3 + D y 2 3) := by
            have : ∀ a b : ZMod 2, a + b + a = b := fun a b => by
              calc a + b + a = (a + a) + b := by ring
                _ = b := by rw [zmod2_add_self, zero_add]
            exact (this _ _).symm
      _ = 0 := by rw [h1, zmod2_add_self]
  let B2 : Vec 3 → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    fun x i j => D x ⟨i.val, by omega⟩ ⟨j.val + 2, by omega⟩
  -- Split into Branch 1 (∃ y₁, D y₁ 2 3 = 1) vs Branch 2 (∀ x, D x 2 3 = 0)!
  by_cases hy1 : ∃ y₁ : Vec 3, D y₁ 2 3 = 1
  · left; apply hlift_II
    rcases hy1 with ⟨y₁, hy₁⟩
    -- In Branch 1, A' x is NEVER 0!
    have hA'_ne0 : ∀ x : Vec 3, A' x ≠ 0 := by
      intro x h0
      have hDx : D x = A' 0 := by simp [D, h0]
      have hpb := hpfBilin_D x y₁
      rw [hDx, hA'_0] at hpb
      have hval : pfBilin (wedgeMat (Pi.single 0 1) (Pi.single 1 1)) (D y₁) = D y₁ 2 3 := by
        simp [pfBilin, wedgeMat]
      rw [hval, hy₁] at hpb
      exact one_ne_zero hpb
    -- Linear functional ℓ x = D x 2 3 is nonzero (since ℓ y₁ = 1)!
    let ℓ : Vec 3 := fun k => D (Pi.single k 1) 2 3
    have hℓ_eq : ∀ x : Vec 3, dotProduct ℓ x = D x 2 3 := by
      intro x
      have hx : x = ∑ k : Fin 3, x k • Pi.single k 1 := by
        ext i; simp [Pi.single_apply]
      conv_rhs => rw [hx]
      have hDsum : D (∑ k : Fin 3, x k • Pi.single k 1) = ∑ k : Fin 3, x k • D (Pi.single k 1) := by
        simp [Fin.sum_univ_three, hD_add, hD_smul]
      rw [hDsum]
      simp [dotProduct, ℓ, Fin.sum_univ_three, mul_comm]
    have hℓ_ne : ℓ ≠ 0 := by
      intro h0; have := hℓ_eq y₁; rw [h0, zero_dotProduct, hy₁] at this; exact zero_ne_one this
    let H₀ : Set (Vec 3) := {z | D z 2 3 = 0}
    have hH₀_add : ∀ x ∈ H₀, ∀ y ∈ H₀, ∃ z ∈ H₀, B2 z = B2 x + B2 y := by
      intro x hx y hy
      have hx' : D x 2 3 = 0 := hx
      have hy' : D y 2 3 = 0 := hy
      refine ⟨x + y, ?_, ?_⟩
      · change D (x + y) 2 3 = 0; rw [hD_add, Matrix.add_apply, hx', hy', add_zero]
      · ext i j; change D (x + y) _ _ = D x _ _ + D y _ _; rw [hD_add, Matrix.add_apply]
    have hH₀_sing : ∀ z ∈ H₀, B2 z 0 0 * B2 z 1 1 + B2 z 0 1 * B2 z 1 0 = 0 := by
      intro z hz
      have hz' : D z 2 3 = 0 := hz
      have hpf := hpf_D z
      simp only [pf4, hz', mul_zero, zero_add] at hpf
      exact hpf
    rcases singular_2x2_subspace_dichotomy H₀ B2 hH₀_add hH₀_sing with
      ⟨γ, δ, hγδ, hcol⟩ | ⟨α, β, hαβ, hrow⟩
    · -- Subcase 1a: Type-II plane H₀ = {1 + ℓ ⬝ᵥ x = 1} with w₀ = ![0, 0, γ, δ]!
      refine ⟨1, ℓ, ![0, 0, γ, δ], hℓ_ne, ?_, fun z hz => ?_⟩
      · intro h0
        rcases hγδ with hγ | hδ
        · exact hγ (by simpa using congr_fun h0 2)
        · exact hδ (by simpa using congr_fun h0 3)
      · have hz0 : z ∈ H₀ := by
          change D z 2 3 = 0; rw [← hℓ_eq z]
          rcases zmod2_eq_zero_or_one (dotProduct ℓ z) with h0 | h1
          · exact h0
          · rw [h1, zmod2_add_self] at hz; exact (zero_ne_one hz).elim
        have hz0' : D z 2 3 = 0 := hz0
        refine ⟨hA'_ne0 z, ?_⟩
        rcases hcol z hz0 with ⟨hc0, hc1⟩
        have hDz32 : D z 3 2 = 0 := by
          have := congr_fun (congr_fun (hD_sym z) 2) 3; simpa [Matrix.transpose_apply, hz0'] using this
        ext i; fin_cases i
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hA'_eq z, hA'_0, wedgeMat,
            Pi.single_apply, B2] using hc0
        · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hA'_eq z, hA'_0, wedgeMat,
            Pi.single_apply, B2] using hc1
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hA'_eq z, hA'_0, wedgeMat,
            Pi.single_apply, hD_diag z 2, hz0']
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hA'_eq z, hA'_0, wedgeMat,
            Pi.single_apply, hD_diag z 3, hDz32]
    · -- Subcase 1b: Type-II plane H₁ = {0 + ℓ ⬝ᵥ x = 1} with explicit w₀!
      let w₀ : Vec 4 := ![α, β, α * A' y₁ 0 3 + β * A' y₁ 1 3, α * A' y₁ 0 2 + β * A' y₁ 1 2]
      refine ⟨0, ℓ, w₀, hℓ_ne, ?_, fun x hx => ?_⟩
      · intro h0
        rcases hαβ with hα | hβ
        · exact hα (by simpa [w₀] using congr_fun h0 0)
        · exact hβ (by simpa [w₀] using congr_fun h0 1)
      · refine ⟨hA'_ne0 x, ?_⟩
        let z := x + y₁
        have hx1 : dotProduct ℓ x = 1 := by simpa using hx
        have hz0 : z ∈ H₀ := by
          change D (x + y₁) 2 3 = 0
          rw [hD_add, Matrix.add_apply, ← hℓ_eq x, hx1, hy₁, zmod2_add_self]
        have hz0' : D z 2 3 = 0 := hz0
        have hx_eq : A' x = A' y₁ + D z := by
          rw [hA'_eq x, hA'_eq y₁, show z = x + y₁ from rfl, hD_add]
          have h2 : ∀ M : Matrix (Fin 4) (Fin 4) (ZMod 2), M + M = 0 := fun M => by
            ext i j; exact zmod2_add_self _
          calc A' 0 + D x = A' 0 + D x + (D y₁ + D y₁) := by rw [h2, add_zero]
            _ = A' 0 + D y₁ + (D x + D y₁) := by abel
        -- Check (A' y₁).mulVec w₀ = 0 and (D z).mulVec w₀ = 0!
        have hAy1_23 : A' y₁ 2 3 = 1 := by
          simp [hA'_eq y₁, hA'_0, wedgeMat, hy₁]
        have hAy1_sym : (A' y₁)ᵀ = A' y₁ := by
          rcases hA'_wedge y₁ with ⟨u, v, huv⟩; rw [huv]; ext i j; simp [wedgeMat, add_comm, mul_comm]
        have hAy1_diag : ∀ i : Fin 4, A' y₁ i i = 0 := fun i => by
          rcases hA'_wedge y₁ with ⟨u, v, huv⟩; rw [huv]; simp [wedgeMat, mul_comm, zmod2_add_self]
        have hAy1_pf : A' y₁ 0 1 + A' y₁ 0 2 * A' y₁ 1 3 + A' y₁ 0 3 * A' y₁ 1 2 = 0 := by
          have := hA'_pf y₁; simp only [pf4, hAy1_23, mul_one] at this; exact this
        have hAy1_mul : (A' y₁).mulVec w₀ = 0 := by
          have hs10 : A' y₁ 1 0 = A' y₁ 0 1 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hAy1_sym 0) 1
          have hs20 : A' y₁ 2 0 = A' y₁ 0 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hAy1_sym 0) 2
          have hs21 : A' y₁ 2 1 = A' y₁ 1 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hAy1_sym 1) 2
          have hs30 : A' y₁ 3 0 = A' y₁ 0 3 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hAy1_sym 0) 3
          have hs31 : A' y₁ 3 1 = A' y₁ 1 3 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hAy1_sym 1) 3
          have hs32 : A' y₁ 3 2 = 1 := by
            have := congr_fun (congr_fun hAy1_sym 2) 3; simpa [Matrix.transpose_apply, hAy1_23] using this
          set m01 := A' y₁ 0 1
          set m02 := A' y₁ 0 2
          set m03 := A' y₁ 0 3
          set m12 := A' y₁ 1 2
          set m13 := A' y₁ 1 3
          have hw0 : w₀ 0 = α := rfl
          have hw1 : w₀ 1 = β := rfl
          have hw2 : w₀ 2 = α * m03 + β * m13 := rfl
          have hw3 : w₀ 3 = α * m02 + β * m12 := rfl
          have h2 : (2 : ZMod 2) = 0 := rfl
          ext i; fin_cases i
          · dsimp only; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
            change A' y₁ 0 0 * w₀ 0 + m01 * w₀ 1 + m02 * w₀ 2 + m03 * w₀ 3 = 0
            rw [hAy1_diag 0, hw1, hw2, hw3, zero_mul, zero_add]
            calc m01 * β + m02 * (α * m03 + β * m13) + m03 * (α * m02 + β * m12)
                = β * (m01 + m02 * m13 + m03 * m12) + 2 * (α * m02 * m03) := by ring
              _ = 0 := by rw [hAy1_pf, h2]; ring
          · dsimp only; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
            change A' y₁ 1 0 * w₀ 0 + A' y₁ 1 1 * w₀ 1 + m12 * w₀ 2 + m13 * w₀ 3 = 0
            rw [hs10, hAy1_diag 1, hw0, hw2, hw3, zero_mul, add_zero]
            calc m01 * α + m12 * (α * m03 + β * m13) + m13 * (α * m02 + β * m12)
                = α * (m01 + m02 * m13 + m03 * m12) + 2 * (β * m12 * m13) := by ring
              _ = 0 := by rw [hAy1_pf, h2]; ring
          · dsimp only; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
            change A' y₁ 2 0 * w₀ 0 + A' y₁ 2 1 * w₀ 1 + A' y₁ 2 2 * w₀ 2 + A' y₁ 2 3 * w₀ 3 = 0
            rw [hs20, hs21, hAy1_diag 2, hAy1_23, hw0, hw1, hw3, zero_mul, add_zero, one_mul]
            calc m02 * α + m12 * β + (α * m02 + β * m12) = 2 * (α * m02 + β * m12) := by ring
              _ = 0 := by rw [h2, zero_mul]
          · dsimp only; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
            change A' y₁ 3 0 * w₀ 0 + A' y₁ 3 1 * w₀ 1 + A' y₁ 3 2 * w₀ 2 + A' y₁ 3 3 * w₀ 3 = 0
            rw [hs30, hs31, hs32, hAy1_diag 3, hw0, hw1, hw2, zero_mul, add_zero, one_mul]
            calc m03 * α + m13 * β + (α * m03 + β * m13) = 2 * (α * m03 + β * m13) := by ring
              _ = 0 := by rw [h2, zero_mul]
        have hDz_mul : (D z).mulVec w₀ = 0 := by
          rcases hrow z hz0 with ⟨hr0, hr1⟩
          change α * D z 0 2 + β * D z 1 2 = 0 at hr0
          change α * D z 0 3 + β * D z 1 3 = 0 at hr1
          have hpb := hpfBilin_D y₁ z
          have hD02 : D y₁ 0 2 = A' y₁ 0 2 := by simp [hA'_eq y₁, hA'_0, wedgeMat]
          have hD03 : D y₁ 0 3 = A' y₁ 0 3 := by simp [hA'_eq y₁, hA'_0, wedgeMat]
          have hD12 : D y₁ 1 2 = A' y₁ 1 2 := by simp [hA'_eq y₁, hA'_0, wedgeMat]
          have hD13 : D y₁ 1 3 = A' y₁ 1 3 := by simp [hA'_eq y₁, hA'_0, wedgeMat]
          simp only [pfBilin, hy₁, hz0', mul_zero, zero_add, one_mul, hD02, hD03, hD12, hD13] at hpb
          have hs10 : D z 1 0 = D z 0 1 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hD_sym z) 0) 1
          have hs20 : D z 2 0 = D z 0 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hD_sym z) 0) 2
          have hs21 : D z 2 1 = D z 1 2 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hD_sym z) 1) 2
          have hs30 : D z 3 0 = D z 0 3 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hD_sym z) 0) 3
          have hs31 : D z 3 1 = D z 1 3 := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hD_sym z) 1) 3
          have hs32 : D z 3 2 = 0 := by
            have := congr_fun (congr_fun (hD_sym z) 2) 3; simpa [Matrix.transpose_apply, hz0'] using this
          set m02 := A' y₁ 0 2; set m03 := A' y₁ 0 3; set m12 := A' y₁ 1 2; set m13 := A' y₁ 1 3
          set d01 := D z 0 1; set d02 := D z 0 2; set d03 := D z 0 3; set d12 := D z 1 2; set d13 := D z 1 3
          have hw0 : w₀ 0 = α := rfl
          have hw1 : w₀ 1 = β := rfl
          have hw2 : w₀ 2 = α * m03 + β * m13 := rfl
          have hw3 : w₀ 3 = α * m02 + β * m12 := rfl
          have h2 : (2 : ZMod 2) = 0 := rfl
          ext i; fin_cases i
          · dsimp only; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
            change D z 0 0 * w₀ 0 + d01 * w₀ 1 + d02 * w₀ 2 + d03 * w₀ 3 = 0
            rw [hD_diag z 0, hw1, hw2, hw3, zero_mul, zero_add]
            calc d01 * β + d02 * (α * m03 + β * m13) + d03 * (α * m02 + β * m12)
                = d01 * β + d02 * (α * m03 + β * m13) + d03 * (α * m02 + β * m12) +
                  2 * (β * (m02 * d13 + m03 * d12)) := by rw [h2, zero_mul, add_zero]
              _ = β * (d01 + m02 * d13 + m13 * d02 + m03 * d12 + m12 * d03) +
                  m02 * (α * d03 + β * d13) + m03 * (α * d02 + β * d12) := by ring
              _ = 0 := by rw [hpb, hr1, hr0]; ring
          · dsimp only; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
            change D z 1 0 * w₀ 0 + D z 1 1 * w₀ 1 + d12 * w₀ 2 + d13 * w₀ 3 = 0
            rw [hs10, hD_diag z 1, hw0, hw2, hw3, zero_mul, add_zero]
            calc d01 * α + d12 * (α * m03 + β * m13) + d13 * (α * m02 + β * m12)
                = d01 * α + d12 * (α * m03 + β * m13) + d13 * (α * m02 + β * m12) +
                  2 * (α * (m13 * d02 + m12 * d03)) := by rw [h2, zero_mul, add_zero]
              _ = α * (d01 + m02 * d13 + m13 * d02 + m03 * d12 + m12 * d03) +
                  m13 * (α * d02 + β * d12) + m12 * (α * d03 + β * d13) := by ring
              _ = 0 := by rw [hpb, hr0, hr1]; ring
          · dsimp only; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
            change D z 2 0 * w₀ 0 + D z 2 1 * w₀ 1 + D z 2 2 * w₀ 2 + D z 2 3 * w₀ 3 = 0
            rw [hs20, hs21, hD_diag z 2, hz0', hw0, hw1, zero_mul, zero_mul, add_zero, add_zero]
            calc d02 * α + d12 * β = α * d02 + β * d12 := by ring
              _ = 0 := hr0
          · dsimp only; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
            change D z 3 0 * w₀ 0 + D z 3 1 * w₀ 1 + D z 3 2 * w₀ 2 + D z 3 3 * w₀ 3 = 0
            rw [hs30, hs31, hs32, hD_diag z 3, hw0, hw1, zero_mul, zero_mul, add_zero, add_zero]
            calc d03 * α + d13 * β = α * d03 + β * d13 := by ring
              _ = 0 := hr1
        rw [hx_eq, Matrix.add_mulVec, hAy1_mul, hDz_mul, add_zero]
  · -- Branch 2: ∀ x, D x 2 3 = 0!
    push Not at hy1
    have hD23 : ∀ x : Vec 3, D x 2 3 = 0 := fun x => by
      rcases zmod2_eq_zero_or_one (D x 2 3) with h0 | h1
      · exact h0
      · exact (hy1 x h1).elim
    -- Helper: kernel subspace K_D = {x | D x = 0}, and existence of a plane avoiding Z = {x | A' x = 0}
    -- with `∀ u ∈ K_D, ℓ u = 0`!
    let KD : Submodule (ZMod 2) (Vec 3) :=
      { carrier := {x | D x = 0}
        add_mem' := fun {a b} ha hb => by change D (a + b) = 0; rw [hD_add, ha, hb, add_zero]
        zero_mem' := hD_zero
        smul_mem' := fun c a ha => by change D (c • a) = 0; rw [hD_smul, ha, smul_zero] }
    -- Handle D = 0 trivially first!
    by_cases hD_all0 : ∀ x : Vec 3, D x = 0
    · left; apply hlift_II
      refine ⟨1, ![1, 0, 0], ![0, 0, 1, 0], by decide, by decide, fun x _ => ?_⟩
      have hAx : A' x = wedgeMat (Pi.single 0 1) (Pi.single 1 1) := by
        rw [hA'_eq x, hD_all0 x, add_zero, hA'_0]
      rw [hAx]
      constructor
      · intro h0; have := congr_fun (congr_fun h0 0) 1; simp [wedgeMat] at this
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, wedgeMat, Pi.single_apply]
    · -- Now KD ≠ ⊤!
      have hKD_ne_top : KD ≠ ⊤ := by
        intro htop; apply hD_all0; intro x
        have : x ∈ KD := htop ▸ Submodule.mem_top
        exact this
      have hex_plane : ∃ ℓ : Vec 3, ℓ ≠ 0 ∧ (∀ x : Vec 3, dotProduct ℓ x = 0 → A' x ≠ 0) ∧
          (∀ u ∈ KD, dotProduct ℓ u = 0) := by
        by_cases hZ : ∃ z₀ : Vec 3, A' z₀ = 0
        · rcases hZ with ⟨z₀, hz₀⟩
          have hz₀_not : z₀ ∉ KD := by
            intro hmem
            have h0 : A' 0 = 0 := by rw [← hz₀, hA'_eq z₀, show D z₀ = 0 from hmem, add_zero]
            have h1 : A' 0 0 1 = 1 := by simp [hA'_0, wedgeMat]
            rw [h0] at h1; exact zero_ne_one h1
          rcases exists_sep_functional KD z₀ hz₀_not with ⟨ℓ, hℓz, hℓK⟩
          refine ⟨ℓ, ?_, fun x hx hAx0 => ?_, hℓK⟩
          · intro h0; rw [h0, zero_dotProduct] at hℓz; exact zero_ne_one hℓz
          · have hdiff : x + z₀ ∈ KD := by
              change D (x + z₀) = 0; rw [hD_add, show D x = A' 0 by simp [D, hAx0],
                show D z₀ = A' 0 by simp [D, hz₀]]; ext i j; exact zmod2_add_self _
            have h1 := hℓK (x + z₀) hdiff
            rw [dotProduct_add, hx, hℓz, zero_add] at h1; exact one_ne_zero h1
        · push Not at hZ
          have hlt : Module.finrank (ZMod 2) KD < 3 := by
            by_contra hge
            have hle : Module.finrank (ZMod 2) KD ≤ 3 := by
              have := Submodule.finrank_le KD; rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at this; exact this
            exact hKD_ne_top (Submodule.eq_top_of_finrank_eq (by
              rw [Module.finrank_pi (ZMod 2), Fintype.card_fin]; omega))
          rcases exists_orth_vec_of_finrank_lt KD hlt with ⟨ℓ, hℓne, hℓK⟩
          refine ⟨ℓ, hℓne, fun x _ => hZ x, fun u hu => ?_⟩
          rw [dotProduct_comm]; exact hℓK u hu
      -- Apply 2×2 singular subspace dichotomy to B2 on all of Vec 3!
      have hB2_add : ∀ x ∈ (Set.univ : Set (Vec 3)), ∀ y ∈ (Set.univ : Set (Vec 3)),
          ∃ z ∈ (Set.univ : Set (Vec 3)), B2 z = B2 x + B2 y :=
        fun x _ y _ => ⟨x + y, trivial, by
          ext i j; change D (x + y) _ _ = D x _ _ + D y _ _; rw [hD_add, Matrix.add_apply]⟩
      have hB2_sing : ∀ x ∈ (Set.univ : Set (Vec 3)), B2 x 0 0 * B2 x 1 1 + B2 x 0 1 * B2 x 1 0 = 0 := by
        intro x _; have hpf := hpf_D x; simp only [pf4, hD23 x, mul_zero, zero_add] at hpf; exact hpf
      rcases singular_2x2_subspace_dichotomy Set.univ B2 hB2_add hB2_sing with
        ⟨γ, δ, hγδ, hcol⟩ | ⟨α, β, hαβ, hrow⟩
      · -- Subcase 2a: Type-II plane P = {1 + ℓ ⬝ᵥ x = 1} with w₀ = ![0, 0, γ, δ]!
        left; apply hlift_II
        rcases hex_plane with ⟨ℓ, hℓne, hℓavoid, _⟩
        refine ⟨1, ℓ, ![0, 0, γ, δ], hℓne, ?_, fun x hx => ?_⟩
        · intro h0
          rcases hγδ with hγ | hδ
          · exact hγ (by simpa using congr_fun h0 2)
          · exact hδ (by simpa using congr_fun h0 3)
        · have hx0 : dotProduct ℓ x = 0 := by
            rcases zmod2_eq_zero_or_one (dotProduct ℓ x) with h0 | h1
            · exact h0
            · rw [h1, zmod2_add_self] at hx; exact (zero_ne_one hx).elim
          refine ⟨hℓavoid x hx0, ?_⟩
          rcases hcol x trivial with ⟨hc0, hc1⟩
          have hDz32 : D x 3 2 = 0 := by
            have := congr_fun (congr_fun (hD_sym x) 2) 3; simpa [Matrix.transpose_apply, hD23 x] using this
          ext i; fin_cases i
          · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hA'_eq x, hA'_0, wedgeMat,
              Pi.single_apply, B2] using hc0
          · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hA'_eq x, hA'_0, wedgeMat,
              Pi.single_apply, B2] using hc1
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hA'_eq x, hA'_0, wedgeMat,
              Pi.single_apply, hD_diag x 2, hD23 x]
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hA'_eq x, hA'_0, wedgeMat,
              Pi.single_apply, hD_diag x 3, hDz32]
      · -- Subcase 2b: A' x = wedgeMat uStar' (w' x) for all x!
        let uStar' : Vec 4 := ![β, α, 0, 0]
        have huStar'_ne : uStar' ≠ 0 := by
          intro h0
          rcases hαβ with hα | hβ
          · exact hα (by simpa [uStar'] using congr_fun h0 1)
          · exact hβ (by simpa [uStar'] using congr_fun h0 0)
        let w' : Vec 3 → Vec 4 := fun x =>
          if α = 1 then ![A' x 0 1, 0, A' x 1 2, A' x 1 3]
          else ![0, A' x 0 1, A' x 0 2, A' x 0 3]
        have hw'_aff : IsAffineVec3 w' := by
          intro x
          have hA_ent : ∀ i j : Fin 4, A' x i j =
              A' 0 i j + x 0 * (A' ![1, 0, 0] i j + A' 0 i j) +
              x 1 * (A' ![0, 1, 0] i j + A' 0 i j) + x 2 * (A' ![0, 0, 1] i j + A' 0 i j) := fun i j => by
            have h := congr_fun (congr_fun (hA'_aff x) i) j
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
            exact h
          by_cases hα1 : α = 1 <;>
            (ext k; fin_cases k <;> simp [w', hα1, hA_ent])
        have hA'_eq_w' : ∀ x : Vec 3, A' x = wedgeMat uStar' (w' x) := by
          intro x
          rcases hrow x trivial with ⟨hr0, hr1⟩
          have hA02 : A' x 0 2 = D x 0 2 := by simp [hA'_eq x, hA'_0, wedgeMat]
          have hA03 : A' x 0 3 = D x 0 3 := by simp [hA'_eq x, hA'_0, wedgeMat]
          have hA12 : A' x 1 2 = D x 1 2 := by simp [hA'_eq x, hA'_0, wedgeMat]
          have hA13 : A' x 1 3 = D x 1 3 := by simp [hA'_eq x, hA'_0, wedgeMat]
          have hA23 : A' x 2 3 = 0 := by simp [hA'_eq x, hA'_0, wedgeMat, hD23 x]
          have hA_sym : (A' x)ᵀ = A' x := by
            rcases hA'_wedge x with ⟨u, v, huv⟩; rw [huv]; ext i j; simp [wedgeMat, add_comm, mul_comm]
          have hA_diag : ∀ i : Fin 4, A' x i i = 0 := fun i => by
            rcases hA'_wedge x with ⟨u, v, huv⟩; rw [huv]; simp [wedgeMat, mul_comm, zmod2_add_self]
          change α * D x 0 2 + β * D x 1 2 = 0 at hr0
          change α * D x 0 3 + β * D x 1 3 = 0 at hr1
          rw [← hA02, ← hA12] at hr0
          rw [← hA03, ← hA13] at hr1
          have hsym_eq : ∀ i j : Fin 4, A' x j i = A' x i j := fun i j => by
            simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA_sym i) j
          rcases zmod2_eq_zero_or_one α with rfl | rfl
          · have hβ1 : β = 1 := by
              rcases hαβ with h | h
              · exact (h rfl).elim
              · rcases zmod2_eq_zero_or_one β with h0 | h1
                · exact (h h0).elim
                · exact h1
            subst hβ1
            simp only [zero_mul, one_mul, zero_add] at hr0 hr1
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [wedgeMat, uStar', w', hA_diag, hA23, hr0, hr1, hsym_eq 0 1, hsym_eq 0 2,
                hsym_eq 0 3, hsym_eq 1 2, hsym_eq 1 3, hsym_eq 2 3]
          · simp only [one_mul] at hr0 hr1
            have h02' : A' x 0 2 = β * A' x 1 2 := by
              calc A' x 0 2 = (A' x 0 2 + β * A' x 1 2) + β * A' x 1 2 := by
                      rw [add_assoc, zmod2_add_self, add_zero]
                _ = β * A' x 1 2 := by rw [hr0, zero_add]
            have h03' : A' x 0 3 = β * A' x 1 3 := by
              calc A' x 0 3 = (A' x 0 3 + β * A' x 1 3) + β * A' x 1 3 := by
                      rw [add_assoc, zmod2_add_self, add_zero]
                _ = β * A' x 1 3 := by rw [hr1, zero_add]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [wedgeMat, uStar', w', hA_diag, hA23, h02', h03', hsym_eq 0 1, hsym_eq 0 2,
                hsym_eq 0 3, hsym_eq 1 2, hsym_eq 1 3, hsym_eq 2 3, mul_comm, zmod2_add_self]
        -- Check whether D is injective (KD = ⊥) or has a nonzero kernel vector d ∈ KD!
        by_cases hKD_bot : KD = ⊥
        · -- Full-Rank Type I! Lift back to A!
          right
          have hA'_inj : Function.Injective A' := by
            intro a b hab
            have hDab : D (a + b) = 0 := by
              rw [hD_add]; simp only [D, hab]; ext i j; exact zmod2_add_self _
            have hmem : a + b ∈ KD := hDab
            rw [hKD_bot, Submodule.mem_bot] at hmem
            calc a = (a + b) + b := by rw [add_assoc, vec_add_self, add_zero]
              _ = b := by rw [hmem, zero_add]
          -- Image of A' has size 8 inside the 8-element set `{wedgeMat uStar' v | v ∈ Vec 4}`, so 0 is hit!
          have hex_z' : ∃ z' : Vec 3, A' z' = 0 := by
            -- Map v ↦ wedgeMat uStar' v has kernel {0, uStar'} of size 2, so range has card 8!
            let Simg : Finset (Matrix (Fin 4) (Fin 4) (ZMod 2)) :=
              Finset.univ.image (fun v : Vec 4 => wedgeMat uStar' v)
            have hSimg_card : Simg.card ≤ 8 := by
              -- Every element in Simg has 2 preimages v and v + uStar'!
              have hfiber : ∀ M ∈ Simg, 2 ≤ (Finset.univ.filter fun v : Vec 4 => wedgeMat uStar' v = M).card := by
                intro M hM
                rcases Finset.mem_image.mp hM with ⟨v, _, rfl⟩
                have hne_vu : v ≠ v + uStar' := by
                  intro h; apply huStar'_ne
                  calc uStar' = v + (v + uStar') := by rw [← add_assoc, vec_add_self, zero_add]
                    _ = v + v := by rw [← h]
                    _ = 0 := vec_add_self _
                have heq2 : wedgeMat uStar' (v + uStar') = wedgeMat uStar' v := by
                  ext i j; simp only [wedgeMat, Pi.add_apply, mul_add, add_mul]
                  calc uStar' i * v j + uStar' i * uStar' j + (v i * uStar' j + uStar' i * uStar' j)
                      = (uStar' i * v j + v i * uStar' j) + (uStar' i * uStar' j + uStar' i * uStar' j) := by ring
                    _ = uStar' i * v j + v i * uStar' j := by rw [zmod2_add_self, add_zero]
                have hsub : ({v, v + uStar'} : Finset (Vec 4)) ⊆
                    Finset.univ.filter (fun w : Vec 4 => wedgeMat uStar' w = wedgeMat uStar' v) := by
                  intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl <;> simp [heq2]
                have hle := Finset.card_le_card hsub
                rwa [Finset.card_pair hne_vu] at hle
              have hsum := Finset.card_eq_sum_card_fiberwise (f := fun v : Vec 4 => wedgeMat uStar' v)
                (s := Finset.univ) (t := Simg) (fun v _ => Finset.mem_image_of_mem _ (Finset.mem_univ v))
              have hcard16 : (Finset.univ : Finset (Vec 4)).card = 16 := by
                simp [Fintype.card_pi, ZMod.card]
              have hge : 2 * Simg.card ≤ ∑ M ∈ Simg, (Finset.univ.filter fun v : Vec 4 => wedgeMat uStar' v = M).card := by
                calc 2 * Simg.card = ∑ _M ∈ Simg, 2 := by simp [mul_comm]
                  _ ≤ _ := Finset.sum_le_sum hfiber
              omega
            have hAimg_sub : Finset.univ.image A' ⊆ Simg := by
              intro M hM; rcases Finset.mem_image.mp hM with ⟨x, _, rfl⟩
              rw [hA'_eq_w' x]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            have hAimg_card : (Finset.univ.image A').card = 8 := by
              rw [Finset.card_image_of_injective _ hA'_inj, Finset.card_univ, Fintype.card_pi, ZMod.card]; norm_num
            have hEqImg : Finset.univ.image A' = Simg :=
              Finset.eq_of_subset_of_card_le hAimg_sub (by omega)
            have h0_mem : (0 : Matrix (Fin 4) (Fin 4) (ZMod 2)) ∈ Simg := by
              refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩
              ext i j; simp [wedgeMat]
            rw [← hEqImg] at h0_mem
            rcases Finset.mem_image.mp h0_mem with ⟨z', _, hz'⟩
            exact ⟨z', hz'⟩
          rcases hex_z' with ⟨z', hz'⟩
          -- Pull back via Pinv and translation x ↦ x + x₀!
          let uStar : Vec 4 := Pinv.mulVec uStar'
          let w : Vec 3 → Vec 4 := fun x => Pinv.mulVec (w' (x + x₀))
          have hA_back : ∀ x : Vec 3, A x = Pinv * A' (x + x₀) * Pinvᵀ := fun x => by
            have hxEq : x + x₀ + x₀ = x := by rw [add_assoc, vec_add_self, add_zero]
            simp only [A', hxEq]
            calc A x = 1 * A x * 1ᵀ := by simp
              _ = (Pinv * P) * A x * (Pinv * P)ᵀ := by rw [hPinvP]
              _ = Pinv * (P * A x * Pᵀ) * Pinvᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          refine ⟨uStar, z' + x₀, w, ?_, ?_, ?_, ?_, ?_⟩
          · intro h0; exact huStar'_ne ((rank_eq_full_iff_mulVec_inj Pinv).mp hPinv_rk _ h0)
          · intro x
            have hw_add : ∀ a b : Vec 3, w (a + b) = w a + w b + w 0 := fun a b => by
              have h1 := isAffineVec3_add_sub hw'_aff (a + b) x₀
              have h2 := isAffineVec3_add_sub hw'_aff a b
              have h3 := isAffineVec3_add_sub hw'_aff a x₀
              have h4 := isAffineVec3_add_sub hw'_aff b x₀
              have h5 : w' (a + b + x₀) = w' (a + x₀) + w' (b + x₀) + w' x₀ := by
                rw [h1, h2, h3, h4]
                calc w' a + w' b + w' 0 + w' x₀ + w' 0
                    = (w' a + w' b + w' 0 + w' x₀ + w' 0) + (w' x₀ + w' x₀) := by simp [vec_add_self]
                  _ = _ := by abel
              simp only [w, h5, zero_add, Matrix.mulVec_add]
            have hx : x = x 0 • ![1, 0, 0] + x 1 • ![0, 1, 0] + x 2 • ![0, 0, 1] := by
              ext i; fin_cases i <;> simp
            have hmul : ∀ (c : ZMod 2) (v : Vec 3), w (c • v) = w 0 + c • (w v + w 0) := fun c v => by
              rcases zmod2_eq_zero_or_one c with rfl | rfl
              · simp
              · simp only [one_smul]
                calc w v = w v + (w 0 + w 0) := by rw [vec_add_self, add_zero]
                  _ = w 0 + (w v + w 0) := by abel
            conv_lhs => rw [hx]
            rw [hw_add, hw_add, hmul, hmul, hmul]
            set a0 := w 0
            set d0 := x 0 • (w ![1, 0, 0] + w 0)
            set d1 := x 1 • (w ![0, 1, 0] + w 0)
            set d2 := x 2 • (w ![0, 0, 1] + w 0)
            calc a0 + d0 + (a0 + d1) + a0 + (a0 + d2) + a0
                = (a0 + d0 + d1 + d2) + (a0 + a0) + (a0 + a0) := by abel
              _ = a0 + d0 + d1 + d2 := by simp [vec_add_self]
          · rw [hA_back (z' + x₀), show z' + x₀ + x₀ = z' by rw [add_assoc, vec_add_self, add_zero],
              hz', Matrix.mul_zero, Matrix.zero_mul]
          · intro a b hab
            have h' : A' (a + x₀) = A' (b + x₀) := by
              have h1 := congr_arg (fun M => P * M * Pᵀ) hab
              simp only [hA_back] at h1
              have hcancel : ∀ M : Matrix (Fin 4) (Fin 4) (ZMod 2), P * (Pinv * M * Pinvᵀ) * Pᵀ = M := fun M => by
                calc P * (Pinv * M * Pinvᵀ) * Pᵀ
                    = (P * Pinv) * M * (P * Pinv)ᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
                  _ = M := by rw [hPPinv]; simp
              rw [hcancel, hcancel] at h1; exact h1
            have := hA'_inj h'
            calc a = (a + x₀) + x₀ := by rw [add_assoc, vec_add_self, add_zero]
              _ = (b + x₀) + x₀ := by rw [this]
              _ = b := by rw [add_assoc, vec_add_self, add_zero]
          · intro x
            rw [hA_back x, hA'_eq_w' (x + x₀), mul_wedgeMat_mul_transpose]
        · -- KD ≠ ⊥: there is nonzero d ∈ KD, so on the avoiding plane P = {ℓ ⬝ᵥ x = 0},
          -- A' takes at most 2 values, giving a Type-II plane!
          left; apply hlift_II
          rcases Submodule.exists_mem_ne_zero_of_ne_bot hKD_bot with ⟨d, hd_mem, hd_ne⟩
          rcases hex_plane with ⟨ℓ, hℓne, hℓavoid, hℓK⟩
          have hd_in_P : dotProduct ℓ d = 0 := hℓK d hd_mem
          have hP_card4 : (Finset.univ.filter fun y : Vec 3 => dotProduct ℓ y = 0).card = 4 := by
            have h8 : ∀ v : Vec 3, v ≠ 0 → (Finset.univ.filter fun y : Vec 3 => dotProduct v y = 0).card = 4 := by
              decide
            exact h8 ℓ hℓne
          -- Pick x₂ ∈ P \ {0, d} (P has 4 elements)!
          have hex_x2 : ∃ x₂ : Vec 3, dotProduct ℓ x₂ = 0 ∧ x₂ ≠ 0 ∧ x₂ ≠ d := by
            by_contra hall; push Not at hall
            have hsub : (Finset.univ.filter fun y : Vec 3 => dotProduct ℓ y = 0) ⊆ ({0, d} : Finset (Vec 3)) := by
              intro y hy
              have hy0 : dotProduct ℓ y = 0 := (Finset.mem_filter.mp hy).2
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases h0 : y = 0
              · left; exact h0
              · right; exact hall y hy0 h0
            have hle := Finset.card_le_card hsub
            rw [hP_card4] at hle
            exact absurd (hle.trans Finset.card_le_two) (by norm_num)
          rcases hex_x2 with ⟨x₂, hx₂P, hx₂_ne0, hx₂_ned⟩
          -- Every x ∈ P is one of {0, d, x₂, x₂ + d}!
          have hP_four : ∀ x : Vec 3, dotProduct ℓ x = 0 →
              x = 0 ∨ x = d ∨ x = x₂ ∨ x = x₂ + d := by
            intro x hx
            -- {0, d, x₂, x₂ + d} are 4 distinct elements in the 4-element set {y | ℓ ⬝ᵥ y = 0}!
            let S4 : Finset (Vec 3) := {0, d, x₂, x₂ + d}
            have hS4_card : S4.card = 4 := by
              have h1 : (0 : Vec 3) ≠ d := hd_ne.symm
              have h2 : (0 : Vec 3) ≠ x₂ := hx₂_ne0.symm
              have h3 : (0 : Vec 3) ≠ x₂ + d := by
                intro h; apply hx₂_ned
                calc x₂ = (x₂ + d) + d := by rw [add_assoc, vec_add_self, add_zero]
                  _ = d := by rw [← h, zero_add]
              have h4 : d ≠ x₂ := hx₂_ned.symm
              have h5 : d ≠ x₂ + d := by
                intro h; apply hx₂_ne0
                calc x₂ = (x₂ + d) + d := by rw [add_assoc, vec_add_self, add_zero]
                  _ = 0 := by rw [← h, vec_add_self]
              have h6 : x₂ ≠ x₂ + d := by
                intro h; apply hd_ne
                calc d = x₂ + (x₂ + d) := by rw [← add_assoc, vec_add_self, zero_add]
                  _ = 0 := by rw [← h, vec_add_self]
              simp [S4, h1, h2, h3, h4, h5, h6]
            have hsub : S4 ⊆ Finset.univ.filter (fun y : Vec 3 => dotProduct ℓ y = 0) := by
              intro y hy; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl | rfl <;>
                simp [dotProduct_add, hd_in_P, hx₂P]
            have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
            have hx_mem : x ∈ S4 := by rw [heq]; simp [hx]
            simpa [S4] using hx_mem
          -- Range of A' on P lies inside span{uStar', w' 0, w' x₂} (finrank ≤ 3 < 4), so ∃ w₀ ≠ 0 killing all of P!
          let S3 : Submodule (ZMod 2) (Vec 4) := Submodule.span (ZMod 2) (Set.range ![uStar', w' 0, w' x₂])
          have hS3_lt : Module.finrank (ZMod 2) S3 < 4 := by
            have h1 : Module.finrank (ZMod 2) S3 ≤ (Set.range ![uStar', w' 0, w' x₂]).toFinset.card :=
              finrank_span_le_card (R := ZMod 2) (Set.range ![uStar', w' 0, w' x₂])
            have h2 : (Set.range ![uStar', w' 0, w' x₂]).toFinset.card ≤ 3 := by
              rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
            omega
          rcases exists_orth_vec_of_finrank_lt S3 hS3_lt with ⟨w₀, hw₀_ne, hw₀_orth⟩
          have hu_o : dotProduct uStar' w₀ = 0 := hw₀_orth uStar' (Submodule.subset_span ⟨0, rfl⟩)
          have hw0_o : dotProduct (w' 0) w₀ = 0 := hw₀_orth (w' 0) (Submodule.subset_span ⟨1, rfl⟩)
          have hwx2_o : dotProduct (w' x₂) w₀ = 0 := hw₀_orth (w' x₂) (Submodule.subset_span ⟨2, rfl⟩)
          have hshift_d : ∀ y : Vec 3, A' (y + d) = A' y := fun y => by
            rw [hA'_eq (y + d), hD_add, show D d = 0 from hd_mem, add_zero, ← hA'_eq y]
          have hwm_kill : ∀ v : Vec 4, dotProduct v w₀ = 0 → (wedgeMat uStar' v).mulVec w₀ = 0 := fun v hv => by
            have hw_eq : wedgeMat uStar' v = outerMat uStar' v + outerMat v uStar' := by ext i j; rfl
            rw [hw_eq, Matrix.add_mulVec, outerMat_mulVec, outerMat_mulVec, hv, hu_o, zero_smul, zero_smul, add_zero]
          refine ⟨1, ℓ, w₀, hℓne, hw₀_ne, fun x hx => ?_⟩
          have hx0 : dotProduct ℓ x = 0 := by
            rcases zmod2_eq_zero_or_one (dotProduct ℓ x) with h0 | h1
            · exact h0
            · rw [h1, zmod2_add_self] at hx; exact (zero_ne_one hx).elim
          refine ⟨hℓavoid x hx0, ?_⟩
          rcases hP_four x hx0 with h | h | h | h <;> rw [h]
          · rw [hA'_eq_w' 0]; exact hwm_kill _ hw0_o
          · rw [show d = 0 + d by simp, hshift_d 0, hA'_eq_w' 0]; exact hwm_kill _ hw0_o
          · rw [hA'_eq_w' x₂]; exact hwm_kill _ hwx2_o
          · rw [hshift_d x₂, hA'_eq_w' x₂]; exact hwm_kill _ hwx2_o

/-! ### Rank-1 `H₈` Contradiction (`A = 0` or `B = 0`, i.e., `R(IsDivAlg4) ≥ 9`) -/

/-- **15-Line Analytic Rank-1 `H₈` Contradiction:**
No 8 rank-`≤ 1` matrices `X x = outerMat (α x) (β x)` indexed by `x : Vec 3` can have
`(∑ x, (c₀ + ℓ ⬝ᵥ x) • X x).rank = 4` for all 15 nonzero affine functionals `(c₀, ℓ) ≠ (0, 0)`. -/
theorem rank1_H8_contradiction (α β : Vec 3 → Vec 4)
    (hfull : ∀ (c₀ : ZMod 2) (ℓ : Vec 3), (c₀ ≠ 0 ∨ ℓ ≠ 0) →
      (∑ x : Vec 3, (c₀ + dotProduct ℓ x) • outerMat (α x) (β x)).rank = 4) : False := by
  -- Helper: on any affine 2-plane L = 1 (4 points), the 4 vectors α x (and β x) are linearly independent!
  have hplane_li_left : ∀ (c₀ : ZMod 2) (ℓ : Vec 3) (pts : Fin 4 → Vec 3),
      ℓ ≠ 0 → Function.Injective pts → (∀ i : Fin 4, c₀ + dotProduct ℓ (pts i) = 1) →
      LinearIndependent (ZMod 2) (fun i : Fin 4 => α (pts i)) := by
    intro c₀ ℓ pts hℓ hinj hpts
    have h4pts : (Finset.univ.filter fun x : Vec 3 => c₀ + dotProduct ℓ x = 1) = Finset.univ.image pts := by
      have hcard4 : (Finset.univ.filter fun x : Vec 3 => c₀ + dotProduct ℓ x = 1).card = 4 := by
        have hdec : ∀ (c : ZMod 2) (v : Vec 3), v ≠ 0 →
            (Finset.univ.filter fun x : Vec 3 => c + dotProduct v x = 1).card = 4 := by decide
        exact hdec c₀ ℓ hℓ
      have hsub : Finset.univ.image pts ⊆ Finset.univ.filter (fun x : Vec 3 => c₀ + dotProduct ℓ x = 1) := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; simp [hpts i]
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard4])).symm
    let M := ∑ x : Vec 3, (c₀ + dotProduct ℓ x) • outerMat (α x) (β x)
    have hMrk : M.rank = 4 := hfull c₀ ℓ (Or.inr hℓ)
    have hM_range : LinearMap.range M.mulVecLin ≤ Submodule.span (ZMod 2) (Set.range fun i : Fin 4 => α (pts i)) := by
      rintro _ ⟨v, rfl⟩
      change M.mulVec v ∈ _
      have hMsum : M = ∑ i : Fin 4, outerMat (α (pts i)) (β (pts i)) := by
        dsimp only [M]
        calc ∑ x : Vec 3, (c₀ + dotProduct ℓ x) • outerMat (α x) (β x)
            = ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => c₀ + dotProduct ℓ x = 1),
                    (c₀ + dotProduct ℓ x) • outerMat (α x) (β x) := by
                  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                    (fun x : Vec 3 => c₀ + dotProduct ℓ x = 1)]
                  have h0 : ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => ¬ (c₀ + dotProduct ℓ x = 1)),
                      (c₀ + dotProduct ℓ x) • outerMat (α x) (β x) = 0 :=
                    Finset.sum_eq_zero fun x hx => by
                      have hne1 := (Finset.mem_filter.mp hx).2
                      rcases zmod2_eq_zero_or_one (c₀ + dotProduct ℓ x) with h0 | h1
                      · rw [h0, zero_smul]
                      · exact (hne1 h1).elim
                  rw [h0, add_zero]
          _ = ∑ x ∈ Finset.univ.image pts, outerMat (α x) (β x) := by
                  rw [h4pts]
                  refine Finset.sum_congr rfl fun x hx => ?_
                  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
                  rw [hpts i, one_smul]
          _ = ∑ i : Fin 4, outerMat (α (pts i)) (β (pts i)) := Finset.sum_image (fun a _ b _ h => hinj h)
      rw [hMsum, Matrix.sum_mulVec]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [outerMat_mulVec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hsp4 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i : Fin 4 => α (pts i))) = 4 := by
      have hge : M.rank ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i : Fin 4 => α (pts i))) :=
        Submodule.finrank_mono hM_range
      have hle : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i : Fin 4 => α (pts i))) ≤ 4 := by
        have := Submodule.finrank_le (Submodule.span (ZMod 2) (Set.range fun i : Fin 4 => α (pts i)))
        rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at this; exact this
      omega
    exact linearIndependent_of_top_le_span_of_card_eq_finrank
      (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi (ZMod 2), Fintype.card_fin]; exact hsp4)).ge
      (by simp)
  -- Normalize P = {x₂ = 0} = {p₀, p₁, p₂, p₃} so α(p_i) = e_i and β(p_i) = e_i!
  let p : Fin 4 → Vec 3 := ![![0,0,0], ![1,0,0], ![0,1,0], ![1,1,0]]
  let q : Fin 4 → Vec 3 := ![![0,0,1], ![1,0,1], ![0,1,1], ![1,1,1]]
  have hp_li : LinearIndependent (ZMod 2) (fun i : Fin 4 => α (p i)) :=
    hplane_li_left 1 ![0,0,1] p (by decide) (by decide) (by intro i; fin_cases i <;> decide)
  have hβ_full : ∀ (c₀ : ZMod 2) (ℓ : Vec 3), (c₀ ≠ 0 ∨ ℓ ≠ 0) →
      (∑ x : Vec 3, (c₀ + dotProduct ℓ x) • outerMat (β x) (α x)).rank = 4 := fun c₀ ℓ hc => by
    have hT := rank_transpose_eq_full (hfull c₀ ℓ hc)
    have heq : (∑ x : Vec 3, (c₀ + dotProduct ℓ x) • outerMat (α x) (β x))ᵀ =
        ∑ x : Vec 3, (c₀ + dotProduct ℓ x) • outerMat (β x) (α x) := by
      rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [Matrix.transpose_smul, outerMat_transpose]
    rw [heq] at hT; exact hT
  -- Build basis change matrices PA, PB normalizing α(p_i) = e_i and β(p_i) = e_i!
  let QA : Matrix (Fin 4) (Fin 4) (ZMod 2) := fun r i => α (p i) r
  have hQA_rk : QA.rank = 4 := by
    rw [rank_eq_full_iff_mulVec_inj]; intro v hv
    have hlin : ∑ i : Fin 4, v i • α (p i) = 0 := by
      ext r; have := congr_fun hv r; simpa [QA, Matrix.mulVec, dotProduct, mul_comm] using this
    exact funext (Fintype.linearIndependent_iff.mp hp_li v hlin)
  rcases exists_inv_of_rank_eq_full QA hQA_rk with ⟨PA, hPA_rk, hPAQA, _⟩
  -- For β, same using transpose symmetry (pass β, α to the exact same plane-independence lemma)!
  have hq_li_β : LinearIndependent (ZMod 2) (fun i : Fin 4 => β (p i)) := by
    let M := ∑ x : Vec 3, (1 + dotProduct ![0,0,1] x) • outerMat (β x) (α x)
    have hMrk : M.rank = 4 := hβ_full 1 ![0,0,1] (Or.inr (by decide))
    have hMsum : M = ∑ i : Fin 4, outerMat (β (p i)) (α (p i)) := by
      have h4pts : (Finset.univ.filter fun x : Vec 3 => 1 + dotProduct ![0,0,1] x = 1) = Finset.univ.image p := by
        decide
      dsimp only [M]
      calc ∑ x : Vec 3, (1 + dotProduct ![0,0,1] x) • outerMat (β x) (α x)
          = ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => 1 + dotProduct ![0,0,1] x = 1),
                  (1 + dotProduct ![0,0,1] x) • outerMat (β x) (α x) := by
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                  (fun x : Vec 3 => 1 + dotProduct ![0,0,1] x = 1)]
                have h0 : ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => ¬ (1 + dotProduct ![0,0,1] x = 1)),
                    (1 + dotProduct ![0,0,1] x) • outerMat (β x) (α x) = 0 :=
                  Finset.sum_eq_zero fun x hx => by
                    have hne1 := (Finset.mem_filter.mp hx).2
                    rcases zmod2_eq_zero_or_one (1 + dotProduct ![0,0,1] x) with h0 | h1
                    · rw [h0, zero_smul]
                    · exact (hne1 h1).elim
                rw [h0, add_zero]
        _ = ∑ x ∈ Finset.univ.image p, outerMat (β x) (α x) := by
                rw [h4pts]
                refine Finset.sum_congr rfl fun x hx => ?_
                rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
                have hi : 1 + dotProduct ![0,0,1] (p i) = 1 := by fin_cases i <;> decide
                rw [hi, one_smul]
        _ = ∑ i : Fin 4, outerMat (β (p i)) (α (p i)) := Finset.sum_image (fun a _ b _ h => (by decide : Function.Injective p) h)
    have hM_range : LinearMap.range M.mulVecLin ≤ Submodule.span (ZMod 2) (Set.range fun i : Fin 4 => β (p i)) := by
      rintro _ ⟨v, rfl⟩; change M.mulVec v ∈ _; rw [hMsum, Matrix.sum_mulVec]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [outerMat_mulVec]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hsp4 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i : Fin 4 => β (p i))) = 4 := by
      have hge : M.rank ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i : Fin 4 => β (p i))) :=
        Submodule.finrank_mono hM_range
      have hle := Submodule.finrank_le (Submodule.span (ZMod 2) (Set.range fun i : Fin 4 => β (p i)))
      rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at hle; omega
    exact linearIndependent_of_top_le_span_of_card_eq_finrank
      (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi (ZMod 2), Fintype.card_fin]; exact hsp4)).ge
      (by simp)
  let QB : Matrix (Fin 4) (Fin 4) (ZMod 2) := fun r i => β (p i) r
  have hQB_rk : QB.rank = 4 := by
    rw [rank_eq_full_iff_mulVec_inj]; intro v hv
    have hlin : ∑ i : Fin 4, v i • β (p i) = 0 := by
      ext r; have := congr_fun hv r; simpa [QB, Matrix.mulVec, dotProduct, mul_comm] using this
    exact funext (Fintype.linearIndependent_iff.mp hq_li_β v hlin)
  rcases exists_inv_of_rank_eq_full QB hQB_rk with ⟨PB, hPB_rk, hPBQB, _⟩
  let α' : Vec 3 → Vec 4 := fun x => PA.mulVec (α x)
  let β' : Vec 3 → Vec 4 := fun x => PB.mulVec (β x)
  have hα'_p : ∀ i : Fin 4, α' (p i) = Pi.single i 1 := fun i => by
    have hQA_i : QA.mulVec (Pi.single i 1) = α (p i) := by
      ext r; simp [QA, Matrix.mulVec, dotProduct, Pi.single_apply]
    calc α' (p i) = PA.mulVec (QA.mulVec (Pi.single i 1)) := by rw [hQA_i]
      _ = (PA * QA).mulVec (Pi.single i 1) := by rw [Matrix.mulVec_mulVec]
      _ = Pi.single i 1 := by rw [hPAQA, Matrix.one_mulVec]
  have hβ'_p : ∀ i : Fin 4, β' (p i) = Pi.single i 1 := fun i => by
    have hQB_i : QB.mulVec (Pi.single i 1) = β (p i) := by
      ext r; simp [QB, Matrix.mulVec, dotProduct, Pi.single_apply]
    calc β' (p i) = PB.mulVec (QB.mulVec (Pi.single i 1)) := by rw [hQB_i]
      _ = (PB * QB).mulVec (Pi.single i 1) := by rw [Matrix.mulVec_mulVec]
      _ = Pi.single i 1 := by rw [hPBQB, Matrix.one_mulVec]
  have hfull' : ∀ (c₀ : ZMod 2) (ℓ : Vec 3), (c₀ ≠ 0 ∨ ℓ ≠ 0) →
      (∑ x : Vec 3, (c₀ + dotProduct ℓ x) • outerMat (α' x) (β' x)).rank = 4 := fun c₀ ℓ hc => by
    have hrew : ∑ x : Vec 3, (c₀ + dotProduct ℓ x) • outerMat (α' x) (β' x) =
        PA * (∑ x : Vec 3, (c₀ + dotProduct ℓ x) • outerMat (α x) (β x)) * PBᵀ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_outerMat, outerMat_mul, Matrix.transpose_transpose]
    rw [hrew]
    exact rank_mul_eq_full (rank_mul_eq_full hPA_rk (hfull c₀ ℓ hc)) (rank_transpose_eq_full hPB_rk)
  -- Helper: any normalized family `f : Vec 3 → Vec 4` with `f (p i) = e_i` and all 14 planes independent
  -- MUST have `hammingWt (f (q r)) = 3` for all `r : Fin 4` AND pairwise distinct on `Q`!
  have hwt3_lemma : ∀ (f : Vec 3 → Vec 4), (∀ i : Fin 4, f (p i) = Pi.single i 1) →
      (∀ (c₀ : ZMod 2) (ℓ : Vec 3) (pts : Fin 4 → Vec 3),
        ℓ ≠ 0 → Function.Injective pts → (∀ i : Fin 4, c₀ + dotProduct ℓ (pts i) = 1) →
        LinearIndependent (ZMod 2) (fun i : Fin 4 => f (pts i))) →
      (∀ r : Fin 4, hammingWt (f (q r)) = 3) ∧ Function.Injective (fun r : Fin 4 => f (q r)) := by
    intro f hfp hli_pl
    -- Any crossing plane {p i, p j, q r, q s} with p i + p j = q r + q s (i ≠ j, r ≠ s) gives LI!
    have hcross : ∀ (i j r s : Fin 4), i ≠ j → r ≠ s → p i + p j = q r + q s →
        LinearIndependent (ZMod 2) ![f (p i), f (p j), f (q r), f (q s)] := by
      intro i j r s hij hrs hdiff
      -- Find the affine 2-plane containing p i, p j, q r, q s!
      have hex_pl : ∃ (c₀ : ZMod 2) (ℓ : Vec 3), ℓ ≠ 0 ∧
          c₀ + dotProduct ℓ (p i) = 1 ∧ c₀ + dotProduct ℓ (p j) = 1 ∧
          c₀ + dotProduct ℓ (q r) = 1 ∧ c₀ + dotProduct ℓ (q s) = 1 := by
        have hdec : ∀ i j r s : Fin 4, i ≠ j → r ≠ s → p i + p j = q r + q s →
            ∃ (c₀ : ZMod 2) (ℓ : Vec 3), ℓ ≠ 0 ∧
              c₀ + dotProduct ℓ (p i) = 1 ∧ c₀ + dotProduct ℓ (p j) = 1 ∧
              c₀ + dotProduct ℓ (q r) = 1 ∧ c₀ + dotProduct ℓ (q s) = 1 := by decide
        exact hdec i j r s hij hrs hdiff
      rcases hex_pl with ⟨c₀, ℓ, hℓ, h1, h2, h3, h4⟩
      have hinj : Function.Injective ![p i, p j, q r, q s] := by
        have hdec : ∀ i j r s : Fin 4, i ≠ j → r ≠ s → Function.Injective ![p i, p j, q r, q s] := by decide
        exact hdec i j r s hij hrs
      have hpts : ∀ t : Fin 4, c₀ + dotProduct ℓ (![p i, p j, q r, q s] t) = 1 := fun t => by
        fin_cases t <;> assumption
      have hli := hli_pl c₀ ℓ ![p i, p j, q r, q s] hℓ hinj hpts
      convert hli using 1
      ext t; fin_cases t <;> rfl
    have hQ_li : LinearIndependent (ZMod 2) (fun r : Fin 4 => f (q r)) :=
      hli_pl 0 ![0,0,1] q (by decide) (by decide) (by intro r; fin_cases r <;> decide)
    have hQ_inj : Function.Injective (fun r : Fin 4 => f (q r)) := by
      intro a b hab; by_contra hne
      have h0 := Fintype.linearIndependent_iff.mp hQ_li (Pi.single a 1 + Pi.single b 1) (by
        simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, hab, vec_add_self])
      have := h0 a; simp [hne] at this
    -- For every r : Fin 4, wt(f (q r)) ≥ 3!
    have hge3 : ∀ r : Fin 4, 3 ≤ hammingWt (f (q r)) := by
      intro r
      by_contra hlt
      have hle2 : hammingWt (f (q r)) ≤ 2 := by omega
      -- Then f (q r) = c_i e_i + c_j e_j for some distinct i ≠ j!
      have hex_ij : ∃ i j : Fin 4, i ≠ j ∧ ∀ k : Fin 4, k ≠ i → k ≠ j → f (q r) k = 0 := by
        have hsmall : ∀ v : Vec 4, hammingWt v ≤ 2 → ∃ i j : Fin 4, i ≠ j ∧ ∀ k : Fin 4, k ≠ i → k ≠ j → v k = 0 := by
          decide
        exact hsmall (f (q r)) hle2
      rcases hex_ij with ⟨i, j, hij, hsupp⟩
      -- Pick s ≠ r with q r + q s = p i + p j!
      have hex_s : ∃ s : Fin 4, r ≠ s ∧ p i + p j = q r + q s := by
        have hdec : ∀ i j r : Fin 4, i ≠ j → ∃ s : Fin 4, r ≠ s ∧ p i + p j = q r + q s := by decide
        exact hdec i j r hij
      rcases hex_s with ⟨s, hrs, hdiff⟩
      have hli := hcross i j r s hij hrs hdiff
      have hdep : f (q r) i • f (p i) + f (q r) j • f (p j) + (1 : ZMod 2) • f (q r) + (0 : ZMod 2) • f (q s) = 0 := by
        ext k
        simp only [hfp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, one_mul,
          Pi.single_apply, Pi.zero_apply]
        by_cases hki : k = i
        · subst hki; simp [hij]; exact zmod2_add_self _
        · by_cases hkj : k = j
          · subst hkj; simp [hij.symm]; exact zmod2_add_self _
          · simp [hki, hkj, hsupp k hki hkj]
      have h0 := Fintype.linearIndependent_iff.mp hli ![f (q r) i, f (q r) j, 1, 0] (by
        simpa [Fin.sum_univ_four] using hdep)
      have := h0 2; simp at this
    -- Moreover, f (q r) ≠ all-ones (wt ≠ 4)!
    have hne4 : ∀ r : Fin 4, hammingWt (f (q r)) ≠ 4 := by
      intro r h4
      have hall1 : ∀ k : Fin 4, f (q r) k = 1 := by
        have hfilt : (Finset.univ.filter fun k : Fin 4 => f (q r) k ≠ 0) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa [hammingWt] using h4)
        intro k
        have hk : f (q r) k ≠ 0 := by
          have hm := Finset.mem_univ k; rw [← hfilt, Finset.mem_filter] at hm; exact hm.2
        rcases zmod2_eq_zero_or_one (f (q r) k) with h0 | h1
        · exact (hk h0).elim
        · exact h1
      -- Pick any s ≠ r; f (q s) ≠ f (q r) = all-1 and wt ≥ 3, so f (q s) has a unique 0 at some k₀!
      let s : Fin 4 := ⟨(r.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
      have hrs : r ≠ s := by intro h; have := congr_arg Fin.val h; dsimp [s] at this; omega
      have hne_rs : f (q s) ≠ f (q r) := fun h => hrs (hQ_inj h.symm)
      have hex_k0 : ∃ k₀ : Fin 4, f (q s) k₀ = 0 := by
        by_contra h; push Not at h; apply hne_rs; ext k
        rcases zmod2_eq_zero_or_one (f (q s) k) with h0 | h1
        · exact (h k h0).elim
        · rw [h1, hall1 k]
      rcases hex_k0 with ⟨k₀, hk₀⟩
      have hothers : ∀ k : Fin 4, k ≠ k₀ → f (q s) k = 1 := by
        intro k hk
        have h3 := hge3 s
        by_contra hne1
        have h0 : f (q s) k = 0 := by
          rcases zmod2_eq_zero_or_one (f (q s) k) with h0 | h1
          · exact h0
          · exact (hne1 h1).elim
        have hsub : (Finset.univ.filter fun t : Fin 4 => f (q s) t ≠ 0) ⊆ Finset.univ \ {k₀, k} := by
          intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact ht hk₀
          · exact ht h0
        have hle := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hk.symm] at hle
        change 3 ≤ (Finset.univ.filter fun t : Fin 4 => f (q s) t ≠ 0).card at h3
        omega
      -- So f (q r) + f (q s) = e_{k₀}! Find the unique pair {i, j} containing k₀ with p i + p j = q r + q s!
      have hex_ij : ∃ i j : Fin 4, i ≠ j ∧ i = k₀ ∧ p i + p j = q r + q s := by
        have hdec : ∀ r s k₀ : Fin 4, r ≠ s → ∃ i j : Fin 4, i ≠ j ∧ i = k₀ ∧ p i + p j = q r + q s := by decide
        exact hdec r s k₀ hrs
      rcases hex_ij with ⟨i, j, hij, rfl, hdiff⟩
      have hli := hcross i j r s hij hrs hdiff
      have hdep : (1 : ZMod 2) • f (p i) + (0 : ZMod 2) • f (p j) + (1 : ZMod 2) • f (q r) + (1 : ZMod 2) • f (q s) = 0 := by
        ext k
        simp only [hfp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, zero_mul, add_zero,
          Pi.single_apply, Pi.zero_apply, hall1 k]
        by_cases hki : k = i
        · subst hki; simp [hk₀, zmod2_add_self]
        · simp [hki, hothers k hki, zmod2_add_self]
      have h0 := Fintype.linearIndependent_iff.mp hli ![1, 0, 1, 1] (by
        simpa [Fin.sum_univ_four] using hdep)
      have := h0 0; simp at this
    refine ⟨fun r => ?_, hQ_inj⟩
    have hge := hge3 r
    have hle : hammingWt (f (q r)) ≤ 4 := (Finset.card_filter_le _ _).trans (by simp)
    have h4 := hne4 r; omega
  -- Apply hwt3_lemma to BOTH α' and β'!
  have hli_pl_α' : ∀ (c₀ : ZMod 2) (ℓ : Vec 3) (pts : Fin 4 → Vec 3),
      ℓ ≠ 0 → Function.Injective pts → (∀ i : Fin 4, c₀ + dotProduct ℓ (pts i) = 1) →
      LinearIndependent (ZMod 2) (fun i : Fin 4 => α' (pts i)) := by
    intro c₀ ℓ pts hℓ hinj hpts
    have hli := hplane_li_left c₀ ℓ pts hℓ hinj hpts
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    have hlin : PA.mulVec (∑ i : Fin 4, c i • α (pts i)) = 0 := by
      rw [Matrix.mulVec_sum]
      simpa [α', Matrix.mulVec_smul] using hc
    exact hli c ((rank_eq_full_iff_mulVec_inj PA).mp hPA_rk _ hlin)
  have hli_pl_β' : ∀ (c₀ : ZMod 2) (ℓ : Vec 3) (pts : Fin 4 → Vec 3),
      ℓ ≠ 0 → Function.Injective pts → (∀ i : Fin 4, c₀ + dotProduct ℓ (pts i) = 1) →
      LinearIndependent (ZMod 2) (fun i : Fin 4 => β' (pts i)) := by
    intro c₀ ℓ pts hℓ hinj hpts
    have h4pts : (Finset.univ.filter fun x : Vec 3 => c₀ + dotProduct ℓ x = 1) = Finset.univ.image pts := by
      have hcard4 : (Finset.univ.filter fun x : Vec 3 => c₀ + dotProduct ℓ x = 1).card = 4 := by
        have hdec : ∀ (c : ZMod 2) (v : Vec 3), v ≠ 0 →
            (Finset.univ.filter fun x : Vec 3 => c + dotProduct v x = 1).card = 4 := by decide
        exact hdec c₀ ℓ hℓ
      have hsub : Finset.univ.image pts ⊆ Finset.univ.filter (fun x : Vec 3 => c₀ + dotProduct ℓ x = 1) := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; simp [hpts i]
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard4])).symm
    let M := (∑ x : Vec 3, (c₀ + dotProduct ℓ x) • outerMat (α' x) (β' x))ᵀ
    have hMrk : M.rank = 4 := rank_transpose_eq_full (hfull' c₀ ℓ (Or.inr hℓ))
    have hMsum : M = ∑ i : Fin 4, outerMat (β' (pts i)) (α' (pts i)) := by
      have hT : M = ∑ x : Vec 3, (c₀ + dotProduct ℓ x) • outerMat (β' x) (α' x) := by
        simp only [M, Matrix.transpose_sum]; refine Finset.sum_congr rfl fun x _ => by
          rw [Matrix.transpose_smul, outerMat_transpose]
      rw [hT]
      calc ∑ x : Vec 3, (c₀ + dotProduct ℓ x) • outerMat (β' x) (α' x)
          = ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => c₀ + dotProduct ℓ x = 1),
              (c₀ + dotProduct ℓ x) • outerMat (β' x) (α' x) := by
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                  (fun x : Vec 3 => c₀ + dotProduct ℓ x = 1)]
                have h0 : ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => ¬ (c₀ + dotProduct ℓ x = 1)),
                    (c₀ + dotProduct ℓ x) • outerMat (β' x) (α' x) = 0 :=
                  Finset.sum_eq_zero fun x hx => by
                    have hne1 := (Finset.mem_filter.mp hx).2
                    rcases zmod2_eq_zero_or_one (c₀ + dotProduct ℓ x) with h0 | h1
                    · rw [h0, zero_smul]
                    · exact (hne1 h1).elim
                rw [h0, add_zero]
        _ = ∑ x ∈ Finset.univ.image pts, outerMat (β' x) (α' x) := by
              rw [h4pts]
              refine Finset.sum_congr rfl fun x hx => ?_
              rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; rw [hpts i, one_smul]
        _ = ∑ i : Fin 4, outerMat (β' (pts i)) (α' (pts i)) := Finset.sum_image (fun a _ b _ h => hinj h)
    have hM_range : LinearMap.range M.mulVecLin ≤ Submodule.span (ZMod 2) (Set.range fun i : Fin 4 => β' (pts i)) := by
      rintro _ ⟨v, rfl⟩; change M.mulVec v ∈ _; rw [hMsum, Matrix.sum_mulVec]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [outerMat_mulVec]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hsp4 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i : Fin 4 => β' (pts i))) = 4 := by
      have hge : M.rank ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i : Fin 4 => β' (pts i))) :=
        Submodule.finrank_mono hM_range
      have hle := Submodule.finrank_le (Submodule.span (ZMod 2) (Set.range fun i : Fin 4 => β' (pts i)))
      rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at hle; omega
    exact linearIndependent_of_top_le_span_of_card_eq_finrank
      (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi (ZMod 2), Fintype.card_fin]; exact hsp4)).ge
      (by simp)
  rcases hwt3_lemma α' hα'_p hli_pl_α' with ⟨hα_wt3, hα_inj⟩
  rcases hwt3_lemma β' hβ'_p hli_pl_β' with ⟨hβ_wt3, _⟩
  -- NOW COMPUTE M_all.mulVec (1, 1, 1, 1) = (1, 1, 1, 1) + (1, 1, 1, 1) = 0!!
  let ones : Vec 4 := fun _ => 1
  have hdot_β : ∀ r : Fin 4, dotProduct (β' (q r)) ones = 1 := fun r => by
    have h3 : hammingWt (β' (q r)) = 3 := hβ_wt3 r
    have hdec : ∀ v : Vec 4, hammingWt v = 3 → dotProduct v (fun _ => 1) = 1 := by decide
    exact hdec (β' (q r)) h3
  have hsum_α : ∑ r : Fin 4, α' (q r) = ones := by
    -- The 4 distinct weight-3 vectors in Vec 4 are ALL 4 weight-3 vectors, whose sum is `ones`!
    let W3 : Finset (Vec 4) := Finset.univ.filter (fun v : Vec 4 => hammingWt v = 3)
    have hW3_card : W3.card = 4 := by decide
    have hsub : Finset.univ.image (fun r : Fin 4 => α' (q r)) ⊆ W3 := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
      simp [W3, hα_wt3 r]
    have hEq : Finset.univ.image (fun r : Fin 4 => α' (q r)) = W3 :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ hα_inj, Finset.card_univ, Fintype.card_fin, hW3_card])
    calc ∑ r : Fin 4, α' (q r)
        = ∑ v ∈ Finset.univ.image (fun r : Fin 4 => α' (q r)), v :=
            (Finset.sum_image (f := fun v : Vec 4 => v) (fun a _ b _ h => hα_inj h)).symm
      _ = ∑ v ∈ W3, v := by rw [hEq]
      _ = ones := by decide
  let Mall := ∑ x : Vec 3, (1 + dotProduct (0 : Vec 3) x) • outerMat (α' x) (β' x)
  have hMall_rk : Mall.rank = 4 := hfull' 1 0 (Or.inl one_ne_zero)
  have hMall_split : Mall = (∑ i : Fin 4, outerMat (α' (p i)) (β' (p i))) +
      (∑ r : Fin 4, outerMat (α' (q r)) (β' (q r))) := by
    have hpart : (Finset.univ : Finset (Vec 3)) = Finset.univ.image p ∪ Finset.univ.image q := by decide
    have hdisj : Disjoint (Finset.univ.image p) (Finset.univ.image q) := by decide
    have hsimp : Mall = ∑ x : Vec 3, outerMat (α' x) (β' x) := by
      simp [Mall]
    rw [hsimp, hpart, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => (by decide : Function.Injective p) h),
      Finset.sum_image (fun a _ b _ h => (by decide : Function.Injective q) h)]
  have hMall_ones : Mall.mulVec ones = 0 := by
    rw [hMall_split, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]
    have h1 : (∑ i : Fin 4, (outerMat (α' (p i)) (β' (p i))).mulVec ones) = ones := by
      ext k
      simp only [Finset.sum_apply, outerMat_mulVec, hα'_p, hβ'_p, Pi.smul_apply, smul_eq_mul,
        single_dotProduct, ones, mul_one, one_mul]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h2 : (∑ r : Fin 4, (outerMat (α' (q r)) (β' (q r))).mulVec ones) = ones := by
      have heq : (∑ r : Fin 4, (outerMat (α' (q r)) (β' (q r))).mulVec ones) = ∑ r : Fin 4, α' (q r) :=
        Finset.sum_congr rfl fun r _ => by rw [outerMat_mulVec, hdot_β r, one_smul]
      rw [heq, hsum_α]
    rw [h1, h2, vec_add_self]
  have hones_zero := (rank_eq_full_iff_mulVec_inj Mall).mp hMall_rk ones hMall_ones
  exact one_ne_zero (congr_fun hones_zero 0)

/-! ### Analytic `Type I × Type I` Contradiction (Plane Lemma + `Z_A = Z_B` + `Z_A ≠ Z_B`) -/

/-- Lift a `Vec 3` to a `Vec 4` with leading coordinate `0`. -/
def lift3 (v : Vec 3) : Vec 4 := ![0, v 0, v 1, v 2]

/-- Project a `Vec 4` to its bottom 3 coordinates. -/
def proj3 (v : Vec 4) : Vec 3 := ![v 1, v 2, v 3]

/-- Block-diagonal `4×4` matrix `diag(1, T)` preserving `e₀`. -/
def blockDiag1 (T : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨_ + 1, _⟩ => 0
    | ⟨_ + 1, _⟩, ⟨0, _⟩ => 0
    | ⟨r + 1, hr⟩, ⟨c + 1, hc⟩ => T ⟨r, by omega⟩ ⟨c, by omega⟩

lemma blockDiag1_mulVec_e0 (T : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    (blockDiag1 T).mulVec (Pi.single 0 1) = Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [blockDiag1, Matrix.mulVec, dotProduct, Pi.single_apply]

lemma blockDiag1_mulVec_lift3 (T : Matrix (Fin 3) (Fin 3) (ZMod 2)) (v : Vec 3) :
    (blockDiag1 T).mulVec (lift3 v) = lift3 (T.mulVec v) := by
  ext i; fin_cases i <;>
    simp [blockDiag1, lift3, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]

lemma blockDiag1_rank_four {T : Matrix (Fin 3) (Fin 3) (ZMod 2)} (hT : T.rank = 3) :
    (blockDiag1 T).rank = 4 := by
  rw [rank_eq_full_iff_mulVec_inj]
  intro v hv
  have hv0 : v 0 = 0 := by
    have := congr_fun hv 0
    simpa [blockDiag1, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using this
  have hvp : T.mulVec (proj3 v) = 0 := by
    ext r
    have := congr_fun hv ⟨r.val + 1, by omega⟩
    fin_cases r <;> simpa [blockDiag1, proj3, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_three] using this
  have hv3 := (rank_eq_full_iff_mulVec_inj T).mp hT _ hvp
  ext i; fin_cases i
  · exact hv0
  · exact congr_fun hv3 0
  · exact congr_fun hv3 1
  · exact congr_fun hv3 2

lemma blockDiag1_transpose (T : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    (blockDiag1 T)ᵀ = blockDiag1 Tᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag1]

/-- Canonical `4×4` Type-I cross-block matrix parameterized by `(a, b, c, d)` and `w, r : Vec 3`. -/
def type1Block (a b c d : ZMod 2) (w r : Vec 3) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  outerMat (Pi.single 0 1) (a • Pi.single 0 1 + b • lift3 r) +
  outerMat (lift3 w) (c • Pi.single 0 1 + d • lift3 r)

/-- Any `(ua, va, ub, vb)` with `ua ∧ va = e₀ ∧ lift3 w` (`w ≠ 0`) and `ub ∧ vb = e₀ ∧ lift3 r` (`r ≠ 0`)
produces `outerMat ua vb + outerMat va ub = type1Block a b c d w r` with `a * d + b * c = 1`! -/
lemma crossBlock_eq_type1Block (ua va ub vb : Vec 4) (w r : Vec 3) (hw : w ≠ 0) (hr : r ≠ 0)
    (hA : wedgeMat ua va = wedgeMat (Pi.single 0 1) (lift3 w))
    (hB : wedgeMat ub vb = wedgeMat (Pi.single 0 1) (lift3 r)) :
    ∃ a b c d : ZMod 2, a * d + b * c = 1 ∧
      outerMat ua vb + outerMat va ub = type1Block a b c d w r := by
  -- Every pair (u, v) with wedgeMat u v = wedgeMat e₀ (lift3 w) (w ≠ 0) is a GL₂(𝔽₂) image of (e₀, lift3 w)!
  have hgl2 : ∀ (u v : Vec 4) (z : Vec 3), z ≠ 0 →
      wedgeMat u v = wedgeMat (Pi.single 0 1) (lift3 z) →
      ∃ p q s t : ZMod 2, p * t + q * s = 1 ∧
        u = p • Pi.single 0 1 + q • lift3 z ∧ v = s • Pi.single 0 1 + t • lift3 z := by
    intro u v z hz hwz
    -- First show proj3 u and proj3 v are scalar multiples of z!
    have hrow0 : ∀ k : Fin 3, u 0 * v ⟨k.val + 1, by omega⟩ + v 0 * u ⟨k.val + 1, by omega⟩ = z k := fun k => by
      have := congr_fun (congr_fun hwz 0) ⟨k.val + 1, by omega⟩
      fin_cases k <;> simpa [wedgeMat, Pi.single_apply, lift3] using this
    have hbot : ∀ j k : Fin 3,
        u ⟨j.val + 1, by omega⟩ * v ⟨k.val + 1, by omega⟩ + v ⟨j.val + 1, by omega⟩ * u ⟨k.val + 1, by omega⟩ = 0 := fun j k => by
      have := congr_fun (congr_fun hwz ⟨j.val + 1, by omega⟩) ⟨k.val + 1, by omega⟩
      simpa [wedgeMat, Pi.single_apply, lift3] using this
    -- Pick k₀ with z k₀ = 1!
    have hex_k : ∃ k₀ : Fin 3, z k₀ = 1 := by
      by_contra h; push Not at h; apply hz; ext k
      rcases zmod2_eq_zero_or_one (z k) with h0 | h1
      · exact h0
      · exact (h k h1).elim
    rcases hex_k with ⟨k₀, hk₀⟩
    let p := u 0
    let s := v 0
    let q := u ⟨k₀.val + 1, by omega⟩
    let t := v ⟨k₀.val + 1, by omega⟩
    have hdet : p * t + q * s = 1 := by
      have := hrow0 k₀; rw [hk₀] at this
      calc p * t + q * s = u 0 * v ⟨k₀.val + 1, by omega⟩ + v 0 * u ⟨k₀.val + 1, by omega⟩ := by ring
        _ = 1 := this
    refine ⟨p, q, s, t, hdet, ?_, ?_⟩
    · ext i; fin_cases i
      · simp [p, lift3]
      · have h1 : u 0 * v 1 + v 0 * u 1 = z 0 := hrow0 0
        have h2 : u 1 * t + v 1 * q = 0 := hbot 0 k₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lift3, Pi.single_apply]
        change u 1 = p * (if (1 : Fin 4) = 0 then 1 else 0) + q * z 0
        simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add]
        have heq : (p * t + q * s) * u 1 =
            q * (u 0 * v 1 + v 0 * u 1) + u 0 * (u 1 * t + v 1 * q) := by
          have h2' : (2 : ZMod 2) = 0 := rfl
          calc (p * t + q * s) * u 1
              = (p * t + q * s) * u 1 + 2 * (u 0 * v 1 * q) := by rw [h2', zero_mul, add_zero]
            _ = q * (u 0 * v 1 + v 0 * u 1) + u 0 * (u 1 * t + v 1 * q) := by simp only [p, s]; ring
        rw [hdet, one_mul, h1, h2, mul_zero, add_zero] at heq; exact heq
      · have h1 : u 0 * v 2 + v 0 * u 2 = z 1 := hrow0 1
        have h2 : u 2 * t + v 2 * q = 0 := hbot 1 k₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lift3, Pi.single_apply]
        change u 2 = p * (if (2 : Fin 4) = 0 then 1 else 0) + q * z 1
        simp only [show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add]
        have heq : (p * t + q * s) * u 2 =
            q * (u 0 * v 2 + v 0 * u 2) + u 0 * (u 2 * t + v 2 * q) := by
          have h2' : (2 : ZMod 2) = 0 := rfl
          calc (p * t + q * s) * u 2
              = (p * t + q * s) * u 2 + 2 * (u 0 * v 2 * q) := by rw [h2', zero_mul, add_zero]
            _ = q * (u 0 * v 2 + v 0 * u 2) + u 0 * (u 2 * t + v 2 * q) := by simp only [p, s]; ring
        rw [hdet, one_mul, h1, h2, mul_zero, add_zero] at heq; exact heq
      · have h1 : u 0 * v 3 + v 0 * u 3 = z 2 := hrow0 2
        have h2 : u 3 * t + v 3 * q = 0 := hbot 2 k₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lift3, Pi.single_apply]
        change u 3 = p * (if (3 : Fin 4) = 0 then 1 else 0) + q * z 2
        simp only [show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add]
        have heq : (p * t + q * s) * u 3 =
            q * (u 0 * v 3 + v 0 * u 3) + u 0 * (u 3 * t + v 3 * q) := by
          have h2' : (2 : ZMod 2) = 0 := rfl
          calc (p * t + q * s) * u 3
              = (p * t + q * s) * u 3 + 2 * (u 0 * v 3 * q) := by rw [h2', zero_mul, add_zero]
            _ = q * (u 0 * v 3 + v 0 * u 3) + u 0 * (u 3 * t + v 3 * q) := by simp only [p, s]; ring
        rw [hdet, one_mul, h1, h2, mul_zero, add_zero] at heq; exact heq
    · ext i; fin_cases i
      · simp [s, lift3]
      · have h1 : u 0 * v 1 + v 0 * u 1 = z 0 := hrow0 0
        have h2 : u 1 * t + v 1 * q = 0 := hbot 0 k₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lift3, Pi.single_apply]
        change v 1 = s * (if (1 : Fin 4) = 0 then 1 else 0) + t * z 0
        simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add]
        have heq : (p * t + q * s) * v 1 =
            t * (u 0 * v 1 + v 0 * u 1) + v 0 * (u 1 * t + v 1 * q) := by
          have h2' : (2 : ZMod 2) = 0 := rfl
          calc (p * t + q * s) * v 1
              = (p * t + q * s) * v 1 + 2 * (v 0 * u 1 * t) := by rw [h2', zero_mul, add_zero]
            _ = t * (u 0 * v 1 + v 0 * u 1) + v 0 * (u 1 * t + v 1 * q) := by simp only [p, s]; ring
        rw [hdet, one_mul, h1, h2, mul_zero, add_zero] at heq; exact heq
      · have h1 : u 0 * v 2 + v 0 * u 2 = z 1 := hrow0 1
        have h2 : u 2 * t + v 2 * q = 0 := hbot 1 k₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lift3, Pi.single_apply]
        change v 2 = s * (if (2 : Fin 4) = 0 then 1 else 0) + t * z 1
        simp only [show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add]
        have heq : (p * t + q * s) * v 2 =
            t * (u 0 * v 2 + v 0 * u 2) + v 0 * (u 2 * t + v 2 * q) := by
          have h2' : (2 : ZMod 2) = 0 := rfl
          calc (p * t + q * s) * v 2
              = (p * t + q * s) * v 2 + 2 * (v 0 * u 2 * t) := by rw [h2', zero_mul, add_zero]
            _ = t * (u 0 * v 2 + v 0 * u 2) + v 0 * (u 2 * t + v 2 * q) := by simp only [p, s]; ring
        rw [hdet, one_mul, h1, h2, mul_zero, add_zero] at heq; exact heq
      · have h1 : u 0 * v 3 + v 0 * u 3 = z 2 := hrow0 2
        have h2 : u 3 * t + v 3 * q = 0 := hbot 2 k₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lift3, Pi.single_apply]
        change v 3 = s * (if (3 : Fin 4) = 0 then 1 else 0) + t * z 2
        simp only [show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add]
        have heq : (p * t + q * s) * v 3 =
            t * (u 0 * v 3 + v 0 * u 3) + v 0 * (u 3 * t + v 3 * q) := by
          have h2' : (2 : ZMod 2) = 0 := rfl
          calc (p * t + q * s) * v 3
              = (p * t + q * s) * v 3 + 2 * (v 0 * u 3 * t) := by rw [h2', zero_mul, add_zero]
            _ = t * (u 0 * v 3 + v 0 * u 3) + v 0 * (u 3 * t + v 3 * q) := by simp only [p, s]; ring
        rw [hdet, one_mul, h1, h2, mul_zero, add_zero] at heq; exact heq
  rcases hgl2 ua va w hw hA with ⟨p1, q1, s1, t1, hd1, hua, hva⟩
  rcases hgl2 ub vb r hr hB with ⟨p2, q2, s2, t2, hd2, hub, hvb⟩
  -- Multiply (p1,q1;s1,t1)⁻¹ against (p2,q2;s2,t2):
  let a := p1 * s2 + s1 * p2
  let b := p1 * t2 + s1 * q2
  let c := q1 * s2 + t1 * p2
  let d := q1 * t2 + t1 * q2
  refine ⟨a, b, c, d, ?_, ?_⟩
  · have h2 : (2 : ZMod 2) = 0 := rfl
    calc a * d + b * c
        = (p1 * t1 + q1 * s1) * (p2 * t2 + q2 * s2) +
          2 * (p1 * q1 * s2 * t2 + s1 * t1 * p2 * q2) := by
            simp only [a, b, c, d]; ring
      _ = 1 := by rw [hd1, hd2, h2]; ring
  · rw [hua, hva, hub, hvb]
    ext i j
    simp only [Matrix.add_apply, outerMat, type1Block, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b, c, d]
    ring

private lemma type1_plane_part3 (a b c d : Fin 4 → ZMod 2)
    (hdet : ∀ i : Fin 4, a i * d i + b i * c i = 1)
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (hM_inj : ∀ v : Vec 4, M.mulVec v = 0 → v = 0)
    (h00 : M 0 0 = a 0 + a 1 + a 2 + a 3) (h01 : M 0 1 = b 0 + b 3)
    (h02 : M 0 2 = b 1 + b 3) (h03 : M 0 3 = b 2 + b 3)
    (h10 : M 1 0 = c 0 + c 3) (h11 : M 1 1 = d 0 + d 3) (h12 : M 1 2 = d 3) (h13 : M 1 3 = d 3)
    (h20 : M 2 0 = c 1 + c 3) (h21 : M 2 1 = d 3) (h22 : M 2 2 = d 1 + d 3) (h23 : M 2 3 = d 3)
    (h30 : M 3 0 = c 2 + c 3) (h31 : M 3 1 = d 3) (h32 : M 3 2 = d 3) (h33 : M 3 3 = d 2 + d 3)
    (hd0 : d 0 = 0) (hd1 : d 1 = 1) (hd2 : d 2 = 1) (hd3 : d 3 = 1) :
    a 0 + (b 1 + b 2 + b 3) + (c 1 + c 2 + c 3) = 1 := by
  have hbc0 : b 0 = 1 ∧ c 0 = 1 := by
    have hd := hdet 0; rw [hd0, mul_zero, zero_add] at hd
    rcases zmod2_eq_zero_or_one (b 0) with hb | hb <;> rcases zmod2_eq_zero_or_one (c 0) with hc | hc
    · rw [hb, hc] at hd; exact (zero_ne_one hd).elim
    · rw [hb, hc] at hd; exact (zero_ne_one hd).elim
    · rw [hb, hc] at hd; exact (zero_ne_one hd).elim
    · exact ⟨hb, hc⟩
  have hb0 : b 0 = 1 := hbc0.1
  have hc0 : c 0 = 1 := hbc0.2
  have ha1 : a 1 = b 1 * c 1 + 1 := by
    have h := hdet 1; rw [hd1, mul_one] at h
    calc a 1 = (a 1 + b 1 * c 1) + b 1 * c 1 := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = b 1 * c 1 + 1 := by rw [h]; ring
  have ha2 : a 2 = b 2 * c 2 + 1 := by
    have h := hdet 2; rw [hd2, mul_one] at h
    calc a 2 = (a 2 + b 2 * c 2) + b 2 * c 2 := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = b 2 * c 2 + 1 := by rw [h]; ring
  have ha3 : a 3 = b 3 * c 3 + 1 := by
    have h := hdet 3; rw [hd3, mul_one] at h
    calc a 3 = (a 3 + b 3 * c 3) + b 3 * c 3 := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = b 3 * c 3 + 1 := by rw [h]; ring
  rcases zmod2_eq_zero_or_one (a 0 + (b 1 + b 2 + b 3) + (c 1 + c 2 + c 3)) with hzero | hone
  · exfalso
    have h2 : (2 : ZMod 2) = 0 := rfl
    let v : Vec 4 := ![1, 1 + c 1 + c 2 + c 3, 1 + c 1, 1 + c 2]
    have hv := hM_inj v (by
      ext k; fin_cases k
      · dsimp only
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        change M 0 0 * v 0 + M 0 1 * v 1 + M 0 2 * v 2 + M 0 3 * v 3 = 0
        simp only [v, h00, h01, h02, h03, hb0, ha1, ha2, ha3,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_one]
        calc a 0 + (b 1 * c 1 + 1) + (b 2 * c 2 + 1) + (b 3 * c 3 + 1) +
              (1 + b 3) * (1 + c 1 + c 2 + c 3) + (b 1 + b 3) * (1 + c 1) + (b 2 + b 3) * (1 + c 2)
            = (a 0 + (b 1 + b 2 + b 3) + (c 1 + c 2 + c 3)) +
              2 * (2 + b 1 * c 1 + b 2 * c 2 + b 3 * c 3 + b 3 + b 3 * c 1 + b 3 * c 2) := by ring
          _ = 0 := by rw [hzero, h2]; ring
      · dsimp only
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        change M 1 0 * v 0 + M 1 1 * v 1 + M 1 2 * v 2 + M 1 3 * v 3 = 0
        simp only [v, h10, h11, h12, h13, hc0, hd0, hd3,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, zero_add, one_mul, mul_one]
        calc 1 + c 3 + (1 + c 1 + c 2 + c 3) + (1 + c 1) + (1 + c 2)
            = 2 * (2 + c 1 + c 2 + c 3) := by ring
          _ = 0 := by rw [h2, zero_mul]
      · dsimp only
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        change M 2 0 * v 0 + M 2 1 * v 1 + M 2 2 * v 2 + M 2 3 * v 3 = 0
        simp only [v, h20, h21, h22, h23, hd1, hd3,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, zmod2_add_self, zero_mul, one_mul, mul_one, add_zero]
        calc c 1 + c 3 + (1 + c 1 + c 2 + c 3) + (1 + c 2)
            = 2 * (1 + c 1 + c 2 + c 3) := by ring
          _ = 0 := by rw [h2, zero_mul]
      · dsimp only
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        change M 3 0 * v 0 + M 3 1 * v 1 + M 3 2 * v 2 + M 3 3 * v 3 = 0
        simp only [v, h30, h31, h32, h33, hd2, hd3,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, zmod2_add_self, zero_mul, one_mul, mul_one, add_zero]
        calc c 2 + c 3 + (1 + c 1 + c 2 + c 3) + (1 + c 1)
            = 2 * (1 + c 1 + c 2 + c 3) := by ring
          _ = 0 := by rw [h2, zero_mul])
    exact one_ne_zero (congr_fun hv 0)
  · exact hone

/-- **Standard Plane Lemma for `Type I × Type I`:**
For any 4 tuples `(a_i, b_i, c_i, d_i)` with `a_i d_i + b_i c_i = 1` on a standard affine 2-plane
`w = (e_0, e_1, e_2, e_0+e_1+e_2)` and `r = (e_0, e_1, e_2, e_0+e_1+e_2)` in `Vec 3`, if the sum
`M = ∑ i : Fin 4, type1Block (a i) (b i) (c i) (d i) (stdW i) (stdW i)` has `rank = 4`, then:
1. At most ONE `i : Fin 4` has `d i = 0`.
2. If all four `d i = 1`, then `∑ i, b i = 1 ∧ ∑ i, c i = 1`.
3. If `d 0 = 0` and `d 1 = d 2 = d 3 = 1`, then `a 0 + (b 1 + b 2 + b 3) + (c 1 + c 2 + c 3) = 1`. -/
lemma type1_plane_lemma_std (a b c d : Fin 4 → ZMod 2)
    (hdet : ∀ i : Fin 4, a i * d i + b i * c i = 1)
    (w r : Fin 4 → Vec 3)
    (hw_li : LinearIndependent (ZMod 2) ![w 0, w 1, w 2])
    (hw3 : w 3 = w 0 + w 1 + w 2)
    (hr_li : LinearIndependent (ZMod 2) ![r 0, r 1, r 2])
    (hr3 : r 3 = r 0 + r 1 + r 2)
    (hrk : (∑ i : Fin 4, type1Block (a i) (b i) (c i) (d i) (w i) (r i)).rank = 4) :
    (∀ i j : Fin 4, i ≠ j → d i = 0 → d j = 0 → False) ∧
    ((∀ i : Fin 4, d i = 1) → (∑ i : Fin 4, b i = 1) ∧ (∑ i : Fin 4, c i = 1)) ∧
    (d 0 = 0 → d 1 = 1 → d 2 = 1 → d 3 = 1 →
      a 0 + (b 1 + b 2 + b 3) + (c 1 + c 2 + c 3) = 1) := by
  -- Change coordinates on rows 1..3 (via PW) and cols 1..3 (via PR) to make w = r = ![e0, e1, e2, 111]!
  let QW : Matrix (Fin 3) (Fin 3) (ZMod 2) := fun row col => (![w 0, w 1, w 2] col) row
  have hQW_rk : QW.rank = 3 := by
    rw [rank_eq_full_iff_mulVec_inj]; intro v hv
    have hlin : ∑ col : Fin 3, v col • ![w 0, w 1, w 2] col = 0 := by
      ext row; have := congr_fun hv row; simpa [QW, Matrix.mulVec, dotProduct, mul_comm] using this
    exact funext (Fintype.linearIndependent_iff.mp hw_li v hlin)
  rcases exists_inv_of_rank_eq_full QW hQW_rk with ⟨PW, hPW_rk, hPWQW, _⟩
  let QR : Matrix (Fin 3) (Fin 3) (ZMod 2) := fun row col => (![r 0, r 1, r 2] col) row
  have hQR_rk : QR.rank = 3 := by
    rw [rank_eq_full_iff_mulVec_inj]; intro v hv
    have hlin : ∑ col : Fin 3, v col • ![r 0, r 1, r 2] col = 0 := by
      ext row; have := congr_fun hv row; simpa [QR, Matrix.mulVec, dotProduct, mul_comm] using this
    exact funext (Fintype.linearIndependent_iff.mp hr_li v hlin)
  rcases exists_inv_of_rank_eq_full QR hQR_rk with ⟨PR, hPR_rk, hPRQR, _⟩
  let stdW : Fin 4 → Vec 3 := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]]
  have hPW_w : ∀ i : Fin 4, PW.mulVec (w i) = stdW i := by
    have hbase : ∀ k : Fin 3, PW.mulVec (![w 0, w 1, w 2] k) = Pi.single k 1 := fun k => by
      have hQW_k : QW.mulVec (Pi.single k 1) = ![w 0, w 1, w 2] k := by
        ext row; simp [QW, Matrix.mulVec, dotProduct, Pi.single_apply]
      calc PW.mulVec (![w 0, w 1, w 2] k) = PW.mulVec (QW.mulVec (Pi.single k 1)) := by rw [hQW_k]
        _ = (PW * QW).mulVec (Pi.single k 1) := by rw [Matrix.mulVec_mulVec]
        _ = Pi.single k 1 := by rw [hPWQW, Matrix.one_mulVec]
    have hs0 : (Pi.single (0 : Fin 3) (1 : ZMod 2)) = stdW 0 := by ext k; fin_cases k <;> decide
    have hs1 : (Pi.single (1 : Fin 3) (1 : ZMod 2)) = stdW 1 := by ext k; fin_cases k <;> decide
    have hs2 : (Pi.single (2 : Fin 3) (1 : ZMod 2)) = stdW 2 := by ext k; fin_cases k <;> decide
    intro i; fin_cases i
    · simpa [hs0] using hbase 0
    · simpa [hs1] using hbase 1
    · simpa [hs2] using hbase 2
    · change PW.mulVec (w 3) = stdW 3
      rw [hw3, Matrix.mulVec_add, Matrix.mulVec_add]
      have h0 : PW.mulVec (w 0) = stdW 0 := by simpa [hs0] using hbase 0
      have h1 : PW.mulVec (w 1) = stdW 1 := by simpa [hs1] using hbase 1
      have h2 : PW.mulVec (w 2) = stdW 2 := by simpa [hs2] using hbase 2
      rw [h0, h1, h2]; ext k; fin_cases k <;> decide
  have hPR_r : ∀ i : Fin 4, PR.mulVec (r i) = stdW i := by
    have hbase : ∀ k : Fin 3, PR.mulVec (![r 0, r 1, r 2] k) = Pi.single k 1 := fun k => by
      have hQR_k : QR.mulVec (Pi.single k 1) = ![r 0, r 1, r 2] k := by
        ext row; simp [QR, Matrix.mulVec, dotProduct, Pi.single_apply]
      calc PR.mulVec (![r 0, r 1, r 2] k) = PR.mulVec (QR.mulVec (Pi.single k 1)) := by rw [hQR_k]
        _ = (PR * QR).mulVec (Pi.single k 1) := by rw [Matrix.mulVec_mulVec]
        _ = Pi.single k 1 := by rw [hPRQR, Matrix.one_mulVec]
    have hs0 : (Pi.single (0 : Fin 3) (1 : ZMod 2)) = stdW 0 := by ext k; fin_cases k <;> decide
    have hs1 : (Pi.single (1 : Fin 3) (1 : ZMod 2)) = stdW 1 := by ext k; fin_cases k <;> decide
    have hs2 : (Pi.single (2 : Fin 3) (1 : ZMod 2)) = stdW 2 := by ext k; fin_cases k <;> decide
    intro i; fin_cases i
    · simpa [hs0] using hbase 0
    · simpa [hs1] using hbase 1
    · simpa [hs2] using hbase 2
    · change PR.mulVec (r 3) = stdW 3
      rw [hr3, Matrix.mulVec_add, Matrix.mulVec_add]
      have h0 : PR.mulVec (r 0) = stdW 0 := by simpa [hs0] using hbase 0
      have h1 : PR.mulVec (r 1) = stdW 1 := by simpa [hs1] using hbase 1
      have h2 : PR.mulVec (r 2) = stdW 2 := by simpa [hs2] using hbase 2
      rw [h0, h1, h2]; ext k; fin_cases k <;> decide
  let M : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    ∑ i : Fin 4, type1Block (a i) (b i) (c i) (d i) (stdW i) (stdW i)
  have hM_eq : M = blockDiag1 PW * (∑ i : Fin 4, type1Block (a i) (b i) (c i) (d i) (w i) (r i)) * (blockDiag1 PR)ᵀ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [type1Block, Matrix.mul_add, Matrix.add_mul, mul_outerMat, outerMat_mul,
      Matrix.transpose_transpose, Matrix.mulVec_add, Matrix.mulVec_smul,
      blockDiag1_mulVec_e0, blockDiag1_mulVec_lift3, hPW_w i, hPR_r i]
  have hMrk : M.rank = 4 := by
    rw [hM_eq]
    exact rank_mul_eq_full (rank_mul_eq_full (blockDiag1_rank_four hPW_rk) hrk)
      (rank_transpose_eq_full (blockDiag1_rank_four hPR_rk))
  have hM_inj : ∀ v : Vec 4, M.mulVec v = 0 → v = 0 := (rank_eq_full_iff_mulVec_inj M).mp hMrk
  have hMT_inj : ∀ v : Vec 4, Mᵀ.mulVec v = 0 → v = 0 := (rank_eq_full_iff_vecMul_inj M).mp hMrk
  -- Explicit entries of M:
  have hM_rows :
      (M 0 0 = a 0 + a 1 + a 2 + a 3) ∧ (M 0 1 = b 0 + b 3) ∧ (M 0 2 = b 1 + b 3) ∧ (M 0 3 = b 2 + b 3) ∧
      (M 1 0 = c 0 + c 3) ∧ (M 1 1 = d 0 + d 3) ∧ (M 1 2 = d 3) ∧ (M 1 3 = d 3) ∧
      (M 2 0 = c 1 + c 3) ∧ (M 2 1 = d 3) ∧ (M 2 2 = d 1 + d 3) ∧ (M 2 3 = d 3) ∧
      (M 3 0 = c 2 + c 3) ∧ (M 3 1 = d 3) ∧ (M 3 2 = d 3) ∧ (M 3 3 = d 2 + d 3) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [M, Fin.sum_univ_four, type1Block, Matrix.add_apply, outerMat,
        lift3, stdW, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
        show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide,
        ↓reduceIte, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
  rcases hM_rows with ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩
  have hd0_bc : ∀ i : Fin 4, d i = 0 → b i = 1 ∧ c i = 1 := fun i hdi => by
    have hd := hdet i; rw [hdi, mul_zero, zero_add] at hd
    rcases zmod2_eq_zero_or_one (b i) with hb | hb <;> rcases zmod2_eq_zero_or_one (c i) with hc | hc
    · rw [hb, hc] at hd; exact (zero_ne_one hd).elim
    · rw [hb, hc] at hd; exact (zero_ne_one hd).elim
    · rw [hb, hc] at hd; exact (zero_ne_one hd).elim
    · exact ⟨hb, hc⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: No two distinct i ≠ j have d i = 0 ∧ d j = 0!
    intro i j hij hdi hdj
    have hci := (hd0_bc i hdi).2
    have hcj := (hd0_bc j hdj).2
    have hkill_row : ∀ r : Fin 4, r ≠ 0 → (∀ k : Fin 4, M r k = 0) → False := by
      intro r hr hrow
      have hv := hMT_inj (Pi.single r 1) (by
        ext k; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
        rw [Finset.sum_eq_single r]
        · simp [hrow k]
        · intro t _ htr; simp [Pi.single_eq_of_ne htr]
        · intro h; exact (h (Finset.mem_univ _)).elim)
      have := congr_fun hv r; simp at this
    have hkill_pair : ∀ r1 r2 : Fin 4, r1 ≠ r2 → (∀ k : Fin 4, M r1 k = M r2 k) → False := by
      intro r1 r2 hr12 heq
      have hv := hMT_inj (Pi.single r1 1 + Pi.single r2 1) (by
        ext k
        rw [Matrix.mulVec_add, Pi.add_apply]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
        have hs1 : ∑ t : Fin 4, M t k * (Pi.single r1 (1 : ZMod 2) : Vec 4) t = M r1 k := by
          rw [Finset.sum_eq_single r1]
          · simp
          · intro t _ htr; simp [Pi.single_eq_of_ne htr]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hs2 : ∑ t : Fin 4, M t k * (Pi.single r2 (1 : ZMod 2) : Vec 4) t = M r2 k := by
          rw [Finset.sum_eq_single r2]
          · simp
          · intro t _ htr; simp [Pi.single_eq_of_ne htr]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hs1, hs2, heq k]; exact zmod2_add_self _)
      have := congr_fun hv r1; simp [hr12] at this
    have hpair : (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2) ∨
        (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) ∨
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
      revert hij; fin_cases i <;> fin_cases j <;> decide
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hkill_row 1 (by decide) (fun k => by fin_cases k <;> simp [h10, h11, h12, h13, hdi, hdj, hci, hcj, zmod2_add_self])
    · exact hkill_row 2 (by decide) (fun k => by fin_cases k <;> simp [h20, h21, h22, h23, hdi, hdj, hci, hcj, zmod2_add_self])
    · exact hkill_row 3 (by decide) (fun k => by fin_cases k <;> simp [h30, h31, h32, h33, hdi, hdj, hci, hcj, zmod2_add_self])
    · exact hkill_row 1 (by decide) (fun k => by fin_cases k <;> simp [h10, h11, h12, h13, hdi, hdj, hci, hcj, zmod2_add_self])
    · exact hkill_row 2 (by decide) (fun k => by fin_cases k <;> simp [h20, h21, h22, h23, hdi, hdj, hci, hcj, zmod2_add_self])
    · exact hkill_row 3 (by decide) (fun k => by fin_cases k <;> simp [h30, h31, h32, h33, hdi, hdj, hci, hcj, zmod2_add_self])
    · exact hkill_pair 1 2 (by decide) (fun k => by fin_cases k <;> simp [h10, h11, h12, h13, h20, h21, h22, h23, hdi, hdj, hci, hcj])
    · exact hkill_pair 1 2 (by decide) (fun k => by fin_cases k <;> simp [h10, h11, h12, h13, h20, h21, h22, h23, hdi, hdj, hci, hcj])
    · exact hkill_pair 1 3 (by decide) (fun k => by fin_cases k <;> simp [h10, h11, h12, h13, h30, h31, h32, h33, hdi, hdj, hci, hcj])
    · exact hkill_pair 1 3 (by decide) (fun k => by fin_cases k <;> simp [h10, h11, h12, h13, h30, h31, h32, h33, hdi, hdj, hci, hcj])
    · exact hkill_pair 2 3 (by decide) (fun k => by fin_cases k <;> simp [h20, h21, h22, h23, h30, h31, h32, h33, hdi, hdj, hci, hcj])
    · exact hkill_pair 2 3 (by decide) (fun k => by fin_cases k <;> simp [h20, h21, h22, h23, h30, h31, h32, h33, hdi, hdj, hci, hcj])
  · -- Part 2: If all d i = 1, then ∑ b = 1 and ∑ c = 1!
    intro hd1
    have h2 : (2 : ZMod 2) = 0 := rfl
    constructor
    · rcases zmod2_eq_zero_or_one (∑ i : Fin 4, b i) with h0 | h1
      · exfalso
        have hv := hM_inj ![0, 1, 1, 1] (by
          ext k; fin_cases k
          · dsimp only
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
            change M 0 0 * 0 + M 0 1 * 1 + M 0 2 * 1 + M 0 3 * 1 = 0
            rw [h01, h02, h03, mul_zero, zero_add, mul_one, mul_one, mul_one]
            have hb : b 0 + b 1 + b 2 + b 3 = 0 := by simpa [Fin.sum_univ_four] using h0
            calc b 0 + b 3 + (b 1 + b 3) + (b 2 + b 3)
                = (b 0 + b 1 + b 2 + b 3) + 2 * b 3 := by ring
              _ = 0 := by rw [hb, h2]; ring
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h11, h12, h13, hd1, zmod2_add_self]
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h21, h22, h23, hd1, zmod2_add_self]
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h31, h32, h33, hd1, zmod2_add_self])
        exact one_ne_zero (congr_fun hv 1)
      · exact h1
    · rcases zmod2_eq_zero_or_one (∑ i : Fin 4, c i) with h0 | h1
      · exfalso
        have hv := hMT_inj ![0, 1, 1, 1] (by
          ext k; fin_cases k
          · dsimp only
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
            change M 0 0 * 0 + M 1 0 * 1 + M 2 0 * 1 + M 3 0 * 1 = 0
            rw [h10, h20, h30, mul_zero, zero_add, mul_one, mul_one, mul_one]
            have hc : c 0 + c 1 + c 2 + c 3 = 0 := by simpa [Fin.sum_univ_four] using h0
            calc c 0 + c 3 + (c 1 + c 3) + (c 2 + c 3)
                = (c 0 + c 1 + c 2 + c 3) + 2 * c 3 := by ring
              _ = 0 := by rw [hc, h2]; ring
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h11, h21, h31, hd1, zmod2_add_self]
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h12, h22, h32, hd1, zmod2_add_self]
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h13, h23, h33, hd1, zmod2_add_self])
        exact one_ne_zero (congr_fun hv 1)
      · exact h1
  · -- Part 3: d 0 = 0, d 1 = d 2 = d 3 = 1 ⇒ a 0 + (b 1 + b 2 + b 3) + (c 1 + c 2 + c 3) = 1!
    exact type1_plane_part3 a b c d hdet M hM_inj h00 h01 h02 h03 h10 h11 h12 h13
      h20 h21 h22 h23 h30 h31 h32 h33

private lemma fin4_ext {v : Vec 4} (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 = 0) (h3 : v 3 = 0) : v = 0 := by
  ext i; fin_cases i <;> assumption

private lemma type1Block_00 (a b c d : ZMod 2) (w r : Vec 3) : type1Block a b c d w r 0 0 = a := by
  simp only [type1Block, outerMat, lift3, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.cons_val_zero, ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul, add_zero]
private lemma type1Block_01 (a b c d : ZMod 2) (w r : Vec 3) : type1Block a b c d w r 0 1 = b * r 0 := by
  simp only [type1Block, outerMat, lift3, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, one_mul]
private lemma type1Block_02 (a b c d : ZMod 2) (w r : Vec 3) : type1Block a b c d w r 0 2 = b * r 1 := by
  simp only [type1Block, outerMat, lift3, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, one_mul]
private lemma type1Block_03 (a b c d : ZMod 2) (w r : Vec 3) : type1Block a b c d w r 0 3 = b * r 2 := by
  simp only [type1Block, outerMat, lift3, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, one_mul]
private lemma type1Block_10 (a b c d : ZMod 2) (w r : Vec 3) : type1Block a b c d w r 1 0 = c * w 0 := by
  simp only [type1Block, outerMat, lift3, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add]; ring
private lemma type1Block_20 (a b c d : ZMod 2) (w r : Vec 3) : type1Block a b c d w r 2 0 = c * w 1 := by
  simp only [type1Block, outerMat, lift3, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add]; ring
private lemma type1Block_30 (a b c d : ZMod 2) (w r : Vec 3) : type1Block a b c d w r 3 0 = c * w 2 := by
  simp only [type1Block, outerMat, lift3, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add]; ring
private lemma type1Block_11 (a b c d : ZMod 2) (w r : Vec 3) : type1Block a b c d w r 1 1 = d * w 0 * r 0 := by
  simp only [type1Block, outerMat, lift3, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_mul, zero_add]; ring
private lemma type1Block_12 (a b c d : ZMod 2) (w r : Vec 3) : type1Block a b c d w r 1 2 = d * w 0 * r 1 := by
  simp only [type1Block, outerMat, lift3, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_mul, zero_add]; ring
private lemma type1Block_13 (a b c d : ZMod 2) (w r : Vec 3) : type1Block a b c d w r 1 3 = d * w 0 * r 2 := by
  simp only [type1Block, outerMat, lift3, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    show (1 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_mul, zero_add]; ring
private lemma type1Block_21 (a b c d : ZMod 2) (w r : Vec 3) : type1Block a b c d w r 2 1 = d * w 1 * r 0 := by
  simp only [type1Block, outerMat, lift3, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_mul, zero_add]; ring
private lemma type1Block_22 (a b c d : ZMod 2) (w r : Vec 3) : type1Block a b c d w r 2 2 = d * w 1 * r 1 := by
  simp only [type1Block, outerMat, lift3, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_mul, zero_add]; ring
private lemma type1Block_23 (a b c d : ZMod 2) (w r : Vec 3) : type1Block a b c d w r 2 3 = d * w 1 * r 2 := by
  simp only [type1Block, outerMat, lift3, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_mul, zero_add]; ring
private lemma type1Block_31 (a b c d : ZMod 2) (w r : Vec 3) : type1Block a b c d w r 3 1 = d * w 2 * r 0 := by
  simp only [type1Block, outerMat, lift3, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    show (1 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_mul, zero_add]; ring
private lemma type1Block_32 (a b c d : ZMod 2) (w r : Vec 3) : type1Block a b c d w r 3 2 = d * w 2 * r 1 := by
  simp only [type1Block, outerMat, lift3, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_mul, zero_add]; ring
private lemma type1Block_33 (a b c d : ZMod 2) (w r : Vec 3) : type1Block a b c d w r 3 3 = d * w 2 * r 2 := by
  simp only [type1Block, outerMat, lift3, Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_mul, zero_add]; ring
private lemma type1Block_ij (a b c d : ZMod 2) (w r : Vec 3) (i j : Fin 3) :
    type1Block a b c d w r ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = d * w i * r j := by
  fin_cases i <;> fin_cases j
  · exact type1Block_11 a b c d w r
  · exact type1Block_12 a b c d w r
  · exact type1Block_13 a b c d w r
  · exact type1Block_21 a b c d w r
  · exact type1Block_22 a b c d w r
  · exact type1Block_23 a b c d w r
  · exact type1Block_31 a b c d w r
  · exact type1Block_32 a b c d w r
  · exact type1Block_33 a b c d w r

private lemma type1_diff_zero_3planes_kill
    (a2 b3 b4 b5 b6 b7 c3 c4 c5 c6 c7 : ZMod 2) (p1 q1 : Vec 4)
    (hp1_2 : p1 2 = 0) (hp1_3 : p1 3 = 0)
    (h4567 : (b4 + b5 + b6 + b7 = 1) ∧ (c4 + c5 + c6 + c7 = 1))
    (h2367 : a2 + (b3 + b6 + b7) + (c3 + c6 + c7) = 1)
    (hP0_rk : (outerMat p1 q1 +
      type1Block (b3 * c3 + 1) b3 c3 1 ![1, 1, 0] ![0, 1, 0] +
      type1Block (b5 * c5 + 1) b5 c5 1 ![1, 0, 1] ![0, 0, 1] +
      type1Block (b7 * c7 + 1) b7 c7 1 ![1, 1, 1] ![0, 1, 1]).rank = 4)
    (hP1_rk : (outerMat p1 q1 +
      type1Block (b3 * c3 + 1) b3 c3 1 ![1, 1, 0] ![0, 1, 0] +
      type1Block (b4 * c4 + 1) b4 c4 1 ![0, 0, 1] ![1, 0, 1] +
      type1Block (b6 * c6 + 1) b6 c6 1 ![0, 1, 1] ![1, 1, 1]).rank = 4)
    (hP2_rk : (outerMat p1 q1 +
      type1Block a2 1 1 0 ![0, 1, 0] ![1, 1, 0] +
      type1Block (b5 * c5 + 1) b5 c5 1 ![1, 0, 1] ![0, 0, 1] +
      type1Block (b6 * c6 + 1) b6 c6 1 ![0, 1, 1] ![1, 1, 1]).rank = 4) : False := by
  let P0 := outerMat p1 q1 +
    type1Block (b3 * c3 + 1) b3 c3 1 ![1, 1, 0] ![0, 1, 0] +
    type1Block (b5 * c5 + 1) b5 c5 1 ![1, 0, 1] ![0, 0, 1] +
    type1Block (b7 * c7 + 1) b7 c7 1 ![1, 1, 1] ![0, 1, 1]
  let P1 := outerMat p1 q1 +
    type1Block (b3 * c3 + 1) b3 c3 1 ![1, 1, 0] ![0, 1, 0] +
    type1Block (b4 * c4 + 1) b4 c4 1 ![0, 0, 1] ![1, 0, 1] +
    type1Block (b6 * c6 + 1) b6 c6 1 ![0, 1, 1] ![1, 1, 1]
  let P2 := outerMat p1 q1 +
    type1Block a2 1 1 0 ![0, 1, 0] ![1, 1, 0] +
    type1Block (b5 * c5 + 1) b5 c5 1 ![1, 0, 1] ![0, 0, 1] +
    type1Block (b6 * c6 + 1) b6 c6 1 ![0, 1, 1] ![1, 1, 1]
  have hP0_inj := (rank_eq_full_iff_mulVec_inj P0).mp hP0_rk
  have hP0T_inj := (rank_eq_full_iff_vecMul_inj P0).mp hP0_rk
  have hP1_inj := (rank_eq_full_iff_mulVec_inj P1).mp hP1_rk
  have hP1T_inj := (rank_eq_full_iff_vecMul_inj P1).mp hP1_rk
  have hP2_inj := (rank_eq_full_iff_mulVec_inj P2).mp hP2_rk
  have hP2T_inj := (rank_eq_full_iff_vecMul_inj P2).mp hP2_rk
  have h2 : (2 : ZMod 2) = 0 := rfl
  -- Step A: q1 1 = 1
  have hq1_1 : q1 1 = 1 := by
    rcases zmod2_eq_zero_or_one (q1 1) with h0 | h1
    · exfalso
      have hv := hP0_inj ![0, 1, 0, 0] (fin4_ext
        (by simp [P0, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_01, h0])
        (by simp [P0, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_11, h0])
        (by simp [P0, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_21, h0])
        (by simp [P0, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_31, h0]))
      exact one_ne_zero (congr_fun hv 1)
    · exact h1
  -- Step B: p1 1 = 1
  have hp1_1 : p1 1 = 1 := by
    rcases zmod2_eq_zero_or_one (p1 1) with h0 | h1
    · exfalso
      have hc357 : c3 + c5 + c7 = 1 := by
        rcases zmod2_eq_zero_or_one (c3 + c5 + c7) with hz | ho
        · exfalso
          have hv := hP0T_inj ![0, 1, 0, 0] (fin4_ext
            (by simp [P0, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_10, h0, hz])
            (by simp [P0, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_11, h0])
            (by simp [P0, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_12, h0, zmod2_add_self])
            (by simp [P0, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_13, h0, zmod2_add_self]))
          exact one_ne_zero (congr_fun hv 1)
        · exact ho
      have hc346 : c3 + c4 + c6 = 1 := by
        rcases zmod2_eq_zero_or_one (c3 + c4 + c6) with hz | ho
        · exfalso
          have hv := hP1T_inj ![0, 1, 0, 1] (fin4_ext
            (by simp [P1, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_10, type1Block_30, h0, hp1_3]; rw [← add_assoc]; exact hz)
            (by simp [P1, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_11, type1Block_31, h0, hp1_3, zmod2_add_self])
            (by simp [P1, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_12, type1Block_32, h0, hp1_3, zmod2_add_self])
            (by simp [P1, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_13, type1Block_33, h0, hp1_3, zmod2_add_self]))
          exact one_ne_zero (congr_fun hv 1)
        · exact ho
      have hsum := congr_arg₂ (· + ·) hc357 hc346
      have hl : (c3 + c5 + c7) + (c3 + c4 + c6) = (c4 + c5 + c6 + c7) + 2 * c3 := by ring
      rw [hl, h4567.2, h2, zero_mul, add_zero, zmod2_add_self] at hsum
      exact one_ne_zero hsum
    · exact h1
  -- Step C: q1 3 = 0
  have hq1_3 : q1 3 = 0 := by
    rcases zmod2_eq_zero_or_one (q1 3) with h0 | h1
    · exact h0
    · exfalso
      have hv := hP1_inj ![0, 1, 0, 1] (fin4_ext
        (by
          simp only [P1, outerMat, Matrix.mulVec, dotProduct, Matrix.add_apply, Fin.sum_univ_four,
            type1Block_01, type1Block_03, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hq1_1, h1,
            mul_zero, add_zero, zero_add, mul_one]
          calc p1 0 + b4 + b6 + (p1 0 + b4 + b6) = 2 * (p1 0 + b4 + b6) := by ring
            _ = 0 := by rw [h2, zero_mul])
        (by simp [P1, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_11, type1Block_13, hq1_1, h1, hp1_1, zmod2_add_self])
        (by simp [P1, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_21, type1Block_23, hp1_2, zmod2_add_self])
        (by simp [P1, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_31, type1Block_33, hp1_3, zmod2_add_self]))
      exact one_ne_zero (congr_fun hv 1)
  -- Step D: q1 2 = 0
  have hq1_2 : q1 2 = 0 := by
    rcases zmod2_eq_zero_or_one (q1 2) with h0 | h1
    · exact h0
    · exfalso
      have hv := hP2_inj ![0, 1, 1, 0] (fin4_ext
        (by
          simp only [P2, outerMat, Matrix.mulVec, dotProduct, Matrix.add_apply, Fin.sum_univ_four,
            type1Block_01, type1Block_02, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hq1_1, h1,
            mul_zero, add_zero, zero_add, mul_one]
          calc p1 0 + 1 + b6 + (p1 0 + 1 + b6) = 2 * (p1 0 + 1 + b6) := by ring
            _ = 0 := by rw [h2, zero_mul])
        (by simp [P2, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_11, type1Block_12, hq1_1, h1, hp1_1, zmod2_add_self])
        (by simp [P2, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_21, type1Block_22, hp1_2, zmod2_add_self])
        (by simp [P2, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, type1Block_31, type1Block_32, hp1_3, zmod2_add_self]))
      exact one_ne_zero (congr_fun hv 1)
  have hb7_eq : b7 = b4 + b5 + b6 + 1 := by
    calc b7 = (b4 + b5 + b6 + b7) + (b4 + b5 + b6) := by
            calc b7 = b7 + 2 * (b4 + b5 + b6) := by rw [h2, zero_mul, add_zero]
              _ = _ := by ring
      _ = b4 + b5 + b6 + 1 := by rw [h4567.1]; ring
  have hc7_eq : c7 = c4 + c5 + c6 + 1 := by
    calc c7 = (c4 + c5 + c6 + c7) + (c4 + c5 + c6) := by
            calc c7 = c7 + 2 * (c4 + c5 + c6) := by rw [h2, zero_mul, add_zero]
              _ = _ := by ring
      _ = c4 + c5 + c6 + 1 := by rw [h4567.2]; ring
  have ha2_eq : a2 = 1 + (b3 + b6 + b7) + (c3 + c6 + c7) := by
    calc a2 = (a2 + (b3 + b6 + b7) + (c3 + c6 + c7)) + ((b3 + b6 + b7) + (c3 + c6 + c7)) := by
            calc a2 = a2 + 2 * ((b3 + b6 + b7) + (c3 + c6 + c7)) := by rw [h2, zero_mul, add_zero]
              _ = _ := by ring
      _ = 1 + (b3 + b6 + b7) + (c3 + c6 + c7) := by rw [h2367]; ring
  set p0 := p1 0
  set q0 := q1 0
  rcases zmod2_eq_zero_or_one (b3 + b4 + b6 + p0) with hSb | hSb <;>
    rcases zmod2_eq_zero_or_one (c3 + c4 + c6) with hSc | hSc
  · -- (Sb, Sc) = (0, 0): killed by left kernel ![1, p0, b5 + b7, b3 + b7] of P0!
    have hp0_eq : p0 = b3 + b4 + b6 := by
      calc p0 = (b3 + b4 + b6 + p0) + (b3 + b4 + b6) := by
              calc p0 = p0 + 2 * (b3 + b4 + b6) := by rw [h2, zero_mul, add_zero]
                _ = _ := by ring
        _ = b3 + b4 + b6 := by rw [hSb, zero_add]
    have hc3_eq : c3 = c4 + c6 := by
      calc c3 = (c3 + c4 + c6) + (c4 + c6) := by
              calc c3 = c3 + 2 * (c4 + c6) := by rw [h2, zero_mul, add_zero]
                _ = _ := by ring
        _ = c4 + c6 := by rw [hSc, zero_add]
    have hv := hP0T_inj ![1, p0, b5 + b7, b3 + b7] (fin4_ext
      (by
        simp only [P0, outerMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply,
          Fin.sum_univ_four, type1Block_00, type1Block_10, type1Block_20, type1Block_30,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, hp1_1, hp1_2, hp1_3,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
        change (p0 * q0 + (b3 * c3 + 1) + (b5 * c5 + 1) + (b7 * c7 + 1)) +
          (q0 + c3 + c5 + c7) * p0 + (c3 + c7) * (b5 + b7) + (c5 + c7) * (b3 + b7) = 0
        rw [hb7_eq, hc7_eq, hp0_eq, hc3_eq]
        calc ((b3 + b4 + b6) * q0 + (b3 * (c4 + c6) + 1) + (b5 * c5 + 1) +
              ((b4 + b5 + b6 + 1) * (c4 + c5 + c6 + 1) + 1)) +
            (q0 + (c4 + c6) + c5 + (c4 + c5 + c6 + 1)) * (b3 + b4 + b6) +
            ((c4 + c6) + (c4 + c5 + c6 + 1)) * (b5 + (b4 + b5 + b6 + 1)) +
            (c5 + (c4 + c5 + c6 + 1)) * (b3 + (b4 + b5 + b6 + 1))
            = 2 * (3 + b3 + 2 * b3 * c4 + 2 * b3 * c5 + 2 * b3 * c6 + b3 * q0 + 2 * b4 +
                3 * b4 * c4 + 3 * b4 * c5 + 3 * b4 * c6 + b4 * q0 + 2 * b5 +
                3 * b5 * c4 + 3 * b5 * c5 + 3 * b5 * c6 + 2 * b6 +
                3 * b6 * c4 + 3 * b6 * c5 + 3 * b6 * c6 + b6 * q0 + 2 * c4 + 2 * c5 + 2 * c6) := by ring
          _ = 0 := by rw [h2, zero_mul])
      (by simp [P0, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            type1Block_01, type1Block_11, type1Block_21, type1Block_31,
            hp1_1, hp1_2, hp1_3, hq1_1, p0, zmod2_add_self])
      (by simp [P0, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            type1Block_02, type1Block_12, type1Block_22, type1Block_32, hq1_2, zmod2_add_self])
      (by simp [P0, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            type1Block_03, type1Block_13, type1Block_23, type1Block_33, hq1_3, zmod2_add_self]))
    exact one_ne_zero (congr_fun hv 0)
  · -- (Sb, Sc) = (0, 1): killed by left kernel ![1, p0, b5 + b6 + p0, 1 + b5 + p0] of P2!
    have hp0_eq : p0 = b3 + b4 + b6 := by
      calc p0 = (b3 + b4 + b6 + p0) + (b3 + b4 + b6) := by
              calc p0 = p0 + 2 * (b3 + b4 + b6) := by rw [h2, zero_mul, add_zero]
                _ = _ := by ring
        _ = b3 + b4 + b6 := by rw [hSb, zero_add]
    have hc3_eq : c3 = c4 + c6 + 1 := by
      calc c3 = (c3 + c4 + c6) + (c4 + c6) := by
              calc c3 = c3 + 2 * (c4 + c6) := by rw [h2, zero_mul, add_zero]
                _ = _ := by ring
        _ = c4 + c6 + 1 := by rw [hSc]; ring
    have hv := hP2T_inj ![1, p0, b5 + b6 + p0, 1 + b5 + p0] (fin4_ext
      (by
        simp only [P2, outerMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply,
          Fin.sum_univ_four, type1Block_00, type1Block_10, type1Block_20, type1Block_30,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, hp1_1, hp1_2, hp1_3,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
        change (p0 * q0 + a2 + (b5 * c5 + 1) + (b6 * c6 + 1)) +
          (q0 + c5) * p0 + (1 + c6) * (b5 + b6 + p0) + (c5 + c6) * (1 + b5 + p0) = 0
        rw [ha2_eq, hb7_eq, hc7_eq, hp0_eq, hc3_eq]
        calc ((b3 + b4 + b6) * q0 +
              (1 + (b3 + b6 + (b4 + b5 + b6 + 1)) + ((c4 + c6 + 1) + c6 + (c4 + c5 + c6 + 1))) +
              (b5 * c5 + 1) + (b6 * c6 + 1)) +
            (q0 + c5) * (b3 + b4 + b6) +
            (1 + c6) * (b5 + b6 + (b3 + b4 + b6)) +
            (c5 + c6) * (1 + b5 + (b3 + b4 + b6))
            = 2 * (3 + b3 + b3 * c5 + b3 * c6 + b3 * q0 + b4 + b4 * c5 + b4 * c6 + b4 * q0 +
                b5 + b5 * c5 + b5 * c6 + 2 * b6 + b6 * c5 + 2 * b6 * c6 + b6 * q0 +
                c4 + c5 + 2 * c6) := by ring
          _ = 0 := by rw [h2, zero_mul])
      (by
        simp [P2, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          type1Block_01, type1Block_11, type1Block_21, type1Block_31, hp1_1, hp1_2, hp1_3, hq1_1, p0]
        calc p0 + 1 + b6 + p0 + (b5 + b6 + p0) + (1 + b5 + p0)
            = 2 * (1 + b5 + b6 + 2 * p0) := by ring
          _ = 0 := by rw [h2, zero_mul])
      (by
        simp [P2, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          type1Block_02, type1Block_12, type1Block_22, type1Block_32, hq1_2]
        calc 1 + b6 + (b5 + b6 + p0) + (1 + b5 + p0)
            = 2 * (1 + b5 + b6 + p0) := by ring
          _ = 0 := by rw [h2, zero_mul])
      (by simp [P2, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            type1Block_03, type1Block_13, type1Block_23, type1Block_33, hq1_3, zmod2_add_self]))
    exact one_ne_zero (congr_fun hv 0)
  · -- (Sb, Sc) = (1, 0): killed by left kernel ![1, p0, b5 + b6 + p0, 1 + b5 + p0] of P2!
    have hp0_eq : p0 = b3 + b4 + b6 + 1 := by
      calc p0 = (b3 + b4 + b6 + p0) + (b3 + b4 + b6) := by
              calc p0 = p0 + 2 * (b3 + b4 + b6) := by rw [h2, zero_mul, add_zero]
                _ = _ := by ring
        _ = b3 + b4 + b6 + 1 := by rw [hSb]; ring
    have hc3_eq : c3 = c4 + c6 := by
      calc c3 = (c3 + c4 + c6) + (c4 + c6) := by
              calc c3 = c3 + 2 * (c4 + c6) := by rw [h2, zero_mul, add_zero]
                _ = _ := by ring
        _ = c4 + c6 := by rw [hSc, zero_add]
    have hv := hP2T_inj ![1, p0, b5 + b6 + p0, 1 + b5 + p0] (fin4_ext
      (by
        simp only [P2, outerMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply,
          Fin.sum_univ_four, type1Block_00, type1Block_10, type1Block_20, type1Block_30,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, hp1_1, hp1_2, hp1_3,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
        change (p0 * q0 + a2 + (b5 * c5 + 1) + (b6 * c6 + 1)) +
          (q0 + c5) * p0 + (1 + c6) * (b5 + b6 + p0) + (c5 + c6) * (1 + b5 + p0) = 0
        rw [ha2_eq, hb7_eq, hc7_eq, hp0_eq, hc3_eq]
        calc ((b3 + b4 + b6 + 1) * q0 +
              (1 + (b3 + b6 + (b4 + b5 + b6 + 1)) + ((c4 + c6) + c6 + (c4 + c5 + c6 + 1))) +
              (b5 * c5 + 1) + (b6 * c6 + 1)) +
            (q0 + c5) * (b3 + b4 + b6 + 1) +
            (1 + c6) * (b5 + b6 + (b3 + b4 + b6 + 1)) +
            (c5 + c6) * (1 + b5 + (b3 + b4 + b6 + 1))
            = 2 * (3 + b3 + b3 * c5 + b3 * c6 + b3 * q0 + b4 + b4 * c5 + b4 * c6 + b4 * q0 +
                b5 + b5 * c5 + b5 * c6 + 2 * b6 + b6 * c5 + 2 * b6 * c6 + b6 * q0 +
                c4 + 2 * c5 + 3 * c6 + q0) := by ring
          _ = 0 := by rw [h2, zero_mul])
      (by
        simp [P2, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          type1Block_01, type1Block_11, type1Block_21, type1Block_31, hp1_1, hp1_2, hp1_3, hq1_1, p0]
        calc p0 + 1 + b6 + p0 + (b5 + b6 + p0) + (1 + b5 + p0)
            = 2 * (1 + b5 + b6 + 2 * p0) := by ring
          _ = 0 := by rw [h2, zero_mul])
      (by
        simp [P2, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          type1Block_02, type1Block_12, type1Block_22, type1Block_32, hq1_2]
        calc 1 + b6 + (b5 + b6 + p0) + (1 + b5 + p0)
            = 2 * (1 + b5 + b6 + p0) := by ring
          _ = 0 := by rw [h2, zero_mul])
      (by simp [P2, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            type1Block_03, type1Block_13, type1Block_23, type1Block_33, hq1_3, zmod2_add_self]))
    exact one_ne_zero (congr_fun hv 0)
  · -- (Sb, Sc) = (1, 1): killed by left kernel ![1, p0, b4 + b6, b3 + b6 + p0] of P1!
    have hp0_eq : p0 = b3 + b4 + b6 + 1 := by
      calc p0 = (b3 + b4 + b6 + p0) + (b3 + b4 + b6) := by
              calc p0 = p0 + 2 * (b3 + b4 + b6) := by rw [h2, zero_mul, add_zero]
                _ = _ := by ring
        _ = b3 + b4 + b6 + 1 := by rw [hSb]; ring
    have hc3_eq : c3 = c4 + c6 + 1 := by
      calc c3 = (c3 + c4 + c6) + (c4 + c6) := by
              calc c3 = c3 + 2 * (c4 + c6) := by rw [h2, zero_mul, add_zero]
                _ = _ := by ring
        _ = c4 + c6 + 1 := by rw [hSc]; ring
    have hv := hP1T_inj ![1, p0, b4 + b6, b3 + b6 + p0] (fin4_ext
      (by
        simp only [P1, outerMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.add_apply,
          Fin.sum_univ_four, type1Block_00, type1Block_10, type1Block_20, type1Block_30,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, hp1_1, hp1_2, hp1_3,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
        change (p0 * q0 + (b3 * c3 + 1) + (b4 * c4 + 1) + (b6 * c6 + 1)) +
          (q0 + c3) * p0 + (c3 + c6) * (b4 + b6) + (c4 + c6) * (b3 + b6 + p0) = 0
        rw [hp0_eq, hc3_eq]
        calc ((b3 + b4 + b6 + 1) * q0 + (b3 * (c4 + c6 + 1) + 1) + (b4 * c4 + 1) + (b6 * c6 + 1)) +
            (q0 + (c4 + c6 + 1)) * (b3 + b4 + b6 + 1) +
            ((c4 + c6 + 1) + c6) * (b4 + b6) +
            (c4 + c6) * (b3 + b6 + (b3 + b4 + b6 + 1))
            = 2 * (2 + b3 + 2 * b3 * c4 + 2 * b3 * c6 + b3 * q0 + b4 + 2 * b4 * c4 + 2 * b4 * c6 +
                b4 * q0 + b6 + 2 * b6 * c4 + 3 * b6 * c6 + b6 * q0 + c4 + c6 + q0) := by ring
          _ = 0 := by rw [h2, zero_mul])
      (by
        simp [P1, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          type1Block_01, type1Block_11, type1Block_21, type1Block_31, hp1_1, hp1_2, hp1_3, hq1_1, zmod2_add_self]
        calc p0 + b4 + b6 + p0 + (b4 + b6)
            = 2 * (p0 + b4 + b6) := by ring
          _ = 0 := by rw [h2, zero_mul])
      (by simp [P1, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            type1Block_02, type1Block_12, type1Block_22, type1Block_32, hq1_2, zmod2_add_self])
      (by simp [P1, outerMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            type1Block_03, type1Block_13, type1Block_23, type1Block_33, hq1_3, zmod2_add_self]))
    exact one_ne_zero (congr_fun hv 0)

private lemma type1_case_same_zero (ua' va' ub' vb' : Vec 3 → Vec 4)
    (a b c d : Vec 3 → ZMod 2)
    (hA'_std : ∀ x : Vec 3, wedgeMat (ua' x) (va' x) = wedgeMat (Pi.single 0 1) (lift3 x))
    (hfull' : ∀ (c₀ : ZMod 2) (ℓ : Vec 3), (c₀ ≠ 0 ∨ ℓ ≠ 0) →
      (∑ x : Vec 3, (c₀ + dotProduct ℓ x) • (outerMat (ua' x) (vb' x) + outerMat (va' x) (ub' x))).rank = 4)
    (habcd : ∀ x : Vec 3, x ≠ 0 → x ≠ 0 →
      a x * d x + b x * c x = 1 ∧
      (outerMat (ua' x) (vb' x) + outerMat (va' x) (ub' x)) = type1Block (a x) (b x) (c x) (d x) x (x + 0))
    (hplane_avoid : ∀ (α : Vec 3), α ≠ 0 → dotProduct α 0 = 0 →
      ∀ (pts : Fin 4 → Vec 3), Function.Injective pts → (∀ i : Fin 4, dotProduct α (pts i) = 1) →
        (∀ i j : Fin 4, i ≠ j → d (pts i) = 0 → d (pts j) = 0 → False) ∧
        ((∀ i : Fin 4, d (pts i) = 1) →
          (∑ i : Fin 4, b (pts i) = 1) ∧ (∑ i : Fin 4, c (pts i) = 1)) ∧
        (d (pts 0) = 0 → d (pts 1) = 1 → d (pts 2) = 1 → d (pts 3) = 1 →
          a (pts 0) + (b (pts 1) + b (pts 2) + b (pts 3)) + (c (pts 1) + c (pts 2) + c (pts 3)) = 1))
    (hsum_three_planes : ∀ (α₁ α₂ α₃ : Vec 3), α₁ ≠ 0 → α₂ ≠ 0 → α₃ ≠ 0 →
      dotProduct α₁ 0 = 0 → dotProduct α₂ 0 = 0 → dotProduct α₃ 0 = 0 →
      α₁ + α₂ + α₃ = 0 →
      (∀ x : Vec 3, (dotProduct α₁ x = 1 ∨ dotProduct α₂ x = 1 ∨ dotProduct α₃ x = 1) → d x = 1) →
      False) : False := by
  let X' : Vec 3 → Matrix (Fin 4) (Fin 4) (ZMod 2) := fun x =>
    outerMat (ua' x) (vb' x) + outerMat (va' x) (ub' x)
  by_cases hall1 : ∀ x : Vec 3, x ≠ 0 → d x = 1
  · have hbr0 : ∀ i j : Fin 3, (∑ x : Vec 3, if x = 0 then (0 : Matrix (Fin 4) (Fin 4) (ZMod 2)) else X' x)
        ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = 0 := by
      intro i j
      have hterm : ∀ x : Vec 3, (if x = 0 then (0 : Matrix (Fin 4) (Fin 4) (ZMod 2)) else X' x)
          ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = x i * x j := fun x => by
        by_cases hx : x = 0
        · subst hx; simp
        · simp only [hx, ↓reduceIte]
          have hX : X' x = type1Block (a x) (b x) (c x) (d x) x x := by
            simpa [add_zero] using (habcd x hx hx).2
          rw [hX, type1Block_ij, hall1 x hx, one_mul]
      simp only [Matrix.sum_apply, hterm]
      exact vec3_sum_outer_zero i j
    let Snz : Matrix (Fin 4) (Fin 4) (ZMod 2) := ∑ x : Vec 3, if x = 0 then 0 else X' x
    have hSnz_rk : Snz.rank ≤ 2 := by
      let r0 : Vec 4 := fun j => Snz 0 j
      let c0 : Vec 4 := fun i => if i = 0 then 0 else Snz i 0
      have hEq : Snz = outerMat (Pi.single 0 1) r0 + outerMat c0 (Pi.single 0 1) := by
        have h11 : Snz 1 1 = 0 := hbr0 0 0
        have h12 : Snz 1 2 = 0 := hbr0 0 1
        have h13 : Snz 1 3 = 0 := hbr0 0 2
        have h21 : Snz 2 1 = 0 := hbr0 1 0
        have h22 : Snz 2 2 = 0 := hbr0 1 1
        have h23 : Snz 2 3 = 0 := hbr0 1 2
        have h31 : Snz 3 1 = 0 := hbr0 2 0
        have h32 : Snz 3 2 = 0 := hbr0 2 1
        have h33 : Snz 3 3 = 0 := hbr0 2 2
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [outerMat, r0, c0, h11, h12, h13, h21, h22, h23, h31, h32, h33]
      rw [hEq]
      exact (rank_add_le _ _).trans (Nat.add_le_add (rank_outerMat_le_one _ _) (rank_outerMat_le_one _ _))
    have hX0_rk : (X' 0).rank ≤ 1 := by
      have h0 : wedgeMat (ua' 0) (va' 0) = 0 := by
        rw [hA'_std 0]; ext i j; fin_cases i <;> fin_cases j <;> simp [wedgeMat, lift3]
      have hcol : ua' 0 = 0 ∨ va' 0 = 0 ∨ ua' 0 = va' 0 := (wedgeMat_eq_zero_iff _ _).mp h0
      rcases hcol with h1 | h2 | h3
      · have heq : X' 0 = outerMat (va' 0) (ub' 0) := by ext i j; simp [X', outerMat, h1]
        rw [heq]; exact rank_outerMat_le_one _ _
      · have heq : X' 0 = outerMat (ua' 0) (vb' 0) := by ext i j; simp [X', outerMat, h2]
        rw [heq]; exact rank_outerMat_le_one _ _
      · have heq : X' 0 = outerMat (ua' 0) (vb' 0 + ub' 0) := by
          ext i j; simp only [X', outerMat, Matrix.add_apply, Pi.add_apply, h3, mul_add]
        rw [heq]; exact rank_outerMat_le_one _ _
    have hMall : ∑ x : Vec 3, (1 + dotProduct (0 : Vec 3) x) • X' x = X' 0 + Snz := by
      have h1 : ∑ x : Vec 3, (1 + dotProduct (0 : Vec 3) x) • X' x = ∑ x : Vec 3, X' x := by simp
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Vec 3))]
      congr 1
      simp only [Snz, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Vec 3 => x = 0)]
      have hzero : ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => x = 0),
          (if x = 0 then (0 : Matrix (Fin 4) (Fin 4) (ZMod 2)) else X' x) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
      rw [hzero, zero_add]
      have hfilt : Finset.univ.filter (fun x : Vec 3 => ¬ x = 0) = Finset.univ.erase (0 : Vec 3) := by
        ext x; simp
      rw [hfilt]
      exact (Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]).symm
    have hrk4 := hfull' 1 0 (Or.inl one_ne_zero)
    change (∑ x : Vec 3, (1 + dotProduct (0 : Vec 3) x) • X' x).rank = 4 at hrk4
    rw [hMall] at hrk4
    have hle3 : (X' 0 + Snz).rank ≤ 3 := (rank_add_le _ _).trans (by omega)
    omega
  · push Not at hall1
    rcases hall1 with ⟨x₀, hx₀_ne, hdx₀_ne1⟩
    have hdx₀ : d x₀ = 0 := by
      rcases zmod2_eq_zero_or_one (d x₀) with h0 | h1
      · exact h0
      · exact (hdx₀_ne1 h1).elim
    have hother_d1 : ∀ x : Vec 3, x ≠ 0 → x ≠ x₀ → d x = 1 := by
      intro x hx0 hxx0
      rcases zmod2_eq_zero_or_one (d x) with h0 | h1
      · exfalso
        rcases vec3_exists_common_plane x x₀ hx0 hx₀_ne hxx0 with ⟨α, hα, hαx, hαx0⟩
        have hcard4 : (Finset.univ.filter fun y : Vec 3 => dotProduct α y = 1).card = 4 :=
          vec3_plane_card α hα
        let e4 : Fin 4 ≃ {y : Vec 3 // y ∈ Finset.univ.filter (fun y : Vec 3 => dotProduct α y = 1)} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard4])).symm
        let pts : Fin 4 → Vec 3 := fun i => (e4 i).val
        have hinj : Function.Injective pts := fun i j h => e4.injective (Subtype.ext h)
        have hpts : ∀ i : Fin 4, dotProduct α (pts i) = 1 := fun i => (Finset.mem_filter.mp (e4 i).2).2
        let i1 : Fin 4 := e4.symm ⟨x, by simp [hαx]⟩
        let i2 : Fin 4 := e4.symm ⟨x₀, by simp [hαx0]⟩
        have hi1 : pts i1 = x := by simp [pts, i1]
        have hi2 : pts i2 = x₀ := by simp [pts, i2]
        have hne_i : i1 ≠ i2 := fun h => hxx0 (by rw [← hi1, ← hi2, h])
        exact (hplane_avoid α hα (by rw [dotProduct_zero]) pts hinj hpts).1 i1 i2 hne_i
          (by rw [hi1]; exact h0) (by rw [hi2]; exact hdx₀)
      · exact h1
    rcases vec3_exists_orth_triple x₀ hx₀_ne with ⟨α₁, α₂, α₃, h1, h2, h3, ho1, ho2, ho3, hsum⟩
    exact hsum_three_planes α₁ α₂ α₃ h1 h2 h3
      (by rw [dotProduct_zero]) (by rw [dotProduct_zero]) (by rw [dotProduct_zero])
      hsum (fun x hx => hother_d1 x
        (by intro h0; rcases hx with h | h | h <;> (rw [h0, dotProduct_zero] at h; exact zero_ne_one h))
        (by intro h0; rcases hx with h | h | h <;> (rw [h0] at h; simp [ho1, ho2, ho3] at h)))

private lemma type1_case_diff_zero (ua' va' ub' vb' : Vec 3 → Vec 4)
    (zB1 : Vec 3) (hzB : zB1 ≠ 0)
    (a b c d : Vec 3 → ZMod 2)
    (hA'_std : ∀ x : Vec 3, wedgeMat (ua' x) (va' x) = wedgeMat (Pi.single 0 1) (lift3 x))
    (hB'_std : ∀ x : Vec 3, wedgeMat (ub' x) (vb' x) = wedgeMat (Pi.single 0 1) (lift3 (x + zB1)))
    (hfull' : ∀ (c₀ : ZMod 2) (ℓ : Vec 3), (c₀ ≠ 0 ∨ ℓ ≠ 0) →
      (∑ x : Vec 3, (c₀ + dotProduct ℓ x) • (outerMat (ua' x) (vb' x) + outerMat (va' x) (ub' x))).rank = 4)
    (habcd : ∀ x : Vec 3, x ≠ 0 → x ≠ zB1 →
      a x * d x + b x * c x = 1 ∧
      (outerMat (ua' x) (vb' x) + outerMat (va' x) (ub' x)) = type1Block (a x) (b x) (c x) (d x) x (x + zB1))
    (hplane_avoid : ∀ (α : Vec 3), α ≠ 0 → dotProduct α zB1 = 0 →
      ∀ (pts : Fin 4 → Vec 3), Function.Injective pts → (∀ i : Fin 4, dotProduct α (pts i) = 1) →
        (∀ i j : Fin 4, i ≠ j → d (pts i) = 0 → d (pts j) = 0 → False) ∧
        ((∀ i : Fin 4, d (pts i) = 1) →
          (∑ i : Fin 4, b (pts i) = 1) ∧ (∑ i : Fin 4, c (pts i) = 1)) ∧
        (d (pts 0) = 0 → d (pts 1) = 1 → d (pts 2) = 1 → d (pts 3) = 1 →
          a (pts 0) + (b (pts 1) + b (pts 2) + b (pts 3)) + (c (pts 1) + c (pts 2) + c (pts 3)) = 1))
    (hsum_three_planes : ∀ (α₁ α₂ α₃ : Vec 3), α₁ ≠ 0 → α₂ ≠ 0 → α₃ ≠ 0 →
      dotProduct α₁ zB1 = 0 → dotProduct α₂ zB1 = 0 → dotProduct α₃ zB1 = 0 →
      α₁ + α₂ + α₃ = 0 →
      (∀ x : Vec 3, (dotProduct α₁ x = 1 ∨ dotProduct α₂ x = 1 ∨ dotProduct α₃ x = 1) → d x = 1) →
      False) : False := by
  let X' : Vec 3 → Matrix (Fin 4) (Fin 4) (ZMod 2) := fun x =>
    outerMat (ua' x) (vb' x) + outerMat (va' x) (ub' x)
  have hex_d0 : ∃ x₀ : Vec 3, x₀ ≠ 0 ∧ x₀ ≠ zB1 ∧ d x₀ = 0 := by
    by_contra hall; push Not at hall
    have hd1 : ∀ x : Vec 3, x ≠ 0 → x ≠ zB1 → d x = 1 := fun x h1 h2 => by
      rcases zmod2_eq_zero_or_one (d x) with h0 | h1'
      · exact (hall x h1 h2 h0).elim
      · exact h1'
    rcases vec3_exists_orth_triple zB1 hzB with ⟨α₁, α₂, α₃, h1, h2, h3, ho1, ho2, ho3, hsum⟩
    exact hsum_three_planes α₁ α₂ α₃ h1 h2 h3 ho1 ho2 ho3 hsum (fun x hx => hd1 x
      (by intro h0; rcases hx with h | h | h <;> (rw [h0, dotProduct_zero] at h; exact zero_ne_one h))
      (by intro h0; rcases hx with h | h | h <;> (rw [h0] at h; simp [ho1, ho2, ho3] at h)))
  rcases hex_d0 with ⟨x₀, hx₀_ne0, hx₀_nez, hdx₀⟩
  have hother_d1 : ∀ y : Vec 3, y ≠ 0 → y ≠ zB1 → y ≠ x₀ → d y = 1 := by
    intro y hy0 hyz hyx0
    rcases zmod2_eq_zero_or_one (d y) with h0 | h1
    · exfalso
      rcases vec3_exists_common_plane_orth zB1 y x₀ hzB hy0 hyz hx₀_ne0 hx₀_nez hyx0 with ⟨α, hα, hαz, hαy, hαx0⟩
      have hcard4 : (Finset.univ.filter fun w : Vec 3 => dotProduct α w = 1).card = 4 :=
        vec3_plane_card α hα
      let e4 : Fin 4 ≃ {w : Vec 3 // w ∈ Finset.univ.filter (fun w : Vec 3 => dotProduct α w = 1)} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard4])).symm
      let pts : Fin 4 → Vec 3 := fun i => (e4 i).val
      have hinj : Function.Injective pts := fun i j h => e4.injective (Subtype.ext h)
      have hpts : ∀ i : Fin 4, dotProduct α (pts i) = 1 := fun i => (Finset.mem_filter.mp (e4 i).2).2
      let i1 : Fin 4 := e4.symm ⟨y, by simp [hαy]⟩
      let i2 : Fin 4 := e4.symm ⟨x₀, by simp [hαx0]⟩
      have hi1 : pts i1 = y := by simp [pts, i1]
      have hi2 : pts i2 = x₀ := by simp [pts, i2]
      have hne_i : i1 ≠ i2 := fun h => hyx0 (by rw [← hi1, ← hi2, h])
      exact (hplane_avoid α hα hαz pts hinj hpts).1 i1 i2 hne_i
        (by rw [hi1]; exact h0) (by rw [hi2]; exact hdx₀)
    · exact h1
  rcases exists_invMat_map_two (n := 3) (by omega) zB1 x₀ hzB hx₀_ne0 hx₀_nez.symm with ⟨Si, hSi_rk, hSi_z, hSi_x0⟩
  rcases exists_inv_of_rank_eq_full Si hSi_rk with ⟨S, hS_rk, hSSi, hSiS⟩
  have hSi_z0 : Si.mulVec zB1 = Pi.single 0 1 := hSi_z
  have hSi_x01 : Si.mulVec x₀ = Pi.single 1 1 := hSi_x0
  have hS_e0 : S.mulVec ![1, 0, 0] = zB1 := by
    have he0 : (![1, 0, 0] : Vec 3) = Pi.single 0 1 := by ext k; fin_cases k <;> decide
    rw [he0, ← hSi_z0, Matrix.mulVec_mulVec, hSSi, Matrix.one_mulVec]
  have hS_e1 : S.mulVec ![0, 1, 0] = x₀ := by
    have he1 : (![0, 1, 0] : Vec 3) = Pi.single 1 1 := by ext k; fin_cases k <;> decide
    rw [he1, ← hSi_x01, Matrix.mulVec_mulVec, hSSi, Matrix.one_mulVec]
  let Y : Vec 3 → Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    fun x => blockDiag1 Si * X' (S.mulVec x) * (blockDiag1 Si)ᵀ
  have hY_full : ∀ (α : Vec 3), α ≠ 0 → (∑ x : Vec 3, dotProduct α x • Y x).rank = 4 := by
    intro α hα
    let α' : Vec 3 := Siᵀ.mulVec α
    have hα'_ne : α' ≠ 0 := by intro h0; exact hα ((rank_eq_full_iff_vecMul_inj Si).mp hSi_rk α h0)
    have hsum_eq : ∑ x : Vec 3, dotProduct α x • Y x =
        blockDiag1 Si * (∑ y : Vec 3, (0 + dotProduct α' y) • X' y) * (blockDiag1 Si)ᵀ := by
      have hbij : Function.Bijective (fun x : Vec 3 => S.mulVec x) :=
        Finite.injective_iff_bijective.mp (by
          intro u v huv
          dsimp only at huv
          have h0 : S.mulVec (u + v) = 0 := by rw [Matrix.mulVec_add, huv, vec_add_self]
          have := (rank_eq_full_iff_mulVec_inj S).mp hS_rk _ h0
          calc u = (u + v) + v := by rw [add_assoc, vec_add_self, add_zero]
            _ = v := by rw [this, zero_add])
      let eS : Vec 3 ≃ Vec 3 := Equiv.ofBijective (fun x => S.mulVec x) hbij
      conv_rhs => rw [← Equiv.sum_comp eS]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hdot : dotProduct α' (S.mulVec x) = dotProduct α x := by
        simp only [α']
        rw [← dotProduct_mulVec_eq, Matrix.mulVec_mulVec, hSiS, Matrix.one_mulVec]
      simp only [eS, Equiv.ofBijective_apply, zero_add, hdot, Y, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsum_eq]
    exact rank_mul_eq_full (rank_mul_eq_full (blockDiag1_rank_four hSi_rk) (hfull' 0 α' (Or.inr hα'_ne)))
      (rank_transpose_eq_full (blockDiag1_rank_four hSi_rk))
  let pt : Fin 8 → Vec 3
    | ⟨0, _⟩ => ![0, 0, 0]
    | ⟨1, _⟩ => ![1, 0, 0]
    | ⟨2, _⟩ => ![0, 1, 0]
    | ⟨3, _⟩ => ![1, 1, 0]
    | ⟨4, _⟩ => ![0, 0, 1]
    | ⟨5, _⟩ => ![1, 0, 1]
    | ⟨6, _⟩ => ![0, 1, 1]
    | ⟨7, _⟩ => ![1, 1, 1]
  have hY_block : ∀ x : Vec 3, x ≠ ![0, 0, 0] → x ≠ ![1, 0, 0] →
      Y x = type1Block (a (S.mulVec x)) (b (S.mulVec x)) (c (S.mulVec x)) (d (S.mulVec x)) x (x + ![1, 0, 0]) := by
    intro x hx0 hx1
    have hSx0 : S.mulVec x ≠ 0 := by
      intro h0; apply hx0
      have := (rank_eq_full_iff_mulVec_inj S).mp hS_rk x h0
      rw [this]; ext k; fin_cases k <;> rfl
    have hSxz : S.mulVec x ≠ zB1 := by
      intro h; apply hx1
      have h0 : S.mulVec (x + ![1, 0, 0]) = 0 := by rw [Matrix.mulVec_add, h, hS_e0, vec_add_self]
      have := (rank_eq_full_iff_mulVec_inj S).mp hS_rk _ h0
      calc x = (x + ![1, 0, 0]) + ![1, 0, 0] := by rw [add_assoc, vec_add_self, add_zero]
        _ = ![1, 0, 0] := by rw [this, zero_add]
    have hX : X' (S.mulVec x) = type1Block (a (S.mulVec x)) (b (S.mulVec x)) (c (S.mulVec x))
        (d (S.mulVec x)) (S.mulVec x) (S.mulVec x + zB1) := (habcd (S.mulVec x) hSx0 hSxz).2
    have h1 : Si.mulVec (S.mulVec x) = x := by rw [Matrix.mulVec_mulVec, hSiS, Matrix.one_mulVec]
    have h2 : Si.mulVec (S.mulVec x + zB1) = x + ![1, 0, 0] := by
      rw [Matrix.mulVec_add, h1, hSi_z0]; congr 1; ext k; fin_cases k <;> decide
    simp only [Y, hX, type1Block, Matrix.mul_add, Matrix.add_mul, mul_outerMat, outerMat_mul,
      Matrix.transpose_transpose, Matrix.mulVec_add, Matrix.mulVec_smul,
      blockDiag1_mulVec_e0, blockDiag1_mulVec_lift3, h1, h2]
  have hY1_form : ∃ p1 q1 : Vec 4, p1 2 = 0 ∧ p1 3 = 0 ∧ Y ![1, 0, 0] = outerMat p1 q1 := by
    have hB_z1 : wedgeMat (ub' zB1) (vb' zB1) = 0 := by
      rw [hB'_std zB1, vec_add_self]; ext i j; fin_cases i <;> fin_cases j <;> simp [wedgeMat, lift3]
    have hcol : ub' zB1 = 0 ∨ vb' zB1 = 0 ∨ ub' zB1 = vb' zB1 := (wedgeMat_eq_zero_iff _ _).mp hB_z1
    let ua1 := (blockDiag1 Si).mulVec (ua' zB1)
    let va1 := (blockDiag1 Si).mulVec (va' zB1)
    have hwm1 : wedgeMat ua1 va1 = wedgeMat (Pi.single 0 1) (lift3 ![1, 0, 0]) := by
      have hSi_z' : Si.mulVec zB1 = ![1, 0, 0] := by
        rw [hSi_z0]; ext k; fin_cases k <;> decide
      calc wedgeMat ua1 va1
          = blockDiag1 Si * wedgeMat (ua' zB1) (va' zB1) * (blockDiag1 Si)ᵀ :=
              (mul_wedgeMat_mul_transpose (blockDiag1 Si) (ua' zB1) (va' zB1)).symm
        _ = blockDiag1 Si * wedgeMat (Pi.single 0 1) (lift3 zB1) * (blockDiag1 Si)ᵀ := by rw [hA'_std zB1]
        _ = wedgeMat (Pi.single 0 1) (lift3 ![1, 0, 0]) := by
              rw [mul_wedgeMat_mul_transpose, blockDiag1_mulVec_e0, blockDiag1_mulVec_lift3, hSi_z']
    have hcoords23 : ua1 2 = 0 ∧ ua1 3 = 0 ∧ va1 2 = 0 ∧ va1 3 = 0 := by
      have hne1 : wedgeMat ua1 va1 ≠ 0 := by
        rw [hwm1]; intro h0
        have := congr_fun (congr_fun h0 0) 1; simp [wedgeMat, lift3] at this
      have hkill2 : (wedgeMat ua1 va1).mulVec (Pi.single 2 1) = 0 := by
        rw [hwm1]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, wedgeMat, lift3, Pi.single_apply]
      have hkill3 : (wedgeMat ua1 va1).mulVec (Pi.single 3 1) = 0 := by
        rw [hwm1]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, wedgeMat, lift3, Pi.single_apply]
      have h2' := wedgeMat_mulVec_eq_zero_of_ne ua1 va1 (Pi.single 2 1) hne1 hkill2
      have h3' := wedgeMat_mulVec_eq_zero_of_ne ua1 va1 (Pi.single 3 1) hne1 hkill3
      exact ⟨by simpa [dotProduct_single] using h2'.1, by simpa [dotProduct_single] using h3'.1,
             by simpa [dotProduct_single] using h2'.2, by simpa [dotProduct_single] using h3'.2⟩
    have hY1_eq : Y ![1, 0, 0] = blockDiag1 Si * X' zB1 * (blockDiag1 Si)ᵀ := by simp only [Y, hS_e0]
    rcases hcol with h1 | h2 | h3
    · refine ⟨ua1, (blockDiag1 Si).mulVec (vb' zB1), hcoords23.1, hcoords23.2.1, ?_⟩
      have hX1 : X' zB1 = outerMat (ua' zB1) (vb' zB1) := by ext i j; simp [X', outerMat, h1]
      rw [hY1_eq, hX1, mul_outerMat, outerMat_mul, Matrix.transpose_transpose]
    · refine ⟨va1, (blockDiag1 Si).mulVec (ub' zB1), hcoords23.2.2.1, hcoords23.2.2.2, ?_⟩
      have hX1 : X' zB1 = outerMat (va' zB1) (ub' zB1) := by ext i j; simp [X', outerMat, h2]
      rw [hY1_eq, hX1, mul_outerMat, outerMat_mul, Matrix.transpose_transpose]
    · refine ⟨ua1 + va1, (blockDiag1 Si).mulVec (vb' zB1),
        by simp [hcoords23.1, hcoords23.2.2.1], by simp [hcoords23.2.1, hcoords23.2.2.2], ?_⟩
      have hX1 : X' zB1 = outerMat (ua' zB1 + va' zB1) (vb' zB1) := by
        ext i j; simp only [X', outerMat, Matrix.add_apply, Pi.add_apply, h3, add_mul]
      rw [hY1_eq, hX1, mul_outerMat, outerMat_mul, Matrix.transpose_transpose, Matrix.mulVec_add]
  rcases hY1_form with ⟨p1, q1, hp1_2, hp1_3, hY1⟩
  let a2 := a (S.mulVec (pt 2))
  let b3 := b (S.mulVec (pt 3)); let c3 := c (S.mulVec (pt 3))
  let b4 := b (S.mulVec (pt 4)); let c4 := c (S.mulVec (pt 4))
  let b5 := b (S.mulVec (pt 5)); let c5 := c (S.mulVec (pt 5))
  let b6 := b (S.mulVec (pt 6)); let c6 := c (S.mulVec (pt 6))
  let b7 := b (S.mulVec (pt 7)); let c7 := c (S.mulVec (pt 7))
  have hd2 : d (S.mulVec (pt 2)) = 0 := by simpa [pt, hS_e1] using hdx₀
  have hpt_d1 : ∀ k : Fin 8, 3 ≤ k.val → d (S.mulVec (pt k)) = 1 := by
    intro k hk
    have hcases : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
      rcases k with ⟨kv, hkl⟩
      have : kv = 3 ∨ kv = 4 ∨ kv = 5 ∨ kv = 6 ∨ kv = 7 := by dsimp only at hk; omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
    have hkne0 : pt k ≠ ![0, 0, 0] := by rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
    have hkne1 : pt k ≠ ![1, 0, 0] := by rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
    have hkne2 : pt k ≠ ![0, 1, 0] := by rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
    apply hother_d1
    · intro h0; apply hkne0
      have := (rank_eq_full_iff_mulVec_inj S).mp hS_rk (pt k) h0
      rw [this]; ext i; fin_cases i <;> rfl
    · intro h; apply hkne1
      have h0 : S.mulVec (pt k + ![1, 0, 0]) = 0 := by rw [Matrix.mulVec_add, h, hS_e0, vec_add_self]
      have := (rank_eq_full_iff_mulVec_inj S).mp hS_rk _ h0
      calc pt k = (pt k + ![1, 0, 0]) + ![1, 0, 0] := by rw [add_assoc, vec_add_self, add_zero]
        _ = ![1, 0, 0] := by rw [this, zero_add]
    · intro h; apply hkne2
      have h0 : S.mulVec (pt k + ![0, 1, 0]) = 0 := by rw [Matrix.mulVec_add, h, hS_e1, vec_add_self]
      have := (rank_eq_full_iff_mulVec_inj S).mp hS_rk _ h0
      calc pt k = (pt k + ![0, 1, 0]) + ![0, 1, 0] := by rw [add_assoc, vec_add_self, add_zero]
        _ = ![0, 1, 0] := by rw [this, zero_add]
  have hdet_k : ∀ k : Fin 8, 2 ≤ k.val →
      a (S.mulVec (pt k)) * d (S.mulVec (pt k)) + b (S.mulVec (pt k)) * c (S.mulVec (pt k)) = 1 := by
    intro k hk
    have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
      rcases k with ⟨kv, hkl⟩
      have : kv = 2 ∨ kv = 3 ∨ kv = 4 ∨ kv = 5 ∨ kv = 6 ∨ kv = 7 := by dsimp only at hk; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hkne0 : pt k ≠ ![0, 0, 0] := by rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hkne1 : pt k ≠ ![1, 0, 0] := by rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (habcd (S.mulVec (pt k)) ?_ ?_).1
    · intro h0; apply hkne0
      have := (rank_eq_full_iff_mulVec_inj S).mp hS_rk (pt k) h0
      rw [this]; ext i; fin_cases i <;> rfl
    · intro h; apply hkne1
      have h0 : S.mulVec (pt k + ![1, 0, 0]) = 0 := by rw [Matrix.mulVec_add, h, hS_e0, vec_add_self]
      have := (rank_eq_full_iff_mulVec_inj S).mp hS_rk _ h0
      calc pt k = (pt k + ![1, 0, 0]) + ![1, 0, 0] := by rw [add_assoc, vec_add_self, add_zero]
        _ = ![1, 0, 0] := by rw [this, zero_add]
  have hbc2 : b (S.mulVec (pt 2)) = 1 ∧ c (S.mulVec (pt 2)) = 1 := by
    have h := hdet_k 2 (by decide); rw [hd2, mul_zero, zero_add] at h
    rcases zmod2_eq_zero_or_one (b (S.mulVec (pt 2))) with hb | hb <;>
      rcases zmod2_eq_zero_or_one (c (S.mulVec (pt 2))) with hc | hc
    · rw [hb, hc] at h; exact (zero_ne_one h).elim
    · rw [hb, hc] at h; exact (zero_ne_one h).elim
    · rw [hb, hc] at h; exact (zero_ne_one h).elim
    · exact ⟨hb, hc⟩
  have ha_k : ∀ k : Fin 8, 3 ≤ k.val →
      a (S.mulVec (pt k)) = b (S.mulVec (pt k)) * c (S.mulVec (pt k)) + 1 := by
    intro k hk
    have h := hdet_k k (by omega); rw [hpt_d1 k hk, mul_one] at h
    calc a (S.mulVec (pt k))
        = (a (S.mulVec (pt k)) + b (S.mulVec (pt k)) * c (S.mulVec (pt k))) + b (S.mulVec (pt k)) * c (S.mulVec (pt k)) := by
            rw [add_assoc, zmod2_add_self, add_zero]
      _ = b (S.mulVec (pt k)) * c (S.mulVec (pt k)) + 1 := by rw [h]; ring
  have hplane_Y : ∀ (α : Vec 3) (i0 i1 i2 i3 : Fin 8), α ≠ 0 →
      (Finset.univ.filter fun x : Vec 3 => dotProduct α x = 1) = {pt i0, pt i1, pt i2, pt i3} →
      i0 ≠ i1 → i0 ≠ i2 → i0 ≠ i3 → i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
      (Y (pt i0) + Y (pt i1) + Y (pt i2) + Y (pt i3)).rank = 4 := by
    intro α i0 i1 i2 i3 hα hfilt h01 h02 h03 h12 h13 h23
    have hpt_inj : Function.Injective pt := by decide
    have hsum : ∑ x : Vec 3, dotProduct α x • Y x = Y (pt i0) + Y (pt i1) + Y (pt i2) + Y (pt i3) := by
      calc ∑ x : Vec 3, dotProduct α x • Y x
          = ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => dotProduct α x = 1), dotProduct α x • Y x := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Vec 3 => dotProduct α x = 1)]
              have h0 : ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => ¬ dotProduct α x = 1), dotProduct α x • Y x = 0 :=
                Finset.sum_eq_zero fun x hx => by
                  rcases zmod2_eq_zero_or_one (dotProduct α x) with h0 | h1
                  · simp [h0]
                  · exact ((Finset.mem_filter.mp hx).2 h1).elim
              rw [h0, add_zero]
        _ = ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => dotProduct α x = 1), Y x :=
              Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
        _ = ∑ x ∈ ({pt i0, pt i1, pt i2, pt i3} : Finset (Vec 3)), Y x := by rw [hfilt]
        _ = Y (pt i0) + Y (pt i1) + Y (pt i2) + Y (pt i3) := by
              rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
              · abel
              · simp [hpt_inj.ne h23]
              · simp [hpt_inj.ne h12, hpt_inj.ne h13]
              · simp [hpt_inj.ne h01, hpt_inj.ne h02, hpt_inj.ne h03]
    rw [← hsum]; exact hY_full α hα
  have h4567 : (b4 + b5 + b6 + b7 = 1) ∧ (c4 + c5 + c6 + c7 = 1) := by
    have hrk4567 := hplane_Y ![0, 0, 1] 4 5 6 7 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    let idx4 : Fin 4 → Fin 8 := ![4, 5, 6, 7]
    have hsum_eq : ∑ i : Fin 4, type1Block (a (S.mulVec (pt (idx4 i)))) (b (S.mulVec (pt (idx4 i))))
        (c (S.mulVec (pt (idx4 i)))) (d (S.mulVec (pt (idx4 i)))) (pt (idx4 i)) (pt (idx4 i) + ![1, 0, 0]) =
        Y (pt 4) + Y (pt 5) + Y (pt 6) + Y (pt 7) := by
      simp only [Fin.sum_univ_four, idx4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [← hY_block (pt 4) (by decide) (by decide), ← hY_block (pt 5) (by decide) (by decide),
          ← hY_block (pt 6) (by decide) (by decide), ← hY_block (pt 7) (by decide) (by decide)]
    have hpl := (type1_plane_lemma_std
      (fun i => a (S.mulVec (pt (idx4 i)))) (fun i => b (S.mulVec (pt (idx4 i))))
      (fun i => c (S.mulVec (pt (idx4 i)))) (fun i => d (S.mulVec (pt (idx4 i))))
      (fun i => hdet_k (idx4 i) (by fin_cases i <;> decide))
      (fun i => pt (idx4 i)) (fun i => pt (idx4 i) + ![1, 0, 0])
      (by rw [Fintype.linearIndependent_iff]; decide) (by decide)
      (by rw [Fintype.linearIndependent_iff]; decide) (by decide)
      (by rw [hsum_eq]; exact hrk4567)).2.1 (fun i => hpt_d1 (idx4 i) (by fin_cases i <;> decide))
    simpa [Fin.sum_univ_four, idx4, b4, b5, b6, b7, c4, c5, c6, c7] using hpl
  have h2367 : a2 + (b3 + b6 + b7) + (c3 + c6 + c7) = 1 := by
    have hrk2367 := hplane_Y ![0, 1, 0] 2 3 6 7 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    let idx4 : Fin 4 → Fin 8 := ![2, 3, 6, 7]
    have hsum_eq : ∑ i : Fin 4, type1Block (a (S.mulVec (pt (idx4 i)))) (b (S.mulVec (pt (idx4 i))))
        (c (S.mulVec (pt (idx4 i)))) (d (S.mulVec (pt (idx4 i)))) (pt (idx4 i)) (pt (idx4 i) + ![1, 0, 0]) =
        Y (pt 2) + Y (pt 3) + Y (pt 6) + Y (pt 7) := by
      simp only [Fin.sum_univ_four, idx4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [← hY_block (pt 2) (by decide) (by decide), ← hY_block (pt 3) (by decide) (by decide),
          ← hY_block (pt 6) (by decide) (by decide), ← hY_block (pt 7) (by decide) (by decide)]
    have hpl := (type1_plane_lemma_std
      (fun i => a (S.mulVec (pt (idx4 i)))) (fun i => b (S.mulVec (pt (idx4 i))))
      (fun i => c (S.mulVec (pt (idx4 i)))) (fun i => d (S.mulVec (pt (idx4 i))))
      (fun i => hdet_k (idx4 i) (by fin_cases i <;> decide))
      (fun i => pt (idx4 i)) (fun i => pt (idx4 i) + ![1, 0, 0])
      (by rw [Fintype.linearIndependent_iff]; decide) (by decide)
      (by rw [Fintype.linearIndependent_iff]; decide) (by decide)
      (by rw [hsum_eq]; exact hrk2367)).2.2 hd2 (hpt_d1 3 (by decide)) (hpt_d1 6 (by decide)) (hpt_d1 7 (by decide))
    simpa [idx4, a2, b3, b6, b7, c3, c6, c7] using hpl
  let P0 := Y (pt 1) + Y (pt 3) + Y (pt 5) + Y (pt 7)
  let P1 := Y (pt 1) + Y (pt 3) + Y (pt 4) + Y (pt 6)
  let P2 := Y (pt 1) + Y (pt 2) + Y (pt 5) + Y (pt 6)
  have hP0_rk : P0.rank = 4 := hplane_Y ![1, 0, 0] 1 3 5 7 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP1_rk : P1.rank = 4 := hplane_Y ![1, 0, 1] 1 3 4 6 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP2_rk : P2.rank = 4 := hplane_Y ![1, 1, 0] 1 2 5 6 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hY2_eq : Y (pt 2) = type1Block a2 1 1 0 ![0, 1, 0] ![1, 1, 0] := by
    rw [hY_block (pt 2) (by decide) (by decide), hd2, hbc2.1, hbc2.2]; rfl
  have hY3_eq : Y (pt 3) = type1Block (b3 * c3 + 1) b3 c3 1 ![1, 1, 0] ![0, 1, 0] := by
    rw [hY_block (pt 3) (by decide) (by decide), hpt_d1 3 (by decide), ha_k 3 (by decide)]; rfl
  have hY4_eq : Y (pt 4) = type1Block (b4 * c4 + 1) b4 c4 1 ![0, 0, 1] ![1, 0, 1] := by
    rw [hY_block (pt 4) (by decide) (by decide), hpt_d1 4 (by decide), ha_k 4 (by decide)]; rfl
  have hY5_eq : Y (pt 5) = type1Block (b5 * c5 + 1) b5 c5 1 ![1, 0, 1] ![0, 0, 1] := by
    rw [hY_block (pt 5) (by decide) (by decide), hpt_d1 5 (by decide), ha_k 5 (by decide)]; rfl
  have hY6_eq : Y (pt 6) = type1Block (b6 * c6 + 1) b6 c6 1 ![0, 1, 1] ![1, 1, 1] := by
    rw [hY_block (pt 6) (by decide) (by decide), hpt_d1 6 (by decide), ha_k 6 (by decide)]; rfl
  have hY7_eq : Y (pt 7) = type1Block (b7 * c7 + 1) b7 c7 1 ![1, 1, 1] ![0, 1, 1] := by
    rw [hY_block (pt 7) (by decide) (by decide), hpt_d1 7 (by decide), ha_k 7 (by decide)]; rfl
  exact type1_diff_zero_3planes_kill a2 b3 b4 b5 b6 b7 c3 c4 c5 c6 c7 p1 q1 hp1_2 hp1_3 h4567 h2367
    (by simpa only [P0, pt, hY1, hY3_eq, hY5_eq, hY7_eq] using hP0_rk)
    (by simpa only [P1, pt, hY1, hY3_eq, hY4_eq, hY6_eq] using hP1_rk)
    (by simpa only [P2, pt, hY1, hY2_eq, hY5_eq, hY6_eq] using hP2_rk)

/-- **Complete Analytic `Type I × Type I` Kill:**
If both `A x = wedgeMat (ua x) (va x)` and `B x = wedgeMat (ub x) (vb x)` are full-rank Type-I
affine families on `Vec 3`, then their cross-blocks `X x = outerMat (ua x) (vb x) + outerMat (va x) (ub x)`
CANNOT have `(∑ x, (c₀ + ℓ ⬝ᵥ x) • X x).rank = 4` for all 15 nonzero affine functionals `(c₀, ℓ)`. -/
theorem type1_type1_H8_contradiction (ua va ub vb : Vec 3 → Vec 4)
    (uA uB : Vec 4) (zA zB : Vec 3) (wA wB : Vec 3 → Vec 4)
    (huA : uA ≠ 0) (huB : uB ≠ 0)
    (hwA_aff : IsAffineVec3 wA) (hwB_aff : IsAffineVec3 wB)
    (hA_eq : ∀ x : Vec 3, wedgeMat (ua x) (va x) = wedgeMat uA (wA x))
    (hB_eq : ∀ x : Vec 3, wedgeMat (ub x) (vb x) = wedgeMat uB (wB x))
    (hA_z : wedgeMat (ua zA) (va zA) = 0) (hB_z : wedgeMat (ub zB) (vb zB) = 0)
    (hA_inj : Function.Injective (fun x : Vec 3 => wedgeMat (ua x) (va x)))
    (hB_inj : Function.Injective (fun x : Vec 3 => wedgeMat (ub x) (vb x)))
    (hfull : ∀ (c₀ : ZMod 2) (ℓ : Vec 3), (c₀ ≠ 0 ∨ ℓ ≠ 0) →
      (∑ x : Vec 3, (c₀ + dotProduct ℓ x) • (outerMat (ua x) (vb x) + outerMat (va x) (ub x))).rank = 4) :
    False := by
  -- Step 1: Map uA ↦ e₀ and uB ↦ e₀ via invertible 4×4 matrices PA, PB!
  rcases exists_invMat_map_vec (n := 4) (by omega) uA huA with ⟨PA, hPA_rk, hPA_uA⟩
  rcases exists_invMat_map_vec (n := 4) (by omega) uB huB with ⟨PB, hPB_rk, hPB_uB⟩
  have hPA_uA' : PA.mulVec uA = Pi.single 0 1 := hPA_uA
  have hPB_uB' : PB.mulVec uB = Pi.single 0 1 := hPB_uB
  -- Step 2: Project PA (wA (x + zA)) and PB (wB (x + zA)) to Vec 3; both are affine bijections!
  let wA1 : Vec 3 → Vec 3 := fun x => proj3 (PA.mulVec (wA (x + zA)))
  let wB1 : Vec 3 → Vec 3 := fun x => proj3 (PB.mulVec (wB (x + zA)))
  have hw_wedge_eq : ∀ v : Vec 4, wedgeMat (Pi.single 0 1) v = wedgeMat (Pi.single 0 1) (lift3 (proj3 v)) := by
    intro v; ext i j; fin_cases i <;> fin_cases j <;> simp [wedgeMat, lift3, proj3, zmod2_add_self]
  have hA1_eq : ∀ x : Vec 3,
      wedgeMat (PA.mulVec (ua (x + zA))) (PA.mulVec (va (x + zA))) = wedgeMat (Pi.single 0 1) (lift3 (wA1 x)) := by
    intro x
    rw [← mul_wedgeMat_mul_transpose, hA_eq, mul_wedgeMat_mul_transpose, hPA_uA', hw_wedge_eq]
  have hB1_eq : ∀ x : Vec 3,
      wedgeMat (PB.mulVec (ub (x + zA))) (PB.mulVec (vb (x + zA))) = wedgeMat (Pi.single 0 1) (lift3 (wB1 x)) := by
    intro x
    rw [← mul_wedgeMat_mul_transpose, hB_eq, mul_wedgeMat_mul_transpose, hPB_uB', hw_wedge_eq]
  have hwA1_0 : wA1 0 = 0 := by
    have h0 := hA1_eq 0
    rw [zero_add] at h0
    have hwm0 : wedgeMat (Pi.single 0 1) (lift3 (wA1 0)) = 0 := by
      rw [← h0, ← mul_wedgeMat_mul_transpose, hA_z, Matrix.mul_zero, Matrix.zero_mul]
    ext k; fin_cases k
    · simpa [wedgeMat, Pi.single_apply, lift3] using congr_fun (congr_fun hwm0 0) 1
    · simpa [wedgeMat, Pi.single_apply, lift3] using congr_fun (congr_fun hwm0 0) 2
    · simpa [wedgeMat, Pi.single_apply, lift3] using congr_fun (congr_fun hwm0 0) 3
  let zB1 : Vec 3 := zB + zA
  have hwB1_z : wB1 zB1 = 0 := by
    have h0 := hB1_eq zB1
    have hzz : zB1 + zA = zB := by simp only [zB1, add_assoc, vec_add_self, add_zero]
    rw [hzz] at h0
    have hwm0 : wedgeMat (Pi.single 0 1) (lift3 (wB1 zB1)) = 0 := by
      rw [← h0, ← mul_wedgeMat_mul_transpose, hB_z, Matrix.mul_zero, Matrix.zero_mul]
    ext k; fin_cases k
    · simpa [wedgeMat, Pi.single_apply, lift3] using congr_fun (congr_fun hwm0 0) 1
    · simpa [wedgeMat, Pi.single_apply, lift3] using congr_fun (congr_fun hwm0 0) 2
    · simpa [wedgeMat, Pi.single_apply, lift3] using congr_fun (congr_fun hwm0 0) 3
  -- Helper: wA1 and (fun x => wB1 x + wB1 0) are linear bijections Vec 3 → Vec 3!
  have hproj_aff : ∀ (P : Matrix (Fin 4) (Fin 4) (ZMod 2)) (w : Vec 3 → Vec 4), IsAffineVec3 w →
      ∀ x y : Vec 3, proj3 (P.mulVec (w (x + y + zA))) =
        proj3 (P.mulVec (w (x + zA))) + proj3 (P.mulVec (w (y + zA))) + proj3 (P.mulVec (w zA)) := by
    intro P w hw x y
    have h1 := isAffineVec3_add_sub hw (x + y) zA
    have h2 := isAffineVec3_add_sub hw x y
    have h3 := isAffineVec3_add_sub hw x zA
    have h4 := isAffineVec3_add_sub hw y zA
    have h5 : w (x + y + zA) = w (x + zA) + w (y + zA) + w zA := by
      rw [h1]
      calc w (x + y) + w zA + w 0
          = (w x + w y + w 0) + w zA + w 0 := by rw [h2]
        _ = (w x + w y + w 0 + w zA + w 0) + (w zA + w zA) := by simp [vec_add_self]
        _ = (w x + w zA + w 0) + (w y + w zA + w 0) + w zA := by abel
        _ = w (x + zA) + w (y + zA) + w zA := by rw [h3, h4]
    rw [h5, Matrix.mulVec_add, Matrix.mulVec_add]; ext k; fin_cases k <;> rfl
  have hwA1_add : ∀ x y : Vec 3, wA1 (x + y) = wA1 x + wA1 y := fun x y => by
    have := hproj_aff PA wA hwA_aff x y
    have h0 : proj3 (PA.mulVec (wA zA)) = 0 := by simpa [wA1] using hwA1_0
    simpa [wA1, h0] using this
  have hwB1_lin : ∀ x y : Vec 3, (wB1 (x + y) + wB1 0) = (wB1 x + wB1 0) + (wB1 y + wB1 0) := fun x y => by
    have h1 : wB1 (x + y) = wB1 x + wB1 y + wB1 0 := by
      simpa [wB1, zero_add] using hproj_aff PB wB hwB_aff x y
    rw [h1]
    calc wB1 x + wB1 y + wB1 0 + wB1 0
        = wB1 x + wB1 y + (wB1 0 + wB1 0) := by abel
      _ = wB1 x + wB1 y := by rw [vec_add_self, add_zero]
      _ = wB1 x + wB1 y + (wB1 0 + wB1 0) := by rw [vec_add_self, add_zero]
      _ = _ := by abel
  have hwA1_inj : Function.Injective wA1 := by
    intro a b hab
    have hwm := hA1_eq a; have hwm' := hA1_eq b
    rw [hab, ← hwm', ← mul_wedgeMat_mul_transpose, ← mul_wedgeMat_mul_transpose] at hwm
    rcases exists_inv_of_rank_eq_full PA hPA_rk with ⟨PAi, _, hPAiPA, _⟩
    have hsame : wedgeMat (ua (a + zA)) (va (a + zA)) = wedgeMat (ua (b + zA)) (va (b + zA)) := by
      have h1 := congr_arg (fun M => PAi * M * PAiᵀ) hwm
      have hcancel : ∀ M : Matrix (Fin 4) (Fin 4) (ZMod 2), PAi * (PA * M * PAᵀ) * PAiᵀ = M := fun M => by
        calc PAi * (PA * M * PAᵀ) * PAiᵀ = (PAi * PA) * M * (PAi * PA)ᵀ := by rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
          _ = M := by rw [hPAiPA]; simp
      simpa [hcancel] using h1
    have := hA_inj hsame
    calc a = (a + zA) + zA := by rw [add_assoc, vec_add_self, add_zero]
      _ = (b + zA) + zA := by rw [this]
      _ = b := by rw [add_assoc, vec_add_self, add_zero]
  have hwB1_inj : Function.Injective wB1 := by
    intro a b hab
    have hwm := hB1_eq a; have hwm' := hB1_eq b
    rw [hab, ← hwm', ← mul_wedgeMat_mul_transpose, ← mul_wedgeMat_mul_transpose] at hwm
    rcases exists_inv_of_rank_eq_full PB hPB_rk with ⟨PBi, _, hPBiPB, _⟩
    have hsame : wedgeMat (ub (a + zA)) (vb (a + zA)) = wedgeMat (ub (b + zA)) (vb (b + zA)) := by
      have h1 := congr_arg (fun M => PBi * M * PBiᵀ) hwm
      have hcancel : ∀ M : Matrix (Fin 4) (Fin 4) (ZMod 2), PBi * (PB * M * PBᵀ) * PBiᵀ = M := fun M => by
        calc PBi * (PB * M * PBᵀ) * PBiᵀ = (PBi * PB) * M * (PBi * PB)ᵀ := by rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
          _ = M := by rw [hPBiPB]; simp
      simpa [hcancel] using h1
    have := hB_inj hsame
    calc a = (a + zA) + zA := by rw [add_assoc, vec_add_self, add_zero]
      _ = (b + zA) + zA := by rw [this]
      _ = b := by rw [add_assoc, vec_add_self, add_zero]
  -- Represent wA1 x = WA.mulVec x and wB1 x = WB.mulVec (x + zB1) with invertible 3×3 matrices WA, WB!
  let WA : Matrix (Fin 3) (Fin 3) (ZMod 2) := fun r c => wA1 (Pi.single c 1) r
  have hWA_eq : ∀ x : Vec 3, WA.mulVec x = wA1 x := fun x => by
    have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
      ext i; fin_cases i <;> simp
    have hsm : ∀ (c : ZMod 2) (v : Vec 3), wA1 (c • v) = c • wA1 v := fun c v => by
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp [hwA1_0]
      · simp
    conv_rhs => rw [hx, hwA1_add, hwA1_add, hsm, hsm, hsm]
    ext r; simp [WA, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  have hWA_rk : WA.rank = 3 := by
    rw [rank_eq_full_iff_mulVec_inj]; intro v hv; rw [hWA_eq] at hv; exact hwA1_inj (hv.trans hwA1_0.symm)
  rcases exists_inv_of_rank_eq_full WA hWA_rk with ⟨WAi, hWAi_rk, hWAiWA, _⟩
  let WB : Matrix (Fin 3) (Fin 3) (ZMod 2) := fun r c => (wB1 (Pi.single c 1) + wB1 0) r
  have hWB_eq : ∀ x : Vec 3, WB.mulVec x = wB1 x + wB1 0 := fun x => by
    have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
      ext i; fin_cases i <;> simp
    have hsm : ∀ (c : ZMod 2) (v : Vec 3), wB1 (c • v) + wB1 0 = c • (wB1 v + wB1 0) := fun c v => by
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp [vec_add_self]
      · simp
    conv_rhs => rw [hx, hwB1_lin, hwB1_lin, hsm, hsm, hsm]
    ext r; simp only [WB, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hWB_shift : ∀ x : Vec 3, WB.mulVec (x + zB1) = wB1 x := fun x => by
    rw [Matrix.mulVec_add, hWB_eq x, hWB_eq zB1, hwB1_z, zero_add, add_assoc, vec_add_self, add_zero]
  have hWB_rk : WB.rank = 3 := by
    rw [rank_eq_full_iff_mulVec_inj]; intro v hv
    have hv' : wB1 v + wB1 0 = 0 := (hWB_eq v).symm.trans hv
    have hEq : wB1 v = wB1 0 := by
      calc wB1 v = (wB1 v + wB1 0) + wB1 0 := by rw [add_assoc, vec_add_self, add_zero]
        _ = wB1 0 := by rw [hv', zero_add]
    exact hwB1_inj hEq
  rcases exists_inv_of_rank_eq_full WB hWB_rk with ⟨WBi, hWBi_rk, hWBiWB, _⟩
  -- Step 3: Globally normalize to w(x) = x, r(x) = x + zB1 via blockDiag1 WAi * PA and blockDiag1 WBi * PB!
  let LA : Matrix (Fin 4) (Fin 4) (ZMod 2) := blockDiag1 WAi * PA
  let LB : Matrix (Fin 4) (Fin 4) (ZMod 2) := blockDiag1 WBi * PB
  have hLA_rk : LA.rank = 4 := rank_mul_eq_full (blockDiag1_rank_four hWAi_rk) hPA_rk
  have hLB_rk : LB.rank = 4 := rank_mul_eq_full (blockDiag1_rank_four hWBi_rk) hPB_rk
  let ua' : Vec 3 → Vec 4 := fun x => LA.mulVec (ua (x + zA))
  let va' : Vec 3 → Vec 4 := fun x => LA.mulVec (va (x + zA))
  let ub' : Vec 3 → Vec 4 := fun x => LB.mulVec (ub (x + zA))
  let vb' : Vec 3 → Vec 4 := fun x => LB.mulVec (vb (x + zA))
  have hA'_std : ∀ x : Vec 3, wedgeMat (ua' x) (va' x) = wedgeMat (Pi.single 0 1) (lift3 x) := fun x => by
    have hua : ua' x = (blockDiag1 WAi).mulVec (PA.mulVec (ua (x + zA))) := by
      simp only [ua', LA, Matrix.mulVec_mulVec]
    have hva : va' x = (blockDiag1 WAi).mulVec (PA.mulVec (va (x + zA))) := by
      simp only [va', LA, Matrix.mulVec_mulVec]
    rw [hua, hva, ← mul_wedgeMat_mul_transpose, hA1_eq x, mul_wedgeMat_mul_transpose,
      blockDiag1_mulVec_e0, blockDiag1_mulVec_lift3, ← hWA_eq x, Matrix.mulVec_mulVec, hWAiWA, Matrix.one_mulVec]
  have hB'_std : ∀ x : Vec 3, wedgeMat (ub' x) (vb' x) = wedgeMat (Pi.single 0 1) (lift3 (x + zB1)) := fun x => by
    have hub : ub' x = (blockDiag1 WBi).mulVec (PB.mulVec (ub (x + zA))) := by
      simp only [ub', LB, Matrix.mulVec_mulVec]
    have hvb : vb' x = (blockDiag1 WBi).mulVec (PB.mulVec (vb (x + zA))) := by
      simp only [vb', LB, Matrix.mulVec_mulVec]
    rw [hub, hvb, ← mul_wedgeMat_mul_transpose, hB1_eq x, mul_wedgeMat_mul_transpose,
      blockDiag1_mulVec_e0, blockDiag1_mulVec_lift3, ← hWB_shift x, Matrix.mulVec_mulVec, hWBiWB, Matrix.one_mulVec]
  let X' : Vec 3 → Matrix (Fin 4) (Fin 4) (ZMod 2) := fun x => outerMat (ua' x) (vb' x) + outerMat (va' x) (ub' x)
  have hfull' : ∀ (c₀ : ZMod 2) (ℓ : Vec 3), (c₀ ≠ 0 ∨ ℓ ≠ 0) →
      (∑ x : Vec 3, (c₀ + dotProduct ℓ x) • X' x).rank = 4 := by
    intro c₀ ℓ hc
    have hrew : ∑ x : Vec 3, (c₀ + dotProduct ℓ x) • X' x =
        LA * (∑ y : Vec 3, ((c₀ + dotProduct ℓ zA) + dotProduct ℓ y) •
          (outerMat (ua y) (vb y) + outerMat (va y) (ub y))) * LBᵀ := by
      have hshift := (Equiv.sum_comp (Equiv.addRight zA)
        (fun y : Vec 3 => ((c₀ + dotProduct ℓ zA) + dotProduct ℓ y) •
          (outerMat (ua y) (vb y) + outerMat (va y) (ub y)))).symm
      rw [hshift, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hcoeff : (c₀ + dotProduct ℓ zA) + dotProduct ℓ (x + zA) = c₀ + dotProduct ℓ x := by
        rw [dotProduct_add]
        calc c₀ + dotProduct ℓ zA + (dotProduct ℓ x + dotProduct ℓ zA)
            = c₀ + dotProduct ℓ x + (dotProduct ℓ zA + dotProduct ℓ zA) := by ring
          _ = c₀ + dotProduct ℓ x := by rw [zmod2_add_self, add_zero]
      change (c₀ + dotProduct ℓ x) • X' x =
        LA * (((c₀ + dotProduct ℓ zA) + dotProduct ℓ (x + zA)) •
          (outerMat (ua (x + zA)) (vb (x + zA)) + outerMat (va (x + zA)) (ub (x + zA)))) * LBᵀ
      rw [hcoeff, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        mul_outerMat, mul_outerMat, outerMat_mul, outerMat_mul, Matrix.transpose_transpose]
    rw [hrew]
    have hc' : (c₀ + dotProduct ℓ zA) ≠ 0 ∨ ℓ ≠ 0 := by
      rcases hc with hc0 | hℓ
      · by_cases hℓ0 : ℓ = 0
        · left; simpa [hℓ0] using hc0
        · right; exact hℓ0
      · right; exact hℓ
    exact rank_mul_eq_full (rank_mul_eq_full hLA_rk (hfull (c₀ + dotProduct ℓ zA) ℓ hc')) (rank_transpose_eq_full hLB_rk)
  -- Helper: extract (a x, b x, c x, d x) for all x ∉ {0, zB1}!
  have hex_abcd : ∀ x : Vec 3, ∃ t : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2,
      (x ≠ 0 → x ≠ zB1 →
        t.1 * t.2.2.2 + t.2.1 * t.2.2.1 = 1 ∧
        X' x = type1Block t.1 t.2.1 t.2.2.1 t.2.2.2 x (x + zB1)) := by
    intro x
    by_cases hx : x ≠ 0 ∧ x ≠ zB1
    · have hxz : x + zB1 ≠ 0 := by
        intro h0; apply hx.2
        calc x = (x + zB1) + zB1 := by rw [add_assoc, vec_add_self, add_zero]
          _ = zB1 := by rw [h0, zero_add]
      rcases crossBlock_eq_type1Block (ua' x) (va' x) (ub' x) (vb' x) x (x + zB1) hx.1 hxz
        (hA'_std x) (hB'_std x) with ⟨a, b, c, d, hd, hX⟩
      exact ⟨(a, b, c, d), fun _ _ => ⟨hd, hX⟩⟩
    · exact ⟨(0, 0, 0, 0), fun h1 h2 => (hx ⟨h1, h2⟩).elim⟩
  choose abcd habcd using hex_abcd
  let a : Vec 3 → ZMod 2 := fun x => (abcd x).1
  let b : Vec 3 → ZMod 2 := fun x => (abcd x).2.1
  let c : Vec 3 → ZMod 2 := fun x => (abcd x).2.2.1
  let d : Vec 3 → ZMod 2 := fun x => (abcd x).2.2.2
  -- Helper: applying the Plane Lemma to any plane `{x | α ⬝ᵥ x = 1}` avoiding `{0, zB1}`!
  have hplane_avoid : ∀ (α : Vec 3), α ≠ 0 → dotProduct α zB1 = 0 →
      ∀ (pts : Fin 4 → Vec 3), Function.Injective pts → (∀ i : Fin 4, dotProduct α (pts i) = 1) →
        (∀ i j : Fin 4, i ≠ j → d (pts i) = 0 → d (pts j) = 0 → False) ∧
        ((∀ i : Fin 4, d (pts i) = 1) →
          (∑ i : Fin 4, b (pts i) = 1) ∧ (∑ i : Fin 4, c (pts i) = 1)) ∧
        (d (pts 0) = 0 → d (pts 1) = 1 → d (pts 2) = 1 → d (pts 3) = 1 →
          a (pts 0) + (b (pts 1) + b (pts 2) + b (pts 3)) + (c (pts 1) + c (pts 2) + c (pts 3)) = 1) := by
    intro α hα hαz pts hinj hpts
    have h4pts : (Finset.univ.filter fun x : Vec 3 => dotProduct α x = 1) = Finset.univ.image pts := by
      have hcard4 : (Finset.univ.filter fun x : Vec 3 => dotProduct α x = 1).card = 4 := by
        have hdec : ∀ v : Vec 3, v ≠ 0 → (Finset.univ.filter fun x : Vec 3 => dotProduct v x = 1).card = 4 := by decide
        exact hdec α hα
      have hsub : Finset.univ.image pts ⊆ Finset.univ.filter (fun x : Vec 3 => dotProduct α x = 1) := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; simp [hpts i]
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard4])).symm
    have hpts_ne0 : ∀ i : Fin 4, pts i ≠ 0 := fun i h0 => by
      have := hpts i; rw [h0, dotProduct_zero] at this; exact zero_ne_one this
    have hpts_nez : ∀ i : Fin 4, pts i ≠ zB1 := fun i hz => by
      have := hpts i; rw [hz, hαz] at this; exact zero_ne_one this
    have hsum_pts : pts 0 + pts 1 + pts 2 + pts 3 = 0 := by
      have hsum4 : ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => dotProduct α x = 1), x = 0 := by
        have hdec : ∀ v : Vec 3, v ≠ 0 → ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => dotProduct v x = 1), x = 0 := by
          decide
        exact hdec α hα
      rw [h4pts, Finset.sum_image (fun x _ y _ h => hinj h), Fin.sum_univ_four] at hsum4
      exact hsum4
    have hpts3 : pts 3 = pts 0 + pts 1 + pts 2 := by
      calc pts 3 = (pts 0 + pts 1 + pts 2 + pts 3) + (pts 0 + pts 1 + pts 2) := by
              have h1 : ∀ u v : Vec 3, u + v + u = v := fun u v => by
                calc u + v + u = (u + u) + v := by abel
                  _ = v := by rw [vec_add_self, zero_add]
              exact (h1 _ _).symm
        _ = pts 0 + pts 1 + pts 2 := by rw [hsum_pts, zero_add]
    have hli_w : LinearIndependent (ZMod 2) ![pts 0, pts 1, pts 2] := by
      rw [Fintype.linearIndependent_iff]; intro s hs
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hs
      have hdot : s 0 + s 1 + s 2 = 0 := by
        have := congr_arg (dotProduct α) hs
        simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, hpts, smul_eq_mul, mul_one] at this
        exact this
      rcases zmod2_eq_zero_or_one (s 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (s 1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (s 2) with h2 | h2
      · intro k; fin_cases k <;> assumption
      · rw [h0, h1, h2] at hdot; exact (one_ne_zero hdot).elim
      · rw [h0, h1, h2] at hdot; exact (one_ne_zero hdot).elim
      · rw [h0, h1, h2, zero_smul, one_smul, one_smul, zero_add] at hs
        exfalso; apply (by decide : (1 : Fin 4) ≠ 2)
        apply hinj
        calc pts 1 = (pts 1 + pts 2) + pts 2 := by rw [add_assoc, vec_add_self, add_zero]
          _ = pts 2 := by rw [hs, zero_add]
      · rw [h0, h1, h2] at hdot; exact (one_ne_zero hdot).elim
      · rw [h0, h1, h2, zero_smul, one_smul, one_smul, add_zero] at hs
        exfalso; apply (by decide : (0 : Fin 4) ≠ 2)
        apply hinj
        calc pts 0 = (pts 0 + pts 2) + pts 2 := by rw [add_assoc, vec_add_self, add_zero]
          _ = pts 2 := by rw [hs, zero_add]
      · rw [h0, h1, h2, zero_smul, one_smul, one_smul, add_zero] at hs
        exfalso; apply (by decide : (0 : Fin 4) ≠ 1)
        apply hinj
        calc pts 0 = (pts 0 + pts 1) + pts 1 := by rw [add_assoc, vec_add_self, add_zero]
          _ = pts 1 := by rw [hs, zero_add]
      · rw [h0, h1, h2] at hdot
        have : (1 : ZMod 2) + 1 + 1 = 1 := rfl
        rw [this] at hdot; exact (one_ne_zero hdot).elim
    have hli_r : LinearIndependent (ZMod 2) ![pts 0 + zB1, pts 1 + zB1, pts 2 + zB1] := by
      rw [Fintype.linearIndependent_iff]; intro s hs
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hs
      have hdot : s 0 + s 1 + s 2 = 0 := by
        have := congr_arg (dotProduct α) hs
        simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, hpts, hαz, add_zero,
          smul_eq_mul, mul_one] at this
        exact this
      have hrew : s 0 • (pts 0 + zB1) + s 1 • (pts 1 + zB1) + s 2 • (pts 2 + zB1) =
          s 0 • pts 0 + s 1 • pts 1 + s 2 • pts 2 + (s 0 + s 1 + s 2) • zB1 := by
        simp only [smul_add, add_smul]; abel
      rw [hrew, hdot, zero_smul, add_zero] at hs
      exact Fintype.linearIndependent_iff.mp hli_w s (by simpa [Fin.sum_univ_three] using hs)
    have hr3 : pts 3 + zB1 = (pts 0 + zB1) + (pts 1 + zB1) + (pts 2 + zB1) := by
      rw [hpts3]
      calc pts 0 + pts 1 + pts 2 + zB1
          = pts 0 + pts 1 + pts 2 + zB1 + (zB1 + zB1) := by rw [vec_add_self, add_zero]
        _ = _ := by abel
    have hrk : (∑ i : Fin 4, type1Block (a (pts i)) (b (pts i)) (c (pts i)) (d (pts i)) (pts i) (pts i + zB1)).rank = 4 := by
      have hM : ∑ x : Vec 3, (0 + dotProduct α x) • X' x =
          ∑ i : Fin 4, type1Block (a (pts i)) (b (pts i)) (c (pts i)) (d (pts i)) (pts i) (pts i + zB1) := by
        calc ∑ x : Vec 3, (0 + dotProduct α x) • X' x
            = ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => dotProduct α x = 1), (0 + dotProduct α x) • X' x := by
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Vec 3 => dotProduct α x = 1)]
                have h0 : ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => ¬ dotProduct α x = 1), (0 + dotProduct α x) • X' x = 0 :=
                  Finset.sum_eq_zero fun x hx => by
                    have hne := (Finset.mem_filter.mp hx).2
                    rcases zmod2_eq_zero_or_one (dotProduct α x) with h0 | h1
                    · simp [h0]
                    · exact (hne h1).elim
                rw [h0, add_zero]
          _ = ∑ x ∈ Finset.univ.image pts, X' x := by
                rw [h4pts]
                refine Finset.sum_congr rfl fun x hx => ?_
                rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; simp [hpts i]
          _ = ∑ i : Fin 4, X' (pts i) := Finset.sum_image (fun x _ y _ h => hinj h)
          _ = _ := Finset.sum_congr rfl fun i _ => (habcd (pts i) (hpts_ne0 i) (hpts_nez i)).2
      rw [← hM]; exact hfull' 0 α (Or.inr hα)
    exact type1_plane_lemma_std (fun i => a (pts i)) (fun i => b (pts i)) (fun i => c (pts i))
      (fun i => d (pts i)) (fun i => (habcd (pts i) (hpts_ne0 i) (hpts_nez i)).1)
      pts (fun i => pts i + zB1) hli_w hpts3 hli_r hr3 hrk
  -- Helper: any α ≠ 0 with α ⬝ᵥ zB1 = 0 has a 4-point parametrization `pts : Fin 4 → Vec 3`!
  have hsum_three_planes : ∀ (α₁ α₂ α₃ : Vec 3), α₁ ≠ 0 → α₂ ≠ 0 → α₃ ≠ 0 →
      dotProduct α₁ zB1 = 0 → dotProduct α₂ zB1 = 0 → dotProduct α₃ zB1 = 0 →
      α₁ + α₂ + α₃ = 0 →
      (∀ x : Vec 3, (dotProduct α₁ x = 1 ∨ dotProduct α₂ x = 1 ∨ dotProduct α₃ x = 1) → d x = 1) →
      False := by
    intro α₁ α₂ α₃ h1 h2 h3 hz1 hz2 hz3 hsum hd1
    have hplane_b1 : ∀ α : Vec 3, α ≠ 0 → dotProduct α zB1 = 0 →
        (∀ x : Vec 3, dotProduct α x = 1 → d x = 1) →
        ∑ x : Vec 3, dotProduct α x * b x = 1 := by
      intro α hα hαz hαd
      have hcard4 : (Finset.univ.filter fun x : Vec 3 => dotProduct α x = 1).card = 4 :=
        vec3_plane_card α hα
      let e4 : Fin 4 ≃ {x : Vec 3 // x ∈ Finset.univ.filter (fun x : Vec 3 => dotProduct α x = 1)} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard4])).symm
      let pts : Fin 4 → Vec 3 := fun i => (e4 i).val
      have hinj : Function.Injective pts := fun i j h => e4.injective (Subtype.ext h)
      have hpts : ∀ i : Fin 4, dotProduct α (pts i) = 1 := fun i => (Finset.mem_filter.mp (e4 i).2).2
      have hb1 := ((hplane_avoid α hα hαz pts hinj hpts).2.1 (fun i => hαd (pts i) (hpts i))).1
      have h4pts : (Finset.univ.filter fun x : Vec 3 => dotProduct α x = 1) = Finset.univ.image pts := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro hx; exact ⟨e4.symm ⟨x, hx⟩, by simp [pts]⟩
        · rintro ⟨i, rfl⟩; exact (e4 i).2
      calc ∑ x : Vec 3, dotProduct α x * b x
          = ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => dotProduct α x = 1), dotProduct α x * b x := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Vec 3 => dotProduct α x = 1)]
              have h0 : ∑ x ∈ Finset.univ.filter (fun x : Vec 3 => ¬ dotProduct α x = 1), dotProduct α x * b x = 0 :=
                Finset.sum_eq_zero fun x hx => by
                  rcases zmod2_eq_zero_or_one (dotProduct α x) with h0 | h1
                  · simp [h0]
                  · exact ((Finset.mem_filter.mp hx).2 h1).elim
              rw [h0, add_zero]
        _ = ∑ x ∈ Finset.univ.image pts, b x := by
              rw [h4pts]
              refine Finset.sum_congr rfl fun x hx => ?_
              rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; simp [hpts i]
        _ = ∑ i : Fin 4, b (pts i) := Finset.sum_image (fun x _ y _ h => hinj h)
        _ = 1 := hb1
    have hs1 := hplane_b1 α₁ h1 hz1 (fun x hx => hd1 x (Or.inl hx))
    have hs2 := hplane_b1 α₂ h2 hz2 (fun x hx => hd1 x (Or.inr (Or.inl hx)))
    have hs3 := hplane_b1 α₃ h3 hz3 (fun x hx => hd1 x (Or.inr (Or.inr hx)))
    have htot : (∑ x : Vec 3, dotProduct α₁ x * b x) + (∑ x : Vec 3, dotProduct α₂ x * b x) +
        (∑ x : Vec 3, dotProduct α₃ x * b x) = 0 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun x _ => ?_
      calc dotProduct α₁ x * b x + dotProduct α₂ x * b x + dotProduct α₃ x * b x
          = dotProduct (α₁ + α₂ + α₃) x * b x := by simp only [add_dotProduct]; ring
        _ = 0 := by rw [hsum, zero_dotProduct, zero_mul]
    rw [hs1, hs2, hs3] at htot
    exact one_ne_zero htot
  -- Split Case 1: zB1 = 0 (Z_A = Z_B) vs Case 2: zB1 ≠ 0 (Z_A ≠ Z_B)!
  by_cases hzB : zB1 = 0
  · exact type1_case_same_zero ua' va' ub' vb' a b c d hA'_std hfull'
      (by simpa [hzB] using habcd) (by simpa [hzB] using hplane_avoid) (by simpa [hzB] using hsum_three_planes)
  · exact type1_case_diff_zero ua' va' ub' vb' zB1 hzB a b c d hA'_std hB'_std hfull' habcd hplane_avoid hsum_three_planes

/-! ### Headline Division-Algebra & `GF(16)` Theorems -/

/-- **Headline Theorem 2A (Depth-1 QMC Lower Bound for Every 4D Binary Division Algebra):**
No 4-dimensional binary division algebra `M` has a depth-1 quadratic circuit of size `8`. -/
theorem qmc_divAlg4_ge_9 {M : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2)} (hM : IsDivAlg4 M) :
    ¬ HasDepth1QMC (bilinMap M) 8 := by
  intro hqmc
  rw [hasDepth1QMC_iff_polarMat_span (bilinMap_isQuad M)] at hqmc
  rcases hqmc with ⟨u, v, hspan⟩
  -- Extract 4×8 coefficient matrix C : polarMat (bilinMap M j) = ∑ t, C j t • wedgeMat (u t) (v t)!
  have hex_c : ∀ j : Fin 4, ∃ row : Fin 8 → ZMod 2,
      ∑ t : Fin 8, row t • wedgeMat (u t) (v t) = polarMat (bilinMap M j) := fun j => by
    have h := hspan j; rw [Submodule.mem_span_range_iff_exists_fun] at h; exact h
  choose C hC using hex_c
  let Cm : Matrix (Fin 4) (Fin 8) (ZMod 2) := C
  -- Every nonzero linear combination of rows of C has Hamming weight ≥ 4!
  have hwt : ∀ c : Fin 4 → ZMod 2, c ≠ 0 → 4 ≤ hammingWt (fun t => ∑ j : Fin 4, c j * Cm j t) := by
    intro c hc
    have hrk8 : (polarMat (linComb c (bilinMap M))).rank = 8 := divAlg4_all_rk8 hM c hc
    have hpm_eq : polarMat (linComb c (bilinMap M)) =
        ∑ t : Fin 8, (∑ j : Fin 4, c j * Cm j t) • wedgeMat (u t) (v t) := by
      unfold linComb
      rw [polarMat_sum]
      calc ∑ j : Fin 4, polarMat (c j • bilinMap M j)
          = ∑ j : Fin 4, c j • (∑ t : Fin 8, Cm j t • wedgeMat (u t) (v t)) :=
              Finset.sum_congr rfl fun j _ => by rw [polarMat_smul, hC j]
        _ = ∑ j : Fin 4, ∑ t : Fin 8, (c j * Cm j t) • wedgeMat (u t) (v t) :=
              Finset.sum_congr rfl fun j _ => by rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t _ => by rw [smul_smul]
        _ = ∑ t : Fin 8, ∑ j : Fin 4, (c j * Cm j t) • wedgeMat (u t) (v t) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun t _ => (Finset.sum_smul).symm
    have hfilt_eq : polarMat (linComb c (bilinMap M)) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin 8 => (∑ j : Fin 4, c j * Cm j t) ≠ 0),
          (∑ j : Fin 4, c j * Cm j t) • wedgeMat (u t) (v t) := by
      rw [hpm_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun t : Fin 8 => (∑ j : Fin 4, c j * Cm j t) ≠ 0)]
      have h0 : ∑ t ∈ Finset.univ.filter (fun t : Fin 8 => ¬ (∑ j : Fin 4, c j * Cm j t) ≠ 0),
          (∑ j : Fin 4, c j * Cm j t) • wedgeMat (u t) (v t) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have := not_not.mp (Finset.mem_filter.mp ht).2; rw [this, zero_smul]
      rw [h0, add_zero]
    have hle : (polarMat (linComb c (bilinMap M))).rank ≤
        2 * hammingWt (fun t : Fin 8 => ∑ j : Fin 4, c j * Cm j t) := by
      rw [hfilt_eq]
      calc (∑ t ∈ Finset.univ.filter (fun t : Fin 8 => (∑ j : Fin 4, c j * Cm j t) ≠ 0),
              (∑ j : Fin 4, c j * Cm j t) • wedgeMat (u t) (v t)).rank
          ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin 8 => (∑ j : Fin 4, c j * Cm j t) ≠ 0),
              ((∑ j : Fin 4, c j * Cm j t) • wedgeMat (u t) (v t)).rank := rank_sum_le _ _
        _ ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin 8 => (∑ j : Fin 4, c j * Cm j t) ≠ 0), 2 :=
              Finset.sum_le_sum fun t ht => by
                rcases zmod2_eq_zero_or_one (∑ j : Fin 4, c j * Cm j t) with h0 | h1
                · exact ((Finset.mem_filter.mp ht).2 h0).elim
                · rw [h1, one_smul]; exact wedgeMat_rank_le_two (u t) (v t)
        _ = 2 * hammingWt (fun t : Fin 8 => ∑ j : Fin 4, c j * Cm j t) := by
              unfold hammingWt; simp [mul_comm]
    omega
  -- Apply [8, 4, 4] Hamming code uniqueness!
  rcases code_8_4_4_equiv_H8 Cm hwt with ⟨L, σ, hLrk, hLC⟩
  let ua : Vec 3 → Vec 4 := fun x => splitLeft (u (σ x))
  let va : Vec 3 → Vec 4 := fun x => splitLeft (v (σ x))
  let ub : Vec 3 → Vec 4 := fun x => splitRight (u (σ x))
  let vb : Vec 3 → Vec 4 := fun x => splitRight (v (σ x))
  let A : Vec 3 → Matrix (Fin 4) (Fin 4) (ZMod 2) := fun x => wedgeMat (ua x) (va x)
  let B : Vec 3 → Matrix (Fin 4) (Fin 4) (ZMod 2) := fun x => wedgeMat (ub x) (vb x)
  let X : Vec 3 → Matrix (Fin 4) (Fin 4) (ZMod 2) := fun x => outerMat (ua x) (vb x) + outerMat (va x) (ub x)
  -- For every j : Fin 4, ∑ x, rm13Basis j x • A x = 0, ∑ x, rm13Basis j x • B x = 0,
  -- and ∑ x, rm13Basis j x • X x = ∑ r, L j r • M r!
  have hsum_j : ∀ j : Fin 4,
      (∑ x : Vec 3, rm13Basis j x • A x = 0) ∧
      (∑ x : Vec 3, rm13Basis j x • B x = 0) ∧
      (∑ x : Vec 3, rm13Basis j x • X x = ∑ r : Fin 4, L j r • M r) := by
    intro j
    have hpm_j : ∑ x : Vec 3, rm13Basis j x • wedgeMat (u (σ x)) (v (σ x)) =
        polarMat (bilinForm (∑ r : Fin 4, L j r • M r)) := by
      have h1 : ∑ t : Fin 8, (L * Cm) j t • wedgeMat (u t) (v t) =
          ∑ r : Fin 4, L j r • polarMat (bilinMap M r) := by
        calc ∑ t : Fin 8, (L * Cm) j t • wedgeMat (u t) (v t)
            = ∑ t : Fin 8, ∑ r : Fin 4, (L j r * Cm r t) • wedgeMat (u t) (v t) :=
                Finset.sum_congr rfl fun t _ => by simp only [Matrix.mul_apply, Finset.sum_smul]
          _ = ∑ r : Fin 4, ∑ t : Fin 8, (L j r * Cm r t) • wedgeMat (u t) (v t) := Finset.sum_comm
          _ = ∑ r : Fin 4, L j r • (∑ t : Fin 8, Cm r t • wedgeMat (u t) (v t)) :=
                Finset.sum_congr rfl fun r _ => by rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t _ => by rw [smul_smul]
          _ = _ := Finset.sum_congr rfl fun r _ => by rw [hC r]
      rw [← Equiv.sum_comp σ (fun t => (L * Cm) j t • wedgeMat (u t) (v t))] at h1
      have h1' : ∑ x : Vec 3, rm13Basis j x • wedgeMat (u (σ x)) (v (σ x)) =
          ∑ r : Fin 4, L j r • polarMat (bilinMap M r) := by
        rw [← h1]; exact Finset.sum_congr rfl fun x _ => by rw [hLC j x]
      rw [h1', bilinForm_sum, polarMat_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [bilinForm_smul, polarMat_smul]; rfl
    rcases polarMat_bilinForm_blocks (∑ r : Fin 4, L j r • M r) with ⟨hLL, hRR, hLR, _⟩
    refine ⟨?_, ?_, ?_⟩
    · ext p q
      have h := congr_fun (congr_fun hpm_j (Fin.castAdd 4 p)) (Fin.castAdd 4 q)
      rw [hLL p q] at h
      simpa [A, ua, va, splitLeft, wedgeMat, Matrix.sum_apply] using h
    · ext p q
      have h := congr_fun (congr_fun hpm_j (Fin.natAdd 4 p)) (Fin.natAdd 4 q)
      rw [hRR p q] at h
      simpa [B, ub, vb, splitRight, wedgeMat, Matrix.sum_apply] using h
    · ext p q
      have h := congr_fun (congr_fun hpm_j (Fin.castAdd 4 p)) (Fin.natAdd 4 q)
      rw [hLR p q] at h
      rw [← h]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, X, ua, va, ub, vb,
        splitLeft, splitRight, wedgeMat, outerMat, Matrix.add_apply]
  -- Self-duality of RM(1, 3): A and B are affine on Vec 3!
  have hA_aff : IsAffineVec3 A := orth_H8_affine A (fun j => (hsum_j j).1)
  have hB_aff : IsAffineVec3 B := orth_H8_affine B (fun j => (hsum_j j).2.1)
  -- Every nonzero affine combination of X has rank 4!
  have hX_full : ∀ (c₀ : ZMod 2) (ℓ : Vec 3), (c₀ ≠ 0 ∨ ℓ ≠ 0) →
      (∑ x : Vec 3, (c₀ + dotProduct ℓ x) • X x).rank = 4 := by
    intro c₀ ℓ hc
    -- Express c₀ + ℓ ⬝ᵥ x as a nonzero linear combination of rm13Basis 0..3!
    let coeff : Fin 4 → ZMod 2 := ![c₀, c₀ + ℓ 0, c₀ + ℓ 1, c₀ + ℓ 2]
    have hcoeff_ne : coeff ≠ 0 := by
      intro h0
      have hc0 : c₀ = 0 := by simpa [coeff] using congr_fun h0 0
      have hℓ0 : ℓ 0 = 0 := by have := congr_fun h0 1; simpa [coeff, hc0] using this
      have hℓ1 : ℓ 1 = 0 := by have := congr_fun h0 2; simpa [coeff, hc0] using this
      have hℓ2 : ℓ 2 = 0 := by have := congr_fun h0 3; simpa [coeff, hc0] using this
      rcases hc with h | h
      · exact h hc0
      · exact h (by ext i; fin_cases i <;> assumption)
    have hlin : ∀ x : Vec 3, c₀ + dotProduct ℓ x = ∑ j : Fin 4, coeff j * rm13Basis j x := fun x => by
      simp only [Fin.sum_univ_four, coeff, rm13Basis, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      have h2 : (2 : ZMod 2) = 0 := rfl
      calc c₀ + (ℓ 0 * x 0 + ℓ 1 * x 1 + ℓ 2 * x 2)
          = c₀ + (ℓ 0 * x 0 + ℓ 1 * x 1 + ℓ 2 * x 2) + 2 * (c₀ * x 0 + c₀ * x 1 + c₀ * x 2) := by
              rw [h2, zero_mul, add_zero]
        _ = c₀ * (1 + x 0 + x 1 + x 2) + (c₀ + ℓ 0) * x 0 + (c₀ + ℓ 1) * x 1 + (c₀ + ℓ 2) * x 2 := by ring
    have hM_eq : ∑ x : Vec 3, (c₀ + dotProduct ℓ x) • X x =
        ∑ r : Fin 4, (Lᵀ.mulVec coeff) r • M r := by
      calc ∑ x : Vec 3, (c₀ + dotProduct ℓ x) • X x
          = ∑ x : Vec 3, ∑ j : Fin 4, (coeff j * rm13Basis j x) • X x :=
              Finset.sum_congr rfl fun x _ => by rw [hlin x, Finset.sum_smul]
        _ = ∑ j : Fin 4, coeff j • (∑ x : Vec 3, rm13Basis j x • X x) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => by rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun x _ => by rw [smul_smul]
        _ = ∑ j : Fin 4, coeff j • (∑ r : Fin 4, L j r • M r) :=
              Finset.sum_congr rfl fun j _ => by rw [(hsum_j j).2.2]
        _ = ∑ r : Fin 4, (Lᵀ.mulVec coeff) r • M r := by
              have : ∀ j : Fin 4, coeff j • (∑ r : Fin 4, L j r • M r) = ∑ r : Fin 4, (coeff j * L j r) • M r :=
                fun j => by rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [smul_smul]
              simp_rw [this]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => by
                rw [← Finset.sum_smul]; congr 1
                simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    rw [hM_eq]
    exact hM (Lᵀ.mulVec coeff) (fun h0 => hcoeff_ne ((rank_eq_full_iff_vecMul_inj L).mp hLrk coeff h0))
  -- Helper: any Type-II plane of A kills M_L (and symmetrically for B)!
  have hkill_II_A : (∃ (c₀ : ZMod 2) (ℓ : Vec 3) (w₀ : Vec 4), ℓ ≠ 0 ∧ w₀ ≠ 0 ∧
      ∀ x : Vec 3, c₀ + dotProduct ℓ x = 1 → A x ≠ 0 ∧ (A x).mulVec w₀ = 0) → False := by
    rintro ⟨c₀, ℓ, w₀, hℓ, hw₀, hpl⟩
    -- For every x on the plane L x = 1, A x = wedgeMat (ua x) (va x) ≠ 0 and (A x).mulVec w₀ = 0
    -- forces dotProduct (ua x) w₀ = 0 AND dotProduct (va x) w₀ = 0, hence (X x)ᵀ.mulVec w₀ = 0!
    have hXT_kill : ∀ x : Vec 3, c₀ + dotProduct ℓ x = 1 → (X x)ᵀ.mulVec w₀ = 0 := by
      intro x hx
      rcases hpl x hx with ⟨hAne, hAmul⟩
      have hdot : dotProduct (ua x) w₀ = 0 ∧ dotProduct (va x) w₀ = 0 :=
        wedgeMat_mulVec_eq_zero_of_ne (ua x) (va x) w₀ hAne hAmul
      have hXT : (X x)ᵀ = outerMat (vb x) (ua x) + outerMat (ub x) (va x) := by
        simp [X, Matrix.transpose_add, outerMat_transpose]
      rw [hXT, Matrix.add_mulVec, outerMat_mulVec, outerMat_mulVec, hdot.1, hdot.2, zero_smul, zero_smul, add_zero]
    have hML_kill : (∑ x : Vec 3, (c₀ + dotProduct ℓ x) • X x)ᵀ.mulVec w₀ = 0 := by
      rw [Matrix.transpose_sum, Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun x _ => ?_
      rcases zmod2_eq_zero_or_one (c₀ + dotProduct ℓ x) with h0 | h1
      · simp [h0]
      · rw [h1, one_smul, hXT_kill x h1]
    exact hw₀ ((rank_eq_full_iff_vecMul_inj _).mp (hX_full c₀ ℓ (Or.inr hℓ)) w₀ hML_kill)
  have hkill_II_B : (∃ (c₀ : ZMod 2) (ℓ : Vec 3) (w₀ : Vec 4), ℓ ≠ 0 ∧ w₀ ≠ 0 ∧
      ∀ x : Vec 3, c₀ + dotProduct ℓ x = 1 → B x ≠ 0 ∧ (B x).mulVec w₀ = 0) → False := by
    rintro ⟨c₀, ℓ, w₀, hℓ, hw₀, hpl⟩
    have hX_kill : ∀ x : Vec 3, c₀ + dotProduct ℓ x = 1 → (X x).mulVec w₀ = 0 := by
      intro x hx
      rcases hpl x hx with ⟨hBne, hBmul⟩
      have hdot : dotProduct (ub x) w₀ = 0 ∧ dotProduct (vb x) w₀ = 0 :=
        wedgeMat_mulVec_eq_zero_of_ne (ub x) (vb x) w₀ hBne hBmul
      rw [show X x = outerMat (ua x) (vb x) + outerMat (va x) (ub x) from rfl,
        Matrix.add_mulVec, outerMat_mulVec, outerMat_mulVec, hdot.2, hdot.1, zero_smul, zero_smul, add_zero]
    have hML_kill : (∑ x : Vec 3, (c₀ + dotProduct ℓ x) • X x).mulVec w₀ = 0 := by
      rw [Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun x _ => ?_
      rcases zmod2_eq_zero_or_one (c₀ + dotProduct ℓ x) with h0 | h1
      · simp [h0]
      · rw [h1, one_smul, hX_kill x h1]
    exact hw₀ ((rank_eq_full_iff_mulVec_inj _).mp (hX_full c₀ ℓ (Or.inr hℓ)) w₀ hML_kill)
  -- Case 1: A = 0 everywhere ⇒ every X x has rank ≤ 1 ⇒ rank1_H8_contradiction!
  by_cases hA0 : ∀ x : Vec 3, A x = 0
  · have hex_rk1 : ∀ x : Vec 3, ∃ p : Vec 4 × Vec 4, X x = outerMat p.1 p.2 := fun x => by
      have hcol : ua x = 0 ∨ va x = 0 ∨ ua x = va x := (wedgeMat_eq_zero_iff _ _).mp (hA0 x)
      rcases hcol with h1 | h2 | h3
      · exact ⟨(va x, ub x), by ext i j; simp [X, outerMat, h1]⟩
      · exact ⟨(ua x, vb x), by ext i j; simp [X, outerMat, h2]⟩
      · exact ⟨(ua x, vb x + ub x), by ext i j; simp only [X, outerMat, Matrix.add_apply, Pi.add_apply, h3, mul_add]⟩
    choose pq hpq using hex_rk1
    exact rank1_H8_contradiction (fun x => (pq x).1) (fun x => (pq x).2) (fun c₀ ℓ hc => by
      have heq : ∑ x : Vec 3, (c₀ + dotProduct ℓ x) • outerMat (pq x).1 (pq x).2 =
          ∑ x : Vec 3, (c₀ + dotProduct ℓ x) • X x :=
        Finset.sum_congr rfl fun x _ => by rw [hpq x]
      rw [heq]; exact hX_full c₀ ℓ hc)
  -- Case 2: B = 0 everywhere ⇒ every X x has rank ≤ 1 ⇒ rank1_H8_contradiction!
  by_cases hB0 : ∀ x : Vec 3, B x = 0
  · have hex_rk1 : ∀ x : Vec 3, ∃ p : Vec 4 × Vec 4, X x = outerMat p.1 p.2 := fun x => by
      have hcol : ub x = 0 ∨ vb x = 0 ∨ ub x = vb x := (wedgeMat_eq_zero_iff _ _).mp (hB0 x)
      rcases hcol with h1 | h2 | h3
      · exact ⟨(ua x, vb x), by ext i j; simp [X, outerMat, h1]⟩
      · exact ⟨(va x, ub x), by ext i j; simp [X, outerMat, h2]⟩
      · exact ⟨(ua x + va x, vb x), by ext i j; simp only [X, outerMat, Matrix.add_apply, Pi.add_apply, h3, add_mul]⟩
    choose pq hpq using hex_rk1
    exact rank1_H8_contradiction (fun x => (pq x).1) (fun x => (pq x).2) (fun c₀ ℓ hc => by
      have heq : ∑ x : Vec 3, (c₀ + dotProduct ℓ x) • outerMat (pq x).1 (pq x).2 =
          ∑ x : Vec 3, (c₀ + dotProduct ℓ x) • X x :=
        Finset.sum_congr rfl fun x _ => by rw [hpq x]
      rw [heq]; exact hX_full c₀ ℓ hc)
  -- Case 3: Both A ≠ 0 and B ≠ 0! Apply Klein-quadric dichotomy to BOTH A and B!
  push Not at hA0 hB0
  rcases klein_quadric_dichotomy A hA_aff (fun x => ⟨ua x, va x, rfl⟩) hA0 with hIIA | ⟨uA, zA, wA, huA, hwA_aff, hAz, hAinj, hAeq⟩
  · exact hkill_II_A hIIA
  rcases klein_quadric_dichotomy B hB_aff (fun x => ⟨ub x, vb x, rfl⟩) hB0 with hIIB | ⟨uB, zB, wB, huB, hwB_aff, hBz, hBinj, hBeq⟩
  · exact hkill_II_B hIIB
  exact type1_type1_H8_contradiction ua va ub vb uA uB zA zB wA wB huA huB hwA_aff hwB_aff
    hAeq hBeq hAz hBz hAinj hBinj hX_full

/-- **Headline Theorem 2B (Unrestricted Arbitrary-Depth `MC ≥ 9` for EVERY 4D Binary Division Algebra):**
Combining Universal Bent Slack-4 Rigidity (`Track40Core.bent8_slack4_rigidity`) with `qmc_divAlg4_ge_9`:
ANY unrestricted arbitrary-depth XOR–AND circuit computing ANY 4D binary division algebra needs `≥ 9` AND gates! -/
theorem mc_divAlg4_ge_9 {M : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2)} (hM : IsDivAlg4 M)
    (C : MCCircuit 8 4) (hC : C.computes (bilinMap M)) : 9 ≤ C.mcSize := by
  by_contra hlt
  have hle8 : C.mcSize ≤ 4 + 4 := by omega
  have hqmc8 := bent8_slack4_rigidity (d := 4) (by omega) (bilinMap_isQuad M) (divAlg4_all_rk8 hM) C hC hle8
  exact qmc_divAlg4_ge_9 hM hqmc8

/-- **Headline Theorem 2C (Full 16-Gate `B₂` Nonlinear Count `≥ 9` for EVERY 4D Binary Division Algebra):** -/
theorem b2_nl_divAlg4_ge_9 {M : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2)} (hM : IsDivAlg4 M)
    (C : B2Circuit 8 4) (hC : C.computes (bilinMap M)) : 9 ≤ C.nlCount := by
  rcases b2Circuit_to_mcCircuit C hC with ⟨C', hsz, hcomp⟩
  rw [← hsz]
  exact mc_divAlg4_ge_9 hM C' hcomp

/-! ### Exact `MC(GF(16)) = qMC(GF(16)) = B2_nl(GF(16)) = 9` for ALL Irreducible Degree-4 Polynomials -/

/-- Fast pure-`𝔽₂` recursive multiplication by `x` modulo `x⁴ + p 3 x³ + p 2 x² + p 1 x + p 0`. -/
def polyShift4 (p : Fin 4 → ZMod 2) (v : Vec 4) : Vec 4 :=
  ![v 3 * p 0, v 0 + v 3 * p 1, v 1 + v 3 * p 2, v 2 + v 3 * p 3]

/-- `x^s mod (x⁴ + ∑ p_i x^i)` as a vector in `Vec 4`. -/
def polyPow4 (p : Fin 4 → ZMod 2) : ℕ → Vec 4
  | 0 => ![1, 0, 0, 0]
  | s + 1 => polyShift4 p (polyPow4 p s)

/-- Multiplication tensor slices `M_k` of the quotient ring `𝔽₂[x]/(x⁴ + ∑ p_i x^i)`:
`(a · b mod f)_k = ∑_{i,j} (polyMulMat4 p k i j) * a_i * b_j`. -/
def polyMulMat4 (p : Fin 4 → ZMod 2) (k : Fin 4) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  fun i j => polyPow4 p (i.val + j.val) k

/-- Multiplication in `𝔽₂[x]/(x⁴ + p 3 x³ + p 2 x² + p 1 x + p 0)` as a 4-output quadratic map on `Vec 8`. -/
def polyMul4 (p : Fin 4 → ZMod 2) : Fin 4 → BFun 8 :=
  bilinMap (polyMulMat4 p)

/-- Irreducibility of `x⁴ + p 3 x³ + p 2 x² + p 1 x + p 0` over `𝔽₂`: no roots in `𝔽₂` and
not equal to `(x² + x + 1)² = x⁴ + x² + 1`. -/
def IsIrred4 (p : Fin 4 → ZMod 2) : Prop :=
  p 0 = 1 ∧ (1 + p 0 + p 1 + p 2 + p 3 = 1) ∧ p ≠ ![1, 0, 1, 0]

private lemma isIrred4_isDivAlg4_fin16 :
    ∀ (pm cm vm : Fin 16),
      let p := natToVec 4 pm.val
      let c := natToVec 4 cm.val
      let v := natToVec 4 vm.val
      p 0 = 1 → 1 + p 0 + p 1 + p 2 + p 3 = 1 → p ≠ ![1, 0, 1, 0] → cm.val ≠ 0 →
      (∀ i : Fin 4, ∑ j : Fin 4, (∑ k : Fin 4, c k * polyMulMat4 p k i j) * v j = 0) → vm.val = 0 := by
  decide

/-- Every irreducible degree-4 polynomial over `𝔽₂` defines a 4D binary division algebra (`IsDivAlg4`). -/
lemma isIrred4_isDivAlg4 (p : Fin 4 → ZMod 2) (hp : IsIrred4 p) :
    IsDivAlg4 (polyMulMat4 p) := by
  intro c hc
  rw [rank_eq_full_iff_mulVec_inj]
  intro v hv
  let pm : Fin 16 := ⟨vecToNat p, vecToNat_lt p⟩
  let cm : Fin 16 := ⟨vecToNat c, vecToNat_lt c⟩
  let vm : Fin 16 := ⟨vecToNat v, vecToNat_lt v⟩
  have hp_eq : natToVec 4 pm.val = p := natToVec_vecToNat p
  have hc_eq : natToVec 4 cm.val = c := natToVec_vecToNat c
  have hv_eq : natToVec 4 vm.val = v := natToVec_vecToNat v
  have hcm_ne : cm.val ≠ 0 := mt (vecToNat_eq_zero_iff c).mp hc
  have hvm0 : vm.val = 0 := isIrred4_isDivAlg4_fin16 pm cm vm
    (by simpa [hp_eq] using hp.1) (by simpa [hp_eq] using hp.2.1)
    (by simpa [hp_eq] using hp.2.2) hcm_ne fun i => by
      have hi := congr_fun hv i
      simpa [hp_eq, hc_eq, hv_eq, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply] using hi
  exact (vecToNat_eq_zero_iff v).mp hvm0

/-- **Headline Theorem 3A (Universal Exact Lower Bound for ALL Irreducible Models of `GF(16)`):** -/
theorem mc_gf16_poly_ge_9 (p : Fin 4 → ZMod 2) (hp : IsIrred4 p)
    (C : MCCircuit 8 4) (hC : C.computes (polyMul4 p)) : 9 ≤ C.mcSize :=
  mc_divAlg4_ge_9 (isIrred4_isDivAlg4 p hp) C hC

theorem b2_nl_gf16_poly_ge_9 (p : Fin 4 → ZMod 2) (hp : IsIrred4 p)
    (C : B2Circuit 8 4) (hC : C.computes (polyMul4 p)) : 9 ≤ C.nlCount :=
  b2_nl_divAlg4_ge_9 (isIrred4_isDivAlg4 p hp) C hC

theorem not_qmc_gf16_poly_8 (p : Fin 4 → ZMod 2) (hp : IsIrred4 p) :
    ¬ HasDepth1QMC (polyMul4 p) 8 :=
  qmc_divAlg4_ge_9 (isIrred4_isDivAlg4 p hp)

/-- **Headline Theorem 3B (Matching 9-AND Separated Bilinear Karatsuba Upper Bound for EVERY `polyMul4 p`):**
For EVERY modulus `p : Fin 4 → ZMod 2` (irreducible or not!), `polyMul4 p` has a depth-1 quadratic
circuit of size `9` using 9 separated bilinear Karatsuba `AND` gates! -/
theorem mc_gf16_poly_le_9 (p : Fin 4 → ZMod 2) : HasDepth1QMC (polyMul4 p) 9 := by
  change HasDepth1QMC (bilinMap (polyMulMat4 p)) 9
  rw [hasDepth1QMC_iff_polarMat_span (bilinMap_isQuad (polyMulMat4 p))]
  -- 9 separated bilinear Karatsuba gates on (a0..a3, b0..b3):
  let uL : Fin 9 → Vec 4 := ![
    ![1,0,0,0], ![0,1,0,0], ![1,1,0,0],
    ![0,0,1,0], ![0,0,0,1], ![0,0,1,1],
    ![1,0,1,0], ![0,1,0,1], ![1,1,1,1]]
  let vR : Fin 9 → Vec 4 := uL
  let u8 : Fin 9 → Vec 8 := fun t i => if h : i.val < 4 then uL t ⟨i.val, h⟩ else 0
  let v8 : Fin 9 → Vec 8 := fun t i => if h : i.val < 4 then 0 else vR t ⟨i.val - 4, by have := i.isLt; omega⟩
  refine ⟨u8, v8, fun k => ?_⟩
  let W := Submodule.span (ZMod 2) (Set.range fun t : Fin 9 => wedgeMat (u8 t) (v8 t))
  have hwedge_bilin : ∀ t : Fin 9, wedgeMat (u8 t) (v8 t) = polarMat (bilinForm (outerMat (uL t) (vR t))) := by
    intro t
    rcases polarMat_bilinForm_blocks (outerMat (uL t) (vR t)) with ⟨hLL, hRR, hLR, hRL⟩
    ext a b
    have ha8 : a.val < 8 := a.isLt
    have hb8 : b.val < 8 := b.isLt
    by_cases ha : a.val < 4 <;> by_cases hb : b.val < 4
    · have ha' : a = Fin.castAdd 4 ⟨a.val, ha⟩ := Fin.ext rfl
      have hb' : b = Fin.castAdd 4 ⟨b.val, hb⟩ := Fin.ext rfl
      rw [ha', hb', hLL]
      simp [wedgeMat, u8, v8, ha, hb]
    · have ha' : a = Fin.castAdd 4 ⟨a.val, ha⟩ := Fin.ext rfl
      have hb' : b = Fin.natAdd 4 (⟨b.val - 4, by omega⟩ : Fin 4) := Fin.ext (by simp [Fin.natAdd]; omega)
      rw [ha', hb', hLR]
      simp [wedgeMat, u8, v8, outerMat, ha]
    · have ha' : a = Fin.natAdd 4 (⟨a.val - 4, by omega⟩ : Fin 4) := Fin.ext (by simp [Fin.natAdd]; omega)
      have hb' : b = Fin.castAdd 4 ⟨b.val, hb⟩ := Fin.ext rfl
      rw [ha', hb', hRL]
      simp [wedgeMat, u8, v8, outerMat, hb, mul_comm]
    · have ha' : a = Fin.natAdd 4 (⟨a.val - 4, by omega⟩ : Fin 4) := Fin.ext (by simp [Fin.natAdd]; omega)
      have hb' : b = Fin.natAdd 4 (⟨b.val - 4, by omega⟩ : Fin 4) := Fin.ext (by simp [Fin.natAdd]; omega)
      rw [ha', hb', hRR]
      simp [wedgeMat, u8, v8]
  let convMat : Fin 7 → Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    fun s i j => if i.val + j.val = s.val then 1 else 0
  let karCoeff : Fin 7 → Fin 9 → ZMod 2 := ![
    ![1,0,0, 0,0,0, 0,0,0],
    ![1,1,1, 0,0,0, 0,0,0],
    ![1,1,0, 1,0,0, 1,0,0],
    ![1,1,1, 1,1,1, 1,1,1],
    ![0,1,0, 1,1,0, 0,1,0],
    ![0,0,0, 1,1,1, 0,0,0],
    ![0,0,0, 0,1,0, 0,0,0]]
  have hkar : ∀ s : Fin 7, convMat s = ∑ t : Fin 9, karCoeff s t • outerMat (uL t) (vR t) := by
    intro s; ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    revert s i j; decide
  have hconv_mem : ∀ s : Fin 7, polarMat (bilinForm (convMat s)) ∈ W := by
    intro s
    rw [hkar s, bilinForm_sum, polarMat_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [bilinForm_smul, polarMat_smul, ← hwedge_bilin t]
    exact W.smul_mem _ (Submodule.subset_span ⟨t, rfl⟩)
  have hdecomp : polyMulMat4 p k = ∑ s : Fin 7, polyPow4 p s.val k • convMat s := by
    ext i j
    have hij : i.val + j.val < 7 := by have := i.isLt; have := j.isLt; omega
    simp only [polyMulMat4, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (⟨i.val + j.val, hij⟩ : Fin 7)]
    · simp only [convMat, ↓reduceIte, mul_one]
    · intro s _ hne
      have : i.val + j.val ≠ s.val := fun h => hne (Fin.ext h.symm)
      simp only [convMat, this, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  change polarMat (bilinForm (polyMulMat4 p k)) ∈ W
  rw [hdecomp, bilinForm_sum, polarMat_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  rw [bilinForm_smul, polarMat_smul]
  exact W.smul_mem _ (hconv_mem s)

/-- Matching `9`-nonlinear-gate upper bound in the full 16-gate `B₂` basis for `polyMul4 p`. -/
theorem b2_nl_gf16_poly_le_9 (p : Fin 4 → ZMod 2) :
    ∃ C : B2Circuit 8 4, C.nlCount = 9 ∧ C.computes (polyMul4 p) := by
  rcases mc_gf16_poly_le_9 p with ⟨C, hsz, _, hC⟩
  rcases mcCircuit_to_b2Circuit (by omega : 0 < 8) C hC with ⟨C', hnl, hC'⟩
  exact ⟨C', hnl.trans hsz, hC'⟩

/-- Exact `MC = qMC = B₂.nlCount = 9` for all three standard irreducible polynomials over `𝔽₂`:
`x⁴ + x + 1`, `x⁴ + x³ + 1`, and `x⁴ + x³ + x² + x + 1`. -/
theorem isIrred4_x4_x_1 : IsIrred4 ![1, 1, 0, 0] := by unfold IsIrred4; decide
theorem isIrred4_x4_x3_1 : IsIrred4 ![1, 0, 0, 1] := by unfold IsIrred4; decide
theorem isIrred4_allOnes : IsIrred4 ![1, 1, 1, 1] := by unfold IsIrred4; decide

theorem mc_gf16_x4_x_1_exact :
    HasDepth1QMC (polyMul4 ![1, 1, 0, 0]) 9 ∧
    (∀ C : MCCircuit 8 4, C.computes (polyMul4 ![1, 1, 0, 0]) → 9 ≤ C.mcSize) ∧
    (∃ C : B2Circuit 8 4, C.nlCount = 9 ∧ C.computes (polyMul4 ![1, 1, 0, 0])) ∧
    (∀ C : B2Circuit 8 4, C.computes (polyMul4 ![1, 1, 0, 0]) → 9 ≤ C.nlCount) :=
  ⟨mc_gf16_poly_le_9 _, mc_gf16_poly_ge_9 _ isIrred4_x4_x_1,
   b2_nl_gf16_poly_le_9 _, b2_nl_gf16_poly_ge_9 _ isIrred4_x4_x_1⟩

theorem mc_gf16_x4_x3_1_exact :
    HasDepth1QMC (polyMul4 ![1, 0, 0, 1]) 9 ∧
    (∀ C : MCCircuit 8 4, C.computes (polyMul4 ![1, 0, 0, 1]) → 9 ≤ C.mcSize) ∧
    (∃ C : B2Circuit 8 4, C.nlCount = 9 ∧ C.computes (polyMul4 ![1, 0, 0, 1])) ∧
    (∀ C : B2Circuit 8 4, C.computes (polyMul4 ![1, 0, 0, 1]) → 9 ≤ C.nlCount) :=
  ⟨mc_gf16_poly_le_9 _, mc_gf16_poly_ge_9 _ isIrred4_x4_x3_1,
   b2_nl_gf16_poly_le_9 _, b2_nl_gf16_poly_ge_9 _ isIrred4_x4_x3_1⟩

theorem mc_gf16_allOnes_exact :
    HasDepth1QMC (polyMul4 ![1, 1, 1, 1]) 9 ∧
    (∀ C : MCCircuit 8 4, C.computes (polyMul4 ![1, 1, 1, 1]) → 9 ≤ C.mcSize) ∧
    (∃ C : B2Circuit 8 4, C.nlCount = 9 ∧ C.computes (polyMul4 ![1, 1, 1, 1])) ∧
    (∀ C : B2Circuit 8 4, C.computes (polyMul4 ![1, 1, 1, 1]) → 9 ≤ C.nlCount) :=
  ⟨mc_gf16_poly_le_9 _, mc_gf16_poly_ge_9 _ isIrred4_allOnes,
   b2_nl_gf16_poly_le_9 _, b2_nl_gf16_poly_ge_9 _ isIrred4_allOnes⟩

/-! ## Section 6: Sharpness at Maximum Nyberg Dimension `(n = 8, d = 4, m = 4)` (`nonbilin_bent4`) -/

/-- Unpack an 8-bit natural number mask into a vector `Vec 8`. -/
def maskToVec8 (m : ℕ) : Vec 8 := fun i => (((m >>> i.val) % 2 : ℕ) : ZMod 2)

lemma maskToVec8_eq_natToVec (m : ℕ) : maskToVec8 m = natToVec 8 m := by
  ext i; simp only [maskToVec8, natToVec]
  rcases Nat.mod_two_eq_zero_or_one (m >>> i.val) with h | h <;> simp [h]

/-- 8 explicit wedge pairs `(u_t, v_t)` in `Vec 8` for `nonbilin_bent4`. -/
def nonbilinU : Fin 8 → Vec 8 := fun t =>
  maskToVec8 (![1, 4, 16, 64, 223, 173, 178, 147] t)

def nonbilinV : Fin 8 → Vec 8 := fun t =>
  maskToVec8 (![2, 8, 32, 128, 148, 21, 69, 234] t)

/-- `[8, 4, 4]` Hamming `H₈` mask matrix `[0xFF, 0xAA, 0xCC, 0xF0]` combining the 8 wedges. -/
def nonbilinH8 (j : Fin 4) (t : Fin 8) : ZMod 2 :=
  maskToVec8 (![255, 170, 204, 240] j) t

/-- Explicit 4-output non-bilinear bent quadratic map on `𝔽₂⁸` achieving `MC = qMC = 8`! -/
def nonbilin_bent4 : Fin 4 → BFun 8 := fun j x =>
  ∑ t : Fin 8, nonbilinH8 j t * (dotProduct (nonbilinU t) x * dotProduct (nonbilinV t) x)

lemma nonbilin_bent4_isQuad (j : Fin 4) : IsQuad (nonbilin_bent4 j) := by
  have heq : nonbilin_bent4 j = ∑ t : Fin 8, nonbilinH8 j t •
      ((fun x : Vec 8 => dotProduct (nonbilinU t) x) * (fun x : Vec 8 => dotProduct (nonbilinV t) x)) := by
    ext x; simp [nonbilin_bent4]
  rw [heq]
  exact isQuad_sum _ _ fun t _ => isQuad_smul _ (isAffine_mul_isQuad
    ⟨0, nonbilinU t, fun x => by simp⟩ ⟨0, nonbilinV t, fun x => by simp⟩)

lemma nonbilin_bent4_polarMat (j : Fin 4) :
    polarMat (nonbilin_bent4 j) = ∑ t : Fin 8, nonbilinH8 j t • wedgeMat (nonbilinU t) (nonbilinV t) := by
  have heq : nonbilin_bent4 j = ∑ t : Fin 8, nonbilinH8 j t •
      (fun x : Vec 8 => (0 + dotProduct (nonbilinU t) x) * (0 + dotProduct (nonbilinV t) x)) := by
    ext x; simp [nonbilin_bent4]
  rw [heq, polarMat_sum]
  refine Finset.sum_congr rfl fun t _ => by rw [polarMat_smul, polarMat_aff_mul]

/-- Concrete 8-bit row masks of `polarMat (nonbilin_bent4 j)` (`j = 0..3`). -/
def nonbilinMatRows : Fin 4 → Fin 8 → ℕ
  | ⟨0, _⟩ => ![118, 169, 73, 22, 105, 211, 53, 34]
  | ⟨1, _⟩ => ![82, 121, 176, 130, 71, 134, 19, 44]
  | ⟨2, _⟩ => ![88, 60, 178, 147, 143, 198, 161, 124]
  | ⟨3, _⟩ => ![116, 168, 65, 18, 73, 195, 181, 98]

lemma nonbilin_polarMat_eq_rows (j : Fin 4) (r c : Fin 8) :
    polarMat (nonbilin_bent4 j) r c = maskToVec8 (nonbilinMatRows j r) c := by
  rw [nonbilin_bent4_polarMat]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  revert j r c
  decide

/-- Explicit inverse row masks for all 15 nonzero linear combinations `m ∈ 1..15` of `nonbilin_bent4`. -/
def nonbilinInvRows : Fin 15 → Fin 8 → ℕ
  | ⟨0, _⟩  => ![200, 148, 242, 209, 110, 20, 29, 15]
  | ⟨1, _⟩  => ![210, 121, 40, 54, 235, 158, 147, 113]
  | ⟨2, _⟩  => ![198, 65, 145, 80, 236, 144, 155, 117]
  | ⟨3, _⟩  => ![22, 117, 155, 164, 39, 26, 130, 76]
  | ⟨4, _⟩  => ![66, 209, 104, 52, 10, 140, 7, 34]
  | ⟨5, _⟩  => ![168, 4, 138, 5, 160, 209, 32, 53]
  | ⟨6, _⟩  => ![30, 61, 43, 151, 75, 70, 176, 72]
  | ⟨7, _⟩  => ![182, 97, 137, 20, 105, 83, 178, 69]
  | ⟨8, _⟩  => ![2, 1, 8, 4, 32, 16, 128, 64]
  | ⟨9, _⟩  => ![154, 45, 42, 23, 73, 6, 144, 65]
  | ⟨10, _⟩ => ![202, 141, 170, 215, 40, 212, 41, 47]
  | ⟨11, _⟩ => ![74, 181, 106, 117, 42, 30, 141, 66]
  | ⟨12, _⟩ => ![130, 113, 152, 212, 14, 194, 170, 109]
  | ⟨13, _⟩ => ![56, 48, 72, 197, 35, 147, 12, 40]
  | ⟨14, _⟩ => ![42, 5, 162, 1, 128, 197, 160, 116]

/-- Bitwise dot product parity of two 8-bit masks. -/
def bitDot8 (a b : ℕ) : ℕ :=
  let x := a &&& b
  ((x >>> 0) + (x >>> 1) + (x >>> 2) + (x >>> 3) + (x >>> 4) + (x >>> 5) + (x >>> 6) + (x >>> 7)) % 2

lemma dotProduct_maskToVec8 (a b : ℕ) :
    dotProduct (maskToVec8 a) (maskToVec8 b) = (bitDot8 a b : ZMod 2) := by
  have hbit : ∀ k : ℕ, (((a >>> k) % 2 : ℕ) : ZMod 2) * (((b >>> k) % 2 : ℕ) : ZMod 2) =
      ((((a &&& b) >>> k) % 2 : ℕ) : ZMod 2) := by
    intro k
    have h1 : ((a &&& b) >>> k) % 2 = ((a >>> k) % 2) * ((b >>> k) % 2) := by
      have ha : (a >>> k) % 2 = 0 ∨ (a >>> k) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have hb : (b >>> k) % 2 = 0 ∨ (b >>> k) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have htest : Nat.testBit (a &&& b) k = (Nat.testBit a k && Nat.testBit b k) := Nat.testBit_and a b k
      simp only [Nat.testBit] at htest
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at htest ⊢ <;> omega
    rw [h1]; push_cast; rfl
  simp only [dotProduct, maskToVec8, Fin.sum_univ_eight, hbit, bitDot8]
  have hmod : ∀ n : ℕ, ((n % 2 : ℕ) : ZMod 2) = (n : ZMod 2) := fun n => by
    have := Nat.mod_add_div n 2
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc ((n % 2 : ℕ) : ZMod 2) = ((n % 2 + 2 * (n / 2) : ℕ) : ZMod 2) := by push_cast; rw [h2, zero_mul, add_zero]
      _ = (n : ZMod 2) := by rw [this]
  simp only [hmod]
  push_cast
  rfl

lemma nonbilin_mask_bit_eq (c : Fin 4 → ZMod 2) (j : Fin 4) :
    let mNat := (c 0).val + 2 * (c 1).val + 4 * (c 2).val + 8 * (c 3).val
    (mNat &&& (1 <<< j.val) ≠ 0) ↔ c j = 1 := by
  revert c j; decide

private lemma nonbilin_hinv_ok : ∀ m : Fin 15, ∀ r c : Fin 8,
    let mm := m.val + 1
    let row_inv := nonbilinInvRows m r
    let col_comb :=
      (if mm &&& 1 ≠ 0 then nonbilinMatRows 0 c else 0) ^^^
      (if mm &&& 2 ≠ 0 then nonbilinMatRows 1 c else 0) ^^^
      (if mm &&& 4 ≠ 0 then nonbilinMatRows 2 c else 0) ^^^
      (if mm &&& 8 ≠ 0 then nonbilinMatRows 3 c else 0)
    bitDot8 row_inv col_comb = if r = c then 1 else 0 := by
  decide

private lemma nonbilin_linComb_polarMat (c : Fin 4 → ZMod 2) :
    polarMat (linComb c nonbilin_bent4) = ∑ j : Fin 4, c j • polarMat (nonbilin_bent4 j) := by
  unfold linComb; rw [polarMat_sum]
  exact Finset.sum_congr rfl fun j _ => polarMat_smul (c j) (nonbilin_bent4 j)

private lemma maskToVec8_xor (a b : ℕ) (l : Fin 8) :
    maskToVec8 (a ^^^ b) l = maskToVec8 a l + maskToVec8 b l := by
  simp only [maskToVec8]
  have htest : Nat.testBit (a ^^^ b) l.val = xor (Nat.testBit a l.val) (Nat.testBit b l.val) :=
    Nat.testBit_xor a b l.val
  simp only [Nat.testBit] at htest
  rcases Nat.mod_two_eq_zero_or_one (a >>> l.val) with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one (b >>> l.val) with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one ((a ^^^ b) >>> l.val) with hc | hc <;>
    simp [ha, hb, hc, zmod2_add_self] at htest ⊢

private lemma nonbilin_mat_all_rk8 (M : Fin 4 → Matrix (Fin 8) (Fin 8) (ZMod 2))
    (hM_rows : ∀ j r c, M j r c = maskToVec8 (nonbilinMatRows j r) c)
    (hM_sym : ∀ j, (M j)ᵀ = M j)
    (c : Fin 4 → ZMod 2) (hc : c ≠ 0) :
    (∑ j : Fin 4, c j • M j).rank = 8 := by
  rw [rank_eq_full_iff_mulVec_inj]
  let mNat := (c 0).val + 2 * (c 1).val + 4 * (c 2).val + 8 * (c 3).val
  have hlt0 := (c 0).val_lt
  have hlt1 := (c 1).val_lt
  have hlt2 := (c 2).val_lt
  have hlt3 := (c 3).val_lt
  have hm_pos : 0 < mNat := by
    by_contra h0
    have h0' : (c 0).val + 2 * (c 1).val + 4 * (c 2).val + 8 * (c 3).val = 0 := by dsimp [mNat] at h0; omega
    have hc0 : c 0 = 0 := (ZMod.val_eq_zero _).mp (by omega)
    have hc1 : c 1 = 0 := (ZMod.val_eq_zero _).mp (by omega)
    have hc2 : c 2 = 0 := (ZMod.val_eq_zero _).mp (by omega)
    have hc3 : c 3 = 0 := (ZMod.val_eq_zero _).mp (by omega)
    apply hc; ext j; fin_cases j <;> assumption
  have hm_lt : mNat < 16 := by dsimp [mNat]; omega
  let m : Fin 15 := ⟨mNat - 1, by omega⟩
  have hmm : m.val + 1 = mNat := by dsimp [m]; omega
  let A := ∑ j : Fin 4, c j • M j
  let B : Matrix (Fin 8) (Fin 8) (ZMod 2) := fun r k => maskToVec8 (nonbilinInvRows m r) k
  have hBA : B * A = 1 := by
    ext r k
    have hA_col : ∀ l : Fin 8, A l k =
        maskToVec8 (
          (if mNat &&& 1 ≠ 0 then nonbilinMatRows 0 k else 0) ^^^
          (if mNat &&& 2 ≠ 0 then nonbilinMatRows 1 k else 0) ^^^
          (if mNat &&& 4 ≠ 0 then nonbilinMatRows 2 k else 0) ^^^
          (if mNat &&& 8 ≠ 0 then nonbilinMatRows 3 k else 0)) l := by
      intro l
      have hsym : A l k = A k l := by
        simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hT := congr_fun (congr_fun (hM_sym j) k) l
        simp only [Matrix.transpose_apply] at hT
        rw [hT]
      rw [hsym]
      change (∑ j : Fin 4, c j • M j) k l = _
      rw [Matrix.sum_apply, Fin.sum_univ_four]
      simp only [Matrix.smul_apply, smul_eq_mul, hM_rows]
      rw [maskToVec8_xor, maskToVec8_xor, maskToVec8_xor]
      have hbit_term : ∀ j : Fin 4,
          maskToVec8 (if mNat &&& (1 <<< j.val) ≠ 0 then nonbilinMatRows j k else 0) l =
          c j * maskToVec8 (nonbilinMatRows j k) l := fun j => by
        have hiff := nonbilin_mask_bit_eq c j
        dsimp only at hiff
        split_ifs with h
        · have h1 : c j = 1 := hiff.mp h
          rw [h1, one_mul]
        · have hc0 : c j = 0 := by
            rcases zmod2_eq_zero_or_one (c j) with h0 | h1
            · exact h0
            · exact (h (hiff.mpr h1)).elim
          simp [hc0, maskToVec8]
      have h0' := hbit_term 0; have h1' := hbit_term 1; have h2' := hbit_term 2; have h3' := hbit_term 3
      change maskToVec8 (if mNat &&& 1 ≠ 0 then nonbilinMatRows 0 k else 0) l = _ at h0'
      change maskToVec8 (if mNat &&& 2 ≠ 0 then nonbilinMatRows 1 k else 0) l = _ at h1'
      change maskToVec8 (if mNat &&& 4 ≠ 0 then nonbilinMatRows 2 k else 0) l = _ at h2'
      change maskToVec8 (if mNat &&& 8 ≠ 0 then nonbilinMatRows 3 k else 0) l = _ at h3'
      rw [h0', h1', h2', h3']
    have hmul : (B * A) r k = dotProduct (maskToVec8 (nonbilinInvRows m r))
        (maskToVec8 (
          (if mNat &&& 1 ≠ 0 then nonbilinMatRows 0 k else 0) ^^^
          (if mNat &&& 2 ≠ 0 then nonbilinMatRows 1 k else 0) ^^^
          (if mNat &&& 4 ≠ 0 then nonbilinMatRows 2 k else 0) ^^^
          (if mNat &&& 8 ≠ 0 then nonbilinMatRows 3 k else 0))) := by
      rw [Matrix.mul_apply]
      simp only [dotProduct, B]
      exact Finset.sum_congr rfl fun l _ => by rw [hA_col l]
    rw [hmul, dotProduct_maskToVec8]
    have hok := nonbilin_hinv_ok m r k
    simp only [hmm] at hok
    rw [hok]
    by_cases hrk : r = k <;> simp [hrk, Matrix.one_apply]
  intro v hv
  have := congr_arg (B.mulVec) hv
  rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact this

/-- **All 15 nonzero linear combinations of `nonbilin_bent4` are bent (`quadRank = 8`).** -/
theorem nonbilin_bent4_all_rk8 :
    ∀ c : Fin 4 → ZMod 2, c ≠ 0 → quadRank (linComb c nonbilin_bent4) = 8 := by
  intro c hc
  unfold quadRank
  rw [nonbilin_linComb_polarMat]
  exact nonbilin_mat_all_rk8 (fun j => polarMat (nonbilin_bent4 j))
    nonbilin_polarMat_eq_rows (fun j => polarMat_transpose (nonbilin_bent4 j)) c hc

/-- **Sharp Upper Bound (`qMC = MC ≤ 8`):** `nonbilin_bent4` has a depth-1 quadratic circuit of size `8`. -/
theorem nonbilin_bent4_qmc_le_8 : HasDepth1QMC nonbilin_bent4 8 := by
  rw [hasDepth1QMC_iff_polarMat_span nonbilin_bent4_isQuad]
  refine ⟨nonbilinU, nonbilinV, fun j => ?_⟩
  rw [nonbilin_bent4_polarMat]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

/-- **Matching Exact Lower Bound (`MC ≥ 8`):** `nonbilin_bent4` has `MC = qMC = B₂.nlCount = 8` (exact!). -/
theorem nonbilin_bent4_mc_ge_8 (C : MCCircuit 8 4) (hC : C.computes nonbilin_bent4) :
    8 ≤ C.mcSize :=
  bent8_mc_ge_d_add_4 (d := 4) (by omega) nonbilin_bent4_isQuad nonbilin_bent4_all_rk8 C hC

theorem nonbilin_bent4_b2_nl_ge_8 (C : B2Circuit 8 4) (hC : C.computes nonbilin_bent4) :
    8 ≤ C.nlCount := by
  rcases b2Circuit_to_mcCircuit C hC with ⟨C', hsz, hC'⟩
  have h8 := nonbilin_bent4_mc_ge_8 C' hC'
  omega

theorem nonbilin_bent4_b2_nl_le_8 :
    ∃ C : B2Circuit 8 4, C.nlCount = 8 ∧ C.computes nonbilin_bent4 := by
  rcases nonbilin_bent4_qmc_le_8 with ⟨C, hsz, _, hC⟩
  rcases mcCircuit_to_b2Circuit (by omega : 0 < 8) C hC with ⟨C', hnl, hC'⟩
  exact ⟨C', hnl.trans hsz, hC'⟩

/-- Packed 255-entry non-isotropy witnesses `(w1 | (w2 << 8) | (j << 16))` for `v = 1..255` in `nonbilin_bent4`
(2-level 16×16 lookup for O(1) kernel reduction depth). -/
def nonbilinWitness (idx : Fin 255) : ℕ :=
  let hi := idx.val / 16
  let lo := idx.val % 16
  match hi with
  | 0 => match lo with | 0 => 20516 | 1 => 38952 | 2 => 17452 | 3 => 102448 | 4 => 24849 | 5 => 115211 | 6 => 8201 | 7 => 16416 | 8 => 28935 | 9 => 17698 | 10 => 37638 | 11 => 32786 | 12 => 32774 | 13 => 16903 | 14 => 17941 | 15 => 18950 | _ => 0
  | 1 => match lo with | 0 => 27141 | 1 => 50700 | 2 => 35877 | 3 => 16901 | 4 => 50191 | 5 => 16390 | 6 => 164898 | 7 => 16685 | 8 => 17963 | 9 => 34063 | 10 => 18438 | 11 => 36644 | 12 => 8710 | 13 => 16396 | 14 => 17185 | 15 => 67591 | _ => 0
  | 2 => match lo with | 0 => 19743 | 1 => 16906 | 2 => 16396 | 3 => 50689 | 4 => 52737 | 5 => 84757 | 6 => 32775 | 7 => 2050 | 8 => 35079 | 9 => 18434 | 10 => 98329 | 11 => 82179 | 12 => 19480 | 13 => 39431 | 14 => 21507 | 15 => 100612 | _ => 0
  | 3 => match lo with | 0 => 169740 | 1 => 34841 | 2 => 85013 | 3 => 98820 | 4 => 147471 | 5 => 16915 | 6 => 17170 | 7 => 16924 | 8 => 18461 | 9 => 34063 | 10 => 19730 | 11 => 19989 | 12 => 16396 | 13 => 33311 | 14 => 20253 | 15 => 5640 | _ => 0
  | 4 => match lo with | 0 => 6148 | 1 => 74254 | 2 => 34335 | 3 => 143619 | 4 => 2564 | 5 => 33551 | 6 => 44035 | 7 => 8712 | 8 => 34063 | 9 => 35856 | 10 => 9742 | 11 => 4110 | 12 => 36634 | 13 => 10011 | 14 => 79114 | 15 => 5633 | _ => 0
  | 5 => match lo with | 0 => 101889 | 1 => 8478 | 2 => 34063 | 3 => 11522 | 4 => 8731 | 5 => 70658 | 6 => 34842 | 7 => 77594 | 8 => 76568 | 9 => 33040 | 10 => 12051 | 11 => 41743 | 12 => 11804 | 13 => 33566 | 14 => 34585 | 15 => 8712 | _ => 0
  | 6 => match lo with | 0 => 75781 | 1 => 35103 | 2 => 8971 | 3 => 15109 | 4 => 5899 | 5 => 33039 | 6 => 79370 | 7 => 2051 | 8 => 34063 | 9 => 8721 | 10 => 10243 | 11 => 34584 | 12 => 4874 | 13 => 9995 | 14 => 34833 | 15 => 104453 | _ => 0
  | 7 => match lo with | 0 => 198916 | 1 => 36631 | 2 => 34063 | 3 => 6145 | 4 => 1025 | 5 => 12809 | 6 => 8717 | 7 => 9737 | 8 => 33820 | 9 => 79117 | 10 => 100625 | 11 => 46338 | 12 => 8735 | 13 => 4354 | 14 => 13065 | 15 => 3073 | _ => 0
  | 8 => match lo with | 0 => 15361 | 1 => 8202 | 2 => 8984 | 3 => 20247 | 4 => 18714 | 5 => 13325 | 6 => 10004 | 7 => 12810 | 8 => 76057 | 9 => 18714 | 10 => 135181 | 11 => 4876 | 12 => 8205 | 13 => 76062 | 14 => 19740 | 15 => 1027 | _ => 0
  | 9 => match lo with | 0 => 12809 | 1 => 13068 | 2 => 2051 | 3 => 14340 | 4 => 17931 | 5 => 70665 | 6 => 12551 | 7 => 28674 | 8 => 11015 | 9 => 82946 | 10 => 4104 | 11 => 76062 | 12 => 85520 | 13 => 2823 | 14 => 70409 | 15 => 2564 | _ => 0
  | 10 => match lo with | 0 => 19205 | 1 => 84249 | 2 => 78348 | 3 => 1025 | 4 => 8193 | 5 => 9751 | 6 => 9998 | 7 => 10774 | 8 => 25614 | 9 => 8202 | 10 => 17436 | 11 => 8987 | 12 => 8223 | 13 => 5646 | 14 => 69900 | 15 => 1282 | _ => 0
  | 11 => match lo with | 0 => 17164 | 1 => 10498 | 2 => 75272 | 3 => 19741 | 4 => 10501 | 5 => 11288 | 6 => 155655 | 7 => 18198 | 8 => 12295 | 9 => 8467 | 10 => 4360 | 11 => 81155 | 12 => 12300 | 13 => 4359 | 14 => 14595 | 15 => 142085 | _ => 0
  | 12 => match lo with | 0 => 11536 | 1 => 19206 | 2 => 8983 | 3 => 70406 | 4 => 213765 | 5 => 18962 | 6 => 4106 | 7 => 10778 | 8 => 8454 | 9 => 17938 | 10 => 20245 | 11 => 12290 | 12 => 14090 | 13 => 7170 | 14 => 8966 | 15 => 7681 | _ => 0
  | 13 => match lo with | 0 => 1025 | 1 => 72198 | 2 => 12552 | 3 => 66819 | 4 => 22788 | 5 => 8473 | 6 => 4099 | 7 => 19730 | 8 => 11014 | 9 => 17176 | 10 => 9224 | 11 => 75038 | 12 => 9498 | 13 => 82965 | 14 => 12550 | 15 => 8969 | _ => 0
  | 14 => match lo with | 0 => 4868 | 1 => 70926 | 2 => 19730 | 3 => 71938 | 4 => 2564 | 5 => 80898 | 6 => 12809 | 7 => 8470 | 8 => 9993 | 9 => 19228 | 10 => 18190 | 11 => 82958 | 12 => 82709 | 13 => 9993 | 14 => 17418 | 15 => 79371 | _ => 0
  | 15 => match lo with | 0 => 135693 | 1 => 17171 | 2 => 20488 | 3 => 19969 | 4 => 14849 | 5 => 5899 | 6 => 5389 | 7 => 5379 | 8 => 9499 | 9 => 79629 | 10 => 2051 | 11 => 12301 | 12 => 24587 | 13 => 74774 | 14 => 9243 | _ => 0
  | _ => 0

/-- Bitwise bilinear form `w₁ᵀ M_j w₂` on 8-bit masks for `nonbilin_bent4`. -/
def nonbilinFormBit (j : Fin 4) (w1 w2 : ℕ) : ℕ :=
  let row := nonbilinMatRows j
  (((w1 >>> 0) % 2) * bitDot8 (row 0) w2 +
   ((w1 >>> 1) % 2) * bitDot8 (row 1) w2 +
   ((w1 >>> 2) % 2) * bitDot8 (row 2) w2 +
   ((w1 >>> 3) % 2) * bitDot8 (row 3) w2 +
   ((w1 >>> 4) % 2) * bitDot8 (row 4) w2 +
   ((w1 >>> 5) % 2) * bitDot8 (row 5) w2 +
   ((w1 >>> 6) % 2) * bitDot8 (row 6) w2 +
   ((w1 >>> 7) % 2) * bitDot8 (row 7) w2) % 2

lemma nonbilinFormBit_eq (j : Fin 4) (w1 w2 : ℕ) :
    dotProduct (maskToVec8 w1) ((polarMat (nonbilin_bent4 j)).mulVec (maskToVec8 w2)) =
    (nonbilinFormBit j w1 w2 : ZMod 2) := by
  have hrow : ∀ r : Fin 8, (polarMat (nonbilin_bent4 j)).mulVec (maskToVec8 w2) r =
      (bitDot8 (nonbilinMatRows j r) w2 : ZMod 2) := fun r => by
    rw [← dotProduct_maskToVec8]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun c _ => by rw [nonbilin_polarMat_eq_rows]
  simp only [dotProduct, Fin.sum_univ_eight, hrow, nonbilinFormBit, maskToVec8]
  have hmod : ∀ n : ℕ, ((n % 2 : ℕ) : ZMod 2) = (n : ZMod 2) := fun n => by
    have := Nat.mod_add_div n 2
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc ((n % 2 : ℕ) : ZMod 2) = ((n % 2 + 2 * (n / 2) : ℕ) : ZMod 2) := by push_cast; rw [h2, zero_mul, add_zero]
      _ = (n : ZMod 2) := by rw [this]
  conv_rhs => rw [hmod]
  push_cast; rfl

/-- Pure-kernel verification of all 255 non-isotropy witnesses for `K(v)` (`v = 1..255`). -/
def checkNonbilinWitness (idx : Fin 255) : Bool :=
  let v := idx.val + 1
  let packed := nonbilinWitness idx
  let w1 := packed % 256
  let w2 := (packed >>> 8) % 256
  let jNat := (packed >>> 16) % 4
  let j : Fin 4 := ⟨jNat, Nat.mod_lt _ (by omega)⟩
  (nonbilinFormBit 0 w1 v == 0) && (nonbilinFormBit 1 w1 v == 0) &&
  (nonbilinFormBit 2 w1 v == 0) && (nonbilinFormBit 3 w1 v == 0) &&
  (nonbilinFormBit 0 w2 v == 0) && (nonbilinFormBit 1 w2 v == 0) &&
  (nonbilinFormBit 2 w2 v == 0) && (nonbilinFormBit 3 w2 v == 0) &&
  (nonbilinFormBit j w1 w2 == 1)

private lemma checkNonbilinWitness_2d :
    ∀ hi : Fin 16, ∀ lo : Fin 16, ∀ h : hi.val * 16 + lo.val < 255,
      checkNonbilinWitness ⟨hi.val * 16 + lo.val, h⟩ = true := by
  decide

lemma checkNonbilinWitness_all : ∀ idx : Fin 255, checkNonbilinWitness idx = true := by
  intro idx
  let hi : Fin 16 := ⟨idx.val / 16, by have := idx.isLt; omega⟩
  let lo : Fin 16 := ⟨idx.val % 16, Nat.mod_lt _ (by omega)⟩
  have heq : (⟨hi.val * 16 + lo.val, by dsimp [hi, lo]; have := idx.isLt; omega⟩ : Fin 255) = idx :=
    Fin.ext (by dsimp [hi, lo]; omega)
  rw [← heq]
  exact checkNonbilinWitness_2d hi lo _

/-- **Zero Common 4D Lagrangians for `nonbilin_bent4`:**
There is NO 4-dimensional subspace `L ≤ Vec 8` that is simultaneously totally isotropic for all
4 alternating polar forms of `nonbilin_bent4` — proving that `nonbilin_bent4` is genuinely
non-bilinear (not `GL₈(𝔽₂)`-equivalent to ANY bilinear map on `𝔽₂⁴ × 𝔽₂⁴`)! -/
theorem nonbilin_bent4_no_lagrangian (L : Submodule (ZMod 2) (Vec 8))
    (hdim : Module.finrank (ZMod 2) L = 4)
    (hiso : ∀ j : Fin 4, ∀ x ∈ L, ∀ y ∈ L, dotProduct x ((polarMat (nonbilin_bent4 j)).mulVec y) = 0) :
    False := by
  have hne_bot : L ≠ ⊥ := by intro h; rw [h, finrank_bot] at hdim; omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨v, hv_mem, hv_ne⟩
  -- Define K(v) = ker (w ↦ (w ⬝ᵥ M_j v)_{j=0..3})!
  let KvMap : Vec 8 →ₗ[ZMod 2] Vec 4 :=
    { toFun := fun w j => dotProduct w ((polarMat (nonbilin_bent4 j)).mulVec v)
      map_add' := fun a b => by ext j; simp [add_dotProduct]
      map_smul' := fun c a => by ext j; simp [smul_dotProduct] }
  let Kv : Submodule (ZMod 2) (Vec 8) := LinearMap.ker KvMap
  -- L ≤ Kv by total isotropy of L and v ∈ L!
  have hL_le : L ≤ Kv := fun x hx => by
    rw [LinearMap.mem_ker]; ext j; exact hiso j x hx v hv_mem
  -- KvMap is surjective because M_0 v .. M_3 v are linearly independent (all nonzero combos have rank 8)!
  have hKv_surj : LinearMap.range KvMap = ⊤ := by
    by_contra hne_top
    have hlt : Module.finrank (ZMod 2) (LinearMap.range KvMap) < 4 := by
      have hle := Submodule.finrank_le (LinearMap.range KvMap)
      rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at hle
      by_contra hge
      exact hne_top (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi (ZMod 2), Fintype.card_fin]; omega))
    rcases exists_orth_vec_of_finrank_lt (LinearMap.range KvMap) hlt with ⟨c, hc_ne, hc_orth⟩
    -- Then ∀ w : Vec 8, dotProduct w ((polarMat (linComb c nonbilin_bent4)).mulVec v) = 0!
    have hzero : (polarMat (linComb c nonbilin_bent4)).mulVec v = 0 := by
      ext r
      have hw := hc_orth (KvMap (Pi.single r 1)) (LinearMap.mem_range_self _ _)
      have heq : dotProduct (KvMap (Pi.single r 1)) c = ((polarMat (linComb c nonbilin_bent4)).mulVec v) r := by
        rw [nonbilin_linComb_polarMat]
        have hkv : ∀ j : Fin 4, KvMap (Pi.single r 1) j = ((polarMat (nonbilin_bent4 j)).mulVec v) r := fun j => by
          change dotProduct (Pi.single r 1) ((polarMat (nonbilin_bent4 j)).mulVec v) = _
          rw [single_dotProduct, one_mul]
        simp only [dotProduct, hkv, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [heq] at hw; exact hw
    have hrk8 : (polarMat (linComb c nonbilin_bent4)).rank = 8 := nonbilin_bent4_all_rk8 c hc_ne
    exact hv_ne ((rank_eq_full_iff_mulVec_inj _).mp hrk8 v hzero)
  have hKv_dim : Module.finrank (ZMod 2) Kv = 4 := by
    have hdim_eq := LinearMap.finrank_range_add_finrank_ker KvMap
    rw [hKv_surj, finrank_top, Module.finrank_pi (ZMod 2), Fintype.card_fin,
      Module.finrank_pi (ZMod 2), Fintype.card_fin] at hdim_eq
    change Module.finrank (ZMod 2) (LinearMap.ker KvMap) = 4; omega
  -- Since L ≤ Kv and finrank L = 4 = finrank Kv, L = Kv!
  have hL_eq_Kv : L = Kv := Submodule.eq_of_le_of_finrank_eq hL_le (by rw [hdim, hKv_dim])
  -- Encode v as vNat ∈ {1..255} and evaluate its verified witness (w1, w2, j)!
  let vNat := vecToNat v
  have hv_pos : 0 < vNat := Nat.pos_of_ne_zero (mt (vecToNat_eq_zero_iff v).mp hv_ne)
  have hv_lt : vNat < 256 := vecToNat_lt v
  have hv_mask : maskToVec8 vNat = v := by
    rw [maskToVec8_eq_natToVec, natToVec_vecToNat]
  let idx : Fin 255 := ⟨vNat - 1, by omega⟩
  have hchk := checkNonbilinWitness_all idx
  simp only [checkNonbilinWitness, Bool.and_eq_true, beq_iff_eq, show idx.val + 1 = vNat by dsimp [idx]; omega] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨h10, h11⟩, h12⟩, h13⟩, h20⟩, h21⟩, h22⟩, h23⟩, hj12⟩
  let packed := nonbilinWitness idx
  let w1 := maskToVec8 (packed % 256)
  let w2 := maskToVec8 ((packed >>> 8) % 256)
  let j : Fin 4 := ⟨(packed >>> 16) % 4, Nat.mod_lt _ (by omega)⟩
  have hw1_Kv : w1 ∈ Kv := by
    rw [LinearMap.mem_ker]; ext k
    change dotProduct w1 ((polarMat (nonbilin_bent4 k)).mulVec v) = 0
    rw [← hv_mask, nonbilinFormBit_eq]
    fin_cases k
    · change (nonbilinFormBit 0 (packed % 256) vNat : ZMod 2) = 0; dsimp only [packed]; rw [h10]; rfl
    · change (nonbilinFormBit 1 (packed % 256) vNat : ZMod 2) = 0; dsimp only [packed]; rw [h11]; rfl
    · change (nonbilinFormBit 2 (packed % 256) vNat : ZMod 2) = 0; dsimp only [packed]; rw [h12]; rfl
    · change (nonbilinFormBit 3 (packed % 256) vNat : ZMod 2) = 0; dsimp only [packed]; rw [h13]; rfl
  have hw2_Kv : w2 ∈ Kv := by
    rw [LinearMap.mem_ker]; ext k
    change dotProduct w2 ((polarMat (nonbilin_bent4 k)).mulVec v) = 0
    rw [← hv_mask, nonbilinFormBit_eq]
    fin_cases k
    · change (nonbilinFormBit 0 ((packed >>> 8) % 256) vNat : ZMod 2) = 0; dsimp only [packed]; rw [h20]; rfl
    · change (nonbilinFormBit 1 ((packed >>> 8) % 256) vNat : ZMod 2) = 0; dsimp only [packed]; rw [h21]; rfl
    · change (nonbilinFormBit 2 ((packed >>> 8) % 256) vNat : ZMod 2) = 0; dsimp only [packed]; rw [h22]; rfl
    · change (nonbilinFormBit 3 ((packed >>> 8) % 256) vNat : ZMod 2) = 0; dsimp only [packed]; rw [h23]; rfl
  have hiso12 := hiso j w1 (hL_eq_Kv.symm ▸ hw1_Kv) w2 (hL_eq_Kv.symm ▸ hw2_Kv)
  change dotProduct (maskToVec8 (packed % 256)) ((polarMat (nonbilin_bent4 j)).mulVec (maskToVec8 ((packed >>> 8) % 256))) = 0 at hiso12
  rw [nonbilinFormBit_eq] at hiso12
  dsimp only [j, packed] at hiso12
  rw [hj12] at hiso12
  exact one_ne_zero hiso12

end RhoFloor.Frontier.Track40DivAlg
