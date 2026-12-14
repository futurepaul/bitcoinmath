module

public import Mathlib
public import BeyondDegUnaryEC.BombieriFence2
public import BeyondDegUnaryEC.Secp256k1
public import BeyondDegUnaryEC.P521

/-!
# Elementary `A/(f)` Matrix-Trace Theorem, Ideal Factorization, Finite Euler Product,
and Complete Fence 1 Discharge

Part 2 of the split Track 18 development (strictly `< 10,000` physical lines):
1. Short-exact-sequence trace additivity and universal `a,b`-free `A/(f)` matrix-trace
   formulas (`quotTrace_X`, `quotTrace_Y`) with zero differentials or residue calculus.
2. Elementary ideal factorization (`divIdeal_injective`, `exists_monic_of_divSum_eq_zero`,
   `exists_divIdeal_eq_span`), Frobenius descent, exact bijection `divEquivParam`, and
   exact divisor-character vanishing `c_d = 0` (`d ≥ 5` for `η ≠ 0`, `d ≥ 4` for `η = 0, ξ ≠ 0`).
3. Purely finite `PowerSeries ℂ` Euler product, Newton's identities (`divCharSum_newton_rec`),
   algebraic root extraction (`exists_Lpoly_roots_of_eta_ne_zero`, `exists_Lpoly_roots_of_eta_eq_zero`),
   and cofactor-1 bijection helper (`shortWeierstrass_cofactor_one_card_and_sum`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536

namespace BeyondDegUnaryEC.EllipticWeil

open scoped BigOperators Polynomial
open Finset Polynomial
open BeyondDegUnaryEC BeyondDegUnaryEC.WeilCharSumEngine

/-! ## Section 3: Elementary `A / (f)` Matrix-Trace Theorem (ZERO Differentials, ZERO Residue Theorem!) -/

section Section3QuotientTrace

open scoped Classical

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

/-- Generic short-exact-sequence trace additivity over any field `K`:
if `0 → U --i--> V --p--> W → 0` is exact with finite-dimensional `U, W` and linear endomorphisms
`TU, TV, TW` intertwined by `i, p`, then `trace K V TV = trace K U TU + trace K W TW`! -/
theorem linearMap_trace_exact_seq
    {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]
    (i : U →ₗ[K] V) (p : V →ₗ[K] W)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    (TU : U →ₗ[K] U) (TV : V →ₗ[K] V) (TW : W →ₗ[K] W)
    (hcomm_i : TV ∘ₗ i = i ∘ₗ TU) (hcomm_p : TW ∘ₗ p = p ∘ₗ TV) :
    LinearMap.trace K V TV = LinearMap.trace K U TU + LinearMap.trace K W TW := by
  let bU := Module.finBasis K U
  let bW := Module.finBasis K W
  -- Choose a section `s_vec : Fin (finrank K W) → V` lifting `bW`:
  choose s_vec hs_vec using fun j : Fin (Module.finrank K W) => hp (bW j)
  let v : Fin (Module.finrank K U) ⊕ Fin (Module.finrank K W) → V :=
    Sum.elim (fun a => i (bU a)) s_vec
  have hv_li : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hp_sum : ∑ b : Fin (Module.finrank K W), c (Sum.inr b) • bW b = 0 := by
      have hp0 := congrArg p hc
      rw [map_zero, map_sum, Fintype.sum_sum_type] at hp0
      have hleft : ∑ a : Fin (Module.finrank K U), p (c (Sum.inl a) • v (Sum.inl a)) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [map_smul]
        have hmem : i (bU a) ∈ LinearMap.ker p := by rw [← hex]; exact ⟨bU a, rfl⟩
        rw [show v (Sum.inl a) = i (bU a) from rfl, LinearMap.mem_ker.mp hmem, smul_zero]
      rw [hleft, zero_add] at hp0
      rw [← hp0]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul]; change _ = c (Sum.inr b) • p (s_vec b); rw [hs_vec b]
    have hc_inr : ∀ b, c (Sum.inr b) = 0 := Fintype.linearIndependent_iff.mp bW.linearIndependent _ hp_sum
    have hc_inl_sum : i (∑ a : Fin (Module.finrank K U), c (Sum.inl a) • bU a) = 0 := by
      rw [Fintype.sum_sum_type] at hc
      have hright : ∑ b : Fin (Module.finrank K W), c (Sum.inr b) • v (Sum.inr b) = 0 :=
        Finset.sum_eq_zero fun b _ => by rw [hc_inr b, zero_smul]
      rw [hright, add_zero] at hc
      rw [map_sum]; simpa [v] using hc
    have hu0 : ∑ a : Fin (Module.finrank K U), c (Sum.inl a) • bU a = 0 := hi (hc_inl_sum.trans (map_zero i).symm)
    have hc_inl : ∀ a, c (Sum.inl a) = 0 := Fintype.linearIndependent_iff.mp bU.linearIndependent _ hu0
    rintro (a | b)
    · exact hc_inl a
    · exact hc_inr b
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro x _
    let w_part : V := ∑ b : Fin (Module.finrank K W), (bW.repr (p x) b) • s_vec b
    have hp_diff : p (x - w_part) = 0 := by
      rw [map_sub, map_sum]
      have hpw : ∑ b : Fin (Module.finrank K W), p ((bW.repr (p x) b) • s_vec b) = p x := by
        calc _ = ∑ b : Fin (Module.finrank K W), (bW.repr (p x) b) • bW b :=
              Finset.sum_congr rfl fun b _ => by rw [map_smul, hs_vec b]
          _ = p x := bW.sum_repr (p x)
      rw [hpw, sub_self]
    have hmem : x - w_part ∈ LinearMap.range i := by rw [hex]; exact LinearMap.mem_ker.mpr hp_diff
    rcases hmem with ⟨u, hu⟩
    have hx_eq : x = (∑ a : Fin (Module.finrank K U), (bU.repr u a) • v (Sum.inl a)) +
        (∑ b : Fin (Module.finrank K W), (bW.repr (p x) b) • v (Sum.inr b)) := by
      have hu' : x - w_part = ∑ a : Fin (Module.finrank K U), (bU.repr u a) • v (Sum.inl a) := by
        rw [← hu]
        conv_lhs => rw [← bU.sum_repr u]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => by rw [map_smul]; rfl
      calc x = (x - w_part) + w_part := by abel
        _ = _ := by rw [hu']; rfl
    rw [hx_eq]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩))
      (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩))
  let bV : Module.Basis (Fin (Module.finrank K U) ⊕ Fin (Module.finrank K W)) K V :=
    Module.Basis.mk hv_li hv_span
  have hbV_inl : ∀ a, bV (Sum.inl a) = i (bU a) := fun a => by simp [bV, v]
  have hbV_inr : ∀ b, bV (Sum.inr b) = s_vec b := fun b => by simp [bV, v]
  rw [LinearMap.trace_eq_matrix_trace K bV, LinearMap.trace_eq_matrix_trace K bU,
    LinearMap.trace_eq_matrix_trace K bW]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : TV (bV (Sum.inl a)) = ∑ a' : Fin (Module.finrank K U), (bU.repr (TU (bU a)) a') • bV (Sum.inl a') := by
      rw [hbV_inl]
      have hc := LinearMap.congr_fun hcomm_i (bU a)
      simp only [LinearMap.comp_apply] at hc
      rw [hc]
      conv_lhs => rw [← bU.sum_repr (TU (bU a))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a' _ => by rw [map_smul, hbV_inl]
    rw [h1, map_sum, finsupp_sum_apply]
    rw [Finset.sum_eq_single a]
    · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro a' _ ha'
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply,
        ite_eq_right (fun h => ha' (Sum.inl.inj h)), smul_eq_mul, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ a) hnot
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hproj : p (TV (bV (Sum.inr b))) = ∑ b' : Fin (Module.finrank K W),
        (bV.repr (TV (bV (Sum.inr b))) (Sum.inr b')) • bW b' := by
      conv_lhs => rw [← bV.sum_repr (TV (bV (Sum.inr b)))]
      rw [map_sum, Fintype.sum_sum_type]
      have hleft : ∑ a' : Fin (Module.finrank K U), p (bV.repr (TV (bV (Sum.inr b))) (Sum.inl a') • bV (Sum.inl a')) = 0 := by
        refine Finset.sum_eq_zero fun a' _ => ?_
        rw [map_smul, hbV_inl]
        have hmem : i (bU a') ∈ LinearMap.ker p := by rw [← hex]; exact ⟨bU a', rfl⟩
        rw [LinearMap.mem_ker.mp hmem, smul_zero]
      rw [hleft, zero_add]
      refine Finset.sum_congr rfl fun b' _ => by rw [map_smul, hbV_inr b', hs_vec b']
    have hTW : p (TV (bV (Sum.inr b))) = TW (bW b) := by
      have hc := LinearMap.congr_fun hcomm_p (bV (Sum.inr b))
      simp only [LinearMap.comp_apply] at hc
      rw [← hc, hbV_inr b, hs_vec b]
    rw [hTW] at hproj
    have hrepr := congrArg (fun w => bW.repr w b) hproj
    rw [map_sum, finsupp_sum_apply] at hrepr
    rw [Finset.sum_eq_single b] at hrepr
    · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, ite_eq_left rfl, smul_eq_mul, mul_one] at hrepr
      exact hrepr.symm
    · intro b' _ hb'
      rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, ite_eq_right hb', smul_eq_mul, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ b) hnot

namespace EllipticCoordRing

variable {K : Type*} [Field K] {a b : K}

/-- Canonical monic pole-order basis `e_n` of `EllipticCoordRing K 1 a b`:
`e_0 = 1`, `e_1 = 0` (Weierstrass gap), `e_{2m} = x^m`, `e_{2m+3} = x^m y`. -/
noncomputable def eBasis (a b : K) (n : ℕ) : EllipticCoordRing K 1 a b :=
  if n = 1 then 0
  else if n % 2 = 0 then ⟨X ^ (n / 2), 0⟩
  else ⟨0, X ^ ((n - 3) / 2)⟩

/-- Coefficient of `e_n` in `u ∈ EllipticCoordRing K 1 a b` (`0` at the gap `n = 1`). -/
noncomputable def coeffE (u : EllipticCoordRing K 1 a b) (n : ℕ) : K :=
  if n = 1 then 0
  else if n % 2 = 0 then u.fst.coeff (n / 2)
  else u.snd.coeff ((n - 3) / 2)

lemma eBasis_zero : eBasis a b 0 = 1 := by
  unfold eBasis; simp; rfl

lemma eBasis_one : eBasis a b 1 = 0 := by unfold eBasis; simp

lemma eBasis_two : eBasis a b 2 = ⟨X, 0⟩ := by unfold eBasis; simp

lemma eBasis_three : eBasis a b 3 = ⟨0, 1⟩ := by unfold eBasis; simp

lemma eBasis_four : eBasis a b 4 = ⟨X ^ 2, 0⟩ := by unfold eBasis; simp

lemma degInf_eBasis {n : ℕ} (hn : n ≠ 1) :
    (normPoly (eBasis a b n)).degree = (n : ℕ) := by
  unfold eBasis
  rw [ite_eq_right hn]
  split_ifs with hev
  · rw [normPoly_degree_eq_max one_ne_zero]
    have hne : (X ^ (n / 2) : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    simp only [hne, ↓reduceIte, natDegree_X_pow, bot_le, max_eq_left]
    exact_mod_cast (by omega : 2 * (n / 2) = n)
  · rw [normPoly_degree_eq_max one_ne_zero]
    have hne : (X ^ ((n - 3) / 2) : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
    simp only [hne, ↓reduceIte, natDegree_X_pow, bot_le, max_eq_right]
    exact_mod_cast (by omega : 2 * ((n - 3) / 2) + 3 = n)

lemma coeffE_zero (n : ℕ) : coeffE (0 : EllipticCoordRing K 1 a b) n = 0 := by
  unfold coeffE; split_ifs <;> rfl

lemma coeffE_add (u v : EllipticCoordRing K 1 a b) (n : ℕ) :
    coeffE (u + v) n = coeffE u n + coeffE v n := by
  unfold coeffE
  split_ifs
  · ring
  · exact coeff_add u.fst v.fst _
  · exact coeff_add u.snd v.snd _

lemma coeffE_sub (u v : EllipticCoordRing K 1 a b) (n : ℕ) :
    coeffE (u - v) n = coeffE u n - coeffE v n := by
  unfold coeffE
  split_ifs
  · ring
  · exact coeff_sub u.fst v.fst _
  · exact coeff_sub u.snd v.snd _

lemma coeffE_neg (u : EllipticCoordRing K 1 a b) (n : ℕ) :
    coeffE (-u) n = -coeffE u n := by
  unfold coeffE
  split_ifs
  · ring
  · exact coeff_neg u.fst _
  · exact coeff_neg u.snd _

lemma coeffE_smul (c : K) (u : EllipticCoordRing K 1 a b) (n : ℕ) :
    coeffE (c • u) n = c * coeffE u n := by
  unfold coeffE
  split_ifs
  · ring
  · exact coeff_C_mul u.fst
  · exact coeff_C_mul u.snd

lemma coeffE_sum {ι : Type*} (s : Finset ι) (f : ι → EllipticCoordRing K 1 a b) (n : ℕ) :
    coeffE (∑ i ∈ s, f i) n = ∑ i ∈ s, coeffE (f i) n := by
  induction s using Finset.induction with
  | empty => simp [coeffE_zero]
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, coeffE_add, ih]

lemma coeffE_eBasis (m n : ℕ) :
    coeffE (eBasis a b m) n = if n ≠ 1 ∧ m = n then 1 else 0 := by
  by_cases hm1 : m = 1
  · subst m; rw [eBasis_one, coeffE_zero, ite_eq_right (by omega)]
  · unfold coeffE eBasis
    by_cases hn1 : n = 1
    · simp [hn1]
    · rw [ite_eq_right hn1, ite_eq_right hm1]
      by_cases hmev : m % 2 = 0 <;> by_cases hnev : n % 2 = 0
      · simp only [hmev, hnev, ↓reduceIte, hn1, ne_eq, not_false_eq_true, true_and, coeff_X_pow]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl
      · simp only [hmev, hnev, ↓reduceIte, hn1, ne_eq, not_false_eq_true, true_and, coeff_zero]
        exact (ite_eq_right (by omega : m ≠ n)).symm
      · simp only [hmev, hnev, ↓reduceIte, hn1, ne_eq, not_false_eq_true, true_and, coeff_zero]
        exact (ite_eq_right (by omega : m ≠ n)).symm
      · simp only [hmev, hnev, ↓reduceIte, hn1, ne_eq, not_false_eq_true, true_and, coeff_X_pow]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl

lemma coeffE_eq_zero_of_degInf_lt {u : EllipticCoordRing K 1 a b} {n : ℕ}
    (h : (normPoly u).degree < (n : ℕ)) : coeffE u n = 0 := by
  rw [normPoly_degree_eq_max one_ne_zero u] at h
  unfold coeffE
  split_ifs with hn1 hnev
  · rfl
  · by_cases hf : u.fst = 0
    · rw [hf, coeff_zero]
    · have h1 := lt_of_le_of_lt (le_max_left _ _) h
      rw [ite_eq_right (fun e => absurd e hf)] at h1
      have hlt : 2 * u.fst.natDegree < n := WithBot.coe_lt_coe.mp h1
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · by_cases hg : u.snd = 0
    · rw [hg, coeff_zero]
    · have h2 := lt_of_le_of_lt (le_max_right _ _) h
      rw [ite_eq_right (fun e => absurd e hg)] at h2
      have hlt : 2 * u.snd.natDegree + 3 < n := WithBot.coe_lt_coe.mp h2
      exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma coeffE_eq_zero_of_degInf_le_lt {u : EllipticCoordRing K 1 a b} {D n : ℕ}
    (h : (normPoly u).degree ≤ (D : ℕ)) (hn : D < n) : coeffE u n = 0 :=
  coeffE_eq_zero_of_degInf_lt (h.trans_lt (WithBot.coe_lt_coe.mpr hn))

lemma ext_coeffE {u v : EllipticCoordRing K 1 a b}
    (h : ∀ n : ℕ, coeffE u n = coeffE v n) : u = v := by
  apply EllipticCoordRing.ext
  · refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
    have h2m := h (2 * m)
    unfold coeffE at h2m
    have hne1 : 2 * m ≠ 1 := by omega
    have hev : (2 * m) % 2 = 0 := by omega
    rw [ite_eq_right hne1, ite_eq_left hev, ite_eq_right hne1, ite_eq_left hev] at h2m
    simpa [Nat.mul_div_cancel_left m (by decide : 0 < 2)] using h2m
  · refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
    have h2m3 := h (2 * m + 3)
    unfold coeffE at h2m3
    have hne1 : 2 * m + 3 ≠ 1 := by omega
    have hodd : ¬ (2 * m + 3) % 2 = 0 := by omega
    rw [ite_eq_right hne1, ite_eq_right hodd, ite_eq_right hne1, ite_eq_right hodd] at h2m3
    simpa [show (2 * m + 3 - 3) / 2 = m by omega] using h2m3

lemma eq_sum_coeffE_of_degInf_le {u : EllipticCoordRing K 1 a b} {M : ℕ}
    (h : (normPoly u).degree ≤ (M : ℕ)) :
    u = ∑ n ∈ (Finset.range (M + 1)).erase 1, coeffE u n • eBasis a b n := by
  apply ext_coeffE; intro k
  rw [coeffE_sum]
  simp_rw [coeffE_smul, coeffE_eBasis]
  by_cases hk1 : k = 1
  · subst hk1
    simp [coeffE]
  · by_cases hkM : k ≤ M
    · rw [Finset.sum_eq_single k]
      · simp [hk1]
      · intro n _ hnk; simp [hnk]
      · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hk1, Finset.mem_range.mpr (by omega)⟩) hnot
    · rw [coeffE_eq_zero_of_degInf_le_lt h (by omega)]
      refine (Finset.sum_eq_zero fun n hn => ?_).symm
      have hnM : n ≤ M := by have := Finset.mem_range.mp (Finset.mem_erase.mp hn).2; omega
      simp [show n ≠ k by omega]

lemma degInf_le_of_coeffE_zero {u : EllipticCoordRing K 1 a b} {M : ℕ}
    (h : ∀ n, M < n → coeffE u n = 0) : (normPoly u).degree ≤ (M : ℕ) := by
  rw [normPoly_degree_eq_max one_ne_zero u]
  refine max_le ?_ ?_
  · by_cases hf : u.fst = 0
    · rw [ite_eq_left hf]; exact bot_le
    · rw [ite_eq_right (fun e => absurd e hf)]
      have hne : u.fst.coeff u.fst.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hf
      have hle : 2 * u.fst.natDegree ≤ M := by
        by_contra hgt; push Not at hgt
        have h0 := h (2 * u.fst.natDegree) hgt
        unfold coeffE at h0
        rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h0
        rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h0
        exact hne h0
      exact WithBot.coe_le_coe.mpr hle
  · by_cases hg : u.snd = 0
    · rw [ite_eq_left hg]; exact bot_le
    · rw [ite_eq_right (fun e => absurd e hg)]
      have hne : u.snd.coeff u.snd.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hg
      have hle : 2 * u.snd.natDegree + 3 ≤ M := by
        by_contra hgt; push Not at hgt
        have h0 := h (2 * u.snd.natDegree + 3) hgt
        unfold coeffE at h0
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
          show (2 * u.snd.natDegree + 3 - 3) / 2 = u.snd.natDegree by omega] at h0
        exact hne h0
      exact WithBot.coe_le_coe.mpr hle

lemma leadCoeffE_ne_zero {u : EllipticCoordRing K 1 a b} {D : ℕ}
    (hdeg : (normPoly u).degree = (D : ℕ)) : coeffE u D ≠ 0 := by
  have hne1 : D ≠ 1 := fun h1 => degInf_ne_one one_ne_zero u (h1 ▸ hdeg)
  rw [normPoly_degree_eq_max one_ne_zero u] at hdeg
  unfold coeffE; rw [ite_eq_right hne1]
  by_cases hD : D % 2 = 0
  · rw [ite_eq_left hD]
    have hsnd_lt : (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) < (D : ℕ) := by
      by_cases hg : u.snd = 0
      · rw [ite_eq_left hg]; exact WithBot.bot_lt_coe D
      · rw [ite_eq_right (fun e => absurd e hg)]
        have hle := le_max_right (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
          (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ))
        rw [hdeg, ite_eq_right (fun e => absurd e hg)] at hle
        have hnat : 2 * u.snd.natDegree + 3 ≤ D := by exact_mod_cast hle
        exact_mod_cast (by omega : 2 * u.snd.natDegree + 3 < D)
    have hfst_eq : (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ)) = (D : ℕ) := by
      rcases max_choice (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
          (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) with h1 | h2
      · rwa [h1] at hdeg
      · exfalso; rw [h2] at hdeg; exact hsnd_lt.ne hdeg
    have hf : u.fst ≠ 0 := fun h0 => by rw [ite_eq_left h0] at hfst_eq; exact WithBot.bot_ne_coe hfst_eq
    rw [ite_eq_right (fun e => absurd e hf)] at hfst_eq
    have hnat_eq : 2 * u.fst.natDegree = D := WithBot.coe_injective hfst_eq
    have hnat : u.fst.natDegree = D / 2 := by omega
    rw [← hnat]; exact leadingCoeff_ne_zero.mpr hf
  · rw [ite_eq_right hD]
    have hfst_lt : (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ)) < (D : ℕ) := by
      by_cases hf : u.fst = 0
      · rw [ite_eq_left hf]; exact WithBot.bot_lt_coe D
      · rw [ite_eq_right (fun e => absurd e hf)]
        have hle := le_max_left (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
          (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ))
        rw [hdeg, ite_eq_right (fun e => absurd e hf)] at hle
        have hnat : 2 * u.fst.natDegree ≤ D := by exact_mod_cast hle
        exact_mod_cast (by omega : 2 * u.fst.natDegree < D)
    have hsnd_eq : (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) = (D : ℕ) := by
      rcases max_choice (if u.fst = 0 then ⊥ else ((2 * u.fst.natDegree : ℕ) : WithBot ℕ))
          (if u.snd = 0 then ⊥ else ((2 * u.snd.natDegree + 3 : ℕ) : WithBot ℕ)) with h1 | h2
      · exfalso; rw [h1] at hdeg; exact hfst_lt.ne hdeg
      · rwa [h2] at hdeg
    have hg : u.snd ≠ 0 := fun h0 => by rw [ite_eq_left h0] at hsnd_eq; exact WithBot.bot_ne_coe hsnd_eq
    rw [ite_eq_right (fun e => absurd e hg)] at hsnd_eq
    have hnat_eq : 2 * u.snd.natDegree + 3 = D := WithBot.coe_injective hsnd_eq
    have hnat : u.snd.natDegree = (D - 3) / 2 := by omega
    rw [← hnat]; exact leadingCoeff_ne_zero.mpr hg

/-- Exact coefficient shift under multiplication by `e_2 = x`. -/
lemma coeffE_eBasis2_mul (u : EllipticCoordRing K 1 a b) (m : ℕ) :
    coeffE (eBasis a b 2 * u) m = if 2 ≤ m then coeffE u (m - 2) else 0 := by
  have hmul : eBasis a b 2 * u = ⟨X * u.fst, X * u.snd⟩ := by
    rw [eBasis_two]; apply EllipticCoordRing.ext <;> [change X * u.fst + H 1 a b * 0 * u.snd = _; change X * u.snd + 0 * u.fst = _] <;> ring
  rw [hmul]; unfold coeffE
  by_cases hm2 : 2 ≤ m
  · rw [ite_eq_left hm2, ite_eq_right (by omega : m ≠ 1)]
    by_cases hmev : m % 2 = 0
    · rw [ite_eq_left hmev, ite_eq_right (by omega : m - 2 ≠ 1), ite_eq_left (by omega : (m - 2) % 2 = 0)]
      have hdiv : m / 2 = (m - 2) / 2 + 1 := by omega
      rw [hdiv, coeff_X_mul]
    · rw [ite_eq_right hmev]
      by_cases hm3 : m = 3
      · subst hm3; simp
      · rw [ite_eq_right (by omega : m - 2 ≠ 1), ite_eq_right (by omega : (m - 2) % 2 ≠ 0)]
        have hdiv : (m - 3) / 2 = (m - 2 - 3) / 2 + 1 := by omega
        rw [hdiv, coeff_X_mul]
  · rw [ite_eq_right hm2]
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · simp
    · simp

/-- Exact coefficient shift under multiplication by `e_4 = x^2`. -/
lemma coeffE_eBasis4_mul (u : EllipticCoordRing K 1 a b) (m : ℕ) :
    coeffE (eBasis a b 4 * u) m = if 4 ≤ m then coeffE u (m - 4) else 0 := by
  have h4 : eBasis a b 4 = eBasis a b 2 * eBasis a b 2 := by
    rw [eBasis_four, eBasis_two]
    apply EllipticCoordRing.ext <;> [change X ^ 2 = X * X + H 1 a b * 0 * 0; change (0 : K[X]) = X * 0 + 0 * X] <;> ring
  rw [h4, mul_assoc, coeffE_eBasis2_mul, coeffE_eBasis2_mul]
  split_ifs with h1 h2 h3
  · rw [show m - 2 - 2 = m - 4 by omega]
  · omega
  · omega
  · rfl
  · omega
  · rfl

/-- Exact multiplication formula for `e_3 = y`: for any `u` and any `m`,
`coeffE (e_3 * u) m` equals `coeffE u (m - 3)` (for `m ≥ 3` odd, or `m ≥ 4` even up to `a, b` terms
from `coeffE u (m + 1)` and `coeffE u (m + 3)`!). -/
lemma coeffE_eBasis3_mul (u : EllipticCoordRing K 1 a b) (m : ℕ) :
    coeffE (eBasis a b 3 * u) m =
      if m = 1 then 0
      else if m % 2 = 0 then
        (if 6 ≤ m then coeffE u (m - 3) else 0) +
        (if 2 ≤ m then a * coeffE u (m + 1) else 0) +
        b * coeffE u (m + 3)
      else coeffE u (m - 3) := by
  have hmul : eBasis a b 3 * u = ⟨(X ^ 3 + C a * X + C b) * u.snd, u.fst⟩ := by
    rw [eBasis_three]; apply EllipticCoordRing.ext
    · change 0 * u.fst + H 1 a b * 1 * u.snd = _; unfold H; simp
    · change 0 * u.snd + 1 * u.fst = _; ring
  rw [hmul]; unfold coeffE
  by_cases hm1 : m = 1
  · simp [hm1]
  · rw [ite_eq_right hm1, ite_eq_right hm1]
    by_cases hmev : m % 2 = 0
    · rw [ite_eq_left hmev, ite_eq_left hmev]
      have hrew : ((X ^ 3 + C a * X + C b) * u.snd : K[X]) =
          X ^ 3 * u.snd + C a * (X * u.snd) + C b * u.snd := by ring
      rw [hrew, coeff_add, coeff_add, coeff_X_pow_mul', coeff_C_mul, coeff_C_mul]
      congr 1
      · congr 1
        · by_cases hm6 : 6 ≤ m
          · rw [ite_eq_left (by omega : 3 ≤ m / 2), ite_eq_left hm6,
              ite_eq_right (by omega : m - 3 ≠ 1), ite_eq_right (by omega : (m - 3) % 2 ≠ 0)]
            congr 1; omega
          · rw [ite_eq_right (by omega : ¬ 3 ≤ m / 2), ite_eq_right hm6]
        · by_cases hm2 : 2 ≤ m
          · rw [ite_eq_left hm2, ite_eq_right (by omega : m + 1 ≠ 1), ite_eq_right (by omega : (m + 1) % 2 ≠ 0)]
            have hdiv : m / 2 = (m + 1 - 3) / 2 + 1 := by omega
            rw [hdiv, coeff_X_mul]
          · have hm0 : m = 0 := by omega
            subst hm0; simp
      · rw [ite_eq_right (by omega : m + 3 ≠ 1), ite_eq_right (by omega : (m + 3) % 2 ≠ 0)]
        have hdiv : m / 2 = (m + 3 - 3) / 2 := by omega
        rw [hdiv]
    · rw [ite_eq_right hmev, ite_eq_right hmev, ite_eq_right (by omega : m - 3 ≠ 1),
        ite_eq_left (by omega : (m - 3) % 2 = 0)]

/-- **KEY `y`-SHIFT COLLAPSE:** When `degInf f ≤ D` (`D ≥ 2`) and `m ≥ max D 3`, ALL `a, b` terms
in `coeffE (e_3 * f) m` vanish identically, giving `coeffE (e_3 * f) m = coeffE f (m - 3)`! -/
lemma coeffE_eBasis3_mul_of_ge {f : EllipticCoordRing K 1 a b} {D m : ℕ}
    (hf : (normPoly f).degree ≤ (D : ℕ)) (hmD : D ≤ m) (hm3 : 3 ≤ m) :
    coeffE (eBasis a b 3 * f) m = coeffE f (m - 3) := by
  rw [coeffE_eBasis3_mul, ite_eq_right (by omega : m ≠ 1)]
  by_cases hmev : m % 2 = 0
  · rw [ite_eq_left hmev]
    have h1 : coeffE f (m + 1) = 0 := coeffE_eq_zero_of_degInf_le_lt hf (by omega)
    have h3 : coeffE f (m + 3) = 0 := coeffE_eq_zero_of_degInf_le_lt hf (by omega)
    rw [h1, h3]
    by_cases hm6 : 6 ≤ m
    · rw [ite_eq_left hm6, ite_eq_left (by omega : 2 ≤ m)]; ring
    · have hm4 : m = 4 := by omega
      subst hm4
      rw [ite_eq_right (by decide : ¬ 6 ≤ 4), ite_eq_left (by decide : 2 ≤ 4)]
      simp [coeffE]
  · rw [ite_eq_right hmev]

/-- Monic element `f ∈ A` of exact pole order `degInf f = D ≥ 2`. -/
def IsMonicDeg (f : EllipticCoordRing K 1 a b) (D : ℕ) : Prop :=
  2 ≤ D ∧ (normPoly f).degree = (D : ℕ) ∧ coeffE f D = 1

/-- Index set `I_D = {0, 2, 3, ..., D - 1, D + 1}` of the canonical `K`-basis of `A / (f)`. -/
def basisIdx (D : ℕ) : Finset ℕ :=
  (Finset.range D).erase 1 ∪ {D + 1}

lemma basisIdx_card {D : ℕ} (hD : 2 ≤ D) : (basisIdx D).card = D := by
  unfold basisIdx
  have hdisj : Disjoint ((Finset.range D).erase 1) {D + 1} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_erase, Finset.mem_range]; omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
    Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  omega

lemma mem_basisIdx_iff {D k : ℕ} (hD : 2 ≤ D) :
    k ∈ basisIdx D ↔ k ≠ 1 ∧ (k < D ∨ k = D + 1) := by
  unfold basisIdx
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_range, Finset.mem_singleton]
  omega

/-- Canonical `K`-basis `B_D = {e_k mod (f) : k ∈ I_D}` of `A / (f)` for any monic `f` of degree `D ≥ 2`. -/
noncomputable def quotBasis {f : EllipticCoordRing K 1 a b} {D : ℕ} (hf : IsMonicDeg f D) :
    Module.Basis (basisIdx D) K (EllipticCoordRing K 1 a b ⧸ Ideal.span ({f} : Set _)) := by
  let _ : IsDomain (EllipticCoordRing K 1 a b) := isDomain_of_ne_zero one_ne_zero
  let I : Ideal (EllipticCoordRing K 1 a b) := Ideal.span ({f} : Set _)
  let mkQ : EllipticCoordRing K 1 a b →ₗ[K] (EllipticCoordRing K 1 a b ⧸ I) := I.mkQ
  let v : basisIdx D → (EllipticCoordRing K 1 a b ⧸ I) := fun k => mkQ (eBasis a b k.1)
  have hD2 : 2 ≤ D := hf.1
  have hv_li : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : (∑ k : basisIdx D, c k • eBasis a b k.1) ∈ I := by
      have h0 : mkQ (∑ k : basisIdx D, c k • eBasis a b k.1) = 0 := by
        rw [map_sum]; simpa [v] using hc
      exact (Submodule.Quotient.mk_eq_zero I).mp h0
    rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hq_ne
      have hNq_ne : normPoly q ≠ 0 := mt (normPoly_eq_zero_iff one_ne_zero q).mp hq_ne
      set dq := (normPoly q).natDegree
      have hdq : (normPoly q).degree = (dq : ℕ) := degree_eq_natDegree hNq_ne
      have hdq_ne1 : dq ≠ 1 := fun h1 => degInf_ne_one one_ne_zero q (h1 ▸ hdq)
      have hdeg_qf : (normPoly (f * q)).degree = ((D + dq : ℕ) : WithBot ℕ) := by
        rw [normPoly_mul, degree_mul, hf.2.1, hdq]; norm_cast
      have hlead_ne : coeffE (f * q) (D + dq) ≠ 0 := leadCoeffE_ne_zero hdeg_qf
      have hnot_mem : D + dq ∉ basisIdx D := by
        rw [mem_basisIdx_iff hf.1]; omega
      have hcoeff_lhs : coeffE (∑ k : basisIdx D, c k • eBasis a b k.1) (D + dq) = 0 := by
        rw [coeffE_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [coeffE_smul, coeffE_eBasis, ite_eq_right (by intro h; exact hnot_mem (h.2 ▸ k.2)), mul_zero]
      rw [← hq] at hlead_ne
      exact hlead_ne hcoeff_lhs
    rw [hq0, mul_zero] at hq
    intro k
    have hk := congrArg (fun u => coeffE u k.1) hq
    rw [coeffE_sum, coeffE_zero] at hk
    have hk1 : k.1 ≠ 1 := ((mem_basisIdx_iff hf.1).mp k.2).1
    rw [Finset.sum_eq_single k] at hk
    · rw [coeffE_smul, coeffE_eBasis, ite_eq_left ⟨hk1, rfl⟩, mul_one] at hk; exact hk
    · intro j _ hjk
      rw [coeffE_smul, coeffE_eBasis, ite_eq_right (by intro h; exact hjk (Subtype.ext h.2)), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    have hind : ∀ n : ℕ, ∀ u : EllipticCoordRing K 1 a b,
        (normPoly u).degree ≤ (n : ℕ) → mkQ u ∈ Submodule.span K (Set.range v) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u hu
        by_cases hu0 : u = 0
        · subst hu0; rw [map_zero]; exact Submodule.zero_mem _
        · have hNu_ne : normPoly u ≠ 0 := mt (normPoly_eq_zero_iff one_ne_zero u).mp hu0
          set d := (normPoly u).natDegree
          have hdu : (normPoly u).degree = (d : ℕ) := degree_eq_natDegree hNu_ne
          have hd_le : d ≤ n := by rw [hdu] at hu; exact WithBot.coe_le_coe.mp hu
          by_cases hd_lt : d < D
          · rw [eq_sum_coeffE_of_degInf_le (M := d) hdu.le, map_sum]
            refine Submodule.sum_mem _ fun k hk => ?_
            have hk_mem : k ∈ basisIdx D := by
              rw [mem_basisIdx_iff hf.1]
              have h1 := Finset.mem_erase.mp hk
              have h2 := Finset.mem_range.mp h1.2
              exact ⟨h1.1, Or.inl (by omega)⟩
            rw [map_smul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk_mem⟩, rfl⟩)
          · by_cases hd_eq1 : d = D + 1
            · set w := u - coeffE u (D + 1) • eBasis a b (D + 1)
              have hw_deg : (normPoly w).degree ≤ (D : ℕ) := by
                refine degInf_le_of_coeffE_zero fun m hm => ?_
                rw [coeffE_sub, coeffE_smul, coeffE_eBasis]
                by_cases hm1 : m = D + 1
                · subst m; rw [ite_eq_left ⟨by omega, rfl⟩, mul_one, sub_self]
                · rw [ite_eq_right (by intro h; exact hm1 h.2.symm), mul_zero, sub_zero]
                  exact coeffE_eq_zero_of_degInf_le_lt hdu.le (by omega)
              have hw_mem : mkQ w ∈ Submodule.span K (Set.range v) := ih D (by omega) w hw_deg
              have hu_eq : mkQ u = mkQ w + coeffE u (D + 1) • v ⟨D + 1, (mem_basisIdx_iff hf.1).mpr ⟨by omega, Or.inr rfl⟩⟩ := by
                dsimp only [w, v]; rw [map_sub, map_smul]; abel
              rw [hu_eq]
              exact Submodule.add_mem _ hw_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
            · have hdD_ne1 : d - D ≠ 1 := by omega
              have hprod_deg : (normPoly (eBasis a b (d - D) * f)).degree = (d : ℕ) := by
                rw [normPoly_mul, degree_mul, degInf_eBasis hdD_ne1, hf.2.1]
                exact_mod_cast (by omega : d - D + D = d)
              have hlc_ne : coeffE (eBasis a b (d - D) * f) d ≠ 0 := leadCoeffE_ne_zero hprod_deg
              set α : K := coeffE u d / coeffE (eBasis a b (d - D) * f) d
              set w := u - α • (eBasis a b (d - D) * f)
              have hw_deg : (normPoly w).degree ≤ ((d - 1 : ℕ) : WithBot ℕ) := by
                refine degInf_le_of_coeffE_zero fun m hm => ?_
                rw [coeffE_sub, coeffE_smul]
                by_cases hmd : m = d
                · subst m; dsimp only [α]; rw [div_mul_cancel₀ _ hlc_ne, sub_self]
                · have h1 := coeffE_eq_zero_of_degInf_le_lt (D := d) (n := m) hdu.le (by omega)
                  have h2 := coeffE_eq_zero_of_degInf_le_lt (D := d) (n := m) hprod_deg.le (by omega)
                  rw [h1, h2, mul_zero, sub_zero]
              have hw_mem : mkQ w ∈ Submodule.span K (Set.range v) := ih (d - 1) (by omega) w hw_deg
              have hmk_eq : mkQ u = mkQ w := by
                dsimp only [w]; rw [map_sub, map_smul]
                have hmemI : eBasis a b (d - D) * f ∈ I :=
                  Ideal.mem_span_singleton.mpr ⟨eBasis a b (d - D), mul_comm _ _⟩
                have h0 : mkQ (eBasis a b (d - D) * f) = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hmemI
                rw [h0, smul_zero, sub_zero]
              rwa [hmk_eq]
    intro x _
    rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
    by_cases hu0 : u = 0
    · subst hu0; change mkQ 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
    · have hNu : normPoly u ≠ 0 := mt (normPoly_eq_zero_iff one_ne_zero u).mp hu0
      exact hind (normPoly u).natDegree u (degree_eq_natDegree hNu).le
  exact Module.Basis.mk hv_li hv_span

lemma quotBasis_apply {f : EllipticCoordRing K 1 a b} {D : ℕ} (hf : IsMonicDeg f D) (k : basisIdx D) :
    quotBasis hf k = Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (eBasis a b k.1) := by
  simp [quotBasis]

/-- Coordinate reading lemma: if `u - q * f = r` where `r` is supported only on `basisIdx D`,
then `(quotBasis hf).repr (mk u) k = coeffE r k` for all `k ∈ basisIdx D`! -/
lemma quotBasis_repr_eq {f : EllipticCoordRing K 1 a b} {D : ℕ} (hf : IsMonicDeg f D)
    {u q r : EllipticCoordRing K 1 a b} (hsub : u - q * f = r)
    (hsupp : ∀ m, m ∉ basisIdx D → coeffE r m = 0) (k : basisIdx D) :
    (quotBasis hf).repr (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) u) k = coeffE r k.1 := by
  have hr_deg : (normPoly r).degree ≤ ((D + 1 : ℕ) : WithBot ℕ) :=
    degInf_le_of_coeffE_zero fun m hm => hsupp m (by rw [mem_basisIdx_iff hf.1]; omega)
  have hr_eq : r = ∑ j : basisIdx D, coeffE r j.1 • eBasis a b j.1 := by
    apply ext_coeffE; intro m
    rw [coeffE_sum]
    simp_rw [coeffE_smul, coeffE_eBasis]
    by_cases hm : m ∈ basisIdx D
    · have hm1 : m ≠ 1 := ((mem_basisIdx_iff hf.1).mp hm).1
      rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp [hm1]
      · intro j _ hjm; simp [show j.1 ≠ m from fun e => hjm (Subtype.ext e)]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [hsupp m hm]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      simp [show j.1 ≠ m from fun e => hm (e ▸ j.2)]
  have hmk_eq : Ideal.Quotient.mk (Ideal.span ({f} : Set _)) u =
      ∑ j : basisIdx D, coeffE r j.1 • quotBasis hf j := by
    have hdiff : Ideal.Quotient.mk (Ideal.span ({f} : Set _)) u =
        Ideal.Quotient.mk (Ideal.span ({f} : Set _)) r := by
      rw [← hsub, map_sub, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f)),
        mul_zero, sub_zero]
    rw [hdiff]
    conv_lhs => rw [hr_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsm : Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (coeffE r j.1 • eBasis a b j.1) =
        coeffE r j.1 • Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (eBasis a b j.1) :=
      map_smul (Ideal.Quotient.mkₐ K (Ideal.span ({f} : Set _))) (coeffE r j.1) (eBasis a b j.1)
    rw [hsm, quotBasis_apply hf j]
  rw [hmk_eq, map_sum, finsupp_sum_apply]
  rw [Finset.sum_eq_single k]
  · rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro j _ hjk
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, ite_eq_right hjk, smul_eq_mul, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

/-- Every nonzero `f ∈ A` yields a finite-dimensional quotient `A / (f)` over `K`. -/
lemma finite_quotient_of_ne_zero {f : EllipticCoordRing K 1 a b} (hf : f ≠ 0) :
    Module.Finite K (EllipticCoordRing K 1 a b ⧸ Ideal.span ({f} : Set _)) := by
  have hNf : normPoly f ≠ 0 := mt (normPoly_eq_zero_iff one_ne_zero f).mp hf
  set D := (normPoly f).natDegree
  have hdeg : (normPoly f).degree = (D : ℕ) := degree_eq_natDegree hNf
  have hD_ne1 : D ≠ 1 := fun h1 => degInf_ne_one one_ne_zero f (h1 ▸ hdeg)
  by_cases hD0 : D = 0
  · set c0 : K := coeffE f 0
    have hlc : c0 ≠ 0 := leadCoeffE_ne_zero (hD0 ▸ hdeg)
    have hf_eq : f = algebraMap K (EllipticCoordRing K 1 a b) c0 := by
      have hsum := eq_sum_coeffE_of_degInf_le (u := f) (M := 0) (hD0 ▸ hdeg).le
      have hset : (Finset.range 1).erase 1 = {0} := by decide
      rw [hset, Finset.sum_singleton, eBasis_zero, Algebra.smul_def, mul_one] at hsum
      exact hsum
    have htop : Ideal.span ({f} : Set _) = ⊤ := by
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
      exact ⟨algebraMap K _ c0⁻¹, by rw [hf_eq, ← map_mul, mul_inv_cancel₀ hlc, map_one]⟩
    have : Subsingleton (EllipticCoordRing K 1 a b ⧸ Ideal.span ({f} : Set _)) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    exact ⟨⟨∅, Submodule.eq_top_iff'.mpr fun x => by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩⟩
  · have hD2 : 2 ≤ D := by omega
    have hlc : coeffE f D ≠ 0 := leadCoeffE_ne_zero hdeg
    set f' : EllipticCoordRing K 1 a b := (coeffE f D)⁻¹ • f
    have hspan_eq : Ideal.span ({f} : Set _) = Ideal.span ({f'} : Set _) := by
      apply le_antisymm
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        refine ⟨algebraMap K _ (coeffE f D), ?_⟩
        dsimp only [f']
        rw [mul_comm, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hlc, one_smul]
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        refine ⟨algebraMap K _ (coeffE f D)⁻¹, ?_⟩
        dsimp only [f']
        rw [mul_comm, ← Algebra.smul_def]
    have hf'_mon : IsMonicDeg f' D := by
      refine ⟨hD2, ?_, ?_⟩
      · let _ : IsDomain (EllipticCoordRing K 1 a b) := isDomain_of_ne_zero one_ne_zero
        let B := toBombieriCurveRing (F := K) (c_lead := 1) (a := a) (b := b) one_ne_zero
        change B.degInf ((coeffE f D)⁻¹ • f) = (D : ℕ)
        rw [B.degInf_smul (inv_ne_zero hlc) f]; exact hdeg
      · dsimp only [f']; rw [coeffE_smul, inv_mul_cancel₀ hlc]
    rw [hspan_eq]
    exact Module.Finite.of_basis (quotBasis hf'_mon)

/-- The trace `Tr_K(M_g |_{A / (f)})` of multiplication by `g` on the quotient ring `A / (f)`. -/
noncomputable def quotTrace (f g : EllipticCoordRing K 1 a b) : K :=
  LinearMap.trace K (EllipticCoordRing K 1 a b ⧸ Ideal.span ({f} : Set _))
    (Algebra.lmul K (EllipticCoordRing K 1 a b ⧸ Ideal.span ({f} : Set _))
      (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) g))

lemma quotTrace_add (f g₁ g₂ : EllipticCoordRing K 1 a b) :
    quotTrace f (g₁ + g₂) = quotTrace f g₁ + quotTrace f g₂ := by
  unfold quotTrace; rw [map_add, map_add, map_add]

lemma quotTrace_smul (f : EllipticCoordRing K 1 a b) (c : K) (g : EllipticCoordRing K 1 a b) :
    quotTrace f (c • g) = c * quotTrace f g := by
  unfold quotTrace
  have hmk : Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (c • g) =
      c • Ideal.Quotient.mk (Ideal.span ({f} : Set _)) g :=
    map_smul (Ideal.Quotient.mkₐ K (Ideal.span ({f} : Set _))) c g
  rw [hmk, map_smul, map_smul, smul_eq_mul]

lemma quotTrace_eq_of_span_eq {f₁ f₂ : EllipticCoordRing K 1 a b}
    (h : Ideal.span ({f₁} : Set _) = Ideal.span ({f₂} : Set _)) (g : EllipticCoordRing K 1 a b) :
    quotTrace f₁ g = quotTrace f₂ g := by
  unfold quotTrace
  let e := Ideal.quotientEquivAlgOfEq K h
  have hconj : e.toLinearEquiv.conj
      (Algebra.lmul K _ (Ideal.Quotient.mk (Ideal.span ({f₁} : Set _)) g)) =
      Algebra.lmul K _ (Ideal.Quotient.mk (Ideal.span ({f₂} : Set _)) g) := by
    ext x
    rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
    change e (Ideal.Quotient.mk (Ideal.span ({f₁} : Set _)) g *
        e.symm (Ideal.Quotient.mk (Ideal.span ({f₂} : Set _)) u)) =
      Ideal.Quotient.mk (Ideal.span ({f₂} : Set _)) g * Ideal.Quotient.mk (Ideal.span ({f₂} : Set _)) u
    rw [map_mul, AlgEquiv.apply_symm_apply]; rfl
  rw [← hconj, LinearMap.trace_conj']

lemma quotTrace_of_degInf_zero {f : EllipticCoordRing K 1 a b}
    (h0 : (normPoly f).degree = (0 : ℕ)) (g : EllipticCoordRing K 1 a b) :
    quotTrace f g = 0 := by
  set c0 : K := coeffE f 0
  have hlc : c0 ≠ 0 := leadCoeffE_ne_zero h0
  have hf_eq : f = algebraMap K (EllipticCoordRing K 1 a b) c0 := by
    have hsum := eq_sum_coeffE_of_degInf_le (u := f) (M := 0) h0.le
    have hset : (Finset.range 1).erase 1 = {0} := by decide
    rw [hset, Finset.sum_singleton, eBasis_zero, Algebra.smul_def, mul_one] at hsum
    exact hsum
  have htop : Ideal.span ({f} : Set _) = ⊤ := by
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    exact ⟨algebraMap K _ c0⁻¹, by rw [hf_eq, ← map_mul, mul_inv_cancel₀ hlc, map_one]⟩
  have : Subsingleton (EllipticCoordRing K 1 a b ⧸ Ideal.span ({f} : Set _)) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  unfold quotTrace
  rw [show Algebra.lmul K _ (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) g) = 0 from Subsingleton.elim _ _,
    map_zero]

/-- `[ADVANCE]` **Principal-Product Trace Additivity:**
For ANY nonzero `f₁, f₂ ∈ A` and ANY `g ∈ A`:
`quotTrace (f₁ * f₂) g = quotTrace f₁ g + quotTrace f₂ g`! -/
theorem quotTrace_mul {f₁ f₂ : EllipticCoordRing K 1 a b} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (g : EllipticCoordRing K 1 a b) :
    quotTrace (f₁ * f₂) g = quotTrace f₁ g + quotTrace f₂ g := by
  let _ : IsDomain (EllipticCoordRing K 1 a b) := isDomain_of_ne_zero one_ne_zero
  have _ : Module.Finite K (EllipticCoordRing K 1 a b ⧸ Ideal.span ({f₁} : Set _)) :=
    finite_quotient_of_ne_zero hf₁
  have _ : Module.Finite K (EllipticCoordRing K 1 a b ⧸ Ideal.span ({f₂} : Set _)) :=
    finite_quotient_of_ne_zero hf₂
  let I₁ := Ideal.span ({f₁} : Set (EllipticCoordRing K 1 a b))
  let I₂ := Ideal.span ({f₂} : Set (EllipticCoordRing K 1 a b))
  let I₁₂ := Ideal.span ({f₁ * f₂} : Set (EllipticCoordRing K 1 a b))
  let iA : (EllipticCoordRing K 1 a b ⧸ I₂) →ₗ[EllipticCoordRing K 1 a b] (EllipticCoordRing K 1 a b ⧸ I₁₂) :=
    I₂.liftQ ((I₁₂.mkQ).comp (LinearMap.mulLeft (EllipticCoordRing K 1 a b) f₁)) (by
      intro u hu
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      rcases Ideal.mem_span_singleton.mp hu with ⟨q, rfl⟩
      exact Ideal.mem_span_singleton.mpr ⟨q, by ring⟩)
  let i : (EllipticCoordRing K 1 a b ⧸ I₂) →ₗ[K] (EllipticCoordRing K 1 a b ⧸ I₁₂) :=
    iA.restrictScalars K
  have hi_apply : ∀ u : EllipticCoordRing K 1 a b,
      i (Ideal.Quotient.mk I₂ u) = Ideal.Quotient.mk I₁₂ (f₁ * u) := fun _ => rfl
  have hi_inj : Function.Injective i := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
    rw [LinearMap.mem_ker, hi_apply] at hx
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx) with ⟨q, hq⟩
    have hu : u = f₂ * q := mul_left_cancel₀ hf₁ (by linear_combination hq)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨q, hu⟩)
  have hle : I₁₂ ≤ I₁ := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton.mpr ⟨f₂, rfl⟩
  let p : (EllipticCoordRing K 1 a b ⧸ I₁₂) →ₗ[K] (EllipticCoordRing K 1 a b ⧸ I₁) :=
    (Submodule.factor hle).restrictScalars K
  have hp_apply : ∀ v : EllipticCoordRing K 1 a b,
      p (Ideal.Quotient.mk I₁₂ v) = Ideal.Quotient.mk I₁ v := fun _ => rfl
  have hp_surj : Function.Surjective p := fun w => by
    rcases Ideal.Quotient.mk_surjective w with ⟨v, rfl⟩
    exact ⟨Ideal.Quotient.mk I₁₂ v, rfl⟩
  have hex : LinearMap.range i = LinearMap.ker p := by
    ext x
    rcases Ideal.Quotient.mk_surjective x with ⟨v, rfl⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, hp_apply]
    constructor
    · rintro ⟨y, hy⟩
      rcases Ideal.Quotient.mk_surjective y with ⟨u, rfl⟩
      rw [hi_apply] at hy
      have hsub : f₁ * u - v ∈ I₁₂ := Ideal.Quotient.eq.mp hy
      have hsub1 : f₁ * u - v ∈ I₁ := hle hsub
      have hv1 : v ∈ I₁ := by
        have hfu : f₁ * u ∈ I₁ := Ideal.mem_span_singleton.mpr ⟨u, rfl⟩
        have h := I₁.sub_mem hfu hsub1
        simpa using h
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hv1
    · intro hv0
      rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hv0) with ⟨u, rfl⟩
      exact ⟨Ideal.Quotient.mk I₂ u, rfl⟩
  have hcomm_i :
      (Algebra.lmul K _ (Ideal.Quotient.mk I₁₂ g)) ∘ₗ i =
      i ∘ₗ (Algebra.lmul K _ (Ideal.Quotient.mk I₂ g)) := by
    apply LinearMap.ext; intro x
    rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
    simp only [LinearMap.comp_apply]
    change Ideal.Quotient.mk I₁₂ g * i (Ideal.Quotient.mk I₂ u) =
      i (Ideal.Quotient.mk I₂ g * Ideal.Quotient.mk I₂ u)
    rw [hi_apply, ← map_mul, ← map_mul, hi_apply]; congr 1; ring
  have hcomm_p :
      (Algebra.lmul K _ (Ideal.Quotient.mk I₁ g)) ∘ₗ p =
      p ∘ₗ (Algebra.lmul K _ (Ideal.Quotient.mk I₁₂ g)) := by
    apply LinearMap.ext; intro x
    rcases Ideal.Quotient.mk_surjective x with ⟨v, rfl⟩
    simp only [LinearMap.comp_apply]
    change Ideal.Quotient.mk I₁ g * p (Ideal.Quotient.mk I₁₂ v) =
      p (Ideal.Quotient.mk I₁₂ g * Ideal.Quotient.mk I₁₂ v)
    rw [hp_apply, ← map_mul, ← map_mul, hp_apply]
  have htr := linearMap_trace_exact_seq i p hi_inj hp_surj hex
    (Algebra.lmul K _ (Ideal.Quotient.mk I₂ g))
    (Algebra.lmul K _ (Ideal.Quotient.mk I₁₂ g))
    (Algebra.lmul K _ (Ideal.Quotient.mk I₁ g))
    hcomm_i hcomm_p
  unfold quotTrace; rw [htr, add_comm]

/-- `[ADVANCE]` **Universal Closed-Form `M_x`-Trace Theorem (ZERO `a, b` Terms, ALL `D ≥ 2`!):**
For ANY field `K`, ANY `a, b ∈ K`, and ANY monic `f ∈ EllipticCoordRing K 1 a b` of `degInf f = D ≥ 2`:
`quotTrace f (eBasis a b 2) = -2 * coeffE f (D - 2) + (coeffE f (D - 1)) ^ 2`! -/
theorem quotTrace_X {f : EllipticCoordRing K 1 a b} {D : ℕ} (hf : IsMonicDeg f D) :
    quotTrace f (eBasis a b 2) = -2 * coeffE f (D - 2) + (coeffE f (D - 1)) ^ 2 := by
  have hD2 : 2 ≤ D := hf.1
  unfold quotTrace
  rw [LinearMap.trace_eq_matrix_trace K (quotBasis hf)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, quotBasis_apply]
  have hf_le : (normPoly f).degree ≤ (D : ℕ) := hf.2.1.le
  have hdiag : ∀ k : basisIdx D,
      (quotBasis hf).repr
        (Algebra.lmul K _ (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (eBasis a b 2))
          (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (eBasis a b k.1))) k =
      if k.1 = D - 2 then -coeffE f (D - 2)
      else if k.1 = D + 1 then -coeffE f (D - 2) + (coeffE f (D - 1)) ^ 2
      else 0 := by
    intro k
    change (quotBasis hf).repr
        (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (eBasis a b 2 * eBasis a b k.1)) k = _
    have hk_mem := (mem_basisIdx_iff hf.1).mp k.2
    by_cases hk1 : k.1 = D - 2
    · rw [ite_eq_left hk1]
      set r := eBasis a b 2 * eBasis a b k.1 - 1 * f
      have hsupp : ∀ m, m ∉ basisIdx D → coeffE r m = 0 := fun m hm => by
        rw [mem_basisIdx_iff hf.1] at hm
        dsimp only [r]; rw [coeffE_sub, one_mul, coeffE_eBasis2_mul]
        by_cases hm1 : m = 1
        · subst m; simp [coeffE]
        · have hmD : D ≤ m ∧ m ≠ D + 1 := by omega
          rw [ite_eq_left (by omega : 2 ≤ m), coeffE_eBasis]
          by_cases hmeq : m = D
          · subst m; rw [ite_eq_left ⟨by omega, by omega⟩, hf.2.2, sub_self]
          · rw [ite_eq_right (by omega), coeffE_eq_zero_of_degInf_le_lt hf_le (by omega), sub_self]
      rw [quotBasis_repr_eq hf (q := 1) (r := r) rfl hsupp k]
      dsimp only [r]
      rw [coeffE_sub, one_mul, coeffE_eBasis2_mul]
      by_cases hD2' : D = 2
      · have hk0 : k.1 = 0 := by omega
        rw [hk0, ite_eq_right (by decide : ¬ 2 ≤ 0), zero_sub, hD2']
      · rw [ite_eq_left (by omega : 2 ≤ k.1), coeffE_eBasis, ite_eq_right (by omega), zero_sub, hk1]
    · rw [ite_eq_right hk1]
      by_cases hk2 : k.1 = D + 1
      · rw [ite_eq_left hk2]
        let q₀ : EllipticCoordRing K 1 a b := eBasis a b 3 - coeffE f (D - 1) • eBasis a b 2
        let u₀ : EllipticCoordRing K 1 a b := eBasis a b 2 * eBasis a b (D + 1) - q₀ * f
        let α : K := coeffE u₀ D
        let q : EllipticCoordRing K 1 a b := q₀ + α • 1
        let r : EllipticCoordRing K 1 a b := u₀ - α • f
        have hsub : eBasis a b 2 * eBasis a b k.1 - q * f = r := by
          rw [hk2]; dsimp only [r, u₀, q]; rw [add_mul, smul_mul_assoc, one_mul]; ring
        have hu₀_coeff : ∀ m, D + 1 ≤ m →
            coeffE u₀ m = if m = D + 1 then -coeffE f (D - 2) + (coeffE f (D - 1)) ^ 2 else 0 := fun m hm => by
          dsimp only [u₀, q₀]
          rw [sub_mul, smul_mul_assoc, coeffE_sub, coeffE_sub, coeffE_smul,
            coeffE_eBasis2_mul, coeffE_eBasis2_mul, coeffE_eBasis3_mul_of_ge hf_le (by omega) (by omega),
            ite_eq_left (by omega : 2 ≤ m), ite_eq_left (by omega : 2 ≤ m), coeffE_eBasis]
          by_cases hm3 : m = D + 3
          · subst m
            rw [ite_eq_right (by omega : D + 3 ≠ D + 1), ite_eq_left ⟨by omega, by omega⟩,
              show D + 3 - 3 = D by omega, hf.2.2,
              coeffE_eq_zero_of_degInf_le_lt (D := D) (n := D + 3 - 2) hf_le (by omega)]
            ring
          · by_cases hm2 : m = D + 2
            · subst m
              rw [ite_eq_right (by omega : D + 2 ≠ D + 1), ite_eq_right (by omega),
                show D + 2 - 3 = D - 1 by omega, show D + 2 - 2 = D by omega, hf.2.2]
              ring
            · by_cases hm1 : m = D + 1
              · subst m
                rw [ite_eq_left rfl, ite_eq_right (by omega),
                  show D + 1 - 3 = D - 2 by omega, show D + 1 - 2 = D - 1 by omega]
                ring
              · have hm_gt : D + 3 < m := by omega
                rw [ite_eq_right (by omega : m ≠ D + 1), ite_eq_right (by omega),
                  coeffE_eq_zero_of_degInf_le_lt (D := D) (n := m - 3) hf_le (by omega),
                  coeffE_eq_zero_of_degInf_le_lt (D := D) (n := m - 2) hf_le (by omega)]
                ring
        have hsupp : ∀ m, m ∉ basisIdx D → coeffE r m = 0 := fun m hm => by
          rw [mem_basisIdx_iff hf.1] at hm
          dsimp only [r]; rw [coeffE_sub, coeffE_smul]
          by_cases hm1 : m = 1
          · subst m; simp [coeffE]
          · by_cases hmD : m = D
            · subst m; dsimp only [α]; rw [hf.2.2, mul_one, sub_self]
            · have hm_gt : D + 2 ≤ m := by omega
              rw [hu₀_coeff m (by omega), ite_eq_right (by omega),
                coeffE_eq_zero_of_degInf_le_lt (D := D) (n := m) hf_le (by omega), mul_zero, sub_self]
        rw [quotBasis_repr_eq hf hsub hsupp k, hk2]
        dsimp only [r]
        rw [coeffE_sub, coeffE_smul, hu₀_coeff (D + 1) le_rfl, ite_eq_left rfl,
          coeffE_eq_zero_of_degInf_le_lt (D := D) (n := D + 1) hf_le (by omega), mul_zero, sub_zero]
      · rw [ite_eq_right hk2]
        have hsupp : ∀ m, m ∉ basisIdx D → coeffE (eBasis a b 2 * eBasis a b k.1) m = 0 := fun m hm => by
          rw [coeffE_eBasis2_mul]
          split_ifs with hm2
          · rw [coeffE_eBasis, ite_eq_right]
            intro h
            have hm_eq : m = k.1 + 2 := by omega
            apply hm; rw [mem_basisIdx_iff hf.1]; omega
          · rfl
        rw [quotBasis_repr_eq hf (q := 0) (r := eBasis a b 2 * eBasis a b k.1) (by simp) hsupp k,
          coeffE_eBasis2_mul]
        split_ifs with h2
        · rw [coeffE_eBasis, ite_eq_right (by omega)]
        · rfl
  simp_rw [hdiag]
  by_cases hD3 : D = 3
  · subst hD3
    have hcoeff1 : coeffE f 1 = 0 := by unfold coeffE; simp
    rw [Finset.sum_eq_single (⟨4, (mem_basisIdx_iff (by decide : 2 ≤ 3)).mpr ⟨by decide, Or.inr rfl⟩⟩ : basisIdx 3)]
    · rw [ite_eq_right (by decide : (4 : ℕ) ≠ 3 - 2), ite_eq_left rfl, hcoeff1]; ring
    · intro k _ hk4
      have hk_ne1 : k.1 ≠ 1 := ((mem_basisIdx_iff (by decide : 2 ≤ 3)).mp k.2).1
      have hk_ne4 : k.1 ≠ 4 := fun e => hk4 (Subtype.ext e)
      rw [ite_eq_right (by omega), ite_eq_right hk_ne4]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · have hmem1 : D - 2 ∈ basisIdx D := (mem_basisIdx_iff hf.1).mpr ⟨by omega, Or.inl (by omega)⟩
    have hmem2 : D + 1 ∈ basisIdx D := (mem_basisIdx_iff hf.1).mpr ⟨by omega, Or.inr rfl⟩
    let k1 : basisIdx D := ⟨D - 2, hmem1⟩
    let k2 : basisIdx D := ⟨D + 1, hmem2⟩
    have hne12 : k1 ≠ k2 := fun h => by have := congrArg Subtype.val h; dsimp only [k1, k2] at this; omega
    have hsum_pair :
        ∑ k : basisIdx D, (if k.1 = D - 2 then -coeffE f (D - 2)
          else if k.1 = D + 1 then -coeffE f (D - 2) + (coeffE f (D - 1)) ^ 2 else 0) =
        (-coeffE f (D - 2)) + (-coeffE f (D - 2) + (coeffE f (D - 1)) ^ 2) := by
      rw [← Finset.sum_subset (s₁ := {k1, k2}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne12]
        dsimp only [k1, k2]
        rw [ite_eq_left rfl, ite_eq_right (by omega : D + 1 ≠ D - 2), ite_eq_left rfl]
      · intro k _ hk_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
        have h1 : k.1 ≠ D - 2 := fun e => hk_not.1 (Subtype.ext e)
        have h2 : k.1 ≠ D + 1 := fun e => hk_not.2 (Subtype.ext e)
        rw [ite_eq_right h1, ite_eq_right h2]
    rw [hsum_pair]; ring

/-- `[ADVANCE]` **Universal Closed-Form `M_y`-Trace Theorem (ZERO `a, b` Terms, ALL `D ≥ 2`!):**
For ANY field `K`, ANY `a, b ∈ K`, and ANY monic `f ∈ EllipticCoordRing K 1 a b` of `degInf f = D ≥ 2`:
`quotTrace f (eBasis a b 3) = (if D = 2 then 0 else -3 * coeffE f (D - 3)) + 3 * coeffE f (D - 2) * coeffE f (D - 1) - (coeffE f (D - 1)) ^ 3`! -/
theorem quotTrace_Y {f : EllipticCoordRing K 1 a b} {D : ℕ} (hf : IsMonicDeg f D) :
    quotTrace f (eBasis a b 3) =
      (if D = 2 then 0 else -3 * coeffE f (D - 3)) +
        3 * coeffE f (D - 2) * coeffE f (D - 1) - (coeffE f (D - 1)) ^ 3 := by
  have hD2_ge : 2 ≤ D := hf.1
  unfold quotTrace
  rw [LinearMap.trace_eq_matrix_trace K (quotBasis hf)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, quotBasis_apply]
  have hf_le : (normPoly f).degree ≤ (D : ℕ) := hf.2.1.le
  -- Helper: `coeffE (e_3 * e_j) m = 0` whenever `m ≠ j + 3` and `m ≥ j` (no `a, b` collisions above `j - 1`!)
  have he3_ej_ge : ∀ {j m : ℕ}, j ≠ 1 → j ≤ m →
      coeffE (eBasis a b 3 * eBasis a b j) m = if m = j + 3 then 1 else 0 := fun {j m} hj hjm => by
    by_cases hm3 : 3 ≤ m
    · rw [coeffE_eBasis3_mul_of_ge (D := j) (degInf_eBasis hj).le hjm hm3, coeffE_eBasis]
      by_cases hmeq : m = j + 3
      · subst m; rw [ite_eq_left rfl, ite_eq_left ⟨by omega, by omega⟩]
      · rw [ite_eq_right hmeq, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega : m ≠ j + 3), coeffE_eBasis3_mul]
      by_cases hm1 : m = 1
      · rw [ite_eq_left hm1]
      · rw [ite_eq_right hm1]
        have hm_ev : m % 2 = 0 := by omega
        rw [ite_eq_left hm_ev, ite_eq_right (by omega : ¬ 6 ≤ m)]
        simp only [coeffE_eBasis]
        rw [ite_eq_right (by omega : ¬ (m + 3 ≠ 1 ∧ j = m + 3))]
        by_cases hm2 : 2 ≤ m
        · rw [ite_eq_left hm2, ite_eq_right (by omega : ¬ (m + 1 ≠ 1 ∧ j = m + 1))]; ring
        · rw [ite_eq_right hm2]; ring
  have hdiag : ∀ k : basisIdx D,
      (quotBasis hf).repr
        (Algebra.lmul K _ (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (eBasis a b 3))
          (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (eBasis a b k.1))) k =
      if k.1 + 3 = D then -coeffE f (D - 3)
      else if k.1 + 1 = D then -coeffE f (D - 3) + coeffE f (D - 2) * coeffE f (D - 1)
      else if k.1 = D + 1 then
        (if D = 2 then 0 else -coeffE f (D - 3)) +
          2 * coeffE f (D - 2) * coeffE f (D - 1) - (coeffE f (D - 1)) ^ 3
      else 0 := by
    intro k
    change (quotBasis hf).repr
        (Ideal.Quotient.mk (Ideal.span ({f} : Set _)) (eBasis a b 3 * eBasis a b k.1)) k = _
    have hk_mem := (mem_basisIdx_iff hf.1).mp k.2
    have hdiag0 : coeffE (eBasis a b 3 * eBasis a b k.1) k.1 = 0 := by
      rw [he3_ej_ge hk_mem.1 le_rfl, ite_eq_right (by omega)]
    by_cases hk1 : k.1 + 3 = D
    · rw [ite_eq_left hk1]
      set r := eBasis a b 3 * eBasis a b k.1 - 1 * f
      have hsupp : ∀ m, m ∉ basisIdx D → coeffE r m = 0 := fun m hm => by
        rw [mem_basisIdx_iff hf.1] at hm
        dsimp only [r]; rw [coeffE_sub, one_mul]
        by_cases hm1 : m = 1
        · subst m; simp [coeffE]
        · rw [he3_ej_ge hk_mem.1 (by omega)]
          by_cases hmeq : m = D
          · subst m; rw [ite_eq_left hk1.symm, hf.2.2, sub_self]
          · rw [ite_eq_right (by omega), coeffE_eq_zero_of_degInf_le_lt hf_le (by omega), sub_self]
      rw [quotBasis_repr_eq hf (q := 1) (r := r) rfl hsupp k]
      dsimp only [r]; rw [coeffE_sub, one_mul, hdiag0, zero_sub, show k.1 = D - 3 by omega]
    · rw [ite_eq_right hk1]
      by_cases hk2 : k.1 + 1 = D
      · rw [ite_eq_left hk2]
        let q : EllipticCoordRing K 1 a b := eBasis a b 2 - coeffE f (D - 2) • 1
        let r : EllipticCoordRing K 1 a b := eBasis a b 3 * eBasis a b k.1 - q * f
        have hsupp : ∀ m, m ∉ basisIdx D → coeffE r m = 0 := fun m hm => by
          rw [mem_basisIdx_iff hf.1] at hm
          dsimp only [r, q]; rw [sub_mul, smul_mul_assoc, one_mul, coeffE_sub, coeffE_sub, coeffE_smul,
            coeffE_eBasis2_mul]
          by_cases hm1 : m = 1
          · subst m; simp [coeffE]
          · rw [ite_eq_left (by omega : 2 ≤ m), he3_ej_ge hk_mem.1 (by omega)]
            by_cases hm2 : m = D + 2
            · subst m
              rw [ite_eq_left (by omega), show D + 2 - 2 = D by omega, hf.2.2,
                coeffE_eq_zero_of_degInf_le_lt (D := D) (n := D + 2) hf_le (by omega)]
              ring
            · by_cases hm0 : m = D
              · subst m
                rw [ite_eq_right (by omega), hf.2.2]; ring
              · rw [ite_eq_right (by omega),
                  coeffE_eq_zero_of_degInf_le_lt (D := D) (n := m - 2) hf_le (by omega),
                  coeffE_eq_zero_of_degInf_le_lt (D := D) (n := m) hf_le (by omega)]
                ring
        rw [quotBasis_repr_eq hf (q := q) (r := r) rfl hsupp k]
        dsimp only [r, q]
        rw [sub_mul, smul_mul_assoc, one_mul, coeffE_sub, coeffE_sub, coeffE_smul,
          hdiag0, coeffE_eBasis2_mul, ite_eq_left (by omega : 2 ≤ k.1),
          show k.1 - 2 = D - 3 by omega, show k.1 = D - 1 by omega]
        ring
      · rw [ite_eq_right hk2]
        by_cases hk3 : k.1 = D + 1
        · rw [ite_eq_left hk3]
          let q₀ : EllipticCoordRing K 1 a b :=
            eBasis a b 4 - coeffE f (D - 1) • eBasis a b 3 +
              ((coeffE f (D - 1)) ^ 2 - coeffE f (D - 2)) • eBasis a b 2
          let u₀ : EllipticCoordRing K 1 a b := eBasis a b 3 * eBasis a b (D + 1) - q₀ * f
          let α : K := coeffE u₀ D
          let q : EllipticCoordRing K 1 a b := q₀ + α • 1
          let r : EllipticCoordRing K 1 a b := u₀ - α • f
          have hsub : eBasis a b 3 * eBasis a b k.1 - q * f = r := by
            rw [hk3]; dsimp only [r, u₀, q]; rw [add_mul, smul_mul_assoc, one_mul]; ring
          have hu₀_coeff : ∀ m, D + 1 ≤ m →
              coeffE u₀ m =
                if m = D + 1 then
                  (if D = 2 then 0 else -coeffE f (D - 3)) +
                    2 * coeffE f (D - 2) * coeffE f (D - 1) - (coeffE f (D - 1)) ^ 3
                else 0 := fun m hm => by
            dsimp only [u₀, q₀]
            rw [add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, coeffE_sub, coeffE_add, coeffE_sub,
              coeffE_smul, coeffE_smul, coeffE_eBasis4_mul,
              coeffE_eBasis3_mul_of_ge hf_le (by omega) (by omega),
              coeffE_eBasis2_mul, ite_eq_left (by omega : 2 ≤ m),
              he3_ej_ge (by omega : D + 1 ≠ 1) hm]
            by_cases hm4 : m = D + 4
            · subst m
              rw [ite_eq_right (by omega : D + 4 ≠ D + 1), ite_eq_left (by omega : 4 ≤ D + 4),
                ite_eq_left (by omega : D + 4 = D + 1 + 3),
                show D + 4 - 4 = D by omega, hf.2.2,
                coeffE_eq_zero_of_degInf_le_lt (D := D) (n := D + 4 - 3) hf_le (by omega),
                coeffE_eq_zero_of_degInf_le_lt (D := D) (n := D + 4 - 2) hf_le (by omega)]
              ring
            · by_cases hm3 : m = D + 3
              · subst m
                rw [ite_eq_right (by omega : D + 3 ≠ D + 1), ite_eq_left (by omega : 4 ≤ D + 3),
                  ite_eq_right (by omega), show D + 3 - 4 = D - 1 by omega,
                  show D + 3 - 3 = D by omega, hf.2.2,
                  coeffE_eq_zero_of_degInf_le_lt (D := D) (n := D + 3 - 2) hf_le (by omega)]
                ring
              · by_cases hm2 : m = D + 2
                · subst m
                  rw [ite_eq_right (by omega : D + 2 ≠ D + 1), ite_eq_left (by omega : 4 ≤ D + 2),
                    ite_eq_right (by omega), show D + 2 - 4 = D - 2 by omega,
                    show D + 2 - 3 = D - 1 by omega, show D + 2 - 2 = D by omega, hf.2.2]
                  ring
                · by_cases hm1 : m = D + 1
                  · subst m
                    rw [ite_eq_left rfl, ite_eq_right (by omega), show D + 1 - 3 = D - 2 by omega,
                      show D + 1 - 2 = D - 1 by omega]
                    by_cases hD2 : D = 2
                    · subst hD2
                      rw [ite_eq_right (by decide : ¬ 4 ≤ 3), ite_eq_left rfl]
                      have hc1 : coeffE f 1 = 0 := by unfold coeffE; simp
                      rw [hc1]; ring
                    · rw [ite_eq_left (by omega : 4 ≤ D + 1), ite_eq_right hD2,
                        show D + 1 - 4 = D - 3 by omega]
                      ring
                  · have hm_gt : D + 4 < m := by omega
                    rw [ite_eq_right (by omega : m ≠ D + 1), ite_eq_left (by omega : 4 ≤ m),
                      ite_eq_right (by omega),
                      coeffE_eq_zero_of_degInf_le_lt hf_le (by omega : D < m - 4),
                      coeffE_eq_zero_of_degInf_le_lt hf_le (by omega : D < m - 3),
                      coeffE_eq_zero_of_degInf_le_lt hf_le (by omega : D < m - 2)]
                    ring
          have hsupp : ∀ m, m ∉ basisIdx D → coeffE r m = 0 := fun m hm => by
            rw [mem_basisIdx_iff hf.1] at hm
            dsimp only [r]; rw [coeffE_sub, coeffE_smul]
            by_cases hm1 : m = 1
            · subst m; simp [coeffE]
            · by_cases hmD : m = D
              · subst m; dsimp only [α]; rw [hf.2.2, mul_one, sub_self]
              · rw [hu₀_coeff m (by omega), ite_eq_right (by omega),
                  coeffE_eq_zero_of_degInf_le_lt hf_le (by omega), mul_zero, sub_self]
          rw [quotBasis_repr_eq hf hsub hsupp k, hk3]
          dsimp only [r]
          rw [coeffE_sub, coeffE_smul, hu₀_coeff (D + 1) le_rfl, ite_eq_left rfl,
            coeffE_eq_zero_of_degInf_le_lt hf_le (by omega : D < D + 1), mul_zero, sub_zero]
        · rw [ite_eq_right hk3]
          have hsupp : ∀ m, m ∉ basisIdx D → coeffE (eBasis a b 3 * eBasis a b k.1) m = 0 := fun m hm => by
            rw [mem_basisIdx_iff hf.1] at hm
            by_cases hm1 : m = 1
            · subst m; simp [coeffE]
            · have hm_ge : D ≤ m ∧ m ≠ D + 1 := by omega
              rw [he3_ej_ge hk_mem.1 (by omega), ite_eq_right (by omega)]
          rw [quotBasis_repr_eq hf (q := 0) (r := eBasis a b 3 * eBasis a b k.1) (by simp) hsupp k,
            hdiag0]
  simp_rw [hdiag]
  by_cases hD2 : D = 2
  · subst hD2
    have hc1 : coeffE f 1 = 0 := by unfold coeffE; simp
    rw [Finset.sum_eq_single (⟨3, (mem_basisIdx_iff (by decide : 2 ≤ 2)).mpr ⟨by decide, Or.inr rfl⟩⟩ : basisIdx 2)]
    · rw [ite_eq_right (by decide : ¬ 3 + 3 = 2), ite_eq_right (by decide : ¬ 3 + 1 = 2),
        ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, hc1]; ring
    · intro k _ hk3
      have hk_mem := (mem_basisIdx_iff (by decide : 2 ≤ 2)).mp k.2
      have hk_ne3 : k.1 ≠ 3 := fun e => hk3 (Subtype.ext e)
      have hk0 : k.1 = 0 := by omega
      rw [hk0, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp_rw [ite_eq_right hD2]
    have hmem2 : D - 1 ∈ basisIdx D := (mem_basisIdx_iff hf.1).mpr ⟨by omega, Or.inl (by omega)⟩
    have hmem3 : D + 1 ∈ basisIdx D := (mem_basisIdx_iff hf.1).mpr ⟨by omega, Or.inr rfl⟩
    let k2 : basisIdx D := ⟨D - 1, hmem2⟩
    let k3 : basisIdx D := ⟨D + 1, hmem3⟩
    have hne23 : k2 ≠ k3 := fun h => by have := congrArg Subtype.val h; dsimp only [k2, k3] at this; omega
    by_cases hD4 : D = 4
    · subst hD4
      have hc1 : coeffE f 1 = 0 := by unfold coeffE; simp
      have hsum :
          ∑ k : basisIdx 4, (if k.1 + 3 = 4 then -coeffE f 1
            else if k.1 + 1 = 4 then -coeffE f 1 + coeffE f 2 * coeffE f 3
            else if k.1 = 5 then -coeffE f 1 + 2 * coeffE f 2 * coeffE f 3 - (coeffE f 3) ^ 3 else 0) =
          (-coeffE f 1 + coeffE f 2 * coeffE f 3) +
            (-coeffE f 1 + 2 * coeffE f 2 * coeffE f 3 - (coeffE f 3) ^ 3) := by
        rw [← Finset.sum_subset (s₁ := {k2, k3}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne23]; dsimp only [k2, k3]; simp
        · intro k _ hk_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
          have hk1 : k.1 ≠ 1 := ((mem_basisIdx_iff (by decide : 2 ≤ 4)).mp k.2).1
          have h2 : k.1 ≠ 3 := fun e => hk_not.1 (Subtype.ext e)
          have h3 : k.1 ≠ 5 := fun e => hk_not.2 (Subtype.ext e)
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h3]
      change (∑ k : basisIdx 4, (if k.1 + 3 = 4 then -coeffE f 1
            else if k.1 + 1 = 4 then -coeffE f 1 + coeffE f 2 * coeffE f 3
            else if k.1 = 5 then -coeffE f 1 + 2 * coeffE f 2 * coeffE f 3 - (coeffE f 3) ^ 3 else 0)) =
        -3 * coeffE f 1 + 3 * coeffE f 2 * coeffE f 3 - (coeffE f 3) ^ 3
      rw [hsum, hc1]; ring
    · have hmem1 : D - 3 ∈ basisIdx D := (mem_basisIdx_iff hf.1).mpr ⟨by omega, Or.inl (by omega)⟩
      let k1 : basisIdx D := ⟨D - 3, hmem1⟩
      have hne12 : k1 ≠ k2 := fun h => by have := congrArg Subtype.val h; dsimp only [k1, k2] at this; omega
      have hne13 : k1 ≠ k3 := fun h => by have := congrArg Subtype.val h; dsimp only [k1, k3] at this; omega
      have hsum :
          ∑ k : basisIdx D, (if k.1 + 3 = D then -coeffE f (D - 3)
            else if k.1 + 1 = D then -coeffE f (D - 3) + coeffE f (D - 2) * coeffE f (D - 1)
            else if k.1 = D + 1 then -coeffE f (D - 3) +
              2 * coeffE f (D - 2) * coeffE f (D - 1) - (coeffE f (D - 1)) ^ 3 else 0) =
          (-coeffE f (D - 3)) + (-coeffE f (D - 3) + coeffE f (D - 2) * coeffE f (D - 1)) +
            (-coeffE f (D - 3) + 2 * coeffE f (D - 2) * coeffE f (D - 1) - (coeffE f (D - 1)) ^ 3) := by
        rw [← Finset.sum_subset (s₁ := {k1, k2, k3}) (Finset.subset_univ _)]
        · rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23]
          dsimp only [k1, k2, k3]
          rw [ite_eq_left (by omega : D - 3 + 3 = D),
            ite_eq_right (by omega : ¬ (D - 1 + 3 = D)), ite_eq_left (by omega : D - 1 + 1 = D),
            ite_eq_right (by omega : ¬ (D + 1 + 3 = D)), ite_eq_right (by omega : ¬ (D + 1 + 1 = D)),
            ite_eq_left rfl]
          ring
        · intro k _ hk_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
          have h1 : k.1 ≠ D - 3 := fun e => hk_not.1 (Subtype.ext e)
          have h2 : k.1 ≠ D - 1 := fun e => hk_not.2.1 (Subtype.ext e)
          have h3 : k.1 ≠ D + 1 := fun e => hk_not.2.2 (Subtype.ext e)
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h3]
      rw [hsum]; ring

end EllipticCoordRing

end Section3QuotientTrace

/-! ## Section 4: Elementary Ideal Factorization, Point-Sum Trace Equivalence, Exact Bijection
    `{Frob_p-invariant effective affine divisors of degree d} ↔ {(Q, f)}`, & `c_d = 0` -/

section Section4IdealFactorizationAndBijection

open scoped Classical nonZeroDivisors

/-! ### 4A. Canonical `K`-Algebra Isomorphism `EllipticCoordRing K 1 a b ≃ₐ[K] W.CoordinateRing` -/

namespace EllipticCoordRing

variable {K : Type*} [Field K]

/-- Forward `K`-algebra homomorphism `EllipticCoordRing K 1 a b →ₐ[K] (shortWeierstrass a b).toAffine.CoordinateRing`
sending `⟨p, q⟩ ↦ p • 1 + q • Y`. -/
noncomputable def toCoordRingHom (a b : K) :
    EllipticCoordRing K 1 a b →ₐ[K] (shortWeierstrass a b).toAffine.CoordinateRing where
  toFun u := u.fst • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
    u.snd • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X
  map_one' := by
    change (1 : K[X]) • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
      (0 : K[X]) • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X = 1
    simp
  map_zero' := by
    change (0 : K[X]) • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
      (0 : K[X]) • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X = 0
    simp
  map_add' u v := by
    change (u.fst + v.fst) • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
      (u.snd + v.snd) • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X = _
    simp only [add_smul]; abel
  map_mul' u v := by
    let W := (shortWeierstrass a b).toAffine
    have hY2 : (WeierstrassCurve.Affine.CoordinateRing.mk W Polynomial.X) ^ 2 =
        (H 1 a b) • (1 : W.CoordinateRing) := by
      have h1 := WeierstrassCurve.Affine.CoordinateRing.smul_basis_mul_Y (W' := W) 0 1
      simp only [zero_smul, zero_add, one_smul, zero_sub] at h1
      have ha1 : W.a₁ = 0 := rfl
      have ha2 : W.a₂ = 0 := rfl
      have ha3 : W.a₃ = 0 := rfl
      have ha4 : W.a₄ = a := rfl
      have ha6 : W.a₆ = b := rfl
      rw [ha1, ha2, ha3, ha4, ha6] at h1
      have hH : H 1 a b = X ^ 3 + C (0 : K) * X ^ 2 + C a * X + C b := by unfold H; simp
      rw [sq, h1, ← hH]
      simp
    have hsm : ∀ (p : K[X]) (z : W.CoordinateRing),
        p • z = WeierstrassCurve.Affine.CoordinateRing.mk W (C p) * z :=
      WeierstrassCurve.Affine.CoordinateRing.smul
    change (u.fst * v.fst + H 1 a b * u.snd * v.snd) • (1 : W.CoordinateRing) +
        (u.fst * v.snd + u.snd * v.fst) • WeierstrassCurve.Affine.CoordinateRing.mk W Polynomial.X =
      (u.fst • (1 : W.CoordinateRing) + u.snd • WeierstrassCurve.Affine.CoordinateRing.mk W Polynomial.X) *
      (v.fst • (1 : W.CoordinateRing) + v.snd • WeierstrassCurve.Affine.CoordinateRing.mk W Polynomial.X)
    simp only [hsm, map_add, map_mul]
    have hY2' : WeierstrassCurve.Affine.CoordinateRing.mk W Polynomial.X *
        WeierstrassCurve.Affine.CoordinateRing.mk W Polynomial.X =
        WeierstrassCurve.Affine.CoordinateRing.mk W (C (H 1 a b)) * 1 := by
      rw [← sq, hY2, hsm]
    linear_combination -WeierstrassCurve.Affine.CoordinateRing.mk W (C u.snd) *
      WeierstrassCurve.Affine.CoordinateRing.mk W (C v.snd) * hY2'
  commutes' r := by
    change (C r : K[X]) • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
      (0 : K[X]) • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X =
      algebraMap K (shortWeierstrass a b).toAffine.CoordinateRing r
    rw [zero_smul, add_zero, Algebra.smul_def, mul_one]
    exact (IsScalarTower.algebraMap_apply K K[X] (shortWeierstrass a b).toAffine.CoordinateRing r).symm

/-- Canonical `K`-algebra isomorphism `EllipticCoordRing K 1 a b ≃ₐ[K] (shortWeierstrass a b).toAffine.CoordinateRing`. -/
noncomputable def toCoordRing (a b : K) :
    EllipticCoordRing K 1 a b ≃ₐ[K] (shortWeierstrass a b).toAffine.CoordinateRing :=
  AlgEquiv.ofBijective (toCoordRingHom a b) (by
    constructor
    · intro u v huv
      have h0 : (u.fst - v.fst) • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
          (u.snd - v.snd) • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X = 0 := by
        calc (u.fst - v.fst) • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
              (u.snd - v.snd) • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X
            = (u.fst • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
                u.snd • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X) -
              (v.fst • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
                v.snd • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X) := by
              simp only [sub_smul]; abel
          _ = 0 := sub_eq_zero.mpr huv
      obtain ⟨h1, h2⟩ := WeierstrassCurve.Affine.CoordinateRing.smul_basis_eq_zero h0
      exact EllipticCoordRing.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
    · intro z
      obtain ⟨p, q, hpq⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq z
      exact ⟨⟨p, q⟩, hpq⟩)

lemma toCoordRing_apply (a b : K) (u : EllipticCoordRing K 1 a b) :
    toCoordRing a b u = u.fst • (1 : (shortWeierstrass a b).toAffine.CoordinateRing) +
      u.snd • WeierstrassCurve.Affine.CoordinateRing.mk (shortWeierstrass a b).toAffine Polynomial.X := rfl

lemma toCoordRing_X_sub_C (a b x : K) :
    toCoordRing a b ⟨X - C x, 0⟩ =
      WeierstrassCurve.Affine.CoordinateRing.XClass (shortWeierstrass a b).toAffine x := by
  rw [toCoordRing_apply, zero_smul, add_zero, WeierstrassCurve.Affine.CoordinateRing.smul, mul_one]
  rfl

lemma toCoordRing_Y_sub_line (a b : K) (ℓ : K[X]) :
    toCoordRing a b ⟨-ℓ, 1⟩ =
      WeierstrassCurve.Affine.CoordinateRing.YClass (shortWeierstrass a b).toAffine ℓ := by
  rw [toCoordRing_apply, one_smul, WeierstrassCurve.Affine.CoordinateRing.smul, mul_one, map_neg, map_neg]
  unfold WeierstrassCurve.Affine.CoordinateRing.YClass
  rw [map_sub]; abel

/-- Evaluation vanishes at `(x, y)` on `E` iff `toCoordRing a b u ∈ XYIdeal W x (C y)`! -/
lemma toCoordRing_mem_XYIdeal_iff {a b x y : K}
    (hxy : (shortWeierstrass a b).toAffine.Equation x y) (u : EllipticCoordRing K 1 a b) :
    toCoordRing a b u ∈ WeierstrassCurve.Affine.CoordinateRing.XYIdeal (shortWeierstrass a b).toAffine x (C y) ↔
      u.fst.eval x + y * u.snd.eval x = 0 := by
  let W := (shortWeierstrass a b).toAffine
  let I := WeierstrassCurve.Affine.CoordinateRing.XYIdeal W x (C y)
  have hX_mem : WeierstrassCurve.Affine.CoordinateRing.XClass W x ∈ I :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hY_mem : WeierstrassCurve.Affine.CoordinateRing.YClass W (C y) ∈ I :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  -- Write `u - C(u.fst.eval x + y * u.snd.eval x) ∈ span {⟨X - C x, 0⟩, ⟨-C y, 1⟩}`!
  have hdvd_fst : X - C x ∣ u.fst - C (u.fst.eval x) := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_self]
  have hdvd_snd : X - C x ∣ u.snd - C (u.snd.eval x) := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_self]
  rcases hdvd_fst with ⟨q₁, hq₁⟩
  rcases hdvd_snd with ⟨q₂, hq₂⟩
  have hdecomp : u - algebraMap K (EllipticCoordRing K 1 a b) (u.fst.eval x + y * u.snd.eval x) =
      ⟨X - C x, 0⟩ * ⟨q₁, q₂⟩ + ⟨-C y, 1⟩ * ⟨C (u.snd.eval x), 0⟩ := by
    apply EllipticCoordRing.ext
    · change u.fst - C (u.fst.eval x + y * u.snd.eval x) =
        ((X - C x) * q₁ + H 1 a b * 0 * q₂) + (-C y * C (u.snd.eval x) + H 1 a b * 1 * 0)
      rw [← hq₁, map_add, map_mul]; ring
    · change u.snd - 0 = ((X - C x) * q₂ + 0 * q₁) + (-C y * 0 + 1 * C (u.snd.eval x))
      rw [← hq₂]; ring
  have hdiff_mem : toCoordRing a b u -
      algebraMap K W.CoordinateRing (u.fst.eval x + y * u.snd.eval x) ∈ I := by
    have h1 := congrArg (toCoordRing a b) hdecomp
    rw [map_sub (toCoordRing a b), AlgEquiv.commutes, map_add (toCoordRing a b),
      map_mul (toCoordRing a b), map_mul (toCoordRing a b),
      toCoordRing_X_sub_C, toCoordRing_Y_sub_line] at h1
    rw [h1]
    exact I.add_mem (I.mul_mem_right _ hX_mem) (I.mul_mem_right _ hY_mem)
  have h1_not_mem : (1 : W.CoordinateRing) ∉ I := by
    intro h1
    have htop : I = ⊤ := (Ideal.eq_top_iff_one I).mpr h1
    have hev_poly : (W.polynomial.eval (C y)).eval x = 0 := by
      have h1' := (WeierstrassCurve.Affine.equation_iff x y).mp hxy
      unfold WeierstrassCurve.Affine.polynomial
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      linear_combination h1'
    let e : (W.CoordinateRing ⧸ I) ≃ₐ[K] K :=
      WeierstrassCurve.Affine.CoordinateRing.quotientXYIdealEquiv hev_poly
    have hsub : Subsingleton (W.CoordinateRing ⧸ I) := Submodule.Quotient.subsingleton_iff.mpr htop
    exact one_ne_zero (e.symm.injective (Subsingleton.elim (e.symm (1 : K)) (e.symm (0 : K))))
  constructor
  · intro huI
    have hc_mem : algebraMap K W.CoordinateRing (u.fst.eval x + y * u.snd.eval x) ∈ I := by
      have := I.sub_mem huI hdiff_mem
      simpa using this
    by_contra hne
    have h1 : (1 : W.CoordinateRing) ∈ I := by
      have := I.mul_mem_left (algebraMap K W.CoordinateRing (u.fst.eval x + y * u.snd.eval x)⁻¹) hc_mem
      rw [← map_mul, inv_mul_cancel₀ hne, map_one] at this
      exact this
    exact h1_not_mem h1
  · intro hev0
    rw [hev0, map_zero, sub_zero] at hdiff_mem
    exact hdiff_mem

end EllipticCoordRing

/-! ### 4B. Elementary Ideal Factorization & Point-Sum Trace Equivalence over Algebraically Closed `L` -/

/-- Nonzero (affine) points of the short Weierstrass curve `y² = x³ + a x + b` over `K`. -/
abbrev AffPt {K : Type*} [Field K] (a b : K) : Type _ :=
  { P : (shortWeierstrass a b).toAffine.Point // P ≠ 0 }

namespace AffPt

variable {K : Type*} [Field K] {a b : K}

def x (P : AffPt a b) : K := affPointX P.1
def y (P : AffPt a b) : K := affPointY P.1

lemma ns (P : AffPt a b) : (shortWeierstrass a b).toAffine.Nonsingular P.x P.y := by
  cases h : P.1 with
  | zero => exact absurd h P.2
  | some x₀ y₀ hns => simpa [AffPt.x, AffPt.y, affPointX, affPointY, h] using hns

lemma pt_eq_some (P : AffPt a b) :
    P.1 = WeierstrassCurve.Affine.Point.some P.x P.y P.ns := by
  cases h : P.1 with
  | zero => exact absurd h P.2
  | some x₀ y₀ hns =>
    simp only [AffPt.x, AffPt.y, affPointX, affPointY, h]

lemma eq_eq (P : AffPt a b) : P.y ^ 2 = P.x ^ 3 + a * P.x + b :=
  (shortWeierstrass_equation_iff a b P.x P.y).mp P.ns.1

@[ext]
lemma ext_xy {P Q : AffPt a b} (hx : P.x = Q.x) (hy : P.y = Q.y) : P = Q := by
  apply Subtype.ext
  rw [P.pt_eq_some, Q.pt_eq_some]
  simp only [hx, hy]

/-- Negation on affine points `-(x, y) = (x, -y)`. -/
def neg (P : AffPt a b) : AffPt a b :=
  ⟨-P.1, by intro h; exact P.2 (by rw [← neg_neg P.1, h, neg_zero])⟩

lemma neg_val (P : AffPt a b) : (neg P).1 = -P.1 := rfl

lemma neg_x (P : AffPt a b) : (neg P).x = P.x := by
  dsimp only [neg, AffPt.x]
  rw [P.pt_eq_some, WeierstrassCurve.Affine.Point.neg_some]; rfl

lemma neg_y (P : AffPt a b) : (neg P).y = -P.y := by
  dsimp only [neg, AffPt.y]
  conv_lhs => rw [P.pt_eq_some]
  rw [WeierstrassCurve.Affine.Point.neg_some, affPointY, shortWeierstrass_negY]; rfl

lemma neg_neg_pt (P : AffPt a b) : neg (neg P) = P :=
  Subtype.ext (neg_neg P.1)

/-- Maximal ideal `m_P = ⟨X - x_P, Y - y_P⟩` in `W.CoordinateRing`. -/
noncomputable def ptIdeal (P : AffPt a b) :
    Ideal (shortWeierstrass a b).toAffine.CoordinateRing :=
  WeierstrassCurve.Affine.CoordinateRing.XYIdeal (shortWeierstrass a b).toAffine P.x (C P.y)

/-- Product ideal `I(D) = ∏_{P ∈ D} m_P` of an effective affine divisor `D : Multiset (AffPt a b)`. -/
noncomputable def divIdeal (D : Multiset (AffPt a b)) :
    Ideal (shortWeierstrass a b).toAffine.CoordinateRing :=
  (D.map ptIdeal).prod

/-- Elliptic-curve sum `∑_{P ∈ D} P ∈ E(K)` of an effective affine divisor `D`. -/
noncomputable def divSum (D : Multiset (AffPt a b)) :
    (shortWeierstrass a b).toAffine.Point :=
  (D.map Subtype.val).sum

lemma divIdeal_zero : divIdeal (0 : Multiset (AffPt a b)) = ⊤ := by
  unfold divIdeal; simp

lemma divIdeal_cons (P : AffPt a b) (D : Multiset (AffPt a b)) :
    divIdeal (P ::ₘ D) = ptIdeal P * divIdeal D := by
  unfold divIdeal; simp

lemma divIdeal_add (D₁ D₂ : Multiset (AffPt a b)) :
    divIdeal (D₁ + D₂) = divIdeal D₁ * divIdeal D₂ := by
  unfold divIdeal; rw [Multiset.map_add, Multiset.prod_add]

lemma divSum_zero : divSum (0 : Multiset (AffPt a b)) = 0 := by unfold divSum; simp

lemma divSum_cons (P : AffPt a b) (D : Multiset (AffPt a b)) :
    divSum (P ::ₘ D) = P.1 + divSum D := by unfold divSum; simp

lemma divSum_add (D₁ D₂ : Multiset (AffPt a b)) :
    divSum (D₁ + D₂) = divSum D₁ + divSum D₂ := by
  unfold divSum; rw [Multiset.map_add, Multiset.sum_add]

lemma ptIdeal_neg_mul (P : AffPt a b) :
    ptIdeal (neg P) * ptIdeal P =
      WeierstrassCurve.Affine.CoordinateRing.XIdeal (shortWeierstrass a b).toAffine P.x := by
  unfold ptIdeal
  rw [neg_x, neg_y]
  have hneg : -P.y = (shortWeierstrass a b).toAffine.negY P.x P.y := (shortWeierstrass_negY a b P.x P.y).symm
  rw [hneg]
  exact WeierstrassCurve.Affine.CoordinateRing.XYIdeal_neg_mul P.ns

lemma ptIdeal_isMaximal (P : AffPt a b) : (ptIdeal P).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have hev_poly : ((shortWeierstrass a b).toAffine.polynomial.eval (C P.y)).eval P.x = 0 := by
    have h1 := (WeierstrassCurve.Affine.equation_iff P.x P.y).mp P.ns.1
    unfold WeierstrassCurve.Affine.polynomial
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination h1
  let e := WeierstrassCurve.Affine.CoordinateRing.quotientXYIdealEquiv hev_poly
  exact e.toMulEquiv.isField (Field.toIsField K)

lemma ptIdeal_isPrime (P : AffPt a b) : (ptIdeal P).IsPrime :=
  (ptIdeal_isMaximal P).isPrime

lemma ptIdeal_eq_iff {P Q : AffPt a b} : ptIdeal P = ptIdeal Q ↔ P = Q := by
  constructor
  · intro heq
    have hx_mem : EllipticCoordRing.toCoordRing a b ⟨X - C P.x, 0⟩ ∈
        WeierstrassCurve.Affine.CoordinateRing.XYIdeal (shortWeierstrass a b).toAffine Q.x (C Q.y) := by
      change _ ∈ ptIdeal Q
      rw [← heq, EllipticCoordRing.toCoordRing_X_sub_C]
      exact Ideal.subset_span (Set.mem_insert _ _)
    have hy_mem : EllipticCoordRing.toCoordRing a b ⟨-C P.y, 1⟩ ∈
        WeierstrassCurve.Affine.CoordinateRing.XYIdeal (shortWeierstrass a b).toAffine Q.x (C Q.y) := by
      change _ ∈ ptIdeal Q
      rw [← heq, EllipticCoordRing.toCoordRing_Y_sub_line]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1] at hx_mem hy_mem
    simp only [eval_sub, eval_X, eval_C, eval_zero, eval_neg, eval_one, mul_zero, mul_one, add_zero] at hx_mem hy_mem
    exact ext_xy (sub_eq_zero.mp hx_mem).symm (by linear_combination -hy_mem)
  · rintro rfl; rfl

lemma ideal_cancel_span_singleton {R : Type*} [CommRing R] [IsDomain R]
    {z : R} (hz : z ≠ 0) {J₁ J₂ : Ideal R}
    (heq : Ideal.span ({z} : Set R) * J₁ = Ideal.span ({z} : Set R) * J₂) :
    J₁ = J₂ := by
  have hmem_mul : ∀ (J : Ideal R) (w : R), w ∈ Ideal.span ({z} : Set R) * J ↔ ∃ y ∈ J, w = z * y := by
    intro J w
    constructor
    · intro hw
      refine Submodule.smul_induction_on hw ?_ ?_
      · intro r hr j hj
        rcases Ideal.mem_span_singleton.mp hr with ⟨q, rfl⟩
        exact ⟨q * j, J.mul_mem_left q hj, by ring⟩
      · rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ + y₂, J.add_mem hy₁ hy₂, by ring⟩
    · rintro ⟨y, hy, rfl⟩
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton z)) hy
  ext u
  constructor
  · intro hu
    have hzu : z * u ∈ Ideal.span ({z} : Set R) * J₂ := by
      rw [← heq]; exact (hmem_mul J₁ (z * u)).mpr ⟨u, hu, rfl⟩
    rcases (hmem_mul J₂ (z * u)).mp hzu with ⟨v, hv, hzv⟩
    rwa [mul_left_cancel₀ hz hzv]
  · intro hu
    have hzu : z * u ∈ Ideal.span ({z} : Set R) * J₁ := by
      rw [heq]; exact (hmem_mul J₂ (z * u)).mpr ⟨u, hu, rfl⟩
    rcases (hmem_mul J₁ (z * u)).mp hzu with ⟨v, hv, hzv⟩
    rwa [mul_left_cancel₀ hz hzv]

lemma mem_span_singleton_mul_iff {R : Type*} [CommRing R] {z : R} {J : Ideal R} {w : R} :
    w ∈ Ideal.span ({z} : Set R) * J ↔ ∃ y ∈ J, w = z * y := by
  constructor
  · intro hw
    refine Submodule.smul_induction_on hw ?_ ?_
    · intro r hr j hj
      rcases Ideal.mem_span_singleton.mp hr with ⟨q, rfl⟩
      exact ⟨q * j, J.mul_mem_left q hj, by ring⟩
    · rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
      exact ⟨y₁ + y₂, J.add_mem hy₁ hy₂, by ring⟩
  · rintro ⟨y, hy, rfl⟩
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton z)) hy

/-- `[ADVANCE]` **Unique Ideal Factorization of Effective Affine Divisors (`D₁ = D₂`):**
If `∏_{P ∈ D₁} m_P = ∏_{P ∈ D₂} m_P` in `W.CoordinateRing`, then `D₁ = D₂` as multisets! -/
theorem divIdeal_injective : Function.Injective (divIdeal (K := K) (a := a) (b := b)) := by
  have hind : ∀ n : ℕ, ∀ D₁ D₂ : Multiset (AffPt a b),
      D₁.card = n → divIdeal D₁ = divIdeal D₂ → D₁ = D₂ := by
    intro n
    induction n with
    | zero =>
      intro D₁ D₂ hcard heq
      have hD₁ : D₁ = 0 := Multiset.card_eq_zero.mp hcard
      subst hD₁
      rw [divIdeal_zero] at heq
      by_contra hne
      rcases Multiset.exists_mem_of_ne_zero (Ne.symm hne) with ⟨P, hP⟩
      rcases Multiset.exists_cons_of_mem hP with ⟨D₂', rfl⟩
      rw [divIdeal_cons] at heq
      have hle : (⊤ : Ideal (shortWeierstrass a b).toAffine.CoordinateRing) ≤ ptIdeal P := by
        rw [heq]; exact Ideal.mul_le_left
      exact (ptIdeal_isMaximal P).ne_top (top_le_iff.mp hle)
    | succ n ih =>
      intro D₁ D₂ hcard heq
      rcases Multiset.exists_mem_of_ne_zero (s := D₁) (by intro h0; rw [h0] at hcard; simp at hcard) with ⟨P, hP⟩
      rcases Multiset.exists_cons_of_mem hP with ⟨D₁', rfl⟩
      have hle : divIdeal D₂ ≤ ptIdeal P := by rw [← heq, divIdeal_cons]; exact Ideal.mul_le_left
      have hmem₂ : P ∈ D₂ := by
        have hsub : ∀ S : Multiset (AffPt a b), divIdeal S ≤ ptIdeal P → P ∈ S := fun S => by
          induction S using Multiset.induction with
          | empty =>
            intro htop; rw [divIdeal_zero] at htop
            exact absurd (top_le_iff.mp htop) (ptIdeal_isMaximal P).ne_top
          | cons Q T ihS =>
            intro hmul
            rw [divIdeal_cons] at hmul
            rcases (ptIdeal_isPrime P).mul_le.mp hmul with hQ | hT
            · have hQP : ptIdeal Q = ptIdeal P := (ptIdeal_isMaximal Q).eq_of_le (ptIdeal_isMaximal P).ne_top hQ
              rw [ptIdeal_eq_iff.mp hQP]; exact Multiset.mem_cons_self _ _
            · exact Multiset.mem_cons_of_mem (ihS hT)
        exact hsub D₂ hle
      rcases Multiset.exists_cons_of_mem hmem₂ with ⟨D₂', rfl⟩
      rw [divIdeal_cons, divIdeal_cons] at heq
      have hmul_neg :
          WeierstrassCurve.Affine.CoordinateRing.XIdeal (shortWeierstrass a b).toAffine P.x * divIdeal D₁' =
          WeierstrassCurve.Affine.CoordinateRing.XIdeal (shortWeierstrass a b).toAffine P.x * divIdeal D₂' := by
        rw [← ptIdeal_neg_mul P, mul_assoc, mul_assoc, heq]
      have heq' : divIdeal D₁' = divIdeal D₂' :=
        ideal_cancel_span_singleton (WeierstrassCurve.Affine.CoordinateRing.XClass_ne_zero P.x) hmul_neg
      have hcard' : D₁'.card = n := by rw [Multiset.card_cons] at hcard; omega
      rw [ih D₁' D₂' hcard' heq']
  intro D₁ D₂ heq
  exact hind D₁.card D₁ D₂ rfl heq

/-- Helper: `divIdeal D` represents `Point.toClass (divSum D)` in `ClassGroup W.CoordinateRing`,
so `divSum D = 0` implies `divIdeal D` is principal! -/
lemma exists_generator_of_divSum_eq_zero (D : Multiset (AffPt a b)) (hsum : divSum D = 0) :
    ∃ z : (shortWeierstrass a b).toAffine.CoordinateRing,
      z ≠ 0 ∧ Ideal.span ({z} : Set _) = divIdeal D := by
  let W := (shortWeierstrass a b).toAffine
  -- Build the fractional-ideal unit `∏_{P ∈ D} XYIdeal' P.ns`:
  have hfrac : ∀ S : Multiset (AffPt a b),
      ∃ I : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ,
        (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) = (divIdeal S : Ideal W.CoordinateRing) ∧
        ClassGroup.mk W.FunctionField I = (WeierstrassCurve.Affine.Point.toClass (divSum S)).toMul := by
    intro S
    induction S using Multiset.induction with
    | empty =>
      refine ⟨1, ?_, ?_⟩
      · simp [divIdeal_zero]
      · simp [divSum_zero]
    | cons P T ih =>
      obtain ⟨IT, hIT_eq, hIT_cls⟩ := ih
      let IP := WeierstrassCurve.Affine.CoordinateRing.XYIdeal' P.ns
      refine ⟨IP * IT, ?_, ?_⟩
      · rw [Units.val_mul, hIT_eq, WeierstrassCurve.Affine.CoordinateRing.XYIdeal'_eq,
          ← FractionalIdeal.coeIdeal_mul, divIdeal_cons]; rfl
      · rw [map_mul, hIT_cls, divSum_cons, map_add, toMul_add]
        congr 1
        rw [P.pt_eq_some, WeierstrassCurve.Affine.Point.toClass_some]; rfl
  obtain ⟨I, hI_eq, hI_cls⟩ := hfrac D
  rw [hsum, map_zero, toMul_zero] at hI_cls
  rcases (ClassGroup.mk_eq_one_of_coe_ideal hI_eq).mp hI_cls with ⟨z, hz0, hz_span⟩
  exact ⟨z, hz0, hz_span.symm⟩

/-- Helper: exact degree-2 and degree-3 base cases for point-sum trace equivalence. -/
lemma quotTrace_X_sub_C (x : K) :
    EllipticCoordRing.quotTrace (⟨X - C x, 0⟩ : EllipticCoordRing K 1 a b) (EllipticCoordRing.eBasis a b 2) = 2 * x ∧
    EllipticCoordRing.quotTrace (⟨X - C x, 0⟩ : EllipticCoordRing K 1 a b) (EllipticCoordRing.eBasis a b 3) = 0 := by
  let f : EllipticCoordRing K 1 a b := ⟨X - C x, 0⟩
  have hf_mon : EllipticCoordRing.IsMonicDeg f 2 := by
    refine ⟨le_rfl, ?_, ?_⟩
    · rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
      have hne : (X - C x : K[X]) ≠ 0 := X_sub_C_ne_zero x
      simp only [f, hne, ↓reduceIte, natDegree_X_sub_C, bot_le, max_eq_left]
    · unfold EllipticCoordRing.coeffE; simp [f]
  have hc0 : EllipticCoordRing.coeffE f 0 = -x := by unfold EllipticCoordRing.coeffE; simp [f]
  have hc1 : EllipticCoordRing.coeffE f 1 = 0 := by unfold EllipticCoordRing.coeffE; simp
  constructor
  · rw [EllipticCoordRing.quotTrace_X hf_mon]; simp only [Nat.sub_self, show 2 - 1 = 1 by decide, hc0, hc1]; ring
  · rw [EllipticCoordRing.quotTrace_Y hf_mon]; simp only [↓reduceIte, show 2 - 1 = 1 by decide, hc1]; ring

lemma quotTrace_Y_sub_line (ℓ μ : K) :
    EllipticCoordRing.quotTrace (⟨-(C ℓ * X + C μ), 1⟩ : EllipticCoordRing K 1 a b) (EllipticCoordRing.eBasis a b 2) = ℓ ^ 2 ∧
    EllipticCoordRing.quotTrace (⟨-(C ℓ * X + C μ), 1⟩ : EllipticCoordRing K 1 a b) (EllipticCoordRing.eBasis a b 3) = ℓ ^ 3 + 3 * μ := by
  let f : EllipticCoordRing K 1 a b := ⟨-(C ℓ * X + C μ), 1⟩
  have hf_mon : EllipticCoordRing.IsMonicDeg f 3 := by
    refine ⟨by decide, ?_, ?_⟩
    · rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
      have h1 : (1 : K[X]) ≠ 0 := one_ne_zero
      have hfst : (if (-(C ℓ * X + C μ) : K[X]) = 0 then ⊥
          else ((2 * (-(C ℓ * X + C μ) : K[X]).natDegree : ℕ) : WithBot ℕ)) ≤ (2 : ℕ) := by
        by_cases h0 : (-(C ℓ * X + C μ) : K[X]) = 0
        · rw [ite_eq_left h0]; exact bot_le
        · rw [ite_eq_right (fun e => absurd e h0)]
          have hdeg : (-(C ℓ * X + C μ) : K[X]).natDegree ≤ 1 := by
            rw [natDegree_neg]
            exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le ℓ X).trans (by simp)) (by simp))
          exact_mod_cast (by omega : 2 * (-(C ℓ * X + C μ) : K[X]).natDegree ≤ 2)
      change max (if (-(C ℓ * X + C μ) : K[X]) = 0 then ⊥
          else ((2 * (-(C ℓ * X + C μ) : K[X]).natDegree : ℕ) : WithBot ℕ))
        (if (1 : K[X]) = 0 then ⊥ else ((2 * (1 : K[X]).natDegree + 3 : ℕ) : WithBot ℕ)) = (3 : ℕ)
      rw [ite_eq_right (fun e => absurd e h1), natDegree_one, mul_zero, zero_add]
      exact max_eq_right (hfst.trans (WithBot.coe_le_coe.mpr (by decide)))
    · unfold EllipticCoordRing.coeffE; simp [f]
  have hc0 : EllipticCoordRing.coeffE f 0 = -μ := by unfold EllipticCoordRing.coeffE; simp [f]
  have hc1 : EllipticCoordRing.coeffE f 1 = 0 := by unfold EllipticCoordRing.coeffE; simp
  have hc2 : EllipticCoordRing.coeffE f 2 = -ℓ := by unfold EllipticCoordRing.coeffE; simp [f]
  constructor
  · rw [EllipticCoordRing.quotTrace_X hf_mon]; simp only [show 3 - 2 = 1 by decide, show 3 - 1 = 2 by decide, hc1, hc2]; ring
  · rw [EllipticCoordRing.quotTrace_Y hf_mon]; simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
      Nat.sub_self, show 3 - 2 = 1 by decide, show 3 - 1 = 2 by decide, hc0, hc1, hc2]; ring

/-- Helper: exact `linePolynomial` form `C ℓ * X + C (y₁ - ℓ * x₁)`. -/
lemma linePolynomial_eq_C_mul_X_add (x₁ y₁ ℓ : K) :
    WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ = C ℓ * X + C (y₁ - ℓ * x₁) := by
  unfold WeierstrassCurve.Affine.linePolynomial
  simp only [map_sub, map_mul]; ring

/-- `[ADVANCE]` **Forward Map & Point-Sum Trace Equivalence (ZERO Differentials, ZERO Residues!):**
For ANY field `K`, ANY `a, b ∈ K`, and ANY effective affine divisor `D : Multiset (AffPt a b)` with
`divSum D = 0`, there EXISTS a **UNIQUE** monic `f : EllipticCoordRing K 1 a b` of `degInf f = D.card`
such that `Ideal.span {toCoordRing a b f} = divIdeal D`, AND:
- `quotTrace f (eBasis 2) = ∑_{P ∈ D} P.x`,
- `quotTrace f (eBasis 3) = ∑_{P ∈ D} P.y`! -/
theorem exists_monic_of_divSum_eq_zero (D : Multiset (AffPt a b)) (hsum : divSum D = 0) :
    ∃ f : EllipticCoordRing K 1 a b,
      (EllipticCoordRing.normPoly f).degree = (D.card : ℕ) ∧
      EllipticCoordRing.coeffE f D.card = 1 ∧
      Ideal.span ({EllipticCoordRing.toCoordRing a b f} : Set _) = divIdeal D ∧
      EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 2) = (D.map AffPt.x).sum ∧
      EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 3) = (D.map AffPt.y).sum := by
  let _ : IsDomain (EllipticCoordRing K 1 a b) := EllipticCoordRing.isDomain_of_ne_zero one_ne_zero
  -- Helper: given ANY `z ≠ 0` with `span {z} = divIdeal S` and `degInf = S.card`, normalize to monic `f`:
  have hnorm : ∀ (S : Multiset (AffPt a b)) (f0 : EllipticCoordRing K 1 a b),
      (EllipticCoordRing.normPoly f0).degree = (S.card : ℕ) →
      Ideal.span ({EllipticCoordRing.toCoordRing a b f0} : Set _) = divIdeal S →
      EllipticCoordRing.quotTrace f0 (EllipticCoordRing.eBasis a b 2) = (S.map AffPt.x).sum →
      EllipticCoordRing.quotTrace f0 (EllipticCoordRing.eBasis a b 3) = (S.map AffPt.y).sum →
      ∃ f : EllipticCoordRing K 1 a b,
        (EllipticCoordRing.normPoly f).degree = (S.card : ℕ) ∧
        EllipticCoordRing.coeffE f S.card = 1 ∧
        Ideal.span ({EllipticCoordRing.toCoordRing a b f} : Set _) = divIdeal S ∧
        EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 2) = (S.map AffPt.x).sum ∧
        EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 3) = (S.map AffPt.y).sum := by
    intro S f0 hdeg hsp htx hty
    have hlc : EllipticCoordRing.coeffE f0 S.card ≠ 0 := EllipticCoordRing.leadCoeffE_ne_zero hdeg
    let f : EllipticCoordRing K 1 a b := (EllipticCoordRing.coeffE f0 S.card)⁻¹ • f0
    have hspan_f : Ideal.span ({f} : Set _) = Ideal.span ({f0} : Set _) := by
      apply le_antisymm
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        exact ⟨algebraMap K _ (EllipticCoordRing.coeffE f0 S.card)⁻¹, by dsimp only [f]; rw [mul_comm, ← Algebra.smul_def]⟩
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        exact ⟨algebraMap K _ (EllipticCoordRing.coeffE f0 S.card), by
          dsimp only [f]; rw [mul_comm, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hlc, one_smul]⟩
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · let B := EllipticCoordRing.toBombieriCurveRing (F := K) (c_lead := 1) (a := a) (b := b) one_ne_zero
      change B.degInf ((EllipticCoordRing.coeffE f0 S.card)⁻¹ • f0) = (S.card : ℕ)
      rw [B.degInf_smul (inv_ne_zero hlc) f0]; exact hdeg
    · dsimp only [f]; rw [EllipticCoordRing.coeffE_smul, inv_mul_cancel₀ hlc]
    · rw [← hsp]
      have hmap := congrArg (Ideal.map (EllipticCoordRing.toCoordRing a b).toRingHom) hspan_f
      rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at hmap
      exact hmap
    · rw [EllipticCoordRing.quotTrace_eq_of_span_eq hspan_f, htx]
    · rw [EllipticCoordRing.quotTrace_eq_of_span_eq hspan_f, hty]
  -- Strong induction on `n = D.card`:
  have hind : ∀ n : ℕ, ∀ S : Multiset (AffPt a b), S.card = n → divSum S = 0 →
      ∃ f : EllipticCoordRing K 1 a b,
        (EllipticCoordRing.normPoly f).degree = (S.card : ℕ) ∧
        EllipticCoordRing.coeffE f S.card = 1 ∧
        Ideal.span ({EllipticCoordRing.toCoordRing a b f} : Set _) = divIdeal S ∧
        EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 2) = (S.map AffPt.x).sum ∧
        EllipticCoordRing.quotTrace f (EllipticCoordRing.eBasis a b 3) = (S.map AffPt.y).sum := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hcard hS
      match n with
      | 0 =>
        have hS0 : S = 0 := Multiset.card_eq_zero.mp hcard
        subst hS0
        refine ⟨1, ?_, ?_, ?_, ?_, ?_⟩
        · have h1 : (1 : EllipticCoordRing K 1 a b) = algebraMap K _ 1 := (map_one _).symm
          rw [h1, EllipticCoordRing.normPoly_algebraMap, one_pow, degree_C one_ne_zero]; rfl
        · rw [← EllipticCoordRing.eBasis_zero, EllipticCoordRing.coeffE_eBasis]; simp
        · rw [map_one, Ideal.span_singleton_one, divIdeal_zero]
        · have hdeg0 : (EllipticCoordRing.normPoly (1 : EllipticCoordRing K 1 a b)).degree = (0 : ℕ) := by
            have h1 : (1 : EllipticCoordRing K 1 a b) = algebraMap K _ 1 := (map_one _).symm
            rw [h1, EllipticCoordRing.normPoly_algebraMap, one_pow, degree_C one_ne_zero]; rfl
          rw [EllipticCoordRing.quotTrace_of_degInf_zero hdeg0]; simp
        · have hdeg0 : (EllipticCoordRing.normPoly (1 : EllipticCoordRing K 1 a b)).degree = (0 : ℕ) := by
            have h1 : (1 : EllipticCoordRing K 1 a b) = algebraMap K _ 1 := (map_one _).symm
            rw [h1, EllipticCoordRing.normPoly_algebraMap, one_pow, degree_C one_ne_zero]; rfl
          rw [EllipticCoordRing.quotTrace_of_degInf_zero hdeg0]; simp
      | 1 =>
        rcases Multiset.card_eq_one.mp hcard with ⟨P, rfl⟩
        unfold divSum at hS; simp at hS
        exact absurd hS P.2
      | 2 =>
        rcases Multiset.card_eq_two.mp hcard with ⟨P, Q, rfl⟩
        have hS' : P.1 + Q.1 = 0 := by unfold divSum at hS; simpa using hS
        have hQP : Q = neg P := Subtype.ext (eq_neg_of_add_eq_zero_right hS')
        subst hQP
        let f : EllipticCoordRing K 1 a b := ⟨X - C P.x, 0⟩
        have hdeg : (EllipticCoordRing.normPoly f).degree = (({P, neg P} : Multiset (AffPt a b)).card : ℕ) := by
          rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
          have hne : (X - C P.x : K[X]) ≠ 0 := X_sub_C_ne_zero P.x
          simp only [f, hne, ↓reduceIte, natDegree_X_sub_C, bot_le, max_eq_left]; rfl
        have hsp : Ideal.span ({EllipticCoordRing.toCoordRing a b f} : Set _) = divIdeal {P, neg P} := by
          rw [EllipticCoordRing.toCoordRing_X_sub_C]
          change WeierstrassCurve.Affine.CoordinateRing.XIdeal _ P.x = _
          rw [← ptIdeal_neg_mul P, show ({P, neg P} : Multiset (AffPt a b)) = P ::ₘ neg P ::ₘ 0 from rfl,
            divIdeal_cons, divIdeal_cons, divIdeal_zero, Ideal.mul_top, mul_comm]
        have htr := quotTrace_X_sub_C (a := a) (b := b) P.x
        refine hnorm {P, neg P} f hdeg hsp ?_ ?_
        · rw [htr.1]; simp [neg_x]; ring
        · rw [htr.2]; simp [neg_y]
      | m + 3 =>
        rcases Multiset.exists_mem_of_ne_zero (s := S) (by intro h0; rw [h0] at hcard; simp at hcard) with ⟨P, hP⟩
        rcases Multiset.exists_cons_of_mem hP with ⟨S1, rfl⟩
        have hS1_card : S1.card = m + 2 := by rw [Multiset.card_cons] at hcard; omega
        rcases Multiset.exists_mem_of_ne_zero (s := S1) (by intro h0; rw [h0] at hS1_card; simp at hS1_card) with ⟨Q, hQ⟩
        rcases Multiset.exists_cons_of_mem hQ with ⟨S', rfl⟩
        have hS'_card : S'.card = m + 1 := by rw [Multiset.card_cons] at hS1_card; omega
        by_cases hPQ0 : P.1 + Q.1 = 0
        · -- Subcase 1: `Q = -P`, so `divSum S' = 0`! Multiply IH(`S'`) by `⟨X - C P.x, 0⟩`!
          have hQP : Q = neg P := Subtype.ext (eq_neg_of_add_eq_zero_right hPQ0)
          subst hQP
          have hS'_sum : divSum S' = 0 := by
            rw [divSum_cons, divSum_cons, neg_val, ← add_assoc, add_neg_cancel, zero_add] at hS
            exact hS
          obtain ⟨f', hf'_deg, _, hf'_sp, hf'_tx, hf'_ty⟩ := ih (m + 1) (by omega) S' hS'_card hS'_sum
          let fx : EllipticCoordRing K 1 a b := ⟨X - C P.x, 0⟩
          have hfx_deg : (EllipticCoordRing.normPoly fx).degree = (2 : ℕ) := by
            rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
            have hne : (X - C P.x : K[X]) ≠ 0 := X_sub_C_ne_zero P.x
            simp only [fx, hne, ↓reduceIte, natDegree_X_sub_C, bot_le, max_eq_left]
          have hfx_ne : fx ≠ 0 := fun h0 => by
            rw [h0, EllipticCoordRing.normPoly_zero, degree_zero] at hfx_deg; exact WithBot.bot_ne_coe hfx_deg
          have hf'_ne : f' ≠ 0 := fun h0 => by
            rw [h0, EllipticCoordRing.normPoly_zero, degree_zero] at hf'_deg; exact WithBot.bot_ne_coe hf'_deg
          have hdeg : (EllipticCoordRing.normPoly (fx * f')).degree =
              (((P ::ₘ neg P ::ₘ S').card : ℕ) : WithBot ℕ) := by
            rw [EllipticCoordRing.normPoly_mul, degree_mul, hfx_deg, hf'_deg]
            simp only [Multiset.card_cons]; norm_cast; ring
          have hsp : Ideal.span ({EllipticCoordRing.toCoordRing a b (fx * f')} : Set _) =
              divIdeal (P ::ₘ neg P ::ₘ S') := by
            rw [map_mul, ← Ideal.span_singleton_mul_span_singleton,
              EllipticCoordRing.toCoordRing_X_sub_C, hf'_sp]
            change WeierstrassCurve.Affine.CoordinateRing.XIdeal _ P.x * divIdeal S' = _
            rw [← ptIdeal_neg_mul P, divIdeal_cons, divIdeal_cons, mul_comm (ptIdeal (neg P)), mul_assoc]
          have htr := quotTrace_X_sub_C (a := a) (b := b) P.x
          refine hnorm (P ::ₘ neg P ::ₘ S') (fx * f') hdeg hsp ?_ ?_
          · rw [EllipticCoordRing.quotTrace_mul hfx_ne hf'_ne, htr.1, hf'_tx]
            simp only [Multiset.map_cons, Multiset.sum_cons, neg_x]; ring
          · rw [EllipticCoordRing.quotTrace_mul hfx_ne hf'_ne, htr.2, hf'_ty]
            simp only [Multiset.map_cons, Multiset.sum_cons, neg_y]; ring
        · -- Subcase 2: `P + Q ≠ 0`! Set `R := ⟨P + Q, hPQ0⟩`, `D'' := R ::ₘ S'` (size `m + 2 < m + 3`)!
          let R : AffPt a b := ⟨P.1 + Q.1, hPQ0⟩
          have hD''_card : (R ::ₘ S').card = m + 2 := by rw [Multiset.card_cons, hS'_card]
          have hD''_sum : divSum (R ::ₘ S') = 0 := by
            rw [divSum_cons]; dsimp only [R]
            rw [divSum_cons, divSum_cons, ← add_assoc] at hS; exact hS
          obtain ⟨f'', hf''_deg, _, hf''_sp, hf''_tx, hf''_ty⟩ := ih (m + 2) (by omega) (R ::ₘ S') hD''_card hD''_sum
          -- Get principal generator `z` of `divIdeal (P ::ₘ Q ::ₘ S')` from Mathlib's `Point.toClass`!
          obtain ⟨z, hz_ne, hz_sp⟩ := exists_generator_of_divSum_eq_zero (P ::ₘ Q ::ₘ S') hS
          let f0 : EllipticCoordRing K 1 a b := (EllipticCoordRing.toCoordRing a b).symm z
          have hf0_sp : Ideal.span ({EllipticCoordRing.toCoordRing a b f0} : Set _) = divIdeal (P ::ₘ Q ::ₘ S') := by
            dsimp only [f0]; rw [AlgEquiv.apply_symm_apply]; exact hz_sp
          have hf0_ne : f0 ≠ 0 := fun h0 => hz_ne (by
            have := congrArg (EllipticCoordRing.toCoordRing a b) h0
            dsimp only [f0] at this; rwa [AlgEquiv.apply_symm_apply, map_zero] at this)
          -- Use Mathlib's `XYIdeal_mul_XYIdeal` for `(P, Q)`!
          have hxy : ¬ (P.x = Q.x ∧ P.y = (shortWeierstrass a b).toAffine.negY Q.x Q.y) := by
            rintro ⟨hx, hy⟩
            apply hPQ0
            rw [P.pt_eq_some, Q.pt_eq_some, WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy]
          have hR_eq : R.1 = WeierstrassCurve.Affine.Point.some
              ((shortWeierstrass a b).toAffine.addX P.x Q.x ((shortWeierstrass a b).toAffine.slope P.x Q.x P.y Q.y))
              ((shortWeierstrass a b).toAffine.addY P.x Q.x P.y ((shortWeierstrass a b).toAffine.slope P.x Q.x P.y Q.y))
              (WeierstrassCurve.Affine.nonsingular_add P.ns Q.ns hxy) := by
            dsimp only [R]; rw [P.pt_eq_some, Q.pt_eq_some, WeierstrassCurve.Affine.Point.add_some hxy]
          set ℓ : K := (shortWeierstrass a b).toAffine.slope P.x Q.x P.y Q.y
          have hRx : R.x = ℓ ^ 2 - P.x - Q.x := by
            dsimp only [AffPt.x]; rw [hR_eq, affPointX, shortWeierstrass_addX]; rfl
          have hRy : R.y = -(ℓ * (R.x - P.x) + P.y) := by
            dsimp only [AffPt.y]; rw [hR_eq, affPointY, shortWeierstrass_addY, hRx]; rfl
          have hQy : Q.y = ℓ * (Q.x - P.x) + P.y := by
            by_cases hxPQ : P.x = Q.x
            · have hyPQ : P.y ≠ (shortWeierstrass a b).toAffine.negY Q.x Q.y := fun hy => hxy ⟨hxPQ, hy⟩
              have hy_eq : P.y = Q.y := by
                have hsq : P.y ^ 2 = Q.y ^ 2 := by rw [P.eq_eq, Q.eq_eq, hxPQ]
                rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
                · exact h
                · exfalso; apply hyPQ; rw [shortWeierstrass_negY]; exact h
              rw [hxPQ, hy_eq]; ring
            · have hsl : ℓ = (P.y - Q.y) / (P.x - Q.x) := by
                dsimp only [ℓ]; exact WeierstrassCurve.Affine.slope_of_X_ne hxPQ
              have hne : P.x - Q.x ≠ 0 := sub_ne_zero.mpr hxPQ
              rw [hsl]; field_simp [hne]; ring
          have hideal_rel :
              WeierstrassCurve.Affine.CoordinateRing.XIdeal (shortWeierstrass a b).toAffine R.x *
                (ptIdeal P * ptIdeal Q) =
              WeierstrassCurve.Affine.CoordinateRing.YIdeal (shortWeierstrass a b).toAffine
                (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) * ptIdeal R := by
            have h := WeierstrassCurve.Affine.CoordinateRing.XYIdeal_mul_XYIdeal P.ns.1 Q.ns.1 hxy
            have hRx' : (shortWeierstrass a b).toAffine.addX P.x Q.x ℓ = R.x := by
              rw [shortWeierstrass_addX, hRx]
            have hRy' : (shortWeierstrass a b).toAffine.addY P.x Q.x P.y ℓ = R.y := by
              rw [shortWeierstrass_addY, hRy, hRx]
            dsimp only [ptIdeal]
            rwa [← hRx', ← hRy']
          let fx : EllipticCoordRing K 1 a b := ⟨X - C R.x, 0⟩
          let fy : EllipticCoordRing K 1 a b := ⟨-(C ℓ * X + C (P.y - ℓ * P.x)), 1⟩
          have hspan_prod : Ideal.span ({fx * f0} : Set _) = Ideal.span ({fy * f''} : Set _) := by
            have hW : Ideal.span ({EllipticCoordRing.toCoordRing a b (fx * f0)} : Set _) =
                Ideal.span ({EllipticCoordRing.toCoordRing a b (fy * f'')} : Set _) := by
              rw [map_mul, map_mul, ← Ideal.span_singleton_mul_span_singleton,
                ← Ideal.span_singleton_mul_span_singleton, hf0_sp, hf''_sp,
                EllipticCoordRing.toCoordRing_X_sub_C]
              have hfy : EllipticCoordRing.toCoordRing a b fy =
                  WeierstrassCurve.Affine.CoordinateRing.YClass (shortWeierstrass a b).toAffine
                    (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) := by
                dsimp only [fy]; rw [← linePolynomial_eq_C_mul_X_add, EllipticCoordRing.toCoordRing_Y_sub_line]
              rw [hfy]
              change WeierstrassCurve.Affine.CoordinateRing.XIdeal _ R.x * divIdeal (P ::ₘ Q ::ₘ S') =
                WeierstrassCurve.Affine.CoordinateRing.YIdeal _ _ * divIdeal (R ::ₘ S')
              rw [divIdeal_cons, divIdeal_cons, divIdeal_cons]
              calc WeierstrassCurve.Affine.CoordinateRing.XIdeal (shortWeierstrass a b).toAffine R.x *
                      (ptIdeal P * (ptIdeal Q * divIdeal S'))
                  = (WeierstrassCurve.Affine.CoordinateRing.XIdeal (shortWeierstrass a b).toAffine R.x *
                      (ptIdeal P * ptIdeal Q)) * divIdeal S' := by ring
                _ = (WeierstrassCurve.Affine.CoordinateRing.YIdeal (shortWeierstrass a b).toAffine
                      (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) * ptIdeal R) * divIdeal S' := by rw [hideal_rel]
                _ = _ := by ring
            have hback := congrArg (Ideal.map (EllipticCoordRing.toCoordRing a b).symm.toRingHom) hW
            rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at hback
            change Ideal.span {(EllipticCoordRing.toCoordRing a b).symm _} =
              Ideal.span {(EllipticCoordRing.toCoordRing a b).symm _} at hback
            rwa [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hback
          -- From `span {fx * f0} = span {fy * f''}`, deduce `degInf f0 = S.card` AND point-sum traces!
          have hfx_deg : (EllipticCoordRing.normPoly fx).degree = (2 : ℕ) := by
            rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
            have hne : (X - C R.x : K[X]) ≠ 0 := X_sub_C_ne_zero R.x
            simp only [fx, hne, ↓reduceIte, natDegree_X_sub_C, bot_le, max_eq_left]
          have hfy_deg : (EllipticCoordRing.normPoly fy).degree = (3 : ℕ) := by
            rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
            have h1 : (1 : K[X]) ≠ 0 := one_ne_zero
            have hfst : (if (-(C ℓ * X + C (P.y - ℓ * P.x)) : K[X]) = 0 then ⊥
                else ((2 * (-(C ℓ * X + C (P.y - ℓ * P.x)) : K[X]).natDegree : ℕ) : WithBot ℕ)) ≤ (2 : ℕ) := by
              by_cases h0 : (-(C ℓ * X + C (P.y - ℓ * P.x)) : K[X]) = 0
              · rw [ite_eq_left h0]; exact bot_le
              · rw [ite_eq_right (fun e => absurd e h0)]
                have hdeg : (-(C ℓ * X + C (P.y - ℓ * P.x)) : K[X]).natDegree ≤ 1 := by
                  rw [natDegree_neg]
                  exact (natDegree_add_le _ _).trans
                    (max_le ((natDegree_C_mul_le ℓ X).trans natDegree_X_le) (by rw [natDegree_C]; exact zero_le_one))
                exact_mod_cast (by omega : 2 * (-(C ℓ * X + C (P.y - ℓ * P.x)) : K[X]).natDegree ≤ 2)
            change max (if (-(C ℓ * X + C (P.y - ℓ * P.x)) : K[X]) = 0 then ⊥
                else ((2 * (-(C ℓ * X + C (P.y - ℓ * P.x)) : K[X]).natDegree : ℕ) : WithBot ℕ))
              (if (1 : K[X]) = 0 then ⊥ else ((2 * (1 : K[X]).natDegree + 3 : ℕ) : WithBot ℕ)) = (3 : ℕ)
            rw [ite_eq_right (fun e => absurd e h1), natDegree_one, mul_zero, zero_add]
            exact max_eq_right (hfst.trans (WithBot.coe_le_coe.mpr (by decide)))
          have hfx_ne : fx ≠ 0 := fun h0 => by
            rw [h0, EllipticCoordRing.normPoly_zero, degree_zero] at hfx_deg; exact WithBot.bot_ne_coe hfx_deg
          have hfy_ne : fy ≠ 0 := fun h0 => by
            rw [h0, EllipticCoordRing.normPoly_zero, degree_zero] at hfy_deg; exact WithBot.bot_ne_coe hfy_deg
          have hf''_ne : f'' ≠ 0 := fun h0 => by
            rw [h0, EllipticCoordRing.normPoly_zero, degree_zero] at hf''_deg; exact WithBot.bot_ne_coe hf''_deg
          have hdeg_prod_eq : (EllipticCoordRing.normPoly (fx * f0)).degree =
              (EllipticCoordRing.normPoly (fy * f'')).degree := by
            have h1 : fx * f0 ∈ Ideal.span ({fy * f''} : Set _) := by
              rw [← hspan_prod]; exact Ideal.subset_span (Set.mem_singleton _)
            have h2 : fy * f'' ∈ Ideal.span ({fx * f0} : Set _) := by
              rw [hspan_prod]; exact Ideal.subset_span (Set.mem_singleton _)
            rcases Ideal.mem_span_singleton.mp h1 with ⟨u, hu⟩
            rcases Ideal.mem_span_singleton.mp h2 with ⟨v, hv⟩
            have huv : u * v = 1 := mul_left_cancel₀ (mul_ne_zero hfy_ne hf''_ne) (by rw [hu] at hv; linear_combination -hv)
            have hu_deg : (EllipticCoordRing.normPoly u).degree = (0 : ℕ) := by
              have hNuv : (EllipticCoordRing.normPoly u).degree + (EllipticCoordRing.normPoly v).degree = (0 : ℕ) := by
                rw [← degree_mul, ← EllipticCoordRing.normPoly_mul, huv]
                have h1' : (1 : EllipticCoordRing K 1 a b) = algebraMap K _ 1 := (map_one _).symm
                rw [h1', EllipticCoordRing.normPoly_algebraMap, one_pow, degree_C one_ne_zero]; rfl
              cases hu' : (EllipticCoordRing.normPoly u).degree with
              | bot => rw [hu', WithBot.bot_add] at hNuv; exact absurd hNuv WithBot.bot_ne_coe
              | coe nu =>
                cases hv' : (EllipticCoordRing.normPoly v).degree with
                | bot => rw [hv', WithBot.add_bot] at hNuv; exact absurd hNuv WithBot.bot_ne_coe
                | coe nv =>
                  rw [hu', hv'] at hNuv
                  have hadd : nu + nv = 0 := WithBot.coe_injective hNuv
                  exact congrArg (Nat.cast : ℕ → WithBot ℕ) (by omega)
            rw [hu, EllipticCoordRing.normPoly_mul, degree_mul, hu_deg]
            change (EllipticCoordRing.normPoly (fy * f'')).degree + 0 = _
            exact add_zero _
          have hf0_deg : (EllipticCoordRing.normPoly f0).degree =
              (((P ::ₘ Q ::ₘ S').card : ℕ) : WithBot ℕ) := by
            rw [EllipticCoordRing.normPoly_mul, degree_mul, hfx_deg,
              EllipticCoordRing.normPoly_mul, degree_mul, hfy_deg, hf''_deg] at hdeg_prod_eq
            have hNf0 : EllipticCoordRing.normPoly f0 ≠ 0 :=
              mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero f0).mp hf0_ne
            rw [degree_eq_natDegree hNf0] at hdeg_prod_eq ⊢
            have hnat : 2 + (EllipticCoordRing.normPoly f0).natDegree = 3 + (R ::ₘ S').card :=
              WithBot.coe_injective hdeg_prod_eq
            simp only [Multiset.card_cons] at hnat ⊢
            exact congrArg (Nat.cast : ℕ → WithBot ℕ) (by omega)
          have htrx_eq := EllipticCoordRing.quotTrace_eq_of_span_eq hspan_prod (EllipticCoordRing.eBasis a b 2)
          have htry_eq := EllipticCoordRing.quotTrace_eq_of_span_eq hspan_prod (EllipticCoordRing.eBasis a b 3)
          rw [EllipticCoordRing.quotTrace_mul hfx_ne hf0_ne,
            EllipticCoordRing.quotTrace_mul hfy_ne hf''_ne,
            (quotTrace_X_sub_C R.x).1, (quotTrace_Y_sub_line ℓ (P.y - ℓ * P.x)).1, hf''_tx] at htrx_eq
          rw [EllipticCoordRing.quotTrace_mul hfx_ne hf0_ne,
            EllipticCoordRing.quotTrace_mul hfy_ne hf''_ne,
            (quotTrace_X_sub_C R.x).2, (quotTrace_Y_sub_line ℓ (P.y - ℓ * P.x)).2, hf''_ty] at htry_eq
          refine hnorm (P ::ₘ Q ::ₘ S') f0 hf0_deg hf0_sp ?_ ?_
          · simp only [Multiset.map_cons, Multiset.sum_cons] at htrx_eq ⊢
            linear_combination htrx_eq - hRx
          · simp only [Multiset.map_cons, Multiset.sum_cons] at htry_eq ⊢
            linear_combination htry_eq + hRy - hQy - ℓ * hRx
  exact hind D.card D rfl hsum

/-- Helper: tangent-line inclusion `f ∈ ptIdeal Q * ptIdeal Q` when `Q.y ≠ 0`, `f(Q) = 0`,
`f(-Q) ≠ 0`, and `(X - C Q.x)^2 ∣ normPoly f` (ZERO derivatives — pure polynomial identity!). -/
lemma mem_ptIdeal_sq_of_sq_dvd_normPoly (h2 : (2 : K) ≠ 0) {Q : AffPt a b}
    (hQy : Q.y ≠ 0) {f : EllipticCoordRing K 1 a b}
    (hfnQ : EllipticCoordRing.toCoordRing a b f ∉ ptIdeal (neg Q))
    (hdvd2 : (X - C Q.x) ^ 2 ∣ EllipticCoordRing.normPoly f) :
    EllipticCoordRing.toCoordRing a b f ∈ ptIdeal Q * ptIdeal Q := by
  let W := (shortWeierstrass a b).toAffine
  set ℓ : K := (3 * Q.x ^ 2 + a) / (2 * Q.y)
  have h2y : 2 * Q.y ≠ 0 := mul_ne_zero h2 hQy
  have h2y_ℓ : 2 * Q.y * ℓ = 3 * Q.x ^ 2 + a := mul_div_cancel₀ _ h2y
  let Lpoly : K[X] := C Q.y + C ℓ * (X - C Q.x)
  -- Step 1: `Y - Lpoly(X) ∈ ptIdeal Q * ptIdeal Q`!
  have hY_sub_L : EllipticCoordRing.toCoordRing a b ⟨-Lpoly, 1⟩ ∈ ptIdeal Q * ptIdeal Q := by
    let dx : EllipticCoordRing K 1 a b := ⟨X - C Q.x, 0⟩
    let dy : EllipticCoordRing K 1 a b := ⟨-C Q.y, 1⟩
    have hdx_mem : EllipticCoordRing.toCoordRing a b dx ∈ ptIdeal Q := by
      rw [EllipticCoordRing.toCoordRing_X_sub_C]; exact Ideal.subset_span (Set.mem_insert _ _)
    have hdy_mem : EllipticCoordRing.toCoordRing a b dy ∈ ptIdeal Q := by
      rw [EllipticCoordRing.toCoordRing_Y_sub_line]; exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    -- Universal elliptic identity: `2 Q.y * ⟨-Lpoly, 1⟩ = (X + 2 Q.x) * dx^2 - dy^2`!
    have hid : algebraMap K (EllipticCoordRing K 1 a b) (2 * Q.y) * ⟨-Lpoly, 1⟩ =
        ⟨X + C (2 * Q.x), 0⟩ * (dx * dx) - dy * dy := by
      apply EllipticCoordRing.ext
      · change C (2 * Q.y) * (-Lpoly) + EllipticCoordRing.H 1 a b * 0 * 1 =
          ((X + C (2 * Q.x)) * ((X - C Q.x) * (X - C Q.x) + EllipticCoordRing.H 1 a b * 0 * 0) +
            EllipticCoordRing.H 1 a b * 0 * _) -
          ((-C Q.y) * (-C Q.y) + EllipticCoordRing.H 1 a b * 1 * 1)
        have hQeq : (C (Q.y ^ 2) : K[X]) = C (Q.x ^ 3 + a * Q.x + b) := congrArg C Q.eq_eq
        have h2y' : (C (2 * Q.y) * C ℓ : K[X]) = C (3 * Q.x ^ 2 + a) := by rw [← map_mul, h2y_ℓ]
        unfold Lpoly EllipticCoordRing.H
        simp only [map_add, map_mul, map_pow, map_ofNat, map_one, one_mul] at hQeq h2y' ⊢
        linear_combination -(X - C Q.x) * h2y' - hQeq
      · change C (2 * Q.y) * 1 + 0 * (-Lpoly) =
          ((X + C (2 * Q.x)) * ((X - C Q.x) * 0 + 0 * (X - C Q.x)) + 0 * _) -
          ((-C Q.y) * 1 + 1 * (-C Q.y))
        simp only [map_mul, map_ofNat]; ring
    have hmul_mem : algebraMap K W.CoordinateRing (2 * Q.y) *
        EllipticCoordRing.toCoordRing a b ⟨-Lpoly, 1⟩ ∈ ptIdeal Q * ptIdeal Q := by
      have h1 := congrArg (EllipticCoordRing.toCoordRing a b) hid
      rw [map_mul (EllipticCoordRing.toCoordRing a b), AlgEquiv.commutes,
        map_sub (EllipticCoordRing.toCoordRing a b), map_mul (EllipticCoordRing.toCoordRing a b),
        map_mul (EllipticCoordRing.toCoordRing a b), map_mul (EllipticCoordRing.toCoordRing a b)] at h1
      rw [h1]
      exact (ptIdeal Q * ptIdeal Q).sub_mem
        ((ptIdeal Q * ptIdeal Q).mul_mem_left _ (Ideal.mul_mem_mul hdx_mem hdx_mem))
        (Ideal.mul_mem_mul hdy_mem hdy_mem)
    have hinv := (ptIdeal Q * ptIdeal Q).mul_mem_left (algebraMap K W.CoordinateRing (2 * Q.y)⁻¹) hmul_mem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2y, map_one, one_mul] at hinv
  -- Step 2: `(X - C Q.x)^2 ∣ f.fst + f.snd * Lpoly` using `H(X) - Lpoly^2 = (X - C Q.x)^2 * (X + C(2 Q.x - ℓ^2))`!
  let Ppoly : K[X] := f.fst + f.snd * Lpoly
  have hHL : EllipticCoordRing.H 1 a b - Lpoly ^ 2 =
      (X - C Q.x) ^ 2 * (X + C (2 * Q.x - ℓ ^ 2)) := by
    have hQeq : (C (Q.y ^ 2) : K[X]) = C (Q.x ^ 3 + a * Q.x + b) := congrArg C Q.eq_eq
    have h2y' : (C (2 * Q.y) * C ℓ : K[X]) = C (3 * Q.x ^ 2 + a) := by rw [← map_mul, h2y_ℓ]
    unfold EllipticCoordRing.H Lpoly
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, one_mul] at hQeq h2y' ⊢
    linear_combination -hQeq - (X - C Q.x) * h2y'
  have hprod_dvd : (X - C Q.x) ^ 2 ∣ Ppoly * (f.fst - f.snd * Lpoly) := by
    have hrew : Ppoly * (f.fst - f.snd * Lpoly) =
        EllipticCoordRing.normPoly f + (EllipticCoordRing.H 1 a b - Lpoly ^ 2) * f.snd ^ 2 := by
      dsimp only [Ppoly]; unfold EllipticCoordRing.normPoly; ring
    rw [hrew, hHL]
    exact dvd_add hdvd2 (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hother_ne : (f.fst - f.snd * Lpoly).eval Q.x ≠ 0 := by
    intro h0
    apply hfnQ
    change EllipticCoordRing.toCoordRing a b f ∈
      WeierstrassCurve.Affine.CoordinateRing.XYIdeal (shortWeierstrass a b).toAffine (neg Q).x (C (neg Q).y)
    rw [EllipticCoordRing.toCoordRing_mem_XYIdeal_iff (neg Q).ns.1, neg_x, neg_y]
    have hL_ev : Lpoly.eval Q.x = Q.y := by dsimp only [Lpoly]; simp
    simp only [eval_sub, eval_mul, hL_ev] at h0
    linear_combination h0
  have hcop : IsCoprime ((X - C Q.x) ^ 2) (f.fst - f.snd * Lpoly) := by
    refine IsCoprime.pow_left ?_
    exact (Polynomial.irreducible_X_sub_C Q.x).coprime_iff_not_dvd.mpr
      (fun hd => hother_ne (dvd_iff_isRoot.mp hd))
  have hP_dvd : (X - C Q.x) ^ 2 ∣ Ppoly := hcop.dvd_of_dvd_mul_right hprod_dvd
  -- Step 3: `f = ⟨Ppoly, 0⟩ + ⟨f.snd, 0⟩ * ⟨-Lpoly, 1⟩ ∈ ptIdeal Q * ptIdeal Q`!
  rcases hP_dvd with ⟨q, hq⟩
  have hf_eq : f = ⟨q, 0⟩ * (⟨X - C Q.x, 0⟩ * ⟨X - C Q.x, 0⟩) + ⟨f.snd, 0⟩ * ⟨-Lpoly, 1⟩ := by
    apply EllipticCoordRing.ext
    · change f.fst = (q * ((X - C Q.x) * (X - C Q.x) + EllipticCoordRing.H 1 a b * 0 * 0) + _) +
        (f.snd * (-Lpoly) + EllipticCoordRing.H 1 a b * 0 * 1)
      have hP : f.fst = Ppoly - f.snd * Lpoly := by dsimp only [Ppoly]; ring
      rw [hP, hq, sq]; ring
    · change f.snd = (q * ((X - C Q.x) * 0 + 0 * (X - C Q.x)) + 0 * _) + (f.snd * 1 + 0 * (-Lpoly))
      ring
  rw [hf_eq, map_add, map_mul, map_mul, map_mul, EllipticCoordRing.toCoordRing_X_sub_C]
  have hdx_mem : WeierstrassCurve.Affine.CoordinateRing.XClass W Q.x ∈ ptIdeal Q :=
    Ideal.subset_span (Set.mem_insert _ _)
  exact (ptIdeal Q * ptIdeal Q).add_mem
    ((ptIdeal Q * ptIdeal Q).mul_mem_left _ (Ideal.mul_mem_mul hdx_mem hdx_mem))
    ((ptIdeal Q * ptIdeal Q).mul_mem_left _ hY_sub_L)

/-- `[ADVANCE]` **Surjectivity / Elementary Prime-Ideal Factorization over Algebraically Closed `L`:**
For ANY algebraically closed field `L` (`2 ≠ 0`), ANY smooth `y² = x³ + a x + b` (`Δ ≠ 0`),
and ANY nonzero `f : EllipticCoordRing L 1 a b`, there EXISTS a multiset `D : Multiset (AffPt a b)`
with `Ideal.span {toCoordRing a b f} = divIdeal D`, `(normPoly f).degree = D.card`, and `divSum D = 0`! -/
theorem exists_divIdeal_eq_span {L : Type*} [Field L] [IsAlgClosed L] (h2 : (2 : L) ≠ 0)
    {a b : L} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (f : EllipticCoordRing L 1 a b) (hf : f ≠ 0) :
    ∃ D : Multiset (AffPt a b),
      Ideal.span ({EllipticCoordRing.toCoordRing a b f} : Set _) = divIdeal D ∧
      (EllipticCoordRing.normPoly f).degree = (D.card : ℕ) ∧
      divSum D = 0 := by
  let _ : IsDomain (EllipticCoordRing L 1 a b) := EllipticCoordRing.isDomain_of_ne_zero one_ne_zero
  let W := (shortWeierstrass a b).toAffine
  -- Helper: from any root `x₀` of `normPoly h`, construct `P : AffPt a b` with `P.x = x₀` and `toCoordRing h ∈ ptIdeal P`!
  have hex_pt_of_root : ∀ (h : EllipticCoordRing L 1 a b) (x₀ : L),
      (EllipticCoordRing.normPoly h).eval x₀ = 0 →
      ∃ P : AffPt a b, P.x = x₀ ∧ EllipticCoordRing.toCoordRing a b h ∈ ptIdeal P := by
    intro h x₀ hx₀
    -- Square root `y₀ ∈ L` of `x₀^3 + a*x₀ + b`:
    have hex_y : ∃ y₀ : L, y₀ ^ 2 = x₀ ^ 3 + a * x₀ + b := by
      have hdeg2 : (X ^ 2 - C (x₀ ^ 3 + a * x₀ + b) : L[X]).degree = (2 : ℕ) := by
        have hlt : (C (x₀ ^ 3 + a * x₀ + b) : L[X]).degree < (X ^ 2 : L[X]).degree := by
          rw [degree_X_pow]; exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
        rw [sub_eq_add_neg, degree_add_eq_left_of_degree_lt (by rwa [degree_neg]), degree_X_pow]
      obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root (X ^ 2 - C (x₀ ^ 3 + a * x₀ + b) : L[X])
        (by rw [hdeg2]; intro he; exact absurd (WithBot.coe_injective he) (by decide))
      rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy₀
      exact ⟨y₀, hy₀⟩
    obtain ⟨y₀, hy₀⟩ := hex_y
    have hprod0 : (h.fst.eval x₀ + y₀ * h.snd.eval x₀) * (h.fst.eval x₀ + (-y₀) * h.snd.eval x₀) = 0 := by
      unfold EllipticCoordRing.normPoly EllipticCoordRing.H at hx₀
      simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_C, eval_X, one_mul, ← hy₀] at hx₀
      linear_combination hx₀
    rcases mul_eq_zero.mp hprod0 with hpos | hneg
    · have hns : W.Nonsingular x₀ y₀ :=
        (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
          ((shortWeierstrass_equation_iff a b x₀ y₀).mpr hy₀)
      let P : AffPt a b := ⟨WeierstrassCurve.Affine.Point.some x₀ y₀ hns, WeierstrassCurve.Affine.Point.some_ne_zero _⟩
      refine ⟨P, rfl, (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff P.ns.1 h).mpr hpos⟩
    · have hy₀' : (-y₀) ^ 2 = x₀ ^ 3 + a * x₀ + b := by simpa [neg_sq] using hy₀
      have hns : W.Nonsingular x₀ (-y₀) :=
        (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
          ((shortWeierstrass_equation_iff a b x₀ (-y₀)).mpr hy₀')
      let P : AffPt a b := ⟨WeierstrassCurve.Affine.Point.some x₀ (-y₀) hns, WeierstrassCurve.Affine.Point.some_ne_zero _⟩
      refine ⟨P, rfl, (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff P.ns.1 h).mpr hneg⟩
  -- Core single-state strong induction on `n`:
  -- for every `Q : AffPt a b` and `h` with `degInf h = n + 1` and `toCoordRing h ∈ ptIdeal Q`,
  -- `∃ D` of card `n` with `span {toCoordRing h} = ptIdeal Q * divIdeal D`!
  have hind : ∀ n : ℕ, ∀ (Q : AffPt a b) (h : EllipticCoordRing L 1 a b),
      (EllipticCoordRing.normPoly h).degree = ((n + 1 : ℕ) : WithBot ℕ) →
      EllipticCoordRing.toCoordRing a b h ∈ ptIdeal Q →
      ∃ D : Multiset (AffPt a b), D.card = n ∧
        Ideal.span ({EllipticCoordRing.toCoordRing a b h} : Set _) = ptIdeal Q * divIdeal D := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro Q h hdeg hQ
      match n with
      | 0 =>
        exact absurd hdeg (EllipticCoordRing.degInf_ne_one one_ne_zero h)
      | 1 =>
        -- `degInf h = 2`: `h.snd = 0` and `h.fst = c * (X - C Q.x)`!
        have hsnd0 : h.snd = 0 := by
          by_contra hs
          rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero h] at hdeg
          have hle := le_max_right (if h.fst = 0 then ⊥ else ((2 * h.fst.natDegree : ℕ) : WithBot ℕ))
            (if h.snd = 0 then ⊥ else ((2 * h.snd.natDegree + 3 : ℕ) : WithBot ℕ))
          rw [hdeg, ite_eq_right (fun e => absurd e hs)] at hle
          have : 2 * h.snd.natDegree + 3 ≤ 2 := by exact_mod_cast hle
          omega
        have hfst_deg : h.fst.natDegree = 1 := by
          rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero h, ite_eq_left hsnd0, max_eq_left bot_le] at hdeg
          have hfst_ne : h.fst ≠ 0 := fun h0 => by rw [ite_eq_left h0] at hdeg; exact WithBot.bot_ne_coe hdeg
          rw [ite_eq_right (fun e => absurd e hfst_ne)] at hdeg
          have : 2 * h.fst.natDegree = 2 := WithBot.coe_injective hdeg
          omega
        have hev0 : h.fst.eval Q.x = 0 := by
          have := (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1 h).mp hQ
          rw [hsnd0, eval_zero, mul_zero, add_zero] at this; exact this
        rcases dvd_iff_isRoot.mpr hev0 with ⟨q, hq⟩
        have hq_ne : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hq; rw [hq, natDegree_zero] at hfst_deg; omega
        have hq_deg : q.natDegree = 0 := by
          have := congrArg natDegree hq
          rw [hfst_deg, natDegree_mul (X_sub_C_ne_zero Q.x) hq_ne, natDegree_X_sub_C] at this; omega
        have hq_eq : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
        have hq0_ne : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hq_eq, h0, map_zero])
        have hh_eq : h = algebraMap L _ (q.coeff 0) * ⟨X - C Q.x, 0⟩ := by
          apply EllipticCoordRing.ext
          · change h.fst = C (q.coeff 0) * (X - C Q.x) + EllipticCoordRing.H 1 a b * 0 * 0
            rw [hq]; conv_lhs => rw [hq_eq]
            ring
          · change h.snd = C (q.coeff 0) * 0 + 0 * (X - C Q.x); rw [hsnd0]; ring
        refine ⟨{neg Q}, by simp, ?_⟩
        rw [show ({neg Q} : Multiset (AffPt a b)) = neg Q ::ₘ 0 from rfl,
          divIdeal_cons, divIdeal_zero, Ideal.mul_top, mul_comm, ptIdeal_neg_mul Q,
          hh_eq, map_mul, AlgEquiv.commutes, EllipticCoordRing.toCoordRing_X_sub_C]
        change Ideal.span ({algebraMap L W.CoordinateRing (q.coeff 0) *
          WeierstrassCurve.Affine.CoordinateRing.XClass W Q.x} : Set _) =
          Ideal.span ({WeierstrassCurve.Affine.CoordinateRing.XClass W Q.x} : Set _)
        apply le_antisymm
        · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
          exact ⟨algebraMap L _ (q.coeff 0), mul_comm _ _⟩
        · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
          exact ⟨algebraMap L _ (q.coeff 0)⁻¹, by
            rw [mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq0_ne, map_one, one_mul]⟩
      | k + 2 =>
        -- `degInf h = k + 3 ≥ 3`, `h(Q) = 0`, so `(X - C Q.x) ∣ normPoly h` with quotient `r` of degree `k + 2 ≥ 2`!
        have hNh_ev : (EllipticCoordRing.normPoly h).eval Q.x = 0 := by
          have h1 := (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1 h).mp hQ
          unfold EllipticCoordRing.normPoly EllipticCoordRing.H
          simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_C, eval_X, one_mul, ← Q.eq_eq]
          linear_combination (h.fst.eval Q.x - Q.y * h.snd.eval Q.x) * h1
        rcases dvd_iff_isRoot.mpr hNh_ev with ⟨r, hr⟩
        have hNh_ne : EllipticCoordRing.normPoly h ≠ 0 := fun h0 => by
          rw [h0, degree_zero] at hdeg; exact WithBot.bot_ne_coe hdeg
        have hr_ne : r ≠ 0 := fun h0 => hNh_ne (by rw [hr, h0, mul_zero])
        have hr_deg : r.degree = ((k + 2 : ℕ) : WithBot ℕ) := by
          have hd := congrArg degree hr
          rw [hdeg, degree_mul, degree_X_sub_C, degree_eq_natDegree hr_ne] at hd
          have hnat : 1 + r.natDegree = k + 3 := WithBot.coe_injective hd.symm
          rw [degree_eq_natDegree hr_ne]
          exact congrArg (Nat.cast : ℕ → WithBot ℕ) (by omega)
        obtain ⟨x₁, hx₁⟩ := IsAlgClosed.exists_root r
          (by rw [hr_deg]; intro he; have : k + 2 = 0 := WithBot.coe_injective (he.trans WithBot.coe_zero.symm); omega)
        -- Helper for factoring via `(X - C x_R) * h = (Y - ℓ) * h'` when `toCoordRing h ∈ ptIdeal P * ptIdeal Q` and `P + Q ≠ 0`!
        have hstep_line : ∀ (P : AffPt a b), P.1 + Q.1 ≠ 0 →
            EllipticCoordRing.toCoordRing a b h ∈ ptIdeal P * ptIdeal Q →
            ∃ D : Multiset (AffPt a b), D.card = k + 2 ∧
              Ideal.span ({EllipticCoordRing.toCoordRing a b h} : Set _) = ptIdeal Q * divIdeal D := by
          intro P hPQ_ne hmemPQ
          let R : AffPt a b := ⟨P.1 + Q.1, hPQ_ne⟩
          have hxy : ¬ (P.x = Q.x ∧ P.y = W.negY Q.x Q.y) := by
            rintro ⟨hx, hy⟩; apply hPQ_ne
            rw [P.pt_eq_some, Q.pt_eq_some, WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy]
          set ℓ : L := W.slope P.x Q.x P.y Q.y
          have hR_eq : R.1 = WeierstrassCurve.Affine.Point.some (W.addX P.x Q.x ℓ) (W.addY P.x Q.x P.y ℓ)
              (WeierstrassCurve.Affine.nonsingular_add P.ns Q.ns hxy) := by
            dsimp only [R]; rw [P.pt_eq_some, Q.pt_eq_some, WeierstrassCurve.Affine.Point.add_some hxy]
          have hRx' : W.addX P.x Q.x ℓ = R.x := by dsimp only [AffPt.x]; rw [hR_eq]; rfl
          have hRy' : W.addY P.x Q.x P.y ℓ = R.y := by dsimp only [AffPt.y]; rw [hR_eq]; rfl
          have hrel : WeierstrassCurve.Affine.CoordinateRing.XIdeal W R.x * (ptIdeal P * ptIdeal Q) =
              WeierstrassCurve.Affine.CoordinateRing.YIdeal W (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) * ptIdeal R := by
            have h' := WeierstrassCurve.Affine.CoordinateRing.XYIdeal_mul_XYIdeal P.ns.1 Q.ns.1 hxy
            dsimp only [ptIdeal]; rwa [← hRx', ← hRy']
          have hxh_mem : WeierstrassCurve.Affine.CoordinateRing.XClass W R.x *
              EllipticCoordRing.toCoordRing a b h ∈
              WeierstrassCurve.Affine.CoordinateRing.YIdeal W (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) * ptIdeal R := by
            rw [← hrel]
            exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hmemPQ
          rcases mem_span_singleton_mul_iff.mp hxh_mem with ⟨z', hz'_mem, hz'_eq⟩
          let h' : EllipticCoordRing L 1 a b := (EllipticCoordRing.toCoordRing a b).symm z'
          have hh'_mem : EllipticCoordRing.toCoordRing a b h' ∈ ptIdeal R := by
            dsimp only [h']; rwa [AlgEquiv.apply_symm_apply]
          let fx : EllipticCoordRing L 1 a b := ⟨X - C R.x, 0⟩
          let fy : EllipticCoordRing L 1 a b := ⟨-(C ℓ * X + C (P.y - ℓ * P.x)), 1⟩
          have hmul_eq : fx * h = fy * h' := by
            apply (EllipticCoordRing.toCoordRing a b).injective
            rw [map_mul, map_mul, EllipticCoordRing.toCoordRing_X_sub_C]
            have hfy : EllipticCoordRing.toCoordRing a b fy =
                WeierstrassCurve.Affine.CoordinateRing.YClass W (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) := by
              dsimp only [fy]; rw [← linePolynomial_eq_C_mul_X_add, EllipticCoordRing.toCoordRing_Y_sub_line]
            rw [hfy]
            dsimp only [h']; rw [AlgEquiv.apply_symm_apply]; exact hz'_eq
          have hfx_deg : (EllipticCoordRing.normPoly fx).degree = (2 : ℕ) := by
            rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
            have hne : (X - C R.x : L[X]) ≠ 0 := X_sub_C_ne_zero R.x
            simp only [fx, hne, ↓reduceIte, natDegree_X_sub_C, bot_le, max_eq_left]
          have hfy_deg : (EllipticCoordRing.normPoly fy).degree = (3 : ℕ) := by
            rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
            have h1 : (1 : L[X]) ≠ 0 := one_ne_zero
            have hfst : (if (-(C ℓ * X + C (P.y - ℓ * P.x)) : L[X]) = 0 then ⊥
                else ((2 * (-(C ℓ * X + C (P.y - ℓ * P.x)) : L[X]).natDegree : ℕ) : WithBot ℕ)) ≤ (2 : ℕ) := by
              by_cases h0 : (-(C ℓ * X + C (P.y - ℓ * P.x)) : L[X]) = 0
              · rw [ite_eq_left h0]; exact bot_le
              · rw [ite_eq_right (fun e => absurd e h0)]
                have hdeg' : (-(C ℓ * X + C (P.y - ℓ * P.x)) : L[X]).natDegree ≤ 1 := by
                  rw [natDegree_neg]
                  exact (natDegree_add_le _ _).trans
                    (max_le ((natDegree_C_mul_le ℓ X).trans natDegree_X_le) (by rw [natDegree_C]; exact zero_le_one))
                exact_mod_cast (by omega : 2 * (-(C ℓ * X + C (P.y - ℓ * P.x)) : L[X]).natDegree ≤ 2)
            change max (if (-(C ℓ * X + C (P.y - ℓ * P.x)) : L[X]) = 0 then ⊥
                else ((2 * (-(C ℓ * X + C (P.y - ℓ * P.x)) : L[X]).natDegree : ℕ) : WithBot ℕ))
              (if (1 : L[X]) = 0 then ⊥ else ((2 * (1 : L[X]).natDegree + 3 : ℕ) : WithBot ℕ)) = (3 : ℕ)
            rw [ite_eq_right (fun e => absurd e h1), natDegree_one, mul_zero, zero_add]
            exact max_eq_right (hfst.trans (WithBot.coe_le_coe.mpr (by decide)))
          have hh'_deg : (EllipticCoordRing.normPoly h').degree = ((k + 1 + 1 : ℕ) : WithBot ℕ) := by
            have hd := congrArg (fun u => (EllipticCoordRing.normPoly u).degree) hmul_eq
            rw [EllipticCoordRing.normPoly_mul, degree_mul, hfx_deg, hdeg,
              EllipticCoordRing.normPoly_mul, degree_mul, hfy_deg] at hd
            cases h'd : (EllipticCoordRing.normPoly h').degree with
            | bot => rw [h'd, WithBot.add_bot] at hd; exact absurd hd WithBot.coe_ne_bot
            | coe d' =>
              rw [h'd] at hd
              have hnat : 2 + (k + 2 + 1) = 3 + d' := WithBot.coe_injective hd
              exact congrArg (Nat.cast : ℕ → WithBot ℕ) (by omega)
          obtain ⟨D', hD'_card, hD'_sp⟩ := ih (k + 1) (by omega) R h' hh'_deg hh'_mem
          refine ⟨P ::ₘ D', by rw [Multiset.card_cons, hD'_card], ?_⟩
          have hmul_sp : WeierstrassCurve.Affine.CoordinateRing.XIdeal W R.x *
              Ideal.span ({EllipticCoordRing.toCoordRing a b h} : Set _) =
              WeierstrassCurve.Affine.CoordinateRing.XIdeal W R.x * (ptIdeal Q * divIdeal (P ::ₘ D')) := by
            calc WeierstrassCurve.Affine.CoordinateRing.XIdeal W R.x *
                  Ideal.span ({EllipticCoordRing.toCoordRing a b h} : Set _)
                = Ideal.span ({EllipticCoordRing.toCoordRing a b (fx * h)} : Set _) := by
                  rw [map_mul, EllipticCoordRing.toCoordRing_X_sub_C, ← Ideal.span_singleton_mul_span_singleton]; rfl
              _ = Ideal.span ({EllipticCoordRing.toCoordRing a b (fy * h')} : Set _) := by rw [hmul_eq]
              _ = WeierstrassCurve.Affine.CoordinateRing.YIdeal W (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) *
                  Ideal.span ({EllipticCoordRing.toCoordRing a b h'} : Set _) := by
                  rw [map_mul, ← Ideal.span_singleton_mul_span_singleton]
                  have hfy : EllipticCoordRing.toCoordRing a b fy =
                      WeierstrassCurve.Affine.CoordinateRing.YClass W (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) := by
                    dsimp only [fy]; rw [← linePolynomial_eq_C_mul_X_add, EllipticCoordRing.toCoordRing_Y_sub_line]
                  rw [hfy]; rfl
              _ = WeierstrassCurve.Affine.CoordinateRing.YIdeal W (WeierstrassCurve.Affine.linePolynomial P.x P.y ℓ) *
                  (ptIdeal R * divIdeal D') := by rw [hD'_sp]
              _ = (WeierstrassCurve.Affine.CoordinateRing.XIdeal W R.x * (ptIdeal P * ptIdeal Q)) * divIdeal D' := by
                  rw [← mul_assoc, ← hrel]
              _ = _ := by rw [divIdeal_cons]; ring
          exact ideal_cancel_span_singleton (WeierstrassCurve.Affine.CoordinateRing.XClass_ne_zero R.x) hmul_sp
        -- Helper for dividing out `(X - C Q.x)` when `(X - C Q.x) ∣ h.fst` and `(X - C Q.x) ∣ h.snd`!
        have hstep_divX : (X - C Q.x ∣ h.fst) → (X - C Q.x ∣ h.snd) →
            ∃ D : Multiset (AffPt a b), D.card = k + 2 ∧
              Ideal.span ({EllipticCoordRing.toCoordRing a b h} : Set _) = ptIdeal Q * divIdeal D := by
          rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
          let h' : EllipticCoordRing L 1 a b := ⟨q₁, q₂⟩
          let fx : EllipticCoordRing L 1 a b := ⟨X - C Q.x, 0⟩
          have hh_eq : h = fx * h' := by
            apply EllipticCoordRing.ext
            · change h.fst = (X - C Q.x) * q₁ + EllipticCoordRing.H 1 a b * 0 * q₂; rw [hq₁]; ring
            · change h.snd = (X - C Q.x) * q₂ + 0 * q₁; rw [hq₂]; ring
          have hfx_deg : (EllipticCoordRing.normPoly fx).degree = (2 : ℕ) := by
            rw [EllipticCoordRing.normPoly_degree_eq_max one_ne_zero]
            have hne : (X - C Q.x : L[X]) ≠ 0 := X_sub_C_ne_zero Q.x
            simp only [fx, hne, ↓reduceIte, natDegree_X_sub_C, bot_le, max_eq_left]
          have hh'_deg : (EllipticCoordRing.normPoly h').degree = ((k + 1 : ℕ) : WithBot ℕ) := by
            have hd := congrArg (fun u => (EllipticCoordRing.normPoly u).degree) hh_eq
            rw [hdeg, EllipticCoordRing.normPoly_mul, degree_mul, hfx_deg] at hd
            cases h'd : (EllipticCoordRing.normPoly h').degree with
            | bot => rw [h'd, WithBot.add_bot] at hd; exact absurd hd WithBot.coe_ne_bot
            | coe d' =>
              rw [h'd] at hd
              have hnat : k + 2 + 1 = 2 + d' := WithBot.coe_injective hd
              exact congrArg (Nat.cast : ℕ → WithBot ℕ) (by omega)
          have hk_pos : 1 ≤ k := by
            by_contra hk0
            have hk' : k = 0 := by omega
            rw [hk'] at hh'_deg
            exact EllipticCoordRing.degInf_ne_one one_ne_zero h' hh'_deg
          obtain ⟨x', hx'⟩ := IsAlgClosed.exists_root (EllipticCoordRing.normPoly h')
            (by rw [hh'_deg]; intro he; have : k + 1 = 0 := WithBot.coe_injective (he.trans WithBot.coe_zero.symm); omega)
          obtain ⟨P', _, hP'_mem⟩ := hex_pt_of_root h' x' hx'
          obtain ⟨D', hD'_card, hD'_sp⟩ := ih k (by omega) P' h' hh'_deg hP'_mem
          refine ⟨neg Q ::ₘ P' ::ₘ D', by simp [hD'_card], ?_⟩
          rw [hh_eq, map_mul, ← Ideal.span_singleton_mul_span_singleton,
            EllipticCoordRing.toCoordRing_X_sub_C, hD'_sp]
          change WeierstrassCurve.Affine.CoordinateRing.XIdeal W Q.x * (ptIdeal P' * divIdeal D') = _
          rw [← ptIdeal_neg_mul Q, divIdeal_cons, divIdeal_cons]; ring
        -- Split on `x₁ ≠ Q.x` vs `x₁ = Q.x`:
        by_cases hx1 : x₁ = Q.x
        · subst x₁
          -- `(X - C Q.x)^2 ∣ normPoly h`!
          have hdvd2 : (X - C Q.x) ^ 2 ∣ EllipticCoordRing.normPoly h := by
            rcases dvd_iff_isRoot.mpr hx₁ with ⟨s, hs⟩
            exact ⟨s, by rw [hr, hs, sq]; ring⟩
          by_cases hQy : Q.y = 0
          · -- 2-torsion point `(Q.x, 0)`: smoothness `3 Q.x^2 + a ≠ 0` forces `(X - C Q.x) ∣ h.fst` and `∣ h.snd`!
            have hf0 : h.fst.eval Q.x = 0 := by
              have := (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1 h).mp hQ
              rw [hQy, zero_mul, add_zero] at this; exact this
            have hdvd_f : X - C Q.x ∣ h.fst := dvd_iff_isRoot.mpr hf0
            have hdvd_f2 : (X - C Q.x) ^ 2 ∣ h.fst ^ 2 := pow_dvd_pow_of_dvd hdvd_f 2
            have hdvd_Hg2 : (X - C Q.x) ^ 2 ∣ EllipticCoordRing.H 1 a b * h.snd ^ 2 := by
              have hrew : EllipticCoordRing.H 1 a b * h.snd ^ 2 = h.fst ^ 2 - EllipticCoordRing.normPoly h := by
                unfold EllipticCoordRing.normPoly; ring
              rw [hrew]; exact dvd_sub hdvd_f2 hdvd2
            have hH0 : Q.x ^ 3 + a * Q.x + b = 0 := by have := Q.eq_eq; rw [hQy] at this; linear_combination -this
            have hH_decomp : EllipticCoordRing.H 1 a b =
                (X - C Q.x) * (X ^ 2 + C Q.x * X + C (Q.x ^ 2 + a)) := by
              unfold EllipticCoordRing.H
              have hC0 : C (Q.x ^ 3 + a * Q.x + b) = (0 : L[X]) := by rw [hH0, map_zero]
              simp only [map_add, map_mul, map_pow, map_one, one_mul] at hC0 ⊢
              linear_combination hC0
            have hquad_ne : (X ^ 2 + C Q.x * X + C (Q.x ^ 2 + a)).eval Q.x ≠ 0 := by
              have hderiv := smooth_cubic_deriv_ne_zero hΔ hH0
              simp only [eval_add, eval_pow, eval_mul, eval_C, eval_X]
              convert hderiv using 1; ring
            have hdvd_g2 : X - C Q.x ∣ h.snd ^ 2 := by
              rw [hH_decomp, sq, mul_assoc] at hdvd_Hg2
              rcases hdvd_Hg2 with ⟨t, ht⟩
              have ht' : (X ^ 2 + C Q.x * X + C (Q.x ^ 2 + a)) * h.snd ^ 2 = (X - C Q.x) * t :=
                mul_left_cancel₀ (X_sub_C_ne_zero Q.x) (by linear_combination ht)
              have hev := congrArg (eval Q.x) ht'
              simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at hev
              have hg0 : (h.snd ^ 2).eval Q.x = 0 := (mul_eq_zero.mp hev).resolve_left hquad_ne
              exact dvd_iff_isRoot.mpr hg0
            have hdvd_g : X - C Q.x ∣ h.snd := by
              have hg0 : h.snd.eval Q.x = 0 := by
                have := dvd_iff_isRoot.mp hdvd_g2; rw [IsRoot, eval_pow] at this; exact eq_zero_of_pow_eq_zero this
              exact dvd_iff_isRoot.mpr hg0
            exact hstep_divX hdvd_f hdvd_g
          · -- `Q.y ≠ 0`: split on whether `h(-Q) = 0` or `h(-Q) ≠ 0`!
            by_cases hfnQ : EllipticCoordRing.toCoordRing a b h ∈ ptIdeal (neg Q)
            · have h1 := (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1 h).mp hQ
              have h2' := (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff (neg Q).ns.1 h).mp hfnQ
              rw [neg_x, neg_y] at h2'
              have hf0 : h.fst.eval Q.x = 0 :=
                (mul_eq_zero.mp (by linear_combination h1 + h2' : (2 : L) * h.fst.eval Q.x = 0)).resolve_left h2
              have hg0 : h.snd.eval Q.x = 0 :=
                (mul_eq_zero.mp (by linear_combination h1 - hf0 : Q.y * h.snd.eval Q.x = 0)).resolve_left hQy
              exact hstep_divX (dvd_iff_isRoot.mpr hf0) (dvd_iff_isRoot.mpr hg0)
            · -- `Q.y ≠ 0`, `h(Q) = 0`, `h(-Q) ≠ 0`, `(X - C Q.x)^2 ∣ normPoly h` ⇒ `h ∈ ptIdeal Q * ptIdeal Q`!
              have hmemQQ : EllipticCoordRing.toCoordRing a b h ∈ ptIdeal Q * ptIdeal Q :=
                mem_ptIdeal_sq_of_sq_dvd_normPoly h2 hQy hfnQ hdvd2
              have hQQ_ne : Q.1 + Q.1 ≠ 0 := by
                rw [Q.pt_eq_some]
                have hne_neg : Q.y ≠ W.negY Q.x Q.y := by
                  rw [shortWeierstrass_negY]; intro he; exact (mul_eq_zero.mp (by linear_combination he : (2 : L) * Q.y = 0)).elim h2 hQy
                rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hne_neg]
                exact WeierstrassCurve.Affine.Point.some_ne_zero _
              exact hstep_line Q hQQ_ne hmemQQ
        · -- `x₁ ≠ Q.x`: pick `P` with `P.x = x₁`, `h(P) = 0`, `P + Q ≠ 0`, comaximal `ptIdeal P` & `ptIdeal Q`!
          have hNh_x1 : (EllipticCoordRing.normPoly h).eval x₁ = 0 := by
            rw [hr, eval_mul, hx₁, mul_zero]
          obtain ⟨P, hPx, hP_mem⟩ := hex_pt_of_root h x₁ hNh_x1
          have hPQ_ne : P.1 + Q.1 ≠ 0 := by
            rw [P.pt_eq_some, Q.pt_eq_some]
            have hx_ne : P.x ≠ Q.x := by rw [hPx]; exact hx1
            rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne]
            exact WeierstrassCurve.Affine.Point.some_ne_zero _
          have hcop : IsCoprime (ptIdeal P) (ptIdeal Q) := by
            rw [Ideal.isCoprime_iff_exists]
            have hne : Q.x - P.x ≠ 0 := sub_ne_zero.mpr (by rw [hPx]; exact Ne.symm hx1)
            let c : W.CoordinateRing := algebraMap L W.CoordinateRing (Q.x - P.x)⁻¹
            refine ⟨c * WeierstrassCurve.Affine.CoordinateRing.XClass W P.x,
              (ptIdeal P).mul_mem_left c (Ideal.subset_span (Set.mem_insert _ _)),
              -(c * WeierstrassCurve.Affine.CoordinateRing.XClass W Q.x),
              (ptIdeal Q).neg_mem ((ptIdeal Q).mul_mem_left c (Ideal.subset_span (Set.mem_insert _ _))), ?_⟩
            rw [← EllipticCoordRing.toCoordRing_X_sub_C, ← EllipticCoordRing.toCoordRing_X_sub_C]
            have hsub : EllipticCoordRing.toCoordRing a b ⟨X - C P.x, 0⟩ -
                EllipticCoordRing.toCoordRing a b ⟨X - C Q.x, 0⟩ =
                algebraMap L W.CoordinateRing (Q.x - P.x) := by
              rw [← map_sub, ← AlgEquiv.commutes (EllipticCoordRing.toCoordRing a b)]
              congr 1; apply EllipticCoordRing.ext
              · change (X - C P.x) - (X - C Q.x) = C (Q.x - P.x); rw [map_sub]; ring
              · change (0 : L[X]) - 0 = 0; ring
            calc c * EllipticCoordRing.toCoordRing a b ⟨X - C P.x, 0⟩ +
                  -(c * EllipticCoordRing.toCoordRing a b ⟨X - C Q.x, 0⟩)
                = c * (EllipticCoordRing.toCoordRing a b ⟨X - C P.x, 0⟩ -
                    EllipticCoordRing.toCoordRing a b ⟨X - C Q.x, 0⟩) := by ring
              _ = algebraMap L W.CoordinateRing ((Q.x - P.x)⁻¹ * (Q.x - P.x)) := by rw [hsub, map_mul]
              _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
          have hmemPQ : EllipticCoordRing.toCoordRing a b h ∈ ptIdeal P * ptIdeal Q := by
            rw [Ideal.mul_eq_inf_of_isCoprime hcop]; exact ⟨hP_mem, hQ⟩
          exact hstep_line P hPQ_ne hmemPQ
  -- Finish for arbitrary nonzero `f`:
  have hNf_ne : EllipticCoordRing.normPoly f ≠ 0 := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero f).mp hf
  set d := (EllipticCoordRing.normPoly f).natDegree
  have hdeg : (EllipticCoordRing.normPoly f).degree = (d : ℕ) := degree_eq_natDegree hNf_ne
  by_cases hd0 : d = 0
  · refine ⟨0, ?_, by simpa [hd0] using hdeg, divSum_zero⟩
    set c0 : L := EllipticCoordRing.coeffE f 0
    have hlc : c0 ≠ 0 := EllipticCoordRing.leadCoeffE_ne_zero (hd0 ▸ hdeg)
    have hf_eq : f = algebraMap L _ c0 := by
      have hsum := EllipticCoordRing.eq_sum_coeffE_of_degInf_le (u := f) (M := 0) (hd0 ▸ hdeg).le
      have hset : (Finset.range 1).erase 1 = {0} := by decide
      rw [hset, Finset.sum_singleton, EllipticCoordRing.eBasis_zero, Algebra.smul_def, mul_one] at hsum
      exact hsum
    rw [divIdeal_zero, hf_eq, AlgEquiv.commutes, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    exact ⟨algebraMap L _ c0⁻¹, by rw [← map_mul, mul_inv_cancel₀ hlc, map_one]⟩
  · have hd_pos : 1 ≤ d := by omega
    obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root (EllipticCoordRing.normPoly f)
      (by rw [hdeg]; intro he; exact absurd (WithBot.coe_injective he) (by omega))
    obtain ⟨P, _, hP_mem⟩ := hex_pt_of_root f x₀ hx₀
    have hd_succ : (EllipticCoordRing.normPoly f).degree = ((d - 1 + 1 : ℕ) : WithBot ℕ) := by
      rw [hdeg, Nat.sub_add_cancel hd_pos]
    obtain ⟨D', hD'_card, hD'_sp⟩ := hind (d - 1) P f hd_succ hP_mem
    let D : Multiset (AffPt a b) := P ::ₘ D'
    have hD_sp : Ideal.span ({EllipticCoordRing.toCoordRing a b f} : Set _) = divIdeal D := by
      dsimp only [D]; rw [divIdeal_cons, hD'_sp]
    have hD_card : D.card = d := by dsimp only [D]; rw [Multiset.card_cons, hD'_card]; omega
    -- Deduce `divSum D = 0` from `Point.toClass_eq_zero`!
    have hD_sum : divSum D = 0 := by
      rw [← WeierstrassCurve.Affine.Point.toClass_eq_zero]
      have hfrac : ∀ S : Multiset (AffPt a b),
          ∃ I : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ,
            (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) = (divIdeal S : Ideal W.CoordinateRing) ∧
            ClassGroup.mk W.FunctionField I = (WeierstrassCurve.Affine.Point.toClass (divSum S)).toMul := by
        intro S
        induction S using Multiset.induction with
        | empty => exact ⟨1, by simp [divIdeal_zero], by simp [divSum_zero]⟩
        | cons Q T ih =>
          obtain ⟨IT, hIT_eq, hIT_cls⟩ := ih
          refine ⟨WeierstrassCurve.Affine.CoordinateRing.XYIdeal' Q.ns * IT, ?_, ?_⟩
          · rw [Units.val_mul, hIT_eq, WeierstrassCurve.Affine.CoordinateRing.XYIdeal'_eq,
              ← FractionalIdeal.coeIdeal_mul, divIdeal_cons]; rfl
          · rw [map_mul, hIT_cls, divSum_cons, map_add, toMul_add]
            congr 1; rw [Q.pt_eq_some, WeierstrassCurve.Affine.Point.toClass_some]; rfl
      obtain ⟨ID, hID_eq, hID_cls⟩ := hfrac D
      have hmk1 : ClassGroup.mk W.FunctionField ID = 1 :=
        (ClassGroup.mk_eq_one_of_coe_ideal hID_eq).mpr
          ⟨EllipticCoordRing.toCoordRing a b f,
            fun h0 => hf ((EllipticCoordRing.toCoordRing a b).injective (by rwa [map_zero])), hD_sp.symm⟩
      exact Additive.toMul.injective (by rw [← hID_cls, hmk1, toMul_zero])
    exact ⟨D, hD_sp, hD_card ▸ hdeg, hD_sum⟩

end AffPt


end Section4IdealFactorizationAndBijection

end BeyondDegUnaryEC.EllipticWeil
