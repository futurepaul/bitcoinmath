module

public import B2FourNFloor.FiniteFieldAlgebra
public import B2FourNFloor.FourNMinus8d
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.NormNum.Prime

/-!
# Computable Bit-Vector `4N - O(N^{4/5})` Affine Disperser Variant (`B2FourNFloor.ExplicitBSK`)
-/

@[expose] public section

set_option maxRecDepth 32768

namespace B2FourNFloor

open scoped BigOperators

/-! ## Section 4: Lower-Triangular Decomposition, Explicit `4N - O(N^{4/5})` Full-`B_2` Theorem, Concrete Milestones, & Computable Polynomial-Mod-`p` Evaluator -/

section ExplicitBSKDisperser

/-- Sum of `bskWeight r i` over all `i : Fin r` equals `r * (r + 1) / 2`. -/
lemma sum_bskWeight (r : ℕ) :
    ∑ i : Fin r, bskWeight r i = r * (r + 1) / 2 := by
  have h2 : 2 * ∑ i : Fin r, bskWeight r i = r * (r + 1) := by
    induction r with
    | zero => simp
    | succ k ih =>
        rw [Fin.sum_univ_succ]
        have hstep : ∀ i : Fin k, bskWeight (k + 1) i.succ = bskWeight k i := by
          intro i; unfold bskWeight; simp
        simp_rw [hstep]
        have h0 : bskWeight (k + 1) 0 = k + 1 := by unfold bskWeight; simp
        rw [h0, mul_add, ih]
        ring
  omega

/-- Sum of `r - 1 - q` for `q = 0..m-1` (`m ≤ r`) satisfies `2 * sum = m * (2 * r - 1 - m)`. -/
lemma two_mul_sum_top_weights (r m : ℕ) (hm : m ≤ r) :
    2 * ∑ q : Fin m, (r - 1 - q.val) = m * (2 * r - 1 - m) := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have h1 : k + 1 ≤ r := hm
      have h4 : k * (2 * r - 1 - k) + 2 * (r - 1 - k) = (k + 1) * (2 * r - 1 - (k + 1)) := by
        zify [h1, (show k ≤ 2 * r - 1 by omega), (show k + 1 ≤ 2 * r - 1 by omega),
          (show k ≤ r - 1 by omega), (show 1 ≤ r by omega), (show 1 ≤ 2 * r by omega)]
        ring
      exact h4

/-- **Tight Dimension Pigeonhole Lemma (`exists_good_subset_of_bskDimTight`):**
If `d : Fin r → ℕ` satisfies `∀ i, d i ≤ n` and `bskDimTight n r t ≤ ∑ i, d i`
(with `1 ≤ t ≤ r ≤ n` and `2 ≤ n`), then there exists a `t`-subset `S ⊆ Fin r` such that
`∀ i ∈ S, bskWeight r i ≤ d i` AND `n ≤ (∑ i ∈ S, (d i - bskWeight r i)) + 1`! -/
theorem exists_good_subset_of_bskDimTight {n r t : ℕ}
    (ht : 1 ≤ t) (htr : t ≤ r) (_hrn : r ≤ n) (hn2 : 2 ≤ n)
    (d : Fin r → ℕ) (hd : ∀ i : Fin r, d i ≤ n)
    (hsum : bskDimTight n r t ≤ ∑ i : Fin r, d i) :
    ∃ S : Finset (Fin r), S.card = t ∧
      (∀ i ∈ S, bskWeight r i ≤ d i) ∧
      n ≤ (∑ i ∈ S, (d i - bskWeight r i)) + 1 := by
  classical
  let B : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => bskWeight r i ≤ d i)
  by_cases hBcard : B.card < t
  · -- Case 1: B.card ≤ t - 1 => ∑ d_i ≤ (t - 1) * n + (r - t + 1) * (r + t - 2) / 2 < bskDimTight!
    exfalso
    have hB_le : B.card ≤ t - 1 := by omega
    -- Pad B up to a superset B' of cardinality exactly t - 1
    have hpad : ∃ B' : Finset (Fin r), B ⊆ B' ∧ B'.card = t - 1 := by
      have hrem : t - 1 - B.card ≤ (Finset.univ \ B).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hrem
      refine ⟨B ∪ E, Finset.subset_union_left, ?_⟩
      have hdisj : Disjoint B E :=
        Finset.disjoint_of_subset_right hEsub disjoint_sdiff_self_right
      rw [Finset.card_union_of_disjoint hdisj, hEcard]
      omega
    obtain ⟨B', hBB', hB'card⟩ := hpad
    let C : Finset (Fin r) := Finset.univ \ B'
    have hCcard : C.card = r - t + 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hB'card]
      omega
    have hsplit : ∑ i : Fin r, d i = (∑ i ∈ B', d i) + ∑ i ∈ C, d i := by
      have hdisj : Disjoint B' C := disjoint_sdiff_self_right
      have hunion : B' ∪ C = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ B')
      rw [← Finset.sum_union hdisj, hunion]
    have hsumB' : ∑ i ∈ B', d i ≤ (t - 1) * n := by
      calc ∑ i ∈ B', d i ≤ ∑ _i ∈ B', n := Finset.sum_le_sum fun i _ => hd i
        _ = B'.card * n := by simp
        _ = (t - 1) * n := by rw [hB'card]
    have hsumC : ∑ i ∈ C, d i ≤ (r - t + 1) * (r + t - 2) / 2 := by
      let cEmb : Fin (r - t + 1) ↪o Fin r := C.orderEmbOfFin hCcard
      have hc_range : (Finset.univ : Finset (Fin (r - t + 1))).image cEmb = C := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        have hr : Set.range cEmb = (C : Set (Fin r)) := Finset.range_orderEmbOfFin C hCcard
        simpa [Set.mem_range] using Set.ext_iff.mp hr x
      have hstrict : ∀ q : Fin (r - t + 1), q.val ≤ (cEmb q).val := by
        intro q
        induction hq : q.val generalizing q with
        | zero => omega
        | succ k ih =>
            have hklt : k < r - t + 1 := by omega
            let q' : Fin (r - t + 1) := ⟨k, hklt⟩
            have hq'val : q'.val = k := rfl
            have hlt : q' < q := by show q'.val < q.val; omega
            have he_lt : (cEmb q').val < (cEmb q).val := cEmb.strictMono hlt
            have hk_le : k ≤ (cEmb q').val := ih q' rfl
            omega
      have hstep1 : ∑ i ∈ C, d i ≤ ∑ i ∈ C, (r - 1 - i.val) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hnotB' : i ∉ B' := (Finset.mem_sdiff.mp hi).2
        have hnotB : i ∉ B := fun h => hnotB' (hBB' h)
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotB
        unfold bskWeight at hnotB
        omega
      have hstep2 : ∑ i ∈ C, (r - 1 - i.val) ≤ ∑ q : Fin (r - t + 1), (r - 1 - q.val) := by
        rw [← hc_range, Finset.sum_image (fun a _ b _ h => cEmb.injective h)]
        refine Finset.sum_le_sum fun q _ => ?_
        have := hstrict q
        omega
      have h2 := two_mul_sum_top_weights r (r - t + 1) (by omega)
      have hmatch : 2 * r - 1 - (r - t + 1) = r + t - 2 := by omega
      rw [hmatch] at h2
      omega
    have hlt : (t - 1) * n + (r - t + 1) * (r + t - 2) / 2 < bskDimTight n r t := by
      unfold bskDimTight
      have := le_max_left ((t - 1) * n + (r - t + 1) * (r + t - 2) / 2)
        (r * (r + 1) / 2 + (n - 2) + (r - t) * ((n - 2) / t))
      omega
    omega
  · -- Case 2: t ≤ B.card => pick t-subset S ⊆ B maximizing ∑_{i ∈ S} (d i - bskWeight r i)!
    have hBge : t ≤ B.card := by omega
    let ex : Fin r → ℕ := fun i => d i - bskWeight r i
    let P : Finset (Finset (Fin r)) := B.powersetCard t
    have hPne : P.Nonempty := by
      obtain ⟨S0, hS0sub, hS0card⟩ := Finset.exists_subset_card_eq hBge
      exact ⟨S0, Finset.mem_powersetCard.mpr ⟨hS0sub, hS0card⟩⟩
    obtain ⟨S, hSP, hSmax⟩ := Finset.exists_max_image P (fun T => ∑ i ∈ T, ex i) hPne
    have hSB : S ⊆ B := (Finset.mem_powersetCard.mp hSP).1
    have hScard : S.card = t := (Finset.mem_powersetCard.mp hSP).2
    have hSgood : ∀ i ∈ S, bskWeight r i ≤ d i := fun i hi => (Finset.mem_filter.mp (hSB hi)).2
    refine ⟨S, hScard, hSgood, ?_⟩
    by_contra hlt_n
    push Not at hlt_n
    have hSex_le : ∑ i ∈ S, ex i ≤ n - 2 := by dsimp only [ex] at *; omega
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨imin, himinS, himin_le⟩ := Finset.exists_min_image S ex hSne
    -- Every j ∉ S satisfies ex j ≤ ex imin!
    have hex_out : ∀ j : Fin r, j ∉ S → ex j ≤ ex imin := by
      intro j hjS
      by_cases hjB : j ∈ B
      · -- Swapping imin out of S and j in gives T ∈ P with sum ≤ sum S!
        let T : Finset (Fin r) := insert j (S.erase imin)
        have hj_not_er : j ∉ S.erase imin := fun h => hjS (Finset.mem_of_mem_erase h)
        have hTP : T ∈ P := by
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hjB
            · exact hSB (Finset.mem_of_mem_erase hx')
          · rw [Finset.card_insert_of_notMem hj_not_er, Finset.card_erase_of_mem himinS, hScard]
            omega
        have hmax := hSmax T hTP
        have hsumT : ∑ i ∈ T, ex i = ex j + ∑ i ∈ S.erase imin, ex i :=
          Finset.sum_insert hj_not_er
        have hsumS : ∑ i ∈ S, ex i = ex imin + ∑ i ∈ S.erase imin, ex i :=
          (Finset.add_sum_erase S ex himinS).symm
        omega
      · -- j ∉ B means d j < bskWeight r j, so ex j = 0 ≤ ex imin!
        have hjlt : d j < bskWeight r j := by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjB; exact hjB
        have : ex j = 0 := Nat.sub_eq_zero_of_le (le_of_lt hjlt)
        omega
    -- Bound ex imin ≤ (n - 2) / t via t * ex imin ≤ ∑_{i ∈ S} ex i ≤ n - 2
    have hmul_min : t * ex imin ≤ n - 2 := by
      calc t * ex imin = S.card * ex imin := by rw [hScard]
        _ = ∑ _i ∈ S, ex imin := by simp
        _ ≤ ∑ i ∈ S, ex i := Finset.sum_le_sum fun i hi => himin_le i hi
        _ ≤ n - 2 := hSex_le
    have hmin_div : ex imin ≤ (n - 2) / t := (Nat.le_div_iff_mul_le ht).mpr (by rw [mul_comm]; exact hmul_min)
    -- Bound ∑ i, d i ≤ ∑ i, bskWeight r i + ∑ i ∈ S, ex i + ∑ j ∈ univ \ S, ex j
    have hd_le_w_ex : ∀ i : Fin r, d i ≤ bskWeight r i + ex i := fun i => by
      dsimp only [ex]; omega
    have htotal : ∑ i : Fin r, d i ≤
        r * (r + 1) / 2 + (n - 2) + (r - t) * ((n - 2) / t) := by
      have h1 : ∑ i : Fin r, d i ≤ (∑ i : Fin r, bskWeight r i) + ∑ i : Fin r, ex i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => hd_le_w_ex i
      have hsplit_ex : ∑ i : Fin r, ex i = (∑ i ∈ S, ex i) + ∑ j ∈ Finset.univ \ S, ex j := by
        rw [← Finset.sum_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      have hout_sum : ∑ j ∈ Finset.univ \ S, ex j ≤ (r - t) * ((n - 2) / t) := by
        calc ∑ j ∈ Finset.univ \ S, ex j
            ≤ ∑ _j ∈ Finset.univ \ S, ((n - 2) / t) :=
              Finset.sum_le_sum fun j hj => le_trans (hex_out j (Finset.mem_sdiff.mp hj).2) hmin_div
          _ = (Finset.univ \ S).card * ((n - 2) / t) := by simp
          _ = (r - t) * ((n - 2) / t) := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
      rw [sum_bskWeight] at h1
      omega
    have hlt_dim : r * (r + 1) / 2 + (n - 2) + (r - t) * ((n - 2) / t) < bskDimTight n r t := by
      unfold bskDimTight
      have := le_max_right ((t - 1) * n + (r - t + 1) * (r + t - 2) / 2)
        (r * (r + 1) / 2 + (n - 2) + (r - t) * ((n - 2) / t))
      omega
    omega

/-- **Lower-Triangular Subspace Decomposition (`subspace_lower_triangular`):**
Every `ZMod 2`-subspace `V ≤ (Fin r → K)` decomposes into independent coordinate subspaces
`Y : Fin r → Submodule (ZMod 2) K` with `∑ j, finrank (Y j) = finrank V` together with
`ZMod 2`-linear maps `L m j : K →ₗ[ZMod 2] K` (`L m m = id`) such that for EVERY
`y : Fin r → K` with `∀ j, y j ∈ Y j`, the lower-triangular vector
`m ↦ ∑ j with j ≤ m, L m j (y j)` belongs to `V`! -/
theorem subspace_lower_triangular {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {r : ℕ} (V : Submodule (ZMod 2) (Fin r → K)) :
    ∃ (Y : Fin r → Submodule (ZMod 2) K) (L : Fin r → Fin r → (K →ₗ[ZMod 2] K)),
      (∑ j : Fin r, Module.finrank (ZMod 2) (Y j) = Module.finrank (ZMod 2) V) ∧
      (∀ m : Fin r, L m m = LinearMap.id) ∧
      (∀ (y : Fin r → K), (∀ j : Fin r, y j ∈ Y j) →
        (fun m : Fin r => ∑ j ∈ Finset.univ.filter (fun j : Fin r => j ≤ m), L m j (y j)) ∈ V) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Decreasing filtration U k = {v ∈ V | ∀ i, i.val < k → v i = 0}
  let U : ℕ → Submodule (ZMod 2) (Fin r → K) := fun k =>
    { carrier := {v : Fin r → K | v ∈ V ∧ ∀ i : Fin r, i.val < k → v i = 0}
      zero_mem' := ⟨V.zero_mem, fun _ _ => rfl⟩
      add_mem' := fun {a b} ha hb => ⟨V.add_mem ha.1 hb.1, fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩
      smul_mem' := fun c {a} ha => ⟨V.smul_mem c ha.1, fun i hi => by simp [ha.2 i hi]⟩ }
  -- Coordinate projection proj j : U j.val →ₗ[ZMod 2] K
  let proj : (j : Fin r) → U j.val →ₗ[ZMod 2] K := fun j =>
    { toFun := fun v => v.val j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Y : Fin r → Submodule (ZMod 2) K := fun j => LinearMap.range (proj j)
  -- Step 1: finrank (Y j) + finrank (U (j.val + 1)) = finrank (U j.val)
  have hstep : ∀ j : Fin r,
      Module.finrank (ZMod 2) (Y j) + Module.finrank (ZMod 2) (U (j.val + 1)) =
        Module.finrank (ZMod 2) (U j.val) := by
    intro j
    have hrn := LinearMap.finrank_range_add_finrank_ker (proj j)
    -- Equiv LinearMap.ker (proj j) ≃ₗ[ZMod 2] U (j.val + 1)
    let eKer : LinearMap.ker (proj j) ≃ₗ[ZMod 2] U (j.val + 1) :=
      { toFun := fun x => ⟨x.val.val, ⟨x.val.property.1, fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact x.val.property.2 i hlt
          · have hij : i = j := Fin.ext heq
            subst hij; exact x.property⟩⟩
        invFun := fun y => ⟨⟨y.val, ⟨y.property.1, fun i hi => y.property.2 i (Nat.lt_succ_of_lt hi)⟩⟩,
          y.property.2 j (Nat.lt_succ_self j.val)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [eKer.finrank_eq] at hrn
    exact hrn
  -- Step 2: Telescoping sum ∑ j : Fin r, finrank (Y j) = finrank V
  have hsum_fin : ∀ m (hm : m ≤ r),
      (∑ j : Fin m, Module.finrank (ZMod 2) (Y ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)) +
        Module.finrank (ZMod 2) (U m) = Module.finrank (ZMod 2) (U 0) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        rw [Fin.sum_univ_castSucc]
        have hs := hstep ⟨k, hk⟩
        have hrec := ih (by omega)
        simp only [Fin.val_castSucc, Fin.val_last] at *
        omega
  have hU0 : U 0 = V := by ext v; simp [U]
  have hUr : U r = ⊥ := by
    ext v; simp only [U, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, Submodule.mem_bot]
    constructor
    · rintro ⟨_, hv⟩; funext i; exact hv i i.isLt
    · rintro rfl; exact ⟨V.zero_mem, fun _ _ => rfl⟩
  have hsumY : ∑ j : Fin r, Module.finrank (ZMod 2) (Y j) = Module.finrank (ZMod 2) V := by
    have h := hsum_fin r le_rfl
    rw [hU0, hUr, finrank_bot, add_zero] at h
    exact h
  -- Step 3: Pick a linear section sec j : Y j →ₗ[ZMod 2] U j.val for each j, then extend to K!
  have hex_sec : ∀ j : Fin r, ∃ sec : Y j →ₗ[ZMod 2] U j.val, ∀ y : Y j, (sec y).val j = y.val := by
    intro j
    let p_surj : U j.val →ₗ[ZMod 2] Y j := (proj j).rangeRestrict
    have hsurj : Function.Surjective p_surj := by
      rintro ⟨y, v, rfl⟩
      exact ⟨v, rfl⟩
    obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective p_surj (LinearMap.range_eq_top.mpr hsurj)
    refine ⟨sec, fun y => ?_⟩
    have := LinearMap.congr_fun hsec y
    exact congrArg Subtype.val this
  choose sec hsec using hex_sec
  -- Extend sec j : Y j →ₗ[ZMod 2] U j.val to a linear map extSec j : K →ₗ[ZMod 2] (Fin r → K)
  have hex_ext : ∀ j : Fin r, ∃ extS : K →ₗ[ZMod 2] (Fin r → K),
      ∀ y : Y j, extS y.val = (sec j y).val := by
    intro j
    obtain ⟨extS, hext⟩ := ((U j.val).subtype.comp (sec j)).exists_extend
    refine ⟨extS, fun y => ?_⟩
    have := LinearMap.congr_fun hext y
    simpa using this
  choose extSec hextSec using hex_ext
  let L : Fin r → Fin r → (K →ₗ[ZMod 2] K) := fun m j =>
    if m = j then LinearMap.id else (LinearMap.proj m).comp (extSec j)
  refine ⟨Y, L, hsumY, fun m => by simp [L], ?_⟩
  intro y hy
  -- Show (fun m => ∑ j ≤ m, L m j (y j)) = ∑ j : Fin r, (sec j ⟨y j, hy j⟩).val ∈ V!
  have hvec_eq : (fun m : Fin r => ∑ j ∈ Finset.univ.filter (fun j : Fin r => j ≤ m), L m j (y j)) =
      ∑ j : Fin r, (sec j ⟨y j, hy j⟩).val := by
    funext m
    rw [Finset.sum_apply]
    rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin r => j ≤ m) Finset.univ)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [L]
      split_ifs with hmj
      · subst hmj
        simpa using (hsec m ⟨y m, hy m⟩).symm
      · simp [hextSec j ⟨y j, hy j⟩]
    · intro j _ hnot
      have hmj : m < j := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; exact hnot
      exact (sec j ⟨y j, hy j⟩).property.2 m hmj
  rw [hvec_eq]
  exact V.sum_mem fun j _ => (sec j ⟨y j, hy j⟩).property.1

/-- Block-reshaping linear equivalence `(Fin (r * n) → ZMod 2) ≃ₗ[ZMod 2] (Fin r → K)`
from any `ZMod 2`-linear isomorphism `e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] K`. -/
def blockFieldEquiv {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] K) (r : ℕ) :
    (Fin (r * n) → ZMod 2) ≃ₗ[ZMod 2] (Fin r → K) where
  toFun := fun v i => e (fun j => v (finProdFinEquiv (i, j)))
  invFun := fun w idx => e.symm (w (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
  left_inv := fun v => by
    funext idx
    dsimp only
    rw [e.symm_apply_apply]
    have hidx : finProdFinEquiv ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2) = idx := by
      rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
    rw [hidx]
  right_inv := fun w => by
    funext i
    dsimp only
    have h : (fun j : Fin n => e.symm (w (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1)
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = e.symm (w i) := by
      funext j; simp
    rw [h, e.apply_symm_apply]
  map_add' := fun u v => by
    funext i
    change e ((fun j => u (finProdFinEquiv (i, j))) + (fun j => v (finProdFinEquiv (i, j)))) = _
    exact e.map_add _ _
  map_smul' := fun c v => by
    funext i
    change e (c • (fun j => v (finProdFinEquiv (i, j)))) = _
    exact e.map_smul _ _

/-- **Finite-Field BSK Affine Disperser Variant (`bskFn`):**
Evaluates `π(bskSymDP r t (blockFieldEquiv e r (boolVecToZ2 x)))` over `K`. -/
def bskFn {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] K) (π : K →ₗ[ZMod 2] ZMod 2)
    (r t : ℕ) (x : Fin (r * n) → Bool) : Bool :=
  z2ToBool (π (bskSymDP r t (blockFieldEquiv e r (boolVecToZ2 x))))

/-- **FLAGSHIP THEOREM 1A (`bskFn_isAffineDisperser`):**
For ANY finite field `K` of prime degree `n` over `𝔽_2`, ANY `1 ≤ t ≤ r ≤ n`, ANY `𝔽_2`-linear
basis equivalence `e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] K`, and ANY nonzero `𝔽_2`-linear projection
`π : K →ₗ[ZMod 2] ZMod 2`, the finite-field BSK variant `bskFn e π r t` is a
`bskDimTight n r t`-dimensional affine disperser on `N = r * n` bits! -/
theorem bskFn_isAffineDisperser {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {n r t : ℕ} (hn_eq : Module.finrank (ZMod 2) K = n) (hn_prime : Nat.Prime n)
    (ht : 1 ≤ t) (htr : t ≤ r) (hrn : r ≤ n)
    (e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] K) (π : K →ₗ[ZMod 2] ZMod 2) (hπ : π ≠ 0) :
    IsAffineDisperser (bskFn e π r t) (bskDimTight n r t) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn_prime' : Nat.Prime (Module.finrank (ZMod 2) K) := hn_eq.symm ▸ hn_prime
  have hn2 : 2 ≤ n := hn_prime.two_le
  intro x₀ W hW
  by_contra hconst
  push Not at hconst
  -- f is constant (= c0) on x₀ + W
  let c0 : Bool := bskFn e π r t (z2VecToBool x₀)
  have hf_const : ∀ x : Fin (r * n) → Bool, inAff x₀ W x → bskFn e π r t x = c0 := fun x hx =>
    hconst x (z2VecToBool x₀) hx (by
      change boolVecToZ2 (z2VecToBool x₀) - x₀ ∈ W
      rw [boolVecToZ2_z2VecToBool, sub_self]; exact W.zero_mem)
  -- Transport W via blockFieldEquiv e r to V ≤ (Fin r → K)
  let Φ := blockFieldEquiv e r
  let γ : Fin r → K := Φ x₀
  let V : Submodule (ZMod 2) (Fin r → K) := W.map Φ.toLinearMap
  have hV_dim : bskDimTight n r t ≤ Module.finrank (ZMod 2) V := by
    have heq : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) W :=
      (Submodule.equivMapOfInjective Φ.toLinearMap Φ.injective W).finrank_eq.symm
    omega
  -- Every v ∈ V satisfies π (bskSym r t (γ + v)) = boolToZ2 c0!
  have hV_const : ∀ v ∈ V, π (bskSym r t (γ + v)) = boolToZ2 c0 := by
    intro v hv
    rcases hv with ⟨w, hwW, rfl⟩
    let x : Fin (r * n) → Bool := z2VecToBool (x₀ + w)
    have hx_aff : inAff x₀ W x := inAff_z2VecToBool_add x₀ W hwW
    have hfx := hf_const x hx_aff
    unfold bskFn at hfx
    rw [bskSymDP_eq_bskSym] at hfx
    have hΦx : Φ (boolVecToZ2 x) = γ + Φ w := by
      dsimp only [x, γ]; rw [boolVecToZ2_z2VecToBool, Φ.map_add]
    have h1 := congrArg boolToZ2 hfx
    rw [boolToZ2_z2ToBool, hΦx] at h1
    exact h1
  -- Decompose V in lower-triangular form
  obtain ⟨Y, L, hsumY, hL_diag, hL_mem⟩ := subspace_lower_triangular V
  have hd_le : ∀ i : Fin r, Module.finrank (ZMod 2) (Y i) ≤ n := fun i => by
    rw [← hn_eq]; exact Submodule.finrank_le (Y i)
  -- Apply tight dimension pigeonhole to extract good t-subset S ⊆ Fin r!
  obtain ⟨S, hScard, hSgood, hSsum⟩ := exists_good_subset_of_bskDimTight ht htr hrn hn2
    (fun i => Module.finrank (ZMod 2) (Y i)) hd_le (hsumY.symm ▸ hV_dim)
  -- For each k : S, extract Moore-determinant basis u k and image subspace Z k ≤ K!
  have hex_moore : ∀ k : S, ∃ (u : Fin (bskWeight r k.1 - 1) → K), (∀ i, u i ∈ Y k.1) ∧
      Module.finrank (ZMod 2) (LinearMap.range ((mooreSnocLinMap u).comp (Y k.1).subtype)) =
        Module.finrank (ZMod 2) (Y k.1) - bskWeight r k.1 + 1 ∧
      1 ≤ Module.finrank (ZMod 2) (LinearMap.range ((mooreSnocLinMap u).comp (Y k.1).subtype)) :=
    fun k => exists_moore_image_subspace (Y k.1) (bskWeight_pos k.1) (hSgood k.1 k.2)
  choose uS huS_mem hZ_dim hZ_pos using hex_moore
  -- Reindex Z over Fin t via eS : Fin t ≃ S
  let eS : Fin t ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let Z : Fin t → Submodule (ZMod 2) K := fun q =>
    LinearMap.range ((mooreSnocLinMap (uS (eS q))).comp (Y (eS q).1).subtype)
  have hZ_sum : Module.finrank (ZMod 2) K ≤
      (∑ q : Fin t, (Module.finrank (ZMod 2) (Z q) - 1)) + 1 := by
    rw [hn_eq]
    have hrew : ∑ q : Fin t, (Module.finrank (ZMod 2) (Z q) - 1) =
        ∑ i ∈ S, (Module.finrank (ZMod 2) (Y i) - bskWeight r i) := by
      have h1 : ∀ q : Fin t, Module.finrank (ZMod 2) (Z q) - 1 =
          Module.finrank (ZMod 2) (Y (eS q).1) - bskWeight r (eS q).1 := fun q => by
        dsimp only [Z]; rw [hZ_dim (eS q)]; omega
      simp_rw [h1]
      rw [Equiv.sum_comp eS (fun k : S => Module.finrank (ZMod 2) (Y k.1) - bskWeight r k.1)]
      exact Finset.sum_coe_sort S (fun i => Module.finrank (ZMod 2) (Y i) - bskWeight r i)
    rw [hrew]; exact hSsum
  -- Linear Cauchy-Davenport: subspaceProd Z = ⊤!
  have htop : subspaceProd Z = ⊤ :=
    subspaceProd_eq_top_of_sum_ge hn_prime' ht Z (fun q => hZ_pos (eS q)) hZ_sum
  -- Show π vanishes on EVERY generator ∏ q, z q (z q ∈ Z q) of subspaceProd Z!
  have hπ_zero_gen : ∀ z : Fin t → K, (∀ q, z q ∈ Z q) → π (∏ q, z q) = 0 := by
    intro z hz
    -- Extract y : (k : S) → Y k.1 such that mooreDet (Fin.snoc (uS k) (y k)) = z (eS.symm k)
    have hex_y : ∀ k : S, ∃ y : Y k.1, mooreDet (Fin.snoc (uS k) y.val) = z (eS.symm k) := by
      intro k
      have hk := hz (eS.symm k)
      dsimp only [Z] at hk
      rw [eS.apply_symm_apply k] at hk
      rcases hk with ⟨y, hy⟩
      exact ⟨y, hy⟩
    choose yS hyS using hex_y
    -- Package directions v k : Fin (bskWeight r k.1) → K via cast of Fin.snoc (uS k) (yS k)
    let castW : ∀ k : S, Fin (bskWeight r k.1) ≃ Fin (bskWeight r k.1 - 1 + 1) :=
      fun k => finCongr (Nat.sub_add_cancel (bskWeight_pos k.1)).symm
    let v : (k : S) → Fin (bskWeight r k.1) → K :=
      fun k idx => Fin.snoc (α := fun _ => K) (uS k) (yS k).val (castW k idx)
    have hv_mem : ∀ (k : S) (idx : Fin (bskWeight r k.1)), v k idx ∈ Y k.1 := by
      intro k idx
      dsimp only [v]
      refine Fin.lastCases ?_ ?_ (castW k idx)
      · rw [Fin.snoc_last]; exact (yS k).property
      · intro i; rw [Fin.snoc_castSucc]; exact huS_mem k i
    -- Prove mooreDet (v k) = mooreDet (Fin.snoc (uS k) (yS k).val) = z (eS.symm k)
    have hv_det : ∀ k : S, mooreDet (v k) = z (eS.symm k) := by
      intro k
      rw [← hyS k]
      unfold mooreDet mooreMatrix
      have hcast_eq : bskWeight r k.1 = bskWeight r k.1 - 1 + 1 :=
        (Nat.sub_add_cancel (bskWeight_pos k.1)).symm
      -- Equal matrices under finCongr hcast_eq have equal determinants!
      let M1 := Matrix.of (fun i j : Fin (bskWeight r k.1) => v k i ^ (2 ^ j.val))
      let M2 := Matrix.of (fun i j : Fin (bskWeight r k.1 - 1 + 1) =>
        Fin.snoc (α := fun _ => K) (uS k) (yS k).val i ^ (2 ^ j.val))
      have hsub : M1 = M2.submatrix (castW k) (castW k) := by
        ext i j
        simp [M1, M2, v, castW]
      change M1.det = M2.det
      rw [hsub]
      exact Matrix.det_reindex_self (castW k).symm M2
    -- Apply W-fold discrete derivative Lemma 4!
    let Idx := Σ k : S, Fin (bskWeight r k.1)
    let xOf : (Idx → Bool) → Fin r → K := fun ε m =>
      γ m + ∑ k ∈ S.attach.filter (fun k => k.1 ≤ m),
        L m k.1 (∑ u : Fin (bskWeight r k.1), if ε ⟨k, u⟩ then v k u else 0)
    have hderiv := wfold_deriv_bskSym S hScard γ L hL_diag v
    -- Show every xOf ε lies in γ + V, so π (bskSym r t (xOf ε)) = boolToZ2 c0!
    have hxOf_const : ∀ ε : Idx → Bool, π (bskSym r t (xOf ε)) = boolToZ2 c0 := by
      intro ε
      let yVec : Fin r → K := fun j =>
        if hj : j ∈ S then ∑ u : Fin (bskWeight r j), if ε ⟨⟨j, hj⟩, u⟩ then v ⟨j, hj⟩ u else 0 else 0
      have hyVec_mem : ∀ j : Fin r, yVec j ∈ Y j := by
        intro j; dsimp only [yVec]
        split_ifs with hj
        · exact (Y j).sum_mem fun u _ => by
            split_ifs
            · exact hv_mem ⟨j, hj⟩ u
            · exact (Y j).zero_mem
        · exact (Y j).zero_mem
      have hv_in_V := hL_mem yVec hyVec_mem
      have hxOf_eq : xOf ε = γ + (fun m : Fin r =>
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => j ≤ m), L m j (yVec j)) := by
        funext m
        simp only [Pi.add_apply, xOf]
        congr 1
        -- Match sum over k ∈ S.attach.filter (· ≤ m) with sum over j ≤ m (yVec j = 0 for j ∉ S)!
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter (fun j : Fin r => j ≤ m))
          (p := fun j : Fin r => j ∈ S)]
        have hzero : ∑ j ∈ (Finset.univ.filter (fun j : Fin r => j ≤ m)).filter (fun j => j ∉ S),
            L m j (yVec j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hnotS := (Finset.mem_filter.mp hj).2
          simp [yVec, hnotS]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact ⟨hk.2, k.2⟩
        · intro k₁ _ k₂ _ h; exact Subtype.ext h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j, hj.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hj.1⟩, rfl⟩
        · intro k _
          simp [yVec, k.2]
      rw [hxOf_eq]
      exact hV_const _ hv_in_V
    -- Sum π (bskSym r t (xOf ε)) over all ε : Idx → Bool!
    have hcard_pos : 1 ≤ Fintype.card Idx := by
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨s0, hs0⟩ := hSne
      have hw0 : 0 < bskWeight r s0 := bskWeight_pos s0
      exact Fintype.card_pos_iff.mpr ⟨⟨⟨s0, hs0⟩, ⟨0, hw0⟩⟩⟩
    have hsum_zero : ∑ ε : Idx → Bool, π (bskSym r t (xOf ε)) = 0 := by
      simp_rw [hxOf_const]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
      have heven : ((2 ^ Fintype.card Idx : ℕ) : ZMod 2) = 0 := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        have h20 : (2 : ZMod 2) = 0 := rfl
        rw [h20, zero_pow (by omega)]
      rw [heven, zero_mul]
    have hprod_eq : ∏ q : Fin t, z q = ∏ k : S, mooreDet (v k) := by
      rw [← Equiv.prod_comp eS.symm (fun q : Fin t => z q)]
      refine Finset.prod_congr rfl fun k _ => (hv_det k).symm
    rw [hprod_eq, ← hderiv, map_sum]
    exact hsum_zero
  -- Since π vanishes on every generator of subspaceProd Z = ⊤, π = 0, contradicting hπ!
  apply hπ
  ext x
  have hx : x ∈ subspaceProd Z := htop ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨z, hz, rfl⟩; exact hπ_zero_gen z hz
  · simp
  · intro a b _ _ ha hb; simp [ha, hb]
  · intro c a _ ha; simp [ha]

/-- **FLAGSHIP THEOREM 1B (`bskFn_b2_size_ge_4n_minus_8d`):**
Every unrestricted full-16-gate `B_2` circuit computing the finite-field BSK variant
`bskFn e π r t` on `N = r * n` bits (`n` prime, `1 ≤ t ≤ r ≤ n`) has size at least
`4 * (r * n) - 8 * bskDimTight n r t` (which achieves a sublinear `O(N^{4/5})` deficit for the
balanced parameter choice proved in `explicit_bsk_asymptotic_4n_sub_4_5` below). -/
theorem bskFn_b2_size_ge_4n_minus_8d {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    {n r t : ℕ} (hn_eq : Module.finrank (ZMod 2) K = n) (hn_prime : Nat.Prime n)
    (ht : 1 ≤ t) (htr : t ≤ r) (hrn : r ≤ n)
    (e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] K) (π : K →ₗ[ZMod 2] ZMod 2) (hπ : π ≠ 0)
    (C : B2Circuit (r * n) 1) (hcomp : ∀ x : Fin (r * n) → Bool, C.eval x 0 = bskFn e π r t x) :
    4 * (r * n) ≤ C.size + 8 * bskDimTight n r t :=
  affineDisperser_b2_size_ge_4n_minus_8d
    (bskFn_isAffineDisperser hn_eq hn_prime ht htr hrn e π hπ) C hcomp

/-! ### 4.2 Concrete Canonical Instantiation over `GaloisField 2 n` (`> 2N`, `> 3N`, `> 3.125N`, `> 3.5N`) & Asymptotic `(4 - 1/K) N` Family (giving `> 3.9N` at `K = 11` for sufficiently large `N`) -/

/-- Canonical basis equivalence `(Fin n → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 n` for `n ≥ 1`. -/
noncomputable def galoisBasisEquiv (n : ℕ) (hn : n ≠ 0) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 n :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr (GaloisField.finrank 2 hn))).trans
    (Module.finBasis (ZMod 2) (GaloisField 2 n)).equivFun.symm

/-- Canonical nonzero linear projection `GaloisField 2 n →ₗ[ZMod 2] ZMod 2` (coordinate 0). -/
noncomputable def galoisCoord0 (n : ℕ) (hn : 1 ≤ n) : GaloisField 2 n →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.proj (⟨0, hn⟩ : Fin n)).comp (galoisBasisEquiv n (by omega)).symm.toLinearMap

lemma galoisCoord0_ne_zero (n : ℕ) (hn : 1 ≤ n) : galoisCoord0 n hn ≠ 0 := by
  intro h0
  let v0 : Fin n → ZMod 2 := fun i => if i = ⟨0, hn⟩ then 1 else 0
  have h1 := LinearMap.congr_fun h0 (galoisBasisEquiv n (by omega) v0)
  simp only [galoisCoord0, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, LinearMap.proj_apply, LinearMap.zero_apply, v0, ite_true] at h1
  exact one_ne_zero h1

/-- Canonical explicit `bskFn` instantiated on `GaloisField 2 n`. -/
noncomputable def galoisBskFn (n r t : ℕ) (hn : 1 ≤ n) : (Fin (r * n) → Bool) → Bool :=
  bskFn (galoisBasisEquiv n (by omega)) (galoisCoord0 n hn) r t

theorem galoisBskFn_isAffineDisperser {n r t : ℕ} (hn_prime : Nat.Prime n)
    (ht : 1 ≤ t) (htr : t ≤ r) (hrn : r ≤ n) :
    IsAffineDisperser (galoisBskFn n r t hn_prime.one_le) (bskDimTight n r t) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  exact bskFn_isAffineDisperser (GaloisField.finrank 2 hn_prime.ne_zero) hn_prime
    ht htr hrn (galoisBasisEquiv n hn_prime.ne_zero)
    (galoisCoord0 n hn_prime.one_le) (galoisCoord0_ne_zero n hn_prime.one_le)

theorem galoisBskFn_b2_size_ge {n r t : ℕ} (hn_prime : Nat.Prime n)
    (ht : 1 ≤ t) (htr : t ≤ r) (hrn : r ≤ n)
    (C : B2Circuit (r * n) 1)
    (hcomp : ∀ x : Fin (r * n) → Bool, C.eval x 0 = galoisBskFn n r t hn_prime.one_le x) :
    4 * (r * n) ≤ C.size + 8 * bskDimTight n r t :=
  affineDisperser_b2_size_ge_4n_minus_8d (galoisBskFn_isAffineDisperser hn_prime ht htr hrn) C hcomp

/-- **Concrete Explicit Milestone #1 (`N = 3,980`, STRICTLY `> 2N`!):**
Prime `n = 199`, `r = 20`, `t = 5`: `D = 993`, `C.size ≥ 7,976 > 2 * 3,980 = 7,960` (`2.00402 * N`)! -/
theorem explicit_galois_bsk_milestone_gt_2n
    (C : B2Circuit (20 * 199) 1)
    (hcomp : ∀ x, C.eval x 0 = galoisBskFn 199 20 5 (by norm_num) x) :
    7976 ≤ C.size ∧ 2 * (20 * 199) < C.size := by
  have hp : Nat.Prime 199 := by norm_num
  have h := galoisBskFn_b2_size_ge hp (r := 20) (t := 5) (by norm_num) (by norm_num) (by norm_num) C hcomp
  have hdim : bskDimTight 199 20 5 = 993 := by unfold bskDimTight; norm_num
  rw [hdim] at h
  omega

/-- **Concrete Explicit Milestone #2 (`N = 162,090`, STRICTLY `> 3N`!!):**
Prime `n = 1,801`, `r = 90`, `t = 10`: `D = 20,215`, **`C.size ≥ 486,640 > 3 * 162,090 = 486,270`** (`3.00228 * N`)! -/
theorem explicit_galois_bsk_milestone_gt_3n
    (C : B2Circuit (90 * 1801) 1)
    (hcomp : ∀ x, C.eval x 0 = galoisBskFn 1801 90 10 (by norm_num) x) :
    486640 ≤ C.size ∧ 3 * (90 * 1801) < C.size := by
  have hp : Nat.Prime 1801 := by norm_num
  have h := galoisBskFn_b2_size_ge hp (r := 90) (t := 10) (by norm_num) (by norm_num) (by norm_num) C hcomp
  have hdim : bskDimTight 1801 90 10 = 20215 := by unfold bskDimTight; norm_num
  rw [hdim] at h
  omega

/-- **Concrete Explicit Milestone #3 (`N = 329,890`, STRICTLY `> 3.125N`!!):**
Prime `n = 2,999`, `r = 110`, `t = 11`: `D = 36,031`, **`C.size ≥ 1,031,312 > (25/8) * 329,890`** (`3.12623 * N`)! -/
theorem explicit_galois_bsk_milestone_gt_3_125n
    (C : B2Circuit (110 * 2999) 1)
    (hcomp : ∀ x, C.eval x 0 = galoisBskFn 2999 110 11 (by norm_num) x) :
    1031312 ≤ C.size ∧ 25 * (110 * 2999) < 8 * C.size := by
  have hp : Nat.Prime 2999 := by norm_num
  have h := galoisBskFn_b2_size_ge hp (r := 110) (t := 11) (by norm_num) (by norm_num) (by norm_num) C hcomp
  have hdim : bskDimTight 2999 110 11 = 36031 := by unfold bskDimTight; norm_num
  rw [hdim] at h
  omega

/-- **Concrete Explicit Milestone #4 (`N = 6,740,262`, STRICTLY `> 3.5N`!!):**
Prime `n = 22,027`, `r = 306`, `t = 18`: `D = 421,221`, **`C.size ≥ 23,591,280 > (7/2) * 6,740,262`** (`3.50005 * N`)! -/
theorem explicit_galois_bsk_milestone_gt_3_5n
    (C : B2Circuit (306 * 22027) 1)
    (hcomp : ∀ x, C.eval x 0 = galoisBskFn 22027 306 18 (by norm_num) x) :
    23591280 ≤ C.size ∧ 7 * (306 * 22027) < 2 * C.size := by
  have hp : Nat.Prime 22027 := by norm_num
  have h := galoisBskFn_b2_size_ge hp (r := 306) (t := 18) (by norm_num) (by norm_num) (by norm_num) C hcomp
  have hdim : bskDimTight 22027 306 18 = 421221 := by unfold bskDimTight; norm_num
  rw [hdim] at h
  omega

theorem isAffineDisperser_pad {M N D : ℕ} (hMN : M ≤ N) {f : (Fin M → Bool) → Bool}
    (hf : IsAffineDisperser f D) :
    IsAffineDisperser (padBoolFn hMN f) (D + (N - M)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro x₀ W hW
  let proj : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2) :=
    { toFun := fun v i => v (Fin.castLE hMN i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W_proj : Submodule (ZMod 2) (Fin M → ZMod 2) := W.map proj
  let fW : W →ₗ[ZMod 2] (Fin M → ZMod 2) := proj.comp W.subtype
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker fW) ≤ N - M := by
    let ker_all := LinearMap.ker proj
    have hrn_all := LinearMap.finrank_range_add_finrank_ker proj
    have hsurj : Function.Surjective proj := by
      intro u
      refine ⟨fun j => if hj : j.val < M then u ⟨j.val, hj⟩ else 0, ?_⟩
      funext i; simp [proj, i.isLt]
    have hrange_top : LinearMap.range proj = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrange_top, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at hrn_all
    let incl : LinearMap.ker fW →ₗ[ZMod 2] ker_all :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : ker_all => z.val) h))
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    dsimp only [ker_all] at hle
    omega
  have hrn_W := LinearMap.finrank_range_add_finrank_ker fW
  have hrange_eq : LinearMap.range fW = W_proj := by
    ext u; simp [fW, W_proj]
  rw [hrange_eq] at hrn_W
  have hWp_dim : D ≤ Module.finrank (ZMod 2) W_proj := by omega
  obtain ⟨u, v, hu, hv, hne⟩ := hf (proj x₀) W_proj hWp_dim
  -- Lift u, v back to x, y ∈ x₀ + W!
  have hlift : ∀ u : Fin M → Bool, inAff (proj x₀) W_proj u →
      ∃ x : Fin N → Bool, inAff x₀ W x ∧ (fun i => x (Fin.castLE hMN i)) = u := by
    intro u hu
    rcases hu with ⟨w, hwW, hwu⟩
    refine ⟨z2VecToBool (x₀ + w), inAff_z2VecToBool_add x₀ W hwW, ?_⟩
    funext i
    have h1 := congrFun hwu i
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply] at h1
    -- proj w i = boolVecToZ2 u i - proj x₀ i => (x₀ + w) (castLE i) = boolToZ2 (u i)!
    have h2 : (x₀ + w) (Fin.castLE hMN i) = boolToZ2 (u i) := by
      simp only [Pi.add_apply]
      rw [h1]
      change x₀ (Fin.castLE hMN i) + (boolToZ2 (u i) - x₀ (Fin.castLE hMN i)) = boolToZ2 (u i)
      ring
    simp [z2VecToBool, h2]
  obtain ⟨x, hx, hxu⟩ := hlift u hu
  obtain ⟨y, hy, hyv⟩ := hlift v hv
  refine ⟨x, y, hx, hy, ?_⟩
  simpa [padBoolFn, hxu, hyv] using hne

/-- **Asymptotic `(4 - 1/K) N` Theorem (`explicit_bsk_asymptotic_4n_sub_4_5`):**
Using Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) at scale `m = 2^(3 * q)` with
`q = Nat.log 2 N / 5`, the proof constructs parameters `(n, r, t)` whose padded disperser dimension
is bounded by `2 ^ (4 * q + 12)` (`= O(N^{4/5})`), yielding: for every `K ≥ 1`, there exists `N₀`
such that for all `N ≥ N₀`, every unrestricted full-`B_2` circuit computing the padded BSK function
`f_N` has size satisfying `(4 * K - 1) * N ≤ K * C.size`. -/
theorem explicit_bsk_asymptotic_4n_sub_4_5 :
    ∀ K : ℕ, 1 ≤ K → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ (n r t : ℕ) (hn : Nat.Prime n) (hMN : r * n ≤ N),
        let f : (Fin N → Bool) → Bool := padBoolFn hMN (galoisBskFn n r t hn.one_le)
        ∀ C : B2Circuit N 1, (∀ x, C.eval x 0 = f x) →
          (4 * K - 1) * N ≤ K * C.size := by
  intro K hK
  -- Pick s₀ = 5 * (Nat.log 2 K + 16) so that 2^(Nat.log 2 K + 4*q + 16) ≤ 2^(5*q) (i.e. 2^q > 2^15 * K) for all s ≥ s₀!
  let s₀ : ℕ := 5 * (Nat.log 2 K + 16)
  refine ⟨2 ^ s₀, fun N hN => ?_⟩
  have hNpos : 1 ≤ N := le_trans (Nat.one_le_pow s₀ 2 (by norm_num)) hN
  let s : ℕ := Nat.log 2 N
  have hs_ge : s₀ ≤ s := Nat.le_log_of_pow_le (by norm_num) hN
  have hN_lo : 2 ^ s ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_hi : N < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  let q : ℕ := s / 5
  have hq_ge : Nat.log 2 K + 16 ≤ q := by dsimp only [q, s₀] at *; omega
  have h5q_le : 5 * q ≤ s := Nat.mul_div_le s 5
  have hs_lt : s < 5 * q + 5 := by dsimp only [q]; omega
  -- Bertrand prime n ∈ (2^(3q), 2^(3q + 1)]
  let m : ℕ := 2 ^ (3 * q)
  have hm_ne : m ≠ 0 := pow_ne_zero (3 * q) (by norm_num)
  obtain ⟨n, hn_prime, hm_lt_n, hn_le_2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm_ne
  let r : ℕ := N / n
  let t : ℕ := Nat.sqrt r
  have hMN : r * n ≤ N := Nat.div_mul_le_self N n
  have hq10 : 10 ≤ q := by omega
  have hr_lo : 2 ^ (2 * q - 1) ≤ r := by
    refine (Nat.le_div_iff_mul_le hn_prime.pos).mpr ?_
    calc 2 ^ (2 * q - 1) * n ≤ 2 ^ (2 * q - 1) * (2 * 2 ^ (3 * q)) :=
          Nat.mul_le_mul_left _ hn_le_2m
      _ = 2 ^ (2 * q - 1 + 1 + 3 * q) := by rw [← pow_succ', ← pow_add]; ring
      _ = 2 ^ (5 * q) := by congr 1; omega
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) h5q_le
      _ ≤ N := hN_lo
  have hr_hi : r < 2 ^ (2 * q + 5) := by
    refine (Nat.div_lt_iff_lt_mul hn_prime.pos).mpr ?_
    calc N < 2 ^ (s + 1) := hN_hi
      _ ≤ 2 ^ (5 * q + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ (2 * q + 5) * 2 ^ (3 * q) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (2 * q + 5) * n := Nat.mul_le_mul_left _ (le_of_lt hm_lt_n)
  have hrn : r ≤ n := by
    have hpow : 2 ^ (2 * q + 5) ≤ 2 ^ (3 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have ht_lo : 2 ^ (q - 1) ≤ t := by
    refine Nat.le_sqrt.mpr ?_
    calc 2 ^ (q - 1) * 2 ^ (q - 1) = 2 ^ (2 * q - 2) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (2 * q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ r := hr_lo
  have ht_hi : t ≤ 2 ^ (q + 3) := by
    calc t = Nat.sqrt r := rfl
      _ ≤ Nat.sqrt (2 ^ (q + 3) * 2 ^ (q + 3)) := Nat.sqrt_le_sqrt (by
            calc r ≤ 2 ^ (2 * q + 5) := le_of_lt hr_hi
              _ ≤ 2 ^ (2 * q + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ = 2 ^ (q + 3) * 2 ^ (q + 3) := by rw [← pow_add]; congr 1; omega)
      _ = 2 ^ (q + 3) := Nat.sqrt_eq (2 ^ (q + 3))
  have ht1 : 1 ≤ t := le_trans (Nat.one_le_pow (q - 1) 2 (by norm_num)) ht_lo
  have htr : t ≤ r := Nat.sqrt_le_self r
  refine ⟨n, r, t, hn_prime, hMN, fun C hcomp => ?_⟩
  have hdisp := isAffineDisperser_pad hMN (galoisBskFn_isAffineDisperser hn_prime ht1 htr hrn)
  have h4n := affineDisperser_b2_size_ge_4n_minus_8d hdisp C hcomp
  have hrem_lt : N - r * n < n := by
    have hdm : n * (N / n) + N % n = N := Nat.div_add_mod N n
    have hmod : N % n < n := Nat.mod_lt N hn_prime.pos
    have hcomm : r * n = n * (N / n) := Nat.mul_comm (N / n) n
    omega
  have h1_c1 : (t - 1) * n ≤ 2 ^ (4 * q + 4) := by
    calc (t - 1) * n ≤ t * n := Nat.mul_le_mul_right n (Nat.sub_le t 1)
      _ ≤ 2 ^ (q + 3) * (2 * 2 ^ (3 * q)) := Nat.mul_le_mul ht_hi hn_le_2m
      _ = 2 ^ (4 * q + 4) := by rw [← pow_succ', ← pow_add]; congr 1; omega
  have h2_c1 : (r - t + 1) * (r + t - 2) / 2 ≤ 2 ^ (4 * q + 10) := by
    have hmul : (r - t + 1) * (r + t - 2) ≤ 2 ^ (4 * q + 11) := by
      calc (r - t + 1) * (r + t - 2)
          ≤ r * (2 * r) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ 2 ^ (2 * q + 5) * (2 * 2 ^ (2 * q + 5)) :=
            Nat.mul_le_mul (le_of_lt hr_hi) (Nat.mul_le_mul_left 2 (le_of_lt hr_hi))
        _ = 2 ^ (4 * q + 11) := by rw [← pow_succ', ← pow_add]; congr 1; omega
    exact Nat.div_le_of_le_mul (by calc (r - t + 1) * (r + t - 2) ≤ 2 ^ (4 * q + 11) := hmul
      _ = 2 * 2 ^ (4 * q + 10) := by rw [← pow_succ'])
  have h1_c2 : r * (r + 1) / 2 ≤ 2 ^ (4 * q + 10) := by
    have hmul : r * (r + 1) ≤ 2 ^ (4 * q + 11) := by
      calc r * (r + 1) ≤ r * (2 * r) := Nat.mul_le_mul_left r (by omega)
        _ ≤ 2 ^ (2 * q + 5) * (2 * 2 ^ (2 * q + 5)) :=
            Nat.mul_le_mul (le_of_lt hr_hi) (Nat.mul_le_mul_left 2 (le_of_lt hr_hi))
        _ = 2 ^ (4 * q + 11) := by rw [← pow_succ', ← pow_add]; congr 1; omega
    exact Nat.div_le_of_le_mul (by calc r * (r + 1) ≤ 2 ^ (4 * q + 11) := hmul
      _ = 2 * 2 ^ (4 * q + 10) := by rw [← pow_succ'])
  have hdiv_nt : (n - 2) / t ≤ 2 ^ (2 * q + 2) := by
    refine Nat.div_le_of_le_mul ?_
    calc n - 2 ≤ n := Nat.sub_le n 2
      _ ≤ 2 * 2 ^ (3 * q) := hn_le_2m
      _ = 2 ^ (q - 1) * 2 ^ (2 * q + 2) := by rw [← pow_succ', ← pow_add]; congr 1; omega
      _ ≤ t * 2 ^ (2 * q + 2) := Nat.mul_le_mul_right _ ht_lo
  have h2_c2 : (r - t) * ((n - 2) / t) ≤ 2 ^ (4 * q + 7) := by
    calc (r - t) * ((n - 2) / t)
        ≤ r * 2 ^ (2 * q + 2) := Nat.mul_le_mul (Nat.sub_le r t) hdiv_nt
      _ ≤ 2 ^ (2 * q + 5) * 2 ^ (2 * q + 2) := Nat.mul_le_mul_right _ (le_of_lt hr_hi)
      _ = 2 ^ (4 * q + 7) := by rw [← pow_add]; congr 1; omega
  have hn_le_4q : n ≤ 2 ^ (4 * q) := by
    calc n ≤ 2 * 2 ^ (3 * q) := hn_le_2m
      _ = 2 ^ (3 * q + 1) := by rw [← pow_succ']
      _ ≤ 2 ^ (4 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD_le : bskDimTight n r t + (N - r * n) ≤ 2 ^ (4 * q + 12) := by
    have hp4 : 2 ^ (4 * q + 4) ≤ 2 ^ (4 * q + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp7 : 2 ^ (4 * q + 7) ≤ 2 ^ (4 * q + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp0 : 2 ^ (4 * q) ≤ 2 ^ (4 * q + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp12 : 2 ^ (4 * q + 12) = 4 * 2 ^ (4 * q + 10) := by
      have : 4 = 2 ^ 2 := by norm_num
      rw [this, ← pow_add]; congr 1; omega
    have h1ge : 1 ≤ 2 ^ (4 * q + 10) := Nat.one_le_pow _ 2 (by norm_num)
    unfold bskDimTight
    omega
  -- Now 8 * K * D_pad ≤ 8 * K * 2^(4q + 12) = K * 2^(4q + 15) ≤ 2^(5q) ≤ N!
  have hK_lt : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
  have h8KD : 8 * K * (bskDimTight n r t + (N - r * n)) ≤ N := by
    calc 8 * K * (bskDimTight n r t + (N - r * n))
        ≤ 8 * K * 2 ^ (4 * q + 12) := Nat.mul_le_mul_left _ hD_le
      _ ≤ 8 * 2 ^ (Nat.log 2 K + 1) * 2 ^ (4 * q + 12) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (le_of_lt hK_lt))
      _ = 2 ^ (Nat.log 2 K + 4 * q + 16) := by
          have : (8 : ℕ) = 2 ^ 3 := by norm_num
          rw [this, ← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (5 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) h5q_le
      _ ≤ N := hN_lo
  -- Combine 4 * N ≤ C.size + 8 * D_pad with 8 * K * D_pad ≤ N => (4 * K - 1) * N ≤ K * C.size!
  have hmulK : 4 * K * N ≤ K * C.size + 8 * K * (bskDimTight n r t + (N - r * n)) := by
    have := Nat.mul_le_mul_left K h4n
    calc 4 * K * N = K * (4 * N) := by ring
      _ ≤ K * (C.size + 8 * (bskDimTight n r t + (N - r * n))) := this
      _ = K * C.size + 8 * K * (bskDimTight n r t + (N - r * n)) := by ring
  have hsubN : (4 * K - 1) * N + N = 4 * K * N := by
    have : 1 ≤ 4 * K := by omega
    calc (4 * K - 1) * N + N = (4 * K - 1 + 1) * N := by ring
      _ = 4 * K * N := by rw [Nat.sub_add_cancel this]
  omega

/-! ### Semantic Equivalence of the Computable Bit-Vector Evaluator `bskFnBits` & Rabin Irreducibility Criterion -/

lemma lowPoly_degree_lt {n : ℕ} (pLow : Fin n → Bool) :
    (∑ j : Fin n, Polynomial.C (boolToZ2 (pLow j)) * Polynomial.X ^ j.val).degree <
      (Polynomial.X ^ n : Polynomial (ZMod 2)).degree := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ => ?_
  calc (Polynomial.C (boolToZ2 (pLow j)) * Polynomial.X ^ j.val).degree
      ≤ (Polynomial.C (boolToZ2 (pLow j))).degree + (Polynomial.X ^ j.val).degree :=
        Polynomial.degree_mul_le _ _
    _ ≤ 0 + (j.val : WithBot ℕ) := by
        rw [Polynomial.degree_X_pow]
        exact add_le_add Polynomial.degree_C_le le_rfl
    _ = (j.val : WithBot ℕ) := zero_add _
    _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr j.isLt

lemma monicPolyOfBits_monic {n : ℕ} (pLow : Fin n → Bool) : (monicPolyOfBits pLow).Monic :=
  (Polynomial.monic_X_pow n).add_of_left (lowPoly_degree_lt pLow)

lemma monicPolyOfBits_natDegree {n : ℕ} (pLow : Fin n → Bool) :
    (monicPolyOfBits pLow).natDegree = n := by
  have hlt := lowPoly_degree_lt pLow
  unfold monicPolyOfBits
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]


/-- **Computable Bit-Vector BSK Affine Disperser (`bskFnBits_isAffineDisperser`):**
For every prime `n`, every `1 ≤ t ≤ r ≤ n`, and every bit-vector `pLow : Fin n → Bool` such that
`monicPolyOfBits pLow` is irreducible over `𝔽_2`, the computable bit-vector function
`bskFnBits pLow r t` is pointwise equal to `bskFn` over `AdjoinRoot (monicPolyOfBits pLow)` and
is therefore a `bskDimTight n r t`-dimensional affine disperser on `N = r * n` bits (yielding the
full-`B_2` circuit bound in `bskFnBits_b2_size_ge_4n_minus_8d` below). -/
theorem bskFnBits_isAffineDisperser {n r t : ℕ} (hn_prime : Nat.Prime n)
    (ht : 1 ≤ t) (htr : t ≤ r) (hrn : r ≤ n)
    (pLow : Fin n → Bool) (hp_irred : Irreducible (monicPolyOfBits pLow)) :
    IsAffineDisperser (bskFnBits pLow r t) (bskDimTight n r t) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Irreducible (monicPolyOfBits pLow)) := ⟨hp_irred⟩
  set p := monicPolyOfBits pLow
  set K := AdjoinRoot p
  set α : K := AdjoinRoot.root p
  have hp_ne : p ≠ 0 := hp_irred.ne_zero
  let pb : PowerBasis (ZMod 2) K := AdjoinRoot.powerBasis hp_ne
  let _ : Fintype K := Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.symm.toEquiv
  have hdim : pb.dim = n := by
    rw [AdjoinRoot.powerBasis_dim hp_ne, monicPolyOfBits_natDegree]
  have hfinrank : Module.finrank (ZMod 2) K = n := by
    rw [pb.finrank, hdim]
  -- Explicit basis equivalence e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] K sending v ↦ ∑ j, v j • α^j
  let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] K :=
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hdim)).trans pb.basis.equivFun.symm
  have he_apply : ∀ v : Fin n → ZMod 2, e v = ∑ j : Fin n, algebraMap (ZMod 2) K (v j) * α ^ j.val := by
    intro v
    dsimp only [e]
    rw [LinearEquiv.trans_apply, pb.basis.equivFun_symm_apply]
    change ∑ i : Fin pb.dim, (v (finCongr hdim i)) • pb.basis i = _
    rw [← Equiv.sum_comp (finCongr hdim).symm
      (fun i : Fin pb.dim => (v (finCongr hdim i)) • pb.basis i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Equiv.apply_symm_apply, PowerBasis.basis_eq_pow, Algebra.smul_def]
    rfl
  let π : K →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj (⟨0, hn_prime.pos⟩ : Fin n)).comp e.symm.toLinearMap
  have hπ : π ≠ 0 := by
    intro h0
    let v0 : Fin n → ZMod 2 := fun j => if j = ⟨0, hn_prime.pos⟩ then 1 else 0
    have h1 := LinearMap.congr_fun h0 (e v0)
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearMap.proj_apply, LinearMap.zero_apply, v0, ite_true] at h1
    exact one_ne_zero h1
  -- Helper evalBits : Vector Bool n → K := fun v => e (boolVecToZ2 (fun j => v[j.val]))
  let evalBits : Vector Bool n → K := fun v => e (boolVecToZ2 fun j => v[j.val])
  have heval_zero : evalBits (gf2Zero n) = 0 := by
    dsimp only [evalBits]
    have h0 : boolVecToZ2 (fun j : Fin n => (gf2Zero n)[j.val]) = 0 := by
      funext j; simp [gf2Zero, boolVecToZ2, boolToZ2]
    rw [h0, map_zero]
  have heval_one : evalBits (gf2One n) = 1 := by
    dsimp only [evalBits]; rw [he_apply]
    rw [Finset.sum_eq_single (⟨0, hn_prime.pos⟩ : Fin n)]
    · simp [boolVecToZ2, gf2One, boolToZ2]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [boolVecToZ2, gf2One, hj0, boolToZ2]
    · intro h; exact absurd (Finset.mem_univ _) h
  have heval_add : ∀ a b : Vector Bool n, evalBits (gf2Add a b) = evalBits a + evalBits b := by
    intro a b
    dsimp only [evalBits]
    have hab : boolVecToZ2 (fun j : Fin n => (gf2Add a b)[j.val]) =
        boolVecToZ2 (fun j : Fin n => a[j.val]) + boolVecToZ2 (fun j : Fin n => b[j.val]) := by
      funext j; simp [gf2Add, boolVecToZ2, boolToZ2_xor, Vector.get]
    rw [hab, map_add]
  have hα_pow : α ^ n = e (boolVecToZ2 pLow) := by
    have hroot : Polynomial.aeval α p = 0 := by
      dsimp only [α]; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    dsimp only [p, monicPolyOfBits] at hroot
    rw [map_add, map_pow, Polynomial.aeval_X, map_sum] at hroot
    have hlow : (∑ j : Fin n, Polynomial.aeval α (Polynomial.C (boolToZ2 (pLow j)) * Polynomial.X ^ j.val)) =
        e (boolVecToZ2 pLow) := by
      rw [he_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]; rfl
    rw [hlow] at hroot
    exact (eq_neg_of_add_eq_zero_left hroot).trans (neg_eq_self_K (K := K) _)
  have heval_mulX : ∀ a : Vector Bool n, evalBits (gf2MulX pLow a) = α * evalBits a := by
    intro a
    dsimp only [evalBits]; rw [he_apply, he_apply]
    have hn0 : 0 < n := hn_prime.pos
    have hrhs : α * ∑ j : Fin n, algebraMap (ZMod 2) K (boolToZ2 a[j.val]) * α ^ j.val =
        (∑ j : Fin n, algebraMap (ZMod 2) K (if h : 0 < j.val then boolToZ2 a[j.val - 1] else 0) * α ^ j.val) +
        algebraMap (ZMod 2) K (boolToZ2 a[n - 1]) * e (boolVecToZ2 pLow) := by
      rw [Finset.mul_sum]
      let jlast : Fin n := ⟨n - 1, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jlast)]
      have hlast_term : α * (algebraMap (ZMod 2) K (boolToZ2 a[jlast.val]) * α ^ jlast.val) =
          algebraMap (ZMod 2) K (boolToZ2 a[n - 1]) * e (boolVecToZ2 pLow) := by
        rw [← hα_pow]
        have hpow : α * α ^ jlast.val = α ^ n := by
          rw [← pow_succ', show jlast.val + 1 = n by dsimp [jlast]; omega]
        calc α * (algebraMap (ZMod 2) K (boolToZ2 a[jlast.val]) * α ^ jlast.val)
            = algebraMap (ZMod 2) K (boolToZ2 a[n - 1]) * (α * α ^ jlast.val) := by dsimp [jlast]; ring
          _ = algebraMap (ZMod 2) K (boolToZ2 a[n - 1]) * α ^ n := by rw [hpow]
      rw [hlast_term, add_comm]
      congr 1
      let jzero : Fin n := ⟨0, hn0⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jzero)]
      have hj0_zero : algebraMap (ZMod 2) K (if h : 0 < jzero.val then boolToZ2 a[jzero.val - 1] else 0) *
          α ^ jzero.val = 0 := by simp [jzero]
      rw [hj0_zero, zero_add]
      refine Finset.sum_bij (fun j hj => ⟨j.val + 1, by
        have hne : j ≠ jlast := (Finset.mem_erase.mp hj).1
        have hval : j.val ≠ n - 1 := fun h => hne (Fin.ext h)
        omega⟩) ?_ ?_ ?_ ?_
      · intro j hj
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h; have := congrArg Fin.val h; dsimp [jzero] at this; omega
      · intro j₁ _ j₂ _ h
        have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
      · intro k hk
        have hkpos : 0 < k.val := by
          have hne : k ≠ jzero := (Finset.mem_erase.mp hk).1
          have hval : k.val ≠ 0 := fun h => hne (Fin.ext h)
          omega
        refine ⟨⟨k.val - 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, Fin.ext (by dsimp only; omega)⟩
        intro h; have := congrArg Fin.val h; dsimp [jlast] at this; omega
      · intro j _
        have hpos : 0 < j.val + 1 := by omega
        simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel]
        rw [pow_succ']; ring
    change (∑ j : Fin n, algebraMap (ZMod 2) K (boolToZ2 (gf2MulX pLow a)[j.val]) * α ^ j.val) =
      α * ∑ j : Fin n, algebraMap (ZMod 2) K (boolToZ2 a[j.val]) * α ^ j.val
    rw [hrhs, he_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [gf2MulX, Vector.getElem_ofFn, Vector.get, Fin.val_cast, hn0, ↓reduceDIte, boolVecToZ2]
    rw [boolToZ2_xor, boolToZ2_and, map_add, map_mul, add_mul]
    congr 1
    · split_ifs <;> simp [boolToZ2]
    · change (algebraMap (ZMod 2) K) (boolToZ2 a[n - 1]) * (algebraMap (ZMod 2) K) (boolToZ2 (pLow j)) * α ^ j.val =
        (algebraMap (ZMod 2) K) (boolToZ2 a[n - 1]) * ((algebraMap (ZMod 2) K) (boolToZ2 (pLow j)) * α ^ j.val)
      ring
  have heval_mulList : ∀ (a : Vector Bool n) (bs : List Bool),
      evalBits (gf2MulList pLow a bs) =
        (∑ k : Fin bs.length, algebraMap (ZMod 2) K (boolToZ2 bs[k]) * α ^ k.val) * evalBits a := by
    intro a bs
    induction bs with
    | nil => simp [gf2MulList, heval_zero]
    | cons bit rest ih =>
        dsimp only [gf2MulList]
        have hstep : evalBits (if bit then gf2Add a (gf2MulX pLow (gf2MulList pLow a rest))
            else gf2MulX pLow (gf2MulList pLow a rest)) =
            algebraMap (ZMod 2) K (boolToZ2 bit) * evalBits a + α * evalBits (gf2MulList pLow a rest) := by
          cases bit
          · simp [boolToZ2, heval_mulX]
          · simp [boolToZ2, heval_add, heval_mulX]
        rw [hstep, ih]
        dsimp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
        rw [add_mul, ← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        change α * ((algebraMap (ZMod 2) K) (boolToZ2 rest[k]) * α ^ k.val) * evalBits a =
          (algebraMap (ZMod 2) K) (boolToZ2 rest[k]) * α ^ (k.val + 1) * evalBits a
        rw [pow_succ']; ring
  have heval_mul : ∀ a b : Vector Bool n, evalBits (gf2Mul pLow a b) = evalBits a * evalBits b := by
    intro a b
    dsimp only [gf2Mul]
    rw [heval_mulList, mul_comm]
    congr 1
    dsimp only [evalBits]; rw [he_apply]
    have hlen : b.toList.length = n := b.length_toList
    rw [← Equiv.sum_comp (finCongr hlen.symm)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [boolVecToZ2]
  have heval_pow2m1 : ∀ (x : Vector Bool n) (w : ℕ),
      evalBits (gf2Pow2m1 pLow x w) = bskPow (evalBits x) w := by
    intro x w
    induction w with
    | zero => exact heval_one
    | succ k ih =>
        dsimp only [gf2Pow2m1, gf2Sq]
        rw [heval_mul, heval_mul, ih, bskPow_eq_pow, bskPow_eq_pow]
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have hexp : 1 + (2 ^ k - 1) + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
          rw [pow_succ']; omega
        calc evalBits x * (evalBits x ^ (2 ^ k - 1) * evalBits x ^ (2 ^ k - 1))
            = evalBits x ^ (1 + (2 ^ k - 1) + (2 ^ k - 1)) := by ring
          _ = evalBits x ^ (2 ^ (k + 1) - 1) := by rw [hexp]
  have heval_dpStep : ∀ (y : Vector Bool n) (dp : List (Vector Bool n)),
      (symDPStepBits pLow y dp).map evalBits = symDPStep (evalBits y) (dp.map evalBits) := by
    intro y dp
    cases dp with
    | nil => rfl
    | cons d0 rest =>
        simp only [symDPStepBits, symDPStep, List.map_cons, List.map_zipWith]
        congr 1
        have hzip : ∀ (l1 l2 : List (Vector Bool n)),
            List.zipWith (fun cur prev => evalBits (gf2Add cur (gf2Mul pLow y prev))) l1 l2 =
              List.zipWith (fun cur prev => cur + evalBits y * prev) (l1.map evalBits) (l2.map evalBits) := by
          intro l1
          induction l1 with
          | nil => intro l2; simp
          | cons a as iha =>
              intro l2
              cases l2 with
              | nil => simp
              | cons b bs =>
                  rw [List.zipWith_cons_cons, List.map_cons, List.map_cons,
                    List.zipWith_cons_cons, heval_add, heval_mul, iha]
        exact hzip rest (d0 :: rest)
  have heval_dp : ∀ (ys : List (Vector Bool n)),
      (symDPBits pLow t ys).map evalBits = symDP t (ys.map evalBits) := by
    intro ys
    have hfold : ∀ (init : List (Vector Bool n)) (zs : List (Vector Bool n)),
        (zs.foldl (fun dp y => symDPStepBits pLow y dp) init).map evalBits =
          (zs.map evalBits).foldl (fun dp y => symDPStep y dp) (init.map evalBits) := by
      intro init zs
      induction zs generalizing init with
      | nil => simp
      | cons z zs ih =>
          simp only [List.foldl_cons, List.map_cons]
          rw [ih, heval_dpStep]
    dsimp only [symDPBits, symDP]
    rw [hfold]
    simp [heval_one, heval_zero, List.map_replicate]
  -- Pointwise equality bskFnBits pLow r t = bskFn e π r t!
  have hfn_eq : bskFnBits pLow r t = bskFn e π r t := by
    funext x
    dsimp only [bskFnBits, bskFn, bskSymDP]
    have hblocks : (List.ofFn fun i : Fin r =>
          gf2Pow2m1 pLow (Vector.ofFn fun j : Fin n => x (finProdFinEquiv (i, j))) (bskWeight r i)).map evalBits =
        List.ofFn fun i : Fin r =>
          bskPow (blockFieldEquiv e r (boolVecToZ2 x) i) (bskWeight r i) := by
      rw [List.map_ofFn]
      congr 1; funext i
      dsimp only [Function.comp_apply]
      rw [heval_pow2m1]
      congr 1
      dsimp only [evalBits, blockFieldEquiv]
      exact congrArg e (funext fun j => by simp [boolVecToZ2])
    set blocks := List.ofFn fun i : Fin r =>
      gf2Pow2m1 pLow (Vector.ofFn fun j : Fin n => x (finProdFinEquiv (i, j))) (bskWeight r i)
    set res := (symDPBits pLow t blocks).getD t (gf2Zero n)
    have hgetD : evalBits res = (symDP t (blocks.map evalBits)).getD t 0 := by
      rw [← heval_dp blocks]
      dsimp only [res]
      have hmap_getD : ∀ (l : List (Vector Bool n)) (idx : ℕ),
          evalBits (l.getD idx (gf2Zero n)) = (l.map evalBits).getD idx 0 := by
        intro l
        induction l with
        | nil => intro idx; simp [heval_zero]
        | cons a as iha =>
            intro idx
            cases idx with
            | zero => simp
            | succ k =>
                change evalBits (as.getD k (gf2Zero n)) = (as.map evalBits).getD k 0
                exact iha k
      exact hmap_getD (symDPBits pLow t blocks) t
    rw [← hblocks, ← hgetD]
    simp only [hn_prime.pos, ↓reduceDIte]
    dsimp only [π, evalBits, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [e.symm_apply_apply]
    simp [boolVecToZ2, z2ToBool_boolToZ2, Vector.get]
  rw [hfn_eq]
  exact bskFn_isAffineDisperser hfinrank hn_prime ht htr hrn e π hπ

/-- **Computable Bit-Vector BSK Circuit Bound (`bskFnBits_b2_size_ge_4n_minus_8d`):**
For every prime `n`, every `1 ≤ t ≤ r ≤ n`, and every `pLow : Fin n → Bool` with irreducible
`monicPolyOfBits pLow`, every unrestricted full-16-gate `B_2` circuit computing the computable
bit-vector function `bskFnBits pLow r t` satisfies
`4 * (r * n) ≤ C.size + 8 * bskDimTight n r t`. -/
theorem bskFnBits_b2_size_ge_4n_minus_8d {n r t : ℕ} (hn_prime : Nat.Prime n)
    (ht : 1 ≤ t) (htr : t ≤ r) (hrn : r ≤ n)
    (pLow : Fin n → Bool) (hp_irred : Irreducible (monicPolyOfBits pLow))
    (C : B2Circuit (r * n) 1) (hcomp : ∀ x : Fin (r * n) → Bool, C.eval x 0 = bskFnBits pLow r t x) :
    4 * (r * n) ≤ C.size + 8 * bskDimTight n r t :=
  affineDisperser_b2_size_ge_4n_minus_8d
    (bskFnBits_isAffineDisperser hn_prime ht htr hrn pLow hp_irred) C hcomp

/-- **Existence of Irreducible Bit-Vector Modulus for Every `n ≥ 1` (`exists_irred_monicPolyOfBits`):**
For every `n ≥ 1`, there exists `pLow : Fin n → Bool` whose monic degree-`n` polynomial
`monicPolyOfBits pLow` is irreducible over `𝔽_2` (existentially certifying an irreducible modulus for every `n ≥ 1`). -/
theorem exists_irred_monicPolyOfBits (n : ℕ) (hn : 1 ≤ n) :
    ∃ pLow : Fin n → Bool, Irreducible (monicPolyOfBits pLow) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 n)ˣ)
  let α : GaloisField 2 n := g
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 n) = n := GaloisField.finrank 2 (by omega)
  have hint : IsIntegral (ZMod 2) α := Algebra.IsIntegral.isIntegral α
  have hirred : Irreducible (minpoly (ZMod 2) α) := minpoly.irreducible hint
  have hmonic : (minpoly (ZMod 2) α).Monic := minpoly.monic hint
  have : Fact (Irreducible (minpoly (ZMod 2) α)) := ⟨hirred⟩
  -- Every element of GaloisField 2 n lies in Algebra.adjoin (ZMod 2) {α} because g generates units!
  have hadj : Algebra.adjoin (ZMod 2) ({α} : Set (GaloisField 2 n)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact Subalgebra.zero_mem _
    · let u : (GaloisField 2 n)ˣ := Units.mk0 x hx
      obtain ⟨k, hk⟩ := hg u
      dsimp only at hk
      have hα_mem : α ∈ Algebra.adjoin (ZMod 2) ({α} : Set (GaloisField 2 n)) :=
        Algebra.subset_adjoin rfl
      have hpos_pow : ∃ m : ℕ, g ^ m = u := by
        have hord : 0 < orderOf g := orderOf_pos g
        let m : ℕ := Int.toNat (k % (orderOf g : ℤ))
        have hm_eq : (m : ℤ) = k % (orderOf g : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hord)))
        refine ⟨m, ?_⟩
        rw [← hk]
        have h1 : g ^ k = g ^ (k % (orderOf g : ℤ)) := by rw [zpow_mod_orderOf]
        rw [h1, ← hm_eq, zpow_natCast]
      obtain ⟨m, hm⟩ := hpos_pow
      have hxm : x = α ^ m := by
        have := congrArg Units.val hm
        simpa [u, α, Units.val_pow_eq_pow_val] using this.symm
      rw [hxm]
      exact Subalgebra.pow_mem _ hα_mem m
  -- Build a ZMod 2-linear isomorphism AdjoinRoot (minpoly (ZMod 2) α) ≃ₗ[ZMod 2] GaloisField 2 n!
  have hdeg : (minpoly (ZMod 2) α).natDegree = n := by
    let φ : AdjoinRoot (minpoly (ZMod 2) α) →ₐ[ZMod 2] GaloisField 2 n :=
      AdjoinRoot.liftAlgHom (minpoly (ZMod 2) α) (Algebra.ofId (ZMod 2) (GaloisField 2 n)) α
        (minpoly.aeval (ZMod 2) α)
    have hinj : Function.Injective φ := φ.toRingHom.injective
    have hsurj : Function.Surjective φ := by
      intro x
      have hx : x ∈ Algebra.adjoin (ZMod 2) ({α} : Set (GaloisField 2 n)) := by
        rw [hadj]; exact Algebra.mem_top
      have hle : Algebra.adjoin (ZMod 2) ({α} : Set (GaloisField 2 n)) ≤ φ.range := by
        refine Algebra.adjoin_le ?_
        rintro _ rfl
        exact ⟨AdjoinRoot.root (minpoly (ZMod 2) α), AdjoinRoot.liftAlgHom_root _ _ _ _⟩
      exact hle hx
    let eIso : AdjoinRoot (minpoly (ZMod 2) α) ≃ₗ[ZMod 2] GaloisField 2 n :=
      LinearEquiv.ofBijective φ.toLinearMap ⟨hinj, hsurj⟩
    have hfr1 : Module.finrank (ZMod 2) (AdjoinRoot (minpoly (ZMod 2) α)) = n := by
      rw [eIso.finrank_eq, hfin]
    have hfr2 : Module.finrank (ZMod 2) (AdjoinRoot (minpoly (ZMod 2) α)) =
        (minpoly (ZMod 2) α).natDegree := by
      let pb := AdjoinRoot.powerBasis hirred.ne_zero
      rw [pb.finrank, AdjoinRoot.powerBasis_dim hirred.ne_zero]
    omega
  -- Read off the low n coefficients of minpoly (ZMod 2) α into pLow : Fin n → Bool!
  let pLow : Fin n → Bool := fun j => z2ToBool ((minpoly (ZMod 2) α).coeff j.val)
  refine ⟨pLow, ?_⟩
  have hpoly_eq : monicPolyOfBits pLow = minpoly (ZMod 2) α := by
    ext k
    unfold monicPolyOfBits
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    have hsum_coeff : (∑ j : Fin n, Polynomial.C (boolToZ2 (pLow j)) * Polynomial.X ^ j.val).coeff k =
        ∑ j : Fin n, (Polynomial.C (boolToZ2 (pLow j)) * Polynomial.X ^ j.val).coeff k :=
      map_sum (Polynomial.lcoeff (ZMod 2) k) _ _
    rw [hsum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k < n
    · have hne : k ≠ n := by omega
      simp only [hne, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
      · simp [pLow, boolToZ2_z2ToBool]
      · intro j _ hj
        have hjk : k ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [hjk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hsum0 : ∑ j : Fin n, (if k = j.val then boolToZ2 (pLow j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hjk : k ≠ j.val := by omega
        simp [hjk]
      rw [hsum0, add_zero]
      by_cases hkn : k = n
      · simp only [hkn, ↓reduceIte]
        have hc : (minpoly (ZMod 2) α).leadingCoeff = (minpoly (ZMod 2) α).coeff n := by
          unfold Polynomial.leadingCoeff
          exact congrArg (fun d => (minpoly (ZMod 2) α).coeff d) hdeg
        exact hmonic.leadingCoeff.symm.trans hc
      · simp only [hkn, ↓reduceIte]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  rwa [hpoly_eq]

/-- **Prime-Degree Rabin Irreducibility Criterion over `𝔽_2` (`irreducible_of_prime_deg_rabin`):**
A monic polynomial `p : Polynomial (ZMod 2)` of prime degree `n` is irreducible over `𝔽_2`
if `p.eval 0 ≠ 0`, `p.eval 1 ≠ 0`, and `p ∣ X^(2^n) + X`! -/
theorem irreducible_of_prime_deg_rabin (p : Polynomial (ZMod 2))
    (hmonic : p.Monic) (hprime : Nat.Prime p.natDegree)
    (he0 : p.eval 0 ≠ 0) (he1 : p.eval 1 ≠ 0)
    (hdvd : p ∣ Polynomial.X ^ (2 ^ p.natDegree) + Polynomial.X) :
    Irreducible p := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set n := p.natDegree
  have hdeg_pos : 0 < p.degree := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero]
    exact WithBot.coe_lt_coe.mpr hprime.pos
  obtain ⟨q, hq_irred, hq_dvd⟩ := Polynomial.exists_irreducible_of_degree_pos hdeg_pos
  have hq_ne : q ≠ 0 := hq_irred.ne_zero
  have hq_dvd_X : q ∣ Polynomial.X ^ (2 ^ n) + Polynomial.X := dvd_trans hq_dvd hdvd
  let a := q.natDegree
  have hq_deg_pos : 1 ≤ a := by
    by_contra h0
    have hd0 : q.natDegree = 0 := by dsimp [a] at h0; omega
    have hq_unit : IsUnit q := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      have hc0 : q.coeff 0 ≠ 0 := by
        intro hc; apply hq_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc, map_zero]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
    exact hq_irred.not_isUnit hq_unit
  have ha_ne_one : a ≠ 1 := by
    intro ha1
    have hq_eq : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)
    have hc1 : q.coeff 1 = 1 := by
      have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
      have : q.coeff 1 ≠ 0 := by rwa [← ha1]
      rcases z2_eq_zero_or_one (q.coeff 1) with h0 | h1
      · exact absurd h0 this
      · exact h1
    rcases z2_eq_zero_or_one (q.coeff 0) with hc0 | hc0
    · have h0 : q.eval 0 = 0 := by rw [hq_eq, hc1, hc0]; simp
      rcases hq_dvd with ⟨r, rfl⟩
      exact he0 (by simp [h0])
    · have h1 : q.eval 1 = 0 := by
        rw [hq_eq, hc1, hc0]; simp; exact (show (1 : ZMod 2) + 1 = 0 by rfl)
      rcases hq_dvd with ⟨r, rfl⟩
      exact he1 (by simp [h1])
  have : Fact (Irreducible q) := ⟨hq_irred⟩
  let Kq := AdjoinRoot q
  let pb : PowerBasis (ZMod 2) Kq := AdjoinRoot.powerBasis hq_ne
  let _ : Fintype Kq := Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.symm.toEquiv
  have hKq_finrank : Module.finrank (ZMod 2) Kq = a := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim hq_ne]
  have hKq_card : Fintype.card Kq = 2 ^ a := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Kq), ZMod.card, hKq_finrank]
  have hα_fix : (AdjoinRoot.root q) ^ (2 ^ n) = AdjoinRoot.root q := by
    rcases hq_dvd_X with ⟨s, hs⟩
    have h0 : Polynomial.aeval (AdjoinRoot.root q)
        ((Polynomial.X ^ (2 ^ n) + Polynomial.X : Polynomial (ZMod 2))) = 0 := by
      rw [hs, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simp only [map_add, map_pow, Polynomial.aeval_X] at h0
    have hneg := neg_eq_self_K (K := Kq) (AdjoinRoot.root q)
    exact (eq_neg_of_add_eq_zero_left h0).trans hneg
  have hall_fix : ∀ x : Kq, x ^ (2 ^ n) = x := by
    intro x
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← AdjoinRoot.aeval_eq]
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
        rw [map_add, add_pow_two_pow_K, ih₁, ih₂]
    | monomial k c =>
        rw [Polynomial.aeval_monomial, mul_pow, ← pow_mul, mul_comm k (2 ^ n), pow_mul, hα_fix]
        have hc : (algebraMap (ZMod 2) Kq c) ^ (2 ^ n) = algebraMap (ZMod 2) Kq c := by
          have h2n : (2 : ℕ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
          fin_cases c
          · change (algebraMap (ZMod 2) Kq 0) ^ (2 ^ n) = algebraMap (ZMod 2) Kq 0
            rw [map_zero, zero_pow h2n]
          · change (algebraMap (ZMod 2) Kq 1) ^ (2 ^ n) = algebraMap (ZMod 2) Kq 1
            rw [map_one, one_pow]
        rw [hc]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kqˣ)
  have hord : orderOf g = 2 ^ a - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hKq_card]
  have hg_pow : g ^ (2 ^ n - 1) = 1 := by
    apply Units.ext
    have h1 : (g : Kq) ^ (2 ^ n) = (g : Kq) := hall_fix (g : Kq)
    have h2 : (g : Kq) ^ (2 ^ n - 1) * (g : Kq) = 1 * (g : Kq) := by
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow n 2 (by norm_num))]
      exact h1
    simpa [Units.val_pow_eq_pow_val] using mul_right_cancel₀ g.ne_zero h2
  have hdvd_pow : (2 ^ a - 1) ∣ (2 ^ n - 1) := by
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one hg_pow
  have ha_dvd_n : a ∣ n := by
    have hmod_dvd : (2 ^ a - 1) ∣ (2 ^ (n % a) - 1) := by
      have hdiv : n = a * (n / a) + n % a := (Nat.div_add_mod n a).symm
      have hpow_mod : 2 ^ n ≡ 2 ^ (n % a) [MOD (2 ^ a - 1)] := by
        conv_lhs => rw [hdiv, pow_add, pow_mul]
        have hbase : 2 ^ a ≡ 1 [MOD (2 ^ a - 1)] := by
          rw [Nat.ModEq]
          have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
          have h2a : 2 ^ a = (2 ^ a - 1) + 1 := (Nat.sub_add_cancel h1).symm
          conv_lhs => arg 1; rw [h2a]
          rw [Nat.add_mod_left]
        simpa using (hbase.pow (n / a)).mul_right (2 ^ (n % a))
      have h1 : 2 ^ n ≡ 1 [MOD (2 ^ a - 1)] := by
        rcases hdvd_pow with ⟨k, hk⟩
        have : 2 ^ n = (2 ^ a - 1) * k + 1 := by
          have := Nat.one_le_pow n 2 (by norm_num); omega
        rw [Nat.ModEq, this, Nat.mul_add_mod_self_left]
      have h2 : 2 ^ (n % a) ≡ 1 [MOD (2 ^ a - 1)] := hpow_mod.symm.trans h1
      have hge1 : 1 ≤ 2 ^ (n % a) := Nat.one_le_pow _ 2 (by norm_num)
      exact (Nat.modEq_iff_dvd' hge1).mp h2.symm
    have hrem_lt : n % a < a := Nat.mod_lt n (by omega)
    have hlt_pow : 2 ^ (n % a) - 1 < 2 ^ a - 1 := by
      have hlt2 := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hrem_lt
      have h1a := Nat.one_le_pow a 2 (by norm_num)
      have h1r := Nat.one_le_pow (n % a) 2 (by norm_num)
      omega
    have hzero : 2 ^ (n % a) - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hmod_dvd hlt_pow
    have hrem0 : n % a = 0 := by
      by_contra hne
      have : 2 ≤ 2 ^ (n % a) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n % a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact Nat.dvd_of_mod_eq_zero hrem0
  have ha_eq_n : a = n := by
    rcases hprime.eq_one_or_self_of_dvd a ha_dvd_n with h1 | heq
    · exact absurd h1 ha_ne_one
    · exact heq
  rcases hq_dvd with ⟨r, hr⟩
  have hr_ne : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact hmonic.ne_zero hr
  have hr_deg : r.natDegree = 0 := by
    have hdeg := Polynomial.natDegree_mul hq_ne hr_ne
    rw [← hr] at hdeg
    change n = a + r.natDegree at hdeg
    omega
  have hr_unit : IsUnit r := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg]
    have hc : r.coeff 0 ≠ 0 := by
      intro h0
      apply hr_ne
      rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg, h0, map_zero]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  rw [hr]
  exact Associated.irreducible ⟨hr_unit.unit, by simp⟩ hq_irred

/-- Characteristic-2 cancellation in `Polynomial (ZMod 2)`: `f + f = 0`. -/
lemma z2Poly_add_self (f : Polynomial (ZMod 2)) : f + f = 0 := by
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_zero]
  rcases z2_eq_zero_or_one (f.coeff k) with h | h <;> rw [h] <;> rfl

/-- Characteristic-2 Frobenius squaring congruence modulo `p`: `p ∣ a + b → p ∣ a^2 + b^2`. -/
lemma z2Poly_dvd_sq {p a b : Polynomial (ZMod 2)} (h : p ∣ a + b) : p ∣ a ^ 2 + b ^ 2 := by
  have hsq : a ^ 2 + b ^ 2 = (a + b) ^ 2 := by
    have h2 : a * b + a * b = 0 := z2Poly_add_self (a * b)
    calc a ^ 2 + b ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by rw [h2, add_zero]
      _ = (a + b) ^ 2 := by ring
  rw [hsq]
  exact dvd_pow h (by norm_num)

/-- Characteristic-2 congruence transitivity modulo `p`: `p ∣ a + b → p ∣ b + c → p ∣ a + c`. -/
lemma z2Poly_dvd_trans {p a b c : Polynomial (ZMod 2)}
    (h1 : p ∣ a + b) (h2 : p ∣ b + c) : p ∣ a + c := by
  have heq : a + c = (a + b) + (b + c) := by
    calc a + c = a + (b + b) + c := by rw [z2Poly_add_self b, add_zero]
      _ = (a + b) + (b + c) := by ring
  rw [heq]
  exact dvd_add h1 h2

/-- Concrete bit-vector encoding of `X^5 + X^2 + 1` over `𝔽_2` (100% computable!). -/
def pLow5 : Fin 5 → Bool := fun j => decide (j.val = 2 ∨ j.val = 0)

/-- Concrete bit-vector encoding of `X^7 + X + 1` over `𝔽_2` (100% computable!). -/
def pLow7 : Fin 7 → Bool := fun j => decide (j.val = 1 ∨ j.val = 0)

lemma monicPolyOfBits_pLow5 :
    monicPolyOfBits pLow5 = Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 := by
  unfold monicPolyOfBits
  rw [Fin.sum_univ_five]
  simp [pLow5, boolToZ2]
  ring

lemma monicPolyOfBits_pLow7 :
    monicPolyOfBits pLow7 = Polynomial.X ^ 7 + Polynomial.X + 1 := by
  unfold monicPolyOfBits
  rw [Fin.sum_univ_seven]
  simp [pLow7, boolToZ2]
  ring

/-- **Kernel-Verified Irreducibility Witness #1 (`irreducible_pLow5`):**
`X^5 + X^2 + 1` is irreducible over `𝔽_2` (proved via `irreducible_of_prime_deg_rabin`,
pure kernel algebra). -/
theorem irreducible_pLow5 : Irreducible (monicPolyOfBits pLow5) := by
  have hmonic : (monicPolyOfBits pLow5).Monic := monicPolyOfBits_monic pLow5
  have hdeg : (monicPolyOfBits pLow5).natDegree = 5 := monicPolyOfBits_natDegree pLow5
  apply irreducible_of_prime_deg_rabin _ hmonic (by rw [hdeg]; norm_num)
  · rw [monicPolyOfBits_pLow5]; simp
  · rw [monicPolyOfBits_pLow5]; simp; exact (show (1 : ZMod 2) + 1 + 1 ≠ 0 by decide)
  · rw [hdeg, monicPolyOfBits_pLow5]
    set X := (Polynomial.X : Polynomial (ZMod 2))
    set p := X ^ 5 + X ^ 2 + 1
    have h5 : p ∣ X ^ 5 + (X ^ 2 + 1) := by
      refine ⟨1, ?_⟩; dsimp [p]; ring
    have h8 : p ∣ X ^ 8 + (X ^ 3 + X ^ 2 + 1) := by
      have ha : p ∣ X ^ 8 + (X ^ 5 + X ^ 3) := by
        have := dvd_mul_of_dvd_right h5 (X ^ 3)
        convert this using 1; ring
      have hb : p ∣ (X ^ 5 + X ^ 3) + (X ^ 3 + X ^ 2 + 1) := by
        have heq : (X ^ 5 + X ^ 3) + (X ^ 3 + X ^ 2 + 1) = X ^ 5 + (X ^ 2 + 1) := by
          calc (X ^ 5 + X ^ 3) + (X ^ 3 + X ^ 2 + 1)
              = X ^ 5 + (X ^ 3 + X ^ 3) + (X ^ 2 + 1) := by ring
            _ = X ^ 5 + (X ^ 2 + 1) := by rw [z2Poly_add_self, add_zero]
        rw [heq]; exact h5
      exact z2Poly_dvd_trans ha hb
    have h6 : p ∣ X ^ 6 + (X ^ 3 + X) := by
      have := dvd_mul_of_dvd_right h5 X
      convert this using 1; ring
    have h16 : p ∣ X ^ 16 + (X ^ 4 + X ^ 3 + X + 1) := by
      have hsq : p ∣ (X ^ 8) ^ 2 + (X ^ 3 + X ^ 2 + 1) ^ 2 := z2Poly_dvd_sq h8
      have hs1 : (X ^ 8) ^ 2 = X ^ 16 := by ring
      have hs2 : (X ^ 3 + X ^ 2 + 1) ^ 2 = X ^ 6 + X ^ 4 + 1 := by
        have h2a := z2Poly_add_self (X ^ 5)
        have h2b := z2Poly_add_self (X ^ 3)
        have h2c := z2Poly_add_self (X ^ 2)
        calc (X ^ 3 + X ^ 2 + 1) ^ 2
            = X ^ 6 + X ^ 4 + 1 + (X ^ 5 + X ^ 5) + (X ^ 3 + X ^ 3) + (X ^ 2 + X ^ 2) := by ring
          _ = X ^ 6 + X ^ 4 + 1 := by rw [h2a, h2b, h2c, add_zero, add_zero, add_zero]
      rw [hs1, hs2] at hsq
      have hred : p ∣ (X ^ 6 + X ^ 4 + 1) + (X ^ 4 + X ^ 3 + X + 1) := by
        have heq : (X ^ 6 + X ^ 4 + 1) + (X ^ 4 + X ^ 3 + X + 1) = X ^ 6 + (X ^ 3 + X) := by
          calc (X ^ 6 + X ^ 4 + 1) + (X ^ 4 + X ^ 3 + X + 1)
              = X ^ 6 + (X ^ 3 + X) + (X ^ 4 + X ^ 4) + (1 + 1) := by ring
            _ = X ^ 6 + (X ^ 3 + X) := by rw [z2Poly_add_self, z2Poly_add_self, add_zero, add_zero]
        rw [heq]; exact h6
      exact z2Poly_dvd_trans hsq hred
    have h32 : p ∣ X ^ 32 + X := by
      have hsq : p ∣ (X ^ 16) ^ 2 + (X ^ 4 + X ^ 3 + X + 1) ^ 2 := z2Poly_dvd_sq h16
      have hs1 : (X ^ 16) ^ 2 = X ^ 32 := by ring
      have hs2 : (X ^ 4 + X ^ 3 + X + 1) ^ 2 = X ^ 8 + X ^ 6 + X ^ 2 + 1 := by
        calc (X ^ 4 + X ^ 3 + X + 1) ^ 2
            = X ^ 8 + X ^ 6 + X ^ 2 + 1 +
              (X ^ 7 + X ^ 7) + (X ^ 5 + X ^ 5) + ((X ^ 4 + X ^ 4) + (X ^ 4 + X ^ 4)) +
              (X ^ 3 + X ^ 3) + (X + X) := by ring
          _ = X ^ 8 + X ^ 6 + X ^ 2 + 1 := by
              simp only [z2Poly_add_self, add_zero]
      rw [hs1, hs2] at hsq
      have hred : p ∣ (X ^ 8 + X ^ 6 + X ^ 2 + 1) + X := by
        have heq : (X ^ 8 + X ^ 6 + X ^ 2 + 1) + X =
            (X ^ 8 + (X ^ 3 + X ^ 2 + 1)) + (X ^ 6 + (X ^ 3 + X)) := by
          calc (X ^ 8 + X ^ 6 + X ^ 2 + 1) + X
              = (X ^ 8 + X ^ 6 + X ^ 2 + 1) + X + (X ^ 3 + X ^ 3) := by rw [z2Poly_add_self, add_zero]
            _ = (X ^ 8 + (X ^ 3 + X ^ 2 + 1)) + (X ^ 6 + (X ^ 3 + X)) := by ring
        rw [heq]; exact dvd_add h8 h6
      exact z2Poly_dvd_trans hsq hred
    simpa only [show 2 ^ 5 = 32 by norm_num] using h32

/-- **Kernel-Verified Irreducibility Witness #2 (`irreducible_pLow7`):**
`X^7 + X + 1` is irreducible over `𝔽_2` (proved via `irreducible_of_prime_deg_rabin`,
pure kernel algebra). -/
theorem irreducible_pLow7 : Irreducible (monicPolyOfBits pLow7) := by
  have hmonic : (monicPolyOfBits pLow7).Monic := monicPolyOfBits_monic pLow7
  have hdeg : (monicPolyOfBits pLow7).natDegree = 7 := monicPolyOfBits_natDegree pLow7
  apply irreducible_of_prime_deg_rabin _ hmonic (by rw [hdeg]; norm_num)
  · rw [monicPolyOfBits_pLow7]; simp
  · rw [monicPolyOfBits_pLow7]; simp; exact (show (1 : ZMod 2) + 1 + 1 ≠ 0 by decide)
  · rw [hdeg, monicPolyOfBits_pLow7]
    set X := (Polynomial.X : Polynomial (ZMod 2))
    set p := X ^ 7 + X + 1
    have h7 : p ∣ X ^ 7 + (X + 1) := ⟨1, by dsimp [p]; ring⟩
    have h8 : p ∣ X ^ 8 + (X ^ 2 + X) := by
      have := dvd_mul_of_dvd_right h7 X
      convert this using 1; ring
    have h16 : p ∣ X ^ 16 + (X ^ 4 + X ^ 2) := by
      have hsq := z2Poly_dvd_sq h8
      have hs1 : (X ^ 8) ^ 2 = X ^ 16 := by ring
      have hs2 : (X ^ 2 + X) ^ 2 = X ^ 4 + X ^ 2 := by
        calc (X ^ 2 + X) ^ 2 = X ^ 4 + X ^ 2 + (X ^ 3 + X ^ 3) := by ring
          _ = X ^ 4 + X ^ 2 := by rw [z2Poly_add_self, add_zero]
      rwa [hs1, hs2] at hsq
    have h32 : p ∣ X ^ 32 + (X ^ 4 + X ^ 2 + X) := by
      have hsq := z2Poly_dvd_sq h16
      have hs1 : (X ^ 16) ^ 2 = X ^ 32 := by ring
      have hs2 : (X ^ 4 + X ^ 2) ^ 2 = X ^ 8 + X ^ 4 := by
        calc (X ^ 4 + X ^ 2) ^ 2 = X ^ 8 + X ^ 4 + (X ^ 6 + X ^ 6) := by ring
          _ = X ^ 8 + X ^ 4 := by rw [z2Poly_add_self, add_zero]
      rw [hs1, hs2] at hsq
      have hred : p ∣ (X ^ 8 + X ^ 4) + (X ^ 4 + X ^ 2 + X) := by
        have heq : (X ^ 8 + X ^ 4) + (X ^ 4 + X ^ 2 + X) = X ^ 8 + (X ^ 2 + X) := by
          calc (X ^ 8 + X ^ 4) + (X ^ 4 + X ^ 2 + X)
              = X ^ 8 + (X ^ 2 + X) + (X ^ 4 + X ^ 4) := by ring
            _ = X ^ 8 + (X ^ 2 + X) := by rw [z2Poly_add_self, add_zero]
        rw [heq]; exact h8
      exact z2Poly_dvd_trans hsq hred
    have h64 : p ∣ X ^ 64 + (X ^ 4 + X) := by
      have hsq := z2Poly_dvd_sq h32
      have hs1 : (X ^ 32) ^ 2 = X ^ 64 := by ring
      have hs2 : (X ^ 4 + X ^ 2 + X) ^ 2 = X ^ 8 + X ^ 4 + X ^ 2 := by
        calc (X ^ 4 + X ^ 2 + X) ^ 2
            = X ^ 8 + X ^ 4 + X ^ 2 + (X ^ 6 + X ^ 6) + (X ^ 5 + X ^ 5) + (X ^ 3 + X ^ 3) := by ring
          _ = X ^ 8 + X ^ 4 + X ^ 2 := by simp only [z2Poly_add_self, add_zero]
      rw [hs1, hs2] at hsq
      have hred : p ∣ (X ^ 8 + X ^ 4 + X ^ 2) + (X ^ 4 + X) := by
        have heq : (X ^ 8 + X ^ 4 + X ^ 2) + (X ^ 4 + X) = X ^ 8 + (X ^ 2 + X) := by
          calc (X ^ 8 + X ^ 4 + X ^ 2) + (X ^ 4 + X)
              = X ^ 8 + (X ^ 2 + X) + (X ^ 4 + X ^ 4) := by ring
            _ = X ^ 8 + (X ^ 2 + X) := by rw [z2Poly_add_self, add_zero]
        rw [heq]; exact h8
      exact z2Poly_dvd_trans hsq hred
    have h128 : p ∣ X ^ 128 + X := by
      have hsq := z2Poly_dvd_sq h64
      have hs1 : (X ^ 64) ^ 2 = X ^ 128 := by ring
      have hs2 : (X ^ 4 + X) ^ 2 = X ^ 8 + X ^ 2 := by
        calc (X ^ 4 + X) ^ 2 = X ^ 8 + X ^ 2 + (X ^ 5 + X ^ 5) := by ring
          _ = X ^ 8 + X ^ 2 := by rw [z2Poly_add_self, add_zero]
      rw [hs1, hs2] at hsq
      have hred : p ∣ (X ^ 8 + X ^ 2) + X := by
        have heq : (X ^ 8 + X ^ 2) + X = X ^ 8 + (X ^ 2 + X) := by ring
        rw [heq]; exact h8
      exact z2Poly_dvd_trans hsq hred
    simpa only [show 2 ^ 7 = 128 by norm_num] using h128

/-- **Asymptotic `(4 - 1/K) N` Theorem for the Computable Bit-Vector Evaluator
(`explicit_computable_bskBits_asymptotic_4n_sub_4_5`):**
For every `K ≥ 1`, there exists `N₀` such that for all `N ≥ N₀`, there exist a prime `n` and
natural numbers `r`, `t` with `r * n ≤ N` and a bit-vector modulus `pLow : Fin n → Bool`
(irreducible `monicPolyOfBits pLow`) such that every unrestricted full-16-gate `B_2` circuit
computing `padBoolFn hMN (bskFnBits pLow r t)` satisfies `(4 * K - 1) * N ≤ K * C.size`.
(Parameters and modulus are quantified existentially; no uniform polynomial-time selector or
formal Turing-machine runtime bound is formalized.) -/
theorem explicit_computable_bskBits_asymptotic_4n_sub_4_5 :
    ∀ K : ℕ, 1 ≤ K → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ (n r t : ℕ) (hMN : r * n ≤ N) (pLow : Fin n → Bool),
        Nat.Prime n ∧ Irreducible (monicPolyOfBits pLow) ∧
        let f : (Fin N → Bool) → Bool := padBoolFn hMN (bskFnBits pLow r t)
        ∀ C : B2Circuit N 1, (∀ x, C.eval x 0 = f x) →
          (4 * K - 1) * N ≤ K * C.size := by
  intro K hK
  let s₀ : ℕ := 5 * (Nat.log 2 K + 16)
  refine ⟨2 ^ s₀, fun N hN => ?_⟩
  have hNpos : 1 ≤ N := le_trans (Nat.one_le_pow s₀ 2 (by norm_num)) hN
  let s : ℕ := Nat.log 2 N
  have hs_ge : s₀ ≤ s := Nat.le_log_of_pow_le (by norm_num) hN
  have hN_lo : 2 ^ s ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_hi : N < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  let q : ℕ := s / 5
  have hq_ge : Nat.log 2 K + 16 ≤ q := by dsimp only [q, s₀] at *; omega
  have h5q_le : 5 * q ≤ s := Nat.mul_div_le s 5
  have hs_lt : s < 5 * q + 5 := by dsimp only [q]; omega
  let m : ℕ := 2 ^ (3 * q)
  have hm_ne : m ≠ 0 := pow_ne_zero (3 * q) (by norm_num)
  obtain ⟨n, hn_prime, hm_lt_n, hn_le_2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm_ne
  obtain ⟨pLow, hp_irred⟩ := exists_irred_monicPolyOfBits n hn_prime.one_le
  let r : ℕ := N / n
  let t : ℕ := Nat.sqrt r
  have hMN : r * n ≤ N := Nat.div_mul_le_self N n
  have hq10 : 10 ≤ q := by omega
  have hr_lo : 2 ^ (2 * q - 1) ≤ r := by
    refine (Nat.le_div_iff_mul_le hn_prime.pos).mpr ?_
    calc 2 ^ (2 * q - 1) * n ≤ 2 ^ (2 * q - 1) * (2 * 2 ^ (3 * q)) :=
          Nat.mul_le_mul_left _ hn_le_2m
      _ = 2 ^ (2 * q - 1 + 1 + 3 * q) := by rw [← pow_succ', ← pow_add]; ring
      _ = 2 ^ (5 * q) := by congr 1; omega
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) h5q_le
      _ ≤ N := hN_lo
  have hr_hi : r < 2 ^ (2 * q + 5) := by
    refine (Nat.div_lt_iff_lt_mul hn_prime.pos).mpr ?_
    calc N < 2 ^ (s + 1) := hN_hi
      _ ≤ 2 ^ (5 * q + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ (2 * q + 5) * 2 ^ (3 * q) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (2 * q + 5) * n := Nat.mul_le_mul_left _ (le_of_lt hm_lt_n)
  have hrn : r ≤ n := by
    have hpow : 2 ^ (2 * q + 5) ≤ 2 ^ (3 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have ht_lo : 2 ^ (q - 1) ≤ t := by
    refine Nat.le_sqrt.mpr ?_
    calc 2 ^ (q - 1) * 2 ^ (q - 1) = 2 ^ (2 * q - 2) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (2 * q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ r := hr_lo
  have ht_hi : t ≤ 2 ^ (q + 3) := by
    calc t = Nat.sqrt r := rfl
      _ ≤ Nat.sqrt (2 ^ (q + 3) * 2 ^ (q + 3)) := Nat.sqrt_le_sqrt (by
            calc r ≤ 2 ^ (2 * q + 5) := le_of_lt hr_hi
              _ ≤ 2 ^ (2 * q + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ = 2 ^ (q + 3) * 2 ^ (q + 3) := by rw [← pow_add]; congr 1; omega)
      _ = 2 ^ (q + 3) := Nat.sqrt_eq (2 ^ (q + 3))
  have ht1 : 1 ≤ t := le_trans (Nat.one_le_pow (q - 1) 2 (by norm_num)) ht_lo
  have htr : t ≤ r := Nat.sqrt_le_self r
  refine ⟨n, r, t, hMN, pLow, hn_prime, hp_irred, fun C hcomp => ?_⟩
  have hdisp := isAffineDisperser_pad hMN (bskFnBits_isAffineDisperser hn_prime ht1 htr hrn pLow hp_irred)
  have h4n := affineDisperser_b2_size_ge_4n_minus_8d hdisp C hcomp
  have hrem_lt : N - r * n < n := by
    have hdm : n * (N / n) + N % n = N := Nat.div_add_mod N n
    have hmod : N % n < n := Nat.mod_lt N hn_prime.pos
    have hcomm : r * n = n * (N / n) := Nat.mul_comm (N / n) n
    omega
  have h1_c1 : (t - 1) * n ≤ 2 ^ (4 * q + 4) := by
    calc (t - 1) * n ≤ t * n := Nat.mul_le_mul_right n (Nat.sub_le t 1)
      _ ≤ 2 ^ (q + 3) * (2 * 2 ^ (3 * q)) := Nat.mul_le_mul ht_hi hn_le_2m
      _ = 2 ^ (4 * q + 4) := by rw [← pow_succ', ← pow_add]; congr 1; omega
  have h2_c1 : (r - t + 1) * (r + t - 2) / 2 ≤ 2 ^ (4 * q + 10) := by
    have hmul : (r - t + 1) * (r + t - 2) ≤ 2 ^ (4 * q + 11) := by
      calc (r - t + 1) * (r + t - 2)
          ≤ r * (2 * r) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ 2 ^ (2 * q + 5) * (2 * 2 ^ (2 * q + 5)) :=
            Nat.mul_le_mul (le_of_lt hr_hi) (Nat.mul_le_mul_left 2 (le_of_lt hr_hi))
        _ = 2 ^ (4 * q + 11) := by rw [← pow_succ', ← pow_add]; congr 1; omega
    exact Nat.div_le_of_le_mul (by calc (r - t + 1) * (r + t - 2) ≤ 2 ^ (4 * q + 11) := hmul
      _ = 2 * 2 ^ (4 * q + 10) := by rw [← pow_succ'])
  have h1_c2 : r * (r + 1) / 2 ≤ 2 ^ (4 * q + 10) := by
    have hmul : r * (r + 1) ≤ 2 ^ (4 * q + 11) := by
      calc r * (r + 1) ≤ r * (2 * r) := Nat.mul_le_mul_left r (by omega)
        _ ≤ 2 ^ (2 * q + 5) * (2 * 2 ^ (2 * q + 5)) :=
            Nat.mul_le_mul (le_of_lt hr_hi) (Nat.mul_le_mul_left 2 (le_of_lt hr_hi))
        _ = 2 ^ (4 * q + 11) := by rw [← pow_succ', ← pow_add]; congr 1; omega
    exact Nat.div_le_of_le_mul (by calc r * (r + 1) ≤ 2 ^ (4 * q + 11) := hmul
      _ = 2 * 2 ^ (4 * q + 10) := by rw [← pow_succ'])
  have hdiv_nt : (n - 2) / t ≤ 2 ^ (2 * q + 2) := by
    refine Nat.div_le_of_le_mul ?_
    calc n - 2 ≤ n := Nat.sub_le n 2
      _ ≤ 2 * 2 ^ (3 * q) := hn_le_2m
      _ = 2 ^ (q - 1) * 2 ^ (2 * q + 2) := by rw [← pow_succ', ← pow_add]; congr 1; omega
      _ ≤ t * 2 ^ (2 * q + 2) := Nat.mul_le_mul_right _ ht_lo
  have h2_c2 : (r - t) * ((n - 2) / t) ≤ 2 ^ (4 * q + 7) := by
    calc (r - t) * ((n - 2) / t)
        ≤ r * 2 ^ (2 * q + 2) := Nat.mul_le_mul (Nat.sub_le r t) hdiv_nt
      _ ≤ 2 ^ (2 * q + 5) * 2 ^ (2 * q + 2) := Nat.mul_le_mul_right _ (le_of_lt hr_hi)
      _ = 2 ^ (4 * q + 7) := by rw [← pow_add]; congr 1; omega
  have hn_le_4q : n ≤ 2 ^ (4 * q) := by
    calc n ≤ 2 * 2 ^ (3 * q) := hn_le_2m
      _ = 2 ^ (3 * q + 1) := by rw [← pow_succ']
      _ ≤ 2 ^ (4 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD_le : bskDimTight n r t + (N - r * n) ≤ 2 ^ (4 * q + 12) := by
    have hp4 : 2 ^ (4 * q + 4) ≤ 2 ^ (4 * q + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp7 : 2 ^ (4 * q + 7) ≤ 2 ^ (4 * q + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp0 : 2 ^ (4 * q) ≤ 2 ^ (4 * q + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp12 : 2 ^ (4 * q + 12) = 4 * 2 ^ (4 * q + 10) := by
      have : 4 = 2 ^ 2 := by norm_num
      rw [this, ← pow_add]; congr 1; omega
    have h1ge : 1 ≤ 2 ^ (4 * q + 10) := Nat.one_le_pow _ 2 (by norm_num)
    unfold bskDimTight
    omega
  have hK_lt : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
  have h8KD : 8 * K * (bskDimTight n r t + (N - r * n)) ≤ N := by
    calc 8 * K * (bskDimTight n r t + (N - r * n))
        ≤ 8 * K * 2 ^ (4 * q + 12) := Nat.mul_le_mul_left _ hD_le
      _ ≤ 8 * 2 ^ (Nat.log 2 K + 1) * 2 ^ (4 * q + 12) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (le_of_lt hK_lt))
      _ = 2 ^ (Nat.log 2 K + 4 * q + 16) := by
          have : (8 : ℕ) = 2 ^ 3 := by norm_num
          rw [this, ← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (5 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) h5q_le
      _ ≤ N := hN_lo
  have hmulK : 4 * K * N ≤ K * C.size + 8 * K * (bskDimTight n r t + (N - r * n)) := by
    have := Nat.mul_le_mul_left K h4n
    calc 4 * K * N = K * (4 * N) := by ring
      _ ≤ K * (C.size + 8 * (bskDimTight n r t + (N - r * n))) := this
      _ = K * C.size + 8 * K * (bskDimTight n r t + (N - r * n)) := by ring
  have hsubN : (4 * K - 1) * N + N = 4 * K * N := by
    have : 1 ≤ 4 * K := by omega
    calc (4 * K - 1) * N + N = (4 * K - 1 + 1) * N := by ring
      _ = 4 * K * N := by rw [Nat.sub_add_cancel this]
  omega

/-- **EXPLICIT `4N - O(N^{4/5})` DEFICIT THEOREM (`explicit_computable_bskBits_4n_sub_n45`):**
For every `N ≥ 2^50`, there exist a prime `n`, natural numbers `r`, `t` with `r * n ≤ N` (the
proof's constructed witnesses internally satisfy `1 ≤ t ≤ r ≤ n`), and a bit-vector modulus
`pLow : Fin n → Bool` with irreducible `monicPolyOfBits pLow` such that every unrestricted
full-16-gate `B_2` circuit computing `padBoolFn hMN (bskFnBits pLow r t)` satisfies
`4 * N ≤ C.size + 2 ^ 15 * 2 ^ (4 * (Nat.log 2 N / 5))` (where `(2 ^ (4 * (Nat.log 2 N / 5))) ^ 5 ≤ N ^ 4`,
i.e., size deficit `≤ 2^15 · N^{4/5}`). -/
theorem explicit_computable_bskBits_4n_sub_n45 :
    ∀ N : ℕ, 2 ^ 50 ≤ N →
      ∃ (n r t : ℕ) (hMN : r * n ≤ N) (pLow : Fin n → Bool),
        Nat.Prime n ∧ Irreducible (monicPolyOfBits pLow) ∧
        let f : (Fin N → Bool) → Bool := padBoolFn hMN (bskFnBits pLow r t)
        ∀ C : B2Circuit N 1, (∀ x, C.eval x 0 = f x) →
          4 * N ≤ C.size + 2 ^ 15 * 2 ^ (4 * (Nat.log 2 N / 5)) ∧
          (2 ^ (4 * (Nat.log 2 N / 5))) ^ 5 ≤ N ^ 4 := by
  intro N hN
  have hNpos : 1 ≤ N := le_trans (Nat.one_le_pow 50 2 (by norm_num)) hN
  let s : ℕ := Nat.log 2 N
  have hs_ge : 50 ≤ s := Nat.le_log_of_pow_le (by norm_num) hN
  have hN_lo : 2 ^ s ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_hi : N < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  let q : ℕ := s / 5
  have hq10 : 10 ≤ q := by dsimp only [q]; omega
  have h5q_le : 5 * q ≤ s := Nat.mul_div_le s 5
  have hs_lt : s < 5 * q + 5 := by dsimp only [q]; omega
  let m : ℕ := 2 ^ (3 * q)
  have hm_ne : m ≠ 0 := pow_ne_zero (3 * q) (by norm_num)
  obtain ⟨n, hn_prime, hm_lt_n, hn_le_2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm_ne
  obtain ⟨pLow, hp_irred⟩ := exists_irred_monicPolyOfBits n hn_prime.one_le
  let r : ℕ := N / n
  let t : ℕ := Nat.sqrt r
  have hMN : r * n ≤ N := Nat.div_mul_le_self N n
  have hr_lo : 2 ^ (2 * q - 1) ≤ r := by
    refine (Nat.le_div_iff_mul_le hn_prime.pos).mpr ?_
    calc 2 ^ (2 * q - 1) * n ≤ 2 ^ (2 * q - 1) * (2 * 2 ^ (3 * q)) :=
          Nat.mul_le_mul_left _ hn_le_2m
      _ = 2 ^ (2 * q - 1 + 1 + 3 * q) := by rw [← pow_succ', ← pow_add]; ring
      _ = 2 ^ (5 * q) := by congr 1; omega
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) h5q_le
      _ ≤ N := hN_lo
  have hr_hi : r < 2 ^ (2 * q + 5) := by
    refine (Nat.div_lt_iff_lt_mul hn_prime.pos).mpr ?_
    calc N < 2 ^ (s + 1) := hN_hi
      _ ≤ 2 ^ (5 * q + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ (2 * q + 5) * 2 ^ (3 * q) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (2 * q + 5) * n := Nat.mul_le_mul_left _ (le_of_lt hm_lt_n)
  have hrn : r ≤ n := by
    have hpow : 2 ^ (2 * q + 5) ≤ 2 ^ (3 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have ht_lo : 2 ^ (q - 1) ≤ t := by
    refine Nat.le_sqrt.mpr ?_
    calc 2 ^ (q - 1) * 2 ^ (q - 1) = 2 ^ (2 * q - 2) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (2 * q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ r := hr_lo
  have ht_hi : t ≤ 2 ^ (q + 3) := by
    calc t = Nat.sqrt r := rfl
      _ ≤ Nat.sqrt (2 ^ (q + 3) * 2 ^ (q + 3)) := Nat.sqrt_le_sqrt (by
            calc r ≤ 2 ^ (2 * q + 5) := le_of_lt hr_hi
              _ ≤ 2 ^ (2 * q + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ = 2 ^ (q + 3) * 2 ^ (q + 3) := by rw [← pow_add]; congr 1; omega)
      _ = 2 ^ (q + 3) := Nat.sqrt_eq (2 ^ (q + 3))
  have ht1 : 1 ≤ t := le_trans (Nat.one_le_pow (q - 1) 2 (by norm_num)) ht_lo
  have htr : t ≤ r := Nat.sqrt_le_self r
  refine ⟨n, r, t, hMN, pLow, hn_prime, hp_irred, fun C hcomp => ?_⟩
  have hdisp := isAffineDisperser_pad hMN (bskFnBits_isAffineDisperser hn_prime ht1 htr hrn pLow hp_irred)
  have h4n := affineDisperser_b2_size_ge_4n_minus_8d hdisp C hcomp
  have hrem_lt : N - r * n < n := by
    have hdm : n * (N / n) + N % n = N := Nat.div_add_mod N n
    have hmod : N % n < n := Nat.mod_lt N hn_prime.pos
    have hcomm : r * n = n * (N / n) := Nat.mul_comm (N / n) n
    omega
  have h1_c1 : (t - 1) * n ≤ 2 ^ (4 * q + 4) := by
    calc (t - 1) * n ≤ t * n := Nat.mul_le_mul_right n (Nat.sub_le t 1)
      _ ≤ 2 ^ (q + 3) * (2 * 2 ^ (3 * q)) := Nat.mul_le_mul ht_hi hn_le_2m
      _ = 2 ^ (4 * q + 4) := by rw [← pow_succ', ← pow_add]; congr 1; omega
  have h2_c1 : (r - t + 1) * (r + t - 2) / 2 ≤ 2 ^ (4 * q + 10) := by
    have hmul : (r - t + 1) * (r + t - 2) ≤ 2 ^ (4 * q + 11) := by
      calc (r - t + 1) * (r + t - 2)
          ≤ r * (2 * r) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ 2 ^ (2 * q + 5) * (2 * 2 ^ (2 * q + 5)) :=
            Nat.mul_le_mul (le_of_lt hr_hi) (Nat.mul_le_mul_left 2 (le_of_lt hr_hi))
        _ = 2 ^ (4 * q + 11) := by rw [← pow_succ', ← pow_add]; congr 1; omega
    exact Nat.div_le_of_le_mul (by calc (r - t + 1) * (r + t - 2) ≤ 2 ^ (4 * q + 11) := hmul
      _ = 2 * 2 ^ (4 * q + 10) := by rw [← pow_succ'])
  have h1_c2 : r * (r + 1) / 2 ≤ 2 ^ (4 * q + 10) := by
    have hmul : r * (r + 1) ≤ 2 ^ (4 * q + 11) := by
      calc r * (r + 1) ≤ r * (2 * r) := Nat.mul_le_mul_left r (by omega)
        _ ≤ 2 ^ (2 * q + 5) * (2 * 2 ^ (2 * q + 5)) :=
            Nat.mul_le_mul (le_of_lt hr_hi) (Nat.mul_le_mul_left 2 (le_of_lt hr_hi))
        _ = 2 ^ (4 * q + 11) := by rw [← pow_succ', ← pow_add]; congr 1; omega
    exact Nat.div_le_of_le_mul (by calc r * (r + 1) ≤ 2 ^ (4 * q + 11) := hmul
      _ = 2 * 2 ^ (4 * q + 10) := by rw [← pow_succ'])
  have hdiv_nt : (n - 2) / t ≤ 2 ^ (2 * q + 2) := by
    refine Nat.div_le_of_le_mul ?_
    calc n - 2 ≤ n := Nat.sub_le n 2
      _ ≤ 2 * 2 ^ (3 * q) := hn_le_2m
      _ = 2 ^ (q - 1) * 2 ^ (2 * q + 2) := by rw [← pow_succ', ← pow_add]; congr 1; omega
      _ ≤ t * 2 ^ (2 * q + 2) := Nat.mul_le_mul_right _ ht_lo
  have h2_c2 : (r - t) * ((n - 2) / t) ≤ 2 ^ (4 * q + 7) := by
    calc (r - t) * ((n - 2) / t)
        ≤ r * 2 ^ (2 * q + 2) := Nat.mul_le_mul (Nat.sub_le r t) hdiv_nt
      _ ≤ 2 ^ (2 * q + 5) * 2 ^ (2 * q + 2) := Nat.mul_le_mul_right _ (le_of_lt hr_hi)
      _ = 2 ^ (4 * q + 7) := by rw [← pow_add]; congr 1; omega
  have hn_le_4q : n ≤ 2 ^ (4 * q) := by
    calc n ≤ 2 * 2 ^ (3 * q) := hn_le_2m
      _ = 2 ^ (3 * q + 1) := by rw [← pow_succ']
      _ ≤ 2 ^ (4 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD_le : bskDimTight n r t + (N - r * n) ≤ 2 ^ (4 * q + 12) := by
    have hp4 : 2 ^ (4 * q + 4) ≤ 2 ^ (4 * q + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp7 : 2 ^ (4 * q + 7) ≤ 2 ^ (4 * q + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp0 : 2 ^ (4 * q) ≤ 2 ^ (4 * q + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp12 : 2 ^ (4 * q + 12) = 4 * 2 ^ (4 * q + 10) := by
      have : 4 = 2 ^ 2 := by norm_num
      rw [this, ← pow_add]; congr 1; omega
    have h1ge : 1 ≤ 2 ^ (4 * q + 10) := Nat.one_le_pow _ 2 (by norm_num)
    unfold bskDimTight
    omega
  constructor
  · have h8D : 8 * (bskDimTight n r t + (N - r * n)) ≤ 2 ^ 15 * 2 ^ (4 * q) := by
      calc 8 * (bskDimTight n r t + (N - r * n))
          ≤ 8 * 2 ^ (4 * q + 12) := Nat.mul_le_mul_left 8 hD_le
        _ = 2 ^ 15 * 2 ^ (4 * q) := by
            have : (8 : ℕ) = 2 ^ 3 := by norm_num
            rw [this, ← pow_add, ← pow_add]; congr 1; omega
    exact le_trans h4n (Nat.add_le_add_left h8D C.size)
  · calc (2 ^ (4 * q)) ^ 5 = 2 ^ (4 * q * 5) := (pow_mul 2 (4 * q) 5).symm
      _ = 2 ^ (5 * q * 4) := by congr 1; ring
      _ = (2 ^ (5 * q)) ^ 4 := pow_mul 2 (5 * q) 4
      _ ≤ (2 ^ s) ^ 4 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) h5q_le) 4
      _ ≤ N ^ 4 := Nat.pow_le_pow_left hN_lo 4

end ExplicitBSKDisperser

/-! ### Concrete Computable Milestones Directly on `bskFnBits` -/

/-- Concrete computable milestone (`N = 3,980`, `> 2N`): `n = 199`, `r = 20`, `t = 5`, `D = 993`, `C.size ≥ 7,976`. -/
theorem explicit_bsk_milestone_gt_2n
    (pLow : Fin 199 → Bool) (hp_irred : Irreducible (monicPolyOfBits pLow))
    (C : B2Circuit (20 * 199) 1)
    (hcomp : ∀ x, C.eval x 0 = bskFnBits pLow 20 5 x) :
    7976 ≤ C.size ∧ 2 * (20 * 199) < C.size := by
  have hp : Nat.Prime 199 := by norm_num
  have h := bskFnBits_b2_size_ge_4n_minus_8d hp (r := 20) (t := 5) (by norm_num) (by norm_num) (by norm_num) pLow hp_irred C hcomp
  have hdim : bskDimTight 199 20 5 = 993 := by unfold bskDimTight; norm_num
  rw [hdim] at h
  omega

/-- Concrete computable milestone (`N = 162,090`, `> 3N`): `n = 1,801`, `r = 90`, `t = 10`, `D = 20,215`, `C.size ≥ 486,640`. -/
theorem explicit_bsk_milestone_gt_3n
    (pLow : Fin 1801 → Bool) (hp_irred : Irreducible (monicPolyOfBits pLow))
    (C : B2Circuit (90 * 1801) 1)
    (hcomp : ∀ x, C.eval x 0 = bskFnBits pLow 90 10 x) :
    486640 ≤ C.size ∧ 3 * (90 * 1801) < C.size := by
  have hp : Nat.Prime 1801 := by norm_num
  have h := bskFnBits_b2_size_ge_4n_minus_8d hp (r := 90) (t := 10) (by norm_num) (by norm_num) (by norm_num) pLow hp_irred C hcomp
  have hdim : bskDimTight 1801 90 10 = 20215 := by unfold bskDimTight; norm_num
  rw [hdim] at h
  omega

/-- Concrete computable milestone (`N = 329,890`, `> 3.125N`): `n = 2,999`, `r = 110`, `t = 11`, `D = 36,031`, `C.size ≥ 1,031,312`. -/
theorem explicit_bsk_milestone_gt_3_125n
    (pLow : Fin 2999 → Bool) (hp_irred : Irreducible (monicPolyOfBits pLow))
    (C : B2Circuit (110 * 2999) 1)
    (hcomp : ∀ x, C.eval x 0 = bskFnBits pLow 110 11 x) :
    1031312 ≤ C.size ∧ 25 * (110 * 2999) < 8 * C.size := by
  have hp : Nat.Prime 2999 := by norm_num
  have h := bskFnBits_b2_size_ge_4n_minus_8d hp (r := 110) (t := 11) (by norm_num) (by norm_num) (by norm_num) pLow hp_irred C hcomp
  have hdim : bskDimTight 2999 110 11 = 36031 := by unfold bskDimTight; norm_num
  rw [hdim] at h
  omega

/-- Concrete computable milestone (`N = 6,740,262`, `> 3.5N`): `n = 22,027`, `r = 306`, `t = 18`, `D = 421,221`, `C.size ≥ 23,591,280`. -/
theorem explicit_bsk_milestone_gt_3_5n
    (pLow : Fin 22027 → Bool) (hp_irred : Irreducible (monicPolyOfBits pLow))
    (C : B2Circuit (306 * 22027) 1)
    (hcomp : ∀ x, C.eval x 0 = bskFnBits pLow 306 18 x) :
    23591280 ≤ C.size ∧ 7 * (306 * 22027) < 2 * C.size := by
  have hp : Nat.Prime 22027 := by norm_num
  have h := bskFnBits_b2_size_ge_4n_minus_8d hp (r := 306) (t := 18) (by norm_num) (by norm_num) (by norm_num) pLow hp_irred C hcomp
  have hdim : bskDimTight 22027 306 18 = 421221 := by unfold bskDimTight; norm_num
  rw [hdim] at h
  omega

end B2FourNFloor
