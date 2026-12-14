module

public import MultiformCubicKoszul.ExtAlg

/-!
# Regular Vectors, Adapted `E = 𝔽₂·e ⊕ F ⊕ H₀` Splitting, & `ExtAlg` Block Projections

Regular vector abundance (`exists_many_regular_vectors`), adapted symplectic basis splitting
(`exists_adapted_equiv_of_regular`), `coeffA`/`coeffB` decomposition of `ExtAlg (1 + s + M)`,
coordinate-change transport (`mapExt`), and `pushMin` normalization supporting the master
`q`-fold inductive Koszul theorem `Star(q, m)`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiformCubicKoszul.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-! ## Section 2: Front A — Universal All-`(s, k)` Exterior Symplectic Koszul Rigidity (`2ks + 2` vs `2ks`) -/

section FrontAAllSKKoszul

/-! ### 2.1 Regular Vectors, Adapted `E = 𝔽₂·e ⊕ F ⊕ H₀` Splitting, and `ExtAlg` Projections -/

/-- Under `min_rank(ω) ≥ 2s + 2` (`s ≥ 1`), strictly more than half of `E` consists of regular
vectors `v` for which `ω_0(v, ·), …, ω_{s-1}(v, ·)` are linearly independent in `E*`. -/
lemma exists_many_regular_vectors
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (hs : 1 ≤ s) (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) :
    ∃ S : Finset E, 2 ^ (finrank (ZMod 2) E - 1) < S.card ∧
      ∀ v ∈ S, ∀ c : Fin s → ZMod 2, c ≠ 0 → (∑ i : Fin s, c i • (ω i).bilin) v ≠ 0 := by
  classical
  let _ : Fintype E := Fintype.ofEquiv _ (Module.finBasis (ZMod 2) E).equivFun.toEquiv.symm; let N := finrank (ZMod 2) E
  have hcardE : Fintype.card E = 2 ^ N := by rw [Fintype.card_congr (Module.finBasis (ZMod 2) E).equivFun.toEquiv, card_fin_fun_zmod2]
  have hN_ge : 2 * s + 2 ≤ N := by
    let c1 : Fin s → ZMod 2 := Pi.single ⟨0, hs⟩ 1; have hc1 : c1 ≠ 0 := fun h0 => by have := congrFun h0 ⟨0, hs⟩; simp [c1] at this
    have h1 := hrk c1 hc1; have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, c1 i • (ω i).bilin); omega
  let nzC : Finset (Fin s → ZMod 2) := Finset.univ.filter (· ≠ 0)
  have hnzC_card : nzC.card < 2 ^ s := by
    have hfilt : nzC = Finset.univ.erase 0 := by ext c; simp [nzC]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, card_fin_fun_zmod2]; have hpos : 0 < 2 ^ s := pow_pos (by omega) s; omega
  let nonReg : Finset E := nzC.biUnion fun c => Finset.univ.filter fun v : E => (∑ i : Fin s, c i • (ω i).bilin) v = 0
  have hker_card : ∀ c ∈ nzC,
      (Finset.univ.filter fun v : E => (∑ i : Fin s, c i • (ω i).bilin) v = 0).card ≤ 2 ^ (N - (2 * s + 2)) := by
    intro c hc
    have hdim_ker : finrank (ZMod 2) (LinearMap.ker (∑ i : Fin s, c i • (ω i).bilin)) ≤ N - (2 * s + 2) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, c i • (ω i).bilin); have hge := hrk c (Finset.mem_filter.mp hc).2; omega
    have hcard_ker : (Finset.univ.filter fun v : E => (∑ i : Fin s, c i • (ω i).bilin) v = 0).card =
        2 ^ finrank (ZMod 2) (LinearMap.ker (∑ i : Fin s, c i • (ω i).bilin)) := by
      rw [← Fintype.card_subtype]
      simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2)
        (V := LinearMap.ker (∑ i : Fin s, c i • (ω i).bilin))
    rw [hcard_ker]; exact Nat.pow_le_pow_right (by omega) hdim_ker
  have hnonReg_lt : nonReg.card < 2 ^ (N - 1) := by
    have h1 : nonReg.card ≤ nzC.card * 2 ^ (N - (2 * s + 2)) :=
      le_trans Finset.card_biUnion_le
        (by simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hker_card)
    have hpos : 0 < 2 ^ (N - (2 * s + 2)) := pow_pos (by omega) _; have hlt1 : nzC.card * 2 ^ (N - (2 * s + 2)) < 2 ^ s * 2 ^ (N - (2 * s + 2)) := by nlinarith
    have hpow : 2 ^ s * 2 ^ (N - (2 * s + 2)) ≤ 2 ^ (N - 1) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨Finset.univ \ nonReg, ?_, fun v hv c hc h0 => ?_⟩
  · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardE]
    have h2 : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1, pow_succ]
      ring
    change 2 ^ (N - 1) < _; omega
  · have hnot : v ∉ nonReg := (Finset.mem_sdiff.mp hv).2
    exact hnot (Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩)

/-- Any linear functional vanishing on strictly more than `2^(dim E - 1)` vectors of `E` is `0`. -/
lemma linearMap_eq_zero_of_card_vanish_gt_half
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2)
    (S : Finset E) (hgt : 2 ^ (finrank (ZMod 2) E - 1) < S.card)
    (hvan : ∀ v ∈ S, L v = 0) : L = 0 := by
  classical
  let _ : Fintype E := Fintype.ofEquiv _ (Module.finBasis (ZMod 2) E).equivFun.toEquiv.symm
  have hsub : S ⊆ Finset.univ.filter fun v : E => L v = 0 := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvan v hv⟩
  have hcard : (Finset.univ.filter fun v : E => L v = 0).card = 2 ^ finrank (ZMod 2) (LinearMap.ker L) := by
    rw [← Fintype.card_subtype]; simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L)
  have hle := Finset.card_le_card hsub; rw [hcard] at hle; have hlt : 2 ^ (finrank (ZMod 2) E - 1) < 2 ^ finrank (ZMod 2) (LinearMap.ker L) := lt_of_lt_of_le hgt hle
  have hdim_gt : finrank (ZMod 2) E - 1 < finrank (ZMod 2) (LinearMap.ker L) := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  have hdim_le : finrank (ZMod 2) (LinearMap.ker L) ≤ finrank (ZMod 2) E := Submodule.finrank_le _
  have hdim_eq : finrank (ZMod 2) (LinearMap.ker L) = finrank (ZMod 2) E := by omega
  have htop : LinearMap.ker L = ⊤ := Submodule.eq_top_of_finrank_eq hdim_eq; exact LinearMap.ext fun v => by have : v ∈ LinearMap.ker L := htop ▸ trivial; exact this

/-- Zero-padding linear map embedding `Fin M → ZMod 2` into the `H₀` block of `Fin (1 + s + M) → ZMod 2`. -/
def padH0 (s M : ℕ) : (Fin M → ZMod 2) →ₗ[ZMod 2] (Fin (1 + s + M) → ZMod 2) where
  toFun x a := if h : 1 + s ≤ a.1 then x ⟨a.1 - (1 + s), by omega⟩ else 0
  map_add' x y := by funext a; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r x := by funext a; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp

/-- Pull back a bilinear form on `E` to `Fin M → ZMod 2` via `eAdapt.symm ∘ padH0 s M`. -/
def pullBilinH0 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s M : ℕ}
    (eAdapt : E ≃ₗ[ZMod 2] (Fin (1 + s + M) → ZMod 2))
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) :
    (Fin M → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := (B (eAdapt.symm (padH0 s M x))).comp (eAdapt.symm.toLinearMap.comp (padH0 s M))
  map_add' x₁ x₂ := LinearMap.ext fun y => by simp [map_add]
  map_smul' r x := LinearMap.ext fun y => by simp [map_smul]

/-- Given a regular vector `e ∈ E` for `ω : Fin s → Alt2FormOn E`, construct an adapted linear
equivalence `eAdapt : E ≃ₗ[ZMod 2] (Fin N → ZMod 2)` with `N = 1 + s + M` such that:
- `e` maps to `e_0` (`idx 0`),
- dual vectors `f_j` (`ω_i(e, f_j) = δ_{ij}`) map to `e_{1 + j}`,
- a complement `H₀` of `span {e}` inside `H = ⋂_i ker(ω_i(e, ·))` maps to `e_{1 + s + k}`,
- and the restricted 2-forms `ω₀` on `Fin M → ZMod 2` lose at most `2 * s` symplectic rank! -/
lemma exists_adapted_equiv_of_regular
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (hs : 1 ≤ s) (ω : Fin s → Alt2FormOn E)
    (e : E) (hreg : ∀ c : Fin s → ZMod 2, c ≠ 0 → (∑ i : Fin s, c i • (ω i).bilin) e ≠ 0) :
    ∃ (M : ℕ) (hN : finrank (ZMod 2) E = 1 + s + M)
      (eAdapt : E ≃ₗ[ZMod 2] (Fin (1 + s + M) → ZMod 2)),
      eAdapt e = Pi.single ⟨0, by omega⟩ 1 ∧
      (∀ i j : Fin s,
        (ω i).bilin (eAdapt.symm (Pi.single ⟨0, by omega⟩ 1))
          (eAdapt.symm (Pi.single ⟨1 + j.1, by omega⟩ 1)) = if i = j then 1 else 0) ∧
      (∀ (i : Fin s) (k : Fin M),
        (ω i).bilin (eAdapt.symm (Pi.single ⟨0, by omega⟩ 1))
          (eAdapt.symm (Pi.single ⟨1 + s + k.1, by omega⟩ 1)) = 0) ∧
      (∀ c : Fin s → ZMod 2,
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) ≤
          finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • pullBilinH0 eAdapt (ω i).bilin)) + 2 * s) := by
  classical
  let β : Fin s → (E →ₗ[ZMod 2] ZMod 2) := fun i => (ω i).bilin e
  have hβ_li : LinearIndependent (ZMod 2) β := by
    rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne
    have hc_ne : c ≠ 0 := fun h0 => hne (fun i => congrFun h0 i); exact hreg c hc_ne (by simpa [β, LinearMap.sum_apply, LinearMap.smul_apply] using hc)
  have hex_f : ∀ j : Fin s, ∃ f : E, β j f = 1 ∧ ∀ i : Fin s, i ≠ j → β i f = 0 := fun j => exists_dual_vector_of_linearIndependent β hβ_li j
  choose f hf1 hf0 using hex_f
  have hω_ef : ∀ i j : Fin s, (ω i).bilin e (f j) = if i = j then 1 else 0 := fun i j => by
    by_cases hij : i = j
    · subst hij; simp [hf1 i, β]
    · simp [hij, hf0 j i hij, β]
  let H : Submodule (ZMod 2) E := ⨅ i : Fin s, LinearMap.ker (β i); have he_mem_H : e ∈ H := (Submodule.mem_iInf _).mpr fun i => (ω i).alt e
  have he_ne : e ≠ 0 := fun h0 => by
    have h := hf1 ⟨0, hs⟩; simp [β, h0] at h
  -- Direct complement `H₀` of `span {e}` inside `H`.
  let eH : H := ⟨e, he_mem_H⟩; obtain ⟨H0sub, hH0compl⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 2) ({eH} : Set H))
  let H0 : Submodule (ZMod 2) E := H0sub.map H.subtype; have hH0_le : H0 ≤ H := by rintro _ ⟨x, _, rfl⟩; exact x.2
  let M : ℕ := finrank (ZMod 2) H0; let bH0 : Module.Basis (Fin M) (ZMod 2) H0 := Module.finBasis (ZMod 2) H0
  -- Assemble candidate basis vectors `vec : Fin (1 + s + M) → E`.
  let vec : Fin (1 + s + M) → E := fun a =>
    if h0 : a.1 = 0 then e
    else if h1 : a.1 < 1 + s then f ⟨a.1 - 1, by omega⟩
    else (bH0 ⟨a.1 - (1 + s), by omega⟩).1
  -- Prove `vec` is linearly independent and spans `E`!
  have hvec_li : LinearIndependent (ZMod 2) vec := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    -- First apply `β i` to `∑ c a • vec a = 0` to kill all `f`-coordinates `1 .. s`!
    have hc_f : ∀ j : Fin s, c ⟨1 + j.1, by omega⟩ = 0 := fun j => by
      have h0 := congrArg (β j) hc; rw [map_sum, map_zero] at h0; rw [Finset.sum_eq_single ⟨1 + j.1, by omega⟩] at h0
      · have hvf : vec ⟨1 + j.1, by omega⟩ = f j := by
          dsimp only [vec]; simp only [show 1 + j.1 ≠ 0 by omega, ↓reduceDIte, show 1 + j.1 < 1 + s by omega]
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [map_smul, hvf, hf1 j, smul_eq_mul, mul_one] at h0; exact h0
      · intro a _ hne
        rw [map_smul, smul_eq_mul]; dsimp only [vec]; split_ifs with ha0 ha1
        · rw [show β j e = 0 from (ω j).alt e, mul_zero]
        · have hne' : j ≠ ⟨a.1 - 1, by omega⟩ := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this ⊢; omega))
          rw [hf0 ⟨a.1 - 1, by omega⟩ j hne', mul_zero]
        · have hmem : (bH0 ⟨a.1 - (1 + s), by omega⟩).1 ∈ H := hH0_le (bH0 _).2
          rw [Submodule.mem_iInf] at hmem; rw [show β j (bH0 ⟨a.1 - (1 + s), by omega⟩).1 = 0 from hmem j, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    -- Now the remaining sum lies in `span {eH} ⊕ H0sub` inside `H`!
    have hsum_H : c ⟨0, by omega⟩ • eH +
        ∑ k : Fin M, c ⟨1 + s + k.1, by omega⟩ • (⟨(bH0 k).1, hH0_le (bH0 k).2⟩ : H) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_sum, ZeroMemClass.coe_zero, ← hc]
      -- Split `∑ a : Fin (1 + s + M)` into `0`, `1..s`, and `1+s..`.
      have hsplit : (∑ a : Fin (1 + s + M), c a • vec a) =
          c ⟨0, by omega⟩ • vec ⟨0, by omega⟩ +
          (∑ a ∈ Finset.univ.filter (fun a : Fin (1 + s + M) => 0 < a.1 ∧ a.1 < 1 + s), c a • vec a) +
          (∑ a ∈ Finset.univ.filter (fun a : Fin (1 + s + M) => 1 + s ≤ a.1), c a • vec a) := by
        have hpart : (Finset.univ : Finset (Fin (1 + s + M))) =
            insert ⟨0, by omega⟩
              ((Finset.univ.filter fun a : Fin (1 + s + M) => 0 < a.1 ∧ a.1 < 1 + s) ∪
               (Finset.univ.filter fun a : Fin (1 + s + M) => 1 + s ≤ a.1)) := by
          ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          by_cases h0 : a.1 = 0
          · exact Or.inl (Fin.ext h0)
          · by_cases h1 : a.1 < 1 + s
            · exact Or.inr (Or.inl ⟨by omega, h1⟩)
            · exact Or.inr (Or.inr (by omega))
        have hnot : (⟨0, by omega⟩ : Fin (1 + s + M)) ∉
            (Finset.univ.filter fun a : Fin (1 + s + M) => 0 < a.1 ∧ a.1 < 1 + s) ∪
            (Finset.univ.filter fun a : Fin (1 + s + M) => 1 + s ≤ a.1) := by simp
        have hdisj : Disjoint
            (Finset.univ.filter fun a : Fin (1 + s + M) => 0 < a.1 ∧ a.1 < 1 + s)
            (Finset.univ.filter fun a : Fin (1 + s + M) => 1 + s ≤ a.1) :=
          Finset.disjoint_left.mpr fun a h1 h2 => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        conv_lhs => rw [hpart]
        rw [Finset.sum_insert hnot, Finset.sum_union hdisj, ← add_assoc]
      rw [hsplit]
      have hmid : ∑ a ∈ Finset.univ.filter (fun a : Fin (1 + s + M) => 0 < a.1 ∧ a.1 < 1 + s), c a • vec a = 0 :=
        Finset.sum_eq_zero fun a ha => by
          have ⟨hgt, hlt⟩ := (Finset.mem_filter.mp ha).2; have hca : c a = c ⟨1 + (a.1 - 1), by omega⟩ := congrArg c (Fin.ext (by dsimp only; omega))
          rw [hca, hc_f ⟨a.1 - 1, by omega⟩, zero_smul]
      have htail : (∑ a ∈ Finset.univ.filter (fun a : Fin (1 + s + M) => 1 + s ≤ a.1), c a • vec a) =
          ∑ k : Fin M, c ⟨1 + s + k.1, by omega⟩ • (bH0 k).1 := by
        refine Finset.sum_bij (fun a ha => ⟨a.1 - (1 + s), by have := (Finset.mem_filter.mp ha).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a₁ ha₁ a₂ ha₂ hEq => Fin.ext (by
            have h1 := (Finset.mem_filter.mp ha₁).2; have h2 := (Finset.mem_filter.mp ha₂).2
            have hv := congrArg Fin.val hEq; dsimp only at hv; omega))
          (fun k _ => ⟨⟨1 + s + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          (fun a ha => by
            have hge := (Finset.mem_filter.mp ha).2; have hca : a = ⟨1 + s + (a.1 - (1 + s)), by omega⟩ := Fin.ext (by dsimp only; omega)
            dsimp only [vec]; simp only [show a.1 ≠ 0 by omega, ↓reduceDIte, show ¬ a.1 < 1 + s by omega]
            congr 1; exact congrArg c hca)
      rw [hmid, add_zero, htail]; simp [vec, eH]
    have hmem_e : c ⟨0, by omega⟩ • eH ∈ Submodule.span (ZMod 2) ({eH} : Set H) := Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hmem_H0 : (∑ k : Fin M, c ⟨1 + s + k.1, by omega⟩ • (⟨(bH0 k).1, hH0_le (bH0 k).2⟩ : H)) ∈ H0sub :=
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (by
        rcases (bH0 k).2 with ⟨y, hy, hyEq⟩
        exact (show (⟨(bH0 k).1, hH0_le (bH0 k).2⟩ : H) = y from Subtype.ext hyEq.symm) ▸ hy)
    have hboth0 : c ⟨0, by omega⟩ • eH = 0 ∧
        (∑ k : Fin M, c ⟨1 + s + k.1, by omega⟩ • (⟨(bH0 k).1, hH0_le (bH0 k).2⟩ : H)) = 0 := by
      have hneg : c ⟨0, by omega⟩ • eH = -(∑ k : Fin M, c ⟨1 + s + k.1, by omega⟩ • (⟨(bH0 k).1, hH0_le (bH0 k).2⟩ : H)) := eq_neg_of_add_eq_zero_left hsum_H
      have hinf : c ⟨0, by omega⟩ • eH ∈ Submodule.span (ZMod 2) ({eH} : Set H) ⊓ H0sub := ⟨hmem_e, hneg ▸ Submodule.neg_mem _ hmem_H0⟩
      rw [hH0compl.inf_eq_bot, Submodule.mem_bot] at hinf; exact ⟨hinf, by rwa [hinf, zero_add] at hsum_H⟩
    have hc0 : c ⟨0, by omega⟩ = 0 := by
      rcases zmod2_eq_zero_or_one (c ⟨0, by omega⟩) with h0 | h1
      · exact h0
      · exfalso; rw [h1, one_smul] at hboth0
        exact he_ne (congrArg Subtype.val hboth0.1)
    have hcH0 : ∀ k : Fin M, c ⟨1 + s + k.1, by omega⟩ = 0 := by
      have h0 : ∑ k : Fin M, c ⟨1 + s + k.1, by omega⟩ • bH0 k = 0 := by
        apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        have := congrArg Subtype.val hboth0.2; simpa [Submodule.coe_sum] using this
      exact (Fintype.linearIndependent_iff.mp bH0.linearIndependent) _ h0
    intro a
    by_cases ha0 : a.1 = 0
    · rw [show a = ⟨0, by omega⟩ from Fin.ext ha0]; exact hc0
    · by_cases ha1 : a.1 < 1 + s
      · rw [show a = ⟨1 + (a.1 - 1), by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hc_f ⟨a.1 - 1, by omega⟩
      · rw [show a = ⟨1 + s + (a.1 - (1 + s)), by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hcH0 ⟨a.1 - (1 + s), by omega⟩
  have hvec_span : Submodule.span (ZMod 2) (Set.range vec) = ⊤ := by
    rw [eq_top_iff]; intro x _; let xH : E := x + ∑ j : Fin s, β j x • f j
    have hxH_mem : xH ∈ H := (Submodule.mem_iInf _).mpr fun i => by
      change β i (x + ∑ j : Fin s, β j x • f j) = 0; rw [map_add, map_sum, Finset.sum_eq_single i]
      · rw [map_smul, hf1 i, smul_eq_mul, mul_one, zmod2_add_self]
      · intro j _ hji; rw [map_smul, hf0 j i (Ne.symm hji), smul_zero]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hxH_decomp : (⟨xH, hxH_mem⟩ : H) ∈ Submodule.span (ZMod 2) ({eH} : Set H) ⊔ H0sub := by rw [hH0compl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hxH_decomp with ⟨u, hu, w, hw, huw⟩; rcases Submodule.mem_span_singleton.mp hu with ⟨ce, rfl⟩; have hw_H0 : w.1 ∈ H0 := ⟨w, hw, rfl⟩; have hw_repr := bH0.sum_repr ⟨w.1, hw_H0⟩
    have hx_eq : x = (∑ j : Fin s, β j x • f j) + ce • e + ∑ k : Fin M, bH0.repr ⟨w.1, hw_H0⟩ k • (bH0 k).1 := by
      have hxH_eq : xH = ce • e + w.1 := congrArg Subtype.val huw.symm
      have hw_eq : w.1 = ∑ k : Fin M, bH0.repr ⟨w.1, hw_H0⟩ k • (bH0 k).1 := by have h := congrArg Subtype.val hw_repr; rw [Submodule.coe_sum] at h; simpa [Submodule.coe_smul_of_tower] using h.symm
      have hadd : x + xH = ∑ j : Fin s, β j x • f j := by
        dsimp only [xH]; rw [← add_assoc]
        have hxx : x + x = 0 := by have h := add_smul (1 : ZMod 2) (1 : ZMod 2) x; rw [show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul, one_smul] at h; exact h.symm
        rw [hxx, zero_add]
      have hx2 : x = (∑ j : Fin s, β j x • f j) + xH := by
        rw [← hadd, add_assoc]
        have hxx : xH + xH = 0 := by have h := add_smul (1 : ZMod 2) (1 : ZMod 2) xH; rw [show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul, one_smul] at h; exact h.symm
        rw [hxx, add_zero]
      have htmp : x = (∑ j : Fin s, β j x • f j) + ce • e + w.1 := hx2.trans (by rw [hxH_eq, add_assoc]); exact htmp.trans (congrArg (fun z => (∑ j : Fin s, β j x • f j) + ce • e + z) hw_eq)
    rw [hx_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨⟨1 + j.1, by omega⟩, ?_⟩
      dsimp only [vec]; simp only [show 1 + j.1 ≠ 0 by omega, ↓reduceDIte, show 1 + j.1 < 1 + s by omega]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by omega⟩, by simp [vec]⟩)
    · refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨⟨1 + s + k.1, by omega⟩, ?_⟩
      dsimp only [vec]; simp only [show 1 + s + k.1 ≠ 0 by omega, ↓reduceDIte, show ¬ 1 + s + k.1 < 1 + s by omega]
      congr 2; exact Fin.ext (by dsimp only; omega)
  let bE : Module.Basis (Fin (1 + s + M)) (ZMod 2) E := Module.Basis.mk hvec_li (le_of_eq hvec_span.symm)
  have hN : finrank (ZMod 2) E = 1 + s + M := by rw [Module.finrank_eq_card_basis bE, Fintype.card_fin]
  let eAdapt : E ≃ₗ[ZMod 2] (Fin (1 + s + M) → ZMod 2) := bE.equivFun
  have heAdapt_symm_single : ∀ a : Fin (1 + s + M), eAdapt.symm (Pi.single a 1) = vec a := fun a => by
    have h1 : eAdapt (vec a) = Pi.single a 1 := by
      have hba : bE a = vec a := by simp [bE]
      rw [← hba]; ext k; simp [eAdapt, Pi.single_apply, eq_comm]
    rw [← h1, eAdapt.symm_apply_apply]
  refine ⟨M, hN, eAdapt, ?_, ?_, ?_, ?_⟩
  · have h1 := heAdapt_symm_single ⟨0, by omega⟩
    have h0 : vec ⟨0, by omega⟩ = e := by simp [vec]
    rw [h0] at h1; rw [← h1, eAdapt.apply_symm_apply]
  · intro i j
    rw [heAdapt_symm_single, heAdapt_symm_single]; have h0 : vec ⟨0, by omega⟩ = e := by simp [vec]
    have h1 : vec ⟨1 + j.1, by omega⟩ = f j := by
      dsimp only [vec]; simp only [show 1 + j.1 ≠ 0 by omega, ↓reduceDIte, show 1 + j.1 < 1 + s by omega]
      congr 1; exact Fin.ext (by dsimp only; omega)
    rw [h0, h1]; exact hω_ef i j
  · intro i k
    rw [heAdapt_symm_single, heAdapt_symm_single]; have h0 : vec ⟨0, by omega⟩ = e := by simp [vec]
    have h1 : vec ⟨1 + s + k.1, by omega⟩ = (bH0 k).1 := by
      dsimp only [vec]; simp only [show 1 + s + k.1 ≠ 0 by omega, ↓reduceDIte, show ¬ 1 + s + k.1 < 1 + s by omega]
      congr 2; exact Fin.ext (by dsimp only; omega)
    rw [h0, h1]; have hmem : (bH0 k).1 ∈ H := hH0_le (bH0 k).2; rw [Submodule.mem_iInf] at hmem; exact hmem i
  · intro c
    -- Show `rank(∑ c_i ω_i) ≤ rank(∑ c_i ω_i|_{H0}) + 2 * s`, since `e ∈ rad(∑ c_i ω_i|_H)`!
    let B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 := ∑ i : Fin s, c i • (ω i).bilin
    have hcodH : finrank (ZMod 2) E - finrank (ZMod 2) H ≤ s := codim_iInf_ker_le β; have hresH := finrank_range_restrict_ge B H
    -- On `H = span {e} ⊕ H0`, `B e y = 0` and `B y e = 0` for all `y ∈ H`, so `rank(B|_H) = rank(B|_{H0})`!
    have hBeH : ∀ y ∈ H, B e y = 0 := fun y hy => by
      simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]; rw [Submodule.mem_iInf] at hy
      exact Finset.sum_eq_zero fun i _ => by rw [show (ω i).bilin e y = 0 from hy i, mul_zero]
    have hBHe : ∀ y ∈ H, B y e = 0 := fun y hy => by
      simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]; rw [Submodule.mem_iInf] at hy
      exact Finset.sum_eq_zero fun i _ => by rw [(ω i).symm, show (ω i).bilin e y = 0 from hy i, mul_zero]
    have hrk_H_le_H0 : finrank (ZMod 2) (LinearMap.range (restrictBilin B H)) ≤
        finrank (ZMod 2) (LinearMap.range (restrictBilin B H0)) := by
      -- Map `range(restrictBilin B H)` injectively into `range(restrictBilin B H0)` by restricting functionals to `H0`!
      let resH0 : (H →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (H0 →ₗ[ZMod 2] ZMod 2) :=
        { toFun := fun φ => φ.comp (Submodule.inclusion hH0_le)
          map_add' := fun _ _ => LinearMap.ext fun _ => rfl
          map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
      have hrg_sub : (LinearMap.range (restrictBilin B H)).map resH0 ≤ LinearMap.range (restrictBilin B H0) := by
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        have hx_decomp : x ∈ Submodule.span (ZMod 2) ({eH} : Set H) ⊔ H0sub := by rw [hH0compl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hx_decomp with ⟨u, hu, w, hw, huw⟩; rcases Submodule.mem_span_singleton.mp hu with ⟨ce, rfl⟩
        refine ⟨⟨w.1, ⟨w, hw, rfl⟩⟩, LinearMap.ext fun y => ?_⟩
        change B w.1 y.1 = B x.1 y.1; have hx1 : x.1 = ce • e + w.1 := congrArg Subtype.val huw.symm
        rw [hx1, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hBeH y.1 (hH0_le y.2), mul_zero, zero_add]
      have hinj_on : LinearMap.ker resH0 ⊓ LinearMap.range (restrictBilin B H) = ⊥ := by
        rw [eq_bot_iff]; rintro φ ⟨hker, x, rfl⟩; rw [Submodule.mem_bot]
        refine LinearMap.ext fun y => ?_
        have hy_decomp : y ∈ Submodule.span (ZMod 2) ({eH} : Set H) ⊔ H0sub := by rw [hH0compl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hy_decomp with ⟨u, hu, w, hw, huw⟩; rcases Submodule.mem_span_singleton.mp hu with ⟨ce, rfl⟩
        have hy1 : y.1 = ce • e + w.1 := congrArg Subtype.val huw.symm; change B x.1 y.1 = 0
        rw [hy1, map_add, map_smul, smul_eq_mul, hBHe x.1 x.2, mul_zero, zero_add]; exact LinearMap.congr_fun hker ⟨w.1, ⟨w, hw, rfl⟩⟩
      have hfin_eq : finrank (ZMod 2) ((LinearMap.range (restrictBilin B H)).map resH0) =
          finrank (ZMod 2) (LinearMap.range (restrictBilin B H)) := by
        let S := LinearMap.range (restrictBilin B H)
        let fMap : S →ₗ[ZMod 2] S.map resH0 :=
          { toFun := fun x => ⟨resH0 x.1, Submodule.mem_map_of_mem x.2⟩
            map_add' := fun _ _ => Subtype.ext (map_add resH0 _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul resH0 _ _) }
        have hf_bij : Function.Bijective fMap := by
          refine ⟨fun ⟨φ₁, hφ₁⟩ ⟨φ₂, hφ₂⟩ hEq => Subtype.ext ?_, ?_⟩
          · have h0 : resH0 (φ₁ - φ₂) = 0 := by
              rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hEq
            have hmem : φ₁ - φ₂ ∈ LinearMap.ker resH0 ⊓ S := ⟨h0, Submodule.sub_mem _ hφ₁ hφ₂⟩; rw [hinj_on, Submodule.mem_bot, sub_eq_zero] at hmem; exact hmem
          · rintro ⟨ψ, φ, hφ, rfl⟩; exact ⟨⟨φ, hφ⟩, rfl⟩
        exact (LinearEquiv.ofBijective fMap hf_bij).finrank_eq.symm
      rw [← hfin_eq]; exact Submodule.finrank_mono hrg_sub
    -- Transport `restrictBilin B H0` to `pullBilinH0` via `bH0.equivFun`!
    have hrk_H0_eq : finrank (ZMod 2) (LinearMap.range (restrictBilin B H0)) =
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • pullBilinH0 eAdapt (ω i).bilin)) := by
      let eH0 : H0 ≃ₗ[ZMod 2] (Fin M → ZMod 2) := bH0.equivFun
      have hpad_eq : ∀ x : Fin M → ZMod 2,
          eAdapt.symm (padH0 s M x) = (eH0.symm x).1 := fun x => by
        have hvec_pad : padH0 s M x =
            ∑ k : Fin M, x k • (Pi.single ⟨1 + s + k.1, by omega⟩ (1 : ZMod 2) : Fin (1 + s + M) → ZMod 2) := by
          funext a; rw [Finset.sum_apply]; dsimp only [padH0, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hge : 1 + s ≤ a.1
          · simp only [hge, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨a.1 - (1 + s), by omega⟩]
            · simp [show (⟨1 + s + (a.1 - (1 + s)), by omega⟩ : Fin (1 + s + M)) = a from Fin.ext (by dsimp only; omega)]
            · intro k _ hk
              have hne : a ≠ ⟨1 + s + k.1, by omega⟩ := fun h => hk (Fin.ext (by have := congrArg Fin.val h; dsimp only at this ⊢; omega))
              simp [Pi.single_eq_of_ne hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp only [hge, ↓reduceDIte]
            exact (Finset.sum_eq_zero fun k _ => by
              have hne : a ≠ ⟨1 + s + k.1, by omega⟩ := fun h => hge (by have := congrArg Fin.val h; dsimp only at this; omega)
              simp [Pi.single_eq_of_ne hne]).symm
        rw [hvec_pad, map_sum]
        have hsum_e : (∑ k : Fin M, eAdapt.symm (x k • Pi.single ⟨1 + s + k.1, by omega⟩ 1)) =
            ∑ k : Fin M, x k • (bH0 k).1 := Finset.sum_congr rfl fun k _ => by
          rw [map_smul, heAdapt_symm_single]; dsimp only [vec]; simp only [show 1 + s + k.1 ≠ 0 by omega, ↓reduceDIte, show ¬ 1 + s + k.1 < 1 + s by omega]
          have hidx : (⟨1 + s + k.1 - (1 + s), by omega⟩ : Fin M) = k := Fin.ext (by dsimp only; omega)
          rw [hidx]
        rw [hsum_e]
        have h2 : (eH0.symm x).1 = (∑ k : Fin M, x k • bH0 k).1 := by
          congr 1; exact (eH0.eq_symm_apply.mpr (by
            ext k; simp [eH0, bH0.equivFun_apply, map_sum, map_smul, bH0.repr_self, Finsupp.single_apply])).symm
        rw [h2, Submodule.coe_sum]; simp only [Submodule.coe_smul_of_tower]
      let eDual : (H0 →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] ((Fin M → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
        { toFun := fun φ => φ.comp eH0.symm.toLinearMap
          invFun := fun ψ => ψ.comp eH0.toLinearMap
          map_add' := fun _ _ => LinearMap.ext fun _ => rfl
          map_smul' := fun _ _ => LinearMap.ext fun _ => rfl
          left_inv := fun φ => LinearMap.ext fun x => by simp
          right_inv := fun ψ => LinearMap.ext fun y => by simp }
      have hrg : (LinearMap.range (restrictBilin B H0)).map eDual.toLinearMap =
          LinearMap.range (∑ i : Fin s, c i • pullBilinH0 eAdapt (ω i).bilin) := by
        ext ψ; simp only [Submodule.mem_map, LinearMap.mem_range]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          refine ⟨eH0 x, LinearMap.ext fun y => ?_⟩
          simp [eDual, restrictBilin, B, pullBilinH0, hpad_eq]
        · rintro ⟨x, rfl⟩
          refine ⟨restrictBilin B H0 (eH0.symm x), ⟨eH0.symm x, rfl⟩, LinearMap.ext fun y => ?_⟩
          simp [eDual, restrictBilin, B, pullBilinH0, hpad_eq]
      rw [← eDual.finrank_map_eq, hrg]
    change finrank (ZMod 2) (LinearMap.range B) ≤ _; omega

/-! ### 2.2 `ExtAlg` Block Decomposition (`Fin (1 + s + M)`), `TrivQFold`, and Master Theorem `Star(q, m)` -/


lemma mem_trivQFold_type1 {N s q m : ℕ} (hm : 2 ≤ m) {ω : Fin s → ExtAlg N}
    (I : QSet s q) {a : Fin s} (ha : a ∈ I.1) {α : ExtAlg N} (hα : ExtAlg.IsHomog (m - 2) α) :
    (Pi.single I (α * ω a) : QSet s q → ExtAlg N) ∈ trivQFoldSubmodule q m ω := by
  unfold trivQFoldSubmodule; simp only [show ¬ m < 2 by omega, ↓reduceIte]
  exact Submodule.subset_span (Or.inl ⟨I, a, ha, α, hα, rfl⟩)

lemma mem_trivQFold_type2 {N s q m : ℕ} (hm : 2 ≤ m) {ω : Fin s → ExtAlg N}
    (J : Finset (Fin s)) (hJ : J.card = q + 1) {u v : Fin s} (hu : u ∈ J) (hv : v ∈ J)
    {α : ExtAlg N} (hα : ExtAlg.IsHomog (m - 2) α) :
    (Pi.single (⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]; omega⟩ : QSet s q) (α * ω u) +
     Pi.single (⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]; omega⟩ : QSet s q) (α * ω v) :
       QSet s q → ExtAlg N) ∈ trivQFoldSubmodule q m ω := by
  unfold trivQFoldSubmodule; simp only [show ¬ m < 2 by omega, ↓reduceIte]
  exact Submodule.subset_span (Or.inr ⟨J, hJ, u, v, hu, hv, α, hα, rfl⟩)

lemma qfoldWedge_add {N s q : ℕ} (ω : Fin s → ExtAlg N) (C₁ C₂ : QSet s q → ExtAlg N) :
    qfoldWedge ω (C₁ + C₂) = qfoldWedge ω C₁ + qfoldWedge ω C₂ := by
  simp only [qfoldWedge, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma qfoldWedge_smul {N s q : ℕ} (ω : Fin s → ExtAlg N) (c : ZMod 2) (C : QSet s q → ExtAlg N) :
    qfoldWedge ω (c • C) = c • qfoldWedge ω C := by
  simp only [qfoldWedge, Pi.smul_apply, ExtAlg.smul_mul_assoc', Finset.smul_sum]

/-- Every element of `trivQFoldSubmodule q m ω` is homogeneous of degree `m` and satisfies `qfoldWedge ω C = 0`! -/
lemma trivQFold_isHomog_and_syzygy {N s q m : ℕ} {ω : Fin s → ExtAlg N}
    (hω : ∀ i, ExtAlg.IsHomog 2 (ω i)) {C : QSet s q → ExtAlg N}
    (hC : C ∈ trivQFoldSubmodule q m ω) :
    (∀ I, ExtAlg.IsHomog m (C I)) ∧ qfoldWedge ω C = 0 := by
  by_cases hm : m < 2
  · unfold trivQFoldSubmodule at hC; simp only [hm, ↓reduceIte, Submodule.mem_bot] at hC
    subst hC; exact ⟨fun _ => ExtAlg.isHomog_zero m, by simp [qfoldWedge]⟩
  · unfold trivQFoldSubmodule at hC; simp only [hm, ↓reduceIte] at hC
    have hm2 : m - 2 + 2 = m := by omega
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hC
    · rintro g (⟨I, a, ha, α, hα, rfl⟩ | ⟨J, hJ, u, v, hu, hv, α, hα, rfl⟩)
      · refine ⟨fun K => ?_, ?_⟩
        · by_cases hKI : K = I
          · subst hKI; simp only [Pi.single_eq_same]; rw [← hm2]; exact ExtAlg.isHomog_mul hα (hω a)
          · simp only [Pi.single_eq_of_ne hKI]; exact ExtAlg.isHomog_zero m
        · unfold qfoldWedge
          rw [Finset.sum_eq_single I]
          · rw [Pi.single_eq_same, mul_assoc, ExtAlg.mul_prod_eq_zero_of_mem (by omega) (fun i _ => hω i) ha, mul_zero]
          · intro K _ hKI; rw [Pi.single_eq_of_ne hKI, zero_mul]
          · intro h; exact absurd (Finset.mem_univ I) h
      · let Iu : QSet s q := ⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]; omega⟩
        let Iv : QSet s q := ⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]; omega⟩
        refine ⟨fun K => ExtAlg.isHomog_add ?_ ?_, ?_⟩
        · change ExtAlg.IsHomog m ((Pi.single Iu (α * ω u) : QSet s q → ExtAlg N) K)
          by_cases hK : K = Iu
          · subst hK; simp only [Pi.single_eq_same]; rw [← hm2]; exact ExtAlg.isHomog_mul hα (hω u)
          · simp only [Pi.single_eq_of_ne hK]; exact ExtAlg.isHomog_zero m
        · change ExtAlg.IsHomog m ((Pi.single Iv (α * ω v) : QSet s q → ExtAlg N) K)
          by_cases hK : K = Iv
          · subst hK; simp only [Pi.single_eq_same]; rw [← hm2]; exact ExtAlg.isHomog_mul hα (hω v)
          · simp only [Pi.single_eq_of_ne hK]; exact ExtAlg.isHomog_zero m
        · rw [qfoldWedge_add]
          have h1 : qfoldWedge ω (Pi.single Iu (α * ω u)) = α * (∏ i ∈ J, ω i) := by
            unfold qfoldWedge; rw [Finset.sum_eq_single Iu]
            · rw [Pi.single_eq_same, mul_assoc, Finset.mul_prod_erase J ω hu]
            · intro K _ hK; rw [Pi.single_eq_of_ne hK, zero_mul]
            · intro h; exact absurd (Finset.mem_univ Iu) h
          have h2 : qfoldWedge ω (Pi.single Iv (α * ω v)) = α * (∏ i ∈ J, ω i) := by
            unfold qfoldWedge; rw [Finset.sum_eq_single Iv]
            · rw [Pi.single_eq_same, mul_assoc, Finset.mul_prod_erase J ω hv]
            · intro K _ hK; rw [Pi.single_eq_of_ne hK, zero_mul]
            · intro h; exact absurd (Finset.mem_univ Iv) h
          rw [h1, h2, ExtAlg.add_self_eq_zero]
    · exact ⟨fun _ => ExtAlg.isHomog_zero m, by simp [qfoldWedge]⟩
    · intro x y _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
      exact ⟨fun I => ExtAlg.isHomog_add (hx1 I) (hy1 I), by rw [qfoldWedge_add, hx2, hy2, add_zero]⟩
    · intro c x _ ⟨hx1, hx2⟩
      exact ⟨fun I => ExtAlg.isHomog_smul c (hx1 I), by rw [qfoldWedge_smul, hx2, smul_zero]⟩

/-- Embeddings of `Fin s` and `Fin M` into `Fin (1 + s + M)` for the adapted basis `E = 𝔽₂·e ⊕ F ⊕ H₀`. -/
def embF (s M : ℕ) : Fin s ↪ Fin (1 + s + M) := ⟨fun j => ⟨1 + j.1, by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩

def embH (s M : ℕ) : Fin M ↪ Fin (1 + s + M) := ⟨fun k => ⟨1 + s + k.1, by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩

@[simp] lemma embF_val (s M : ℕ) (j : Fin s) : (embF s M j).1 = 1 + j.1 := rfl
@[simp] lemma embH_val (s M : ℕ) (k : Fin M) : (embH s M k).1 = 1 + s + k.1 := rfl

/-- Lift `g : ExtAlg M` into `ExtAlg (1 + s + M)` supported on `range (embH s M)`. -/
def liftH {s M : ℕ} (g : ExtAlg M) : ExtAlg (1 + s + M) :=
  ⟨fun U =>
    if h : ∀ x ∈ U, 1 + s ≤ x.1 then
      g.coeff (U.attach.image fun x => ⟨x.1.1 - (1 + s), by have := h x.1 x.2; omega⟩)
    else 0⟩

/-- Project `f : ExtAlg (1 + s + M)` onto the `ε * φ_S` component in `ExtAlg M` (`coeffA f S`). -/
def coeffA {s M : ℕ} (f : ExtAlg (1 + s + M)) (S : Finset (Fin s)) : ExtAlg M := ⟨fun U => f.coeff (insert ⟨0, by omega⟩ (S.map (embF s M) ∪ U.map (embH s M)))⟩

/-- Project `f : ExtAlg (1 + s + M)` onto the pure-`φ_S` (no `ε`) component in `ExtAlg M` (`coeffB f S`). -/
def coeffB {s M : ℕ} (f : ExtAlg (1 + s + M)) (S : Finset (Fin s)) : ExtAlg M := ⟨fun U => f.coeff (S.map (embF s M) ∪ U.map (embH s M))⟩

@[simp] lemma coeffA_zero {s M : ℕ} (S : Finset (Fin s)) : coeffA (0 : ExtAlg (1 + s + M)) S = 0 := rfl
@[simp] lemma coeffB_zero {s M : ℕ} (S : Finset (Fin s)) : coeffB (0 : ExtAlg (1 + s + M)) S = 0 := rfl

lemma coeffA_add {s M : ℕ} (f g : ExtAlg (1 + s + M)) (S : Finset (Fin s)) : coeffA (f + g) S = coeffA f S + coeffA g S := rfl

lemma coeffB_add {s M : ℕ} (f g : ExtAlg (1 + s + M)) (S : Finset (Fin s)) : coeffB (f + g) S = coeffB f S + coeffB g S := rfl

lemma coeffA_smul {s M : ℕ} (c : ZMod 2) (f : ExtAlg (1 + s + M)) (S : Finset (Fin s)) : coeffA (c • f) S = c • coeffA f S := rfl

lemma coeffB_smul {s M : ℕ} (c : ZMod 2) (f : ExtAlg (1 + s + M)) (S : Finset (Fin s)) : coeffB (c • f) S = c • coeffB f S := rfl

lemma coeffA_sum {s M : ℕ} {ι : Type*} (t : Finset ι) (f : ι → ExtAlg (1 + s + M)) (S : Finset (Fin s)) :
    coeffA (∑ i ∈ t, f i) S = ∑ i ∈ t, coeffA (f i) S := by
  ext U; simp [coeffA, ExtAlg.coeff_sum]

lemma coeffB_sum {s M : ℕ} {ι : Type*} (t : Finset ι) (f : ι → ExtAlg (1 + s + M)) (S : Finset (Fin s)) :
    coeffB (∑ i ∈ t, f i) S = ∑ i ∈ t, coeffB (f i) S := by
  ext U; simp [coeffB, ExtAlg.coeff_sum]

/-- Disjointness of `idx0`, `embF`, and `embH` images inside `Fin (1 + s + M)`. -/
private lemma disjoint_embF_embH {s M : ℕ} (S : Finset (Fin s)) (U : Finset (Fin M)) : Disjoint (S.map (embF s M)) (U.map (embH s M)) :=
  Finset.disjoint_left.mpr fun x h1 h2 => by
    rcases Finset.mem_map.mp h1 with ⟨j, _, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨k, _, hEq⟩; have := congrArg Fin.val hEq; simp only [embF_val, embH_val] at this; omega

private lemma zero_notMem_embF_union_embH {s M : ℕ} (S : Finset (Fin s)) (U : Finset (Fin M)) :
    (⟨0, by omega⟩ : Fin (1 + s + M)) ∉ S.map (embF s M) ∪ U.map (embH s M) := by
  intro hm; rcases Finset.mem_union.mp hm with h1 | h2
  · rcases Finset.mem_map.mp h1 with ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; simp only [embF_val] at this; omega
  · rcases Finset.mem_map.mp h2 with ⟨k, _, hEq⟩; have := congrArg Fin.val hEq; simp only [embH_val] at this; omega

private lemma liftH_map_eq {s M : ℕ} (g : ExtAlg M) (U : Finset (Fin M)) :
    (liftH (s := s) g).coeff (U.map (embH s M)) = g.coeff U := by
  have hall : ∀ x ∈ U.map (embH s M), 1 + s ≤ x.1 := fun x hx => by
    rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩; simp only [embH_val]; omega
  change (if h : ∀ x ∈ U.map (embH s M), 1 + s ≤ x.1 then _ else 0) = g.coeff U
  split_ifs
  congr 1; ext k; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_map]
  constructor
  · rintro ⟨x, ⟨k', hk', rfl⟩, hEq⟩
    have : k' = k := Fin.ext (by have := congrArg Fin.val hEq; simp only [embH_val] at this; omega)
    rwa [← this]
  · intro hk; exact ⟨embH s M k, ⟨k, hk, rfl⟩, Fin.ext (by simp only [embH_val]; omega)⟩

lemma liftH_isHomog {s M m : ℕ} {g : ExtAlg M} (hg : ExtAlg.IsHomog m g) :
    ExtAlg.IsHomog m (liftH (s := s) g) := fun V hV => by
  simp only [liftH] at hV
  split_ifs at hV with hall
  · have hc := hg _ hV
    have hinj : Set.InjOn (fun x : {x // x ∈ V} => (⟨x.1.1 - (1 + s), by have := hall x.1 x.2; omega⟩ : Fin M))
        (V.attach : Set {x // x ∈ V}) := fun x₁ _ x₂ _ hEq => Subtype.ext <| Fin.ext (by
      have h1 := hall x₁.1 x₁.2; have h2 := hall x₂.1 x₂.2
      have hv := congrArg Fin.val hEq; dsimp only at hv; omega)
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach] at hc; exact hc
  · exact absurd rfl hV

lemma liftH_mul {s M : ℕ} (g₁ g₂ : ExtAlg M) :
    liftH (s := s) (g₁ * g₂) = liftH (s := s) g₁ * liftH (s := s) g₂ := by
  ext V
  by_cases hall : ∀ x ∈ V, 1 + s ≤ x.1
  · let U : Finset (Fin M) := V.attach.image fun x => ⟨x.1.1 - (1 + s), by have := hall x.1 x.2; omega⟩
    have hV_eq : V = U.map (embH s M) := by
      ext x; simp only [Finset.mem_map, U, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hx; exact ⟨⟨x.1 - (1 + s), by have := hall x hx; omega⟩, ⟨x, hx, rfl⟩,
          Fin.ext (by have := hall x hx; simp only [embH_val]; omega)⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        have hEq : embH s M ⟨y.1 - (1 + s), by have := hall y hy; omega⟩ = y := Fin.ext (by have := hall y hy; simp only [embH_val]; omega)
        rwa [hEq]
    rw [hV_eq, liftH_map_eq, ExtAlg.mul_coeff, ExtAlg.mul_coeff]
    refine Finset.sum_bij (fun T _ => T.map (embH s M)) ?_ ?_ ?_ ?_
    · intro T hT; exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hT))
    · intro T₁ _ T₂ _ hEq; ext k; constructor <;> intro hk
      · have : embH s M k ∈ T₂.map (embH s M) := hEq ▸ Finset.mem_map.mpr ⟨k, hk, rfl⟩
        rcases Finset.mem_map.mp this with ⟨k', hk', he⟩; exact ((embH s M).injective he) ▸ hk'
      · have : embH s M k ∈ T₁.map (embH s M) := hEq.symm ▸ Finset.mem_map.mpr ⟨k, hk, rfl⟩
        rcases Finset.mem_map.mp this with ⟨k', hk', he⟩; exact ((embH s M).injective he) ▸ hk'
    · intro W hW
      have hWU : W ⊆ U.map (embH s M) := Finset.mem_powerset.mp hW; let T : Finset (Fin M) := U.filter fun k => embH s M k ∈ W
      refine ⟨T, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
      ext x; simp only [Finset.mem_map, T, Finset.mem_filter]
      constructor
      · rintro ⟨k, ⟨_, hkW⟩, rfl⟩; exact hkW
      · intro hxW; rcases Finset.mem_map.mp (hWU hxW) with ⟨k, hkU, rfl⟩; exact ⟨k, ⟨hkU, hxW⟩, rfl⟩
    · intro T _
      have hsdiff : U.map (embH s M) \ T.map (embH s M) = (U \ T).map (embH s M) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_map]
        constructor
        · rintro ⟨⟨k, hkU, rfl⟩, hnot⟩; exact ⟨k, ⟨hkU, fun hkT => hnot ⟨k, hkT, rfl⟩⟩, rfl⟩
        · rintro ⟨k, ⟨hkU, hkT⟩, rfl⟩; exact ⟨⟨k, hkU, rfl⟩, fun ⟨k', hk', he⟩ => hkT (((embH s M).injective he) ▸ hk')⟩
      rw [hsdiff, liftH_map_eq, liftH_map_eq]
  · change (if h : ∀ x ∈ V, 1 + s ≤ x.1 then _ else 0) = _
    simp only [hall, ↓reduceDIte, ExtAlg.mul_coeff]; symm; refine Finset.sum_eq_zero fun W _ => ?_; change (if h : ∀ x ∈ W, 1 + s ≤ x.1 then _ else 0) * (if h : ∀ x ∈ V \ W, 1 + s ≤ x.1 then _ else 0) = 0
    by_cases h1 : ∀ x ∈ W, 1 + s ≤ x.1
    · have h2 : ¬ ∀ x ∈ V \ W, 1 + s ≤ x.1 := fun h2 => hall fun x hx =>
        if hxW : x ∈ W then h1 x hxW else h2 x (Finset.mem_sdiff.mpr ⟨hx, hxW⟩)
      simp only [h2, ↓reduceDIte, mul_zero]
    · simp only [h1, ↓reduceDIte, zero_mul]

/-- Extensionality on `ExtAlg (1 + s + M)` via `coeffA` and `coeffB`! -/
lemma extAlg_eq_zero_of_coeffA_coeffB {s M : ℕ} {f : ExtAlg (1 + s + M)}
    (hA : ∀ S : Finset (Fin s), coeffA f S = 0)
    (hB : ∀ S : Finset (Fin s), coeffB f S = 0) : f = 0 := by
  ext V; let S : Finset (Fin s) := Finset.univ.filter fun j => embF s M j ∈ V; let U : Finset (Fin M) := Finset.univ.filter fun k => embH s M k ∈ V
  by_cases h0 : (⟨0, by omega⟩ : Fin (1 + s + M)) ∈ V
  · have hV : V = insert ⟨0, by omega⟩ (S.map (embF s M) ∪ U.map (embH s M)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map, S, U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_cases hx0 : x.1 = 0
        · exact Or.inl (Fin.ext hx0)
        · by_cases hx1 : x.1 < 1 + s
          · exact Or.inr (Or.inl ⟨⟨x.1 - 1, by omega⟩, by
              have hEq : embF s M ⟨x.1 - 1, by omega⟩ = x := Fin.ext (by simp only [embF_val]; omega)
              rwa [hEq], Fin.ext (by simp only [embF_val]; omega)⟩)
          · exact Or.inr (Or.inr ⟨⟨x.1 - (1 + s), by omega⟩, by
              have hEq : embH s M ⟨x.1 - (1 + s), by omega⟩ = x := Fin.ext (by simp only [embH_val]; omega)
              rwa [hEq], Fin.ext (by simp only [embH_val]; omega)⟩)
      · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩)
        · exact h0
        · exact hj
        · exact hk
    rw [hV]; exact congrArg (fun g : ExtAlg M => g.coeff U) (hA S)
  · have hV : V = S.map (embF s M) ∪ U.map (embH s M) := by
      ext x; simp only [Finset.mem_union, Finset.mem_map, S, U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hx0 : x.1 ≠ 0 := fun hz => h0 ((Fin.ext hz : x = ⟨0, by omega⟩) ▸ hx)
        by_cases hx1 : x.1 < 1 + s
        · exact Or.inl ⟨⟨x.1 - 1, by omega⟩, by
            have hEq : embF s M ⟨x.1 - 1, by omega⟩ = x := Fin.ext (by simp only [embF_val]; omega)
            rwa [hEq], Fin.ext (by simp only [embF_val]; omega)⟩
        · exact Or.inr ⟨⟨x.1 - (1 + s), by omega⟩, by
            have hEq : embH s M ⟨x.1 - (1 + s), by omega⟩ = x := Fin.ext (by simp only [embH_val]; omega)
            rwa [hEq], Fin.ext (by simp only [embH_val]; omega)⟩
      · rintro (⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩)
        · exact hj
        · exact hk
    rw [hV]; exact congrArg (fun g : ExtAlg M => g.coeff U) (hB S)

lemma coeffA_isHomog {s M m : ℕ} {f : ExtAlg (1 + s + M)} (hf : ExtAlg.IsHomog m f) (S : Finset (Fin s)) :
    (m < S.card + 1 → coeffA f S = 0) ∧ (S.card + 1 ≤ m → ExtAlg.IsHomog (m - 1 - S.card) (coeffA f S)) := by
  have hcard : ∀ U : Finset (Fin M),
      (insert (⟨0, by omega⟩ : Fin (1 + s + M)) (S.map (embF s M) ∪ U.map (embH s M))).card =
      1 + S.card + U.card := fun U => by
    rw [Finset.card_insert_of_notMem (zero_notMem_embF_union_embH S U), Finset.card_union_of_disjoint (disjoint_embF_embH S U), Finset.card_map, Finset.card_map]; omega
  refine ⟨fun hlt => ?_, fun hle U hU => ?_⟩
  · ext U; by_contra hne
    have := hf _ hne; rw [hcard] at this; omega
  · have := hf _ hU; rw [hcard] at this; omega

lemma coeffB_isHomog {s M m : ℕ} {f : ExtAlg (1 + s + M)} (hf : ExtAlg.IsHomog m f) (S : Finset (Fin s)) :
    (m < S.card → coeffB f S = 0) ∧ (S.card ≤ m → ExtAlg.IsHomog (m - S.card) (coeffB f S)) := by
  have hcard : ∀ U : Finset (Fin M),
      (S.map (embF s M) ∪ U.map (embH s M)).card = S.card + U.card := fun U => by
    rw [Finset.card_union_of_disjoint (disjoint_embF_embH S U), Finset.card_map, Finset.card_map]
  refine ⟨fun hlt => ?_, fun hle U hU => ?_⟩
  · ext U; by_contra hne
    have := hf _ hne; rw [hcard] at this; omega
  · have := hf _ hU; rw [hcard] at this; omega

/-- Helper: every subset `W ⊆ S.map embF ∪ U.map embH` decomposes uniquely into `(S₁ ⊆ S, U₁ ⊆ U)`. -/
private lemma powerset_embF_union_embH_sum {s M : ℕ} (S : Finset (Fin s)) (U : Finset (Fin M))
    (F : Finset (Fin (1 + s + M)) → ZMod 2) :
    (∑ W ∈ (S.map (embF s M) ∪ U.map (embH s M)).powerset, F W) =
      ∑ S₁ ∈ S.powerset, ∑ U₁ ∈ U.powerset, F (S₁.map (embF s M) ∪ U₁.map (embH s M)) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun W _ => (S.filter fun j => embF s M j ∈ W, U.filter fun k => embH s M k ∈ W))
    ?_ ?_ ?_ ?_
  · intro W _; exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  · intro W₁ hW₁ W₂ hW₂ hEq
    have h1 := (Prod.mk.inj hEq).1; have h2 := (Prod.mk.inj hEq).2; have hsub1 := Finset.mem_powerset.mp hW₁; have hsub2 := Finset.mem_powerset.mp hW₂; ext x; constructor <;> intro hx
    · rcases Finset.mem_union.mp (hsub1 hx) with hF | hH
      · rcases Finset.mem_map.mp hF with ⟨j, hjS, rfl⟩
        have : j ∈ S.filter fun j => embF s M j ∈ W₂ := h1 ▸ Finset.mem_filter.mpr ⟨hjS, hx⟩; exact (Finset.mem_filter.mp this).2
      · rcases Finset.mem_map.mp hH with ⟨k, hkU, rfl⟩
        have : k ∈ U.filter fun k => embH s M k ∈ W₂ := h2 ▸ Finset.mem_filter.mpr ⟨hkU, hx⟩; exact (Finset.mem_filter.mp this).2
    · rcases Finset.mem_union.mp (hsub2 hx) with hF | hH
      · rcases Finset.mem_map.mp hF with ⟨j, hjS, rfl⟩
        have : j ∈ S.filter fun j => embF s M j ∈ W₁ := h1.symm ▸ Finset.mem_filter.mpr ⟨hjS, hx⟩; exact (Finset.mem_filter.mp this).2
      · rcases Finset.mem_map.mp hH with ⟨k, hkU, rfl⟩
        have : k ∈ U.filter fun k => embH s M k ∈ W₁ := h2.symm ▸ Finset.mem_filter.mpr ⟨hkU, hx⟩; exact (Finset.mem_filter.mp this).2
  · intro ⟨S₁, U₁⟩ hSU
    have hS₁ := Finset.mem_powerset.mp (Finset.mem_product.mp hSU).1; have hU₁ := Finset.mem_powerset.mp (Finset.mem_product.mp hSU).2
    refine ⟨S₁.map (embF s M) ∪ U₁.map (embH s M), Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.map_subset_map.mpr hS₁) (Finset.map_subset_map.mpr hU₁)), Prod.ext ?_ ?_⟩
    · ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨j', hj', he⟩ | ⟨k, _, he⟩⟩
        · exact ((embF s M).injective he) ▸ hj'
        · exfalso; have := congrArg Fin.val he; simp only [embF_val, embH_val] at this; omega
      · intro hj; exact ⟨hS₁ hj, Or.inl ⟨j, hj, rfl⟩⟩
    · ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨j, _, he⟩ | ⟨k', hk', he⟩⟩
        · exfalso; have := congrArg Fin.val he; simp only [embF_val, embH_val] at this; omega
        · exact ((embH s M).injective he) ▸ hk'
      · intro hk; exact ⟨hU₁ hk, Or.inr ⟨k, hk, rfl⟩⟩
  · intro W hW
    have hsub := Finset.mem_powerset.mp hW; congr 1; ext x; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter]
    constructor
    · intro hx; rcases Finset.mem_union.mp (hsub hx) with hF | hH
      · rcases Finset.mem_map.mp hF with ⟨j, hjS, rfl⟩; exact Or.inl ⟨j, ⟨hjS, hx⟩, rfl⟩
      · rcases Finset.mem_map.mp hH with ⟨k, hkU, rfl⟩; exact Or.inr ⟨k, ⟨hkU, hx⟩, rfl⟩
    · rintro (⟨j, ⟨_, hj⟩, rfl⟩ | ⟨k, ⟨_, hk⟩, rfl⟩) <;> assumption

private lemma sdiff_embF_union_embH {s M : ℕ} {S₁ S : Finset (Fin s)} {U₁ U : Finset (Fin M)} :
    (S.map (embF s M) ∪ U.map (embH s M)) \ (S₁.map (embF s M) ∪ U₁.map (embH s M)) =
      (S \ S₁).map (embF s M) ∪ (U \ U₁).map (embH s M) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro ⟨⟨j, hjS, rfl⟩ | ⟨k, hkU, rfl⟩, hnot⟩
    · exact Or.inl ⟨j, ⟨hjS, fun hj1 => hnot (Or.inl ⟨j, hj1, rfl⟩)⟩, rfl⟩
    · exact Or.inr ⟨k, ⟨hkU, fun hk1 => hnot (Or.inr ⟨k, hk1, rfl⟩)⟩, rfl⟩
  · rintro (⟨j, ⟨hjS, hj1⟩, rfl⟩ | ⟨k, ⟨hkU, hk1⟩, rfl⟩)
    · refine ⟨Or.inl ⟨j, hjS, rfl⟩, fun h => ?_⟩
      rcases h with ⟨j', hj', he⟩ | ⟨k', _, he⟩
      · exact hj1 (((embF s M).injective he) ▸ hj')
      · have := congrArg Fin.val he; simp only [embF_val, embH_val] at this; omega
    · refine ⟨Or.inr ⟨k, hkU, rfl⟩, fun h => ?_⟩
      rcases h with ⟨j', _, he⟩ | ⟨k', hk', he⟩
      · have := congrArg Fin.val he; simp only [embF_val, embH_val] at this; omega
      · exact hk1 (((embH s M).injective he) ▸ hk')

/-- **Master `coeffB` Product Formula:**
For ANY `f, g : ExtAlg (1 + s + M)` and ANY `S : Finset (Fin s)`:
`coeffB (f * g) S = ∑ S₁ ∈ S.powerset, coeffB f S₁ * coeffB g (S \ S₁)`. -/
lemma coeffB_mul {s M : ℕ} (f g : ExtAlg (1 + s + M)) (S : Finset (Fin s)) :
    coeffB (f * g) S = ∑ S₁ ∈ S.powerset, coeffB f S₁ * coeffB g (S \ S₁) := by
  ext U; simp only [coeffB, ExtAlg.mul_coeff, ExtAlg.coeff_sum]; rw [powerset_embF_union_embH_sum S U]
  refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun U₁ _ => ?_
  rw [sdiff_embF_union_embH]

/-- **Master `coeffA` Product Formula:**
For ANY `f, g : ExtAlg (1 + s + M)` and ANY `S : Finset (Fin s)`:
`coeffA (f * g) S = ∑ S₁ ∈ S.powerset, (coeffA f S₁ * coeffB g (S \ S₁) + coeffB f S₁ * coeffA g (S \ S₁))`. -/
lemma coeffA_mul {s M : ℕ} (f g : ExtAlg (1 + s + M)) (S : Finset (Fin s)) :
    coeffA (f * g) S =
      ∑ S₁ ∈ S.powerset, (coeffA f S₁ * coeffB g (S \ S₁) + coeffB f S₁ * coeffA g (S \ S₁)) := by
  ext U; simp only [coeffA, coeffB, ExtAlg.mul_coeff, ExtAlg.coeff_sum, ExtAlg.add_coeff]; let idx0 : Fin (1 + s + M) := ⟨0, by omega⟩
  let V : Finset (Fin (1 + s + M)) := S.map (embF s M) ∪ U.map (embH s M); have h0V : idx0 ∉ V := zero_notMem_embF_union_embH S U
  have hpow : (insert idx0 V).powerset = V.powerset ∪ V.powerset.image (insert idx0) := by
    ext W; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hW
      by_cases h0 : idx0 ∈ W
      · refine Or.inr ⟨W.erase idx0, fun x hx => ?_, Finset.insert_erase h0⟩
        have hmem := hW (Finset.mem_of_mem_erase hx); exact (Finset.mem_insert.mp hmem).resolve_left (Finset.ne_of_mem_erase hx)
      · exact Or.inl fun x hx => (Finset.mem_insert.mp (hW hx)).resolve_left fun hx0 => h0 (hx0 ▸ hx)
    · rintro (hW | ⟨W', hW', rfl⟩)
      · exact hW.trans (Finset.subset_insert _ _)
      · exact Finset.insert_subset_insert idx0 hW'
  have hdisj : Disjoint V.powerset (V.powerset.image (insert idx0)) :=
    Finset.disjoint_left.mpr fun W h1 h2 => by
      rcases Finset.mem_image.mp h2 with ⟨W', _, rfl⟩; exact h0V (Finset.mem_powerset.mp h1 (Finset.mem_insert_self idx0 W'))
  have hinj : Set.InjOn (insert idx0) (V.powerset : Set (Finset (Fin (1 + s + M)))) :=
    fun W₁ h1 W₂ h2 hEq => by
      have h01 : idx0 ∉ W₁ := fun h => h0V (Finset.mem_powerset.mp h1 h); have h02 : idx0 ∉ W₂ := fun h => h0V (Finset.mem_powerset.mp h2 h); rw [← Finset.erase_insert h01, ← Finset.erase_insert h02, hEq]
  rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj, add_comm, ← Finset.sum_add_distrib]; change ∑ W ∈ V.powerset, _ = _; rw [powerset_embF_union_embH_sum S U]
  refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U₁ _ => ?_
  have h0W : idx0 ∉ S₁.map (embF s M) ∪ U₁.map (embH s M) := zero_notMem_embF_union_embH S₁ U₁
  have hs1 : insert idx0 V \ insert idx0 (S₁.map (embF s M) ∪ U₁.map (embH s M)) =
      (S \ S₁).map (embF s M) ∪ (U \ U₁).map (embH s M) := by
    rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem h0V]; exact sdiff_embF_union_embH
  have hs2 : insert idx0 V \ (S₁.map (embF s M) ∪ U₁.map (embH s M)) =
      insert idx0 ((S \ S₁).map (embF s M) ∪ (U \ U₁).map (embH s M)) := by
    rw [Finset.insert_sdiff_of_notMem _ h0W]; exact congrArg (insert idx0) sdiff_embF_union_embH
  rw [hs1, hs2]

/-- In an adapted basis (`ω_i(e, f_j) = δ_{ij}`, `ω_i(e, H_0) = 0`), `coeffA (ωE i) S` is nonzero
ONLY at `S = {i}` where it equals `1 : ExtAlg M`! -/
lemma coeffA_adapted_omega {s M : ℕ} {ω : ExtAlg (1 + s + M)} (h2 : ExtAlg.IsHomog 2 ω)
    (i : Fin s)
    (hf : ∀ j : Fin s, ω.coeff ({⟨0, by omega⟩, embF s M j} : Finset (Fin (1 + s + M))) = if i = j then 1 else 0)
    (hH : ∀ k : Fin M, ω.coeff ({⟨0, by omega⟩, embH s M k} : Finset (Fin (1 + s + M))) = 0)
    (S : Finset (Fin s)) :
    coeffA ω S = if S = {i} then 1 else 0 := by
  ext U; simp only [coeffA]
  by_cases hU : U = ∅
  · subst hU
    by_cases hS : S = {i}
    · subst hS
      have hset : insert (⟨0, by omega⟩ : Fin (1 + s + M)) (({i} : Finset (Fin s)).map (embF s M) ∪ (∅ : Finset (Fin M)).map (embH s M)) =
          {⟨0, by omega⟩, embF s M i} := by simp
      rw [hset, hf i]; simp
    · simp only [hS, ↓reduceIte, ExtAlg.zero_coeff]
      by_cases hSc : S.card = 1
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hSc
        have hij : i ≠ j := fun h => hS (by rw [h])
        have hset : insert (⟨0, by omega⟩ : Fin (1 + s + M)) (({j} : Finset (Fin s)).map (embF s M) ∪ (∅ : Finset (Fin M)).map (embH s M)) =
            {⟨0, by omega⟩, embF s M j} := by simp
        rw [hset, hf j]; simp [hij]
      · by_contra hne
        have hc := h2 _ hne; rw [Finset.card_insert_of_notMem (zero_notMem_embF_union_embH S ∅), Finset.map_empty, Finset.union_empty, Finset.card_map] at hc; omega
  · have hRHS : (if S = {i} then (1 : ExtAlg M) else 0).coeff U = 0 := by split_ifs <;> simp [hU]
    rw [hRHS]
    by_cases hS0 : S = ∅
    · subst hS0
      by_cases hUc : U.card = 1
      · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hUc
        have hset : insert (⟨0, by omega⟩ : Fin (1 + s + M)) ((∅ : Finset (Fin s)).map (embF s M) ∪ ({k} : Finset (Fin M)).map (embH s M)) =
            {⟨0, by omega⟩, embH s M k} := by simp
        rw [hset, hH k]
      · by_contra hne
        have hc := h2 _ hne; rw [Finset.card_insert_of_notMem (zero_notMem_embF_union_embH ∅ U), Finset.map_empty, Finset.empty_union, Finset.card_map] at hc; omega
    · by_contra hne
      have hc := h2 _ hne; rw [Finset.card_insert_of_notMem (zero_notMem_embF_union_embH S U), Finset.card_union_of_disjoint (disjoint_embF_embH S U), Finset.card_map, Finset.card_map] at hc
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0); have h2' : 1 ≤ U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU); omega

/-- Exact `coeffB` and `coeffA` of `∏ i ∈ I, ωE i` at `S = ∅` and `S = {a}`! -/
lemma coeffB_prod_empty {s M : ℕ} (ωE : Fin s → ExtAlg (1 + s + M)) (I : Finset (Fin s)) :
    coeffB (∏ i ∈ I, ωE i) ∅ = ∏ i ∈ I, coeffB (ωE i) ∅ := by
  classical
  induction I using Finset.induction_on with
  | empty => ext U; simp [coeffB]
  | insert a I ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, coeffB_mul]; simp [ih]

lemma coeffA_prod_adapted {s M : ℕ} (ωE : Fin s → ExtAlg (1 + s + M))
    (hA : ∀ i S, coeffA (ωE i) S = if S = {i} then 1 else 0) (I : Finset (Fin s)) :
    coeffA (∏ i ∈ I, ωE i) ∅ = 0 ∧
    ∀ a : Fin s, coeffA (∏ i ∈ I, ωE i) {a} = if a ∈ I then ∏ i ∈ I.erase a, coeffB (ωE i) ∅ else 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      refine ⟨?_, fun a => ?_⟩
      · ext U; simp [coeffA]
      · ext U; simp [coeffA]
  | insert b I hb ih =>
      refine ⟨?_, fun a => ?_⟩
      · rw [Finset.prod_insert hb, coeffA_mul]
        simp [hA b ∅, ih.1]
      · rw [Finset.prod_insert hb, coeffA_mul]
        have hpow : ({a} : Finset (Fin s)).powerset = {∅, {a}} := by ext T; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton, Finset.subset_singleton_iff]
        have hne : (∅ : Finset (Fin s)) ≠ {a} := (Finset.singleton_ne_empty a).symm; rw [hpow, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
        simp only [Finset.sdiff_empty, Finset.sdiff_self, hA b ∅, show (∅ : Finset (Fin s)) ≠ {b} from (Finset.singleton_ne_empty b).symm,
          ↓reduceIte, zero_mul, zero_add, ih.1, mul_zero, add_zero, coeffB_prod_empty]
        by_cases hab : a = b
        · subst hab
          rw [hA a {a}]; simp only [↓reduceIte, one_mul, Finset.mem_insert_self, Finset.erase_insert hb, ih.2 a, hb, mul_zero, zero_add]
        · have hne_ab : ({a} : Finset (Fin s)) ≠ {b} := fun h => hab (Finset.singleton_injective h)
          rw [hA b {a}]; simp only [hne_ab, ↓reduceIte, zero_mul, add_zero, ih.2 a, Finset.mem_insert, hab, false_or]
          by_cases haI : a ∈ I
          · simp only [haI, ↓reduceIte, Finset.erase_insert_of_ne (Ne.symm hab), Finset.prod_insert (fun h => hb (Finset.mem_of_mem_erase h))]
          · simp [haI]

/-- Leading `coeffB` of a product when `f` has `coeffB f T = 0` for all `|T| < r`. -/
lemma coeffB_mul_leading {s M : ℕ} {f g : ExtAlg (1 + s + M)} {r : ℕ}
    (hfB : ∀ T : Finset (Fin s), T.card < r → coeffB f T = 0)
    (S : Finset (Fin s)) (hS : S.card = r) :
    coeffB (f * g) S = coeffB f S * coeffB g ∅ := by
  rw [coeffB_mul, Finset.sum_eq_single S]
  · simp
  · intro S₁ hS₁ hne
    have hlt : S₁.card < r := by have hss : S₁ ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hS₁, hne⟩; have := Finset.card_lt_card hss; omega
    rw [hfB S₁ hlt, zero_mul]
  · intro hm; exact absurd (Finset.mem_powerset.mpr (le_refl S)) hm

/-- Leading `coeffA` of `f * ∏ i ∈ I, ωE i` when `f` vanishes in `A` below `r` and in `B` below `r - 1`! -/
lemma coeffA_mul_prod_leading {s M : ℕ} (ωE : Fin s → ExtAlg (1 + s + M))
    (hA_om : ∀ i S, coeffA (ωE i) S = if S = {i} then 1 else 0)
    {f : ExtAlg (1 + s + M)} {r : ℕ}
    (hfA : ∀ S : Finset (Fin s), S.card < r → coeffA f S = 0)
    (hfB : ∀ T : Finset (Fin s), T.card + 1 < r → coeffB f T = 0)
    (I : Finset (Fin s)) (S : Finset (Fin s)) (hS : S.card = r) :
    coeffA (f * ∏ i ∈ I, ωE i) S = coeffA f S * (∏ i ∈ I, coeffB (ωE i) ∅) +
      ∑ a ∈ S, (if a ∈ I then coeffB f (S.erase a) * (∏ i ∈ I.erase a, coeffB (ωE i) ∅) else 0) := by
  rw [coeffA_mul, Finset.sum_add_distrib]
  have hpart1 : (∑ S₁ ∈ S.powerset, coeffA f S₁ * coeffB (∏ i ∈ I, ωE i) (S \ S₁)) =
      coeffA f S * (∏ i ∈ I, coeffB (ωE i) ∅) := by
    rw [Finset.sum_eq_single S]
    · simp [coeffB_prod_empty]
    · intro S₁ hS₁ hne
      have hlt : S₁.card < r := by have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hS₁, hne⟩); omega
      rw [hfA S₁ hlt, zero_mul]
    · intro hm; exact absurd (Finset.mem_powerset.mpr (le_refl S)) hm
  have hpart2 : (∑ S₁ ∈ S.powerset, coeffB f S₁ * coeffA (∏ i ∈ I, ωE i) (S \ S₁)) =
      ∑ a ∈ S, (if a ∈ I then coeffB f (S.erase a) * (∏ i ∈ I.erase a, coeffB (ωE i) ∅) else 0) := by
    have hfilt : (∑ S₁ ∈ S.powerset, coeffB f S₁ * coeffA (∏ i ∈ I, ωE i) (S \ S₁)) =
        ∑ S₁ ∈ S.powerset.filter (fun T => (S \ T).card = 1), coeffB f S₁ * coeffA (∏ i ∈ I, ωE i) (S \ S₁) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun S₁ hS₁ hnot => ?_; have hsub := Finset.mem_powerset.mp hS₁
      have hcard_eq : S₁.card + (S \ S₁).card = r := by rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub, hS]
      have hne1 : (S \ S₁).card ≠ 1 := fun hc => hnot (Finset.mem_filter.mpr ⟨hS₁, hc⟩)
      by_cases h0 : (S \ S₁).card = 0
      · have hE : S \ S₁ = ∅ := Finset.card_eq_zero.mp h0
        rw [hE, (coeffA_prod_adapted ωE hA_om I).1, mul_zero]
      · have hlt : S₁.card + 1 < r := by omega
        rw [hfB S₁ hlt, zero_mul]
    rw [hfilt]
    refine Finset.sum_bij (fun S₁ hS₁ => (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose)
      ?_ ?_ ?_ ?_
    · intro S₁ hS₁
      set a := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose
      have hspec : S \ S₁ = {a} := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose_spec
      have hmem : a ∈ S \ S₁ := by rw [hspec]; exact Finset.mem_singleton_self a
      exact (Finset.mem_sdiff.mp hmem).1
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hsub1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1; have hsub2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
      have hs1 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose_spec; have hs2 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₂).2).choose_spec
      have hsd : S \ S₁ = S \ S₂ := by rw [hs1, hs2, hEq]
      rw [← Finset.sdiff_sdiff_eq_self hsub1, ← Finset.sdiff_sdiff_eq_self hsub2, hsd]
    · intro a ha
      have hsd : S \ S.erase a = {a} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hxS, hnot⟩; by_contra hne; exact hnot ⟨hne, hxS⟩
        · rintro rfl; exact ⟨ha, fun h => h.1 rfl⟩
      have hmem : S.erase a ∈ S.powerset.filter (fun T => (S \ T).card = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.erase_subset a S), by rw [hsd]; simp⟩
      refine ⟨S.erase a, hmem, ?_⟩
      have hspec := (Finset.card_eq_one.mp (Finset.mem_filter.mp hmem).2).choose_spec; exact (Finset.singleton_injective (hsd.symm.trans hspec)).symm
    · intro S₁ hS₁
      set a := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose
      have ha_eq : S \ S₁ = {a} := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose_spec; have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
      have hS1_eq : S₁ = S.erase a := by rw [← Finset.sdiff_sdiff_eq_self hsub, ha_eq]; exact Finset.sdiff_singleton_eq_erase a S
      rw [ha_eq, hS1_eq, (coeffA_prod_adapted ωE hA_om I).2 a]
      split_ifs <;> simp
  rw [hpart1, hpart2]

/-- Lifting lemma (Type B): lift any `g ∈ trivQFoldSubmodule q m₀ ω0` by multiplying its generators
by `φ_T` (`|T| = r`, `m₀ + r = m`) to obtain `G ∈ trivQFoldSubmodule q m ωE` matching `g` at
`coeffB · T`, vanishing in `coeffB` for all `|T'| < r` (and `T' ≠ T` of size `r`), and vanishing
in `coeffA` for all `|S| ≤ r`! -/
lemma lift_trivQFold_B {s M q m r : ℕ} (ωE : Fin s → ExtAlg (1 + s + M))
    (hA_om : ∀ i S, coeffA (ωE i) S = if S = {i} then 1 else 0)
    (T : Finset (Fin s)) (hT : T.card = r) (hr : r ≤ m)
    {g : QSet s q → ExtAlg M}
    (hg : g ∈ trivQFoldSubmodule q (m - r) (fun i => coeffB (ωE i) ∅)) :
    ∃ G ∈ trivQFoldSubmodule q m ωE, (∀ I S, S.card ≤ r → coeffA (G I) S = 0) ∧ (∀ I T', T'.card < r → coeffB (G I) T' = 0) ∧
      (∀ I T', T'.card = r → coeffB (G I) T' = if T' = T then g I else 0) := by
  by_cases hmr : m - r < 2
  · unfold trivQFoldSubmodule at hg; simp only [hmr, ↓reduceIte, Submodule.mem_bot] at hg
    subst hg; exact ⟨0, Submodule.zero_mem _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => by simp⟩
  · have hm2 : 2 ≤ m := by omega
    unfold trivQFoldSubmodule at hg; simp only [hmr, ↓reduceIte] at hg; let φT : ExtAlg (1 + s + M) := ExtAlg.basisElem (T.map (embF s M))
    have hφT_hom : ExtAlg.IsHomog r φT := by have := ExtAlg.isHomog_basisElem (T.map (embF s M)); rwa [Finset.card_map, hT] at this
    have hφT_A : ∀ (α : ExtAlg M) (S : Finset (Fin s)), coeffA (φT * liftH α) S = 0 := fun α S => by
      ext U; simp only [coeffA, φT, ExtAlg.basisElem_mul_coeff, ExtAlg.zero_coeff]
      split_ifs with hsub
      · dsimp only [liftH]; split_ifs with hall
        · exfalso
          have h0 : (⟨0, by omega⟩ : Fin (1 + s + M)) ∈ insert ⟨0, by omega⟩ (S.map (embF s M) ∪ U.map (embH s M)) \ T.map (embF s M) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun hm => by
              rcases Finset.mem_map.mp hm with ⟨j, _, he⟩; have := congrArg Fin.val he; simp only [embF_val] at this; omega⟩
          have := hall _ h0; dsimp only at this; omega
        · rfl
      · rfl
    have hφT_B : ∀ (α : ExtAlg M) (T' : Finset (Fin s)),
        coeffB (φT * liftH α) T' = if T' = T then α else 0 := fun α T' => by
      ext U; simp only [coeffB, φT, ExtAlg.basisElem_mul_coeff]
      by_cases hEq : T' = T
      · rcases hEq with rfl
        have hsub : T'.map (embF s M) ⊆ T'.map (embF s M) ∪ U.map (embH s M) := Finset.subset_union_left; simp only [hsub, ↓reduceIte]
        rw [Finset.union_sdiff_cancel_left (disjoint_embF_embH T' U), liftH_map_eq]
      · simp only [hEq, ↓reduceIte, ExtAlg.zero_coeff]
        split_ifs with hsub
        · dsimp only [liftH]; split_ifs with hall
          · exfalso; apply hEq
            have hTT' : T ⊆ T' := fun j hj => by
              rcases Finset.mem_union.mp (hsub (Finset.mem_map.mpr ⟨j, hj, rfl⟩)) with hF | hH
              · rcases Finset.mem_map.mp hF with ⟨j', hj', he⟩; exact ((embF s M).injective he) ▸ hj'
              · rcases Finset.mem_map.mp hH with ⟨k, _, he⟩; have := congrArg Fin.val he; simp only [embF_val, embH_val] at this; omega
            have hT'T : T' ⊆ T := fun j hj => by
              by_contra hnot
              have hmem : embF s M j ∈ (T'.map (embF s M) ∪ U.map (embH s M)) \ T.map (embF s M) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩),
                  fun hm => by rcases Finset.mem_map.mp hm with ⟨j', hj', he⟩; exact hnot (((embF s M).injective he) ▸ hj')⟩
              have := hall _ hmem; simp only [embF_val] at this; omega
            exact Finset.Subset.antisymm hT'T hTT'
          · rfl
        · rfl
    have hmul_props : ∀ (α : ExtAlg M) (a : Fin s), (∀ S, S.card ≤ r → coeffA (φT * liftH α * ωE a) S = 0) ∧ (∀ T', T'.card < r → coeffB (φT * liftH α * ωE a) T' = 0) ∧
        (∀ T', T'.card = r → coeffB (φT * liftH α * ωE a) T' = if T' = T then α * coeffB (ωE a) ∅ else 0) := fun α a => by
      refine ⟨fun S hS => ?_, fun T' hT' => ?_, fun T' hT' => ?_⟩
      · rw [coeffA_mul]
        refine Finset.sum_eq_zero fun S₁ hS₁ => ?_
        rw [hφT_A, zero_mul, zero_add, hφT_B]
        by_cases h1 : S₁ = T
        · rcases h1 with rfl
          have hsub : S₁ ⊆ S := Finset.mem_powerset.mp hS₁; have hEq : S₁ = S := Finset.eq_of_subset_of_card_le hsub (by omega)
          rcases hEq with rfl; simp only [↓reduceIte, Finset.sdiff_self, hA_om a ∅, show (∅ : Finset (Fin s)) ≠ {a} from (Finset.singleton_ne_empty a).symm, mul_zero]
        · simp [h1]
      · rw [coeffB_mul]
        refine Finset.sum_eq_zero fun S₁ hS₁ => ?_
        rw [hφT_B]
        have hne : S₁ ≠ T := fun h => by
          have := Finset.card_le_card (Finset.mem_powerset.mp hS₁); rw [h, hT] at this; omega
        simp [hne]
      · rw [coeffB_mul]
        by_cases hEq : T' = T
        · rcases hEq with rfl; simp only [↓reduceIte]
          rw [Finset.sum_eq_single T']
          · simp [hφT_B]
          · intro S₁ _ hne; simp [hφT_B, hne]
          · intro hm; exact absurd (Finset.mem_powerset.mpr (le_refl T')) hm
        · simp only [hEq, ↓reduceIte]
          refine Finset.sum_eq_zero fun S₁ hS₁ => ?_
          have hne : S₁ ≠ T := fun h => hEq (Finset.eq_of_subset_of_card_le (h ▸ Finset.mem_powerset.mp hS₁) (by omega)).symm; simp [hφT_B, hne]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro g (⟨I, a, ha, α, hα, rfl⟩ | ⟨J, hJ, u, v, hu, hv, α, hα, rfl⟩)
      · have hα_hom : ExtAlg.IsHomog (m - 2) (φT * liftH α) := by
          have := ExtAlg.isHomog_mul hφT_hom (liftH_isHomog hα)
          rwa [show r + (m - r - 2) = m - 2 by omega] at this
        refine ⟨Pi.single I (φT * liftH α * ωE a), mem_trivQFold_type1 hm2 I ha hα_hom, ?_, ?_, ?_⟩
        · intro K S hS; by_cases hKI : K = I
          · subst hKI; simp only [Pi.single_eq_same]; exact (hmul_props α a).1 S hS
          · simp [Pi.single_eq_of_ne hKI]
        · intro K T' hT'; by_cases hKI : K = I
          · subst hKI; simp only [Pi.single_eq_same]; exact (hmul_props α a).2.1 T' hT'
          · simp [Pi.single_eq_of_ne hKI]
        · intro K T' hT'; by_cases hKI : K = I
          · subst hKI; simp only [Pi.single_eq_same]; exact (hmul_props α a).2.2 T' hT'
          · simp [Pi.single_eq_of_ne hKI]
      · have hα_hom : ExtAlg.IsHomog (m - 2) (φT * liftH α) := by
          have := ExtAlg.isHomog_mul hφT_hom (liftH_isHomog hα)
          rwa [show r + (m - r - 2) = m - 2 by omega] at this
        let Iu : QSet s q := ⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]; omega⟩
        let Iv : QSet s q := ⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]; omega⟩
        refine ⟨Pi.single Iu (φT * liftH α * ωE u) + Pi.single Iv (φT * liftH α * ωE v), mem_trivQFold_type2 hm2 J hJ hu hv hα_hom, ?_, ?_, ?_⟩
        · intro K S hS; simp only [Pi.add_apply, coeffA_add]
          have h1 : coeffA ((Pi.single Iu (φT * liftH α * ωE u) : QSet s q → ExtAlg _) K) S = 0 := by
            by_cases hK : K = Iu; · subst hK; simp [(hmul_props α u).1 S hS]
            · simp [Pi.single_eq_of_ne hK]
          have h2 : coeffA ((Pi.single Iv (φT * liftH α * ωE v) : QSet s q → ExtAlg _) K) S = 0 := by
            by_cases hK : K = Iv; · subst hK; simp [(hmul_props α v).1 S hS]
            · simp [Pi.single_eq_of_ne hK]
          rw [h1, h2, add_zero]
        · intro K T' hT'; simp only [Pi.add_apply, coeffB_add]
          have h1 : coeffB ((Pi.single Iu (φT * liftH α * ωE u) : QSet s q → ExtAlg _) K) T' = 0 := by
            by_cases hK : K = Iu; · subst hK; simp [(hmul_props α u).2.1 T' hT']
            · simp [Pi.single_eq_of_ne hK]
          have h2 : coeffB ((Pi.single Iv (φT * liftH α * ωE v) : QSet s q → ExtAlg _) K) T' = 0 := by
            by_cases hK : K = Iv; · subst hK; simp [(hmul_props α v).2.1 T' hT']
            · simp [Pi.single_eq_of_ne hK]
          rw [h1, h2, add_zero]
        · intro K T' hT'; simp only [Pi.add_apply, coeffB_add]
          have h1 : coeffB ((Pi.single Iu (φT * liftH α * ωE u) : QSet s q → ExtAlg _) K) T' =
              if T' = T then (Pi.single Iu (α * coeffB (ωE u) ∅) : QSet s q → ExtAlg M) K else 0 := by
            by_cases hK : K = Iu; · subst hK; simp [(hmul_props α u).2.2 T' hT']
            · simp [Pi.single_eq_of_ne hK]
          have h2 : coeffB ((Pi.single Iv (φT * liftH α * ωE v) : QSet s q → ExtAlg _) K) T' =
              if T' = T then (Pi.single Iv (α * coeffB (ωE v) ∅) : QSet s q → ExtAlg M) K else 0 := by
            by_cases hK : K = Iv; · subst hK; simp [(hmul_props α v).2.2 T' hT']
            · simp [Pi.single_eq_of_ne hK]
          rw [h1, h2]; by_cases hEq : T' = T <;> simp [hEq, Iu, Iv]
    · exact ⟨0, Submodule.zero_mem _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => by simp⟩
    · rintro x y _ _ ⟨Gx, hGx, hAx, hBx1, hBx2⟩ ⟨Gy, hGy, hAy, hBy1, hBy2⟩
      refine ⟨Gx + Gy, Submodule.add_mem _ hGx hGy,
        fun I S hS => by simp [coeffA_add, hAx I S hS, hAy I S hS],
        fun I T' hT' => by simp [coeffB_add, hBx1 I T' hT', hBy1 I T' hT'],
        fun I T' hT' => by simp only [Pi.add_apply, coeffB_add, hBx2 I T' hT', hBy2 I T' hT']; split_ifs <;> simp⟩
    · rintro c x _ ⟨Gx, hGx, hAx, hBx1, hBx2⟩
      refine ⟨c • Gx, Submodule.smul_mem _ c hGx,
        fun I S hS => by simp [coeffA_smul, hAx I S hS],
        fun I T' hT' => by simp [coeffB_smul, hBx1 I T' hT'],
        fun I T' hT' => by simp only [Pi.smul_apply, coeffB_smul, hBx2 I T' hT']; split_ifs <;> simp⟩

/-- Lifting lemma (Type A): lift any `g ∈ trivQFoldSubmodule q (m - 1 - r) ω0` by multiplying its
generators by `ε * φ_S` (`|S| = r`, `r + 1 ≤ m`) to obtain `G ∈ trivQFoldSubmodule q m ωE`
whose `coeffB` is **IDENTICALLY ZERO**, `coeffA` vanishes below `r`, and `coeffA · S' = if S' = S then g else 0`! -/
lemma lift_trivQFold_A {s M q m r : ℕ} (ωE : Fin s → ExtAlg (1 + s + M))
    (S : Finset (Fin s)) (hS : S.card = r) (hr : r + 1 ≤ m)
    {g : QSet s q → ExtAlg M}
    (hg : g ∈ trivQFoldSubmodule q (m - 1 - r) (fun i => coeffB (ωE i) ∅)) :
    ∃ G ∈ trivQFoldSubmodule q m ωE, (∀ I T, coeffB (G I) T = 0) ∧ (∀ I S', S'.card < r → coeffA (G I) S' = 0) ∧
      (∀ I S', S'.card = r → coeffA (G I) S' = if S' = S then g I else 0) := by
  by_cases hmr : m - 1 - r < 2
  · unfold trivQFoldSubmodule at hg; simp only [hmr, ↓reduceIte, Submodule.mem_bot] at hg
    subst hg; exact ⟨0, Submodule.zero_mem _, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => by simp⟩
  · have hm2 : 2 ≤ m := by omega
    unfold trivQFoldSubmodule at hg; simp only [hmr, ↓reduceIte] at hg; let εφS : ExtAlg (1 + s + M) := ExtAlg.basisElem (insert ⟨0, by omega⟩ (S.map (embF s M)))
    have hεφS_hom : ExtAlg.IsHomog (r + 1) εφS := by
      have h0 : (⟨0, by omega⟩ : Fin (1 + s + M)) ∉ S.map (embF s M) := fun hm => by
        rcases Finset.mem_map.mp hm with ⟨j, _, he⟩; have := congrArg Fin.val he; simp only [embF_val] at this; omega
      have := ExtAlg.isHomog_basisElem (insert ⟨0, by omega⟩ (S.map (embF s M)))
      rwa [Finset.card_insert_of_notMem h0, Finset.card_map, hS] at this
    have hεφS_B : ∀ (α : ExtAlg M) (T : Finset (Fin s)), coeffB (εφS * liftH α) T = 0 := fun α T => by
      ext U; simp only [coeffB, εφS, ExtAlg.basisElem_mul_coeff, ExtAlg.zero_coeff]
      split_ifs with hsub
      · exfalso; exact zero_notMem_embF_union_embH T U (hsub (Finset.mem_insert_self _ _))
      · rfl
    have hεφS_A : ∀ (α : ExtAlg M) (S' : Finset (Fin s)),
        coeffA (εφS * liftH α) S' = if S' = S then α else 0 := fun α S' => by
      ext U; simp only [coeffA, εφS, ExtAlg.basisElem_mul_coeff]
      by_cases hEq : S' = S
      · rcases hEq with rfl
        have hsub : insert (⟨0, by omega⟩ : Fin (1 + s + M)) (S'.map (embF s M)) ⊆
            insert ⟨0, by omega⟩ (S'.map (embF s M) ∪ U.map (embH s M)) :=
          Finset.insert_subset_insert _ Finset.subset_union_left
        simp only [hsub, ↓reduceIte]; rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem (zero_notMem_embF_union_embH S' U), Finset.union_sdiff_cancel_left (disjoint_embF_embH S' U), liftH_map_eq]
      · simp only [hEq, ↓reduceIte, ExtAlg.zero_coeff]
        split_ifs with hsub
        · dsimp only [liftH]; split_ifs with hall
          · exfalso; apply hEq
            have hSS' : S ⊆ S' := fun j hj => by
              have hm := hsub (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩)); rcases Finset.mem_insert.mp hm with h0 | hU
              · have := congrArg Fin.val h0; simp only [embF_val] at this; omega
              · rcases Finset.mem_union.mp hU with hF | hH
                · rcases Finset.mem_map.mp hF with ⟨j', hj', he⟩; exact ((embF s M).injective he) ▸ hj'
                · rcases Finset.mem_map.mp hH with ⟨k, _, he⟩; have := congrArg Fin.val he; simp only [embF_val, embH_val] at this; omega
            have hS'S : S' ⊆ S := fun j hj => by
              by_contra hnot
              have hmem : embF s M j ∈ insert (⟨0, by omega⟩ : Fin (1 + s + M)) (S'.map (embF s M) ∪ U.map (embH s M)) \
                  insert ⟨0, by omega⟩ (S.map (embF s M)) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩)),
                  fun hm => by
                    rcases Finset.mem_insert.mp hm with h0 | hF
                    · have := congrArg Fin.val h0; simp only [embF_val] at this; omega
                    · rcases Finset.mem_map.mp hF with ⟨j', hj', he⟩; exact hnot (((embF s M).injective he) ▸ hj')⟩
              have := hall _ hmem; simp only [embF_val] at this; omega
            exact Finset.Subset.antisymm hS'S hSS'
          · rfl
        · rfl
    have hmul_props : ∀ (α : ExtAlg M) (a : Fin s), (∀ T, coeffB (εφS * liftH α * ωE a) T = 0) ∧ (∀ S', S'.card < r → coeffA (εφS * liftH α * ωE a) S' = 0) ∧
        (∀ S', S'.card = r → coeffA (εφS * liftH α * ωE a) S' = if S' = S then α * coeffB (ωE a) ∅ else 0) := fun α a => by
      refine ⟨fun T => by rw [coeffB_mul]; exact Finset.sum_eq_zero fun S₁ _ => by rw [hεφS_B, zero_mul],
        fun S' hS' => ?_, fun S' hS' => ?_⟩
      · rw [coeffA_mul]
        refine Finset.sum_eq_zero fun S₁ hS₁ => ?_
        rw [hεφS_B, zero_mul, add_zero, hεφS_A]
        have hne : S₁ ≠ S := fun h => by
          have := Finset.card_le_card (Finset.mem_powerset.mp hS₁); rw [h, hS] at this; omega
        simp [hne]
      · rw [coeffA_mul]
        by_cases hEq : S' = S
        · rcases hEq with rfl; simp only [↓reduceIte]
          rw [Finset.sum_eq_single S']
          · simp [hεφS_A, hεφS_B]
          · intro S₁ _ hne; simp [hεφS_A, hεφS_B, hne]
          · intro hm; exact absurd (Finset.mem_powerset.mpr (le_refl S')) hm
        · simp only [hEq, ↓reduceIte]
          refine Finset.sum_eq_zero fun S₁ hS₁ => ?_
          have hne : S₁ ≠ S := fun h => hEq (Finset.eq_of_subset_of_card_le (h ▸ Finset.mem_powerset.mp hS₁) (by omega)).symm; simp [hεφS_A, hεφS_B, hne]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro g (⟨I, a, ha, α, hα, rfl⟩ | ⟨J, hJ, u, v, hu, hv, α, hα, rfl⟩)
      · have hα_hom : ExtAlg.IsHomog (m - 2) (εφS * liftH α) := by
          have := ExtAlg.isHomog_mul hεφS_hom (liftH_isHomog hα)
          rwa [show r + 1 + (m - 1 - r - 2) = m - 2 by omega] at this
        refine ⟨Pi.single I (εφS * liftH α * ωE a), mem_trivQFold_type1 hm2 I ha hα_hom, ?_, ?_, ?_⟩
        · intro K T; by_cases hK : K = I
          · subst hK; simp [(hmul_props α a).1 T]
          · simp [Pi.single_eq_of_ne hK]
        · intro K S' hS'; by_cases hK : K = I
          · subst hK; simp [(hmul_props α a).2.1 S' hS']
          · simp [Pi.single_eq_of_ne hK]
        · intro K S' hS'; by_cases hK : K = I
          · subst hK; simp [(hmul_props α a).2.2 S' hS']
          · simp [Pi.single_eq_of_ne hK]
      · have hα_hom : ExtAlg.IsHomog (m - 2) (εφS * liftH α) := by
          have := ExtAlg.isHomog_mul hεφS_hom (liftH_isHomog hα)
          rwa [show r + 1 + (m - 1 - r - 2) = m - 2 by omega] at this
        let Iu : QSet s q := ⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]; omega⟩
        let Iv : QSet s q := ⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]; omega⟩
        refine ⟨Pi.single Iu (εφS * liftH α * ωE u) + Pi.single Iv (εφS * liftH α * ωE v), mem_trivQFold_type2 hm2 J hJ hu hv hα_hom, ?_, ?_, ?_⟩
        · intro K T; simp only [Pi.add_apply, coeffB_add]
          have h1 : coeffB ((Pi.single Iu (εφS * liftH α * ωE u) : QSet s q → ExtAlg _) K) T = 0 := by
            by_cases hK : K = Iu; · subst hK; simp [(hmul_props α u).1 T]
            · simp [Pi.single_eq_of_ne hK]
          have h2 : coeffB ((Pi.single Iv (εφS * liftH α * ωE v) : QSet s q → ExtAlg _) K) T = 0 := by
            by_cases hK : K = Iv; · subst hK; simp [(hmul_props α v).1 T]
            · simp [Pi.single_eq_of_ne hK]
          rw [h1, h2, add_zero]
        · intro K S' hS'; simp only [Pi.add_apply, coeffA_add]
          have h1 : coeffA ((Pi.single Iu (εφS * liftH α * ωE u) : QSet s q → ExtAlg _) K) S' = 0 := by
            by_cases hK : K = Iu; · subst hK; simp [(hmul_props α u).2.1 S' hS']
            · simp [Pi.single_eq_of_ne hK]
          have h2 : coeffA ((Pi.single Iv (εφS * liftH α * ωE v) : QSet s q → ExtAlg _) K) S' = 0 := by
            by_cases hK : K = Iv; · subst hK; simp [(hmul_props α v).2.1 S' hS']
            · simp [Pi.single_eq_of_ne hK]
          rw [h1, h2, add_zero]
        · intro K S' hS'; simp only [Pi.add_apply, coeffA_add]
          have h1 : coeffA ((Pi.single Iu (εφS * liftH α * ωE u) : QSet s q → ExtAlg _) K) S' =
              if S' = S then (Pi.single Iu (α * coeffB (ωE u) ∅) : QSet s q → ExtAlg M) K else 0 := by
            by_cases hK : K = Iu; · subst hK; simp [(hmul_props α u).2.2 S' hS']
            · simp [Pi.single_eq_of_ne hK]
          have h2 : coeffA ((Pi.single Iv (εφS * liftH α * ωE v) : QSet s q → ExtAlg _) K) S' =
              if S' = S then (Pi.single Iv (α * coeffB (ωE v) ∅) : QSet s q → ExtAlg M) K else 0 := by
            by_cases hK : K = Iv; · subst hK; simp [(hmul_props α v).2.2 S' hS']
            · simp [Pi.single_eq_of_ne hK]
          rw [h1, h2]; by_cases hEq : S' = S <;> simp [hEq, Iu, Iv]
    · exact ⟨0, Submodule.zero_mem _, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => by simp⟩
    · rintro x y _ _ ⟨Gx, hGx, hBx, hAx1, hAx2⟩ ⟨Gy, hGy, hBy, hAy1, hAy2⟩
      refine ⟨Gx + Gy, Submodule.add_mem _ hGx hGy,
        fun I T => by simp [coeffB_add, hBx I T, hBy I T],
        fun I S' hS' => by simp [coeffA_add, hAx1 I S' hS', hAy1 I S' hS'],
        fun I S' hS' => by simp only [Pi.add_apply, coeffA_add, hAx2 I S' hS', hAy2 I S' hS']; split_ifs <;> simp⟩
    · rintro c x _ ⟨Gx, hGx, hBx, hAx1, hAx2⟩
      refine ⟨c • Gx, Submodule.smul_mem _ c hGx,
        fun I T => by simp [coeffB_smul, hBx I T],
        fun I S' hS' => by simp [coeffA_smul, hAx1 I S' hS'],
        fun I S' hS' => by simp only [Pi.smul_apply, coeffA_smul, hAx2 I S' hS']; split_ifs <;> simp⟩

/-! ### 2.3 Master Inductive Rigidity Theorem `Star(q, m)` and Coordinate-Free All-`(s, k)` Rigidity -/

/-- Pullback of an `Alt2FormOn` along a linear map `L : E₂ →ₗ[ZMod 2] E₁`. -/
def pullAlt2 {E₁ E₂ : Type*} [AddCommGroup E₁] [Module (ZMod 2) E₁]
    [AddCommGroup E₂] [Module (ZMod 2) E₂]
    (L : E₂ →ₗ[ZMod 2] E₁) (α : Alt2FormOn E₁) : Alt2FormOn E₂ where
  bilin :=
    { toFun := fun x => (α.bilin (L x)).comp L
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => by simp [map_add]
      map_smul' := fun r x => LinearMap.ext fun y => by simp [map_smul] }
  alt x := α.alt (L x)

lemma alt2ToAltForm_pullAlt2 {E₁ E₂ : Type*} [AddCommGroup E₁] [Module (ZMod 2) E₁]
    [AddCommGroup E₂] [Module (ZMod 2) E₂]
    (L : E₂ →ₗ[ZMod 2] E₁) (α : Alt2FormOn E₁) :
    alt2ToAltForm (pullAlt2 L α) = (alt2ToAltForm α).compLinearMap L := by
  ext v; rfl

/-- Coordinate change on `ExtAlg` induced by a linear equivalence `e : (Fin N₁ → ZMod 2) ≃ₗ (Fin N₂ → ZMod 2)`. -/
def mapExt {N₁ N₂ : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2)) (m : ℕ) (f : ExtAlg N₁) : ExtAlg N₂ := toExtAlg ((ofExtAlg m f).compLinearMap e.symm.toLinearMap)

lemma mapExt_isHomog {N₁ N₂ : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2)) (m : ℕ) (f : ExtAlg N₁) : ExtAlg.IsHomog m (mapExt e m f) := toExtAlg_isHomog _

lemma mapExt_zero {N₁ N₂ : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2)) (m : ℕ) :
    mapExt e m 0 = 0 := by
  dsimp only [mapExt]; have h0 : ofExtAlg m (0 : ExtAlg N₁) = 0 := by simp [ofExtAlg]
  rw [h0]; have h1 : (0 : AltFormOn (Fin N₁ → ZMod 2) m).compLinearMap e.symm.toLinearMap = 0 := by ext v; rfl
  rw [h1]; ext S; simp [toExtAlg]

private lemma mapExt_add {N₁ N₂ : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2)) (m : ℕ) (f g : ExtAlg N₁) :
    mapExt e m (f + g) = mapExt e m f + mapExt e m g := by
  dsimp only [mapExt]; rw [ofExtAlg_add]
  have h1 : (ofExtAlg m f + ofExtAlg m g).compLinearMap e.symm.toLinearMap =
      (ofExtAlg m f).compLinearMap e.symm.toLinearMap + (ofExtAlg m g).compLinearMap e.symm.toLinearMap := by ext v; rfl
  rw [h1, toExtAlg_add]

private lemma mapExt_smul {N₁ N₂ : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2)) (m : ℕ)
    (c : ZMod 2) (f : ExtAlg N₁) : mapExt e m (c • f) = c • mapExt e m f := by
  dsimp only [mapExt]; rw [ofExtAlg_smul]
  have h1 : (c • ofExtAlg m f).compLinearMap e.symm.toLinearMap = c • (ofExtAlg m f).compLinearMap e.symm.toLinearMap := by ext v; rfl
  rw [h1, toExtAlg_smul]

private lemma mapExt_sum {N₁ N₂ : ℕ} {ι : Type*} (t : Finset ι)
    (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2)) (m : ℕ) (f : ι → ExtAlg N₁) :
    mapExt e m (∑ i ∈ t, f i) = ∑ i ∈ t, mapExt e m (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mapExt_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mapExt_add, ih]

private lemma mapExt_mul {N₁ N₂ p q : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2))
    {f g : ExtAlg N₁} (hf : ExtAlg.IsHomog p f) (hg : ExtAlg.IsHomog q g) :
    mapExt e (p + q) (f * g) = mapExt e p f * mapExt e q g := by
  have hfg : f * g = toExtAlg (wedgeAlt (ofExtAlg p f) (ofExtAlg q g)) := by rw [toExtAlg_wedgeAlt, toExtAlg_ofExtAlg hf, toExtAlg_ofExtAlg hg]
  dsimp only [mapExt]; rw [hfg, ofExtAlg_toExtAlg, wedgeAlt_compLinearMap, toExtAlg_wedgeAlt]

lemma mapExt_toExtAlg {N₁ N₂ m : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2))
    (f : AltFormOn (Fin N₁ → ZMod 2) m) :
    mapExt e m (toExtAlg f) = toExtAlg (f.compLinearMap e.symm.toLinearMap) := by
  dsimp only [mapExt]; rw [ofExtAlg_toExtAlg]

lemma mapExt_symm_mapExt {N₁ N₂ m : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2))
    {f : ExtAlg N₁} (hf : ExtAlg.IsHomog m f) :
    mapExt e.symm m (mapExt e m f) = f := by
  dsimp only [mapExt]; rw [ofExtAlg_toExtAlg]
  have hcomp : ((ofExtAlg m f).compLinearMap e.symm.toLinearMap).compLinearMap e.symm.symm.toLinearMap = ofExtAlg m f := by ext v; simp
  rw [hcomp, toExtAlg_ofExtAlg hf]

private lemma mapExt_prod_deg2 {N₁ N₂ s : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2))
    (ω : Fin s → ExtAlg N₁) (hω : ∀ i, ExtAlg.IsHomog 2 (ω i)) (I : Finset (Fin s)) :
    mapExt e (I.card * 2) (∏ i ∈ I, ω i) = ∏ i ∈ I, mapExt e 2 (ω i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.card_empty, zero_mul, Finset.prod_empty]
      have h1 : (1 : ExtAlg N₁) = toExtAlg (AlternatingMap.constOfIsEmpty (ZMod 2) (Fin N₁ → ZMod 2) (Fin 0) (1 : ZMod 2)) := by
        ext U; dsimp only [toExtAlg]; by_cases hU : U.card = 0
        · have hE : U = ∅ := Finset.card_eq_zero.mp hU; subst hE; simp
        · have hne : U ≠ ∅ := fun h => hU (by rw [h]; simp); simp [hU, hne]
      rw [h1, mapExt_toExtAlg]; ext U; dsimp only [toExtAlg]; by_cases hU : U.card = 0
      · have hE : U = ∅ := Finset.card_eq_zero.mp hU; subst hE; simp
      · have hne : U ≠ ∅ := fun h => hU (by rw [h]; simp); simp [hU, hne]
  | insert a I ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hhom : ExtAlg.IsHomog (I.card * 2) (∏ i ∈ I, ω i) := ExtAlg.isHomog_prod I ω (fun i _ => hω i); have hEq : (I.card + 1) * 2 = 2 + I.card * 2 := by omega
      rw [hEq, mapExt_mul e (hω a) hhom, ih]

lemma mapExt_qfoldWedge {N₁ N₂ s q m : ℕ}
    (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2))
    (ω : Fin s → ExtAlg N₁) (hω : ∀ i, ExtAlg.IsHomog 2 (ω i))
    (C : QSet s q → ExtAlg N₁) (hC : ∀ I, ExtAlg.IsHomog m (C I)) :
    mapExt e (m + q * 2) (qfoldWedge ω C) =
      qfoldWedge (fun i => mapExt e 2 (ω i)) (fun I => mapExt e m (C I)) := by
  unfold qfoldWedge; rw [mapExt_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hhom : ExtAlg.IsHomog (q * 2) (∏ i ∈ I.1, ω i) := by have := ExtAlg.isHomog_prod I.1 ω (fun i _ => hω i); rwa [I.2] at this
  rw [mapExt_mul e (hC I) hhom]; congr 1; have h := mapExt_prod_deg2 e ω hω I.1; rwa [I.2] at h

lemma mapExt_trivQFold {N₁ N₂ s q m : ℕ}
    (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2))
    (ω : Fin s → ExtAlg N₁) (hω : ∀ i, ExtAlg.IsHomog 2 (ω i))
    {C : QSet s q → ExtAlg N₁} (hC : C ∈ trivQFoldSubmodule q m ω) :
    (fun I => mapExt e m (C I)) ∈ trivQFoldSubmodule q m (fun i => mapExt e 2 (ω i)) := by
  by_cases hm : m < 2
  · unfold trivQFoldSubmodule at hC ⊢; simp only [hm, ↓reduceIte, Submodule.mem_bot] at hC ⊢
    subst hC; funext I; exact mapExt_zero e m
  · have hm2 : 2 ≤ m := by omega
    have hm_eq : m - 2 + 2 = m := by omega
    unfold trivQFoldSubmodule at hC; simp only [hm, ↓reduceIte] at hC
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hC
    · rintro g (⟨I, a, ha, α, hα, rfl⟩ | ⟨J, hJ, u, v, hu, hv, α, hα, rfl⟩)
      · have hEq : (fun K => mapExt e m ((Pi.single I (α * ω a) : QSet s q → ExtAlg N₁) K)) =
            Pi.single I (mapExt e (m - 2) α * mapExt e 2 (ω a)) := by
          funext K; by_cases hK : K = I
          · subst hK; simp only [Pi.single_eq_same]; conv_lhs => rw [← hm_eq, mapExt_mul e hα (hω a)]
          · simp only [Pi.single_eq_of_ne hK]; exact mapExt_zero e m
        rw [hEq]; exact mem_trivQFold_type1 hm2 I ha (mapExt_isHomog e _ α)
      · let Iu : QSet s q := ⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]; omega⟩
        let Iv : QSet s q := ⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]; omega⟩
        have hEq : (fun K => mapExt e m (((Pi.single Iu (α * ω u) + Pi.single Iv (α * ω v)) : QSet s q → ExtAlg N₁) K)) = Pi.single Iu (mapExt e (m - 2) α * mapExt e 2 (ω u)) +
            Pi.single Iv (mapExt e (m - 2) α * mapExt e 2 (ω v)) := by
          funext K; simp only [Pi.add_apply, mapExt_add]
          congr 1
          · by_cases hK : K = Iu
            · subst hK; simp only [Pi.single_eq_same]; conv_lhs => rw [← hm_eq, mapExt_mul e hα (hω u)]
            · simp only [Pi.single_eq_of_ne hK]; exact mapExt_zero e m
          · by_cases hK : K = Iv
            · subst hK; simp only [Pi.single_eq_same]; conv_lhs => rw [← hm_eq, mapExt_mul e hα (hω v)]
            · simp only [Pi.single_eq_of_ne hK]; exact mapExt_zero e m
        rw [hEq]; exact mem_trivQFold_type2 hm2 J hJ hu hv (mapExt_isHomog e _ α)
    · have h0 : (fun I : QSet s q => mapExt e m ((0 : QSet s q → ExtAlg N₁) I)) = 0 :=
        funext fun _ => mapExt_zero e m
      rw [h0]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have : (fun I => mapExt e m ((x + y) I)) = (fun I => mapExt e m (x I)) + (fun I => mapExt e m (y I)) := funext fun I => mapExt_add e m (x I) (y I); rw [this]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      have : (fun I => mapExt e m ((c • x) I)) = c • (fun I => mapExt e m (x I)) := funext fun I => mapExt_smul e m c (x I); rw [this]; exact Submodule.smul_mem _ c hx

/-- Every coordinate of `C ∈ trivQFoldSubmodule q m ω` (`m ≥ 2`) lies in `∑ j, Λ^{m-2} * ω j`. -/
lemma trivQFold_coord_mem_span_omega {N s q m : ℕ} (hm : 2 ≤ m) {ω : Fin s → ExtAlg N}
    {C : QSet s q → ExtAlg N} (hC : C ∈ trivQFoldSubmodule q m ω) (I : QSet s q) :
    ∃ E : Fin s → ExtAlg N, (∀ j, ExtAlg.IsHomog (m - 2) (E j)) ∧ C I = ∑ j : Fin s, E j * ω j := by
  unfold trivQFoldSubmodule at hC; simp only [show ¬ m < 2 by omega, ↓reduceIte] at hC
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hC
  · rintro g (⟨K, a, _, α, hα, rfl⟩ | ⟨J, hJ, u, v, hu, hv, α, hα, rfl⟩)
    · by_cases hIK : I = K
      · subst hIK
        refine ⟨Pi.single a α, fun j => ?_, ?_⟩
        · by_cases hj : j = a
          · subst hj; simpa using hα
          · rw [Pi.single_eq_of_ne hj]; exact ExtAlg.isHomog_zero _
        · rw [Pi.single_eq_same, Finset.sum_eq_single a]
          · simp
          · intro j _ hja; simp [Pi.single_eq_of_ne hja]
          · intro hm; exact absurd (Finset.mem_univ a) hm
      · exact ⟨0, fun _ => ExtAlg.isHomog_zero _, by simp [Pi.single_eq_of_ne hIK]⟩
    · let Iu : QSet s q := ⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]; omega⟩
      let Iv : QSet s q := ⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]; omega⟩
      let E₁ : Fin s → ExtAlg N := if I = Iu then Pi.single u α else 0; let E₂ : Fin s → ExtAlg N := if I = Iv then Pi.single v α else 0
      refine ⟨E₁ + E₂, fun j => ExtAlg.isHomog_add ?_ ?_, ?_⟩
      · dsimp only [E₁]; split_ifs
        · by_cases hj : j = u
          · subst hj; simpa using hα
          · rw [Pi.single_eq_of_ne hj]; exact ExtAlg.isHomog_zero _
        · exact ExtAlg.isHomog_zero _
      · dsimp only [E₂]; split_ifs
        · by_cases hj : j = v
          · subst hj; simpa using hα
          · rw [Pi.single_eq_of_ne hj]; exact ExtAlg.isHomog_zero _
        · exact ExtAlg.isHomog_zero _
      · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        congr 1
        · change (Pi.single Iu (α * ω u) : QSet s q → ExtAlg N) I = ∑ j, E₁ j * ω j
          dsimp only [E₁]; by_cases hI : I = Iu
          · simp only [hI, ↓reduceIte, Pi.single_eq_same]
            rw [Finset.sum_eq_single u]; · simp
            · intro j _ hju; simp [Pi.single_eq_of_ne hju]
            · intro hm; exact absurd (Finset.mem_univ u) hm
          · simp [hI]
        · change (Pi.single Iv (α * ω v) : QSet s q → ExtAlg N) I = ∑ j, E₂ j * ω j
          dsimp only [E₂]; by_cases hI : I = Iv
          · simp only [hI, ↓reduceIte, Pi.single_eq_same]
            rw [Finset.sum_eq_single v]; · simp
            · intro j _ hjv; simp [Pi.single_eq_of_ne hjv]
            · intro hm; exact absurd (Finset.mem_univ v) hm
          · simp [hI]
  · exact ⟨0, fun _ => ExtAlg.isHomog_zero _, by simp⟩
  · rintro x y _ _ ⟨Ex, hEx1, hEx2⟩ ⟨Ey, hEy1, hEy2⟩
    exact ⟨Ex + Ey, fun j => ExtAlg.isHomog_add (hEx1 j) (hEy1 j), by
      simp [Pi.add_apply, hEx2, hEy2, add_mul, Finset.sum_add_distrib]⟩
  · rintro c x _ ⟨Ex, hEx1, hEx2⟩
    exact ⟨c • Ex, fun j => ExtAlg.isHomog_smul c (hEx1 j), by
      simp [Pi.smul_apply, hEx2, ExtAlg.smul_mul_assoc', Finset.smul_sum]⟩

/-- Canonical pushforward `pushMin` from `QSet s (q + 1)` to `QSet s q` by peeling off `J.min'`. -/
def pushMin {N s q : ℕ} (ω : Fin s → ExtAlg N) (F : QSet s (q + 1) → ExtAlg N) : QSet s q → ExtAlg N :=
  fun I => ∑ J : QSet s (q + 1),
    let mJ := J.1.min' (Finset.card_pos.mp (by omega))
    if J.1.erase mJ = I.1 then F J * ω mJ else 0

private lemma pushMin_add {N s q : ℕ} (ω : Fin s → ExtAlg N) (F₁ F₂ : QSet s (q + 1) → ExtAlg N) :
    pushMin ω (F₁ + F₂) = pushMin ω F₁ + pushMin ω F₂ := by
  funext I; simp only [pushMin, Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => by split_ifs <;> simp

private lemma pushMin_smul {N s q : ℕ} (ω : Fin s → ExtAlg N) (c : ZMod 2) (F : QSet s (q + 1) → ExtAlg N) :
    pushMin ω (c • F) = c • pushMin ω F := by
  funext I; simp only [pushMin, Pi.smul_apply, ExtAlg.smul_mul_assoc', Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => by split_ifs <;> simp

lemma qfoldWedge_pushMin {N s q : ℕ} (ω : Fin s → ExtAlg N) (F : QSet s (q + 1) → ExtAlg N) :
    qfoldWedge ω (pushMin ω F) = qfoldWedge ω F := by
  unfold qfoldWedge pushMin
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  let mJ : Fin s := J.1.min' (Finset.card_pos.mp (by omega)); have hmJ : mJ ∈ J.1 := Finset.min'_mem J.1 _
  let I_J : QSet s q := ⟨J.1.erase mJ, by rw [Finset.card_erase_of_mem hmJ, J.2]; omega⟩
  rw [Finset.sum_eq_single I_J]
  · dsimp only [I_J, mJ]; simp only [↓reduceIte, mul_assoc]
    rw [Finset.mul_prod_erase J.1 ω (Finset.min'_mem _ _)]
  · intro I _ hne
    have hne' : J.1.erase mJ ≠ I.1 := fun h => hne (Subtype.ext h.symm); dsimp only [mJ] at hne'; simp [hne']
  · intro hm; exact absurd (Finset.mem_univ I_J) hm

/-- `pushMin` maps `trivQFoldSubmodule (q + 1) (m - 2) ω` into `trivQFoldSubmodule q m ω`! -/
lemma pushMin_mem_trivQFold {N s q m : ℕ} (hm : 2 ≤ m) {ω : Fin s → ExtAlg N}
    (hω : ∀ i, ExtAlg.IsHomog 2 (ω i)) {F : QSet s (q + 1) → ExtAlg N}
    (hF : F ∈ trivQFoldSubmodule (q + 1) (m - 2) ω) :
    pushMin ω F ∈ trivQFoldSubmodule q m ω := by
  by_cases hm4 : m - 2 < 2
  · unfold trivQFoldSubmodule at hF; simp only [hm4, ↓reduceIte, Submodule.mem_bot] at hF
    subst hF; have h0 : pushMin ω (0 : QSet s (q + 1) → ExtAlg N) = 0 := by funext I; simp [pushMin]
    rw [h0]; exact Submodule.zero_mem _
  · have hm_eq : m - 2 - 2 + 2 = m - 2 := by omega
    unfold trivQFoldSubmodule at hF; simp only [hm4, ↓reduceIte] at hF
    have hpush_single : ∀ (J : QSet s (q + 1)) (x : ExtAlg N),
        let mJ := J.1.min' (Finset.card_pos.mp (by omega))
        pushMin ω (Pi.single J x) =
          Pi.single (⟨J.1.erase mJ, by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), J.2]; omega⟩ : QSet s q) (x * ω mJ) := by
      intro J x; dsimp only; let mJ := J.1.min' (Finset.card_pos.mp (by omega))
      let I_J : QSet s q := ⟨J.1.erase mJ, by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), J.2]; omega⟩
      funext I; unfold pushMin
      rw [Finset.sum_eq_single J]
      · simp only [Pi.single_eq_same]
        by_cases hI : I = I_J
        · subst hI; simp [I_J, mJ]
        · have hne : J.1.erase mJ ≠ I.1 := fun h => hI (Subtype.ext h.symm)
          dsimp only [mJ] at hne; rw [Pi.single_eq_of_ne hI]; simp [hne]
      · intro K _ hKJ; simp [Pi.single_eq_of_ne hKJ]
      · intro hm; exact absurd (Finset.mem_univ J) hm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · rintro g (⟨J, a, ha, α, hα, rfl⟩ | ⟨L, hL, u, v, hu, hv, α, hα, rfl⟩)
      · rw [hpush_single]
        let mJ := J.1.min' (Finset.card_pos.mp (by omega)); let I_J : QSet s q := ⟨J.1.erase mJ, by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), J.2]; omega⟩
        by_cases ham : a = mJ
        · have h0 : α * ω a * ω mJ = 0 := by
            rw [ham, mul_assoc, ExtAlg.mul_self_of_isHomog_pos (by omega) (hω mJ), mul_zero]
          change (Pi.single I_J (α * ω a * ω mJ) : QSet s q → ExtAlg N) ∈ _; rw [h0, Pi.single_zero]; exact Submodule.zero_mem _
        · have haI : a ∈ I_J.1 := Finset.mem_erase.mpr ⟨ham, ha⟩
          have hhom : ExtAlg.IsHomog (m - 2) (α * ω mJ) := by rw [← hm_eq]; exact ExtAlg.isHomog_mul hα (hω mJ)
          have hcomm : α * ω a * ω mJ = (α * ω mJ) * ω a := by ring
          change (Pi.single I_J (α * ω a * ω mJ) : QSet s q → ExtAlg N) ∈ _; rw [hcomm]; exact mem_trivQFold_type1 hm I_J haI hhom
      · rw [pushMin_add, hpush_single, hpush_single]
        let Ju : QSet s (q + 1) := ⟨L.erase u, by rw [Finset.card_erase_of_mem hu, hL]; omega⟩
        let Jv : QSet s (q + 1) := ⟨L.erase v, by rw [Finset.card_erase_of_mem hv, hL]; omega⟩
        by_cases huv : u = v
        · subst huv
          have h0 : ∀ x : QSet s q → ExtAlg N, x + x = 0 := fun x => by funext I; exact ExtAlg.add_self_eq_zero _
          rw [h0]; exact Submodule.zero_mem _
        · let m₁ : Fin s := Ju.1.min' (Finset.card_pos.mp (by omega))
          let m₂ : Fin s := Jv.1.min' (Finset.card_pos.mp (by omega)); have hm₁_mem : m₁ ∈ Ju.1 := Finset.min'_mem _ _
          have hm₂_mem : m₂ ∈ Jv.1 := Finset.min'_mem _ _; have hm₁_L : m₁ ∈ L := Finset.mem_of_mem_erase hm₁_mem
          have hm₂_L : m₂ ∈ L := Finset.mem_of_mem_erase hm₂_mem; have hm₁_ne_u : m₁ ≠ u := Finset.ne_of_mem_erase hm₁_mem
          have hm₂_ne_v : m₂ ≠ v := Finset.ne_of_mem_erase hm₂_mem; let I₁ : QSet s q := ⟨Ju.1.erase m₁, by rw [Finset.card_erase_of_mem hm₁_mem, Ju.2]; omega⟩
          let I₂ : QSet s q := ⟨Jv.1.erase m₂, by rw [Finset.card_erase_of_mem hm₂_mem, Jv.2]; omega⟩
          show (Pi.single I₁ (α * ω u * ω m₁) + Pi.single I₂ (α * ω v * ω m₂) : QSet s q → ExtAlg N) ∈ _
          by_cases hm12 : m₁ = m₂
          · let L' : Finset (Fin s) := L.erase m₁
            have hL' : L'.card = q + 1 := by rw [Finset.card_erase_of_mem hm₁_L, hL]; omega
            have hu' : u ∈ L' := Finset.mem_erase.mpr ⟨Ne.symm hm₁_ne_u, hu⟩; have hv' : v ∈ L' := Finset.mem_erase.mpr ⟨Ne.symm (hm12 ▸ hm₂_ne_v), hv⟩
            have hhom : ExtAlg.IsHomog (m - 2) (α * ω m₁) := by rw [← hm_eq]; exact ExtAlg.isHomog_mul hα (hω m₁)
            have h1 : I₁ = ⟨L'.erase u, by rw [Finset.card_erase_of_mem hu', hL']; omega⟩ := Subtype.ext Finset.erase_right_comm
            have h2 : I₂ = ⟨L'.erase v, by rw [Finset.card_erase_of_mem hv', hL']; omega⟩ := Subtype.ext (by
              change (L.erase v).erase m₂ = (L.erase m₁).erase v; rw [← hm12, Finset.erase_right_comm])
            have hc1 : α * ω u * ω m₁ = (α * ω m₁) * ω u := by ring
            have hc2 : α * ω v * ω m₂ = (α * ω m₁) * ω v := by rw [← hm12]; ring
            rw [h1, h2, hc1, hc2]; exact mem_trivQFold_type2 hm L' hL' hu' hv' hhom
          · -- Since `m₁ ≠ m₂`, one of `u, v` MUST be `mL = min' L`!
            let mL : Fin s := L.min' (Finset.card_pos.mp (by omega)); have hmL_L : mL ∈ L := Finset.min'_mem L _
            have hmin_eq : ∀ w, ∀ (hw : w ∈ L), mL ≠ w → (L.erase w).min' (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw, hL]; omega)) = mL := fun w hw hne => by
              apply le_antisymm
              · exact Finset.min'_le _ mL (Finset.mem_erase.mpr ⟨hne, hmL_L⟩)
              · exact Finset.min'_le L _ (Finset.mem_of_mem_erase (Finset.min'_mem _ _))
            have hcase : (u = mL ∧ m₂ = mL) ∨ (v = mL ∧ m₁ = mL) := by
              by_cases hum : u = mL
              · exact Or.inl ⟨hum, hmin_eq v hv (hum ▸ huv)⟩
              · by_cases hvm : v = mL
                · exact Or.inr ⟨hvm, hmin_eq u hu (Ne.symm hum)⟩
                · exfalso; exact hm12 ((hmin_eq u hu (Ne.symm hum)).trans (hmin_eq v hv (Ne.symm hvm)).symm)
            rcases hcase with ⟨hu_mL, hm2_mL⟩ | ⟨hv_mL, hm1_mL⟩
            · have hv_Ju : v ∈ Ju.1 := Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩
              have hhom : ExtAlg.IsHomog (m - 2) (α * ω u) := by rw [← hm_eq]; exact ExtAlg.isHomog_mul hα (hω u)
              have hI2 : I₂ = ⟨Ju.1.erase v, by rw [Finset.card_erase_of_mem hv_Ju, Ju.2]; omega⟩ := Subtype.ext (by
                change (L.erase v).erase m₂ = (L.erase u).erase v; rw [hm2_mL, ← hu_mL, Finset.erase_right_comm])
              have hc1 : α * ω u * ω m₁ = (α * ω u) * ω m₁ := rfl; have hc2 : α * ω v * ω m₂ = (α * ω u) * ω v := by rw [hm2_mL, ← hu_mL]; ring
              rw [hI2, hc1, hc2]; exact mem_trivQFold_type2 hm Ju.1 Ju.2 hm₁_mem hv_Ju hhom
            · have hu_Jv : u ∈ Jv.1 := Finset.mem_erase.mpr ⟨huv, hu⟩
              have hhom : ExtAlg.IsHomog (m - 2) (α * ω v) := by rw [← hm_eq]; exact ExtAlg.isHomog_mul hα (hω v)
              have hI1 : I₁ = ⟨Jv.1.erase u, by rw [Finset.card_erase_of_mem hu_Jv, Jv.2]; omega⟩ := Subtype.ext (by
                change (L.erase u).erase m₁ = (L.erase v).erase u; rw [hm1_mL, ← hv_mL, Finset.erase_right_comm])
              have hc1 : α * ω u * ω m₁ = (α * ω v) * ω u := by rw [hm1_mL, ← hv_mL]; ring
              have hc2 : α * ω v * ω m₂ = (α * ω v) * ω m₂ := rfl; rw [hI1, hc1, hc2]; exact mem_trivQFold_type2 hm Jv.1 Jv.2 hu_Jv hm₂_mem hhom
    · have h0 : pushMin ω (0 : QSet s (q + 1) → ExtAlg N) = 0 := by funext I; simp [pushMin]
      rw [h0]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [pushMin_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [pushMin_smul]; exact Submodule.smul_mem _ c hx

/-- Any `C : QSet s q → ExtAlg N` whose every coordinate lies in `∑ j, Λ^{m-2} * ω j` can be
shifted by an element `G ∈ trivQFoldSubmodule q m ω` into `pushMin ω F` for some `F : QSet s (q + 1) → Λ^{m-2}`! -/
lemma exists_triv_shift_to_pushMin {N s q m : ℕ} (hm : 2 ≤ m) {ω : Fin s → ExtAlg N}
    {C : QSet s q → ExtAlg N}
    (hspan : ∀ I : QSet s q, ∃ E : Fin s → ExtAlg N, (∀ j, ExtAlg.IsHomog (m - 2) (E j)) ∧ C I = ∑ j : Fin s, E j * ω j) :
    ∃ G ∈ trivQFoldSubmodule q m ω, ∃ F : QSet s (q + 1) → ExtAlg N,
      (∀ J, ExtAlg.IsHomog (m - 2) (F J)) ∧ C + G = pushMin ω F := by
  classical
  choose E hE_hom hE_eq using hspan
  let G : QSet s q → ExtAlg N := ∑ I : QSet s q, ∑ j : Fin s,
    if hj : j ∈ I.1 then
      Pi.single I (E I j * ω j)
    else
      let J := insert j I.1; have hJ : J.card = q + 1 := by rw [Finset.card_insert_of_notMem hj, I.2]
      let mJ := J.min' (Finset.card_pos.mp (by omega)); have hmJ : mJ ∈ J := Finset.min'_mem J _
      if j = mJ then 0
      else
        (Pi.single I (E I j * ω j) : QSet s q → ExtAlg N) +
        (Pi.single (⟨J.erase mJ, by rw [Finset.card_erase_of_mem hmJ, hJ]; omega⟩ : QSet s q) (E I j * ω mJ) : QSet s q → ExtAlg N)
  have hG_mem : G ∈ trivQFoldSubmodule q m ω := by
    refine Submodule.sum_mem _ fun I _ => Submodule.sum_mem _ fun j _ => ?_
    split_ifs with hj
    · exact mem_trivQFold_type1 hm I hj (hE_hom I j)
    · dsimp only
      split_ifs with hjm
      · exact Submodule.zero_mem _
      · let J := insert j I.1
        have hJ : J.card = q + 1 := by rw [Finset.card_insert_of_notMem hj, I.2]
        have hjJ : j ∈ J := Finset.mem_insert_self j I.1; let mJ := J.min' (Finset.card_pos.mp (by omega)); have hmJ : mJ ∈ J := Finset.min'_mem J _
        have hIu : (⟨J.erase j, by rw [Finset.card_erase_of_mem hjJ, hJ]; omega⟩ : QSet s q) = I := Subtype.ext (Finset.erase_insert hj)
        have h := mem_trivQFold_type2 hm (ω := ω) J hJ hjJ hmJ (hE_hom I j)
        rwa [hIu] at h
  let F : QSet s (q + 1) → ExtAlg N := fun J => ∑ I : QSet s q, ∑ j : Fin s, if j ∉ I.1 ∧ insert j I.1 = J.1 then E I j else 0
  have hF_hom : ∀ J, ExtAlg.IsHomog (m - 2) (F J) := fun J =>
    ExtAlg.isHomog_sum _ _ fun I _ => ExtAlg.isHomog_sum _ _ fun j _ => by
      split_ifs; · exact hE_hom I j
      · exact ExtAlg.isHomog_zero _
  refine ⟨G, hG_mem, F, hF_hom, ?_⟩
  -- Compare `(C + G) K` and `pushMin ω F K` term by term!
  have hC_eq : C = ∑ I : QSet s q, ∑ j : Fin s, Pi.single I (E I j * ω j) := by
    funext K; rw [hE_eq K, Finset.sum_apply, Finset.sum_eq_single K]
    · simp only [Finset.sum_apply, Pi.single_eq_same]
    · intro I _ hIK; simp [Finset.sum_apply, Pi.single_eq_of_ne (Ne.symm hIK)]
    · intro hm; exact absurd (Finset.mem_univ K) hm
  have hCG : C + G = ∑ I : QSet s q, ∑ j : Fin s, if hj : j ∈ I.1 then (0 : QSet s q → ExtAlg N)
      else
        let J := insert j I.1; have hJ : J.card = q + 1 := by rw [Finset.card_insert_of_notMem hj, I.2]
        let mJ := J.min' (Finset.card_pos.mp (by omega)); have hmJ : mJ ∈ J := Finset.min'_mem J _
        (Pi.single (⟨J.erase mJ, by rw [Finset.card_erase_of_mem hmJ, hJ]; omega⟩ : QSet s q) (E I j * ω mJ) : QSet s q → ExtAlg N) := by
    conv_lhs => rw [hC_eq]
    dsimp only [G]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ I.1
    · simp only [hj, ↓reduceDIte]; funext K; exact ExtAlg.add_self_eq_zero _
    · simp only [hj, ↓reduceDIte]
      split_ifs with hjm
      · rw [add_zero]
        have hI : (⟨(insert j I.1).erase ((insert j I.1).min' (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hj, I.2]; omega))),
            by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), Finset.card_insert_of_notMem hj, I.2]; omega⟩ : QSet s q) = I :=
          Subtype.ext (by change (insert j I.1).erase _ = I.1; rw [← hjm]; exact Finset.erase_insert hj)
        rw [hI, ← hjm]
      · funext K; simp only [Pi.add_apply, ← add_assoc, ExtAlg.add_self_eq_zero, zero_add]
  rw [hCG]
  funext K
  rw [Finset.sum_apply]; simp_rw [Finset.sum_apply]
  have hpush_rhs : pushMin ω F K =
      ∑ I : QSet s q, ∑ j : Fin s, ∑ J : QSet s (q + 1),
        if J.1.erase (J.1.min' (Finset.card_pos.mp (by omega))) = K.1 ∧ j ∉ I.1 ∧ insert j I.1 = J.1 then
          E I j * ω (J.1.min' (Finset.card_pos.mp (by omega)))
        else 0 := by
    unfold pushMin F
    calc (∑ J : QSet s (q + 1),
            if J.1.erase (J.1.min' (Finset.card_pos.mp (by omega))) = K.1 then
              (∑ I : QSet s q, ∑ j : Fin s, if j ∉ I.1 ∧ insert j I.1 = J.1 then E I j else 0) * ω (J.1.min' (Finset.card_pos.mp (by omega)))
            else 0)
        = ∑ J : QSet s (q + 1), ∑ I : QSet s q, ∑ j : Fin s,
            if J.1.erase (J.1.min' (Finset.card_pos.mp (by omega))) = K.1 ∧ j ∉ I.1 ∧ insert j I.1 = J.1 then
              E I j * ω (J.1.min' (Finset.card_pos.mp (by omega)))
            else 0 := Finset.sum_congr rfl fun J _ => by
              by_cases hK : J.1.erase (J.1.min' (Finset.card_pos.mp (by omega))) = K.1
              · simp only [hK, true_and, ↓reduceIte, Finset.sum_mul]
                refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
              · simp only [hK, false_and, ↓reduceIte, Finset.sum_const_zero]
      _ = ∑ I : QSet s q, ∑ J : QSet s (q + 1), ∑ j : Fin s,
            if J.1.erase (J.1.min' (Finset.card_pos.mp (by omega))) = K.1 ∧ j ∉ I.1 ∧ insert j I.1 = J.1 then
              E I j * ω (J.1.min' (Finset.card_pos.mp (by omega)))
            else 0 := Finset.sum_comm
      _ = ∑ I : QSet s q, ∑ j : Fin s, ∑ J : QSet s (q + 1),
            if J.1.erase (J.1.min' (Finset.card_pos.mp (by omega))) = K.1 ∧ j ∉ I.1 ∧ insert j I.1 = J.1 then
              E I j * ω (J.1.min' (Finset.card_pos.mp (by omega)))
            else 0 := Finset.sum_congr rfl fun I _ => Finset.sum_comm
  rw [hpush_rhs]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ I.1
  · simp only [hj, ↓reduceDIte, Pi.zero_apply]
    symm; exact Finset.sum_eq_zero fun J _ => by simp [hj]
  · simp only [hj, ↓reduceDIte]
    let J₀ : QSet s (q + 1) := ⟨insert j I.1, by rw [Finset.card_insert_of_notMem hj, I.2]⟩
    symm; rw [Finset.sum_eq_single J₀]
    · simp only [J₀, not_false_eq_true, and_self, and_true]
      let K₀ : QSet s q := ⟨(insert j I.1).erase ((insert j I.1).min' (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hj, I.2]; omega))),
        by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), Finset.card_insert_of_notMem hj, I.2]; omega⟩
      by_cases hK : K = K₀
      · rw [hK]; simp [K₀]
      · have hne : (insert j I.1).erase ((insert j I.1).min' (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hj, I.2]; omega))) ≠ K.1 :=
          fun h => hK (Subtype.ext h.symm)
        rw [Pi.single_eq_of_ne hK]; simp [hne]
    · intro J _ hne
      have hne' : insert j I.1 ≠ J.1 := fun h => hne (Subtype.ext h.symm); simp [hne']
    · intro hm; exact absurd (Finset.mem_univ J₀) hm

/-- Complement embedding `Fin (s - 1) ↪ Fin s` avoiding a chosen index `a : Fin s`. -/
lemma exists_emb_avoiding {s : ℕ} (a : Fin s) :
    ∃ e : Fin (s - 1) ↪ Fin s, (∀ j, e j ≠ a) ∧ (∀ i : Fin s, i ≠ a → ∃ j, e j = i) := by
  have hs : 1 ≤ s := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 a)
  let eqv : Fin s ≃ Fin ((s - 1) + 1) := finCongr (by omega); let a' : Fin ((s - 1) + 1) := eqv a
  let e : Fin (s - 1) ↪ Fin s :=
    ⟨fun j => eqv.symm (a'.succAbove j),
     fun j₁ j₂ h => a'.succAbove_right_injective (eqv.symm.injective h)⟩
  refine ⟨e, fun j h => ?_, fun i hi => ?_⟩
  · have := congrArg eqv h
    change eqv (eqv.symm (a'.succAbove j)) = eqv a at this; rw [Equiv.apply_symm_apply] at this; exact a'.succAbove_ne j this
  · have hne : eqv i ≠ a' := fun h => hi (eqv.injective h)
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne; exact ⟨j, by change eqv.symm (a'.succAbove j) = i; rw [hj, Equiv.symm_apply_apply]⟩

/-- Pull back a bilinear form on `Fin (1 + s + M) → ZMod 2` via `padH0 s M` as an `Alt2FormOn (Fin M → ZMod 2)`. -/
def alt2FormH0 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s M : ℕ}
    (eAdapt : E ≃ₗ[ZMod 2] (Fin (1 + s + M) → ZMod 2)) (α : Alt2FormOn E) :
    Alt2FormOn (Fin M → ZMod 2) where
  bilin := pullBilinH0 eAdapt α.bilin
  alt x := α.alt (eAdapt.symm (padH0 s M x))

/-- Key bridge: for an adapted equiv `eAdapt`, the `coeffB · ∅` of `toExtAlg (alt2ToAltForm (pullAlt2 eAdapt.symm (ω i)))`
matches `toExtAlg (alt2ToAltForm (alt2FormH0 eAdapt (ω i)))`, and `coeffA · S` is `δ_{S, {i}}`! -/
lemma adapted_omega_coeffA_coeffB {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {s M : ℕ} (eAdapt : E ≃ₗ[ZMod 2] (Fin (1 + s + M) → ZMod 2))
    (ω : Fin s → Alt2FormOn E)
    (hf : ∀ i j : Fin s,
      (ω i).bilin (eAdapt.symm (Pi.single ⟨0, by omega⟩ 1))
        (eAdapt.symm (Pi.single ⟨1 + j.1, by omega⟩ 1)) = if i = j then 1 else 0)
    (hH : ∀ (i : Fin s) (k : Fin M),
      (ω i).bilin (eAdapt.symm (Pi.single ⟨0, by omega⟩ 1))
        (eAdapt.symm (Pi.single ⟨1 + s + k.1, by omega⟩ 1)) = 0) (i : Fin s) :
    (∀ S : Finset (Fin s), coeffA (toExtAlg (alt2ToAltForm (pullAlt2 eAdapt.symm.toLinearMap (ω i)))) S = if S = {i} then 1 else 0) ∧
    coeffB (toExtAlg (alt2ToAltForm (pullAlt2 eAdapt.symm.toLinearMap (ω i)))) ∅ =
      toExtAlg (alt2ToAltForm (alt2FormH0 eAdapt (ω i))) := by
  refine ⟨fun S => coeffA_adapted_omega (toExtAlg_isHomog _) i (fun j => ?_) (fun k => ?_) S, ?_⟩
  · have hne : (⟨0, by omega⟩ : Fin (1 + s + M)) ≠ embF s M j := fun h => by
      have := congrArg Fin.val h; simp only [embF_val] at this; omega
    rw [toExtAlg_alt2FormOn_pair (pullAlt2 eAdapt.symm.toLinearMap (ω i)) hne]; exact hf i j
  · have hne : (⟨0, by omega⟩ : Fin (1 + s + M)) ≠ embH s M k := fun h => by
      have := congrArg Fin.val h; simp only [embH_val] at this; omega
    rw [toExtAlg_alt2FormOn_pair (pullAlt2 eAdapt.symm.toLinearMap (ω i)) hne]; exact hH i k
  · ext U
    have hL_hom : ExtAlg.IsHomog 2 (coeffB (toExtAlg (alt2ToAltForm (pullAlt2 eAdapt.symm.toLinearMap (ω i)))) ∅) := by
      simpa using (coeffB_isHomog (toExtAlg_isHomog (alt2ToAltForm (pullAlt2 eAdapt.symm.toLinearMap (ω i)))) ∅).2 (by simp)
    have hR_hom : ExtAlg.IsHomog 2 (toExtAlg (alt2ToAltForm (alt2FormH0 eAdapt (ω i)))) := toExtAlg_isHomog _
    by_cases hU2 : U.card = 2
    · obtain ⟨k₁, k₂, hne, rfl⟩ := Finset.card_eq_two.mp hU2
      have hne' : embH s M k₁ ≠ embH s M k₂ := fun h => hne ((embH s M).injective h)
      have hset : (∅ : Finset (Fin s)).map (embF s M) ∪ ({k₁, k₂} : Finset (Fin M)).map (embH s M) = {embH s M k₁, embH s M k₂} := by simp
      dsimp only [coeffB]; rw [hset, toExtAlg_alt2FormOn_pair (pullAlt2 eAdapt.symm.toLinearMap (ω i)) hne', toExtAlg_alt2FormOn_pair (alt2FormH0 eAdapt (ω i)) hne]
      have hpad : ∀ k : Fin M, padH0 s M (Pi.single k 1) = Pi.single (embH s M k) 1 := fun k => by
        funext a; dsimp only [padH0, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hge : 1 + s ≤ a.1
        · simp only [hge, ↓reduceDIte]
          by_cases hka : a = embH s M k
          · subst hka; simp only [Pi.single_eq_same, embH_val]
            have : (⟨1 + s + k.1 - (1 + s), by omega⟩ : Fin M) = k := Fin.ext (by dsimp only; omega)
            rw [this, Pi.single_eq_same]
          · have hne1 : (⟨a.1 - (1 + s), by omega⟩ : Fin M) ≠ k := fun h => hka (Fin.ext (by
              have := congrArg Fin.val h; simp only [embH_val]; dsimp only at this; omega))
            rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hka]
        · simp only [hge, ↓reduceDIte]
          have hka : a ≠ embH s M k := fun h => hge (by have := congrArg Fin.val h; simp only [embH_val] at this; omega); rw [Pi.single_eq_of_ne hka]
      simp [pullAlt2, alt2FormH0, pullBilinH0, hpad]
    · have h1 : (coeffB (toExtAlg (alt2ToAltForm (pullAlt2 eAdapt.symm.toLinearMap (ω i)))) ∅).coeff U = 0 := by
        by_contra hne; exact hU2 (hL_hom U hne)
      have h2 : (toExtAlg (alt2ToAltForm (alt2FormH0 eAdapt (ω i)))).coeff U = 0 := by by_contra hne; exact hU2 (hR_hom U hne)
      rw [h1, h2]


end FrontAAllSKKoszul

end MultiformCubicKoszul.Proofs
