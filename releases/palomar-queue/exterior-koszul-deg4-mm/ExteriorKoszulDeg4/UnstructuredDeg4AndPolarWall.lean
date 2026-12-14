module

public import ExteriorKoszulDeg4.KoszulRigidityAndGalois

/-!
# Unstructured `(2, 2)` Degree-4 `MM_n` Collapse (`deg4GateCount ≤ t₄`) & Exact `4r² + 8r + 2` `polarForm` Wall

Sections 3–4 of the standalone `ExteriorKoszulDeg4` formalization:
3. Iterative low-rank alternating-span peeling (`peel_alt2_span_to_min_rank`), greedy chronological
   basis selection (`chronological_basis_subset`), output-only bi-polar tensor-rank bridge, core
   unstructured `(2, 2)` degree-4 collapse (`unstructured_deg4_collapse_to_deg3_subspace`), and
   unconditional `MM_n` tensor-rank extraction bounds (`d₂ + 2 t₄² + 3 t₄`, `d₂ + 4 t₄² + 2 t₄`,
   and linear-scale extraction).
4. Exact 4-term Fourier & Walsh identities, exact Hamming weight and `> 1/2` bias of the product
   of two disjoint canonical symplectic bent quadratics `disjointBentQuartic r`, and exact
   separable `𝔽₂`-rank `= 4r² + 8r + 2` of `polarForm (disjointBentQuartic r)` for every `r ≥ 1`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ExteriorKoszulDeg4.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-! ## Section 3: Unstructured Arbitrary-Rank `(2, 2)` Degree-4 Gates in `MM_n` Circuits (`B2.4`, `t₄ = o(n)`) -/

section UnstructuredDeg4MM

/-! ### 3.1 Generic Submodule Strict-Drop, Iterative Low-Rank Alternating Peeling, & Chronological Basis -/

/-- Generic strict rank drop over any field `K` on two finite families `v : Fin L → M`,
`w : Fin L → N`: if every linear relation among `v` holds for `w`, and some combination is
nonzero for `v` yet zero for `w`, then `dim(span w) + 1 ≤ dim(span v)`.
Avoids constructing any higher-order `LinearMap M N`! -/
lemma finrank_span_strict_lt_of_ker_rel {K M N : Type*} [Field K]
    [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N]
    {L : ℕ} (v : Fin L → M) (w : Fin L → N)
    (hrel : ∀ c : Fin L → K, (∑ i : Fin L, c i • v i) = 0 → (∑ i : Fin L, c i • w i) = 0)
    (hstrict : ∃ c : Fin L → K, (∑ i : Fin L, c i • v i) ≠ 0 ∧ (∑ i : Fin L, c i • w i) = 0) :
    finrank K (Submodule.span K (Set.range w)) + 1 ≤
      finrank K (Submodule.span K (Set.range v)) := by
  let ψv : (Fin L → K) →ₗ[K] M :=
    { toFun := fun c => ∑ i : Fin L, c i • v i
      map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun k _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  let ψw : (Fin L → K) →ₗ[K] N :=
    { toFun := fun c => ∑ i : Fin L, c i • w i
      map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun k _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hrgv : LinearMap.range ψv = Submodule.span K (Set.range v) := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]; rfl
  have hrgw : LinearMap.range ψw = Submodule.span K (Set.range w) := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]; rfl
  have hker_le : LinearMap.ker ψv ≤ LinearMap.ker ψw := fun c hc => hrel c hc
  obtain ⟨c, hc_ne, hc_zero⟩ := hstrict
  have hker_lt : LinearMap.ker ψv < LinearMap.ker ψw :=
    lt_of_le_of_ne hker_le fun heq => hc_ne (show c ∈ LinearMap.ker ψv from heq ▸ hc_zero)
  have hker_dim : finrank K (LinearMap.ker ψv) < finrank K (LinearMap.ker ψw) :=
    Submodule.finrank_lt_finrank_of_lt hker_lt
  have hrnv := LinearMap.finrank_range_add_finrank_ker ψv
  have hrnw := LinearMap.finrank_range_add_finrank_ker ψw
  rw [hrgv] at hrnv
  rw [hrgw] at hrnw
  omega

/-- Generic dimension bound for the span of `L` vectors over ANY field `K`: `dim(span (range v)) ≤ L`. -/
lemma finrank_span_range_le_card {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] {L : ℕ} (v : Fin L → M) :
    finrank K (Submodule.span K (Set.range v)) ≤ L := by
  let ψ : (Fin L → K) →ₗ[K] M :=
    { toFun := fun c => ∑ i : Fin L, c i • v i
      map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun k _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hrg : LinearMap.range ψ = Submodule.span K (Set.range v) := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]; rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrg, Module.finrank_fin_fun] at hrn
  omega

/-- Generic `ℕ` triangular step identity: if `s₁ + 1 ≤ s`, then `s₁ * (s₁ + 1) / 2 + s ≤ s * (s + 1) / 2`. -/
lemma tri_step_le {s₁ s : ℕ} (h : s₁ + 1 ≤ s) :
    s₁ * (s₁ + 1) / 2 + s ≤ s * (s + 1) / 2 := by
  have heven : ∀ k : ℕ, 2 ∣ k * (k + 1) := fun k => by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  have h1 : 2 * (s₁ * (s₁ + 1) / 2) = s₁ * (s₁ + 1) := Nat.mul_div_cancel' (heven s₁)
  have h2 : 2 * (s * (s + 1) / 2) = s * (s + 1) := Nat.mul_div_cancel' (heven s)
  have h3 : s₁ * (s₁ + 1) + 2 * s ≤ s * (s + 1) := by nlinarith
  omega

/-- **`[ITERATIVE LOW-RANK ALTERNATING-SPAN PEELING]`:**
Given ANY finite family `B : Fin L → Alt2FormOn E` on a subspace `V ≤ E` with span dimension `s`,
and any target rank multiplier `mult : ℕ` (`mult = 1` for `2 s* + 2`, `mult = 2` for `4 s* + 2`),
there exists a subspace `V* ≤ V` of codimension `≤ mult * (s * (s + 1) / 2)` on which EVERY
nonzero alternating 2-form in the restricted span has symplectic rank `≥ 2 * mult * s* + 2`! -/
theorem peel_alt2_span_to_min_rank
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {L : ℕ} (B : Fin L → Alt2FormOn E) (mult : ℕ) :
    ∀ (s : ℕ) (V : Submodule (ZMod 2) E),
      finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V).bilin)) = s →
      ∃ V' : Submodule (ZMod 2) E, V' ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) V' ≤ mult * (s * (s + 1) / 2) ∧
        ∀ Ω ∈ Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V').bilin),
          Ω ≠ 0 →
          2 * mult * finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V').bilin)) + 2 ≤
            finrank (ZMod 2) (LinearMap.range Ω) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
      intro V hs
      let SV : Submodule (ZMod 2) (V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) :=
        Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V).bilin)
      by_cases hall : ∀ Ω ∈ SV, Ω ≠ 0 → 2 * mult * s + 2 ≤ finrank (ZMod 2) (LinearMap.range Ω)
      · refine ⟨V, le_refl V, by omega, ?_⟩
        intro Ω hΩ hne
        change 2 * mult * finrank (ZMod 2) SV + 2 ≤ finrank (ZMod 2) (LinearMap.range Ω)
        rw [hs]
        exact hall Ω hΩ hne
      · push Not at hall
        obtain ⟨Ω, hΩ_mem, hΩ_ne, hΩ_lt⟩ := hall
        -- Every element of `SV` is alternating (`Ω x x = 0`).
        have hΩ_alt : ∀ x : V, Ω x x = 0 := by
          have hmem' : Ω ∈ Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V).bilin) := hΩ_mem
          rw [Submodule.mem_span_range_iff_exists_fun] at hmem'
          obtain ⟨c, rfl⟩ := hmem'
          intro x
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun p _ => by rw [((B p).restrict V).alt x, mul_zero]
        -- Since alternating rank is even, `rank(Ω) < 2 * mult * s + 2 ⇒ rank(Ω) ≤ 2 * (mult * s)`.
        have hΩ_even : Even (finrank (ZMod 2) (LinearMap.range Ω)) :=
          even_finrank_range_alternating (finrank (ZMod 2) V) rfl Ω hΩ_alt
        have hΩ_le : finrank (ZMod 2) (LinearMap.range Ω) ≤ 2 * (mult * s) := by
          have hmul : 2 * (mult * s) = 2 * mult * s := by ring
          rcases hΩ_even with ⟨k, hk⟩
          omega
        -- Kill `Ω` on an isotropic subspace `I_V ≤ V` of codimension `≤ mult * s`.
        obtain ⟨I_V, hIV_codim, hIV_iso⟩ := alternating_exists_isotropic_codim_le (mult * s) Ω hΩ_alt hΩ_le
        let V₁ : Submodule (ZMod 2) E := I_V.map V.subtype
        have hV₁_le : V₁ ≤ V := by rintro _ ⟨x, _, rfl⟩; exact x.2
        have hV₁_dim : finrank (ZMod 2) V₁ = finrank (ZMod 2) I_V :=
          Submodule.finrank_map_subtype_eq V I_V
        -- Every relation among `{B p|_V}` restricts to `{B p|_{V₁}}`, and `Ω ≠ 0` restricts to `0`!
        let SV₁ : Submodule (ZMod 2) (V₁ →ₗ[ZMod 2] V₁ →ₗ[ZMod 2] ZMod 2) :=
          Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V₁).bilin)
        have hdrop : finrank (ZMod 2) SV₁ + 1 ≤ s := by
          rw [← hs]
          refine finrank_span_strict_lt_of_ker_rel
            (fun p : Fin L => ((B p).restrict V).bilin)
            (fun p : Fin L => ((B p).restrict V₁).bilin) ?_ ?_
          · intro c hc
            refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
            have hxy := LinearMap.congr_fun (LinearMap.congr_fun hc ⟨x.1, hV₁_le x.2⟩) ⟨y.1, hV₁_le y.2⟩
            simpa [LinearMap.sum_apply, LinearMap.smul_apply, Alt2FormOn.restrict, restrictBilin] using hxy
          · have hmem' : Ω ∈ Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V).bilin) := hΩ_mem
            rw [Submodule.mem_span_range_iff_exists_fun] at hmem'
            obtain ⟨c, hc⟩ := hmem'
            refine ⟨c, by rwa [hc], LinearMap.ext fun x => LinearMap.ext fun y => ?_⟩
            rcases x.2 with ⟨xv, hxv, hxeq⟩
            rcases y.2 with ⟨yv, hyv, hyeq⟩
            have hxy := LinearMap.congr_fun (LinearMap.congr_fun hc xv) yv
            have h0 : Ω xv yv = 0 := hIV_iso xv hxv yv hyv
            rw [h0] at hxy
            simpa [LinearMap.sum_apply, LinearMap.smul_apply, Alt2FormOn.restrict, restrictBilin,
              ← hxeq, ← hyeq] using hxy
        set s₁ : ℕ := finrank (ZMod 2) SV₁
        obtain ⟨V', hle', hcodim', hmin'⟩ := ih s₁ (by omega) V₁ rfl
        have hV₁_le_dim : finrank (ZMod 2) V₁ ≤ finrank (ZMod 2) V := Submodule.finrank_mono hV₁_le
        have hV'_le_dim : finrank (ZMod 2) V' ≤ finrank (ZMod 2) V₁ := Submodule.finrank_mono hle'
        have htri : mult * (s₁ * (s₁ + 1) / 2) + mult * s ≤ mult * (s * (s + 1) / 2) := by
          rw [← mul_add]
          exact Nat.mul_le_mul_left mult (tri_step_le hdrop)
        refine ⟨V', le_trans hle' hV₁_le, ?_, hmin'⟩
        omega

/-- **`[CHRONOLOGICAL BASIS SELECTION]`:**
For ANY finite list of vectors `v : Fin L → M` over ANY field `K`, the explicit greedy subset
`J := {k : Fin L | v k ∉ span {v j | j < k}}` is linearly independent, spans `v k` using ONLY
indices `{a ∈ J | a ≤ k}` for every `k : Fin L`, and has cardinality `finrank K (span (range v))`! -/
theorem chronological_basis_subset {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {L : ℕ} (v : Fin L → M) :
    ∃ J : Finset (Fin L),
      LinearIndependent K (fun a : J => v a.1) ∧
      (∀ k : Fin L, ∃ c : Fin L → K,
        (∀ a : Fin L, c a ≠ 0 → a ∈ J ∧ a ≤ k) ∧
        v k = ∑ a ∈ J, c a • v a) ∧
      J.card = finrank K (Submodule.span K (Set.range v)) := by
  classical
  let J : Finset (Fin L) := Finset.univ.filter fun k : Fin L =>
    v k ∉ Submodule.span K (Set.range fun j : {j : Fin L // j < k} => v j.1)
  -- 1. Linear independence: if a nontrivial relation existed, its largest index would lie in the earlier span!
  have hli : LinearIndependent K (fun a : J => v a.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot
    push Not at hnot
    let supp : Finset (Fin L) := J.filter fun a => ∃ ha : a ∈ J, c ⟨a, ha⟩ ≠ 0
    have hsupp_ne : supp.Nonempty := by
      obtain ⟨a, ha⟩ := hnot
      exact ⟨a.1, Finset.mem_filter.mpr ⟨a.2, a.2, ha⟩⟩
    let amax : Fin L := supp.max' hsupp_ne
    have hamax_mem : amax ∈ supp := Finset.max'_mem supp hsupp_ne
    have hamax_J : amax ∈ J := (Finset.mem_filter.mp hamax_mem).1
    obtain ⟨_, hca_ne⟩ := (Finset.mem_filter.mp hamax_mem).2
    have hle_max : ∀ a : J, c a ≠ 0 → a.1 ≤ amax := fun a hca =>
      Finset.le_max' supp a.1 (Finset.mem_filter.mpr ⟨a.2, a.2, hca⟩)
    -- Rewrite `∑ a : J, c a • v a.1 = 0` to express `v amax` in terms of `{j < amax}`.
    have hsum_J : ∑ a ∈ J.attach, c a • v a.1 = 0 := hc
    have hmem_att : (⟨amax, hamax_J⟩ : J) ∈ J.attach := Finset.mem_attach J ⟨amax, hamax_J⟩
    rw [← Finset.add_sum_erase _ _ hmem_att] at hsum_J
    have hv_eq : v amax = ∑ a ∈ J.attach.erase ⟨amax, hamax_J⟩, (-(c ⟨amax, hamax_J⟩)⁻¹ * c a) • v a.1 := by
      have h1 : c ⟨amax, hamax_J⟩ • v amax = - ∑ a ∈ J.attach.erase ⟨amax, hamax_J⟩, c a • v a.1 :=
        eq_neg_of_add_eq_zero_left hsum_J
      calc v amax = (c ⟨amax, hamax_J⟩)⁻¹ • (c ⟨amax, hamax_J⟩ • v amax) := by
            rw [smul_smul, inv_mul_cancel₀ hca_ne, one_smul]
        _ = (c ⟨amax, hamax_J⟩)⁻¹ • (- ∑ a ∈ J.attach.erase ⟨amax, hamax_J⟩, c a • v a.1) := by rw [h1]
        _ = ∑ a ∈ J.attach.erase ⟨amax, hamax_J⟩, (-(c ⟨amax, hamax_J⟩)⁻¹ * c a) • v a.1 := by
            rw [← Finset.sum_neg_distrib, Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ => by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
    have hmem_span : v amax ∈ Submodule.span K (Set.range fun j : {j : Fin L // j < amax} => v j.1) := by
      rw [hv_eq]
      refine Submodule.sum_mem _ fun a ha => ?_
      by_cases hca : c a = 0
      · rw [hca, mul_zero, zero_smul]; exact Submodule.zero_mem _
      · have hne : a.1 ≠ amax := fun heq => (Finset.mem_erase.mp ha).1 (Subtype.ext heq)
        have hlt : a.1 < amax := lt_of_le_of_ne (hle_max a hca) hne
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a.1, hlt⟩, rfl⟩)
    exact (Finset.mem_filter.mp hamax_J).2 hmem_span
  -- 2. Chronological spanning: strong induction on `k.1`.
  have hspan : ∀ m : ℕ, ∀ (hm : m < L), ∃ c : Fin L → K,
      (∀ a : Fin L, c a ≠ 0 → a ∈ J ∧ a ≤ ⟨m, hm⟩) ∧
      v ⟨m, hm⟩ = ∑ a ∈ J, c a • v a := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro hm
        let k : Fin L := ⟨m, hm⟩
        by_cases hkJ : k ∈ J
        · refine ⟨fun a => if a = k then 1 else 0, fun a ha => ?_, ?_⟩
          · dsimp only at ha
            split_ifs at ha with h
            · subst h; exact ⟨hkJ, le_refl _⟩
            · exact absurd rfl ha
          · rw [Finset.sum_eq_single k]
            · simp [k]
            · intro a _ hak; simp [hak]
            · intro h; exact absurd hkJ h
        · have hmem : v k ∈ Submodule.span K (Set.range fun j : {j : Fin L // j < k} => v j.1) := by
            by_contra hnot
            exact hkJ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnot⟩)
          rw [Submodule.mem_span_range_iff_exists_fun] at hmem
          obtain ⟨d, hd⟩ := hmem
          have hprev : ∀ j : {j : Fin L // j < k}, ∃ c : Fin L → K,
              (∀ a : Fin L, c a ≠ 0 → a ∈ J ∧ a ≤ j.1) ∧ v j.1 = ∑ a ∈ J, c a • v a :=
            fun j => ih j.1.1 j.2 j.1.isLt
          choose cj hcj_supp hcj_eq using hprev
          refine ⟨fun a => ∑ j : {j : Fin L // j < k}, d j * cj j a, fun a ha => ?_, ?_⟩
          · have hex : ∃ j : {j : Fin L // j < k}, d j * cj j a ≠ 0 := by
              by_contra hall; push Not at hall
              exact ha (Finset.sum_eq_zero fun j _ => hall j)
            obtain ⟨j, hj⟩ := hex
            have hcj_ne : cj j a ≠ 0 := fun h0 => hj (by rw [h0, mul_zero])
            have ⟨haJ, hale⟩ := hcj_supp j a hcj_ne
            exact ⟨haJ, le_trans hale (le_of_lt j.2)⟩
          · rw [← hd]
            calc ∑ j : {j : Fin L // j < k}, d j • v j.1
                = ∑ j : {j : Fin L // j < k}, d j • ∑ a ∈ J, cj j a • v a :=
                  Finset.sum_congr rfl fun j _ => by rw [hcj_eq j]
              _ = ∑ j : {j : Fin L // j < k}, ∑ a ∈ J, (d j * cj j a) • v a := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl fun a _ => by rw [smul_smul]
              _ = ∑ a ∈ J, ∑ j : {j : Fin L // j < k}, (d j * cj j a) • v a := Finset.sum_comm
              _ = ∑ a ∈ J, (∑ j : {j : Fin L // j < k}, d j * cj j a) • v a :=
                  Finset.sum_congr rfl fun a _ => by rw [Finset.sum_smul]
  -- 3. Cardinality = `finrank K (span (range v))`.
  have hcard : J.card = finrank K (Submodule.span K (Set.range v)) := by
    have hsp_eq : Submodule.span K (Set.range fun a : J => v a.1) = Submodule.span K (Set.range v) := by
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.mpr ?_; rintro _ ⟨a, rfl⟩; exact Submodule.subset_span ⟨a.1, rfl⟩
      · refine Submodule.span_le.mpr ?_; rintro _ ⟨k, rfl⟩
        obtain ⟨c, _, hc⟩ := hspan k.1 k.isLt
        rw [hc]
        exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
    let ψ : (J → K) →ₗ[K] M :=
      { toFun := fun c => ∑ a : J, c a • v a.1
        map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun k _ => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hrg : LinearMap.range ψ = Submodule.span K (Set.range v) := by
      rw [← hsp_eq]; ext z; simp only [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]; rfl
    have hker : LinearMap.ker ψ = ⊥ := by
      rw [eq_bot_iff]; intro c hc; rw [Submodule.mem_bot]
      exact funext ((Fintype.linearIndependent_iff.mp hli) c hc)
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hrg, hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
    exact hrn.symm
  exact ⟨J, hli, fun k => hspan k.1 k.isLt, hcard⟩

/-- Symmetric quadratic form cancellation over `𝔽₂`: for ANY symmetric matrix `M` over `𝔽₂`,
`∑ a ∈ J, ∑ b ∈ J, M a b * (y a * y b) = ∑ a ∈ J, M a a * y a`. -/
lemma sum_symm_quad_zmod2 {ι : Type*} [LinearOrder ι] (J : Finset ι)
    (M : ι → ι → ZMod 2) (hsymm : ∀ a ∈ J, ∀ b ∈ J, M a b = M b a) (y : ι → ZMod 2) :
    ∑ a ∈ J, ∑ b ∈ J, M a b * (y a * y b) = ∑ a ∈ J, M a a * y a := by
  have hsplit : (∑ a ∈ J, ∑ b ∈ J, M a b * (y a * y b)) =
      (∑ a ∈ J, M a a * (y a * y a)) +
      ((∑ a ∈ J, ∑ b ∈ J.filter (fun b => a < b), M a b * (y a * y b)) +
       (∑ a ∈ J, ∑ b ∈ J.filter (fun b => b < a), M a b * (y a * y b))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hdecomp : J = insert a (J.filter (fun b => a < b) ∪ J.filter (fun b => b < a)) := by
      ext b; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hb
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨hb, hlt⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hb, hgt⟩)
      · rintro (rfl | ⟨hb, _⟩ | ⟨hb, _⟩)
        · exact ha
        · exact hb
        · exact hb
    have hnot : a ∉ J.filter (fun b => a < b) ∪ J.filter (fun b => b < a) := by simp
    have hdisj : Disjoint (J.filter (fun b => a < b)) (J.filter (fun b => b < a)) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    conv_lhs => rw [hdecomp]
    rw [Finset.sum_insert hnot, Finset.sum_union hdisj]
  rw [hsplit]
  have hswap : (∑ a ∈ J, ∑ b ∈ J.filter (fun b => b < a), M a b * (y a * y b)) =
      (∑ a ∈ J, ∑ b ∈ J.filter (fun b => a < b), M a b * (y a * y b)) := by
    have hL : (∑ a ∈ J, ∑ b ∈ J.filter (fun b => b < a), M a b * (y a * y b)) =
        ∑ p ∈ (J ×ˢ J).filter (fun p => p.2 < p.1), M p.1 p.2 * (y p.1 * y p.2) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_filter]
    have hR : (∑ a ∈ J, ∑ b ∈ J.filter (fun b => a < b), M a b * (y a * y b)) =
        ∑ p ∈ (J ×ˢ J).filter (fun p => p.1 < p.2), M p.1 p.2 * (y p.1 * y p.2) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_filter]
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      dsimp only
      rw [hsymm p.1 hp.1.1 p.2 hp.1.2]; ring
  rw [hswap, zmod2_add_self, add_zero]
  refine Finset.sum_congr rfl fun a _ => by rw [zmod2_mul_self]

/-! ### 3.2 Output-Only Bi-Polar Tensor-Rank Bridge & Rebuilt `MCProgram` Helper -/

/-- Output-only bi-polar tensor-rank bridge: if on a subspace `W ≤ 𝔽₂^{2n²}` of codimension `≤ h`,
the two-argument `polarForm` of EVERY `MM_n` output entry `(A * B) i j` restricted to `W` lies in
the span of `R` separable products `G r x * H r y`, then `f2MMTensorRank (n - Nat.sqrt h) ≤ R`. -/
theorem separable_polarForm_outputs_on_subspace_tensor_rank_le {n h R : ℕ}
    (W : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (hcodim : (n * n + n * n) - finrank (ZMod 2) W ≤ h)
    (G H : Fin R → W → ZMod 2)
    (hout : ∀ (i j : Fin n), ∃ coeff : Fin R → ZMod 2,
      ∀ x y : W,
        polarForm (fun z : W => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) x y =
          ∑ r : Fin R, coeff r * (G r x * H r y)) :
    f2MMTensorRank (n - Nat.sqrt h) ≤ R := by
  classical
  let Vmat : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    W.comap (packMatPair n).toLinearMap
  have hVmat_dim : finrank (ZMod 2) Vmat = finrank (ZMod 2) W := by
    have heq : Vmat.map (packMatPair n).toLinearMap = W := by
      ext z; simp only [Submodule.mem_map, Vmat, Submodule.mem_comap]
      exact ⟨fun ⟨p, hp, hpz⟩ => hpz ▸ hp, fun hz => ⟨(packMatPair n).symm z, by simpa using hz, by simp⟩⟩
    rw [← heq, (packMatPair n).finrank_map_eq]
  have hcodim_mat : (n * n + n * n) - finrank (ZMod 2) Vmat ≤ h := by rw [hVmat_dim]; exact hcodim
  obtain ⟨ΦA, ΦB, Λ, P, Q, hMem, hEx⟩ := polarized_sharp_square_extraction Vmat hcodim_mat
  let c : ℕ := n - Nat.sqrt h
  have hA_in : ∀ X : Matrix (Fin c) (Fin c) (ZMod 2), packMatPair n (ΦA X, 0) ∈ W := fun X => by
    have h : (ΦA X, (0 : Matrix (Fin n) (Fin n) (ZMod 2))) ∈ Vmat := by simpa [map_zero] using hMem X 0
    exact h
  have hB_in : ∀ Y : Matrix (Fin c) (Fin c) (ZMod 2), packMatPair n (Λ (ΦB Y), ΦB Y) ∈ W := fun Y => by
    have h : (Λ (ΦB Y), ΦB Y) ∈ Vmat := by simpa [map_zero] using hMem 0 Y
    exact h
  choose outCoeff hout_pf using hout
  let p₁ : Matrix (Fin c) (Fin c) (ZMod 2) → W := fun X => ⟨packMatPair n (ΦA X, 0), hA_in X⟩
  let p₂ : Matrix (Fin c) (Fin c) (ZMod 2) → W := fun Y => ⟨packMatPair n (Λ (ΦB Y), ΦB Y), hB_in Y⟩
  exact mmRectTensorRank_le_of_decomp
    { U := fun r a b => G r (p₁ (Matrix.single a b 1))
      V := fun r c' d => H r (p₂ (Matrix.single c' d 1))
      W := fun r i j => ∑ s : Fin n, ∑ t : Fin n, P i s * outCoeff s t r * Q t j
      spec := fun i j a b c' d => by
        let X : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single a b 1
        let Y : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single c' d 1
        have hpf_entry : ∀ s t : Fin n,
            polarForm (fun z : W => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) s t)
              (p₁ X) (p₂ Y) = (ΦA X * ΦB Y) s t := by
          intro s t
          have hadd : (p₁ X + p₂ Y).1 = packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y) := by
            change packMatPair n (ΦA X, 0) + packMatPair n (Λ (ΦB Y), ΦB Y) = _
            rw [← map_add]; simp
          have h0 : ((0 : W).1) = packMatPair n (0, 0) := by
            change (0 : Fin (n * n + n * n) → ZMod 2) = packMatPair n (0, 0); exact (map_zero _).symm
          dsimp only [polarForm]
          rw [hadd, h0]
          change (((packMatPair n).symm (packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y))).1 *
              ((packMatPair n).symm (packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y))).2) s t +
            (((packMatPair n).symm (packMatPair n (ΦA X, 0))).1 *
              ((packMatPair n).symm (packMatPair n (ΦA X, 0))).2) s t +
            (((packMatPair n).symm (packMatPair n (Λ (ΦB Y), ΦB Y))).1 *
              ((packMatPair n).symm (packMatPair n (Λ (ΦB Y), ΦB Y))).2) s t +
            (((packMatPair n).symm (packMatPair n (0, 0))).1 *
              ((packMatPair n).symm (packMatPair n (0, 0))).2) s t = (ΦA X * ΦB Y) s t
          simp only [LinearEquiv.symm_apply_apply, Matrix.add_mul, Matrix.mul_zero,
            Matrix.add_apply, Matrix.zero_apply, add_zero]
          calc (ΦA X * ΦB Y) s t + (Λ (ΦB Y) * ΦB Y) s t + (Λ (ΦB Y) * ΦB Y) s t
              = (ΦA X * ΦB Y) s t + ((Λ (ΦB Y) * ΦB Y) s t + (Λ (ΦB Y) * ΦB Y) s t) := by ring
            _ = (ΦA X * ΦB Y) s t := by rw [zmod2_add_self, add_zero]
        have hLHS : ∑ r : Fin R, G r (p₁ X) * H r (p₂ Y) *
              (∑ s : Fin n, ∑ t : Fin n, P i s * outCoeff s t r * Q t j) =
            (P * (ΦA X * ΦB Y) * Q) i j := by
          calc ∑ r : Fin R, G r (p₁ X) * H r (p₂ Y) *
                (∑ s : Fin n, ∑ t : Fin n, P i s * outCoeff s t r * Q t j)
              = ∑ r : Fin R, ∑ s : Fin n, ∑ t : Fin n,
                  P i s * (outCoeff s t r * (G r (p₁ X) * H r (p₂ Y))) * Q t j := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => by ring
            _ = ∑ s : Fin n, ∑ t : Fin n,
                  P i s * (∑ r : Fin R, outCoeff s t r * (G r (p₁ X) * H r (p₂ Y))) * Q t j := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => by
                  rw [Finset.mul_sum, Finset.sum_mul]
            _ = ∑ s : Fin n, ∑ t : Fin n, P i s * (ΦA X * ΦB Y) s t * Q t j := by
                refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
                rw [← hout_pf s t (p₁ X) (p₂ Y), hpf_entry s t]
            _ = (P * (ΦA X * ΦB Y) * Q) i j := by
                rw [Matrix.mul_apply]
                calc ∑ s : Fin n, ∑ t : Fin n, P i s * (ΦA X * ΦB Y) s t * Q t j
                    = ∑ t : Fin n, ∑ s : Fin n, P i s * (ΦA X * ΦB Y) s t * Q t j := Finset.sum_comm
                  _ = ∑ t : Fin n, (P * (ΦA X * ΦB Y)) i t * Q t j := by
                      refine Finset.sum_congr rfl fun t _ => ?_
                      rw [Matrix.mul_apply, Finset.sum_mul]
        have hXY : (X * Y) i j = if i = a ∧ b = c' ∧ d = j then 1 else 0 := by
          dsimp only [X, Y]
          rw [Matrix.mul_apply]
          by_cases hia : i = a
          · subst hia
            rw [Finset.sum_eq_single b]
            · by_cases hbc : b = c' <;> by_cases hdj : d = j <;>
                simp [hbc, hdj, eq_comm]
            · intro k _ hkb
              simp [Matrix.single_apply, Ne.symm hkb]
            · intro hm; exact absurd (Finset.mem_univ b) hm
          · have hzero : ∑ k : Fin c, Matrix.single a b (1 : ZMod 2) i k *
                Matrix.single c' d (1 : ZMod 2) k j = 0 :=
              Finset.sum_eq_zero fun k _ => by
                have hne : ¬ (a = i ∧ b = k) := fun h => hia h.1.symm
                simp [Matrix.single_apply, hne]
            rw [hzero]
            simp [hia]
        rw [hLHS, hEx X Y, hXY] }

/-- Construct an `MCProgram N m` from a chronological sequence of `m` gates. -/
def mkMCProgram {N : ℕ} : ∀ (m : ℕ), (∀ g : ℕ, g < m → MCGate N g) → MCProgram N m
  | 0, _ => .empty
  | m + 1, gates => .gate (mkMCProgram m fun g hg => gates g (Nat.lt_succ_of_lt hg))
      (gates m (Nat.lt_succ_self m))

lemma mkMCProgram_gate_wire_eq {N : ℕ} :
    ∀ (m : ℕ) (gates : ∀ g : ℕ, g < m → MCGate N g) (g : ℕ) (hg : g < m) (x : Fin N → ZMod 2),
      (mkMCProgram m gates).wireZ2 ⟨N + g, by omega⟩ x =
        (boolToZ2 (gates g hg).lhs.const +
          ∑ j : Fin (N + g), boolToZ2 ((gates g hg).lhs.mask j) *
            (mkMCProgram m gates).wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 (gates g hg).rhs.const +
          ∑ j : Fin (N + g), boolToZ2 ((gates g hg).rhs.mask j) *
            (mkMCProgram m gates).wireZ2 ⟨j.1, by omega⟩ x)
  | 0, _, _, hg, _ => by omega
  | m + 1, gates, g, hg, x => by
      by_cases hgm : g = m
      · subst hgm
        have hlast := mcProgram_wireZ2_last
          (mkMCProgram g fun g' hg' => gates g' (Nat.lt_succ_of_lt hg'))
          (gates g (Nat.lt_succ_self g)) x
        have hcast : ∀ j : Fin (N + g),
            (mkMCProgram (g + 1) gates).wireZ2 ⟨j.1, by omega⟩ x =
              (mkMCProgram g fun g' hg' => gates g' (Nat.lt_succ_of_lt hg')).wireZ2 j x := fun j => by
          have := mcProgram_wireZ2_castSucc
            (mkMCProgram g fun g' hg' => gates g' (Nat.lt_succ_of_lt hg'))
            (gates g (Nat.lt_succ_self g)) j x
          exact this
        simp_rw [hcast]
        exact hlast
      · have hlt : g < m := by omega
        have hstep := mcProgram_wireZ2_castSucc
          (mkMCProgram m fun g' hg' => gates g' (Nat.lt_succ_of_lt hg'))
          (gates m (Nat.lt_succ_self m)) ⟨N + g, by omega⟩ x
        have hcast : ∀ j : Fin (N + g),
            (mkMCProgram (m + 1) gates).wireZ2 ⟨j.1, by omega⟩ x =
              (mkMCProgram m fun g' hg' => gates g' (Nat.lt_succ_of_lt hg')).wireZ2 ⟨j.1, by omega⟩ x := fun j => by
          have := mcProgram_wireZ2_castSucc
            (mkMCProgram m fun g' hg' => gates g' (Nat.lt_succ_of_lt hg'))
            (gates m (Nat.lt_succ_self m)) ⟨j.1, by omega⟩ x
          exact this
        simp_rw [hcast]
        change (mkMCProgram (m + 1) gates).wireZ2 (Fin.castSucc (⟨N + g, Nat.add_lt_add_left hlt N⟩ : Fin (N + m))) x = _
        dsimp only [mkMCProgram]
        rw [hstep]
        exact mkMCProgram_gate_wire_eq m (fun g' hg' => gates g' (Nat.lt_succ_of_lt hg')) g hlt x

/-! ### 3.3 Unstructured Arbitrary-Rank `(2, 2)` Degree-4 Program Predicate & `B2.4` Headlines -/

/-- Helper for Section 3: given a degree-4 sum `∑ p, αBadP p * opOf (leftIdx p) * opOf (rightIdx p)`
that collapses to `IsDegLe 3` on `Vstar`, where the basis `{Bop a | a ∈ J}` has `min_rank ≥ 2|J| + 2`
and every `opOf κ` has zero affine tail on `W₁`, Lemma L3 forces the quadratic cross-term matrix
`M a b` to be symmetric, so on `W₁` the entire degree-4 sum collapses to `c_bad + ∑ a ∈ J, eta a * opOf a`! -/
private lemma deg4_bad_sum_eq_linear_on_W1 {N k : ℕ}
    (Vstar W₁ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (opOf : Fin (2 * k) → (Fin N → ZMod 2) → ZMod 2)
    (hopOf_deg2 : ∀ κ, IsDegLe 2 (opOf κ))
    (Bop : Fin (2 * k) → Alt2FormOn (Fin N → ZMod 2))
    (hBop : ∀ κ x y, (Bop κ).bilin x y = polarForm (opOf κ) x y)
    (J : Finset (Fin (2 * k)))
    (eJ : Fin J.card ≃ J)
    (hωJ_rk : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vstar).bilin)))
    (lam : Fin (2 * k) → Fin (2 * k) → ZMod 2)
    (hlam_eq : ∀ κ, ((Bop κ).restrict Vstar).bilin = ∑ a ∈ J, lam κ a • ((Bop a).restrict Vstar).bilin)
    (ctail : Fin (2 * k) → ZMod 2)
    (hop_W₁ : ∀ κ (x : W₁), opOf κ x.1 = ctail κ + ∑ a ∈ J, lam κ a * opOf a x.1)
    (leftIdx rightIdx : Fin k → Fin (2 * k))
    (αBadP : Fin k → ZMod 2)
    (hbad_deg3 : IsDegLe 3 (fun z : Vstar =>
      ∑ p : Fin k, (αBadP p * opOf (leftIdx p) z.1) * opOf (rightIdx p) z.1)) :
    ∃ (c_bad : ZMod 2) (eta : Fin (2 * k) → ZMod 2),
      (∀ a ∈ J, eta a ≠ 0 →
        ∃ p : Fin k, αBadP p ≠ 0 ∧ (lam (leftIdx p) a ≠ 0 ∨ lam (rightIdx p) a ≠ 0)) ∧
      ∀ x : W₁,
        (∑ p : Fin k, αBadP p * (opOf (leftIdx p) x.1 * opOf (rightIdx p) x.1)) =
          c_bad + ∑ a ∈ J, eta a * opOf a x.1 := by
  let ωJ : Fin J.card → Alt2FormOn Vstar := fun idx => (Bop (eJ idx).1).restrict Vstar
  -- Step A: Algebraic Bridge on `Vstar` gives the exterior 4-form syzygy.
  have h4syz : ∀ v₁ v₂ v₃ v₄ : Vstar,
      ∑ p : Fin k, αBadP p *
        wedge22EvalBilin ((Bop (leftIdx p)).restrict Vstar).bilin
          ((Bop (rightIdx p)).restrict Vstar).bilin v₁ v₂ v₃ v₄ = 0 := by
    have hbr := (sum_quad_mul_isDegLe3_iff_syzygy
      (q := fun p (z : Vstar) => αBadP p * opOf (leftIdx p) z.1)
      (r := fun p (z : Vstar) => opOf (rightIdx p) z.1)
      (fun p => isDegLe_smul (αBadP p) (isDegLe_comp_linear Vstar.subtype (hopOf_deg2 (leftIdx p))))
      (fun p => isDegLe_comp_linear Vstar.subtype (hopOf_deg2 (rightIdx p)))
      (Bq := fun p => αBadP p • ((Bop (leftIdx p)).restrict Vstar).bilin)
      (Br := fun p => ((Bop (rightIdx p)).restrict Vstar).bilin)
      (fun p x y => by
        change αBadP p * (Bop (leftIdx p)).bilin x.1 y.1 = _
        rw [hBop, polarForm_smul_fn]; rfl)
      (fun p x y => by
        change (Bop (rightIdx p)).bilin x.1 y.1 = _
        rw [hBop]; rfl)).mp hbad_deg3
    intro v₁ v₂ v₃ v₄
    rw [← hbr v₁ v₂ v₃ v₄]
    refine Finset.sum_congr rfl fun p _ => (wedge22EvalBilin_smul_left _ _ _ _ _ _ _).symm
  -- Step B: Expand in `{ωJ}` and apply Lemma L3 to prove `M a b = M b a` for `a, b ∈ J`.
  let M : Fin (2 * k) → Fin (2 * k) → ZMod 2 := fun a b =>
    ∑ p : Fin k, αBadP p * lam (leftIdx p) a * lam (rightIdx p) b
  have hM_symm : ∀ a ∈ J, ∀ b ∈ J, M a b = M b a := by
    let Mmat : Matrix (Fin J.card) (Fin J.card) (ZMod 2) := fun i₁ i₂ => M (eJ i₁).1 (eJ i₂).1
    have hM_sum : ∀ v₁ v₂ v₃ v₄ : Vstar,
        ∑ i₁ : Fin J.card, ∑ i₂ : Fin J.card,
          Mmat i₁ i₂ * wedge22EvalBilin (ωJ i₁).bilin (ωJ i₂).bilin v₁ v₂ v₃ v₄ = 0 := by
      intro v₁ v₂ v₃ v₄
      rw [← h4syz v₁ v₂ v₃ v₄]
      calc ∑ i₁ : Fin J.card, ∑ i₂ : Fin J.card,
              Mmat i₁ i₂ * wedge22EvalBilin (ωJ i₁).bilin (ωJ i₂).bilin v₁ v₂ v₃ v₄
          = ∑ a ∈ J, ∑ b ∈ J,
              M a b * wedge22EvalBilin ((Bop a).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄ := by
            rw [← Equiv.sum_comp eJ.symm]
            calc ∑ a : J, ∑ i₂ : Fin J.card,
                    Mmat (eJ.symm a) i₂ * wedge22EvalBilin (ωJ (eJ.symm a)).bilin (ωJ i₂).bilin v₁ v₂ v₃ v₄
                = ∑ a : J, ∑ b : J,
                    M a.1 b.1 * wedge22EvalBilin ((Bop a.1).restrict Vstar).bilin ((Bop b.1).restrict Vstar).bilin v₁ v₂ v₃ v₄ := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [← Equiv.sum_comp eJ.symm]
                  refine Finset.sum_congr rfl fun b _ => by simp [Mmat, ωJ]
              _ = ∑ a : J, ∑ b ∈ J,
                    M a.1 b * wedge22EvalBilin ((Bop a.1).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄ :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_coe_sort J (fun b =>
                    M a.1 b * wedge22EvalBilin ((Bop a.1).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄)
              _ = ∑ a ∈ J, ∑ b ∈ J,
                    M a b * wedge22EvalBilin ((Bop a).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄ :=
                  Finset.sum_coe_sort J (fun a => ∑ b ∈ J,
                    M a b * wedge22EvalBilin ((Bop a).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄)
        _ = ∑ p : Fin k, αBadP p *
              (∑ a ∈ J, ∑ b ∈ J, lam (leftIdx p) a * lam (rightIdx p) b *
                wedge22EvalBilin ((Bop a).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄) := by
            simp only [M, Finset.sum_mul]
            calc ∑ a ∈ J, ∑ b ∈ J, ∑ p : Fin k,
                    αBadP p * lam (leftIdx p) a * lam (rightIdx p) b *
                      wedge22EvalBilin ((Bop a).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄
                = ∑ a ∈ J, ∑ p : Fin k, ∑ b ∈ J,
                    αBadP p * lam (leftIdx p) a * lam (rightIdx p) b *
                      wedge22EvalBilin ((Bop a).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄ :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ p : Fin k, ∑ a ∈ J, ∑ b ∈ J,
                    αBadP p * lam (leftIdx p) a * lam (rightIdx p) b *
                      wedge22EvalBilin ((Bop a).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄ :=
                  Finset.sum_comm
              _ = ∑ p : Fin k, αBadP p *
                    (∑ a ∈ J, ∑ b ∈ J, lam (leftIdx p) a * lam (rightIdx p) b *
                      wedge22EvalBilin ((Bop a).restrict Vstar).bilin ((Bop b).restrict Vstar).bilin v₁ v₂ v₃ v₄) := by
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ p : Fin k, αBadP p *
              wedge22EvalBilin ((Bop (leftIdx p)).restrict Vstar).bilin
                ((Bop (rightIdx p)).restrict Vstar).bilin v₁ v₂ v₃ v₄ := by
            refine Finset.sum_congr rfl fun p _ => ?_
            congr 1
            rw [hlam_eq (leftIdx p), hlam_eq (rightIdx p), wedge22EvalBilin_sum_left]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [wedge22EvalBilin_sum_right]
            refine Finset.sum_congr rfl fun b _ => by
              rw [wedge22EvalBilin_smul_left, wedge22EvalBilin_smul_right]; ring
    have hsym := exterior_wedge_pair_symmetric_of_sum_zero ωJ hωJ_rk Mmat hM_sum
    intro a ha b hb
    simpa [Mmat] using hsym (eJ.symm ⟨a, ha⟩) (eJ.symm ⟨b, hb⟩)
  -- Step C: Expand on `W₁` and cancel symmetric quadratic cross-terms via `sum_symm_quad_zmod2`.
  let c_bad : ZMod 2 := ∑ p : Fin k, αBadP p * ctail (leftIdx p) * ctail (rightIdx p)
  let eta : Fin (2 * k) → ZMod 2 := fun a =>
    M a a + (∑ p : Fin k, αBadP p * lam (leftIdx p) a * ctail (rightIdx p)) +
    (∑ p : Fin k, αBadP p * ctail (leftIdx p) * lam (rightIdx p) a)
  refine ⟨c_bad, eta, ?_, ?_⟩
  · intro a _ heta_ne
    by_contra hall; push Not at hall
    apply heta_ne
    dsimp only [eta, M]
    have h1 : ∀ p : Fin k, αBadP p * lam (leftIdx p) a * lam (rightIdx p) a = 0 := fun p => by
      by_cases hα : αBadP p = 0
      · rw [hα, zero_mul, zero_mul]
      · rw [(hall p hα).1, mul_zero, zero_mul]
    have h2 : ∀ p : Fin k, αBadP p * lam (leftIdx p) a * ctail (rightIdx p) = 0 := fun p => by
      by_cases hα : αBadP p = 0
      · rw [hα, zero_mul, zero_mul]
      · rw [(hall p hα).1, mul_zero, zero_mul]
    have h3 : ∀ p : Fin k, αBadP p * ctail (leftIdx p) * lam (rightIdx p) a = 0 := fun p => by
      by_cases hα : αBadP p = 0
      · rw [hα, zero_mul, zero_mul]
      · rw [(hall p hα).2, mul_zero]
    simp [h1, h2, h3]
  · intro x
    have hexp : ∀ p : Fin k,
        αBadP p * (opOf (leftIdx p) x.1 * opOf (rightIdx p) x.1) =
          αBadP p * ctail (leftIdx p) * ctail (rightIdx p) +
          (∑ a ∈ J, αBadP p * lam (leftIdx p) a * ctail (rightIdx p) * opOf a x.1) +
          (∑ b ∈ J, αBadP p * ctail (leftIdx p) * lam (rightIdx p) b * opOf b x.1) +
          (∑ a ∈ J, ∑ b ∈ J, αBadP p * lam (leftIdx p) a * lam (rightIdx p) b * (opOf a x.1 * opOf b x.1)) := by
      intro p
      rw [hop_W₁ (leftIdx p) x, hop_W₁ (rightIdx p) x]
      set cL := ctail (leftIdx p); set cR := ctail (rightIdx p)
      set sL := ∑ a ∈ J, lam (leftIdx p) a * opOf a x.1
      set sR := ∑ b ∈ J, lam (rightIdx p) b * opOf b x.1
      have h1 : αBadP p * ((cL + sL) * (cR + sR)) =
          αBadP p * cL * cR + αBadP p * cR * sL + αBadP p * cL * sR + αBadP p * (sL * sR) := by ring
      rw [h1]
      have hA : αBadP p * cR * sL = ∑ a ∈ J, αBadP p * lam (leftIdx p) a * cR * opOf a x.1 := by
        dsimp only [sL]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have hB : αBadP p * cL * sR = ∑ b ∈ J, αBadP p * cL * lam (rightIdx p) b * opOf b x.1 := by
        dsimp only [sR]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      have hC : αBadP p * (sL * sR) =
          ∑ a ∈ J, ∑ b ∈ J, αBadP p * lam (leftIdx p) a * lam (rightIdx p) b * (opOf a x.1 * opOf b x.1) := by
        dsimp only [sL, sR]; rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hA, hB, hC]
    simp_rw [hexp, Finset.sum_add_distrib]
    have hQ : (∑ p : Fin k, ∑ a ∈ J, ∑ b ∈ J,
          αBadP p * lam (leftIdx p) a * lam (rightIdx p) b * (opOf a x.1 * opOf b x.1)) =
        ∑ a ∈ J, M a a * opOf a x.1 := by
      calc ∑ p : Fin k, ∑ a ∈ J, ∑ b ∈ J,
              αBadP p * lam (leftIdx p) a * lam (rightIdx p) b * (opOf a x.1 * opOf b x.1)
          = ∑ a ∈ J, ∑ p : Fin k, ∑ b ∈ J,
              αBadP p * lam (leftIdx p) a * lam (rightIdx p) b * (opOf a x.1 * opOf b x.1) := Finset.sum_comm
        _ = ∑ a ∈ J, ∑ b ∈ J, ∑ p : Fin k,
              αBadP p * lam (leftIdx p) a * lam (rightIdx p) b * (opOf a x.1 * opOf b x.1) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a ∈ J, ∑ b ∈ J, M a b * (opOf a x.1 * opOf b x.1) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            dsimp only [M]; rw [Finset.sum_mul]
        _ = ∑ a ∈ J, M a a * opOf a x.1 :=
            sum_symm_quad_zmod2 J M hM_symm (fun a => opOf a x.1)
    have hL1 : (∑ p : Fin k, ∑ a ∈ J, αBadP p * lam (leftIdx p) a * ctail (rightIdx p) * opOf a x.1) =
        ∑ a ∈ J, (∑ p : Fin k, αBadP p * lam (leftIdx p) a * ctail (rightIdx p)) * opOf a x.1 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
    have hL2 : (∑ p : Fin k, ∑ b ∈ J, αBadP p * ctail (leftIdx p) * lam (rightIdx p) b * opOf b x.1) =
        ∑ a ∈ J, (∑ p : Fin k, αBadP p * ctail (leftIdx p) * lam (rightIdx p) a) * opOf a x.1 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
    rw [hQ, hL1, hL2]
    dsimp only [c_bad, eta]
    rw [add_assoc, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun a _ => by ring

/-- Helper for Section 3: given a chronological elimination oracle `hchron_elim` on `W₁` for all
wires `< idx`, rebuild a pure degree-3 program `P' : MCProgram N m` matching `P` on every
`IsDegLe 3` wire and setting every higher-degree gate wire to `0` on `W₁`. -/
private lemma build_deg3_program_from_elim {N m : ℕ} (P : MCProgram N m)
    (L₁ L₂ : ∀ (g : ℕ), g < m → MCAffine (N + g))
    (hgate : ∀ (g : ℕ) (hg : g < m) (x : Fin N → ZMod 2),
      P.wireZ2 ⟨N + g, by omega⟩ x =
        (boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))
    (hdeg3_ops : ∀ (g : ℕ) (hg : g < m), IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
      IsDegLe 3 (fun x => boolToZ2 (L₁ g hg).const +
        ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
      IsDegLe 3 (fun x => boolToZ2 (L₂ g hg).const +
        ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))
    (Vstar W₁ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hchron_elim : ∀ (idx : ℕ), idx ≤ N + m →
      ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        (∀ j : Fin (N + m), α j ≠ 0 → j.1 < idx) →
        IsDegLe 3 (fun z : Vstar => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j z.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          (∀ j : Fin (N + m), β j ≠ 0 → j.1 < idx ∧ IsDegLe 3 (P.wireZ2 j)) ∧
          ∀ x : W₁, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P.wireZ2 j x.1) :
    ∃ P' : MCProgram N m,
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₁ => P'.wireZ2 i x.1)) ∧
      degQuotDimOn P' 2 W₁ ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₁, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  let uOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let vOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  have hgate_elim : ∀ (g : ℕ) (hg : g < m),
      ∃ (gate' : MCGate N g),
        (IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
          (∀ j : Fin (N + g), gate'.lhs.mask j = true → IsDegLe 3 (P.wireZ2 ⟨j.1, by omega⟩)) ∧
          (∀ j : Fin (N + g), gate'.rhs.mask j = true → IsDegLe 3 (P.wireZ2 ⟨j.1, by omega⟩)) ∧
          (∀ x : W₁, uOp g hg x.1 = boolToZ2 gate'.lhs.const +
            ∑ j : Fin (N + g), boolToZ2 (gate'.lhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
          (∀ x : W₁, vOp g hg x.1 = boolToZ2 gate'.rhs.const +
            ∑ j : Fin (N + g), boolToZ2 (gate'.rhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
        (¬ IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
          gate' = ⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩) := by
    intro g hg
    by_cases h3 : IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩)
    · have ⟨hu3, hv3⟩ := hdeg3_ops g hg h3
      have elimAff : ∀ (L : MCAffine (N + g)),
          IsDegLe 3 (fun x : Fin N → ZMod 2 =>
            boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) →
          ∃ L' : MCAffine (N + g),
            (∀ j : Fin (N + g), L'.mask j = true → IsDegLe 3 (P.wireZ2 ⟨j.1, by omega⟩)) ∧
            ∀ x : W₁,
              boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 =
              boolToZ2 L'.const + ∑ j : Fin (N + g), boolToZ2 (L'.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 := by
        intro L hL3
        let αL : Fin (N + m) → ZMod 2 := fun j =>
          if h : j.1 < N + g then boolToZ2 (L.mask ⟨j.1, h⟩) else 0
        have hL_eq : ∀ x : Fin N → ZMod 2,
            boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x =
              boolToZ2 L.const + ∑ j : Fin (N + m), αL j * P.wireZ2 j x := fun x => by
          congr 1; symm
          calc ∑ j : Fin (N + m), αL j * P.wireZ2 j x
              = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), αL j * P.wireZ2 j x := by
                symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αL, hj]
            _ = ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x := by
                refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                · intro j hj; have hlt := (Finset.mem_filter.mp hj).2; simp [αL, hlt]
        obtain ⟨c', β', hβ_supp, hβ_eq⟩ := hchron_elim (N + g) (by omega)
          (boolToZ2 L.const) αL
          (fun j hj => by by_contra hge; exact hj (by dsimp only [αL]; simp [hge]))
          (by
            have hdeg_V := isDegLe_comp_linear Vstar.subtype hL3
            have hfn : (fun z : Vstar => boolToZ2 L.const + ∑ j : Fin (N + m), αL j * P.wireZ2 j z.1) =
                fun z : Vstar => (fun x => boolToZ2 L.const +
                  ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) (Vstar.subtype z) :=
              funext fun z => (hL_eq z.1).symm
            rw [hfn]; exact hdeg_V)
        refine ⟨⟨z2ToBool c', fun j => z2ToBool (β' ⟨j.1, by omega⟩)⟩, ?_, ?_⟩
        · intro j hj
          have hne : β' ⟨j.1, by omega⟩ ≠ 0 := fun h0 => by simp [h0, z2ToBool] at hj
          exact (hβ_supp ⟨j.1, by omega⟩ hne).2
        · intro x
          rw [hL_eq x.1, hβ_eq x, boolToZ2_z2ToBool]
          congr 1
          calc ∑ j : Fin (N + m), β' j * P.wireZ2 j x.1
              = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), β' j * P.wireZ2 j x.1 := by
                symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                have h0 : β' j = 0 := by by_contra hne; exact hj (hβ_supp j hne).1
                rw [h0, zero_mul]
            _ = ∑ j : Fin (N + g), boolToZ2 (z2ToBool (β' ⟨j.1, by omega⟩)) * P.wireZ2 ⟨j.1, by omega⟩ x.1 := by
                refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                · intro j _; simp [boolToZ2_z2ToBool]
      obtain ⟨L₁', hL₁'_mask, hL₁'_eq⟩ := elimAff (L₁ g hg) hu3
      obtain ⟨L₂', hL₂'_mask, hL₂'_eq⟩ := elimAff (L₂ g hg) hv3
      exact ⟨⟨L₁', L₂'⟩, fun _ => ⟨hL₁'_mask, hL₂'_mask, hL₁'_eq, hL₂'_eq⟩, fun hnot => absurd h3 hnot⟩
    · exact ⟨⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩, fun h3' => absurd h3' h3, fun _ => rfl⟩
  choose gates' hgates'_good hgates'_bad using hgate_elim
  let P' : MCProgram N m := mkMCProgram m gates'
  have hP'_wires : ∀ (idx : ℕ) (hidx : idx < N + m) (x : W₁),
      (IsDegLe 3 (P.wireZ2 ⟨idx, hidx⟩) → P'.wireZ2 ⟨idx, hidx⟩ x.1 = P.wireZ2 ⟨idx, hidx⟩ x.1) ∧
      (¬ IsDegLe 3 (P.wireZ2 ⟨idx, hidx⟩) → P'.wireZ2 ⟨idx, hidx⟩ x.1 = 0) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx x
        by_cases hin : idx < N
        · have h1 : P'.wireZ2 ⟨idx, hidx⟩ x.1 = x.1 ⟨idx, hin⟩ := mcProgram_input_wire_eq P' ⟨idx, hin⟩ x.1
          have h2 : P.wireZ2 ⟨idx, hidx⟩ x.1 = x.1 ⟨idx, hin⟩ := mcProgram_input_wire_eq P ⟨idx, hin⟩ x.1
          have h3 : IsDegLe 3 (P.wireZ2 ⟨idx, hidx⟩) := by
            have hlin : P.wireZ2 ⟨idx, hidx⟩ = coordLin ⟨idx, hin⟩ :=
              funext fun y => mcProgram_input_wire_eq P ⟨idx, hin⟩ y
            rw [hlin]; exact isDegLe_linear 3 (by omega) _
          exact ⟨fun _ => by rw [h1, h2], fun hnot => absurd h3 hnot⟩
        · let g : ℕ := idx - N
          have hg : g < m := by omega
          have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g, by omega⟩ := Fin.ext (by dsimp only [g]; omega)
          rw [hidx_eq]
          constructor
          · intro h3
            have ⟨hml, hmr, hul, hur⟩ := hgates'_good g hg h3
            rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hgate g hg x.1]
            have hL : boolToZ2 (gates' g hg).lhs.const +
                ∑ j : Fin (N + g), boolToZ2 ((gates' g hg).lhs.mask j) * P'.wireZ2 ⟨j.1, by omega⟩ x.1 =
                uOp g hg x.1 := by
              rw [hul x]; congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              cases hm : (gates' g hg).lhs.mask j
              · simp [boolToZ2]
              · rw [(ih j.1 (by omega) (by omega) x).1 (hml j hm)]
            have hR : boolToZ2 (gates' g hg).rhs.const +
                ∑ j : Fin (N + g), boolToZ2 ((gates' g hg).rhs.mask j) * P'.wireZ2 ⟨j.1, by omega⟩ x.1 =
                vOp g hg x.1 := by
              rw [hur x]; congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              cases hm : (gates' g hg).rhs.mask j
              · simp [boolToZ2]
              · rw [(ih j.1 (by omega) (by omega) x).1 (hmr j hm)]
            rw [hL, hR]
          · intro hnot
            rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hgates'_bad g hg hnot]
            simp [boolToZ2]
  refine ⟨P', ?_, ?_, ?_⟩
  · intro i
    by_cases h3 : IsDegLe 3 (P.wireZ2 i)
    · have hfn : (fun x : W₁ => P'.wireZ2 i x.1) = fun x : W₁ => P.wireZ2 i x.1 :=
        funext fun x => (hP'_wires i.1 i.isLt x).1 h3
      rw [hfn]; exact isDegLe_comp_linear W₁.subtype h3
    · have hfn : (fun x : W₁ => P'.wireZ2 i x.1) = fun _ : W₁ => 0 :=
        funext fun x => (hP'_wires i.1 i.isLt x).2 h3
      rw [hfn]; exact isDegLe_const 3 0
  · have hle1 : degQuotDimOn P' 2 W₁ ≤ degQuotDimOn P 2 W₁ := by
      refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
      rintro _ ⟨i, rfl⟩
      by_cases h3 : IsDegLe 3 (P.wireZ2 i)
      · have hfn : (fun x : W₁ => P'.wireZ2 i x.1) = fun x : W₁ => P.wireZ2 i x.1 :=
          funext fun x => (hP'_wires i.1 i.isLt x).1 h3
        dsimp only; rw [hfn]; exact Submodule.subset_span ⟨i, rfl⟩
      · have hfn : (fun x : W₁ => P'.wireZ2 i x.1) = fun _ : W₁ => 0 :=
          funext fun x => (hP'_wires i.1 i.isLt x).2 h3
        dsimp only; rw [hfn]
        have h0 : Submodule.Quotient.mk (p := degLeSubmodule W₁ 2) (fun _ : W₁ => (0 : ZMod 2)) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (isDegLe_const 2 0)
        rw [h0]; exact Submodule.zero_mem _
    exact le_trans hle1 (degQuotDimOn_le_of_le P 2 le_top)
  · intro c₀ α h3
    have h3V := isDegLe_comp_linear Vstar.subtype h3
    obtain ⟨c', β, hβ_supp, hβ_eq⟩ := hchron_elim (N + m) (le_refl _) c₀ α
      (fun j _ => j.isLt) h3V
    refine ⟨c', β, fun x => ?_⟩
    rw [hβ_eq x]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hβ0 : β j = 0
    · rw [hβ0, zero_mul, zero_mul]
    · rw [(hP'_wires j.1 j.isLt x).1 (hβ_supp j hβ0).2]

/-- **`[CORE UNSTRUCTURED DEGREE-4 COLLAPSE ENGINE]`:**
For ANY `P : MCProgram N m` satisfying `IsDeg3OrUnstructured22Program P` with at most `t₄`
degree-4 gates (`deg4GateCount P ≤ t₄`), there exist:
- a linear subspace `W₁ ≤ 𝔽₂^N` of codimension `≤ 2 * t₄² + 3 * t₄`, AND
- a pure degree-3 program `P' : MCProgram N m` on `W₁` (same gate count `m`!)
such that:
1. EVERY wire of `P'` satisfies `IsDegLe 3` on `W₁`,
2. `degQuotDimOn P' 2 W₁ ≤ degQuotDim P 2`,
3. EVERY affine wire combination of `P` that has `IsDegLe 3` globally (in particular EVERY output
   of any `MM_n` circuit!) equals an affine wire combination of `P'` on `W₁`! -/
theorem unstructured_deg4_collapse_to_deg3_subspace {N m t₄ : ℕ} (P : MCProgram N m)
    (h22 : IsDeg3OrUnstructured22Program P)
    (hcnt : deg4GateCount P ≤ t₄) :
    ∃ (W₁ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m),
      N - finrank (ZMod 2) W₁ ≤ 2 * t₄ ^ 2 + 3 * t₄ ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₁ => P'.wireZ2 i x.1)) ∧
      degQuotDimOn P' 2 W₁ ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₁, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  -- Step 1: Extract operands `(L₁ g, L₂ g)` for every gate `g < m`, and enumerate `G₄`.
  choose L₁ L₂ hgate hbranch using h22
  let uOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₁ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₁ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let vOp : ∀ (g : ℕ) (_ : g < m), (Fin N → ZMod 2) → ZMod 2 := fun g hg x =>
    boolToZ2 (L₂ g hg).const + ∑ j : Fin (N + g), boolToZ2 ((L₂ g hg).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let G₄ : Finset (Fin m) := Finset.univ.filter fun g : Fin m => ¬ IsDegLe 3 (P.wireZ2 ⟨N + g.1, by omega⟩)
  have hG₄_card : G₄.card ≤ t₄ := by
    have heq : G₄.card = deg4GateCount P := by
      unfold deg4GateCount
      dsimp only [G₄]
    omega
  have hG₄_deg2 : ∀ g ∈ G₄, IsDegLe 2 (uOp g.1 g.isLt) ∧ IsDegLe 2 (vOp g.1 g.isLt) := by
    intro g hg
    have hnot3 : ¬ IsDegLe 3 (P.wireZ2 ⟨N + g.1, by omega⟩) := (Finset.mem_filter.mp hg).2
    rcases hbranch g.1 g.isLt with ⟨h3, _, _⟩ | h2
    · exact absurd h3 hnot3
    · exact h2
  have hdeg3_ops : ∀ (g : ℕ) (hg : g < m), IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
      IsDegLe 3 (uOp g hg) ∧ IsDegLe 3 (vOp g hg) := by
    intro g hg _
    rcases hbranch g hg with ⟨_, hu3, hv3⟩ | ⟨hu2, hv2⟩
    · exact ⟨hu3, hv3⟩
    · exact ⟨isDegLe_mono (by omega) hu2, isDegLe_mono (by omega) hv2⟩
  -- Step 2: Order `G₄` chronologically and index all `2 * G₄.card` operands `opOf κ`.
  let eG₄ : Fin G₄.card ↪o Fin m := G₄.orderEmbOfFin rfl
  let gateOf : Fin (2 * G₄.card) → Fin m := fun κ => eG₄ ⟨κ.1 / 2, by have := κ.isLt; omega⟩
  have hgateOf_mem : ∀ κ : Fin (2 * G₄.card), gateOf κ ∈ G₄ := fun κ =>
    G₄.orderEmbOfFin_mem rfl ⟨κ.1 / 2, by have := κ.isLt; omega⟩
  have hgateOf_mono : ∀ {κ₁ κ₂ : Fin (2 * G₄.card)}, κ₁ ≤ κ₂ → (gateOf κ₁).1 ≤ (gateOf κ₂).1 := by
    intro κ₁ κ₂ hle
    exact eG₄.monotone (show (⟨κ₁.1 / 2, by have := κ₁.isLt; omega⟩ : Fin G₄.card) ≤
      ⟨κ₂.1 / 2, by have := κ₂.isLt; omega⟩ from Nat.div_le_div_right hle)
  let opOf : Fin (2 * G₄.card) → (Fin N → ZMod 2) → ZMod 2 := fun κ =>
    if κ.1 % 2 = 0 then uOp (gateOf κ).1 (gateOf κ).isLt else vOp (gateOf κ).1 (gateOf κ).isLt
  have hopOf_deg2 : ∀ κ : Fin (2 * G₄.card), IsDegLe 2 (opOf κ) := fun κ => by
    dsimp only [opOf]; split_ifs
    · exact (hG₄_deg2 (gateOf κ) (hgateOf_mem κ)).1
    · exact (hG₄_deg2 (gateOf κ) (hgateOf_mem κ)).2
  have hex_Bop : ∀ κ : Fin (2 * G₄.card),
      ∃ B : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        ∀ x y, B x y = polarForm (opOf κ) x y :=
    fun κ => polarForm_bilinear (hopOf_deg2 κ)
  choose BopRaw hBopRaw using hex_Bop
  let Bop : Fin (2 * G₄.card) → Alt2FormOn (Fin N → ZMod 2) := fun κ =>
    ⟨BopRaw κ, fun x => by rw [hBopRaw κ x x, polarForm_self]⟩
  -- Step 3: Peel `span {Bop κ}` down to `Vstar` with `min_rank ≥ 2 * s* + 2` in `≤ 2 * t₄² + t₄` cuts!
  let s₀ : ℕ := finrank (ZMod 2) (Submodule.span (ZMod 2)
    (Set.range fun κ : Fin (2 * G₄.card) => ((Bop κ).restrict (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2))).bilin))
  have hs₀_le : s₀ ≤ 2 * t₄ :=
    le_trans (finrank_span_range_le_card (fun κ : Fin (2 * G₄.card) =>
      ((Bop κ).restrict (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2))).bilin)) (by omega)
  obtain ⟨Vstar, _, hVstar_codim, hVstar_min⟩ := peel_alt2_span_to_min_rank Bop 1 s₀ ⊤ rfl
  rw [finrank_top, Module.finrank_fin_fun] at hVstar_codim
  have hVstar_codim' : N - finrank (ZMod 2) Vstar ≤ 2 * t₄ ^ 2 + t₄ := by
    have h1 : s₀ * (s₀ + 1) / 2 ≤ (2 * t₄) * (2 * t₄ + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hs₀_le (by omega))
    have h2 : (2 * t₄) * (2 * t₄ + 1) / 2 = 2 * t₄ ^ 2 + t₄ := by
      have : (2 * t₄) * (2 * t₄ + 1) = 2 * (2 * t₄ ^ 2 + t₄) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
    omega
  -- Step 4: Chronological basis `J` of `{((Bop κ).restrict Vstar).bilin}`.
  obtain ⟨J, hJ_li, hJ_span, hJ_card⟩ :=
    chronological_basis_subset (K := ZMod 2) (fun κ : Fin (2 * G₄.card) => ((Bop κ).restrict Vstar).bilin)
  choose lam hlam_supp hlam_eq using hJ_span
  -- Step 5: Affine-tail cuts `W₁ ≤ Vstar` (at most `2 * G₄.card ≤ 2 * t₄` cuts!).
  have hex_aff : ∀ κ : Fin (2 * G₄.card),
      ∃ (L : Vstar →ₗ[ZMod 2] ZMod 2) (c : ZMod 2),
        ∀ z : Vstar, opOf κ z.1 = L z + c + ∑ a ∈ J, lam κ a * opOf a z.1 := by
    intro κ
    let diff : Vstar → ZMod 2 := fun z => opOf κ z.1 + ∑ a ∈ J, lam κ a * opOf a z.1
    have hpf0 : ∀ x y : Vstar, polarForm diff x y = 0 := by
      intro x y
      have h1 : polarForm diff x y = polarForm (fun z : Vstar => opOf κ z.1) x y +
          ∑ a ∈ J, lam κ a * polarForm (fun z : Vstar => opOf a z.1) x y := by
        change polarForm ((fun z : Vstar => opOf κ z.1) +
          fun z : Vstar => ∑ a ∈ J, lam κ a * opOf a z.1) x y = _
        rw [polarForm_add_fn, polarForm_sum_fn]
        congr 1; refine Finset.sum_congr rfl fun a _ => polarForm_smul_fn _ _ _ _
      rw [h1]
      have hB : ∀ k : Fin (2 * G₄.card),
          polarForm (fun z : Vstar => opOf k z.1) x y = ((Bop k).restrict Vstar).bilin x y :=
        fun k => (hBopRaw k x.1 y.1).symm
      simp_rw [hB]
      have hlin := LinearMap.congr_fun (LinearMap.congr_fun (hlam_eq κ) x) y
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hlin
      rw [hlin, zmod2_add_self]
    obtain ⟨L, c, hLc⟩ := (polarForm_eq_zero_iff_affine diff).mp hpf0
    refine ⟨L, c, fun z => ?_⟩
    have hz := hLc z
    dsimp only [diff] at hz
    calc opOf κ z.1
        = (opOf κ z.1 + ∑ a ∈ J, lam κ a * opOf a z.1) + ∑ a ∈ J, lam κ a * opOf a z.1 := by
          rw [add_assoc, zmod2_add_self, add_zero]
      _ = L z + c + ∑ a ∈ J, lam κ a * opOf a z.1 := by rw [hz]
  choose Ltail ctail htail using hex_aff
  let K_V : Submodule (ZMod 2) Vstar := ⨅ κ : Fin (2 * G₄.card), LinearMap.ker (Ltail κ)
  have hKV_codim : finrank (ZMod 2) Vstar - finrank (ZMod 2) K_V ≤ 2 * G₄.card :=
    codim_iInf_ker_le Ltail
  let W₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := K_V.map Vstar.subtype
  have hW₁_le : W₁ ≤ Vstar := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hW₁_dim : finrank (ZMod 2) W₁ = finrank (ZMod 2) K_V := Submodule.finrank_map_subtype_eq Vstar K_V
  have hW₁_codim : N - finrank (ZMod 2) W₁ ≤ 2 * t₄ ^ 2 + 3 * t₄ := by
    have hV_le_N : finrank (ZMod 2) Vstar ≤ N := by
      have := Submodule.finrank_le Vstar; rwa [Module.finrank_fin_fun] at this
    have hW_le_V : finrank (ZMod 2) W₁ ≤ finrank (ZMod 2) Vstar := Submodule.finrank_mono hW₁_le
    omega
  have hop_W₁ : ∀ (κ : Fin (2 * G₄.card)) (x : W₁),
      opOf κ x.1 = ctail κ + ∑ a ∈ J, lam κ a * opOf a x.1 := by
    intro κ x
    rcases x.2 with ⟨z, hz, hzx⟩
    have hz' : z ∈ ⨅ m : Fin (2 * G₄.card), LinearMap.ker (Ltail m) := hz
    rw [Submodule.mem_iInf] at hz'
    have h := htail κ z
    rw [hz' κ, zero_add] at h
    rwa [← hzx]
  -- Step 6: Minimum rank `≥ 2|J| + 2` for the basis `{Bop a | a ∈ J}` on `Vstar`.
  let eJ : Fin J.card ≃ J := (finCongr (Fintype.card_coe J).symm).trans (Fintype.equivFin J).symm
  have hωJ_rk : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range
        (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vstar).bilin)) := by
    intro c hc
    have hmem : (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vstar).bilin) ∈
        Submodule.span (ZMod 2) (Set.range fun κ : Fin (2 * G₄.card) => ((Bop κ).restrict Vstar).bilin) :=
      Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(eJ idx).1, rfl⟩)
    have hne : (∑ idx : Fin J.card, c idx • ((Bop (eJ idx).1).restrict Vstar).bilin) ≠ 0 := by
      intro h0
      apply hc; funext idx
      have hli_c : ∑ a : J, c (eJ.symm a) • ((Bop a.1).restrict Vstar).bilin = 0 := by
        rw [← h0, ← Equiv.sum_comp eJ]
        refine Finset.sum_congr rfl fun i _ => by simp
      simpa using (Fintype.linearIndependent_iff.mp hJ_li) (fun a => c (eJ.symm a)) hli_c (eJ idx)
    have h := hVstar_min _ hmem hne
    rw [← hJ_card, mul_one] at h
    exact h
  -- Step 7: Chronological Elimination Lemma on `W₁`!
  let leftIdx : Fin G₄.card → Fin (2 * G₄.card) := fun p => ⟨2 * p.1, by have := p.isLt; omega⟩
  let rightIdx : Fin G₄.card → Fin (2 * G₄.card) := fun p => ⟨2 * p.1 + 1, by have := p.isLt; omega⟩
  have hop_left : ∀ p : Fin G₄.card, opOf (leftIdx p) = uOp (eG₄ p).1 (eG₄ p).isLt := fun p => by
    have h1 : (leftIdx p).1 % 2 = 0 := by dsimp only [leftIdx]; omega
    have h2 : gateOf (leftIdx p) = eG₄ p := by
      dsimp only [gateOf, leftIdx]; congr 1; exact Fin.ext (by dsimp only; omega)
    dsimp only [opOf]; split_ifs
    rw [h2]
  have hop_right : ∀ p : Fin G₄.card, opOf (rightIdx p) = vOp (eG₄ p).1 (eG₄ p).isLt := fun p => by
    have h1 : (rightIdx p).1 % 2 ≠ 0 := by dsimp only [rightIdx]; omega
    have h2 : gateOf (rightIdx p) = eG₄ p := by
      dsimp only [gateOf, rightIdx]; congr 1; exact Fin.ext (by dsimp only; omega)
    dsimp only [opOf]; split_ifs
    · contradiction
    · rw [h2]
  have hchron_elim : ∀ (idx : ℕ), idx ≤ N + m →
      ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        (∀ j : Fin (N + m), α j ≠ 0 → j.1 < idx) →
        IsDegLe 3 (fun z : Vstar => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j z.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          (∀ j : Fin (N + m), β j ≠ 0 → j.1 < idx ∧ IsDegLe 3 (P.wireZ2 j)) ∧
          ∀ x : W₁, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 =
            c' + ∑ j : Fin (N + m), β j * P.wireZ2 j x.1 := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx_le c₀ α hα_supp hdeg3
        let αGood : Fin (N + m) → ZMod 2 := fun j => if IsDegLe 3 (P.wireZ2 j) then α j else 0
        let αBadP : Fin G₄.card → ZMod 2 := fun p =>
          if N + (eG₄ p).1 < idx then α ⟨N + (eG₄ p).1, by omega⟩ else 0
        have hsplit_sum : ∀ x : Fin N → ZMod 2,
            c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x =
              (c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j x) +
              ∑ p : Fin G₄.card, αBadP p * (opOf (leftIdx p) x * opOf (rightIdx p) x) := by
          intro x
          have hbad_eq : (∑ p : Fin G₄.card, αBadP p * (opOf (leftIdx p) x * opOf (rightIdx p) x)) =
              ∑ j : Fin (N + m), (if ¬ IsDegLe 3 (P.wireZ2 j) then α j else 0) * P.wireZ2 j x := by
            have h1 : (∑ j : Fin (N + m), (if ¬ IsDegLe 3 (P.wireZ2 j) then α j else 0) * P.wireZ2 j x) =
                ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => ¬ IsDegLe 3 (P.wireZ2 j)),
                  α j * P.wireZ2 j x := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
            rw [h1]
            refine Finset.sum_bij (fun p _ => (⟨N + (eG₄ p).1, by omega⟩ : Fin (N + m))) ?_ ?_ ?_ ?_
            · intro p _
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (G₄.orderEmbOfFin_mem rfl p)).2⟩
            · intro p₁ _ p₂ _ hEq
              apply eG₄.injective
              exact Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega)
            · intro j hj
              have hjn : ¬ j.1 < N := fun h => by
                have hlin : P.wireZ2 j = coordLin ⟨j.1, h⟩ := funext fun y => mcProgram_input_wire_eq P ⟨j.1, h⟩ y
                exact (Finset.mem_filter.mp hj).2 (by rw [hlin]; exact isDegLe_linear 3 (by omega) _)
              let g : Fin m := ⟨j.1 - N, by omega⟩
              have hg_mem : g ∈ G₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ g, by
                have heq : (⟨N + g.1, by omega⟩ : Fin (N + m)) = j := Fin.ext (by dsimp only [g]; omega)
                rw [heq]; exact (Finset.mem_filter.mp hj).2⟩
              have hmem_range : g ∈ Set.range eG₄ := by rw [G₄.range_orderEmbOfFin rfl]; exact hg_mem
              obtain ⟨p, hp⟩ := hmem_range
              have hval : (eG₄ p).1 = j.1 - N := by rw [hp]
              exact ⟨p, Finset.mem_univ p, Fin.ext (by dsimp only; omega)⟩
            · intro p _
              rw [hop_left p, hop_right p, ← hgate (eG₄ p).1 (eG₄ p).isLt x]
              dsimp only [αBadP]
              by_cases hlt : N + (eG₄ p).1 < idx
              · simp [hlt]
              · have hα0 : α ⟨N + (eG₄ p).1, by omega⟩ = 0 := by
                  by_contra hne; exact hlt (hα_supp _ hne)
                simp [hα0]
          rw [hbad_eq, add_assoc, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [αGood]; split_ifs <;> simp
        have hbad_deg3 : IsDegLe 3 (fun z : Vstar =>
            ∑ p : Fin G₄.card, (αBadP p * opOf (leftIdx p) z.1) * opOf (rightIdx p) z.1) := by
          have hfn : (fun z : Vstar => ∑ p : Fin G₄.card, (αBadP p * opOf (leftIdx p) z.1) * opOf (rightIdx p) z.1) =
              (fun z : Vstar => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j z.1) +
              (fun z : Vstar => c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j z.1) := by
            funext z; simp only [Pi.add_apply]
            have hs := hsplit_sum z.1
            have hmul : ∀ p : Fin G₄.card,
                (αBadP p * opOf (leftIdx p) z.1) * opOf (rightIdx p) z.1 =
                  αBadP p * (opOf (leftIdx p) z.1 * opOf (rightIdx p) z.1) := fun _ => by ring
            simp_rw [hmul]
            rw [hs, add_comm (c₀ + ∑ j : Fin (N + m), αGood j * P.wireZ2 j z.1),
              add_assoc, zmod2_add_self, add_zero]
          rw [hfn]
          refine isDegLe_add hdeg3 (isDegLe_add (isDegLe_const 3 c₀) (isDegLe_sum Finset.univ _ fun j _ => ?_))
          dsimp only [αGood]
          split_ifs with h3
          · exact isDegLe_smul (α j) (isDegLe_comp_linear Vstar.subtype h3)
          · simpa using isDegLe_const 3 (0 : ZMod 2)
        obtain ⟨c_bad, eta, heta_supp, hbad_W₁⟩ :=
          deg4_bad_sum_eq_linear_on_W1 Vstar W₁ opOf hopOf_deg2 Bop hBopRaw J eJ hωJ_rk
            lam hlam_eq ctail hop_W₁ leftIdx rightIdx αBadP hbad_deg3
        have heta_lt : ∀ a ∈ J, eta a ≠ 0 → N + (gateOf a).1 < idx := by
          intro a haJ heta_ne
          obtain ⟨p, hp_ne, hlam_ne⟩ := heta_supp a haJ heta_ne
          have hp_lt : N + (eG₄ p).1 < idx := by
            by_contra hge; exact hp_ne (by dsimp only [αBadP]; simp [hge])
          rcases hlam_ne with hL | hR
          · have hle := hgateOf_mono (hlam_supp (leftIdx p) a hL).2
            have hgl : gateOf (leftIdx p) = eG₄ p := by
              dsimp only [gateOf, leftIdx]; congr 1; exact Fin.ext (by dsimp only; omega)
            rw [hgl] at hle; omega
          · have hle := hgateOf_mono (hlam_supp (rightIdx p) a hR).2
            have hgr : gateOf (rightIdx p) = eG₄ p := by
              dsimp only [gateOf, rightIdx]; congr 1; exact Fin.ext (by dsimp only; omega)
            rw [hgr] at hle; omega
        have helim_J : ∀ a : J, ∃ (ca : ZMod 2) (βa : Fin (N + m) → ZMod 2),
            (∀ j : Fin (N + m), βa j ≠ 0 → j.1 < idx ∧ IsDegLe 3 (P.wireZ2 j)) ∧
            ∀ x : W₁, eta a.1 * opOf a.1 x.1 = ca + ∑ j : Fin (N + m), βa j * P.wireZ2 j x.1 := by
          intro a
          by_cases heta0 : eta a.1 = 0
          · refine ⟨0, 0, fun _ h => absurd rfl h, fun _ => by simp [heta0]⟩
          · have hlt : N + (gateOf a.1).1 < idx := heta_lt a.1 a.2 heta0
            let g := gateOf a.1
            let La : MCAffine (N + g.1) :=
              if a.1.1 % 2 = 0 then L₁ g.1 g.isLt else L₂ g.1 g.isLt
            let αa : Fin (N + m) → ZMod 2 := fun j =>
              if h : j.1 < N + g.1 then boolToZ2 (La.mask ⟨j.1, h⟩) else 0
            have hop_eq : ∀ x : Fin N → ZMod 2,
                opOf a.1 x = boolToZ2 La.const + ∑ j : Fin (N + m), αa j * P.wireZ2 j x := by
              intro x
              have hsum_eq : ∑ j : Fin (N + m), αa j * P.wireZ2 j x =
                  ∑ j : Fin (N + g.1), boolToZ2 (La.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x := by
                calc ∑ j : Fin (N + m), αa j * P.wireZ2 j x
                    = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g.1),
                        αa j * P.wireZ2 j x := by
                      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                      simp [αa, hj]
                  _ = ∑ j : Fin (N + g.1), boolToZ2 (La.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x := by
                      refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
                      · intro _ _; exact Finset.mem_univ _
                      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                      · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                      · intro j hj; have hltj := (Finset.mem_filter.mp hj).2; simp [αa, hltj]
              rw [hsum_eq]
              dsimp only [opOf, La, uOp, vOp, g]
              split_ifs <;> rfl
            have hdeg3_a : IsDegLe 3 (fun z : Vstar =>
                boolToZ2 La.const + ∑ j : Fin (N + m), αa j * P.wireZ2 j z.1) := by
              have hfun : (fun z : Vstar => boolToZ2 La.const + ∑ j : Fin (N + m), αa j * P.wireZ2 j z.1) =
                  fun z : Vstar => opOf a.1 z.1 := funext fun z => (hop_eq z.1).symm
              rw [hfun]
              exact isDegLe_mono (by omega) (isDegLe_comp_linear Vstar.subtype (hopOf_deg2 a.1))
            have hsupp_a : ∀ j : Fin (N + m), αa j ≠ 0 → j.1 < N + g.1 := fun j hj => by
              by_contra hge; exact hj (by dsimp only [αa]; simp [hge])
            obtain ⟨ca', βa', hβa'_supp, hβa'_eq⟩ :=
              ih (N + g.1) hlt (by omega) (boolToZ2 La.const) αa hsupp_a hdeg3_a
            refine ⟨eta a.1 * ca', fun j => eta a.1 * βa' j, fun j hj => ?_, fun x => ?_⟩
            · have hne : βa' j ≠ 0 := fun h0 => hj (by dsimp only; rw [h0, mul_zero])
              have ⟨h1, h2⟩ := hβa'_supp j hne
              exact ⟨by omega, h2⟩
            · rw [hop_eq x.1, hβa'_eq x, mul_add, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        choose ca βa hβa_supp hβa_eq using helim_J
        refine ⟨c₀ + c_bad + ∑ a : J, ca a,
          fun j => αGood j + ∑ a : J, βa a j, ?_, fun x => ?_⟩
        · intro j hj
          by_cases h1 : αGood j ≠ 0
          · dsimp only [αGood] at h1
            split_ifs at h1 with h3
            · exact ⟨hα_supp j h1, h3⟩
            · exact absurd rfl h1
          · push Not at h1
            have hex : ∃ a : J, βa a j ≠ 0 := by
              by_contra hall; push Not at hall
              apply hj; dsimp only; rw [h1, zero_add]; exact Finset.sum_eq_zero fun a _ => hall a
            obtain ⟨a, ha⟩ := hex
            exact hβa_supp a j ha
        · rw [hsplit_sum x.1, hbad_W₁ x]
          have hsum_J : ∑ a ∈ J, eta a * opOf a x.1 =
              (∑ a : J, ca a) + ∑ j : Fin (N + m), (∑ a : J, βa a j) * P.wireZ2 j x.1 := by
            rw [← Finset.sum_coe_sort J]
            simp_rw [hβa_eq _ x, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
          rw [hsum_J]
          simp_rw [add_mul, Finset.sum_add_distrib]
          ring
  -- Step 8: Build the pure degree-3 program `P'` on `W₁` via `build_deg3_program_from_elim`.
  obtain ⟨P', hP'_deg3, hP'_dim, hP'_elim⟩ :=
    build_deg3_program_from_elim P L₁ L₂ hgate hdeg3_ops Vstar W₁ hchron_elim
  exact ⟨W₁, P', hW₁_codim, hP'_deg3, hP'_dim, hP'_elim⟩

private lemma track35_unstructured_deg4_mm_peeling_of_le {n t₄ h : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄)
    (hh : degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄ ≤ h) :
    f2MMTensorRank (n - Nat.sqrt h) ≤ 3150 * C.mcSize := by
  let N := n * n + n * n
  obtain ⟨W₁, P', hW₁_codim, hP'_deg3, hP'_dim, helim⟩ :=
    unstructured_deg4_collapse_to_deg3_subspace C.program h22 hcnt
  obtain ⟨W₂, hW₂_le, hW₂_codim, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling P' (degQuotDimOn P' 2 W₁) W₁ rfl hP'_deg3
  have hW₂_tot_codim : N - finrank (ZMod 2) W₂ ≤ h := by
    have h1 : finrank (ZMod 2) W₁ ≤ N := by
      have := Submodule.finrank_le W₁; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₂ ≤ finrank (ZMod 2) W₁ := Submodule.finrank_mono hW₂_le
    omega
  refine separable_polarForm_outputs_on_subspace_tensor_rank_le W₂ hW₂_tot_codim G H ?_
  intro i j
  -- Every output `(A * B) i j` is a global quadratic (`IsDegLe 2`, hence `IsDegLe 3`).
  have hout_eq : ∀ x : Fin N → ZMod 2,
      (((packMatPair n).symm x).1 * ((packMatPair n).symm x).2) i j =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (N + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm x).1 ((packMatPair n).symm x).2 i j
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [← h1]
    have h2 := congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j)
    rw [← h2]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
    rfl
  have hout_deg3 : IsDegLe 3 (fun x : Fin N → ZMod 2 =>
      boolToZ2 (C.outputs (matIdx i j)).const +
        ∑ w : Fin (N + C.mcSize),
          boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x) := by
    have hfn : (fun x : Fin N → ZMod 2 => boolToZ2 (C.outputs (matIdx i j)).const +
        ∑ w : Fin (N + C.mcSize),
          boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x) =
        fun x : Fin N → ZMod 2 => ∑ k : Fin n,
          (((packMatPair n).symm x).1 i k) * (((packMatPair n).symm x).2 k j) :=
      funext fun x => by rw [← hout_eq x, Matrix.mul_apply]
    rw [hfn]
    refine isDegLe_mono (by omega : 2 ≤ 3) (isDegLe_sum Finset.univ _ fun k _ => ?_)
    let LA : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ((packMatPair n).symm x).1 i k
        map_add' := fun x₁ x₂ => by rw [map_add]; rfl
        map_smul' := fun c x => by rw [map_smul]; rfl }
    let LB : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ((packMatPair n).symm x).2 k j
        map_add' := fun x₁ x₂ => by rw [map_add]; rfl
        map_smul' := fun c x => by rw [map_smul]; rfl }
    exact isDegLe_mul (isDegLe_linear 1 (le_refl 1) LA) (isDegLe_linear 1 (le_refl 1) LB)
  obtain ⟨c', β, hβ_W₁⟩ := helim _ _ hout_deg3
  choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w : Fin (N + C.mcSize), β w * wcoeff w r, fun x y => ?_⟩
  have hfun_W₂ : (fun z : W₂ => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) =
      (fun _ : W₂ => c') + (fun z : W₂ => ∑ w : Fin (N + C.mcSize), β w * P'.wireZ2 w z.1) := by
    funext z
    rw [hout_eq z.1]
    exact hβ_W₁ ⟨z.1, hW₂_le z.2⟩
  rw [hfun_W₂, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w : Fin (N + C.mcSize), polarForm (fun z : W₂ => β w * P'.wireZ2 w z.1) x y
      = ∑ w : Fin (N + C.mcSize), β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) := by
        refine Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = ∑ r : Fin (3150 * C.mcSize), (∑ w : Fin (N + C.mcSize), β w * wcoeff w r) * (G r x * H r y) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm

/-- **`[HEADLINE BREAKTHROUGH (B2.4 — IMPROVED UPPER BOUND, GATE-COUNT VARIANT)]`:**
For EVERY `n, t₄ : ℕ` and EVERY `MCCircuit` `C` computing `f2MM n` satisfying
`IsDeg3OrUnstructured22Program C.program` and `deg4GateCount C.program ≤ t₄` (ZERO symplectic-rank cap!):
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C) + 2 t_4^2 + 3 t_4}\rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C). $$
Note `2 t₄² + 3 t₄` is an improved upper bound over `4 t₄² + 2 t₄` (not a proved optimal codimension;
e.g. at `t₄ = 1`, `0` cuts suffice vs `5`), and `d₂ = degQuotDim C.program 2` counts all wires mod `deg ≤ 2`. -/
theorem track35_unstructured_deg4_mm_peeling_tight {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄)) ≤
      3150 * C.mcSize :=
  track35_unstructured_deg4_mm_peeling_of_le C hcomp h22 hcnt (le_refl _)

/-- **`[HEADLINE COROLLARY (B2.4 — BLUEPRINT B EXACT FORMULA)]`:**
Because `2 * t₄ ^ 2 + 3 * t₄ ≤ 4 * t₄ ^ 2 + 2 * t₄` holds for EVERY `t₄ : ℕ`, we immediately
obtain Blueprint B's exact `4 * t₄² + 2 * t₄` bound as well! -/
theorem track35_unstructured_deg4_mm_peeling {n t₄ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + 4 * t₄ ^ 2 + 2 * t₄)) ≤
      3150 * C.mcSize :=
  track35_unstructured_deg4_mm_peeling_of_le C hcomp h22 hcnt (by
    rcases t₄ with _ | t
    · simp
    · nlinarith)

/-- **`[LINEAR-SCALE COROLLARY — EXACT SUFFICIENT CONDITION d₂ + 2 t₄² + 3 t₄ ≤ (1 - ε) n²]`:**
For ANY `num < den`, whenever `den * (d₂ + 2 * t₄² + 3 * t₄) ≤ num * n²` (where `d₂ = degQuotDim C.program 2`
counts all wires mod `deg ≤ 2`, including quartic classes), we obtain an unconditional linear-scale extraction
`c ≥ ((den - num) * n) / (2 * den)` with `f2MMTensorRank c ≤ 3150 * C.mcSize`! -/
theorem track35_unstructured_deg4_mm_linear_scale {n t₄ num den : ℕ}
    (hnum : num < den)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (h22 : IsDeg3OrUnstructured22Program C.program)
    (hcnt : deg4GateCount C.program ≤ t₄)
    (hbound : den * (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄) ≤ num * (n * n)) :
    ((den - num) * n) / (2 * den) ≤
      n - Nat.sqrt (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄) ∧
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄)) ≤
      3150 * C.mcSize :=
  ⟨sub_sqrt_ge_half_gap (by omega) hnum hbound,
   track35_unstructured_deg4_mm_peeling_tight C hcomp h22 hcnt⟩

end UnstructuredDeg4MM

/-! ## Section 4: Degree-4 Gate Anatomy, 4-Term Fourier Identity, & Exact `4r² + 8r + 2` `polarForm` Wall (`B2.1`) -/

section Degree4GateAnatomy

/-! ### 4.1 Exact 4-Term Fourier Identity for `(-1)^{q₁ · q₂}` -/

/-- Exact integer 4-term Fourier identity for a product of two bits over `𝔽₂`:
`2 · (-1)^{a · b} = 1 + (-1)^a + (-1)^b - (-1)^{a + b}`. -/
lemma fourier_quad_prod_four_term_int (a b : ZMod 2) :
    2 * z2Sign (a * b) = 1 + z2Sign a + z2Sign b - z2Sign (a + b) := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Exact 4-term Fourier identity over ANY field `F` of characteristic `≠ 2` (covers `ℚ`, `ℝ`, `ℂ`):
`(-1)^{a · b} = ½ (1 + (-1)^a + (-1)^b - (-1)^{a + b})`. -/
theorem fourier_quad_prod_four_term_field {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (a b : ZMod 2) :
    (if a * b = 0 then (1 : F) else -1) =
      (1 / 2 : F) * (1 + (if a = 0 then (1 : F) else -1) +
        (if b = 0 then (1 : F) else -1) - (if a + b = 0 then (1 : F) else -1)) := by
  fin_cases a <;> fin_cases b
  · change (1 : F) = (1 / 2 : F) * (1 + 1 + 1 - 1); field_simp [h2]; ring
  · change (1 : F) = (1 / 2 : F) * (1 + 1 + -1 - -1); field_simp [h2]; ring
  · change (1 : F) = (1 / 2 : F) * (1 + -1 + 1 - -1); field_simp [h2]; ring
  · change (-1 : F) = (1 / 2 : F) * (1 + -1 + -1 - 1); field_simp [h2]; ring

/-- Exact 4-term Walsh correlation sum identity against ANY Boolean test function `h : E → 𝔽₂`:
`2 · ∑_x (-1)^{q₁(x) q₂(x) + h(x)} = ∑_x (-1)^{h(x)} + ∑_x (-1)^{q₁(x)+h(x)} + ∑_x (-1)^{q₂(x)+h(x)} - ∑_x (-1)^{q₁(x)+q₂(x)+h(x)}`. -/
theorem walsh_quad_prod_four_term_sum {E : Type*} [Fintype E] (q₁ q₂ h : E → ZMod 2) :
    2 * (∑ x : E, z2Sign (q₁ x * q₂ x + h x)) =
      (∑ x : E, z2Sign (h x)) + (∑ x : E, z2Sign (q₁ x + h x)) +
      (∑ x : E, z2Sign (q₂ x + h x)) - (∑ x : E, z2Sign (q₁ x + q₂ x + h x)) := by
  rw [Finset.mul_sum]
  calc ∑ x : E, 2 * z2Sign (q₁ x * q₂ x + h x)
      = ∑ x : E, (z2Sign (h x) + z2Sign (q₁ x + h x) + z2Sign (q₂ x + h x) -
          z2Sign (q₁ x + q₂ x + h x)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 := fourier_quad_prod_four_term_int (q₁ x) (q₂ x)
        simp only [z2Sign_add]
        calc 2 * (z2Sign (q₁ x * q₂ x) * z2Sign (h x))
            = (2 * z2Sign (q₁ x * q₂ x)) * z2Sign (h x) := by ring
          _ = (1 + z2Sign (q₁ x) + z2Sign (q₂ x) - z2Sign (q₁ x) * z2Sign (q₂ x)) * z2Sign (h x) := by
              rw [h1, z2Sign_add]
          _ = z2Sign (h x) + z2Sign (q₁ x) * z2Sign (h x) + z2Sign (q₂ x) * z2Sign (h x) -
              z2Sign (q₁ x) * z2Sign (q₂ x) * z2Sign (h x) := by ring
    _ = (∑ x : E, z2Sign (h x)) + (∑ x : E, z2Sign (q₁ x + h x)) +
        (∑ x : E, z2Sign (q₂ x + h x)) - (∑ x : E, z2Sign (q₁ x + q₂ x + h x)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-! ### 4.2 Exact Weight & Bias of `disjointBentQuartic r` (`4r` Variables) -/

/-- Exact Walsh sum of the bent symplectic quadratic: `walshZ2 (sympQuad r) = 2 ^ r`. -/
lemma walshZ2_sympQuad (r : ℕ) : walshZ2 (sympQuad r) = (2 : ℤ) ^ r := by
  induction r with
  | zero =>
      unfold walshZ2 sympQuad
      have h0 : ∀ u : Fin (2 * 0) → ZMod 2,
          z2Sign (∑ i : Fin 0, u ⟨2 * i.1, by omega⟩ * u ⟨2 * i.1 + 1, by omega⟩) = 1 :=
        fun _ => rfl
      simp_rw [h0]
      rw [Finset.sum_const, Finset.card_univ, card_fin_fun_zmod2]
      rfl
  | succ r ih =>
      let e : (Fin (2 * (r + 1)) → ZMod 2) ≃ (Fin (2 * r) → ZMod 2) × (ZMod 2 × ZMod 2) :=
        { toFun := fun u =>
            (fun j => u ⟨j.1, by have := j.isLt; omega⟩, (u ⟨2 * r, by omega⟩, u ⟨2 * r + 1, by omega⟩))
          invFun := fun p j =>
            if h : j.1 < 2 * r then p.1 ⟨j.1, h⟩
            else if j.1 = 2 * r then p.2.1 else p.2.2
          left_inv := fun u => by
            funext j; dsimp only
            split_ifs with h1 h2
            · rfl
            · congr 1; exact Fin.ext h2.symm
            · congr 1; exact Fin.ext (by dsimp only; have := j.isLt; omega)
          right_inv := fun ⟨v, a, b⟩ => by
            apply Prod.ext
            · funext j; simp [j.isLt]
            · apply Prod.ext
              · simp
              · simp }
      have hsplit : ∀ u : Fin (2 * (r + 1)) → ZMod 2,
          sympQuad (r + 1) u = sympQuad r (e u).1 + (e u).2.1 * (e u).2.2 := fun u => by
        unfold sympQuad
        rw [Fin.sum_univ_castSucc]
        rfl
      unfold walshZ2
      simp_rw [hsplit, z2Sign_add]
      rw [Equiv.sum_comp e (fun p => z2Sign (sympQuad r p.1) * z2Sign (p.2.1 * p.2.2)),
        Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have hpair : ∑ p : ZMod 2 × ZMod 2, z2Sign (p.1 * p.2) = 2 := by decide
      simp_rw [hpair, ← Finset.sum_mul]
      change walshZ2 (sympQuad r) * 2 = (2 : ℤ) ^ (r + 1)
      rw [ih, pow_succ]

/-- Exact Hamming weight of `sympQuad r`: `2 * wtZ2 (sympQuad r) + 2 ^ r = 2 ^ (2 * r)`. -/
theorem sympQuad_wt_exact (r : ℕ) :
    2 * wtZ2 (sympQuad r) + 2 ^ r = 2 ^ (2 * r) := by
  have h1 := walshZ2_eq_card_sub_two_wt (sympQuad r)
  rw [walshZ2_sympQuad, card_fin_fun_zmod2] at h1
  have hz : ((2 * wtZ2 (sympQuad r) + 2 ^ r : ℕ) : ℤ) = ((2 ^ (2 * r) : ℕ) : ℤ) := by
    push_cast at h1 ⊢; linarith
  exact Int.ofNat.inj hz

/-- Split equivalence `(Fin (4 * r) → ZMod 2) ≃ (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2)`. -/
def split4rEquiv (r : ℕ) :
    (Fin (4 * r) → ZMod 2) ≃ (Fin (2 * r) → ZMod 2) × (Fin (2 * r) → ZMod 2) where
  toFun x := (fun j => x ⟨j.1, by have := j.isLt; omega⟩, fun k => x ⟨2 * r + k.1, by have := k.isLt; omega⟩)
  invFun p j := if h : j.1 < 2 * r then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - 2 * r, by have := j.isLt; omega⟩
  left_inv x := by
    funext j; dsimp only
    split_ifs with h
    · rfl
    · congr 1; exact Fin.ext (by dsimp only; have := j.isLt; omega)
  right_inv p := by
    apply Prod.ext
    · funext j; simp [j.isLt]
    · funext k
      have hnot : ¬ 2 * r + k.1 < 2 * r := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))

lemma disjointBentQuartic_eq_prod (r : ℕ) (x : Fin (4 * r) → ZMod 2) :
    disjointBentQuartic r x = sympQuad r (split4rEquiv r x).1 * sympQuad r (split4rEquiv r x).2 := by
  unfold disjointBentQuartic sympQuad split4rEquiv; rfl

/-- Exact Hamming weight of `disjointBentQuartic r`: `wt(q₁ q₂) = wt(q₁) · wt(q₂)`. -/
theorem disjointBentQuartic_wt_eq_sq (r : ℕ) :
    wtZ2 (disjointBentQuartic r) = wtZ2 (sympQuad r) * wtZ2 (sympQuad r) := by
  unfold wtZ2
  have hcard : (Finset.univ.filter fun x : Fin (4 * r) → ZMod 2 => disjointBentQuartic r x = 1).card =
      ((Finset.univ.filter fun u : Fin (2 * r) → ZMod 2 => sympQuad r u = 1) ×ˢ
       (Finset.univ.filter fun v : Fin (2 * r) → ZMod 2 => sympQuad r v = 1)).card := by
    refine Finset.card_bij (fun x _ => split4rEquiv r x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, disjointBentQuartic_eq_prod] at hx
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_eq_zero_or_one (sympQuad r (split4rEquiv r x).1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (sympQuad r (split4rEquiv r x).2) with h2 | h2
      · rw [h1, h2] at hx; exact absurd hx (by decide)
      · rw [h1, h2] at hx; exact absurd hx (by decide)
      · rw [h1, h2] at hx; exact absurd hx (by decide)
      · exact ⟨h1, h2⟩
    · intro x₁ _ x₂ _ h; exact (split4rEquiv r).injective h
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(split4rEquiv r).symm p, ?_, (split4rEquiv r).apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, disjointBentQuartic_eq_prod,
        Equiv.apply_symm_apply, hp.1, hp.2, mul_one]
  rw [hcard, Finset.card_product]

/-- Exact closed-form Hamming weight: `4 * wt(disjointBentQuartic r) = (2^(2r) - 2^r)^2`. -/
theorem disjointBentQuartic_wt_exact (r : ℕ) :
    4 * wtZ2 (disjointBentQuartic r) = (2 ^ (2 * r) - 2 ^ r) ^ 2 := by
  have h1 := sympQuad_wt_exact r
  rw [disjointBentQuartic_wt_eq_sq]
  have hsub : 2 ^ (2 * r) - 2 ^ r = 2 * wtZ2 (sympQuad r) := by omega
  rw [hsub]; ring

/-- Falsification of naive `RM(4)` quarter-weight dichotomy: for ALL `r ≥ 1`,
`4 * wt(disjointBentQuartic r) < 2^(4r)` (strictly below quarter weight!). -/
theorem disjointBentQuartic_strict_quarter_weight (r : ℕ) (hr : 1 ≤ r) :
    4 * wtZ2 (disjointBentQuartic r) < 2 ^ (4 * r) := by
  rw [disjointBentQuartic_wt_exact]
  have hlt : 2 ^ (2 * r) - 2 ^ r < 2 ^ (2 * r) := by
    have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
    have hle : 2 ^ r ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsq : (2 ^ (2 * r) - 2 ^ r) ^ 2 < (2 ^ (2 * r)) ^ 2 :=
    Nat.pow_lt_pow_left hlt (by omega)
  have h4r : (2 ^ (2 * r)) ^ 2 = 2 ^ (4 * r) := by
    rw [← pow_mul]; congr 1; ring
  omega

/-- Exact integer bias identity sealing why naive rank-vs-bias fails (`bias > 1/2`):
`2 · walshZ2(disjointBentQuartic r) = 2^(4r) + 2 · 2^(3r) - 2^(2r) > 2^(4r)`. -/
theorem disjointBentQuartic_bias_exact_int (r : ℕ) (hr : 1 ≤ r) :
    2 * walshZ2 (disjointBentQuartic r) = (2 : ℤ) ^ (4 * r) + 2 * (2 : ℤ) ^ (3 * r) - (2 : ℤ) ^ (2 * r) ∧
    (2 : ℤ) ^ (4 * r) < 2 * walshZ2 (disjointBentQuartic r) := by
  have hw := walshZ2_eq_card_sub_two_wt (disjointBentQuartic r)
  rw [card_fin_fun_zmod2] at hw
  have hw_z : walshZ2 (disjointBentQuartic r) = (2 : ℤ) ^ (4 * r) - 2 * (wtZ2 (disjointBentQuartic r) : ℤ) := by
    simpa using hw
  have hwt := disjointBentQuartic_wt_exact r
  have hle : 2 ^ r ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
  have hwt_z : (4 : ℤ) * (wtZ2 (disjointBentQuartic r) : ℤ) =
      ((2 : ℤ) ^ (2 * r) - (2 : ℤ) ^ r) ^ 2 := by
    have := congrArg (Nat.cast (R := ℤ)) hwt
    push_cast [Nat.cast_sub hle] at this
    exact this
  have hpow4 : ((2 : ℤ) ^ (2 * r)) ^ 2 = (2 : ℤ) ^ (4 * r) := by
    rw [← pow_mul]; congr 1; ring
  have hpow3 : (2 : ℤ) ^ (2 * r) * (2 : ℤ) ^ r = (2 : ℤ) ^ (3 * r) := by
    rw [← pow_add]; congr 1; ring
  have hpow2 : ((2 : ℤ) ^ r) ^ 2 = (2 : ℤ) ^ (2 * r) := by
    rw [← pow_mul]; congr 1; ring
  have heq : 2 * walshZ2 (disjointBentQuartic r) =
      (2 : ℤ) ^ (4 * r) + 2 * (2 : ℤ) ^ (3 * r) - (2 : ℤ) ^ (2 * r) := by
    calc 2 * walshZ2 (disjointBentQuartic r)
        = 2 * (2 : ℤ) ^ (4 * r) - 4 * (wtZ2 (disjointBentQuartic r) : ℤ) := by linarith [hw_z]
      _ = 2 * (2 : ℤ) ^ (4 * r) - ((2 : ℤ) ^ (2 * r) - (2 : ℤ) ^ r) ^ 2 := by rw [hwt_z]
      _ = 2 * (2 : ℤ) ^ (4 * r) - (((2 : ℤ) ^ (2 * r)) ^ 2 - 2 * ((2 : ℤ) ^ (2 * r) * (2 : ℤ) ^ r) + ((2 : ℤ) ^ r) ^ 2) := by ring
      _ = (2 : ℤ) ^ (4 * r) + 2 * (2 : ℤ) ^ (3 * r) - (2 : ℤ) ^ (2 * r) := by
          rw [hpow4, hpow3, hpow2]; ring
  refine ⟨heq, ?_⟩
  have hlt : (2 : ℤ) ^ (2 * r) < (2 : ℤ) ^ (3 * r) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (3 * r) := by positivity
  linarith

/-! ### 4.3 Exact `4r² + 8r + 2` Separable `𝔽₂`-Rank of `polarForm (disjointBentQuartic r)` -/

/-- General exact separable-rank lower bound: if `P(x, y) = ∑_{t : Fin R} G t x * H t y`
where BOTH `{G t}` and `{H t}` are linearly independent over `𝔽₂`, then ANY separable
decomposition of `P` requires at least `R` terms! -/
theorem separable_rank_ge_of_linearIndependent {E : Type*} [Fintype E] {R R' : ℕ}
    {P : E → E → ZMod 2} (G H : Fin R → E → ZMod 2)
    (hP : ∀ x y, P x y = ∑ t : Fin R, G t x * H t y)
    (hG : LinearIndependent (ZMod 2) G)
    (hH : LinearIndependent (ZMod 2) H)
    (hR' : HasSeparableF2RankLe P R') :
    R ≤ R' := by
  classical
  obtain ⟨A, B, hAB⟩ := hR'
  -- Build evaluation functionals `β t : (E → ZMod 2) →ₗ ZMod 2` sending `μ ↦ ∑ y, μ y * H t y`.
  let β : Fin R → ((E → ZMod 2) →ₗ[ZMod 2] ZMod 2) := fun t =>
    { toFun := fun μ => ∑ y : E, μ y * H t y
      map_add' := fun μ₁ μ₂ => by simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c μ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring }
  have hβ_li : LinearIndependent (ZMod 2) β := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hH0 : ∑ t : Fin R, c t • H t = 0 := by
      funext y
      have h := LinearMap.congr_fun hc (Pi.single y 1)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h
      have hsing : ∀ t : Fin R, β t (Pi.single y 1) = H t y := fun t => by
        change ∑ z : E, (Pi.single y (1 : ZMod 2) : E → ZMod 2) z * H t z = H t y
        rw [Finset.sum_eq_single y]
        · simp
        · intro z _ hzy; simp [Pi.single_eq_of_ne hzy]
        · intro hm; exact absurd (Finset.mem_univ y) hm
      simp_rw [hsing] at h
      simpa [Finset.sum_apply] using h
    exact (Fintype.linearIndependent_iff.mp hH) c hH0
  -- Every `G t₀` lies in `V_A := span (range A)` by contracting `P` with the dual vector `μ` to `β t₀`.
  let VA : Submodule (ZMod 2) (E → ZMod 2) := Submodule.span (ZMod 2) (Set.range A)
  have hG_mem : ∀ t₀ : Fin R, G t₀ ∈ VA := by
    intro t₀
    obtain ⟨μ, hμ1, hμ0⟩ := exists_dual_vector_of_linearIndependent β hβ_li t₀
    dsimp only [VA]
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun s => ∑ y : E, μ y * B s y, funext fun x => ?_⟩
    have hsum_eq : ∑ y : E, μ y * P x y = ∑ y : E, μ y * ∑ s : Fin R', A s x * B s y :=
      Finset.sum_congr rfl fun y _ => by rw [hAB x y]
    have hLHS : ∑ y : E, μ y * P x y = G t₀ x := by
      calc ∑ y : E, μ y * P x y
          = ∑ y : E, μ y * ∑ t : Fin R, G t x * H t y :=
            Finset.sum_congr rfl fun y _ => by rw [hP x y]
        _ = ∑ t : Fin R, G t x * β t μ := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            change ∑ y : E, μ y * (G t x * H t y) = G t x * ∑ y : E, μ y * H t y
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
        _ = G t₀ x := by
            rw [Finset.sum_eq_single t₀]
            · rw [hμ1, mul_one]
            · intro t _ htt; rw [hμ0 t htt, mul_zero]
            · intro hm; exact absurd (Finset.mem_univ t₀) hm
    have hRHS : ∑ y : E, μ y * ∑ s : Fin R', A s x * B s y =
        (∑ s : Fin R', (∑ y : E, μ y * B s y) • A s) x := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by ring
    exact (hRHS.symm.trans (hsum_eq.symm.trans hLHS))
  -- Compare dimensions: `R ≤ finrank (span (range G)) ≤ finrank VA ≤ R'`.
  let VG : Submodule (ZMod 2) (E → ZMod 2) := Submodule.span (ZMod 2) (Set.range G)
  have hVG_le : VG ≤ VA := Submodule.span_le.mpr (by rintro _ ⟨t, rfl⟩; exact hG_mem t)
  have hVG_dim : finrank (ZMod 2) VG = R := by
    let ψG : (Fin R → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
      { toFun := fun c => ∑ t : Fin R, c t • G t
        map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun k _ => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hrg : LinearMap.range ψG = VG := by
      ext f; simp only [LinearMap.mem_range, VG, Submodule.mem_span_range_iff_exists_fun]; rfl
    have hker : LinearMap.ker ψG = ⊥ := by
      rw [eq_bot_iff]; intro c hc
      rw [Submodule.mem_bot]
      exact funext ((Fintype.linearIndependent_iff.mp hG) c hc)
    have hrn := LinearMap.finrank_range_add_finrank_ker ψG
    rw [hrg, hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
    exact hrn
  have hVA_dim : finrank (ZMod 2) VA ≤ R' := by
    let ψA : (Fin R' → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
      { toFun := fun c => ∑ s : Fin R', c s • A s
        map_add' := fun _ _ => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun k _ => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hrg : LinearMap.range ψA = VA := by
      ext f; simp only [LinearMap.mem_range, VA, Submodule.mem_span_range_iff_exists_fun]; rfl
    have hrn := LinearMap.finrank_range_add_finrank_ker ψA
    rw [hrg, Module.finrank_fin_fun] at hrn
    omega
  have hmono := Submodule.finrank_mono hVG_le
  omega

/-- Symplectic partner involution on `Fin (2 * r)`: swaps `2i ↔ 2i + 1`. -/
def sympFlip (r : ℕ) (j : Fin (2 * r)) : Fin (2 * r) :=
  if h : j.1 % 2 = 0 then ⟨j.1 + 1, by have := j.isLt; omega⟩ else ⟨j.1 - 1, by have := j.isLt; omega⟩

lemma sympFlip_invol (r : ℕ) (j : Fin (2 * r)) : sympFlip r (sympFlip r j) = j := by
  unfold sympFlip
  split_ifs with h1 h2 h3
  · dsimp only at h2; omega
  · exact Fin.ext (by dsimp only; omega)
  · exact Fin.ext (by dsimp only; omega)
  · dsimp only at h3; omega

lemma sympFlip_even (r : ℕ) (i : Fin r) :
    sympFlip r ⟨2 * i.1, by omega⟩ = ⟨2 * i.1 + 1, by omega⟩ := by
  unfold sympFlip; apply Fin.ext; dsimp only; split_ifs with h
  · rfl
  · omega

lemma sympFlip_odd (r : ℕ) (i : Fin r) :
    sympFlip r ⟨2 * i.1 + 1, by omega⟩ = ⟨2 * i.1, by omega⟩ := by
  unfold sympFlip; apply Fin.ext; dsimp only; split_ifs with h
  · omega
  · dsimp only; omega

/-- Exact `polarForm` expansion of `sympQuad r`:
`polarForm (sympQuad r) u v = ∑ j : Fin (2 * r), u j * v (sympFlip r j)`. -/
lemma polarForm_sympQuad_eq_sum (r : ℕ) (u v : Fin (2 * r) → ZMod 2) :
    polarForm (sympQuad r) u v = ∑ j : Fin (2 * r), u j * v (sympFlip r j) := by
  have h0 : sympQuad r 0 = 0 := Finset.sum_eq_zero fun _ _ => by simp
  have hpf : polarForm (sympQuad r) u v =
      ∑ i : Fin r, (u ⟨2 * i.1, by omega⟩ * v ⟨2 * i.1 + 1, by omega⟩ +
        u ⟨2 * i.1 + 1, by omega⟩ * v ⟨2 * i.1, by omega⟩) := by
    unfold polarForm
    rw [h0, add_zero]
    unfold sympQuad
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    set a := u ⟨2 * i.1, by omega⟩
    set b := u ⟨2 * i.1 + 1, by omega⟩
    set c := v ⟨2 * i.1, by omega⟩
    set d := v ⟨2 * i.1 + 1, by omega⟩
    calc (a + c) * (b + d) + a * b + c * d
        = (a * b + a * b) + (c * d + c * d) + (a * d + b * c) := by ring
      _ = a * d + b * c := by rw [zmod2_add_self, zmod2_add_self, add_zero, zero_add]
  rw [hpf]
  -- Pair `j = 2i` and `j = 2i + 1` in `∑ j : Fin (2 * r)`.
  let e2 : Fin r × Fin 2 ≃ Fin (2 * r) :=
    { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun j => (⟨j.1 / 2, by have := j.isLt; omega⟩, ⟨j.1 % 2, Nat.mod_lt _ (by omega)⟩)
      left_inv := fun ⟨i, b⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> have := b.isLt <;> omega
      right_inv := fun j => Fin.ext (by dsimp only; omega) }
  rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  have he0 : e2 (i, 0) = ⟨2 * i.1, by omega⟩ := Fin.ext (by change 2 * i.1 + 0 = 2 * i.1; omega)
  have he1 : e2 (i, 1) = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext (by change 2 * i.1 + 1 = 2 * i.1 + 1; rfl)
  rw [he0, he1, sympFlip_even, sympFlip_odd]

/-- The 7-block index type for the exact `4r² + 8r + 2` separable decomposition of
`polarForm (disjointBentQuartic r)`. -/
abbrev QuarticPolarIdx (r : ℕ) : Type :=
  Unit ⊕ Unit ⊕ Fin (2 * r) ⊕ Fin (2 * r) ⊕ Fin (2 * r) ⊕ Fin (2 * r) ⊕ (Fin (2 * r) × Fin (2 * r))

lemma card_quarticPolarIdx (r : ℕ) :
    Fintype.card (QuarticPolarIdx r) = 4 * r ^ 2 + 8 * r + 2 := by
  unfold QuarticPolarIdx
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Left separable factors `G_t(x₁, x₂)` of `polarForm (disjointBentQuartic r)`. -/
def quarticPolarG (r : ℕ) : QuarticPolarIdx r → (Fin (4 * r) → ZMod 2) → ZMod 2
  | Sum.inl (), x => sympQuad r (split4rEquiv r x).1
  | Sum.inr (Sum.inl ()), x => sympQuad r (split4rEquiv r x).2
  | Sum.inr (Sum.inr (Sum.inl k)), x => sympQuad r (split4rEquiv r x).1 * (split4rEquiv r x).2 k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))), x => sympQuad r (split4rEquiv r x).2 * (split4rEquiv r x).1 j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))), x => (split4rEquiv r x).1 j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))), x => (split4rEquiv r x).2 k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k)))))), x =>
      (split4rEquiv r x).1 j * (split4rEquiv r x).2 k

/-- Right separable factors `H_t(y₁, y₂)` of `polarForm (disjointBentQuartic r)`. -/
def quarticPolarH (r : ℕ) : QuarticPolarIdx r → (Fin (4 * r) → ZMod 2) → ZMod 2
  | Sum.inl (), y => sympQuad r (split4rEquiv r y).2
  | Sum.inr (Sum.inl ()), y => sympQuad r (split4rEquiv r y).1
  | Sum.inr (Sum.inr (Sum.inl k)), y => (split4rEquiv r y).2 (sympFlip r k)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))), y => (split4rEquiv r y).1 (sympFlip r j)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))), y =>
      sympQuad r (split4rEquiv r y).2 * (split4rEquiv r y).1 (sympFlip r j)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))), y =>
      sympQuad r (split4rEquiv r y).1 * (split4rEquiv r y).2 (sympFlip r k)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k)))))), y =>
      (split4rEquiv r y).1 (sympFlip r j) * (split4rEquiv r y).2 (sympFlip r k)

/-- Exact 7-block expansion identity for `polarForm (disjointBentQuartic r)`. -/
lemma polarForm_disjointBentQuartic_eq_sum (r : ℕ) (x y : Fin (4 * r) → ZMod 2) :
    polarForm (disjointBentQuartic r) x y =
      ∑ t : QuarticPolarIdx r, quarticPolarG r t x * quarticPolarH r t y := by
  let x1 := (split4rEquiv r x).1
  let x2 := (split4rEquiv r x).2
  let y1 := (split4rEquiv r y).1
  let y2 := (split4rEquiv r y).2
  have h0q : sympQuad r 0 = 0 := Finset.sum_eq_zero fun _ _ => by simp
  have hadd1 : (split4rEquiv r (x + y)).1 = x1 + y1 := rfl
  have hadd2 : (split4rEquiv r (x + y)).2 = x2 + y2 := rfl
  have hq1_add : sympQuad r (x1 + y1) = sympQuad r x1 + sympQuad r y1 + polarForm (sympQuad r) x1 y1 := by
    unfold polarForm; rw [h0q, add_zero]
    calc sympQuad r (x1 + y1)
        = sympQuad r (x1 + y1) + (sympQuad r x1 + sympQuad r x1) + (sympQuad r y1 + sympQuad r y1) := by
          rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
      _ = _ := by ring
  have hq2_add : sympQuad r (x2 + y2) = sympQuad r x2 + sympQuad r y2 + polarForm (sympQuad r) x2 y2 := by
    unfold polarForm; rw [h0q, add_zero]
    calc sympQuad r (x2 + y2)
        = sympQuad r (x2 + y2) + (sympQuad r x2 + sympQuad r x2) + (sympQuad r y2 + sympQuad r y2) := by
          rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
      _ = _ := by ring
  have h0f : disjointBentQuartic r 0 = 0 := by
    rw [disjointBentQuartic_eq_prod]; change sympQuad r 0 * sympQuad r 0 = 0; rw [h0q, mul_zero]
  have hLHS : polarForm (disjointBentQuartic r) x y =
      sympQuad r x1 * sympQuad r y2 + sympQuad r x2 * sympQuad r y1 +
      sympQuad r x1 * polarForm (sympQuad r) x2 y2 +
      sympQuad r x2 * polarForm (sympQuad r) x1 y1 +
      polarForm (sympQuad r) x1 y1 * sympQuad r y2 +
      polarForm (sympQuad r) x2 y2 * sympQuad r y1 +
      polarForm (sympQuad r) x1 y1 * polarForm (sympQuad r) x2 y2 := by
    change disjointBentQuartic r (x + y) + disjointBentQuartic r x +
        disjointBentQuartic r y + disjointBentQuartic r 0 = _
    rw [h0f, add_zero, disjointBentQuartic_eq_prod, disjointBentQuartic_eq_prod,
      disjointBentQuartic_eq_prod, hadd1, hadd2, hq1_add, hq2_add]
    change (sympQuad r x1 + sympQuad r y1 + polarForm (sympQuad r) x1 y1) *
        (sympQuad r x2 + sympQuad r y2 + polarForm (sympQuad r) x2 y2) +
      sympQuad r x1 * sympQuad r x2 + sympQuad r y1 * sympQuad r y2 = _
    set q1x := sympQuad r x1; set q1y := sympQuad r y1; set b1 := polarForm (sympQuad r) x1 y1
    set q2x := sympQuad r x2; set q2y := sympQuad r y2; set b2 := polarForm (sympQuad r) x2 y2
    calc (q1x + q1y + b1) * (q2x + q2y + b2) + q1x * q2x + q1y * q2y
        = (q1x * q2x + q1x * q2x) + (q1y * q2y + q1y * q2y) +
          (q1x * q2y + q2x * q1y + q1x * b2 + q2x * b1 + b1 * q2y + b2 * q1y + b1 * b2) := by ring
      _ = q1x * q2y + q2x * q1y + q1x * b2 + q2x * b1 + b1 * q2y + b2 * q1y + b1 * b2 := by
          rw [zmod2_add_self, zmod2_add_self, add_zero, zero_add]
  rw [hLHS, polarForm_sympQuad_eq_sum, polarForm_sympQuad_eq_sum]
  -- Expand the 7-way sum over `QuarticPolarIdx r`.
  unfold QuarticPolarIdx
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    quarticPolarG, quarticPolarH]
  change sympQuad r x1 * sympQuad r y2 + sympQuad r x2 * sympQuad r y1 +
      sympQuad r x1 * (∑ k : Fin (2 * r), x2 k * y2 (sympFlip r k)) +
      sympQuad r x2 * (∑ j : Fin (2 * r), x1 j * y1 (sympFlip r j)) +
      (∑ j : Fin (2 * r), x1 j * y1 (sympFlip r j)) * sympQuad r y2 +
      (∑ k : Fin (2 * r), x2 k * y2 (sympFlip r k)) * sympQuad r y1 +
      (∑ j : Fin (2 * r), x1 j * y1 (sympFlip r j)) * (∑ k : Fin (2 * r), x2 k * y2 (sympFlip r k)) =
    sympQuad r x1 * sympQuad r y2 +
    (sympQuad r x2 * sympQuad r y1 +
    ((∑ k : Fin (2 * r), sympQuad r x1 * x2 k * y2 (sympFlip r k)) +
    ((∑ j : Fin (2 * r), sympQuad r x2 * x1 j * y1 (sympFlip r j)) +
    ((∑ j : Fin (2 * r), x1 j * (sympQuad r y2 * y1 (sympFlip r j))) +
    ((∑ k : Fin (2 * r), x2 k * (sympQuad r y1 * y2 (sympFlip r k))) +
    ∑ j : Fin (2 * r), ∑ k : Fin (2 * r), x1 j * x2 k * (y1 (sympFlip r j) * y2 (sympFlip r k)))))))
  have h3 : sympQuad r x1 * (∑ k : Fin (2 * r), x2 k * y2 (sympFlip r k)) =
      ∑ k : Fin (2 * r), sympQuad r x1 * x2 k * y2 (sympFlip r k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have h4 : sympQuad r x2 * (∑ j : Fin (2 * r), x1 j * y1 (sympFlip r j)) =
      ∑ j : Fin (2 * r), sympQuad r x2 * x1 j * y1 (sympFlip r j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have h5 : (∑ j : Fin (2 * r), x1 j * y1 (sympFlip r j)) * sympQuad r y2 =
      ∑ j : Fin (2 * r), x1 j * (sympQuad r y2 * y1 (sympFlip r j)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
  have h6 : (∑ k : Fin (2 * r), x2 k * y2 (sympFlip r k)) * sympQuad r y1 =
      ∑ k : Fin (2 * r), x2 k * (sympQuad r y1 * y2 (sympFlip r k)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
  have h7 : (∑ j : Fin (2 * r), x1 j * y1 (sympFlip r j)) * (∑ k : Fin (2 * r), x2 k * y2 (sympFlip r k)) =
      ∑ j : Fin (2 * r), ∑ k : Fin (2 * r), x1 j * x2 k * (y1 (sympFlip r j) * y2 (sympFlip r k)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h3, h4, h5, h6, h7]; ring

/-- 7-block sparse-evaluation proof of linear independence of `{quarticPolarG r t}` for all `r ≥ 1`. -/
lemma linearIndependent_quarticPolarG (r : ℕ) (hr : 1 ≤ r) :
    LinearIndependent (ZMod 2) (quarticPolarG r) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- Helper: construct input `(u, v)` in `Fin (4 * r) → ZMod 2`.
  let mkPt : (Fin (2 * r) → ZMod 2) → (Fin (2 * r) → ZMod 2) → (Fin (4 * r) → ZMod 2) :=
    fun u v => (split4rEquiv r).symm (u, v)
  have hEval : ∀ u v : Fin (2 * r) → ZMod 2,
      c (Sum.inl ()) * sympQuad r u +
      c (Sum.inr (Sum.inl ())) * sympQuad r v +
      (∑ k : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inl k))) * (sympQuad r u * v k)) +
      (∑ j : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) * (sympQuad r v * u j)) +
      (∑ j : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) * u j) +
      (∑ k : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))) * v k) +
      (∑ j : Fin (2 * r), ∑ k : Fin (2 * r),
        c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k))))))) * (u j * v k)) = 0 := by
    intro u v
    have h0 := congrFun hc (mkPt u v)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    unfold QuarticPolarIdx at h0
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
      quarticPolarG, mkPt, Equiv.apply_symm_apply] at h0
    rw [← h0]; ring
  -- Evaluation values of `sympQuad r` on `0`, `Pi.single j 1`, and `e01 := Pi.single 0 1 + Pi.single 1 1`.
  have hq_zero : sympQuad r 0 = 0 := Finset.sum_eq_zero fun _ _ => by simp
  have hq_single : ∀ j : Fin (2 * r), sympQuad r (Pi.single j 1) = 0 := fun j =>
    Finset.sum_eq_zero fun i _ => by
      by_cases h : (⟨2 * i.1, by omega⟩ : Fin (2 * r)) = j
      · have hne : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * r)) ≠ j := fun h' => by
          have h1 := congrArg Fin.val h; have h2 := congrArg Fin.val h'; dsimp only at h1 h2; omega
        rw [Pi.single_eq_of_ne hne, mul_zero]
      · rw [Pi.single_eq_of_ne h, zero_mul]
  let e01 : Fin (2 * r) → ZMod 2 := Pi.single ⟨0, by omega⟩ 1 + Pi.single ⟨1, by omega⟩ 1
  have hq_e01 : sympQuad r e01 = 1 := by
    unfold sympQuad
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · have h0 : e01 ⟨0, by omega⟩ = 1 := by
        dsimp only [e01]; rw [Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; dsimp only at this; omega), add_zero]
      have h1 : e01 ⟨1, by omega⟩ = 1 := by
        dsimp only [e01]; rw [Pi.add_apply,
          Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
          Pi.single_eq_same, zero_add]
      change e01 ⟨0, by omega⟩ * e01 ⟨1, by omega⟩ = 1
      rw [h0, h1, mul_one]
    · intro i _ hi
      have hi_pos : 1 ≤ i.1 := by
        have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
        omega
      have hne0 : (⟨2 * i.1, by omega⟩ : Fin (2 * r)) ≠ ⟨0, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have hne1 : (⟨2 * i.1, by omega⟩ : Fin (2 * r)) ≠ ⟨1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have hz : e01 ⟨2 * i.1, by omega⟩ = 0 := by
        dsimp only [e01]; rw [Pi.add_apply, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1, add_zero]
      rw [hz, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Step 1: Kill block 5 (`x1 j`) via `(Pi.single j 1, 0)`.
  have hc5 : ∀ j : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) = 0 := fun j => by
    have h := hEval (Pi.single j 1) 0
    simp only [hq_single, hq_zero, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add] at h
    rw [Finset.sum_eq_single j] at h
    · simpa using h
    · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
    · intro hm; exact absurd (Finset.mem_univ j) hm
  -- Step 2: Kill block 6 (`x2 k`) via `(0, Pi.single k 1)`.
  have hc6 : ∀ k : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))) = 0 := fun k => by
    have h := hEval 0 (Pi.single k 1)
    simp only [hq_single, hq_zero, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add] at h
    rw [Finset.sum_eq_single k] at h
    · simpa using h
    · intro k' _ hk'; simp [Pi.single_eq_of_ne hk']
    · intro hm; exact absurd (Finset.mem_univ k) hm
  -- Step 3: Kill block 7 (`x1 j * x2 k`) via `(Pi.single j 1, Pi.single k 1)`.
  have hc7 : ∀ j k : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k))))))) = 0 := fun j k => by
    have h := hEval (Pi.single j 1) (Pi.single k 1)
    simp only [hq_single, hc5, hc6, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add] at h
    rw [Finset.sum_eq_single j] at h
    · rw [Finset.sum_eq_single k] at h
      · simpa using h
      · intro k' _ hk'; simp [Pi.single_eq_of_ne hk']
      · intro hm; exact absurd (Finset.mem_univ k) hm
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun k' _ => by simp [Pi.single_eq_of_ne hj']
    · intro hm; exact absurd (Finset.mem_univ j) hm
  -- Step 4: Kill block 1 (`q(x1)`) via `(e01, 0)`.
  have hc1 : c (Sum.inl ()) = 0 := by
    have h := hEval e01 0
    simp only [hq_e01, hq_zero, hc5, hc6, hc7, Pi.zero_apply, mul_zero, zero_mul, mul_one,
      Finset.sum_const_zero, add_zero] at h
    exact h
  -- Step 5: Kill block 2 (`q(x2)`) via `(0, e01)`.
  have hc2 : c (Sum.inr (Sum.inl ())) = 0 := by
    have h := hEval 0 e01
    simp only [hq_e01, hq_zero, hc1, hc5, hc6, hc7, Pi.zero_apply, mul_zero, zero_mul, mul_one,
      Finset.sum_const_zero, add_zero, zero_add] at h
    exact h
  -- Step 6: Kill block 3 (`q(x1) * x2 k`) via `(e01, Pi.single k 1)`.
  have hc3 : ∀ k : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inl k))) = 0 := fun k => by
    have h := hEval e01 (Pi.single k 1)
    simp only [hq_e01, hq_single, hc1, hc2, hc5, hc6, hc7, mul_zero, zero_mul, one_mul,
      Finset.sum_const_zero, add_zero, zero_add] at h
    rw [Finset.sum_eq_single k] at h
    · simpa using h
    · intro k' _ hk'; simp [Pi.single_eq_of_ne hk']
    · intro hm; exact absurd (Finset.mem_univ k) hm
  -- Step 7: Kill block 4 (`q(x2) * x1 j`) via `(Pi.single j 1, e01)`.
  have hc4 : ∀ j : Fin (2 * r), c (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = 0 := fun j => by
    have h := hEval (Pi.single j 1) e01
    simp only [hq_e01, hq_single, hc1, hc2, hc3, hc5, hc6, hc7, mul_zero, zero_mul, one_mul,
      Finset.sum_const_zero, add_zero, zero_add] at h
    rw [Finset.sum_eq_single j] at h
    · simpa using h
    · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
    · intro hm; exact absurd (Finset.mem_univ j) hm
  intro t
  rcases t with ⟨⟩ | ⟨⟩ | k | j | j | k | ⟨j, k⟩
  · exact hc1
  · exact hc2
  · exact hc3 k
  · exact hc4 j
  · exact hc5 j
  · exact hc6 k
  · exact hc7 j k

/-- Linear independence of `{quarticPolarH r t}` follows in 10 lines by composing
`quarticPolarG r` with the involution `(y₁, y₂) ↦ (y₂ ∘ sympFlip, y₁ ∘ sympFlip)` and
permuting the 7 blocks! -/
lemma linearIndependent_quarticPolarH (r : ℕ) (hr : 1 ≤ r) :
    LinearIndependent (ZMod 2) (quarticPolarH r) := by
  -- Define the bijection `σ` on `Fin (4 * r) → ZMod 2` swapping blocks and applying `sympFlip`,
  -- and the block-swap bijection `π` on `QuarticPolarIdx r` such that `H t y = G (π t) (σ y)`.
  let σ : (Fin (4 * r) → ZMod 2) ≃ (Fin (4 * r) → ZMod 2) :=
    { toFun := fun y => (split4rEquiv r).symm
        (fun j => (split4rEquiv r y).2 (sympFlip r j),
         fun k => (split4rEquiv r y).1 (sympFlip r k))
      invFun := fun y => (split4rEquiv r).symm
        (fun j => (split4rEquiv r y).2 (sympFlip r j),
         fun k => (split4rEquiv r y).1 (sympFlip r k))
      left_inv := fun y => by
        apply (split4rEquiv r).injective
        simp only [Equiv.apply_symm_apply]
        apply Prod.ext <;> funext i <;> simp [sympFlip_invol]
      right_inv := fun y => by
        apply (split4rEquiv r).injective
        simp only [Equiv.apply_symm_apply]
        apply Prod.ext <;> funext i <;> simp [sympFlip_invol] }
  let π : QuarticPolarIdx r ≃ QuarticPolarIdx r :=
    { toFun := fun t => match t with
        | Sum.inl () => Sum.inl ()
        | Sum.inr (Sum.inl ()) => Sum.inr (Sum.inl ())
        | Sum.inr (Sum.inr (Sum.inl k)) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => Sum.inr (Sum.inr (Sum.inl j))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k)))))) =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, j))))))
      invFun := fun t => match t with
        | Sum.inl () => Sum.inl ()
        | Sum.inr (Sum.inl ()) => Sum.inr (Sum.inl ())
        | Sum.inr (Sum.inr (Sum.inl j)) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) => Sum.inr (Sum.inr (Sum.inl k))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, j)))))) =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k))))))
      left_inv := fun t => by rcases t with ⟨⟩ | ⟨⟩ | k | j | j | k | ⟨j, k⟩ <;> rfl
      right_inv := fun t => by rcases t with ⟨⟩ | ⟨⟩ | k | j | j | k | ⟨j, k⟩ <;> rfl }
  have hsymp_flip : ∀ u : Fin (2 * r) → ZMod 2, sympQuad r (fun j => u (sympFlip r j)) = sympQuad r u := fun u => by
    unfold sympQuad
    refine Finset.sum_congr rfl fun i _ => by dsimp only; rw [sympFlip_even, sympFlip_odd, mul_comm]
  have hHG : ∀ t y, quarticPolarH r t y = quarticPolarG r (π t) (σ y) := by
    intro t y
    rcases t with ⟨⟩ | ⟨⟩ | k | j | j | k | ⟨j, k⟩
    · simp only [quarticPolarH, quarticPolarG, π, σ, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
      exact (hsymp_flip _).symm
    · simp only [quarticPolarH, quarticPolarG, π, σ, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
      exact (hsymp_flip _).symm
    · simp [quarticPolarH, quarticPolarG, π, σ]
    · simp [quarticPolarH, quarticPolarG, π, σ]
    · simp only [quarticPolarH, quarticPolarG, π, σ, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
      rw [hsymp_flip]
    · simp only [quarticPolarH, quarticPolarG, π, σ, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
      rw [hsymp_flip]
    · simp only [quarticPolarH, quarticPolarG, π, σ, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
      ring
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hG0 : ∑ t' : QuarticPolarIdx r, c (π.symm t') • quarticPolarG r t' = 0 := by
    funext x
    have h0 := congrFun hc (σ.symm x)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
    rw [← Equiv.sum_comp π]
    rw [← h0]
    refine Finset.sum_congr rfl fun t _ => by
      rw [hHG t (σ.symm x), σ.apply_symm_apply, π.symm_apply_apply]
  have hc0 := (Fintype.linearIndependent_iff.mp (linearIndependent_quarticPolarG r hr))
    (fun t' => c (π.symm t')) hG0
  intro t
  simpa using hc0 (π t)

/-- Exact upper bound: `polarForm (disjointBentQuartic r)` has separable `𝔽₂`-rank `≤ 4r² + 8r + 2`. -/
theorem disjointBentQuartic_polarForm_rank_le (r : ℕ) :
    HasSeparableF2RankLe (polarForm (disjointBentQuartic r)) (4 * r ^ 2 + 8 * r + 2) := by
  let e : QuarticPolarIdx r ≃ Fin (4 * r ^ 2 + 8 * r + 2) :=
    (Fintype.equivFin (QuarticPolarIdx r)).trans (finCongr (card_quarticPolarIdx r))
  refine ⟨fun t => quarticPolarG r (e.symm t), fun t => quarticPolarH r (e.symm t), fun x y => ?_⟩
  rw [polarForm_disjointBentQuartic_eq_sum, ← Equiv.sum_comp e.symm]

/-- Exact lower bound: for ALL `r ≥ 1`, ANY separable `𝔽₂`-decomposition of
`polarForm (disjointBentQuartic r)` requires at least `4r² + 8r + 2` terms! -/
theorem disjointBentQuartic_polarForm_rank_ge (r : ℕ) (hr : 1 ≤ r) (R : ℕ)
    (hR : HasSeparableF2RankLe (polarForm (disjointBentQuartic r)) R) :
    4 * r ^ 2 + 8 * r + 2 ≤ R := by
  let e : QuarticPolarIdx r ≃ Fin (4 * r ^ 2 + 8 * r + 2) :=
    (Fintype.equivFin (QuarticPolarIdx r)).trans (finCongr (card_quarticPolarIdx r))
  have hG : LinearIndependent (ZMod 2) (fun t : Fin (4 * r ^ 2 + 8 * r + 2) => quarticPolarG r (e.symm t)) :=
    (linearIndependent_quarticPolarG r hr).comp e.symm e.symm.injective
  have hH : LinearIndependent (ZMod 2) (fun t : Fin (4 * r ^ 2 + 8 * r + 2) => quarticPolarH r (e.symm t)) :=
    (linearIndependent_quarticPolarH r hr).comp e.symm e.symm.injective
  exact separable_rank_ge_of_linearIndependent
    (fun t => quarticPolarG r (e.symm t)) (fun t => quarticPolarH r (e.symm t))
    (fun x y => by rw [polarForm_disjointBentQuartic_eq_sum, ← Equiv.sum_comp e.symm])
    hG hH hR

/-- **`[FLAGSHIP WALL (B2.1) — COMPLETE ANATOMY OF A SINGLE UNSTRUCTURED DEGREE-4 GATE]`:**
For EVERY `r ≥ 1` and ANY field `F` of characteristic `≠ 2`:
1. Exact 4-term Fourier identity for `(-1)^{a · b}`,
2. Strict quarter-weight violation `4 * wt(disjointBentQuartic r) < 2^(4r)` (and bias `> 1/2`),
3. Exact separable `𝔽₂`-rank of `polarForm (disjointBentQuartic r)` equals **`4r² + 8r + 2`**
   (both `≤ 4r² + 8r + 2` and `¬ ≤ 4r² + 8r + 1`)! -/
theorem deg4_gate_anatomy_and_polarform_rank_exact {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (r : ℕ) (hr : 1 ≤ r) :
    (∀ a b : ZMod 2,
      (if a * b = 0 then (1 : F) else -1) =
        (1 / 2 : F) * (1 + (if a = 0 then (1 : F) else -1) +
          (if b = 0 then (1 : F) else -1) - (if a + b = 0 then (1 : F) else -1))) ∧
    (4 * wtZ2 (disjointBentQuartic r) < 2 ^ (4 * r)) ∧
    ((2 : ℤ) ^ (4 * r) < 2 * walshZ2 (disjointBentQuartic r)) ∧
    HasSeparableF2RankLe (polarForm (disjointBentQuartic r)) (4 * r ^ 2 + 8 * r + 2) ∧
    ¬ HasSeparableF2RankLe (polarForm (disjointBentQuartic r)) (4 * r ^ 2 + 8 * r + 1) :=
  ⟨fourier_quad_prod_four_term_field h2,
   disjointBentQuartic_strict_quarter_weight r hr,
   (disjointBentQuartic_bias_exact_int r hr).2,
   disjointBentQuartic_polarForm_rank_le r,
   fun h => by have := disjointBentQuartic_polarForm_rank_ge r hr _ h; omega⟩

end Degree4GateAnatomy


end ExteriorKoszulDeg4.Proofs
