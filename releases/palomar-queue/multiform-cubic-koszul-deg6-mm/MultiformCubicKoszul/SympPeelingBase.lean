module

public import MultiformCubicKoszul.CoupledDiagonalBase

/-!
# Symplectic Restriction, Alternating-Span Peeling, & `MM_n` / `f2MatSq` Output Bridges

Focused pure-Mathlib4 helper layer supporting `MultiformCubicKoszul`:
1. `Alt2FormOn` restriction, symmetry, symplectic rank, rank-restriction lower bound,
   kernel-intersection codimension, and dual-vector surjectivity.
2. `f2DerivIter` additive/sum linearity and `IsDegLe` pullback.
3. Generalized iterative low-rank alternating-span peeling (`peel_alt2_span_to_min_rank_add`),
   greedy chronological basis selection (`chronological_basis_subset`), rebuilt `MCProgram`
   constructor (`mkMCProgram`), and output-only bi-polar tensor-rank bridges for `f2MM n` and
   `f2MatSq n`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiformCubicKoszul

open scoped BigOperators Matrix
open Module Submodule

/-- Restriction of a bilinear form `B` to a linear subspace `H ≤ E`. -/
def restrictBilin {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (H : Submodule (ZMod 2) E) :
    H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2 where
  toFun x := (B x.1).comp H.subtype
  map_add' _ _ := LinearMap.ext fun _ => by change B (_ + _) _ = _; simp [map_add]
  map_smul' _ _ := LinearMap.ext fun _ => by change B (_ • _) _ = _; simp [map_smul]

/-- Restriction of an alternating 2-form `ω : Alt2FormOn E` to a linear subspace `H ≤ E`. -/
def Alt2FormOn.restrict {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) (H : Submodule (ZMod 2) E) : Alt2FormOn H where
  bilin := restrictBilin ω.bilin H
  alt x := ω.alt x.1


lemma Alt2FormOn.symm {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) (x y : E) : ω.bilin x y = ω.bilin y x := by
  have h := Proofs.alternating_skew ω.bilin ω.alt x y
  rw [Proofs.zmod2_neg_eq] at h
  exact h.symm

/-- Symplectic rank of a coordinate-free alternating 2-form `ω : Alt2FormOn E`. -/
noncomputable def Alt2FormOn.sympRank {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) : ℕ :=
  finrank (ZMod 2) (LinearMap.range ω.bilin)

end MultiformCubicKoszul

namespace MultiformCubicKoszul.Proofs

open scoped BigOperators Matrix
open Module Submodule


lemma f2DerivIter_sum {E ι : Type*} [AddCommGroup E] (s : Finset ι) :
    ∀ {k : ℕ} (dirs : Fin k → E) (F : ι → E → ZMod 2) (x : E),
      f2DerivIter dirs (fun z => ∑ i ∈ s, F i z) x = ∑ i ∈ s, f2DerivIter dirs (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro k
      induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
          intro dirs F x
          simp only [Finset.sum_empty, f2DerivIter, f2Deriv]
          have h0 : ∀ y, f2DerivIter (fun i : Fin k => dirs i.succ) (fun _ => (0 : ZMod 2)) y = 0 := fun y => by
            simpa [Finset.sum_empty] using ih (fun i => dirs i.succ) F y
          rw [h0, h0, add_zero]
  | @insert a t ha ih =>
      intro k dirs F x
      have hfn : (fun z => ∑ i ∈ insert a t, F i z) = F a + (fun z => ∑ i ∈ t, F i z) :=
        funext fun z => Finset.sum_insert ha
      rw [hfn, f2DerivIter_add, Pi.add_apply, ih, Finset.sum_insert ha]


/-- Generic rank inequality for linear composition over any field `K`:
`rank(f) ≤ rank(g ∘ f) + dim(ker g)`. -/
lemma finrank_range_le_comp_add_ker {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) :
    finrank K (LinearMap.range f) ≤
      finrank K (LinearMap.range (g.comp f)) + finrank K (LinearMap.ker g) := by
  let gR : LinearMap.range f →ₗ[K] C := g.comp (LinearMap.range f).subtype
  have hrg : LinearMap.range gR = LinearMap.range (g.comp f) := by
    ext z; simp [gR, LinearMap.mem_range]
  have hker : finrank K (LinearMap.ker gR) ≤ finrank K (LinearMap.ker g) := by
    have hle : (LinearMap.ker gR).map (LinearMap.range f).subtype ≤ LinearMap.ker g := by
      rintro _ ⟨x, hx, rfl⟩; exact hx
    rw [← Submodule.finrank_map_subtype_eq (LinearMap.range f) (LinearMap.ker gR)]
    exact Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker gR
  rw [hrg] at hrn
  omega

/-- Restricting ANY bilinear form `B : E →ₗ E →ₗ 𝔽₂` to a subspace `H ≤ E` drops its rank
by at most `2 * codim(H)`: `rank(B) ≤ rank(B|_H) + 2 * (dim E - dim H)`. -/
lemma finrank_range_restrict_ge {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (H : Submodule (ZMod 2) E) :
    finrank (ZMod 2) (LinearMap.range B) ≤
      finrank (ZMod 2) (LinearMap.range (restrictBilin B H)) +
        2 * (finrank (ZMod 2) E - finrank (ZMod 2) H) := by
  let B₁ : H →ₗ[ZMod 2] (E →ₗ[ZMod 2] ZMod 2) := B.comp H.subtype
  have hker₁ : finrank (ZMod 2) (LinearMap.ker B₁) ≤ finrank (ZMod 2) (LinearMap.ker B) := by
    have hle : (LinearMap.ker B₁).map H.subtype ≤ LinearMap.ker B := by
      rintro _ ⟨x, hx, rfl⟩; exact hx
    rw [← Submodule.finrank_map_subtype_eq H (LinearMap.ker B₁)]
    exact Submodule.finrank_mono hle
  have hrnB := LinearMap.finrank_range_add_finrank_ker B
  have hrnB₁ := LinearMap.finrank_range_add_finrank_ker B₁
  have hH_le : finrank (ZMod 2) H ≤ finrank (ZMod 2) E := Submodule.finrank_le H
  let res : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (H →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun φ => φ.comp H.subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  have hres_surj : Function.Surjective res := by
    intro ψ
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl H
    refine ⟨ψ.comp (Submodule.projectionOnto H C hC), LinearMap.ext fun x => ?_⟩
    change ψ (Submodule.projectionOnto H C hC x.1) = ψ x
    rw [Submodule.projectionOnto_apply_left hC x]
  have hker_res : finrank (ZMod 2) (LinearMap.ker res) = finrank (ZMod 2) E - finrank (ZMod 2) H := by
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top,
      Subspace.dual_finrank_eq, Subspace.dual_finrank_eq] at hrn
    omega
  have hcomp : restrictBilin B H = res.comp B₁ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  have hstep2 := finrank_range_le_comp_add_ker B₁ res
  rw [← hcomp] at hstep2
  omega

/-- If a bilinear form `B : E →ₗ E →ₗ 𝔽₂` vanishes identically on `K × K`, then
`rank(B) ≤ 2 * (dim E - dim K)`. -/
lemma finrank_range_le_two_mul_codim_of_vanish {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (K : Submodule (ZMod 2) E)
    (hvan : ∀ x ∈ K, ∀ y ∈ K, B x y = 0) :
    finrank (ZMod 2) (LinearMap.range B) ≤ 2 * (finrank (ZMod 2) E - finrank (ZMod 2) K) := by
  have h0 : restrictBilin B K = 0 := LinearMap.ext fun x => LinearMap.ext fun y => hvan x.1 x.2 y.1 y.2
  have h := finrank_range_restrict_ge B K
  rw [h0, LinearMap.range_zero, finrank_bot, zero_add] at h
  exact h

/-- Codimension of an intersection of `s` linear functional kernels is at most `s`. -/
lemma codim_iInf_ker_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ} (g : Fin s → (E →ₗ[ZMod 2] ZMod 2)) :
    finrank (ZMod 2) E - finrank (ZMod 2) (↥(⨅ j : Fin s, LinearMap.ker (g j))) ≤ s := by
  let Φ : E →ₗ[ZMod 2] (Fin s → ZMod 2) :=
    { toFun := fun x j => g j x
      map_add' := fun x y => by funext j; exact map_add (g j) x y
      map_smul' := fun c x => by funext j; exact map_smul (g j) c x }
  have hker : LinearMap.ker Φ = ⨅ j : Fin s, LinearMap.ker (g j) := by
    ext x; simp only [LinearMap.mem_ker, Submodule.mem_iInf]
    exact ⟨fun h j => congrFun h j, fun h => funext h⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hker] at hrn
  have hrg : finrank (ZMod 2) (LinearMap.range Φ) ≤ s := by
    have hle := Submodule.finrank_le (LinearMap.range Φ)
    rwa [Module.finrank_fin_fun] at hle
  omega


/-- Dual surjectivity: linearly independent functionals `β : Fin r → H*` possess dual vectors
`w ∈ H` with `β k w = 1` and `β j w = 0` for all `j ≠ k`. -/
lemma exists_dual_vector_of_linearIndependent {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    {r : ℕ} (β : Fin r → (H →ₗ[ZMod 2] ZMod 2)) (hli : LinearIndependent (ZMod 2) β)
    (k : Fin r) :
    ∃ w : H, β k w = 1 ∧ ∀ j : Fin r, j ≠ k → β j w = 0 := by
  let Φ : H →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun x j => β j x
      map_add' := fun x y => by funext j; exact map_add (β j) x y
      map_smul' := fun c x => by funext j; exact map_smul (β j) c x }
  have hsurj : Function.Surjective Φ := by
    by_contra hns
    have hrg_ne : LinearMap.range Φ ≠ ⊤ := fun htop => hns (LinearMap.range_eq_top.mp htop)
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range Φ)
    have hC_ne : C ≠ ⊥ := by
      intro hbot
      apply hrg_ne
      have hsup := hC.sup_eq_top
      rwa [hbot, sup_bot_eq] at hsup
    obtain ⟨v₀, hv₀C, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    let v₀C : C := ⟨v₀, hv₀C⟩
    obtain ⟨D, hD⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 2) ({v₀C} : Set C))
    have hex_ψ : ∃ ψ : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        ψ v₀ = 1 ∧ ∀ y ∈ LinearMap.range Φ, ψ y = 0 := by
      let L₀ : Submodule (ZMod 2) (Fin r → ZMod 2) := LinearMap.range Φ
      let pC : (Fin r → ZMod 2) →ₗ[ZMod 2] C := Submodule.projectionOnto C L₀ hC.symm
      let pSpan : C →ₗ[ZMod 2] Submodule.span (ZMod 2) ({v₀C} : Set C) :=
        Submodule.projectionOnto _ D hD
      let coord : Submodule.span (ZMod 2) ({v₀C} : Set C) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun z => if z.1 = 0 then 0 else 1
          map_add' := fun z₁ z₂ => by
            have hz : ∀ z : Submodule.span (ZMod 2) ({v₀C} : Set C),
                z.1 = 0 ∨ z.1 = v₀C := fun z => by
              rcases Submodule.mem_span_singleton.mp z.2 with ⟨c, hc⟩
              rcases zmod2_eq_zero_or_one c with rfl | rfl
              · left; simpa using hc.symm
              · right; simpa using hc.symm
            have hne0 : v₀C ≠ 0 := fun h => hv₀_ne (congrArg Subtype.val h)
            rcases hz z₁ with h1 | h1 <;> rcases hz z₂ with h2 | h2
            · simp [h1, h2]
            · simp [h1, h2, hne0]
            · simp [h1, h2, hne0]
            · have hsum : (z₁ + z₂).1 = 0 := by
                change z₁.1 + z₂.1 = 0; rw [h1, h2]
                have h := add_smul (1 : ZMod 2) (1 : ZMod 2) v₀C
                have h11 : (1 : ZMod 2) + 1 = 0 := rfl
                rw [h11, zero_smul, one_smul] at h; exact h.symm
              simp [h1, h2, hne0, hsum, zmod2_add_self]
          map_smul' := fun c z => by
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · simp
            · simp }
      refine ⟨coord.comp (pSpan.comp pC), ?_, fun y hy => ?_⟩
      · have hp1 : pC v₀ = v₀C := Submodule.projectionOnto_apply_left hC.symm v₀C
        have hmemS : v₀C ∈ Submodule.span (ZMod 2) ({v₀C} : Set C) :=
          Submodule.subset_span (Set.mem_singleton _)
        have hp2 : pSpan v₀C = ⟨v₀C, hmemS⟩ :=
          Submodule.projectionOnto_apply_left hD ⟨v₀C, hmemS⟩
        change coord (pSpan (pC v₀)) = 1
        rw [hp1, hp2]
        have hne0 : v₀C ≠ 0 := fun h => hv₀_ne (congrArg Subtype.val h)
        simp [coord, hne0]
      · have hp1 : pC y = 0 := Submodule.projectionOnto_apply_right hC.symm ⟨y, hy⟩
        change coord (pSpan (pC y)) = 0
        rw [hp1, map_zero, map_zero]
    obtain ⟨ψ, hψ1, hψ0⟩ := hex_ψ
    let c : Fin r → ZMod 2 := fun j => ψ (Pi.single j 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hψ_zero : ψ = 0 := by
        refine LinearMap.ext fun y => ?_
        have hy : y = ∑ j : Fin r, y j • (Pi.single j (1 : ZMod 2) : Fin r → ZMod 2) := by
          funext m; rw [Finset.sum_apply, Finset.sum_eq_single m]
          · simp
          · intro j _ hjm; simp [Pi.single_eq_of_ne (Ne.symm hjm)]
          · intro h; exact absurd (Finset.mem_univ m) h
        conv_lhs => rw [hy]
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, show ψ (Pi.single j 1) = 0 from congrFun hc0 j, smul_zero]
      rw [hψ_zero] at hψ1
      simp at hψ1
    have hlin : ∑ j : Fin r, c j • β j = 0 := by
      refine LinearMap.ext fun x => ?_
      have h0 : ψ (Φ x) = 0 := hψ0 (Φ x) ⟨x, rfl⟩
      have hΦx : Φ x = ∑ j : Fin r, (β j x) • (Pi.single j (1 : ZMod 2) : Fin r → ZMod 2) := by
        funext m; rw [Finset.sum_apply, Finset.sum_eq_single m]
        · simp [Φ]
        · intro j _ hjm; simp [Pi.single_eq_of_ne (Ne.symm hjm)]
        · intro h; exact absurd (Finset.mem_univ m) h
      rw [hΦx, map_sum] at h0
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hzero := (Fintype.linearIndependent_iff.mp hli) c hlin
    exact hc_ne (funext hzero)
  obtain ⟨w, hw⟩ := hsurj (Pi.single k 1)
  refine ⟨w, ?_, fun j hjk => ?_⟩
  · have h := congrFun hw k; simpa [Φ] using h
  · have h := congrFun hw j; simpa [Φ, Pi.single_eq_of_ne hjk] using h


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


/-- Fast `IsDegLe` pull-back along any additive map (avoids `Module (ZMod 2)` / `Submodule.subtype`
instance-unification overhead!). -/
lemma f2DerivIter_comp_add {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    (φ : E₁ → E₂) (hadd : ∀ x y, φ (x + y) = φ x + φ y) :
    ∀ {k : ℕ} (dirs : Fin k → E₁) (f : E₂ → ZMod 2) (x : E₁),
      f2DerivIter dirs (fun y => f (φ y)) x = f2DerivIter (fun i => φ (dirs i)) f (φ x)
  | 0, _, _, _ => rfl
  | k + 1, dirs, f, x => by
    simp only [f2DerivIter, f2Deriv]
    rw [f2DerivIter_comp_add φ hadd (fun i => dirs i.succ) f (x + dirs 0),
        f2DerivIter_comp_add φ hadd (fun i => dirs i.succ) f x, hadd]

/-- Fast `IsDegLe` pull-back along any additive map `φ : E₁ → E₂`.
Using `{g}` as the return function avoids higher-order unification unfolding `IsDegLe`. -/
lemma isDegLe_comp_add {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂] {d : ℕ}
    (φ : E₁ → E₂) (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    {f : E₂ → ZMod 2} (hf : IsDegLe d f)
    {g : E₁ → ZMod 2} (hg : ∀ x, g x = f (φ x) := by intro _; rfl) :
    IsDegLe d g := fun dirs x => by
  have heq : g = fun y => f (φ y) := funext hg
  rw [heq, f2DerivIter_comp_add φ hadd dirs f x]; exact hf _ _


/-- Global quadratic `IsDegLe 3` property of every `f2MM n` output entry. -/
lemma f2MM_output_isDegLe3 {n : ℕ} (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n)) (i j : Fin n) :
    IsDegLe 3 (fun x : Fin (n * n + n * n) → ZMod 2 =>
      boolToZ2 (C.outputs (matIdx i j)).const +
        ∑ w : Fin (n * n + n * n + C.mcSize),
          boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x) := by
  let N := n * n + n * n
  have hout_eq : ∀ x : Fin N → ZMod 2,
      (((packMatPair n).symm x).1 * ((packMatPair n).symm x).2) i j =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (N + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm x).1 ((packMatPair n).symm x).2 i j
    rw [LinearEquiv.apply_symm_apply] at h1; rw [← h1]
    have h2 := congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j); rw [← h2]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]; rfl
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
      map_add' := fun _ _ => by rw [map_add]; rfl
      map_smul' := fun _ _ => by rw [map_smul]; rfl }
  let LB : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => ((packMatPair n).symm x).2 k j
      map_add' := fun _ _ => by rw [map_add]; rfl
      map_smul' := fun _ _ => by rw [map_smul]; rfl }
  exact isDegLe_mul (isDegLe_linear 1 (le_refl 1) LA) (isDegLe_linear 1 (le_refl 1) LB)


/-- General iterative low-rank alternating-span peeling with additive bonus `bonus`:
peels `B : Fin L → Alt2FormOn E` on `V` (span dim `s`) down to `V' ≤ V` of codimension
`≤ mult * (s * (s + 1) / 2) + bonus * s` where every nonzero restricted span element has
symplectic rank `≥ 2 * (mult * s' + bonus) + 2`. -/
theorem peel_alt2_span_to_min_rank_add
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {L : ℕ} (B : Fin L → Alt2FormOn E) (mult bonus : ℕ) :
    ∀ (s : ℕ) (V : Submodule (ZMod 2) E),
      finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V).bilin)) = s →
      ∃ V' : Submodule (ZMod 2) E, V' ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) V' ≤ mult * (s * (s + 1) / 2) + bonus * s ∧
        ∀ Ω ∈ Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V').bilin),
          Ω ≠ 0 →
          2 * (mult * finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V').bilin)) + bonus) + 2 ≤
            finrank (ZMod 2) (LinearMap.range Ω) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
      intro V hs
      let SV : Submodule (ZMod 2) (V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) :=
        Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V).bilin)
      by_cases hall : ∀ Ω ∈ SV, Ω ≠ 0 → 2 * (mult * s + bonus) + 2 ≤ finrank (ZMod 2) (LinearMap.range Ω)
      · refine ⟨V, le_refl V, by omega, ?_⟩
        intro Ω hΩ hne
        change 2 * (mult * finrank (ZMod 2) SV + bonus) + 2 ≤ finrank (ZMod 2) (LinearMap.range Ω)
        rw [hs]; exact hall Ω hΩ hne
      · push Not at hall
        obtain ⟨Ω, hΩ_mem, hΩ_ne, hΩ_lt⟩ := hall
        have hΩ_alt : ∀ x : V, Ω x x = 0 := by
          have hmem' : Ω ∈ Submodule.span (ZMod 2) (Set.range fun p : Fin L => ((B p).restrict V).bilin) := hΩ_mem
          rw [Submodule.mem_span_range_iff_exists_fun] at hmem'
          obtain ⟨c, rfl⟩ := hmem'
          intro x; simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun p _ => by rw [((B p).restrict V).alt x, mul_zero]
        have hΩ_even : Even (finrank (ZMod 2) (LinearMap.range Ω)) :=
          even_finrank_range_alternating (finrank (ZMod 2) V) rfl Ω hΩ_alt
        have hΩ_le : finrank (ZMod 2) (LinearMap.range Ω) ≤ 2 * (mult * s + bonus) := by
          rcases hΩ_even with ⟨k, hk⟩; omega
        obtain ⟨I_V, hIV_codim, hIV_iso⟩ := alternating_exists_isotropic_codim_le (mult * s + bonus) Ω hΩ_alt hΩ_le
        let V₁ : Submodule (ZMod 2) E := I_V.map V.subtype
        have hV₁_le : V₁ ≤ V := by rintro _ ⟨x, _, rfl⟩; exact x.2
        have hV₁_dim : finrank (ZMod 2) V₁ = finrank (ZMod 2) I_V := Submodule.finrank_map_subtype_eq V I_V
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
            rcases x.2 with ⟨xv, hxv, hxeq⟩; rcases y.2 with ⟨yv, hyv, hyeq⟩
            have hxy := LinearMap.congr_fun (LinearMap.congr_fun hc xv) yv
            rw [hIV_iso xv hxv yv hyv] at hxy
            simpa [LinearMap.sum_apply, LinearMap.smul_apply, Alt2FormOn.restrict, restrictBilin,
              ← hxeq, ← hyeq] using hxy
        set s₁ : ℕ := finrank (ZMod 2) SV₁
        obtain ⟨V', hle', hcodim', hmin'⟩ := ih s₁ (by omega) V₁ rfl
        have hV₁_le_dim : finrank (ZMod 2) V₁ ≤ finrank (ZMod 2) V := Submodule.finrank_mono hV₁_le
        have hV'_le_dim : finrank (ZMod 2) V' ≤ finrank (ZMod 2) V₁ := Submodule.finrank_mono hle'
        have htri : mult * (s₁ * (s₁ + 1) / 2) + mult * s ≤ mult * (s * (s + 1) / 2) := by
          rw [← mul_add]; exact Nat.mul_le_mul_left mult (tri_step_le hdrop)
        have hbon : bonus * s₁ + bonus ≤ bonus * s := by
          have : bonus * s₁ + bonus = bonus * (s₁ + 1) := by ring
          rw [this]; exact Nat.mul_le_mul_left bonus hdrop
        exact ⟨V', le_trans hle' hV₁_le, by omega, hmin'⟩


/-- Every output coordinate `(A * A) i j` of any circuit computing `f2MatSq n` is globally
`IsDegLe 2`, hence `IsDegLe 3`. -/
lemma f2MatSq_output_isDegLe3 {n : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n)) (i j : Fin n) :
    IsDegLe 3 (fun x : Fin (n * n) → ZMod 2 =>
      boolToZ2 (C.outputs (matIdx i j)).const +
        ∑ w : Fin (n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x) := by
  let eFlat := matRectFlattenEquivK (ZMod 2) n n
  have hfun : (fun x : Fin (n * n) → ZMod 2 =>
      boolToZ2 (C.outputs (matIdx i j)).const +
        ∑ w : Fin (n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x) =
      fun x => ∑ k : Fin n, (eFlat.symm x) i k * (eFlat.symm x) k j := by
    funext x
    have h1 := congrFun (hcomp (fun t => z2ToBool (x t))) (matIdx i j)
    have h2 : boolToZ2 (f2MatSq n (fun t => z2ToBool (x t)) (matIdx i j)) =
        (eFlat.symm x * eFlat.symm x) i j := by
      have hsq := boolToZ2_f2MatSq_flatten (eFlat.symm x) i j
      simpa only [eFlat, LinearEquiv.apply_symm_apply] using hsq
    rw [← Matrix.mul_apply, ← h2, ← h1]
    symm
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun t => z2ToBool (x t)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  rw [hfun]
  refine isDegLe_mono (by omega : 2 ≤ 3) (isDegLe_sum Finset.univ _ fun k _ => ?_)
  let L₁ : (Fin (n * n) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => (eFlat.symm x) i k
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
  let L₂ : (Fin (n * n) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => (eFlat.symm x) k j
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
  exact isDegLe_mul (isDegLe_linear 1 (le_refl 1) L₁) (isDegLe_linear 1 (le_refl 1) L₂)

/-- **Output-Only Anticommutator Bridge for `f2MatSq n`:**
Given ANY subspace `W ≤ 𝔽₂^{n²}` of codimension `≤ h`, ANY `R`-term separable span `(G, H)`
capturing `polarForm` of every `f2MatSq n` output coordinate on `W`, and ANY anticommutator `MM_c`
extraction on `U ≤ Mat_n(𝔽₂)` of codimension `≤ h`, yields `f2MMTensorRank c ≤ R`. -/
theorem separable_polarForm_matsq_outputs_tensor_rank_le {n h c R : ℕ}
    (W : Submodule (ZMod 2) (Fin (n * n) → ZMod 2))
    (hcodimW : n * n - finrank (ZMod 2) W ≤ h)
    (G H : Fin R → W → ZMod 2)
    (hout_span : ∀ i j : Fin n, ∃ coeff : Fin R → ZMod 2,
      ∀ x y : W, polarForm (fun z : W =>
        boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx i j))) x y =
        ∑ r : Fin R, coeff r * (G r x * H r y))
    (hextract : ∀ U : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)),
      n * n - finrank (ZMod 2) U ≤ h →
      ∃ (Φ₁ Φ₂ : Matrix (Fin c) (Fin c) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
        (P : Matrix (Fin c) (Fin n) (ZMod 2))
        (Q : Matrix (Fin n) (Fin c) (ZMod 2)),
        (∀ X, Φ₁ X ∈ U) ∧ (∀ Y, Φ₂ Y ∈ U) ∧
        (∀ X Y, P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y)) :
    f2MMTensorRank c ≤ R := by
  classical
  let eFlat := matRectFlattenEquivK (ZMod 2) n n
  let U : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) := W.comap eFlat.toLinearMap
  have hdimU : finrank (ZMod 2) U = finrank (ZMod 2) W := by
    have hmap : U.map eFlat.toLinearMap = W := Submodule.map_comap_eq_self (by
      rw [LinearMap.range_eq_top.mpr eFlat.surjective]; exact le_top)
    rw [← hmap, eFlat.finrank_map_eq]
  have hcodimU : n * n - finrank (ZMod 2) U ≤ h := by rw [hdimU]; exact hcodimW
  obtain ⟨Φ₁, Φ₂, P, Q, hΦ₁U, hΦ₂U, hanti⟩ := hextract U hcodimU
  choose coeff hcoeff using hout_span
  refine mmRectTensorRank_le_of_decomp
    { U := fun r a b => G r ⟨eFlat (Φ₁ (Matrix.single a b (1 : ZMod 2))), hΦ₁U _⟩
      V := fun r c' d => H r ⟨eFlat (Φ₂ (Matrix.single c' d (1 : ZMod 2))), hΦ₂U _⟩
      W := fun r i j => ∑ p : Fin n, ∑ q : Fin n, P i p * coeff p q r * Q q j
      spec := fun i j a b c' d => by
        let E1 : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single a b 1
        let E2 : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single c' d 1
        let xW : W := ⟨eFlat (Φ₁ E1), hΦ₁U E1⟩
        let yW : W := ⟨eFlat (Φ₂ E2), hΦ₂U E2⟩
        have hpf_entry : ∀ p q : Fin n,
            polarForm (fun z : W => boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx p q))) xW yW =
              (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) p q := fun p q => by
          unfold polarForm
          have hadd : (xW + yW).1 = eFlat (Φ₁ E1 + Φ₂ E2) := by
            change eFlat (Φ₁ E1) + eFlat (Φ₂ E2) = eFlat (Φ₁ E1 + Φ₂ E2)
            exact (map_add eFlat _ _).symm
          have h0 : (0 : W).1 = eFlat 0 := (map_zero eFlat).symm
          dsimp only; rw [hadd, h0]
          change boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat (Φ₁ E1 + Φ₂ E2) k)) (matIdx p q)) +
            boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat (Φ₁ E1) k)) (matIdx p q)) +
            boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat (Φ₂ E2) k)) (matIdx p q)) +
            boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat 0 k)) (matIdx p q)) = _
          rw [boolToZ2_f2MatSq_flatten, boolToZ2_f2MatSq_flatten, boolToZ2_f2MatSq_flatten,
            boolToZ2_f2MatSq_flatten]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_zero, Matrix.add_apply, Matrix.zero_apply, add_zero]
          have hrearr : ∀ t11 t12 t21 t22 : ZMod 2,
              (t11 + t21 + (t12 + t22)) + t11 + t22 = t12 + t21 := fun t11 t12 t21 t22 => by
            calc (t11 + t21 + (t12 + t22)) + t11 + t22
                = (t11 + t11) + (t22 + t22) + (t12 + t21) := by ring
              _ = t12 + t21 := by simp [zmod2_add_self]
          exact hrearr _ _ _ _
        have hLHS : ∑ r : Fin R,
              G r xW * H r yW * (∑ p : Fin n, ∑ q : Fin n, P i p * coeff p q r * Q q j) =
            (P * (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) * Q) i j := by
          calc ∑ r : Fin R, G r xW * H r yW * (∑ p : Fin n, ∑ q : Fin n, P i p * coeff p q r * Q q j)
              = ∑ r : Fin R, ∑ p : Fin n, ∑ q : Fin n, P i p * (coeff p q r * (G r xW * H r yW)) * Q q j := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
            _ = ∑ p : Fin n, ∑ q : Fin n, P i p * (∑ r : Fin R, coeff p q r * (G r xW * H r yW)) * Q q j := by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
            _ = ∑ p : Fin n, ∑ q : Fin n, P i p * (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) p q * Q q j := by
                  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                  rw [← hcoeff p q xW yW, hpf_entry p q]
            _ = (P * (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) * Q) i j := by
                  rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm
        rw [hLHS, hanti E1 E2, Matrix.mul_apply]
        by_cases h : i = a ∧ b = c' ∧ d = j
        · rcases h with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single b]
          · simp [E1, E2, Matrix.single]
          · intro t _ ht; simp [E1, Matrix.single, ht.symm]
          · intro hm; exact absurd (Finset.mem_univ b) hm
        · simp only [h, ↓reduceIte]
          refine Finset.sum_eq_zero fun t _ => ?_
          by_cases h1 : a = i ∧ b = t
          · rcases h1 with ⟨rfl, rfl⟩
            have h2 : ¬ (c' = b ∧ d = j) := fun ⟨hcb, hdj⟩ => h ⟨rfl, hcb.symm, hdj⟩
            simp [E2, Matrix.single, h2]
          · simp [E1, Matrix.single, h1] }



end MultiformCubicKoszul.Proofs
