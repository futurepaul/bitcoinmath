module

public import QuotientDimDeg5Koszul.Deg4KoszulBase
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Front C: Pointwise-Sharp General-`s` Degree-5 Exterior Koszul Rigidity (`6s + 2` vs `6s`)

1. Alternating 3-form helpers, `Λ² ∧ Λ³ → Λ⁵` contraction identities, and the exact `(2, 3)`
   Boolean derivative bridge (`f2Deriv_five_quad_mul_cubic`, `sum_quad_mul_cubic_isDegLe4_iff_syzygy`).
2. Local-to-zero 3-form lemma at `min_rank ≥ 3s + 1` (`local_vanish_3form_eq_zero`), general-`s`
   degree-5 Koszul rigidity at `min_rank ≥ 6s + 2` (`exterior_5form_koszul_rigidity_on`, `s = 1, 2`),
   and exact syzygy dimension `dim(E) · s(s + 1)/2` (`finrank_fiveFormSyzygySubmodule_eq`).
3. Universal sharp Galois obstruction family over `𝔽_{2^s}^6` (`GaloisField 2 s`) at exact
   `min_rank = 6s` for every `s ≥ 1`, concrete `s = 1, 2, 3` counterexamples, and the exact
   pointwise-sharp dichotomy (`exterior_5form_koszul_threshold_exact_dichotomy`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QuotientDimDeg5Koszul

open QuotientDimDeg5Koszul.Proofs

lemma Alt3FormOn.swap12 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (T : Alt3FormOn E) (x y z : E) : T.trilin x y z = T.trilin y x z := by
  have h := T.alt12 (x + y) z
  simp only [map_add, LinearMap.add_apply, T.alt12, zero_add, add_zero] at h
  have h2 : T.trilin x y z + (T.trilin y x z + T.trilin y x z) = (T.trilin y x z + T.trilin x y z) + T.trilin y x z := by ring
  rw [zmod2_add_self, add_zero, h, zero_add] at h2; exact h2

lemma Alt3FormOn.swap23 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (T : Alt3FormOn E) (x y z : E) : T.trilin x y z = T.trilin x z y := by
  have h := T.alt23 x (y + z)
  simp only [map_add, LinearMap.add_apply, T.alt23, zero_add, add_zero] at h
  have h2 : T.trilin x y z + (T.trilin x z y + T.trilin x z y) = (T.trilin x z y + T.trilin x y z) + T.trilin x z y := by ring
  rw [zmod2_add_self, add_zero, h, zero_add] at h2; exact h2

lemma Alt3FormOn.alt13 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (T : Alt3FormOn E) (x y : E) : T.trilin x y x = 0 := by rw [T.swap23, T.alt12]

lemma Alt3FormOn.swap13 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (T : Alt3FormOn E) (x y z : E) : T.trilin x y z = T.trilin z y x := by rw [T.swap12, T.swap23, T.swap12]

/-- Contraction `ι_v T ∈ Λ²(E)` of an alternating 3-form `T ∈ Λ³(E)` by `v ∈ E`. -/
def Alt3FormOn.contract {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (T : Alt3FormOn E) (v : E) : Alt2FormOn E := ⟨T.trilin v, fun x => T.alt23 v x⟩


end QuotientDimDeg5Koszul

namespace QuotientDimDeg5Koszul.Proofs

open scoped BigOperators Matrix
open Module Submodule

section FrontCDeg5Koszul

lemma wedge23EvalBilin_contraction_on_ker {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (T : E →ₗ[ZMod 2] E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    {v w₁ w₂ w₃ w₄ : E}
    (h1 : B v w₁ = 0) (h2 : B v w₂ = 0) (h3 : B v w₃ = 0) (h4 : B v w₄ = 0) :
    wedge23EvalBilin B T v w₁ w₂ w₃ w₄ = wedge22EvalBilin B (T v) w₁ w₂ w₃ w₄ := by
  unfold wedge23EvalBilin wedge22EvalBilin; rw [h1, h2, h3, h4]; ring

lemma wedge23EvalBilin_sum_right {E ι : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (s : Finset ι)
    (T : ι → E →ₗ[ZMod 2] E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (v₁ v₂ v₃ v₄ v₅ : E) :
    wedge23EvalBilin B (∑ i ∈ s, T i) v₁ v₂ v₃ v₄ v₅ =
      ∑ i ∈ s, wedge23EvalBilin B (T i) v₁ v₂ v₃ v₄ v₅ := by
  unfold wedge23EvalBilin
  simp only [LinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]

lemma wedge23EvalBilin_wedge12_expand {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω₁ ω₂ : Alt2FormOn E) (α : E →ₗ[ZMod 2] ZMod 2) (v₁ v₂ v₃ v₄ v₅ : E) :
    wedge23EvalBilin ω₁.bilin (wedge12ToAlt3 α ω₂).trilin v₁ v₂ v₃ v₄ v₅ =
      α v₁ * wedge22EvalBilin ω₁.bilin ω₂.bilin v₂ v₃ v₄ v₅ + α v₂ * wedge22EvalBilin ω₁.bilin ω₂.bilin v₁ v₃ v₄ v₅ +
      α v₃ * wedge22EvalBilin ω₁.bilin ω₂.bilin v₁ v₂ v₄ v₅ + α v₄ * wedge22EvalBilin ω₁.bilin ω₂.bilin v₁ v₂ v₃ v₅ +
      α v₅ * wedge22EvalBilin ω₁.bilin ω₂.bilin v₁ v₂ v₃ v₄ := by
  simp only [wedge23EvalBilin, wedge12ToAlt3, LinearMap.coe_mk, AddHom.coe_mk, wedge12Eval, wedge22EvalBilin]; ring

/-- Every Koszul-trivial tuple `τ_i = ∑_j α_{ij} ∧ ω_j` (`α_{ij} = α_{ji}`) is automatically a 5-form syzygy. -/
theorem isFiveFormSyzygyOn_of_koszul {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    {ω : Fin s → Alt2FormOn E} {τ : Fin s → Alt3FormOn E}
    (hk : IsFiveFormKoszulOn ω τ) : IsFiveFormSyzygyOn ω τ := by
  obtain ⟨A, hsymm, hA⟩ := hk
  intro v₁ v₂ v₃ v₄ v₅
  have hterm : ∀ i j : Fin s,
      wedge23EvalBilin (ω i).bilin (wedge12ToAlt3 (A i j) (ω j)).trilin v₁ v₂ v₃ v₄ v₅ =
      wedge23EvalBilin (ω j).bilin (wedge12ToAlt3 (A j i) (ω i)).trilin v₁ v₂ v₃ v₄ v₅ := fun i j => by
    rw [wedge23EvalBilin_wedge12_expand, wedge23EvalBilin_wedge12_expand, hsymm i j]
    simp_rw [wedge22EvalBilin_comm (ω i).bilin (ω j).bilin]
  have hdiag : ∀ i : Fin s,
      wedge23EvalBilin (ω i).bilin (wedge12ToAlt3 (A i i) (ω i)).trilin v₁ v₂ v₃ v₄ v₅ = 0 := fun i => by
    rw [wedge23EvalBilin_wedge12_expand]; simp_rw [wedge22EvalBilin_self]; ring
  have hexp : ∑ i : Fin s, wedge23EvalBilin (ω i).bilin (τ i).trilin v₁ v₂ v₃ v₄ v₅ =
      ∑ i : Fin s, ∑ j : Fin s, wedge23EvalBilin (ω i).bilin (wedge12ToAlt3 (A i j) (ω j)).trilin v₁ v₂ v₃ v₄ v₅ :=
    Finset.sum_congr rfl fun i _ => by rw [hA i, wedge23EvalBilin_sum_right]
  rw [hexp]
  let F : Fin s → Fin s → ZMod 2 := fun i j =>
    wedge23EvalBilin (ω i).bilin (wedge12ToAlt3 (A i j) (ω j)).trilin v₁ v₂ v₃ v₄ v₅
  change ∑ i : Fin s, ∑ j : Fin s, F i j = 0
  have hpair : ∑ p : Fin s × Fin s, F p.1 p.2 = 0 := by
    have hsplit : (Finset.univ : Finset (Fin s × Fin s)) =
        (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2) ∪
        ((Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
         (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1)) := by
      ext ⟨i, j⟩; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hd1 : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2)
        ((Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪ (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1)) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp2 with h | h <;> exact (ne_of_lt h) (by simpa [eq_comm] using hp1)
    have hd2 : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2)
        (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact lt_asymm h1 h2
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
    have h0 : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 = p.2), F p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun p hp => by
        have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
        rw [← heq]; exact hdiag p.1
    have hsym : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2), F p.1 p.2 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.2 < p.1), F p.1 p.2 :=
      Finset.sum_bij (fun p _ => (p.2, p.1))
        (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
        (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
        (fun p _ => hterm p.1 p.2)
    rw [h0, zero_add, hsym, zmod2_add_self]
  rwa [Fintype.sum_prod_type] at hpair

/-- Every cubic Boolean function `IsDegLe 3 c` has a canonical alternating trilinear 3rd derivative `Alt3FormOn E`. -/
lemma f2Deriv_three_eq_alt3_of_isDegLe3 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {c : E → ZMod 2} (hc : IsDegLe 3 c) :
    ∃ T : Alt3FormOn E, ∀ a b d x, f2Deriv a (f2Deriv b (f2Deriv d c)) x = T.trilin a b d := by
  have hindep : ∀ a b d x, f2Deriv a (f2Deriv b (f2Deriv d c)) x = f2Deriv a (f2Deriv b (f2Deriv d c)) 0 := by
    intro a b d x
    have h0 := hc ![x, a, b, d] 0
    change f2Deriv a (f2Deriv b (f2Deriv d c)) (0 + x) + f2Deriv a (f2Deriv b (f2Deriv d c)) 0 = 0 at h0
    rw [zero_add] at h0
    calc f2Deriv a (f2Deriv b (f2Deriv d c)) x
        = (f2Deriv a (f2Deriv b (f2Deriv d c)) x + f2Deriv a (f2Deriv b (f2Deriv d c)) 0) +
          f2Deriv a (f2Deriv b (f2Deriv d c)) 0 := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = f2Deriv a (f2Deriv b (f2Deriv d c)) 0 := by rw [h0, zero_add]
  let F : E → E → E → ZMod 2 := fun a b d => f2Deriv a (f2Deriv b (f2Deriv d c)) 0
  have hadd1 : ∀ a₁ a₂ b d, F (a₁ + a₂) b d = F a₁ b d + F a₂ b d := fun a₁ a₂ b d => by
    obtain ⟨L, k, hLk⟩ := (isDegLe_one_iff_affine (f2Deriv b (f2Deriv d c))).mp (isDegLe_deriv (isDegLe_deriv hc d) b)
    have hval : ∀ u, F u b d = L u := fun u => by
      change f2Deriv b (f2Deriv d c) (0 + u) + f2Deriv b (f2Deriv d c) 0 = L u
      rw [zero_add, hLk u, hLk 0, map_zero, zero_add]
      calc L u + k + k = L u + (k + k) := by ring
        _ = L u := by rw [zmod2_add_self, add_zero]
    rw [hval, hval, hval, map_add]
  have hswap12 : ∀ a b d, F a b d = F b a d := fun a b d => by dsimp only [F]; rw [f2Deriv_comm a b]
  have hswap23 : ∀ a b d, F a b d = F a d b := fun a b d => by dsimp only [F]; rw [f2Deriv_comm b d]
  have hsmul1 : ∀ (r : ZMod 2) a b d, F (r • a) b d = r * F a b d := fun r a b d => by
    rcases zmod2_eq_zero_or_one r with rfl | rfl
    · simp only [zero_smul, zero_mul, F, f2Deriv, add_zero, zmod2_add_self]
    · simp only [one_smul, one_mul]
  let T : Alt3FormOn E :=
    { trilin :=
        { toFun := fun a =>
            { toFun := fun b =>
                { toFun := fun d => F a b d
                  map_add' := fun d₁ d₂ => by rw [hswap23 a b (d₁ + d₂), hswap12 a (d₁ + d₂), hadd1, hswap12 d₁ a, hswap23 a d₁ b, hswap12 d₂ a, hswap23 a d₂ b]
                  map_smul' := fun r d => by rw [hswap23 a b, hswap12 a, hsmul1, hswap12, hswap23]; rfl }
              map_add' := fun b₁ b₂ => LinearMap.ext fun d => by change F a (b₁ + b₂) d = F a b₁ d + F a b₂ d; rw [hswap12 a (b₁ + b₂), hadd1, hswap12 b₁ a, hswap12 b₂ a]
              map_smul' := fun r b => LinearMap.ext fun d => by change F a (r • b) d = r * F a b d; rw [hswap12 a, hsmul1, hswap12] }
          map_add' := fun a₁ a₂ => LinearMap.ext fun b => LinearMap.ext fun d => hadd1 a₁ a₂ b d
          map_smul' := fun r a => LinearMap.ext fun b => LinearMap.ext fun d => hsmul1 r a b d }
      alt12 := fun a d => congrFun (f2Deriv_self a (f2Deriv d c)) 0
      alt23 := fun a b => by change f2Deriv a (f2Deriv b (f2Deriv b c)) 0 = 0; rw [f2Deriv_self b c]; simp [f2Deriv] }
  exact ⟨T, fun a b d x => hindep a b d x⟩

/-- **`[EXACT (2, 3) DEGREE-5 ALGEBRAIC BRIDGE]`:**
For ANY quadratic `q` (polar form `B`) and cubic `c` (3rd-derivative `T`), the 5th discrete Boolean
derivative of `q · c` equals the exterior 5-form wedge product `wedge23EvalBilin B T` identically! -/
theorem f2Deriv_five_quad_mul_cubic {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {q c : E → ZMod 2} (hq : IsDegLe 2 q) (hc : IsDegLe 3 c)
    {B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2} (hB : ∀ x y, B x y = polarForm q x y)
    {T : Alt3FormOn E} (hT : ∀ a b d x, f2Deriv a (f2Deriv b (f2Deriv d c)) x = T.trilin a b d)
    (v₁ v₂ v₃ v₄ v₅ x : E) :
    f2DerivIter ![v₁, v₂, v₃, v₄, v₅] (fun z => q z * c z) x =
      wedge23EvalBilin B T.trilin v₁ v₂ v₃ v₄ v₅ := by
  change f2DerivIter ![v₁, v₂, v₃, v₄] (f2Deriv v₅ (fun z => q z * c z)) x = _
  have hstep5 : f2Deriv v₅ (fun z => q z * c z) =
      (fun z => f2Deriv v₅ q z * c z) + (fun z => q z * f2Deriv v₅ c z) +
      (fun z => f2Deriv v₅ q z * f2Deriv v₅ c z) := funext fun z => f2Deriv_mul_symm v₅ q c z
  rw [hstep5, f2DerivIter_add, f2DerivIter_add, Pi.add_apply, Pi.add_apply]
  have hcross5 : f2DerivIter ![v₁, v₂, v₃, v₄] (fun z => f2Deriv v₅ q z * f2Deriv v₅ c z) x = 0 :=
    (isDegLe_mul (isDegLe_deriv hq v₅) (isDegLe_deriv hc v₅)) ![v₁, v₂, v₃, v₄] x
  rw [hcross5, add_zero]
  have hpol_c5 : ∀ y z, T.trilin v₅ y z = polarForm (f2Deriv v₅ c) y z := fun y z => by
    rw [← f2Deriv_two_eq_polarForm_of_isDegLe2 (isDegLe_deriv hc v₅) y z 0, hT y z v₅ 0, T.swap12, T.swap23]
  have hpart2 : f2DerivIter ![v₁, v₂, v₃, v₄] (fun z => q z * f2Deriv v₅ c z) x =
      wedge22EvalBilin B (T.trilin v₅) v₁ v₂ v₃ v₄ :=
    quad_mul_deg4_part_eq_wedge hq (isDegLe_deriv hc v₅) hB hpol_c5 v₁ v₂ v₃ v₄ x
  rw [hpart2]
  change f2Deriv v₁ (f2Deriv v₂ (f2Deriv v₃ (f2Deriv v₄ (fun z => f2Deriv v₅ q z * c z)))) x + _ = _
  have hstep4 : f2Deriv v₄ (fun z => f2Deriv v₅ q z * c z) =
      (fun z => f2Deriv v₄ (f2Deriv v₅ q) z * c z) + (fun z => f2Deriv v₅ q z * f2Deriv v₄ c z) +
      (fun z => f2Deriv v₄ (f2Deriv v₅ q) z * f2Deriv v₄ c z) := funext fun z => f2Deriv_mul_symm v₄ _ _ z
  rw [hstep4]; simp only [f2Deriv_add, Pi.add_apply]
  have hcross4 : f2Deriv v₁ (f2Deriv v₂ (f2Deriv v₃ (fun z => f2Deriv v₄ (f2Deriv v₅ q) z * f2Deriv v₄ c z))) x = 0 :=
    (isDegLe_mul (isDegLe_deriv (isDegLe_deriv hq v₅) v₄) (isDegLe_deriv hc v₄)) ![v₁, v₂, v₃] x
  rw [hcross4, add_zero]
  have hq45 : (fun z => f2Deriv v₄ (f2Deriv v₅ q) z * c z) = fun z => B v₄ v₅ * c z :=
    funext fun z => by rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hq, hB]
  rw [hq45, f2Deriv_smul, f2Deriv_smul, f2Deriv_smul]; dsimp only
  rw [hT v₁ v₂ v₃ x, f2Deriv_three_mul_deg1_deg2 (isDegLe_deriv hq v₅) (isDegLe_deriv hc v₄) v₁ v₂ v₃ x]
  have hq_pair : ∀ u, f2Deriv u (f2Deriv v₅ q) x = B u v₅ := fun u => by
    rw [f2Deriv_two_eq_polarForm_of_isDegLe2 hq, hB]
  have hc_pair : ∀ u w, polarForm (f2Deriv v₄ c) u w = T.trilin u w v₄ := fun u w => by
    rw [← f2Deriv_two_eq_polarForm_of_isDegLe2 (isDegLe_deriv hc v₄) u w 0, hT u w v₄ 0]
  rw [hq_pair v₁, hq_pair v₂, hq_pair v₃, hc_pair v₂ v₃, hc_pair v₁ v₃, hc_pair v₁ v₂]
  have hsymT : ∀ a b, T.trilin v₅ a b = T.trilin a b v₅ := fun a b => by rw [T.swap12, T.swap23]
  unfold wedge22EvalBilin wedge23EvalBilin
  rw [hsymT v₃ v₄, hsymT v₂ v₄, hsymT v₂ v₃, hsymT v₁ v₂, hsymT v₁ v₃, hsymT v₁ v₄]; ring

/-- **`[EXACT (2, 3) DEGREE-5 SUM EQUIVALENCE]`:**
A sum of `(2, 3)` degree-5 gates `∑_{i=1}^s q_i · c_i` drops to degree `≤ 4` (`IsDegLe 4`)
if and only if their top-degree exterior forms satisfy the 5-form syzygy `∑_i ω_i ∧ τ_i = 0` in `Λ⁵(E)`! -/
theorem sum_quad_mul_cubic_isDegLe4_iff_syzygy {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    {q c : Fin s → E → ZMod 2} (hq : ∀ i, IsDegLe 2 (q i)) (hc : ∀ i, IsDegLe 3 (c i))
    {ω : Fin s → Alt2FormOn E} {τ : Fin s → Alt3FormOn E}
    (hω : ∀ i x y, (ω i).bilin x y = polarForm (q i) x y)
    (hτ : ∀ i a b d x, f2Deriv a (f2Deriv b (f2Deriv d (c i))) x = (τ i).trilin a b d) :
    IsDegLe 4 (fun x => ∑ i : Fin s, q i x * c i x) ↔ IsFiveFormSyzygyOn ω τ := by
  constructor
  · intro h4 v₁ v₂ v₃ v₄ v₅
    have h0 := h4 ![v₁, v₂, v₃, v₄, v₅] 0
    rw [f2DerivIter_sum] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => (f2Deriv_five_quad_mul_cubic (hq i) (hc i) (hω i) (hτ i) v₁ v₂ v₃ v₄ v₅ 0).symm
  · intro hsyz dirs x
    have hd : dirs = ![dirs 0, dirs 1, dirs 2, dirs 3, dirs 4] := funext fun i => by fin_cases i <;> rfl
    rw [hd, f2DerivIter_sum]
    have hsum : (∑ i : Fin s, f2DerivIter ![dirs 0, dirs 1, dirs 2, dirs 3, dirs 4] (fun z => q i z * c i z) x) =
        ∑ i : Fin s, wedge23EvalBilin (ω i).bilin (τ i).trilin (dirs 0) (dirs 1) (dirs 2) (dirs 3) (dirs 4) :=
      Finset.sum_congr rfl fun i _ => f2Deriv_five_quad_mul_cubic (hq i) (hc i) (hω i) (hτ i) _ _ _ _ _ x
    rw [hsum]; exact hsyz _ _ _ _ _

/-! ### 3.2 Local-to-Zero 3-Form Lemma (`3s + 1`) & Flagship Degree-5 Koszul Rigidity (`6s + 2`) -/

/-- Dual-span disjointness implies kernel-intersection sum equals `⊤`:
if `span(f) ⊓ span(g) = ⊥` in `E*`, then `(⋂ ker f_i) ⊔ (⋂ ker g_i) = ⊤`. -/
private lemma sup_iInf_ker_eq_top_of_disjoint_span
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (f g : Fin s → (E →ₗ[ZMod 2] ZMod 2))
    (hdisj : Submodule.span (ZMod 2) (Set.range f) ⊓ Submodule.span (ZMod 2) (Set.range g) = ⊥) :
    (⨅ i : Fin s, LinearMap.ker (f i)) ⊔ (⨅ i : Fin s, LinearMap.ker (g i)) = ⊤ := by
  let H := (⨅ i : Fin s, LinearMap.ker (f i)) ⊔ (⨅ i : Fin s, LinearMap.ker (g i))
  by_contra hne
  have hq_pos : 0 < finrank (ZMod 2) (E ⧸ H) := by
    by_contra h0; push Not at h0
    have hbot : finrank (ZMod 2) (E ⧸ H) = 0 := by omega
    have hsub : Subsingleton (E ⧸ H) := Module.finrank_zero_iff.mp hbot
    apply hne; rw [eq_top_iff]; intro x _
    exact (Submodule.Quotient.mk_eq_zero H).mp (Subsingleton.elim (Submodule.Quotient.mk x) 0)
  let bQ := Module.finBasis (ZMod 2) (E ⧸ H)
  let ℓ : E →ₗ[ZMod 2] ZMod 2 := (bQ.coord ⟨0, hq_pos⟩).comp H.mkQ
  have hℓ_ne : ℓ ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective H (bQ ⟨0, hq_pos⟩)
    have h1 := LinearMap.congr_fun h0 x
    change bQ.coord ⟨0, hq_pos⟩ (Submodule.Quotient.mk x) = 0 at h1
    rw [hx, bQ.coord_apply, bQ.repr_self, Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  have hℓ_f : ℓ ∈ Submodule.span (ZMod 2) (Set.range f) := by
    obtain ⟨a, ha⟩ := exists_linComb_of_iInf_ker_le_ker ℓ f fun x hx => by
      change bQ.coord ⟨0, hq_pos⟩ (Submodule.Quotient.mk x) = 0
      rw [(Submodule.Quotient.mk_eq_zero H).mpr (Submodule.mem_sup_left hx), map_zero]
    rw [ha]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hℓ_g : ℓ ∈ Submodule.span (ZMod 2) (Set.range g) := by
    obtain ⟨a, ha⟩ := exists_linComb_of_iInf_ker_le_ker ℓ g fun x hx => by
      change bQ.coord ⟨0, hq_pos⟩ (Submodule.Quotient.mk x) = 0
      rw [(Submodule.Quotient.mk_eq_zero H).mpr (Submodule.mem_sup_right hx), map_zero]
    rw [ha]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hmem : ℓ ∈ (⊥ : Submodule (ZMod 2) (E →ₗ[ZMod 2] ZMod 2)) := hdisj ▸ ⟨hℓ_f, hℓ_g⟩
  rw [Submodule.mem_bot] at hmem; exact hℓ_ne hmem

/-- Pigeonhole disjoint-span splitting on any codimension-`≤ s` subspace `U ≤ E` under `min_rank ≥ 3s + 1`. -/
private lemma exists_disjoint_span_split
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      3 * s + 1 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (U : Submodule (ZMod 2) E) (hU : finrank (ZMod 2) E - finrank (ZMod 2) U ≤ s)
    (u : E) (v : U) :
    ∃ y z : U, v = y + z ∧
      Submodule.span (ZMod 2) (Set.range fun i => (ω i).bilin y.1) ⊓
        Submodule.span (ZMod 2) (Set.range fun i => (ω i).bilin u) = ⊥ ∧
      Submodule.span (ZMod 2) (Set.range fun i => (ω i).bilin z.1) ⊓
        Submodule.span (ZMod 2) (Set.range fun i => (ω i).bilin u) = ⊥ := by
  classical
  let _ : Fintype U := Fintype.ofEquiv _ (Module.finBasis (ZMod 2) U).equivFun.toEquiv.symm
  let Su : Submodule (ZMod 2) (E →ₗ[ZMod 2] ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range fun i : Fin s => (ω i).bilin u)
  let Bad : Finset U := Finset.univ.filter fun x : U =>
    Submodule.span (ZMod 2) (Set.range fun i : Fin s => (ω i).bilin x.1) ⊓ Su ≠ ⊥
  let Good : Finset U := Finset.univ.filter fun x : U =>
    Submodule.span (ZMod 2) (Set.range fun i : Fin s => (ω i).bilin x.1) ⊓ Su = ⊥
  have hcardU : Fintype.card U = 2 ^ finrank (ZMod 2) U := by
    rw [Fintype.card_congr (Module.finBasis (ZMod 2) U).equivFun.toEquiv, card_fin_fun_zmod2]
  have hBad_lt : 2 * Bad.card < Fintype.card U := by
    by_cases hs0 : s = 0
    · subst hs0
      have hB0 : Bad = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
        have hne := (Finset.mem_filter.mp hx).2; rw [show Submodule.span (ZMod 2) (Set.range fun i : Fin 0 => (ω i).bilin x.1) = ⊥ by simp, bot_inf_eq] at hne; exact hne rfl
      rw [hB0, Finset.card_empty, mul_zero, hcardU]; exact pow_pos (by omega) _
    · let Pairs : Finset ((Fin s → ZMod 2) × (Fin s → ZMod 2)) := (Finset.univ.filter fun c : Fin s → ZMod 2 => c ≠ 0) ×ˢ Finset.univ
      let fiber : (Fin s → ZMod 2) × (Fin s → ZMod 2) → Finset U := fun cd =>
        Finset.univ.filter fun x : U => (∑ i : Fin s, cd.1 i • (ω i).bilin) x.1 = ∑ j : Fin s, cd.2 j • (ω j).bilin u
      have hBad_sub : Bad ⊆ Pairs.biUnion fiber := fun x hx => by
        have hne := (Finset.mem_filter.mp hx).2
        have ⟨ℓ, hℓ_mem, hℓ_ne⟩ : ∃ ℓ ∈ Submodule.span (ZMod 2) (Set.range fun i => (ω i).bilin x.1) ⊓ Su, ℓ ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (eq_bot_iff.mpr fun ℓ hℓ => by rw [Submodule.mem_bot]; exact hall ℓ hℓ)
        have hℓ1 : ℓ ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin s => (ω i).bilin x.1) := hℓ_mem.1
        have hℓ2 : ℓ ∈ Su := hℓ_mem.2
        rw [Submodule.mem_span_range_iff_exists_fun] at hℓ1 hℓ2
        obtain ⟨c, hc⟩ := hℓ1; obtain ⟨d, hd⟩ := hℓ2
        have hc_ne : c ≠ 0 := fun h0 => hℓ_ne (by subst h0; simp [← hc])
        refine Finset.mem_biUnion.mpr ⟨(c, d), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_ne⟩, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [show (∑ i : Fin s, c i • (ω i).bilin) x.1 = ∑ i : Fin s, c i • (ω i).bilin x.1 from LinearMap.ext fun _ => by simp [LinearMap.sum_apply, LinearMap.smul_apply], hc, ← hd]
      have hfiber_card : ∀ cd ∈ Pairs, (fiber cd).card ≤ 2 ^ (finrank (ZMod 2) E - (3 * s + 1)) := fun cd hcd => by
        have hc_ne : cd.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hcd).1).2
        let B : E →ₗ[ZMod 2] (E →ₗ[ZMod 2] ZMod 2) := ∑ i : Fin s, cd.1 i • (ω i).bilin
        let K := LinearMap.ker B
        let _ : Fintype K := Fintype.ofEquiv _ (Module.finBasis (ZMod 2) K).equivFun.toEquiv.symm
        have hK_card : Fintype.card K ≤ 2 ^ (finrank (ZMod 2) E - (3 * s + 1)) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker B
          have hrk_B : 3 * s + 1 ≤ finrank (ZMod 2) (LinearMap.range B) := hrk cd.1 hc_ne
          rw [Fintype.card_congr (Module.finBasis (ZMod 2) K).equivFun.toEquiv, card_fin_fun_zmod2]
          exact Nat.pow_le_pow_right (by omega) (by change finrank (ZMod 2) (LinearMap.ker B) ≤ _; omega)
        by_cases hemp : (fiber cd).Nonempty
        · obtain ⟨x₀, hx₀⟩ := hemp; have hx₀_eq := (Finset.mem_filter.mp hx₀).2
          have hinj : ∀ x ∈ fiber cd, x.1 - x₀.1 ∈ K := fun x hx => by change B (x.1 - x₀.1) = 0; rw [map_sub, (Finset.mem_filter.mp hx).2, hx₀_eq, sub_self]
          refine le_trans (Finset.card_le_card_of_injOn (fun x => if h : x ∈ fiber cd then ⟨x.1 - x₀.1, hinj x h⟩ else 0)
            (fun _ _ => Finset.mem_univ _) fun x₁ hx₁ x₂ hx₂ heq => ?_) hK_card
          have h1 : x₁ ∈ fiber cd := hx₁; have h2 : x₂ ∈ fiber cd := hx₂
          dsimp only at heq; simp only [h1, h2, ↓reduceDIte] at heq; exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val heq))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; exact Nat.zero_le _
      have hcard_le : Bad.card ≤ Pairs.card * 2 ^ (finrank (ZMod 2) E - (3 * s + 1)) :=
        le_trans (Finset.card_le_card hBad_sub) (le_trans Finset.card_biUnion_le (by simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hfiber_card))
      have hPairs_lt : Pairs.card < 2 ^ (2 * s) := by
        have hc1 : (Finset.univ.filter fun c : Fin s → ZMod 2 => c ≠ 0).card < 2 ^ s := by
          have hss : (Finset.univ.filter fun c : Fin s → ZMod 2 => c ≠ 0) ⊂ Finset.univ :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
              have h0 : (0 : Fin s → ZMod 2) ∈ Finset.univ.filter (fun c : Fin s → ZMod 2 => c ≠ 0) := by rw [heq]; exact Finset.mem_univ 0
              exact (Finset.mem_filter.mp h0).2 rfl⟩
          simpa [card_fin_fun_zmod2] using Finset.card_lt_card hss
        rw [Finset.card_product, Finset.card_univ, card_fin_fun_zmod2]
        have hmul := Nat.mul_lt_mul_of_pos_right hc1 (pow_pos (by omega : 0 < 2) s)
        rwa [← pow_add, show s + s = 2 * s by omega] at hmul
      have hdim_ge : 3 * s + 1 ≤ finrank (ZMod 2) E := by
        have h1 := hrk (fun _ => 1) fun h0 => by have := congrFun h0 ⟨0, Nat.pos_of_ne_zero hs0⟩; simp at this
        have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, (1 : ZMod 2) • (ω i).bilin); omega
      calc 2 * Bad.card ≤ 2 * (Pairs.card * 2 ^ (finrank (ZMod 2) E - (3 * s + 1))) := Nat.mul_le_mul_left 2 hcard_le
        _ < 2 * (2 ^ (2 * s) * 2 ^ (finrank (ZMod 2) E - (3 * s + 1))) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hPairs_lt (pow_pos (by omega) _)) (by omega)
        _ = 2 ^ (2 * s + 1 + (finrank (ZMod 2) E - (3 * s + 1))) := by rw [pow_add, pow_succ]; ring
        _ ≤ 2 ^ finrank (ZMod 2) U := Nat.pow_le_pow_right (by omega) (by omega)
        _ = Fintype.card U := hcardU.symm
  have hGood_gt : Fintype.card U < 2 * Good.card := by
    have hd : Disjoint Bad Good := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hsum : Bad.card + Good.card = Fintype.card U := by
      rw [← Finset.card_union_of_disjoint hd, show Bad ∪ Good = Finset.univ from Finset.ext fun x => by simp [Bad, Good, ne_or_eq], Finset.card_univ]
    omega
  let shiftG : Finset U := Good.image (fun x => v + x)
  have hshift_card : shiftG.card = Good.card := Finset.card_image_of_injective Good fun _ _ h => add_left_cancel h
  have hinter : (Good ∩ shiftG).Nonempty := by
    by_contra hemp
    have hle : (Good ∪ shiftG).card ≤ Fintype.card U := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)), hshift_card] at hle; omega
  obtain ⟨y, hy⟩ := hinter
  obtain ⟨z, hzG, hzy⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
  have hzz : z + z = 0 := by have h := add_smul (1 : ZMod 2) (1 : ZMod 2) z; rw [show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul, one_smul] at h; exact h.symm
  exact ⟨y, z, by rw [← hzy]; calc v = v + (z + z) := by rw [hzz, add_zero]
                                 _ = v + z + z := by abel,
    (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2, (Finset.mem_filter.mp hzG).2⟩

/-- **`[LOCAL-TO-ZERO 3-FORM LEMMA AT min_rank ≥ 3s + 1]`:**
If `min_rank(ω) ≥ 3s + 1` and an alternating 3-form `T ∈ Λ³(E)` vanishes locally on every
orthogonal complement `H_v = ⋂_i ker(ω_i(v, ·))` (`T(v, y, z) = 0` for all `y, z ∈ H_v`), then `T = 0`! -/
theorem local_vanish_3form_eq_zero
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      3 * s + 1 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (T : Alt3FormOn E)
    (hloc : ∀ (v : E) (y z : E),
      y ∈ (⨅ i : Fin s, LinearMap.ker ((ω i).bilin v)) →
      z ∈ (⨅ i : Fin s, LinearMap.ker ((ω i).bilin v)) → T.trilin v y z = 0) :
    T.trilin = 0 := by
  let H : E → Submodule (ZMod 2) E := fun v => ⨅ i : Fin s, LinearMap.ker ((ω i).bilin v)
  let S : E → Submodule (ZMod 2) (E →ₗ[ZMod 2] ZMod 2) := fun v =>
    Submodule.span (ZMod 2) (Set.range fun i : Fin s => (ω i).bilin v)
  have hsym_H : ∀ {u v : E}, v ∈ H u → u ∈ H v := fun {u v} hv => by
    rw [Submodule.mem_iInf] at hv ⊢; intro i; change (ω i).bilin v u = 0; rw [(ω i).symm]; exact hv i
  -- Step 1: If `v ∈ H u` and `S u ⊓ S v = ⊥`, then `T u v w = 0` for all `w`.
  have hstep1 : ∀ {u v : E}, v ∈ H u → S u ⊓ S v = ⊥ → ∀ w : E, T.trilin u v w = 0 := fun {u v} hvu hdisj w => by
    have htop := sup_iInf_ker_eq_top_of_disjoint_span (fun i => (ω i).bilin u) (fun i => (ω i).bilin v) hdisj
    have hw : w ∈ H u ⊔ H v := htop ▸ trivial
    rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [map_add, hloc u v w₁ hvu hw₁, zero_add, T.swap12, hloc v u w₂ (hsym_H hvu) hw₂]
  -- Step 2: For ANY `v ∈ H u` and ANY `w : E`, `T u v w = 0`.
  have hstep2 : ∀ {u v : E}, v ∈ H u → ∀ w : E, T.trilin u v w = 0 := fun {u v} hvu w => by
    have hcod : finrank (ZMod 2) E - finrank (ZMod 2) (H u) ≤ s := codim_iInf_ker_le (fun i => (ω i).bilin u)
    obtain ⟨y, z, hyz, hy_d, hz_d⟩ := exists_disjoint_span_split ω hrk (H u) hcod u ⟨v, hvu⟩
    have hv_eq : v = y.1 + z.1 := congrArg Subtype.val hyz
    rw [hv_eq, map_add, LinearMap.add_apply, hstep1 y.2 (by rwa [inf_comm]), hstep1 z.2 (by rwa [inf_comm]), add_zero]
  -- Step 3: If `S u ⊓ S v = ⊥`, then `T u v w = 0` for all `w`.
  have hstep3 : ∀ {u v : E}, S u ⊓ S v = ⊥ → ∀ w : E, T.trilin u v w = 0 := fun {u v} hdisj w => by
    have htop := sup_iInf_ker_eq_top_of_disjoint_span (fun i => (ω i).bilin u) (fun i => (ω i).bilin v) hdisj
    have hw : w ∈ H u ⊔ H v := htop ▸ trivial
    rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [map_add, T.swap23 u v w₁, hstep2 hw₁ v, zero_add, T.swap12 u v w₂, T.swap23 v u w₂, hstep2 hw₂ u]
  -- Step 4: Arbitrary `(u, v, w)` by splitting `v` inside `⊤`.
  refine LinearMap.ext fun u => LinearMap.ext fun v => LinearMap.ext fun w => ?_
  have hcod_top : finrank (ZMod 2) E - finrank (ZMod 2) (⊤ : Submodule (ZMod 2) E) ≤ s := by
    rw [finrank_top, Nat.sub_self]; exact Nat.zero_le s
  obtain ⟨y, z, hyz, hy_d, hz_d⟩ := exists_disjoint_span_split ω hrk ⊤ hcod_top u ⟨v, trivial⟩
  have hv_eq : v = y.1 + z.1 := congrArg Subtype.val hyz
  rw [hv_eq, map_add, LinearMap.add_apply, hstep3 (by rwa [inf_comm]), hstep3 (by rwa [inf_comm]), add_zero]; rfl

/-- **`[FRONT C FLAGSHIP — SHARP DEGREE-5 EXTERIOR KOSZUL RIGIDITY AT min_rank ≥ 6s + 2]`:**
For EVERY `s : ℕ`, EVERY finite-dimensional `𝔽₂`-vector space `E`, and EVERY tuple
`ω₁, …, ω_s ∈ Λ²(E)` whose every nonzero `𝔽₂`-linear combination has symplectic rank `≥ 6s + 2`,
EVERY degree-5 syzygy `∑_{i=1}^s ω_i ∧ τ_i = 0` in `Λ⁵(E)` (`τ_i ∈ Λ³(E)`) is Koszul-trivial:
there exists a symmetric matrix of 1-forms `A_{ij} = A_{ji} ∈ E*` with `τ_i = ∑_j A_{ij} ∧ ω_j`! -/
theorem exterior_5form_koszul_rigidity_on
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E) (τ : Fin s → Alt3FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      6 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (hsyz : IsFiveFormSyzygyOn ω τ) :
    IsFiveFormKoszulOn ω τ := by
  let H : E → Submodule (ZMod 2) E := fun v => ⨅ j : Fin s, LinearMap.ker ((ω j).bilin v)
  -- Step 1: On each `H v` (codim ≤ s, min_rank ≥ 4s + 2), Track 35's 4-form Koszul rigidity gives symmetric `α v`.
  have hloc_ex : ∀ v : E, ∃ α : Fin s → Fin s → ZMod 2,
      (∀ i j, α i j = α j i) ∧
      ∀ (i : Fin s) (y z : H v), (τ i).trilin v y.1 z.1 = ∑ j : Fin s, α i j * (ω j).bilin y.1 z.1 := fun v => by
    have hHv_cod : finrank (ZMod 2) E - finrank (ZMod 2) (H v) ≤ s := codim_iInf_ker_le (fun j => (ω j).bilin v)
    have hrk_Hv : ∀ c : Fin s → ZMod 2, c ≠ 0 →
        4 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ j : Fin s, c j • ((ω j).restrict (H v)).bilin)) := fun c hc => by
      have hres : (∑ j : Fin s, c j • ((ω j).restrict (H v)).bilin) = restrictBilin (∑ j : Fin s, c j • (ω j).bilin) (H v) :=
        LinearMap.ext fun x => LinearMap.ext fun y => by simp [Alt2FormOn.restrict, restrictBilin, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [hres]; have h1 := finrank_range_restrict_ge (∑ j : Fin s, c j • (ω j).bilin) (H v); have h2 := hrk c hc; omega
    have h4_Hv : IsFourFormSyzygyOn (fun i => (ω i).restrict (H v)) (fun i => ((τ i).contract v).restrict (H v)) := by
      intro w₁ w₂ w₃ w₄
      have h0 := hsyz v w₁.1 w₂.1 w₃.1 w₄.1
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hm : ∀ (w : H v), (ω i).bilin v w.1 = 0 := fun w => by
        have h : w.1 ∈ (⨅ j : Fin s, LinearMap.ker ((ω j).bilin v)) := w.2
        rw [Submodule.mem_iInf] at h; exact h i
      rw [wedge23EvalBilin_contraction_on_ker _ _ (hm w₁) (hm w₂) (hm w₃) (hm w₄)]; rfl
    obtain ⟨α, hsymm, hα⟩ := exterior_4form_koszul_rigidity_on
      (fun i => (ω i).restrict (H v)) (fun i => ((τ i).contract v).restrict (H v)) hrk_Hv h4_Hv
    refine ⟨α, hsymm, fun i y z => ?_⟩
    have h := LinearMap.congr_fun (LinearMap.congr_fun (hα i) y) z
    simpa [Alt2FormOn.restrict, restrictBilin, Alt3FormOn.contract, LinearMap.sum_apply, LinearMap.smul_apply] using h
  choose α hα_symm hα_eq using hloc_ex
  -- Step 2: Linearity of `v ↦ α v i j` by restricting to `H v ⊓ H w` (`codim ≤ 2s`, `min_rank ≥ 2s + 2 > 0`).
  have hα_add : ∀ (v w : E) (i j : Fin s), α (v + w) i j = α v i j + α w i j := fun v w i => by
    let Hvw : Submodule (ZMod 2) E := H v ⊓ H w
    have hHvw_cod : finrank (ZMod 2) E - finrank (ZMod 2) Hvw ≤ 2 * s := by
      have hle_eq : Hvw = ⨅ k : Fin (2 * s), LinearMap.ker (if h : k.1 < s then (ω ⟨k.1, h⟩).bilin v else (ω ⟨k.1 - s, by omega⟩).bilin w) := by
        ext x; simp only [Hvw, H, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
        exact ⟨fun ⟨hv, hw⟩ k => by split_ifs with hk; exact hv ⟨k.1, hk⟩; exact hw ⟨k.1 - s, by omega⟩,
          fun h => ⟨fun j => by have h1 := h ⟨j.1, by omega⟩; simp only [j.isLt, ↓reduceDIte] at h1; exact h1,
            fun j => by have h2 := h ⟨s + j.1, by omega⟩; have hnot : ¬ (s + j.1 < s) := by omega
                        simp only [hnot, ↓reduceDIte] at h2; rwa [show (⟨s + j.1 - s, by omega⟩ : Fin s) = j from Fin.ext (by dsimp only; omega)] at h2⟩⟩
      rw [hle_eq]; exact codim_iInf_ker_le _
    have hHvw_le_vw : Hvw ≤ H (v + w) := fun x hx => by
      rcases Submodule.mem_inf.mp hx with ⟨hv, hw⟩; rw [Submodule.mem_iInf] at hv hw ⊢; intro j
      change (ω j).bilin (v + w) x = 0; rw [map_add, LinearMap.add_apply, hv j, hw j, add_zero]
    let d : Fin s → ZMod 2 := fun j => α (v + w) i j + α v i j + α w i j
    have hd0 : d = 0 := by
      by_contra hne
      have hres_rk : 2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (restrictBilin (∑ j : Fin s, d j • (ω j).bilin) Hvw)) := by
        have h1 := finrank_range_restrict_ge (∑ j : Fin s, d j • (ω j).bilin) Hvw; have h2 := hrk d hne; omega
      have hzero : restrictBilin (∑ j : Fin s, d j • (ω j).bilin) Hvw = 0 := LinearMap.ext fun y => LinearMap.ext fun z => by
        have hLHS : restrictBilin (∑ j : Fin s, d j • (ω j).bilin) Hvw y z = ∑ j : Fin s, d j * (ω j).bilin y.1 z.1 := by
          simp [restrictBilin, LinearMap.sum_apply, LinearMap.smul_apply]
        rw [hLHS, LinearMap.zero_apply, LinearMap.zero_apply]
        have hsum : (∑ j : Fin s, d j * (ω j).bilin y.1 z.1) = (∑ j : Fin s, α (v + w) i j * (ω j).bilin y.1 z.1) +
            (∑ j : Fin s, α v i j * (ω j).bilin y.1 z.1) + (∑ j : Fin s, α w i j * (ω j).bilin y.1 z.1) := by
          simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by dsimp only [d]; ring
        rw [hsum, ← hα_eq (v + w) i ⟨y.1, hHvw_le_vw y.2⟩ ⟨z.1, hHvw_le_vw z.2⟩,
          ← hα_eq v i ⟨y.1, y.2.1⟩ ⟨z.1, z.2.1⟩, ← hα_eq w i ⟨y.1, y.2.2⟩ ⟨z.1, z.2.2⟩, map_add, LinearMap.add_apply, LinearMap.add_apply]
        have h2 : ((τ i).trilin v y.1 z.1 + (τ i).trilin w y.1 z.1) + (τ i).trilin v y.1 z.1 + (τ i).trilin w y.1 z.1 =
            ((τ i).trilin v y.1 z.1 + (τ i).trilin v y.1 z.1) + ((τ i).trilin w y.1 z.1 + (τ i).trilin w y.1 z.1) := by ring
        rw [h2, zmod2_add_self, zmod2_add_self, add_zero]
      rw [hzero, LinearMap.range_zero, finrank_bot] at hres_rk; omega
    intro j; have hdj : α (v + w) i j + α v i j + α w i j = 0 := congrFun hd0 j
    have h2 : α (v + w) i j + (α v i j + α v i j) + (α w i j + α w i j) = (α (v + w) i j + α v i j + α w i j) + (α v i j + α w i j) := by ring
    rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero, hdj, zero_add] at h2; exact h2
  have hα_zero : ∀ i j, α 0 i j = 0 := fun i j => by have h := hα_add 0 0 i j; rwa [add_zero, zmod2_add_self] at h
  let A : Fin s → Fin s → (E →ₗ[ZMod 2] ZMod 2) := fun i j =>
    ⟨⟨fun v => α v i j, fun v w => hα_add v w i j⟩, fun c v => by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [hα_zero]⟩
  -- Step 3: Kill the residual `R i = τ i + ∑ j, A i j ∧ ω j` via `local_vanish_3form_eq_zero`!
  refine ⟨A, fun i j => LinearMap.ext fun v => hα_symm v i j, fun i => ?_⟩
  let R : Alt3FormOn E :=
    { trilin := (τ i).trilin + ∑ j : Fin s, (wedge12ToAlt3 (A i j) (ω j)).trilin
      alt12 := fun x z => by
        simp only [LinearMap.add_apply, LinearMap.sum_apply, (τ i).alt12, zero_add]
        exact Finset.sum_eq_zero fun j _ => (wedge12ToAlt3 (A i j) (ω j)).alt12 x z
      alt23 := fun x y => by
        simp only [LinearMap.add_apply, LinearMap.sum_apply, (τ i).alt23, zero_add]
        exact Finset.sum_eq_zero fun j _ => (wedge12ToAlt3 (A i j) (ω j)).alt23 x y }
  have hR0 : R.trilin = 0 := local_vanish_3form_eq_zero ω (fun c hc => by have := hrk c hc; omega) R fun v y z hy hz => by
    dsimp only [R]; simp only [LinearMap.add_apply, LinearMap.sum_apply]
    have hsum : (∑ j : Fin s, (wedge12ToAlt3 (A i j) (ω j)).trilin v y z) = ∑ j : Fin s, α v i j * (ω j).bilin y z := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hvy : (ω j).bilin v y = 0 := by rw [Submodule.mem_iInf] at hy; exact hy j
      have hvz : (ω j).bilin v z = 0 := by rw [Submodule.mem_iInf] at hz; exact hz j
      change wedge12Eval (A i j) (ω j).bilin v y z = α v i j * (ω j).bilin y z
      unfold wedge12Eval; rw [hvy, hvz]; change α v i j * (ω j).bilin y z + A i j y * 0 + A i j z * 0 = _; ring
    rw [hsum, hα_eq v i ⟨y, hy⟩ ⟨z, hz⟩, zmod2_add_self]
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
  have h := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hR0 x) y) z
  simp only [R, LinearMap.add_apply, LinearMap.zero_apply] at h
  calc (τ i).trilin x y z = ((τ i).trilin x y z + (∑ j : Fin s, (wedge12ToAlt3 (A i j) (ω j)).trilin) x y z) +
        (∑ j : Fin s, (wedge12ToAlt3 (A i j) (ω j)).trilin) x y z := by rw [add_assoc, zmod2_add_self, add_zero]
    _ = (∑ j : Fin s, (wedge12ToAlt3 (A i j) (ω j)).trilin) x y z := by rw [h, zero_add]

/-- **`[FRONT C — SHARP s = 1 HARD LEFSCHETZ / DEGREE-5 RIGIDITY AT RANK ≥ 8]`:** -/
theorem exterior_5form_koszul_rigidity_s1
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (ω : Alt2FormOn E) (τ : Alt3FormOn E)
    (hrk : 8 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin))
    (hsyz : ∀ v₁ v₂ v₃ v₄ v₅ : E, wedge23EvalBilin ω.bilin τ.trilin v₁ v₂ v₃ v₄ v₅ = 0) :
    ∃ α : E →ₗ[ZMod 2] ZMod 2, τ.trilin = (wedge12ToAlt3 α ω).trilin := by
  have hrk1 : ∀ c : Fin 1 → ZMod 2, c ≠ 0 →
      6 * 1 + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin 1, c i • (![ω] i).bilin)) := fun c hc => by
    have hc1 : c 0 = 1 := (zmod2_eq_zero_or_one (c 0)).resolve_left fun h0 => hc (funext fun i => by fin_cases i; exact h0)
    have hsum : (∑ i : Fin 1, c i • (![ω] i).bilin) = ω.bilin := by rw [Fin.sum_univ_one, hc1, one_smul]; rfl
    rw [hsum]; exact hrk
  obtain ⟨A, _, hA⟩ := exterior_5form_koszul_rigidity_on ![ω] ![τ] hrk1 fun v₁ v₂ v₃ v₄ v₅ => by
    rw [Fin.sum_univ_one]; exact hsyz v₁ v₂ v₃ v₄ v₅
  exact ⟨A 0 0, by simpa [Fin.sum_univ_one] using hA 0⟩

/-- **`[FRONT C — SHARP s = 2 DEGREE-5 KOSZUL RIGIDITY AT min_rank ≥ 14]`:** -/
theorem exterior_5form_koszul_rigidity_s2
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (ω₁ ω₂ : Alt2FormOn E) (τ₁ τ₂ : Alt3FormOn E)
    (hrk1 : 14 ≤ finrank (ZMod 2) (LinearMap.range ω₁.bilin))
    (hrk2 : 14 ≤ finrank (ZMod 2) (LinearMap.range ω₂.bilin))
    (hrk12 : 14 ≤ finrank (ZMod 2) (LinearMap.range (ω₁.bilin + ω₂.bilin)))
    (hsyz : IsFiveFormSyzygyOn ![ω₁, ω₂] ![τ₁, τ₂]) :
    IsFiveFormKoszulOn ![ω₁, ω₂] ![τ₁, τ₂] :=
  exterior_5form_koszul_rigidity_on ![ω₁, ω₂] ![τ₁, τ₂] (fun c hc => by
    rw [Fin.sum_univ_two]
    rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;> rcases zmod2_eq_zero_or_one (c 1) with h1 | h1
    · exact absurd (funext fun i => by fin_cases i <;> assumption) hc
    · have hsum : c 0 • (![ω₁, ω₂] 0).bilin + c 1 • (![ω₁, ω₂] 1).bilin = ω₂.bilin := by
        rw [h0, h1, zero_smul, one_smul, zero_add]; rfl
      rw [hsum]; exact hrk2
    · have hsum : c 0 • (![ω₁, ω₂] 0).bilin + c 1 • (![ω₁, ω₂] 1).bilin = ω₁.bilin := by
        rw [h0, h1, zero_smul, one_smul, add_zero]; rfl
      rw [hsum]; exact hrk1
    · have hsum : c 0 • (![ω₁, ω₂] 0).bilin + c 1 • (![ω₁, ω₂] 1).bilin = ω₁.bilin + ω₂.bilin := by
        rw [h0, h1, one_smul, one_smul]; rfl
      rw [hsum]; exact hrk12) hsyz

private lemma card_upper_tri (s : ℕ) :
    Fintype.card { p : Fin s × Fin s // p.1 ≤ p.2 } = s * (s + 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
      let e : { p : Fin (s + 1) × Fin (s + 1) // p.1 ≤ p.2 } ≃
          { p : Fin s × Fin s // p.1 ≤ p.2 } ⊕ Fin (s + 1) :=
        { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
            if hj : j.1 < s then Sum.inl ⟨(⟨i.1, lt_of_le_of_lt hij hj⟩, ⟨j.1, hj⟩), hij⟩ else Sum.inr i
          invFun := fun
            | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨(i.castSucc, j.castSucc), hij⟩
            | Sum.inr i => ⟨(i, Fin.last s), Fin.le_last i⟩
          left_inv := fun ⟨⟨i, j⟩, hij⟩ => by
            by_cases hj : j.1 < s
            · simp [hj]
            · have hjeq : j = Fin.last s := Fin.ext (by have := j.isLt; dsimp only [Fin.last]; omega)
              simp [hjeq]
          right_inv := fun
            | Sum.inl ⟨⟨i, j⟩, hij⟩ => by simp [j.isLt]
            | Sum.inr i => by simp }
      rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin]
      have hev : 2 ∣ s * (s + 1) := by
        rcases Nat.even_or_odd s with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * (2 * r + 1), by rw [hr]; ring⟩
        · exact ⟨(2 * r + 1) * (r + 1), by rw [hr]; ring⟩
      have hmul : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by ring
      omega

/-- **`[FRONT C — EXACT SYZYGY SPACE DIMENSION FORMULA AT min_rank ≥ 6s + 2]`:**
Whenever `min_rank(ω) ≥ 6s + 2`, the entire 5-form syzygy space has exact `𝔽₂`-dimension
`dim(E) · s(s + 1)/2` (bijectively parameterized by symmetric `s × s` matrices of 1-forms `A_{ij} ∈ E*`). -/
theorem finrank_fiveFormSyzygySubmodule_eq
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      6 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) :
    finrank (ZMod 2) (fiveFormSyzygySubmodule ω) = finrank (ZMod 2) E * (s * (s + 1) / 2) := by
  let Idx := { p : Fin s × Fin s // p.1 ≤ p.2 }
  let symMat : (Idx → (E →ₗ[ZMod 2] ZMod 2)) → Fin s → Fin s → (E →ₗ[ZMod 2] ZMod 2) := fun B i j =>
    if h : i ≤ j then B ⟨(i, j), h⟩ else B ⟨(j, i), le_of_not_ge h⟩
  have hsym_add : ∀ B₁ B₂ i j, symMat (B₁ + B₂) i j = symMat B₁ i j + symMat B₂ i j := fun _ _ _ _ => by dsimp only [symMat]; split_ifs <;> rfl
  have hsym_smul : ∀ (c : ZMod 2) B i j, symMat (c • B) i j = c • symMat B i j := fun _ _ _ _ => by dsimp only [symMat]; split_ifs <;> rfl
  have hsym_sym : ∀ B i j, symMat B i j = symMat B j i := fun B i j => by
    dsimp only [symMat]; by_cases h : i ≤ j
    · by_cases h' : j ≤ i; · have heq : i = j := le_antisymm h h'; subst heq; simp
      · simp [h, h']
    · simp [h, le_of_not_ge h]
  have hmem : ∀ B, (fun i => ∑ j : Fin s, (wedge12ToAlt3 (symMat B i j) (ω j)).trilin) ∈ fiveFormSyzygySubmodule ω := fun B =>
    ⟨fun _ x z => by simp only [LinearMap.sum_apply]; exact Finset.sum_eq_zero fun j _ => (wedge12ToAlt3 _ (ω j)).alt12 x z,
     fun _ x y => by simp only [LinearMap.sum_apply]; exact Finset.sum_eq_zero fun j _ => (wedge12ToAlt3 _ (ω j)).alt23 x y,
     isFiveFormSyzygyOn_of_koszul (τ := fun i => ⟨∑ j : Fin s, (wedge12ToAlt3 (symMat B i j) (ω j)).trilin,
       fun x z => by simp only [LinearMap.sum_apply]; exact Finset.sum_eq_zero fun j _ => (wedge12ToAlt3 _ (ω j)).alt12 x z,
       fun x y => by simp only [LinearMap.sum_apply]; exact Finset.sum_eq_zero fun j _ => (wedge12ToAlt3 _ (ω j)).alt23 x y⟩) ⟨symMat B, hsym_sym B, fun _ => rfl⟩⟩
  let Ψ : (Idx → (E →ₗ[ZMod 2] ZMod 2)) →ₗ[ZMod 2] fiveFormSyzygySubmodule ω :=
    { toFun := fun B => ⟨fun i => ∑ j : Fin s, (wedge12ToAlt3 (symMat B i j) (ω j)).trilin, hmem B⟩
      map_add' := fun B₁ B₂ => Subtype.ext <| funext fun i => LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => by
        simp only [Submodule.coe_add, Pi.add_apply, LinearMap.sum_apply, LinearMap.add_apply, hsym_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          change wedge12Eval (symMat B₁ i j + symMat B₂ i j) (ω j).bilin x y z = wedge12Eval (symMat B₁ i j) (ω j).bilin x y z + wedge12Eval (symMat B₂ i j) (ω j).bilin x y z
          unfold wedge12Eval; simp only [LinearMap.add_apply]; ring
      map_smul' := fun c B => Subtype.ext <| funext fun i => LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => by
        simp only [SetLike.val_smul, Pi.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hsym_smul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun j _ => by
          change wedge12Eval (c • symMat B i j) (ω j).bilin x y z = c * wedge12Eval (symMat B i j) (ω j).bilin x y z
          unfold wedge12Eval; simp only [LinearMap.smul_apply, smul_eq_mul]; ring }
  have hinj : Function.Injective Ψ := fun B₁ B₂ hEq => by
    have hdiff : Ψ (B₁ + B₂) = 0 := by rw [map_add, hEq]; have h2 := add_smul (1 : ZMod 2) (1 : ZMod 2) (Ψ B₂); rw [show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul, one_smul] at h2; exact h2.symm
    have hB0 : ∀ (p : Idx) (v : E), (B₁ + B₂) p v = 0 := fun ⟨⟨i, j⟩, hij⟩ v => by
      let Hv : Submodule (ZMod 2) E := ⨅ k : Fin s, LinearMap.ker ((ω k).bilin v)
      have hHv_cod : finrank (ZMod 2) E - finrank (ZMod 2) Hv ≤ s := codim_iInf_ker_le _
      let c : Fin s → ZMod 2 := fun k => symMat (B₁ + B₂) i k v
      have hc0 : c = 0 := by
        by_contra hne
        have hrk_Hv : 4 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (restrictBilin (∑ k : Fin s, c k • (ω k).bilin) Hv)) := by
          have h1 := finrank_range_restrict_ge (∑ k : Fin s, c k • (ω k).bilin) Hv; have h2 := hrk c hne; omega
        have hres0 : restrictBilin (∑ k : Fin s, c k • (ω k).bilin) Hv = 0 := LinearMap.ext fun y => LinearMap.ext fun z => by
          have hval := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun (congrFun (congrArg Subtype.val hdiff) i) v) y.1) z.1
          simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero, Pi.zero_apply, LinearMap.sum_apply, LinearMap.zero_apply] at hval
          have heq_sum : (∑ k : Fin s, (wedge12ToAlt3 (symMat (B₁ + B₂) i k) (ω k)).trilin v y.1 z.1) = ∑ k : Fin s, c k * (ω k).bilin y.1 z.1 :=
            Finset.sum_congr rfl fun k _ => by
              have hy : (ω k).bilin v y.1 = 0 := by have h := y.2; rw [Submodule.mem_iInf] at h; exact h k
              have hz : (ω k).bilin v z.1 = 0 := by have h := z.2; rw [Submodule.mem_iInf] at h; exact h k
              change wedge12Eval _ _ _ _ _ = _; unfold wedge12Eval; rw [hy, hz]; dsimp only [c]; ring
          have hLHS : restrictBilin (∑ k : Fin s, c k • (ω k).bilin) Hv y z = ∑ k : Fin s, c k * (ω k).bilin y.1 z.1 := by simp [restrictBilin, LinearMap.sum_apply, LinearMap.smul_apply]
          rw [hLHS, LinearMap.zero_apply, LinearMap.zero_apply, ← heq_sum]; exact hval
        rw [hres0, LinearMap.range_zero, finrank_bot] at hrk_Hv; omega
      simpa [c, symMat, hij] using congrFun hc0 j
    funext p; exact LinearMap.ext fun v => by
      have h0 : B₁ p v + B₂ p v = 0 := hB0 p v
      calc B₁ p v = (B₁ p v + B₂ p v) + B₂ p v := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = B₂ p v := by rw [h0, zero_add]
  have hsurj : Function.Surjective Ψ := fun ⟨T, hT1, hT2, hT3⟩ => by
    obtain ⟨A, hsymm, hA⟩ := exterior_5form_koszul_rigidity_on ω (fun i => ⟨T i, hT1 i, hT2 i⟩) hrk hT3
    refine ⟨fun p => A p.1.1 p.1.2, Subtype.ext <| funext fun i => ?_⟩
    have hAi : T i = ∑ j : Fin s, (wedge12ToAlt3 (A i j) (ω j)).trilin := hA i
    change ∑ j : Fin s, (wedge12ToAlt3 (symMat (fun p => A p.1.1 p.1.2) i j) (ω j)).trilin = T i
    rw [hAi]; refine Finset.sum_congr rfl fun j _ => ?_
    have hsym_eq : symMat (fun p => A p.1.1 p.1.2) i j = A i j := by
      dsimp only [symMat]; split_ifs with h; · rfl
      · exact hsymm j i
    rw [hsym_eq]
  have heq_dim := (LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩).finrank_eq.symm
  rw [heq_dim, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Subspace.dual_finrank_eq, card_upper_tri, mul_comm]

/-! ### 3.3 Universal Galois Obstruction Family `𝔽_{2^s}^6` at Exact `min_rank = 6s` -/

private def wedge23K {K V : Type*} [Field K] (B : V → V → K) (T : V → V → V → K) (v₁ v₂ v₃ v₄ v₅ : V) : K :=
  B v₁ v₂ * T v₃ v₄ v₅ + B v₁ v₃ * T v₂ v₄ v₅ + B v₁ v₄ * T v₂ v₃ v₅ + B v₁ v₅ * T v₂ v₃ v₄ +
  B v₂ v₃ * T v₁ v₄ v₅ + B v₂ v₄ * T v₁ v₃ v₅ + B v₂ v₅ * T v₁ v₃ v₄ +
  B v₃ v₄ * T v₁ v₂ v₅ + B v₃ v₅ * T v₁ v₂ v₄ + B v₄ v₅ * T v₁ v₂ v₃

/-- Characteristic-2 vanishing: `(p ∧ q) ∧ (p ∧ M) = 0` in `Λ⁵` for any symmetric `M` over `CharP K 2`. -/
private lemma wedge23_shared_coord_zero {K : Type*} [Field K] [CharP K 2] {V : Type*}
    (p q : V → K) (M : V → V → K) (v₁ v₂ v₃ v₄ v₅ : V) :
    wedge23K (fun x y => p x * q y + q x * p y) (fun x y z => p x * M y z + p y * M x z + p z * M x y) v₁ v₂ v₃ v₄ v₅ = 0 := by
  have hfactor : wedge23K (fun x y => p x * q y + q x * p y) (fun x y z => p x * M y z + p y * M x z + p z * M x y) v₁ v₂ v₃ v₄ v₅ =
      2 * (p v₁ * p v₂ * (q v₃ * M v₄ v₅ + q v₄ * M v₃ v₅ + q v₅ * M v₃ v₄) +
      p v₁ * p v₃ * (q v₂ * M v₄ v₅ + q v₄ * M v₂ v₅ + q v₅ * M v₂ v₄) +
      p v₁ * p v₄ * (q v₂ * M v₃ v₅ + q v₃ * M v₂ v₅ + q v₅ * M v₂ v₃) +
      p v₁ * p v₅ * (q v₂ * M v₃ v₄ + q v₃ * M v₂ v₄ + q v₄ * M v₂ v₃) +
      p v₂ * p v₃ * (q v₁ * M v₄ v₅ + q v₄ * M v₁ v₅ + q v₅ * M v₁ v₄) +
      p v₂ * p v₄ * (q v₁ * M v₃ v₅ + q v₃ * M v₁ v₅ + q v₅ * M v₁ v₃) +
      p v₂ * p v₅ * (q v₁ * M v₃ v₄ + q v₃ * M v₁ v₄ + q v₄ * M v₁ v₃) +
      p v₃ * p v₄ * (q v₁ * M v₂ v₅ + q v₂ * M v₁ v₅ + q v₅ * M v₁ v₂) +
      p v₃ * p v₅ * (q v₁ * M v₂ v₄ + q v₂ * M v₁ v₄ + q v₄ * M v₁ v₂) +
      p v₄ * p v₅ * (q v₁ * M v₂ v₃ + q v₂ * M v₁ v₃ + q v₃ * M v₁ v₂)) := by unfold wedge23K; ring
  rw [hfactor, CharTwo.two_eq_zero, zero_mul]

/-- On `K^6` (`CharP K 2`), `Ω = X₀∧X₁ + X₂∧X₃ + X₄∧X₅` and `Τ = X₀∧X₂∧X₄` satisfy `Ω ∧ Τ = 0` in `Λ⁵_K(K^6)`. -/
private lemma galois_deg5_omega_wedge_tau_zero {K : Type*} [Field K] [CharP K 2] (v₁ v₂ v₃ v₄ v₅ : Fin 6 → K) :
    wedge23K (fun x y => x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 + x 4 * y 5 + x 5 * y 4)
      (fun x y z => x 0 * (y 2 * z 4 + y 4 * z 2) + x 2 * (y 0 * z 4 + y 4 * z 0) + x 4 * (y 0 * z 2 + y 2 * z 0))
      v₁ v₂ v₃ v₄ v₅ = 0 := by
  let B₀ : (Fin 6 → K) → (Fin 6 → K) → K := fun x y => x 0 * y 1 + x 1 * y 0
  let B₂ : (Fin 6 → K) → (Fin 6 → K) → K := fun x y => x 2 * y 3 + x 3 * y 2
  let B₄ : (Fin 6 → K) → (Fin 6 → K) → K := fun x y => x 4 * y 5 + x 5 * y 4
  let Τ : (Fin 6 → K) → (Fin 6 → K) → (Fin 6 → K) → K := fun x y z =>
    x 0 * (y 2 * z 4 + y 4 * z 2) + x 2 * (y 0 * z 4 + y 4 * z 0) + x 4 * (y 0 * z 2 + y 2 * z 0)
  have hsplit : wedge23K (fun x y => x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 + x 4 * y 5 + x 5 * y 4) Τ v₁ v₂ v₃ v₄ v₅ =
      wedge23K B₀ Τ v₁ v₂ v₃ v₄ v₅ + wedge23K B₂ Τ v₁ v₂ v₃ v₄ v₅ + wedge23K B₄ Τ v₁ v₂ v₃ v₄ v₅ := by
    unfold wedge23K B₀ B₂ B₄; ring
  have hT0 : Τ = fun x y z => x 0 * (y 2 * z 4 + y 4 * z 2) + y 0 * (x 2 * z 4 + x 4 * z 2) + z 0 * (x 2 * y 4 + x 4 * y 2) :=
    funext fun _ => funext fun _ => funext fun _ => by dsimp only [Τ]; ring
  have hT2 : Τ = fun x y z => x 2 * (y 0 * z 4 + y 4 * z 0) + y 2 * (x 0 * z 4 + x 4 * z 0) + z 2 * (x 0 * y 4 + x 4 * y 0) :=
    funext fun _ => funext fun _ => funext fun _ => by dsimp only [Τ]; ring
  have hT4 : Τ = fun x y z => x 4 * (y 0 * z 2 + y 2 * z 0) + y 4 * (x 0 * z 2 + x 2 * z 0) + z 4 * (x 0 * y 2 + x 2 * y 0) :=
    funext fun _ => funext fun _ => funext fun _ => by dsimp only [Τ]; ring
  have h0 : wedge23K B₀ Τ v₁ v₂ v₃ v₄ v₅ = 0 := by rw [hT0]; exact wedge23_shared_coord_zero (fun x : Fin 6 → K => x 0) (fun x => x 1) (fun x y => x 2 * y 4 + x 4 * y 2) v₁ v₂ v₃ v₄ v₅
  have h2 : wedge23K B₂ Τ v₁ v₂ v₃ v₄ v₅ = 0 := by rw [hT2]; exact wedge23_shared_coord_zero (fun x : Fin 6 → K => x 2) (fun x => x 3) (fun x y => x 0 * y 4 + x 4 * y 0) v₁ v₂ v₃ v₄ v₅
  have h4 : wedge23K B₄ Τ v₁ v₂ v₃ v₄ v₅ = 0 := by rw [hT4]; exact wedge23_shared_coord_zero (fun x : Fin 6 → K => x 4) (fun x => x 5) (fun x y => x 0 * y 2 + x 2 * y 0) v₁ v₂ v₃ v₄ v₅
  rw [hsplit, h0, h2, h4, add_zero, add_zero]

/-- Coordinate-free Galois obstruction on `K^6` (`[K : 𝔽₂] = s`): full rank `6s`, 5-form syzygy, non-Koszul! -/
private lemma galois_deg5_obstruction_on_field_space
    (K : Type*) [Field K] [CharP K 2] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (s : ℕ) (hs : 1 ≤ s) (hdim : finrank (ZMod 2) K = s) :
    ∃ (ωV : Fin s → Alt2FormOn (Fin 6 → K)) (τV : Fin s → Alt3FormOn (Fin 6 → K)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ωV i).bilin)) = 6 * s) ∧
      IsFiveFormSyzygyOn ωV τV ∧ ¬ IsFiveFormKoszulOn ωV τV := by
  let b : Module.Basis (Fin s) (ZMod 2) K := (Module.finBasis (ZMod 2) K).reindex (finCongr hdim)
  let k₀ : Fin s := ⟨0, hs⟩; let tr : K →ₗ[ZMod 2] ZMod 2 := b.coord k₀
  have hV_dim : finrank (ZMod 2) (Fin 6 → K) = 6 * s := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hdim]
  let Ω : (Fin 6 → K) → (Fin 6 → K) → K := fun x y => x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 + x 4 * y 5 + x 5 * y 4
  let Τ : (Fin 6 → K) → (Fin 6 → K) → (Fin 6 → K) → K := fun x y z =>
    x 0 * (y 2 * z 4 + y 4 * z 2) + x 2 * (y 0 * z 4 + y 4 * z 0) + x 4 * (y 0 * z 2 + y 2 * z 0)
  have hΩa1 : ∀ x₁ x₂ y, Ω (x₁ + x₂) y = Ω x₁ y + Ω x₂ y := fun _ _ _ => by simp only [Ω, Pi.add_apply]; ring
  have hΩa2 : ∀ x y₁ y₂, Ω x (y₁ + y₂) = Ω x y₁ + Ω x y₂ := fun _ _ _ => by simp only [Ω, Pi.add_apply]; ring
  have hΩs1 : ∀ (c : ZMod 2) x y, Ω (c • x) y = c • Ω x y := fun c _ _ => by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [Ω]
  have hΩs2 : ∀ (c : ZMod 2) x y, Ω x (c • y) = c • Ω x y := fun c _ _ => by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [Ω]
  have hΩ_alt : ∀ x, Ω x x = 0 := fun x => by
    have h : Ω x x = (x 0 * x 1 + x 0 * x 1) + (x 2 * x 3 + x 2 * x 3) + (x 4 * x 5 + x 4 * x 5) := by dsimp only [Ω]; ring
    rw [h]; simp [CharTwo.add_self_eq_zero]
  have hΤ_alt12 : ∀ x z, Τ x x z = 0 := fun x z => by
    have h : Τ x x z = (x 0 * x 2 * z 4 + x 0 * x 2 * z 4) + (x 0 * x 4 * z 2 + x 0 * x 4 * z 2) + (x 2 * x 4 * z 0 + x 2 * x 4 * z 0) := by dsimp only [Τ]; ring
    rw [h]; simp [CharTwo.add_self_eq_zero]
  have hΤ_alt23 : ∀ x y, Τ x y y = 0 := fun x y => by
    have h : Τ x y y = x 0 * (y 2 * y 4 + y 2 * y 4) + x 2 * (y 0 * y 4 + y 0 * y 4) + x 4 * (y 0 * y 2 + y 0 * y 2) := by dsimp only [Τ]; ring
    rw [h]; simp [CharTwo.add_self_eq_zero]
  let ωV : Fin s → Alt2FormOn (Fin 6 → K) := fun i =>
    { bilin :=
        { toFun := fun x =>
            { toFun := fun y => b.coord i (Ω x y)
              map_add' := fun _ _ => by rw [hΩa2, map_add]
              map_smul' := fun _ _ => by rw [hΩs2, map_smul]; rfl }
          map_add' := fun _ _ => LinearMap.ext fun _ => by change b.coord i (Ω _ _) = _; rw [hΩa1, map_add]; rfl
          map_smul' := fun _ _ => LinearMap.ext fun _ => by change b.coord i (Ω _ _) = _; rw [hΩs1, map_smul]; rfl }
      alt := fun x => by change b.coord i (Ω x x) = 0; rw [hΩ_alt, map_zero] }
  let τV : Fin s → Alt3FormOn (Fin 6 → K) := fun i =>
    { trilin :=
        { toFun := fun x =>
            { toFun := fun y =>
                { toFun := fun z => tr (b i * Τ x y z)
                  map_add' := fun z₁ z₂ => by have h : Τ x y (z₁ + z₂) = Τ x y z₁ + Τ x y z₂ := by simp only [Τ, Pi.add_apply]; ring
                                              rw [h, mul_add, map_add]
                  map_smul' := fun c z => by have h : Τ x y (c • z) = c • Τ x y z := by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [Τ]
                                             rw [h, Algebra.mul_smul_comm, map_smul]; rfl }
              map_add' := fun y₁ y₂ => LinearMap.ext fun z => by
                have h : Τ x (y₁ + y₂) z = Τ x y₁ z + Τ x y₂ z := by simp only [Τ, Pi.add_apply]; ring
                change tr (b i * Τ x (y₁ + y₂) z) = tr (b i * Τ x y₁ z) + tr (b i * Τ x y₂ z); rw [h, mul_add, map_add]
              map_smul' := fun c y => LinearMap.ext fun z => by
                have h : Τ x (c • y) z = c • Τ x y z := by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [Τ]
                change tr (b i * Τ x (c • y) z) = c * tr (b i * Τ x y z); rw [h, Algebra.mul_smul_comm, map_smul]; rfl }
          map_add' := fun x₁ x₂ => LinearMap.ext fun y => LinearMap.ext fun z => by
            have h : Τ (x₁ + x₂) y z = Τ x₁ y z + Τ x₂ y z := by simp only [Τ, Pi.add_apply]; ring
            change tr (b i * Τ (x₁ + x₂) y z) = tr (b i * Τ x₁ y z) + tr (b i * Τ x₂ y z); rw [h, mul_add, map_add]
          map_smul' := fun c x => LinearMap.ext fun y => LinearMap.ext fun z => by
            have h : Τ (c • x) y z = c • Τ x y z := by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [Τ]
            change tr (b i * Τ (c • x) y z) = c * tr (b i * Τ x y z); rw [h, Algebra.mul_smul_comm, map_smul]; rfl }
      alt12 := fun x z => by change tr (b i * Τ x x z) = 0; rw [hΤ_alt12, mul_zero, map_zero]
      alt23 := fun x y => by change tr (b i * Τ x y y) = 0; rw [hΤ_alt23, mul_zero, map_zero] }
  have hrkV : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ωV i).bilin)) = 6 * s := fun c hc => by
    let φ : K →ₗ[ZMod 2] ZMod 2 := ∑ i : Fin s, c i • b.coord i
    have ⟨i₀, hi₀⟩ : ∃ i₀, c i₀ ≠ 0 := by by_contra h; push Not at h; exact hc (funext h)
    have hz : φ (b i₀) = 1 := by
      dsimp only [φ]; rw [LinearMap.sum_apply, Finset.sum_eq_single i₀]
      · simp [b.coord_apply, (zmod2_eq_zero_or_one (c i₀)).resolve_left hi₀]
      · intro j _ hji; simp [b.coord_apply, b.repr_self, Ne.symm hji]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    have hker_bot : LinearMap.ker (∑ i : Fin s, c i • (ωV i).bilin) = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
      have hx0 : ∀ y : Fin 6 → K, φ (Ω x y) = 0 := fun y => by
        have h := LinearMap.congr_fun hx y; simpa [φ, ωV, LinearMap.sum_apply, LinearMap.smul_apply] using h
      let mate : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
      have hΩ_single : ∀ (idx : Fin 6) (a : K), Ω x (Pi.single (mate idx) a) = x idx * a := fun idx _ => by fin_cases idx <;> simp [Ω, mate]
      funext idx; by_contra hne
      have h := hx0 (Pi.single (mate idx) ((x idx)⁻¹ * b i₀))
      rw [hΩ_single idx, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, hz] at h; exact one_ne_zero h
    have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, c i • (ωV i).bilin)
    rw [hker_bot, finrank_bot, add_zero, hV_dim] at hrn; exact hrn
  have hprod_id : ∀ a d : K, ∑ i : Fin s, b.coord i a * tr (b i * d) = tr (a * d) := fun a d => by
    conv_rhs => rw [← b.sum_repr a, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]; rfl
  have hsyzV : IsFiveFormSyzygyOn ωV τV := fun v₁ v₂ v₃ v₄ v₅ => by
    unfold wedge23EvalBilin; simp only [Finset.sum_add_distrib]
    change (∑ i : Fin s, b.coord i (Ω v₁ v₂) * tr (b i * Τ v₃ v₄ v₅)) + (∑ i : Fin s, b.coord i (Ω v₁ v₃) * tr (b i * Τ v₂ v₄ v₅)) +
      (∑ i : Fin s, b.coord i (Ω v₁ v₄) * tr (b i * Τ v₂ v₃ v₅)) + (∑ i : Fin s, b.coord i (Ω v₁ v₅) * tr (b i * Τ v₂ v₃ v₄)) +
      (∑ i : Fin s, b.coord i (Ω v₂ v₃) * tr (b i * Τ v₁ v₄ v₅)) + (∑ i : Fin s, b.coord i (Ω v₂ v₄) * tr (b i * Τ v₁ v₃ v₅)) +
      (∑ i : Fin s, b.coord i (Ω v₂ v₅) * tr (b i * Τ v₁ v₃ v₄)) + (∑ i : Fin s, b.coord i (Ω v₃ v₄) * tr (b i * Τ v₁ v₂ v₅)) +
      (∑ i : Fin s, b.coord i (Ω v₃ v₅) * tr (b i * Τ v₁ v₂ v₄)) + (∑ i : Fin s, b.coord i (Ω v₄ v₅) * tr (b i * Τ v₁ v₂ v₃)) = 0
    simp_rw [hprod_id, ← map_add]
    have h0 := galois_deg5_omega_wedge_tau_zero v₁ v₂ v₃ v₄ v₅
    unfold wedge23K at h0; rw [h0, map_zero]
  have hnotKoszulV : ¬ IsFiveFormKoszulOn ωV τV := by
    rintro ⟨A, _, hA⟩
    let e₀ : Fin 6 → K := Pi.single 0 1; let e₂ : Fin 6 → K := Pi.single 2 1; let e₄ : Fin 6 → K := Pi.single 4 1
    have hval := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun (hA k₀) e₀) e₂) e₄
    have hLHS : (τV k₀).trilin e₀ e₂ e₄ = 1 := by
      change tr (b k₀ * Τ e₀ e₂ e₄) = 1; have hΤ1 : Τ e₀ e₂ e₄ = 1 := by simp [Τ, e₀, e₂, e₄]
      rw [hΤ1, mul_one]; simp [tr, b.coord_apply]
    have hΩ02 : Ω e₀ e₂ = 0 := by simp [Ω, e₀, e₂]
    have hΩ04 : Ω e₀ e₄ = 0 := by simp [Ω, e₀, e₄]
    have hΩ24 : Ω e₂ e₄ = 0 := by simp [Ω, e₂, e₄]
    have hRHS : (∑ j : Fin s, (wedge12ToAlt3 (A k₀ j) (ωV j)).trilin) e₀ e₂ e₄ = 0 := by
      simp only [LinearMap.sum_apply]; refine Finset.sum_eq_zero fun j _ => ?_
      change A k₀ j e₀ * b.coord j (Ω e₂ e₄) + A k₀ j e₂ * b.coord j (Ω e₀ e₄) + A k₀ j e₄ * b.coord j (Ω e₀ e₂) = 0
      rw [hΩ24, hΩ04, hΩ02, map_zero]; ring
    rw [hLHS, hRHS] at hval; exact one_ne_zero hval
  exact ⟨ωV, τV, hrkV, hsyzV, hnotKoszulV⟩

/-- **`[FRONT C FLAGSHIP SHARPNESS — UNIVERSAL GALOIS OBSTRUCTION FAMILY 𝔽_{2^s}^6]`:**
For **EVERY** `s ≥ 1`, over `𝔽₂^{6s} ≅ 𝔽_{2^s}^6`, there exist `ω : Fin s → Alt2FormOn (Fin (6 * s) → ZMod 2)`
and `τ : Fin s → Alt3FormOn (Fin (6 * s) → ZMod 2)` such that:
1. EVERY nonzero `𝔽₂`-linear combination `∑ i, c i • ω i` has full symplectic rank **`6 * s`**,
2. `IsFiveFormSyzygyOn ω τ` holds (`∑_i ω_i ∧ τ_i = 0` in `Λ⁵`), and
3. `¬ IsFiveFormKoszulOn ω τ` holds! -/
theorem galois_deg5_obstruction_family_general_s (s : ℕ) (hs : 1 ≤ s) :
    ∃ (ω : Fin s → Alt2FormOn (Fin (6 * s) → ZMod 2)) (τ : Fin s → Alt3FormOn (Fin (6 * s) → ZMod 2)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) = 6 * s) ∧
      IsFiveFormSyzygyOn ω τ ∧ ¬ IsFiveFormKoszulOn ω τ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK_dim : finrank (ZMod 2) (GaloisField 2 s) = s := GaloisField.finrank 2 (by omega)
  have hV_dim : finrank (ZMod 2) (Fin 6 → GaloisField 2 s) = 6 * s := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hK_dim]
  obtain ⟨ωV, τV, hrkV, hsyzV, hnkV⟩ := galois_deg5_obstruction_on_field_space (GaloisField 2 s) s hs hK_dim
  let eV : (Fin 6 → GaloisField 2 s) ≃ₗ[ZMod 2] (Fin (6 * s) → ZMod 2) := finEquivOfFinrankEq hV_dim
  let tr2 : Alt2FormOn (Fin 6 → GaloisField 2 s) → Alt2FormOn (Fin (6 * s) → ZMod 2) := fun F =>
    ⟨⟨⟨fun x => (F.bilin (eV.symm x)).comp eV.symm.toLinearMap,
      fun _ _ => LinearMap.ext fun _ => by simp [map_add]⟩,
      fun _ _ => LinearMap.ext fun _ => by simp [map_smul]⟩, fun x => F.alt (eV.symm x)⟩
  let tr3 : Alt3FormOn (Fin 6 → GaloisField 2 s) → Alt3FormOn (Fin (6 * s) → ZMod 2) := fun F =>
    ⟨⟨⟨fun x => ⟨⟨fun y => (F.trilin (eV.symm x) (eV.symm y)).comp eV.symm.toLinearMap,
      fun _ _ => LinearMap.ext fun _ => by simp [map_add]⟩, fun _ _ => LinearMap.ext fun _ => by simp [map_smul]⟩,
      fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [map_add]⟩,
      fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp [map_smul]⟩,
      fun x z => F.alt12 (eV.symm x) (eV.symm z), fun x y => F.alt23 (eV.symm x) (eV.symm y)⟩
  refine ⟨fun i => tr2 (ωV i), fun i => tr3 (τV i), ?_,
    fun v₁ v₂ v₃ v₄ v₅ => hsyzV (eV.symm v₁) (eV.symm v₂) (eV.symm v₃) (eV.symm v₄) (eV.symm v₅), ?_⟩
  · intro c hc
    let B_V := ∑ i : Fin s, c i • (ωV i).bilin; let B_F := ∑ i : Fin s, c i • (tr2 (ωV i)).bilin
    have hB_eq : ∀ x y, B_F x y = B_V (eV.symm x) (eV.symm y) := fun _ _ => by simp [B_F, B_V, tr2, LinearMap.sum_apply, LinearMap.smul_apply]
    have hkerV : LinearMap.ker B_V = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker B_V; rw [hrkV c hc, hV_dim] at hrn; exact Submodule.finrank_eq_zero.mp (by omega)
    have hkerF : LinearMap.ker B_F = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
      have hmem : eV.symm x ∈ LinearMap.ker B_V := LinearMap.ext fun y => by
        have h := LinearMap.congr_fun hx (eV y); rwa [hB_eq, eV.symm_apply_apply] at h
      rw [hkerV, Submodule.mem_bot] at hmem; have h2 := congrArg eV hmem; rwa [eV.apply_symm_apply, map_zero] at h2
    have hrnF := LinearMap.finrank_range_add_finrank_ker B_F
    rw [hkerF, finrank_bot, add_zero, Module.finrank_fin_fun] at hrnF; exact hrnF
  · rintro ⟨A, hsymm, hA⟩; apply hnkV
    refine ⟨fun i j => (A i j).comp eV.toLinearMap, fun i j => by dsimp only; rw [hsymm i j],
      fun i => LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_⟩
    have h := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun (hA i) (eV x)) (eV y)) (eV z)
    have hL : (tr3 (τV i)).trilin (eV x) (eV y) (eV z) = (τV i).trilin x y z := by
      change (τV i).trilin (eV.symm (eV x)) (eV.symm (eV y)) (eV.symm (eV z)) = _; simp
    have hR : (∑ j : Fin s, (wedge12ToAlt3 (A i j) (tr2 (ωV j))).trilin) (eV x) (eV y) (eV z) =
        (∑ j : Fin s, (wedge12ToAlt3 ((A i j).comp eV.toLinearMap) (ωV j)).trilin) x y z := by
      simp only [LinearMap.sum_apply]; refine Finset.sum_congr rfl fun j _ => ?_
      change A i j (eV x) * (ωV j).bilin (eV.symm (eV y)) (eV.symm (eV z)) +
        A i j (eV y) * (ωV j).bilin (eV.symm (eV x)) (eV.symm (eV z)) +
        A i j (eV z) * (ωV j).bilin (eV.symm (eV x)) (eV.symm (eV y)) = _
      simp [wedge12ToAlt3, wedge12Eval]
    rw [hL, hR] at h; exact h

/-- **`[SHARP s = 1 COUNTEREXAMPLE AT RANK 6 (𝔽₂^6 — PRIMITIVE 3-FORM)]`:** -/
theorem deg5_s1_f2_6_counterexample_rank6 :
    ∃ (ω : Alt2FormOn (Fin 6 → ZMod 2)) (τ : Alt3FormOn (Fin 6 → ZMod 2)),
      finrank (ZMod 2) (LinearMap.range ω.bilin) = 6 ∧
      (∀ v₁ v₂ v₃ v₄ v₅, wedge23EvalBilin ω.bilin τ.trilin v₁ v₂ v₃ v₄ v₅ = 0) ∧
      ¬ ∃ α : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2, τ.trilin = (wedge12ToAlt3 α ω).trilin := by
  obtain ⟨ωf, τf, hrk, hsyz, hnk⟩ := galois_deg5_obstruction_family_general_s 1 (le_refl 1)
  refine ⟨ωf 0, τf 0, ?_, fun v₁ v₂ v₃ v₄ v₅ => by simpa [Fin.sum_univ_one] using hsyz v₁ v₂ v₃ v₄ v₅, ?_⟩
  · have h := hrk (fun _ => 1) (fun h0 => by have := congrFun h0 0; simp at this)
    have h1 : (∑ i : Fin 1, (1 : ZMod 2) • (ωf i).bilin) = (ωf 0).bilin := by rw [Fin.sum_univ_one, one_smul]
    rwa [h1] at h
  · rintro ⟨α, hα⟩; apply hnk
    exact ⟨fun _ _ => α, fun _ _ => rfl, fun i => by fin_cases i; simpa [Fin.sum_univ_one] using hα⟩

/-- **`[SHARP s = 2 COUNTEREXAMPLE AT min_rank = 12 (𝔽₄^6)]`:** -/
theorem deg5_s2_f4_6_counterexample_rank12 :
    ∃ (ω : Fin 2 → Alt2FormOn (Fin 12 → ZMod 2)) (τ : Fin 2 → Alt3FormOn (Fin 12 → ZMod 2)),
      (∀ c : Fin 2 → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin 2, c i • (ω i).bilin)) = 12) ∧
      IsFiveFormSyzygyOn ω τ ∧ ¬ IsFiveFormKoszulOn ω τ :=
  galois_deg5_obstruction_family_general_s 2 (by omega)

/-- **`[SHARP s = 3 COUNTEREXAMPLE AT min_rank = 18 (𝔽₈^6)]`:** -/
theorem deg5_s3_f8_6_counterexample_rank18 :
    ∃ (ω : Fin 3 → Alt2FormOn (Fin 18 → ZMod 2)) (τ : Fin 3 → Alt3FormOn (Fin 18 → ZMod 2)),
      (∀ c : Fin 3 → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin 3, c i • (ω i).bilin)) = 18) ∧
      IsFiveFormSyzygyOn ω τ ∧ ¬ IsFiveFormKoszulOn ω τ :=
  galois_deg5_obstruction_family_general_s 3 (by omega)

/-- **`[FRONT C EXACT POINTWISE-SHARP DICHOTOMY FOR EVERY s ≥ 1 (6s + 2 vs 6s)]`:**
1. Above threshold (`min_rank ≥ 6s + 2`): EVERY degree-5 syzygy `∑ ω_i ∧ τ_i = 0` in `Λ⁵` is Koszul-trivial!
2. At threshold (`min_rank = 6s`): `𝔽_{2^s}^6 ≅ 𝔽₂^{6s}` exhibits a full-rank non-Koszul 5-form syzygy! -/
theorem exterior_5form_koszul_threshold_exact_dichotomy (s : ℕ) (hs : 1 ≤ s) :
    (∀ {N : ℕ} (ω : Fin s → Alt2FormOn (Fin N → ZMod 2)) (τ : Fin s → Alt3FormOn (Fin N → ZMod 2)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        6 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) →
      IsFiveFormSyzygyOn ω τ → IsFiveFormKoszulOn ω τ) ∧
    (∃ (ω : Fin s → Alt2FormOn (Fin (6 * s) → ZMod 2)) (τ : Fin s → Alt3FormOn (Fin (6 * s) → ZMod 2)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) = 6 * s) ∧
      IsFiveFormSyzygyOn ω τ ∧ ¬ IsFiveFormKoszulOn ω τ) :=
  ⟨fun ω τ hrk hsyz => exterior_5form_koszul_rigidity_on ω τ hrk hsyz,
   galois_deg5_obstruction_family_general_s s hs⟩

end FrontCDeg5Koszul


end QuotientDimDeg5Koszul.Proofs
